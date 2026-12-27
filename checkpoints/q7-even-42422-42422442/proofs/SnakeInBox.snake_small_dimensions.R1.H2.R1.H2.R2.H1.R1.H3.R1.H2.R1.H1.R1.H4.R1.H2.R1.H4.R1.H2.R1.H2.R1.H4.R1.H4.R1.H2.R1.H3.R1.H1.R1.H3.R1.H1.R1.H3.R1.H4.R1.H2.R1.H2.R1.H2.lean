import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1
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
private def s32034 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3539325) (lf 57349) (lf 57349)) (node (lf 57727112241189) (lf 1144013269854748700) (lf 57727112241189) (lf 57727112241189)) (node (lf 130306960629901) (lf 1826896) (lf 130306960629901) (lf 130306960629901)) (lf 16040911055)) (node (node (lf 2885804043) (lf 954870333990141982) (lf 2885804043) (lf 2885804043)) (node (lf 130853293572238) (lf 8265060166213724373022) (lf 130853293572238) (lf 130853293572238)) (node (lf 1826967) (lf 9530114062) (lf 1826967) (lf 1826967)) (lf 8523833459)) (node (node (lf 1225023082331250700) (lf 1144019869408149568) (lf 1225023082331250700) (lf 1225023082331250700)) (node (lf 4362543157) (lf 8265069181109560524844) (lf 4362543157) (lf 4362543157)) (node (lf 778271) (lf 101166076067876) (lf 778271) (lf 778271)) (lf 3457297)) (node (node (lf 10478164980977407000588) (lf 9371720687753653223440) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 125907840344261) (lf 9372081009808703979598) (lf 125907840344261) (lf 125907840344261)) (node (lf 16577798375) (lf 134152767569976) (lf 16577798375) (lf 16577798375)) (lf 3539273))) (node (node (node (lf 7158066364012550996100) (lf 864770297789153296) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 15637881001) (lf 1008918473160097820) (lf 15637881001) (lf 15637881001)) (node (lf 1071978770998051014) (lf 738678309214519308) (lf 1071978770998051014) (lf 1071978770998051014)) (lf 17181819112)) (node (node (lf 42334217707533) (lf 954855485616971816) (lf 42334217707533) (lf 42334217707533)) (node (lf 1089970077883973778) (lf 7822194198753371848744) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 1843417) (lf 17181081620) (lf 1843417) (lf 1843417)) (lf 1711436585663037532)) (node (node (lf 46731190509573) (lf 1008919579315667022) (lf 46731190509573) (lf 46731190509573)) (node (lf 137451705614490) (lf 9371846808334429126708) (lf 137451705614490) (lf 137451705614490)) (node (lf 1153045214564909216) (lf 11140464678) (lf 1153045214564909216) (lf 1153045214564909216)) (lf 3178789)) (node (node (lf 8191210140627843072142) (lf 8265042144118633463824) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 98531217785703672605851654) (lf 14966439950) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15638257833) (lf 129757942218856) (lf 15638257833) (lf 15638257833)) (lf 3424599))) (node (node (node (lf 13221798021) (lf 94568939094044) (lf 13221798021) (lf 13221798021)) (node (lf 26941055131661) (lf 7379454321087469649950) (lf 26941055131661) (lf 26941055131661)) (node (lf 942163) (lf 9395634188) (lf 942163) (lf 942163)) (lf 8389566549)) (node (node (lf 918828891447050372) (lf 1135014320024813612) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 134702591025331) (lf 8265042157312772997160) (lf 134702591025331) (lf 134702591025331)) (node (lf 1810587) (lf 1044936279357980728) (lf 1810587) (lf 1810587)) (lf 141304358985975)) (node (node (lf 1237139) (lf 810727101253779472) (lf 1237139) (lf 1237139)) (node (lf 2089151) (lf 9298059838636526469184) (lf 2089151) (lf 2089151)) (node (lf 1925283) (lf 127554758180906) (lf 1925283) (lf 1925283)) (lf 3457325)) (node (node (lf 417827) (lf 918821190502694940) (lf 417827) (lf 417827)) (node (lf 13490512069) (lf 122606552743972) (lf 13490512069) (lf 13490512069)) (lf 16040943787) (lf 3309923))) (node (node (node (lf 13490069639) (lf 138551552344092) (lf 13490069639) (lf 13490069639)) (node (lf 129753983303844) (lf 7822230222052832739358) (lf 129753983303844) (lf 129753983303844)) (node (lf 9003002018649834406036) (lf 882782498147827724) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 9298262528114529304756)) (node (node (lf 13892722831) (lf 900825483422752832) (lf 13892722831) (lf 13892722831)) (node (lf 4228325415) (lf 7379562415175108132908) (lf 4228325415) (lf 4228325415)) (node (lf 6241820749) (lf 747687701318516772) (lf 6241820749) (lf 6241820749)) (lf 17248821441)) (node (node (lf 14564139169) (lf 9297870661063897497616) (lf 14564139169) (lf 14564139169)) (node (lf 140750441922720) (lf 9372081002112122585152) (lf 140750441922720) (lf 140750441922720)) (node (lf 15638241477) (lf 2097200) (lf 15638241477) (lf 15638241477)) (lf 3350935)) (node (node (lf 125906229502117) (lf 810742494416699420) (lf 125906229502117) (lf 125906229502117)) (node (lf 1679437) (lf 14966669354) (lf 1679437) (lf 1679437)) (lf 16980484301) (lf 3252619)))) (node (node (node (node (lf 1138821) (lf 3441023) (lf 1138821) (lf 1138821)) (node (lf 31339370061861) (lf 954868679756480540) (lf 31339370061861) (lf 31339370061861)) (node (lf 1062970472097464460) (lf 15839518828) (lf 1062970472097464460) (lf 1062970472097464460)) (lf 1958095)) (node (node (lf 13624254603) (lf 1008913529518686238) (lf 13624254603) (lf 13624254603)) (node (lf 26941055115281) (lf 9298086841542593069086) (lf 26941055115281) (lf 26941055115281)) (node (lf 9076798002143725928598) (lf 10738630676) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 16980599019)) (node (node (lf 10805715085) (lf 927851487487967304) (lf 10805715085) (lf 10805715085)) (node (lf 12953526453) (lf 9371900847131911159852) (lf 12953526453) (lf 12953526453)) (node (lf 1826975) (lf 104464611000356) (lf 1826975) (lf 1826975)) (lf 3375389)) (node (node (lf 10551960965571011592206) (lf 7822230214356251344912) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 125907840311429) (lf 9372081019704308629600) (lf 125907840311429) (lf 125907840311429)) (node (lf 16040911047) (lf 1153029269094957112) (lf 16040911047) (lf 16040911047)) (lf 3539277))) (node (node (node (lf 2483200005) (lf 954842291477176336) (lf 2483200005) (lf 2483200005)) (node (lf 1342130966025822242) (lf 1008919572671741980) (lf 1342130966025822242) (lf 1342130966025822242)) (node (lf 8781650092016033906830) (lf 882793497290637324) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 8255332403)) (node (node (lf 81000834017453136398098436) (lf 1144021519011135528) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 64325255864371) (lf 7084360464600666636328) (lf 64325255864371) (lf 64325255864371)) (node (lf 761883) (lf 11141382182) (lf 761883) (lf 761883)) (lf 141304224653533)) (node (node (lf 12147925139) (lf 1135023667417153620) (lf 12147925139) (lf 12147925139)) (node (lf 1564735) (lf 9371864822732938641460) (lf 1564735) (lf 1564735)) (node (lf 942147) (lf 101166210285606) (lf 942147) (lf 942147)) (lf 3162407)) (node (node (lf 15100813471) (lf 7822347307946563190800) (lf 15100813471) (lf 15100813471)) (node (lf 15503843527) (lf 950363984912433172) (lf 15503843527) (lf 15503843527)) (node (lf 15638012073) (lf 17181802604) (lf 15638012073) (lf 15638012073)) (lf 3318163))) (node (node (node (lf 4765048839) (lf 105564055535644) (lf 4765048839) (lf 4765048839)) (node (lf 59926403964941) (lf 9297915704756752678942) (lf 59926403964941) (lf 59926403964941)) (node (lf 1728659) (lf 97865930522636) (lf 1728659) (lf 1728659)) (lf 68727329169461)) (node (node (lf 17043571204103) (lf 900827139937992756) (lf 17043571204103) (lf 17043571204103)) (node (lf 101716973625493) (lf 8265060171711282511912) (lf 101716973625493) (lf 101716973625493)) (node (lf 1728715) (lf 12751994942) (lf 1728715) (lf 1728715)) (lf 9445881521099197104318)) (node (node (lf 10671546503) (lf 927820693310242832) (lf 10671546503) (lf 10671546503)) (node (lf 35738356228145) (lf 8265060184905422045248) (lf 35738356228145) (lf 35738356228145)) (node (lf 8929278100447367282850) (lf 11945787440) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3309873)) (node (node (lf 1466531) (lf 1134993975837704220) (lf 1466531) (lf 1466531)) (node (lf 1663051) (lf 950363985986175012) (lf 1663051) (lf 1663051)) (lf 68726792233005) (lf 3342697))) (node (node (node (lf 1187973) (lf 774706000279396382) (lf 1187973) (lf 1187973)) (node (lf 12819194023) (lf 7379562407478526738462) (lf 12819194023) (lf 12819194023)) (node (lf 729111) (lf 1098955282677628940) (lf 729111) (lf 729111)) (lf 139654554599654)) (node (node (lf 13892706439) (lf 927847087293972544) (lf 13892706439) (lf 13892706439)) (node (lf 1396149973103820838) (lf 8265006130714777223212) (lf 1396149973103820838) (lf 1396149973103820838)) (node (lf 6241755165) (lf 8560036937906308562980) (lf 6241755165) (lf 6241755165)) (lf 3260675)) (node (node (lf 2080612379) (lf 7084306408210998558736) (lf 2080612379) (lf 2080612379)) (node (lf 565315) (lf 9371954905720602493000) (lf 565315) (lf 565315)) (node (lf 15906676901) (lf 17180524592) (lf 15906676901) (lf 15906676901)) (lf 3473729)) (node (node (lf 8412490009117514285188) (lf 927836086473162780) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 59928820162573) (lf 1826864) (lf 59928820162573) (lf 59928820162573)) (lf 130307497500845) (lf 3449251)))) (node (node (node (node (lf 1138823) (lf 139651063988259) (lf 1138823) (lf 1138823)) (node (lf 10920940896786848227364) (lf 918844280247222300) (lf 10920940896786848227364) (lf 10920940896786848227364)) (node (lf 61028331806735) (lf 2097375) (lf 61028331806735) (lf 61028331806735)) (lf 16040960233)) (node (node (lf 11476885643) (lf 1135014319085289502) (lf 11476885643) (lf 11476885643)) (node (lf 1369129474381414440) (lf 9371900839435329765406) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 729173) (lf 9932505108) (lf 729173) (lf 729173)) (lf 2089211)) (node (node (lf 10403094675) (lf 1144024269602144328) (lf 10403094675) (lf 10403094675)) (node (lf 12819259563) (lf 7379562419573154644020) (lf 12819259563) (lf 12819259563)) (node (lf 1585320401457348688) (lf 129753378816036) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3490077)) (node (node (lf 86441664369572064459407374) (lf 7379562399781945344016) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 8412670170696942895236) (lf 14161117196) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 9076870068535266164902) (lf 1153049060304551992) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3457359))) (node (node (node (lf 1220741) (lf 1008913528579162128) (lf 1220741) (lf 1220741)) (node (lf 15772000427) (lf 1135023662652096540) (lf 15772000427) (lf 15772000427)) (node (lf 53331750412361) (lf 90169349013516) (lf 53331750412361) (lf 53331750412361)) (lf 16443662515)) (node (node (lf 95117487743109) (lf 864785690951942188) (lf 95117487743109) (lf 95117487743109)) (node (lf 31339638464533) (lf 9371756729744811786280) (lf 31339638464533) (lf 31339638464533)) (node (lf 1007691) (lf 1310768) (lf 1007691) (lf 1007691)) (lf 1153060609606975708)) (node (node (lf 14295408773) (lf 1144037463741677664) (lf 14295408773) (lf 14295408773)) (node (lf 8523341855) (lf 9371900851529957670964) (lf 8523341855) (lf 8523341855)) (node (lf 1990885) (lf 127554489745446) (lf 1990885) (lf 1990885)) (lf 3326247)) (node (node (lf 12953329809) (lf 9298167898639304491024) (lf 12953329809) (lf 12953329809)) (node (lf 44535120453701) (lf 14966587440) (lf 44535120453701) (lf 44535120453701)) (lf 8255299691) (lf 3473761))) (node (node (node (lf 1630343) (lf 112161125400604) (lf 1630343) (lf 1630343)) (node (lf 59926403915789) (lf 7379472335485979164702) (lf 59926403915789) (lf 59926403915789)) (node (lf 102762974726248130400632900) (lf 104463000387596) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 139104664461525)) (node (node (lf 9961593089371192508422) (lf 1008913530995081268) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 828761849185206420) (lf 9371954888128416448552) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 1663131) (lf 15839002732) (lf 1663131) (lf 1663131)) (lf 141304359002337)) (node (node (lf 1319063) (lf 1143993478645252112) (lf 1319063) (lf 1319063)) (node (lf 1441187619047669808) (lf 8265069192104676802624) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 7047258149) (lf 1044936275599491120) (lf 7047258149) (lf 7047258149)) (lf 3277107)) (node (node (lf 88255274378863047984037892) (lf 864783491727163420) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 7181295691) (lf 140752454975524) (lf 7181295691) (lf 7181295691)) (lf 16980484331) (lf 3342701))) (node (node (node (lf 13490266245) (lf 878300893987373086) (lf 13490266245) (lf 13490266245)) (node (lf 16040583339) (lf 8265006123018195828766) (lf 16040583339) (lf 16040583339)) (node (lf 1827033) (lf 87970460073998) (lf 1827033) (lf 1827033)) (lf 206715971502136)) (node (node (lf 26939175854093) (lf 1008911876090232867) (lf 26939175854093) (lf 26939175854093)) (node (lf 1396149972701069334) (lf 7822320301741961707564) (lf 1396149972701069334) (lf 1396149972701069334)) (node (lf 16980386013) (lf 11006246948) (lf 16980386013) (lf 16980386013)) (lf 3195149)) (node (node (lf 10671579275) (lf 8264898028930557345808) (lf 10671579275) (lf 10671579275)) (node (lf 1663171) (lf 9371900864724097204300) (lf 1663171) (lf 1663171)) (node (lf 1892455) (lf 129754318340146) (lf 1892455) (lf 1892455)) (lf 3178821)) (node (node (lf 10847144904496058220550) (lf 1144008871808172060) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 100344827939109294114947084) (lf 14161477688) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 69826438324303) (lf 3187075)))) (node (node (node (node (lf 1335435) (lf 878296495001272336) (lf 1335435) (lf 1335435)) (node (lf 15637749927) (lf 1135017065582231580) (lf 15637749927) (lf 15637749927)) (node (lf 100949364644900102929432590) (lf 78074720927756) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 140753462198504)) (node (node (lf 15944059559947) (lf 1144021518340046878) (lf 15944059559947) (lf 15944059559947)) (node (lf 12148170899) (lf 6641602578033813061672) (lf 12148170899) (lf 12148170899)) (node (lf 15101272277) (lf 828743700665794580) (lf 15101272277) (lf 15101272277)) (lf 14020088513050675347548)) (node (node (lf 1220629) (lf 1008918479804039244) (lf 1220629) (lf 1220629)) (node (lf 12013887643) (lf 8265006135112823734324) (lf 12013887643) (lf 12013887643)) (node (lf 1153045214564942040) (lf 1044925280483409956) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3440927)) (node (node (lf 105014166282383) (lf 8265006115321614434320) (lf 105014166282383) (lf 105014166282383)) (node (lf 6912811079) (lf 1044957718492545036) (lf 6912811079) (lf 6912811079)) (node (lf 7047258185) (lf 129755526299716) (lf 7047258185) (lf 7047258185)) (lf 3473749))) (node (node (node (lf 11074117765) (lf 89620801110044) (lf 11074117765) (lf 11074117765)) (node (lf 1925291) (lf 1144052852273938460) (lf 1925291) (lf 1925291)) (node (lf 44535388905489) (lf 1153011673955860492) (lf 44535388905489) (lf 44535388905489)) (lf 2007157)) (node (node (lf 774698310208405636) (lf 954870334929666092) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 11363716797751741530132) (lf 7822284270745919422504) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 1827037) (lf 12349341752) (lf 1827037) (lf 1827037)) (lf 2089087)) (node (node (lf 1237015) (lf 1144052856904466556) (lf 1237015) (lf 1237015)) (node (lf 12953575583) (lf 7527172407557188288576) (lf 12953575583) (lf 12953575583)) (node (lf 1990887) (lf 101166478721066) (lf 1990887) (lf 1990887)) (lf 3244331)) (node (node (lf 1008911880453079184) (lf 774706000279355420) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 12101460473106039095364) (lf 134151156957267) (lf 12101460473106039095364) (lf 12101460473106039095364)) (lf 15906726091) (lf 3162467))) (node (node (node (lf 11208417415) (lf 116561319460892) (lf 11208417415) (lf 11208417415)) (node (lf 130303739125925) (lf 8264916051025648255006) (lf 130303739125925) (lf 130303739125925)) (node (lf 134705007206549) (lf 129751768203276) (lf 134705007206549) (lf 134705007206549)) (lf 1135041812513980628)) (node (node (lf 9731956871) (lf 1144013272338382900) (lf 9731956871) (lf 9731956871)) (node (lf 1098979476296204436) (lf 7822230229749414133804) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 6510321749) (lf 1098986071956291652) (lf 6510321749) (lf 6510321749)) (lf 141304358772929)) (node (node (lf 12416458901) (lf 7084261372214724771856) (lf 12416458901) (lf 12416458901)) (node (lf 141300197744801) (lf 9298113881832055013440) (lf 141300197744801) (lf 141300197744801)) (node (lf 7852564517) (lf 655408) (lf 7852564517) (lf 7852564517)) (lf 3522869)) (node (node (lf 125905692598437) (lf 954855485616750620) (lf 125905692598437) (lf 125905692598437)) (node (lf 13758980235) (lf 14966636582) (lf 13758980235) (lf 13758980235)) (lf 130307900154029) (lf 3482023))) (node (node (node (lf 1646761) (lf 900827138461597726) (lf 1646761) (lf 1646761)) (node (lf 16040386703) (lf 8265042151815214858270) (lf 16040386703) (lf 16040386703)) (node (lf 1728711) (lf 9529851918) (lf 1728711) (lf 1728711)) (lf 2056315)) (node (node (lf 1225005488064806924) (lf 1135012667535654947) (lf 1225005488064806924) (lf 1225005488064806924)) (node (lf 466997) (lf 7822338316140471222316) (lf 466997) (lf 466997)) (node (lf 1135030266232471756) (lf 1098968476816900132) (lf 1135030266232471756) (lf 1135030266232471756)) (lf 3162383)) (node (node (lf 1279038238836817932) (lf 7084324422609508073488) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 46734143692805) (lf 8265096221399022469198) (lf 46734143692805) (lf 46734143692805)) (node (lf 7449927751) (lf 107764488110136) (lf 7449927751) (lf 7449927751)) (lf 3375433)) (node (node (lf 1035920284480454790) (lf 927840484519739420) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 130305886871693) (lf 14966833214) (lf 130305886871693) (lf 130305886871693)) (lf 17114718443) (lf 3416479))))) (node (node (node (node (node (lf 90119) (lf 3359103) (lf 90119) (lf 90119)) (node (lf 31339370061863) (lf 900825483422728220) (lf 31339370061863) (lf 31339370061863)) (node (lf 1062970472097464516) (lf 15570985064) (lf 1062970472097464516) (lf 1062970472097464516)) (lf 1958119)) (node (node (lf 9597722763) (lf 1008893184392323102) (lf 9597722763) (lf 9597722763)) (node (lf 130854635782286) (lf 9298077834343338311710) (lf 130854635782286) (lf 130854635782286)) (node (lf 2023623) (lf 129751902421006) (lf 2023623) (lf 2023623)) (lf 8523833451)) (node (node (lf 9731956877) (lf 1144019866924638272) (lf 9731956877) (lf 9731956877)) (node (lf 3825639465) (lf 9298086849239174463532) (lf 3825639465) (lf 3825639465)) (node (lf 1843423) (lf 828752496758816804) (lf 1843423) (lf 1843423)) (lf 3522833)) (node (node (lf 1279072873654419468) (lf 7084360451406527102992) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 117111478853765) (lf 9298167936022699835476) (lf 117111478853765) (lf 117111478853765)) (node (lf 15638257863) (lf 17181376568) (lf 15638257863) (lf 15638257863)) (lf 3391821))) (node (node (node (lf 1409392645) (lf 878307490117713936) (lf 1409392645) (lf 1409392645)) (node (lf 1044936279962468516) (lf 1135019264605519900) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 999912930287337614) (lf 765699906978791436) (lf 999912930287337614) (lf 999912930287337614)) (lf 17181802728)) (node (node (lf 42334217805837) (lf 1008898686447255592) (lf 42334217805837) (lf 42334217805837)) (node (lf 1482805) (lf 8264916056523206393896) (lf 1482805) (lf 1482805)) (node (lf 1777865) (lf 765702107344224292) (lf 1777865) (lf 1777865)) (lf 141304224768245)) (node (node (lf 46732801187861) (lf 1135020368882270286) (lf 46732801187861) (lf 46732801187861)) (node (lf 137451705548954) (lf 7822338320538517733428) (lf 137451705548954) (lf 137451705548954)) (node (lf 876645) (lf 91264834207782) (lf 876645) (lf 876645)) (lf 3195173)) (node (node (lf 8191210140077751713934) (lf 9371846788543219826704) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 13893181639) (lf 950349691261059092) (lf 13893181639) (lf 13893181639)) (node (lf 128108608430249) (lf 17181769832) (lf 128108608430249) (lf 128108608430249)) (lf 3490135))) (node (node (node (lf 1105927) (lf 107213926793244) (lf 1105927) (lf 1105927)) (node (lf 59926672416811) (lf 7527028273677414498334) (lf 59926672416811) (lf 59926672416811)) (node (lf 1745107) (lf 855760899175481356) (lf 1745107) (lf 1745107)) (lf 8389566517)) (node (node (lf 918828891648401540) (lf 1144008874291871788) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 99517816152213) (lf 9298059825442386935848) (lf 99517816152213) (lf 99517816152213)) (node (lf 1827019) (lf 1062950677867495480) (lf 1827019) (lf 1827019)) (lf 141304358953199)) (node (node (lf 1302679) (lf 864770297587531792) (lf 1302679) (lf 1302679)) (node (lf 17114325151) (lf 9371846814931498893376) (lf 17114325151) (lf 17114325151)) (node (lf 1990851) (lf 129753781469226) (lf 1990851) (lf 1990851)) (lf 3178801)) (node (node (lf 1351843) (lf 927828389891653660) (lf 1351843) (lf 1351843)) (node (lf 15638012103) (lf 1004403882979688484) (lf 15638012103) (lf 15638012103)) (lf 15772246187) (lf 3342691))) (node (node (node (lf 1384583) (lf 139648916504604) (lf 1384583) (lf 1384583)) (node (lf 1062944631225090188) (lf 8264952079822667284510) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 9002984002601856041108) (lf 1153029266142167052) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 1135041811574325428)) (node (node (lf 10671480971) (lf 900827140743299136) (lf 10671480971) (lf 10671480971)) (node (lf 4228325399) (lf 7527136367765052981292) (lf 4228325399) (lf 4228325399)) (node (lf 8389369941) (lf 6789149506826970382372) (lf 8389369941) (lf 8389369941)) (lf 1157564759124213952)) (node (node (lf 1777849) (lf 9371657637358869921808) (lf 1777849) (lf 1777849)) (node (lf 1153027620231119008) (lf 8265096218100487585864) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 15638241445) (lf 1062953972912341040) (lf 15638241445) (lf 15638241445)) (lf 3375425)) (node (node (lf 125906229436549) (lf 864785690750451740) (lf 125906229436549) (lf 125906229436549)) (node (lf 59928551710789) (lf 122607894986800) (lf 59928551710789) (lf 59928551710789)) (lf 16980484269) (lf 3375481)))) (node (node (node (node (lf 1204357) (lf 3473791) (lf 1204357) (lf 1204357)) (node (lf 57727649128485) (lf 1008911876090232860) (lf 57727649128485) (lf 57727649128485)) (node (lf 8707854107422429315212) (lf 15973638254) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 17114718443)) (node (node (lf 10403045515) (lf 1134993975837745182) (lf 10403045515) (lf 10403045515)) (node (lf 35737416605713) (lf 9371873817837565493278) (lf 35737416605713) (lf 35737416605713)) (node (lf 1777753) (lf 90169885884436) (lf 1777753) (lf 1777753)) (lf 2072827)) (node (node (lf 87970662170764) (lf 954873085252239432) (lf 87970662170764) (lf 87970662170764)) (node (lf 12416622761) (lf 9298167914032467279916) (lf 12416622761) (lf 12416622761)) (node (lf 1843297) (lf 107763145932836) (lf 1843297) (lf 1843297)) (lf 3391773)) (node (node (lf 10551960982613777399830) (lf 8264952072126085890064) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 8412670172896167502018) (lf 1004384090159480844) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16040911015) (lf 1044936275599687736) (lf 16040911015) (lf 16040911015)) (lf 3359055))) (node (node (node (lf 4630683653) (lf 954852740864573456) (lf 4630683653) (lf 4630683653)) (node (lf 10994736873683535806474) (lf 1135020364117164060) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 44535523156041) (lf 87970326118412) (lf 44535523156041) (lf 44535523156041)) (lf 13651140117478999998514)) (node (node (lf 95117487743115) (lf 878300894926897196) (lf 95117487743115) (lf 95117487743115)) (node (lf 29140480991253) (lf 7822230227550390878248) (lf 29140480991253) (lf 29140480991253)) (node (lf 680011) (lf 93469226172458) (lf 680011) (lf 680011)) (lf 139104664527069)) (node (node (lf 14295408787) (lf 1144030866671910996) (lf 14295408787) (lf 14295408787)) (node (lf 4362592287) (lf 7822347327737772490804) (lf 4362592287) (lf 4362592287)) (node (lf 106994141370981130044981282) (lf 828753596270444582) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3211559)) (node (node (lf 106113677910161) (lf 8265096187314162008080) (lf 106113677910161) (lf 106113677910161)) (node (lf 13893165191) (lf 122606553661476) (lf 13893165191) (lf 13893165191)) (node (lf 1049465172316979368) (lf 17181868148) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3375457))) (node (node (node (lf 1171591) (lf 107215269134364) (lf 1171591) (lf 1171591)) (node (lf 26941055082509) (lf 9371702681051725103134) (lf 26941055082509) (lf 26941055082509)) (node (lf 1744981) (lf 101164465455116) (lf 1744981) (lf 1744981)) (lf 139104664576213)) (node (node (lf 43431850270727) (lf 918841538447507508) (lf 43431850270727) (lf 43431850270727)) (node (lf 134702591025317) (lf 9371864816135868874792) (lf 134702591025317) (lf 134702591025317)) (node (lf 2056403) (lf 13154648132) (lf 2056403) (lf 2056403)) (lf 9445881518900173848766)) (node (node (lf 10805764245) (lf 954842291477118992) (lf 10805764245) (lf 10805764245)) (node (lf 1441187619047669808) (lf 9298077853035035983936) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 7315726437) (lf 12348489776) (lf 7315726437) (lf 7315726437)) (lf 3162419)) (node (node (lf 29140078370853) (lf 1144001175226662940) (lf 29140078370853) (lf 29140078370853)) (node (lf 5302231115) (lf 1044951123033391140) (lf 5302231115) (lf 5302231115)) (lf 13429788191944845590572) (lf 3178861))) (node (node (node (lf 11342585989) (lf 774708756708950046) (lf 11342585989) (lf 11342585989)) (node (lf 11476983951) (lf 7527136360068471586846) (lf 11476983951) (lf 11476983951)) (node (lf 581655) (lf 140746884251660) (lf 581655) (lf 581655)) (lf 7852597305)) (node (node (lf 13892837519) (lf 927848738507571264) (lf 13892837519) (lf 13892837519)) (node (lf 1396149973103820822) (lf 9298023798844391161900) (lf 1396149973103820822) (lf 1396149973103820822)) (node (lf 8389369885) (lf 1153012775078117412) (lf 8389369885) (lf 8389369885)) (lf 3285391)) (node (node (lf 2080595987) (lf 7527028265980833103888) (lf 2080595987) (lf 2080595987)) (node (lf 581699) (lf 9372081006510169096264) (lf 581699) (lf 581699)) (node (lf 16443547845) (lf 140753326932016) (lf 16443547845) (lf 16443547845)) (lf 3506497)) (node (node (lf 8412526037914533249156) (lf 954857684640038940) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 59928551661581) (lf 127558314950704) (lf 59928551661581) (lf 59928551661581)) (lf 139104127393965) (lf 3473785)))) (node (node (node (node (lf 1204359) (lf 107212047613968) (lf 1204359) (lf 1204359)) (node (lf 11342766245) (lf 927851479636181020) (lf 11342766245) (lf 11342766245)) (node (lf 100949364644900102929465414) (lf 140753059438696) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 17248936173)) (node (node (lf 13624500363) (lf 1144001175226703902) (lf 13624500363) (lf 13624500363)) (node (lf 1369121227708629008) (lf 9298167906335885885470) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 6510288969) (lf 97866467393556) (lf 6510288969) (lf 6510288969)) (lf 2056435)) (node (node (lf 12013707411) (lf 927853686511222860) (lf 12013707411) (lf 12013707411)) (node (lf 16845889715) (lf 7527136372163099492404) (lf 16845889715) (lf 16845889715)) (node (lf 1585320401457315920) (lf 134151425392676) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3522845)) (node (node (lf 88521357615255) (lf 7527136352371890192400) (lf 88521357615255) (lf 88521357615255)) (node (lf 8412670172895966150788) (lf 14966423564) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1908841) (lf 129755123646526) (lf 1908841) (lf 1908841)) (lf 3375445))) (node (node (node (lf 1351813) (lf 1135014318145765392) (lf 1351813) (lf 1351813)) (node (lf 11611234443) (lf 1144030862041055260) (lf 11611234443) (lf 11611234443)) (node (lf 44535523123217) (lf 7010501415318493364236) (lf 44535523123217) (lf 44535523123217)) (lf 16577880243)) (node (node (lf 112709673787525) (lf 878307491996762156) (lf 112709673787525) (lf 112709673787525)) (node (lf 64325255864357) (lf 7379562412976084877352) (lf 64325255864357) (lf 64325255864357)) (node (lf 614427) (lf 10738073648) (lf 614427) (lf 614427)) (lf 1153060609606910172)) (node (node (lf 14295670933) (lf 1144052852273938467) (lf 14295670933) (lf 14295670933)) (node (lf 1581247) (lf 9298167918430513791028) (lf 1581247) (lf 1581247)) (node (lf 1876163) (lf 129753513033766) (lf 1876163) (lf 1876163)) (lf 3457321)) (node (node (lf 15100813457) (lf 9371954874934276915216) (lf 15100813457) (lf 15100813457)) (node (lf 57729259987013) (lf 1728672) (lf 57729259987013) (lf 57729259987013)) (lf 7449960491) (lf 3490145))) (node (node (node (lf 10134610055) (lf 112163272884252) (lf 10134610055) (lf 10134610055)) (node (lf 11068532859376786292748) (lf 7527046288075924013086) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 102762089264516544363790356) (lf 107761535320076) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 139104664461493)) (node (node (lf 87420906365067) (lf 1135006070465789987) (lf 87420906365067) (lf 87420906365067)) (node (lf 1098979476296319140) (lf 9372080988917983051816) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 2056347) (lf 15973220462) (lf 2056347) (lf 2056347)) (lf 141304359002305)) (node (node (lf 12416458903) (lf 6198817656675055681552) (lf 12416458903) (lf 12416458903)) (node (lf 175926222979120) (lf 9298086860234290741312) (lf 175926222979120) (lf 175926222979120)) (node (lf 7852630117) (lf 140749836845104) (lf 7852630117) (lf 7852630117)) (lf 3326259)) (node (node (lf 88255274414894044026257412) (lf 900812289282998300) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 5302214667) (lf 122606686961702) (lf 5302214667) (lf 5302214667)) (lf 15906726093) (lf 3162479))) (node (node (node (lf 1384593) (lf 864777994168983582) (lf 1384593) (lf 1384593)) (node (lf 16040419471) (lf 9298023791147809767454) (lf 16040419471) (lf 16040419471)) (node (lf 1777863) (lf 10738581518) (lf 1777863) (lf 1777863)) (lf 206715971371064)) (node (node (lf 44531361898509) (lf 1008911880586788928) (lf 44531361898509) (lf 44531361898509)) (node (lf 1515577) (lf 8265042159511796252716) (lf 1515577) (lf 1515577)) (node (lf 14832804045) (lf 855774093315014692) (lf 14832804045) (lf 14832804045)) (lf 3244301)) (node (node (lf 1302683) (lf 9297915697060171284496) (lf 1302683) (lf 1302683)) (node (lf 1613893) (lf 9298167931624653324364) (lf 1613893) (lf 1613893)) (node (lf 7449944167) (lf 134152364916786) (lf 7449944167) (lf 7449944167)) (lf 3227973)) (node (node (lf 11342766215) (lf 864790088797028380) (lf 11342766215) (lf 11342766215)) (node (lf 100344827939107644646129676) (lf 14966784056) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 69826438291535) (lf 3219847)))) (node (node (node (node (lf 1597579) (lf 878300893047848976) (lf 1597579) (lf 1597579)) (node (lf 12416524453) (lf 1144024264971190300) (lf 12416524453) (lf 12416524453)) (node (lf 100949364644899552838074382) (lf 9002650696090946486284) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 140753462198504)) (node (node (lf 15944059559941) (lf 864783498371137576) (lf 15944059559941) (lf 15944059559941)) (node (lf 16308936883) (lf 7084324435803647606824) (lf 16308936883) (lf 16308936883)) (node (lf 14564368585) (lf 9932767252) (lf 14564368585) (lf 14564368585)) (lf 1711436586065756268)) (node (node (lf 29139004465171) (lf 1135019269370642508) (lf 29139004465171) (lf 29139004465171)) (node (lf 16845791403) (lf 9298023803242437673012) (lf 16845791403) (lf 16845791403)) (node (lf 1013431976714764448) (lf 9003074047650059616292) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3473695)) (node (node (lf 8191075032088930599054) (lf 9298023783451228373008) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 4899528711) (lf 1099000914021089292) (lf 4899528711) (lf 4899528711)) (node (lf 7047028777) (lf 15838576720) (lf 7047028777) (lf 7047028777)) (lf 3490133))) (node (node (node (lf 13221601413) (lf 107212987154460) (lf 13221601413) (lf 13221601413)) (node (lf 15771984011) (lf 6346436652957855711262) (lf 15771984011) (lf 15771984011)) (node (lf 53331750395921) (lf 91268860657676) (lf 53331750395921) (lf 53331750395921)) (lf 8389566579)) (node (node (lf 918813498284261508) (lf 1008900885470511148) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 11363716797751741415444) (lf 8265006128515753967656) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 1810643) (lf 855785095008075832) (lf 1810643) (lf 1810643)) (lf 1720444884832075870)) (node (node (lf 188435) (lf 711647907975233552) (lf 188435) (lf 188435)) (node (lf 17114341567) (lf 7600959383852160712768) (lf 17114341567) (lf 17114341567)) (node (lf 1892547) (lf 9002839863767970807850) (lf 1892547) (lf 1892547)) (lf 3260715)) (node (node (lf 303139) (lf 810734797835190300) (lf 303139) (lf 303139)) (node (lf 12101532535098123534404) (lf 17181696160) (lf 12101532535098123534404) (lf 12101532535098123534404)) (lf 15906726059) (lf 3195235))) (node (node (node (lf 13356032135) (lf 123156241842204) (lf 13356032135) (lf 13356032135)) (node (lf 130303739125901) (lf 9297933719155262193694) (lf 130303739125901) (lf 130303739125901)) (node (lf 134704470204565) (lf 134149814779916) (lf 134704470204565) (lf 134704470204565)) (lf 1135041812513980596)) (node (node (lf 113809185431687) (lf 1144021519816441908) (lf 113809185431687) (lf 113809185431687)) (node (lf 4228325427) (lf 8264952087519248678956) (lf 4228325427) (lf 4228325427)) (node (lf 6510321741) (lf 134151156957264) (lf 6510321741) (lf 6510321741)) (lf 17249050849)) (node (node (lf 1515669) (lf 7526983229984559317008) (lf 1515669) (lf 1515669)) (node (lf 141300197695649) (lf 9371900858127027437632) (lf 141300197695649) (lf 141300197695649)) (node (lf 6778560549) (lf 15570108464) (lf 6778560549) (lf 6778560549)) (lf 3359031)) (node (node (lf 99517145063557) (lf 1008898681950502940) (lf 99517145063557) (lf 99517145063557)) (node (lf 15772278987) (lf 1044957720237375526) (lf 15772278987) (lf 15772278987)) (lf 16980484325) (lf 3359091))) (node (node (node (lf 900812294115606660) (lf 918841536971112478) (lf 900812294115606660) (lf 900812294115606660)) (node (lf 16040583311) (lf 9298059819944828796958) (lf 16040583311) (lf 16040583311)) (node (lf 2023635) (lf 101164599672846) (lf 2023635) (lf 2023635)) (lf 8523849851)) (node (node (lf 1225023080250851340) (lf 1135012670153392192) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 4362543145) (lf 8265060173910305767468) (lf 4362543145) (lf 4362543145)) (node (lf 794719) (lf 140748494602276) (lf 794719) (lf 794719)) (lf 3293455)) (node (node (lf 10478164980977407000588) (lf 7379472327789397770256) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 97926681079912863791333380) (lf 9298113889528636407886) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7449927719) (lf 12348686392) (lf 7449927719) (lf 7449927719)) (lf 3408201)) (node (node (lf 1384489) (lf 954862082686615580) (lf 1384489) (lf 1384489)) (node (lf 130306960629957) (lf 14161576004) (lf 130306960629957) (lf 130306960629957)) (lf 16040943823) (lf 3441021))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3383707) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 57727649128487) (lf 918839882200645660) (lf 57727649128487) (lf 57727649128487)) (node (lf 990904631520952460) (lf 15571083368) (lf 990904631520952460) (lf 990904631520952460)) (lf 17114718415)) (node (node (lf 10403029131) (lf 1008895937332641822) (lf 10403029131) (lf 10403029131)) (node (lf 130854635749518) (lf 9371864810638310735902) (lf 130854635749518) (lf 130854635749518)) (node (lf 1630359) (lf 134149948997646) (lf 1630359) (lf 1630359)) (lf 17114833147)) (node (node (lf 88520417992845) (lf 1144021520621748288) (lf 88520417992845) (lf 88520417992845)) (node (lf 4362543145) (lf 8265096202707324796972) (lf 4362543145) (lf 4362543145)) (node (lf 1827023) (lf 8560118002699601379364) (lf 1827023) (lf 1827023)) (lf 3277077)) (node (node (lf 1302559) (lf 7379508356586416799760) (lf 1302559) (lf 1302559)) (node (lf 125908377247941) (lf 9371954912317672259668) (lf 125908377247941) (lf 125908377247941)) (node (lf 15638257831) (lf 855785089639366712) (lf 15638257831) (lf 15638257831)) (lf 3457357))) (node (node (node (lf 2483134469) (lf 918841536031588368) (lf 2483134469) (lf 2483134469)) (node (lf 1400875) (lf 1144026463994478620) (lf 1400875) (lf 1400875)) (node (lf 1071978770998050958) (lf 87970325856268) (lf 1071978770998050958) (lf 1071978770998050958)) (lf 1990771)) (node (node (lf 80999653353768227677749252) (lf 1008913530189774888) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 31339638579237) (lf 9297933724652820332584) (lf 31339638579237) (lf 31339638579237)) (node (lf 761931) (lf 90170691289124) (lf 761931) (lf 761931)) (lf 141304224768237)) (node (node (lf 10182836931262867980292) (lf 1144027568137027662) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 137450900242586) (lf 8265060178308352278580) (lf 137450900242586) (lf 137450900242586)) (node (lf 942181) (lf 1044926379994775590) (lf 942181) (lf 942181)) (lf 3227941)) (node (node (lf 10805829777) (lf 8265060158517142978576) (lf 10805829777) (lf 10805829777)) (node (lf 15503794375) (lf 950350790772703252) (lf 15503794375) (lf 15503794375)) (node (lf 15638241481) (lf 130857722298476) (lf 15638241481) (lf 15638241481)) (lf 3359067))) (node (node (node (lf 2617368583) (lf 98966985670684) (lf 2617368583) (lf 2617368583)) (node (lf 24741897609229) (lf 7822176178857304195102) (lf 24741897609229) (lf 24741897609229)) (node (lf 1728707) (lf 76971183046668) (lf 1728707) (lf 1728707)) (lf 7852564565)) (node (node (lf 1171471) (lf 1144021519279570988) (lf 1171471) (lf 1171471)) (node (lf 134702322573477) (lf 9371846801737359360040) (lf 134702322573477) (lf 134702322573477)) (node (lf 2056415) (lf 1071957877122252856) (lf 2056415) (lf 2056415)) (lf 9445881521099734106334)) (node (node (lf 1237127) (lf 900799095143366672) (lf 1237127) (lf 1237127)) (node (lf 17114325151) (lf 7600977398250670227520) (lf 17114325151) (lf 17114325151)) (node (lf 1990819) (lf 134151828045866) (lf 1990819) (lf 1990819)) (lf 3211569)) (node (node (lf 1368227) (lf 954849988058529820) (lf 1368227) (lf 1368227)) (node (lf 15638012101) (lf 14161313828) (lf 15638012101) (lf 15638012101)) (lf 9224444023324234301610) (lf 3211625))) (node (node (node (lf 1646727) (lf 139651063988252) (lf 1646727) (lf 1646727)) (node (lf 129753983303820) (lf 9297969747952281223198) (lf 129753983303820) (lf 129753983303820)) (node (lf 9003002017000365523092) (lf 1044912086343876620) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 17114783987)) (node (node (lf 13892706443) (lf 918839888039215168) (lf 13892706443) (lf 13892706443)) (node (lf 4228276263) (lf 7600923344060025405484) (lf 4228276263) (lf 4228276263)) (node (lf 6241820701) (lf 91270471270436) (lf 6241820701) (lf 6241820701)) (lf 3227907)) (node (node (lf 972878685320429716) (lf 6346436645261274316816) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 140750441873568) (lf 9298113886230101524552) (lf 140750441873568) (lf 140750441873568)) (node (lf 16443613413) (lf 107757508788272) (lf 16443613413) (lf 16443613413)) (lf 3408193)) (node (node (lf 6641602578041397330052) (lf 900814488306286620) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 59928820162629) (lf 679984) (lf 59928820162629) (lf 59928820162629)) (lf 15906480301) (lf 3408249)))) (node (node (node (node (lf 1335429) (lf 3506559) (lf 1335429) (lf 1335429)) (node (lf 57728185999397) (lf 1135012667535654940) (lf 57728185999397) (lf 57728185999397)) (node (lf 1062970472097415308) (lf 16376291444) (lf 1062970472097415308) (lf 1062970472097415308)) (lf 17114718439)) (node (node (lf 11476787339) (lf 1134996726899245086) (lf 11476787339) (lf 11476787339)) (node (lf 35737416572945) (lf 8265096195010743402526) (lf 35737416572945) (lf 35737416572945)) (node (lf 6510288981) (lf 738671708118220820) (lf 6510288981) (lf 6510288981)) (lf 17114816755)) (node (node (lf 3422724115) (lf 1008916280780783688) (lf 3422724115) (lf 3422724115)) (node (lf 12953526441) (lf 9371954890327439704108) (lf 12953526441) (lf 12953526441)) (node (lf 12986944728738600517712) (lf 11006509092) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3440925)) (node (node (lf 10551960982613777399822) (lf 9297969740255699828752) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 7822338331541218279556) (lf 116009215295500) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16577781927) (lf 1098979471933440056) (lf 16577781927) (lf 16577781927)) (lf 3408207))) (node (node (node (lf 4630814725) (lf 954842291477438480) (lf 4630814725) (lf 4630814725)) (node (lf 1417387) (lf 1144027563506122780) (lf 1417387) (lf 1417387)) (node (lf 53331750412365) (lf 1098966279404814348) (lf 53331750412365) (lf 53331750412365)) (lf 16577896691)) (node (node (lf 112709673787531) (lf 864785690750451747) (lf 112709673787531) (lf 112709673787531)) (node (lf 64324987412517) (lf 8264952085320225423400) (lf 64324987412517) (lf 64324987412517)) (node (lf 1007699) (lf 11409817642) (lf 1007699) (lf 1007699)) (lf 9445872513900345131228)) (node (node (lf 117110136283283) (lf 1135030264486920288) (lf 117110136283283) (lf 117110136283283)) (node (lf 8523358271) (lf 9371873829932193398836) (lf 8523358271) (lf 8523358271)) (node (lf 1892581) (lf 8560118003799113007142) (lf 1892581) (lf 1892581)) (lf 3227943)) (node (node (lf 123705863954577) (lf 9298113855443775946768) (lf 123705863954577) (lf 123705863954577)) (node (lf 8486430125394151096454) (lf 122606687879206) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7449976939) (lf 140750642348100) (lf 7449976939) (lf 7449976939)) (lf 3408225))) (node (node (node (lf 1237127) (lf 109962102112284) (lf 1237127) (lf 1237127)) (node (lf 59926672416805) (lf 6641602572536254922782) (lf 59926672416805) (lf 59926672416805)) (node (lf 51132995510293) (lf 828739302619283468) (lf 51132995510293) (lf 51132995510293)) (lf 139104664576181)) (node (node (lf 43432789811215) (lf 927848737702264884) (lf 43432789811215) (lf 43432789811215)) (node (lf 134702591025301) (lf 9298113868637915480104) (lf 134702591025301) (lf 134702591025301)) (node (lf 1728667) (lf 1310800) (lf 1728667) (lf 1728667)) (lf 9408965512754617893054)) (node (node (lf 1237141) (lf 1008885487810871312) (lf 1237141) (lf 1237141)) (node (lf 175926223028280) (lf 9371864829330008408128) (lf 175926223028280) (lf 175926223028280)) (node (lf 7852597349) (lf 855785088431358000) (lf 7852597349) (lf 7852597349)) (lf 3195187)) (node (node (lf 88253503491431971867082756) (lf 774711497837576220) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 7181279307) (lf 1044957720103157796) (lf 7181279307) (lf 7181279307)) (lf 13429720636300764741676) (lf 3195245))) (node (node (node (lf 1384581) (lf 774706001822973982) (lf 1384581) (lf 1384581)) (node (lf 16040419495) (lf 7600923336363444011038) (lf 16040419495) (lf 16040419495)) (node (lf 12617996333166321254422) (lf 1153051256375050252) (lf 12617996333166321254422) (lf 12617996333166321254422)) (lf 7047159865)) (node (node (lf 7600770206283894702214) (lf 954868685058244672) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 1396146674166186006) (lf 9371810775139363586092) (lf 1396146674166186006) (lf 1396146674166186006)) (node (lf 15101305045) (lf 93469494558756) (lf 15101305045) (lf 15101305045)) (lf 3293443)) (node (node (lf 2080595979) (lf 7600815242275805528080) (lf 2080595979) (lf 2080595979)) (node (lf 1614019) (lf 8265096220299510841420) (lf 1614019) (lf 1614019)) (node (lf 16443547813) (lf 101167015591986) (lf 16443547813) (lf 16443547813)) (lf 3522881)) (node (node (lf 8412526040113556504708) (lf 1008900880973791260) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 100344827939109294114947140) (lf 17181696048) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 9298226494919463764140) (lf 3506553)))) (node (node (node (node (lf 1597575) (lf 878288798419763216) (lf 1597575) (lf 1597575)) (node (lf 128104447402149) (lf 954873077803057180) (lf 128104447402149) (lf 128104447402149)) (node (lf 100948774286038799349235726) (lf 720654015100207116) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 17248936169)) (node (node (lf 7453250302387237781643) (lf 1144003926154002462) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1466419) (lf 9371954882630858309662) (lf 1466419) (lf 1466419)) (node (lf 794713) (lf 801722102901522452) (lf 794713) (lf 794713)) (lf 2056427)) (node (node (lf 12013756563) (lf 954875282128011340) (lf 12013756563) (lf 12013756563)) (node (lf 12819194011) (lf 7600923348458071916596) (lf 12819194011) (lf 12819194011)) (node (lf 141302345474209) (lf 17181212708) (lf 141302345474209) (lf 141302345474209)) (lf 3359007)) (node (node (lf 88521357615247) (lf 7600923328666862616592) (lf 88521357615247) (lf 88521357615247)) (node (lf 1630279) (lf 882782498349154316) (lf 1630279) (lf 1630279)) (node (lf 7047274569) (lf 17181425726) (lf 7047274569) (lf 7047274569)) (lf 3391829))) (node (node (node (lf 1613957) (lf 1144003925214478352) (lf 1613957) (lf 1613957)) (node (lf 15772000427) (lf 1135030259721961500) (lf 15772000427) (lf 15772000427)) (node (lf 53331750412305) (lf 738667310071709708) (lf 53331750412305) (lf 53331750412305)) (lf 16846315699)) (node (node (lf 112711552868493) (lf 918841537910636588) (lf 112711552868493) (lf 112711552868493)) (node (lf 64325255864341) (lf 7527136365566029725736) (lf 64325255864341) (lf 64325255864341)) (node (lf 1007643) (lf 134151156957232) (lf 1007643) (lf 1007643)) (lf 1139548161054703836)) (node (node (lf 117110136283269) (lf 1144052854756982908) (lf 117110136283269) (lf 117110136283269)) (node (lf 12953575583) (lf 9371954894725486215220) (lf 12953575583) (lf 12953575583)) (node (lf 1876131) (lf 1044926379995037734) (lf 1876131) (lf 1876131)) (lf 3162411)) (node (node (lf 15101075617) (lf 9372080975723843518480) (lf 15101075617) (lf 15101075617)) (node (lf 57729796874309) (lf 1826976) (lf 57729796874309) (lf 57729796874309)) (lf 16040960235) (lf 3514795))) (node (node (node (lf 11208351879) (lf 113262784528412) (lf 11208351879) (lf 11208351879)) (node (lf 11068532859376786243596) (lf 7600833264370896437278) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 102762974726248130400632852) (lf 9395896332) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 139104664330421)) (node (node (lf 9731956875) (lf 1135006070465912884) (lf 9731956875) (lf 9731956875)) (node (lf 1098979476296319124) (lf 7084360466799689891884) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 9224371956932425629850) (lf 16375873652) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 17249067233)) (node (node (lf 1515671) (lf 6346391609265000529936) (lf 1515671) (lf 1515671)) (node (lf 106115691389089) (lf 9371873836529263165504) (lf 106115691389089) (lf 106115691389089)) (node (lf 7315693637) (lf 12751192112) (lf 7315693637) (lf 7315693637)) (lf 3424565)) (node (node (lf 99517413531813) (lf 918826688060915740) (lf 99517413531813) (lf 99517413531813)) (node (lf 13893214411) (lf 1004403883113906214) (lf 13893214411) (lf 13893214411)) (lf 15906726061) (lf 3244399))) (node (node (node (lf 1646737) (lf 864780749256523806) (lf 1646737) (lf 1646737)) (node (lf 12819161231) (lf 9371810767442782191646) (lf 12819161231) (lf 12819161231)) (node (lf 2023641) (lf 87970460336142) (lf 2023641) (lf 2023641)) (lf 206715166064696)) (node (node (lf 44533509398543) (lf 1008911876090257472) (lf 44533509398543) (lf 44533509398543)) (node (lf 4362543157) (lf 9298059827641410191404) (lf 4362543157) (lf 4362543157)) (node (lf 16980353237) (lf 90165322580004) (lf 16980353237) (lf 16980353237)) (lf 3293453)) (node (node (lf 1269907) (lf 9371702673355143708688) (lf 1269907) (lf 1269907)) (node (lf 46734412161093) (lf 9371954907919625748556) (lf 46734412161093) (lf 46734412161093)) (node (lf 7047274567) (lf 17181327410) (lf 7047274567) (lf 7047274567)) (lf 3293509)) (node (node (lf 15503532199) (lf 900818886352863260) (lf 15503532199) (lf 15503532199)) (node (lf 130305886871749) (lf 1044957721445335096) (lf 130305886871749) (lf 130305886871749)) (lf 1648386740300103782) (lf 3375485)))) (node (node (node (node (lf 1335443) (lf 864770297587589136) (lf 1335443) (lf 1335443)) (node (lf 128105521160357) (lf 927853678659469340) (lf 128105521160357) (lf 128105521160357)) (node (lf 131405532717199) (lf 1152999579327774732) (lf 131405532717199) (lf 131405532717199)) (lf 15973843176)) (node (node (lf 24740957921293) (lf 900827139132686376) (lf 24740957921293) (lf 24740957921293)) (node (lf 133602810945683) (lf 7527046293573482151976) (lf 133602810945683) (lf 133602810945683)) (node (lf 1777877) (lf 129752305074196) (lf 1777877) (lf 1777877)) (lf 1711436586065756252)) (node (node (lf 46731190509587) (lf 1144026468625399884) (lf 46731190509587) (lf 46731190509587)) (node (lf 104465551409306) (lf 9371810779537410097204) (lf 104465551409306) (lf 104465551409306)) (node (lf 9445746397716005191840) (lf 1153051257985663012) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 3490079)) (node (node (lf 8191210140627843104918) (lf 9371810759746200797200) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 6912860231) (lf 950349690858405902) (lf 6912860231) (lf 6912860231)) (node (lf 13282128667113555558440) (lf 16375513168) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3539285))) (node (node (node (lf 11074183301) (lf 92369915805724) (lf 11074183301) (lf 11074183301)) (node (lf 1417261) (lf 6641584558137745408030) (lf 1417261) (lf 1417261)) (node (lf 53331750363153) (lf 93467883945996) (lf 53331750363153) (lf 53331750363153)) (lf 7852679253)) (node (node (lf 7527046280383705464964) (lf 1008913530458210348) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 101716973740197) (lf 9298023796645367906344) (lf 101716973740197) (lf 101716973740197)) (node (lf 1810635) (lf 882806692772347960) (lf 1810635) (lf 1810635)) (lf 1720444884831944766)) (node (node (lf 253975) (lf 756683904920027152) (lf 253975) (lf 253975)) (node (lf 140200686117023) (lf 7822320312737077985344) (lf 140200686117023) (lf 140200686117023)) (node (lf 1892515) (lf 107763548586026) (lf 1892515) (lf 1892515)) (lf 3326251)) (node (node (lf 319523) (lf 864777994168942620) (lf 319523) (lf 319523)) (node (lf 12101532535098593321030) (lf 950350791846445092) (lf 12101532535098593321030) (lf 12101532535098593321030)) (lf 16846282987) (lf 3228003))) (node (node (node (lf 1187975) (lf 123158389325852) (lf 1187975) (lf 1187975)) (node (lf 130303739076749) (lf 9371720695450234617886) (lf 130303739076749) (lf 130303739076749)) (node (lf 9003002018649834406084) (lf 17181016076) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 1135041812513849524)) (node (node (lf 10671497359) (lf 900825483422728227) (lf 10671497359) (lf 10671497359)) (node (lf 3825623079) (lf 9297969755648862617644) (lf 3825623079) (lf 3825623079)) (node (lf 8389402717) (lf 140753058922600) (lf 8389402717) (lf 8389402717)) (lf 17249050817)) (node (node (lf 1515681) (lf 7822131135164449013776) (lf 1515681) (lf 1515681)) (node (lf 106115624272032) (lf 9298167925027583557696) (lf 106115624272032) (lf 106115624272032)) (node (lf 15906709733) (lf 15838576688) (lf 15906709733) (lf 15906709733)) (lf 3424567)) (node (node (lf 125906229469349) (lf 1134999473395925020) (lf 125906229469349) (lf 125906229469349)) (node (lf 13893197963) (lf 140752454991910) (lf 13893197963) (lf 13893197963)) (lf 15906676941) (lf 3391859))) (node (node (node (lf 1006739467) (lf 927848736225869854) (lf 1006739467) (lf 1006739467)) (node (lf 104465014505614) (lf 9371846796239801221150) (lf 104465014505614) (lf 104465014505614)) (node (lf 1728663) (lf 828740402130911246) (lf 1728663) (lf 1728663)) (lf 8389615731)) (node (node (lf 10035389090457605750796) (lf 1135014321366990912) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 532537) (lf 9298077842039919706156) (lf 532537) (lf 532537)) (node (lf 778319) (lf 97867541135396) (lf 778319) (lf 778319)) (lf 3375377)) (node (node (lf 1279072873654468628) (lf 8264916043329066860560) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 97926681115943859833552900) (lf 9371900865823608832078) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 6912794663) (lf 127555697705016) (lf 6912794663) (lf 6912794663)) (lf 3424585)) (node (node (lf 26940786663461) (lf 1008905279020367900) (lf 26940786663461) (lf 26940786663461)) (node (lf 121509793800333) (lf 14966882372) (lf 121509793800333) (lf 121509793800333)) (lf 1958123) (lf 3473789))))) (node (node (node (node (node (lf 1106053) (lf 3408255) (lf 1106053) (lf 1106053)) (node (lf 57728185999399) (lf 927847081589604380) (lf 57728185999399) (lf 57728185999399)) (node (lf 1062962225558880396) (lf 15839420524) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 2089199)) (node (node (lf 11476770955) (lf 1008893184392585246) (lf 11476770955) (lf 11476770955)) (node (lf 35737416605737) (lf 7822347315643144585246) (lf 35737416605737) (lf 35737416605737)) (node (lf 2023575) (lf 1098956382189256718) (lf 2023575) (lf 2023575)) (lf 16980599027)) (node (node (lf 10805715087) (lf 918844288233209928) (lf 10805715087) (lf 10805715087)) (node (lf 106115288703145) (lf 9298113870836938735660) (lf 106115288703145) (lf 106115288703145)) (node (lf 2089183) (lf 1153022670682914852) (lf 2089183) (lf 2089183)) (lf 3326229)) (node (node (lf 34636696870935) (lf 7527082309176361648144) (lf 34636696870935) (lf 34636696870935)) (node (lf 117111747289221) (lf 9372081013107238862932) (lf 117111747289221) (lf 117111747289221)) (node (lf 16577847527) (lf 1153025970560024632) (lf 16577847527) (lf 16577847527)) (lf 3490125))) (node (node (node (lf 4630618117) (lf 927848735286345744) (lf 4630618117) (lf 4630618117)) (node (lf 1342096881098178570) (lf 954876376337989660) (lf 1342096881098178570) (lf 1342096881098178570)) (node (lf 1071978770998018190) (lf 10738565132) (lf 1071978770998018190) (lf 1071978770998018190)) (lf 7852679219)) (node (node (lf 81000834017446539126980612) (lf 1134999473396146216) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 31339638579221) (lf 9371720700947792756776) (lf 31339638579221) (lf 31339638579221)) (node (lf 1007709) (lf 11007164452) (lf 1007709) (lf 1007709)) (lf 141304224719085)) (node (node (lf 10182981059645083369476) (lf 1008922877850550356) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 1126004372394033306) (lf 9298077846437966217268) (lf 1126004372394033306) (lf 1126004372394033306)) (node (lf 942187) (lf 140748628820006) (lf 942187) (lf 942187)) (lf 3309861)) (node (node (lf 12953329823) (lf 9371864802941729341456) (lf 12953329823) (lf 12953329823)) (node (lf 13490512007) (lf 14161182740) (lf 13490512007) (lf 13490512007)) (node (lf 15638241449) (lf 134156257230956) (lf 15638241449) (lf 15638241449)) (lf 3391835))) (node (node (node (lf 4764852231) (lf 107214463729692) (lf 4764852231) (lf 4764852231)) (node (lf 59926403964965) (lf 8264898036627138740254) (lf 59926403964965) (lf 59926403964965)) (node (lf 1990867) (lf 140746883989516) (lf 1990867) (lf 1990867)) (lf 7852433461)) (node (node (lf 43431850270731) (lf 864790095440904244) (lf 43431850270731) (lf 43431850270731)) (node (lf 134702322573461) (lf 7822338313941447966760) (lf 134702322573461) (lf 134702322573461)) (node (lf 1826971) (lf 140749837697080) (lf 1826971) (lf 1826971)) (lf 9445881521099733975230)) (node (node (lf 10671546515) (lf 918813493921284112) (lf 10671546515) (lf 10671546515)) (node (lf 1581121) (lf 7822338327135587500096) (lf 1581121) (lf 1581121)) (node (lf 1597603) (lf 17181261866) (lf 1597603) (lf 1597603)) (lf 3244337)) (node (node (lf 1400995) (lf 1008893184392282140) (lf 1400995) (lf 1400995)) (node (lf 1044953874296258756) (lf 14966620196) (lf 1044953874296258756) (lf 1044953874296258756)) (lf 1941613) (lf 3309929))) (node (node (node (lf 13490266247) (lf 878294296917508126) (lf 13490266247) (lf 13490266247)) (node (lf 129753983254668) (lf 9371756724247253647390) (lf 129753983254668) (lf 129753983254668)) (node (lf 729159) (lf 1062926485121794060) (lf 729159) (lf 729159)) (lf 17114783975)) (node (node (lf 10671480967) (lf 918841539252813888) (lf 10671480967) (lf 10671480967)) (node (lf 4228177943) (lf 7822284272944942678060) (lf 4228177943) (lf 4228177943)) (node (lf 8389369933) (lf 747687703466000420) (lf 8389369933) (lf 8389369933)) (lf 3252619)) (node (node (lf 1269787) (lf 6641584550441164013584) (lf 1269787) (lf 1269787)) (node (lf 1597507) (lf 9371900862525073948744) (lf 1597507) (lf 1597507)) (node (lf 15906676933) (lf 127550328799280) (lf 15906676933) (lf 15906676933)) (lf 3440961)) (node (node (lf 8412526040113757855906) (lf 918828887084204060) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 44535388872717) (lf 1728560) (lf 44535388872717) (lf 44535388872717)) (lf 139104127590573) (lf 3424633)))) (node (node (node (node (lf 1597573) (lf 3539327) (lf 1597573) (lf 1597573)) (node (lf 57728186064937) (lf 1144019866924613660) (lf 57728186064937) (lf 57728186064937)) (node (lf 1695823) (lf 2097363) (lf 1695823) (lf 1695823)) (lf 17114718415)) (node (node (lf 13624270987) (lf 1134993975838007326) (lf 13624270987) (lf 13624270987)) (node (lf 11215908654132547092496) (lf 9298113863140357341214) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 5973385289) (lf 93468420816916) (lf 5973385289) (lf 5973385289)) (lf 17114816747)) (node (node (lf 3422740499) (lf 1135017070347386952) (lf 3422740499) (lf 3422740499)) (node (lf 105565532881064) (lf 9372080991117006307372) (lf 105565532881064) (lf 105565532881064)) (node (lf 1585320401457348696) (lf 127554355527716) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3473693)) (node (node (lf 10551960982613777367054) (lf 9371756716550672252944) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 8412634141899923931268) (lf 9395920908) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15503777959) (lf 140749837041720) (lf 15503777959) (lf 15503777959)) (lf 3440975))) (node (node (node (lf 1155205) (lf 954870333050617872) (lf 1155205) (lf 1155205)) (node (lf 11611234443) (lf 1008922871206674460) (lf 11611234443) (lf 11611234443)) (node (lf 44535523155985) (lf 140748226920460) (lf 44535523155985) (lf 44535523155985)) (lf 16846332147)) (node (node (lf 112711552835723) (lf 864785697394393132) (lf 112711552835723) (lf 112711552835723)) (node (lf 64324987412501) (lf 9297969753449839362088) (lf 64324987412501) (lf 64324987412501)) (node (lf 679963) (lf 101165807632432) (lf 679963) (lf 679963)) (lf 1153060609606975724)) (node (node (lf 12147925125) (lf 1144037461594194016) (lf 12147925125) (lf 12147925125)) (node (lf 69823350956063) (lf 9298113875234985246772) (lf 69823350956063) (lf 69823350956063)) (node (lf 1925349) (lf 1153022670817132582) (lf 1925349) (lf 1925349)) (lf 3309863)) (node (node (lf 123708011454623) (lf 9371900831738748370960) (lf 123708011454623) (lf 123708011454623)) (node (lf 1646665) (lf 14161281072) (lf 1646665) (lf 1646665)) (lf 7315742763) (lf 3440993))) (node (node (node (lf 1368199) (lf 109964249595932) (lf 1368199) (lf 1368199)) (node (lf 59926672416781) (lf 7084324430306089467934) (lf 59926672416781) (lf 59926672416781)) (node (lf 64327135043605) (lf 1153022669072302092) (lf 64327135043605) (lf 64327135043605)) (lf 134706483601589)) (node (node (lf 9961376916589078724614) (lf 954870335466537012) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 134702322458773) (lf 9298167911833444024360) (lf 134702322458773) (lf 134702322458773)) (node (lf 2056395) (lf 15570567272) (lf 2056395) (lf 2056395)) (lf 17249067261)) (node (node (lf 12416376981) (lf 1134986279256293392) (lf 12416376981) (lf 12416376981)) (node (lf 175926223028272) (lf 7822347334334842257472) (lf 175926223028272) (lf 175926223028272)) (node (lf 7047258181) (lf 101160438923312) (lf 7047258181) (lf 7047258181)) (lf 3227955)) (node (node (lf 88255274414894044227608610) (lf 810740295393411100) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 5167996939) (lf 140751649669156) (lf 5167996939) (lf 5167996939)) (lf 13429788191944845393964) (lf 3244397))) (node (node (node (lf 1646725) (lf 878296495940796446) (lf 1646725) (lf 1646725)) (node (lf 12819193999) (lf 7822284265248361283614) (lf 12819193999) (lf 12819193999)) (node (lf 1777875) (lf 1153055654421626892) (lf 1777875) (lf 1777875)) (lf 206715971502168)) (node (node (lf 1187857) (lf 954870336271843392) (lf 1187857) (lf 1187857)) (node (lf 1396149973103722518) (lf 7527172396562072010796) (lf 1396149973103722518) (lf 1396149973103722518)) (node (lf 15101305037) (lf 828752495148138532) (lf 15101305037) (lf 15101305037)) (lf 3350935)) (node (node (lf 10671579283) (lf 7822176171160722800656) (lf 10671579283) (lf 10671579283)) (node (lf 1630403) (lf 9298113888429124780108) (lf 1630403) (lf 1630403)) (node (lf 15369543845) (lf 828760193340211250) (lf 15369543845) (lf 15369543845)) (lf 3547567)) (node (node (lf 1368103) (lf 1135001672419213340) (lf 1368103) (lf 1368103)) (node (lf 100344237589254090412032012) (lf 14161428530) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 1957999) (lf 3539321)))) (node (node (node (node (lf 1204363) (lf 756694357259911184) (lf 1204363) (lf 1204363)) (node (lf 12416524455) (lf 1008916274136809500) (lf 12416524455) (lf 12416524455)) (node (lf 100949364644900102929465358) (lf 6789041407241773760524) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 17248919785)) (node (node (lf 1155085) (lf 1144001175226966046) (lf 1155085) (lf 1155085)) (node (lf 11289920812058490978322) (lf 9372080983420424912926) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 729161) (lf 101165002326036) (lf 729161) (lf 729161)) (lf 2072701)) (node (node (lf 7748434236364146507923) (lf 954875284275494988) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16845889707) (lf 7822284277342989189172) (lf 16845889707) (lf 16845889707)) (node (lf 141302345441441) (lf 8707718976887310499876) (lf 141302345441441) (lf 141302345441441)) (lf 3408159)) (node (node (lf 105014166282395) (lf 7822284257551779889168) (lf 105014166282395) (lf 105014166282395)) (node (lf 5302198343) (lf 1004410478438940684) (lf 5302198343) (lf 5302198343)) (node (lf 7047274537) (lf 13153992772) (lf 7047274537) (lf 7047274537)) (lf 3424597))) (node (node (node (lf 10000375941) (lf 1144021517400522768) (lf 10000375941) (lf 10000375941)) (node (lf 1400971) (lf 1144037459110920220) (lf 1400971) (lf 1400971)) (node (lf 53331750395977) (lf 9002749775282748817420) (lf 53331750395977) (lf 53331750395977)) (lf 9224480056519836713138)) (node (node (lf 112711552835717) (lf 927848737165393964) (lf 112711552835717) (lf 112711552835717)) (node (lf 64324987297813) (lf 7600923341861002149928) (lf 64324987297813) (lf 64324987297813)) (node (lf 104576584825608356753915930) (lf 11946688562) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 1153060609204256988)) (node (node (lf 954862087049461892) (lf 1144052852273938499) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 17114341567) (lf 9372080995515052818484) (lf 17114341567) (lf 17114341567)) (node (lf 1925351) (lf 11408900138) (lf 1925351) (lf 1925351)) (lf 3195179)) (node (node (lf 123708011454609) (lf 756691601501437980) (lf 123708011454609) (lf 123708011454609)) (node (lf 99135754527527676485877828) (lf 127558315409512) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 16846266603) (lf 3539297))) (node (node (node (lf 13355835527) (lf 116559171977244) (lf 13355835527) (lf 13355835527)) (node (lf 95119232770189) (lf 7822194193255813709854) (lf 95119232770189) (lf 95119232770189)) (node (lf 134704738771093) (lf 127552744914956) (lf 134704738771093) (lf 134704738771093)) (lf 134705544077493)) (node (node (lf 87420906365063) (lf 1135014320561684532) (lf 87420906365063) (lf 87420906365063)) (node (lf 1098977826827436180) (lf 7379508371979579588652) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1810525) (lf 2097312) (lf 1810525) (lf 1810525)) (lf 17249067201)) (node (node (lf 1319061) (lf 6641539514444890226704) (lf 1319061) (lf 1319061)) (node (lf 141300197744825) (lf 8265096213702441074752) (lf 141300197744825) (lf 141300197744825)) (node (lf 7852564549) (lf 13153894448) (lf 7852564549) (lf 7852564549)) (lf 3506485)) (node (node (lf 95119098552453) (lf 927833887449874460) (lf 95119098552453) (lf 95119098552453)) (node (lf 15772262603) (lf 14161330214) (lf 15772262603) (lf 15772262603)) (lf 139104127639725) (lf 3285391))) (node (node (node (lf 13490266257) (lf 878307491057238046) (lf 13490266257) (lf 13490266257)) (node (lf 16040583335) (lf 7822320294045380313118) (lf 16040583335) (lf 16040583335)) (node (lf 1777815) (lf 828740400520232974) (lf 1777815) (lf 1777815)) (lf 1693417238545760312)) (node (node (lf 44533509398541) (lf 1008913531800387648) (lf 44533509398541) (lf 44533509398541)) (node (lf 3825639465) (lf 9371846803936382615596) (lf 3825639465) (lf 3825639465)) (node (lf 16980353229) (lf 1044925280483147812) (lf 16980353229) (lf 16980353229)) (lf 3326221)) (node (node (lf 1269899) (lf 6641602564839673528336) (lf 1269899) (lf 1269899)) (node (lf 55531042054213) (lf 9372081008709192351820) (lf 55531042054213) (lf 55531042054213)) (node (lf 7047274535) (lf 104465953177656) (lf 7047274535) (lf 7047274535)) (lf 3293511)) (node (node (lf 15503515783) (lf 918833285130780700) (lf 15503515783) (lf 15503515783)) (node (lf 112713566560397) (lf 14161526846) (lf 112713566560397) (lf 112713566560397)) (lf 1648386740300103758) (lf 3391869)))) (node (node (node (node (lf 1597587) (lf 864780748316999696) (lf 1597587) (lf 1597587)) (node (lf 15637749925) (lf 954875276826345500) (lf 15637749925) (lf 15637749925)) (node (lf 131405532684431) (lf 81373255860236) (lf 131405532684431) (lf 131405532684431)) (lf 17181819116)) (node (node (lf 42333143965709) (lf 927848736896958504) (lf 42333143965709) (lf 42333143965709)) (node (lf 16308920467) (lf 7600833269868454576168) (lf 16308920467) (lf 16308920467)) (node (lf 15101272265) (lf 134150351650836) (lf 15101272265) (lf 15101272265)) (lf 1711436586065690716)) (node (node (lf 29139004465157) (lf 954876383787122766) (lf 29139004465157) (lf 29139004465157)) (node (lf 137451705614506) (lf 9298059832039456702516) (lf 137451705614506) (lf 137451705614506)) (node (lf 1153045214564941984) (lf 828753594659766310) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3522847)) (node (node (lf 8191210140627843104910) (lf 7822320286348798918672) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 5302181895) (lf 14161133582) (lf 5302181895) (lf 5302181895)) (node (lf 15638257865) (lf 2097232) (lf 15638257865) (lf 15638257865)) (lf 3359063))) (node (node (node (lf 13221666949) (lf 107213658325020) (lf 13221666949) (lf 13221666949)) (node (lf 26941055131685) (lf 7084306415907579953182) (lf 26941055131685) (lf 26941055131685)) (node (lf 696403) (lf 828739301008605196) (lf 696403) (lf 696403)) (lf 8389566565)) (node (node (lf 918828891648401546) (lf 1135001675037114412) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 101716973740181) (lf 9371810772940340330536) (lf 101716973740181) (lf 101716973740181)) (node (lf 2056413) (lf 101165807829048) (lf 2056413) (lf 2056413)) (lf 1720444884026638398)) (node (node (lf 188423) (lf 774698303697944592) (lf 188423) (lf 188423)) (node (lf 1564831) (lf 8265042170506912530496) (lf 1564831) (lf 1564831)) (node (lf 1990891) (lf 11409162282) (lf 1990891) (lf 1990891)) (lf 3391789)) (node (node (lf 352291) (lf 900806791724777500) (lf 352291) (lf 352291)) (node (lf 12101532535098593321028) (lf 1004393987374891044) (lf 12101532535098593321028) (lf 12101532535098593321028)) (lf 16040943819) (lf 3260771))) (node (node (node (lf 11342585991) (lf 138549404860444) (lf 11342585991) (lf 11342585991)) (node (lf 95119165653132) (lf 7084360459103108497438) (lf 95119165653132) (lf 95119165653132)) (node (lf 8117540287063797563540) (lf 8707718963693170966540) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 1103514964915290292)) (node (node (lf 113810124972175) (lf 900825489529700416) (lf 113810124972175) (lf 113810124972175)) (node (lf 3825623063) (lf 9371756731943835041836) (lf 3825623063) (lf 3825623063)) (node (lf 6510321693) (lf 140753864228980) (lf 6510321693) (lf 6510321693)) (lf 141304224555201)) (node (node (lf 1777825) (lf 8264852992934283558928) (lf 1777825) (lf 1777825)) (node (lf 140750441922744) (lf 9371954901322555981888) (lf 140750441922744) (lf 140750441922744)) (node (lf 16443580645) (lf 16375513136) (lf 16443580645) (lf 16443580645)) (lf 3506487)) (node (node (lf 99517413499013) (lf 1144006672784883740) (lf 99517413499013) (lf 99517413499013)) (node (lf 8634004080183119200394) (lf 14161362986) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 15906676909) (lf 3424627))) (node (node (node (lf 2885787659) (lf 954852741804097566) (lf 2885787659) (lf 2885787659)) (node (lf 130854635782310) (lf 7822338308443889827870) (lf 130854635782310) (lf 130854635782310)) (node (lf 1827015) (lf 1153022669206519822) (lf 1827015) (lf 1827015)) (lf 8389615723)) (node (node (lf 1225023082331250702) (lf 1144019866924613667) (lf 1225023082331250702) (lf 1225023082331250702)) (node (lf 466985) (lf 9371864818334892130348) (lf 466985) (lf 466985)) (node (lf 1040479) (lf 801730898994544676) (lf 1040479) (lf 1040479)) (lf 3440913)) (node (node (lf 1279072873654468620) (lf 9297933711458680799248) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 117111747322053) (lf 9371954909019137376334) (lf 117111747322053) (lf 117111747322053)) (node (lf 16040927463) (lf 129754720993336) (lf 16040927463) (lf 16040927463)) (lf 3457353)) (node (node (lf 31338833174565) (lf 1135006070465789980) (lf 31338833174565) (lf 31338833174565)) (node (lf 130305886822541) (lf 1728592) (lf 130305886822541) (lf 130305886822541)) (lf 17114718439) (lf 3506557))))))
set_option maxRecDepth 524288 in
private def p32034 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3bf451d848b05fa13ec7508ef5154e1ecc24e81610f6a2a843f686730c822a943678a9c95332a6c17e89cd1daa3bec54c81a915452a7654d82fd0a121a2c19f8d87065a3c0c5534a998a122a6c17e89cd09f612547508ef5154e1eb43d987f90f6a1e0c3b587ed0ce618e47808aa50c82190c1a68aa115320ca422181730c0e3abc24381a301ba03ac4b28a9f02663ab42318a9d06e6027c1e58db09e032a6c4e68ea1154e1a143678f009dff13ec77f4f01939a2a6c7508aa70a123c041948f038c0e1b22780c9cd09f62a6c77fcef50f661ed43b582fd06993bee4e68ebb14763bec7788efd1536122c23a847102d2140426f850f0f56201438a8db306520cc455386910dae1b1a77ec5010bce1c5440287ab1dea3bc277dc9cd02d23bdc54d8efb1546140c36f8aa51d962a9c36c8ef29d9714041988eca9df7273477b8a9b02d2140424a84df0a1e1eac40287151b660ca41988aa70dae0d8277cc6430ce53bde17e8e4c9deb125426f850e9de7140c2904ef189422a8a777ceeb090e181c7574eed8dc20d82750c2fd065a13fc24a84df1d41043e17482ef021e0a5a774c50902e60cd406e819e8dbf1b7c7744eeb8a120d0c6dd4ee989e21472773c13308c13b9622384d49dc702240104ee18cf639f276fc4ef0a313b762b181e69db3142476c4ecb8cf63b2c6d94edb892610f42864ed9866a36ea76bc805100639fa74bc7630ed620143da87150f663a5c0c54ed59c9a28ea71bc4431c6d1c7e3b7871e9da713bc28d4ed18e323b3e175875d8fd21d72766c7631d2320147484ecb863e39f2764c7f90fee1a7a763c67b1d7d3b162788ec38d161ac2760c7630ed620143da87150f66062c254850e9c97392c0c54ebf865a39de73b8e7e9c8f391c4014ebd8a120cfc6dd4ebb8a123ae619f8e069d6f18142104e959d2a1c5275ac68f0d1a1522759c4470d1a18da758c8050e2a179a757c5070d220d0c3664ead888613cc2304eab9af60ac46864ea98886118222ec37f08b93a9e04b817e9d4b110c22e4ea38f6a1eca750ce8b0a1d3a7e194834e9d3b141c1a286070d953a6e27886b09d331c544028763069d3a5e234850e9cbb10fc72e45ff8bf217fc2a44e95900a1eaa748c4ff1d213a4e28787ab100a3a4640186bc9d1f1ed4388817c81a705c4069819a9d1b36d4745c34d1ccb1ecc3da876a8f2b39943ca4e898f563a1e40288029d0b1a2c741c4f70bc21aca740c67b1cff13fc19686bc9cd7048c7354e7d89fe0cc435e4e7b8472152273cc32f1cc539de40188051ceb1d8c1a64e73865a398a738c7f90fed39be3fd879708a939b63ca877b8ff21dea3cbc7e90f2d39ae2728e69887e123422a8de51b69399e3fb8e658ff2201a731c4ff0cf639143fb87f9100e1af2730c3410d8d397e38a88050f56143a72ec4550f2e1fa4386817c9cb715fc3624e598d3a143c6edcddb0fed395e25a869c9cab18e434e471d8f6a1c72729c7f90e1539463398e4f8f661ed43f64e4d8656179c725c34d1c931c54723c8050ec532ee19582fd1975391633d869c9c871c5440287089c0f050c6dd41d18a06381a016c02d03a13906279837f08bd38fe2c7858d0911016e0e2858f00b538f601b80c09c7708c42a447d5810e02e22fac7230fe61d1414940c38faa17d205fc0bf0012030a71cc56b0cb5145e23984750a2d38de276846086fb0da41f5837c9c6b1cd43904e3383920b0431882a08eeb1ea43ba4e31818238be1fc840109a938b61fe84d49b5f07246d745cb8b5a172a715c07d01e20292714c49b0911389e2ea854880b7016c0fc4e2582ee05d40104e2386660c72378c7f30de13886078828e9c3f05d4190439386da0ffc1c94e1d86d2155c227837c9c370fec1fa84d48e971fc43a54e19899e102270bc5ad0ae6172c29587cb0fe21ee2357c6af097e1ada70ac0570911384e1b683929c23016c24447d18de21fcc3a246ef8dde1f4239ec1c3008215bc0f5472d8f961732373c6e70e5908a611485af0e7a162629586ef0f85107e1b78057083e16241d642298b5e08a2707c5b70b721352394c7290fe21d0a3a8c1c30c6215b40f6800b05411cde3f987368dd71bac3a84e0d86da01042b7838e8e9b0db4020856f07211cd63f88734881b1cac3f9874c880f103425e84069c170f6420446f58f521bd2379c6f30ee71f843b94e09838601042b781e88e4b1f8439247bd8dce1ef42954e0789da126428d4e05900a1c52701c5670d59380623687190fd21e826ffc631058a197a6fec09309a937ee318855f0cb137e633a8df786a237d63f387e90ecd145e28185170d8a133c2104df38fd61dfe3ec877e9be3140c24f851a9ba3140c6e84def8a0a37226f6c3251bd71a5434985489bd336fc0d18de782e200822dfc5bf0b7a13526f2c7ad1bc71fe43ca4de18f2e1fa43864ddf89be05ec2868ddd8e16376e3fc87ac9bb30f2c1f74dd787ba10a26eac1b51379374e28283a31ba30f542114dcf845a0a0a6e6c68b1b9708b41914dc98746109a6e3c6910d91371634586b49b870f542014dc18d7a0c7e38e87b510190c7618f84d3063936fe0a3816f034536f6180834c8bcf14040b48db88baf175c2f385489b7705cc0ce4db9865636ca6dbc16500e60c3a6dac4fb091a13642874db3827a062a6d8c4db08760fba044c085011213526d7c1130541) (ReplayFast.packedGroup 6 0x125c5708f650a3625e40d48a4f02d23d643fc870b0fee39547b34f5989fe1c5c40381890d76031406685ef1eb111862768443021e2bac33d84eb1f262b5409984610c723e3a7cac5030352381a7c9c67b09d6190c7c745198a0614627c8c67b09d612443208f8f8ce61f947c6c7f90fee1a727c5c7e50cdd200e087850b0dc62bb424a810f15d613fc27589650a1e1eac3d687b3100a1fe43da88030fee1fb417f810f15d619ec27f86bb0bde13ac33a85930d3e3e262e386189e8310c47a04f878f661ed43b5830506a53b760e18edc9f0b04640b246898d121a1c2a44f838982134c35a477d8fd21df27c0c5db1f011c4e3b787129e7f13c479f451f89e2147a7c0c5d10a913dfe0b48db29b9318246e44f7d8d9e1a147304f478a0613c47a34f7b8db63daa730c5071cc11d3e3f0874e9ef305bc6f3451f8a0606b428f4f558d0a3d527bbc5070c0a1b1424180e1084d3dd63d987b50fda3d3a7b9c59b06ea0efa2a6c49d0a993dc604b83f09edf1424260834503391de63c587789b9314246e44f6d816600826e4c0eb1b91114e21f845295332a643f34f6b8a1213c425081a90a393da60d28f3d8a120ca406e81a0821f259479e8305021e393479e4e498a0239227a1ce530ec91bfe73280ff0efa1fa437f4f41872e0ef237ec78b0df93cf679e84f11e86125c7a04f439e7a128427885031e862bb436885189e8725940878f3d02d23d0a7b3c4a10886118408c845d1eca2b8c4bc8f2389d23c8a7b2c1b31be13d0e7a182ff1b661c5440287e30ce939762728e5c9ec7070c1694e5f89be05a42808e5f1b713d8627b84f515c60dd45734f5b8246397279ec10f12ca3cf41828e4c8ddb00143d486ec9ea71a2c7a9454d8caa1532551c44309ea2a8a758c5011dea3ac43d54f53868221a279ec10f030a2ba47a981b91e7a043c24a84df0a02143c3d588050e2a05a43678f4d95da36ce28083311b653cf624a84df021e14044b28f4d0a1e1ecc3da87ed1e7a166c7ad4f3d8d163cf43374f4d89be05a425c84bd09ee13d45718ae71e9a3d6e03a8ae09eb337245724f5395d23d4c4b2810f092a137c280850f0f661ed43f68f590d163d6c35a86391ebf0bfc3394f5d887e046422a4f5b92f2178457180bf013e10ec6154f558a023d527acc979092a137c08781690a0213dc571809f087614347abc7ad0ff21c2c0bf4f559b660ca44344f5380ea25940878ae9092a137c280850f0f661ed43f68ae11ea3166c7a7c2ff0ce93ade1d18eb69e9b1254280859b086e0dd428687ab0f5e20143f487150efa0edc1ca846b072e062457280c50845043e08786db021e13c47a4479b8f6a1e6a7a5c5030a3d3d2628184a10a311c0e3b787028f1720143c54f478db614727a2c02f01713d0e278859b1e832b8479fc6db153d3cf631c86b09d73140c0d48eb890d3141c4344f3b896a129c0be4f35855e05f2781c43f0922048c32384e508a91176221845c9dcf027c21780fc9c83110c7204e658b36125c1cb84330779353601d80b890db0cb41a6486b89f63bd47328dbc90d31b3c781410f821e1f0c52c8965149e13ec437886b0a0e1a2c17d8341092a3bd43d987b50fda19cc31c86cf0d921b1c35785f90bb62a9a3e1c68b068605cc19181730686141c0a181a304e61b3c6e3475b85f60d322a6c44309ea3b9a087c965021e2bb45868a5d09f60cfc2848e07034a1d6c4c0410f92ca13fc79a8305021e153452c84951dea1ecc3da876b0fda19d42cd8a5106a62594146807512a91536345817306420a542a6475b851a0c1477a87538f661ed43b583528a9b0cb42a64597851a0d4a2a6c9650a120c1427f8e07034a15344be828d02ba35322a6c305092a3bd43d587b3100a1ed43ad876b0fda0d4433a820505d1043e1948965060a13fc19f886910da296424a8ef50f561ecc40287b50eb6200c3b587ed0d7a36f41a886730cea1a04341854d0b2e0814295810f0f861d843a94f3595d2293c0b9850909be125427f868b0286143c3d587b30f6e20143da876f0eb61e2c3f68703067e0c8470381a3052a06944bc80c5092a13fc17f86750ce618e479a82ed08d603ac5728435082a0f2c5718f398bc23cde27b86b49e6b031410280ff086a03ac5724e4b8a02392a799c4431dcd3cc672286731e2f3c5c3fb4f2f9ce21d926e0c4ff1b813cb678286729e5719ec7934f29826a04b40104f278c863962792c4f50d693c8e04f817a9e431b741af4f1f87aa135278ec4951b6a191c7284e9389f6137433d8e929e371c240bf4f19824613943238e5c9e2f1fe43f24f158e221ed43ff4f138c861a726e0cdc103153c4624e81649e1f12fc26083209e1b10fc32084549c93062c72483509c8f391c1a74f0b823205f2784c49d1d593c1e28186e10a3d3c166f187e49e0301a402e80209dfb191c3394e5989f6125426e8e589df720143ad460b8c162a9a778ce870fc53b561cb879f900a1e7c2364aa78cca199c2a44aa5896a39f2551c49d08c12a8631c867295331fa454c4a9f8a06127c28c4a998f5e143a3b6c76f0ed928ee40587918fb21e424e6c5e1081125964e68efb1532069c51d81b112ca2a7c0da8aa2953f04f40b48501092a137c28787ab100a1c546d9818906520cc40668aa7153e141c30786d71b8d2a7604f8a9b9b6212cc0bf4a999df62a6477889cd1536)) (q (ReplayFast.packedGroup 6 0x1784720837f1ffd405e2418428a003027c8005015899e1ad2809c03b071d404631a8daea01f1824210500d810602f23a4c77d0771032e07d81010196031c14886ed0e91402e1f890098f0a1c3a3f3c0cd0fcd401e34886c6a00b1e4438d4f5d8c723d72801c035005e101a6a6c40301063532800c4e91ca61e0c0bd84b307dd3ffe201840707b23ff601b80b89ff70f5c2014ff989621aea7fbc237064536ce7028e87154b2a946d947f389321fca7fac3db0bf610823e2c5730b5a152c2ce85cd0f7f1efc3e24ff38cf61aea7f8c3b30cdd3fbe18d84d49fbb05cc0d14e7d8a721962736c3bf1cda11423c7c7190f1e1f9a2dfc3311fba39f220ec5bf083a0f7a7f6c0c5067e068a7f5c3751fb13fa61ec84049fcf0e5c20a4fe58f421f127f1c03507193f861eb84d49f6338147d84fdf8b8e18727eec80d0e3a063a7edc60908493f6626c86411b6a3f5e6f284509fab137c28781690f5638140c44fd39bc61eb42874fd186ea114c1f68fcf8f0a1e627e6c4531bc63f2e3d6850c8a4313841ba852108a53f260a380209f8f0ca47e2c67b0d793f0e26884289f833cec34e4fbf8ad60e3a7decf0508a1198e1ea84208cbb198c298865c9f7719042718fb99e5a11527dbc3971f6b0f2c20a4fb3896610527d8c0c503113ebe2868de508a93eb60a381169f5739b41dc4fa188ca383416c4f8f8dda1e8a7bac08701813dce36a8f749eb701042b781ec9deb1a143624edb9f361b12760c3cb08253a5e01f838e9cd30f242e384089bd315841c54ddf88c2278a6eac3a3078d21b6018803508bd201602884888ff3046423147f389da14623f8c03d08c51fa631c85c70d311f9e27e8fa08fc312747c74229837e08a237fc4330dfd1f7e2728f5a8fbb13ec76047db89f63a5a3ecc5091bd11f5e27d8dde8fa7123c7b947cd89b239a23e4c2fd10d91f0627d8eda805b156c01647b589f63bd22e5c54b0b950df62aa837c8edf06a46ea418d8a020632289c4fb0a250a5e0e0829683e306f40f84227837e089a115c1bf04550dee1b4837a839f06ec0e741d38376074a20ac4fd0829115621f845488a310fc228451189f6144235ec4ff0d7906462808190831314040c4418f8a02063a35dc4ff0d75106e27e841a883313f420c441389fa104a20bc4fd082d07360dd81cc8eb31dbc3ac46e98f6a1ba2388c7b50e211b963f086e48f431fcc3d047238fe61c8a3dfc7f30f991e163ec87848e831f643a047018fb21c02399c7d90e6518ae3f4862a88db1fa423647b98fd21f9a3aac7e90ea91e9e3fc87a68eef1fe43bb47838ff21e0a39fc7f90e7d1ea640287b8896f201425b47618ec21f221d0c7a907411bee3d486fa8e0b1f5c38247a58fe21e923ddc7f10fa51be63f886f88c571f7c31547b98fb618aa3d3c7dd0c5514ae3df852a8f4b1ee429547a38f8214aa3d0c7bb0a5512de3d284b68eef1e9c25b446d8f4211b2374c7a308d90e863bb83a0800b1ba400246e58dca00127d4c13d031714040c5450d89f6143222ec49b09e611727d3c14303391afe27f86be9b7314046dc4e5b8a0e396a28fc6db0a3d21a634288689f4b06dc7834e078a12381a36fc5030dbd38760158e1c9bff15b46ff4751858a1d426e3c5071b8d375e2828dd683db070c0f641eb838607aa1c5c36d07150e461b683908c6f111c31b41178892045a0f3c1c303cd07a60e181e883cb070c0f241f9838a07e228ec5030a391196221846488bf110c22f44638886118a1efc37107bd0e361b6838c871f0db41c744238a0a108a1d6c36f0759109628284248843141421044278a0a109a214c50508511b3628386cc8d8b141c36246c98a0e1b22150c1c90541068628481a0833714240cd4dbb8a1236ea0cec5090339067e284819e8d8f141c36346cb8a0e1b2a7d1c49f1da53ace3328eb29b7f14246df4f7388723dca0d1c50903453e860c484b308293e7e1e583ec9f3b0f542044ef19de219ca72dc6671cb53e6e328864b0bfd3e662e88aa68d6f176c32986b69f2f0ad415b8d009f1f05940958f0081a714240694f759d962bb278dc5c7080d1c2e324870a8e2b1c544028f1a9da7140c7694a998c922a6276fc1691d953ade3ff87878f6a1e1a385c43f09d61c2a737c79b0ffd31a62818ede8ef70e5c6ec83b90ef61e0a632c16902f92a7633d84eb0d391ece284814302e6031419f81a28e171a740918e6e8a4339b41db448b9dd6293a230c10f15d613ac4b28461091612842518ae915c2166c3d94461821e2bac385896508c21b5428c84ed15ce190424884ef15c612f428382ff0a4206a40d98a4f12f202fc0b4809f15322b5454e8eb715ca10bc6348c4d05820d047874a9d95c62b9c4598ae10b360dd421c8c6518c215841c54a9989d63d6a385c70b15d11ece7ba850f89f6143a385c965021e0bfc575849509d613ec28787b30f6a1fb43d687f90f061c2c54c8ae708863e3c31c864315aa04cc756846315c60dcc7a7859b15c201d454e89789f1f2bac24a84eb09f639442874a99892a13ec27586410a1e200e3d987b50fda3d7a230caed021e2bac27f84eb12ca118424584a1093a128c5748ae715c219042cd8a990cdd1186576880308c22ba228dc5030a353d9e05f809f184d3d660d481648fef0f54277840288c3259417f810f15d6140c33d84eb1f222b9c276846108d2) (ReplayFast.packedGroup 6 0x190c778c67b1de21af2840c6731c9f393c286497986ea25e283fccb7055a329a83ec4a9094e370283dc3331b9541e6116825e9f7712447dd4ecf9d9e202239bc7370e8941de32084910ce541d624a903c98cb137c6325073865604f43ee834ca09b41341e347158e2a3dfa838c09f189d41be36386c90cca3e642ff906d8ca61aba631c09f06ea318a835c6050cc541a62f7861aa0cf3a443d54de59bca3c0a832c4f70bc2100a82cc4e520b236d2831c6410d393f462478fd0a0c300e405c505f811a008282ec55d0d5d416e0758428a0b31eb47298c64a0af182431050558dc240ea829c6070d91414625e8518a09f36cc3d5504d806a384a825c37109a941263208e58a08f15b432c50458dae410e19b90418c0e371a81dc33306bd408626c850ca03b18142104e959d2a36d218fc31f0d7d406e24381a2a0331d7c3ae871d200320245524fcf8ad23dce01c81ec9ec316d42a44f4d8f461dd41bd4e5d8d220c82379c6f306f5377e0669019082d2bb611c832295cf03340c446ad8ee60dea1c6cea91d4a1ab4098814f8ace0e3a065c38d029e07440654ae39f821f92570c16903151dfe1d68488876f0edc3bf87eb0cdd278e0668fe692f313846ec8fcf08a10e366ef814f071911865768450871b2b8c57389e308c201cc03c806d12f202fc570838d013e0dd46144ddf829e032c6e8c4a11da536ee0b880e3033531be22a8aed9bc63e2a575c123193d1ba637487ec95d31c24572ce050f162b5680e8188949f0eac0748dd0829f032c0a788b389e2128436d8518829f032c4f181a9149e05a45758f7301961fcc0a748af8c8636aa3d2c5390cb5053e06589e315d606a45278169029e3dcc06589e308c206cc4bc84a118d22b8c05f809f00f22b8c5738ae106ea318c2b5838a8917190472e414f8196278c5738aeb0352293c0b486411ee6032c4f181b312f212846348ae3017e027c63740cb81962ba445788b30f4a3d8427a8ddf092a408457089e309be40ec08c812b0262053c039806312f2008421e850f0f6e1c0c2458ad50fae03ec0b38169018a406a56ac097013e2b8c2f083d90815122e57489e309be032c7b08ddf092a01cc4bc850f0f5e1df43d6902115c210f481d811906e64004571838515c9053e0a78ae913c6137c0658f61092a153456a87a50286293c17c81690a1e331c3d586cf1c0a3d320a7d03b029e046457484950f4a278c26f850f0f561eb47438e5309162bb479d8c650d7a293c1948dbaa0772ba40658f61092a153456a84f5093a3aa431c8fed15d2278c819c4df092a40ea814c71f0fdd3d863d280cb093a2ba457584dd1bbe4084570849313c640a428787ab0f5a38147438e531ec240cc0b2503f98ca40f66ee850ea05313741858ad5092a190c814903b8fda3a8c28750398c5e196a81bc5e10bb60e3a3d2c15715d2278c26f87a50196153456a84f5093a3aa431c8495204a143a572cae106e6278c08780cb09ea2ba4039806d12f20e3c21e85e107720e541cb8ae507aa10242119035810602e23d2c0cb15d22bac26e902115c2124c28787ab0f5a38147438e5313c63d843d29033823204cc56a8f3b1e4d3d8609c848702863d845278aed02d2062c19490318c0e40be34886cc8f4b2bac6ef902115c22ba424984dd0a1e1ebc4f187b70e061df43d58e8701961274039806d00c625e40dc843d0a1205cc3d280c501f6027c57184f3205e0e1422f47a5915e22cc3d2502f95d2124c065849d088622bc45984f308be0dcc1dc8395072e122457283d5084213542c38dea9ec3050c7b0448b93c6137c632848aa05b0e8c21050258f5e1ee47f6c2f90ce53f067298e711f813f4e25883f09f33176c7cc4ec180760e3265ec48702c922c62688408915b0e5c76043cf89b2123421b83751f990efe7e98454877b0e442b3840886f3068c1bbc0e301ce0082065d02115c22ba457384d9091a0f3c0658ae3086e0dd428687ad0f5e378c3dc877d08a2191c56a902f077e166c335896500da0e3465e40cba0422b8457480cb087a40944bc40cb86ee13dc2f0902115c22ba457384d9091a22c4456850d0f561eb43d787b70f16378c3be8703205a114422a837306f2370c5728397204a0ef44bc859b13c60474065809708160f247f68415019a293a816d02d06ed40be1858f5112c93f6e1ea8fda8fcf0e5c3f34f619dc2293a1e7d02115c22ba457384d9091a36d43d587ad0f5e1edc3c58de30e0640944bc843d06ee0f3c1ba8f6115c61784817845503720dcc7b0837515c617846e18ae5072e1df47328379116222b44f1811d1fda102c04b80ca9fdb050c1e484d11fda1052817c6391b890f3e5738ae9091a40845708db50f5e1df48128979087a40bc1df43cd879e0f347c7502f95ce2ba424684d920422b846da87ad1bc640944bc843d08a2191c56a859b0cd62594185902f15c6278c05f809f189940be5738ae9091a13646da87ad1bc60ddc228902d8c72408e2f0872d89ee37121bbcae920422b845738db50f5e1ee43d68e7109b2123445888ad15d619047f58fd906ee19bc2ca872c8f4b408c3ec472d9cb21a8433e867f0f4a1cb2815c7b90cdd40a61798672a04f1824213502580e6377a811c32906863f14576502193c601e4230501f8ade384a3d8c7910f6140762358414a037066c5275019896606227ffc49b09ea))) (q (q (ReplayFast.packedGroup 6 0x28e25d6d15d03f12e6e1178020907f2e6c184883e975707ec5d581fd04162eb48b38bb697b307ec5e881fd04162f748b38c12907f20fc0fd8be917e6083c1018c0522ce2f625eac107229d07de29d81f700412eee2c281f897372eec26284c7045a0c9414c81c9107e07ec28184810a1211c45ea82c302ca06e48b081071736042429d826503f20a043098c1097ab1314263822d064a0a6c0e4883f03f62fd41308bbf0aba16140fc80151c4d2eee26384c5045a0c94283850305822f54371815d17752f5626284b917a7178c35a4b9b898e130c0848b9a978729bc1ba8a68978338d40e94bbf977e2f8c5e081ff17a52efe5e18bbf04122f525e1c20303fa2f0a8b3c58517d7013c0fc4bdb8b5e08aa5e6cbeb179a2efc1058bda979b08140fe8bcc97d72f045f5820117a5454e0469152a2cb41f44db483f907e1314263907aa2a71414284810722992e2e1118611050920fe8a98097107e41e2454cb8b17d122760fa822290cf124c59e483f83aa077c0e19153012e131c262822d064a0a645da84c70986140c28481b922c203bc0838075012a008445488a5107e219c44e84df22c7124c7cd51618a06142402e81b8a2bb00542a44b9b820e3c0411780949153141c4ba88a91e012e66040822a8aa3141428480830aa12e5e0ae8bb497170d245f9455b8b6608aa2a8c1032299073e07780ba805307340e78559173615445cc855b172e00a48ae8b8aa2bf01148ad515d88b6450a8adc57b03e11cde0408736a2b301142bb81f0a2a7454c5c9515782d2137c0bd51558a22144c2528467082940862469020a2a72ed426384c5021241ec8a8cbb5229f140c28481b8a29b012c076514b804a07325fad14b17ea2f8c1058bc285e304f4198901905e10ac61588d12a297452c5f5820d1781452e104820f179945262b482590dba17b28a3c07f0e6f16cc1498737045535be0228d6e8fa30a4c3e880a69adf15dc394c2930e5207c267fc4a103663b4a64cc3970862105264ac1b106b9323631882a0854f0a9c64c8d03055635ba54dc02f02062a6a153c2a7192a0ac467f42a7854a0a9c64646018c020ea4210514589e60f542ee83850805450e1e28561006a0e428a0c49308621432045c1110116008289fc49321e144f624985129c2f152c70b513b8d76202c40687911d46104c233850ca273310467882511ab944de01a8561078a0e3a89ac25700720302369c6d30d0a414a899c30d06bd44c627a84f71c2544be0068019017144b62b3856b0d5d3f2e21b8fcaa257358468a824b18b944a600580baa24f343c62b824b1ab54496100820519e1442e2b4910b03d1448e6aa8d09049a364a890c033223f15a40f4511d860e0d7a7d7c48d1f5d446e38187b6a233069c0ce46df836a1b7a0f3c56d03cd1d6632387589d1f343462a824b1ab1380e01c81e49a3b02247fe4d1b89ea19447018ea499f33d5c28647599e06048c3ce8759057530de61b8d1b049e33e261cccfb1872093c68e4e4f9c9e19d23abc06300410ae615c8e8f0ead445e00b8136a22b022480880b8a22722ac423809d1035444600e801f154d443e2b481e6a21b00dc09b510b801a003c553510989d2028c0c0418389da126428e417982f212a40c1510789ba441624a850ea207105c252850ca203136c2864c2f817e30ba87fc03b1537020c05d47c78f5a1e0c72984df153515d604380ba87430dac2ba83a10f8e167287ec0bf18b93f967f2859c9dd300f4020845e835706ac77450fb8c0e188283ec13d092a0cc483e8f9ba09e143a76dcf9b1db6187a87cc6b31db61ac287bc1bd03820bb287ac1f3004143ce2d086030c4143c626e850ca1df07240e3831c89571c6c3c887190a0203341cb846d09561052876c60f1b8d43ae24c84ed0dc21472874c63121cf159432d50e58bae1aca871c65b0ad6117a870c4bf09820c8a6dfc22d04c10c7e198831f1efd05266df814903461f6426883ab0845052624281490846437e1ee80209c83126c72050dd8b2619d2808c0370076117a76dc6851f323b6a6f3c32320220c720cfd0cd0342067c0a48de6a1b7035406c802080d701ac02f8020a11f00e4847460b8d8e182c36450d98dba42ba74ac13d02d20cc474a818a9f970dd426c8dd90f063f2a86bc4cf080543560b9819e81b70eac06d8422a11714fc32f435586aa422a869ccb719120aac65350d18dba3a0a867c6390dba1ac2866c16f028e0672865c6490f990efe26c83be9f5b05bc7d650c98ce63c5c35050c7866e21a2862c22d04c9430e01780baa18310b485fc3cb082d42f62f186b29e33124478c50bb845a0c7285cc68b064142de26786c8a16b05d415050b38c6a0a827e4c1491f9142c609184e50c8e3ee62488fb8a15f0ccc1b046e98dd219d2834c5930b8e41a276ac4fd1da942b63208f2ca15713bc7a550a98bc61aba853c09f09d205fa852c49f1de5428e075819e9e5b3cb422850a18b921a7a84ed09d2146428469b50a3847e092c61e50a1848a310284eccf1213a33b284fc23f049a350a123c2471ab942761208c30a13714e432f5099807a425e2b681eca12b129c28750938d7e4246744850c8b07160c2c08488a0bb157c82e507fa0fe3352833d0670a19423e2b4825d03d9423626c8fb8a1170d5c66b508989c2191c7dc508786ea114a737ce6f1c894216323898ca107) (ReplayFast.packedGroup 6 0x3c32906c56903d5482e297853f0cb548260668414a30719ec8c152078a5e14fc32c5183a3063f12902c631239d480e2b2856708c92d8e248849716c50f8e1f18ee0a4030ca483351ff8dae454a8fec42d220147ee17c9082a3f315a40f651f7810e02f28fac0e102150d8e36b8362a3e708cc19151f18ada07aa1f1c3e3100d47be2b286588a570bac17782970afa14aa800c719200147b634286b2a3d708b413f46778b3613841ba8676a3d30c1c8ee4dd79bae109c8f3c0e900413e262c98f88a3cb125426d86471fad478e062919c9c5338a480351e1838e09828efc1df04cd03fe10780fea3b71b5c8ed51dd8dba40ea8edc337200d47662e480a107e1475e36b833706bd475633d9066a3a711d480351d181c20a123bbc04f00f50f8e7388de309ce1244320845107c61dda7ebc43706ea3f5c28651cf8ada196a8e6ce871f89472e2e4828e9f433e8475443e387c61a627d0c49b1f41422e297908aa393070c16851c785f23c728e2c56d0d69470e1a68e4b0eca12d48e0ce711e2546fe1458352a37b0cbc72584b51ced3f4e2538fd29d230cbc1a88e490ec612d474851bb8cde46e678b8698a36f46dc3218641162d46de58d864716b146d61b78445091146ce05580b1004119de2488676a3630a648d651af8a5e14dc2d551ad8282045a65ec475197946ae0fb81f8a353355c6af844f1921469e025802f00f540c61a090309dfb124477e4777887e13843bb485790ae216401051a58c8a18f414b852b8dd614aa8d1c609205946862738fbd8c86398a51dca3b217d19de7de86769baf03946eb519f911a22440104f2d892e13841ba86471e59435619f90d4a33b18246f74d1b8d8e182c23a8d1aa337199415051998c82398a8cbc6431e61465627383752159464e239851aa32313fc743879f095a1af28c7c51b08e611dc21184d10335452627090869adf08146b7513589be3e6a846c49521193fae2498fea8b7f04f42df4521891e14820fbc1c503ed3ebe26c8fae9fb316ec8a442b1856a0ac2123c23f048d1ea62468fd8888311043d4462b888218aa3d3c4410f4d131e2b584c6a233050c88c41bb810e44d2016c1bb00590df6013837c9f9b123426c8fcc9db3050c76c469b89321a6a36fc4a10dbd426616790989d670a6c759518d8922462282cc12320b1437e21384250756437a8c5c1b503053b660d38ed89c53199c3328eb50bfe1b2220ec4431c51104e218839708250eb626a808f0839014602883c1075911fe23f82d8a3132a6425a870aa30f05cc284868b09ee1352467d187119e190446b51878c8e190c494518586120d728c1c8071ce21a628c0c49909da3a928bfc0e1084545e60518824a2a70cec1b1515186da150c299849d08be3a94099865aa09f134c359501d801e006c5d880c0980b0c5426a4c018d161aca5fec68b09a92fb61b68be982322f8624e845e97a32f44216843712112f464898431120d2ec61b6837120c92eae1b6837109ee17842054ba186e20dbc80e4b9389b23d5c8104ac591ce0dd447748a9923a24441ba892a907f075416946a1845a0984162831c8d3713b422f45bd813a027c52944c788b60e42238c57f0b7a1522147c69b094e1a82014cbd1175a2b141ae8029107e131c262832322a62e845c980f117d100a65f4883f115211c45d582a3051e1d1c3928bc7229600a25c5d04f0a2120fe41f8ac586662eb241fcbd1175a0d740d8883e958308e42e2483f907e131c262802f0172290604383228aa30b642b2847f85a218c432c447188e2003c5cb8bd9175a0ccc5e88087107e325405c447197b22e5c8bb847117a22eb4199835d22a62e2c13681f3038e1542238c83f175a2eac1998bd106be2e5c8bb8bd90b76185c36e8c011582301423f85070a06142423883c714822ff2560c567176129061da8ac5148241f45604bd997d245e45f04bd198222eb41ad8bb497572eb45ec8bbf17a20d6c5d54bd1907e2f445eccbad22a22eac1ad8bd917d9154626384c5005e1544141808700420a64190515184322fd25d6c8a9107e032c5d69151172d45f683e8abe872700ec2b38392a2a345440848bb4a2db180c2fe8548975b2ed48b68baca2f72d6c5ab907d14dd2eb641f91690ad215b45d68c10a29f2ae43208abc91532ed44548109229d304e0e481c706492f762e285488e5301143944bb187fe17b25d5cbab17612f465ee8bed03fa08145e8916b182545e611f8bc6a2ef30245f4824d178d447e01c911ea2eb158c8b9c03903d12f5608481b88ea71d4c6da48a9976a22a41a38bd5174145c61378324a2df189c14b4b97972645bc5e348a9972e22a28b7c24b17d122a64548c10a29f0d1c8a748a58abe16aa451c8a511463c028b6c5030a12457603981b89f97125c7e548a9976a45b406288a922ba15a41a3914f107e00cc03981e8a2db2ed45f98b93068e453c41f8bc717d2092c104916180e625928aecb93068e457441f916122d7158c10f9168a2c32eb416291610c3945a601981e8a2bb20fc8ae9169062245ac13b91678c3a086610c9166a2d72efc14089650c2a088a8b4c15705a1458626284c704e20c928aecbc704a23022454c8a917f12eb626284b90d6a2eb28a3c32b13711d2e390874b052d2f8e1209146975b141c28186e28463131c2628dca845f08c411781f717592ede4e48a3520fa)) (q (ReplayFast.packedGroup 6 0x3c32954cea3220d46962f78ff2a10f3e3440342eb89c2124421f813d0a02166c33b8f510dd21f8c3f283991df63a1c6f182eb0d7a421c34191a4a54f012c01052a5892e46527a8c4971ea14a8e24886411ebd3d0e1a78f4302fd4a860ea822d0446185c130529f86160bf4663529d946228641ba8a22800b0bf49288004a50b425435e51b182ea46c293bc6d521490ef61de8404800b0bf472680049f77164c338475f89d21d7a002cfbb000a491451c4fbba4da0bf4726800514691d7e051817e800b49dc7dd875f000a3bdc51b40059dee00123aed031068232f455382c104720c72002c75f1f761d7415192850266001451752858ebe3eec3ae82a3000a28bc17e8fbb0ebe127409e832b1c960d3425484b50ec61d9477d8e7105d61a7414a86391d5a0d0485d8a211d9227b23afc75d054605ae24a927d0f6e1db43d787b90f563bec70282fd02d5103665e903082d70cac09e875f250a36e4177867506a2063c31d816b008a15dc1028297081a07c294dc34124e54a6632b9297870a119294ac64f0c6d3eee93b8fbaa1ef1db43e44fbb8eba0a8c94a8ef7000b19042718491087e140417e832b027a48e48568fbb0fc60da40158e051df61e7c6dc818f21ee001294ac1d11dee49145195293852e14940e9529185160d3a947c0c502154a363208e78a4eb124432092389e37394c738817f051e025c78d4e99813a05fa3ccc3750f3222b2745d01101752c9e248864121911b1674c818a8a2f145c30284bd097e108424186c4915b10ac456475da4ea4a347458b370eba41f4599475d8eba49d49468dd1164d4a36946927785fa49da786c4e31e194a3674592751dee280293ace8b068e49d43718cd6a50f166c33852759ba249d40e883010eba2dbc77e87e51bc63c0c511527583a2190c32e8cd4a4c31b9c8ad4e8ba50e3a2c930926d166549869438e8b0eba2c9c2779260a4630f54918519389de464c3314e8ba50e0cac92282fd24ea1254745927ca517128428d52899c4a13523a4c7490f5d1d7e09e875ea50715242e98ac187ae2b023afc2eb0ebe3a8c38e9282a50f49b48e192450602393451a5285a4721f8c3f68e051d464a0e6dc84a90a1d4a0632e84cf097e40e41c28565080549fe25884a51e2549f626e850ea4f71374840c495210149e63b387b90ce1498636a8f4aa3870cac724c64306020d343b387b91c72470c2548e4a9c7311a43394cd988be38e475448d38b9202847e9925a8ebb336472488d309ce1d740e88ef713fa125428787ab1d0e492c500525f85fa0cac09e82ef0cea0d446b7818e99b3392477b8cd924da27f266cccd90eb948de18e83230cca42d28cbc2fd06a5392691b88d295d303341e58ae902fd234e93688d299b31b540c148d391a607443ae48d39dee28d23aed26d11a61d7432e8cd91dee139c5178a1513f6125c1808643232e337c36a8a3299b3234c7244b1f8daa3bca469cef70cba234c3208cdf0eba48dc4fa89fd06ea49843c98e872496235636a8a0091a71d7492f87df16661f7c58f837511a623540b484e1092210fc2808cd90c7a19149228b37065e0bf409e9001203237043cb846d0d06114c08e852a99b32c7c1ba865d07c23f8c66c47df8922191c3ef525f943227fc1808f2c8ebb1d7492f8ef713f549de197867b1ced497e91b875d1c933bdc518475d8eba197492f92750c82337c36a8cdb1dee1904270849114020cbc8c182fd1c9149d677b89fca4bf1d7491bc301246d39261f290ac8ebb124492f864713fe05a417e832b027a179c72487190f721d7433a82ef040a01e45575273845a43823efc1690fbd49c6182828d06a13ed62168fb4a4df184c817526d892a0bf48395253872e494a935c2f9163949a6588830315651e663cc9260a34b04348d2526786ea4982932c2ff1565498e17c8982a48f0f2c923525f86560bf492f526189221384228525f892219cc3f7876d06990e9e0a283a6a4a703341e59252a3ef095c8fb525d8f7240021c5c567071548de195813d246d496e27390a0a4b3194c3268548a4af0f2c0669246a4ab1b6c3f94461892211827b8c26104be171c7b85253831e40149235251827a46f26fbcdf70ce5493e19183df8b860f7a6ecc42f1bb149366f584d4a4970cbc7e252498c82460a75bceb707e5491e217841482db05b41f949e388720f2c4f152458daa41061a090409c6f126471b524383c209824b7c96f0c8225ca920c6db2179488e3219222a47f12648089212a09b0e8c24f904c9baf0e8c6eb51c1a3821f9291ec6090c39145e36a86051e96145c28c523b8bfe1b5436247058daa2a7a0b6c3730c724602092c5a90c39011e11f8d14800b011c0b5816d000a1c14092523985fa19ca764c4e70b920d347258765096a3b22376c6ed0e5d48de27391c2a46b19442ed86b4a4671a1436790bc8f331e443cc52318c0a1092917c5350a8a196a916c03923e11e9629687a4a45734046b682ab192d48a629985430cb547860e191e0a44f38fc0fc52258a76150c33491b4a4471904598501f8082407a896d12d07154886164921f807a07aa90ed01906620baa90dc1db05b1486601e91f8a42f18b432d852d0cd148563198668a427126471b8fbf0d350e9e1d3841ca423070c0e3825ea3a7075412f451d8db20cdc8e9851ca2a71b648a9520f82260afc1504f0d8922) (q (ReplayFast.packedGroup 6 0xbac1f1849513e63d4c72d4f5596ae124409182f92111330e2e792cd198601d47aa503f96b649ac77e5037941227cc323908c9db713d476d4f55892a173c5a1913514053b6e9658ea899870f8c17585cf00e601d493492ba91eb137c81f48f18d9e1a1427a849d1db60e32175c5cf07c60a8c2a6903719863d5447888f516922d5c5af807315760cc417f82eaa4a33814743919103221afc1ca8397018a17bc2138b509eab330c81b84970b9e3d545a6913514093d5624b85cf086e136c28687af0f723d440398abf226a2742661c3e30b9e40dc7aa813d0a9a2d5c21f84970a0201cc55d859b05fe1ba41cb8cc316a13d5681b849707c649440b484df0a1e1eac7028f54a4a340dc24b85cf00e6281421b91010f5e1ee47a889d0a06f01d495690370b9e2cfc5a1905d892a44d27fbce251fee008281bc5cf25793dde34286cf1d05396e89a8b1c9a3702240604cdd8d0a1b3c68d4cc79d52119424d8e0c998b159c7094cc38d9e1a147bb4cc18c7248e265fce7725560d32657c3751231173e77b85ce898f00fc26345cf85fa173a3eec6391d4a3aa401f90370d69173e1f191950b9e3d4c9288a368b9f0f8c2e78f5325b20cac96e925e8f971f8c94287ec8bef117c7df8ea88b9f3bdc1f185cf232a276c83e8f5313bd173e94784970b361f2c1f1928f0bee46541958305092e03bc2e792bf146d173e18286970b9e0c3c2a687dc8f97179c8148f4e8f7700f40f245f787c64a3c2cd83af0d0a1b3c66e8e5b20ba16aa2e7ccc70b36330430a8617197e32bc6628cc3086210dc14385ad0b9e1f2c3dd85f7065e4b76753834ca51f4a3c8ca83e2a5b71d941a951b1825246c295fc13d2002406474887b905de08147a752bb8d9e4aea947c075251d497e78d8a009d4f125495f47dd892a04f4195907d0fba3a9c4ef83510f561ebc1438e051df61ee492f52d9861632e296bc22d04f94b3e09e832b031d4b26251886ca5770c3c663528fa5764a3a785cf0b1d514afe3b1876b250b3a1c7519284a5774ab4758907d14354ace2538e76a55b3d4c1f152ab8eca394c79d528f9dee285a8cac4f10db63d2a813c1691c9540260ef825e9e4b0d246584f1b860212548394ea78f6a36d451944618caa3c921f1c00507c611845ac8491087e01d45a08ea700e62af2753c13d0a020bfc2cd86e9072a0e5c5a9875d81c2409a230c1d1000a0f8c5ae8a0d09be125428787af0f721eac702816911f623f409e91351f5206245b08329018a40c4303828500ea0a0c2438b41046e3d443f0821715790f8e80483e319fe1d74248843f000a01d42308ea71e361f8c7a892ac9e3704f42808e870f3e3b841ca839725562d7a753c1690c82138c78d8db488c340241f18cff000a3a9a1d8c491087e19bc23087e30fda1e7c75183b10a193c6e3d487ad06e63c6a3aec00507c633fc3ae8b57092a49f48ca87ae8ebb0f8c67f80050a0201d480484eb1d4e125c3ae928f1632190c17c8f93027a3fb45af87e30fca39c434e84ad0f3e0e541cb92aba0d62d42947d2ab0ebb00141f18cff00ea402475384f322a2127403981331d52195c94788f315764b3c3f18e871dc21d745af528f8c72125c002927d0f5e4a3c2cd889b226a1d7455f528f8f72125c3374ea789d605a459f813d092a49f43d587ad1c0a394c0c48ea7251d40261f1807519fe00149598a0309ba4afc3f187ed1d0e3a8c96b9141140e0384918440d8bca099a06dc0db1c490f8e002840d07c6128458f8b4d1dbe28121f1c40d0942139c8048005163e4aec320849100ea4b241ba845108c21e4c2cd8e8725ae05a403983e3157d4b5e7708a0ea593280c5a1816907c54aee5ad8ee1101246563dc8075167a3d440398ab887730e5c21583b887c7140433d83e2a0130744206c40d000a402403a8b5709222d2459f92c923294ab60398abaa013125420680050a0240245a3813d087e19043d4927d0f561ebc03a879f0f723fc459c5009a55a01d424a927d0f5e1ee426e90090c823f5c7af80731565402624a927d0f5638140b48b3d20124aea956c07525594b5617f89d0a5a70a0c968c05503f14b3e7a892cd80ea2cfa963c5670aca3a92206c005081a4b1c95582f916314b2e08c8c64a58f1034039830f19714aae002849524fa1ebc3dc8073258d402621b9009027a3ea4065818906524aaa963c07525822c447a88aa8a5871b8c663440da586001496392c9092a1034039913505fe2afa964c07305fe2aea206d2c705e604cc20652c7a58605a400292c725923b2c5af52c980e6001424a927d0f5e01d489a87b916863d4455f52c7800a4b1c47b88f300e604cc8d890310c0e0d04333805d1e0207e411b827ea58f4b0c0b48005092a49f43d587af1c0a1ee409e8fa9031219cc33a8329018a18e496492c70b3612740398133156a3aa421b92732012032a964c0612062181c333828500ee07e2963c8e311be04cc30391b1258b0a0c11b8f00a5870014959849524fa1ebc3dc92bea583190c7f652bf80e627447a892bd80ea280a8ddc67b23754aee7658b5aa013028c2e492b50ebe40247e952b983aa36fa95ac4eb25694ade27984d4a56b17243af8f150d3d4ace0028a0aa56346cc12f52af8c72118a956ca091fd6280a955c0c50c0e373a555c59b15554aa695487eca05740ac404528786064a1a3cacfc50f2a) (ReplayFast.packedGroup 6 0x594025803101154ba601992e78ac607aa972c0a11f954b8e24e886ca43f182414142cf859e487a970c435234d494678181230f3a1c4c0bc5139a27249421d6c3ad20353cce24e8f32a5bf1c4c4008e44854b35cc68982a51b013b3633d832f1d9a0d3a96cc4950a25105e3c58e87082d438e24e84f321c63ab2966c5bb0b6e0c8a95fc2cb23e134166778d05040a338a89cd2bf2272092c62c52bf84a2093462052519a22494489c52bd9c7e1dfa8c7c68509e21b443584ff989b610ec28846fd8dfa3b9a20bcff9082d037e06f918f035a12f42608423090a066a77cc6091df11a3e36b868e83234af435e8809101a11b438e84af03214af625a84ad1c02064295dc14303520682956c00b000e0a8429c81f8a557048c60f4e47865a391c74046c5865604f40b486c4a41317bc3cc470b891e1c2a81ed03d05a91f7626f850e8e371e2c70287dc85d71c6c175879108ce10628d3c4dd0a21129621a8fb30f5612928c7c1ad231d414e19d90529db7123476d4b63892a2d8a8a4c48f2291445608191a6845f0714117501788864452451c073114512ae21984aa8fcf10cc3f34e6d891e39b23bdc42b0ef51a3e19d90530c0e401c347861f0bba2a9a3e0c4dd0f811b2e80b86caa00b0f5c2e246618c6219826e0c13d1b8112960668435251e144c25484a508ce06348029208a2e345c41905297887a44f2947c4350a223ecc3d552858c2e101a261c4c3091141ce17a9072a05f0d048174f8d9c960d3425a8f8d0ec949ae2b68660a4d319ec92fc2f51d7d49461278c30a49b1eac28851f7807a07b28f3d097252e07b28e4c67b0d3d434634590d0a38f112422382a0a2ff08dc04a50538dae414a7d9c78b1c0a03340c7818d08d63eca8abc5610c391f2e24a87caa28b161c3345103807247da844c2fd06560d42825c0c51931411e222904aa07f1794204503da08e0b4281bc9911f9b10d459d4f7d9b4e35141218d5e9eab10f421889949e3f111c32f47a78f4e3e3a78dc1c923913c164cd854d132d3be607085049dcb17ac35a4ee38c8e3fb26edcddb0d3d3b6e26c845082d73c6c0b54e5b86023be26f9d0310dc5377e145828d12c914161ea842487c7110c28283d50c020f8a6c5c5051e3d330e21a80cd15ab1e2c70284b509622b521c3c38708bd27361ea91a291eb14141ea86011b8617742e983b091e30fe421048e981ca479a3eec0cd1bbe11ac20c475987aa40b2305c3410c15194e28286010761173e21a84db0a1a1eac702878b07190f8e8a2924c87770f54300850507463fd41d885dd0702370a1d8c5491bd63b921c6c3cb019a2b52175c71b1c0a1e443d59102854f0e8c3ae414d87c6173c1758cff09ee1f743298073054e23dc4798b191576166c181838d076205340ad8a0b07761f841ec8748876333fc55d83030b36282c1d883bb96ae191c7818f050ce10ec667f8abb0b3613dc24e8ead08be18e41b983bb072e2d441ea8748871b01cc67f8abb0606166c47988f7016a02b40818a0b01963c040e5875916ae12740958ead08be18e41b983f707760e541cb8cc2854f01cc32987dd05d6173c1f182a707620e341d88119054e01cc32987dd092e173c04b88f113a228244f9859b09b2191c63743b180e6194c1878cbd07620a9c03487dd075e0f8c17584f70bc21d2420384cf072215ac35a43b1854e01cc32987dd092e173c1f1809711d23b8c4e8859b0a02282426c8647027a0ec2474c49713e63df472d438d8232125c67f85e10e92101c1ea837311d223d44e88303071923a658b8b1508623f32153c0730ca61f7424b83e305d613dc2e7830f11d20a9c0a68d8a854f173c17583e309ee1f7424b865300e60c3c474849d00d20594756845f028247c4646836d0e920f541ec82a691d323a408c814d139923a60348073016a079408180ad093a0594756845f090a0504646836d07ee108c153cf01118e23a421882a69b170ebc2f087491762101c1ea83d90fc20e1429e88c7113623a42d5859b060610c46c549cd812e02b4478884b10921f823a4c4f713991ba6218874922810eee24b86711be60eea329c7dd092e0bac67f85cf07c614042a680730ca62d5c55d813d087e166c17f86e9072a0e5c5a883d522fd194e1f182eb0fba173c034854d075e13dc2f08edb080e0e443298dc49db7125c04b80ad1db63b8e0b484df1eae143a76dcbb1109246c47804cc388462d42478c4df207a455a3eec07505d633fc2e783e3167e125467f8b3f140644d47a98b42871b40dc50542eb8b9e0f8c1c688f107c646541c687dd0b9e0bac58c8f55141511f623e81451dc523c68ca8b488fbb0e346618497075e0f8c2e78edb093a13d48ca8a0b02d204f44788b5f06621a2c81f87e30fba3fb281fc49724a123c62e7838d07c6465447988f719860ebc4784cc387c646546614edb8a9a465458c438d8b9e0e348448edb238e2d1a76dd089071a142c66182eb092a173c1f1843709b6479428687af0f723d4c81f9135141137966f28db4871b142c66183af092a173c1f1838d11ce239450288f1226a2d321c6c50b198612542e7843709b614343d687af1ca61ee4844838d24be0f8c24e8495211a3b6a92fc4951f36283a1c6c3e30a16330c24a84db086e14343d790890d0a13d43dc849d075e0e32846c6391fd90e367f686390d9e0e32844c5cf0a16))))) (q (q (q (ReplayFast.packedGroup 6 0x3ba484b4e43838a070c1114e119c224af2632c16918ca390c0c552f99bba429a94fc1691cf73dfc94f87169a5718c497c4d039cf6353c69581fd1a0539ee73d8cf50406339a73dc1ff0412348a696ce7b0505347e696820b1a3d4cee0d88362a67306243d584690a194a7e72990a68ef70dd43bd43e389e60f8a8c5c5390b5539b62708e6ca2df06cc9874ae989d22ba287cc4f50d0a43e279ec163244d394624e8ea4994714c46d74c23995a090c6584c21821a45ba594c2dd19512bfe3ed8a85950a32c2571cae3184608fc6104ae3849609046514a85984e090465649a78a7e17b23edc23d017d05f6512817d23151d6e0d9814c82fb28943ed89a70eb62dd43da87b70eda05f45bb8a85232d2b2e1bb87d8950b0a2c4168afe8fb71d6c5ba87b50f6e1db40a181a500e62b2c1828f3d06991d6e0be8f7b16ed05f6512817d1ca22ca20bec6970fb60d1c0be8b750dc61d6c94f8aca82fb0bf40be8ae28fb71f6c5428b2882fb18e4320817d16e12a1634b83471dee2a140d48b75169a142c3ad86e315960c2c17e8d829ed30bf495490769ca3190c1808ae28fb70c043218e508eb72d345128f69150a05a426f93390fb61d6a99ccb4d1ed20cac54253359c12118a7b4ca25169a050c18287b51f0e1edc146876d134e3da41a64df59bea48e2571cae31ca339440d4918b9dee2a12728cb75092a39443da4ae38d2e001475d8a8482fb13b499a8e37023228942758ae302fa2d3471cc6e1231505f627693351c72289471b817d150a4cde0d481d09b1b125c7f6417d89d6046434b800502d206cc0ac817d134e1c247298e050eca36340c480f506a54cd631c86431e662ca2999c1331c6d4cc624f90512059454e0da830922a542f636e90bca65f06e40a18fdca3b30f2c8ec532d89b213745974e8d86523a32995c07913093bc624886411de1428627590a08e1f137c04e828b22350efe32083be82db1c3c389878510021a7c14784b102d942de3af84b524b51b2e85b86caa65305a4853532782723af2991c4331fcd3766274809f1bb14c7e27a84d49e2b3c5454e523b82e6050c0d2819ca3e7050c19f8fdca39b05a4197817f239a1c224bcc4970c8225e2080c2890201471e18e832302ea32327c3cf870f69446e88d85109d3f03140788e9f03452ba60b4809f085e2ba21c6c38d0e1135961ba8d64a3331ee483b50f781ba4352855c143263d0b3e2b682cea13f05cc348834306451bf61e586fd08294216279837f08053ee61a280eb0d9a133c2698429090a068a7cbc4e3233118d68e38daf0c6a1352652c085017530966528c249b5707240e38326995713847dc4c25984a2992652c6430c8e2a3a612c64114c109166528cab048a30926b6cd6d0185368e0e281c7050111f60a0847c9adb19048424ced82ba352a123cced213e091c69b4ced99e234441218cec82e305c40cd4cfd9b5619ac6d14c979f2e325a156c2ad05520acc67e42ad9a020ab46b64f979f2e3602836c0211c4a47ca736c43906ea39b24d7c5db20d926b62fd902c932f0bd4726498980ba01d40aa877e92bb0694777494b83524c3a0a9c16102a6122235bc68509e2463c35986b70c9a3e6491d40c38186265c4579045135d22be8558989129622bc4d680c3132e13c44ae49ad8186265c87b895c915f22bc4d650f78186265c4a58d74a157030c4cb894b13570c2481d495d93563b6483e895c9297030c4cb90ab0186265c76c895d092a252c89a86d7135d42ae37089aa9d7f0d6c6584e938dc242924d4c6e12155267e2cd84311c9d22be32e88ae81874c9c4a589ab0f6a030c4d7882fa1ee1eda416c1732645030e061882d264e26ac24a850f0f5638144a585e70f862572416d3271356137c4a5482b892a3a4a414ce871d01030e4d680c3135e18fe33d863b85fa3afa061d32912ba26b44a593270686050c7ee80c513561ed43d787b90f561e2c24a86b9105e20a4416882b05fa03ac4d492391cb619d431f863b131246c41bb806f133e0e5c2188c990b2a10641e887bd01854ca69938347030a06e4002532785fa3ae44ae8e4d12954c960b4875e9edf06a40a186d51ede3d2a7f0cfe10a914c8e19f8dcca63f06a4250931f25754c861968cbea63f4bac0ce531d867e0c8280dd01b0d994c6e36d84f10bc6300298cce530ebd4c5e75187b4a62b17742a446e989260e5c374531390da17da909c4ed10da484a7a6c0af016e0082792c3691e991d2e6648f251971148e29185270e96074a901d20308ca3aa41ff849b20252f7622284470992132c5ee53119912335415a8cb8973316bc5cc530f89423bca949c7390e4a1d3c949530d8b0a0162985c5e5080d016602d81f900b21222984c33321754c1e1e292fca60b2cfc981c43316a135ce12c916a9927329c65881fd19510aae1558c8b1a260abc67e42ab8556324c1568c9e85570adc1558d72a60303cc61252ff8c5a18cc16b4127821a049a97ec5610b554bee0d98f4aa147019401046d38672428a19ec33d0da505be0b7819a9aeb06d47a5438d8f1638140b4838c81af05140d280d70335328668a8ca1055635d297cc2c71b5d4bde199835c98df12446374e23838e072471152f589d213ac5b94e4f892a393a979ce530f5a144293dc64324f54bc624a8fd4a5df3fe488dd11b01f9395672a8e36a5db483413281e4a5d7) (ReplayFast.packedGroup 6 0x11447d7869d051e00ac25a84b10cfe19f42aa8b931d3e326420a839d1e4946661a086910a0e0dc4222927309a91c6e2278c9c85d7137c0b48435019a0bac38d9338a2931a4425c834324e544665748830a08f24ac3208938843b0874910500b85fa0d4248fc641123d1c1627687049faf0f2c48c4df59bea0d4a7c5c7b9247132be65789269eaf050c9124d79819a20da631c3cb085613a43af80a3201524261b6800f06e2006c4844c619a8e35841218da8975702d49854aeb89e64542562c49d09ea117a492c5e52109248e250922492431a6c84c9180923f1a747388f8a921313bc20189090809244e1b687f3158a3182484c5e5017123ae04e8f56919b12347eb48b78f5647f244fc8db11ae3b2c43842ad83f209f2152c2ad054921f619c911890ab40745d548278d1612e209cc87d123e22dc49181391242411c0d9882710aa12841b6800f00361b6c79f8c691212244c05d8c6290fb22dc49181391242215444f892515d623ac6bc887d065e0db434d854d0232295446648b78272248482381b3104e21546bc887d113e249457588eb06da0dc42758ecd239a0a2c04f88b7122613bc2f28402a08f21546bc887d113e249409c892109422bac4758f7f0e3e203c7408f47124535e609c89210a0612840a19225113f04e44908f6f15d623ac42a8ef710f904e657588eb10aa1ed43d787b9092a0db409c89232582233417e923920ee4d1209ccaeb11d621543da87ab1c0a1a2c09c9343097314240b9904682732bac47588550f6a1ebc3dc87ad1bc6125428584b909ee13d4489891f02723c0c466914905fa48e433a844f1af20c2c44f859b233135e61b68d78a29321543da87ad1bc613d448f850b09ee244c09c84b92292466648484a3233246d29a1c5e710f946662a1853b1ea619a2575caeb1246431c4928ed90dbe21f483e892095d72bac49084fb092a4d343d587ad0f5e378c3dc91992686247c21f86411db63b6443e82ff027a19bc3cf889f076601e44845343a69a1eb472987ab1d0e215434b8ed922a221f427981692686244c19b875f21c208b445b5199a69a1ebc3dc836d2332247c9a586390c864584466534d90aa2bac3da8920a6972bac4909349892a19ca8ccc85515d6248424a87dd23321eba1dfc495077d2bae42a8ed910fa05a457591531d962492575c697268e150c2998659123e1904007801f119a04dc5755343924a4d0c7e2534789da45429a2c91f25d318e48b0c49d22c1476e10f92e88273248426f8139090e050c43e816923b6209c9a290312685476e1f08921268e4d243d58e05031636e49a191db11d54d262888920a68f01d45e853458272215457087172653394c994534386622492262c4cb098a12227a0c4931e81413e260904e99df072c677531989ea3a9297cd3190f59389e2ef8e269ecf086c95f4779826639021dcc39706ea0f2c1dc877908293c461848e0782663c42693c2091a4d361e0d690f69aa30bf40654b0f865a36f2585c8b30ea514662788518960f06cc49f4b0381d63f6a57ac6db18d12b76139842094b707fc6a84a55860232fa529c4d1080527be0d790ea92ff0cfc6c345178daa145a3a9c9ef14b61d4c45fced901951d4e703897f14a629545858db50f6e1db43a98b0f065a49c44b287ab1d0e39fc258878b13de296c0a1833f1fba03140758b03193201e457a475394a629545858e0712fe36d43d787b913de296c0a1848d118222fc0b9834303461d4c6ef8ee315ba2b5e8d8806d06ed1d4e17e8a5314aa1d4c58549ef93de294c52a8b0b15ae36d257ed2f91ff1294e52a8b0b1c0e25fc58389ef14a62bd446088bf1ece0464098812b1bba2bf41bf84f326861eb47298179012e3fa4851534394aa1ed45854ddd813e3fe46ee81789ecf29545858e0712fe27bc5838a5315ea390457e80bf0876027c62a4a539c0e25fc52a8b0b252e1edc3b687af0f721eb43c18a551616124c24e8e0712fe27bc7b38a5b0286294c4b28ed901964d0c1858add1b7a48e419486391d763f740ac80eb08c63ab458183731bb22bf29a1cf6714b6294c4b28ed9019601b4031934315ba1edc3b682fd0286230445f834d065246c45655343819629545858e0712fe10f417a8d7aa2c304cc2314f6793de2b5e52a87ab1c0a179c56b80ca9c0f27bc52a8b0b00ea2bd424987dd0f5e1ee47a8916094ab381c0d98a549c0f27bc70381a914b63d9c77b80caa68312847d1c1a91da53d9e0da8a55a67e032c52a8e0793de12847698afd1ece25fa56bcb0b208a41f45874a55868e2b5c58581b30eb6295258fc4a103662c7a57bc143034a3af256bcad7034a49b452d4ad7868e053452ad0f714b5294e3d787b91ea10bbe09e901905dd22be56b8e9315ae4d047038af71f4601d405f84a11e7e074428d84bd0982294c06588af0f921d9472987631d0e3f1435e8afd096a429a457c8af1f2e25fa529c32923463e9c4aa8a5314aa027c2178c2aa6832b5c8528e070daa3aec52e4e0781964a2c278800495ef3aec4dc4aef9f2e030a0cdc14301ba066a56bc4a115ae2c7c57b4ad7a67e032c2508f4715ea00145288ed315de2b5c578c3291c0d2b5e27391a11f2e398c56b8af10c724cca99fc6e1261d472607590d49053472441487f4a193190c86444ab895611b42578ae6871b05a41c68f22a67b1e7c3c99266a57b)) (q (ReplayFast.packedGroup 6 0x33421a87ab15aa3962290c79907e30fc442544b985163b321f8c3f106ce03f4430885d09722194925880905fa148225cc0fd06ce0fc442e84b910860bf429087191b72059c8cc452190c21ee483b934710b112e6430850306e2111431f88650d2204f419582fd1d92392c429816709de13521f8c36701fa212c0b5886086cf0d9c41384b90d1603f41f886dd0d66148445e46b381fa12e4413836707e2431c359907d11891ace36e868b0a43178c827907a87e323dc7a9907d12090d9e41384b901fa061409c801b002a08f41b380ed07e221542909119123114862908169092a137c4088cf887e30fc442590d110a50fc61b3823d001e006c1f080bd10961b7440980cd014230721b3c3f11096431c1b343f197620fc448c88e7218e41f448e43f180ea0fc4216842b12190fc6051816906da0fc436e88f711c612547e587d711de046456243f1814608f480e816917620db441d83f109ea2d8c3598789195e06c46144789a5f247f2359c0a3121a2e4c48543f1814613a41e5868b0d66171c1f887890e261d7a41dc16911ee238c24a8fcb0fae23bc27a8bec904f12e434b813909e21b6c5d88f3f26362c2c80e88271f4a212c47388e3014610ac489482781fa061425c81390036005407688270dbe212a413d31b203a1a5c5858bb10db6148441380cd1839209e36f8822897322cc25c4521813a45e225cc0fd1ea612e483e84951cbe219225cc93110ba179c19787171c0a1c7c7298763101e36f435f88d10bde2ec442e8169068e003c00d853b002a24643af88bd0bc608b495c90c503f202ec140810502990d9e42e907d10c903f62908509028612e449185211d760d9c25c89310a423b6447b814302720dc422281a510ba20c4413892d230e2464217809f067e20b47ee88bd018a0a2c07e87010ed21f22413c3670a423b6447b84b90c7e24c225cc5211db20d9c1a1869112ba3e5425c883111ee21748a488bd0f8624b417e91bf0eca1d9c7298e710f7242dc83b891909e6249a1b3c5211db20d9a412c2f31f09205616182c508c9204621a842d10490d9e1b3852088333e2c3d7436786ce10642848143093a48921cec4f5104d0d9e1ce8367097219e4413863b11de412447e439d86ce12e433c8827083224e48238e5886cf20ec26b841902e6142c09c836709f20f841ce8811102a18fc430481588ee205431f8928902b1ed43d68e7102e621e419f927315ee20540d148798c822a72408c13902e6106426b83670a1613e41f0839d11de23f41f6c67b20910d9e41d817302720dc4222918706ce239c477833f1b9a2bdc06584a310464b94471436786e211148c3883b09ae106409c836707da3a8442943ed827210b4222847708ea14241b782fd065a0cfc75e81531b090d9e1b88445230e1a5c24a8367102224ac48e8865079610b48fe87ab0f5a1ebc3c587830f720bf491c86750c7a128c454891107de0fb445680a31c2d0e762a185330cb2142c3718905102224ac49c904710ca050c66f839d034a20da41dc4190a123d5a40ac0c5102910667a986910972135c24a836d0a1e1ebc3dc84191076212c43092c124724ba4423483b8d2212e426b84950a1e10643d787b91ea6003c00f801b002a212c430927510ad106641d86910972135c24a850f0f6e1db47a9813910f221ec216841890f721ec4738aeb11dd21ee17e914912ba21ec8df80c315d6209243dc8b915d622d243ccf53068605cc09c88fd028625740d180c52292205220cc6910972135c24a850f0f561e2c2858f5307c213e420c87ad0f0604e443c895d104647648a480ca90f31a4425c850b07c213e426b84950a1e1ebc3dc87ad1ce2394c1b69239216e18e423181191bba45244ae881888331a4425c84f3068605cc23a847709363abc0d185ef018a106241dc6910972135c24a850f0f6e1c0c1a18173027220ec0a1895d0346208c0629149086a21be065809d01f520ee34884b91ea6135c24a850f0f5e1ee41a181730272050c4ae81a3018a452493a8815918220cc21a870e883304e45e890bf08320e5c4834521907622642908f531121148609c85211112205441d88990d22125426e850d0f5e1ee4437905310ed21be960887106da0bf491c90770c722ff240ac4350862205403a8878907714844448f891942224433d883b10f62bac8248880907704e42908f89066622246508891092a47f43d787b9258221c4184886f1075328600f800f0a8614cc36e90af20760c34184815903d621c41508ca09f13222443b8c6385fa0cb496e486f8cf6148444484950272006c00a842d23fa44ec3d685ef1ce2428464a886f102a03b486a4bfda2c22202290c52111222ff40b3883b0d1613c409c8bb11e7e1b6c920887b10f21acc43785c718c5148634b93470a4221dc17e888110763e4492288988a433e24290888106da460434d85430a661a5c32d8e93859a4152290c5210f3313bc7d289088a4320ec09c887b0a423a4c3cc86411f131b7c44845218a423a4e43c89ab836a3a4a290c42b072e17bc1e584e50dc2148409189ab10e114867e88f890a4146d61508f0e97fb140c1b8844509e22ff245bc493115a1e2c45b513b89b60f2c89d50d5845a0a0c1948fc5101a3a8c9704faf8f6e3a7e38180fa8cfb19ec2df4415a65e43521cec48d086a14443db876d0f5a39c46f187ab0f16) (q (ReplayFast.packedGroup 6 0x74c5f8422784da2f5a0e9c07f17be09b403f8bdf04e22f5c1708bf6814f092c5e24025804a008c5d1407f974e074c120807f0046089c5ff8c07181e03dc2d783e9014e1bdc30a86ef1806152c2e6422783a608263098c0e83a7074c5f78209058a0af41128443181a0a44601855722862fea104cbc50412089c0fe8bd6844f0a8c120807f044e452a104cba703a6090403f82a300462fbc10482bd0582302c5e28c0d0ab615645e0420983a62fbc1518297055e090403f8c0b17e22f142ad8e3504110abe1628c0c852f07141128447088a110c14882971806161410a85630aae2f742a48bfb203e176470442978c720b62148c66b17e109e607b8bfe845708145e541d3848201fc0e9822b178a2fc41658ba7055e3032115c24100fe0a8c012822b021a2e9a115c523252608aa113c2270e41074e120807f044a06fc04b82a3099a1324222844903a6089c39082090a4a008c0868291052e14a429382dd05b608ac39c86e500862f5c0e2858b04f207e404a82770042076c5e4452583a60b7416d8ba504ee2ea2113c735044d074e0e98c0a855f0abc148c6eb0e76089a0e9c24100fe156c39c87350e860bf414881d3174d082601282090399074e3a78725048201fc0df82a30046043414b82dd05b6149429481d30dca010c39781fb0b651cbe710872f173a2ef413a8bc88523090403f855b0e6a1d0c17e8c03041e0a42397c5b3042a2f5a2d9cbbb17ad155e5ef81c322d608f4456872f0aae16cc03f8e1d0ee21cd42ad8c0a8b670f9c5ff4557915a45ac5ef807f03861cbc11e855706d206fc2238445174e302c16185b317de08ac31387390f7a15c471348ada2d608f45ef88ad17e22e9c1618bef043222d616e8bd6915b301c227807f06fa1dc439a8bda9153102480f489f806a3312397c57f0e5d226619f832690f7190456c472f888e11142ae8f608df700bc222844901064a9a068d15f0e5e1bec0684249849221ec62c8243187921ee124824f0482350a124cd5d1882092469b487982fa2d32159c4bd08410ac664b82b119160acc64f486596820dd45ac4317862e3012122cae3048921860b98e5c90bb137424a90911fe521667448ff290af190493347bf8a9615cc2e587bf0b39182e348860a8d1f14ac347483b89c620ea290c4e70a41215624c921290a7136c466484f84862e62157c2af18410f6e1ed89ac9097137c97a40058d2e0012423c0331ecd0f7e12e911e8127024c1ef452b9742003a235c46b0a5520ee24890ac906713cc8f34831827a4872206c0b50819209e2488ee2904713c4920481b89da48fa409c4f5246920460ae82228f3310ec97746cb813e139c7298e71214e05e425a81191ca91b260b48e988d8304f4632465b805e40d22e7c03d059207921c3c4f3070d08062e7820119ea081468c4201840207f46b345cf9a6a348c1058ce68a77173c29d8d050406081c67b45cf8b9e347c104820d1a49173e6718ce1041e33a229dc1fd0402296a290c42f23b114766228c35049a319a27eca8d0c822a4a1f8ceeb06cf121c75742eb8d9e41ba09cc60f1f7103f61a2860f01d61b2c7dc86c12035026e3078143068a03ac7dc81a309063f0a00dc6850d9e1b2200ac4e5013604840bd400f81fa04f41f8801b01fa04e41b3800f0029062e1438f86802b3bdc285818502d21ed43d58e0515ce0bac0dc818b06524bc4062907d120a181c29d8015050a0db603981f885d705340028822803703f41f8800f00363bdc47b401b827203f41b383f1001e06142a1801b0a6600549a386590eb603b477b88fd11de208c32080cd190e10bc48488e6801f03f41f88367027214748228521001e06c40b482eb092a0db489a893886db05a40d882eb2452061444f87b50f5a394c1b68de51e4e19ec79d879912550bae91484fd125a24c446884eb0cf6463432189271c8a2ee457587f51fae12da007c3670a42411428e83f101fa061409c801b002a03b4007892d10622344066865a801f1ed43d58811001e20cc795881a801f05a43da87ab09be125406682eb0b9e4a3c66185ef0652003c6f28f2712362bac494400fa452003c00d88cb050608b457580b92226233c60d48119272236c41b8cc31e4d1486822851d01fa0fc40b48367027204f43fc852120fa35e497847f986121f5a3ccc49d0ff11ace31c864122c2030a32dc2a30c8648a46424521925a3b2c498451d8a860d9c299851d0cb60db432c8e930d3514764d5836d230203f41f8816906ce150c00f81b50a4224a4765892b066e14748a991b48a430fc409c80fd06ce13f421f84910a420e5c359813d0f3e11b43c987191e063dfc46b915312711ace32081b519a914862488169121e2a6446491531d9624421f8c3f10a4204e407e83670d6621744298861001e007c00d8015268e1e6442b813d0f1226ac4274789892210fc27e839726791ace24a813907e21484429836710c247f43d5878b085a139c07e87990f121acc42789e310261f5e0d892f68d670fc41b3852110a604e428587d700ea1aca3ebc8610f3212548fe87ad1ce2454425f84c1239641ec421479986da18e43218641108e458442c452186ce0fc4430852110ba137409c800f003e006c00a8aeb10ae19043598075109e10c41998c950f130bcc84046b386ce218400a801b003e003c42b864110ba03f409c8813220e) (ReplayFast.packedGroup 6 0x46aa4d5c0b7201124e66ff8260925702d48624929815a3db2491c5e5257124768228a32922f08b484f491581d60a0a43ecebf1ac113e64168b08875b02740bc433d875a2d1c19e8b7110fa2db483e8ed914fd0cf619e8a7f123a41145a343ad90fa2db448a8a1e867b287c43e8917067a13e436b83ac922f21f45b68915168d21f643e86d510fa24ac48b8b6f0c7e2dc21d6c691075921f64948a7f06fa130413c887d168e248c1a28b709247245c491487d925221f453f4929922e2dbc48e8b47036a1b8450f8f4b02d212fc829892892571b845a349299d962dc23c7c609266112ae255878e922f1b7c5a3891d1ef629fa1d6c1730a120d0c74e83ad1b8d24562858b6d122e245424a87b505fa1eac3d787b71d0e1ee43b692390c7224ac591893916de24a474080c306a62dc48df828d1d662be4563860d1313389c95c493996461ed43db876d0d160bf448b8915069a1f2419482eb16e124ae48e8a7f16da05cc3da87b70eda0bf4495886b089a0d4c061832916de0a2c6e68af89257287c5b6886b123a29fc194923a92532db4494892716e124a648e895d14fd249e196882a924718fc5b7491d9dee287a48dce111c7e19a248cc4ed1f49244e2778d8a922314ec019920c921f00e4973490d886e44f244cc68b1131242e26083249213344c6af824b18b5241e24e84432022346a47ec1b121b1239e0b1898891c714c48c548db87be0c1c84748d7800e004406048d18d160c92467c30d2075108e1b8842290f721ec6b048cd842a233243dc87b1a8d23362c292d09197229413f41ff919608640ff8d5303fa34ba0ffc1ff1a4d232e6838cfb0406086467548c9994e2316656823f1961011e6a380471ac123061b783710842003a45ecd4b1896093c6bf48b98532387a45ac36f06e2403c00747a3810e1e8a456c1c7114922a6452861a914f340469c823f1a95108e1b78423001d2296304800f22d922862f18dbe913f357c62d82411a8921ee1208c5c90c3005c00580c08f7f110c98f4137801a007409b47bd82463c0c6f09108833f0ddc0cf47a3805e03023bac0eb001d1dce1ea86008ee313d47ad92bd26311d3e27a84648e874af4752472589be1c9208ac00b022a38c239dcdb30e111cd62c185aa8e5f005c00580b88e4f35ac1288c468deb1bd46214725a0ea05fa004c009222d1c8e83e89ba8e4315b47b947078066079237cc1cb148d1bde04e92508deb317c1268c328ddf30e4126824b18d91bb62968e7c8dd70b2c0f3460d8c1a199c81746d9802e44a2336c31d21660c8a314c68b0c4f13dc77245e9892a3fb22ecc53103d5172e3458ff68b670be47c94101813a04022d7cfaf204116b634883268af7022471e43ad88f60eb207eced901960cfc2438fdd02e603f400786911b5615ec24a91070f5e1edc3dc876d258219d491c83530b26377c56b8639067e121c7ee8ebd0cca11d443d8559213e36bc135858988c63d6c408457b9db235422adc4eb1f8115661a188608aaf0b148f845538bd6227a294c4f31b15149e26f92f302f1149632b8ea88a470be491544cd838a071c13f444d892a190c9548fec888b1b646ba440ba58e186c1f5c5610abe3a921f4c00b00f50df60d48f4a86f726dc0d489da852f127466c4279828606a40ce423b8c863602115c25f213a1d4a113c5690aca0ac20e6c1d904be09842f480ba824f0a344a740cf9b661e4a053c33f06f1009616c86a70aa1008e11380a70546008c01280cf039a1c8c3a282790525033e0118bc4814f008c053407f808a1bb2011c23b004608f489082ae804708ec113807f17be259412c8c0700fe2f7c113823b12ca096425d822b019e0a8c2658297057a0b2c35a8ba7181a302c5f78c030c4e07042d685530046110c2b9837b0c8222842c48707024d0dee4538e16852f089c11d896503c208ac1bd8443088e0a5a1bdcbf10976132c03f8bdf044e08ec4b282590d6a0b1434b80cf0456025c264844318162e9c6018bef0f7e172c33681c1075e1f3c3a6877308162fec1be836907d611341da8e170c52208c85e923315922ad40be834920cd0a5e32c82968477076c0ee822b019e01fc5ef81c7088e1114224847908f6018c10980210b2208ec2a442af849e301a14bcc0317e219ac606422b812e12ec11584c9052e102c11380cf0886087c8b5823d180e2e9c6058bfb0aaa0fa401183eb0f9e2b1c3b9844f06f62ecc60682af075e05745f78bf1114a161445a422b80fe35cc5ef422780fe2f7c0fd84cd044e09648904227899a08ac0fe82270c2e2f3a266c22b03fa2f141158203037a033c04b8ba717e2301c60582bd059616b42bd829717de30345fd86270aa6113c1b487a30eea0df2115c22b17ad0fa62d683eb0b9908ae11582e50b0a2f141058c0285cb07ec5f542dd93e20cc44dc422b83f608ac5f542978992110c25d88a88523071c22384450b7615a42a4422b8a5a07ec03f8bdf038e11142248033009e2e6c0f440cf80fe2f7c13980ce844f07f411541d3840a4562067c291004a033c0e98bc5047a0a8c0fe81cd0e461d145cf80f10525074e03f822717bd033e03f8bdf044e0a4401281d317e2033c0fe8bc4819f0a8c5e28b9f008a03c403e824b039a25943908727061a1be437a80cb019e3934715429180fe2f7c1388291057a01fc5ef826d17de2fdc1728bd68523)))) (q (q (ReplayFast.packedGroup 6 0x12d41b98e71255e1a723e3c09f0f8e3fe2614cdab06f130866f58fe0983b04ac0988376980b10b460290c098370e0c2314c0b8982059c785419b834a066a602c7b10a211fc67ad87f097fb0a1c5a392da97ef07140e3827c97e33ca41c343b9891e10ac1dc434f96160a2c1a74bed89de40fa5eec00f21b5037e0d9814301a6037c0078f0097b718243314bd38982134c5e94bd184de364a5e7c5e32189036606c90db2366077c83c492b8bca24aa5e5c8a506e2416c00745978146269217dc2fb0b2d1c2e33d870a979308b40ef826097831b145334bbd83aa20fc7ae82d09777075483c434f865a2c2c1a7891d0ec612d476b4bb982e60cfc6e54ba981d647ca22ace6f08a92e9627f8f7f027a38025d1cd87152d2e8617a9320973b1b546344b9b8c0a37ba1f9c44f07e5183e5a3876483434b4c8f5401b8342183c00d42eb89de3e720d0c69105d504e61a28139219a003c0cf4139868a04e4075848703412e666448ccb089e33525c1cb831d5d2e4e1a18dc697070d0c2438fdc864f0d0c0b9832696fb098448782648eff004c0a0877e96e3098491682648c1f181400745ff8c1e003c2ff4b319a9635541708d20965f048c865427986fa130413c4b2b8d2e2be698d8b0a95ab1b6c7624aab8bca187251dca3b1fe52a1e11691b1166129de42e917a94b70d0c20a4a2f894e3a6243fc22d01951a7e734869e90bb217443f8ed9138921fe42e9045146621fc99f907d145d21fe42e81b510fe28ba42ec85d12471b7486c815d207521765558ed9151e2a1c57c833d1246030c04f843b220e296c3d687b706122d1c3818a5723ae2a4456a885d065217bc1168283018a03ea491ced915562a1c5478af9067a06c403a8a77086e44fc3d587af1d0e1ee4491830d066e0d747e38a9095572be419e8a87155623f45be4aab95f20cf45438169165e2e0c57c833d150e3b6427481b100ea41145958437227a1eac7028b7125ee0bcc186927b1556393a5c1caf9067a2a1c3fc8b7d81862dee7fc93290f592dc67bf8b86804b00941304a879db22be419e8a870dbe23f48638a8d01864a7c5c24a87950e2dbe0da933e927324e46e245758aea09825b6c6e1036e42ba5b3cb6508412cae5958a7696cb133c2688320968f39c472990b69663075402f92b084ab0a2412a4b2f95fa030a57ccaf9135206d457c4b2b96ce3b7c5b24b2389d61b2432192de961f133c268907a95f30f8420b8a2f21a22a1e76c8a8d02d22e0c76c8a8715192b8e6bf824d1a012b261448d60950f41147658b8494c312840da8ed2935735841ac8d54924729dc7a88a44923b02741458f4291df12fc267840491030d6c6644417867a105c4778a09123a030c93689c502860cfc0b981a301d6289c21a92d90f6e1db417e87c914663d4c518844d237e27ec4f591b11101247657b926d138923be76c89c510ff41f448e470f83fe14ea06ac0ad07b205dc06a917e882f26ac543850b067a105c4778a61236221fc0b98ebb15ee0cfc99780c301d6003c38786910c1a40c46d5866506ee2b1c801470f910203ac062892315921c3c21a8b7d1c8e2dea564cac90ea5248e146828b12462204564c63f16112206075800f067e2b24877837690ff21fc4408a8f092a0bf43da87ab0f5e3a1c3dc8e81247219d454886390b2618343038eb30c3a2b1e2e9931494c30cf447784170a16296c0b98ebb15ee0cfc99780c301d6003c5309031158e2b642ac828b013a466c3978c4095b303f43a94ac78cca1a446d586070c1a17948f58ac125a2152454cc5a70c39298626f8af9086a14443d78ae30f722e1c9118ac691df105c26f850b11da23bc5378a9902e6050c75d8af7067e12548d880a7265e030c28780c501d61eac3d68b4f0f16394c21a8ad922362b240658e99051212cc55c8fe714c12b6604b809d019617948ef4ac98bca21ae05b91de882f142c27b868b0bc22ec47a9841710d646c46e28639159205cc0a18ebb15ee0cfc4168c130642029c99780c3064637fc719826b00da377c0878d2122460b846a54ac995220cb4564486b90d62bdc0618ad9262e1daa56ccacd0f9213e2566c28b232d21ae435832d1521105e7a985e109be142c5378b5b1d762bdc19f882d092a4cbc06180cb0a1e0314075809d0f561eb45a7878b1ca610d420b911b0bde0a2455c812515b22cf2491cacd12461d4a57ccb2b16fa49a45bd4ae38f6e1db43d58e871d022c3c5974ad99fce12cc74c4ad786020d4a56aca9110562a3a564c7cb158f125491c4a6180f22cf2435c86b14c12b169348a8e950f26ac758833d11da23bc09e8a8725e203149188b4f019a030c7a98a9923620d0430392c495332c5c2268b58950f41f45ad440d97561cf42064a7f8372335a4d5c9ab0679287e2f791ea885310a400749ab9db226ac50f90451521296e547844d14c1287e09e8333143e0c2464a80c3208a4bc406280cd1fb62df250fd0d1208a2cc42268b86866f0cdc99d49ab9db2417424a90d1151e16cc530882b061246c41948c950f6a1eac7438ff30bde030c3d68e711ca61e2c4158329092a16cc530867b09be26ac52b8e99013a391434f84b302f218e42e3811905b226b452281db024a29dc21e8a1f150e3f6c81a8c54943f17bc1948c99018a084c14249ad85120bfc6a549ab845a17948f582831356431495c8055015e) (ReplayFast.packedGroup 6 0x128437280430d2e1b6c57a931b22de2c2c1a785bd0146256a372cf7b00851aee6d68ec118d515ce36d8e8487e74aec3ba90aa869f1b6c74290fc80873bdc4838eb9069e33fc54181b30dca010c547832d05fa139424880430f9218ec65f87650ece12d472987b90ebe05fc3398b0b012e113c83c901f19950d3e17e89071d72224444686bb14ca010c54786e512c20d3c11683f3051a29241858bbb257201b40ea85e50bbe154405d8a830232020c6558639107e0a6c71388a503ea0a021f9c9070dca0d3c75c82fd047a0cb40218a8f0922223c4458df906a20fcc2c9876315063a1c35f85ef1555026617e832d09ca12443e4863b197e1d8c3b28767096a1a0c3408121023a3bec7438e530f721afc0bf86730cea15cc04c86451f1e11ac09f919087e7027c19684e5092237dc6fc83510c7a1d8c3b28e871ca61e0c73f86bf096a12c470b83f31e45265e0fa88ca920f18fc37244558922190422a46e59dee241c3729245174626d2483cef7248a241c372899719fe05f46c382fd10760dd403a8a7c932f3ae44b146e59dee1b923f7c3050b3649e41a946e5a48a1b9475c8a968dcb241c35d849109ca19044cb8a670c82124417e86e52472171c3f7876d05f646fc52592b914b9265e25081a91da605f461a87e52471241e77b89068d77265c56286bb06020a8c02190b1018633fc0d99195067a13a46c38c251ce62a3a562c8b315892b5e36d8518958b1aec56286bb00862b5c2728f031e321e5c25a87fb1e26258458f8a9695af030c58f8a90958b1284021814303523dbc7ca8329158a3c0c3ce876d1b792b16151834701862e1c6db86430232310a35dc6bb158a1a5c98d834e958b010c35d8eb9060242c456246bb8d762b5c34b8b2724a2027457c4b2780861b6c7b58f5315212b5e48384e51e063c649288797096a027c3fd817d1e263dbc541490780863ae49228a908d770c04151804309de241c85884a10a362bd40d48c25151e19ec54e87f50ff6200474387b90eda1aec33891bf0bde164c5558a56920f010c250890709ca3c0c78c8797096a1fec7898af509423e8c5ce8a96920f12847698b9d03522a42021cad71d72010c345854d0d2e13b428186db19864c6c585890718ba02740518ce295af010c24c8af4954310b489d438d885e0e32177c33105dd2a2e46090de94ab02b47054a098a5a426a4bcc1052069225e1b78bca912b06d478343278d220c9a32dc1030cb5224e16292049037217450447cf893a317a0b6c4e702d91bf68778ff6832313fc0c846e589c62c9a240c42f0df911f6240847c8d6f1b3c35b46c99182375a215c42b12f119fe27586c88b9b0cb48d0454b89da12641338261010e3a2a021c1d11986173402181a919cd010e17e854b1542010a2a5c5cd0352010c33f81330d360cb41a786e5051a2924662854b17751b960d485cd111a4d1c33f84ed1e66195c327863902661a6c17e916d23620dcc6fb8351092e1d9453d878325920dfc6eb8a831bb22a2233fc5cd008606a4661867f131a29544b0467f9dee17340d4867f14c90e9e1d38e248cff173402181a91742497c3e48119096a1d943b38e371ca61ee431c90a719d248e22e6c63f0085152e03c881a808749140d480431dee2a5a1c2c6091659047e31882968237022474540438352330c9a3924509da010c79981330c72195c32782fd19d61a6c77b889522da046c8df834d05f629741948a4b045a332414190ff1775046e77b87650ece1b2c3dc817d2472390424b8a7c80870bf46619245035233ac9a383470086046c43c86cb0fca0a3477b8a6714964b0424b807914f9046e0d4849918be330c675828b09d6110c77b8a67112a29742f28ac118ca125c96087e30fca1e2c7298e711e2649fc25a867902fe244c07b80f11fce2a2a021d2450352330c67584eb268e13b424c850308862f0456b86430eca1d9c7298e710ab61b2c3dc8f13051e046408d811f02fa19c425a86790cfe171c2a5869b1c6e0a5c62f83851c823a640bf85cd245e1e9490592170c62025c04c87cf12261dfc67b84090042134402183210652392444b88930dc93416720817c95430cbc8de8cbf15420d321a7c32d05fa4acc1a74cfb9bd645b494140d9a17608b414c80d9050533e671f88ca99ef05dc1ec83b099eb181c1a284cc94ab0cbc1808a551b7a409c550c1190ece11a471b87b9154133ae77b863f12c533a654184971c8229ea673cef712c1338e4c3899712b533867ad892099bf19947304cdd81260c8a66ccfc9185133262f2822d21761a8413082c31c6d331611691d307fe4ae2661c1b303a10e1e3488341064104d609a8386995f1784560d0850c1f0f64720812b21450e760b98691068636ac1ce8cdc8a57183c8df43eb8c0e0d0426686650c1a14ac34884f3158e2b0430e83eb154d31b61e58c6c923704cc24e844302e6050c8d890bb045a2ea4053927305364b24292891b11952f2e299854317952fc60718bf106ed328636790f8992f0dbc1b88428949f1a2c6144913949e38944894c8b845a2dc2643c997166932164528d2c834308b40d04c6d88563f9a633c5c901464ad485084b31d6d31969348a7c98bf04c41c34c45863a42d41914c438ab61d946de4c3d9dbe2cd261ace531ce2395c8534c33851a2b3a614c173067e30a257ecff91bba2bf43e387ad0232)) (q (ReplayFast.packedGroup 6 0x36bc2d6426380862a4c3218df506a6125c131441b80862a4c321828d05f61fbc131c76500862a4c32184eb1bc63c0c5468043152629e42ad8c35023203f67208a8081f303e475080fc84a7178c6e240fd81fa03e20becc33136103f657b82fd065a05f407e804302e647cc19f80c5069a39dc7638765096a129c33c8e530ebe24744d289b109ee0c8441f85e1058237120bec32d01fa0cfc0b9804305fa08f41a68e770eca1d9c25a84a70cf219ec72987b90ebe24746d589b1134a262c85880c30f1a3ffc31c8d8d134103f657b91f3018a2ea419682fd068e0d3473b87630eca12d425886790cf61e2c7438e530d7e17bc5dc8753021e010c580875312fa010c8538afb26462bcc2f0812481f303f40be80f904c6094c20d42638836098c04d800f068a25743da87af0f721eb40c58495102e48e48f991b10d22181c43480e70d9a25cc4b78475168e2fc44b5441b84c60d144ae818b047a106c3e1895d05fa026c00783450f6a1ebc3dc84950286427c2ac90ef1d7a47cc818826b047211d43328aa70ce636bc2d386390b1235b220dc96710d211344b942638f6a08963db876d159903e60c580f9044a098c0398143106e20d41c1c173067e46c4036837884c72bdc4ba42258ed21ed43d787b9092a2bdc41a898f05fa3c747f680c30c721e3207cc7b50f6e1c0c3b687ad1ca6137c0a1828b1d324a440b383290346031407c417d81fa05f411287c304c6010c4ae809b001e050c4d882fd23621a441298c2912e20a1c5fe8353134a1d9c3e787b920ee030a131c26312ba010c4c5830121620e74061426392ba010c4c58301047a26c43218173070e40c485886652336030c6d7872f21c6165c4d28c5b0b92439c62c422581fa08940be42538136003c0a191b10d2201b4614422585fa40c4348809b001e0d140b98dab051602744ae823d00860d4c3b287670e7e1ee4131909f0c0e089411c8253154e171c30e85930b4a2d8c33a426388ea1a442848a7d188105f6021817d15ee26ca0bec17d05160274077823d04c614240b991f3067e1a2c191832104d62cc45f38c41058202fc7178f3684c7010c17e817d051624c4497814317120d4c3b2876702e60cfc8d88b470f721c041bc417d80862cd40be8043013a49445c28301051624c44978ba923e61e345bf80c5183a18e46fa804308ce125c2408d0516d105f6021809d166a49445c2830101de24c4497823d02860d1c5c486e30a5631740be872f0f9e029e0b980a682c31b8c6c140fd883605843e186911752003c57b87b50f5e1ee424a81432062098c8d8891718521d4c03680fd12ca0c147af8f5120ee1acc4bd83830185098e57b84f904c61d4c226897689f340c456c8263a06219940b9838705420cfc3488dab23e6038c5d4800f15ee098a0b0d1f301ce2ea4007833f0f6a1ebc3dc8495068e0584416810f11860bf491c86390f1a13e48588adf23620c2c2e5812f24351e365d4800f23e6127427a8c1d1d51058619f8af70f8a1e340b089808f8b072485d88c28f1b1da43da87af0f721e340b0875324ea2c220b0c7691772132c0b981431752003c8d880a703be04bc8f980e7067e3af43da87af0f72125428492390c720b641858161244e1e6685d829b045a232c2ef8bc88f1b05cc0a18ba9001e46c405391f301ce031419f8509093a2fc4036817d013e1e6448d8dde8ed32bdc3da87af0f7212543c687c50ed2263c72d89b48f8b24d422688d88f1b1ed43d787b9092a48e49118b37104e2e1a3b4d1f31752003c3da87af0f72125424e8c1d19823ab4231817d06e61f1a20dcaf70086106c3b4426384c616f220dc41b1752003c0a1878d23621f1448b869118520bec03689648f8b1e3420d8043068e2c3441682fd0dc60bec6c1830b15a11e363c6833f02e61a446d5804305fa47cc0718ba9001e2bdc0a18ebd0c0e21a457c902f070e19948cd8daf04c62b6c3a9872f2162190c1918b0504d608e4871911115f6169c04f88110ea2316a131c00b0c0e40bc332860d045a47ac7138a9919f602ec10982628f1b010c17e91f3018a2ea40078b0d125e2cd45bf882d21622e245c284eb0c8630743c68fed0fc61f943c58e71186a49fc0be93231c822da23c6c4eb0086119c24b8b691c8205f461a878d248d106e57b804308361da64be891713651c064ad817d0f9e2e1220dc41b23621da438087670f7247cc07380c51752003c19f814300861f1448b88690d2222ec58090310ea630a417e847520ee01b45828ddf17e23b9c57d47c59752003c19f8509161a24bc416891b05fa256c5c2441ba3e62ea40a1804305fa1d9c3dc87651ce21d8c3c580c5067e05cc57a88690d2240c41c38dab052a2be40fd8b2d16022b6c3a9864324fe396c20d828f0ce24c8c23392470f892cb6332860d0c0e1d9c3dc87631df6003c8f58e2703de0bb42348675164f164c30e4af9868e0cfc818847b08ea039c284830f244e16f46ef8b3095eb1d9c3dc87651ce20d1c5868b3516fe20b45c486e30c86106c14790690ce103e604e80f8958b08f411f8241194e3f3c6134a8f8cd6356a2cbc09d0b2d29f605f84f3202d256e83b8b88920f13cc799488d83aa204241fcd771972066463d47759d5a3832372c5e10c39106e3b187650ece1e2c73887b924fe106c2338e5a8b7b183430381a0869f0c2c5de40439dee) (q (ReplayFast.packedGroup 6 0x7c5af8ed915290ae615c834d1c720ae600f8eb914e9062e295818b05da0ae45868adb06ab0cc417c83550b110ae629582b903160bb41c3885d05e642c459a833106a90e1e29582b910ba062c17687d709ca05a43ef8b35131639ec2d68db3164a1c242f5817f012e431215cc52b05da062c15c868b066608b471183a70a8631121aac355070d0ae615c8333045a438418e811f0232156a08fc49d023d16b661e8b3285730ae4498892f074d0ae659a82f91712190c275849d02d20ccc11690e1063a0a5415c8119023f047c75445899972360c1ac8d768ab705a42348db30e123cea295c2ed0316007c5af852b16320be400f80cb02d211a46d9831f1062129c3f187090bde3cd433885930bc61872295c01f16ba3b7c5af418b9656062a234c3311b810d2e3ad89828237110c08d42ef956a2ba455b418b85da2dbc0c5801f03df2c6c76f8b1c8317007c06582f903160d2c17781ef063d119e19880fc86970ca40b4801f01fa0d2c661899b1cf6370418f9001106236cc5a584a70bde1ee438485e51e6a3eec30e418b82d2007c5b0818b0c861d6c09e899d08ce3ea40c48ae7065203145aa822d243d119e00f87170e32156c36587b902322d343398e41092e2d0a1c3c8811b290bb61768b2b070e3b6452c888914c622140b0885d074f1a2c24e84f5045a0ccc85d8dcd0462311429886330c9618a4754931902620e9c74b438785da2cac00f80cb105a29c2176c01f05da032c1c38ed914b10e1e1768753003e032c0da88af1d7238e45268a5d0e16295a176c387045a119c199831d052a3b645318a93152a190c2d982f9153a11a43fa8efb1d0e0bb47f981ef83de287a233c01f16ba2c644798a7111ee2d7c57b8ba923e6190c0b085b313322d440628a9d16ae119c24b87f5183a2cfc3c58e41248e2d2227cc64915390e1e5b78386883706d477643879d72007c52f801f1d7229cc2758a750b66058417c864301fa11a4233849714de39141948a6909da1fd43ff87fb1eca4b2477d878b1d0e1c443dc89591fe619c42f785931d72007c43a8877045a2aac8f5828314d607bc0628055013e0bb49238e2502f20a545368119235a1b221a6c16110b90d2e00f91b703160bec5ac816116350bee2758e628317007c58e8b5b02c30be485840fd89d63ef207cc09f156902666258d4b04963402021c65509ea094a00fc04301f2007c0b0832901320c2c1a3915d0e95026604c87b50f5638142f382fb02c20bf4196834b1ea602643da87af0f720bec0b0832d06961edc3b687ad1ce2394c07c83531bbe40c423a80fd00ea0d340c58a49216e41dc52183eb14890d364b28f5114a103f604c80f901f90d2e04c80f91496062c52e42fb82c20ca400f80990f6a1ebc3dc87ab1c0a125407c85bd05f6179c17e834a85f7178c17d434b865249cc91c832d0c722a5c799907715210bee350810e82c33bfc04c410f97a6373200fc0990f6a1eac70285e701321ed43db876d0f92007c04c87b50f6e1db407c82fd021e1ebc3dc87ad1bc612547a98a671e0648e4548863909ea094c52e91bf00e6258a00fc0990f6a1edc3b680f905fa0d3419487af0f721eb472984df092a0d2c348903108ea199433a86730b2618e46128c0b070e36ac1508daf08c6007c332860d0d22181c62282390a92159c30e410f821e3a8404c410f81321ed43d58e050bce0bec07c8099068e106c0b0810f03163d4c525416181321ed43db876d01f20bf41a68329068e0c3c3d787b90f5a394c26f849500860584818860d1b0632e423a86650d8619cc31c8c2518160e1c150801303f2041c142441b81321ed43db876d05fa0d34194841b090308b4870817c883703e417e80990f6a1edc3b6834d065216f41a5ca67089a2a5a17dc347061e03e417e8043037232e207ec9550316254a04ccef701320bec02180f91112221407e832d06962a1c52c848115261534546849105fa010c31d87c9096a1d8c3b287671d0e394c3dc86bf0ebe19d42f7841a890318fc07e434b80860bf4763834b15250bee04c80f901fa0bec039834a88372a042c986e48697010c196895f0c761f2425a84a70eca24747298a59214e05fc1168a81012e178413242fb808603e453180fd08362a4a04cc04301f2291c07e832d09020a8c02180f9110e220c07e84f90a9a2a3404c895f060a2224442852b14b20a1c17d834a8a5746c411685e304ca02ac78044f9860a010c07c80fd1d8e2a4a240c0f9008603f45238305068e298c18790b1151a127420d8a9309ea05f452c8771050e33ba20dc4eb0c8639ca0bec5e31916094a07ecef701fa03e40218a9512be106c039860d0682181c0be441b81f2010c07e895f01f2010c20d8073148d106e07c804305fa0d4c17dc7670f723d44131c07514f105f652381a1050e296207ecef70836098c07c8043068e03bc0dc80fd000a2e241a08cbb061605f436240fd808603e41318a93152a40c424386650c1a010c07c8889110a0bf407e91bf05f629644c48a4681fb0d0417e80f900860d1c07781b90eca1d9c3dc9077151a04cc703830b148e16f47a88a5914f22d1c07e426384c6010c2408f53190d1206131841b808603e47a98a9484c7010c07c834701de06e417e8e4d110a222454a8a63068240c420d8a4704c60a2c52c822d0c0e47ac14182170cca121c23a8cbd25d6) (ReplayFast.packedGroup 6 0x16340a9415f82be05442444127824e28321a5c34b141915f67e481a28ab7198c2398c6880a7023407680531c2914ae0118b9080a7014c0764521981a2fec2278ba689f3329c1268cd088530574668436f86de10a21c7c3af071d13a60e38dea88cf0f9450840a9804e03dc1f386f3015107c62b39012809315f402481f0875b0cac1988b5e817b08f405e4355885e3ecc73a434d9de2288a1a5c64110350bb633d891e8573007c27484eb169508ae0a68a7284232f0c535418189ca3c343ce87970e261fec0c084b520c5072e0a18f5882f3308c668416786662d9207eccb1184e092c6534093812605e40d588fd01fa059c2d68a628317079c3f881e481fb05e404988fd02f2024c0b38211031608f476c822b02c2217415c8333192a0c341988c511c0634240e580fd159d0aee29889a6857308440b3809302f23b64115818b01460ae404b87d7066643bc11e84f302fe2bac3e781b1213a042c0aa805d02b609ac0468e25023e045c64988a28573119c5b9426382821f82115c17902ce084454985b3092e098a0bcc17902d2059c108818b057208ac4c542b982f2024c1aa821084ab127442e417982ce062c15c8597047a02fc0bc80930696298c0b082f910ba095427a817f061a1be461842b98126059c15c8ed912bd0ae60498167069a062c0b3809302f2027427b823d0696058417c885d0d1612740bf82b9061a291c0e58bc714fa30c215ccbf314fa312a12ac6dd189d05e60b38211031605e417681670126095476c8a9284ab084433d8167031605e42cb823d017e024c1a5895f14c62a042e490a105f21ff43a08c4b061a291c0e5825482f3059c1088179131626c407e833102ce05e44c582bb136105e604981670422062c0bc8ed905722a4a0bcc18b02ce08440bc809302ce0aec1a6ced914c50aee04981670422062c1a58161057621721a5ced901250aee32185b305f22a7424b87fb14f21d5472081190576072c03c8a4685db165c42581690e2905fe24e8f5b0e8505e659185ac8127059c108818b003e05e40498af714e2007c5a481690e761d7a049c18b02ce007c0bc8b49014608f405f80930372309a049c18b02f2059c00f809316ae007c58c8b4901464942049c16702f205fc345850902e61efc00f88f3067e1e345d4864b012631120bfc18b047a05e405f8167003e26645a480a304222d7433d90a10ffe1e1c62a852108722d446e48b3e82f305e40b3801f14e205a40bf8b19031608f478c8b57093a1dc417640db87aa036c6c542ed8d161f3c24e8443003e13dc47b88f30bc20bb423e881322ee3714123864b0472152445285830dc90bb62f0913882f3059c0c581791d76007c58c8b57034a1bdc4cc41799d76062c0b3817f003e06944cc809d047a127428484f71ffe178459f817918aa3e74981417f82ce007c0bf8a7102d22d74765821082ff08440b3801f16ba2c640c5817f16ae048c27c87f50ffe3a1c3888fc5065248ec1d6899882ff2bdc0b3818b042205fc00f8999013a1f3c24e81430a1208f45ae8b1918ba29f481a84d303460ca407e417f8dc6059e5b782110316059c459817e857305a4115cdb308d21c24517417f8eb6007c115817f236e197415c417f847a08ac05f8297003e33840bf8c3118aa0bb458d8b13069a19fa176c01f03962c8c5a58abd087214aa115c169003e08ac8db865d05da0d2c78c80c285db08f400f809d18b61cbc8868c9f05da2c6c0918b5885db3c5433f422b89423b4c63484ef047a140c67087cf02fe08ac53e80b9010e4a048c083ff048d08ae04e801f171e30c462a82ed04562c6c0e58abc845708ac5a984330a5701e45a0422b9f3a0f5430b861304562044135842485db05a427f84eb0cf619fc3848713096e200434f417f82d2007c765899a82cf08440c584a102ce05fc1768f46874f2c4c1ba8b10852f007c14b42ed803e06a40d98a5f12b21bdc537417f82ce007c8db865d02fe335215cc23d003e02fc62d8297813a028c4c9417f803e06a452f8a73231a29ba0b3c1d1003e06a40d98959013a059c36d801f047a12844ac809d0a060ae20bcc68b14f9059e00f8a5f09da29cc275867b01fa190c34e83290ffe1c440bc817f0232059c08f82971c6e18bc19042b98d1629f462e421183160ae41768210870f02b43f08141028a24a2108c18b04220e9c00f8b5f11fa1b744d990d1070d0e9e108801f16be062c11e81b1136602741d380bf0dba31721d3c01f16be4344108cb35003e2d7c0b4818b047a2e242758643074e26cc108885d0cba048c3de8f0316ea1e743cb87130ff6060414780970b8e09442038f5b186d084659a8b890c86062c1088b7500ea472c5b487fb0f723632108c49d166a2e2432184eb031608f403a84f30f9e2da41088d8d0fca394c0c08119052e117c41980730a724bf456881cb0b36343a108c64300e62b440e58303250e166c3f287eb1ce21ccc147824f04210e9e32184eb126224bc00f8b5f02d23a6478c870d0e2621743dc880123960a3c5ba85c7074e36345b443a78f9e2b02176cb6f05d90e1e11e80ef013a30ba1a6c5c902d90bb6459801f02d22c743ad899d1e322d6c276809d094224144808503047a2d8427586430cfe1c4c400869d051e472c33c85c7169a29f43e78f9d18aa2b045aa843316850ae615c8a67003e3b6458e42b98572)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x117c1b98db10a3a046c9918b388a3b178428e411b8a120fb400e80ef1db2007c48f81350d1613d424e811b168a027c22a8c2a87db007400f8ed901de247c09a882d0196137c288809d23e603143d5878b0b5e0fb209ac6b901a70e0c19f90ee803b2ea40a1800f026a1a2c00e81350d16003c0b986b91db2142426f801f07361efc06983c9132226548a087ab0f161e1e82591f2826b1ae476c801f026a1de657b881e803b003400e8c28873f17cc1cf439b87362bdc76c801f0186260c3c38e6a87372ea48d883830286003c3bc800f0d2e46c476c8143003e2bdc0538f050f7a36d43d7806d125d0e0e76c801f07062d841cd844d16390e6e76c813501de142c371839a870704d42858ed90dc6142400f838302e647cc5d480c5001e30744338b530f6a10d43d587b70f161c0c49287e11682390448247e1888631b464c87e1169524963da87b70e063b645d4801f16a610d400791f3018a050c8d880a70f9e241607d8b4a90cf47cc5d4800f183a03140b9849d01de3b64284801f220e3cac3d5878b07362c544338b111c8211745894867888631b464c8b130fc30f2427990e30d2613521cdcba9001e3b640a191b1014e01bc00f891f1b3d0e0e09a8ed90286007c5d4800f07060e6c5ac87b50f5a378c7818b1b23621de603780a687372ea48f980c51db2007c88387b70e060f345a78417086a03ee04f80fa87072ea400791f3018a03bc76c814309be007c433891f0a1e1eac3d687af0f16378c3be83ed07362d045a98f031cca2c6c1c18abc87373b645d491f3018a03bc00f891f09be219c28787ab0f160fb433d839a87db007c5a784171f6e2cf21cdc4df0736143a09aced9003e0fb409a890506e3034c4ce413587da127476c8143003e47cc19f8ba915ee0314007899513361ed479584950f56260c3c591b1014e04d44c9842d18da14344c880cb24e64b2206bc77906e1034e0b98143034a034c03487e101ae008403991b1061d0fb676c801f07da22021e6c67b07990fb676c801f15ee266c1f680c288bb137c57e43718946108c279837f08ba0dc42029281124a29f2497c7b91ea225a2494c01f0f7a030c4c98feb1335247e7aa9036923b2ad417f8b39156a267c5a2477b83923d8a2bac57504cd0ce619c819e8c7b072429a81c30a8a19641694529846619b21f7c4430a510f3e2268752873f17c47c7813f073e11b21e6c7b507371dec3d6439989be0f3c1ba843710a60e641cd811d07de18f432283cc922333f46c147e9a6120a645dc86930cf208b419a90ef2076225c141910706ee1eb45e481df1ce21fa244bc6132486229233ac09f087603ea205c4dd0815115624e84548ce30c34338460f8d9e19d21b8c3710c1d108e5d889108293108c0a447df96da1d6a2a3c85d0fbd07c61ff81f088d7151c44b436b86d611aa48dcbf71909045600b81148c1f1f3c30749118f9e32ba3bfc4490efd241e26d8c0491ef07ec48848eb89d63a621bbc0eb001e0dda0efc1df05b200dc12f46958d2a2bb246cc3d51ba635347ce48cb828601b40318aca91870b8c76a48bb8bca02d42c448b19396007c53a48a3886a2d12393c975107e277a387cbeb0e1d094612782508ddf1bbc3938c388b17162c31048899cce0a3a442ca71003e271a441cb61003e28e2440caf71339219e246886690ef071c82f87d890d3007c93689c890b749b44db4851941600144e34835a20e1eb43c184dd0b92028421d8fd3081514362e480a309d614343d687831ce23f4c8504475826620d21f5c47507d5212e31c8641120e217241fc4eb11d6441a41bc49b1835102e6ed91068677181c19d84cd0dae181c829833b200e38a425f840a8d1f0cec3478607099920d627992988cef19dc4b24817868243b23aac48f0ea9204e3c8880b1dc118666f4838b0c311d064f1879110163f1222ac1572625072e22a87011cf2046417981cb138114063a091be89570e5c24b8501027a12aa402c9bd0c7e272a400ca2b003e2d4a3f8ca73003e27223b2c0cd0b7d1cfe271873e84a3094467947418e821d923f7c4a708d11da63b4899a8fd701440af441d8a061a6c42a83c108391f96472801f10a11f7e537801f13891f1e4ac801f12751f16534801f137d1ef64c8801f12891e760a68a3e8f1b0be44ff47878186191c4c1477b9ce21c520cfd0cd033d1da676f899c8ecf0cc48fd475589c21dea3a5d25b1e5e4a423a1c67b2382396a23bced308ee3af23a0ce7124b51cfe273833c8e773c5c38a473389d6319a38ac4e320c51c4e21c8a1a8e23109c2128473097a146a385c01f161600144dc470189c619042488f308df3138c176c49105d916ae1d785aa8def14b437b440b88ea102a37bc5370bd91bce217843b16a105be0b7885a8d97007c4b446c99a7a323c2278d44875b0eb453846c58d921b1436546e5848231520b7c01f11e5051e0a3816e8d931b2460c46cb98f203cc6ac46c9988203d462a46c581ee03c464046c3978a2f9c1258b908a5714ac5f3469f983e314c2278c5a8d3b080c1028d7c8ceb3e6477a4671809e055479e463b8c5a473a008c1b919a1001e0038011017118a608490c28bff021c12b9060809b013440245e7821233422e5c23d017116f68d68f008b67130452945ad973221722cbc4bf1c31162626088b08a870fdc716436f8a860dc42ff836e82a7) (ReplayFast.packedGroup 6 0x9400e83cd14cd03967cd8ade818f3e6c59b4025a08a0094069885d091a10fc26f84fb0a1e1eac3d68e051ca61e0c0638169002a3e6c09e893712663f5457380c517021e7c7ed860916ee37bc04f839916d5031e1848e23066600948d880d310ba00744458891111e2a5c16f8a4900da01e453d80ff018e2a243048063233e08dc072828281ff025c04e80fe818f123426f850f0f561e2c1ce80c5018e04ec25984130bde0a0c142823721e904ee21f848d09be143c3d58ed5027610d43d7877d0f721eb472984fb002a05ec7a086e90b32113c33982e320ce424c340839e873b10d42d742df803a40ec42e848d09be034c28787b70e061ebc3dc80ef1e9e3d4417f859314f60e743a9809d05120b7c61f8435017e2734544439d803a388c199822d26120a6c44b82831556031433a8a8285bf0a246a74025a08a034c42e848d09be143c3d587af1c0a1ee40128169027a3f5457380c9091a10fc27d8641073a1ea2012c85d091a137c06983092076143c3d787b9003a0e8411682df077e19047af81191496075401243a1891a137c28787ad1ce2394c00e83cd14ba23ac25a8714873b3d7c337879f0a9e0dbe1d983a085bf0f3442e413fa0ee2172069c85d027e034c1b7905910ba04fc06982df218e0dbc1b8d07d131d0dbe00e8de512ad0b7e069813f10ba35b4735885d027e034c6b682df091a10fc27d898d0f52441c3d587af0f7204f47af879f0cde259c1d9932a85bf00744ab8b2f12c1034e42e80d320b223f442e80d31b6a1ebc3dc87ab027e123421f84fb1d2a04f43cf8075208a123459b8b210c823fc43d440d3827e21740b0801d11fa034c1e6904514cd04fe822885d0ff20c24246843f09f604fc6da87ab0f5e1ee474a8333027a3c843cf89b50c821ea47af866f12ea0ecc03c89a2827f21743fc8309003a258c1e691dd12c104d6299836e81ff2eec3a94031806600c416c40fb86660b5416c829903b6017c37e40d382c2299200ecba901fe03ec76c850909be142c00f813501de007467a839d14b6031406984350a221eac3db878b0e060b7c09f80d707da03ec284849d09be04d406984350a221eac3c58ed90a1603bc00e8a5b018a0b7c00f8cf501fe0e7409f80d708ba113458942df81a603ec00e839d01fe1a440b984431db2142400f84b107920f2c26a84f316263c9c5a5413f99322c442268b4081a73b6400e80fb073a007c07f8b15089a2d4a00ec13501de05cc07d849d003a3b64284801f1202034c5aa87b509ea1a2c3df84350f561eb41e4878b0f061e1c5a180d7169a027c6ec837308be04642934135801e03fc07d801d1db2007c09a839d12ba266c2268982826b24041b840ff81f61534069809b1db203ec2a680d30a16257452d909f011a031434891b102e6007c67a850909be003c09f84950f6a1eac3c5839b05be10d407f8abd07a2035c09a8ab487a3110c559932318da0f2495b891c81ff03ec2a680d31db2142c4ae8a5b018a1ed409f82df086a33d48d8909f011a003c1cd87b70e061ebc3dc84950266127426f83d107a618e433780ff21010f4e07d854d01a6050c34891b1001e04cc41b8c2887a31ed43db87030f5e1ee424a84df003e3d7c33a86391d5a247216fc0fb003e3b642a680d319ea46c4285895d14b6427c046800f07360b7c55b439b80da1d5a16fc01f01f615340698ed90f6a1edc38187af0f7204fc285895d14b6031467a85091ea219d459d80d7168904fe76c80fb0a9a034c285895d14b6031484f869102e6007c67a85091336265424a87b50f561e2c1cd899101ae264c21681358a1a21fa07dc3d30f86007c76c801d07a6105c5ad81350f6610d400f8ed9003a1ed43db870308462afc09f8639204603ec5a6413f887e007c76c801d120623fc3da87af0f721eb46f187ab0f1612543e686730cde3b6c090811d0a9e01e45a18ed50b2a04fc16f83d088473b6400e801f0f6a1edc38187af0f7212547af86750c72408c5a6441787a6007c76c801d0f8622021e9c0d301360f4a1f6c67516950f4e06983d31db2142c4ae8a5b018a007c3da87b70e060fb448b886e87db034c3da87af0f7212541e9895d1db2007c21d8435123e105c5a986411ebe01e455b43d39db2142c069895d14b6031427d801f103a2084061899b092a1ed421f86410f520efc3d587ad0f5e1564015811d0f161ee414a8f5f0cde25a42a78079132224a41d985950f3e04fc1e889950c0a41ac2418eae87a3326425883d107a61e9a1cdc443193231b41e492b7132504d65d48b5482370fbc1d58f78803b007408d813502e60e6c284868b0f7e372419f8cdc87371a2c609842282372ea408d43838fb6311a08dc11b1db2007c1c18b4f082e10d47fc809f23e61edc0628e9e8707046c1c183ed003a3b6426f801f105a47cc06580c5013a0e6c21d85ae87372d1421a807922360a2455a43838d723b6400f838311da36d43d58e8707350fb65d483e1082e046c6da87ab1d0e0e6c00e8ed9003e0fb441691f30196031404e85ae87db36d43d787b9091a3b6400f8435204601e431c8f5f156d0e6e35c8ed9003e0e0c47d8fc721dd046e35c8ed9003e1de41cd401d9752007407781731db2142426f801f001e247c28887ab0f5a1e2c3c181350d160fb424e854d09ea1efc1e4882d23e60cfc065877114fa03146d5809d183a)) (q (ReplayFast.packedGroup 6 0x1ee47f6863902ae2a8a222c01f034e032a19cc23719b106b63508339088a07440d681af0196007c49f44458d42111438590eb019511163508339088a25544dc81b7003e032a222c6a1088a032c19c8919161624fc3ab8edf13011d5e19c891910320cea222c6a10672007c58343398eae1d9c27681a925c60ce422280cb003e210409c4339835213b40a192e316161a5c8a8850b0ee2032c19c8f1101250ce642083388ee306a44578497075e13b49718b0b0932007c9a089f113ce17dc27381330e8627823b3ce390196007c4dc47578eae38e40654757803e1d5c92289f08eaf04f4585924b101a1c74197818f019a0314407876d24e22594002801f09da27a47ed872780f21152374c7630ed61e2c75191548d432174065801f13d519d61218d411a8a19ac69c46739692007c5104635803e2872181cb1906062aea2ecc8f30b5f00744244571918e007c42245339136007c41e44fd89fa03c407a8c4c89fb31f407b8c1688cf0d6c23344f98cf62a82235c44309e602cc944446789f221f2220cae31a95105e33d840a87db44e43ea8246826b0b1409a43d1891a137432083d10cf614cc7e2918320ce201c6f18451076a119a1e8ca1b10a628921e6c09313f90afe0bb823311a100fe01f82bf0fad0e762798e50845303845ee41f3873a08a40f9439d89ee17ac8f081f285bf04f47d482ff1da108a600c800d017648420f9c68921c9052e24e873d1dd247c4728413b9dd24044133403f84521b7401f408b935632c202bc1190aa100fe16f8229029600fc02b808b1db246c436b81f3125a2a4c5c4816908d219e403685af06b2018c09d41f380ae0e740a5c2bf20aa022c76c85d9176d015e15f9055079a0ccc01f8481057e0d7424e8443161e08b485d823121c2047c6d791510c6a052c09886331c4a12240f9805704f90f36045885d079a058451a878d1e390f364ff80251665022e16f808a877b1d34201825d07790e1619889ba866b124429941cd8256045a045c333066a41140e68093007e120482281cd089a0ccc00e83cd003a03241c2887114ce104c2f791eb1b9e2c3c11690bb046207cc870811f0262022c31a438582d23b2c09e92f1018a03341c28dce879b263c76f8956839b07341998335807e120415f911d21764a8495c829b03ea184c4608e26839b0f3401f8173066a120420b822d08d62ee434a866d0d26002c0e689970a910f36822803f079a271c51b89fd0ece125c03c8a16879b411426e844d092a0e665008f9b137504fe16c811305a500fe09f803f13ba0e6416f8ace873300742ec8a4920fa2b4a01fc2df0b5e069c09f8399208a00fa1ccc13f208a276c26e82bf076611343f489ce807f00fc1e64229857e40ea09fc2df027e069c2d7413f827e00fc2ec82bf06660d7c85d8295045a388c11e82ff07a2221c54a8a930cf6024c27583990536217427e889707da41dc41d81a10aaa1f8c2b886ed088208a469d43d1866642ec14a82bf06be08b47118169027a20c40498b8907320a6c42e889720ee0a0c7d887e2807f0324199822d217643841cc803f1a56047a09fc13f05bf0afc82a413f8bb216bc0d382df1392271c09f910685bf1764199822d063a0a5416f8a3705fe20c216fc5af034e176483e8a3905be04fe17f87af07a21ee41cc813e8bb30afc8eb45af857e4bda2cccf5f20523ea22cac025079914ce320902b1f8914a690489d68a4f09ac649451d8192024a286c4df092a200c28744fb892a40cc7f644b3803a024a240c019001a070c0e3921101761794130445f89a21304202825d080511764e789db13aa47944e944238592331a15fc309057e0c34199848087670ecc4ed42bf866608b48708895057d105e00b852887d33b7c55742bf9db2411411682bf07d20c2404943e9938e0ccc18e8295146e28d417983d2857f0fa415f8024882721643da42bf857e0ccc116831d21c20c34167811f04c2056490783610a72184c0d043ed8cf619048dc907687d30ccc116831d052a4114179830907a228e441889c887a30ccc1e883e9089a26ea1f4c22d063a0a541e9c13d06623b3c77043d1889a28021e6cad1148e276c76f8ace876745944ef42df892a143c88384a9094e11a451c42cf893a0b3c16f43a1955a05844ed42cf8e7a0b3c8f8845f0016323478742df893a1cf472884631e1e04c42ec8dae807f438424e8e511d521cf401f8de704be0b7c13042a185420a921b7c39d061203240998f1b208a0ccc3fc836f073e193c32b88a5027a4bc40628285192e07d448d439f8266127416c82d500f204d21b7c133093a05a40918639092a441c3d787b91d960dba1cec0c907330c240998f1b093a0ccc81d822d261249cc3fc829b1e66117c44b86a111260a0c2f290ff04bd0dbe7af872712c9048e16c812305a90afe199822d261249cc16082bf057a3aa4232826104be126c0f842e38536229216fc3ff194904ee877906c801f43bc348800f11721bf209ac2c30eea118a007c00f01c204d2091c2c3266903fe456861c81a7093c6ac40c992460092063c26704ca078471d401380260fa2012c85d003a0094151812320b230943e64025804a2174246801d09be411406480c714c9032642e848d09be034c28787af0f721eac702843f09f603fc0b486410f5219bc09e8f5f0a9e3f54573879f01920dba07fd04510ba) (ReplayFast.packedGroup 6 0x1d452491631585053e1238309029e2db447e811510ba0aac01283a0848f053c5b68115036201d442e8247230a0d8c28e845c848f0ca476c8337029e23f442e807516da04542ca89dd07a2276a091c49d007e1c1c03481330246195c0f4414f8fae00fc03a849d11fa0c241238069029e0aec873815b08c5091e24e803f0612062c05f82470f4644e21b0c3331e1d0aae179803f017e27744ed89d5139e13742e4849521910aa62b082e8822b1fe408a803f017e0aa43eb909d04c2011c1ab861302060a0a154c11503f600fc154411583f600fc38381b1022a149c08541158fae0ccc47e808708ca12941b088b5007e06c4043826d026e056c10c8f0105561874224831b176a0452252c1fb0f4a2faa1b0c7d71db2129445a81b100ea0d8436b813703e2056c0b18f0108c6112428e8671070a2fe2252c1b106c200fc23380be88cb06c43eb833306c21b5c09b803f017e119430b8466870b0e145004465916a021c0fd8bcd02c6017403a8069222a3c047128465053e0a148a286090c061dfa23bc03f225602fa232c8b502b616f2116c22d017d1116151809288331fc42e483cf94d6007c4e0439f8aca19821b2c0f717c507ce01f81f2864f13cc873846483e7091405f416f9a2e1bd41258d6282b3178c05f41379c46056409b85af02b2388c43a816f11f604dc24a88c7109237943da88ed0f5a1ebc72987b9211a4b2c551416f9c460564463844d026d056609b801f06ca056424a816f20e620e20b7c1f3003e06140e381c902de218a0f9c4dd092a1d0a0b7c327107105660ac801f10bd05660b78159003e04dc431907d107105be0e381c902e622620acc137003e071c0e4832724da20e209bc137068243ba09bc1f31c4615140e381c30a6a07242b8816f04c2056409b82ab0d4e1fcc32f4159873e04de0ac81d1026d0e7e71185710386072491782aa85eb388c0b741f386ca388c0b781f31c46024c42441f38386071c13085c703920a9431c801f05ea218c453922b017e04dc22c81f310be222474041f3916a070c0e382610a8a14f429a86a725f607ca1b7c1c70386484484e80be84c3098412380be86cb388c2b842e9897e435a16ec8b5038e417a154d10f03ca00e40e0426583622c6400f89fc849300fc05f86dd10f507061248265017d06f665c82a919a906de12d8f74836b308c6688cad158a32c20d6c32b1f1906ae24a8419220d03960de81c105d1032e33d864709b2421a05fc1ab017e039404981ab0d22007c82980ca81cb02fc0d5801f0196007406480e5149a0f3c27a868b219e13ea072c1ab092a1f743d787b9003e032c06480bf20fa039427a90c715be17a434590ce81cb06ac05f84df092a1f743d787b90ea64b0400f80cb019222ac19d80e4817f06ac00f80cb061206b40da87530a9a03240db896505fe1b7486888fd15f602fc838897c836f06ac00f80cb036a47a43a941b5836a1a840d5801f019604cc24e8309036e259409186390a1a06ac00f80cb061206b48eb801f01963b6416e41b78356007c065830909d61a5c0d68ed9036e0b7424a836f0f6a29743d687af0cf6104c73887b9073e17bc31c86990cde171c59342dd94b23b7c58641b78612475a0dac1ab003e032c0d6844b01923b6452c8edf161a1b5c0d5801f2086032a0d6c1ab003e06d466b801f0dc2032a0d5c1b70356032c23b9146835706b416e81ab13710b760db818505b906de22281b713da06b447e875306ca20ac4f8436586ca11148ff8445036e27b40d688fd0ea61134222830913c10d9622281b1035906de0d688fd0ea624640db86e113521a84457836513ce1904179830d0ced111622289ed094a26e43ad81ac894b361c0d644458196111423bcaf70359111693689b887df13748ea41ad835a27b423b89b920fa27c41f7904503710fbe25289f1088a205c1f744a5835a27b4289907d137111160d689ed07de111406584a513e241f44dc81730da5129622286d70195111625281ad13da24fc22289e70876125488087ab1d0e381436789f10a262a944dc4513a3920fba252c1ad068e0fbc3a986e3094a00141f889b8888b06b44f6893f088a144c4f2843d1999144e0d6834707de1d6425284f70bc22362252c6050dc511161f78445139a2792222c1ad13da032c49f843d088a1b743a944458196125426e90f10f5e1ee47a88965061a1b5c4f8835d0cf648020d6c1ad01961b8422241b5836a032a0d6c1ad137211de5d483ee835b2c2c0d68445927e0fbc304855b26621fcc4f389e50d4210e41ba86191b590fbe22289f1248a0fba222c93f088a26e44f480cd07de19f458541ad835a138c3208e790daa27c2222c3ef03520fbc4f488af161606b4222847713cd111632093270f110fbe4f4893f13da0fbc06584451372129416ed04505b9111645f83ef93d224fc4f6843507de27c441792d887df24fc4f489ed088a26e421a8607068a27b442083f125b20bf41f787af0d421ee4413907713c2006c3a94445865612921f7c44513da0fbc0d3854d0ea6441c3d787b90f563a1c099849d0196125442088431d0248e44f886390686427c3488a5b117202341cd815d02450fbe22289ed127e0fbc4f38ff90f5e1ee40a189e1092a210c2268fed0ea618e4551812b0262293a1f7c44513c227b40b98495127e11343a9868b07de27a421a85130f5e))) (q (q (ReplayFast.packedGroup 6 0x27dc4fa8439040118de89c83ed0fb600ec3fb455b8ab61b6c31b87db0bda44e231bc1c70cc613bc1ea848307520f8c274811506320d8c31b87cf0cb9156e2ad861f116617b2445c64f26650eee445881a85d718241e8826f01c203a4116823907760bac44b85ed0db6146434584f124aa1ac42398dff16cd225e11686090b2b1d9c30e43d18ad2225a175c1c70cc613bc17583d508f20ea42b4840509d201042ca43bb838e00e4881836309de0f441dd874d08b9240e213842508e6414247fc5eb080d23d600e89d091db020c02a802091d70d8c19248e984361c1a473c64109220d1c91c87e31d0e3a0492288b090b7007c42d89da91b3266400e894281a309cc0854045808a034228ec24724de147246bc0c313220dd44c940a9876a153c05448d1867a030c21d842f16f113e65078a0d140a282c27c8a069197182448a48c7996630ac0788c749183177c67c8512917f091c81748bb8256008245ad07d163922be00e89f2915b045c01048ab8c124742453c2e11a6522860b9833f217115f6138857c913713dc37e81e905d2471244cc6e30c3d225e2b1861c9123164408a488f803e00745ae488d8ad207a42f2488b941a032c507488985920af47d6423da58e17b205cc23d01711bae11e86ea857708f415d42bf847a380a05fc2bf017d04ee09d80be87db08f41f64887a07e02fa22fc45f017d0ef61de80be910342ec05f4481890202fa307c60f017d21ae43580be8aeb15d405f403f807e02fa37bc23d0ded077e0ef80be90ff08f4806487d917602fa43bc23d1e891e8e11e87a290e308f48974007847a001a437c23d22d1219e11e91728f7708f43dd4863847a47da0bfc23d02fd218611e8ffc8f331e6405f4859911a02fa429cbd3017d043e08780be84a7094c05f417d82fa02fa425cbcf017d010e02180be8343068405f4845a5ae02fa2a5c54b017d036606c80be90872aac05f4841979202fa41ecbb9017d20ee49580be90732fb405f4833927202fa417cb7d017d20b65b880be9047245c05f4821847a346a383c23d0e0d207611e8860881b103405f4819847a235a40bc8a1017d15ee11e857a900708f468e47f9847a2482390c23d0e411fa611e90608cb708f432d472f847a1cba2a9c553017d1f8611e89788fb3431405f45cf847a173a289c513017d1f5e11e8edc8fab2eac05f47cd847a3d6a3dfcf71017d079e11e81e68f5347ac05f47a7847a20ca3c6c23d212d1e2694d80be8f0f4ae405f477f904602fa3bed233017d1de611e91f88eeb08f490c43a1874202fa3b8d0a9017d1d9e11e916a8eaf08f48ba422f845e02fa118c231017d1d4e11e910a8ea308f481a474f847a443a385c23d21311bf611e8e088deb08f43a846d39b9a02fa091c123017d097612e80be83af075c05f41ed847a07b212bc257017d096e12d80be816f02dc05f425984b202fa11ac235017d02be05780be83ab075405f41e9847a07a20f2c23d03c917562ea80be8bcb179405f45ed847a17b2060c23d0181099e13380be83b3076405f45df8bbe02fa0f0c1e1017d097e12f80be815702ac05f40b1816202fa119c233017d189e31380be8bd717ac05f434f869e02fa05ac0b5017d031e06380be8d4320b405f4251807e02fc23186a08173001c05c8363148105be37a825102dd05c60b88020847f2f7c5f3823f17891b268d486c904861c6c6cc469f947a2ab44e7905d15611a3e34f903a8ceb1a3c7be86750d6f35fc3358da08d3f00fc70485cf0dd61a7c8878e030d6d1a7e01f85cf1c121bac3a7885d057a0ccc7878ec306b62e62227c89f23521a7c1208c8f089e34f235bc74f007e02fc350c67710b91a3e7be8a8f1a951a264b8801d127919de8d4869f049e32746cc844f1b4d19c653183311669198601f8653017d197e6cd8d0d049a3562329ccd1194e09346584339916a0ce2235c8b508d5031e45a80c68c3322d4474411b916a046a307c8b51e9903ee45a80fa873722d41cd460b916a21da2f1c8b511950cee45a833a833f22d40cf45d7916a183a274c8b509d115f645a857c8b7b22d461040d9916a03622d7c8b519f5165645a89128ae322d460e4549916a30a2293c8b5158d0de645a8378814f22d4053451d916a38a2289c8b51c4d143645a8f8080d722d403544fb916a3282271c8b524b1136645a8fc888fb22d423e44a5916a182a238c8b50d6d119645a86fc88bb22d447a43bb916a0eea1d8c8b507610f8e45a865287a322d41f143a1916a46ca1c3c8b508e10d8e45a8e24866f22d434442ab916a3c02131c8b51e51091e45a8aa6839b22d475a41b1916a37aa0c5c8b50fb1053e45a8dec824722d42eb4115916a1522010c8b50041036e27282ec8197138c9244025804a0c343eb4025829e1a3c1238b6d11fa045406d885d004a032c1798700819706c4065832906b9032e0918247022a23f45b680db004a21747e2851d13b6032c4e74123822a23f45b680db004a091c42e84e3029e06c48c283291096398a012c9df004a2b4206dce23116a053c0d880db070e02b445a8309029e13cc47e815b02aa3c0408f81750399036e45a814f09e61f3c24e844311fa00fc05f81230612056c0c58ead242e4a043d280db172e239a091c1b1029e017408587cf007e02fc0918245116a023413182dc848f2db447e8115159e2b4c4ee84df003a) (ReplayFast.packedGroup 6 0x12840d481431f2a0ca4074413b89ce007c4fd8643234239e41948f950a8d047e25084ed0a3613b41aa81cb031a139c25086db0352114c0ab811f1c6e1a6c31c8475065e46848c185c7027610fa23ac01f13764684194888088a719ec00f850109720c044dd443f83520d54077818d003e00544dd832f2496203c3b69271139e15d4212c0791c190d560e5818d025f128400f8355025e25040028cc31376146c4fd814309820f5607483291f4d0d5627383470c860c048d087011cf20ca41aa8cc31d721f1a1aac0c32476151a0c6c6db003e27fc1a386db0602072c00f83bd14623cb477e8a190fc638147438eb90fe20cbc3ad86bd129e12d41aa818d23c628aa1dec3470db6007c00a84ed1986253c0e881a90fe20cbc6d9801f0ec649c439389dc86ab0d1c75c87f106020cbc1aa41cb8db6007c00a83bd067a288c39f801f1446190425081ca877b0ef40e886db003e005451181b30352251c4e0832f2496203c3b6927100f227521dec49909da1b6c00f801514460ef41a38005079e007c508849725c617dc09989f706022bc484143bd803e005450884970db6288c0d489c1065e492c724880913ee1ee46609332876f1824481401594c20edc00f8015248a15cc67f894f0c7e25421dbd341002a49142b98cff0f8e1da44a143979dbe266a17dc03b0b950bb659d801f14250b7e5ef8be70486301a00ad341002905b605b816c83231bf44468406824314e42968996802b00544e680ef0196048406589cd07aa180427781911f3a101484e874d02fe222c1b785268323273406581910cb614120c8c4a118d20f5430084ef0bf6184c6e1840904c221c42b7874d02fe222c08a41218bca098427783d5107202dc1de84430bca370c2b784a10a062f6c30484851086087c39a40db8c0606c200ac4ef112a036c0c882df002a048428592450126007c1768b5b02d2007c09e8ae70e2e1c6472987b90cfe4a8c2f28787157d0bb6922801f12020334077850301ae10945a1412181b60b7c76f801481b70b7c00f80ef248a13bc281850b112a29b443a809301b629bc06b8475266604cc3e286390c9e1a6c2198397114a0dcc09085931086027462a818187fe1872090c497076d036e92284ef112a22c416f801f14da142c2b98015012621cc27583e101b619ec38a82ed0fea164c74391a51085036e3208491089610fc33d84eb013a036c38a818105f61c043fa87ff0ff6046409082f31d0e1e6c7f984510be617c42a788c31e4a1894315829520790b7e00a924514c220140c880cd002a4914229832b259e381438f8763101e49c49488e810bca0b7c3c389de88a706440668015248a19f450742df9c9228020c8d24509de0644516801f112a2d520c8c331002a13bc7e2880d101e1c743b68f7f112a281c8e184b924e227e42f2878713ad00562778573002a225440040158ae629843f884ab14c249142b980151105063e11b8020802b04f42b984b7019a03bc1f08503066236cc80c85bf031e1d8c3f187090f2612d425386810d061c7c40786bf0bde17cc27e8a0d11f623e406b8b590922209c00a819100f22af42cc82ff05be1914792836b021a114a27ec01f211249c414589dd0bca049225bca19003e2d02255c48309de15cc44a87f089070334212c43309551066161877487c718f409b43c98b0a162a1d4cbc5180e09345f3434d867a10e459e42eb969610e45a04263985a336c07b8cb4842313f461f8c7701e6353a100c04b05b9061e4638187182a03dc638418781ea4c02009cdef00262a2a0b6c1d704cd04be0d9894081d33bc4412879481972ea40b6801f0c1203a421284bd0a0a1c448ce84550422032c47389c48197182407487110366182407485050a2e467438884270756109425e83dd12061b6c370816d08aa084400f862907920e540e380cb10f20cf419782011c920c144fb812f13a9032e00f81871436285419780cb0b9208b20c3c01f030e25445198439092e0dd47d58856830f1b140c380c2842303a48ce86090a0a1c4421284bd12061b6c0b684551fc6007c5118a19253a06cc4a784391b2d05b630480e912061b8436d8711084a0f2425e8427072a14148ce851702da28145078a03141a2ea44de818708aa206a0c3c4970cf613fc273843f10ae1e4c74384b70f3e061c7e2416d9752182407487110a0a10941ee862912061b8436d85c3097a109c239919d0a2e05b44588a6b0fe219ec11680a308321ccc62c823d042105b628b860901d21414212871112061b6c37083dd0c52109c1d58395233a071c0b68b41092e08b45a58b610a1611140518b1b05d6098c42a42eb969621947f18b95174905b60b485170c1203a428289030dc2467476f8879168608b4051875f0b921c340b6879710ae2d6a100c34d10f104be8d8806d004103a6304822d05d6038407481c70c6e16ec100855b0ae6198c277919307aa177424183a907c613a408a831906c64a54097815d0aa1156e100822d01c20bac135826f01d21f6c31b85bb23620b74036855b232a07448c285ed0aca159c48487f7003e176c359894e8fef324c8a745db851632c22adc12f116617b42b2815d05b1080607082eb045a18dc2dd860904d603a42ad85db0bba15942b3855d0fb624248c090571ada1b848db828b19621454145801f0942375428d881104020c046764201939e)) (q (ReplayFast.packedGroup 6 0x130426980251006035c1ff8be081af035c06742558ea2001c15641ef807e07bc1ad81b5061207be1308025019e00fc3ed83ff080208fc5ec81ef05b20b4c401831302ae0d720f7c7db00a60ac41ce800910c105fe16c82b100a5035e3ed803e81930aec8f740a38b7615a42f6405582de27ca029c1ef066607bc20d8053071607bc01f80c90dae1b7402a87cd01460c7487086f506ea39441cc40a383de014c0bf803e80ab014c0f7803f0192035c12a805303de00fc06482610c26033c1c580a301de0c7413f828300b64ab4041805501da23c443f425580a607bc01f80c904c2184c30b80cf014603bc09b830d0446013c01783630666048418e866d05060a7c293887e82ff032406bc3590369032619d804680a705fc0f78053061a00fc06487cd0dd60afc3dd80d6819309540f7803f02fe0e2c06f9123010e411433881ef007e028c07787db0b960e143e780c884ab028c0f7803f04aa0a2402983571ac109561c581ef00a60c3412a417f83de014c186838b02fe0956822869e82ff07bc029830d007e1d3c0bf835b014607bc01f80ef077a07bc128c0fd007d05fe05181ef159200fa029c0a301de014c2ff81ef23ba07bc822803f00a61f341c5833320760dd41cc849d02fe13cc7878fd90dea094411ecca310c5035e01f867704aa0942029c38b03de00fc05180ef00a6037c8ee80d706be1b5c1ba83ed0fb61f3c1cc40d7866607ba029c1ef06660e2c0f7803f014603bc09b8f2106ba0d7c36b86170c260dd41d38399047a014c1e688f717ea035c3bb43cd947a2ac41f483b280a708f424e84430b7604dc3ed82bb0dee17b45cb90e70cd2159c02c8463050a04ac30c8052847b12742dd800b0f9e0aec8da823c873307bc42e80c9265a12341cc43a783de00fc05180ef102209ac1d383bd810e21da1d3c6c501450e2e76c81ee86eb07bc36b83cc84cb1f5c3a7861a83df05bc0f78b13002a2c644f9801d14be22d40b789f303de2c4c00a8b19003a297c0b480a30d223ddc303902f06822c6c332883f045a31120f7c16f03de099458c86d5012627ca132c16f04ca22bc52f426582de27cc5bd80a283df05bc4f981ef1632007405180ef14fd07be0b789f301460054589809f03de18243f99331162e2c441d384390d7507be0b78b1502de005458980a313e62ba44a58a5e835f18142eb40a383de028c0d7816f029a43dc52f41ef814609940f781af02de08b41ba8b1d0d220d0491b903086eb06bc0b789f3003a41f452f4371885a3e7a0f7c1af06e205bc4f98b19003a297c0f7837516263ddc45a437582de06bc4f987b50f5a394c00e932514bd0dc60d980a283df028c0d9816f035e27cc0518b19003a297c0f78607027a4bc406283410c1a0a140398bea83df05bc0d789f3163200740f78a5e86773184847887a835f0094051c16f130600fc19d895706e2005437089ef035e261c4a087db01864294051898506ea0ef44c685c918b20e2c62943bd8186261c4c28375007e028c1dcd12d18a50dc619d8957131600744a0433b82de260c19d898d218e0cec4c6816f13060dc436f898a867705bc4c190451282024c4a0816f1306032476f833b131d0636358818d0d5d089619683510ec61dac7438ea3212a39fa0cdc121036105be00f819b02de26ec11289fd02d63d4c4ff4225a48a066e00f8a01033627f4097801f039627d400a89f7087208946cf419b803e280400f872302df05cc0cd816e844b007c00288d482df007c4a083b9077a27f420e89f7160627e421a816f13fe08948d3416f803e25041de89fd083a27dc1dc8f770bc213dc500832d067e22846e28c8d0dea1cbc0b7441d87720a2c00f8ff9106a1edc4ff876d0f862804196900a877b007c4a083b9051600544fb87db014231021dcc01f104628040b9833f107a1a84116867913fe232c3368e7f13f243344068ea325c206a44fe41cb800a1fcc0e5411f827a047a19cc1c70671003e1a0800e876f4bb406741218a7a0482132c1b304c90dae0e288ec869f1dec09b43479e3604da197c1c90c620452133c4ed0a8d0396072836a84bf07ec38741cb800a42940d4825f03962a7c26b84bd2346007c513928d1385097e0e5867b000a4294097801f002a06a46cf842f0eca27020e5c0051e7e04bc00f80151446072c515842f1b3d072e002878e825f00148b7812f000a007c1a387c709423dac1be8279028606a44a784ed065203a4061412f825e00148b7412f802a007c4a381cb025e22cc4a741cb803e0cbc00283471166253c92588090f72072c2769333153e18e43de84972471072e00f8aef129d0636343850c81e30ee40788754824f03141db411f823e12bc2568468823f13fc236900081bf44e413340cfa13a097a002c005019e07440a88005023e0cb40e584e70cf604cc34d93330c72222c35c8015083a44dc8a28fc5100e39c47ef8698819f0ef4002c11f0db6007c1a3800510be46c4067875b01be1fc2067c3470db600140678eb90fe1033e36d801f000a28c408f81cb019e007c4a7849109c20d1c17e813d10623a4414a812705160d3c4ee413b897e242a002ceb9065a19ec08f81cb0db6007c1a380151f8a201c4078e710eda496c7cb85470eb60014061927113b20c2c0ea806d0aea055c2a8411f8396007c0c684e7023e04ec32084910e860d5473c89ba86ab) (q (ReplayFast.packedGroup 6 0x86c43742c19abe093c62d42bb8c96194408a42ad84c2070443387570ada19d20fbc2bb18ad07ce16b813682430484156808b066607dc0f990d3230a014a0f9c1f3024200fc043839c855b04840f9803f0ca600fc04380250fd107de19988db06b907ce090803f02f2022c4628ca7196e0f7c46d8cb904262ca2090c03f150a00fc5d98bb501f6022c07e856903e6059c1b08317080a0d74020830681f73344658824f184d022e128803f03e60ab401884190802480c42e803901161d4408281208117094401f81f3055a00c4045908f07be236c01f8419063603ec2ff408b8c26022a090c1f307fe2e62045c031007e09440f982ad0832100490183ff062616b2018c0310242184c1888359065200fc128808b0df9048612882c1006207dc0f981c90536149c01f86fd046e04820fbc03f0dfa01040e4829900fd00c612881f305820cec16182bd007e0ab42b481c910ba113c2dd8319064e045430981f705320c4422e84b9006107de12882c1058600fc0f982ad06762174227831105820944161803f03e60ab419d885d089e0c9c14c81c90ad216ec08a84bd0c02184c18c82bd08ce00c60fb8025229a00c41bc44bb93ba007456741f7850a00c40fb4467807e217411b844e867713cc40a432785360b0601f84b704a10ab63858631058a1a9c93587cd064d094612882ad019e037c2dd86a703e6159419786ed0f4a0cec25d42ad84a20ab423392f70d4e0b0487444678cc20ab601f82ad007e119c01283bd877a098225dc4f30561119e25d83ff080209442b286a706b24b3419786ed07eb0ac43d2433b807e0c640f984f308860ffc1fa8b971fdd094627080cf0636119c0f984bb09c200fc5cb86c31c360944942833a89c3035c043802509b321dc01f44bb8632035a25cc0871fd1119e01f846704c2037c043803f02fe0e76012886080130e7400440d181a2187225bc0330ef111e623c8447112112be1d58362895b136c88244ab80e61c1a254cb8b09521fba253c2730af904c609888ba891b01cc86144778072158c0f6447598ba093c6d4446f825e2542236c01f05160a1c231c12f13bd03e607c896888a705cc19f88b906720c8a1bcc4d906f110fe2b28613117d109e0488dfc883b2aec00f89da8837070c0e382608813493c26a43e584262faa1dcc60706821a4441e803f21de036492281b8874f0ee44cc89830102250c1aa8959027a0e9c97886910f5603147028ae1065218343038285079a2faa1dcc3b913360f94226899887cb491404043b987720f9406143e99b8e1b1c2da824687cb207c27d80808773250c1519263216102061cb8999133a0d540404397933a250c1aa895911660e5a1aac35507ca236400a8b2b1e7e1b6c14b87db11ae0ee21aac8d907ca030c1f4899d06aa266a1f4cf6f11b10f9699b88d8879b46c4031806d08c90e9e4a187b513310e2e36891ec852f0a5c1c543a18c322a2a168c52305a2014a1ccc6f30ce50e2e4a180a114090a8618782a086d318240758426854304fc1508052861b071c11c88be85bf00543ed42d38072226a157c2d300a50a4647a8aba84834c1421e8fcc841317042da8260837f217c00f88fa821b012c0104081a0fa1f1a03fc063004100ae015807f0dfa0204221901f03861124032860e810300ac03f86fd0886043480f407f80560104221901f0386132422484bb010206fc03f80670812021c01041bf810200ac221901f0386132422484bb00ce183c2044081842600ac221901f099212ec1c98887005611e423d807f01020a441048590821b132425d8886810300ac37e807f0b460a4203fc44317be0b7c1c98240805700ac0ab8bb280c32e441578be680572f9c1c58061058a0ebc0e1830d17be0e6437d807f174e2fec5cf8c0717fe00ac2aa884f07ca1ab439c407f83861bec0df825d07be1d9c1098ba717f6300c5f78b9f17ae00ac1b4810d010201fc0e9430d87160c34295406197ce0e6429083a10386112423c846f078e1d9c03043a18386110c0618bff0df603d45cf430d861a06ea030c06107410e66295838b88f211bc8ed83c6870b2f7c120cb9104822f9a186c4c908f212ec2378403080a0f1c3b3825c8613110c78f42bb9a8209046ad4249856a307a0f9c1f306120c34124803f0576033c2b485ed0b6e00fc1c5803f019e21ec1ad838484930c24186824887170d6443d4385807e0c748708c4511260b0c7d0885d203e113a186c30d1fb216ec01f85690bda233c347430d8b7607cc184803f061a1b7430b85ed0aca0cee01f8909224e19ac895835b013104fe0bf813f02260a9402941f383e616ec01f90d90bda15a418480fc861b0c2423b41f3867607cc01f830d06eb15a443743659a7e1b946ac435786ae284421e894686af10ec21b894486770d74194803f03e615a419d830910de022e0fd8cd3011633346568365184d0c1e01f81ed060e07a20f9c30903e50cee2da8309007e07cc2b485ed11fa2bfa189c35905050c2601f82ad804a1f6a0f7c047007d035e01f8261019e07bc35382ad01ae1bdc3d2840107fe0ac60998be0855b09840f785650d4e00fc11f80cf17b2197432c80c90c5e18c42008025100615441ab831c81af098401f8bd9019e08fc0f786a701ae0ab4012803f0fb6193c01f88710a4d0ab62b290e7207238bc15d40d7807e098411f80cf17b2) (ReplayFast.packedGroup 6 0x46c403f401192d20bbc4e840038c0e187a000c0030002369401681a70022181c04040118022000c016801f025e01144a840a589e20e2a022c6d51b5100c601883968023069c6688003005a011405280110101029600f8003005a25340228d5d000600046d2802d0c12366c143801f127a252421880790f7901166d480450002369430a8d5d01ee3682022c02d03720114001802d06aa1a2400f894d1b3601e41ab4045814a011401681b901e6357407bc20f062d03ce001802d00f21a22052cda9000202946d240459b52000c0008da5005a0114052859b0f7901166ae8da90002369402280a58c2a3682022c003005a011464181b906aa06646c98349062d0116062841b000600046d2802d0f7a06e41aa8689003e05b44a68d9b086235bc4a48d3304ee0522001c0031aba366c07b8c5901ea320c00a8a9a800700046d28d5d1b3603d46418cd104f6364c0d3802d1b5205740dc8d7f069218546d0820f052201e420f83690481000614b80010bde1652000cd9b06ba316400080f71ab9000600080451a6500061ae8c59007e080c14b802d1aba070414987470e8a1b9c378915b05c20004001821b0d960292022c04506ba0d7a022c35d18b2366c10182970bde00b4641807d082203cc0228d33038600cc109827286bb366c101829704ae35746a1835d190603d439b435d852e095c2f7861d052e087c1ae435f84d60702170cd7f04060b848af8d9304de320a101cd5d085235fc10782031b420864699435d852e00b401981c3021a0504025807b094617bc6038c090ac6243c1e183c50b0604a42448a9b0b660ba48d690050c66045218bc15d1afd0a5e21482971afe09841358d3305c22f4214bc0df04c2357464185ef005a366c07a8411052e14140d38316852f021c14b4317932a007c4a442c9875e131a139c01312d9074e3ab825681a3157c197402d81a2459c01640d1805a09b42f381c0805b179c1398d33005a366489b8da11aba08142bb807301de037c37e8729062d00b6699802d1b4235740e98c830206041c06881c083a708142a7857703a61cc43b0859d076a366a016cd3304e603bc1648d111aba098406f81fd0f4617d401642c99a6609cc0778d5d0592179c62c42c98ece476c6cd837307ce009c6d486151b4a0d741018d7f108e0b248b0833c86bb1f44149800324c21d1a164c84705921c6c6d343179906041c66842978c523342139c2730bce037a139c31704e60a5a18cc6910dc50c5e03980330bce0642139c1c3016a1f5443e859704e636848a184f308c229547998893026646b415542739aba02d40e080ef0b2618741398c831ade0c5a14bc4ab00e61032008c1a712860d5414b8010858300cc1f282130a5a07a20d3cda9058200fc370835b02421b746ae8d7f06b2364c01281a706ba037c3b38da1041e0c6410988a686bb357401f865b10ee00bc04383ed0ece368413e820f04260c620d3c1a71aba00fc04e8c590cb6320c07a8d9a863325d44b9841712e10c5e1368d32834f009409083591b260d6c6bf8d5d0dba1b84160803f0632069c51b8951220e0a243d689df05b60b847388d711a660a3c12882150d6d069e09081a702420d646c982c10dc21b7418b831994720cc476c89c8862f19ec2058331138d0b0636b8da8852f007c00a86d5052e0b0218ac4f107161b443428e9b0632007c7bb82970fb60dbc955847100a50b063ed8c5c848b0b046d341e5802a028a003d245059a1a4428381b9048a1f6c4388bb3000e100471785dd0ba6022428e87e9062a0792003c245000e1cbc16686910682119401c839c848b0b340dc8a85059a3d4c81886650cce06e412280d701f6149c05142cd803e0d540a18343213e3bbc04e8fdd011a09ac43b8c5118760b84163c15d189509160e181c70489059e3248d9c8063007c23740298aca1c2c01480cf172e1b0c2dd83190bda0ec41fc82c702ce00c418b865d059a0d7c1ae86ed0cb2184c1fa862d098e1d643f542c7858e0e7a018c70b00520ec4895803102420d6478743f98e1600a406785bb063215942f683b108b6116489583f58062059c20243b18e1600a406785bb063244ac30985650bda005418686e286331c2c01486a72255035e0dc80fc805300a438580d7008d00a601b80290bc206da096c447047e071c2dd811481af1c2c353802917b208fc18c812d01ad0c6635385650a7e16dc2e9857b08b2196206bc6a70052185c38583b1026e0b3406b831887631a9c385802901ae1a9c2b285ed022a18b400a8df286330714721853b0a6504b637b840107fe14e41fa91ee805315940e385bb0bda0fe42008029087e021c4308029002a00943714029838e005404380370e16218409685af09d2113c25280370e1619740148453059a0ec481d836300be0c6412f8a3f13a22af476f8abe889f18b422384571822021c43081c7009a11aa096c1c70a72180c1e486590f4a110c014812d062e08a4142441988f611e21dec6e3008d07960dc88c8837b00e40f28721038606d4043805300be00844749311037a044c65b439d8372194a157c3bd01bd0a9615282ae86b70d6c09043798f6224321b0c58724290436017808302190cee0a18fa7034609ac40843278a7214c419b8626863711d46b0431990b60bf41438d528627007c3e2926d142d0c4617e9264860f283c19889bc85af))))) (q (q (q (ReplayFast.packedGroup 6 0x153c7f240498922047c31c864505aa1e8414a872b00920bc209cc00909220044188859901cb1914072413580363dec07541278012006c07581270a3e29a2093c7df01d5029600480eb0036237c052401b801203ac00d8eb914d1006e0048a0302d22d0400d8ecb1685006e00480eb1406145c00a87df00362ce4574899081d7002450188df01f209ec3e2813d20fa2d0c303812725e203141a0860d050a03ac5f541278c0e1b3c2eb800281d7002434880f9168211341e68b10814b0d0436880a5231e159409a40e981f203a40c28139003e3d4c0b58a1881d3007c0758f5301d22862075c00901f2007c093894514361f1419f8415018a03ac00d84350dd21f2209cc00901f204e483e87c4824f2bdc0934139803e286a093c009062503e60048b3f003e285a074c00901d21f1400f80f91436249c50b40f9803e285c07c8a15093a06ac226863902de04cc8b08ead1c1a0b640ae8eee81f3007c7b48a1681d3002400f81270f8a28547b781430352128400f8a1b01f203a41948278824f0024276801f109a1f140d4837d25c604e407cc01f000a286a00dc00905d9004607c801f003600441d9800901f2007c00d89df065a049c008841d23e62bdc5d480c5127a275c14584350dd2402a093c0f9003e049c4ee800901f2007c00d89df065a0044415841c824f03e400f801b00221a841d9401b801203e400f8533024e0bf427d89d90022107478e816f1d1a006a093c009024e004420e80f9003e27740b589b7030618e432089d9093a04cc7998ead097e27544ae893d106a20f20c1c00901f200440d5841c824f002407c801f13ba004420e89cf0c8606aa07cc00913a20044148841d0f6a1eac70280f9147e05a43068341027a0624062860717d60a1207cc00900220a4451f917d083900460048127003e12840088ad7157900460048127003e004407c8009024e007c0d481831566005455a80110a66074455c81430352128407492a506520bcc1f941838012049c00f84a100223cfc55e8183251607442608ab903e228fc0a183d483e3004476f812683070024093801f00223cfc55e81a901f33b7c51f40118012049c00f8abf163e0024093801f157e1a44299801109f61dfc18a8ab880230024093801f002a03e455f8517156e1b540f88ab3156a2af42158011157228fc0d4818283e3002400a8127003e2afc0f88aa9040606cc07c870524a22ae20f8c1f104070024093801f157e3bbc3ce80070f1237c20f8c009024e007c55f81b30012001c1dc41af81de0f840508382824f002409389d10db606bc6b0846d165506be004801513aa049c79f89d30a66463c05284fb0bae06bc31c852913b1049e00481f113ba49144ef867b13a23a0409e880b101a1e4438e8203000a072c4e987e70b7e049c4eb41f1936e00244e8924513be0bf419681f1000a25fa0f8c00913a22774179801513aa07c44ec92a513a6072c92289de83e3002400a89d509da274428582f3061e4ccc66182b1059607441bd832b027a3b2411683b90a96033c4ef81cb03e10a96017803301bd0a5e004888f141909ee004827a850f002430b8613052e0a1c6ad82a50dc508366ad8d4b040e083469082c119e10a9684f9031170616ec3a9826b05250a5e004801f0b8e107425d853309ba20a44ef90311706183433280dd0a4e1a2441a89d485270114690820b19c909f600486910d161b8c0a4425b820a232212ac00917a9085e54d821705010946134833a849f002453f424d857e0c6a124c25b222a0a020cdc33f045a066c41e41ef80120e6421d88a2834f0024502801d0ce5048636a8120807f00c436d86d5002a070484e83d10bda0f6c70687f9240e227c01f8121803e00a40028712807f00241758641069900a600f80150daa001451240258386071c1204009804a00fc004812106b609440144121801200fc8958121010e1362090c00903dd022e6b0824d1a2900a616882a50052037c01b83ec807b1bf42e786eb0ced0026004803f007a15b4437403d8012022c01f86fd22c200f2045c03f057e069a01ec85d02420a5c1ad803f00121bf401e81e90a5a15a404586770bfe0952045c157052500f601c803d01160b52090c03f00120dd401f8c610bfe0c6a05cc3df02f100261998009226501fe24284870b21002600481dd00fe00e409081c3007e1f842ff80b9036207d413e400980fe00e401f87cd211e1c842ff87e90fb63df400487a70d922172069c0d31b3501fe0d381c301160c740ed91b1046e01fa11ec06306c504d634883e88117069c15e808b058a00fc3b389108117022c0d382c5007e458424e86fd00f204d2045c08b007e069c16183170dfa15bc0208391024a070c17141a7807e0c8c18d8323034e0b6c01f835b117a1bd411e8053048a0ad4124824f19210b6e191803f06b622f414b82db02410c8e25b803e862f00fc42e8dff0ced0bbe127800084930924122424d849a0002170c66b0421034e0698c5485b7069c17082db1892093c6a442e1807e069c4d5824f18a10a5e1ac81208527048466b427b967e0074501427382e60cfc19142418bc209820f9c1c903e5080e00f846283fb46c41554199a256011c3d1816d8bca05268958047010e21dc66b8109225503de3468cde80632dbc01886d516de410401840f385fa0bfc1484045a24a356c0fe8d0e805b) (ReplayFast.packedGroup 6 0x30e0a3817080cf019c00d40818746006a024c1e7088100c601880490102007c4a88c6312990126199801f129a012493682ea80930cec00f894d00921f0c4a7816f1ed2030a0b7d1070f5e1ee424a81430d220cec72d816f035604cc8d88639106e15221abc49f00350d5654f801a835b04f40d643538c7217a21a6c7f30942055c0ae851908fe19740bf40cb83fa0b6a05dca2d003e0a42009c0cb0176004c130434b83524a2a004c0090779001e004800681af002406b40f3801203ca1a4c00907590c1e00483068687002496a42a180120a8219dc00906a902060048080866700241d341bf801206fa198c00911050c8e00484f8863300241e743178012221218ac00906950c4e004889886230024339430380120c0a187c00925850bee00488b085e7002442842f180122002176c0090fe10bae00487c685cf00243f2422b801208aa15cc00905710b8e004887885bf00245d642db80120c3a0dcc00903710b66004884885ab002443a42d1801223ca166c00916990b0e0048b44857f002453542b78012239215ac009140d0ace0048b4e852300245aa4287801229b213ec00916a109ee0048b5684c700245ae423d80122d2a11cc009141508560048a048407002450641f38012283a0f2c0091631073600486e282cf00244de4131801229ba090c00914e9040e0048a5e81d7002458e40db80122d7a05dc0bb002648f205dc013002a182406581c101762a6c6f740bb819618240e180bb0502085407540bb802a004c06581c10c12070c01c83a1002e038405d40138242004c30884f10c2e040c3f980db02ae087c110813102fd036e00986170c22240c00a8a9b0206041c25e842107564cc403d803301b504c6110821f1bf60b42090c0130c2e3d22081cef31e9611cc15940c9a442002c0f582bd235900fe14d88ea80270054009802f20ae184c01f80c915361b642408a8a81930b7c01fc10302121c42009d05701b600cc1b78613007e056400a801303a213b40a8815708aa38dc032902d112613441ee88ac8027002406d803306de184c01f85df02b204c401885c70a2e0054826801303aa014c32e80c9003e0014090888302ce28ca064c36f0066004c0ea8031019206a40e6401380f6012c00941cd8012145c2858093060e0eea064c00900661c44025807b03aa46dc32e8262807f00fc82b86db0a2a0324065909c81930dbc00a85030ad200cc0f285ed070a3fd42578e0e807f00548ca803f1de611cc7fa85ed0ad2066201fc03f0ad2036a01fc613026200c48ca801503a2032413185ed0b76033c0fb82d7007e19ac6bd417580e621ba098c1b323e9036e06580ce812304ac27981310c1e382a042c009002a024404283ff0bc2036c371912a81b7010437e8181047a036a042c0db0b12036c0e68181010a05d415541cd81b6021417d41258dfa036c0428181039902460c080910dfa07cc1308239024a181c8ab41f38302159c2e981248303106c1ff836e812306042e985f901b6134c26885c5012207360ba839a8303036c09285dd0ade0e24157805f06c5049630388be81b7002400a81250bc2036c0c0831903e506060c0801504fa080a06dc12501b607340f9c0090f9a00ac5d68e1a839b036c0c081f281b704940cc81250ace073413d874d0b52070c06d862084f71f3409283fb039a070c799864f21e6149a13cc0090d221a2c3714125839a01cc0928181063504960048181002a04940dc80fa824b06042cb82790f9a0734092846100f21d32092c009039a00543718607024a012213cc18101bd07ce60881f2839b060437e81cd04072e5c06f86c31c3507ce3778c0f1c3507c630b8198839b1bf40f841bd883618bc0de8623070e187a0dec0090d461b8a0c0c1bd07fe00540f981c30ade080c0c08337039a00243718c608303180c0f986fd0b420602101c0090d2213a43458603113107ce0de81f1802a09f20dec3ff037a0ea4015c44300561d320dec3ff07ee0ff426a8009175a1f348bb41b599aa329c15b8c88831306d432980fb037a440a0c1c0090bb105ae03a801a829b14d40e185450cb207ca09cc0790035015630386910c1a0d04116812700aa311209ac53b0021049e3068341034103e6004814c81d746bc47185850ac60452074c5270fb501560ea851304c101263e180e900aa007c0249245146903a63e180550036007c024895d129e4a5c3db876d213e0bf48df822c814b0c2c008405580923dbc3e182968093257402492450036002452d909f0686026c116826b059a282c4a68a290516125c17e835317ca3554690876305ce3b52024c95d00360124004850b003a0d543e087af0f72427c52d808d068643bc348849325823d444f9829111720e6a024c0090a161a5c00d8497003e0d1430384cd0d22427c1f88b93061a20f40d291070f5e1ee472d80551172114c2f181e3050e0aba00dc0490036007c50d924501d10126024801b01d22cac097800505163582024c01b003e286433d804901f204bc00a8a1109ce0cb4723925f10521d2c146816f0b8e1e1c00840498036142c074401b801203ac2858a03014a024c00d80eb0d161dfc0048a03024e264409a87c502d2006c2a68b3d014a2d0c6d987090f261f8c18f8491023e15e423486830d02406419884e50546238446e809d02f6046408e813903f60c2c024866f08a2)) (q (ReplayFast.packedGroup 6 0xb32092cb470459048e00f81a70631045e0398030821719e433d809b00021dfa06bc05301ae073407c907d03e503e600081850f6a37943d78a770f7213d41a9825281af014c367844d01f1023e000833702461ad203cc00104a5018601a80610ade407c70691310a9a01e40a540759d56326a030c035000201847df8159000201d2030c00102b200d4000806100eb01d42ba40619fc613d46e2404782b20006047804701be042c16b88bd054a07b416f81e90ece072c03081c101ae106c000866b048a1a8c213802c8217023c023800101be15b46e240478216021c02388768217023c152804704c21f6c2e5812507b2419206bc08f00023002047c0d70ad200cc0f484b702160dbc01681170216011c43d86a7113e03040fb838501ae12dc2b482df05ae1a2c018800102ee135404782e0822f08dc06b8569006607a425b810b06de00b206bc10b1d1e033c0008237172e1b0c34580470bc2045c06b8173067e2ea420441179e7e06ac00d40d78216011c06b410b8bc2011c3ed406b8a7219340c64047808e01ac060c617015b1d9c0a4407f85ba09bc45c4047808e042403f409998a6342c1258d5680ff01fc035912b0d4e242489380ad0cd60262056c15d008d02260c9818a80ff0224035c06b01be02b42b681a900fd02ce3b380de80ff01ac06f807f003638340f080b30ece072a059c3b501a502b60008dc480ff01ac042840680d70424023c04702f2011c085806b0376194a035c04701820d6408580b3015a106c3b382d300d601dc109817908920d6416981dd05be106c000868b0e5a06cc326870b02da16cc45c85bd022e09c403f40c1821602cc023872d0f1a194a023c5e1021600bc06081b7008e02262b48174808f00045ec823f01121a94023410b81f62a1407e868b00bf08dc2b4836f006621bc25b805f00d60d8c14c91710215062e0ca8197031506ce162878c835700c42198439002618d4161416d8e9a19543e6413d842a10ec11c400182da13d427b813d203e00040d981bf0356006c0e583b503c3314c1778d568397356c1778c56835701d40d541bf82da13dc09e81ab037604240bc41b38ece04f20d5c16d09ea13dc09e800109e21d9c01881ab00361f6c80f84a3078e01e41d1801103de234401e8305117906ae21e8439062105b609e86ab0d5205b41ba813c835301dc437416d8ece086c488413d827a0abc0b6810901bd05b6329813d8d520662000c13d0002025c069412f837605e2000cd9f09ee0004097413d8d52367a097cc6b0d52034a000c6a90001026e04d801f01f2098c09781b31b0e08aa097c031025e026c00f80f91d72098a097c09b003e03e41318015047a004c1788ae905d903e607c83310136007424a913505d903e6922809b003e0a5c176813d01f2098c097803125e203140668b9b05e104be03a80f98136491400f829705da05a413184df0036124c28787ab0f5e38143dc813d1f523f5419480c50c0e0a0c1168f51000e01cc008409b81f20bb404d8eba81f303e4198812f20fa28d2097c0f90662080c195813d025d03e604d816d146a004c93b82f10036120c07c80308137026c19881a905da36cc3d581ab146a06e4254816b121a10c45118ef905e106ae0d482ed027a026c1988203065a04be09781cb0026005400d82f124a6288a0d4c1a9146a0694018809b0662080c0df8ba923e60bc406284350dd206ac3d58db51ff24a5c5188a23003615c472041aba3e60314196878b1d0e39fc2588fe70356006a0e4c1b30061026e1019245146a21a49228a3504060bf40d2809b00620bc421a92d90f6e1db434891bf107906ae9388079002105b6936820281ef03dc2894009846a0022096c1ab03ce081c6ad41118292028c18d41018872166c3e98e6d0f0218e438181010ee103a60ac81d50b420d6c27140cb8946006a058c1e10bbe0982055c0ab019e0984058834d261d00fe08a81b1007d02c62ee87db0bbd02ae03a80cb016202aa065c047019e09841e490f30c060922058c0750036125c820826102da07240df82e721de04ec194833f01623d2c07c82f505f610dc1f740b18212033a055c0cf008e02ac05882610bbe002408a81b10196017c475829f0041032e067804701560044065825e8013098429b85410a7e144c067800904b603a2004c00904120d04141400981d2082429f85410a6e033c13085d50a4e206400481f90451002613085d517b214bc29b812d0ba2150429f8527022216dc10480cf00120d7434d8659042e05fa1aec393007613b4410422984b60a02004c2610ba200242ea411184c214fc2a08537045204441af835d0a250d7e2a0853f04c214dc067822908022074289422986be1504130853f0a6e144c10480cf006e15040748229050214dc40c836c86bf174c13040e984c2033c29f85410a6e03a42ea435d84c216dc2dc85370a5e04b45ec84d486b709841ac82348447088c09a435981be098404388770212194a13ec08511dd00b6036802c848709f400f8a28800300046ac865f048606ec69f433b8b3e006a199c0ef0fb50b2e1658422830f042c0c3803085d709bc0674293839a335a05cc0b91191091e98682808417091c0e642078d3a34c20f3c20f040e34820d5cd7d1a9608146944045808a0a4c6984171994e082c667416f999a332c1da8cce828f35646ad83b51aad) (q (ReplayFast.packedGroup 6 0x112c6da83bf1cb21eb408c84b51ce2053441f8725051e017408b8069012e014c2e391b1007a063c156404b822e03b2017c02f00f6012c8f94033806632c2046c1431b76032c0378065039e067c061802105d62224046404982c2001a00ecf5300020124049801d008e06dc3c3801104aa0252072c07702d5031e25e90148127001c248801f01b601240c98317069205a46d99019063e11a408f87e30e1216c4340800709220a8c00084e5008e06dc3c38097002205ec7af82ff023a0392024c093000e1244272801f003a36d43d68de31e06040c7cd80ea80873b7c04d4007803e001c13d8043003e031c02482d101260d0434890310cca01546228237022e01b403b809d0372309a063c049062e007c2a6809b1dbe036c1a086910799012600f82d10286012403691b1014d012600f81e509661a4417c91f31d7620f406e809d0cb60b1a021c01f000e09ec008809500860c5c024801f03ca004417b81430a12127422191f3032605cc19f82cf01ce026c34a9227088a01142ac860d02ba034411d4049802202540d28049104605744d640498a9a07340088095034a050c284849d0886007c16891f3067e46c40738377244e1f3c06381a7051206ba021c011012a061403b801f000e09ec021809b009203d476f80da81eb46c41a0869100ba01a423240498086007c0f28303088a40c430383410cca049c16782db0542439c024404389ea15340be4007803a007c0218131000e29da05ec68b00be08b43c391c68173142c222407f887a090a038c1b5022641fa033c26107fe033a019c033119203f405c80ed006201c40944033817a02e4076810d00662a14018865b199a03d4639403380ce00cc25b80310252061c13e807e8253021c0dc410d817203b407d81790072021c0dc8030817b02e407680bd021a04bc07d410d81da02e405e800101462a141998030817b232407e8087005e02f401840b981da043409488c90ca616ec0cb85a7017104a608680ed028203ec0c48129007207741c74141821a00040518569150a00e41c78128821b043404281298ece05ba086c0fd0ca60ffc0f8816e81db025400840b98ace05ba04accd70047025401181fb0172185c41781c1083618540b8828123620432011c02302e2324a064c087039d008e01182ff19710236094814102c9008e04a91db006607ec0e98563032a008c0b181eb0246061c0258201011a2224064816b09a22b7407641eb82aa476c16f85630b0616aa011cbaf00462e320b8c219012b32c40b8820903d60814103856905ae07ec12c80950639081e109820503d608240fd820f04ae081a107c205041e0702109c20503f602e4107c26d0c3908161028cb083d708240fd82bd00661c1c90687d903f6082415e803903d614b465881fb17d608166548205199d025613a8094841308246584095838a09740278033076e23ac1b184cf012a46c4010420784320c7402d827704ea07140278beb0a5a163410380cf005e23ac0aa81630989081e02781c5006623ac1b184cf040e02540648020841332e41078cce840f0f7c30e42038b2e09f42f241fd809a122403d816c83ef000405a874881df15ac0bb407b81de01ea0dcc0ef0b9502f607780bc81db03bc076407781de06e2018c077006105ae0b58030816b02d40184105820a00c2070c0e10061037606e803082130424018405d80ba00c20d2c1a5006101a60348030820f041c018411180020442074c00101d100f601e80de838f071c253417d800205f205cc0b9150907be00281cc83db136c1b841e9867209ca0f3c00110a5078600087d88087007402140a3814609620e5c001064d06fe0b9931c8377000447f41b78002212a0d9c001102d06ae0008552835300043694197800217b20cac5630439064e00086a0831b00043be40bf800202fa0c5c0010bd501ee1d7807a82ef0ebc1c8401b878e006a0bac37f003505b61e0801a82b316a400d407780ee006a038c071003504ae1c0801a824b169400d41238786006a087c3c500350196032801a80df01bc00d40f98936006a06cc3a50035035e09b811481ab000441940c7801a1e62039c41b018d017e000810e80b308b4192404389be110c021809b01b205a400380f900be17bc304860301ae01cc091842d120e22dc28880c500361eac3d6849b1c0a2d1c7d4822d06520c74422823100ee0d8402c407381b203e4279883b010a0354039832921de2f8409582aa80e72fa4360405f81f2010c06c800702d2026c26f807301ae017c1948fa91c0a1eac8a0816a80bf010c04d80d9000e01cc06b80f90a16137c02f8123085a0494926405f907602140ac827f050a196c083840704fa017c07e41598582052e0e68148824b05a426f83cb085a2b9428880c50f5a04941414123803e052a039c0f901b205a43ae82a70036124c3ee87ab1c0a3ea419488ab00e6016a07cc50b0372010c06c80070a160a4a06bc01f001f3b7c1484007868243bc285801f208240c43328055000e035c02e8069001d0366021809b0a16007c16a80d920621ed433287ad00aa2d1c1f5812281b30bec00f82d50a16010c04d81cd0f6a113441584130f5a040c19485ef01b22d1c12781fd01aa048a06cc01f05aa03641274043803e000427a80f904a6010c31c84950f6a409408140f99ea60004285801f008603e4029414b9dbe) (ReplayFast.packedGroup 6 0x4e439e408d8bca03a2015c0e90bca003c2b780db0cba40e431d800f01d200f4075800f0e7a045c046802b0a1201da015c0eb01d2003c39e80410056070c08b808d02be1fac08d807681d70054074c00f084a1cf2072c38f0271036e01f8060811b003c2b780410e7a04e41c781170272087c66680450bca48f2007c01d203e023427682cb03a20754008856f00820e3c07c82df005644dc0a8800e811b036c0e1801d0ade01041c7808d03aa050c16f8011203e15bc020838f01f200ac89b815d001f003c096408d811a05aa06dc1d501da00742b78041071e039206bc2bd02760b2a002c6d5002603540148005085e02ea06ac07f085e023a010c4e31e7100768d881d50082223406a801d015e08cc0e0401d8ade010400381c30042051400e817701ae381a06ac01503aa010444680db01aa0b7c015807702e6150c0e091b102ba0804079821081b7075405a8041111a1f6206bd2bf24423ab206ac56f038606c406a868b0d220754020888d002a0cec0e6862281ab15bc0208177038606c43458691005612fc0ea801501aa02d410140d580220b7c03d849d028a3ccc0e68583108e166c6c880d185fa02e2001c0030279030e00183068173000c1a140a9800602a205bc0030645027e0018314813b000c179409780061dba049c00305b1023e00182b48113000c11c4087800628ca03fc003042901ce001881a80db000c0f9405d800628da02cc00302cd010e0d48043039a044c8cd9030808709e4190403d80b214e401f85a10f4a00f448782a0807b00f4203403f8086017403685a1007d01b602e818b008614e429680ff03810176021818b000202dc296801509ee063409b902314120c240de847d093a180c30e85a10b0a160c487801105b62efa02cc6030c39010e00a84f70316000409b804303963ce40638f83011e165c17481f7071215bc2b080af0256090430e923d00af071c022804980ee3332021c18b026e010c02481bb0e920f5c15d80ef0082037a024c18b009218742fe818b0092000405b84f7026e0aec31186a3000204dc116817d01aa018c4754049800202dc021818b026e157c19b8e830c2a012406882bb02ee16cc02c40498316000411a9004808b10cc03f4043808a0494184804301ae18b40c584f702b2032c09b8125066e00fc00080b708fa4c1c09184c3080501160c580010c3a012409c922d105a00441368044809304e401f404389ee062c84581751ff500fe0c581bb007b1cf406f4007819612740bb4003800e491400180530172001a01cc039039d000e00380150006015c199809d18aa00f402b84390866012201ec00300ae027401f83331882007e144802e8007001c00a8002803b01bc01e400f80ca489a001c0070006003c00e82e30daa43ea00ec01d003e003c15f805d000e01ac021400f80ba001c035809b0006015c00680130572007400f800f050e01b427682b111164ccc3f9865706e6229431c86d51bb2187409087850b8e042c3fe869880db001c02e806b013604e404480108007017419d8593000e01ac04d8057001a024c039808709221904007806d05c61b5407b8002801f015c003801300ba01ac04d801f15d249140074087810e001a039c05d024a0cec09c800700ae00341ab8503088613b4436888b0fe6144c08a8073114a1b5411a81cf010619a41234093800e0074049854704ce44dc158409380ba04e4008800700d6026c2258089a48a0bfc003801300ae00740448edf05c62ba405d4089800e007c098812120ee042c39d406b89e21b6c1aa405d800e01742768499056204cc292803f10da0e3a02ec057003a001c00f805d0262004c00a8287057e027c3aa405d80d600442cd805700ba026c04486411cda120c0244089800e0054043c013003e0cf457482b280d7017404d8057000e007c009801500d60464043833d071a0aca043c49702d2122a035c1d50616154406f8261010e123202ec007002a015c003801f00d6004402e8ae900261b6c08082b280bb00442cd800715aa007c003805d08e20b3424b863900db4974337406b80ae001c00684f10db6011c56a806b135e03a4454405d804a0ada024c007003e004c0244057800e07240254049802a0b0a01fc015000d00f60328020803b3ae400340198466073a006c019001a073c1b74007800e0074019c095005f04e4008401d803a001c072401d8092014c003801f0306050c8d8806f014d001e00e809b000e123c8c48053007a00cc04a8011005e007404d80070c82139422581d506161e1c02b8c6e807b00cc04a8011005e007404d8007091e4624225859300a601b40ea830b001222741f18063045a02c401f4033805e007404d80070c82123c8c4844b006636d41df87af02321ee40a6866f00a6164c2cd805d002100ce0178007091e007404d918909ca112c00f82d103ca00f4008805d0b2600ca02ec30b03aa01b442c804f02ae045c2a8807704c20224128403d803e001c247801d013646240f2802f09ca166c019c2d10c8246c41dc80db066a46ec1a485c702862104053402f803a026c003848f2312007c01e82d103ca017404e802f005a00cc071865b00ee309a019d1f300ee00ca017c05d013a004404a828900ee00bc620405d803e001c247801d0136462401e81e5022e00442cd86f901ea036a01ec01d0136001c320848f2312)))) (q (q (ReplayFast.packedGroup 6 0x1a4c01188c10dfe032a011c01504c200e40e0401f802a002c0048333051631046b080a100520c4200bc01500120034116801704c2177c0cd800b0046007c09c40238d2e002c00e800903de02ac012401f803a002402e82fb0026120c05d4017802a0024006801d03b207540cd80530602190c00b84e70b9a06b417d4017802a49a4171400b85fa005424a8009003a002c3f68ea31ff249f42878db505c60cf404d84d70f96000402381b303c2153403c8329017a48b2005c49521ba002c9a48495002e08940e1863900120a2c146801103aa076402986430c8e026c0cd807909ea41f42a34017802a18e4004801d05c610ec7fc87ad0f0639c400f8017051a00440ea80530c86191c04d8023010d005e00a801d05c6002421d8ff90f5a1e0c738801f0c72125428580170652017c116809b039a4b043208d5300a6035c043400b80164d2200bc015001200741a8876b1d4e3a8c7fc82e2801718e4285801700a600740d981cd004e00240058077061e0254052400b802a002411680cf001602c416f800d04e6050c75d819b014e132c0d8802d00b6054c0ef40178c8606cc04d400b802a005c00581ce804f00540048333005d007e004800111a6026a00ec0150012003482086d5003e01dc00e80150666009a00fc173002a0d14303801f0d221b3424390410daa014c17c8009001a067484f8043003a0c34199815d044e22f200fc60702e60d9c1a28607033a068c073909f104646c4186826b0c16078c00f802c80130024025403186f231b2017c015022221ea013c015000203ec54280a301f9008e27a807880371eb43c187ab0f16241c7da85ef072a187400d85c706e607b200fc1f106b1007630380550cca40ba004c1070212002408b801d008e007c068815d004e008c0e481cc8047363c62780231b11009e00a800f000e44dc067826d0269008e63f807d1aa602a401383e71b221f44308821903fe35cc140401f802a011c0848375019e16ec0cb85650ace24240a580472302026c04f8641033207bc043401d822e0424068801d02ba22f200ec1090fb1002608381090c0e0d043068283050a0f94116830d009e08640fc8091001200c200cc01500020d9474780a301a5005600a801f00321794311801d039a181c011402d82ba088a011c0191086007e0118019005a057409c8011003e0832016c0230065007e011801f0069008e00a8085003200d40118053028e0a2c044843d0092050c75e91f302ba055c32d8075096e101a011c0850032051c00a803505120a2c0088093011210f402491f301c600b200cc01902ba335c00c815d005e008c008402f8442006600e8035002a006404d804900ee02540088159087a027200ccb0302e600bc00c81c3068e0d3c60982c905d207c42f24019803202b400c8041006e00bc00a80350c2e00f4022865e807b01349428617002a00743ab847703b60c4c5c187e107e100660208015003a00f400c803f04ae427c0e6403f802a010401b80190bca007401f8260809b005400e8085001e0064033803f846a00fa01bc5630abe15742b0813f02fe0ba4203803703d101062bf86110836010415481b0808318540208563029220f2020c61108361854452883d037e022c18d829b08ed00fe0e6820b1d5d00be0ac8125067605cc00a801d005e0cfc2668695034206c445f85af037e073414d8265029100be0ac812506761854308841b0362106c452883d037e0a6c1268148804b01dc04e402186ae006a00ec0150002062c01780af007e21ac0128035003a187491e85fd0c06138c010833703ce0ba4058805702550076000818b005e00fc43584f7003a0054000818b007e21ac16f84f7006a0d6c02686030b4216042c2833b0ee6001c00880450806340c2648040809b062c012803f00420aa419b404182c6010200ec01d03aa095c22f840305d2031c2ab83248083013403d403d8bca00ba01ac015006a010401e808500a203b40b7803080a3045c01e801104aa05ac03481910b36449a020c0dd23e500d62f28034807b00f42f280c1007b00d401e80410212194a020c767006900f60598035816a00be02084068033179430f40099d1e02641da9126800f00d40078019005e018c0178091003207ec0038539001e002401e80510b1a163c0af817080a3003c2248443045e023201ec00f0a7600f430e80610a7a0244028815d00e101860c5806080e337440e88e1280a3082c310403d8c3a02442c880d90bca0e3a003c02f0c3a00640fd8091001e002401e8bcd0a7601c4003815b02aa0144221841903560532028c48903fa05b4028838f01c21412038c09105b6056c97f811506de368c0c08a9a80c707ec16f82db17e900f61728018805f44dc01a802f003207ec048800f021e16ac0bb85850b021dcc2f2844301be00f405a82df008a340c003815503f900be00a9136803300bc0088091006a039400780190bca037a00cc00f003208b40334019806a02441c78a9b00620064140402f8122003c01a806304d2019c1c7802e80c7003c004801103ea018c1168091038a0454033828301060dac0e78105063a0cbc14e807100a5018e00780628123159c8ab408d84c20e4c0674063845a033a020c00f01bd00ee06f826100760322015c363029d003e074800f0ade010439e81c30056023406d81771e12018c04840db801e) (ReplayFast.packedGroup 3 0x233400d400b8012000400580491752023c00a800100fe002c044800900921ecc018400b802a0024002801d000201b403f8013011e003436d800b0136003c03984ed03a20d2c04b80c30e81003e0788d64801b00540008013011e01fc00487f31ad203c4039400b802a0024003800f0c2600ea002c01506660062000c005013606dc00a800d012a0044005801d116601740008009036607540eb8053039e0c0405f8193052a20c418b400d916600240c98076800b007c004800b002e0044146800d001200441468015001235840028d58801b005404a822d0012003403b8509067e47cc5d4814304e6031407182430996)) (q (ReplayFast.packedGroup 2 0x8b40079257072a0084037813900ca049419d802b052a02e41e9400f80120074000800d00b2002c024806b0136204c036400d9d72000400e800f002217bc0064011802a103c0c980b6801f00540008089095a01fa006c015000201fc04484db0796002c0658009000a1eb43c191f3067e08b43d480c50f7e) (q (ReplayFast.packedGroup 1 0xc00980d4800b0004004800b000a023c009808106d20122002c01500160024002801d000201b4049807f001a012402c806b019a026c51d85ef000e) (ReplayFast.packedGroup 0 0x1400a80010012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32034 : (runProg 6 (evenMask 217) (s32034,get4 s32034 0) p32034).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1.H2 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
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
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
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
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1084 := (m.upC 20 1 [22, 4, 52] (by decide))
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
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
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
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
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
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1366 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1572 := (m.sepC 30 (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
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
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1838 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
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
  have Z2237 := (m.upC 42 1 [46, 10] (by decide))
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
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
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
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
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
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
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
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3970 := (m.poolC true [62] [16, 32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 41] [16] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4193 := (m.poolC true [14, 21] [16] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4213 := (m.poolC true [14, 31] [16] 0 0 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4233 := (m.poolC true [14, 47] [16] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4245 := (m.poolC true [14, 61] [16] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4249 := (m.poolC true [14, 62] [16] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4291 := (m.poolC true [19, 41] [32] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4461 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4581 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [16] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6065 := (m.poolC false [5, 29] [40] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6073 := (m.poolC false [5, 33] [40] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6285 := (m.poolC false [15, 57] [40] 0 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 29] [40] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6576 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  intro h16 h27 h30 h60 h64 h68 h76 h78 h87 h88 h91 h93 h94 h104 h120 h124
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u12 := (R u76 Z565 76)
  have u23 := (R u87 Z1148 87)
  have u29 := (R u93 Z1466 93)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u59 := (R u60 (R u43 (R u27 Z3009 27) 43) 60)
  have good : Claims4 f s32034 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3879,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z993,(R Z5126 u78 78),Z993,Z993⟩,⟨Z1989,(R (R (R Z6580 u30 30) u94 94) u104 104),Z1989,Z1989⟩,(R u120 Z2819 120)⟩,⟨⟨(R u1 Z206 1),Z4232,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R (R u87 Z1197 87) u88 88),Z5287,(R (R u87 Z1197 87) u88 88),(R (R u87 Z1197 87) u88 88)⟩,⟨(R u107 Z2237 107),(R (R (R Z7139 u30 30) u94 94) u104 104),(R u107 Z2237 107),(R u107 Z2237 107)⟩,(R u45 Z3117 45)⟩,⟨⟨(R (R Z379 u4 4) u16 16),Z4586,(R (R Z379 u4 4) u16 16),(R (R Z379 u4 4) u16 16)⟩,⟨(R u60 Z1426 60),Z5489,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R (R Z7444 u30 30) u94 94),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3395⟩,⟨⟨(R Z696 u30 30),Z4812,(R Z696 u30 30),(R Z696 u30 30)⟩,⟨Z1769,Z5852,Z1769,Z1769⟩,⟨(R u113 Z2603 113),(R (R Z7739 u30 30) u94 94),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3660⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4011,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u68 Z1035 68),(R Z5167 u78 78),(R u68 Z1035 68),(R u68 Z1035 68)⟩,⟨(R Z2043 u104 104),(R Z6917 u16 16),(R Z2043 u104 104),(R Z2043 u104 104)⟩,(R u120 (R (R Z2891 u88 88) u104 104) 120)⟩,⟨⟨Z263,Z4291,Z263,Z263⟩,⟨(R Z1304 u91 91),Z5321,(R Z1304 u91 91),(R Z1304 u91 91)⟩,⟨(R u107 (R u76 Z2275 76) 107),(R (R (R Z7264 u30 30) u64 64) u94 94),(R u107 (R u76 Z2275 76) 107),(R u107 (R u76 Z2275 76) 107)⟩,(R (R Z3184 u30 30) u64 64)⟩,⟨⟨Z477,Z4656,Z477,Z477⟩,⟨(R (R u93 Z1515 93) u94 94),Z5624,(R (R u93 Z1515 93) u94 94),(R (R u93 Z1515 93) u94 94)⟩,⟨(R Z2486 u104 104),(R (R (R Z7503 u30 30) u88 88) u94 94),(R Z2486 u104 104),(R Z2486 u104 104)⟩,Z3488⟩,⟨⟨Z775,Z4871,Z775,Z775⟩,⟨Z1807,(R (R Z6136 u30 30) u94 94),Z1807,Z1807⟩,⟨(R u120 Z2661 120),(R (R Z7787 u30 30) u94 94),(R u120 Z2661 120),(R u120 Z2661 120)⟩,Z3719⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4130 u78 78),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1098,Z5199,Z1098,Z1098⟩,⟨(R u45 (R u43 Z2114 43) 45),(R (R (R Z6973 u30 30) u88 88) u94 94),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,(R u60 Z2958 60)⟩,⟨⟨(R Z298 u78 78),Z4364,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1337,Z5385,Z1337,Z1337⟩,⟨(R u109 Z2317 109),(R Z7357 u16 16),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3238⟩,⟨⟨(R u107 (R u76 Z542 76) 107),(R Z4755 u78 78),(R u107 (R u76 Z542 76) 107),(R u107 (R u76 Z542 76) 107)⟩,⟨(R u93 (R u87 Z1613 87) 93),Z5759,(R u93 (R u87 Z1613 87) 93),(R u93 (R u87 Z1613 87) 93)⟩,⟨(R u113 Z2517 113),(R (R Z7600 u30 30) u94 94),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3531⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z5065 u78 78),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u68 Z1867 68),(R Z6304 u88 88),(R u68 Z1867 68),(R u68 Z1867 68)⟩,(R u113 Z2720 113),Z3773⟩⟩,⟨⟨⟨(R u68 Z174 68),(R Z4184 u78 78),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R (R Z1143 u88 88) u94 94),Z5241,(R (R Z1143 u88 88) u94 94),(R (R Z1143 u88 88) u94 94)⟩,⟨Z2204,(R Z7016 u104 104),Z2204,Z2204⟩,Z2997⟩,⟨⟨(R u87 Z336 87),Z4555,(R u87 Z336 87),(R u87 Z336 87)⟩,⟨(R u27 Z1365 27),Z5464,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u45 Z2334 45),(R Z7399 u88 88),(R u45 Z2334 45),(R u45 Z2334 45)⟩,(R u120 Z3310 120)⟩,⟨⟨(R u76 Z610 76),Z4782,(R u76 Z610 76),(R u76 Z610 76)⟩,⟨(R (R Z1675 u88 88) u94 94),Z5788,(R (R Z1675 u88 88) u94 94),(R (R Z1675 u88 88) u94 94)⟩,⟨(R u113 Z2551 113),(R (R (R (R Z7659 u30 30) u64 64) u88 88) u94 94),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3613⟩,⟨⟨Z927,(R Z5089 u78 78),Z927,Z927⟩,⟨Z1943,(R (R Z6416 u30 30) u94 94),Z1943,Z1943⟩,(R u120 Z2774 120),Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3883,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1000,(R Z5151 u78 78),Z1000,Z1000⟩,⟨(R Z1993 u104 104),(R (R Z6588 u30 30) u94 94),(R Z1993 u104 104),(R Z1993 u104 104)⟩,(R u120 (R u87 Z2823 87) 120)⟩,⟨⟨(R u65 Z227 65),Z4236,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1213,Z5296,Z1213,Z1213⟩,⟨(R u107 Z2241 107),(R (R (R Z7179 u16 16) u30 30) u94 94),(R u107 Z2241 107),(R u107 Z2241 107)⟩,(R u109 Z3139 109)⟩,⟨⟨(R u68 Z390 68),Z4596,(R u68 Z390 68),(R u68 Z390 68)⟩,⟨(R u76 Z1451 76),Z5498,(R u76 Z1451 76),(R u76 Z1451 76)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R (R Z7453 u30 30) u94 94),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3451⟩,⟨⟨(R Z746 u16 16),Z4832,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1776,Z5868,Z1776,Z1776⟩,⟨(R u113 Z2613 113),(R Z7753 u64 64),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3679⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4025,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z1064 u23 23) u29 29),(R Z5173 u78 78),(R (R Z1064 u23 23) u29 29),(R (R Z1064 u23 23) u29 29)⟩,⟨Z2048,(R Z6925 u16 16),Z2048,Z2048⟩,(R u49 Z2911 49)⟩,⟨⟨Z273,Z4312,Z273,Z273⟩,⟨Z1311,Z5342,Z1311,Z1311⟩,⟨(R u45 Z2301 45),(R (R (R Z7311 u16 16) u30 30) u94 94),(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3198⟩,⟨⟨(R u76 Z488 76),Z4688,(R u76 Z488 76),(R u76 Z488 76)⟩,⟨Z1572,Z5631,Z1572,Z1572⟩,⟨(R u49 Z2502 49),(R (R Z7522 u30 30) u94 94),(R u49 Z2502 49),(R u49 Z2502 49)⟩,Z3498⟩,⟨⟨(R u76 Z810 76),Z4883,(R u76 Z810 76),(R u76 Z810 76)⟩,⟨(R u107 Z1827 107),Z6202,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u120 Z2673 120),(R (R (R Z7793 u30 30) u64 64) u94 94),(R u120 Z2673 120),(R u120 Z2673 120)⟩,Z3756⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4150 u78 78),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1105,Z5206,Z1105,Z1105⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R Z6983 u30 30) u94 94),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,Z2965⟩,⟨⟨Z305,Z4436,Z305,Z305⟩,⟨Z1347,Z5392,Z1347,Z1347⟩,⟨(R u109 Z2322 109),(R (R (R Z7362 u16 16) u30 30) u94 94),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3261⟩,⟨⟨(R u107 Z556 107),(R Z4761 u78 78),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1630,Z5763,Z1630,Z1630⟩,⟨(R u113 Z2521 113),(R (R (R Z7634 u30 30) u88 88) u94 94),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3550⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5071 u78 78),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1890,Z6318,Z1890,Z1890⟩,Z2754,Z3800⟩⟩,⟨⟨⟨(R u76 (R u68 Z178 68) 76),Z4193,(R u76 (R u68 Z178 68) 76),(R u76 (R u68 Z178 68) 76)⟩,⟨(R u87 Z1185 87),Z5268,(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨(R u43 Z2214 43),(R Z7025 u104 104),(R u43 Z2214 43),(R u43 Z2214 43)⟩,(R (R Z3047 u91 91) u124 124)⟩,⟨⟨(R u87 Z345 87),Z4562,(R u87 Z345 87),(R u87 Z345 87)⟩,⟨(R (R u27 Z1382 27) u59 59),Z5468,(R (R u27 Z1382 27) u59 59),(R (R u27 Z1382 27) u59 59)⟩,⟨(R u45 Z2338 45),Z7406,(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3323⟩,⟨⟨(R u45 Z622 45),Z4789,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5810,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2555 113),(R (R (R Z7677 u64 64) u88 88) u104 104),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3617⟩,⟨⟨Z932,(R Z5095 u78 78),Z932,Z932⟩,⟨Z1959,(R (R (R Z6460 u30 30) u88 88) u94 94),Z1959,Z1959⟩,Z2779,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3970,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1015 u4 4),(R Z5157 u78 78),(R Z1015 u4 4),(R Z1015 u4 4)⟩,⟨Z2006,(R (R (R Z6600 u30 30) u64 64) u94 94),Z2006,Z2006⟩,(R u120 Z2867 120)⟩,⟨⟨(R u65 Z237 65),Z4248,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R (R Z1223 u23 23) u56 56),Z5302,(R (R Z1223 u23 23) u56 56),(R (R Z1223 u23 23) u56 56)⟩,⟨(R u60 (R u43 Z2245 43) 60),(R (R (R Z7229 u30 30) u88 88) u94 94),(R u60 (R u43 Z2245 43) 60),(R u60 (R u43 Z2245 43) 60)⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨(R u65 Z437 65),Z4620,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u93 Z1503 93),Z5608,(R u93 Z1503 93),(R u93 Z1503 93)⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z7457 u30 30) u94 94),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3456⟩,⟨⟨Z750,Z4859,Z750,Z750⟩,⟨Z1781,(R (R Z6066 u30 30) u94 94),Z1781,Z1781⟩,⟨Z2626,(R Z7762 u64 64),Z2626,Z2626⟩,Z3684⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z4032,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u87 Z1072 87),(R Z5181 u78 78),(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z2054,(R (R Z6937 u30 30) u94 94),Z2054,Z2054⟩,(R u113 Z2928 113)⟩,⟨⟨Z285,Z4331,Z285,Z285⟩,⟨Z1321,Z5351,Z1321,Z1321⟩,⟨(R u45 Z2309 45),(R (R (R (R Z7334 u16 16) u30 30) u88 88) u94 94),(R u45 Z2309 45),(R u45 Z2309 45)⟩,(R Z3207 u94 94)⟩,⟨⟨(R u76 Z500 76),Z4708,(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R u27 Z1591 27),Z5642,(R u27 Z1591 27),(R u27 Z1591 27)⟩,⟨(R u113 Z2508 113),(R (R Z7534 u30 30) u94 94),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3506⟩,⟨⟨(R u76 Z820 76),Z4896,(R u76 Z820 76),(R u76 Z820 76)⟩,⟨Z1838,(R (R Z6248 u16 16) u88 88),Z1838,Z1838⟩,(R u49 Z2692 49),Z3761⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z4158 u78 78),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1114,Z5213,Z1114,Z1114⟩,⟨Z2176,(R (R Z7001 u30 30) u94 94),Z2176,Z2176⟩,Z2989⟩,⟨⟨(R Z323 u23 23),Z4452,(R Z323 u23 23),(R Z323 u23 23)⟩,⟨(R Z1354 u94 94),Z5411,(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨(R u109 Z2326 109),(R (R (R Z7366 u16 16) u30 30) u94 94),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3293⟩,⟨⟨(R u76 (R u68 Z596 68) 76),(R Z4767 u78 78),(R u76 (R u68 Z596 68) 76),(R u76 (R u68 Z596 68) 76)⟩,⟨(R (R Z1650 u16 16) u64 64),Z5769,(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u49 Z2526 49),(R Z7647 u88 88),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3559⟩,⟨⟨Z906,(R Z5078 u78 78),Z906,Z906⟩,⟨(R u45 Z1904 45),(R Z6348 u64 64),(R u45 Z1904 45),(R u45 Z1904 45)⟩,(R u120 Z2762 120),Z3817⟩⟩,⟨⟨⟨(R u68 Z183 68),Z4204,(R u68 Z183 68),(R u68 Z183 68)⟩,⟨(R u87 Z1189 87),Z5272,(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨(R u107 Z2227 107),(R (R Z7056 u16 16) u88 88),(R u107 Z2227 107),(R u107 Z2227 107)⟩,(R (R u60 (R Z3074 u59 59) 60) u64 64)⟩,⟨⟨Z356,Z4569,Z356,Z356⟩,⟨(R (R u27 Z1386 27) u59 59),Z5475,(R (R u27 Z1386 27) u59 59),(R (R u27 Z1386 27) u59 59)⟩,⟨(R u109 Z2358 109),(R (R (R Z7425 u30 30) u88 88) u94 94),(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3373⟩,⟨⟨(R u109 Z659 109),Z4794,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5827,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨Z2575,(R (R Z7701 u30 30) u94 94),Z2575,Z2575⟩,Z3632⟩,⟨⟨(R Z959 u23 23),(R Z5101 u78 78),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1967,(R (R Z6534 u30 30) u94 94),Z1967,Z1967⟩,Z2801,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3992,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u68 Z1025 68),(R Z5163 u78 78),(R u68 Z1025 68),(R u68 Z1025 68)⟩,⟨Z2021,(R (R Z6892 u30 30) u94 94),Z2021,Z2021⟩,(R u120 (R Z2887 u104 104) 120)⟩,⟨⟨Z249,Z4252,Z249,Z249⟩,⟨(R u93 Z1286 93),Z5314,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u107 Z2269 107),(R Z7251 u104 104),(R u107 Z2269 107),(R u107 Z2269 107)⟩,(R Z3179 u64 64)⟩,⟨⟨Z459,Z4632,Z459,Z459⟩,⟨(R u93 Z1509 93),Z5612,(R u93 Z1509 93),(R u93 Z1509 93)⟩,⟨(R Z2482 u104 104),(R Z7474 u104 104),(R Z2482 u104 104),(R Z2482 u104 104)⟩,Z3463⟩,⟨⟨Z758,Z4863,Z758,Z758⟩,⟨(R u43 Z1792 43),Z6084,(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u60 Z2642 60),(R (R Z7778 u30 30) u94 94),(R u60 Z2642 60),(R u60 Z2642 60)⟩,Z3712⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4122 u78 78),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u93 (R u87 Z1083 87) 93),(R Z5192 u78 78),(R u93 (R u87 Z1083 87) 93),(R u93 (R u87 Z1083 87) 93)⟩,⟨Z2062,(R Z6945 u64 64),Z2062,Z2062⟩,Z2946⟩,⟨⟨(R Z294 u78 78),Z4348,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R Z1330 u30 30),Z5376,(R Z1330 u30 30),(R Z1330 u30 30)⟩,⟨(R u109 Z2313 109),(R (R (R Z7353 u16 16) u30 30) u94 94),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3211⟩,⟨⟨Z512,Z4732,Z512,Z512⟩,⟨(R u87 Z1606 87),Z5753,(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R u113 Z2512 113),(R (R Z7588 u30 30) u94 94),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3521⟩,⟨⟨(R Z827 u78 78),(R Z5058 u78 78),(R Z827 u78 78),(R Z827 u78 78)⟩,⟨(R Z1859 u4 4),(R Z6285 u16 16),(R Z1859 u4 4),(R Z1859 u4 4)⟩,(R u113 Z2713 113),Z3765⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4168 u78 78),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1128,Z5217,Z1128,Z1128⟩,⟨Z2200,(R (R Z7005 u30 30) u94 94),Z2200,Z2200⟩,(R Z2993 u124 124)⟩,⟨⟨(R u87 Z332 87),Z4466,(R u87 Z332 87),(R u87 Z332 87)⟩,⟨(R Z1359 u94 94),Z5437,(R Z1359 u94 94),(R Z1359 u94 94)⟩,⟨(R u45 Z2330 45),(R Z7381 u16 16),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3300⟩,⟨⟨(R u76 Z603 76),Z4774,(R u76 Z603 76),(R u76 Z603 76)⟩,⟨Z1661,Z5777,Z1661,Z1661⟩,⟨(R u49 Z2531 49),(R (R (R (R Z7654 u30 30) u88 88) u94 94) u104 104),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3570⟩,⟨⟨Z922,(R Z5082 u78 78),Z922,Z922⟩,⟨(R u109 Z1925 109),(R (R Z6368 u30 30) u94 94),(R u109 Z1925 109),(R u109 Z1925 109)⟩,Z2770,Z3830⟩⟩,⟨⟨⟨(R u76 (R u68 Z187 68) 76),Z4220,(R u76 (R u68 Z187 68) 76),(R u76 (R u68 Z187 68) 76)⟩,⟨(R u87 Z1193 87),Z5280,(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨(R u107 Z2232 107),(R (R (R Z7109 u30 30) u88 88) u94 94),(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z3105⟩,⟨⟨(R (R Z374 u4 4) u16 16),Z4581,(R (R Z374 u4 4) u16 16),(R (R Z374 u4 4) u16 16)⟩,⟨(R u60 (R u27 Z1417 27) 60),Z5482,(R u60 (R u27 Z1417 27) 60),(R u60 (R u27 Z1417 27) 60)⟩,⟨(R Z2381 u78 78),(R Z7432 u88 88),(R Z2381 u78 78),(R Z2381 u78 78)⟩,Z3382⟩,⟨⟨(R (R Z692 u16 16) u30 30),Z4803,(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨Z1746,Z5838,Z1746,Z1746⟩,⟨(R u49 Z2587 49),(R (R Z7734 u30 30) u94 94),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3652⟩,⟨⟨(R Z986 u91 91),(R Z5120 u78 78),(R Z986 u91 91),(R Z986 u91 91)⟩,⟨Z1979,(R (R Z6572 u30 30) u94 94),Z1979,Z1979⟩,(R u120 Z2815 120),Z3875⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3880,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z994,(R Z5148 u78 78),Z994,Z994⟩,⟨(R Z1990 u104 104),(R (R Z6582 u30 30) u94 94),(R Z1990 u104 104),(R Z1990 u104 104)⟩,(R u120 (R u87 Z2820 87) 120)⟩,⟨⟨(R u65 Z221 65),Z4233,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R (R u87 Z1198 87) u88 88),Z5290,(R (R u87 Z1198 87) u88 88),(R (R u87 Z1198 87) u88 88)⟩,⟨(R u107 Z2238 107),(R (R Z7141 u30 30) u94 94),(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R u45 Z3119 45)⟩,⟨⟨(R u68 Z380 68),Z4587,(R u68 Z380 68),(R u68 Z380 68)⟩,⟨(R u60 Z1428 60),Z5492,(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z7447 u104 104),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,Z3399⟩,⟨⟨(R (R Z697 u16 16) u30 30),Z4828,(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨Z1772,Z5855,Z1772,Z1772⟩,⟨(R u113 Z2604 113),(R (R (R Z7740 u30 30) u64 64) u94 94),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3672⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4012,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1037 u88 88),(R Z5170 u78 78),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R Z2044 u104 104),(R Z6919 u16 16),(R Z2044 u104 104),(R Z2044 u104 104)⟩,(R u120 (R (R Z2892 u88 88) u104 104) 120)⟩,⟨⟨Z267,Z4294,Z267,Z267⟩,⟨Z1307,Z5322,Z1307,Z1307⟩,⟨(R u107 (R u76 Z2277 76) 107),(R Z7294 u16 16),(R u107 (R u76 Z2277 76) 107),(R u107 (R u76 Z2277 76) 107)⟩,Z3185⟩,⟨⟨Z478,Z4668,Z478,Z478⟩,⟨(R (R u93 Z1516 93) u94 94),Z5626,(R (R u93 Z1516 93) u94 94),(R (R u93 Z1516 93) u94 94)⟩,⟨(R u49 Z2491 49),(R (R Z7506 u88 88) u104 104),(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3489⟩,⟨⟨Z776,Z4875,Z776,Z776⟩,⟨(R u107 Z1815 107),Z6174,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2664,(R (R (R Z7790 u30 30) u64 64) u94 94),Z2664,Z2664⟩,Z3722⟩⟩,⟨⟨⟨Z88,(R Z4132 u78 78),Z88,Z88⟩,⟨Z1099,Z5200,Z1099,Z1099⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z6974 u88 88),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,(R u60 Z2959 60)⟩,⟨⟨(R Z299 u78 78),Z4366,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1341,Z5388,Z1341,Z1341⟩,⟨(R u109 Z2319 109),(R Z7358 u16 16),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3242⟩,⟨⟨(R u107 (R u76 Z545 76) 107),(R Z4758 u78 78),(R u107 (R u76 Z545 76) 107),(R u107 (R u76 Z545 76) 107)⟩,⟨(R u93 Z1614 93),Z5760,(R u93 Z1614 93),(R u93 Z1614 93)⟩,⟨(R u113 Z2518 113),(R (R Z7601 u30 30) u94 94),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3545⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5066 u78 78),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u68 Z1873 68),Z6312,(R u68 Z1873 68),(R u68 Z1873 68)⟩,(R u113 Z2726 113),Z3774⟩⟩,⟨⟨⟨(R u76 (R u68 Z175 68) 76),(R Z4186 u78 78),(R u76 (R u68 Z175 68) 76),(R u76 (R u68 Z175 68) 76)⟩,⟨(R Z1144 u88 88),Z5242,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2205,(R Z7021 u64 64),Z2205,Z2205⟩,(R Z2998 u124 124)⟩,⟨⟨(R u87 Z340 87),Z4556,(R u87 Z340 87),(R u87 Z340 87)⟩,⟨(R u27 Z1366 27),Z5465,(R u27 Z1366 27),(R u27 Z1366 27)⟩,⟨(R u45 Z2335 45),Z7401,(R u45 Z2335 45),(R u45 Z2335 45)⟩,(R Z3313 u124 124)⟩,⟨⟨(R u76 (R u68 Z611 68) 76),Z4783,(R u76 (R u68 Z611 68) 76),(R u76 (R u68 Z611 68) 76)⟩,⟨(R Z1676 u88 88),Z5802,(R Z1676 u88 88),(R Z1676 u88 88)⟩,⟨(R u113 Z2552 113),(R Z7663 u88 88),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3614⟩,⟨⟨Z929,(R Z5092 u78 78),Z929,Z929⟩,⟨Z1949,(R Z6456 u88 88),Z1949,Z1949⟩,(R u120 Z2775 120),Z3858⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3884,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1002,(R Z5152 u78 78),Z1002,Z1002⟩,⟨Z1994,(R (R Z6590 u30 30) u94 94),Z1994,Z1994⟩,(R u87 Z2828 87)⟩,⟨⟨(R u65 Z231 65),Z4245,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1215,Z5297,Z1215,Z1215⟩,⟨Z2242,(R (R Z7193 u30 30) u94 94),Z2242,Z2242⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨(R (R Z403 u88 88) u104 104),Z4600,(R (R Z403 u88 88) u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨(R u76 Z1453 76),Z5501,(R u76 Z1453 76),(R u76 Z1453 76)⟩,⟨Z2435,(R (R Z7454 u30 30) u94 94),Z2435,Z2435⟩,Z3452⟩,⟨⟨(R Z747 u16 16),Z4833,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1778,Z6036,Z1778,Z1778⟩,⟨(R u113 Z2614 113),(R Z7754 u104 104),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3680⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4026,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1067 u29 29),(R Z5176 u78 78),(R Z1067 u29 29),(R Z1067 u29 29)⟩,⟨Z2050,(R (R Z6926 u16 16) u104 104),Z2050,Z2050⟩,(R Z2916 u59 59)⟩,⟨⟨Z276,Z4320,Z276,Z276⟩,⟨Z1315,Z5346,Z1315,Z1315⟩,⟨(R u45 Z2306 45),(R (R Z7320 u16 16) u88 88),(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3201⟩,⟨⟨(R u76 Z489 76),Z4692,(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R u27 Z1578 27),Z5632,(R u27 Z1578 27),(R u27 Z1578 27)⟩,⟨(R u49 Z2505 49),(R Z7525 u104 104),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3500⟩,⟨⟨Z811,Z4889,Z811,Z811⟩,⟨(R u107 Z1828 107),(R Z6236 u16 16),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R Z2678 u124 124),(R (R (R Z7796 u30 30) u64 64) u94 94),(R Z2678 u124 124),(R Z2678 u124 124)⟩,Z3758⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z4152 u78 78),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1107,Z5207,Z1107,Z1107⟩,⟨Z2155,(R (R Z6992 u30 30) u94 94),Z2155,Z2155⟩,Z2978⟩,⟨⟨Z307,Z4440,Z307,Z307⟩,⟨Z1348,Z5396,Z1348,Z1348⟩,⟨(R u109 Z2323 109),(R (R (R Z7363 u16 16) u30 30) u94 94),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3262⟩,⟨⟨(R u76 Z592 76),(R Z4762 u78 78),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R (R Z1647 u30 30) u64 64),Z5766,(R (R Z1647 u30 30) u64 64),(R (R Z1647 u30 30) u64 64)⟩,⟨(R u49 Z2523 49),(R (R (R Z7643 u30 30) u88 88) u94 94),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3553⟩,⟨⟨Z894,(R Z5072 u78 78),Z894,Z894⟩,⟨(R u45 Z1892 45),Z6330,(R u45 Z1892 45),(R u45 Z1892 45)⟩,(R Z2756 u56 56),Z3810⟩⟩,⟨⟨⟨(R u68 Z179 68),Z4194,(R u68 Z179 68),(R u68 Z179 68)⟩,⟨(R u87 Z1186 87),Z5269,(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨(R u43 Z2223 43),(R (R Z7026 u64 64) u104 104),(R u43 Z2223 43),(R u43 Z2223 43)⟩,(R u60 Z3067 60)⟩,⟨⟨(R u87 Z346 87),Z4564,(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R (R u27 Z1383 27) u59 59),Z5471,(R (R u27 Z1383 27) u59 59),(R (R u27 Z1383 27) u59 59)⟩,⟨(R u45 Z2339 45),(R Z7410 u64 64),(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3324⟩,⟨⟨(R u45 Z631 45),Z4791,(R u45 Z631 45),(R u45 Z631 45)⟩,⟨(R u49 (R u1 Z1694 1) 49),Z5816,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u113 Z2556 113),(R (R Z7684 u64 64) u88 88),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3618⟩,⟨⟨Z933,(R Z5096 u78 78),Z933,Z933⟩,⟨Z1962,(R Z6476 u88 88),Z1962,Z1962⟩,Z2780,Z3862⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3980 u78 78),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u68 Z1018 68),(R Z5158 u78 78),(R u68 Z1018 68),(R u68 Z1018 68)⟩,⟨Z2017,(R Z6688 u64 64),Z2017,Z2017⟩,(R u120 Z2868 120)⟩,⟨⟨(R u65 Z239 65),Z4249,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R (R Z1224 u23 23) u56 56),Z5305,(R (R Z1224 u23 23) u56 56),(R (R Z1224 u23 23) u56 56)⟩,⟨(R u43 Z2247 43),(R (R Z7239 u30 30) u94 94),(R u43 Z2247 43),(R u43 Z2247 43)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨(R u65 Z440 65),Z4624,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u93 Z1505 93),Z5609,(R u93 Z1505 93),(R u93 Z1505 93)⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R Z7459 u30 30) u94 94),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3458⟩,⟨⟨Z751,Z4860,Z751,Z751⟩,⟨Z1782,(R (R Z6068 u30 30) u94 94),Z1782,Z1782⟩,⟨Z2628,(R (R Z7772 u30 30) u94 94),Z2628,Z2628⟩,Z3707⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z4044,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u93 Z1076 93),(R Z5182 u78 78),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z2056,Z6938,Z2056,Z2056⟩,(R u113 Z2934 113)⟩,⟨⟨Z286,Z4332,Z286,Z286⟩,⟨Z1322,Z5373,Z1322,Z1322⟩,⟨(R u45 Z2310 45),(R (R (R Z7337 u16 16) u88 88) u104 104),(R u45 Z2310 45),(R u45 Z2310 45)⟩,(R Z3208 u94 94)⟩,⟨⟨(R u76 Z501 76),Z4729,(R u76 Z501 76),(R u76 Z501 76)⟩,⟨(R u93 (R u87 Z1600 87) 93),Z5645,(R u93 (R u87 Z1600 87) 93),(R u93 (R u87 Z1600 87) 93)⟩,⟨(R u113 Z2509 113),(R (R Z7535 u30 30) u94 94),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3512⟩,⟨⟨(R u76 Z821 76),Z4897,(R u76 Z821 76),(R u76 Z821 76)⟩,⟨Z1840,(R (R (R Z6258 u16 16) u30 30) u94 94),Z1840,Z1840⟩,(R u49 Z2694 49),Z3762⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4160 u78 78),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1119 u30 30),Z5214,(R Z1119 u30 30),(R Z1119 u30 30)⟩,⟨Z2177,(R (R Z7002 u30 30) u94 94),Z2177,Z2177⟩,Z2990⟩,⟨⟨Z328,Z4461,Z328,Z328⟩,⟨(R Z1355 u94 94),Z5417,(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨(R u109 Z2327 109),(R (R (R Z7367 u16 16) u30 30) u94 94),(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3294⟩,⟨⟨(R u76 Z597 76),Z4768,(R u76 Z597 76),(R u76 Z597 76)⟩,⟨(R (R (R Z1651 u16 16) u30 30) u64 64),Z5772,(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z1651 u16 16) u30 30) u64 64)⟩,⟨(R u49 Z2527 49),(R (R Z7651 u64 64) u88 88),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3561⟩,⟨⟨Z908,(R Z5079 u78 78),Z908,Z908⟩,⟨(R u45 Z1905 45),(R Z6356 u88 88),(R u45 Z1905 45),(R u45 Z1905 45)⟩,(R u120 Z2763 120),Z3818⟩⟩,⟨⟨⟨(R u76 (R u68 Z184 68) 76),Z4213,(R u76 (R u68 Z184 68) 76),(R u76 (R u68 Z184 68) 76)⟩,⟨(R u87 Z1190 87),Z5275,(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨(R u107 Z2228 107),(R (R (R Z7059 u16 16) u30 30) u94 94),(R u107 Z2228 107),(R u107 Z2228 107)⟩,(R (R u60 (R Z3075 u59 59) 60) u64 64)⟩,⟨⟨Z357,Z4570,Z357,Z357⟩,⟨Z1413,Z5476,Z1413,Z1413⟩,⟨(R u109 Z2360 109),(R Z7426 u88 88),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3375⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4797,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1731,Z5830,Z1731,Z1731⟩,⟨(R u49 Z2576 49),(R (R Z7703 u30 30) u94 94),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3635⟩,⟨⟨(R u87 Z968 87),(R Z5117 u78 78),(R u87 Z968 87),(R u87 Z968 87)⟩,⟨Z1968,(R (R Z6536 u30 30) u94 94),Z1968,Z1968⟩,Z2804,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4000,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u68 Z1029 68),(R Z5164 u78 78),(R u68 Z1029 68),(R u68 Z1029 68)⟩,⟨Z2022,Z6899,Z2022,Z2022⟩,(R u120 (R Z2888 u88 88) 120)⟩,⟨⟨Z258,Z4274,Z258,Z258⟩,⟨(R u93 Z1287 93),Z5317,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u107 Z2270 107),(R (R (R Z7259 u30 30) u94 94) u104 104),(R u107 Z2270 107),(R u107 Z2270 107)⟩,(R (R Z3180 u30 30) u64 64)⟩,⟨⟨Z465,Z4644,Z465,Z465⟩,⟨(R u93 Z1510 93),Z5615,(R u93 Z1510 93),(R u93 Z1510 93)⟩,⟨(R Z2483 u104 104),Z7484,(R Z2483 u104 104),(R Z2483 u104 104)⟩,Z3464⟩,⟨⟨Z772,Z4866,Z772,Z772⟩,⟨(R u43 Z1793 43),Z6096,(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨(R u60 Z2648 60),(R (R (R Z7783 u30 30) u94 94) u104 104),(R u60 Z2648 60),(R u60 Z2648 60)⟩,Z3713⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4124 u78 78),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u87 Z1084 87),Z5193,(R u87 Z1084 87),(R u87 Z1084 87)⟩,⟨Z2064,(R (R Z6950 u30 30) u94 94),Z2064,Z2064⟩,(R u60 Z2947 60)⟩,⟨⟨(R Z295 u78 78),Z4350,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R Z1333 u30 30),Z5377,(R Z1333 u30 30),(R Z1333 u30 30)⟩,⟨(R u109 Z2314 109),(R Z7354 u16 16),(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R (R Z3232 u59 59) u64 64)⟩,⟨⟨(R u43 (R u27 Z528 27) 43),(R Z4751 u78 78),(R u43 (R u27 Z528 27) 43),(R u43 (R u27 Z528 27) 43)⟩,⟨(R u87 Z1607 87),Z5754,(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨(R u113 Z2513 113),Z7595,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3522⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5060 u78 78),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1861 u4 4),(R (R Z6292 u16 16) u64 64),(R Z1861 u4 4),(R Z1861 u4 4)⟩,(R u113 Z2714 113),Z3767⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4170 u78 78),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1131,Z5220,Z1131,Z1131⟩,⟨Z2201,(R (R Z7007 u30 30) u94 94),Z2201,Z2201⟩,(R Z2994 u124 124)⟩,⟨⟨Z333,Z4468,Z333,Z333⟩,⟨(R u27 Z1361 27),Z5438,(R u27 Z1361 27),(R u27 Z1361 27)⟩,⟨(R u45 Z2331 45),(R (R Z7386 u16 16) u104 104),(R u45 Z2331 45),(R u45 Z2331 45)⟩,(R u120 Z3304 120)⟩,⟨⟨(R u76 (R u68 Z605 68) 76),Z4776,(R u76 (R u68 Z605 68) 76),(R u76 (R u68 Z605 68) 76)⟩,⟨Z1670,Z5778,Z1670,Z1670⟩,⟨(R u49 Z2532 49),(R (R (R Z7655 u30 30) u88 88) u94 94),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3572⟩,⟨⟨Z923,(R Z5083 u78 78),Z923,Z923⟩,⟨(R u109 Z1930 109),Z6384,(R u109 Z1930 109),(R u109 Z1930 109)⟩,(R u120 Z2771 120),Z3833⟩⟩,⟨⟨⟨(R u68 Z190 68),Z4224,(R u68 Z190 68),(R u68 Z190 68)⟩,⟨(R u87 Z1194 87),Z5283,(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨(R u107 Z2233 107),(R (R Z7128 u30 30) u94 94),(R u107 Z2233 107),(R u107 Z2233 107)⟩,(R u45 Z3108 45)⟩,⟨⟨(R (R Z375 u4 4) u16 16),Z4582,(R (R Z375 u4 4) u16 16),(R (R Z375 u4 4) u16 16)⟩,⟨(R u27 Z1418 27),Z5483,(R u27 Z1418 27),(R u27 Z1418 27)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R (R Z7433 u64 64) u88 88),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3388⟩,⟨⟨(R Z693 u16 16),Z4804,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1754,Z5841,Z1754,Z1754⟩,⟨(R u49 Z2588 49),(R (R (R Z7735 u30 30) u94 94) u104 104),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3653⟩,⟨⟨Z989,(R Z5121 u78 78),Z989,Z989⟩,⟨Z1986,(R (R Z6574 u30 30) u94 94),Z1986,Z1986⟩,(R u120 Z2816 120),Z3876⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3881,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z996,(R Z5149 u78 78),Z996,Z996⟩,⟨(R Z1991 u104 104),(R (R Z6584 u30 30) u94 94),(R Z1991 u104 104),(R Z1991 u104 104)⟩,(R u120 Z2821 120)⟩,⟨⟨(R u65 Z225 65),Z4234,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R (R u87 Z1199 87) u88 88),Z5291,(R (R u87 Z1199 87) u88 88),(R (R u87 Z1199 87) u88 88)⟩,⟨(R u107 Z2239 107),(R (R Z7143 u30 30) u94 94),(R u107 Z2239 107),(R u107 Z2239 107)⟩,(R u109 Z3134 109)⟩,⟨⟨Z381,Z4588,Z381,Z381⟩,⟨(R u60 Z1431 60),Z5494,(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u109 (R u107 Z2419 107) 109),Z7448,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3417⟩,⟨⟨Z724,Z4829,Z724,Z724⟩,⟨Z1774,Z5856,Z1774,Z1774⟩,⟨(R u113 Z2605 113),(R Z7742 u104 104),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3675⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4020,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1042,(R Z5171 u78 78),Z1042,Z1042⟩,⟨(R Z2046 u104 104),(R (R Z6920 u16 16) u88 88),(R Z2046 u104 104),(R Z2046 u104 104)⟩,Z2893⟩,⟨⟨Z268,Z4296,Z268,Z268⟩,⟨Z1309,Z5325,Z1309,Z1309⟩,⟨(R u45 Z2299 45),(R (R Z7295 u16 16) u88 88),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3186⟩,⟨⟨(R Z480 u12 12),Z4672,(R Z480 u12 12),(R Z480 u12 12)⟩,⟨(R (R u93 Z1517 93) u94 94),Z5627,(R (R u93 Z1517 93) u94 94),(R (R u93 Z1517 93) u94 94)⟩,⟨(R u49 Z2492 49),(R Z7507 u88 88),(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3491⟩,⟨⟨(R u76 Z808 76),Z4878,(R u76 Z808 76),(R u76 Z808 76)⟩,⟨(R u107 Z1818 107),Z6178,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u120 Z2666 120),(R (R Z7791 u30 30) u94 94),(R u120 Z2666 120),(R u120 Z2666 120)⟩,Z3733⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4138 u78 78),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1101,Z5202,Z1101,Z1101⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R Z6976 u88 88) u104 104),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,(R u60 Z2960 60)⟩,⟨⟨Z300,Z4368,Z300,Z300⟩,⟨Z1342,Z5389,Z1342,Z1342⟩,⟨(R u109 Z2320 109),(R Z7359 u16 16),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3258⟩,⟨⟨(R u107 (R u76 Z547 76) 107),(R Z4759 u78 78),(R u107 (R u76 Z547 76) 107),(R u107 (R u76 Z547 76) 107)⟩,⟨(R u87 Z1618 87),Z5761,(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u113 Z2519 113),(R (R Z7603 u30 30) u94 94),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3546⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5067 u78 78),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u68 Z1879 68),(R (R Z6314 u30 30) u94 94),(R u68 Z1879 68),(R u68 Z1879 68)⟩,Z2731,Z3794⟩⟩,⟨⟨⟨(R u76 (R u68 Z176 68) 76),(R Z4188 u78 78),(R u76 (R u68 Z176 68) 76),(R u76 (R u68 Z176 68) 76)⟩,⟨(R (R Z1145 u88 88) u94 94),Z5245,(R (R Z1145 u88 88) u94 94),(R (R Z1145 u88 88) u94 94)⟩,⟨Z2206,(R Z7022 u104 104),Z2206,Z2206⟩,(R u107 Z3037 107)⟩,⟨⟨(R u87 Z342 87),Z4558,(R u87 Z342 87),(R u87 Z342 87)⟩,⟨(R u27 Z1371 27),Z5466,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R u45 Z2336 45),(R (R Z7402 u30 30) u94 94),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3321⟩,⟨⟨(R u76 Z614 76),Z4784,(R u76 Z614 76),(R u76 Z614 76)⟩,⟨(R (R Z1677 u88 88) u94 94),Z5805,(R (R Z1677 u88 88) u94 94),(R (R Z1677 u88 88) u94 94)⟩,⟨(R u113 Z2553 113),(R (R Z7667 u88 88) u104 104),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3615⟩,⟨⟨Z930,(R Z5093 u78 78),Z930,Z930⟩,⟨Z1955,(R (R (R Z6457 u30 30) u88 88) u94 94),Z1955,Z1955⟩,(R u120 Z2776 120),Z3859⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3885,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1004,(R Z5155 u78 78),Z1004,Z1004⟩,⟨(R Z1995 u104 104),(R (R Z6594 u30 30) u94 94),(R Z1995 u104 104),(R Z1995 u104 104)⟩,(R u87 Z2831 87)⟩,⟨⟨(R u65 Z232 65),Z4246,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1218,Z5298,Z1218,Z1218⟩,⟨(R u43 Z2243 43),(R Z7196 u104 104),(R u43 Z2243 43),(R u43 Z2243 43)⟩,(R u109 Z3143 109)⟩,⟨⟨(R u1 Z414 1),Z4604,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u76 Z1456 76),Z5502,(R u76 Z1456 76),(R u76 Z1456 76)⟩,⟨(R Z2457 u16 16),(R (R (R Z7455 u30 30) u94 94) u104 104),(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3454⟩,⟨⟨(R Z748 u16 16),Z4836,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1779,(R Z6038 u16 16),Z1779,Z1779⟩,⟨(R u113 Z2616 113),(R Z7757 u104 104),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3682⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4027,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u93 (R u87 Z1070 87) 93),(R Z5177 u78 78),(R u93 (R u87 Z1070 87) 93),(R u93 (R u87 Z1070 87) 93)⟩,⟨Z2051,(R Z6930 u16 16),Z2051,Z2051⟩,(R u113 Z2921 113)⟩,⟨⟨Z277,Z4329,Z277,Z277⟩,⟨Z1316,Z5347,Z1316,Z1316⟩,⟨(R u45 Z2307 45),(R (R (R Z7323 u16 16) u30 30) u94 94),(R u45 Z2307 45),(R u45 Z2307 45)⟩,Z3205⟩,⟨⟨Z495,Z4704,Z495,Z495⟩,⟨(R u27 Z1579 27),Z5637,(R u27 Z1579 27),(R u27 Z1579 27)⟩,⟨(R u113 Z2506 113),Z7526,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3501⟩,⟨⟨Z812,Z4892,Z812,Z812⟩,⟨Z1833,(R Z6240 u16 16),Z1833,Z1833⟩,⟨(R u49 Z2682 49),(R (R Z7822 u64 64) u104 104),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3759⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z4154 u78 78),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1108,Z5209,Z1108,Z1108⟩,⟨Z2173,(R Z6995 u104 104),Z2173,Z2173⟩,Z2979⟩,⟨⟨Z309,Z4444,Z309,Z309⟩,⟨Z1349,Z5406,Z1349,Z1349⟩,⟨(R u109 Z2324 109),(R (R (R (R Z7364 u16 16) u30 30) u94 94) u104 104),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3263⟩,⟨⟨(R u76 (R u68 Z593 68) 76),(R Z4763 u78 78),(R u76 (R u68 Z593 68) 76),(R u76 (R u68 Z593 68) 76)⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),Z5767,(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,⟨(R u49 Z2524 49),(R Z7644 u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3555⟩,⟨⟨Z904,(R Z5073 u78 78),Z904,Z904⟩,⟨(R u45 Z1898 45),Z6332,(R u45 Z1898 45),(R u45 Z1898 45)⟩,(R Z2757 u56 56),Z3811⟩⟩,⟨⟨⟨(R u76 (R u68 Z181 68) 76),Z4195,(R u76 (R u68 Z181 68) 76),(R u76 (R u68 Z181 68) 76)⟩,⟨(R u87 Z1187 87),Z5270,(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨(R (R u43 Z2225 43) u59 59),(R Z7033 u64 64),(R (R u43 Z2225 43) u59 59),(R (R u43 Z2225 43) u59 59)⟩,(R u60 Z3072 60)⟩,⟨⟨Z348,Z4566,Z348,Z348⟩,⟨(R (R u27 Z1384 27) u59 59),Z5472,(R (R u27 Z1384 27) u59 59),(R (R u27 Z1384 27) u59 59)⟩,⟨(R u109 Z2356 109),(R (R Z7414 u30 30) u94 94),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3325⟩,⟨⟨(R u45 Z633 45),Z4792,(R u45 Z633 45),(R u45 Z633 45)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5823,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2557 113),(R (R Z7688 u30 30) u94 94),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3619⟩,⟨⟨Z934,(R Z5097 u78 78),Z934,Z934⟩,⟨Z1964,(R (R Z6492 u64 64) u88 88),Z1964,Z1964⟩,Z2785,Z3863⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3984,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1019,(R Z5159 u78 78),Z1019,Z1019⟩,⟨Z2018,(R Z6885 u16 16),Z2018,Z2018⟩,(R u120 Z2871 120)⟩,⟨⟨Z244,Z4250,Z244,Z244⟩,⟨Z1254,Z5306,Z1254,Z1254⟩,⟨(R u60 (R u43 Z2248 43) 60),(R Z7242 u104 104),(R u60 (R u43 Z2248 43) 60),(R u60 (R u43 Z2248 43) 60)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨(R u65 Z449 65),Z4626,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u93 Z1506 93),Z5610,(R u93 Z1506 93),(R u93 Z1506 93)⟩,⟨Z2477,(R (R (R Z7460 u30 30) u64 64) u94 94),Z2477,Z2477⟩,Z3460⟩,⟨⟨Z752,Z4861,Z752,Z752⟩,⟨Z1784,Z6073,Z1784,Z1784⟩,⟨(R u60 Z2636 60),(R (R (R Z7775 u30 30) u64 64) u94 94),(R u60 Z2636 60),(R u60 Z2636 60)⟩,Z3708⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z4046,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u93 Z1077 93),(R Z5185 u78 78),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z2058,(R Z6940 u104 104),Z2058,Z2058⟩,(R u113 Z2937 113)⟩,⟨⟨Z289,Z4340,Z289,Z289⟩,⟨Z1323,Z5374,Z1323,Z1323⟩,⟨(R u45 Z2311 45),(R (R Z7341 u16 16) u88 88),(R u45 Z2311 45),(R u45 Z2311 45)⟩,(R Z3209 u94 94)⟩,⟨⟨Z505,Z4730,Z505,Z505⟩,⟨(R u93 Z1601 93),Z5646,(R u93 Z1601 93),(R u93 Z1601 93)⟩,⟨(R u113 Z2510 113),(R Z7552 u104 104),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3517⟩,⟨⟨(R u76 Z822 76),Z4903,(R u76 Z822 76),(R u76 Z822 76)⟩,⟨Z1849,(R (R (R Z6260 u16 16) u30 30) u94 94),Z1849,Z1849⟩,(R u113 Z2708 113),Z3763⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4164 u78 78),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1121 u30 30),Z5215,(R Z1121 u30 30),(R Z1121 u30 30)⟩,⟨Z2178,(R (R (R Z7003 u30 30) u94 94) u104 104),Z2178,Z2178⟩,Z2991⟩,⟨⟨(R u87 Z329 87),Z4463,(R u87 Z329 87),(R u87 Z329 87)⟩,⟨(R Z1356 u94 94),Z5433,(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨(R u109 Z2328 109),(R (R (R Z7368 u16 16) u30 30) u94 94),(R u109 Z2328 109),(R u109 Z2328 109)⟩,(R u120 Z3298 120)⟩,⟨⟨(R u76 (R u68 Z599 68) 76),Z4769,(R u76 (R u68 Z599 68) 76),(R u76 (R u68 Z599 68) 76)⟩,⟨Z1657,Z5773,Z1657,Z1657⟩,⟨(R u49 Z2528 49),(R (R (R Z7652 u30 30) u88 88) u94 94),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3566⟩,⟨⟨Z920,(R Z5080 u78 78),Z920,Z920⟩,⟨(R u109 Z1918 109),Z6364,(R u109 Z1918 109),(R u109 Z1918 109)⟩,(R u120 Z2764 120),Z3821⟩⟩,⟨⟨⟨(R u76 (R u68 Z185 68) 76),Z4214,(R u76 (R u68 Z185 68) 76),(R u76 (R u68 Z185 68) 76)⟩,⟨(R u87 Z1191 87),Z5276,(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨(R u107 Z2229 107),(R (R Z7062 u16 16) u104 104),(R u107 Z2229 107),(R u107 Z2229 107)⟩,(R (R u60 (R Z3077 u59 59) 60) u64 64)⟩,⟨⟨Z363,Z4571,Z363,Z363⟩,⟨(R u27 Z1414 27),Z5479,(R u27 Z1414 27),(R u27 Z1414 27)⟩,⟨(R u109 Z2361 109),(R (R Z7428 u88 88) u104 104),(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3378⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4798,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1742,Z5831,Z1742,Z1742⟩,⟨(R u49 Z2578 49),(R (R (R Z7704 u30 30) u64 64) u94 94),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3639⟩,⟨⟨(R u87 Z969 87),(R Z5118 u78 78),(R u87 Z969 87),(R u87 Z969 87)⟩,⟨Z1975,Z6552,Z1975,Z1975⟩,(R (R Z2809 u23 23) u56 56),Z3873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4009,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1030,(R Z5165 u78 78),Z1030,Z1030⟩,⟨Z2038,(R Z6900 u64 64),Z2038,Z2038⟩,(R u120 (R (R Z2889 u88 88) u104 104) 120)⟩,⟨⟨Z261,Z4280,Z261,Z261⟩,⟨Z1290,Z5319,Z1290,Z1290⟩,⟨(R u107 (R u76 Z2272 76) 107),(R (R Z7261 u30 30) u94 94),(R u107 (R u76 Z2272 76) 107),(R u107 (R u76 Z2272 76) 107)⟩,(R (R Z3181 u30 30) u64 64)⟩,⟨⟨Z466,Z4648,Z466,Z466⟩,⟨(R (R u93 Z1513 93) u94 94),Z5616,(R (R u93 Z1513 93) u94 94),(R (R u93 Z1513 93) u94 94)⟩,⟨Z2484,(R Z7485 u64 64),Z2484,Z2484⟩,Z3465⟩,⟨⟨Z773,Z4867,Z773,Z773⟩,⟨(R u43 Z1801 43),Z6110,(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R Z2651 u56 56),(R (R (R Z7785 u30 30) u94 94) u104 104),(R Z2651 u56 56),(R Z2651 u56 56)⟩,Z3715⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4126 u78 78),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1095,Z5195,Z1095,Z1095⟩,⟨Z2067,(R (R Z6962 u30 30) u94 94),Z2067,Z2067⟩,(R u60 Z2949 60)⟩,⟨⟨Z296,Z4352,Z296,Z296⟩,⟨Z1335,Z5380,Z1335,Z1335⟩,⟨(R u109 Z2315 109),(R Z7355 u16 16),(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R (R Z3234 u59 59) u64 64)⟩,⟨⟨(R u43 (R u27 Z531 27) 43),(R Z4752 u78 78),(R u43 (R u27 Z531 27) 43),(R u43 (R u27 Z531 27) 43)⟩,⟨Z1608,Z5755,Z1608,Z1608⟩,⟨(R u113 Z2514 113),(R (R Z7598 u30 30) u94 94),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3525⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5063 u78 78),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1862 u4 4),Z6294,(R Z1862 u4 4),(R Z1862 u4 4)⟩,(R u113 Z2718 113),Z3769⟩⟩,⟨⟨⟨(R u76 (R u68 Z172 68) 76),(R Z4172 u78 78),(R u76 (R u68 Z172 68) 76),(R u76 (R u68 Z172 68) 76)⟩,⟨Z1140,Z5221,Z1140,Z1140⟩,⟨Z2202,(R (R (R Z7008 u30 30) u64 64) u94 94),Z2202,Z2202⟩,(R Z2995 u124 124)⟩,⟨⟨(R u87 Z334 87),Z4553,(R u87 Z334 87),(R u87 Z334 87)⟩,⟨(R u27 Z1362 27),Z5441,(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨(R u45 Z2332 45),(R (R Z7391 u16 16) u64 64),(R u45 Z2332 45),(R u45 Z2332 45)⟩,(R u120 Z3305 120)⟩,⟨⟨(R u76 (R u68 Z608 68) 76),Z4778,(R u76 (R u68 Z608 68) 76),(R u76 (R u68 Z608 68) 76)⟩,⟨(R (R Z1672 u88 88) u94 94),Z5781,(R (R Z1672 u88 88) u94 94),(R (R Z1672 u88 88) u94 94)⟩,⟨(R u113 Z2549 113),(R (R (R Z7656 u30 30) u88 88) u94 94),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3575⟩,⟨⟨Z924,(R Z5086 u78 78),Z924,Z924⟩,⟨(R u109 Z1931 109),(R Z6400 u64 64),(R u109 Z1931 109),(R u109 Z1931 109)⟩,(R u120 Z2772 120),Z3835⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4228,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R (R u87 Z1195 87) u88 88),Z5284,(R (R u87 Z1195 87) u88 88),(R (R u87 Z1195 87) u88 88)⟩,⟨(R u107 Z2234 107),(R Z7131 u104 104),(R u107 Z2234 107),(R u107 Z2234 107)⟩,(R u45 Z3111 45)⟩,⟨⟨(R Z377 u16 16),Z4584,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R u60 (R u27 Z1420 27) 60),Z5486,(R u60 (R u27 Z1420 27) 60),(R u60 (R u27 Z1420 27) 60)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R (R Z7435 u30 30) u94 94),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3392⟩,⟨⟨(R (R Z694 u16 16) u30 30),Z4808,(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨Z1756,Z5842,Z1756,Z1756⟩,⟨(R u49 Z2591 49),(R (R Z7736 u30 30) u94 94),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3654⟩,⟨⟨Z990,(R Z5122 u78 78),Z990,Z990⟩,⟨Z1987,(R (R Z6576 u30 30) u94 94),Z1987,Z1987⟩,(R u120 (R u87 Z2817 87) 120),Z3877⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3882,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z998,(R Z5150 u78 78),Z998,Z998⟩,⟨(R Z1992 u104 104),(R (R Z6586 u30 30) u94 94),(R Z1992 u104 104),(R Z1992 u104 104)⟩,(R u120 (R u87 Z2822 87) 120)⟩,⟨⟨(R u65 Z226 65),Z4235,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1212,Z5292,Z1212,Z1212⟩,⟨(R u107 Z2240 107),(R Z7161 u104 104),(R u107 Z2240 107),(R u107 Z2240 107)⟩,(R u109 Z3137 109)⟩,⟨⟨(R u68 Z384 68),Z4592,(R u68 Z384 68),(R u68 Z384 68)⟩,⟨Z1450,Z5497,Z1450,Z1450⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z7452 u64 64),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3420⟩,⟨⟨Z736,Z4830,Z736,Z736⟩,⟨Z1775,Z5862,Z1775,Z1775⟩,⟨(R u113 Z2612 113),(R Z7747 u64 64),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3677⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4024,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z1063 u23 23) u29 29),(R Z5172 u78 78),(R (R Z1063 u23 23) u29 29),(R (R Z1063 u23 23) u29 29)⟩,⟨(R Z2047 u104 104),(R (R (R Z6923 u16 16) u30 30) u94 94),(R Z2047 u104 104),(R Z2047 u104 104)⟩,(R u49 Z2902 49)⟩,⟨⟨Z270,Z4307,Z270,Z270⟩,⟨Z1310,Z5326,Z1310,Z1310⟩,⟨(R u45 Z2300 45),(R (R (R Z7298 u16 16) u30 30) u94 94),(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3195⟩,⟨⟨(R Z483 u12 12),Z4676,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u93 Z1518 93),Z5630,(R u93 Z1518 93),(R u93 Z1518 93)⟩,⟨(R u49 Z2499 49),(R (R Z7511 u64 64) u88 88),(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3495⟩,⟨⟨(R u76 Z809 76),Z4882,(R u76 Z809 76),(R u76 Z809 76)⟩,⟨(R u107 Z1819 107),(R (R Z6198 u30 30) u94 94),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u120 Z2667 120),(R (R Z7792 u30 30) u94 94),(R u120 Z2667 120),(R u120 Z2667 120)⟩,Z3735⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4140 u78 78),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1102,Z5203,Z1102,Z1102⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R Z6981 u64 64) u88 88),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,(R u60 Z2962 60)⟩,⟨⟨Z304,Z4430,Z304,Z304⟩,⟨Z1343,Z5391,Z1343,Z1343⟩,⟨(R u109 Z2321 109),(R (R Z7361 u16 16) u64 64),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3260⟩,⟨⟨(R u107 Z551 107),(R Z4760 u78 78),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1625,Z5762,Z1625,Z1625⟩,⟨(R u113 Z2520 113),(R (R (R Z7604 u30 30) u64 64) u94 94),(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3547⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5068 u78 78),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1884 u104 104),(R (R Z6316 u30 30) u94 94),(R Z1884 u104 104),(R Z1884 u104 104)⟩,Z2734,Z3799⟩⟩,⟨⟨⟨(R u68 Z177 68),Z4192,(R u68 Z177 68),(R u68 Z177 68)⟩,⟨(R (R Z1147 u88 88) u94 94),Z5246,(R (R Z1147 u88 88) u94 94),(R (R Z1147 u88 88) u94 94)⟩,⟨(R u43 Z2212 43),(R Z7023 u104 104),(R u43 Z2212 43),(R u43 Z2212 43)⟩,(R u107 Z3042 107)⟩,⟨⟨(R u87 Z343 87),Z4560,(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R u27 Z1377 27),Z5467,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u45 Z2337 45),(R Z7405 u104 104),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3322⟩,⟨⟨Z618,Z4786,Z618,Z618⟩,⟨Z1678,Z5806,Z1678,Z1678⟩,⟨(R u113 Z2554 113),(R (R Z7673 u88 88) u104 104),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3616⟩,⟨⟨Z931,(R Z5094 u78 78),Z931,Z931⟩,⟨Z1956,(R (R (R Z6458 u30 30) u88 88) u94 94),Z1956,Z1956⟩,Z2778,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3886,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1007,(R Z5156 u78 78),Z1007,Z1007⟩,⟨Z1996,(R (R (R Z6598 u30 30) u64 64) u94 94),Z1996,Z1996⟩,(R u87 Z2833 87)⟩,⟨⟨(R u65 Z233 65),Z4247,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1222 u23 23),Z5301,(R Z1222 u23 23),(R Z1222 u23 23)⟩,⟨(R u43 Z2244 43),(R (R Z7218 u30 30) u94 94),(R u43 Z2244 43),(R u43 Z2244 43)⟩,(R u109 Z3145 109)⟩,⟨⟨(R u1 Z420 1),Z4616,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R (R Z1461 u91 91) u124 124),Z5508,(R (R Z1461 u91 91) u124 124),(R (R Z1461 u91 91) u124 124)⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z7456 u30 30) u94 94),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3455⟩,⟨⟨(R Z749 u16 16),Z4837,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1780,(R (R Z6065 u30 30) u94 94),Z1780,Z1780⟩,⟨(R u113 Z2617 113),(R (R Z7758 u64 64) u104 104),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3683⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z4028,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u87 Z1071 87),(R Z5178 u78 78),(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z2053,(R (R Z6931 u16 16) u64 64),Z2053,Z2053⟩,(R u113 Z2924 113)⟩,⟨⟨Z283,Z4330,Z283,Z283⟩,⟨Z1317,Z5350,Z1317,Z1317⟩,⟨(R u45 Z2308 45),(R (R Z7333 u16 16) u88 88),(R u45 Z2308 45),(R u45 Z2308 45)⟩,(R Z3206 u94 94)⟩,⟨⟨(R u76 Z499 76),Z4706,(R u76 Z499 76),(R u76 Z499 76)⟩,⟨Z1582,Z5641,Z1582,Z1582⟩,⟨(R u113 Z2507 113),(R Z7530 u64 64),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3505⟩,⟨⟨Z813,Z4893,Z813,Z813⟩,⟨Z1837,(R (R Z6246 u16 16) u88 88),Z1837,Z1837⟩,(R u49 Z2688 49),Z3760⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z4156 u78 78),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1111,Z5212,Z1111,Z1111⟩,⟨Z2175,(R Z7000 u64 64),Z2175,Z2175⟩,Z2982⟩,⟨⟨(R Z321 u23 23),Z4448,(R Z321 u23 23),(R Z321 u23 23)⟩,⟨Z1353,Z5410,Z1353,Z1353⟩,⟨(R u109 Z2325 109),(R (R (R Z7365 u16 16) u30 30) u94 94),(R u109 Z2325 109),(R u109 Z2325 109)⟩,(R u120 Z3292 120)⟩,⟨⟨(R u76 Z594 76),(R Z4766 u78 78),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),Z5768,(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨(R u49 Z2525 49),(R (R Z7646 u88 88) u104 104),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3557⟩,⟨⟨Z905,(R Z5075 u78 78),Z905,Z905⟩,⟨(R u45 Z1899 45),(R Z6346 u64 64),(R u45 Z1899 45),(R u45 Z1899 45)⟩,(R Z2758 u56 56),Z3813⟩⟩,⟨⟨⟨(R u76 (R u68 Z182 68) 76),Z4196,(R u76 (R u68 Z182 68) 76),(R u76 (R u68 Z182 68) 76)⟩,⟨(R u87 Z1188 87),Z5271,(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨(R u107 Z2226 107),(R Z7036 u64 64),(R u107 Z2226 107),(R u107 Z2226 107)⟩,(R (R u60 (R Z3073 u59 59) 60) u64 64)⟩,⟨⟨Z353,Z4568,Z353,Z353⟩,⟨(R (R u27 Z1385 27) u59 59),Z5473,(R (R u27 Z1385 27) u59 59),(R (R u27 Z1385 27) u59 59)⟩,⟨(R u109 Z2357 109),(R Z7424 u88 88),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3328⟩,⟨⟨(R u109 Z657 109),Z4793,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5826,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2558 113),(R Z7691 u104 104),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3620⟩,⟨⟨Z936,(R Z5100 u78 78),Z936,Z936⟩,⟨Z1965,(R (R Z6498 u30 30) u94 94),Z1965,Z1965⟩,Z2787,Z3864⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3986,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u68 Z1023 68),(R Z5160 u78 78),(R u68 Z1023 68),(R u68 Z1023 68)⟩,⟨Z2020,Z6891,Z2020,Z2020⟩,(R u120 Z2877 120)⟩,⟨⟨Z247,Z4251,Z247,Z247⟩,⟨(R Z1279 u29 29),Z5312,(R Z1279 u29 29),(R Z1279 u29 29)⟩,⟨(R u60 (R u43 Z2250 43) 60),(R (R Z7248 u30 30) u94 94),(R u60 (R u43 Z2250 43) 60),(R u60 (R u43 Z2250 43) 60)⟩,Z3158⟩,⟨⟨Z455,Z4628,Z455,Z455⟩,⟨(R u93 Z1507 93),Z5611,(R u93 Z1507 93),(R u93 Z1507 93)⟩,⟨Z2480,Z7464,Z2480,Z2480⟩,Z3462⟩,⟨⟨Z753,Z4862,Z753,Z753⟩,⟨(R u43 Z1789 43),Z6076,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u60 Z2637 60),(R (R (R Z7776 u30 30) u94 94) u104 104),(R u60 Z2637 60),(R u60 Z2637 60)⟩,Z3710⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4048,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u93 (R u87 Z1082 87) 93),(R Z5186 u78 78),(R u93 (R u87 Z1082 87) 93),(R u93 (R u87 Z1082 87) 93)⟩,⟨Z2060,Z6944,Z2060,Z2060⟩,Z2942⟩,⟨⟨Z292,Z4344,Z292,Z292⟩,⟨Z1327,Z5375,Z1327,Z1327⟩,⟨(R u45 Z2312 45),(R (R (R Z7344 u16 16) u30 30) u94 94),(R u45 Z2312 45),(R u45 Z2312 45)⟩,(R Z3210 u94 94)⟩,⟨⟨(R Z510 u78 78),Z4731,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u93 Z1602 93),Z5652,(R u93 Z1602 93),(R u93 Z1602 93)⟩,⟨(R u113 Z2511 113),(R (R (R Z7569 u30 30) u88 88) u94 94),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3519⟩,⟨⟨Z823,(R Z5057 u78 78),Z823,Z823⟩,⟨Z1858,(R Z6276 u16 16),Z1858,Z1858⟩,(R u113 Z2712 113),Z3764⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4166 u78 78),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1127,Z5216,Z1127,Z1127⟩,⟨Z2197,(R (R Z7004 u30 30) u94 94),Z2197,Z2197⟩,Z2992⟩,⟨⟨Z331,Z4464,Z331,Z331⟩,⟨(R Z1358 u94 94),Z5434,(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨Z2329,(R (R (R (R Z7369 u16 16) u30 30) u64 64) u94 94),Z2329,Z2329⟩,(R u120 Z3299 120)⟩,⟨⟨(R u76 (R u68 Z602 68) 76),Z4771,(R u76 (R u68 Z602 68) 76),(R u76 (R u68 Z602 68) 76)⟩,⟨Z1658,Z5774,Z1658,Z1658⟩,⟨(R u49 Z2530 49),(R (R (R Z7653 u30 30) u88 88) u94 94),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3569⟩,⟨⟨Z921,(R Z5081 u78 78),Z921,Z921⟩,⟨(R u109 Z1924 109),(R (R Z6366 u30 30) u94 94),(R u109 Z1924 109),(R u109 Z1924 109)⟩,Z2769,Z3823⟩⟩,⟨⟨⟨(R u68 Z186 68),Z4216,(R u68 Z186 68),(R u68 Z186 68)⟩,⟨(R u87 Z1192 87),Z5279,(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨(R u107 Z2230 107),(R Z7108 u88 88),(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R (R u60 Z3078 60) u64 64)⟩,⟨⟨Z369,Z4572,Z369,Z369⟩,⟨(R u27 Z1415 27),Z5480,(R u27 Z1415 27),(R u27 Z1415 27)⟩,⟨(R u109 Z2363 109),(R Z7429 u88 88),(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3380⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4800,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1745,Z5837,Z1745,Z1745⟩,⟨(R u49 Z2579 49),(R (R Z7733 u30 30) u94 94),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3649⟩,⟨⟨(R u87 Z981 87),(R Z5119 u78 78),(R u87 Z981 87),(R u87 Z981 87)⟩,⟨Z1976,(R (R Z6570 u30 30) u94 94),Z1976,Z1976⟩,(R (R Z2811 u23 23) u56 56),Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4010,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u68 Z1031 68),(R Z5166 u78 78),(R u68 Z1031 68),(R u68 Z1031 68)⟩,⟨Z2041,(R (R Z6908 u30 30) u94 94),Z2041,Z2041⟩,(R u120 (R (R Z2890 u88 88) u104 104) 120)⟩,⟨⟨Z262,Z4288,Z262,Z262⟩,⟨(R u93 Z1299 93),Z5320,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u107 Z2273 107),(R (R Z7263 u30 30) u94 94),(R u107 Z2273 107),(R u107 Z2273 107)⟩,(R (R Z3182 u30 30) u64 64)⟩,⟨⟨Z476,Z4652,Z476,Z476⟩,⟨(R (R u93 Z1514 93) u94 94),Z5623,(R (R u93 Z1514 93) u94 94),(R (R u93 Z1514 93) u94 94)⟩,⟨(R Z2485 u104 104),(R Z7502 u88 88),(R Z2485 u104 104),(R Z2485 u104 104)⟩,Z3467⟩,⟨⟨Z774,Z4870,Z774,Z774⟩,⟨(R u43 Z1802 43),(R (R Z6134 u30 30) u94 94),(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u120 Z2660 120),(R (R (R (R Z7786 u30 30) u64 64) u94 94) u104 104),(R u120 Z2660 120),(R u120 Z2660 120)⟩,Z3716⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4128 u78 78),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1096,Z5198,Z1096,Z1096⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z6972 u88 88),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,(R u60 Z2957 60)⟩,⟨⟨(R Z297 u78 78),Z4362,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1336,Z5381,Z1336,Z1336⟩,⟨(R u109 Z2316 109),(R (R Z7356 u16 16) u104 104),(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R u43 (R u27 Z532 27) 43),(R Z4753 u78 78),(R u43 (R u27 Z532 27) 43),(R u43 (R u27 Z532 27) 43)⟩,⟨(R u93 (R u87 Z1612 87) 93),Z5756,(R u93 (R u87 Z1612 87) 93),(R u93 (R u87 Z1612 87) 93)⟩,⟨(R u113 Z2515 113),(R (R (R Z7599 u30 30) u94 94) u104 104),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3528⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z5064 u78 78),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R Z1863 u4 4),Z6296,(R Z1863 u4 4),(R Z1863 u4 4)⟩,(R u113 Z2719 113),Z3771⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z4182 u78 78),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R (R Z1142 u88 88) u94 94),Z5237,(R (R Z1142 u88 88) u94 94),(R (R Z1142 u88 88) u94 94)⟩,⟨Z2203,Z7012,Z2203,Z2203⟩,(R Z2996 u124 124)⟩,⟨⟨Z335,Z4554,Z335,Z335⟩,⟨(R u27 Z1363 27),Z5442,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u45 Z2333 45),(R (R Z7397 u16 16) u64 64),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3306⟩,⟨⟨(R u76 (R u68 Z609 68) 76),Z4779,(R u76 (R u68 Z609 68) 76),(R u76 (R u68 Z609 68) 76)⟩,⟨(R (R Z1673 u88 88) u94 94),Z5782,(R (R Z1673 u88 88) u94 94),(R (R Z1673 u88 88) u94 94)⟩,⟨(R u113 Z2550 113),(R (R (R Z7658 u30 30) u88 88) u94 94),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3578⟩,⟨⟨Z926,(R Z5087 u78 78),Z926,Z926⟩,⟨Z1939,(R (R Z6414 u30 30) u94 94),Z1939,Z1939⟩,(R u120 Z2773 120),Z3837⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4230,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R (R u87 Z1196 87) u88 88),Z5286,(R (R u87 Z1196 87) u88 88),(R (R u87 Z1196 87) u88 88)⟩,⟨(R u107 Z2235 107),(R Z7136 u64 64),(R u107 Z2235 107),(R u107 Z2235 107)⟩,(R u45 Z3113 45)⟩,⟨⟨(R (R Z378 u4 4) u16 16),Z4585,(R (R Z378 u4 4) u16 16),(R (R Z378 u4 4) u16 16)⟩,⟨(R u60 (R u27 Z1422 27) 60),Z5487,(R u60 (R u27 Z1422 27) 60),(R u60 (R u27 Z1422 27) 60)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z7438 u104 104),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3394⟩,⟨⟨(R (R Z695 u16 16) u30 30),Z4811,(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨Z1768,Z5846,Z1768,Z1768⟩,⟨(R u113 Z2602 113),(R (R Z7737 u30 30) u94 94),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3656⟩,⟨⟨Z991,(R Z5125 u78 78),Z991,Z991⟩,⟨Z1988,(R (R (R Z6578 u30 30) u94 94) u104 104),Z1988,Z1988⟩,(R u120 Z2818 120),Z3878⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32034 ok32034)
