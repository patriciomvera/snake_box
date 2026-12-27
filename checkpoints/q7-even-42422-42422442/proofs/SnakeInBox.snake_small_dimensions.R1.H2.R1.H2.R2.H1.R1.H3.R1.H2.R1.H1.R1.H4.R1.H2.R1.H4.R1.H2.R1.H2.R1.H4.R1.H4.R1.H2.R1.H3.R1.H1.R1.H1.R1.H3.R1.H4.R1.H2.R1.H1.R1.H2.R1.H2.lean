import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H2_R1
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
private def s35051 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 3342697) (lf 90119) (lf 90119)) (node (lf 101716168335497) (lf 139651399532616) (lf 101716168335497) (lf 101716168335497)) (node (lf 5436383245) (lf 130856044986478) (lf 5436383245) (lf 5436383245)) (node (lf 1925227) (lf 747687708834709540) (lf 1925227) (lf 1925227))) (node (node (lf 900799099506311300) (lf 16644595832) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 7583834157) (lf 954876376337989660) (lf 7583834157) (lf 7583834157)) (node (lf 64327135043605) (lf 5239505895649074839560) (lf 64327135043605) (lf 64327135043605)) (node (lf 68727329169461) (lf 801730897652367396) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 114908697059465) (lf 1144046259834699888) (lf 114908697059465) (lf 114908697059465)) (node (lf 8120639541) (lf 8265042159511796252716) (lf 8120639541) (lf 8120639541)) (node (lf 1810587) (lf 738678309214519308) (lf 1810587) (lf 1810587)) (node (lf 2089211) (lf 1098979471933276216) (lf 2089211) (lf 2089211))) (node (node (lf 8191075032088930599054) (lf 13422362652) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 106115624272032) (lf 1004392885984198664) (lf 106115624272032) (lf 106115624272032)) (node (lf 1597603) (lf 738668408241160206) (lf 1597603) (lf 1597603)) (lf 3309875))) (node (node (node (lf 1597587) (lf 3219847) (lf 1597587) (lf 1597587)) (node (lf 1053936882281627786) (lf 136355548954736) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 131405532717199) (lf 1071979317867429924) (lf 131405532717199) (lf 131405532717199)) (node (lf 16980418733) (lf 1071947981517602854) (lf 16980418733) (lf 16980418733))) (node (node (lf 24740957921293) (lf 136352529055772) (lf 24740957921293) (lf 24740957921293)) (node (lf 31339638579221) (lf 7600815249972386922526) (lf 31339638579221) (lf 31339638579221)) (node (lf 974931) (lf 828750301493657608) (lf 974931) (lf 974931)) (node (lf 139104664330421) (lf 127554355527716) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 12013723795) (lf 711647907975233552) (lf 12013723795) (lf 12013723795)) (node (lf 12819259547) (lf 9371846808334429126708) (lf 12819259547) (lf 12819259547)) (node (lf 761941) (lf 9002749775282748817420) (lf 761941) (lf 761941)) (node (lf 14093884496544365527102) (lf 15570108476) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 352291) (lf 131951999451166) (lf 352291) (lf 352291)) (node (lf 125908377182341) (lf 950350790235832332) (lf 125908377182341) (lf 125908377182341)) (node (lf 16443547813) (lf 104463134605326) (lf 16443547813) (lf 16443547813)) (lf 3440961))) (node (node (node (lf 10000375941) (lf 89619861569552) (lf 10000375941) (lf 10000375941)) (node (lf 352295) (lf 810740295393411100) (lf 352295) (lf 352295)) (node (lf 53331750412305) (lf 116010422599730) (lf 53331750412305) (lf 53331750412305)) (node (lf 140203907735783) (lf 107762877497404) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 43432789811215) (lf 1080971124227833896) (lf 43432789811215) (lf 43432789811215)) (node (lf 64325524299797) (lf 8855301933377975222302) (lf 64325524299797) (lf 64325524299797)) (node (lf 2023623) (lf 765686707470549000) (lf 2023623) (lf 2023623)) (node (lf 17114783975) (lf 104464745218086) (lf 17114783975) (lf 17114783975))) (node (node (lf 1237015) (lf 9371657637358869921808) (lf 1237015) (lf 1237015)) (node (lf 68723839311901) (lf 8855365002464456196160) (lf 68723839311901) (lf 68723839311901)) (node (lf 2089183) (lf 7674674273965792755724) (lf 2089183) (lf 2089183)) (node (lf 3326217) (lf 127557308317776) (lf 3326217) (lf 3326217))) (node (node (lf 125906229469349) (lf 105564659515436) (lf 125906229469349) (lf 125906229469349)) (node (lf 57729259987013) (lf 950350790370050062) (lf 57729259987013) (lf 57729259987013)) (node (lf 9076870068535266164902) (lf 6789140490831622602772) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3359055))) (node (node (node (lf 11208351879) (lf 11543273516) (lf 11208351879) (lf 11208351879)) (node (lf 7449600039) (lf 900818886352863260) (lf 7449600039) (lf 7449600039)) (node (lf 132506252353737) (lf 1826876) (lf 132506252353737) (lf 132506252353737)) (node (lf 16175194345) (lf 1099009161700474990) (lf 16175194345) (lf 16175194345))) (node (node (lf 927828394321764486) (lf 1116999922857476160) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 1098977826827436180) (lf 8265006128515753967656) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 16711885001) (lf 107761266884616) (lf 16711885001) (lf 16711885001)) (node (lf 1121531563521933528) (lf 107763548586026) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 10478164980977407000588) (lf 9298023783451228373008) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 69823350956063) (lf 8855446071655795523656) (lf 69823350956063) (lf 69823350956063)) (node (lf 1013431976446263456) (lf 9002947933666353479692) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3359007)) (node (node (lf 2751782949) (lf 138550545711156) (lf 2751782949) (lf 2751782949)) (node (lf 128107668906181) (lf 950350790772703252) (lf 128107668906181) (lf 128107668906181)) (node (lf 128108608430249) (lf 9002839851673342902292) (lf 128108608430249) (lf 128108608430249)) (lf 3391835)))) (node (node (node (node (lf 1138821) (lf 3482023) (lf 1138821) (lf 1138821)) (node (lf 128105521160357) (lf 136353267253326) (lf 128105521160357) (lf 128105521160357)) (node (lf 1495245658788495372) (lf 1826976) (lf 1495245658788495372) (lf 1495245658788495372)) (node (lf 1925291) (lf 855774099891798052) (lf 1925291) (lf 1925291))) (node (node (lf 1006739467) (lf 17046986878) (lf 1006739467) (lf 1006739467)) (node (lf 7583637521) (lf 1008922871206674460) (lf 7583637521) (lf 7583637521)) (node (lf 102762974726246480931749908) (lf 6789032397843495747592) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 136905641320629) (lf 828752495416639524) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 114909770817677) (lf 92368640737296) (lf 114909770817677) (lf 114909770817677)) (node (lf 35737953542185) (lf 9150593961442522431532) (lf 35737953542185) (lf 35737953542185)) (node (lf 1728715) (lf 87970325954572) (lf 1728715) (lf 1728715)) (node (lf 68727732084797) (lf 114361557975096) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 8191210140077751713934) (lf 16107044892) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 106115624272032) (lf 116007604027400) (lf 106115624272032) (lf 106115624272032)) (node (lf 7047258149) (lf 765690006005432334) (lf 7047258149) (lf 7047258149)) (lf 3408183))) (node (node (node (lf 2483101701) (lf 3441021) (lf 2483101701) (lf 2483101701)) (node (lf 3020251149) (lf 139654620758136) (lf 3020251149) (lf 3020251149)) (node (lf 8781650092566125297806) (lf 950357389050527782) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 138554573144236) (lf 855777398426681386) (lf 138554573144236) (lf 138554573144236))) (node (node (lf 3020136461) (lf 878307491057238046) (lf 3020136461) (lf 3020136461)) (node (lf 64325524299827) (lf 6641602572536254922782) (lf 64325524299827) (lf 64325524299827)) (node (lf 974871) (lf 1098966279136378888) (lf 974871) (lf 974871)) (node (lf 9298276040563618382004) (lf 93469628776486) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 46731190509587) (lf 864770297587531792) (lf 46731190509587) (lf 46731190509587)) (node (lf 16845791403) (lf 9298113875234985246772) (lf 16845791403) (lf 16845791403)) (node (lf 761885) (lf 7231871351402665394188) (lf 761885) (lf 761885)) (node (lf 140204310388927) (lf 8560172060188781084734) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 1400995) (lf 94569274638376) (lf 1400995) (lf 1400995)) (node (lf 8412670170696942895236) (lf 122604942229516) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7047274535) (lf 127552879132686) (lf 7047274535) (lf 7047274535)) (lf 3293509))) (node (node (node (lf 13221666949) (lf 900827137522073616) (lf 13221666949) (lf 13221666949)) (node (lf 516135) (lf 1008898681950502940) (lf 516135) (lf 516135)) (node (lf 7584096337) (lf 950363987328352312) (lf 7584096337) (lf 7584096337)) (node (lf 140203773452495) (lf 1310780) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 5301854223) (lf 954870335466537012) (lf 5301854223) (lf 5301854223)) (node (lf 101716973740181) (lf 9298059819944828796958) (lf 101716973740181) (lf 101716973740181)) (node (lf 1777753) (lf 93467615510536) (lf 1777753) (lf 1777753)) (node (lf 13872496543863466164312) (lf 127554489745446) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 86871553228934) (lf 7600833256674315042832) (lf 86871553228934) (lf 86871553228934)) (node (lf 68723570745373) (lf 8855392024062220468288) (lf 68723570745373) (lf 68723570745373)) (node (lf 12986944728738600517712) (lf 882782497342455820) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3293453) (lf 134155988795496) (lf 3293453) (lf 3293453))) (node (node (lf 8412526040113757855906) (lf 123156845821996) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 57729259970569) (lf 950360685974847502) (lf 57729259970569) (lf 57729259970569)) (node (lf 66528037642281) (lf 9002749779680795328532) (lf 66528037642281) (lf 66528037642281)) (lf 3490127))) (node (node (node (lf 7305658333200028598407) (lf 12886237248) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 368657) (lf 900825483422728220) (lf 368657) (lf 368657)) (node (lf 1080987069898670280) (lf 14161526846) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 132507124957392) (lf 6789149506826970382372) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 1140973581) (lf 954873085252239432) (lf 1140973581) (lf 1140973581)) (node (lf 4228276263) (lf 9150539916047970631720) (lf 4228276263) (lf 4228276263)) (node (lf 761883) (lf 134149546344456) (lf 761883) (lf 761883)) (node (lf 1121531562716496056) (lf 130853293113386) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 1302559) (lf 8855364976076177129488) (lf 1302559) (lf 1302559)) (node (lf 8523341855) (lf 8855446078252865290324) (lf 8523341855) (lf 8523341855)) (node (lf 1925349) (lf 134149814779916) (lf 1925349) (lf 1925349)) (lf 3490079)) (node (node (lf 2751782921) (lf 116561118134336) (lf 2751782921) (lf 2751782921)) (node (lf 128107668906121) (lf 1044951121959649300) (lf 128107668906121) (lf 128107668906121)) (node (lf 136904835899561) (lf 1044916484390223892) (lf 136904835899561) (lf 136904835899561)) (lf 3440993)))) (node (node (node (node (lf 1138823) (lf 3375481) (lf 1138823) (lf 1138823)) (node (lf 1044936279962468516) (lf 131955623329876) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 100949364644900102929465414) (lf 116009483075620) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16846250155) (lf 1098968479770247204) (lf 16846250155) (lf 16846250155))) (node (node (lf 11476770955) (lf 107213926793244) (lf 11476770955) (lf 11476770955)) (node (lf 11289920812058490978322) (lf 1080987063388209180) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 9003002018649834406084) (lf 76974940848136) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 139104933028069) (lf 882795691481989156) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 936836693155233932) (lf 109960827043856) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 136902151184565) (lf 7600923348458071916596) (lf 136902151184565) (lf 136902151184565)) (node (lf 1663131) (lf 10738565132) (lf 1663131) (lf 1663131)) (node (lf 1711436586065559612) (lf 1044939574134423612) (lf 1711436586065559612) (lf 1711436586065559612))) (node (node (lf 123708011454609) (lf 92369580261406) (lf 123708011454609) (lf 123708011454609)) (node (lf 1614019) (lf 14161084424) (lf 1614019) (lf 1614019)) (node (lf 1908965) (lf 7674674275065304383502) (lf 1908965) (lf 1908965)) (lf 3178813))) (node (node (node (lf 4630618117) (lf 3359103) (lf 4630618117) (lf 4630618117)) (node (lf 3020201997) (lf 900806791724777500) (lf 3020201997) (lf 3020201997)) (node (lf 5436465225) (lf 1044951123167608870) (lf 5436465225) (lf 5436465225)) (node (lf 69826572574799) (lf 11409817642) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 774698310208405636) (lf 954870333990141982) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 33538930286629) (lf 7379508364282998194206) (lf 33538930286629) (lf 33538930286629)) (node (lf 1777863) (lf 6789140484234552836104) (lf 1777863) (lf 1777863)) (node (lf 2023543) (lf 8560118003799113007142) (lf 2023543) (lf 2023543))) (node (node (lf 117110136283283) (lf 1116971880478375952) (lf 117110136283283) (lf 117110136283283)) (node (lf 137451705548954) (lf 9298239976024551850036) (lf 137451705548954) (lf 137451705548954)) (node (lf 16980353237) (lf 765688906493804556) (lf 16980353237) (lf 16980353237)) (node (lf 1148553160883421374) (lf 127556100358206) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 88255274414894044227608610) (lf 113260972589096) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 98531217785703672605851654) (lf 1071979316256817164) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16577798375) (lf 747685509006147604) (lf 16577798375) (lf 16577798375)) (lf 3408201))) (node (node (node (lf 1006706695) (lf 1335324) (lf 1006706695) (lf 1006706695)) (node (lf 909375) (lf 1144006672784883740) (lf 909375) (lf 909375)) (node (lf 62127843385361) (lf 14161477688) (lf 62127843385361) (lf 62127843385361)) (node (lf 1144046262788374734) (lf 1098986071956291652) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 113809185431687) (lf 1135014320561684532) (lf 113809185431687) (lf 113809185431687)) (node (lf 101716973625493) (lf 8855446048566051340318) (lf 101716973625493) (lf 101716973625493)) (node (lf 6510288969) (lf 882780298319200264) (lf 6510288969) (lf 6510288969)) (node (lf 13872496543862660726840) (lf 936842186350624810) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 2080595979) (lf 7600869285471334072336) (lf 2080595979) (lf 2080595979)) (node (lf 11658900734476825231388) (lf 8855446067257749012544) (lf 11658900734476825231388) (lf 11658900734476825231388)) (node (lf 123709890961617) (lf 1098955282677465100) (lf 123709890961617) (lf 123709890961617)) (lf 3522833)) (node (node (lf 335911) (lf 139649520484396) (lf 335911) (lf 335911)) (node (lf 114912455614661) (lf 1004417075643023374) (lf 114912455614661) (lf 114912455614661)) (node (lf 108807456308923179341512744) (lf 7674611227969055965204) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3424597))) (node (node (node (lf 92918464454791) (lf 14228414548) (lf 92918464454791) (lf 92918464454791)) (node (lf 925737) (lf 1135012667535654940) (lf 925737) (lf 925737)) (node (lf 8855446076609906933904) (lf 1071972723750453328) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 16443662515) (lf 91270471270436) (lf 16443662515) (lf 16443662515))) (node (node (lf 44531361882121) (lf 1144024269602144328) (lf 44531361882121) (lf 44531361882121)) (node (lf 11437512784544570687526) (lf 9298167911833444024360) (lf 11437512784544570687526) (lf 11437512784544570687526)) (node (lf 1007691) (lf 7674485122781442850828) (lf 1007691) (lf 1007691)) (node (lf 8523833459) (lf 101167015591986) (lf 8523833459) (lf 8523833459))) (node (node (lf 10551960982613777367054) (lf 9371954874934276915216) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 17114325151) (lf 9372063005305799114848) (lf 17114325151) (lf 17114325151)) (node (lf 1925351) (lf 81373390077966) (lf 1925351) (lf 1925351)) (lf 3260709)) (node (node (lf 7046766629) (lf 138551351017536) (lf 7046766629) (lf 7046766629)) (node (lf 8560262138234951729288) (lf 14966489108) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 132506789159081) (lf 8560145015501272629268) (lf 132506789159081) (lf 132506789159081)) (lf 3539297)))) (node (node (node (node (lf 1204363) (lf 3473785) (lf 1204363) (lf 1204363)) (node (lf 1044936279962452104) (lf 131956428636256) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 100949364644899552838074382) (lf 1004417077119418404) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16980467885) (lf 828753601639153702) (lf 16980467885) (lf 16980467885))) (node (node (lf 11476885643) (lf 116559171977244) (lf 11476885643) (lf 11476885643)) (node (lf 1089970077883973778) (lf 1117024657037197340) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 9003002017000365523092) (lf 81372987424776) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 136905641205941) (lf 11006345252) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 3422740499) (lf 131951059927056) (lf 3422740499) (lf 3422740499)) (node (lf 136352328261812) (lf 9371810779537410097204) (lf 136352328261812) (lf 136352328261812)) (node (lf 6510321749) (lf 738667308729532428) (lf 6510321749) (lf 6510321749)) (node (lf 139105000128732) (lf 1044942872669356092) (lf 139105000128732) (lf 139105000128732))) (node (node (lf 1008911880453079184) (lf 109961766567966) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 5704851525) (lf 116009215295500) (lf 5704851525) (lf 5704851525)) (node (lf 2007269) (lf 936826793187835918) (lf 2007269) (lf 2007269)) (lf 3309885))) (node (node (node (lf 9463472261) (lf 3473791) (lf 9463472261) (lf 9463472261)) (node (lf 11611234469) (lf 1080950779503951900) (lf 11611234469) (lf 11611234469)) (node (lf 53331750412361) (lf 14966636582) (lf 53331750412361) (lf 53331750412361)) (node (lf 8523735143) (lf 855785095008075832) (lf 8523735143) (lf 8523735143))) (node (node (lf 94567463469188) (lf 1135014319085289502) (lf 94567463469188) (lf 94567463469188)) (node (lf 64325255864357) (lf 7379562407478526738462) (lf 64325255864357) (lf 64325255864357)) (node (lf 2023635) (lf 6567788562548890320904) (lf 2023635) (lf 2023635)) (node (lf 16712130803) (lf 936839987327369254) (lf 16712130803) (lf 16712130803))) (node (node (lf 116560313360530) (lf 6641539514444890226704) (lf 116560313360530) (lf 116560313360530)) (node (lf 35738221977629) (lf 8855337980866691924032) (lf 35738221977629) (lf 35738221977629)) (node (lf 1040479) (lf 93467883945996) (lf 1040479) (lf 1040479)) (node (lf 3514795) (lf 114362363281476) (lf 3514795) (lf 3514795))) (node (node (lf 99517413531813) (lf 136350717116456) (lf 99517413531813) (lf 99517413531813)) (node (lf 15503843527) (lf 950340894765252622) (lf 15503843527) (lf 15503843527)) (node (lf 16040911047) (lf 1044923084413141012) (lf 16040911047) (lf 16040911047)) (lf 3391821))) (node (node (node (lf 10134560903) (lf 11275624488) (lf 10134560903) (lf 10134560903)) (node (lf 7449436199) (lf 1080958476085461020) (lf 7449436199) (lf 7449436199)) (node (lf 114912858284177) (lf 127557509644348) (lf 114912858284177) (lf 114912858284177)) (node (lf 7584211049) (lf 13959954512) (lf 7584211049) (lf 7584211049))) (node (node (lf 711647915559436422) (lf 954868679756505152) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 828761849185206420) (lf 9298275992726942973982) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 14564368585) (lf 7231979435594699227144) (lf 14564368585) (lf 14564368585)) (node (lf 136905775456441) (lf 11408998442) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1269907) (lf 9371756716550672252944) (lf 1269907) (lf 1269907)) (node (lf 4362592287) (lf 8855365006862502707272) (lf 4362592287) (lf 4362592287)) (node (lf 1013431976714764496) (lf 7674728317161321299980) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3440925)) (node (node (lf 1035920284480454790) (lf 116560312827956) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 114912455614601) (lf 14161133582) (lf 114912455614601) (lf 114912455614601)) (node (lf 132506789404873) (lf 9002812830075578630164) (lf 132506789404873) (lf 132506789404873)) (lf 3359063))) (node (node (node (lf 110510650499205) (lf 16107044899) (lf 110510650499205) (lf 110510650499205)) (node (lf 4362444841) (lf 1080973869248479260) (lf 4362444841) (lf 4362444841)) (node (lf 1728707) (lf 15571083368) (lf 1728707) (lf 1728707)) (node (lf 2007157) (lf 7674611236765148987428) (lf 2007157) (lf 2007157))) (node (node (lf 79724190736521) (lf 1080987068958376032) (lf 79724190736521) (lf 79724190736521)) (node (lf 11437512784544167936022) (lf 7822230229749414133804) (lf 11437512784544167936022) (lf 11437512784544167936022)) (node (lf 1827037) (lf 6567707499954620760076) (lf 1827037) (lf 1827037)) (node (lf 16980599019) (lf 134152364916786) (lf 16980599019) (lf 16980599019))) (node (node (lf 88521357582479) (lf 11274616860) (lf 88521357582479) (lf 88521357582479)) (node (lf 4362592313) (lf 950337595827666952) (lf 4362592313) (lf 4362592313)) (node (lf 1925315) (lf 936836692953399310) (lf 1925315) (lf 1925315)) (lf 3244337)) (node (node (lf 7046766601) (lf 123158724870216) (lf 7046766601) (lf 7046766601)) (node (lf 647243) (lf 14161281084) (lf 647243) (lf 647243)) (node (lf 8855486620552901755048) (lf 9002947938064399990804) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3178857))))) (node (node (node (node (node (lf 155659) (lf 3285391) (lf 155659) (lf 155659)) (node (lf 128105521160359) (lf 116562057658446) (lf 128105521160359) (lf 128105521160359)) (node (lf 1495245659191197764) (lf 1310803) (lf 1495245659191197764) (lf 1495245659191197764)) (node (lf 1958123) (lf 765702107344224292) (lf 1958123) (lf 1958123))) (node (node (lf 900812293645844612) (lf 16912769148) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 7583670289) (lf 1008919572671741980) (lf 7583670289) (lf 7583670289)) (node (lf 102762974726248130400632900) (lf 720652915320127496) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 112434676557187077582389300) (lf 8560090981101837107236) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 114909770817679) (lf 1144052856904466556) (lf 114909770817679) (lf 114909770817679)) (node (lf 4362543145) (lf 8265069181109560524844) (lf 4362543145) (lf 4362543145)) (node (lf 1827019) (lf 747685508469276684) (lf 1827019) (lf 1827019)) (node (lf 2056435) (lf 12348522552) (lf 2056435) (lf 2056435))) (node (node (lf 8191210140627843104918) (lf 13825064988) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 12953567416) (lf 1004393985495842824) (lf 12953567416) (lf 12953567416)) (node (lf 8929278100447367282850) (lf 90169483231246) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3326259))) (node (node (node (lf 7158066364012550996100) (lf 3375485) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1417261) (lf 138554572243056) (lf 1417261) (lf 1417261)) (node (lf 131405532684431) (lf 14161313828) (lf 131405532684431) (lf 131405532684431)) (node (lf 138554573144292) (lf 1098969579281874982) (lf 138554573144292) (lf 138554573144292))) (node (node (lf 1946296333) (lf 138551552344092) (lf 1946296333) (lf 1946296333)) (node (lf 64325255864371) (lf 7822176178857304195102) (lf 64325255864371) (lf 64325255864371)) (node (lf 778263) (lf 87970057519112) (lf 778263) (lf 778263)) (node (lf 134705544077493) (lf 134151425392676) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 12013756563) (lf 756683904920027152) (lf 12013756563) (lf 12013756563)) (node (lf 12819194011) (lf 8855364995867386429492) (lf 12819194011) (lf 12819194011)) (node (lf 8389369941) (lf 90169349013516) (lf 8389369941) (lf 8389369941)) (node (lf 14093884494345342271550) (lf 15972810812) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 417827) (lf 136350046027806) (lf 417827) (lf 417827)) (node (lf 1026937276696404162) (lf 1004393985764278284) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 15369543845) (lf 7674728318260832927758) (lf 15369543845) (lf 15369543845)) (lf 3506497))) (node (node (node (lf 11074117765) (lf 107212047613968) (lf 11074117765) (lf 11074117765)) (node (lf 516139) (lf 864783491727163420) (lf 516139) (lf 516139)) (node (lf 6510223433) (lf 14161428530) (lf 6510223433) (lf 6510223433)) (node (lf 132507192058063) (lf 114359947362364) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 5301739535) (lf 810742501865848876) (lf 5301739535) (lf 5301739535)) (node (lf 64324987297813) (lf 9150449838557864919070) (lf 64324987297813) (lf 64324987297813)) (node (lf 1630359) (lf 7231889363602151653384) (lf 1630359) (lf 1630359)) (node (lf 1144050661371822310) (lf 8560172046994641551398) (lf 1144050661371822310) (lf 1144050661371822310))) (node (node (lf 253975) (lf 7084306408210998558736) (lf 253975) (lf 253975)) (node (lf 33538661785629) (lf 9298086860234290741312) (lf 33538661785629) (lf 33538661785629)) (node (lf 1826975) (lf 8781478918390379118604) (lf 1826975) (lf 1826975)) (node (lf 3195149) (lf 9003083079038570184784) (lf 3195149) (lf 3195149))) (node (node (lf 99517413499013) (lf 109962706092076) (lf 99517413499013) (lf 99517413499013)) (node (lf 57729796874311) (lf 1004393985898496014) (lf 57729796874311) (lf 57729796874311)) (node (lf 1908841) (lf 738671706776043540) (lf 1908841) (lf 1908841)) (lf 3408207))) (node (node (node (lf 13355835527) (lf 13087637548) (lf 13355835527) (lf 13355835527)) (node (lf 7449403407) (lf 1008905279020367900) (lf 7449403407) (lf 7449403407)) (node (lf 123709085524113) (lf 950367286265937982) (lf 123709085524113) (lf 123709085524113)) (node (lf 16175194321) (lf 15973220462) (lf 16175194321) (lf 16175194321))) (node (node (lf 927828394254614662) (lf 1135014321366990912) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 1098979476296204436) (lf 8855301938875533361192) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 1117015867454554312) (lf 114358336749576) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 1121531563521933496) (lf 8560226092389193351210) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 10478164998020038606868) (lf 7600959357463881646096) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 516127) (lf 8265096221399022469198) (lf 516127) (lf 516127)) (node (lf 843877) (lf 114358605185036) (lf 843877) (lf 843877)) (lf 3408159)) (node (node (lf 22542605918217) (lf 139650057355316) (lf 22542605918217) (lf 22542605918217)) (node (lf 128106595131529) (lf 950360686377500692) (lf 128106595131529) (lf 128106595131529)) (node (lf 136905372803301) (lf 101165002326036) (lf 136905372803301) (lf 136905372803301)) (lf 3318163)))) (node (node (node (node (lf 1204357) (lf 3506545) (lf 1204357) (lf 1204357)) (node (lf 128104447385737) (lf 138552290541646) (lf 128104447385737) (lf 128104447385737)) (node (lf 1495245659191148556) (lf 950350791846445092) (lf 1495245659191148556) (lf 1495245659191148556)) (node (lf 16846282987) (lf 882795697656070180) (lf 16846282987) (lf 16846282987))) (node (node (lf 2885787659) (lf 17046683715) (lf 2885787659) (lf 2885787659)) (node (lf 7583834129) (lf 1080980466318344220) (lf 7583834129) (lf 7583834129)) (node (lf 134704738771093) (lf 630578718649188360) (lf 134704738771093) (lf 134704738771093)) (node (lf 139104664576213) (lf 8560118002699601379364) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 114909770817673) (lf 94567664025616) (lf 114909770817673) (lf 114909770817673)) (node (lf 66524816023605) (lf 9371954890327439704108) (lf 66524816023605) (lf 66524816023605)) (node (lf 2056403) (lf 882793497290637324) (lf 2056403) (lf 2056403)) (node (lf 1711436586065756252) (lf 127555697705016) (lf 1711436586065756252) (lf 1711436586065756252))) (node (node (lf 106113677910161) (lf 16643981340) (lf 106113677910161) (lf 106113677910161)) (node (lf 12953518240) (lf 950367282642059272) (lf 12953518240) (lf 12953518240)) (node (lf 7852564549) (lf 93468018163726) (lf 7852564549) (lf 7852564549)) (lf 3424567))) (node (node (node (lf 4630585349) (lf 3473789) (lf 4630585349) (lf 4630585349)) (node (lf 33538124898341) (lf 139654889193596) (lf 33538124898341) (lf 33538124898341)) (node (lf 8781650092566125265038) (lf 950360687585460262) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 138554170441900) (lf 882798996190953514) (lf 138554170441900) (lf 138554170441900))) (node (node (lf 80999653353768227677749252) (lf 900809546275553310) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 29140480991253) (lf 7379472335485979164702) (lf 29140480991253) (lf 29140480991253)) (node (lf 103367511432038938879508502) (lf 10738532360) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 9150688575524852891828) (lf 8560090982201348735014) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 46731190509573) (lf 900799095143366672) (lf 46731190509573) (lf 46731190509573)) (node (lf 104465551409306) (lf 9298167918430513791028) (lf 104465551409306) (lf 104465551409306)) (node (lf 8389369885) (lf 8560036924712169029644) (lf 8389369885) (lf 8389369885)) (node (lf 1148555360443678942) (lf 107764890763326) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 1466531) (lf 98967321215016) (lf 1466531) (lf 1466531)) (node (lf 1026937276495052932) (lf 950367282910494732) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7449927751) (lf 130851414065166) (lf 7449927751) (lf 7449927751)) (lf 3342661))) (node (node (node (lf 13221798021) (lf 1008913528579162128) (lf 13221798021) (lf 13221798021)) (node (lf 319503) (lf 1080956277062172700) (lf 319503) (lf 319503)) (node (lf 6510223377) (lf 1044951124375568440) (lf 6510223377) (lf 6510223377)) (node (lf 9372026984762366017742) (lf 1098982773421408318) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 87420906365067) (lf 1008905283517022260) (lf 87420906365067) (lf 87420906365067)) (node (lf 134702591025331) (lf 8265096195010743402526) (lf 134702591025331) (lf 134702591025331)) (node (lf 6510288981) (lf 8560090965708674318344) (lf 6510288981) (lf 6510288981)) (node (lf 13872496543863466164280) (lf 101166478721066) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 1269787) (lf 8855211853688846254096) (lf 1269787) (lf 1269787)) (node (lf 11658630518499183001628) (lf 9150539929242110165056) (lf 11658630518499183001628) (lf 11658630518499183001628)) (node (lf 1585320401457348696) (lf 936825693676208140) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3326221) (lf 134156391448686) (lf 3326221) (lf 3326221))) (node (node (lf 8412490009117514285188) (lf 131952938975276) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 57729796874249) (lf 116008006680590) (lf 57729796874249) (lf 57729796874249)) (node (lf 62129453998121) (lf 90169885884436) (lf 62129453998121) (lf 62129453998121)) (lf 3539279))) (node (node (node (lf 1122313) (lf 13087801408) (lf 1122313) (lf 1122313)) (node (lf 925741) (lf 954868679756480540) (lf 925741) (lf 925741)) (node (lf 1008921229322158224) (lf 14966833214) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 7852679219) (lf 747687702123823140) (lf 7852679219) (lf 7852679219))) (node (node (lf 1140973577) (lf 1008916280780783688) (lf 1140973577) (lf 1140973577)) (node (lf 3422871575) (lf 9371900844932887904296) (lf 3422871575) (lf 3422871575)) (node (lf 680011) (lf 720654015100207116) (lf 680011) (lf 680011)) (node (lf 1121530463204868280) (lf 134151828045866) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 10551960965571011592206) (lf 9298086833846011674640) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 12953575583) (lf 9372081013107238862932) (lf 12953575583) (lf 12953575583)) (node (lf 1990885) (lf 6051198666989325418510) (lf 1990885) (lf 1990885)) (lf 3522847)) (node (node (lf 7046766631) (lf 123158187999296) (lf 7046766631) (lf 7046766631)) (node (lf 8560262142083443769540) (lf 1071972719723921428) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 128108474212521) (lf 1071938082557100052) (lf 128108474212521) (lf 128108474212521)) (lf 3473761)))) (node (node (node (node (lf 1204359) (lf 3408249) (lf 1204359) (lf 1204359)) (node (lf 1044928033423917192) (lf 136353669906516) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 100948774286038799349235726) (lf 122606552842276) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 15772246187) (lf 11007164452) (lf 15772246187) (lf 15772246187))) (node (node (lf 13624254603) (lf 107215269134364) (lf 13624254603) (lf 13624254603)) (node (lf 12148170899) (lf 1117015860944044060) (lf 12148170899) (lf 12148170899)) (node (lf 8117540287063797563540) (lf 720654014831771656) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 139104933028053) (lf 936838887815741476) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 936836693155233928) (lf 113259361976336) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 136901614280873) (lf 7822284277342989189172) (lf 136901614280873) (lf 136901614280873)) (node (lf 2056347) (lf 6125057699778824273932) (lf 2056347) (lf 2056347)) (node (lf 1711436585662906428) (lf 1098982770468175932) (lf 1711436585662906428) (lf 1711436585662906428))) (node (node (lf 105563922088080) (lf 94568603549726) (lf 105563922088080) (lf 105563922088080)) (node (lf 1630403) (lf 14966390792) (lf 1630403) (lf 1630403)) (node (lf 16443580645) (lf 101164599672846) (lf 16443580645) (lf 16443580645)) (lf 3195197))) (node (node (node (lf 2483200005) (lf 3383707) (lf 2483200005) (lf 2483200005)) (node (lf 4094009357) (lf 927828389891653660) (lf 4094009357) (lf 4094009357)) (node (lf 6510223439) (lf 1044957720237375526) (lf 6510223439) (lf 6510223439)) (node (lf 8523751535) (lf 97867272781874) (lf 8523751535) (lf 8523751535))) (node (node (lf 79174300680324) (lf 1008913529518686238) (lf 79174300680324) (lf 79174300680324)) (node (lf 33538930286613) (lf 7822230222052832739358) (lf 33538930286613) (lf 33538930286613)) (node (lf 2023641) (lf 738665109706276872) (lf 2023641) (lf 2023641)) (node (lf 8523817079) (lf 101166210285606) (lf 8523817079) (lf 8523817079))) (node (node (lf 117110136283269) (lf 1134986279256293392) (lf 117110136283269) (lf 117110136283269)) (node (lf 137450900242586) (lf 9372026952319524274228) (lf 137450900242586) (lf 137450900242586)) (node (lf 138553499295956) (lf 8560054939110678544396) (lf 138553499295956) (lf 138553499295956)) (node (lf 9408965512754617893054) (lf 130854635290686) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 88255274378863047984037892) (lf 116559507521576) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 13893181639) (lf 1098994316951322636) (lf 13893181639) (lf 13893181639)) (node (lf 15638257863) (lf 801728704534691860) (lf 15638257863) (lf 15638257863)) (lf 3424585))) (node (node (node (lf 2617319431) (lf 1597468) (lf 2617319431) (lf 2617319431)) (node (lf 909327) (lf 900814488306286620) (lf 909327) (lf 909327)) (node (lf 62128917192721) (lf 14966784056) (lf 62128917192721) (lf 62128917192721)) (node (lf 1144046262788341966) (lf 13154648132) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 113810124972175) (lf 1144013272338382900) (lf 113810124972175) (lf 113810124972175)) (node (lf 134702591025317) (lf 9150593953745941037086) (lf 134702591025317) (lf 134702591025317)) (node (lf 8120967257) (lf 936823494652952584) (lf 8120967257) (lf 8120967257)) (node (lf 13872496542763149099064) (lf 1044928579018129450) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 10671579283) (lf 8855247882485865283600) (lf 10671579283) (lf 10671579283)) (node (lf 95509714830349899516968988) (lf 9298276011418640646208) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 123709890961569) (lf 9395732492) (lf 123709890961569) (lf 123709890961569)) (lf 3277077)) (node (node (lf 127004935774343) (lf 105565196386356) (lf 127004935774343) (lf 127004935774343)) (node (lf 128106595147973) (lf 1044957718626762766) (lf 128106595147973) (lf 128106595147973)) (node (lf 108807751488355205487591464) (lf 93468420816916) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (lf 3473749))) (node (node (node (lf 110510650499207) (lf 14228676692) (lf 110510650499207) (lf 110510650499207)) (node (lf 532497) (lf 1144019866924613660) (lf 532497) (lf 532497)) (node (lf 1080987069898621072) (lf 14161674320) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 16577880243) (lf 6789167521225479897124) (lf 16577880243) (lf 16577880243))) (node (node (lf 5435957261) (lf 1008922877850550356) (lf 5435957261) (lf 5435957261)) (node (lf 11437512784544570687510) (lf 9371954888128416448552) (lf 11437512784544570687510) (lf 11437512784544570687510)) (node (lf 614427) (lf 78074720927756) (lf 614427) (lf 614427)) (node (lf 8523833451) (lf 1098976173398392882) (lf 8523833451) (lf 8523833451))) (node (node (lf 86441664369572064459407374) (lf 9298275985030361579536) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 139650863194270) (lf 9372081019704308629600) (lf 139650863194270) (lf 139650863194270)) (node (lf 1990887) (lf 747685508603494414) (lf 1990887) (lf 1990887)) (lf 3309861)) (node (node (lf 57727112224777) (lf 139650862661696) (lf 57727112224777) (lf 57727112224777)) (node (lf 8560262142083443769480) (lf 122606553661476) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 136904835670185) (lf 104463537258516) (lf 136904835670185) (lf 136904835670185)) (lf 3162467)))) (node (node (node (node (lf 1335435) (lf 3506553) (lf 1335435) (lf 1335435)) (node (lf 1400875) (lf 136354475212896) (lf 1400875) (lf 1400875)) (node (lf 131405666967755) (lf 1044951123033391140) (lf 131405666967755) (lf 131405666967755)) (node (lf 16980517093) (lf 91270203015206) (lf 16980517093) (lf 16980517093))) (node (node (lf 13624500363) (lf 116561319460892) (lf 13624500363) (lf 13624500363)) (node (lf 1482805) (lf 1144046255204073500) (lf 1482805) (lf 1482805)) (node (lf 729159) (lf 738678308946083848) (lf 729159) (lf 729159)) (node (lf 136905641074869) (lf 8560145024297365651492) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 10134659219) (lf 136349106503696) (lf 10134659219) (lf 10134659219)) (node (lf 136351858458792) (lf 7600959377255090946100) (lf 136351858458792) (lf 136351858458792)) (node (lf 794717) (lf 7231862344203410636812) (lf 794717) (lf 794717)) (node (lf 2089087) (lf 13153894460) (lf 2089087) (lf 2089087))) (node (node (lf 123158188531856) (lf 113260301500446) (lf 123158188531856) (lf 123158188531856)) (node (lf 97926681115941660810297348) (lf 122606285062156) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1876165) (lf 9529950222) (lf 1876165) (lf 1876165)) (lf 3350935))) (node (node (node (lf 10000343173) (lf 3506559) (lf 10000343173) (lf 10000343173)) (node (lf 11611234445) (lf 1116979577059786780) (lf 11611234445) (lf 11611234445)) (node (lf 62127843434569) (lf 122606955495466) (lf 62127843434569) (lf 62127843434569)) (node (lf 8523735119) (lf 1044936279357980728) (lf 8523735119) (lf 8523735119))) (node (node (lf 94567664820356) (lf 1144021518340046878) (lf 94567664820356) (lf 94567664820356)) (node (lf 64325255864341) (lf 7600923336363444011038) (lf 64325255864341) (lf 64325255864341)) (node (lf 1728663) (lf 6789149491433807593480) (lf 1728663) (lf 1728663)) (node (lf 17114800375) (lf 1044926379994873894) (lf 17114800375) (lf 17114800375))) (node (node (lf 954862087049461892) (lf 7084261372214724771856) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 68723839311925) (lf 9298059838636526469184) (lf 68723839311925) (lf 68723839311925)) (node (lf 778271) (lf 801717703512834060) (lf 778271) (lf 778271)) (node (lf 3211529) (lf 127556503011396) (lf 3211529) (lf 3211529))) (node (node (lf 95119098552453) (lf 138549740404776) (lf 95119098552453) (lf 95119098552453)) (node (lf 13893165191) (lf 116009215311886) (lf 13893165191) (lf 13893165191)) (node (lf 16040911015) (lf 1098966279941685268) (lf 16040911015) (lf 16040911015)) (lf 3457357))) (node (node (node (lf 11208302727) (lf 13087604776) (lf 11208302727) (lf 11208302727)) (node (lf 4228210703) (lf 1116987273641295900) (lf 4228210703) (lf 4228210703)) (node (lf 132506252353743) (lf 130856044576828) (lf 132506252353743) (lf 132506252353743)) (node (lf 7584211025) (lf 1071984265401319528) (lf 7584211025) (lf 7584211025))) (node (node (lf 7600770206283894702214) (lf 954870336271843392) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 1098979476296319140) (lf 9372080983420424912926) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 16711885013) (lf 8560145008904202862600) (lf 16711885013) (lf 16711885013)) (node (lf 136905641238713) (lf 104465013653546) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 1269899) (lf 7600923328666862616592) (lf 1269899) (lf 1269899)) (node (lf 8523358271) (lf 9298086864632337252424) (lf 8523358271) (lf 8523358271)) (node (lf 8302034753247350751392) (lf 107761535320076) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 3473693)) (node (node (lf 1035920284480454790) (lf 123157382692916) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 128106595147913) (lf 14966439950) (lf 128106595147913) (lf 128106595147913)) (node (lf 132506789404841) (lf 97866467393556) (lf 132506789404841) (lf 132506789404841)) (lf 3424599))) (node (node (node (lf 110512261111941) (lf 16107044931) (lf 110512261111941) (lf 110512261111941)) (node (lf 3020234769) (lf 1117002666804314140) (lf 3020234769) (lf 3020234769)) (node (lf 1990867) (lf 15973638254) (lf 1990867) (lf 1990867)) (node (lf 68727597867093) (lf 8560054952304818077732) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 88520417992845) (lf 1117015865977405536) (lf 88520417992845) (lf 88520417992845)) (node (lf 1515577) (lf 8264952087519248678956) (lf 1515577) (lf 1515577)) (node (lf 1810643) (lf 666609714691473420) (lf 1810643) (lf 1810643)) (node (lf 2072827) (lf 855785088431390776) (lf 2072827) (lf 2072827))) (node (node (lf 105014166282391) (lf 11543085084) (lf 105014166282391) (lf 105014166282391)) (node (lf 4362575929) (lf 1004380791356112904) (lf 4362575929) (lf 4362575929)) (node (lf 1925283) (lf 1071944681774759950) (lf 1925283) (lf 1925283)) (lf 3260721)) (node (node (lf 101716168335525) (lf 131954818023496) (lf 101716168335525) (lf 101716168335525)) (node (lf 15772278987) (lf 14966587452) (lf 15772278987) (lf 15772278987)) (node (lf 9150634525732254580904) (lf 114359142055956) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3211625))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3375473) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 128104447402121) (lf 123159127523406) (lf 128104447402121) (lf 128104447402121)) (node (lf 12249052440094292082700) (lf 1728672) (lf 12249052440094292082700) (lf 12249052440094292082700)) (node (lf 2056427) (lf 801730904363253796) (lf 2056427) (lf 2056427))) (node (node (lf 900812294115631238) (lf 16913031292) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 4362412049) (lf 1080977167783411740) (lf 4362412049) (lf 4362412049)) (node (lf 102762089264516544363790356) (lf 6124949611188743929864) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 139104933028083) (lf 9002812838871671652388) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 88520417976457) (lf 9663905808) (lf 88520417976457) (lf 88520417976457)) (node (lf 8120705081) (lf 8855364991469339918380) (lf 8120705081) (lf 8120705081)) (node (lf 2056415) (lf 765699906978791436) (lf 2056415) (lf 2056415)) (node (lf 2056427) (lf 104465953177656) (lf 2056427) (lf 2056427))) (node (node (lf 8191210140627843104910) (lf 14227767324) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 106115624272032) (lf 1004396184519131144) (lf 106115624272032) (lf 106115624272032)) (node (lf 7852597349) (lf 6789149494732342476814) (lf 7852597349) (lf 7852597349)) (lf 3506485))) (node (node (node (lf 1089541) (lf 3391869) (lf 1089541) (lf 1089541)) (node (lf 3020251173) (lf 139654083887216) (lf 3020251173) (lf 3020251173)) (node (lf 8781650092566125297862) (lf 14966620196) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1135039063198040236) (lf 11141382182) (lf 1135039063198040236) (lf 1135039063198040236))) (node (node (lf 3020038157) (lf 139651063988252) (lf 3020038157) (lf 3020038157)) (node (lf 33538661834789) (lf 8264898036627138740254) (lf 33538661834789) (lf 33538661834789)) (node (lf 974919) (lf 936836692550746120) (lf 974919) (lf 974919)) (node (lf 9298276040563618513108) (lf 6567806593440074252326) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 7748434236364146507923) (lf 774698303697944592) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16845889707) (lf 8265096207105371308084) (lf 16845889707) (lf 16845889707)) (node (lf 6241820701) (lf 6272640659568023879692) (lf 6241820701) (lf 6241820701)) (node (lf 115457101795695841518534718) (lf 16375513148) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 1351843) (lf 138549069316126) (lf 1351843) (lf 1351843)) (node (lf 954873085387358340) (lf 950360685840629772) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 7449944167) (lf 107761669537806) (lf 7449944167) (lf 7449944167)) (lf 3522881))) (node (node (node (lf 13221601413) (lf 864780748316999696) (lf 13221601413) (lf 13221601413)) (node (lf 352271) (lf 900812289282998300) (lf 352271) (lf 352271)) (node (lf 7583965257) (lf 14966734898) (lf 7583965257) (lf 7583965257)) (node (lf 140203907735759) (lf 127554087092284) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 2080497675) (lf 1008913530458210348) (lf 2080497675) (lf 2080497675)) (node (lf 93091568025198314593337364) (lf 9298023791147809767454) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 2023575) (lf 7674611221371986198536) (lf 2023575) (lf 2023575)) (node (lf 2039929) (lf 8560226090190170095654) (lf 2039929) (lf 2039929))) (node (node (lf 10671546515) (lf 8264898028930557345808) (lf 10671546515) (lf 10671546515)) (node (lf 68723570810925) (lf 9371873836529263165504) (lf 68723570810925) (lf 68723570810925)) (node (lf 1843297) (lf 101164465455116) (lf 1843297) (lf 1843297)) (node (lf 3244301) (lf 130855843250256) (lf 3244301) (lf 3244301))) (node (node (lf 125906229502117) (lf 113261241024556) (lf 125906229502117) (lf 125906229502117)) (node (lf 57729796874309) (lf 1004396184921784334) (lf 57729796874309) (lf 57729796874309)) (node (lf 66527500754985) (lf 7231862348601457147924) (lf 66527500754985) (lf 66527500754985)) (lf 3440975))) (node (node (node (lf 11208417415) (lf 12080930868) (lf 11208417415) (lf 11208417415)) (node (lf 368681) (lf 1080962874132037660) (lf 368681) (lf 368681)) (node (lf 132505178546321) (lf 950373883335802942) (lf 132505178546321) (lf 132505178546321)) (node (lf 132507192074449) (lf 16375873652) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1187857) (lf 1144021520621748288) (lf 1187857) (lf 1187857)) (node (lf 3825623079) (lf 9298023796645367906344) (lf 3825623079) (lf 3825623079)) (node (lf 761931) (lf 127552476479496) (lf 761931) (lf 761931)) (node (lf 1121531563521802424) (lf 114360618450986) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 10478164998020038606860) (lf 8855337954478412857360) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 1040447) (lf 8855446074954330406990) (lf 1040447) (lf 1040447)) (node (lf 106994141370981130044981282) (lf 127552744914956) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3440927)) (node (node (lf 57727112241189) (lf 109964048269376) (lf 57727112241189) (lf 57727112241189)) (node (lf 128107668971721) (lf 116008409333780) (lf 128107668971721) (lf 128107668971721)) (node (lf 132506789388489) (lf 882786895388966932) (lf 132506789388489) (lf 132506789388489)) (lf 3375457)))) (node (node (node (node (lf 1335429) (lf 3178869) (lf 1335429) (lf 1335429)) (node (lf 128105521160329) (lf 139651802185806) (lf 128105521160329) (lf 128105521160329)) (node (lf 43435743043599) (lf 1004393987374891044) (lf 43435743043599) (lf 43435743043599)) (node (lf 16040943819) (lf 936838893184614436) (lf 16040943819) (lf 16040943819))) (node (node (lf 9597722763) (lf 17047249022) (lf 9597722763) (lf 9597722763)) (node (lf 11216124835160998084624) (lf 1135023662652096540) (lf 11216124835160998084624) (lf 11216124835160998084624)) (node (lf 134705007206597) (lf 7674476113383164837896) (lf 134705007206597) (lf 134705007206597)) (node (lf 139104664576181) (lf 9002839860469435924516) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 720655664502898824) (lf 98965710602256) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 66524816023593) (lf 9150666019036560490540) (lf 66524816023593) (lf 66524816023593)) (node (lf 1728667) (lf 936836692819181580) (lf 1728667) (lf 1728667)) (node (lf 1711436586065756220) (lf 130854232637496) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 123705863954577) (lf 16912449564) (lf 123705863954577) (lf 123705863954577)) (node (lf 565315) (lf 1044951121154342920) (lf 565315) (lf 565315)) (node (lf 7852564517) (lf 801718803024461838) (lf 7852564517) (lf 7852564517)) (lf 3506487))) (node (node (node (lf 1409392645) (lf 3506557) (lf 1409392645) (lf 1409392645)) (node (lf 33538124898317) (lf 756691601501437980) (lf 33538124898317) (lf 33538124898317)) (node (lf 8781650092016033906830) (lf 116009617293350) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 138554573095084) (lf 936842191719497770) (lf 138554573095084) (lf 138554573095084))) (node (node (lf 95117487743115) (lf 900827138461597726) (lf 95117487743115) (lf 95117487743115)) (node (lf 64324987412517) (lf 8855211861385427648542) (lf 64324987412517) (lf 64324987412517)) (node (lf 1777875) (lf 6125057697579801018376) (lf 1777875) (lf 1777875)) (node (lf 9298262528114529304756) (lf 828753594928267302) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 46732801187861) (lf 927820693310242832) (lf 46732801187861) (lf 46732801187861)) (node (lf 137451705614506) (lf 9371954894725486215220) (lf 137451705614506) (lf 137451705614506)) (node (lf 15101305045) (lf 6567806579146423091212) (lf 15101305045) (lf 15101305045)) (node (lf 1148555360443547838) (lf 8560226103384309628990) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 1351717) (lf 105564391079976) (lf 1351717) (lf 1351717)) (node (lf 1630279) (lf 1044951121422778380) (lf 1630279) (lf 1630279)) (node (lf 7449927719) (lf 134149948997646) (lf 7449927719) (lf 7449927719)) (lf 3342663))) (node (node (node (lf 7231862348606289805445) (lf 1080971122617221136) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 909351) (lf 1116985074618007580) (lf 909351) (lf 909351)) (node (lf 7583965201) (lf 1071972722139840568) (lf 7583965201) (lf 7583965201)) (node (lf 1144046262788374758) (lf 12751994942) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 113809185431691) (lf 1008913530995081268) (lf 113809185431691) (lf 113809185431691)) (node (lf 99517816152213) (lf 8855392005370522796062) (lf 99517816152213) (lf 99517816152213)) (node (lf 5973385289) (lf 8560117987306438590472) (lf 5973385289) (lf 5973385289)) (node (lf 13872496543863466033208) (lf 855777391849996330) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 2080612379) (lf 9371720687753653223440) (lf 2080612379) (lf 2080612379)) (node (lf 11658900736126696718380) (lf 9298113881832055013440) (lf 11658900736126696718380) (lf 11658900736126696718380)) (node (lf 1585320401457348688) (lf 1044912086343712780) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3375377)) (node (node (lf 8412526037914533249156) (lf 136350985551916) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 99135754527527676485877828) (lf 950363984509779982) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 66527500509225) (lf 747678906030800916) (lf 66527500509225) (lf 66527500509225)) (lf 3375445))) (node (node (node (lf 40134926016521) (lf 13423370312) (lf 40134926016521) (lf 40134926016521)) (node (lf 532521) (lf 1080969471201902620) (lf 532521) (lf 532521)) (node (lf 1080978823360086160) (lf 1044951125180874820) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 16577896691) (lf 7674593222366639472676) (lf 16577896691) (lf 16577896691))) (node (node (lf 5435957263) (lf 1080973874818842696) (lf 5435957263) (lf 5435957263)) (node (lf 7986372647) (lf 8855446054063609479208) (lf 7986372647) (lf 7986372647)) (node (lf 1007699) (lf 6789041407241773760524) (lf 1007699) (lf 1007699)) (node (lf 2056315) (lf 828760191998033970) (lf 2056315) (lf 2056315))) (node (node (lf 10551960982613777399830) (lf 9150539902853831098384) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 17114341567) (lf 9150666047623862812768) (lf 17114341567) (lf 17114341567)) (node (lf 1876163) (lf 666610814203101198) (lf 1876163) (lf 1876163)) (lf 3195173)) (node (node (lf 3825541157) (lf 131954281152576) (lf 3825541157) (lf 3825541157)) (node (lf 7969930299079227113608) (lf 1098994317488193556) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 136905372803273) (lf 1098959680723976212) (lf 136905372803273) (lf 136905372803273)) (lf 3490145)))) (node (node (node (node (lf 1335431) (lf 3424633) (lf 1335431) (lf 1335431)) (node (lf 8560118005452542083208) (lf 138552693194836) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 100949364644900102929465358) (lf 950363985986175012) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16980517099) (lf 765703206855852070) (lf 16980517099) (lf 16980517099))) (node (node (lf 11476787339) (lf 109964249595932) (lf 11476787339) (lf 11476787339)) (node (lf 16308936883) (lf 1135030259721961500) (lf 16308936883) (lf 16308936883)) (node (lf 9003002018649834406036) (lf 78074452492296) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 139104933028021) (lf 1044925280483246116) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 936836693155217544) (lf 116557896908816) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 136902151184553) (lf 9150449850652492824628) (lf 136902151184553) (lf 136902151184553)) (node (lf 9224371956932425629850) (lf 6272631652368769122316) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 16980599029) (lf 12751192124) (lf 16980599029) (lf 16980599029))) (node (node (lf 123156108132496) (lf 98966650126366) (lf 123156108132496) (lf 123156108132496)) (node (lf 1663171) (lf 1004380791624548364) (lf 1663171) (lf 1663171)) (node (lf 15638241477) (lf 855761998687207438) (lf 15638241477) (lf 15638241477)) (lf 3244349))) (node (node (node (lf 4630683653) (lf 3408255) (lf 4630683653) (lf 4630683653)) (node (lf 33538124849165) (lf 954849988058529820) (lf 33538124849165) (lf 33538124849165)) (node (lf 7583965263) (lf 1098994318696153126) (lf 7583965263) (lf 7583965263)) (node (lf 7584211023) (lf 11946688562) (lf 7584211023) (lf 7584211023))) (node (node (lf 774698310208405636) (lf 1080971123556745246) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 64325524332597) (lf 8264952079822667284510) (lf 64325524332597) (lf 64325524332597)) (node (lf 1777815) (lf 8560027915313891016712) (lf 1777815) (lf 1777815)) (node (lf 991351) (lf 855775192826740774) (lf 991351) (lf 991351))) (node (node (lf 98966046916740) (lf 1143993478645252112) (lf 98966046916740) (lf 98966046916740)) (node (lf 1126004372394033306) (lf 9372080995515052818484) (lf 1126004372394033306) (lf 1126004372394033306)) (node (lf 794719) (lf 8781415867995595816972) (lf 794719) (lf 794719)) (node (lf 3285391) (lf 134153170223166) (lf 3285391) (lf 3285391))) (node (node (lf 88255274414891845003001860) (lf 123156577386536) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 15503794375) (lf 14161117196) (lf 15503794375) (lf 15503794375)) (node (lf 15638257831) (lf 828750302298963988) (lf 15638257831) (lf 15638257831)) (lf 3457353))) (node (node (node (lf 4764852231) (lf 10940039198) (lf 4764852231) (lf 4764852231)) (node (lf 4228210727) (lf 927836086473162780) (lf 4228210727) (lf 4228210727)) (node (lf 123709085573321) (lf 116011227922492) (lf 123709085573321) (lf 123709085573321)) (node (lf 1144045712696983758) (lf 1044949473497514064) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 113810124955787) (lf 1144021519816441908) (lf 113810124955787) (lf 113810124955787)) (node (lf 134702591025301) (lf 9298167906335885885470) (lf 134702591025301) (lf 134702591025301)) (node (lf 8120901705) (lf 1044909887320457224) (lf 8120901705) (lf 8120901705)) (node (lf 136905775554793) (lf 1071950177185005610) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 10671579275) (lf 9150395787665754980368) (lf 10671579275) (lf 10671579275)) (node (lf 1564735) (lf 9372081002112122585152) (lf 1564735) (lf 1564735)) (node (lf 123709890896033) (lf 8560145011103226118156) (lf 123709890896033) (lf 123709890896033)) (lf 3375389)) (node (node (lf 92370185240710) (lf 109963242962996) (lf 92370185240710) (lf 92370185240710)) (node (lf 110514274869385) (lf 1071972719321268238) (lf 110514274869385) (lf 110514274869385)) (node (lf 108807751488355205353373736) (lf 6789203541226405904404) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (lf 3490133))) (node (node (node (lf 110512261111943) (lf 15033720928) (lf 110512261111943) (lf 110512261111943)) (node (lf 925761) (lf 927851479636181020) (lf 925761) (lf 925761)) (node (lf 696403) (lf 1099005866588143720) (lf 696403) (lf 696403)) (node (lf 16846315699) (lf 765702100633337892) (lf 16846315699) (lf 16846315699))) (node (node (lf 5435957257) (lf 1135023667417153620) (lf 5435957257) (lf 5435957257)) (node (lf 11437512781245633052694) (lf 9150666016837537234984) (lf 11437512781245633052694) (lf 11437512781245633052694)) (node (lf 1007643) (lf 720657313635139596) (lf 1007643) (lf 1007643)) (node (lf 17114833147) (lf 11945869362) (lf 17114833147) (lf 17114833147))) (node (node (lf 88521357615247) (lf 9372062961325334003728) (lf 88521357615247) (lf 88521357615247)) (node (lf 1581121) (lf 9372081032898448162936) (lf 1581121) (lf 1581121)) (node (lf 1892547) (lf 765699907113009166) (lf 1892547) (lf 1892547)) (lf 3326245)) (node (node (lf 3825541129) (lf 113263120072776) (lf 3825541129) (lf 3825541129)) (node (lf 8560262142083443753096) (lf 122606687879206) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 9150666052579048063176) (lf 7674728321559367811092) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3195235)))) (node (node (node (node (lf 1597579) (lf 3539321) (lf 1597579) (lf 1597579)) (node (lf 11611234443) (lf 138553498501216) (lf 11611234443) (lf 11611234443)) (node (lf 114912858300559) (lf 1044957720103157796) (lf 114912858300559) (lf 114912858300559)) (node (lf 16175112365) (lf 855775199403425830) (lf 16175112365) (lf 16175112365))) (node (node (lf 7453250302387237781643) (lf 123158389325852) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 33538930286643) (lf 1144050653250650140) (lf 33538930286643) (lf 33538930286643)) (node (lf 974937) (lf 747685508200841224) (lf 974937) (lf 974937)) (node (lf 139104664461525) (lf 104464611000356) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 10403094675) (lf 138548129792016) (lf 10403094675) (lf 10403094675)) (node (lf 136352328261800) (lf 7822320306140008218676) (lf 136352328261800) (lf 136352328261800)) (node (lf 8389402717) (lf 7674584201973245181964) (lf 8389402717) (lf 8389402717)) (node (lf 14093884496544902529118) (lf 1044949469739221052) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 303139) (lf 116558836432926) (lf 303139) (lf 303139)) (node (lf 125908377215173) (lf 950349690724188172) (lf 125908377215173) (lf 125908377215173)) (node (lf 1876133) (lf 7674701296663068655630) (lf 1876133) (lf 1876133)) (lf 3375425))) (node (node (node (lf 11074084997) (lf 3539327) (lf 11074084997) (lf 11074084997)) (node (lf 11611185293) (lf 1134993975837704220) (lf 11611185293) (lf 11611185293)) (node (lf 44535523123217) (lf 1071979318270083114) (lf 44535523123217) (lf 44535523123217)) (node (lf 140203907735787) (lf 12349341752) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 1171471) (lf 900827139132686376) (lf 1171471) (lf 1171471)) (node (lf 33538661720085) (lf 7822284265248361283614) (lf 33538661720085) (lf 33538661720085)) (node (lf 1827015) (lf 8560036922513145774088) (lf 1827015) (lf 1827015)) (node (lf 16712130791) (lf 11140562982) (lf 16712130791) (lf 16712130791))) (node (node (lf 954862087049461892) (lf 9150296708473952649232) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 35738221912093) (lf 7822347334334842257472) (lf 35738221912093) (lf 35738221912093)) (node (lf 1843423) (lf 97865930522636) (lf 1843423) (lf 1843423)) (node (lf 3227913) (lf 130855037943876) (lf 3227913) (lf 3227913))) (node (node (lf 125905692598437) (lf 139649252048936) (lf 125905692598437) (lf 125905692598437)) (node (lf 8486430125394151096454) (lf 950349690858405902) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16577781927) (lf 10738630676) (lf 16577781927) (lf 16577781927)) (lf 3490125))) (node (node (node (lf 13355786375) (lf 11543085091) (lf 13355786375) (lf 13355786375)) (node (lf 7449436175) (lf 1144008871808172060) (lf 7449436175) (lf 7449436175)) (node (lf 123709085573265) (lf 134154579509308) (lf 123709085573265) (lf 123709085573265)) (node (lf 7584161873) (lf 1099005863165591656) (lf 7584161873) (lf 7584161873))) (node (node (lf 927820697673220230) (lf 1008913531800387648) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 1098979476296319124) (lf 7379562412976084877352) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 15101272265) (lf 104462731952136) (lf 15101272265) (lf 15101272265)) (node (lf 136905641107641) (lf 7674728333653995716650) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 33537050976269) (lf 8265006115321614434320) (lf 33537050976269) (lf 33537050976269)) (node (lf 4362592287) (lf 8265096218100487585864) (lf 4362592287) (lf 4362592287)) (node (lf 1013431976714764448) (lf 8560226075896518934540) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3490077)) (node (node (lf 126455045701766) (lf 131953475846196) (lf 126455045701766) (lf 126455045701766)) (node (lf 128107132035269) (lf 950349691261059092) (lf 128107132035269) (lf 128107132035269)) (node (lf 136904835915977) (lf 828743699323617300) (lf 136904835915977) (lf 136904835915977)) (lf 3490135))) (node (node (node (lf 110512261177481) (lf 16107724912) (lf 110512261177481) (lf 110512261177481)) (node (lf 7583670313) (lf 1135017065582231580) (lf 7583670313) (lf 7583670313)) (node (lf 1728659) (lf 15973736558) (lf 1728659) (lf 1728659)) (node (lf 68727597867061) (lf 93469494558756) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 114908697059469) (lf 1135030264486920288) (lf 114908697059469) (lf 114908697059469)) (node (lf 4362543157) (lf 9150395803058917769260) (lf 4362543157) (lf 4362543157)) (node (lf 1810635) (lf 7231790286609372577804) (lf 1810635) (lf 1810635)) (node (lf 17114816755) (lf 936849882932019256) (lf 17114816755) (lf 17114816755))) (node (node (lf 105014166282383) (lf 12080021532) (lf 105014166282383) (lf 105014166282383)) (node (lf 1441187619047702584) (lf 950340894362599432) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1990851) (lf 10738581518) (lf 1990851) (lf 1990851)) (lf 3309873)) (node (node (lf 92919941079177) (lf 136352864600136) (lf 92919941079177) (lf 92919941079177)) (node (lf 13893197963) (lf 116012436684880) (lf 13893197963) (lf 13893197963)) (node (lf 9150666052579047833768) (lf 130851816718356) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3228009))))) (node (node (node (node (node (lf 1106053) (lf 3457393) (lf 1106053) (lf 1106053)) (node (lf 101716168319113) (lf 131955220676686) (lf 101716168319113) (lf 101716168319113)) (node (lf 1495245659191197708) (lf 1310815) (lf 1495245659191197708) (lf 1495245659191197708)) (node (lf 1925323) (lf 90170691387428) (lf 1925323) (lf 1925323))) (node (node (lf 900812294115631236) (lf 17046683683) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 7583834153) (lf 1144027563506122780) (lf 7583834153) (lf 7583834153)) (node (lf 102762974726248130400632852) (lf 6272523563778688778248) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 136905641320661) (lf 97867541135396) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 114908697043081) (lf 86871082516496) (lf 114908697043081) (lf 114908697043081)) (node (lf 8120639529) (lf 9150539918246993887276) (lf 8120639529) (lf 8120639529)) (node (lf 1826971) (lf 828750301762093068) (lf 1826971) (lf 1826971)) (node (lf 2072701) (lf 107764488110136) (lf 2072701) (lf 2072701))) (node (node (lf 8191210140627843072142) (lf 15033171996) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 12953567392) (lf 950360685572194312) (lf 12953567392) (lf 12953567392)) (node (lf 7047258181) (lf 747675607495917582) (lf 7047258181) (lf 7047258181)) (lf 3359031))) (node (node (node (lf 872488965) (lf 3416479) (lf 872488965) (lf 872488965)) (node (lf 4094009387) (lf 138555109113976) (lf 4094009387) (lf 4094009387)) (node (lf 8191291231262545068174) (lf 1004396186532397094) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 131957100675244) (lf 93469226270762) (lf 131957100675244) (lf 131957100675244))) (node (node (lf 3020005381) (lf 756694358199435294) (lf 3020005381) (lf 3020005381)) (node (lf 33538661834773) (lf 9371702681051725103134) (lf 33538661834773) (lf 33538661834773)) (node (lf 581655) (lf 1044923083607834632) (lf 581655) (lf 581655)) (node (lf 9298276040563618513076) (lf 765703200144965670) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 1220629) (lf 810727101253779472) (lf 1220629) (lf 1220629)) (node (lf 12013887643) (lf 8855392017465150701620) (lf 12013887643) (lf 12013887643)) (node (lf 1024093) (lf 747674507984289804) (lf 1024093) (lf 1024093)) (node (lf 140204578824383) (lf 7674728344649111994430) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 1368227) (lf 139648580960286) (lf 1368227) (lf 1368227)) (node (lf 1026930679425286276) (lf 116007872462860) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7047274567) (lf 114358739402766) (lf 7047274567) (lf 7047274567)) (lf 3547567))) (node (node (node (lf 11074183301) (lf 878307490117713936) (lf 11074183301) (lf 11074183301)) (node (lf 909355) (lf 954855485616750620) (lf 909355) (lf 909355)) (node (lf 5436416017) (lf 116010825252920) (lf 5436416017) (lf 5436416017)) (node (lf 140203773485263) (lf 134151156957244) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 2080497671) (lf 878307492533633076) (lf 2080497671) (lf 2080497671)) (node (lf 101716973740197) (lf 9371810767442782191646) (lf 101716973740197) (lf 101716973740197)) (node (lf 9076798002143725928598) (lf 8560054936911655288840) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 66528306077753) (lf 114360350015526) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 10671546503) (lf 8855193839290336739344) (lf 10671546503) (lf 10671546503)) (node (lf 68723570810909) (lf 8265096213702441074752) (lf 68723570810909) (lf 68723570810909)) (node (lf 12986944728738600517712) (lf 855760899175579660) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3260685) (lf 130857453863016) (lf 3260685) (lf 3260685))) (node (node (lf 6641602578041397330052) (lf 116559775957036) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 44535120437257) (lf 950357387439915022) (lf 44535120437257) (lf 44535120437257)) (node (lf 66528037642313) (lf 8560027921910960783380) (lf 66528037642313) (lf 66528037642313)) (lf 3457359))) (node (node (node (lf 13356032135) (lf 13087703092) (lf 13356032135) (lf 13356032135)) (node (lf 532525) (lf 1144013269854748700) (lf 532525) (lf 532525)) (node (lf 132506252353681) (lf 1071979319612260414) (lf 132506252353681) (lf 132506252353681)) (node (lf 16175145169) (lf 6272640672762163413028) (lf 16175145169) (lf 16175145169))) (node (node (lf 9346855575561) (lf 927851487487967304) (lf 9346855575561) (lf 9346855575561)) (node (lf 4228325415) (lf 9371873823335123632168) (lf 4228325415) (lf 4228325415)) (node (lf 1007709) (lf 130851011411976) (lf 1007709) (lf 1007709)) (node (lf 9187586568371679461560) (lf 127554758180906) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 10478164998020038557708) (lf 8265069165716397735952) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 8523341855) (lf 9371954909019137376334) (lf 8523341855) (lf 8523341855)) (node (lf 1892581) (lf 130851279847436) (lf 1892581) (lf 1892581)) (lf 3473695)) (node (node (lf 3825541159) (lf 113262583201856) (lf 3825541159) (lf 3825541159)) (node (lf 128107132035209) (lf 950363984912433172) (lf 128107132035209) (lf 128107132035209)) (node (lf 132506789388457) (lf 936830091722719252) (lf 132506789388457) (lf 132506789388457)) (lf 3408225)))) (node (node (node (node (lf 1597573) (lf 3252619) (lf 1597573) (lf 1597573)) (node (lf 828755251310133384) (lf 123159530176596) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 61028197523471) (lf 1004396186398179364) (lf 61028197523471) (lf 61028197523471)) (node (lf 16040943787) (lf 1044925284241702948) (lf 16040943787) (lf 16040943787))) (node (node (lf 10403029131) (lf 107212987154460) (lf 10403029131) (lf 10403029131)) (node (lf 1466419) (lf 1144030862041055260) (lf 1466419) (lf 1466419)) (node (lf 134704470204565) (lf 8559919828922833928200) (lf 134704470204565) (lf 134704470204565)) (node (lf 134706483601589) (lf 101166076067876) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 936828446616682632) (lf 105562780467216) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 106115288703145) (lf 7379562419573154644020) (lf 106115288703145) (lf 106115288703145)) (node (lf 2056395) (lf 1098966279404814348) (lf 2056395) (lf 2056395)) (node (lf 14020088513050675216444) (lf 134152767569976) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 123708011454623) (lf 17046683676) (lf 123708011454623) (lf 123708011454623)) (node (lf 581699) (lf 1098994316682887176) (lf 581699) (lf 581699)) (node (lf 6778560549) (lf 828740400788733966) (lf 6778560549) (lf 6778560549)) (lf 3522871))) (node (node (node (lf 2483134469) (lf 3539325) (lf 2483134469) (lf 2483134469)) (node (lf 4094009381) (lf 774706000279355420) (lf 4094009381) (lf 4094009381)) (node (lf 1712209) (lf 1004407181648838694) (lf 1712209) (lf 1712209)) (node (lf 1957999) (lf 1044928582776586282) (lf 1957999) (lf 1957999))) (node (node (lf 95117487743109) (lf 927831144039825438) (lf 95117487743109) (lf 95117487743109)) (node (lf 64324987412501) (lf 9150359766565317345310) (lf 64324987412501) (lf 64324987412501)) (node (lf 1827033) (lf 6272631650169745866760) (lf 1827033) (lf 1827033)) (node (lf 9298276040562678857908) (lf 7010591501604692099110) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 10182981059645083369476) (lf 1080943082922541072) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 137451705614490) (lf 9150666023434607001652) (lf 137451705614490) (lf 137451705614490)) (node (lf 16980386013) (lf 6789167508031340363788) (lf 16980386013) (lf 16980386013)) (node (lf 1148555359906676926) (lf 114361960628286) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 88253503491431971867082756) (lf 109962437656616) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 5302198343) (lf 1071972719187050508) (lf 5302198343) (lf 5302198343)) (node (lf 16040927463) (lf 738678309751390228) (lf 16040927463) (lf 16040927463)) (lf 3375433))) (node (node (node (lf 1105927) (lf 1144021517400522768) (lf 1105927) (lf 1105927)) (node (lf 516111) (lf 1134999473395925020) (lf 516111) (lf 516111)) (node (lf 62128917192777) (lf 1098994319904112696) (lf 62128917192777) (lf 62128917192777)) (node (lf 1080995317913796814) (lf 936856485370658884) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 87420906365063) (lf 1116991674574110772) (lf 87420906365063) (lf 87420906365063)) (node (lf 134702322573477) (lf 9371900839435329765406) (lf 134702322573477) (lf 134702322573477)) (node (lf 8120901717) (lf 101164197019656) (lf 8120901717) (lf 8120901717)) (node (lf 113643491687329514818043960) (lf 882798990016872490) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 2080595987) (lf 7084360451406527102992) (lf 2080595987) (lf 2080595987)) (node (lf 11658900736126696652828) (lf 9371900858127027437632) (lf 11658900736126696652828) (lf 11658900736126696652828)) (node (lf 1585320401457315920) (lf 1071933684510588940) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3457297)) (node (node (lf 8412526040113556504708) (lf 138550008840236) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 99135164195684672269221896) (lf 1004407180038225934) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 108807751488355205487820840) (lf 7674593213570546450452) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3391829))) (node (node (node (lf 79791760605864921497911300) (lf 13826023502) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 335889) (lf 1116998268757737500) (lf 335889) (lf 335889)) (node (lf 1080987069898670224) (lf 14161576004) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 16846332147) (lf 8560036937906308562980) (lf 16846332147) (lf 16846332147))) (node (node (lf 1140957193) (lf 1135017070347386952) (lf 1140957193) (lf 1140957193)) (node (lf 11437260579666500304918) (lf 9150593959243499175976) (lf 11437260579666500304918) (lf 11437260579666500304918)) (node (lf 679963) (lf 639588116927201292) (lf 679963) (lf 679963)) (node (lf 8523849851) (lf 9002839868166017318962) (lf 8523849851) (lf 8523849851))) (node (node (lf 10551960982613777399822) (lf 8855446040869469945872) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 140200686117023) (lf 9298276029010826690656) (lf 140200686117023) (lf 140200686117023)) (node (lf 1876131) (lf 7010429358823966933006) (lf 1876131) (lf 1876131)) (lf 3227941)) (node (node (lf 2751766537) (lf 136352327729216) (lf 2751766537) (lf 2751766537)) (node (lf 8560226109437932765320) (lf 14161182740) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 136905372803241) (lf 9932603412) (lf 136905372803241) (lf 136905372803241)) (lf 3514795)))) (node (node (node (node (lf 1597575) (lf 3449251) (lf 1597575) (lf 1597575)) (node (lf 1044936279962468488) (lf 139652204838996) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 100949364644900102929432590) (lf 1004410480049553444) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16175161517) (lf 801732003874881574) (lf 16175161517) (lf 16175161517))) (node (node (lf 13624270987) (lf 113254932439068) (lf 13624270987) (lf 13624270987)) (node (lf 16308920467) (lf 1144037459110920220) (lf 16308920467) (lf 16308920467)) (node (lf 9002984002601856041108) (lf 6051198663690790535176) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 136905641205973) (lf 1098968476816998436) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 3422724115) (lf 123154966773776) (lf 3422724115) (lf 3422724115)) (node (lf 105565532881064) (lf 9298023803242437673012) (lf 105565532881064) (lf 105565532881064)) (node (lf 1810525) (lf 6789140486433576091660) (lf 1810525) (lf 1810525)) (node (lf 16980549853) (lf 936856480001851452) (lf 16980549853) (lf 16980549853))) (node (node (lf 123158188531870) (lf 105563719991326) (lf 123158188531870) (lf 123158188531870)) (node (lf 1613893) (lf 950340894631034892) (lf 1613893) (lf 1613893)) (node (lf 15638241445) (lf 882783596854083598) (lf 15638241445) (lf 15638241445)) (lf 3277117))) (node (node (node (lf 4630814725) (lf 3441023) (lf 4630814725) (lf 4630814725)) (node (lf 95119232770189) (lf 1008893184392282140) (lf 95119232770189) (lf 95119232770189)) (node (lf 5436465169) (lf 14161330214) (lf 5436465169) (lf 5436465169)) (node (lf 8523735147) (lf 101165807665208) (lf 8523735147) (lf 8523735147))) (node (node (lf 94567664820362) (lf 1134996726899245086) (lf 94567664820362) (lf 94567664820362)) (node (lf 31339638464533) (lf 9371756724247253647390) (lf 31339638464533) (lf 31339638464533)) (node (lf 1728711) (lf 90169080578056) (lf 1728711) (lf 1728711)) (node (lf 1040503) (lf 882796790993616934) (lf 1040503) (lf 1040503))) (node (node (lf 116558232961156) (lf 6346391609265000529936) (lf 116558232961156) (lf 116558232961156)) (node (lf 35738221977645) (lf 7600959383852160712768) (lf 35738221977645) (lf 35738221977645)) (node (lf 778319) (lf 9002776796880513089548) (lf 778319) (lf 778319)) (node (lf 3326211) (lf 8781587035567761784900) (lf 3326211) (lf 3326211))) (node (node (lf 88255274414894044026257412) (lf 131952670539816) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 13490512007) (lf 14966423564) (lf 13490512007) (lf 13490512007)) (node (lf 16577847527) (lf 87970862825492) (lf 16577847527) (lf 16577847527)) (lf 3375437))) (node (node (node (lf 9597689991) (lf 13087522846) (lf 9597689991) (lf 9597689991)) (node (lf 2886000655) (lf 954857684640038940) (lf 2886000655) (lf 2886000655)) (node (lf 132505178595529) (lf 116011630624828) (lf 132505178595529) (lf 132505178595529)) (node (lf 1974385) (lf 1098992669026058320) (lf 1974385) (lf 1974385))) (node (node (lf 113810124955783) (lf 900827140743299136) (lf 113810124955783) (lf 113810124955783)) (node (lf 134702322458773) (lf 9371954882630858309662) (lf 134702322458773) (lf 134702322458773)) (node (lf 15101272277) (lf 9127297032) (lf 15101272277) (lf 15101272277)) (node (lf 136905775554745) (lf 1098971775351881770) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 1302683) (lf 9297969740255699828752) (lf 1302683) (lf 1302683)) (node (lf 532543) (lf 8265069196502723313736) (lf 532543) (lf 532543)) (node (lf 123709622460577) (lf 104463000387596) (lf 123709622460577) (lf 123709622460577)) (lf 3391773)) (node (node (lf 126455112851618) (lf 113261777895476) (lf 126455112851618) (lf 126455112851618)) (node (lf 128107132035271) (lf 1071979316391034894) (lf 128107132035271) (lf 128107132035271)) (node (lf 136905372803303) (lf 801722101559345172) (lf 136905372803303) (lf 136905372803303)) (lf 3539285))) (node (node (node (lf 92918464454789) (lf 15033983072) (lf 92918464454789) (lf 92918464454789)) (node (lf 925713) (lf 954873077803057180) (lf 925713) (lf 925713)) (node (lf 1745107) (lf 15570985064) (lf 1745107) (lf 1745107)) (node (lf 9224480056519836713138) (lf 7231889378995314442276) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10035389073414974177288) (lf 1144030866671910996) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 11437512784544570589206) (lf 9298275998224501112872) (lf 11437512784544570589206) (lf 11437512784544570589206)) (node (lf 104576584825608356753915930) (lf 6051198665889813790732) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 16980599027) (lf 127555295051826) (lf 16980599027) (lf 16980599027))) (node (node (lf 105014166282395) (lf 10603446300) (lf 105014166282395) (lf 105014166282395)) (node (lf 4362592317) (lf 1004379691844468744) (lf 4362592317) (lf 4362592317)) (node (lf 1990891) (lf 87970460172302) (lf 1990891) (lf 1990891)) (lf 3211569)) (node (node (lf 7046897705) (lf 116561655005256) (lf 7046897705) (lf 7046897705)) (node (lf 1663051) (lf 122606956314666) (lf 1663051) (lf 1663051)) (node (lf 9150666052579048063144) (lf 107762072190996) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3342691)))) (node (node (node (node (lf 1335443) (lf 3187075) (lf 1335443) (lf 1335443)) (node (lf 15772000427) (lf 139653010145376) (lf 15772000427) (lf 15772000427)) (node (lf 131405666967695) (lf 1071972720797663268) (lf 131405666967695) (lf 131405666967695)) (node (lf 16980517037) (lf 1044926383753330726) (lf 16980517037) (lf 16980517037))) (node (node (lf 1155085) (lf 131954482479132) (lf 1155085) (lf 1155085)) (node (lf 31339638579237) (lf 1144052852273938460) (lf 31339638579237) (lf 31339638579237)) (node (lf 729111) (lf 765699906710355976) (lf 729111) (lf 729111)) (node (lf 139104664461493) (lf 8560226089090658467876) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 12013707411) (lf 139647641436176) (lf 12013707411) (lf 12013707411)) (node (lf 12819259563) (lf 8855337974269622157364) (lf 12819259563) (lf 12819259563)) (node (lf 6510321693) (lf 8560027917512914272268) (lf 6510321693) (lf 6510321693)) (node (lf 14093884496544902398014) (lf 13959299132) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 319523) (lf 123155906297886) (lf 319523) (lf 319523)) (node (lf 117111478853765) (lf 1004392886252634124) (lf 117111478853765) (lf 117111478853765)) (node (lf 16443547845) (lf 8781505941087655018510) (lf 16443547845) (lf 16443547845)) (lf 3408193))) (node (node (node (lf 13221568645) (lf 13087408144) (lf 13221568645) (lf 13221568645)) (node (lf 95119165653132) (lf 1144001175226662940) (lf 95119165653132) (lf 95119165653132)) (node (lf 62128917192783) (lf 14161362986) (lf 62128917192783) (lf 62128917192783)) (node (lf 132507192090831) (lf 104464342564924) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 2080514063) (lf 1008913530189774888) (lf 2080514063) (lf 2080514063)) (node (lf 64325524299813) (lf 8265006123018195828766) (lf 64325524299813) (lf 64325524299813)) (node (lf 2023647) (lf 91268592222216) (lf 2023647) (lf 2023647)) (node (lf 17114783987) (lf 8781505954281794551846) (lf 17114783987) (lf 17114783987))) (node (node (lf 116560313360516) (lf 9297870661063897497616) (lf 116560313360516) (lf 116560313360516)) (node (lf 68723839311917) (lf 8265069192104676802624) (lf 68723839311917) (lf 68723839311917)) (node (lf 1827023) (lf 7231952416195958210572) (lf 1827023) (lf 1827023)) (node (lf 3293449) (lf 134153572876356) (lf 3293449) (lf 3293449))) (node (node (lf 99517145063557) (lf 98967589650476) (lf 99517145063557) (lf 99517145063557)) (node (lf 1646665) (lf 1004392886386851854) (lf 1646665) (lf 1646665)) (node (lf 15503777959) (lf 6567779561946705330196) (lf 15503777959) (lf 15503777959)) (lf 3539277))) (node (node (node (lf 10134610055) (lf 11544059948) (lf 10134610055) (lf 10134610055)) (node (lf 4228177935) (lf 864790088797028380) (lf 4228177935) (lf 4228177935)) (node (lf 132505178595473) (lf 1728572) (lf 132505178595473) (lf 132505178595473)) (node (lf 1657386792662138960) (lf 15570567272) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 927828394321764490) (lf 1080971125838446656) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 9002839869819446395028) (lf 7822284270745919422504) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 16711950553) (lf 7674728314962298044424) (lf 16711950553) (lf 16711950553)) (node (lf 136904835801273) (lf 8560172049193664806954) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 10478020865789331144716) (lf 8855301925681393827856) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 8523358271) (lf 8855392028460266979400) (lf 8523358271) (lf 8523358271)) (node (lf 1013431976714698912) (lf 8781587004781436207116) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3522845)) (node (node (lf 1384489) (lf 136351522422836) (lf 1384489) (lf 1384489)) (node (lf 114912455598217) (lf 1004392886789505044) (lf 114912455598217) (lf 114912455598217)) (node (lf 136904835915945) (lf 7010591491709087449108) (lf 136904835915945) (lf 136904835915945)) (lf 3539287))) (node (node (node (lf 756683911430455428) (lf 16644333688) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 4362444817) (lf 1144024264971190300) (lf 4362444817) (lf 4362444817)) (node (lf 1744981) (lf 16376291444) (lf 1744981) (lf 1744981)) (node (lf 66528305913909) (lf 6789203550022498926628) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 88520417992841) (lf 1144037463741677664) (lf 88520417992841) (lf 88520417992841)) (node (lf 3825639465) (lf 7600959372857044434988) (lf 3825639465) (lf 3825639465)) (node (lf 2056413) (lf 81373255860236) (lf 2056413) (lf 2056413)) (node (lf 17114816747) (lf 1071957873766400056) (lf 17114816747) (lf 17114816747))) (node (node (lf 105014032031895) (lf 12885426204) (lf 105014032031895) (lf 105014032031895)) (node (lf 106115691389089) (lf 950349690455752712) (lf 106115691389089) (lf 106115691389089)) (node (lf 1990819) (lf 6272631653468280750094) (lf 1990819) (lf 1990819)) (lf 3162419)) (node (node (lf 128104447402149) (lf 138551887888456) (lf 128104447402149) (lf 128104447402149)) (node (lf 1053955576127045770) (lf 122609506451536) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 9150666052578913616040) (lf 134150351650836) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3309929))))))
set_option maxRecDepth 524288 in
private def p35051 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x42960518406a1471bd439650a18d4214c438c509f86ae0df284ec14d213314ec84c509b81463442835c53b06ce41aa84cc51f0a961f944198761212f0d8c7ab50958cfa1b32849c36d070d4246269851f0a95423e38f90370a954236233855ea1170c7471e411985e20bdc08c8290a113150c1b88f5ea10f1354842c5c70da1407e29c8369203d151e268844f0a8d420e23d8514a10316d42fc507f88be10aa83ec6ef205141de29c86b720ed41ee25a9048a0f3165c0e450498a864122835c6ef20d63d5a824c36b1ebd125629884948fdb1e743d188330fde1d843f6904902d93f3623b8fcc8ed71e9c3b5507786ca1c7a83ac5130e3141ce15f8e86a0e31d94179906f902e1e2a836c6bd0d72160a835c32d20513fa67f4816ca0d31bbc1a09020a0cf14bc832c6fb0e3140861ad90212059418e3228424a0c315041b781830a261cb281fd03f0ec11bfe20f864e8dfb1bfc37e8582a0bf010409a905d803202e282dc47b0dfa19da82cc5410e020dc4399505781a6109a82ac4770929414e28e88230e2138e61bd8e38a0a311dc248504f8fde1fb27d9c6030cc23eca1dbc5251fc5021e0a383b7098d02160428007010d413629787189ff3178c7fc46eb8b5e1644375504b8a7602fc0b85049893e152a823c6890d32160a822c6bb0a821a1434886f520893ffe23a8ffea08b1cac821c63d0c82160a820c5351eb61f9441987611ead402e29c900aa07f20cc3f2500b8a961f9441987611062402a80ec5392039409629e90248f1f1e9c3c7503d9eb60df481dc7ed0fde1e8a81cc4e10bda1ba2806d00d0f9d40de3f29035906620c2819c6ef1eb61f944198831205140c61a08fe4a05f1bbc816c5390d6e0d6c38f502b82ae150c7af832f028a0a62814c5390d6e0d9c38f50278bda19a2812c4db0a5a1572811c71f204320c4419879d06f9407e3198720a03b14747f2900f104a127441387e70a95406e35b835b201d406635b900ea00314f4800501787660fca80ac827104920a641487d1090d404e3e787b1904e1ec23e8c8170fa1404623a84cb090e17547ad500f8a721bbc7f2871f104a40364138834a01705b4254871ea0131d8441987e50a95401e38086bb200b15041b6872ca0071f3c4138762a003137c7f94fff890e1f4440b875902c53ff62d7872a9ff71c3c2a58f6f9ede20927fcc6bb0a82175c2c186ff0c7a1caa7fbc4f50e1d3fd634286910b051da63f787688eaf209c3ab4ff38a5e15727f8c4c50dc93fbe3668fed8fda1fbc40d4feb86b23d8c7f4c37d0ec220cc3ce4fe78a821aec3964fe58dde1c3a7f1c14d1ec6058c7f0c76110661d52316c53d0c593f7e34d8fdd89b61b920d9c03703653f6e0488de89fb316fc2de84c69faf183c3264fd59f8619c4010858283b7069c2df81da816302440584fd38b2217da7dcc5930bed3ece2c886269f5b3eb43b640bb8b6a3ee205bc0b7001202ea3b7cfb30edd3e6e2dd860f1f3607727e8c59f0d4d3e1606c805f098d200e25884b31f091e5e40187969f9f16bc3264fcd8a5a12527e5c4e10be61b9a7e4c09504413f1e7a980b89f8b001c06c4fc383560b2c33882988f531f8c3d4439b876a0fca1c6c38d09020e6a7e0c19d0b1a0afc0d84fbf811203a40554fbd89b2131a7becf7d0bf11bae33085f883b7019c0ed460d80921832371c6e309661baa3fec80f0ff93eee0ad815900453ee603081dc8e8720843a14fb78aee19327dac159065d3ece40787949f63169432c85ce8eff207c3bf43ab87220eaa3a9c067098d1cd62d785f6825f1cd43a9812e9f5f01840ec4fad90421dda7d5c1a50096168c0e644238726018c21185b907793ea63118fa78c0a181c28a4fa5834a168433881cf00160a627d1c007001207642b882209f4318241104f9f8722012c2d183a687530e4402585a307513e7630486269f37004411047498fc61d227ccc1a50096168c0e54f978902271a7cac80f0edd37a630782208c5b14b426b855a8c5318a42b4862c92e720cc3b040e189561d9440b87da81bf037c00880e092cb19c416786aa92c7258c2238445086225a24b1c97312ca10d44b14973889a10dc5ac496d92aa25b434089729b8f37a46e382c11d2937a615f82c31bd13e4e10b820f0b2e17d27c8c09b0a293e3e33885930d493e362c186430c4d3e2e30183950b0619241ff4f898b763e1e30186549f0b14f42ab872b0a1e10923dac8090f693e0e29e84dd08c6156a2ffc9991342171c4d145fd8bfe159c2fe4f818a7a11dc26b84c6996b07ac0f08cb49eff14f426f855c9edb14fc7b64f7d87c20f4c2634f7b8c1e193a308c61104413de619987058e0a1c0c2c14f779ece06240aac15500450fd61da83b703b90fbe1fa84b107dd18361c8848f0b3e0eaa305c60d0c1614522eac7e70ba7209c3e745638baa158c2e94f758fa2205c3ac4f738a3e05842a48f718eae3dbe41387e68f930fe420247398e721f22251c4a909461c7a7b6c3b308553dae1d9853d08aa109a329c7010e5d194632985710ca13da638f832d8ed21fbc41d432b865a144c1954f67828a054c0c44f658b2617d27b1c53b029a3d727b0c6190c42160a7afc15703053d761ac8f569eb714d426585190a953d664f782fd13bd3d5e0a1816c9eab146c22584049ea7023c04985149ea3047c14c4f4f833a06ca7a6c0410165) (ReplayFast.packedGroup 6 0x12c2d181cea2e33fb42a7516f894a0f328b6c6f50e55450e8a1872aa2d70fe4208516989821b9a8b3c4db0dc6414482a85e922cb01241d351638d261b8a8b0c63306ca1c8a8aac631082144f6377901ea1d716541d150e9838206fc1d550df9f1619a2848c3b307d541fe296855ca0c700fc818c59b074d404601d803f09253ffe02e84c69fab1a6c8284fa3886a3e6e20184110f821eda7c6c53722a9124623b84909f17180c7c64f778a4a3ffa3f6c5350fd93dce0498f8a996b150c7bb48278a6a3dca410c6b721d1207e28c9010902f0c1486f481583563f52407c2c12279202622b9062900309e487547f58a7e41fa0d9c58f03651fce29590308fdf14d484840878a86021a3f1c1a91f351f860f48cb48fbf06a47d1416f8a7605ba2a7c5350a9d0a460d18290836306740d841b7833a06da209c5370825121e23a8486890711d4241448988ea12222a6c5350a991c7e29c871e82e714ec0b9416b8a7605aa0b8c53b02e11c8629c87208e3b14e438e47258a721c9220cc5370831105e29b8416882314dc20844158a6e10520dac19d036906be0ce81ae8e6f1fbc39b475d8fde1d7239ec80f0e791f6e41087da8f2720843c9476d90421db23ddc8090f751d3e404874e8f5b205c3d647b9902e205227bc82709ed1e6e41387b887631e6c1d847dd8f3620023d5c79b0f551cfe3f1873e8acb207c3f985648fb71fd42b244f78fc213da255c7df09551eb63ed84aa8e6f1f7425543b18f5a0ec2002c7370009151e29a8546a2bf050c0b6c53b02d9152629a8548a2bb0b2c338812105311c8e29c87229ebb14ec7ae4ffd8a823ff28adc19121793fce2a08ff28177069c05d4fc983523f227d7c1a71f5d3f6e0d48fda92cb16844b24fa5859e3e921fac1a707e945662dd8f7a8c2306a430846538a82194a0e7c1a5039d07360d281cc87470e441d1467788f619da092c47d024907260d281c8839706940e541c7834a071a0eec1a703b9157e29e855e8abb14f42ae455b8a7a156a2acc53d0ab107660d381d883af069c0eb41d5834e075224cc4770931124e23b8492892f11dc24b43ff872a0ffa1d2c39107490e9e1c883a6884f14fc21345618a7a15821dec393077908860d48220885314fc21444258a7e1092215c53f085510b629f842c8e671504399472b8a821caa397c5410e5d0a660d582989ea306ac7a841878a86061a0c0c54303013d7e2a18f5e8307150c0c141858a860612396c5410e591cc62a08730a2af1bd47f3505b8d7e416a7b3c5431ecd06262a18188a2ab05ac2798412a2a70ecc22c83f2a2a30fe4201514f89c245362f686e0a29742cc3665149807201fa8a3c1d11975451608580849ffb1b047fe51438d3a1a2c82151418c2a42c289fc53f0766131a89ec2bb05863a22414c681105144ee29e84e108c2158289cc82d0f7b1fbc3de482988ea14ac1a388288f9f19e437147b1875e1f241e787b10f71152e26685350a961f9c41387cf216d20a6387812d105144de85d86cea26b172487a40cf8196033c01151338a6a152a898c14d212d44be183912d8d6a1b32895c14d20d5431e35986ef0a560d1c33e90c70e1d44a61b2908ea0f3069483c51278d2a1b921ecc3d90109449637c86f70b051ece40b87b2a2471984371511f8b063fd435c86e08f4f186c88f475f8f4e1d7a890c52f2119447e30a8582a23b14bc855511b8b8619a2419c6d1102220c6419853910621c7a88cc53d1fe5445e186837ca22b3fb4368500ba016127c24e8f68a11b14f40c6908ca0af150c1d9845920ad1ebe3e087ae890b11d4242511381460592248c491073a189a888c53d0aba1564887c46703251e2e3b288170f16435a886c6032161442e1cc8f3aa21314a48665107824e125626d8494a20b069416d4fff825a3ffa804c51f029a4022881c6610dc1440635d86e4a01314ec8048f5ca1ff04b40b150f785b643dc16e50fd855e0aa40b147618fca20cc3b08f629bd306a46f450fb8b22160a7abc53b06ce3d5a87cc475024e121a87bc047039543d635a83070da143be28f814d0a7643bc879c7e521e320cc3b090978a76425a877c4d30a95418e1d990628fab1fbc3ea47518f4e1d423e0c8330f8143b637d86950e3143ae143828512953e860d48fa0a1d30d9486b50e7a06a2012872c4f509ce058a24ac4770929438e24f849d05ed438623a84cf025a19fc2928486a1bf0d6c1be50cb8a6a424481d90ca900f20244034ff1896a3fc286ec6bd0bae1b8286dc4c70dc217b41de50d98b921b423c1c78313811fde72683771c91125634984948f0709b44d441198aca04643fb879b0f05435e0e882f6a1ab115c7b64fe98a763fa2863c6cd104b431c4124f698a723da2869d0bb0d99408e29c9022a1a319e438c4ffb8dde3fea867c1330262008a7fdc3470cfa3fea866c0a302c13fbe2698f5b0cfe3fba865c30b21930ce41be508f8a6a1474377908ea18f209c40950c58eba1fbc4164f699ed205b2851c5412145430e27f8501065d430623a867b090d42fe20f80dea17b14f484650bb8ba6204a85cc6b3201d3fee29a84d30a3a3fea85bc4750732120a85ac03901691e1e4198786a16740d440847d990661f6425550b18d7e1b042c150af89ea40a2856c6790d9942ae29e846109ba15623d2c7a70f4942a641c87c790121f1a853c67920c9)) (q (ReplayFast.packedGroup 6 0x4e609f800b02714b2e7c58424a59325cc94052c7890e174c3f3844b0a914aae32492ab139244a44e752c58cf61b32961c4e10bda0faa955c649138227244e789d1200e273433d8f5b0fd21ee41b686b50d9a4a8617d8382a52b3fe437151a38b6a07723fcc56507821fe42e8440d881a271a228c6f506da4a54832440d938210344bd818f132611444e8919ba5021da441d83670d6e45fa852c4cd233511460c790a513260644431885f215e273435a84cf0a4a11444df812d0cfe0c0490444518d6a1bd40a6890b0a5e1c6433c869f2346270c22885c70d92204440c8973100e457c32f83550c5e1cba8d1c90b0cae13742ac80b70c4e11540518603138a18d46b3500382da400c24350af89be4aaa852c6570c5110364e3840d0c9225ec4e090af139227347ad86b50fce1fa42e987b921c226fc85290d986d60e0a857c9c91eb61f944b991311325429617d830f21b140ce34a86e2881b2704206897b0c9240cc0c589c90a4a195c7ad87e70ba642bc2438127025a26fc34a831105c6167485250af8cae19e448590a50b3a164405b86e301460c446a98d23057e26fa852c6fb02ae0dac7ce8330a06727244c98f5b0fca40d44b990af25421aec4e8440d92f6103481989c7138227244e78f5b0fce40543cd8525132627340c5867b1216114c38584f1214940ce32489c11392273c803912913a120a63778828881b19244bd8169032a40cc4e384750a4a27244e789cd0cf6468c7ad83970fca1f9c3f4879b0ba640543dc848712e6053429d81430d6a44bc0b587d90d9226a42e185c7138601f41f7842f08b22714206840702ba1c4a819c9c71382272481989cea24713f42ac50458dea411435d91570e560dfc89152c1a3a61f9295fc03f07554af61ca8514a5770c3c10b52b986aa0e0a95bcfed1eb54ad633c90b6a0970da4825466f8cde19c419752b38a321522958c64508494abe81f8f5aa55b0cb439152ab8dea1aec8ab872b06fe440437486910d0a16bc94651298d6e44a2819d033200e2742954c3991e2d41de3779076a54f13140c452a58b5e164c2c152a386c6412a950d0af13a20db485150d9a1b226a294fc6130136088294ec78d20de1da494dc837215d4a662ce92978086073a1d8c5e10bd6160a002c3b100094a562cc90a32527443439752918b321aaa947c599251b180c2c1528b8e020cba90fc0c1243e1052944c5f30dd14a1e06080f6a50b03040b54649938e132c4e446478c92191c2c152838e561cb4317835524e349c420b5281829a3d5a93fc14d02d949f61de84c6a4f704b46f75279818246d293bc4832332102a93ac5210f92466424147bd8f7a20ea939c483217742ec36452718f961dac0b7526f8d521a04096926d868e37b2935c75512e61f04934d22502d5499e29790eca4cb0e646ac5263817e05ba930c5730d4d497e2cf83a2a4bb17c423083f28faf1f5c3af90cca4b71dac40e52599036495e8279132a4ab19bc35352538c360e9a928c7b90d99493e1d98424a25b0c04896524d89e2101a0b1c14d02c5492e827854ca283186c8a05249808a0e92923c3af22d5491628c84cb08860e64405524381a2008a920c06103b948fe2e690f4a47b030c209523b8d761ba291cc0fb084d48de81f8548a46b1bd4919c6bb0e5548c61cc8484a45f028c6ac522d8d6e4642915c5e90b0548a62d183aa9fdf1ad47f7522785b23e3c17147eb8f8e1faa912c4a70825488e219916aa443050c8d0521f89e605aa90ec3b308dd486e3018626a0ff135c83f521980b6084290bc4dd08c2158290ac3970cf24142909c4d7223148463ab8160a41f17bc371520d8f8e20e4391520b8b5e193a904d0d3090d481e02283a6a40b19d47a85203882242a438e5201a02208628ffc08d016947f62628182a3f717bc18986e2a3f300fc04051f7818603da8fac40723e71eec3ad51f18be617a41d351ef80ae02028ecc6ef0d6647628f6c37123c947ae04091e9802604d28f3c69b06261b928f2c7010e59478e396872b06aa18bc0b8841523c31f1c3b351df8df6145287cc67921f14776377871ca3b712a436651d98c621c728ebc52f0ab14756870867f21a5474e4b99035215f42bc7ab51d18b06473e1fd863f084947363e38414a3971bbc359871c86530ca428a51c9817e0da40b8832d0e3d471e01d8080a38b40d41b2871ea387006409a51c18ae61a92809d013090537a604a8de89f1b1d943e28f8ca37f1acc38f51bd8c761c8a305c60b08420ffa8ddc3b3084d46e686e91250e3146de359908ea36b0ebc20947db8fb61fea8d9c03f074946c62618426a35f01f42f8811502260fbc02291ad811a02e28d5c83b0ed205c28d4c4df0ab1469e0ee8212a34b055c0c451a38a3219ec7ad85d50905468628f9133029a1f944b9816aa33f01f427085f322a546768548410a3370e64242840323331eec3e95197882e42a4390480b890a174c3f385488e73104432f8739101546560a28022a3271acc8c8c6ef0e3d463e0ab8180a2d313842f9916907e146362cf83a68d5f14bc2af46a98d5e15ac354518b89be15827d6cf4f1f5a0a328c4c4f30825461e2a485d5090d04960a28124a30b16ec0ee518389323e7c17151818dea1cba8bfc6330e4545f626e8558a2f716541d35179812202e28b7d16f0d9145de29684d70ab145d61fc8412a2e7) (q (ReplayFast.packedGroup 6 0x19f4354898f06ce3cd27abc6b525d626344c2898f0a5e133c7ab9064a5d719e433f93289eaf1bec2cc86ab0ce20cbc0a58f5724a349443b2525d87860c3c18a930b04c20dfc3c2818f25221aa44c689770cfa0d8c79a43c3861e0f0c4be474f89ba49721e1c2fb061e0c54985826106fe1e140c8818f13b226544868475099e1ad41e1874f254709dc4ee474f82864a8c29d87650ece1eb43a783ad25d6275c06083af13aa137492e806b014610dc07b52eb88b61914212850f0e5d0f0e0a1853b0d6a133c23a89e306ce4a043b2876b0f7241bc3d6883d05e60a3c97584cf218642ac4ea83af13ae116c36883c31e5d4bae4f189dd0da2196439152ab8c621c8a948c52f24d943360ac82988f0b277c0c8818f232a1e14297926d1316284c4d1891b0a4a053451492810ec61d5c866526da1461bd435f92910e311e168ca86a913161e145095195931604b45095137828e4652130c30f062a4c2c1309136a2ab11141fc83af22a944de50989df226e19e43409067144d44de4c589df142604b4292887f110244dc297911908a212d42648a292092121c95589a2a26f262c4ef8a13025a4c723c2ca270d0249b2130c261260a0c541878785226e267482484b522321aa49698a15068e391a789c4cf0a4a04b49754807942e28541b383471e251e164038261260a0c541878dad226e28443c289f70b8e4bcc297931720c94bce35492e9942a0d1c792478589ba44643c2513784c24c140968525099e36b417d92f2903311742af480784c24c149858315061e0bec90b8df91032424c4034df9899e13544fb48199b5a431c40c4dad8cf2419c969481982d22064297855f22b64b8433180df1b5a245450180c10c7635ea6d6d2ab21c120663548a15025a36ea403c6b5242e14ec50b8a01028611d4267867f0a4a04b487091370f9a1f641d783c3141a4b8422d852f0d5237e2130d30505f62614267867f0d6a098490b89810a424c4a130c2610282050c824897684c3262435a9305130a19fc2678315061e0bec403898f0d9a20444098787206a405440c8977209212d488c898d0a464ba47f286ef054e1c7438f826105e920661b3917e900f26244c2867f099e4c9c4bb88070b8e260426e91190ac21aa42318455120a260c06080df1b59201e35a86cf1032201c380836d0ca61cb431784b326321582994d06715194c9e8fe855d20c312cc25a9060a3fb140427f836f23fa4c961b7872ca63b1aa46dd5305861e4c144be531b86de12cc3965305a63614949829217099e0c3c17d89d50d6a0e6498e852f13c24c8e33d90d2a63b485c4ea83990a4a133c2af915b25c210bc48689d701460ebc3e483f90f621edc3e080eb08254c1698d8315061e4c14354931d13c14c86231807d09ba0fca98fc4dd08c6158298ec67b1cc94c1629792d5062a0c3c9824b219666171c5905137899e44dc2435305a0ca4c144ee89d50b8e397a98dc30f13b14c66217865ea62f4c1472f53158732394a989c39921a7434c24153118aee189a987c3ff0a2949de290839924ed4c366db82a51b5d4c2e18781388f0b1aa473242c5890e1e1416253099f2a1d12698c5f108ca0fba68acd15044a08c41178d309a2b4c2468a82331ce94c2611482271a314c1e08d8148a60b16442fa85730d554c0e02393018b42073a799c6331e650f9626983e4a1671c8c85986d0a5ff139c89952fd8e4640dc2a443e5899e283a1ebc3e507ae131a97dc5b30b62131a839c4cb099a27e277cc79b080d0d4e0d8876f06a53a8e7518ef920e63bd277cc2a9055a3a62751cea31df23c9297cc6b70c9319242a452f78b3a08f40e752f58cfe148490452f38d6a48224abc67f12ad4bc633e914b8dde452c38f52ef8d9a4bb67f68548a5d74824974867f13c14ba633d9208a5cf0cbc308832aa5cb002411052e3873249d2970c45b0abd4b7e11d8fa0988b309463082a518894b7627484e71ed13be61528ef8a5b7087c2c152d98f1e20f296bc4cf0cf6148c90447858faa1e1296ac4dd0ab94b4e33f867d14294b461e48e52a59f33ac0778c92a58f0ecc22b83f2827f04fc4e352b58bda0c4481c86e309821a641f99045a57e0faa206d1410e5904fe206897b1382149409f8191031e272c4c992c7139e411495a89d0a597028c1cc8d5aa56b44744e184cd0a5e14ec431885f0a4a11d40a192810d6e1d8c3b285d30f5a0eb41d789c508b6186c95a87190a1e1bdc96550458a5e063c4c981911216218c42f86f5208a273486892cea58f242c29292c7139a19ec967c6b5099e050c29d847525921d8c3b285d30f721eb424183ad072e0e644e184dd08c20fac2e185f10d9e0c1c4d452c982864a8a963c143029a14ec2928475200e2744377836725021adc3b187650ed213dc41d83f707f21c944e2862f08b610941d683b30f5a13344e152aba5921f32418c363017e368209fc97b081a2704955813f1395192641887e4827f192409f89c89ac3175c371413f827e27446b08679255e4a044c9818b12164b1c4df86fb06d6055c19782cb07054b1e292812d258d358609f89d10a4a3d6c3f287e712e61d5c3cd92811326062c48580b70896028c2058407073213cc1fc89c302c2271424084571ac104fe42f8863228204fa2eac5d521c14b3681f92b2827f1bd4851872b06de19144c989c5028610cc1fc80c923c5) (ReplayFast.packedGroup 6 0x59e2dd924082bf057c274816688a3112c2248918881704d4011839109250fde530933f061e0c544ef84d308a2265485689e10a3a47144f1836f07ee13fc28091fd264a1cbc0c584c50c5e44cc48681890fca112c05e87c11b5a275c32292a287ef11441878995238a278c1b78a61267e42b44f0851d062a277c35a84d310ce21940b082fb07ee27749b693130a921fa43dc86cd0cf2166c828870126350fde28e84d326ca1f9c3f4879b0f721b34843867913aa136482883970892100c20583f707f2275c82b890d014625f28e2c30f062a277c85689e10d6a1bbc9b991c50fc94dce18790ad13c2298499f851d062a277c9b8c4d3226542b60b0853114c24cfc187831513be134c17d897d0a3e42b4899536f882a13942a4536da6da1cbc39886c10df94db631e864121621bf4992536b8be24b1a9b4c36f019d4d9e28d93658892152206bc0d701aa008a9b1c04526bd4d860758d7ca6bf0234059535d8a3644ca9adc1a7034a084a9acc0470096124a9abc5750af2193a9aac56f001a15fc09a86a720a94d262b4864e963f077436085bb0e6511461878a61267e114428e8b1f09a644cc3f2897326aa425a228c30f13c211449a452dd82861ad4269836725ba45c29a4c1610a62050c58f86b514c24cfc269830f05f6278c1b390ad25ba44ca856c6b5215945c6960913288a30584298830f10ca219c2285143a2861c62856c7e920ca1ee4856508589a6113c8b89084a4233be43f34b238692059258fc30f062a277a58dc32b065e056c1104a61862a0c3c4ef9349031e0c3c4ca830f26aa058429684d72422049c82a867909260e5c9a4917703220c3c17d86b514c224344be92c90ec61d943cd87b91636275426a85c70d9d2c6e217845526ae275a532c1ab03520caa530c30f02c24d240c8852d09ae48440938493072e45dc21790970ec61e6c530892712a6116c4a8852922a129863b1879b02861ad42178a6514c2135427589dd08b6275a275c7670f8e1d9429d84ea94cb10bc855845514ca4d5c5914a61885e2c7c530845b16364d5e05185290f9148469a48191031e0c3c90844eb81820ebc3d684eb082548464ca890d12fa05349648763014614a49085355829a25f29a4d07f02c11ef61fc8631080e1ef438e4f5189ae14b49a386711ea24d229a9d12b13294d46338934f8b321a9a9a6c4d70a5a4d16828934520a94d2e0ab8194a6931a9c2cf8492a68f4154828811f268b012409a534389fe140419852ad86ce4ab4940534188ca17c41f95255a24a495299fc30f13b54cf67ec81dc9b3b10dc6ce4cb59ece4cec0c48cb50a220eec213533b8986051c213933987fa008a99bc42b0852130c99ac51103114cce30383fea66313641f94e2184963882997c5710be94cb602080450925467631d83af07f246743924f478b8e3d1a067c153019d450e37a914122854816198920506554cae2c88212819f033c0aac153030e06140a38154a65301dc0388022a5ef010c97b50058e02401298ec07d02254ade2e882618fba1dd20b0c30f062a4a440b0826105f6277c4ed89d913c20f9435a867b256e1b32948c16104c20c3c4ed89d912fa4a444ca9319829a43cc7ad5291861e0c540b089df04c2276c948897d13b20f94187831513be277417d9319262e243298cc6b50a32114c7ad87e70fd21e6c3dc86cd01464c62948c30f02c225f418a89df0d6a09844ed89d90a320f9417d9291121a3d6c3f387e90f361ee436680a308964c66403848108154a46187816112fa276413089db2522278c98b8995255f050c0a68367255e05b298bc18b07854c4e21784330886275c4ea8645261b17c4334530b86d6055c19752f382ae06127f7c973226138ce25a84c307e138161dd80d1084d0f0e1b5838682c30f0c0b092f305f63fba698c07d1a6136ce6d9930d05560a9c7034db39b6638cc15e8e0482c305844c253058d6e423a979c16125e5054e0a9814503054bce18a898aa5d71a0440f52e985520bca092c153024946561b58184a1e3051482443c382c209844c34161a32a05841e18261029a283c87090f10f994a461b686f50e5e18f439686bf062a0c3c936861f0a02430c1988299003208828cac3c30a3e09840b083e5029a43cc8994161862a0f0c9489195029a284c84b84cb0a3e1d8c4b987570ba61f940b0848508021522948c31504c2286a1e1c3150786268c1b5831504c2286c5099195100e246c413c18b070d201e26585250896028c2a488270fce13cc77c43c385f609841e183e50d6a0dac4cf899d0a3e19fc403525d8ba201bc904c73f0ffd46be23291aea3ab107c2374f5781223cd601c80b29e2710cc6d6c3f908291f5e14c832e8f0b04b46de43c384c20e1c35a83e505f60f0c507899d0a3e062c89989150fce1fa43ab879b0f721b3422580a3080e13cc41382c102c90f0e35a83e505f64752130d30b062a0c3c17d826106fe063c3c283c31e6a1f5c35a8d4713391f5e3c287d725221aa496992e90d6a3c4a6a3c4cf23a9201e09692088faf1e143eb87070cfa0d1c3548807025a37b23ebc6b5029a06441ba87d706ce4a043b187650ed6174c3dc883d21c228546d68d4714221c8c32c86ca9a8f245430f80b7027e028c1a18d468faf285c48f852521c204b43eb4f3587860bec1878315261609841bf8785031e49744bb8f570e0e)))) (q (q (ReplayFast.packedGroup 6 0x2f443338470a7230dd432c828d01ca4ea29c3c25318f931ae0858668987b4e1c04a93ab041d2e165fa8b77013e31ac0dc830f047e0e046138b85012a30f29c6d2dd145931ae2a0854318d62a9e1b28363154d4c261968724a24f14fc2a18aa1818602fc5504c678622449a604c37f181130f629f8543270e083c07f938c985f0efc2344bf5979e30225c2cb8517e9309e9d0939304212e161288b8497eb2f5c1278c66979f14f42a1819695cf18cc5734bc5a61202aa5e1c51f09a245c25d8c74901552e8e377900a972b0dcc1974b8584a609345e79387185d2e0e02d85bb03b12dde5bb853f0a862e0c07280eb27452e0e1118c2716ee0a6c9cf8029035e1db43bb9399170601ac29f85410a862e149c986512736195c109828d06ea2e541b98c6a972b15042a1835f06ba2a9a5c2cc2718f92e0e11f853f0a862e8c04680e301be018407d8bf504822fda5bbcc27273214fc2a18b77047e2e8c0468b9501c62e14030824117052e8e29f854117463e245d88bc504822f0a5d8c24527212e8e61e824517ad2e5629f854327492dde613823b17622ddc29f85410a863e245d1824b172a02549d353ad86ea0dca9d5c53f0a864e9e02b80e288e30f9c2384c27a74e08ec61353a98a7e150c9d14c27984e4e9a2d2c6590b4a1742613c53f0a86091c1268253184e2f14030808d01c54e9e9cc823f049a094c5d1938717294e9607c80dea747037c5ed53a18a7e15043308650a73f4e6461253938a7e15049c9539d849630329c9c60f27254e6e29f85410c1e16bc32a5399847a2eda9cbc6e90dca175c82352b389964aca9cac6b70996423a9c9c5bb0ca94e461258c26a71f1cf43bc538d80ae036a9c5c5bb1f5d4e2601781aea70f14fc2a19385812a018407142f185660adc74b42ef85e212a4177538380523d3a9c0c06700c2109a95bc5a50b124adc9be46ff8c0616ec33186fea6fb00bc7a7537b9f3e0e9c01f8218a6f30f7c7cf4dd5a6f2375415e8e7ea6f30a9c1528dc0a6ef18ec3905373875e10e4209535f898a461439552938ce20a62948c5730d0e3d92943c03901f24d7a5acc43308862d6293bc6030c4549b60808472a483136c298869320a148e632183b90849483621b9286a22b133493b510d8b2216643704fc589a210e42a44f1189a2153a77bc061163d3abe24d84a70a9240fc0b64eab8d6a173436744119d061c7424e84a50a921fac2084e83907220ec3e3904f0822126c2a44cb98c62455435b920c87c700fc2ca83e3074d2c6e304859d0472189a45fc237008602e240ac2392159102e4ef82ff137106c60e883651d5d03560d8853114ca03540078579003a15b41ba8387081602e409f93770442072c68a440b836214c453280d50a5e145c85186b122ae187c1c182fb2522220420588f904e222fa205c87d222a216a0d8ca6501aa003c010801d002e428c25986f50362428420541b18dea1c6440a8a6501aa06c443e481594ca03542bc856d21461b0437a861f163620541c141b1a2ae49b453280d521461bd438c81b10d821cbc32b937b26fe3f4c4408383002e076432b83910af215b435882fb102a0e1c3278cb903224a4c43b90851d0e3bdc0f888bc9973003c00b807f10b60d4c65c8e829aab14c41d54ccb801a006c05c4cad877e17d21a9c1f103d607e465640d58dea49042b4872f21461afc3608383199605841a9838709821314755871909fa14042978f612282193c6aa80d51e223f6c691cd231d3208c46a94d23845e08cc69140d5832a48e40c480d504413aae1c1816122ae1a7c18d4e959f8a02ca1a9c6c10d7e180c7b083529cf739ec76982251d2939ee113822f1cf5347e68f8e950462353268fc233045e347a665c6f50a6242848864cb9999607cc0f28cb899973aac0f18ccaa5271304259845907d52ba62408ae8a483428c37a9292a47302dc68a4f11870e345408492389d87002400c81369d77001c00981369d37134c22492ee9be3007400780b89aab0dd4433c13f070d06c637a872f0c060a3c0d88b1a86a7167443381ca85d316740e541b1a4820a6c85186c10d7e1bd439791570e0e0dd411193790e32180c310861f0d42219c1d5937b26fe3f4c9b981a904763d841c182d503620ba41a981eb10b50d4e6f88e9b1e223ca46aa81e10b1e05741a941b1a1461afc36086f526f249049bf938122ae187c7e9871926f61884350872f0c06219c1d5822305361c1c1ba81b11d863aec73780370b1e4df41a641b18dea4de438c924121461b0435f937f27024dec111829b0e0e0dd473881b10ee21e5c1a68ebc836316240f881b0a703069c0ec80171ec14dfe1878382a6fb1e547ca81b6a6f70b4c1c15379851e430a8c3c4cb230d490614790c324814dde9488382a59b132c9665375860e4452920c6f50e5e455c936860326e606a492090a2a6e70a3c195536d8a3e44529b2c5a103914a8e0b0831aa21b428c25986f50e5e455c93692a322194cfe1fb831aa63748dc0b55241896614c492092a38a621a742cd9050a4834a8c00e9240a5db4bb436852a38a6242c434e92a2a22b134c2e49115226549062598867248242c400b840aa6274c4c98d8e85057636fa98dc2b9056e3762989ceef1baa0b0c73f52a389664d14828859b2483007c01090b0a38b034c32750ad8b3a0722530c0410279219e006800f2161) (ReplayFast.packedGroup 6 0x167c02283aaa86b50bca10543384ee245a786cf0d0cb23c2aa18d3ab232512be2578514a85f15ac2bb8622a84f133c26a8b5ca0fb509c83e4e8387f210cc31d8e830e4550b6219854ea5e30c0497852438b3a073a066c0cd248550ae10e8330a85316840e65427a80620d2978c6b325e150961b18da0a847117c21454218b321a9294dc7652535507e76c822f1cf950761bf8e48a8370ebc9f554198a22109aa0bc36d0ca5486690c8218a82b185c2c15413a30e06e490cd219010150461138e30a81f0c3c1c0540d86da0e0aa05c433168148761f8921d07dd50263778648a80f12cc8f25405876631e2a01d0150a4e19ec38554018b421a9a9ffc429085a0ecc2394f918a821c047c88330a307415426c9182a7fb016c0ee53fb834a0b62248c4d909214fe618089dca7ef13d40b753f586760df47f4879f09ea405419d867d0e1d4fce31a8daca7e3001c00480d8a7df137422a9016a7db200413f89a8a7d70fe4060816b27d3478420953e7850e0a044d453e58e224936273924c904b1b24412870aa7c74f8c33e867b16254f8e58b867f16994f861c98479098d4f7e9ed843314e94f7605680af004543a68748218a7b710c42218a82a7b33f4c2c88ab8a7af3a3c7858bbf1a894f561cc85cd1e753c3e7878de309023c1a9e9c3f307da16541d54967889a112421a896689ef11d429084f69133226444d8022a027404c1e646cb8d96127436953d18d6618c49e7c723215236b245bc8b71172008a869c4d50a420e6433f90d2a37711648dd53cd8d7e0a629e5c5c7279311149e3c3f9075e1ce2991c52707324c8a9e2c46526394f0e22e855b096212d421393c18a220602918c52124614e4e2e485c7135d3aae1838eaaa6eb1ad49ba51138a52444a04bc4fd012d48ae18a9392a30f0c3c91551618d6e45825acc519230d0bc62248b5885770aec17853bf87ca284a9dec3110705479e26d91e682c7147c0b1535f80ca4d7a9ddc059260d22fe04888be9013137c88041b38a8220220cec19d03652fc626b8bf0a64f063c993530385ae4c0a9dcc52f23514ede37d90a0a76b0a5482d53b3860a3faa857d0af2001402e377836120154ce6215842907764ce29d8c6c10d7e1bf4821872e9f7b11dc7de460b8a2a025e04b860a9f370fe47cd4fa387f2149c7d153af85c60b6433886a4a6e70fe49b94e3986ee38e2468c42d08d123269d788c90cf623429d7c67f0cfa23d29d5c835202a1c2a3dec4350f794ea626b852d20a14e7e1ca8579072615d422e939ea74f0e441c985750ada137423183eb07da01f42fb53a5815244529d1c843113622540529114a73f1934212539da626378414f8dc8a73719342164e9b8c6a18ec48047e18a363a6a1a9c3530fc239bc0f78cbca73312a40b653938bde085a9c8c3230a29400e29290029b2f365c1228ece91cf10cc22188e6a70f146c21983f924224aca96fc45f25bd4aa621892a8a5bf0e541c992b0a5870e441c992c2a59b136c24952c1a59a05b2801c12d029a400a1dbc339076d48ae0dc8218a24f04dc16e43b7825a0eda848c39911b53e26478839911ed31f60dc82da98f303341fe842698a749dc31186050e5530f622b909097e314b424947138bbe48aa386c70d09ce1c4a4a4c0c9017e25225dbcbf118c205745db4c3b8a7a150c0ca4c398a3e45c25d1c14d174530ce2a6903f02dd303e960854c981b303461d822f181d30361138c0c984b01145fdc59b07552fde612822f18c12f3e5e7847117ea27045fd8c33044e30745fb4c3397f62e6e1198b9a984f001c00480e2984306ac0d48332983b024496f4c198cee160a5fac37517e9305e2b88220982716743154c0d844a304a174c04305d130262cb8bf38086072a5d4c66b05212e7e5f98ba9045e2e7a5f9c2310466304a5dfc1f1046226a25c0c59704162b9e01e81ca840b08145734b7b8e7e1dca55cc5710c4d123e55e8399157111c62388b7b058e15042a1848f0a0e14141974b77859a0cca247cc0906e511c6238848f16ee2e040f08bbe970311c461c8b7783be075c0ea85b500b62ddc60e81f917012dde0ef81f103de2dda5a1cb550c762d0a5efc5bb03ad2f6e163832e97af0a5433b4bd38b6a075a5e8c06103a92e4e02d81d8970b016c0ea4b7b88e2077c62981f503ee079c5c98c7915ce30e25bbcb9300b607642da8c7895cf016c3bdc5b503b1123e29f854127423e242478c0d03e230ca247c1eb03c23072238cbf516f6123c1ba82230a7e150463084710f2e1dec573447197ea0dd4111829b069611c45bb82cd08e2141c2828b8496ef2ddc0ae8bf0970b08e4199448f8a7e150c0729127274511c65bd8b8517ea0dd45bb809f044614fc2a08543047e11c406f809501c64eac072831f091e2b9e14686570ca231f429f854115cd2efe606824d1841123e02780e506ea0a6c3bc87771f2a1cf43c9938918262e041a5802700de05745f98bdf06fe040c75d82db1832123c1e38c1688e32ddc04f823f16f62fd41ba8223053614fc2a08471177e31f432893930cae4e749c4876d0eee03a41464bbf8446094c238c375177e4e243b6877717b603cc2388bd117a6309c9c88bd6984f14fc2a086630ca12f6e29f8541051a195c3288bd715cf18d45734b7b97ea2ddc04f81b9061e08fc6138c3d270e2f6a238c53f0a7a039407780f316f6)) (q (ReplayFast.packedGroup 6 0x13b43d6550ba0aa126426c8f9ea7634ec439655099c26078471252238d6a0c1491155058cf2525aa81d0232a0a0df2a7fc11f29a7011c09e50a3a11638f20dac30520fa53fc85181b504ea0d7485e8a250d66050c7b1929d0ed6534c17b54bb9ffa5252851c27520fa540c1df81b529fe14bc2af845d085e428c1aa90bd029a52eaa6bc27504ce272a97fc44f0a9d06d618281b4a4b312c4213508b86f639223b7c81125fe206a0dad08b2a060efc83e87070d8a38f418c829b276e51ac7248e53036a397c1e283c924b239620dac1df041a08246558e13005608bc2c781b50ede0d4292cccab04020404a6b52239ec6496c843518d8926463482a4833875e3c443f287c12445139e35988330da2139c92c48338d6620ca845c3050d8a422a0f1ccab1c26078c712550782860d640b852ffa06a413c97f55058f3e1d5c8725503a0fa540ca7f50bd8a5e42f2a81c52f1f06157c233827513f554063508fcca1473fcc25990a2a9ff52ac83e8275143253f6133861f139153ee0b38212a9f3262419c89dca9ef4b744c754f5819226c2a79ce391c7d460e2989182a9830cf4a68507da98241f44f854e982ba34428b7c36902dd43d618385c90d6a43d4408878721ad0f3e1d78431079d41f6a7494f3298227a433d907d13da45bca7a507d8cf65304233907d13e6529c90b855f0966279427f872b0c5e1914a4189e6a0fb1bbc83e54f5a63e2792a79d07f29d153c639593b52085435e0a1836321ad53be2cd859920a153a6a6094e913d51e2e0a183630f16425aa74d4e129d153b626994eba1e652c2a74d4c112fd539e3e5876b02d553963e093f2904b1bbc3598824a9c714aca715485898212cc2f89484a9c70d24a6890c5a18a1c42842c6b52109538626994b11fde1f92a6fc5710c495366a6c881aa9bb20dc3dc86c8a9b71ad497754d9a09e52e2874c07d0be243a469852c5899e4b12991c4d5264548fe26a923e951b2a341cc8a7ca9a720f41268722a5ff4bfc8df54c1a9a65302a6bce25049635f2a69d48d29a6535613a8a22a9a7523490b907f13fe28541cc946b1ca5203601d81368acb159440654d18a5202a40b254c1a982523450e54c1a982533e3b087eea9832634a46d3b3298252344c353ed8b1206da9f3c2fb2045251e1b98e4c900320049f693e7128d53364bd81b912f1532e7a983fea99329dc2188a80a98f01f408a54c580c20362a41c399290652faa61d32d016553069d994c1242e41fc4c08985073219ec729925f1cc953069d9827513114f96401864508b613f427f842509821caa417c52b014611340b2875b0ebe1eec41793e4a97f10c492354bd84e647ce13a8918880b0fe48f98404a977281c4fd83f9075e03249f4816ea973134ca5850c18a464302a5bc27504e6254aa5ac4630c5952ce0468114a963147489954af8a3a4bbe26992ee9fa3124c7e89054a91b149c269948ca6e703249b954ad8a4e1c442788402a7eb32ac0f78e12a4d703041fc926b02c9476e1ae87a1867619f418593f506fa1e8424f91da879b171c26a87b9079a129484354ab89a6146ca46d1330fca25cc3c383052919529e2338560a2df11148b751f5814647d488953b386824eca928cf630d6a0c14928548d8d6a0d640a1948ca2eb10cc8ba5483a906529aa54c399294d45be29083990b8e45ba93cc3f924f1529e2678521090545be26a916ea94b0324209469f8d3e1a342c154a388b645da3a1c3b308aa13743a187b2a4e7133c9394e4f9c9e27a2a50c4dd08aa15628b7c4830fa6174c3da881322dd527e19886138c260ffaa4ec4370f91476e3dc91da9c9f0e6472754878cf650c293cc4370825485622383f924f13f3626b8fcca2d712948b5504589ae4cb4a2d4e55a24a521a3d9c4550766137482293ee8e87166c2c883ea8da71d0c39d43cd8f721ecc36992150799393e72790eb1ca9200e322845b25c2200c2ac549ba0861caaa4cc2251d31525e35a83050d9952562c885f489ef0fe427b549385c616649d7549186e60cc2399c6c10e65523e1b49192a91b05c412582f6a7eb149c9fa4f6d88b23db29f9c43501924fcaa45c3bb00d1522621a80c902e647849f954878e321a2c7b0548580fa0fcaa41c7c70fa515be2b7857f0d4d49862b39260a9033c0415e8e8c9bab37547448eed05563772a3fc56d0afa1a9aa3ec1dd077216ec216547b9fb20762a22c567288951e62ba857d0d864f82a3bc56d0aea17d2a3ac20f017608629cdc575072615e41ca939aa8e7015c06c5471936601b448a5229809648a2885c5c7221551be1d283a31f3e00fc2ca8218a8db198c395546b8b360e8aa34c2d1008e0732a33c07d042d51960239242a8c706e41715461811a036203ad21900ea0862a2fc6730d8551760ea81d700ca3f62a2dc4d71f9a46345f8545987be40441d353d1886a0da49e854579022515681a9160a62315ac9884f65834a06a411f43b184320ec47b25453854e3bc28c1c6a123053d9610c820f0b6a3d92a03c36d280e15728bdc3dd22f5514608f82c90531430626790c0a89f0c7c11f544d8602278aa25c59d039951263048622a88f16442fa94458ae2188a9b0d3611955510e2b485770d4d51060608412a69f50bc9a7543f80ae01faa18c6ef286150f650b8399140150ee2b485770d4950e62678a10a7fb08449fe8218a86f) (q (ReplayFast.packedGroup 6 0x432617e90c8a8ab51543f255bb86e2455a8dbc4d3236d495e24e92568fe719e43f955b9819206646be509f860a427aadbc6b706b6540a033c06703b156d635d91ecab671aecaba54f38c664e62a52c7190dc61b942d89124a8e31d543e094a49de7413c3f74e398a5a4044a2d4e378b221b8a1bcd4f31c720de471b4e858b6a3eba710d47113ed37662fe859322ba0b2c33885f725f613643554dd78446189a032c1db03b201942634dbf829a1e2a6b9cd731c4235ea6b9c253049a35ca6d7c23917010a9e1538daf03c236c2153c2a71c0e057468042a7854e05740f08d02854f078470d42a5854e3bcc6eb82bf054a3762153cdbf054e3a5c1578e80854f0a9c1608e849b7f36fc6e182a91b91375e7798dd7055a37b2779c2c3057a0aac77955b18022002403f4033ab6200cc01b8de4ab63370c01a8e90ab5f19b433982e0ab5b0fa40424b7b80562dec03755ab831a4c7a9f4c0c9028605c28bec46322f949a61b780d4a1531f044b9814d24d110162948fcd2752049c1cb840502bd3abe22e90a882df03241ae816f1d5e4fa2778d5ab056e0aac77855ab9bc60a7c6ed55a98daa487423955a7ab4e56a46e582a71d0d56a615e82a51bb5569e74c8def05563bd2ad2ccd707923c6a36ac4e109be11ca353c5930daa1a9aad1c01300320372acfc0092b3d5686a228fd2ab3f0254aa5559d829a4102acdc6b50f152dee5bd819cab33170c976c4d325d952be33e86b5295d4c6e0a684d30a3e4c6aacbc67d295d468626991a0986705346195595831a3e0aac9c37102ae479432984c51bd20622ac8c4d30b8e151c7f686c8ab1f07447604cdd9d8207ac0f481e11e62337474e958d807a562e2cb81ccab1311f423b813cab0f1b1c63f558580a2009c073806ea54f11048c44f018c164a9a367c67b0d9d3bbe58f8ef7028e06225ffcbff1d0a3bcc1588eee97ff2ffc74b829f1e012ffe14e82a51d192ff65fe8bff0a2945ae32292348e3b40d43e0863b22d61c72ac1c6090c0a0cc2ac0c42508520eec06c557f805a0574055542985a650a2abec1f126f955ee02d81fd01053a2e74581eb1cd137066e082af1d19350e67682531a8538467088daf0902382a93ecfd924f955e637a904caaef0dd41828f58aaaf1adc17b54e78a36112c2a653c3823a04d299fc47708f61ab290fd33f063142a606993c3031a13f4280842709860602276c4ed0e3e20dc41d87ad0ed213bc0b944ed89ea13b40708172882b110490f87e529ce105220cc17102de129c25484f309ea106485487249df31104aab936f0fca54720b5c3f9086e030429480a3029a05ac77c87629d7f0d940e88ebeaaeb1c0439555738472490aab8c1fb03a9492e9259160aadf0c541c5556d9bba378415f8dc0aad704b41a18cfaaad314c43499064aacf119c8c555658c123f22ab1c51f2265558628e943089470d84251555f86aa05ba251d03512e6128aa8ec17102de127ca8e521f8f8225cc90f536f8ece4dbc3e3849b082d10562a6854f09ca10528c4c51d0a9913a68c487e509d1521600a801b01b14a8e9518318a78706349e14eab89aa3aaa04bc511012d509e2329484a6ab134ca135231899a48c286dd0dd21b54cee00f9354a56b138495a500b8a3a402a275c43d09d54676218919c828b051499d47b188621ec2815ca65205555762ee86e0aab70b3caaac6710d5954d63f2904b86d2412aa20c5bb1fad4fde0a19534a09725cc9fb904a89d3030422095550a9e13a4272849b02de4784a2054c5812a531220ac49f08294fde05f93f6a9cf13a42a644158182539c20a5559875a1062aabc4412311128e0b7817109ea128aaaac4410a9a46243f2555389c217b437086e3290a0c5aaa8cfc3065d553e2f786e8a73325cc81a87210e4613d49cc554d8dde0cec17e9020aa97512c11f504ba06a25cc1b484a32095552635e86e8a5934b2481fd03f0a99551e3898218aa8b011c0e755438b321ab2aa0c6fb066154fe38582b50e2154f6377871099e303bc678468388fa11ec14c45658aca1a0aa9dc6bb22021b842f78316aa731fac20955378772109aa9ac6b71ed1492e925883aaa670da49bb5531802e00741c980d9084d46263e08973018205c40b784a7231145ae219916aaa5f2fec1f7552d8602274a3b7c4d30edd54ae2ce81b90c4d501622c94048bcb17942ec8582a57b11e495e5529aa5220ea9fdc1ab27f53dbe7b78710aa53413c2a755278be20faa4b5c0c912d5549604285fd06a5487e060921f094e105aa91c67b0d91548629f92392105547e220851b0a921f944b987c124d1420e2c18705210554762748548a4d30fe40609268a6df1d9c4b987c70fca4dbaa8dc5f11f314ac622f92b0aa331c6430d86aaaa2f0ee43fa5515889e544e0a6851f21e6152285dd0bb090d351e18086b51a8d17562ea8f5aa5eb133c096830125e9539619681729d07146c74153c7a9ca1f92901c4331b5a1fac2a4505ba0b6410a83ec6b5060e435a727c00d003e04d239cc1b520fa480c29790bd1f0627b44f284450b8e4f1c4f9873913ce11743168e4e8e73171c22283f9075e18c439c53c78a5e3e0c4f290bd13da171c22286f51fe6157c259845d0e56279c31793c6aa23134c61c5203a40606d487789eaaa1f059c10b550d8dea1032901c1b512fd1f1622291550c620fe41d787c52406) (ReplayFast.packedGroup 6 0x14bc0c89687085e050c4bd911d08b605344e2941b13850f061ba813f032259bc29796870cae0f341e0897a879b0644b37852f06ea04fc29e9671248201248dc9030878310bc26b852f137e0f0422a89cd0602270c06a83cd253627421e0c14302d62712176c2eb05da03940c942ed85d6064c4c989c1139e25ec7b187650f7214bc17689cb2ce644444e684c92bae525a176d5cf137e14bc8be89c3244643b44e642eb939e0bac4c982ed20022732176c53b217a400484d852f09aa1ce440c855f02861ad44e589c50b8e1f1472f8aad13a10bae4e79119096614bc2af909b077e400417582ed13a2264c4bd92810ed620f48b089ca85db52ec8b68e5f217e2aac6be80bf12150bae17591190992426c29792e1016e34441769407129a028c52e42ed9806301c4c9929b0d6e050c3d683af13890bae84d83bf200214bc4e0894b2d164464887855f180e132405b8ff31a22419c724946b0cc6199c7298e631cbe422c1e483c106ee38f4655831d05960b541008e351b7a3894176815d04c60bac52e84ed145d5a2e4c9897b139a488c4e54ff3a54655dc71e494ba1360efc800852f1fe6157c2598aad22da397cb458aab138242fc6be80bf04ea252ab45cff3096614bc2af86f528d952ee37a94baad1304e46f1566fabaa59bab43c55f22ee59ba9e8c0c927a15a1619695f0ad0709d44e545658b161592b40ce31048a35f2b3fc18f20fd59f69148212accb5994a734f718146539c7b8815eacf71adcaf55679a09e539aaabc143253a555aaa7c4df2a9d476634d8fcc8e9b10dc3a651cd8dde2ac284dc9c325aa473484d505d8082417409b51cd8cae14bc314509ba136485c52c509ba42e4c7c05b909b12951ef68ec83f90c621ef441c80e9239959de09c8dbcaceb116c2b0507ba0f64462942c18d2acd467635b8365233913be07383ce89d713ac3d684ef250959ce48589cf08ce4ee2b38d001092a59baaf6d5ed221159be0c98375027d4afe26f90ab08c217b481c852d0dc6130495f566d814633aa557d35926012ab637a8ffd0a5e446496a84b322da1994a4a4aab955a2abc2e38aaaacd7069c0d28210acd305f406f52bf87d6578c2cf92bea3a3130435c91d0a4fb1d4c93e5013899a0e6421883af2025599e371813322f5058e0a681631fc205b2b32cf712225598e35e85d70dd1598635e86b92cbf4a3c3344cb19976078465844bf8a6211dc9208693092a1b8c7ee83910b2a012472784bf0d7a1ae49e18fa70b0559765c28e18a3d700ec8f5565b811a3d3217cd06f05f14f8600b802102924f82b2cc4db0dd1595e0f88eb0a7d30d8c9f456558dbe0d4ab29d13f0bf104ee01d813aaca301241d251b988ee49043498495073e4f0c7d38490830f490434985310b3646e20c2c187030a13142899324ac9f1adc6df564d88ae493a40cc191103149ae294926aa21f41fc8879176ac9718ecb0c51438a621bd48a1564988c245dab23c6872085200e401864509fe48ca580c43108662c02b22c16106fe41fa954c3bf28d64aa2b21c051079201bc9048562ac83560406f563f808a3f1ab1ec595240d0e3608380b6806b00d41c6563b80b201fa5d4c117175158e62408e52ac6f1b84b1ac6b9053158ce2bb86acac6302940548904ac5f3e94199562d814a02a4498562b9a2208a471856298aee18aab13c223016d4e661b09398ac4b57c4196901eac47137422a9123249d58863178722ac3358649185599a26e131a20bc3af087a105a8cbc63b232d192617d959889cb134c35984f109ca1922b0fc4cf229719ec359914aac3b065c39c561b84923ab2b0cc7cd0f8252fab0bc3552c2b1aec8f2561383223dfab08c19120fd44e689c8710ac1f062c1c5560d83160e02b05c1570a290ca619383288e9b028c854874d241958260cd8e48ac0f00e40409605802202cab01c5f32bc5580635d8fcaabff063c88c55fd8a52028ca4e55fb8dde1c72afcd0cf20a957de2988514a017053480555f592e649faaf9c63b1cc54b8e26a867b25c557c605f916e98cf131463355ef89f6131a935c14d014610dc93555eda1521d52591c0a116452c7e0dc8b1ea4c70d7493155eb86be3a0aaf4c7b92589579eac18626abcb165437055e389c20fcaaf0c41f0ca1577e0ab870106e20cc276ec6b30e45331676e83c9198942ce1af863b0d6642ca399c1d717be1ccaaeec5910c45576e291867b2171576668a823f1381575e33c9066abab1a84298950127521c64099859b0df20e9c8558626aba71e0ca6fc69523f5532e298906495630c148104801811e02ca141c1ab03520cd213ecab107322aca13dc801138209ec5718283128509ee13d827d12bd4f8e84888d696a7532c28a496d8ace537a4abc96d12ae245258ad3e316a62d2c3408b1492af19ec4ab44a986c205343778341204612a47f455d18dde0d04811556d814633caa40c4db0a625292776d45d1d793a2679286c71e41203eab6880f290139fe15f8e7e85530aa45ff4e819d120a8c15c8e809d133a241568eec81ab0db406a4b1fa30e084402d8b1ea857008c7dd942a8c7f18fc92755cf86720bf47f550ff8a4a43faae6c3390a3e3f8a8cac18f2329526e37a95790c361a348a0949aab970d0ca6855c9860e1e2aae3c52b06921c42ae2c21d0045570ea2a9132ab8311242a655bf85fe435aadec34929a1))))) (q (q (q (ReplayFast.packedGroup 6 0x24040648d7a920315e42ba865491cf105444088b10e3621bc2bc85750322559c32595f291ab1054448852f0ada15e4440969b0c4522e626f8391001e0e4c00b842f2316064445a83eb2bf60fb245ac43708622122448c891116304f4435489190a6105444088912c2620fa448c00f082a220400b806b003a584c06d886f018202ccab648338a7a0e5423c852f23bd04f643780c906ea220420a84df0a7a04f4b4580170aea007403580e310de15e432a83731b3e229209ec86f01920d641ba8f630ed620f409e902f1066223209ec881082a137c29e806b027a5a2c00e801701c621bc2bc85750caa0dcc6cf8902827b005c2ba801d00d6038c20a888110de0e4400785790042490429790ed027a20cc32a83731b3e35bc47b812d11a920ce20a853d2d2222023f5c6ef0e3b0d9c35b9309250101ae03588770e3a22043f5883f2d260e44007801d10a621f4439969b01664b2c43647eb8fd61c74145883e8fd71c7420a886b003a005c06e96bc8ea3003c00e80b28e3b01ac4408877031a40042b68579250a188a20ac87700d72204035841509d356d44464415929a21ba035c88100d61054274886f0866146c42b900711be15343f289730192541a274c86f0866215c20a936f1201105643784330a36215c9e3854c82df10cc9b7406b80d62204437969711ce05bc20a84e92b6618ec45d44e990de2204035969711ce05bcad9969709d21344a1687e50f824dca20ac41510665a5cad984e9a6de23c220ad697082905beb4b88e710de18bc0b78415906622b20b7d69711ce21bc2bc857502de401c32a416f8c5e20cc28d83f92d2e10540b788d6882b20cc44a441189a252fc3e096a280d72204437883f0e3a01ac06184e90c5e21bc22084110d7647941aa8ef9117236b43f592a6882318bc4378441082a22e445d86ef082113a622084e9117256cc9b7890289d33f14b6295b3117511ae1ae84e88823146c1fc841081ef198c0748d6280d722d400b801d01b620fc2a2886f07220e4c633846b09c217b41f8806b01861c1c22088911162146c265888f0a92028c3f8875101ed224638388910e9a5a52448c74d08824acc3f88751241a029430f889098cf0e4422092c318ce03046d18d79072249042a28199200e4dbc7c44c678e0e0e44007801d116222b41cc80b3245e223a45ac86f107e357c63380c1116a0a2c4544c678a8a11bc00b801d01b621bc633883e9abf15142378017003a036c437883f0882401c63380c1116a3a3445d4c678882369a38ec8810afa008400e80170e3a055c6af836b110a1bec19780dd03120a6425a8c669abf2204ada871d10de20fc22085450722003c1c9801d2d8e238c28d924111b602cc44984cb014615243f387f10f361d44afe909111ae13846af85ed07e201ac8fb4d5f91ca21bc2bc857508de192c46f86311abd5b1e139883eabf717cc03f4fc5888214742a695fb0fc91c76ada851d10de22343778fc50e3a1f929b7c0c90c760da49b7841882df05340b756c588820d8c27451bd86b646f2b61d12911191f3e2f787ce8e131c2487256c1819245bab5fc1d11b615ade32796b6ad7b055c8ca4d9f8c760d946cf56bb8cf623cab56c0c91b5559b6007801d0166212c44e886f002e065406d966d1165230626c88bd8a620e4400780212d5a124a2e6c8bd0b8e173446048bd91da172445e56b98cf623ba73cced1045e39e2b5bc6351af55ad642693a711f15ace220843f10995ab6b569050ad634d9c3f594bead5f0e44007802117e24ea4b56c6a102695aaeb55911891370e448bb8f390732226a91ec3f9075e48f2af4d5e90ec95aae259935722d95aa6233818d0c595a9e5f8930327515a962a28196aa4f0e448bb90911ab14c4e1c8839309ba1184a93528989c20c549444e8d90de15e42ba86570c62192c2378f449b8315d400b81dc855b0dbcb0642a39d1a4c4c15182ad1b815a8e3f2942ca46f10e4a894e7f97fe48dc73f8e80a46f2ffc15a8e80916f48dc93f48b18722003c010801d002e22c492088b6ad431474b50566d818259b27e2cfc50a9a21b4217843f258621f2b50c51f0a325a52b4fc75729815a763da83cead37118496156998a5e137c888569788ca4b0a968d2d11cbd23de1c888f72482240ab4ac391001e008400e80171132490445156938722003c0108bf127521a6c09a569189be5a2e35d968aad1f14bcb46c6fb25795a2e8f693e0ad0f14a47f1539d86b64c1295ec54302ae4af2746d313273a0a841558e8cab1b082cac64ba386d22e8ab39c4f909f64beab38c079022959be0f58e24abaf18d45a2555b8a624142a91c109016d505630e9414a8af16141e48034a853137c3704fa3875e0e647d1541b9e3637dc0ae8d5aa80f1684aad522382fa51ca8dcc2072851468e26685c72a4543de1688f4d047d34be0748c828f5f345c1128d2e88270ebc1cc83f9079e1ebc2094ff3830e0e449204f93a96212748c84c078c62398a0c3c4db030d300e1aa9304955b441487b4aab86220e2a2bbc5770531297618382ff15f928bea2b9134938b083c8d18218938707747c9494d8d6e252e1b28e82879b273c17583cd07811f1641c84ed8f8e52fa1e6c18d20f62704890968287830bac4e783c120f62704139890a8783242c0c7827313810bb618289cc85d7273c175899305da064448583c11396) (ReplayFast.packedGroup 6 0x213c41f8e00909f07a40f38cb0909321240f081eb1d3d212676281f11cd920fe0f68e18906720cc41f81f703ea32f241fc833197607e4758483383ce07a40f58ccc8f7f1efc0f081e71d151efe3df81ed2cad1efe73481f71cdd192e2b496328b9b10cc4b4445188a2245c2268a1882ab06a4004801d012a0552235cac5157a19ec56144418a3e30ca09ed089098a416206dc36b01a64bca035c0db110a04f4435806b08824ecc42942eb8dde538a09ec86f00d61104429813d0b9a21da0dad6bb11f905be0dc9226827b036c03586c50afa15b409e86a52c2215f406d856d00d61b1409e86a50882214c437839117e2049c8bb842f029a57b441f413d81b605bc09e856d036a49dca0b41b580d611040b781690d8a137429e857d0aea1b0c9f0416b828605aa0b7c85301b601ac437886d07224ea46fc816f10e610c41c8839924ea39440518191107d05be439867b1109036e220886f08d60bac0b780db05d606d4325861f1189192e437806b0882173626983f9086650b43f287c10192489498d40db85d611ac0da844102d201ac437801d002e088c32580db0f7e05346f8883301aa59b405485cd25ba213a419c8dd108e134ca8f47bf8c96088c007801d016a210c06080a519e5192e325816f9126035444e816f1149192e1118df1029a0e44007856d0152192c698846511820f940e58877086650b468e87e70eae08bca68475f99f608bc67b464b8c9610cc21888ea8c970534325853126aa21dc054852907f24844a16464b815214a41fc86fb20ca19e420387bf0f361d7c3f394d10686192c47584d32859192e26a9115285a23cc85088cc85d711ac0da8707088205a4437852f223a187c1758df10c96456c233889311ae02a421895268c9711040b48707036a187c175911d0a5e21bc00e801701b6192c83288b52d5e19e49d1464b8c3e37c40b4870705d602a441f85cd818233ca235c1b50e0e11040b4886f06ea11ac419911d02961734325889b085e187c175827f10920fe4a6083af28e1226e297884b8326157a325c86f036a11ac88e846722ee21b41c884311e720e6443945cda23a225421885cd1086119c44d45cd88620ebc419814b02864faa235c01d088205a400b80e306ea01ac437961d06ea05a4adc41b5888201ac43788b111ce192c06a85cd11f2237c0da884d2d6611aa2e6c64b01aa239c458844100d621bc39c85cd11ba224c42384d3018248822e6c64b01aa239c2208169116201ac2bc8739002e007406d886f0aea173406096b68b9b1104437884b0b9a210a325c8b10af215d432548e7916215e42ba88e70c97192c43e886f180e2232473d6ab116301ac2208ab11162239c6af82751066052c7ae87650f72240c47684d52a0a55e26afc27511f122c6458887c9207227c47c844102d201ac362886f001e007400b93a72d6a02cc06d80c12ad922c6437806b088222c44738ab10af215d432589030c622232481cd5f11fe05a436289030d8a51dc7a388f09abf1acc1b092ab10761da40648418956322c44354903a74e064a473c44100d622c447388df299e227a473c8b1088201ac269886f087e52aca898892916315e42ba80d50c9621f4446886f0c620e4479e844102d2007400b96ad01b603ec0818d6708023d122e6c43f0a3e03241ae8c328883173422088768faf030c6cd45cd90ae055c00e80170b9a357c558886a8b9b35ec558886f00d6215c45888e7098a055c41986c5274e4d5c82c8e9b0b9a237c9e588d68b9b055c362857d0ada0dac48186a50b9a1f5c73045cd8d8a51dca0785cd1cb535ee03588571162239c25a94a710ae055c558801d002e21ac6afc0dd23292ac603588571abe055c4198ab091d33d2c4748f3c9adf2fc416a93a89abf215c4588ce7898a47b2473c4c502ae20cc0bd88e723ca2ac6442888d0d6a214c182835b2ba122c642b801d002e22c41b89089234a063406e48b190ae22c4473904910d5239e0c7886a916301ac36288570a8651e426b84dd116206342ab800f002e020442b8157106601ac446857d0d8a15b4352886f072215e42ba86550c76339c7a58f451e7a0f1c47348b180d61b1442b854328f2135c264815710663d7c4428355111a0c148a5887289271bbc1a08ab08883215c22088b085af414416b84929207412425a836b072200844808d5f18cd110698b844091930e441c983eb02020fc23ebc57d0042232437d87d68883240c03584d310de003c010801d107e11046b7887325661f9c3cd80b3026e214cafe80a319ff120467f4d6f8882240444288530a3a0fe4a1680a32421357e6af8d6f0926430c7e183809adf0b541c04d5f8722125c82890c305920e02633c391001e008409a947f092d240e1b5806b10de10cc429851f0d6a4a8497748b19162215a480c5312d1922c6458888d00d621bc43586b32bd523a62408dfc91cf5ae447448d583364bca458c701257a145c1b8815700d6134c43791ed0e5e13143178189017a480a448c35f2bb504f626e8391001e0e4c00b9217262611841f6819100fd01ae035813d10ad10561a0901a827b220420a84df0a7a04f444888b12d16239245cc1912acd22c64409007111a224644088911162240446a88e7001e005c20a80810aaa0074059806b01b621bc45c8ce3107e03046784901803a239c00b806b01b61c6c437863b10de)) (q (ReplayFast.packedGroup 6 0xb9410d8c4118ba2f9462c8c2d03d62ba401681a90c1e296c62c847908ee11f404a8de90386008c157804f00ae1e045c487a90e7e03bca2b806f1f8a315a10dc035187e086c583838184962f6210dc1c505ca00d461f82d3058e2f84583815d0466086a172c1fb17bd086e0168c3518522f041578fbf0e921e020e2c1ad188e06b410d8c49006a30fc23b823306ee07144e0813f070107160d4860f08f611e40e285830b760924615421b806a30fc0d682390c1e06a423d84791bd22f2418f824b05ba30ac2d087aa835b00d461f860f05f606b411182331bd2086c110831f00222f2c5bb824b1859086e01a8c3f035a088c6f4821b05c9296e23d84790b5e165c2c147998fc630b2172c7e3186d06b60d68035187e183c0d4847b08f20b942dd858303822f7a172c1ad006a30fc14d82e5185a2f8452d815d005a1e643a48fbf17822c1e11c8de885cb06b401a8c3f160e37a4124824b05ca2f3418f8bc6960f00d411c8c3e95d3092c5e542e784962ee210dc24904962f320d6c2fb006a30fc0d481ad04460b8c7cb85bb05f60b6401a8c3f05360c7c10d874b18160b9c60a421b8ee21e5c52d824918aa086c5f34a5b985a2f8410dc37b02ba0d2a0d6c2fb006a30fc30781a905c61f8c0d68a47046208cc60841ad88f611e49524035813e11dc10d8229035a0bec01a823f18be3a341bd813e806b31ec85285bb006a06b48098c43035611ec23c82cf20f60bec0d58229097212b43318f6f14b61b9c5f68be90d8e2c3252dc4ad05f612e41148ae90dce296c5868c5d0d8e3162574c6651395291e10887bf135100d65f781ad18f608a414d803518461d2c3b98749148e09041229114948f08a404582772afd00d60d68c43035631ec23d847908ee0b3c01a81b9038a180c7b785830b762ba40ae8b0718ea30c40f38a47090248a46364b07895a0bec25c86e703ee561c5264ae9895a0bec25c86e708ee31745df8c5918ae1b1c0fb8ae8806b310c16781ad05f608a410d8477097212b452d8c5d177e315c24080350dce31643638b06977f11dc9144a5b845213ec17d850b08ee12e4256815d14ae1c6463f86e5139e19ec52d41ad988606b462882c7184506b66218c7b208a452c0d58c511ede06b410d809f08ee31dc5df816104ea57620dbd3ed036e163463a514b835a086c04f823ea08b06b48098c7b0436027c11f86630452296463d8241048a44540ae9044a22b30b40b38bcaa1b700bc0168bdca18b11dc25b84ad2189404e8098beea18b2feca35803f07e542ee108821900b64612809cc73188631ec809815d18bd404e045802d01e608a405587451f2a06ac7b7809f053612e425690bb218a4fb461182c7059e3144374901318fd43160d58f6f18ed42ee0d58603043611ec23c823f038a160c2dd90a5848230da621d0a5188531ee1238c7aa14b086c286850b051e0cca83dc1c5251941165f08247048a2fac0b38bb89f2f11ec23c928e96ef180c5bb4c7183fa2e4a600c17d032d2f560f58c1a96ef11ec23c81a70b7607642c181c10b320b7a3d5c5bb0b051d2e01781ed035d00d661f8229034a11dc7b7803503723e5c83d4035806a30fc0d28f6f16ee120423b874b02ba26123a5c477188e2e240fa89b2806b30fc0d2803d1702082c1118f6f214a10048228031187e05743a587ab006a0efc1238c71228a30023a5c74b1f7e091c600900f17a942de1238c3ea14b06947b7907b987e2dde5bb907aa12303a45dd507b848e2faa5bbc50d0a162dda822c24718b5406e65e86e90d55404e3638a5aa01f03fca1f50038412562a7f0c47708fa534a7e2c3bf07513e4601f8bfa8ba316240f285a90ba13dbe2d78f6e9f1316541f64afd8d0219f45834af995fa19ec57c4f6f88f611e42c8928c9ebb180c3274f4b80a203ac037480d88ee11f440644af895a12ba7a3c341201d3cf60a686ef2c493be62b385690c993b1600b801d01b13a0626690b69b93111c9324dc389fa109266fc09501b1203e2238cde85774f941b942b9901e372415d8dc3057237b25ffcb3b07322d32154c2a91d022ffa73fc4cd20052cbe597827712a90aa61548e7e9b93203c15d82b1056a3722758c3bf20613a7e29792769d370c949c840f1804e03c40374e8d8716428caec4e73823e04da2a7c54f0a3a3dba3d7c7af046208a47394e8b82ae4a2a4b5c0bf12d539be1d1925f2bc939b632392349cd340dc8e54e618cf652a272dc18b26d13946046959e8d9f133c36744e789a6139a71cc095244538660b496a49c031484809418586de06126d6c4d71c71368e118957c8a97146c2a54d9f831e41ea5d4c6bb28510abe1578ba89af703f49b1463f87f618fa2c5c20d2b5900d62c580349abf00f4abd46a78cda1a9a68ec52f25c1239e1ca88e699ef4e6c0354ccda73e01aa04bc509012d32f601e91b885d308f417446138136184a65dd2df00d530ce7d785711f910ec6aa383b0980f01ac86d4ab188ca554a4b4c70129e1240e26790ba80eb001c03a48f982b63e42479c54527bd23b629090a491cf54c403548cd89a24bfa462c07d268123062969044916f3f8488948b58ace15cc35e85df2cb21ab2458c51f116d20ae294882b09e613c48629112905714a4051840723ea1eec27a882b0e21058e0a1816290df00e48ff41c7808e0b440e3486d808a30949989030907f) (q (ReplayFast.packedGroup 6 0x1a546b04c8f991e35441148ed6991f08cc1138d36990b32140f581e9191d321664281f91a55439e87391158452089c6a950fb8a1e48e489250e7a1ce08cc69a824d1a49439e76a824d1d4d3bc600c8ef0a1b700e405c50a588ee57da848c45f084d41ee0699422a0a300f45c093010dc52abe2989173155e556a822c5310931404e0968a169fa32abc8284fcf8c0619847e74ef1801602e2150cef10542372a7e2d2fb0bf53ede7ec92fb0f7d00ee01d81349f134f0c28a4f758bae3fd2780c1ff20f13a361fb821899e303d40758cf09d17159c8e04e87a2ee14b426b84770a7a404404094a107be2fc4726cb7727864c3a652c6b52b21324e16993648bef401c1b685f70e6a1b043984c7b86da393263bc5970bed0e161b5838498eb015cad880dc98e7055c1984c718ca23be43d94c6d889254a23f5c6330fd531a635b8c658dde050c8e44c63868e22da62dc5731f6d31561cc89b298a30a6c1fb8084989b030c8cb48b7916e4a02625c365236d312638093b098871094213862f017a53943924bb9889a2ee2620c31300fa45a261bc18d200130d61ad92f8900f04b44034c31a1ce197a616c701066930ae81a904f1f2530a609c8e7305b5308e110929f02b6145260fc30317a9306e25c8f008313182c0c44c1989c21aec8a64c15a41e59843744713862a1c4c3714c0ba75245947e64c0588b6462a5f5cf7524612fa61b88e8a97cf025406e4be197ba338c0758d7897bb03b407a8c9297b332940778d0c97ab26b418289b8979b16240f98f4e97971cf40784bc9930e11244c44ab98ace2ae25e3c6850ced2f0637086e906264cfa5dec1a9063e30625ddc4db098d2ee627984f52272101a5c8d28719ad1a8e351905487cb4efc1f284cb14352e3e1238e30971b135c9a24b8b9f1217f25c3c755093e57d25bfcd9b04963af25bec00723d10a8674782a11d0d2de609689e896ef00248e14b0789b62c1a586c39300d632ec762864508592c1e2c986970dc11656269867d29b244b22c9c5950b264142574c9730fca558a52dd1b1031125260cb8e48926f1aec26f88090b261ba23efc2a11bdd1eae26b8fd08f5316e41de47999c9e569a3cbc06126791d1e0b38ebc88f345f40c94381847e34544e742e78b3a4caa157c37d2046495c3d141c5827249ea0d6c2b50566207a01ac17d02060662016c1ad0536071401690db006a0abc28584b90e5606bc3b987490ee21e5c62f8bef02ba3efc5ec834b06ea0ddc6028c6902fa0dca0dbc5db036d0abe0168c2283030f7c8d94035846200b401a8c3f044606b460f9565055d00b60d68035187e00b40dc818104660b9a0c0c02d037206b401a8c3f03020b9e62d956504a62f2a0c0c02d0372143404f82e7035a00d461f850908ee12dc25c84bb043617040e9956503fa07eca3e874706f604fc0c09091021a1e6449b402d87020b9c0e281ad006a30fc3d484b70972088c1198f9917ca316c62c859d0436315c01686590396170401e8c3317122f2c077964287030b9c0d68035187e12dc25c84790f56088c1c047ab88f2071401a8c3f0f5308e44d44799821a25245dd4747989a094c5e4447983720b9c0d68035187e12dc25c821b0b8207ec628847708f208cc62f44798d8a0bb44e0813f07150e062ce821b03961f7c2e042e785ce317a1a8cc2d049a316a173c035187e086c2da82390c120714119835117c23f24173435182ba53320e2c1ad006a30fc25b84b9038a0d440f48381043608e42e08b8117210e061a881e118450d460e28c36855f094c5de41b7835211ec23c81b6838b071415785b506a2077c5c2435186a207c40f78b8c86a32dfc0fc8c1a855f077c0eb41c5806a30fc0e2821b835211ec23c86090b3a160a0e2c1c503be00d461f84770b6a086c0fa81f918960b4c63a8c590466057411c8f9914ae1204636421b8b6a07140ef8035187e086c5c681f717122e1c119815d05a62e3c11c84771f32295c2408b8a8437077c01a8c3f0ace00f40e5847908fa06a402d95c4838b06b401a8c3f035211e423e8beb038a0abc2da8be903f22df401e805b0046025410d42af806a30fc0e281ad17d6077c6388b7d03f22fa4742821b84a62ee20e2c1a908f611e45ee81f117d216d40dbc60921f506b65f78c5f035a059c0ae8c370492071401a8c3f035237a47b7822302ce30dc10d829b036e1c1c1a887951f2a4e24611421b83c22f520dbc1b7038a436c01a8c3f1bd2088c0d48f6f02ce30dc14d8c2303c213ec25681af0eea1f74a2286570cc6190c63b855918e64f6c2e841b7806a30fc0d48de9038a183c23d84790b0650547cb859b1ef60b8420f831f18ca100463141ad838a06b4119815d0702086c0ef81b7177a2f040f785bb17262de20dbc1c521b600d461f8fbf0e8a3e540ef81a91ede06dc7cb85bb181607c461841b7853606dc5ef8c0a84370e0411981c521b600d461f860f03520a6c23d847904363efc3a287471f2a1e5c9c48c0b0b76160c2cc834b05c20ddc18f8c148437183c0d4829b08f611e45de8bc1035e16ec3b885830f2e16641a582e106ee0c7c5e641ad8702086c0e290db035a00d461f82230c1e06a414d847b08f2311c6088c2d0b763dbc2c18f9718b206dc2cd8c5d0ee6315c3d4945703ae08045c4421b806a30fc5748798838b00d461f860f0352296c0e282c705a6) (ReplayFast.packedGroup 6 0x3622038c11d0b423e9412c81a5036e015418781bf0d1a0e2c30a871503a6085c07f80710666144486f8fba83a737042c181d31f760cca08ec259036e0474025903122e6119403e930d061e543c087411d80aa0f6ca3282cd008e4edc09b811d0bf71bec19944f98056590a1edc2591a6206940db904502c20e2c37181910316138c1ed8dc109f2001c0e98897248513e602a918503ba19a42de845f0df6419427c84fb0a0249f41998121824205221edc38b04b206940db821701fe01dc92182dd07b616ce1ca90de87b70e2c07f805505264ca483284fd0a02027212cc61b0396001c0ea81b7215a186c0e58047007a3e641ba874b135220cc1699045027e59bc72f41c9845208cc76941b78b22199c12c81a517020f6c0c581c9036e082408790ad0396198418882d3000e002400780e321f61c6427e9239249e17ea0e4c66704b206942c880550b66072498182cd155a19842ed82a3224a2ede38c87d98a020cca0e4c5b304b206942c88055039230240218df10bb602e404787d9112f0b7414a87a68fb30694892962e839307243a5c055093116ce12c81c90b22015478092970cc2439a24cd1151db208cc69c41c98cce09641ed81a50b220dd409f8aff10c612640e485db0f4d126624c81a50b2242848c18133224a176c0e544998a62082485681c71f320b4c24c43db97020e2c0db811484b3015412c8d150e9626a41ed874b0b6601541bf87d8909f0c443cc8ff28fb32f4c121474b8b66015412c86670406083408a837f04871d2c76082431d511d2e12082491db516ce02a82591a2a0dd4072838b027e218c57f81ed135216cc07f82050fb21d2c73e8d8304ae39c23a5c3750cae0a343bc8f95109e091476c874b1a71213e6798d9b0e970ac43a547d99d96364c12b8eb283db1f6439b820503da078475947d99d1e07d40f38cb7040a39c212cc05506ea09641c58df1020a0e3c09f8aff0b6626a439b8e8f03ea32da39bc1ef03da333a2d9c5db041e069c3d34535844e39e21f4c2251da1096602a8259071f507c113949884b3199c330861506ea0e3c4d4825915fe04fc1edd509040a4fd212cc707079a199c30a8661071e332c4d482a30b2201542c185b30b6a542407d87f504b10e3e151859102c2176c57f8ccb0b050a8e1c98395084a01aa0dbc2091811053e4278eb280ab0fa430f80550a624edc0a740558a6a0e0c18f818b0c2a187c11080190022052404a8009183a064430d838f00aa06a41ba813707b61cdc33386610bb617bc08793390b0636bc0db91690cda0a8c4ed47378c2a187c29a8383044200245fd83db1a62006409b8375027e0c7c008809b012a064430d805503521cdc0e782dd0cf21a5434691390fb2085c08586690c5e283c50d8a05290627e23ecc7e30cd210bc5078987274a27e239bc9c50422042c3f1866887b7307430f8375027e185411080090c360f6a29ac61f0c2a186c02a8375183a088437d80110012006404c83e903220dfc1978fc30e3214c40b0813f03aa072c4da85351a3e199c30f86150442002430d86fb003202641f4837f065e3f0c38c853102c2072c1ba813f183a01540c8801103aa26d429a8d1f012a0e3c0d4810f010646c42f285ab852a4a8a29ac53503d6349c1188e6a8a6b08bc11981eb1a25103e1498fb4871f0e4c1ca806b08be05420a7c6150df63074110929f029d015630f80550a620dd41f4813f0c3630741c7840f039e348a207c38f00aa1c5c30a85310c3e103c1c18221063e0064893440f983a187c02a853106ea0fa409f837f229a348a1c7c6150c3e4b9202acc1d0df60fa430f861500aa4a7c11080090032053c9db8137071e2edc611438f976a317c0ae8bee829f0264257801d0032002430a861b0e3206a45bb81cf25260cbc1bf814f173e4654841847708f6598ca8c414f854226fa02ac61507d2186c30f80d5131e1adc429897b0352062c4bb814306ce4b744c58ff3130a132c0a780550d0a3dd42198d3713050bce04890da829f1adc1b386150c3614d40d4847500aa10bc221814f2382225483690fb0e3213f491c87a7178e0a3c0a884b1075a1b9439b82fb0f1a0bca0a8d1b90849053e03588f3014f41b48a7405588ea146c29a854925821f943f384f309ea053c0a88973206a1f643cd840702e21c941d6838f0806029c05e80550c5e16ac20783990fea225c00251c1a80a3e828dccde9253e109a8d8c6150c3606a41ba8ff30bda4b0c95a813f0cd241b494488151fb6347a819c31120653b5e97281ca9d032bfc2c143e9870e0e2c30f8615183a088404a809b022211948d88161061e14c476b87151d010f6e0e58d22836f2e0430a81a907b6020c0db85db0f4e0ef457f813f09c62e7c26343db970217941f483db08f62bfc2638b9f027d453637d914ca363088460e837f0022002404a80830219465e2ed8582a32b08840048c2324862e7a8b4c6fb052a1a34ad78676a29b0b4c16390c30e313a06004809916ee12bc8c64b0393be17b44ea4b018a423a0257fc5310dee1a2c38c425980d6179457f8ee51e8a09647634aff96022c0c2218afe9ccf399c1138e6aa29708bc1128ea6a273437c22f8f8b0851437e1c9909100d53b5e5bb8019001214c49a2904509b240c23ccc1ab0f32230a29bc00d003e04dc9fd44f78a6e13da6b0c443116134de22f90de9a57)))) (q (q (ReplayFast.packedGroup 6 0x354a461c4451cb122f662a89ae90b308fca7794488feb184c74d47939f3e0b5a33ad359240115be37786b702860d9c8148835106e4054837870b0e2254fc97444f989ae4d3ca778c0a861326fc0f6c61f13c105de2a182990d0619d4b0541358cae0394757845f01a616cc3c9818b02ee077c09a830903da15bc994810f0fea198460e821910b2088c30f93dd009e38141dd831909fa143c28895e310da1b1496683331f86230c55688bd1bfe371c15f8c971b8a13e46b548bd917a37b2461c8c3117a3c92461c33906762a5453e8a8d08863ce245ec8bd048a36041618d6c917b3b3c73a8cc114c23b4242cc0d30b664ca4109845f021e225c12c81dc8feb034c22f810f112e16cc214933909fa143c1fd80af0fea160c31587190ce2569a3fac56b0b321e6614c82a48adf06a4622856f020a345411f87988adf003422f935b021e17bc2b7861f017107b622f80d30b6605dc184879303163abc0f682fb0fea232c42c810526b6170c33085ef266e2bf4467835509ce234a42cc1a91a2a08fc46147f588be034c2d98177061207b417d8793026a062c994810f0632467c2f7821301a6225c2d9845f1d5e07740038e050776096465a84fd10da187c1aa92cd13a6276c5db88bc8613069497b9329021d07b60bb80d3112e16cc0f681a72652086433087f5077607720f6c20f10ca4ca20bbc0d30f26062c2d9845f02ee0c5c09a81ed0cc22f7c68f8859061107b622f80d3026a062c18b85b3266e1fd40bd81db10b207b468f830993560c5c15c8a5d252637520f6c45f01a616cc3fa81db10b2130425884290a12435418b85430b223f14372929303da37541848a5c826b04d401d8041021d07b618b81ed135521660d288592895225e321951690b342b401e8a4682ef1e4c0c580d30b66117c2a18cb3199e270430e8859266e10a486a87f50cd205dc0bd85090a1e12c426083bb07723f1437281d92526308419989d3148e08e401d88971ba9216606986611382187c42c89d31a3e290c5728a5d068e2c7268fc7bf1066344e01e944a999f088c8568fa1071d32ce3c9818b062d31ae021958a95fb034c6354af995fa2be2635c6450fea0eec18c89c4988b06ac0d282a4912f225c52e4bb793c20d044be4b7994ba26aa58ecead0496363a556cb7912fd1f7e2218f1083e7335c74c81f31e411e4e069845f155a034c2d9845f0f261f7c26190910a1e14446104aad822600e40884a61878e2dea52ec2fd1359291e069810f015e4f740a2948a917b0df43d1904f0a3640f42a684431639225e17f89d290b32f7c0ed87f4909f0c0c42c47df81a6463a3c9c0d3004605149e08e048eef062c06d474b9de2298229ac6fb176d122e0e882ee87d30fa411782311aa10fa674b82331a4108ae73c848b04560fa2245c5351d250f6e0f689a880ab187c02a41d383a60a743ef41d39dea0acc6ed41b79cca0b0c6de417f8c3649048368049229e40c2038cbd1170a043202ac1b700e2015402192430c36072c187838b02120414021866925ee0c3c05c821700224612091c2e9061e4bda02ac1d3036e0154038812302fe1d2c1ed810701f219a46bf8bdf0496399a1edc74b00aa01c40e983db049635fc07d8e0287b706dc02a8071024605fc73d874b03a632bc0fc861b07b6399c2458465135d1d2e02a81b700e2048c0bf81d3044e0904733848b0212381a245cbdf0cd10f6e1df920707b6089c74883c507923a4c0838cb287b739dc1e283c91cf2041c65741d380aa06dc038812302fe186c73d822f044a074c1df92071d9e0f141e48e79020e33020e9c1b700e2048c0bf8225045e015473d86570916119433481d307b51cde43683ee83a707c42c480e50496362407c8cc10052074a245c1b700aa01c4091817f1cf607c4112822f0b12186c32b80e5240e3b3c01b848b0cd22f7c8a581d3198203e41258d888917042471343db97be452a12cc007002202e20e9c0530b5249720bfc9a903a607c40f781e119ca05fc76441d39d4207e40f58cb71ce205fe083805b230a19a2091c1b70246058457f830f07ee01c482f95a71de20a62091c3db071501c60db805500e2345409181d315fe1cdca28825907ee3a8c38a817e87ff4ca4109417f80e2015468a8123036e074c57f873728a209641fb8c451d46122c45e869d061e2ddc3cc853108ee185469b87a707fe393428a8007001601dc1098fd90292062c0bf838684b306dc03880551a2a1cdc0e98259276e0c6a39bc38b148e0f6c5ef89a90cd211948a2834f8e6e3a840fc8cb684b3213c8b1412384b201540388d15036e074c57f93b7069e048c1ed93d714ba26a21edc2110432016c8c28c6a82470dfc90f95a70532048caa0434f80e2015468a81b703a64edc3cc8aff0a62096430a861b07160e1c90f831b2b4e46bc14c83210032002c01086fb231a34dc1ff84ae83a70dd409f838b02c2074a12cc05500e234540db8375092a04fcab781d39352047670981f11cbd01c608e85a100e2073c01e800f04b206940db861503a60e2c08a816103f6198c57f8aaf0b0612c425985c083a706dc08e85a100e2073c01e8259000e3e9498181df00aa195c072870706560dfc10b91850cd2040c1ba8499051a1ddc3c983db03a606fe6cd8245037d074e1a6834f02ba074a1edcdfd048e374a0e9cd43053a34f20dfced504a6) (ReplayFast.packedGroup 6 0xb7c42a8785061258541aa880309be202491d86790b862e1c5818e0113ad21563c2837511621c04919862f1006137c35d847f23da21547bbc317227617b40c988c51a6201f41fa967c91631c04919862f10064afcada8855932a26647bb899a8f0b200c03584df06ea1e140b4911109f613fc28092330c7a1904458478586ea200c03584df0d7656cc8f6863d0c82444442a904709f61e12458c7851842411a3c2c6bb23da200c03584df0a822ea49da8ff9002a007c0a48c068a6f066c71e42df8a9e0b7c458853706130cf419c8341061114de1ba8169032e11fc09c87851fe60becb0a83550a6d3fce38092330c8a1aec81c9073076e276c4eb923713a922c616f847f02721aec1ba91ed032e36f40968994907f0bf44ed4537a07a276a21cc47f02720dd40cb8995025a0bf46da42df8a9e20fc16f869502d21aec23f95b323ca18f4320905f06aa411c29b82fb062641dc1a0888285bf306483981690d7611fcad991e51fe64ed4322905f06aa0b7c17d831320ee0d040a18a1d13fe282c21c88b0a0ef40f413689b485bf0b7c94a483f907e153a82fc395161940de322806aa0130c0c4da42df8356003400f81a5026e0b7a41fc6bb23da3fcc41f8fc58682269241fc6bb23da47941aa883f05f63f127f9d5b30c8a01ac38086bb0d2a43b430d8501184225a27f4c4cb133d3f1681e899e907f56cc322806b0d760dd48f681970c8218f441f86e310aa411a41fc6bb207256cc322806b0c8218f48f685e30bde2f7c41f904712d120fe00a800d034a229c041883e9eef04b4b0c4b87829a43fc5c38f768dfb1bf49194f75825a4baa2a7c54f29793c467b189068a9f56d42a74f018a66182a6ced5cf13b52ede265900894270fe40649283094e478a276cf63076e13b22a7ca130a9d13b63b389d709da2752509c93722ae0d540a68a132772499c22e95cf02862774a4489d6942705348ab8355208221ca2a7c54f126f09d44d0454f8a9e535435d834110e63fac17d893718a521ce13a8a188a9f132c9ae87e512e63d8c4d084490a9d1c2619c8bb68a9f132c9ae87e7202a1d5c4d283410e1a153c80a879b10e61c322a7c7090a9d21ce24094ac8927284c2498d9d1d5a3c0450b899d015a21cc0cb87391da521ce43988712766573c50a949b13b13c064ce912b142a187c13389c69db71c1c30f83cc9dab0d047f4449394263674756887110e6124c50787ef0fe21e9476a8a170e020dc484f8341081a285276ac7ef0fce1d5c3f2903506be46fc8db84f5142a530430f89c68927124c50b8b1d031a3b4e13989148927124c50a91210c3e245413f89c69da317c4767c07d0e9e0fd410944178186105a69ec3691a7911e623c92d49d931bec2978a46876308fc10f83b09d5b3674751c2751421367605689e89aff2b346f88ace96bf11242218b5e9ad717bc0dc93fc98c752cc08947bdacf220ea3a6d53529cd036e359844d0dde149c3de40ad930a036c056874d264e055c1b5818f1b3e285c0c19217142a1bbc25a89f70ac2116c8ce8a028e9b267406d80ad1d4624543a687070c3e09a41e6474d81b602b44ce8ea3122a053450a874d08c235ac80392b5142e318c4ec4d6b942a267406d80ad1d4624540a68a131afe0db46b58a169aff284c06d80ad133a28543a684611d4624540a680bf1ad6285c9f280df14060d8c6ce474d81b602b47518915029a21cc43889f70e9a280c22d8d7f1426137c756834713b20c4454a826f13653ab60a689f70e9a280c9f28a17116e24526bfd3e5142e35fc48a4ea3829a064402a915b08ce22e498f8a1509fa424c2b08a1313ee285c25886b30dde0e1c1aa8143233a310c5014e979cea271273ec3eb1cf30ed432a4e7799e603b46b14e75800e5812056c0ad01b631160c783c2815b036c056852f133a28446228e751032584c50193d1142502b606d8a11015a39d613b8914815b26740c8814d1422285443988710a52388450b86ef06d244f441a8837107220ec80a906f0f8e1da4ae387110e164fcc4e383470cf2280c4ec845d028605cc05e8111022602b48c58a1320fa26cc0b08c7d1cd70a4c9944e218322424a3e5c4550ac11d3648a80c10e9a485471087cb14c21dacaaf4e67875e10c406492709c0b06441c54ddb8d76443462940db81b62612530c1610705036e06d86fb188a381402a8915014629840ab836b1bb60cc2530ca0f01b6381402a891529ce1f944b98c4514c22672702c0db188a283c2948a111be311249254ddb86ca355c11d80b688df4ffc23740db8a66376c5078a1515fa285c06d89151bdb539c3f2903520ed036e35b818b01b6252c501482b889a20aa6edca0f142a26740a6912b142e401c1f290989b8f143c288832e9b8b40543ab95bd09ea571a6e0c4fd0a1e1c626c7c6e30d721ab26c1ca152256285a6bfc14d1ad757c4196948e9a8716bc3744d3dad0a45fa229c453259134e6079854c9a6f40dc8c44d219fda525a593d5cf164d2ca619c83411651347e30785b90ca9339e6918ccf983a0e3a660d6610dc52e8e28f8ba297b7085c5ed8212996b354cad890b49967062ca074c9786d60d9478a4c7b88a6492a62ad5932bbd311606a8a1698370da4a794c1586c631ea58ecce721112bf63808a46952b17bc60a4a61829a57c2523c1570a860dc48f68c1b0ca5234e05b88cb8142)) (q (ReplayFast.packedGroup 6 0x187c93383c12c6243942928911122624342668399025a1f248cc848482f70b1439241358aca029c94284df026a13a4392875906ea0c5c38486ef02f619e434086e513561ac41ad830320451c96384847f0bde1ec495f846105f6201c48e89e101461adc1ad812d21ca057c3aa875b0cd2187481a87bb0c5e1ecc3928a0b086e4932403c6ef20411ec638487b1123a27fc4f080a3025a2fac0af47b182f619e43d8920e89d34a142748e73257e1ec617d906889d34a1416284e90cf205ec3acc91d050a26ea274d285058a021429284e9123a27fc4dd80a3099a0e64223806d0f62282c22d8ce289d30d0423f906905f61b8c2f183a31e360c0c45e44899fe62422243c3410dde3fca162c4df0bde47ec18986790d321ba4b31966b02f6247444289ff014613341cc844724ea0b14505417b8a4a105209ac565014e4a1426f81450a4a11fc1ba8a2b123e0d040518135027241044f1815f0d021d543ac87c10fa2121c9188489093628041cb92bf08c217b461e83ef062e2834100843724f2092c6e74135a50a247c0ab84df0a8611fc09a86790d3213a495f913b08c242ac2f687b305961b5c18982d309f613fc50689bd065e021c21b817b28f63c7474981e51d7113a648f80a3111a222426f847f140250f409284cd088e17bc18992750dd2598c50682c588b6474209ad1fb024b09b44de40a78aca13a40a2812529fa3d6c3f290350fce1d5c0538135025a40b427a94c10c3e26fa09acf5b0fce1d5c3f290350c3e424419c833d137d029e0ab86fb08fe0dd434a861f23f6186c61087830c2a0cf4792909109023c6c1c880a7074504966cb8a1f0996278c19c904108fe04e4292837505fa49144038a01123e2ac433c8b59058a10cc1478a0d024a501409a4d9782ae1bec23f83750d2a187c85a91fb21da186c610878309fa185419e8a1f111a1e9c83680a9270e453c506946b287a48e46a495231c812c0e51589e31eea287a274c4e9028a365c7358b029b2f28ac50f8f75160513a627481451826365c739c2731239365e817883b209e3d6c63ec273122d304e139891e89d305142b284e90d6e0d6c63e8a1d1eb61f9481a91bd0e4609b4505862f1376117c06984290bde0c4c44b83fb1ad6304c9fe4c7d8a4a11fc20a902f20d219e441d82fb0606413c7ad89b504ce17bc4e481b918fa086417180771ce513a6292847f14560d0450f84e91112132ca5883570fce40f42e982fb1ae2099c2f789d1210606e4149821921d24ca48d9943d019608746cb4ddf867a0d044e74d71860626f22b2c1451bbe159413a913d27720dd4800819308ba1944081847f24ce04e486f8d7104a637f289ecddf0aca30dca5e512797de37f428a841b0ca1159643981451bbe09d45128f5b0fca40d41af87070a4a1adc735826d205a1c8c43d887913ba26dc37986f10c721a541898565024e518ca6b511584a64e6287fc6b7255943e603b89c4a1cf0c4ca3150e584fe0f0286fc12d13b9436eb4f8762a16b1bec35c8295178d2ede5db89a6a13304b44865091a1ca40b2841c1b918fa43e416c4067898e3f640335077a02a1d5c87287108acb3d6c3f385d30996207c2b28484a0e751547ad5041825a278a81bc35b134a05348208a1c9fd344ac7f48b869fe70c0c81044f7a6ee13dc41a4ed1834e069410740e18d6e14e4940814301c139ae0968db5867236d26efd4d50a4a377c723c341205e380641a90152a79377e0a28db784ea28926dac2fd2b6d2e1e4cf89a7273a2692581c9e313c2276c1ad939495eb4f345f448b18c8a435243fc3031fd51cc619e83410799144ea8684eda06e460216fc5670bce4ff20a2c2df028a277c0968375063255dc23f9688828b051416f888110fe13b4289949b144d144e16f814509da144c4d1834111623d8c3b18757029a09b439889b89163268c9f28a0924d6246a398d3e5141211fc23395bd139a06e49548ed113f9144e16f8145163a0634139891a89db0b7c1bcc2751441051623f814502720b7c1ba95770632277c09683b713460d5c1b88dde828b0b7c0a28378881b166c1f7414586e20b7c1ab8a1b10fe22040a2870102ae3bbc206826d207a09cc4dc82fb04ce246c17695df037208745f48e6b041d103643f8881068210345134145828a0b7c1bcc357143656744d1414582ae0dc438084ed05be0dd40a2957706323bbc3988379027a2bd42a7437985be0514abb83750632144c398414582ae0dc438084ed05be0dd4777814511620de409e854f03362bd607f8217106626e2458c31d040e2f6a1bcc37506e2144c0cd83788a27577c3c291ed01a61b047bd414586e2055c380837505be13b47778af5063a2f6c0a28513027a03fc2a7414589da0dc40ab870106ea0b7c7778af5063a2f6caef8283116201dc0a28f7b0d8247920a2c0d3234a4bcc085888102892bd63df821104ea2bd2398c47f02720dd40cd8db5025a52da289c37503361cc426281830a261cba4ebcdb71c82120472348b186ea22c2276c37509da22c60cd8b1c8a9f153c82c44ed89da21561b8865289db13b4401c0d30f0b47b42a7c371098a469219ac37102ae0cd2276c5af1ef6577a184c1f313510b7e2a782df09be200c3c2885511620c241ba8701246618bcb0a83552a760c5c33c8b8713ae4fa4064926b07f213b43b3890d0f8e556446248b18a9e) (q (ReplayFast.packedGroup 6 0x27fa181c69b068209d47b18feb12e60bec18187e5136e558cb0084d113f50ede4ce95cf13b107ce56595cf164904d6053809b0269051682391fa826b0dd40cb8e4906822852092c449207e3d8a04dc0a7013604d40929569122a1c1c751861f02890496053809b026a39cc0f98125297a0d04377852d21560d7c1db867908290ede29684df1816164c58386e30d624f9a1ced5a31ecd07ce0928ea3142a14a41ad9069090e0bec1db89b2824b0494417852d2b6a07cc51587090a5620ac51291a9215610bc22d8a01014628342028679247a1f0c3ab90151fee444a0f9c52d2b6a137c34d8fcd275204cc1ce91a9215647ec8bd8793010a28ac4de834103e50e7641795b514562894295834107391056295841489e7136c34d95f8826b201c04d80a7026a55a41ad8915141e539c3f287e70fe240d43ab87a5205a0a14864827f09ea27644e3910913661a5409390e689130d04a7384f31ee21f9c1cb8127202a1fcc24b4135813639cc04d8807014e31f428f88f709b60d0437784152a9a19e413994bd121a122409a8267121523de48a8a0f29ce1f9481a902f142913ce05194e72cca1f9c279879b1ea9201e04d80a71da655a440383412b6a28aa403c0a701363b4c40395b5105e213e051852909b6539c7b887e7024e1d5c3cd9015222613cc27a8f55072e125c33c870f145520beada891e900f56d4390c27312e10e760518bb9105d026e053809b0e420e723d8c80714151c860c68eaf186e4a1439094b50f62282c511880793fe0d6c65c47b18a56391a390cc370a52391c50a439d8136029c3909569073a377c1a087b10a3e1c24344869b09b60c4c8f3813503721af451193fd249617cc22789fe873b0e743d8884f100e1a22427c35b0d6e147c42789e121921e743d19035209e46f48998a0b09a2467c4ff484f86b6147c83484152a9a4c1417d867909a209d44ea89dd284e3f2a403c37520d2121c5bc439d8f620d7c34d84db0d6e201c17d830311ee26ec427885b04ea44a44db84d1135e40e42f6846509821af41f5894b073a47444d848f78d36136c47b8275144604d413389ce91ef1bbc817903520a5201e35b851f06fa41a4a81879d0f46049c81a904f20aa46f4391854d09fa282c317842f01a610a23e4c34114391ec63d88a1d107e41a23d8c4db0d362874834900904ea099c50c81351391021e48080868f3f175c1de475b8c761f149bb47218e42283c1ad86b713b23a8c864894b0f3a1e8c5019035209e034c391935d0c5e134486a89f68e431c8437d81571842283c35b90b51d4657ac30f861b140643b406984fd22711c8650a835b0a52283c8178487260a20ec268904f0a9a10cc50189b3233e27da04dc09b0e421d660c6907e8e4b11dca778fa88e43029c092d5b5142d026e05395b5024a1c1c47b8a1f142e125409380870a3e278c19c82fd06ae0df43cf87a30eae413c0af854d015211244e8861f1449021e37d81571842150c298815708ee1bec28a84952482012434984db216a04c48188fa729de41b42c180870bba008c373809b059217ea092d5b5014e1c840928a1f0a52278c1ab82fd21921e743d18787209e44cc2a6841321c610cc0e88a0d233e26f2092ca1709b61a6c50f8a2b024a17bc18981350dce2744a138dc50fce104a09ac5ef062604d43734721ab6a36da386c2571d791a661a0870c8d1309b44dd4565873a125a242d03b2191104e28f913309a228021e0c4cd0862104a0a2c27f0799029e139814507821cc41a080a7090a187c51344a9824e3f8a0a2c4a9028a029c13a8a21078211fc2b28361029a1bbc9fb4565944e44744fe84e9a8d60e6478d44a9828a0f040538525090a268c48d835f1d5e44845048a270c761bbc7008720890b029c1bc44398a0241d21e0c4390952121430f814507823d6c3f29035014e458451044a9867a029c4e644858682029c51344398782051426580a706b64c1481e8379144e099c30f82ec8783029c50d4145828a029c51443b7aa9e483c35886791e8d0bde0a690db1ec50b16836939682f71af435c9414814f05ec2b280a7028a0b141db83c106ea5a6424283752d32065c17b43c185f60dd4b4c899f06b639ac81e8995067a187cae943b7934e05341ba83b71ec6278c3b1861f29be1d5ca608782858b05ec0538145058a0f0417d84a902860edc7b189e10eca0c4c837882113750f0617d906913490b164d383b713c60c4c092417b8aca029c0a2837502f60b14b4c8197078210e4242d2af076e276a1e0c37505ef187ca6f8783067a3922162c9a7111222341db89e31a5642d43d3417b828a1594053817b058a0f0495f848506c211fc895814313fe26ec35b91d3253a0e6418182f70f9a3c1c7f581e1246248a4924815d1a2d12164d2906906b30c0c4c842c5934e053451583591ae2050c76a417b828a159405382c502f62edc1ba80e5032611fc9078a1f257e497c23f943d1ca50b161628145014e2edc2a283c0858b15940a282c502f715942f780a70a4a0d7c1e084df257e483caa796632cd619e435886b91e8e17bc0bd888508ce597a1e0c1451fd240da162c5ef08fe0b1458184df241e553cb3186b90d5a16749fe42c5943e483c34486990bde137cb3182c52cd635ac31585792cbd0b16233891e826b1af46b540a78aca029c09a93b908b610bc88e8707250a) (ReplayFast.packedGroup 6 0x14b426b885889f3029c362852d09f104d68b996a6814f029c00a81350925178e0a190711ec504d6139813482ff18ec3e291bc826b05fc00a891b0eb204d20bfc13506ea443c0bf44bfaaae093487f44a98b2617d220bc63b082d12160ab870106e20a0c480950c877b0fe446643b789a252c21c0cd9b055f091476c4135826a05fc00a861f04ce273209ac015026a28a41af8a1b0a3e0dd451383410dde4074157867904da099c17d89b9139a3d640dc82e3245a049c83b8834826b04d40bf8375077a065c82f8381014e005424983390682289c9db83b6877b05fc1ba8357077a10160cd870106e2055c46a813d21123bbc32281471c3a2f9c1208e28877b05fc1ab826704da00541ba870106e2055c77789b9139a0de47ac83191e090de61b8870102ae0a0c65d95df17d2087410f8293052a4ca41bc4381870200544d1840512350ede46791428703147c00a89a310fe05347b189b90ec625cc3ab87e502ca44cc2a684d1013e10bca6389fc86f30a0c5ed85e7232d0d665b88ad322562dba181c2491d6505fe00a8378826b005450d409b8d760d643438302802b029c04d801502fe04d21adc14d116d05fe0bf8375221e5a644ce871b1b050c0e82195b282ff0dd48878a1702fe0d6c1ba84df222213fc27e910f27ca585c58692330c5e18f4320830307023ddc95f4381829a27dc7338a02860721c4823417f82fe137c1ba91110a0213fcb4c910f068230845b588f5060505fe1ad8375221e05fc1c0826d15d50e0640482fb1fd50d6e1ba910f13390c0e35d86e10bc625a4a9d417f8bde2ea450b4135802a04d4296809b06ea0c0c0bf835b20024ee43498495248211e425f8193171a012418b810b00260e9c8f88f9f0ace469a1adc35b07020edcae78b30876f3d8c3b5883d205e28921c0c52d0d762c1c629435b86b60e047b1876b107a573c8b08b34870344ac3b0435b8a5a11dc29e83750d7658547bf8b0722ee11e40c9845d0212302c33c87f506b60edc0938bf11f3e0e021dbc7092d0d0d6e7b186990ec505fe09a8015013605fa181c09b126d05fe34d8fcd02664ea4296837508f240c209ac0a71d45049635d84df221a3a7a00ac015024a04d492083910d26185424a93b71c9e05fa09ac015024a026c0538135076d0a1e5b194bf16b904d61ba861f29be1e0c17b82791545049604d8015014e04d4092828703e6125409383030ec21f24ae689dc8607269c6da8994850f07cc24a81271b3a2ad46da8ad683e71a4c29886f50e31049609a828703e6147c0928acf06b60c0a143c13522ae0d5414383030a3e04960928b268607147c5668ab308921212143c27516d104d609a8303077a12a439082870f9209b44db47c98a3e104a143c9bd050e2892390c9a1050e2642254c375032e12a418984950266049c920851f0e42466c7f18c0f067a10bc228903113964c7403e81b928e91c8628f8125144912a64d389a10913147c6f843bd826a0c0c28f83bd142e2844209c449181d0ef628f8d7e86071bd485081350606284414389b28607147c34a83132c0244045af84c90a921f944b98f63133904d609a8a1f0517267c0ccd19b143104d637a90a1141d007e35d95b30606306200ac0a7013604d400a801f0516066463e851f029a0dd44399615077a0d543f690c910c90ef626d85410d7656cca9d93e106050666145801f06ea06641ba89070826136c2a086bb2b6654ec9f083590c8a1a1c06f90431afa030c457430386b2591a145cb29077a267200fc709003e0a2c18184058a3e05347b187630eae05944b987e51a710c0eae7890c8517367400fc9070516268200ac09b026a029c18180150682007c7e2814d06c2050c0b689730fca1f2428f84050a99007e00a83411da628ac34d84db06822fd435d93e106b2220c4b44015802a007c0f1851f2016303c202c44b1239078e38d882e803f00544d2899d09b6267c2448906802b078c1de84050a3e00540a69665123d005634d84db08ee2fd435d93e106b225a400a801f0292301c322923309fe12a482a44058e421a6c26d8bf50d764f841ac887512d10ef60a689152cca283a0f1c375033226744cf81e3109e25020f1c69b09b611dc5fa86bb18324f841ac91e721ba021403281e312d10d6626d86970bc61b8209ac09b06b204d420283bd114d23de88a84a2919b10c48da48a7882621ce6ce87612016573c4f04761ab9e278a209c9a7134a55344ca4359826a026c20283bd10e60d642098341145630e426889ff0ec21a22209c4130ec2229c43f89ba914f402c6b88fea8ec3509c8f34413882628ac5e189fe8827402c3b0841286b3269446683bd06b2229a466c3bd23ce509c4cc84d1170d229e83489a690e7026c09a8405077a267c417ca1d100f05348358a1e877b0dd440395b30c82191465d86bb0a82136c23b81972a761a1c34b9043002a006c00f80e30292131c1de9039278a0c5a403ccbb0d76150426d84770d361b842f18969002a007c0a48c070fe71914ad941e3834a078c45347c39f76008c10e8c2c8d33405434c4485890a1532243c32b219a0cc220ad12b1659101604d8303126e09d4ae789dc860721cc28f809b06ea065c1818415080a28ac51190ff0cb6303a20ac9a506ea065c202c3411c910c0e04d8873026a24dc34d830314463d8c4b982870fca26ec46683132c02)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x149433f89031bd6170c2e386510e86279231cc1570df6187c00a853d214a27cc4f6863313a627bc18c83011dfe194420d8eaf1dfa113448746378146253a19ec637067a287c64b899e8c6f0cf427cc01513d507160e280ac89cf14ac85c433d867a139c1eb89a3134a269c29586b706ca39248c88f15032220d41bf890704de405413b89911fca1f3c4d044e7802a27c44f984058a561bbc35b8365232220d480a8710867b0cf41eb89a5134e0c0c4ca43d7831e39221abca2b123e20ac51243418a5619f480c433d802a27c44e989f3060714ac33e8365203106262a1818885ef06e410942df837a0b7a176cf2303db1d1c6cd417f87323d520b6c06b01a616cc67b40a7844608941148e072532342200ac01503da029c1ba816d032e0bb439c817f13260cf418142ed82da029c1ba8015032e07b439c899e82331bbcae3401585ee099c1af80a70d6605fc0b680151392218442e82ed09ce134c43a88cd0ede525c2c287e50f0e40d476e91bf0c6e18e412686f102310bde133817f2d0605fc4e8816d13920dc443a87f10f4a218c42f80a7213e54346ef41ed83da0d0443a87f10f4a05fc053827312160cf440b41ed83da0bdc0f688750fca25cc1398f1085ef05fc0b689c905ee267a0f6c16d06ea066c58e8c1282ff09d40f6816d06ea065c0bf871b06be251a0f6c3d706ae029c0bf835f236e23340f680a702fe21d43f290351dba18bc8db87e90f72134c35991bd080a187c053817f10ea1f9481a86b3237a3b7431791bf0dda005450390a101a63db424989fb28d6094c1cc8da4880b288c505830508be446c36841ed83da27721ebc35707ae09cc48c43d7814e05fc1af91b70c3e39ca1abc16d143205b4053817f060a41a430f8a1c868305b463e433987ae17d20bfc27502fe05b41ba8169032e029c19c88750fca1ce44b9814d02d2498c788433982fe0ce4053816d06ea05a40cb948d029a287443a87e50e7225cc931891c82ff0d040bf83570c3e26821abc6fb02ae308430f8a2517d2577c10e837110fa055c43a87f10f4a1fa43dc80a709a63bbc35a830504da09cc84f86d1136e2464a7c85c303720a4c1ff434182fe0ce60b6861f143105fe0b6837502fe0d043848a2b134a288c380815706e23bbc1ab840504da0de44dd417f82fe0ce427c869913421e148f688552bbe034c360821f0c9d1a660b680a70d320c0c4cf46998e0200541ba815706e23bbc1bc894b063a586c77d44f982da029c50f83038fde1a643f8417f82da029c00a8375060a0c640bf815709f20d543d187011dde0c0a3d1c9e31456165450f44f982da0df478287a306e2413c43a8a1e867305b41ba960882ff267c4d28595132905b605384f9002a05fc0b68493099e0ce4833473188b6226a344c4c127a50ce633c9251014d05fe13a8689067205fc4d0833902fe05b488e89988d130ce40bf89a1077e13e400a849302da187c39884e882ff09d4344816d0a5e05fc4fd9595297905fe3d78eaf0d1209d405386b302fe281a3d7d4bd0d1305b4890816d0e0e187c1e687310bc758c425f433982da0ce413a8688867313e400a85e302da124c23391d7096644843d793e5197645b4320863d0672187c398911d20ce1a7c45792a911550ce619c89948f5f178c0b69121134d1c865328f608d1326847648a248bc705b42f1870704ce0f322f1c16d0c3e52f225fc0b71aa505b60b684bf0bc6272c344816d134a288c75795ab0f611a264e580a709f2005424984cf0bc605b419c87210e621acc4f089a51d5e0c1450590b30b8605fc4ff868903723b3a390c16d06be272c05384f9002a124c26785e30d660ce44f089a51d5e0c1450590b3237a170c41e87a5222e26ec13383cd03723b3c0bf89fe8bc705b41a080a709f20054448849282db271c4e58721110a09d451184670f5e1c84515835d029a050c0b689730f3a1d943dc80a7099e220c84f86b5060a178ca4b87310da20a3c33c861d0b86416c33449cb84e61c8448e49c78e4209cc515891d134a063458e472186821c824d9c0a31b911c863d780a70cf6133c39047af89f200542494339814e13e400a8493025a0ce4185829b02724a8c6ee44f98f5e4edc27c49b1a5b60cc23d7c7af1362029c1858339002a0dd418c8f02936309d44ee47af814e0c1427c8375002a1eba4b8d1eb1b59230626b852d265a02cc5bb88c08f5f135c296855929464464887870708ee14f40ab86fb276e187c28a83192a460f3455786130f5d25a6151933892970dd460f4937886e42a219ac7010669244e0148bcc8e071c0c5eb49118d722f1a437c0f910dd240607f8e3891ab0184ab848cf8b12368a466d0cb014d229e0568a6a90ff01148bd463f88ae18fa04bc503012d21d63f780a6802b1b1400a48738c8218f4322806b0b0521c691a863d0c8245ac0358ff490cb0c3c58f484f8d265202417c30f2825207636d8dd89013077c66e47ed89a25ac23e4c43125c513e627c907e8f8b4b3c0758d2e897f029c18284be8f073d4ca6144f9814e0c143c184f914561f144d284bf86c212fa3e2c783031a39ca3c1c4f9014e0d048e68783014e4ecc4d34783814e0d040c691cd18251d660748c9489f31d6427c47618496366a3acc7010a5a0dd4523910e8e43525c40e86998f4a427a27cc27323e645dc29684d722fa042427c87930c52) (ReplayFast.packedGroup 6 0x3af48ac8f2290bf45dc78f92491e360f1c53c865d0cb63c8479185910b5e525430193b90c45217604f885d0c521c1c29786fb0e320f342cc8f9d093121761768cd7004e178c072866f0446027c42e810320fe08e4a358e991e3607bc0ce87730e9202ac0008b7b07322a2c13a88a690bb178c22e8c5f18c2366c08685550fea093c78a45e38bc6261a3d2c4f91db11d3e480868b84a23c522f1c5e30d1602dc43a89250932348c01e9573163618242ce862b223a494c9db874e8d17178c34587a5215611842968f1f1056354c943838184760e02415c4011f223c6a3d2c5e3115e1a2c43a885c8d17178c42f8ed90d16354c943876e8d17217c43a892f0d16137404f823f115611543d295df105522ae8eb852a90bf21d4497868b043e2c6c455885f04e214bc2968923288a57740b093fc90eb178c31c8f1f10ea118445786391e3e21d422d85e301d2366c02b8be71db2198c27c48758c723c7c45b85e310ea22beb038d5290eb178c0748d9b00ae392445780808bc7335c2f180b71aa603bc49284991a46167458d86090c564474495866f1f3e21d22f1c5e31aa608ec176c2ed1db122de7248555115522be9f8818f04e609dc536474f9e3624ac1cc89148bc7335c07785e310ba137485584610a5a3c7c2008f1b0c2e48a474c81ef12461d3c2f8936b09820ed433487a523da195242ec66f08b6198c3d28f2310aa22ba2f1ccd701de24bc42f82710bc6248c42e88ab0a5e14b42958161043217ac74f485d81de1a2e497868b10ba3c7c497885f0bc6107c45b83808bc73c8ca0b85e2916f107c6cd824b049e3af478a85bb06da3f5a457c92d0c7624d244dd177113519be8bb866f1e3d22aea5087a515fa19444158f23150a18ec54d40898112039c055470d8e1a366a44dcf1f1aa619be200866e9123107c7bd47b18f62261243ec98100da25e243ac66710c1218e1268ebc90c35694790485f84ee09d4494485d889a111449547cb89ba1f2a415c6511e461d76319875c905310d42228b568c6b18cc31a8b66902f1ce44c547f1848e3b623ebc90f13ca01b44d647d5933201b44c847cf8f9e02fc064895a8f9f24ec0618aba8c7303cc07680f50c711ec64c5898f2c3e26323d2c7b10f49097612e8ed88f63037c6cd87ab817e032449647a59466248406f87d68f0728c41cc8a348ebb2a6c31a8a868eab0e6453f42ed8482091412382ec8e1f26741cc89988d17258c2368f1e8cdf51ac78d46399b362e446a945e38c6624d2295cb1b0b3a3b6493b84f9848e3c8a274ccf51a1612046874405802a028c49d43578462381a1a0c223026a135c296917720fe119c084835a860700e490c419983d239c20afc15f0332276a175c783156906660cc82eb02be0d5c0e29569080a28720ccc19905d6057c1ab834106050d6e111835a8683286c35b92f5060202b41a0899f06ce1e8a1a0c53103160d02181c15f06060d5a1ebc56b2c510c0e50d8303143906660cc8223016e057c465891686831bec1b590f1209240ac25a868b26890bae27c815f86ae0664111815f05d614bc31c852b015a02a46a980b722fa13a44ea42eb87ae0bac1118341117218a21a0c2230bc50bae0a6834105d627821a0c52b06810f5e31c83d7132918e60e2852b844658442f14341815a1aa409c812d1bfe1a049698a2682cb265441489a482bf0d5c0cc815f029a14a4054875502c9057e0cc815f002a265c4e9834102722ab46f743418a5a0d047bf415f8332057c1ab44bf87322c3a1adcd1529de3e720afc015132e27bc4e986b302be4bd44f4415f82be484c1a0c18d002a243c0508223097d057e00a89d313de27c429586ef068219f43878355105a1d743ea90e113d241fc296801513e214ac0c6890f01422c8c0af814b024e3f3433787aa86af066450f89e30f4a0714111961111a6247a19ec3630f45078e13b826f15d9066619e83570332287c31c81e283330d6c1ab833d03322c2c5848afb06ce0c043d1cf03283a3c523c1c415165506661ab833d143e1e0c30f81988f07286c4ed87a314391a6635b916125b256fa1adc4f906af0cf40a683570a5e0d6c3c196130d32278c45b890c8f5f0d9c9fb4783829a1bec3c189e3243e22dc702890c8f0714bc29e81c509ae584483f86311aa6028c48f891b06ce0c0478a837f1e0518c623b878286b71e941ad9001277205a400a9699032627b487f845d0c62279a1adc7a502d200544e989ef06320c041b383731df50d5e19e835b06ad1d568e9875486b71ebc1ad912b038a27821add61122560d6c48e435793c60cf43d78a2b06ae247c0c89611263e02b409c9013287a1a046ff925f1bed0d5e0e280e506ae584448f917708b649ac50647af8f4a053400a906b13e11e9600a89f28f470d9c1a0476f848a366a3a3c6330c762d023a1c70513611c2600381bb21f11b4608d93448c7300544f5869913b517fe31d843701864f3a19ec33d0bfe267c4e4801513d6276c0e2836b0df6055c19785310c3e286431c904921e212d494993468c73062ca1945ff8e0e0f342ff84df0c7257fc4ca8699aad2071231cc015132e00544f989d3277214bc29e861f0df6055cab489ed02722ab431991268bff1c1c1e68639134e14bc30f89a10c663c8c3288fcf294217fc790463987ae00544f989ef0d66274c30f89ed0c6618e44f48139155a)) (q (ReplayFast.packedGroup 6 0x3b6478d83912452091c79186610b5e49dc57f8f60835f3c7c0ce80ef0b3a06940278843080210cc2248f1b125a24bc914804b07c218fc2f886610bca512c49181cb249e1a3c0fa823909fa0ff478190f720a906767cf885c804f335c0188d530002009c1df80ab1e4207e40ce8465163612644e5419d99ae00040188d5301de009c0558f2103f20efc2ce819d124a26c424c8f230c1221d43158f1b24524edc8b9419d809e151411182390da63b6427c8d9a8157199c58d88d2804f335c0188d5301de009c000859d1f3e3c6c0ce8f212b4a161c3fe8745015626c443a8f228157088c11c80ab01163b620cec04f0a8a199c58d84691db2091c79186eb083e07fc38640b58b3a0694740862a811310cc52a4031800222fc76c823d008646b43b7400199ae317c6308e9903de1cdc0728089077e000478f80b51aa6348c018889b1e361dcc1c8859b119e4df49c48f210b1a0a6c1f08f250c1a37bcad382b7035619c478186db22ba1aac97d848d0b060a640ac8fa6816b335c39b808900020efc74c819d1e420fbc02280b5044645e41c740b583de00a405a8912833b00040278ccf077e3a640f7802918be318448088af033a3c6c1c880b5270606bc2c6829b1e4a18346f795a7056e06ac3388f03103a1b6c2f08f61269d02d63b9873f0169067607289a880030efc0728e9903de00a40ce8d531a4600c478d83dd1e42162446787fd0ee61d14000419d9d3207bc01480fd1b363d2c39d87410eda1f740ce8f210b12244c2d28223128e0e3a0cece9903de21fc12e8f1b04460672044c73701ca335c74c81ef01123c7c1768d531a46043c2958f210796233c44d87728a57348c6a980e51d3207bc014804f0a56291444d8a53089223cc3b9877d14f2034c0d7828d0c3e17bc5188a7d23b629ea295c443009d0bb660e82ec81131cdc66b8e99005214ac6a98d230ff63c8404488ce8ff71cdc2958d231aa6335c74c81ef00521644333808926fa06740d7858d1e360a6c792946b20624594948800b0532569a295c0e519ae3a640f7885f01fa3c6c6cd80510a563c84ad2895b04462dea295c52b04b91cde66b8e9903de013c2a287371aa6348c077892512461fec1df80311e361ffc78f889b08921dcc49788cf0be23c823ffc3bf07ba1ffa3fdc04f0a361514495844309a23c7c2a484730fce199c30f879b202a3c8449983c929591cde74c8cd7009e02dc11187fb077e20ac78f863908661124496892f0766240439b482b9d32151445587ff9e421ffc48947fb99ae013c3fd8f1f0c7220ac49547fb99ae151445587fb1e4127661ee8f9e939719bc3698d9a81131dcc3a480891b3619be0818e48816b3d2c33740b18072041c4e580b1016a3b64046876e93971514083823b1db2091c791866323aa1dba4e3c6030cd126c6331921a805700ac2c38f4b24121692457c5911e3e2404313921b0c0e3c8c927865b115d26a60f78b7b00a219ba4adce990b12335c02881ef00523c6cad28f4b16f61d041c787dd0b4a251e7ed8f2284bb164433386272436182412e8f22920307bc33085f11e4626a43f8c23b0fe11ffe2c481ef00521dcc3ba873f0fba3d2c2d28d9b12023c8a3fdce990b12335c0f7802908e6198c791885f1e3656942d287fb0ffe1db439f819d1e96088c1c795651b3522ae74c85910cce251c11188aa928f21fc78d858f0a8a199c23983bf03de00a49c187730e7e3d2c6cd89011e46091c60e8ed8915f10cc582489b804e1d2439f889b01551b4e01380890da63d2a000c73f0156000403741019db222bc6cd810109f3240427c48af8496091c75e88af1e4524ee4668d5291a7234c76c4903919e07c43b987750e921f747df85a51b363c8c08089018cc647523fec1f90ffa1cf42d2806f1e963c8c0298d9b0dfe3af2469c2411d7a09142da81ff1f5e366a018cd5301de00c474c8d2303de06745bd877300022ec2466c4011e3d232e74c819d119e078479082051d7922de6a98031009e151474c8d23116e1dcc3a48fbf1b360e049368f1e916f067446781df03c23c8475e8591210122be0fe8b8291370004078487583f2091c76c86090792161c2d287fb0ffe1db439f88cf2b0a3a646cd82391f91217e2cd920690570f2c1e38f212c7a3c6a337cd9b01f639222f1c23905d910361298f22870310048318f1a809f261c2f1840d263e19bc07d8d9b055e178c206931f0cde041466b8381009e024445f80b91d3201140f78d3112f1013e20685e3263e19bc1c0810519ae119c8bb861d015e0eac0278f1a8cdf178c1c084671e3e45dc6a9882b0bc60e04233866f021e5594176466f9aa6178c206917d09fa56ac1c084671e3e45dc30e810f0cde21762008f1a8cdf13741d58c2727ca59347e792c6881b178c2068cd710ba178c1c08467113510362f1838108ce3c7c8bb840d1aa6492478d83c71301013e2338f1f078e0394111823b047a3b6474c81ef16f6013c02982471d7a4614791440d8bc60e04233866e8703178c1c0840d22fa4c7c231852d020a3c7c4158d52881b0e042f1840d1aa621760828e48881b0e042f1866f08ba04046cd8875055d0e062f1885d09ba4c7c23191d70c52103407d83808a5708ec157440d881a14ac10f823e881b188caee840c90bb335c42e885f1aa522ae3138609071d217e2f1885f0212392243ac24b04a6) (q (ReplayFast.packedGroup 6 0xa466b804f005e039407a8f1f1c92475401a868b1e4500be028802f1e3e3c8432e8029000200544af8b51009e502c78f8f210cba000400a80d3158238647244051809e02ec02780291d7a092478a8c011c9100be027802f0dfe3c8c01482510dd500be0278ebd00a2084c43f802e80a33af43cc804f8052335c00080151b3603ac0278f2100a23c7c32e83cb16a2257c59c810f07de21b41d9940a80a3366c2068b7f009e3c8466b8d9b03be0abc8ac8c1d0fc6354c11c8e99119e1dcc39f91850c725614003845920625692027cd9b081a335c6cd80eb0052000400a87611d7a07fc101804f1e3e0abc60e810f12be11244ae404f9e063a640d385af0c061644000801518c2317c157944122b21f8c20d824f1e2a0c7c41587270e523bd49af829f24ee0ce438b885d05b6231a014ccd700ca00a40fc81f51e42198479182510f4500a60378053009e01bc032805319ae103407580510cae000400a86630cc23c7c79083cb00521cfc3be828d048a088c3f18ed880df335c1738f2300de03940778d530fe202da037c2e71e4601bc0ef80650cae335c000801501e2094c79042e780de059c029406f80ca014c66b8d9b081a366c075806f1e42077c32b8001002a198c78f83cb0ede3b6460e8d532b0a1cfc3be828d04461f8a037c66108190196029806517a201ba032ccd700ca3c840fc805300de059c791865905ce3c7c1e582471db2559443f8c1d04463a6495b8d5285cf014c0378cd700ca3c8400082e701ca03bc6a98e49011a35ec23980b32a464874021918709b2071474642e782ce3c8c32c81f900020054129c2471db2559443f8223102a3a62037cd9b081a366c02986030b76093c414864c80cb014c2da806500de3ebc078c05303fe080ca3a406f9e46094c6cd406580ca080c1c1836d1f9d014e75e85e51d7a335c03782e71e4207a432b8053000200543318f1f01ea0f2c1258d9b01e20a3412087791db21cf460e841e85cf19842f2406f9d7a179475e82e70ec2335c0f48053000200540378f2101e21d4c78f80f50cba0f2c146938f00511d4e12488292bc103c61118de9071e1d4c24c406f8b2217dc7e7402981e201bc6a9802905d23a6220fc0f11aa50b9e0ef8cd71d7a014c000801505ce107c78f80f5049a3c8c396889b1e42084c32e83cb0ea60a346a98bcb0ef1226e7e7824910530db478a472d8446486a20fc2e716fe3af43cc935b042e0bec2f28603083e01acaf090b10e021cb41aa87a28f331794301841f2415010600580410f31095e12b882890ff08e4ab245718ace15c243ac59d047a18aa3bdc5cd12dd01963bd80170b6a3f4c2c885f909c2069c3018f6f274241b403245718ae218aa431c6090472167476b485da0da3fd433b42f185e22d842188b649057150474d48299e3a334c1e48f168cef449433b8f608ffb112441447d58faa1ff240ec03d039920562c480291f591ffe02e83ea8d0f136c34386e08ffb1ff4677476d8c121db23fec0ed1a95107620e86128ff7164430481a90bde175c83688150b06411c38147d581e603a46cc4231982208c45d3476d8df6308a3a9d2f725760ba23a7ccfb1a9212046a847458b823fd23a0d14122d91cee2cc8e3680c303ec030473797be3c8a336c66d28010186030817d28c11c3611182208dd73c5401a8e488da713446b046398c725612355c5af112118e61df84728bcb093479145e38106174602c8ffe8b4b25840368b3a8b1b3eac35092288a572ab44e942ed802a262212fc4e12bc6405c73c425b85da3e1212bc25b1e320f2c668425584aa095a12dc3c5078e335212ac25b1b0e09546c4425b84be096c75342579b2a3ad412b8ecc84c316a42c485cf04c24df227cc1d503ae004460b448d88ee2eea234d43b1d1619521fec0bf0fa90f863328c6b07c10b160d2906d058a411c163867687cf0044004808287c3563408743dd8d0e3f721d3c3a704e609b449143a7948609bc494438d8a82083c4e2935f0ea50e062cb8734860722d437142ed8a86566215bc5b70ca90aae322806b0c8218f48588bbd189109766c08d8d055635b2058c0b11aed07b61818218835f12e4285872a833b00b45d34101a4520f748bb40b598ba315c2408be4816303ac6514089877e0e9a015c3c90055013e5e88d9a805f090476c40018002013c017859d007a022479080b11e3e18e432e82ed016a24ec78d83d50202072c03e8925125e12642198669237224b2080c5e3005d02d61768d5301623c7c1c0800081630004017803d0b3a02d44d881cb01623c8a05ac001005e013c2a28239020102c60fe8862815708f41c64089805e00045c083e3047a3c6c49d80ab005f000474c80891e3e0bb46a98d23005e100478d83e320c63c841df865d119e07c495b87730eea3c8c3a487dd1f7e17440f640899d32000402785450162354c691802f01120efc1f38f210b12240a044ce99009e00040588d53005e348c8318f1b119622dc3b986630e923c8c7df8d9b048e3b643a78e48806348a48509172804f00a45e289128003013c00080311aa6009c78f819d035e0fbc1c8922909b2405c1f983b50bc602d40448609093106be66b80010062354c01381af021e097415b956509310ade0138f1f04ba3ecc791865b000200c46a9819d119a2964a8d8f1a84bb00040188d53004e16740d28239119a) (ReplayFast.packedGroup 6 0x274c4f986b706ca061c4f787ef0fca1f9c81a87570e3e187c27a95cb1381061e00a886b10d2274c0c3872913d2207c922867915622792244c44f262e147c00a89f313e21bbc1a383650fc61c42227c087262e1c3a204c36510110de600a931713da12244f94307889e171c97642f586ca3cca12fca2b068e278a127c5f300fa580c1fa946682ff17b43439414810f033c00a886902fe243c127808706e2144c13b89ec810f0054067808713de05fc3f787e70f361f9481a86b5121e27cc128c3650e3e028c225924c849f033c00a80870a8a05fc0cd8b1d04be27c20bfc0cf002a021c4f784d310d621a40ab817f0a3e093c37d86b504a20dc45f495df0a263bbc149821d13da4d9c3f487b9226a26b40dc932917b6083c224864884a3033c127817f276e187c17a424f819e005404389ef02ae05fc4f884f306e21c045f495df1dde0a3c10f94b90fca1e1c3e0863f06f20c744d6830709160744128824f0812361231fd1ed0f0a215436091c489e7033c00a89f1010e097e4f78c4b13e5021e0678015010e27c412f890f2b6a37b44f9408782fe033c30f80872b760bd212fd5b5019e005441189f10a3e20b44f9886b10d244a44a684d113ce2794069845f21aa18fc2f6825f00e613ca416c9f31be227b2411c0cf002a27c44f484cb2b6a44a44f94409817a034c78989e687830c4c171417f98aa20b400a80cf13de27cc411817f276e27a20bfc015019e0d9435981570782270428f87ef0fca1f9c3c390350f3646fc39184f10c5e18ec4f380a902fe4a7c2fd828f091610244d6417fa0f65934487817f13c91026278924d0812112c2218397121e34c44f2482d82ae0f0406780151046537c34a86fb216a186c6e08c210c2a21ac4f987a720da0d9435b8e830bae43744f384b11f1617045e8842c9047005406789c113e6208c4f842f5802a0bd44f647bda46a3ecc37143c1819e00541e089ec85eb27a483989f2819f20b442e87bd019e49a402a82f51379033e3de80cf10cd249625c8f0090cf28ac4dd882710cd1ef63de885d0c3e2492495c9bb10cf09bc48e47bd819e219c3de89cf24d227423dec86721b2033c42e854502ae0dac62a8a2b00aa186c37d93b7016e02a41978331015a1ef416582c9058e3e8400483ab0ebf1d7c49583e890cf033c00a892d139e0dac9db8866925b436442e892500aa055c1b586fb016e0cbc1638d22925708bc2408d1a924b033c1b58147137624460e883651d8106c618381b08d8f35946a286c71ad1240e7448f0292030dbc1c147bd996a00a2155c36b14ca1c045f495df281a194c16582aa819f0dac532885d019e1c045f495df281a194c16595930557187415547a59fda4b12067c36b26fe1ef4269885d0d6a5b0c48089bd019e0bd6137891e819f0c1c0e884d306d629940ab818b0eee033c8248a0d001250b40a087e50fd21e1c3dc82f5247e0a3c50087a525cd240662587bd86d64ef451486ef104232cc48d86b706ca1ef438f482194520dac4dc86b706ca1c7c41b826f20de246c0c5960d20920bec0a08820904f0dbc41348f380522e1475e82491e290a368e389c484c3195c14641e583ca0982181c5df0605231e25c88c6830351640c04737802a1cda37fc4310dfd1ff6182952c867355dc19c42f18ffa0bc2015c1f9005504060808f9e883702b420d46878d721a1a1eec6b907b9234e37b891087633d941d848cdab123932465c3151529231e2568bc0916f11fc95448b589be4432457c8b524c122ae0a3958e89170c1c245489b8866281a43fc91b145e242242ec85d262e0dac48c937f04de26da42ed31704e209dc484882d86d64dfa0a3cbd103aa051c8d2482b8ca228944db8a070c763afa414c4cb1309208e1b2922d1b8a20d240ac89d002a23723f8ca3f002a2b1a3d2c0af0f491f8e4118c2b10591e9623296708f432afc00a8a368f332d5400a8a9e8efb0bb44f64779899644a2279d057280a13f4279477382ae1c041b88eef06e2088cac982428edf05a4b0e456589b215923b0c569294d1d663e68e608e1f00544e944ef920e2664387899b133a13343408b0124ea1f343e987c10f6a13bc1de47538f42263237fc3990a421bfa1e0c26b138101b603683c08e8f38c41208e248e7f27844ff8a0b025a592a39ed25f21d61b8a39bc2fd12f91ca6093849515591c9e3ac8c908a5711fc00a852a8dff0ebc7cd40db9466036c51f46eb9b7a58e4732468ba50e3442337c015131918e600a898089d7105c8f096c0818303041d784d50a76050c35a84eb1f19179686f93f91bc115a625990048ab700544c74473802a261220fc4d720220166040805900ba3e0220dcabd002a28d2206c30113c10ce6a968f5885cf265c157c73913dd0a7e2b4932e851b1d1caeb427b994203bc683425386ce4bc2078c01512ed01be72b80f5195101968ed8a6680a703b40798c8080a30c1c5ea404f8926229a01ac015120900be2158429096213f42ad40018052335c017800101ca03bc07580f504f6354c6cd8f1f047647543d24001805e00a466b8001002a00d40278ebd27163c8c0288f2103f219645714051806a00bc0278e851d79013e0148001002a00bc66b81e915c22b8c01a804f08923c7a027c001002a19bc4a14035805e00a466b8001002a2dfc01a8f2103f22b8c32c8736806b00bc5e98b7e805f)))) (q (q (ReplayFast.packedGroup 6 0x425c44689730fca52e48c494b1145210bc268848b140104c62a280870262065460a840d8a3e2e8c48f845314490a3e89589d0826304c41878311051e0db421f428f82621034314830f06220bec21f814d02ca113c14791e50d621e2a227c701081e1364039807905f211041ca806b119246ea220ca65285510360a68131061e0c440b2843f0e02103439985fd051e0d4c16882d3058e430c82a84c929d5103626c91e5282e0be4360840c887f147c5d189bd14524dd451242f989b20c4418785f70ace164c17c82c9218510368a98f5c85f317dc7dc856482630534098838306da2e8ca768a2885bb08fc10f8622851f26e44d789b709a65452127c2cd1f3e125a098d007026204ce0a6851f1746425c51289730fca151c8c48a01085e093a098c38306aa059434d8185200e0a3c16e82db026604c47ef86e31fe20e2c26086bd17a6165c19a81cb0e0a41b42fc821f06663eec0398069017a03342448440851f0d548038165051e3f7c358814d1746425c4de876503a2050c17c433599ee040c19a425189a226620b2c44f02ca0dbc04380d5134d059605684cb0a3e059489987e70f361f9481a86b704a10ffe3f29035073f12144d3436f889e05942a2808701ca065421f9093015a021c265840c82cb02b41b78165073e0ffc289853701aa132c2ea84f28a6f02b41b78165073e0ffc06a851312aa4b744ac4513810e24e42ea893c87ff02b41b78165073e255c35480870a8a04e40ca90991b750e7e1cf816506de02b4043851f0a8a0ffc80384cb22e225621cfc0ad06de021c0b28939025a021c2a2839e838b45c451441ad987228aa0b2c0ad263205941b780ad010e144c096881f0cfe268a0b2c36f015a401c0d6805502c906b61b7851306de04e4056812d038a06b418a8087134209c44c84513810e26520b2c4cb010e05940439041156e4bac56d436f815a0dbc28944f3987225d21b7c4f306de14da31fc78b137515de3c589b88a6f113c02a80ad0996147c2bb940d200a0bec358843f22661e9429b457780aa02b42658087081a10fa289d319010e241a279c36f09e602b498c8087134202b428984cb010e147c00a85370d6a269c1b6870101aa503c4d2867b22661f9c3f487b90d92170c4328dc5027d144e29b80870a3e144a29bc087134513ce27992af0159144e9ba899089e702b4265851f22661f9481a8087090b45844d0443f810e26921b7c0ad087e12142659319200e021c2a2894122520dbc49f4485887e401c0568055277a0d54242448ba07217b46604485ab3a021c4d38087134a132c28f91330fca40d4916443f815a4c6421f444fa63202b221fc0ad0996021c28f90071342570c4d3440da252269a1ffc12d073f04e40ca8dbc86f31b4c4ff436f80aa065455543358aea15e432682a2830f1ad48d141858356441209ed4e91b79021e0438185030e0c6419c813d0a8a14da0c2d5b506de061419a8545027a00540c3819b010e243c4f989ef1ff627c419c83190c3e270405080b71a0d0dbe19a8545027a00540c3819b010e27cc1b789f10e5255a4b3b436f830e005409e8ded121d061609e8015030e243c4f9818513d90cd60c38015010e274a183ccab01de3442177c36f05dd06b60d68de2855b483c2f793fd0b42073c828800703ba48aa0c3c08706d6061c9348701027a0ab4183833517d2577c1bc93250e5e1e149e6864500262f9a1bcc59514450cd6043813d030e0dacb0a82ad0e020bbc5104307810e04f40c3836b055a1c044ee82efa64a1cbc322839d15e90afe2ca89ce855b09dc1b58087030e5854934813d123a24342ca891a830f055c0438543055a061c37d82bf13c628a46a384d30fde02b43f490a50f7244b433c8dc0857f0afc156836b030e021c0c282ef09a61fbc3f387e90ba61ee418390e1015a14c4853912c860f0dac90f838285df277c51083651e2a0d0c30f89cc857f0ab435b836b02ae061c37d8331027a021c2a1851f121a246c2698d47015a42942a2929f06ca187c48c863308a24bf20c3c2ad030e0afc515859514510afe0c382ad010e1adc15f8a27081a289c26987ef0fd21ee489687e70eae1f9481a87870a3e0d948df872309ea43f412682ee857f04f46f68ffb12350ab61b58157010e005415695690df602b409c8331060e07140968343103e36f415f813f1b96187c58d4307855a55a404389e306d60d9453088ab13550ab61b5813d055a0e0c18a892a855b061c1a3854506d60e0c18a88f2830f04f4043890d13c637b44f041858a3e31ea09ec1871006061c09e8015089e06144f78d4713d20ab43be84850b2a27c2156c13d002a279c0ab844f030a27bc6a389e90d6a021c19c81870e02150c28f8307087e2794acb92ef09b227c433c8531214a4d1c30983348507042c1f54185ab6a061a09ec087030e04f40a9c36f2c2a062c0a992690e0232ec15691fd264a0614830831b25461afc0658ef7268a4ceca0086a707fd04f61bc8087030e0dbcb0a818b02a649a438085430a3e15140ab813d21121ddc97982830c5e12d425d84c300d6122472d8f0109e6122c1cf80791c660fb42d786ab0c9e15dc19a44f39442288c9fc94ae8917122c27983010d6a565c18389fe89e71fb44fe448b941628244fa867d19491226224889a86f3021c0c3836f2c2a487c156418789124c5c1bc8087002a) (ReplayFast.packedGroup 6 0x485c96a84dd1e6a13ec2b0823f07b20c7ca179445286a0b8436193bb098d165e85891e48b2b394406c459384ee2cca2b2c50d065d151e3399450893b09bc138896e88a7075c0ea857300260a6220ad63b1ffe01fa204c1ef03f23a8219ec1ad120d054e229815e81c300ec070833d02a60dac0a389111369054e19e8153143d0cf620a80e1067a00ec1b580870622051c204448584e224ba204c40912f110560708087131a00ec0708153067a1bbc6258820867b03840a98087131d0aae5338595153903860a9803b067a151c15582fb090a0c440704189868e062455a433d82a600ec2a3833d0622127455382fb082912762a3836f067a136c188815300760dbc23b82fb0aca12744d2456585f615945d184a1932a07442504565893a269a19ec54702a600ec19e854702a60bec2b28593134a4b745134593893a2b6a2b2c4970a8e054c09889a71896268a2a3c15300760bec252c97912ee26340d6898e89430d1c6308eec893b05343c59131093a2ba2242c2fb133e12148958b6f253a41f2242c14d2b362dc2229ca1d068e276a20ac7a313560d1c4dd41ad8dde40a435b883720de435a070c15f035a057c6df8189093a129425080e116e50cf64c889bb174626f217cc34702bd0aae5798aa5149244ac5784243a71a29420c4c3470829054e01d836d0e02401c0c4801105f2055c5f48453262e3bbc18d82cb05920b1c19e82ab02a6090a19ec36d23ca0be40ab87010f0a12e439785411e010be61b691e50d82130425987010e5e0624803803b0e660be419e8387063612140a9851f0a8e0d4c4dc454781fe0414085823f1ef6109c27e88588a3f0b4416982c72186415219ec19521250be61b6803b23ca1ac40c4900705f6121417c833d06de36fc569449780760c6a229caef010e293219ec27115310be657781651499004600e801085df07ac64e40118022002400c844083130db4380854103120bbc0ab872f23ca24943c242f59c2207c60f881ef194d0bbe0c4836d00760bec242824923ca1ac413882ef15a236fc54842ef82ca2622124c9b502ca25e20c4c36d200e00ec0c48be906360b2c16482c7104e479425984970556577c10e83a084870d4c62884d90742125a0d6cab5068e2b520c4c03b06da0bec24291e50d62062401d900706360db43808733035a0d8c76081d1136d06b601d836d23ca1b04380872f02a60d8c7608f310cba090c1258f2f112236820c4c99f12ee26849b6899082a7401c1b682f90bf900ee0b0830f07ee11dc0c4853d09ae14b4b08964502a61becb578d9f0075054e0c4964502c2054c18783151ea20cac10f82492cfe262c35a9611131e24144bb8c65131906260a9816108ee0c5417d82ef02ae0dac0d6853101aa1bec30f832f0aca19e48ae818908a60cf454e82f515310cf635a833c88a72a5c17a8a90867b134c366881b209e4d72177c153062a262c0d68153130e0584298861f02a60bec35a82ef1472429c3f042ef81aa054ca7b4253930e134c0e2c98f04a626320d6c1ad062a054c4c541ad82a60fdc0d68153130d06b62ca898c82a7058423b83f7061e054c29886fb035a14f426b96af2c22367cb22803a835b054c0d6861f038a267c98b94331431054e0e281ad02a60dacb22899e82a707140d683f7061e058418a81531ea20cac10f824902be0d1c1c3818f1349092626b8c6714ca479419e90b082a706b41fb830f0a3e0c3c380824908a6054c17742498e0207140d683f7133e287450c81571dde0d1c17d87a3049250cc0c58e1a838b06b40b0831505f6071429880d50c3e151c1aa964520ca19e40a68a1b1432287c35a917f028609dca448837122e28143dc86cd0d96421c26485c313f201f48a94547838a1bec0b0853102d211dc1fb830f0b2614f426b96af2c2200ee2a38aff0e42121c30c82390b2e0cbcad3815916fa00ec983933d25f6084a2cbc4d70a7a11dc7e1915d00263f6497d8e870425164e0e2861f01aa06b429bca192336287a0e2c1ad07ee0c3c0e2836d2c8a147e28f815e89d728ac48e89ff09d6282a0e2c16102d2071422981ad07ee0c3c0af83470a3e14b4b0890ab22ee116c460897112d6037c6798c9501de247228fc34714390cf629694ee838b06b41fb830f038a057c1a3825f2336288a0e2c1ad07ee058417d81c50a5a0cf20e2c1ad02c211dc1fb830f062a0bec47c81c5067a135cb0891e50cda13ca19eca1d068e0cf20e2c701061e07140b041ad87ee0c5429b851f06da06b42c9451f8a6e0fdc18a859314ca14dc04383150a3e165c0d6c14d07ee0c5417d81ac8b2f417c2cb451f829a43cc28f87ef0a9a112451045978c3a31222c9c0870ad326942ca89a2838b15a42a341ad835a134c513906b145106b628f95630fd21ee40d681c50d6a425229bc31501aa187c29b80870b261fbc4d14593810e0ffa2b2d4cb02c1151e9a38fb5268914de30f80d5062a42742698a210a27466c51444f3a98621621d0c4f30742011416e44f38166166c16e448b9d8a33da21fc8010e49103621f940d02671034279848b174616540998a2889e72e8c51282711379122e0988489829a41ac4f1444f83a20d8c7604131829a04c417d830f0622113c1b691e50d6253842bb448586da114e82f91e514ca1b0435f9414889f05345d189bd2b3628a2098c131087f50340a68ba31112)) (q (ReplayFast.packedGroup 6 0x355a067c387015a033c5ef8b8517a62f440ed945d085a13742ab89631e8207e467140cf8a5e5494a5084ef019e0a2441540cf82d6133c415887f123d031e02f8311000a1bec06a803b018e033c35082cb261606b409540cf818e017c00286fb01aa00ec067836b02e642840d640cf800a187c00280c700be035401d82230486035483285170252033c070424385361c1c1ba8195154e05cc7258e3f035a0d3429887951f2a3f0470481d185a2542a063c05f0076031c16981d103df0dfca8481e3970a4fd2063c05f062211c400286fb0076187c8328dc1214213ec0638bdf170a2f4c0ea8bd128ba001c237952f09c5031e02f800503a20dfc06382c72a11074602f800503a2187c0f180cf0939078e137848483a306541c341cd9b6207ac6dc41998c9e07bc0cc416b923628240b589a2835b05944da4173945a248c528874d1491017e002861f00bd04ae5268243149104a64918a51149631ec52440e183c6251202fc05f00761152062c3b5077211b202fc0050df600ec0628bd100be150c0ab836b06360cc419795690d060e1c09c817901c204a400582990ad615cc339823904760d4c7be804c825300ec062805f06d60c6c00286fb02ae0cbc1c3817901c21a0c61083311ca22f44094862104720d4c36d86df0db24194b39965282531a0c2a18bd100d60e745f3829900c615ac33981cd2caa096a070c683010a403c63a84e1227e002cb1a405f807603147288bd1000a03549f885950916521406f947300c6017c059954b043e0c6cab48139025606541c380e1063e234c09480d5091641946e0958104723d8436a967306a504aea42852f2772419485f81298db61b5c3a240c5800a035401d80c506d65af40a381291222263a094c0870939031601d80c506fe04a40eb8b8503aa159c00381cd27e904a624b8005018a0dfc80095690272035467b803b1ae6194462d8ef901c204a40d28fab039a002c01e8fcf1ec20a64ad485b9283217ea094c23f1cea3f3c8a4835281c3087418f8fd70b5e08e41a98db31e6a0a9c4be40c78a6a08e4a8440c5800a035467b86fb0076299424b9569070e065429e852f2772137c83286910db61a1436b8619223e121c11c80c706a603146388084818f114c2b2945c818b0d4c1ec85c0805f3bcc40d401193c60cf44c74005800a3114070400581c200ec0088191212600140178f7f062222e428b80c5137626f44c887eb136d03165288a2d149e15bc520402fac2202b417d85d4800b0384008819121265844056853d00760bec2a8800523163dfc18884df08ba118c27d81390742128401781ad0e7d00be12f904103a23732002c0e1002206448499611015a0bec2fc803b01c200440c890930aa205340028a2b144e050c1b1907d0d6e1e348378769106e05cc05e80c914161174b10802e800b00ec07080110322424c2a8814d2c2202b417d80050d6e147c2bb4005829a14ec23a8a291116221c35a867b099e0d8c86b81430f121e343c3878f0956174c3b48811218205cc3678eab025604a406480c7018a171400245518aa20c4445c86488aa3584417d864c8a3f0da4b0f433d815a04e4937406d932a0d1c4d2401181c214f401d806d06fe0044803831109be0e8419e8aa712f226ac4de899113761bbc1a3871d049a3ad219ec33d002113be1378904867b401c19e43a183ae2f4ca2e85670d7a4cfc370401181c201b41bf803b05f600441d0851f154e1544056917708b6037c277466d99d233842408c988c9f32dc0f08cbe8bf3269c1b285f88c9b1ec41b1897687430044036803b06360bec1d080ad0a3e17565538551937226f4b0f89ba8a3f004419ec2fb04de0cf21d0c37f01c214f426b852d1ade147c1d0815b0e490046036837f14ca479436086bf0baa0042277c99129ea5092008c55100da0dfc070803b00221156327890880234794259831b0e021cbc3608f5d0d7e1304262840f00221ccc53284ef217e115404285fd00d20d4c16381c30f8602cc64280a304e221322a8c06d06fe479435f86c114ca15442ead05f2829154601d80b089df29942ac88e709fa140486193430e860b1c7bd842728e62e2c1a940b192f209c44c4406d81c200ec17d8551231640947bf90070622137c21780ad09f604e42ea806d0c9a485c602808501be02c4277814d09d60d1c13789aa89df265427789a48c9b1934327c277136d193629e945d04ee437cb5f406da04a02b43249217180a25e44bb898113061eac036464992fa25e42fbc98912ee1a644c745d5867a2422250c4a113490cf648f833d12391546070803b070e41fc05684970aa20b4416985d5242e17da2fcc9a7134a587c4d145d5a0fe02b42ea85f787521baa2eac36d0a7a1f2c96a84dd01be194427d945d1ae5154624b80e1070e41fc056836d06aa00ec17d85d50aa23aec761864d01b23d343e24551a0fe14f42fb85f9095a12c432493f50c9e2424336855108b61fd2336c23b17b203cc07a8c828c9f08fc73a94611ae6198c2af84fd084e24245ee8aa11af1193648f891d2c3e246a324c1d703aa3a2c73a944f05c117e62fb853d0ac21574b3a84fb01be51743318d728bef41fc056836d2b4217e42fb81d703aa159c73a82dc8bef41fc2fb8d7327e20e94a1a86ea8bf33be493b45f7a0fe1f2c63880df1ae51756070907f06da14f401d8c512b62) (q (ReplayFast.packedGroup 6 0x7c4006816b000a0c0c1c183550716063c26f940d0a7a4afc2f99289091659ac9fe86e30d621ae40de81bb0cf21ab42c1852d043e5284b34872506424f0c02c825b0dde464441a90150a4e1c2a02cc1d31b260914765400d800a07c40b5940d0a7a00340dc801103aa0b7c00d801308ee14b48bb845b03621fd411f401380264eba00dc5f1038900460b581b9000a004403a84d70a5a006c41784a90b6216d402c820e80eb05ac0dc800500f6461c03a91c7292501ee0dc816f00273aec146401182d606e426e8011003614b429e843f10b100460b581b9000a00440dc816f0bd63b0c7a682dc8023461c03d93fd0ace3a2c61493ae801b00140f8816b281a14f4058800d05be033c0e2811b0376004426b852d0026319c8bb92612886495422d88cd2319004608d800502d607c4a0680b105be033c0e280c7031e00141d4823d04de04e44be8011283644ac13e411b800a05ac0f8940d01620b7c06781c503aa031c29e821127fa42ec10c8075023616f42df88af0cd2471c8fc82890aaa116c05687f518fe31bc2408bee838b42ac26e84610a5a4c343d990bb0c0648a473e40cf83e202c40ea8355000a05aca0685c30be207140f680ad0752033c137c1390d5202b4340825f9e1e3c941598dfe838b07c405881c503db199c8bb41c5816205ac2f88005015a1aa409c82b9036251bc09c897d28360e644ea41b1ac0e3a5a08dc1ed047d02c605881f1018e063c002816b281a097c0ea8355036206ec0e2801324c2046c5be945a838b02b435481390752148c0e2833d13be3c3c33d9431289906c60ea835504be02c40f8800502d6503410893fd043201d42de85bf115e471c14482b9015a06c44ef8523290e2c8212fc0b1288d06c61aa80ad02720ae4067c26f13c502c60f880c7031e0014a06854501620a9c29681d506aa5284b3480cf02be0d1c12d8b2f232620e43e381b104bd033e328898b019e1eac6d58d931b5219649fc42a7816207c4063818f000a503405686a902720a9c6389229038a0cf4597867b0bca3d2432c88e8854f05ac00280b1288a4ff2058c00503e205aca0680c7031e122c26e85e10bd602c4296933b0e0a0a9c080934f27510a9e296816b0bd6137429e863105b902c605685c3000a07c4a0680c7031e071419e82a701622cba14bc7051f760a5c01141c5931625f426781c512ed0a9e00292b8852f0cbc14b8742823702044e1401389ae11dc29e934d1f9a004c08d91eb267a085a137c26f13bd02c605684cf0162096a144d34d1f9a046c7c0426f9bf202c212fc93912a64fcc4a8425b8b262562124c2ab03c3312c4c541bf85c6047c16d416b82d625e40ea81db037d07560028382836307540af416b818e06c40948005031e5034137816a8363090c09480870362401c1b58147143e0dac48841898312057a0d8c129048606c40438a1a836307841218129010e00141b581470362287a0f0c1e104870654063412983b607c4063818f025107c6063819503df001486c41e1800a24020edc005281907561a389dd1e7a01b20e1c005143e04cc4d341bf86aa26ec4de922d10761da4940836b132106b613b8a2482d7247c483912b123904ae0438005132210344dd4129920a26344bb8c69131d0386897925b22bd036e35a95c8819f28e451e80db1241031e002838a81631acc33d94dd232501c645e89b713724e4c79d405f8c323d84836955c807700a475e81e103d63a64ac68f20805f134c017912c8037070c00484d70a5a13ca006c01b001a02cc7b24005800a017c02a80d5007602c40389569019e26d428d816a80e302c4038800500be015406a87070076088c1ba831b053611c435082d3049214bc0c88f8310320e1c88c855f0bfa194425687f5047e041c07e81bf069a1e547ca8e5f1c26244c65540b180be00140588311018e033e0c89000818f55a498b805501aa04a40b2812a816301c4002805f00aa00ec18d847105a602c429781911f0620641c391190abe17f425687f5047e041c06340b1800a017c01d831b00e20b2c35082d305aa1a3433c82fb03de4c5c05680550df603541c38dc70656103c19a87210476038401480b102ca06b40cc8bdf17a2076c067842d0c6906b65b686b51b7e2b42067cd6702ba37f2058c0b1033210bc5e8810e818f07c464d81f91c1d02c61f280b1152e2a445178a928163146c95987e529b6033a038c00500be015406a803b01620dfc83285170a5e14c405680710622031c0b595091f5605ce09c86ea82d706b44da8a511be2292a095c271143104a62fb897c80e3001405890650a6214bc1bf805f00760c6c1248071058e08e429a4071815a54245c28bd303aa01c475d8c2505e9031e0388453047614d2058c005070e4194298805f032200ec124803b000a0e1c83290c300be015409493bd08a614c40c8818b016205940634129800a0e1c83293430472430c2988dc100be015406a83350322299437d803b0636103c14a82c91ec209240568335032204a4070cb85021603fc07085fd109254dc178412983322f4c0ea800717f6102433640e180f201cc22040cf94762a6460d8a9c818f113c4cf405f80be0c4423880050df600ec063852f20ca428416a82cb05a6033c1bf92d518a251ac9fa88bd1ca5033e30f8d9f01aa1bec6e3832b065e08ec28680cf154e25e478a8df302ba) (ReplayFast.packedGroup 6 0x1402a80b68253384c1128e30823734241178d00819f07e465040c7812a4a7c308851480db02a46a8405985060fc201dc2cf049d006e7cc82d6801b45cc7e840058036003402c8055035a28740f78005281a00ec00d81ad036100ee0d68987003707bc01d800d00b20154002806d277a0d5400d80c706de1a6c37185ed134a050c1bc40c7801a016402a898d0037001402c803b001a01b49de835500aa006c1b7840d281a1a6c7ef86e30d6217b44d38251211d006e0368005281a263c02c800510a6214400d84c909a220a4b31817f130101b6002800d00b2503403681ad00aa046c063406d800a503403680cf1896003402c8055000a05aa067c1e100db003402c8055000a05bc4c7403b807606b44c3803b035a003402c8055000a50340a9403b801a016402a803b00da021c067406d92fa00ee01d800d00b20154002806d025217bc181966b018e0dbc1ee8885282904a60638005001a0164a0681ef035a015408dc1d3144d031e006805900aa2632036c1ef000a003402c940d0076015403685ef241e0c0c1c1966b0cf20d5408d80c706de10341ee88bb2829046e28e86ef0fc61c2a063c005281a263a036c06d000a003402c81ef00aa10342b4406d83de25dc0f08005001a0164a068055035a094c54e403b807606b44ed803b001a01640d68055143a076c01d82f9038900ee02c800d00aa04a44f08059001a015408d812b02520164063800d00aa046c002836f09b6598c0eb81db035a00ec0438a2b00da0bfcb27412980b2003402a811b010e001420689950236003402c8055000a031c1b784db2cc6075c0d68347007604aa08dc1ef12f2046c17f897c8237003402c805503b61292063c11b018e003402c8055035a2872063c1db0236031c0d6800d000a583c0c4411b801a016402a80c7000a503404381ad023604a45ba8ad915ee102cb274129810e074a08dc00d00b201540638005010e10344d1800d00b20154002840d281a021c269811b22522ada08dc4d3010e0c0486389a6818f06b44c3800d00b201540ed82491319016606381ad03de267c063805901aa06b429b81c5018f01640f780c702ca55a409480d50236268a094c05901aa04a426981ef25ba0e7c63689a0825301640f780d5018e43bc4d340c78252016406395691315031e0568519105207bc06381d52b8628e20eac0ad0a3220a48b8413382b608742fd4129801a0014b0780c725ba25da063c05901aa263a02cc00d000a583c099800d018e064450e800d018e064409480590266401c0d8413380b214a40948133200e28ac5118413134904ce02c8129200e001409989a108920ffc8c4405980b2071600680c70322261a02cc98d018e016409441c392ee263c5e48c0e80b300340c8900712ee263c4c48bc900b106c6403899e8253070c0e28129001a07540569611036107560e181c503b611fc1b781ad06b1070e0d6800503b60e0c1aa81c50386074e50e8a2b2a2226920e1c1c3236e0a2a0e2c98b001a0014702898703b600141c18355131a46dc4c741b19436289c09889a2835b00340028e0482530034002838b032204a40ed897d019e0baa094c12903b6262c513800505f205ae20689a282530034002838306aa0e2c0c881db02d606b40948a1c835b00141a382f90cfa139c0b7c40d134d05ae4c6800d000a0e0c1aa838b032219f41298a3f2ac228da094c0050ad210348778a26819f00144f0840d1329030e35e8d42816702fc0618a32816314c472a400d801a02cc80380cf018e07c4297818f0c3e06b4058816a819f031c0678169031e04a2067c0b3001a401c30f80cf120d02ce05981f1001a031c0c7861f120e05ae13b89a08253241c48b80871209046e5108513131502ce059800d01aa04a4297861f123628a4058c6b7016102ce05986b5001a046c094852f0c3e02c60a180b1029a06b41b390ff23a63da43db863300f6028c503924d2942111c4fd40b1931e02c44c4412982d2090a058c0b12391046e006861f019f247c482919b123102ce06a800c816313d469e407b86ca17fa02cc6ef1a6e407a00dc00518060e0a009c1f719c9004639380eb01de33ca006c01102d600340dc800503e2137c03d401183e205ac00681b9000a0044a0682df0036004c26b852d00b2001c80889c4801b07c400280b1001a26940b581f1000a02cc094940d001a28ac0a684df1106221435b811b257e033c465411b923a053469e8a22816700344f0800d03e20014a0680b1025228ac51389a5029a050c1c1835524fe1d8c3b585d3107a4384056852d22ee02cc85580cf88b613aa059d161144502c60c7838480b345dc29690ab0cce20ba006c1f102d6001400684df00b206e403dc07b1ad6137c03d93fd0be606c4059407b8bbe552202cc1f1001a00140b584df0606016403d85ef05be4dec03a8bf112e22df40ee821680f701640f8800d02d60014181838b031e137ca06853d091601ec23b852d22ee0f744b888c122ce11b476883b10d2e1c142c181bb07f63e248c6407b800a05ac0f8940d001a0e2c0c7838300b202b426f848b01620c0c059835502721cf4067807b2836122413e40cf8d02097ca0381d30f46514c6f140b3a7fa17a416e40b18606581c0d88e751da206f40dd82371f761c1405983330032501c14c86b90dc901ee4c48277124d01d66c786e880b3))))) (q (q (q (ReplayFast.packedGroup 6 0x3c89b428f801e526a146c00f109d0a2e00795208513003c9ee4283801e42ba13ec00f1f7509be007864684d7003c8924265801e411a12fc00f1fe9096e00790ce84a7003c7fc4251801e42c2127c00f1f1509260078704848b003c7bc4243801e3d82110c00f0b05008e007802280e301c4b088e0502c20014017826512f1084653d961f14f901c612182112c22064488c84dd28d640047028161217a17f4038421184223814110961102c20bec35b9317134a053431f4243800a0994017422194560846002802f0692064472441f18a46521a0afc34902bd07be1b6838883db307466341e1844e32ba0eec0051a4600ba035c29b00d5076e1a2833714e1076617f8a5c83ab1664aaa41b5836a08a40e1cd6919fe356a0daceeb1ba6120477041b3801e25b4312857b0c061bf20c4c967031210dc4b3877a83132d9422585cc82ff05fc0c2c16d10d1060630f802e82ff0054428416f835206947b28d15005d05b6002802f027b06a40d2838e80f71adc03d40218ace4d2200ec00f0d2a40cc2c8800508720c443de801d030a213c05681650a3215140e1401d800a0dacaf34017801e1cec29784df2949003e007801d0a6204f4010813d03aa007400b889d01aa229496e81e0827b00740ea80d5027a05b4446413d827a021c42b416d827a54440f0413d803a005c43b406b8686057a010d68d111d00760ee81d4802f5abc007c1b502fe01ac0b7845b054618bc9f2818102da005409e800f0042007400b88a1112a22940d98898830306040b6c16d031207744714189831204f4027867b110106260c481b48367472c8068e60831305fc2be813d0ada05b435283910af23cfc315800527c505fe035816f08b60a8c2b686610f6505be0b6813d00d60e540b7818902fe238c47088db0cf6152c46b81b50366076a0dac16d0ada15e4311417f802a05b445181e1002a05fc0da818903b2134c151842f1a4215220bfc17f00d619140f08015031207640da88a506be50c20c0c0150301078609e888083b305b428c851d11e906d60b6813d001e008400e80171146228433d8898831320540b7c16f113a00142bc856d02da18940c4816f0afa15b42c081b510e6505a0dac0ad0ef222920c4c16f030305b4451416f800a00bc0b6836f11fa0d2409e88fb036a15f42b686a51e4905b609e81d903da00540b688fb02ca23820b6c1ed002a07640b7816d0312205445488e50fde05343f289731836412c8b788df030202f42d9418982de05b4002818900aa07820c4c189091507b60ec816f02da04f445288a1111e4b7444e41d982da0764666816f0915076629781d902df05bc002801d0af21bec0f6416f82de5a3c40a416f810e214a0b6c16d01aa07bc1b884ed02dd05b60f780d51126417c0b641ef81aa005446d81ef11be04f447084cf00d607c410888150892005404395131151084629794a083e3237c09e88e1072215d42b685f52216235a0f7c01500d60e441ca8393256206cc3a881812596235a0f6c22106d631ca0ecc06b08b6239c8ad81d4831301ac1ca8393031104f60ec8005027a07862bc856d0c4d076e472889311c6021c5d188a883b304f4435817f802a05b20b7c89302db09d444f413d827a05b445c81d482db05fc09e8cbb02da0784472416d82fe0e4c035813d197605b422f839503b222cc46e836900aa05bc47e889d02861bbc0a68c4283b307640bf813d197605b40ed81e180aa077600285790ada18aa0edc8a91786224a0ecc17f027a32ec0b6969711ae23ac45688f100aa23bc5d1889482ff04f4b4b8015112a005409e8cbb114a00541ba813d197605b440a84d12d4205fa09ec13d03ab21ac00a8852835b0f1466d418190860054423413d827a01ac1ca8393030206264738ec50cc610b20c0c36b000a401c00785750ada4ef40e78181062a0ab20c0c00f0aea005c03f81d90312199c0c04189802e15d40ec800f00fe0a8c7e7818186a6216a0bfd171111d05be35b88fe827b0014017826904d62132098c23b22f1029e0538e26805f04c44bd8015138200bc0b29569139e401c043813c827f1a543de413d93a244ac4c94131939200bc4bd8015138204c48bb90250a5a11dc26f813d02de45cc09f87010d763f9c583837f03021ba41c683da82df45dc18891d90d36599a09fc18912f504f64bd802f02624ea434d818912f600544e09007005d04c64bd801502de04fc0989315213504c64bd8015027e426c1df802f13821cf41d491b321d64924b288315027a0c22017c1ad026225ec017817f002a273c09f86a915f23992017c02f139106b60178707079a2722017c13112f600544e0808702ca27340d68aa9057e14c437d90d1005d06b64bd90ef139904c60d689c912f6021c0ea81311325075600a89c1276e0592098c015138204c44e741ad92f6273400a81ad08fe04fc1e6867b099e270435a81db03aa1b320edc015035a11fc09f909b079a204c2e98e6083af1474a0441d585f60e2a0e9c3052c3d0716a99832d083106c61af86ef189906b60b7817f82fe06b44e09611121505fe0bf8993035a59fc4e041ad802a25ea0c4c3cd0a8a0be44df417f92f605fc14783cc82ff09cc4e0836d282e135c072852d0ab205a485f883082df02b44e0801514ad05ae0d492da82a7054c07480ed1a81054e6c880f319d904ae043815e816f) (ReplayFast.packedGroup 6 0x3b40798cea861b116c100819307b2054425885608403116c00283d902a212c41dd91d719be10a4307962706fe167469140d188b6080400283d902a20eec66f80d08403116c9f28201012a3f3c275420188b608041d384268403116c25881930ac1036659d8bff12c22b942d2880e81a3116c9f28fcf09e5018e100809508b6144c06880d900c6473c38694c506ea51cc11c830d09d759041d3c4fd10950c3600a837527ca3f3c10983a681a3034429a94a3061910861328702861b43ac9f285130a3a14dc1ba845b06e613d2068d4a30402025424182390a26080422d81a9043e03442b0818106ea116c9f2830d235205ec33484ff0a021b84321826503aa2e52186c0ff030214dc00a84eb05f60864210830d131513ae00a87b08423084453b4421802a25e2068c51d040203449f285130a6e116c29e84ad09be13ac2a9866908423a6c27a40d18a6a080420480d109ae51aa068c5351f3e080406893e50a2614dc00a837508b614f40d490310302002c1b7946b218a14b460591a90a72158c34782ad06e6371c16581490cea3edc4bc45638a22143c1ba9351172914e600a9239055a1a3c264898b002a1d4c0784535840214d407f87ca8a6b4f949f78fcf2c4514761008513012a3a5407d8c0509d700541ba85388403099c9f285130a6e13ac10083b30a3a116c279862f22ee14d2275c45b235213f410086c50776144c1ba93e50cae155c2f7837328fa08e460e84ea8aaf005413689788aa3116c2794065802a0dd43f88065153914e640b89768403116c21384fd2352144c9f292e106ea064c29b93ad040114de1ba835d06be1fc229ac015131e25dc4c6898b130226149cc875884030dd478a8da106f6092c7828ec1063a080428fcc1d021d147622d91d709e612c42168eda818f475c68e84ad0962031c21383d90301031e297853d02ea031c76d4519802a262a289ceaf002a09cc4824211842229fa1abc44715b9046e08d823306ad13e69dc86690c1216441bf44f59e5e3cac2008d56869b0d3445341f1926624c449a81f1122913ce21584290962448a13ec27d0665014e0298cf119c5014e678805286170054185898a89371024087444b92e61f943b387c7285a126c8ba41e583ca112a275ce9d09d63cc2041c3bf010513be128957489db0804a2e44eb9d8207946ab444b8b123d3c3ba87dd0b9e158c2d483c51a5110de48a844b086e2d8a273cb8f1cc506de0db8e1281d334340748d7889c70fe447644c9802a25f2255c73712fd12a60ab92930bf512361198bb486cf0b5c246434d94de29c40f88a72866b12747c342eda9de0dfa06ac77d000a0e1419a8a2505da03544f643358e3601aa0b1c6b90d7a090a035c9890efa01ac04389a10efa01ac00281630692059451292dd144655a451041638efa01ac0b28335144a0d9c89592dd02c6288c8838a20866b1df40358087134100be1a6802e8447088c19a44a58446324a1ebc22307ad06ce11181b2826704cc01740c78446031a00dc22300351286384802e801f003c017416b82d600ba09fc223027d0036111800c852f0a5c0174005800a00ba24ec2230ae10bae175802e85e7088c179449784461db2248c22315cd122e11184f88063088c018448984465512243c22313611216111905c826b088c09a42f785ee00ba0bdc17b005d120e1118fa088e3088c76b446f84463f1a22ac2232359113e111874a8883088c778443f8446332a12cc22304b110b611191b882a3088c0a8441984462ae2209c22310dd103e1118c32838f088c0e342ad855a00ba206c22320f1102e11195228813088cab243ff844658fa1fdc22322e50f96111936487bb088c94b43db8446564a1ecc223253d0f3611192428773088c9884289851200ba1d8c22327b10ea61118b808743088c604439f844637a21cec22323fd0e5611190ac8727088c981424f8446093a1c8c2231f490e3630c802e847b08f401741bb837600ba0e7c223039d08de11b802e847708ec0174239847200ba10fc21f005d06e60dc802e8397088c0e543898c2e00ba1c2c2230c510dfe111862a8173088c05c43798c4200ba0dec1bd005d0dbe30e802e847f08fc01740af815e00ba10ec21d005d0db6af78558869b1bdc38a834c80bf14b426b84950d26490457f836d209a012437c903100be1242121c243005d0db62cd869d27510d6e1ad8859005d0da6545801516910d6634992410b36302a070c77d00d72624002802f143201ac00289dd0c52001493395d51b3e419c249867908ea149443d8879144a268451086b70a7205343d7814306ce4a6ca1c86f30de203843dc87d10f5a120c36485a70b0e1fe21a6c62100bd0cf616b86e6844b30fc113822518210cd688e8626865b0014017809f06430c04691431b8b6a31da184c233044e34b2181c233044e321a180c005060216840e5800917e600bc7d08498860300147cc859d0396011c822800905d200bc0568fa1036902c64be89e113c6021c9a9400f801e02c20b5c00f02d5017e007805e852f003c14b40d7801e035a17fc00f0b2d0bd600787fa85d7003c33b42df801e1d02162c00f058905160078144803f003c00f409b801e026a0bdc00f02f50b7600790fa85af003c83642d5801e1c4a168c00f18910afe0078e6c855b003ca0a42ab801e1e9a066c00f01990a9e007869e8547)) (q (ReplayFast.packedGroup 6 0xc40ca8609024600146eb805506fd048e00e80e18b3a0772059c189037e047c15480b0806300c4304800501660dfc2ce801d023502ce00280310c1203846eb85990166166c091853102e602b2091c03101c200143048dd70b324192059c0e1000a00c43048dd70b36166458d801d09064edc0048019015a04dc05940e1806218241e7838b0012186c1fc80b7800a073c18781ca80630014014c499003b001400e9627020a0bcc1c58123071d00760029627040208d445f804305d21154702801d016e21d430180290716102c33481ff044e3aa46c582631dd100760028201046a0ba497b859d070a10643968005087e09ac00e96271c0a010c05c808f0126115445f8259071642842058485085200c48b689c309661a22018c26b214202b4002803101c205940e2827d072223a2070c06b0c6a23a41678244803b0014b138e05008602e40498455117e10fc146801d20661a5409f8aab005200c4056848501c217cc20584290c6a0bc47a181c709023cda11acc1d071e0012100c0050246333a0f0c22f03c107c617082a50161071e1138dd083130b8c15c80b0814f112c05340b38166275a0aacf5f02aa0a8a059ce11046a13a2034c4bb096e11f403440a183122ff204cc59d008e072a038c0051a460014266962680db02a405289328037006c1c5801b00da1d84038406d8142006c83f8099070e0d54059909300d902ce04c906680db0014b1380ad0d8a07c448e867b069201b2050c01b0786001407296270132006c83f86c5014208040e340a18036485c072907f02c20214002962701be0cd41ba80b30142320a1bac0e501be325219ac0e52c4e0ff4b188cea8133006c83f84a50d8a001404c83d72841026600290bd2c4e0b7488c8d1d0a5e184c2538715013212ba00dc6c503220014b13833506ea348c002801b02c20c0428ec6090b3a0dfa00dc00509ae14b409a830f00350dd616e859d094a071c29690ab1815071e16e800506ea013c9148161038e06d2252c00505a6129409a8160866b0e0c0c78191000a147429a806f0c2618242418099281a0c9429c837f066a15562c886688a7314bc25791d68a6b06440029627093114761c18191000a589c2aa845b0932589c29e86131d3658c45da45138992297a253c609079d112e119822f044e380c97b8d048867112c1c743f789060024ab940b183de001413480b083df13244e940b1899202c44e9415f88664542058c90d03de015400283f9072a0fdca0680b102bd112e97b849887f3339c002415f94c6057c59541ef917201c40c8921f03dd0f661ec871886bb1194813417187f210cc1ae80c9089605c4a8e84a72a7113ae4b987e509d5127ea588f93093e46aa275c51b2b8110f622d917703610c3600a837509d60c32210c57f0841107e296841e867b05fc19e40c1887a0302020c04300810d0ea2582dc83b70d0c0ed401b8036003227ac0fb2cb513367108070879f1c3400243a7835619c411042eb8dea21c491986bb22050b162b582c480830a6c02041d386f20baa0e2c75d00d506c60e98035002a039c1d3898510a226044c18447038a0ebc0d8898c874f005401a81d3074d039e0e98035002a039c1d3c45b130a26041cc844728d63ce216ec499047d039e0e98035002a084416e89851302262c1cc84cd01ce398216ec035002a0e9c4c64211802a260a0e9c0150422074c4c14211806a0d7c35b85fe83a7485c01a80e506ea064c85584fd1ed6018c28084ff242e05f419840e78fa6039cb4e41c5899a0e6426f91d7097e116c33c8b010fa61ed40e283cf130507164c180e78fa61eec3e687c107321484a4e80e7077900d600a8035120905a65408a772992491a01ac375006a137c942911102d2018c38d8373268505a638d92850a6e119c9dc81690cde1bbc00a8983019218ec0e24169a50a03c201ac169006a119c8bb81d301e242340c68eaf0a02158425a95ab03060d54a3582dd2116005454686ef0e3608443ad84eb87322a0216ec18d1ca5074e00a912112ed05a601a85190d660d840b4871b002a119c8bb898503a625f418590d30f6244744c041d3802a119c8bb898510a21c6c1ba81d30a5e44748eb861b28d6260425883991e7210c44c1806305ba473c38c82a72922144491c41d3802a26140e9898c897f137c82690dd07b31bdc15543a784fe06021d2c4ff0fb10d5e1b99204861b2cdc00a8a7481a31e640688a7280a301444a589ee85f303943eb801510f90a4e149831882a300541a48343162d04ae14d82f881a3005417c8b1880d301a401140c780de031c06894a300c6116c9f2830d09be04e40a884c1076639bc1ab8aad076637ec1d28961025624a21d2c3a50256111c534412b868e04aa1d2c44716750d5e09c8a5f129e2c4c58784bf0a56111c6fa415180de031c1868c0508b646a427e84fb09be14f40d48151084e05e40bd84c6818f116c063430d80de0344a5180630619034622d8005031e0f640689674861b04e402786a9162a0c345568dfe861b297c2958dfe81a312c40a8406f8402018c0c98c0513de0c3403182010326301422d862d0e62034448783a700de212c2b080d989fa4962037c1930c5a013c487809527e2531474a947327de0e9406c867b17b201bc1ab86a906a60b4c41943a7874e0254a62947305ee1aa458a806e874f2f847ab80e981d2) (q (ReplayFast.packedGroup 6 0x72014c337068a2d3200ec4df0bde04d40ca819d0dc207ec0ef83fb0d8a006c0bf8489039e0f7416b800b031e1804b1b8609191e00c40da806d0b0a2454052802900aa09fc33588d9033e180c00e419f8b5a1f6c7d8419d826a192c2d0837e832b17bc03a85a1241d063e233818e83230f9418b86e2831f16741ca837f0bde271a0c5c73b06fd05de381822082e705cc6718f2707923cb20b9c17319b20f2c7944173878e06b20b2c207092100c60e4803082c32e641198bf882a30b34a7f414b84f602720a0c03d079904fe1208e2e827725fc04389ea826f11243d0412583fe0c6a091c0b113b9040e0a881db0a2500be01787188193527c28a40c598621c8a05ac0a90169030e021839c816f0a8416c80b0816b02944944091807a021403f846109ba1ffa034c2db0161017e04880b88067032406184df0066048c2ac806908da376c37a80b702fe02d434286bb221a090c7fe80c500be50dc1f88f7f0a8248d47b98125101a11f434a823d200e064c0bb8102824b3d4c79a40c989be1aec88680b502fe00cc6ed8685057d030e26f81230066030c05b80c9047e15046ed87f522ad032638081230192137c35d86e9006648cc7fe8f5c824700cc27f81252465032626f8033019207cc6ed40c989be156405a80b700d205fc0198ddb197a1b6c91a8685048648a423685b907e1030e26f86bb221a01a40bf803309f611ec0d7855904de030c002846c818706bc26f80b502fe3e5c061850b1fce16ec7b7847708fa02dc8038033047e0c7c6ed86950192084c09d8103ab4e07ba064c0b50d2a401c18b40b789be1aec886803303661cb491a407180e208cc118406989be00cc6ed84df016a19e40bf80330d76150437a852f20020a0c45a805f22ae48d49dc86950d0a30dc23c83550e5a10bc0858109020611741218ffd0b76030c2dc8317042606ec11c8069098e05048ae8333029602dc4bb8a13130502de00a80ad13ca265c73f89d2816b00cc26f95791bb500ce8038033016a0272019d5b5016e56cc31e84df02fe0bac058812327ca195c35d86c50a82119cab39111221e13ec09c8137074a04fc0ef85ef2a9e44341bf8c1d0472058412e810f09da3e4403e803302ca032478b8eb71d22079478c40c9802a1e0c064830c82db37946f3840119f50596556824b1b99058607f94fa827f56d4058831703b248ec6ea83e1184e562a09bc0b709be54ec0bf82eb03a902de26f80b7035606a409b816d074a444209bc0b5264e4a144208015108902de35d95b30c8218f41328421016d048e35d84df2b6a1c0480395b30c8218f40919007026e005426f817f01620bac1a389f0826f04dc26f817f05d6263209bc6bb09be56d438090072b66190431e897f067602c4091c421222214046108265016f094c5d440b5ab6a0394ad990070cc6064c8c5409d920a005400d890e80d31434284809d00d100165df8004805b064c9908196800b001401682cd0a1a142c1998239005a026425c84ad000a04dc25b83eb07e202d405b8c3f038207f4091821a826f02d405b8c3f096e12b41d480e107d902d60168099034a02d409b8f6f03fe0d4209bc4b7095a0fc405583ea816b00b425b84ad016a20341f840b5805a02642f88b1b044e30fa016c005005a0b3c286850b066602d401685a1096e12e4256821b047236bc24883eb03fa048e24385c0816b12dc25683f107da02d4070c667163502d6285850d000a00b41678332805b00b409180b5026e03840848bf881c3069423e84b7095a0fb41f583a901c104de23b891504d208f2091c02d117e30fc113823c81c301cc144402d800a069425b84ad01c20fc41f6802d1ede199c58d90b7175d038600280e1026e048c0168bb2826f11dc28688a7033a167401e850b005a0dec5d28207058e072c11c833281c3001400d850d0a1611dc00a8137024604fc07081b904722b7c19982c7005a2e940fb81e7175a08145d0413f89f6142c38c4123805a2e5c2408baa81c311dc00a80a9169a0d245d3400581c200f41e680e12b1a11ec23b84b9095a00142d0901a800b4bdc7f0800501c2563401e8477097212b4a25807d040e1b9c09f804f016a048c289852b0c6e2e5a09fc4c90616048c623413797da2ecc0ae8c5c81c3038425684b707e24bdc20680b70be22c6c61f412382462fb41598c4e82470ad41608be281c308e4286850b08f611f414c8332816f08a41138ba6815b02b423989e880e3048c118406d833e06840d18ea480ab0c2469d401b80360012014c0291a49007600e8d34806334cc1138d4c8053089c693401b803600a200ec2271a9d006e00e80050c12006c070837e8037006c1b58383003a00140188161064100c6a658609000a16641bf871500360dac018818b031e0e0c1fc80b700164d2caa8401b8c1206a4018800500aa064400d80712c5a01b41c283b90832097c16a832c80db015400d803103220014038962d09be18240d4813700da12fc12f832d062a598a036c03103220074002837f0b32166c39d93a9062202b41f480b10d0201b209bc4df0c1206a4002859d05ea0dfc11182d706b20c040b086e880e3015409b852f000a14f400e8bb5092d006e038801b163504de02a8609003a00141bf859d0b32166c9d480ad026e1d7c3a7413780aa1824002837f0b32166c9d48ec30905048e1178b9c80ab) (ReplayFast.packedGroup 6 0x116c0328041034a00f433486030c86093c114837e8083019403a860305ba01c4020407588b619a2032c59d19cd0066304870d0812002400c8968805300a42ce8ce706dd00a600d8eaf08b645dc7c893e50f6606bc01481a5007a19a43018643044208a41bf8075002a06c410a8799153a2a3c9ea820500c901d622d86690c8618bc03a4229834a06041e686f70a5e0a9c38c4075834a088422d917727ca08d48d484df09fe0b1403a416d8472010611b837e8053006c22d91770f663e449f2822901fe154444b816f05ba18bc301822100c611ec11b837f046a05ec26f86e104ca02c409c80410052006c4bf834702d908fe00d8996846f14f40c0852f092d08d602781bd003608ac4f886b30cf6148c118c6ef27564772115c01b13e508a622d80f9843606ba06cc45b045203e4082856101b2157a114c45b22ee1eccb0342258d8e08cc481411f8996202a011c01b1c7a39240118e13056207ba011c01b1c92008c15981ee8047006c724817f1b7a2df45bb80470046047c71a829d03dd088e41981ca8137026c10fc3ef035d086e72f8e59078a394a10ac43d0066263a102c1b9039508064588020837b14640de41fb8f8e20e48b041e1821e4e1416e40b586c602d20dec01b13dd030615383d8816b0534275915e8147006c010910f003600840518193007600cc0d78493016a006c2338033018214ac4f78869037a0a3c4f841bd8f92057445b40c18862138a05ac01b27ca279a051d3e5007600cc01081af014642f4a538467092612cc2af84ff0e5618bc05a801b00660aba05ac01b15862aec23594828147006c9f2803b006600840d780a31586101455d8abd016a1f2456240a3803602749f2803b035e030459e80a30732394c9248d108183006c04e803b0a5200cc0d780c1037a2d2a060c1af018202720dec0a3126e0e643db949c8337006c39c413b8036443a01dc01b12fd00860108ec90076005409d8986804300ec010866e827707ec01d81e1035e0c1484280d480ab006c09d403b8042006c4f88ec902750086010809d0042066c13991ed003600cc4f7801b097213141b891a50a8212cc3cb80330076072c3eb831d00a202148a3403b86e2299402a8773037a577c10f84b9098a46942a084b30f2e1b043588be900760dc453280550d8200cc2f394948077006c01981af27fa0bec18c82c900764c8c027419ba3da006c1b884c503363d7a010c02103f70dc4532877306de0152010c37114ca194c3c2805501a600820f0d5b50a31005e0bf8016835f18e40d7401d8d2a00720d7c01b13c900ee26b803b0a5a3f3435182cb074e06bc12885af083e085205ac01b016a06020e7c01b09ae14b483f910f03261e4c0e741d58036066a0e7c4d70a5a067c1ad41cb803625e400a89ac814f199c053409b845639ec1e581e104ad010600d809b0162119c8bb8041155901d6ac680a900e904b600d8015068e2ffc5a680a3025a33f20b8c01b01ca066c18340ef81de354a053cf1b19ae0f1c78f409b814e56cc04d86612475026ead980a70d76440c00d8033013656d44a4410380360c5a04dc01b016205fc05382eb01361b6cb0a95b30fe600cc08181d5062e04e40e78db3037a0b9446381cf0a8214cc3fa8746814f029c0b88267030105c63f98171014e00cc05895b30c5e287419d8171014e138426d86bb006602c48f2883f06aa3c0c1be86dd0f3a3c943e08681050d05c63f995b50e02138426d92330c5e05c44fb8411140505c600d8fe706aa029c27084db006602c40bf817110e251ac0c08139032e0cdc4eb417183f60cec0e58b5b02e22b220fdc2fd2079029e00d8033016256d405381fb129107fe00d89e72c3227a20fdc1fb03c907f600d89ea83f7006c1a3897e83cb006c4f840a780361aecaba864123ca56d4019817f0302065c15580a7063e234a0eec1b90781076e00d8b428207006c08141d9891a317a02ac85506e20154aef41cf80360dc40cb41cb8a960b0492241c99ab608b477041c7836607160df83c7044e33220e0c1b3037e0f141138ee6837f089c77041b3844e3b920d7c25120b106b673a918483570b1c22941a3874208da05ac6f5209a063c00a80b52c4e05bcab5828f016106861c2837f08ce15520cfc559021215720cec2690139063e1c9818f1a4506568878138832311ec11281a90c1208820c7c393199d003629890a5095e2f3c0068c0c83170604021801b25ee2f3cb1382e9034a186c00285f11a6201f42328d5510da0ffc1da826a8057198c33381071e36366c7908f230056335a059c293016501a61548068826b16dca2f40a9840e2072036c66d01de070a02ac60f05fd00762198609003a419c3488dd6803b007402a806d05ba137c0bf84bf0a5e0f34005801b09524442036c055003a14bc29e83f700bf01c424b4055803a4ee426f840b2231010600a81b1131d00a63cc81b113e1007600e8d2307ae0154014847f0162550c0204055805211fc00e82dd184a0f5caa18054805300740bf83d7093a00a42cd82210c120b74612964910bd00a61eb801d00520b7402a95430682589a02ac4412752113c14c81f080530f5c00e80b109be00cc00d860906fe062c2cc910d275200a402083e900aa151c02f80a9114e06c4547405f9a320b0c67d4055816204e415240418082017a00ec01b003a10340c8401d8b3a)))) (q (q (ReplayFast.packedGroup 6 0x19a2077c5910c120294204810f0cce375a075cf1f0cb63c8a052c09d01de029464540c3813a335c67380eb0186366a0bac2d303a105b628e823882d745dc91440e9822203a404e401383ea004a086c10d0f8a0272028c2d700a1056e17481288243390c72083c51c89029e053886081ef0fbc12b81ae81c711940d740db879206ba02fc2dd173e017a023c0470372026a04ad44905b901e61d981ae80df13740d7406981020054519406786e2299406a95df05a20f6c1b7405d8136085a02cc0db0395013e73b80f301ee369a00dc01b00ba013c23380190066347c334835d0f3d013e233801b09621584082805d096e130426180190a7a01bc3d4866100fa072c0338863008e1efa00dcc1d00b2006c0274057950e0054048404fa17a18240d084670ac2157c28b84b5263e06bc8c5862d003208e4088866900ae02542e180e31ebe05b418f80690cf206f4851816b009d006e02c8467035214f40c680792352137c1ae84f909f619a40bd85ef0242174400d85e280f3016403740718a4e08c2037c46701ca06a48bb86690c12170c2c88daf00de060427781bd003201e4027823500e219ec0ed4079802a00d44c74071803206f40278235099e08ac290882503b501be30481a100e208da02cc4670032184c60e806f00b2120c0ad87010a721474691405988ce01bc8bb81750c5e006402c81af0146005405686ff13050166233917709ba01e41b783ab0cc20162037c0190c1e195415b8175031a18bc233861322ee3e440bc870d1db600a403741218a7a0db2037c18d08ce14f403784fb0aa6430c26385d1024101be8bb91a9215608d429b806e82f308740ad849d0df614e20bac467231618b485e8c1d0c5e039400c931f0ac206bc25a811100ae02541cf80e321123d7c234831f047207c4034812705f607fc0de8015006a2a7c35a92d7151d05b6106804682d71ad40a4c39924e5006e0058148801b006c0064137803604da016c01b0059056600d81ee82a3006c2894051803601420a7c01b06ad034600d80d08297006c1b4414580361dba09cc01b05cd04d600d87fc825b006c19c40fb80360982073c01b1801036600d87ce81af006c24740cd803611e2063c01b179d02ee00d9110816f006c0cb40b38036064a04dc01b0631025e00d8b108123006c5a240858036279a040c01b157501d600d8b3e80c7006c5a7406180362d1a026c01b157d011e00d831c8053006c1b940198036006422d80290cc2011c279817d057500660bf801900c2018c014866108b613f421283bb247214bc28084fb2c4645dca3584f30b22560c9a1837f183a05b404a804d052d01be00a80e7151e1d5479540198052116c33084f3008e13d40b7806109fa109426092390a0213fc8bb859102720cc43048019074e430a00cc0190e0605aa031c0290cc2116c27e8425077614bc023962309e645dc07f806f238e082c1068063031101be22d80290cc213cc02380ff2c460212031c5ef041a082c7c780b680c3116c0148661008e588c27985910ab212c48e7806100ae03fc042858b238e176c1058189074e02da030c01b0052198422d855909621094288850f239e12b48d491770b222994198832f183a08dc0b68f8f0166018400d80290b22116c2ac84ad0962473c0b691a922ee08dc7c780b3183a1984b11946b09e63abc06b809d018e013416480bb041e072c17c80511961018600d845b005246a4330962322ee51ac279884b019a01340ca82c90176083c0e58051029d011e2b0855f0962370a014c02908b619a403084fd008e01949c09184808f0184297850109fe13ec0148081008e116c33486430c064fbc0d7917728d6095c2ce816d10ea088400d845b22ee4f9403a82451d5e0a540a8809d016204b402984ab02fa30142d5814a80c3006c02393e506e6018422d855f008e00a4757817d013a014cb13823c80c3116c01493ef22ee51ac33485590962020403784ad0abe011c30181af0a7a0194048818100c2307419183250c16043c0318bde80c34f9422d82dd00c2109c287851100ea3abc0d64091885a026a040c1a7034a0192037c6430c060202023c45b0cd2190c301802927de45dca35804700de15642588a6501030ab4110842d0b3a026a037c52f0a0213fc023845b0cd2190c6109343055a1474673404780524fbc22d86690c0615ac23d804701024d0c60e806f02da024408740818a0213fc23d845b27ca14f40408423012e060c2a984c70d7204d41974097896a05e42b040818a0213f452d404788b619a4301855f0ab212c425a804701024cd421340818afe15ac22d809702ea0a2a023c01b08b6156425891a90abe11ec2bf856b00524fbc8bb946b035e05cc334864327ca14f44258537009e0924040851102b2109c06680fb01b20b741958965008e16ac0da81670942088a06cc47b0ad6180c0b6809182ce0192040c60b0a3e0cc203ac01b292101961a982130395010618183c9039100a601480d90072116c1b79627020a158405c84b118f100a622d8029008206041c4836f22ee3e443d981af00ca02140b786690c860ab4124806380360b74031845b0cd2190c0b79177013a4f94063806f028a0a540ab804f065e0d544d9834c80cb01041b7845b22ee1ecc7c881810052006c01e9177013a024404091ef0372081c75d87d502a602c409684aa8083) (ReplayFast.packedGroup 6 0x5e1f1803f000a168c5df92291f3e4de46aa84d9071a005c00e80a9007204b4349833c808314f428185050a0e14fc61d80a0807300140c0917708a23c22018c6d12a15007604e823d034a031c0ba81b9082a50fc0288152802f001411c823d1f3e48a401f85a31aaa069403e80730b1a0d0ca8582cd0266096a002c01d002e001402f401d803a0fdc2194005800a589a00ec0052c4e031c04c4005802e00742c8800502de00e430a8667008217c42ed8031035e08841ec80b115fe19c40c7925f009e003467382090466013414e82b319f1013e1d4820d054101366a08d3f078e3222020c005009a339a01cc00509322c6c6734005800a217c0d78039020a042460e81c7001900c630a85db0181001600e80050bba17842ec83b0800b00742c88005008200c406392f717ed00160028190806302340184041803a164409e826a8063005c237401d8072007408481050062217c61280450b3621b486284bd076a10fc26c801702f611ba018c039003a04140068109044e0fbc0d780310082013c1e38c1d1dc5013e60e8ede80830414006822703d900c6082800d044e04241f781af00620f141e58c1d198500c60828109183a331200ec01d002e017a00ec59d0062027c0188499003a119458d4031835e0184036800d0082119c0bc8f9f009e00c2020c06d16360104018406d80c214f401c801702161564256808080c300e405b85430131010600681af1f3e2c6c020404f809e0f140e4403980da0184083803902620e3c2ce82e900fa0ea40bb937b01f10186036843f01ae0182046c04319cd0186030806d0172010c0944061871e01b4030841918c6023c0468093002e0ba497b859d018e54ac243826b1f4e12bc0cf80c280c3318c036806110be02940d74061802e01b460e86fb02520014030411b845e382a070c22f1c1d036e1178e0c815701940de406d8236005c036962b02c2125a04fc07d0921026600b81d90103125c24c406d818e05045cd800c80c3010c97b80c708dd013e006804f00c208b4662404f9e3a35741168ee28057111406a40178a62339c00b852f09fa1c5c015809d2c4e111c0d7809d245210bc24c8b1b009e19a4b2683a90be202640368436809f12641cf804e8057339c38b80170056126458d8065037a020404f83a9040e089204fc499085e126a040cce70056013643184988057339c2ce87170a6248a400b852f09fa010c45f82e908aa00ac032818b037a06bc217804d0752081c0e08902809b0714006402b885e0354396842900e9005e00b809f0e2e00ac691859d0752126424881651636483c11281bc8057005c119800c802f00ac00b852f00a9005e0559627005601340408109020e005c06bc8bf19cd005e38b800d0a624924b1381bf071e10cc06b82e9033606f41898485002d020678f8c1d0365013605596270102013408382f303663c7a040c5311849013600680ab2c4e00ac297853119ce010c45f80b9079a06cca02871705d2042462081bd0336013420d9387010102ae0ce85310e2e358c24c8d2301c248a458d859d1aca356c0328465037a06bc36383c902ca3242015c02b04fe0272030cd59191a35741f780da805701840ca853119ce48a402188bf031611540d7802b0366042405580a58cce04da015c02b1e3d01860ca816f036214bc28b8531002a065403281bd014a06b42a487e50f82018468680150a62119422f81af023e2a3c0b4863b1501047e922854b024e19e40cb40618a2e06540d680610296049c0d0811e835b00540d641b19ac6198c16f41ad8a5e261a0d0c397034249140d741a19a6209e40e5414b8a6202b2030c52f0a6206840d6814b002a021c030414b835a14c40d0852f0a2e2a24453854d0fce1e6c140814b00ca06f46a9849907b60ddc20384e5151d06b629780b683431c5c0cbc5311a4648a40e14017892a48a400b80ad032e015405b86ea832f01940cac28101a9064e0fd91548307170c016417d931a00540f24173882e06ba032c0650d2a06040b98ce707ee12620b9c18102e6339a032c18119ce05cc24c83f70c2a186c0d282d7229e01920b9d2f729be0ba2032d4df0c3618540c08471090605cc1f3848b00c905de10382e882e716442eb826505ae05da09bd2d1195503de72c865d1cbd03be10c834f039503ae06a819b026d030e25b800511a1029e0b9821e814b134c2678a88803b043c2048498801b029400e804510be166c61284d9087e02e4098808f0126003405380c3097a0ed41e9817b214a05f2006c385083209ac00640c3814a0074b13885f184a136405388c510da0e8467340a7814a007442f84650185007600e80a7000101d6224843500ea005454140a7803a0e1400e8419014e4ee400e818301ee064c8be9494814f029c0c9801d01aa02940848463070a400420c81af037a52542e38c1d1cf5029e29e801d032602940d280430b3a029c0848463070a400420c8dd7017206bc0c1826b053e03bc7a940a7803a035407b80a70b5e03aa053c0f7003a029c26e84df2929029e00e91d7070900760c980a5014e06bc232801d19cd064eb1380a48313015411f401d81ee34c41d04017803a005a0c1c52f000105f64e3837e82f713fc302826b05d90296052849881df2e2462b83c918b102960528b1b1a45029607780a502f211940d78ce71f3e029a0bcc10f073e)) (q (ReplayFast.packedGroup 6 0x1d421288c300f1018e72c8561088a01ba021c09d009a01dc044400d808601ac031962b001a0134209806d044e390c0768d7680db38b40768d74801b50440064063983a1024074406180a20352021c06b00da010c094860900c2018c2f38070808701b4002816d0b3a58ac02180890116089c03f408b9c560f141e38e2f0752327a036c0051c8601b4113816d1c5901fe09083a9001901c62cd807102420f1408d406b839600f6035803d0cc2139c0458cab00fe07a4712408b811601fca84408b9b5e00f203fc03d011600f42da81df1f5e00f4086807f03be068cb40408b8b6a077c5c9407f83be078a035c27101a9016e5f08098807b047403f81df015e00f4174859d00b601ac20781650219016e0ef823911aa016a01ec07f015e029c65e80a9007a024c0ef82e90b3a512ca3481650536073411c808b03d604fa045ce171a06385433581170116057414887810efe1d243c8957f050a0d2a057c07f03be0b1c0d58d13014d02a671181eb1cb9029e05381f905dd029e70f81e9194d024e70d81eb1c89020e04980d480ff077c03f81f7019e07acb2e407f9c7607d40f38ca7170a387a02dc1a7047a043402d8b93007a09f437d807f0106027c04b944480a701e4029842a814b025c06a4031806201e402c407f81ca01fa051c0e501b9028607281d4813b045404e409f8222027204cc1130139014e029809c812f038c04e404d809a0272049c45f0139024622e809c811f03f404e408d88ce0272043c107013901de03b809c810b063404e408181a6027203ec0cb013901ee057809c80e703ac228407181c23912036c0db1c8501ae0ad962a80cf146c0af406583520552031c00506fd0186002838480bf00140c0405d877e0e8a02cc3f3035d015622b81ae80a711640d740518be206ba027c5ed035d013603e81ae808f13640d74041876a06ba018c4e1035d00be078823e805b084404240298ab608aa010c33f001900762f981ae803706bc231809c802b11840d74013803a004c00d801500ce08aa00dc013002a015400a801b003a1c6c03580190109006e00e871b00d6004c00a863b00aa1adc1b28723106a20e403d87c7013a006c94296a902fa06f424986ef2805007e0028eda8037448488e81730139004e00d801309be0074019806b017614bc0be813b0032005411f822b010a02b41b1814d0dde13da00dc013003a005400b817d01aa06240fe818506c644ac898959d045625cc05687e5003e0edc0d7401780ca0352009c017002606f40a2809d017e006a00bc017000a007476d80d4802f007406a801701660054010801901be03646be4021802e027400980bf037a006e00a8143234207f200bc1bd002a005c0a28188802f005411f81bd029a01640de819b003a03542a2817d002a00840d780a309aa1ad409580b1002e170c2f38fef10221b2433c867b1816124a00bc01d01aa00540be8021014600a400c8467003600b400b81b9005e217c0f0402f86c6029a016cd5f0059006e0178349002e03fc00d8254805f06e417b802d820a006c16e40218be201f4016801707ea0bdc02e401d802a195c00e80210062011c0de8ead0d6a11d4267802f008205f433d823f027214ec0a1913121ea1d940e587b90f5a061c36483ad030606ba020c6571d5a14940de86b5009a06bc2e380412af219e40a44041802a0102026c52f0199011e0108015047e00740198015008d00c6010801d002a00c40de80330081011e8cd822a8063008400a803100830104898823e80831dac41e9161045500c601881af0b8e1ad4362801d0042195c020801322621d943dc9087039e04b2020c6c50dea52ec850809b026a3c2a018c01d004214b40664021804200be13b809c80430074ad5801d1d5e06342a28015035e008407d802f037a400426f817d0a5201042e185cb039600c41d7843b032603447d18f9b00c60e5c2968fd4806300742a2817d0256137c00a80fb00ae025c0189161062619e441a86e7202a1af408c81b927f9010600a80fb2792015c35b8365088a0312018c17d00ae1adc038402f803a3abc0d78021002a03ec01788050b8e111432f402f81f61f0481a9161297e024200ec02f010e0072017c013016a007600a81fc802f0d240064013802a08fa007d2290096168c6aa800f02ea004c24a81f3000a08e400b85430a0e053a00bc0050096168c6aa922900261a4c0078175200606940b184951f3e136400b804107a200c47de4013801e0014023400fa45200747cf80130b1a168c0d28005001d007600985a31f3e48a40d28005003a3eac007c5e1001d007600281b924523e7c26c81cb0026276402585a31aaa069401781011b820604092838101aa493c03a8f0903ce3b1a009d2291f3e136402585a31aaa069400b8005003a003c02687190302141402781b901aa06f40e585c900263c2a027d2291f3e13645df8fab042e00c47ec404d9f3e168c91481a5000a003c26c801d002e163435082170b7a16ec096916d03023c340354041800a13640d2839b03a60b349a3403980a6043c04e401d800a1a4c0b186e6802f3e449db906307aa0f7c01f800506f235547c8801707c600743068693007204b47818f091d1e3c2c6f182bd0cba048a01cc6930135007600e84d920aa05fc002818106f20e3404d810300fa01043688366803b13649a382a902b1) (q (ReplayFast.packedGroup 5 0xb40078545016e005c0de80810032014c317802900360076009817c803739a4a5c4017801e151400b817d016e56d40148011225200b413684d10036072a008d67b0051003e01d804f002a003c0198028801f06f4027801102fa02140178037003a003c01680ad27d21ad4af4401b809a006a00ec3050075006e01880d48033080406a4015806a0352009c05f01a9004600f80d4801f04ec06a400ba8da0352004c38901a9001e33280d480070dbc06a4001801e002c004800100220094022803f0cce001c077859b00ba11fc04d829b1a2236f47098e5f1956233c0098771000604ba003c011008a00fc00381708023003c0088009000202242cf81f1063e1fdc01d400f9d62001c617853f007e011400880090002166c02e800f021a11dc37d8531083a0ca428a84390d42016a008c00100223ac2005ceb100160004008c04505b9002e00480010022167c044805d00161a6c94980148023002400080110032000400481f1063e001c0e5802700ca051c01f8198802307740084019801200042cd800f092a017200ad5a702b21a6c1704011836e0562004c0491d61001e0088001000e0354297853d0b36022402e8009008a012423b82dd1f9a540438a81592b4e0c9c18f80c904ee0242008c01501aa001e046801906de02240038009008a00fc0518010802b195c000859b001f022402280948003168c0258089001e000400a801b04ee0352007c16b0003018c7d58023001e05f40ac804b0b4606949148089008e0134035800100a219a402c801d047a0e2403c80390086195407382d0800305f406a8001067607f4224816d24ee3b941238f4480d7025c000833b0075008e7d580a10046003410381711af64d82031c03b0372155a013c0b70079004e009802680ab004c540404f8026261a01dc013007500c602780550061016e00995a702a1010605580d4806f006406a402b809a01aa00ec04100b100360068e59007a00740e580d500a2016c037804d013900760068037007a03dc00e81ca801b396401580371cb2111c01e800d03960dbc2f78075043500de038806301aa3964006803d03960dbc02880731c2601bc03a8e530b1e0f1c01b8cab1f5a08348514075811201ec02140739cb2082c0dd8cab078e0224729407180c6035472c803d039600341b7806f00b60274021821b0099016e72c806f01aa00341b7803d039619a411d807b1c6201c4120804d1c4a059c02d40718112086a037c0f501da03cc655868b1af9018e07b8e5900c6196c731406380c6396435780750cae06f403985910b5e1cd4656844d009a01b6040809880c703dc2c8865724ee577430380631cb2) (ReplayFast.packedGroup 4 0x3b04ea00ec139800f1c9200ec007801302fa0cfc00680110e020004043800302de0024128800a8003007c01d8005001e00f40e58001000e003c7294001801e000400a4007872e003c00b8e59003204dc0038e628033003c01e81cb072e04dc007803b2146080c1268e24802f003c217800c802b166c03a40118022013c01d8015005100460088083001e3964221801e8023005c008851b007601a402b8361003202f425187e5093e4dc40104019807600743ef88f70fc9005e007801b0106006400b800f0055006e00d801e804301040be401f814a003c006401d814a003c01580988037004400d8057003e00ec1af8543001e463c00e84bb09fa143c2888fa716a5007e221800f011e396200dc0110036020402b803b06be01f4999800f003a0294015809c803b1adc2a1851b088613443ef8c3503ae1f9c27886ed02ae05f43cd90a500aa0e64201401b8022003c00f809e8023004401d40198886396200bc00f010601b2007c00f00750016002802102f9003e00b800f0a8a02dc00d87df0fca1f0400c83bd297e02f4317854f0051006600b802d001e151405b8081003200a200bc017037a0d7c00791b70039007e041802c8037003c00b81bd00360294269942d0fce1e6c2ab804d00c2087c1cb80668037)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35051 : (runProg 6 (evenMask 217) (s35051,get4 s35051 0) p35051).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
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
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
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
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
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
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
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
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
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
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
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
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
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
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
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
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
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
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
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
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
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
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1539 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1543 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1777 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1843 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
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
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z2009 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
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
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2180 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2198 := (m.upC 41 1 [45, 33, 57] (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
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
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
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
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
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
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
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
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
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
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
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
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4061 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4161 := (m.poolC true [13, 38] [16] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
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
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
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
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [40] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 54] [40] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 15] [40] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 18] [40] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [40] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 30] [40] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 54] [40] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [40] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [15, 54] [40] 1 0 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6291 := (m.poolC false [15, 63] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6324 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6398 := (m.poolC false [18, 63] [40] 1 0 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [30, 33] [40] 1 0 (by decide))
  have Z6606 := (m.poolC false [30, 39] [40] 1 0 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 54] [40] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [54, 63] [40] 1 0 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 54, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h12 h16 h23 h24 h27 h38 h64 h76 h78 h87 h88 h93 h94 h102 h118 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u91 := (R u27 Z1360 27)
  have u29 := (R u93 Z1466 93)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u54 := (R u118 Z2734 118)
  have good : Claims4 f s35051 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3800,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1023,(R (R Z5028 u12 12) u76 76),Z1023,Z1023⟩,⟨(R u38 Z1956 38),(R Z6282 u16 16),(R u38 Z1956 38),(R u38 Z1956 38)⟩,⟨Z2681,(R Z7293 u16 16),Z2681,Z2681⟩⟩,⟨⟨(R Z189 u76 76),(R (R Z4112 u12 12) u76 76),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u24 Z1216 24),(R Z5172 u78 78),(R u24 Z1216 24),(R u24 Z1216 24)⟩,⟨Z2175,Z6713,Z2175,Z2175⟩,⟨Z2965,(R Z7435 u94 94),Z2965,Z2965⟩⟩,⟨⟨Z386,Z4720,Z386,Z386⟩,⟨(R u27 Z1417 27),Z5476,(R u27 Z1417 27),(R u27 Z1417 27)⟩,⟨(R u109 Z2317 109),(R Z6917 u16 16),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z7739 u94 94),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z772,(R (R (R Z4912 u12 12) u76 76) u78 78),Z772,Z772⟩,⟨(R (R Z1672 u88 88) u94 94),Z5972,(R (R Z1672 u88 88) u94 94),(R (R Z1672 u88 88) u94 94)⟩,⟨(R u113 Z2520 113),(R Z7073 u94 94),(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3560⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3868,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1091 u87 87),(R (R Z5051 u12 12) u76 76),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z2038,Z6340,Z2038,Z2038⟩,⟨(R u118 Z2778 118),(R Z7317 u16 16),(R u118 Z2778 118),(R u118 Z2778 118)⟩⟩,⟨⟨Z261,(R Z4180 u78 78),Z261,Z261⟩,⟨Z1310,Z5201,Z1310,Z1310⟩,⟨(R u43 Z2217 43),(R Z6769 u16 16),(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨Z2991,(R (R Z7482 u64 64) u128 128),Z2991,Z2991⟩⟩,⟨⟨(R u65 Z446 65),(R Z4751 u78 78),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u93 Z1504 93),Z5624,(R u93 Z1504 93),(R u93 Z1504 93)⟩,⟨(R u45 (R u38 Z2334 38) 45),Z6944,(R u45 (R u38 Z2334 38) 45),(R u45 (R u38 Z2334 38) 45)⟩,⟨(R Z3235 u64 64),(R (R (R Z7790 u64 64) u94 94) u128 128),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4933 u12 12) u76 76),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1777,Z6046,Z1777,Z1777⟩,⟨(R u113 Z2557 113),(R (R Z7151 u64 64) u128 128),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3616⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z3978 u78 78),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u24 (R u23 Z1149 23) 24),(R Z5075 u78 78),(R u24 (R u23 Z1149 23) 24),(R u24 (R u23 Z1149 23) 24)⟩,⟨Z2058,(R Z6498 u94 94),Z2058,Z2058⟩,⟨Z2818,(R (R Z7363 u16 16) u94 94),Z2818,Z2818⟩⟩,⟨⟨Z309,Z4300,Z309,Z309⟩,⟨Z1326,Z5273,Z1326,Z1326⟩,⟨(R u107 Z2238 107),(R Z6809 u94 94),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u107 Z3042 107),(R (R Z7545 u64 64) u128 128),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨Z512,Z4783,Z512,Z512⟩,⟨Z1535,Z5770,Z1535,Z1535⟩,⟨(R u109 (R u107 Z2420 107) 109),Z6995,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3359,(R (R Z7836 u64 64) u128 128),Z3359,Z3359⟩⟩,⟨⟨Z924,(R (R Z4956 u12 12) u76 76),Z924,Z924⟩,⟨Z1840,Z6114,Z1840,Z1840⟩,⟨Z2626,Z7192,Z2626,Z2626⟩,Z3680⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4063 u12 12) u76 76),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u23 Z1166 23),(R Z5118 u78 78),(R u23 Z1166 23),(R u23 Z1166 23)⟩,⟨Z2092,(R (R (R Z6600 u64 64) u94 94) u128 128),Z2092,Z2092⟩,⟨(R u118 Z2867 118),(R Z7395 u16 16),(R u118 Z2867 118),(R u118 Z2867 118)⟩⟩,⟨⟨(R Z351 u87 87),Z4580,(R Z351 u87 87),(R Z351 u87 87)⟩,⟨(R Z1358 u94 94),Z5377,(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨(R u107 Z2276 107),(R (R Z6868 u64 64) u128 128),(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨(R Z3099 u128 128),(R (R Z7617 u64 64) u128 128),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R Z693 u16 16),Z4866,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1582,Z5807,Z1582,Z1582⟩,⟨(R Z2486 u128 128),Z7025,(R Z2486 u128 128),(R Z2486 u128 128)⟩,Z3460⟩,⟨⟨(R u24 Z990 24),(R (R Z4989 u12 12) u76 76),(R u24 Z990 24),(R u24 Z990 24)⟩,⟨Z1877,Z6178,Z1877,Z1877⟩,⟨Z2664,Z7255,Z2664,Z2664⟩,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3830,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1030,(R (R Z5039 u12 12) u76 76),Z1030,Z1030⟩,⟨(R (R u38 Z1968 38) u54 54),(R (R (R Z6292 u16 16) u64 64) u128 128),(R (R u38 Z1968 38) u54 54),(R (R u38 Z1968 38) u54 54)⟩,⟨(R u118 (R u113 Z2714 113) 118),(R Z7299 u16 16),(R u118 (R u113 Z2714 113) 118),(R u118 (R u113 Z2714 113) 118)⟩⟩,⟨⟨(R u1 Z195 1),(R (R Z4118 u12 12) u76 76),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u24 Z1220 24),(R Z5178 u78 78),(R u24 Z1220 24),(R u24 Z1220 24)⟩,⟨Z2180,Z6721,Z2180,Z2180⟩,⟨Z2976,(R Z7444 u94 94),Z2976,Z2976⟩⟩,⟨⟨Z394,(R (R Z4735 u12 12) u76 76),Z394,Z394⟩,⟨Z1424,Z5500,Z1424,Z1424⟩,⟨(R u109 Z2322 109),(R (R Z6923 u16 16) u94 94),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3165,(R (R Z7758 u64 64) u128 128),Z3165,Z3165⟩⟩,⟨⟨Z776,(R (R (R Z4917 u12 12) u76 76) u78 78),Z776,Z776⟩,⟨(R (R Z1676 u88 88) u128 128),(R Z5994 u94 94),(R (R Z1676 u88 88) u128 128),(R (R Z1676 u88 88) u128 128)⟩,⟨(R u49 Z2526 49),(R Z7098 u94 94),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3574⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3876,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u24 Z1098 24),(R (R Z5055 u12 12) u76 76),(R u24 Z1098 24),(R u24 Z1098 24)⟩,⟨Z2046,Z6358,Z2046,Z2046⟩,⟨(R u118 (R Z2784 u102 102) 118),(R Z7324 u16 16),(R u118 (R Z2784 u102 102) 118),(R u118 (R Z2784 u102 102) 118)⟩⟩,⟨⟨(R u38 Z267 38),Z4216,(R u38 Z267 38),(R u38 Z267 38)⟩,⟨Z1314,Z5209,Z1314,Z1314⟩,⟨(R u43 Z2224 43),(R Z6777 u16 16),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z2995,(R (R Z7500 u64 64) u128 128),Z2995,Z2995⟩⟩,⟨⟨Z466,(R Z4758 u78 78),Z466,Z466⟩,⟨(R u93 Z1510 93),Z5641,(R u93 Z1510 93),(R u93 Z1510 93)⟩,⟨(R u45 (R u38 Z2338 38) 45),Z6952,(R u45 (R u38 Z2338 38) 45),(R u45 (R u38 Z2338 38) 45)⟩,⟨Z3255,Z7798,Z3255,Z3255⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4937 u12 12) u76 76),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1781,(R Z6068 u94 94),Z1781,Z1781⟩,⟨(R u49 Z2579 49),(R (R Z7166 u64 64) u128 128),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3639⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4016,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u24 (R u23 Z1153 23) 24),(R Z5083 u78 78),(R u24 (R u23 Z1153 23) 24),(R u24 (R u23 Z1153 23) 24)⟩,⟨(R u38 Z2063 38),Z6538,(R u38 Z2063 38),(R u38 Z2063 38)⟩,⟨Z2830,(R (R (R (R Z7369 u16 16) u64 64) u94 94) u128 128),Z2830,Z2830⟩⟩,⟨⟨(R u23 Z320 23),Z4448,(R u23 Z320 23),(R u23 Z320 23)⟩,⟨Z1336,Z5283,Z1336,Z1336⟩,⟨Z2242,(R (R Z6817 u64 64) u128 128),Z2242,Z2242⟩,⟨(R Z3073 u64 64),(R (R Z7560 u64 64) u128 128),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R (R Z559 u76 76) u91 91),Z4806,(R (R Z559 u76 76) u91 91),(R (R Z559 u76 76) u91 91)⟩,⟨Z1539,Z5775,Z1539,Z1539⟩,⟨(R Z2457 u16 16),(R Z7002 u94 94),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3378,(R (R Z7848 u64 64) u128 128),Z3378,Z3378⟩⟩,⟨⟨Z931,(R (R Z4961 u12 12) u76 76),Z931,Z931⟩,⟨Z1853,Z6130,Z1853,Z1853⟩,⟨Z2646,Z7200,Z2646,Z2646⟩,Z3686⟩⟩,⟨⟨⟨Z139,(R (R Z4082 u12 12) u76 76),Z139,Z139⟩,⟨(R u24 (R u23 Z1204 23) 24),(R Z5148 u78 78),(R u24 (R u23 Z1204 23) 24),(R u24 (R u23 Z1204 23) 24)⟩,⟨(R Z2096 u102 102),(R (R Z6626 u64 64) u128 128),(R Z2096 u102 102),(R Z2096 u102 102)⟩,⟨(R (R Z2891 u88 88) u128 128),Z7401,(R (R Z2891 u88 88) u128 128),(R (R Z2891 u88 88) u128 128)⟩⟩,⟨⟨(R u24 Z356 24),Z4600,(R u24 Z356 24),(R u24 Z356 24)⟩,⟨(R u27 Z1371 27),Z5405,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R u45 Z2301 45),(R (R Z6883 u64 64) u128 128),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R Z3103 u128 128),(R (R Z7631 u64 64) u128 128),(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨Z724,Z4885,Z724,Z724⟩,⟨(R u23 Z1592 23),Z5853,(R u23 Z1592 23),(R u23 Z1592 23)⟩,⟨(R u113 Z2507 113),(R (R Z7036 u64 64) u128 128),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3465⟩,⟨⟨(R u24 Z995 24),(R (R Z5015 u12 12) u76 76),(R u24 Z995 24),(R u24 Z995 24)⟩,⟨Z1883,Z6214,Z1883,Z1883⟩,⟨Z2669,(R Z7260 u94 94),Z2669,Z2669⟩,Z3760⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3858,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1037 u88 88),(R (R Z5043 u12 12) u76 76),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z2017,(R Z6314 u94 94),Z2017,Z2017⟩,⟨(R u113 Z2725 113),(R Z7305 u16 16),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4132 u78 78),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1279 u29 29),(R Z5183 u78 78),(R Z1279 u29 29),(R Z1279 u29 29)⟩,⟨Z2202,(R (R Z6730 u64 64) u128 128),Z2202,Z2202⟩,⟨Z2983,(R Z7454 u94 94),Z2983,Z2983⟩⟩,⟨⟨(R Z403 u88 88),(R (R Z4742 u12 12) u76 76),(R Z403 u88 88),(R Z403 u88 88)⟩,⟨Z1452,Z5610,Z1452,Z1452⟩,⟨(R u109 Z2326 109),(R (R (R Z6931 u16 16) u64 64) u128 128),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R (R Z3182 u54 54) u64 64),(R Z7771 u94 94),(R (R Z3182 u54 54) u64 64),(R (R Z3182 u54 54) u64 64)⟩⟩,⟨⟨Z823,(R (R Z4921 u12 12) u76 76),Z823,Z823⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z6026 u64 64) u128 128),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u118 (R u113 Z2549 113) 118),Z7131,(R u118 (R u113 Z2549 113) 118),(R u118 (R u113 Z2549 113) 118)⟩,Z3598⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3880,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u24 Z1107 24),(R Z5064 u78 78),(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨(R u38 Z2050 38),Z6382,(R u38 Z2050 38),(R u38 Z2050 38)⟩,⟨Z2795,(R (R (R Z7331 u16 16) u64 64) u128 128),Z2795,Z2795⟩⟩,⟨⟨(R Z294 u78 78),Z4232,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1318,Z5238,Z1318,Z1318⟩,⟨(R u107 Z2228 107),Z6783,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z2999,Z7526,Z2999,Z2999⟩⟩,⟨⟨Z495,(R Z4765 u78 78),Z495,Z495⟩,⟨(R (R u93 Z1516 93) u94 94),Z5648,(R (R u93 Z1516 93) u94 94),(R (R u93 Z1516 93) u94 94)⟩,⟨(R u109 Z2361 109),(R Z6962 u94 94),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R Z3262 u128 128),(R (R Z7811 u64 64) u128 128),(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩,⟨⟨Z905,(R (R Z4945 u12 12) u76 76),Z905,Z905⟩,⟨Z1807,Z6092,Z1807,Z1807⟩,⟨(R u113 Z2603 113),(R Z7174 u16 16),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3653⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R (R Z4050 u12 12) u76 76) u78 78),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u24 (R u23 Z1157 23) 24),(R Z5087 u78 78),(R u24 (R u23 Z1157 23) 24),(R u24 (R u23 Z1157 23) 24)⟩,⟨Z2068,(R (R Z6566 u64 64) u128 128),Z2068,Z2068⟩,⟨(R Z2837 u87 87),(R Z7381 u16 16),(R Z2837 u87 87),(R Z2837 u87 87)⟩⟩,⟨⟨Z333,Z4464,Z333,Z333⟩,⟨Z1347,Z5303,Z1347,Z1347⟩,⟨(R u43 Z2247 43),(R Z6849 u94 94),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R Z3077 u64 64),(R Z7599 u94 94),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R u45 Z633 45),Z4831,(R u45 Z633 45),(R u45 Z633 45)⟩,⟨(R Z1544 u29 29),Z5779,(R Z1544 u29 29),(R Z1544 u29 29)⟩,⟨Z2472,(R Z7007 u94 94),Z2472,Z2472⟩,Z3399⟩,⟨⟨(R u27 (R u23 Z941 23) 27),(R (R Z4965 u12 12) u76 76),(R u27 (R u23 Z941 23) 27),(R u27 (R u23 Z941 23) 27)⟩,⟨Z1864,Z6148,Z1864,Z1864⟩,⟨Z2651,Z7221,Z2651,Z2651⟩,Z3710⟩⟩,⟨⟨⟨Z173,(R (R Z4098 u12 12) u76 76),Z173,Z173⟩,⟨(R u24 (R u23 Z1208 23) 24),(R Z5155 u78 78),(R u24 (R u23 Z1208 23) 24),(R u24 (R u23 Z1208 23) 24)⟩,⟨Z2100,Z6662,Z2100,Z2100⟩,⟨(R u113 Z2928 113),(R (R Z7410 u64 64) u128 128),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z366,Z4620,Z366,Z366⟩,⟨(R u27 Z1382 27),Z5410,(R u27 Z1382 27),(R u27 Z1382 27)⟩,⟨(R u45 Z2309 45),Z6895,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u45 Z3117 45),(R (R Z7696 u64 64) u128 128),(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩,⟨⟨(R Z749 u16 16),Z4897,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u93 Z1614 93),Z5867,(R u93 Z1614 93),(R u93 Z1614 93)⟩,⟨(R u113 Z2511 113),(R (R Z7052 u64 64) u128 128),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3493⟩,⟨⟨(R u24 Z1002 24),(R (R Z5019 u12 12) u76 76),(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨Z1887,(R (R Z6232 u64 64) u128 128),Z1887,Z1887⟩,⟨Z2673,Z7267,Z2673,Z2673⟩,Z3764⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3862,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1041 u88 88),(R (R Z5047 u12 12) u76 76),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z2022,Z6328,Z2022,Z2022⟩,⟨(R u118 Z2769 118),(R Z7310 u16 16),(R u118 Z2769 118),(R u118 Z2769 118)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4166 u78 78),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z1304 u91 91),(R Z5187 u78 78),(R Z1304 u91 91),(R Z1304 u91 91)⟩,⟨Z2206,(R (R Z6763 u64 64) u128 128),Z2206,Z2206⟩,⟨Z2987,(R (R (R Z7460 u64 64) u94 94) u128 128),Z2987,Z2987⟩⟩,⟨⟨(R u1 Z420 1),(R (R Z4747 u12 12) u76 76),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R (R Z1462 u76 76) u91 91),Z5616,(R (R Z1462 u76 76) u91 91),(R (R Z1462 u76 76) u91 91)⟩,⟨(R u45 Z2330 45),(R Z6937 u94 94),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R (R Z3207 u94 94) u128 128),(R Z7777 u94 94),(R (R Z3207 u94 94) u128 128),(R (R Z3207 u94 94) u128 128)⟩⟩,⟨⟨(R Z827 u78 78),(R (R Z4928 u12 12) u76 76),(R Z827 u78 78),(R Z827 u78 78)⟩,⟨(R u38 Z1742 38),(R Z6038 u16 16),(R u38 Z1742 38),(R u38 Z1742 38)⟩,⟨(R u118 (R u113 Z2553 113) 118),(R Z7139 u94 94),(R u118 (R u113 Z2553 113) 118),(R u118 (R u113 Z2553 113) 118)⟩,Z3603⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3884,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u118 Z1128 118),(R Z5069 u78 78),(R u118 Z1128 118),(R u118 Z1128 118)⟩,⟨Z2054,(R (R Z6400 u64 64) u128 128),Z2054,Z2054⟩,⟨(R u23 Z2805 23),(R Z7354 u16 16),(R u23 Z2805 23),(R u23 Z2805 23)⟩⟩,⟨⟨(R (R Z298 u78 78) u102 102),Z4248,(R (R Z298 u78 78) u102 102),(R (R Z298 u78 78) u102 102)⟩,⟨Z1322,Z5268,Z1322,Z1322⟩,⟨(R u107 Z2233 107),Z6795,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u107 Z3028 107),(R Z7533 u94 94),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨(R (R Z508 u76 76) u78 78),Z4771,(R (R Z508 u76 76) u78 78),(R (R Z508 u76 76) u78 78)⟩,⟨Z1531,Z5757,Z1531,Z1531⟩,⟨(R u45 (R u43 Z2394 43) 45),(R (R Z6970 u64 64) u128 128),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3337,(R (R Z7822 u64 64) u128 128),Z3337,Z3337⟩⟩,⟨⟨Z920,(R (R Z4949 u12 12) u76 76),Z920,Z920⟩,⟨(R u107 Z1827 107),Z6102,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2613 113),(R Z7183 u16 16),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3672⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4058 u12 12) u76 76),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u23 Z1161 23),(R Z5098 u78 78),(R u23 Z1161 23),(R u23 Z1161 23)⟩,⟨Z2082,(R Z6582 u94 94),Z2082,Z2082⟩,⟨(R u24 Z2847 24),(R (R (R Z7387 u16 16) u64 64) u128 128),(R u24 Z2847 24),(R u24 Z2847 24)⟩⟩,⟨⟨(R Z347 u87 87),Z4567,(R Z347 u87 87),(R Z347 u87 87)⟩,⟨(R Z1354 u94 94),Z5310,(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨(R u107 Z2270 107),Z6856,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3087,(R (R (R Z7604 u64 64) u94 94) u128 128),Z3087,Z3087⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4837,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u27 Z1578 27),Z5798,(R u27 Z1578 27),(R u27 Z1578 27)⟩,⟨(R Z2482 u128 128),Z7016,(R Z2482 u128 128),(R Z2482 u128 128)⟩,Z3454⟩,⟨⟨(R Z985 u87 87),(R (R Z4985 u12 12) u76 76),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1870,(R (R Z6166 u64 64) u128 128),Z1870,Z1870⟩,⟨Z2660,Z7246,Z2660,Z2660⟩,Z3716⟩⟩,⟨⟨⟨Z180,(R (R Z4105 u12 12) u76 76),Z180,Z180⟩,⟨(R u24 Z1212 24),(R Z5161 u78 78),(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R Z6688 u64 64) u128 128),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2946,Z7417,Z2946,Z2946⟩⟩,⟨⟨Z380,Z4696,Z380,Z380⟩,⟨(R u27 Z1386 27),Z5437,(R u27 Z1386 27),(R u27 Z1386 27)⟩,⟨(R u109 Z2313 109),Z6906,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u109 Z3139 109),(R (R Z7732 u64 64) u128 128),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨Z755,(R (R (R Z4905 u12 12) u76 76) u78 78),Z755,Z755⟩,⟨(R u24 Z1630 24),Z5958,(R u24 Z1630 24),(R u24 Z1630 24)⟩,⟨(R u113 Z2516 113),(R Z7062 u16 16),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3547⟩,⟨⟨(R u24 Z1008 24),(R (R Z5024 u12 12) u76 76),(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨(R u45 (R u38 Z1892 38) 45),(R (R Z6258 u16 16) u94 94),(R u45 (R u38 Z1892 38) 45),(R u45 (R u38 Z1892 38) 45)⟩,⟨Z2677,Z7281,Z2677,Z2677⟩,Z3793⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3823,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1024,(R (R Z5036 u12 12) u76 76),Z1024,Z1024⟩,⟨(R (R u38 Z1964 38) u54 54),(R (R (R Z6289 u16 16) u64 64) u128 128),(R (R u38 Z1964 38) u54 54),(R (R u38 Z1964 38) u54 54)⟩,⟨(R u118 (R u113 Z2708 113) 118),(R Z7294 u16 16),(R u118 (R u113 Z2708 113) 118),(R u118 (R u113 Z2708 113) 118)⟩⟩,⟨⟨(R Z191 u76 76),(R (R Z4114 u12 12) u76 76),(R Z191 u76 76),(R Z191 u76 76)⟩,⟨(R u24 Z1217 24),(R Z5173 u78 78),(R u24 Z1217 24),(R u24 Z1217 24)⟩,⟨Z2176,(R Z6715 u16 16),Z2176,Z2176⟩,⟨Z2968,Z7439,Z2968,Z2968⟩⟩,⟨⟨Z388,Z4732,Z388,Z388⟩,⟨(R u27 Z1418 27),Z5489,(R u27 Z1418 27),(R u27 Z1418 27)⟩,⟨(R u109 Z2319 109),(R Z6918 u16 16),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R (R Z7740 u64 64) u94 94) u128 128),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z773,(R (R (R Z4914 u12 12) u76 76) u78 78),Z773,Z773⟩,⟨(R (R (R Z1673 u88 88) u94 94) u128 128),Z5976,(R (R (R Z1673 u88 88) u94 94) u128 128),(R (R (R Z1673 u88 88) u94 94) u128 128)⟩,⟨(R u113 Z2521 113),(R (R Z7081 u64 64) u128 128),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3561⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3873,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1095,(R (R Z5052 u12 12) u76 76),Z1095,Z1095⟩,⟨Z2041,(R (R Z6346 u64 64) u128 128),Z2041,Z2041⟩,⟨(R u118 (R Z2781 u102 102) 118),(R Z7318 u16 16),(R u118 (R Z2781 u102 102) 118),(R u118 (R Z2781 u102 102) 118)⟩⟩,⟨⟨(R u38 Z262 38),(R Z4184 u78 78),(R u38 Z262 38),(R u38 Z262 38)⟩,⟨Z1311,Z5202,Z1311,Z1311⟩,⟨(R u43 Z2221 43),(R (R Z6770 u16 16) u94 94),(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨Z2992,(R (R Z7488 u64 64) u128 128),Z2992,Z2992⟩⟩,⟨⟨(R u65 Z449 65),(R Z4752 u78 78),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u93 Z1506 93),Z5634,(R u93 Z1506 93),(R u93 Z1506 93)⟩,⟨(R u45 Z2335 45),(R (R Z6945 u64 64) u128 128),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R Z3236 u64 64),(R (R (R Z7795 u64 64) u94 94) u128 128),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z4934 u12 12) u76 76),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R Z1778 u102 102),Z6048,(R Z1778 u102 102),(R Z1778 u102 102)⟩,⟨(R u113 Z2558 113),Z7152,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3618⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z3980 u78 78),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u24 (R u23 Z1150 23) 24),(R Z5078 u78 78),(R u24 (R u23 Z1150 23) 24),(R u24 (R u23 Z1150 23) 24)⟩,⟨(R u38 Z2060 38),(R (R Z6530 u64 64) u128 128),(R u38 Z2060 38),(R u38 Z2060 38)⟩,⟨Z2819,(R (R Z7364 u16 16) u94 94),Z2819,Z2819⟩⟩,⟨⟨(R u23 Z310 23),Z4318,(R u23 Z310 23),(R u23 Z310 23)⟩,⟨Z1327,Z5274,Z1327,Z1327⟩,⟨(R u107 Z2239 107),Z6811,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R Z3047 u91 91),Z7547,(R Z3047 u91 91),(R Z3047 u91 91)⟩⟩,⟨⟨(R u43 (R u27 Z531 27) 43),Z4789,(R u43 (R u27 Z531 27) 43),(R u43 (R u27 Z531 27) 43)⟩,⟨Z1536,Z5772,Z1536,Z1536⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6998,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3373,Z7840,Z3373,Z3373⟩⟩,⟨⟨Z926,(R (R Z4957 u12 12) u76 76),Z926,Z926⟩,⟨Z1843,Z6116,Z1843,Z1843⟩,⟨Z2628,(R Z7193 u94 94),Z2628,Z2628⟩,Z3682⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4064 u12 12) u76 76),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u23 Z1167 23),(R Z5122 u78 78),(R u23 Z1167 23),(R u23 Z1167 23)⟩,⟨Z2093,Z6602,Z2093,Z2093⟩,⟨(R u118 Z2869 118),(R (R (R Z7396 u16 16) u64 64) u128 128),(R u118 Z2869 118),(R u118 Z2869 118)⟩⟩,⟨⟨(R Z352 u87 87),Z4584,(R Z352 u87 87),(R Z352 u87 87)⟩,⟨(R Z1359 u94 94),Z5378,(R Z1359 u94 94),(R Z1359 u94 94)⟩,⟨(R Z2294 u76 76),(R (R Z6873 u64 64) u128 128),(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨(R Z3100 u128 128),Z7618,(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨(R Z694 u16 16),Z4869,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u27 (R u23 Z1589 23) 27),Z5838,(R u27 (R u23 Z1589 23) 27),(R u27 (R u23 Z1589 23) 27)⟩,⟨(R u49 Z2490 49),(R (R Z7026 u64 64) u128 128),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3462⟩,⟨⟨Z992,(R (R Z4990 u12 12) u76 76),Z992,Z992⟩,⟨Z1879,Z6194,Z1879,Z1879⟩,⟨Z2665,(R (R Z7256 u64 64) u128 128),Z2665,Z2665⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3831,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1031,(R (R Z5040 u12 12) u76 76),Z1031,Z1031⟩,⟨(R (R u38 Z1969 38) u54 54),Z6294,(R (R u38 Z1969 38) u54 54),(R (R u38 Z1969 38) u54 54)⟩,⟨(R u113 Z2718 113),(R Z7300 u16 16),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u1 Z200 1),(R (R Z4119 u12 12) u76 76),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u24 Z1221 24),(R Z5179 u78 78),(R u24 Z1221 24),(R u24 Z1221 24)⟩,⟨Z2197,(R Z6722 u94 94),Z2197,Z2197⟩,⟨Z2978,Z7448,Z2978,Z2978⟩⟩,⟨⟨Z397,(R (R Z4736 u12 12) u76 76),Z397,Z397⟩,⟨Z1426,Z5502,Z1426,Z1426⟩,⟨(R u109 Z2323 109),(R Z6925 u16 16),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R (R Z3179 u54 54) u64 64),(R (R Z7762 u64 64) u128 128),(R (R Z3179 u54 54) u64 64),(R (R Z3179 u54 54) u64 64)⟩⟩,⟨⟨Z811,(R (R (R Z4918 u12 12) u76 76) u78 78),Z811,Z811⟩,⟨(R (R (R Z1677 u88 88) u94 94) u128 128),Z6002,(R (R (R Z1677 u88 88) u94 94) u128 128),(R (R (R Z1677 u88 88) u94 94) u128 128)⟩,⟨(R u49 Z2530 49),(R (R Z7106 u64 64) u128 128),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3575⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3877,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1100,(R (R Z5056 u12 12) u76 76),Z1100,Z1100⟩,⟨Z2047,Z6362,Z2047,Z2047⟩,⟨(R u118 (R Z2785 u102 102) 118),(R Z7325 u16 16),(R u118 (R Z2785 u102 102) 118),(R u118 (R Z2785 u102 102) 118)⟩⟩,⟨⟨Z268,Z4218,Z268,Z268⟩,⟨Z1315,Z5213,Z1315,Z1315⟩,⟨(R u43 Z2225 43),(R (R (R Z6778 u16 16) u64 64) u128 128),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z2996,Z7517,Z2996,Z2996⟩⟩,⟨⟨Z477,(R Z4759 u78 78),Z477,Z477⟩,⟨(R (R u93 Z1513 93) u94 94),Z5645,(R (R u93 Z1513 93) u94 94),(R (R u93 Z1513 93) u94 94)⟩,⟨(R u45 Z2339 45),Z6954,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R Z3258 u128 128),(R (R Z7802 u64 64) u128 128),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4939 u12 12) u76 76),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1782 u102 102),Z6074,(R Z1782 u102 102),(R Z1782 u102 102)⟩,⟨(R u49 Z2587 49),(R (R Z7171 u64 64) u128 128),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4032,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u24 (R u23 Z1154 23) 24),(R Z5084 u78 78),(R u24 (R u23 Z1154 23) 24),(R u24 (R u23 Z1154 23) 24)⟩,⟨(R u38 Z2064 38),Z6550,(R u38 Z2064 38),(R u38 Z2064 38)⟩,⟨Z2834,(R Z7375 u16 16),Z2834,Z2834⟩⟩,⟨⟨Z328,Z4450,Z328,Z328⟩,⟨Z1337,Z5298,Z1337,Z1337⟩,⟨(R u43 Z2243 43),Z6834,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R Z3074 u64 64),(R (R Z7596 u64 64) u128 128),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z618,Z4809,Z618,Z618⟩,⟨(R Z1540 u29 29),Z5776,(R Z1540 u29 29),(R Z1540 u29 29)⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z7003 u94 94),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3380,(R (R Z7852 u64 64) u128 128),Z3380,Z3380⟩⟩,⟨⟨Z932,(R (R Z4962 u12 12) u76 76),Z932,Z932⟩,⟨Z1856,(R Z6134 u94 94),Z1856,Z1856⟩,⟨Z2647,(R (R Z7201 u64 64) u128 128),Z2647,Z2647⟩,Z3688⟩⟩,⟨⟨⟨Z141,(R (R Z4084 u12 12) u76 76),Z141,Z141⟩,⟨(R u24 (R u23 Z1205 23) 24),(R Z5151 u78 78),(R u24 (R u23 Z1205 23) 24),(R u24 (R u23 Z1205 23) 24)⟩,⟨(R Z2097 u102 102),(R (R Z6628 u64 64) u128 128),(R Z2097 u102 102),(R Z2097 u102 102)⟩,⟨(R u49 Z2902 49),(R Z7402 u94 94),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u24 Z359 24),Z4604,(R u24 Z359 24),(R u24 Z359 24)⟩,⟨(R u27 Z1374 27),Z5407,(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨(R u45 Z2306 45),(R Z6885 u16 16),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R Z3104 u128 128),(R (R Z7632 u64 64) u128 128),(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨(R Z746 u16 16),Z4887,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u93 Z1601 93),Z5862,(R u93 Z1601 93),(R u93 Z1601 93)⟩,⟨(R u113 Z2508 113),Z7038,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3467⟩,⟨⟨(R u24 Z996 24),(R (R Z5016 u12 12) u76 76),(R u24 Z996 24),(R u24 Z996 24)⟩,⟨Z1884,Z6222,Z1884,Z1884⟩,⟨Z2670,(R Z7262 u94 94),Z2670,Z2670⟩,Z3761⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3859,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1038 u88 88),(R (R Z5044 u12 12) u76 76),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z2018,(R Z6316 u94 94),Z2018,Z2018⟩,⟨(R u113 Z2726 113),(R (R (R Z7306 u16 16) u64 64) u128 128),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4152 u78 78),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u93 Z1286 93),(R Z5184 u78 78),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2203,(R Z6732 u16 16),Z2203,Z2203⟩,⟨Z2984,(R Z7455 u94 94),Z2984,Z2984⟩⟩,⟨⟨(R Z404 u88 88),(R (R Z4744 u12 12) u76 76),(R Z404 u88 88),(R Z404 u88 88)⟩,⟨Z1454,Z5611,Z1454,Z1454⟩,⟨(R u109 Z2327 109),Z6932,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R (R Z3184 u54 54) u64 64),(R Z7774 u94 94),(R (R Z3184 u54 54) u64 64),(R (R Z3184 u54 54) u64 64)⟩⟩,⟨⟨(R (R Z824 u76 76) u78 78),(R (R Z4922 u12 12) u76 76),(R (R Z824 u76 76) u78 78),(R (R Z824 u76 76) u78 78)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z6028 u64 64) u128 128),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2550 113),(R (R Z7136 u64 64) u128 128),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3599⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3881,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u24 Z1109 24),(R Z5066 u78 78),(R u24 Z1109 24),(R u24 Z1109 24)⟩,⟨(R u38 Z2051 38),Z6384,(R u38 Z2051 38),(R u38 Z2051 38)⟩,⟨(R u23 Z2796 23),(R (R Z7344 u16 16) u94 94),(R u23 Z2796 23),(R u23 Z2796 23)⟩⟩,⟨⟨(R (R Z295 u78 78) u102 102),Z4236,(R (R Z295 u78 78) u102 102),(R (R Z295 u78 78) u102 102)⟩,⟨Z1319,Z5241,Z1319,Z1319⟩,⟨(R u107 Z2229 107),(R Z6784 u94 94),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u43 Z3005 43),(R (R Z7530 u64 64) u128 128),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨Z505,(R Z4766 u78 78),Z505,Z505⟩,⟨(R (R u93 Z1517 93) u94 94),Z5649,(R (R u93 Z1517 93) u94 94),(R (R u93 Z1517 93) u94 94)⟩,⟨(R (R Z2381 u78 78) u102 102),Z6966,(R (R Z2381 u78 78) u102 102),(R (R Z2381 u78 78) u102 102)⟩,⟨Z3263,(R (R Z7816 u64 64) u128 128),Z3263,Z3263⟩⟩,⟨⟨Z906,(R (R Z4946 u12 12) u76 76),Z906,Z906⟩,⟨(R u107 Z1815 107),Z6094,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2604 113),(R Z7177 u16 16),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3654⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R (R Z4052 u12 12) u76 76) u78 78),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u24 (R u23 Z1158 23) 24),(R Z5093 u78 78),(R u24 (R u23 Z1158 23) 24),(R u24 (R u23 Z1158 23) 24)⟩,⟨Z2069,(R (R Z6568 u64 64) u128 128),Z2069,Z2069⟩,⟨(R Z2838 u87 87),(R (R (R Z7382 u16 16) u64 64) u128 128),(R Z2838 u87 87),(R Z2838 u87 87)⟩⟩,⟨⟨Z335,Z4466,Z335,Z335⟩,⟨Z1348,Z5304,Z1348,Z1348⟩,⟨(R u43 Z2248 43),(R Z6850 u94 94),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R Z3078 u64 64),(R Z7600 u94 94),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R u109 Z657 109),Z4834,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1545,Z5786,Z1545,Z1545⟩,⟨Z2474,(R (R (R Z7008 u64 64) u94 94) u128 128),Z2474,Z2474⟩,Z3417⟩,⟨⟨Z972,(R (R Z4981 u12 12) u76 76),Z972,Z972⟩,⟨Z1866,Z6152,Z1866,Z1866⟩,⟨Z2653,(R (R Z7226 u64 64) u128 128),Z2653,Z2653⟩,Z3712⟩⟩,⟨⟨⟨Z174,(R (R Z4100 u12 12) u76 76),Z174,Z174⟩,⟨(R u24 (R u23 Z1209 23) 24),(R Z5156 u78 78),(R u24 (R u23 Z1209 23) 24),(R u24 (R u23 Z1209 23) 24)⟩,⟨(R Z2101 u102 102),(R (R Z6670 u64 64) u128 128),(R Z2101 u102 102),(R Z2101 u102 102)⟩,⟨(R u113 Z2934 113),Z7413,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u24 Z369 24),Z4676,(R u24 Z369 24),(R u24 Z369 24)⟩,⟨(R u27 Z1383 27),Z5411,(R u27 Z1383 27),(R u27 Z1383 27)⟩,⟨(R u45 Z2310 45),(R (R Z6900 u64 64) u128 128),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u45 Z3119 45),(R Z7703 u94 94),(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩,⟨⟨Z750,Z4901,Z750,Z750⟩,⟨(R (R Z1623 u87 87) u91 91),Z5868,(R (R Z1623 u87 87) u91 91),(R (R Z1623 u87 87) u91 91)⟩,⟨(R u113 Z2512 113),(R Z7054 u16 16),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3495⟩,⟨⟨Z1005,(R (R Z5020 u12 12) u76 76),Z1005,Z1005⟩,⟨Z1888,(R Z6236 u16 16),Z1888,Z1888⟩,⟨Z2674,(R (R Z7271 u64 64) u128 128),Z2674,Z2674⟩,Z3765⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3863,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1042,(R (R Z5048 u12 12) u76 76),Z1042,Z1042⟩,⟨Z2025,Z6330,Z2025,Z2025⟩,⟨(R u118 Z2771 118),(R (R Z7311 u16 16) u94 94),(R u118 Z2771 118),(R u118 Z2771 118)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4168 u78 78),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1307,(R Z5189 u78 78),Z1307,Z1307⟩,⟨(R u43 Z2212 43),(R Z6764 u16 16),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2988,Z7463,Z2988,Z2988⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4748 u12 12) u76 76),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R (R Z1463 u76 76) u91 91),Z5618,(R (R Z1463 u76 76) u91 91),(R (R Z1463 u76 76) u91 91)⟩,⟨(R u45 (R u38 Z2331 38) 45),Z6939,(R u45 (R u38 Z2331 38) 45),(R u45 (R u38 Z2331 38) 45)⟩,⟨Z3211,(R (R (R Z7781 u64 64) u94 94) u128 128),Z3211,Z3211⟩⟩,⟨⟨(R (R Z829 u76 76) u78 78),(R (R Z4930 u12 12) u76 76),(R (R Z829 u76 76) u78 78),(R (R Z829 u76 76) u78 78)⟩,⟨Z1755,(R Z6040 u16 16),Z1755,Z1755⟩,⟨(R u118 (R u113 Z2554 113) 118),(R (R (R Z7144 u64 64) u94 94) u128 128),(R u118 (R u113 Z2554 113) 118),(R u118 (R u113 Z2554 113) 118)⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3885,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u118 Z1131 118),(R Z5070 u78 78),(R u118 Z1131 118),(R u118 Z1131 118)⟩,⟨Z2055,(R Z6416 u94 94),Z2055,Z2055⟩,⟨(R u23 Z2807 23),(R Z7357 u16 16),(R u23 Z2807 23),(R u23 Z2807 23)⟩⟩,⟨⟨(R (R Z299 u78 78) u102 102),Z4252,(R (R Z299 u78 78) u102 102),(R (R Z299 u78 78) u102 102)⟩,⟨Z1323,Z5270,Z1323,Z1323⟩,⟨(R u107 Z2234 107),Z6796,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u107 Z3031 107),(R Z7534 u94 94),(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨(R Z509 u76 76),Z4774,(R Z509 u76 76),(R Z509 u76 76)⟩,⟨Z1532,Z5759,Z1532,Z1532⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z6983 u94 94),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3352,(R (R Z7826 u64 64) u128 128),Z3352,Z3352⟩⟩,⟨⟨Z921,(R (R Z4950 u12 12) u76 76),Z921,Z921⟩,⟨(R u107 Z1828 107),(R Z6106 u16 16),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2614 113),(R Z7186 u16 16),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3675⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4060 u12 12) u76 76),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u23 Z1162 23),(R Z5099 u78 78),(R u23 Z1162 23),(R u23 Z1162 23)⟩,⟨Z2083,(R Z6590 u94 94),Z2083,Z2083⟩,⟨(R u24 Z2850 24),(R Z7389 u16 16),(R u24 Z2850 24),(R u24 Z2850 24)⟩⟩,⟨⟨Z348,Z4568,Z348,Z348⟩,⟨(R Z1355 u94 94),Z5312,(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨(R u107 Z2271 107),Z6858,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z3093,(R (R Z7611 u64 64) u128 128),Z3093,Z3093⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4861,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u27 Z1579 27),Z5800,(R u27 Z1579 27),(R u27 Z1579 27)⟩,⟨Z2483,(R (R Z7021 u64 64) u128 128),Z2483,Z2483⟩,Z3455⟩,⟨⟨(R Z986 u91 91),(R (R Z4986 u12 12) u76 76),(R Z986 u91 91),(R Z986 u91 91)⟩,⟨Z1873,(R (R Z6168 u64 64) u128 128),Z1873,Z1873⟩,⟨Z2661,(R (R Z7247 u64 64) u128 128),Z2661,Z2661⟩,Z3719⟩⟩,⟨⟨⟨Z183,(R (R Z4107 u12 12) u76 76),Z183,Z183⟩,⟨(R u24 Z1213 24),(R Z5162 u78 78),(R u24 Z1213 24),(R u24 Z1213 24)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R Z6706 u64 64) u128 128),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2958,Z7418,Z2958,Z2958⟩⟩,⟨⟨Z381,Z4700,Z381,Z381⟩,⟨Z1413,Z5438,Z1413,Z1413⟩,⟨(R u109 Z2314 109),(R Z6908 u94 94),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z7733 u94 94),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z756,(R (R (R Z4906 u12 12) u76 76) u78 78),Z756,Z756⟩,⟨(R u24 Z1636 24),Z5960,(R u24 Z1636 24),(R u24 Z1636 24)⟩,⟨(R u113 Z2517 113),(R Z7065 u16 16),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3548⟩,⟨⟨Z1017,(R (R Z5025 u12 12) u76 76),Z1017,Z1017⟩,⟨(R u109 Z1930 109),(R (R Z6260 u16 16) u94 94),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2678,(R (R Z7282 u64 64) u128 128),Z2678,Z2678⟩,Z3794⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3826,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1025,(R (R Z5037 u12 12) u76 76),Z1025,Z1025⟩,⟨(R u38 Z1965 38),(R (R (R Z6290 u16 16) u64 64) u128 128),(R u38 Z1965 38),(R u38 Z1965 38)⟩,⟨(R u118 (R u113 Z2712 113) 118),(R Z7296 u16 16),(R u118 (R u113 Z2712 113) 118),(R u118 (R u113 Z2712 113) 118)⟩⟩,⟨⟨(R Z192 u76 76),(R (R Z4116 u12 12) u76 76),(R Z192 u76 76),(R Z192 u76 76)⟩,⟨(R u24 Z1218 24),(R Z5174 u78 78),(R u24 Z1218 24),(R u24 Z1218 24)⟩,⟨Z2177,Z6717,Z2177,Z2177⟩,⟨Z2973,Z7442,Z2973,Z2973⟩⟩,⟨⟨Z390,(R (R (R Z4733 u12 12) u76 76) u78 78),Z390,Z390⟩,⟨(R u27 Z1420 27),Z5490,(R u27 Z1420 27),(R u27 Z1420 27)⟩,⟨(R u109 Z2320 109),(R Z6919 u16 16),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z7747 u64 64) u128 128),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z774,(R (R (R Z4915 u12 12) u76 76) u78 78),Z774,Z774⟩,⟨(R (R Z1674 u94 94) u128 128),Z5980,(R (R Z1674 u94 94) u128 128),(R (R Z1674 u94 94) u128 128)⟩,⟨(R u49 Z2524 49),Z7085,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3569⟩⟩,⟨⟨⟨Z35,Z3874,Z35,Z35⟩,⟨(R u24 Z1096 24),(R (R Z5053 u12 12) u76 76),(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨Z2043,(R (R Z6348 u64 64) u128 128),Z2043,Z2043⟩,⟨(R u118 Z2782 118),(R (R (R Z7319 u16 16) u64 64) u128 128),(R u118 Z2782 118),(R u118 Z2782 118)⟩⟩,⟨⟨(R u38 Z263 38),(R Z4188 u78 78),(R u38 Z263 38),(R u38 Z263 38)⟩,⟨Z1312,Z5203,Z1312,Z1312⟩,⟨(R u43 Z2222 43),(R Z6773 u16 16),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2993,Z7490,Z2993,Z2993⟩⟩,⟨⟨Z455,(R Z4753 u78 78),Z455,Z455⟩,⟨(R u93 Z1507 93),Z5638,(R u93 Z1507 93),(R u93 Z1507 93)⟩,⟨(R u45 Z2336 45),Z6946,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3237,(R (R (R Z7796 u64 64) u94 94) u128 128),Z3237,Z3237⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4935 u12 12) u76 76),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1779 u102 102),Z6062,(R Z1779 u102 102),(R Z1779 u102 102)⟩,⟨(R u49 Z2576 49),(R (R Z7157 u64 64) u128 128),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3619⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4010,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u24 (R u23 Z1151 23) 24),(R Z5079 u78 78),(R u24 (R u23 Z1151 23) 24),(R u24 (R u23 Z1151 23) 24)⟩,⟨(R u38 Z2061 38),(R (R Z6532 u64 64) u128 128),(R u38 Z2061 38),(R u38 Z2061 38)⟩,⟨Z2821,(R (R Z7365 u16 16) u94 94),Z2821,Z2821⟩⟩,⟨⟨(R u23 Z314 23),Z4352,(R u23 Z314 23),(R u23 Z314 23)⟩,⟨Z1330,Z5275,Z1330,Z1330⟩,⟨(R u107 Z2240 107),Z6812,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z3052,Z7552,Z3052,Z3052⟩⟩,⟨⟨(R u107 Z551 107),Z4794,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1537,Z5773,Z1537,Z1537⟩,⟨Z2435,(R (R Z7000 u64 64) u128 128),Z2435,Z2435⟩,⟨Z3375,(R (R Z7841 u64 64) u128 128),Z3375,Z3375⟩⟩,⟨⟨Z927,(R (R Z4959 u12 12) u76 76),Z927,Z927⟩,⟨Z1849,Z6120,Z1849,Z1849⟩,⟨Z2637,Z7195,Z2637,Z2637⟩,Z3683⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4070 u12 12) u76 76),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u24 (R u23 Z1202 23) 24),(R Z5123 u78 78),(R u24 (R u23 Z1202 23) 24),(R u24 (R u23 Z1202 23) 24)⟩,⟨Z2094,Z6606,Z2094,Z2094⟩,⟨Z2872,(R (R (R Z7397 u16 16) u64 64) u128 128),Z2872,Z2872⟩⟩,⟨⟨Z353,Z4588,Z353,Z353⟩,⟨(R u27 Z1362 27),Z5380,(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨(R u45 Z2299 45),(R (R Z6877 u64 64) u128 128),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R Z3101 u128 128),(R (R Z7622 u64 64) u128 128),(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨(R Z695 u16 16),Z4872,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u27 (R u23 Z1590 23) 27),Z5843,(R u27 (R u23 Z1590 23) 27),(R u27 (R u23 Z1590 23) 27)⟩,⟨(R u49 Z2505 49),(R (R Z7030 u64 64) u128 128),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3463⟩,⟨⟨Z993,(R (R Z5012 u12 12) u76 76),Z993,Z993⟩,⟨Z1880,(R Z6198 u94 94),Z1880,Z1880⟩,⟨Z2666,(R Z7258 u94 94),Z2666,Z2666⟩,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3842,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1035,(R (R Z5041 u12 12) u76 76),Z1035,Z1035⟩,⟨Z2009,Z6296,Z2009,Z2009⟩,⟨(R u113 Z2719 113),(R Z7301 u16 16),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z4120 u12 12) u76 76),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u24 Z1227 24),(R Z5181 u78 78),(R u24 Z1227 24),(R u24 Z1227 24)⟩,⟨Z2198,Z6725,Z2198,Z2198⟩,⟨Z2979,Z7451,Z2979,Z2979⟩⟩,⟨⟨(R Z400 u88 88),(R (R Z4738 u12 12) u76 76),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1431,Z5503,Z1431,Z1431⟩,⟨(R u109 Z2324 109),(R Z6926 u16 16),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R (R Z3180 u54 54) u64 64),(R (R Z7767 u64 64) u128 128),(R (R Z3180 u54 54) u64 64),(R (R Z3180 u54 54) u64 64)⟩⟩,⟨⟨Z812,(R (R (R Z4919 u12 12) u76 76) u78 78),Z812,Z812⟩,⟨(R u49 (R u1 Z1688 1) 49),Z6010,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2531 49),(R Z7119 u94 94),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3578⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3878,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1103,(R Z5057 u78 78),Z1103,Z1103⟩,⟨Z2048,(R Z6366 u94 94),Z2048,Z2048⟩,⟨(R u118 (R Z2786 u102 102) 118),(R Z7326 u16 16),(R u118 (R Z2786 u102 102) 118),(R u118 (R Z2786 u102 102) 118)⟩⟩,⟨⟨Z276,Z4220,Z276,Z276⟩,⟨Z1316,Z5218,Z1316,Z1316⟩,⟨(R u107 Z2226 107),Z6779,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z2997,(R Z7522 u94 94),Z2997,Z2997⟩⟩,⟨⟨Z478,(R Z4761 u78 78),Z478,Z478⟩,⟨(R (R u93 Z1514 93) u94 94),Z5646,(R (R u93 Z1514 93) u94 94),(R (R u93 Z1514 93) u94 94)⟩,⟨(R u109 Z2356 109),Z6960,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R Z3260 u128 128),Z7803,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨Z883,(R (R Z4942 u12 12) u76 76),Z883,Z883⟩,⟨Z1784,Z6082,Z1784,Z1784⟩,⟨(R u49 Z2588 49),(R (R Z7172 u64 64) u128 128),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3651⟩⟩,⟨⟨⟨Z87,Z4036,Z87,Z87⟩,⟨(R u24 (R u23 Z1155 23) 24),(R Z5085 u78 78),(R u24 (R u23 Z1155 23) 24),(R u24 (R u23 Z1155 23) 24)⟩,⟨(R u38 Z2065 38),Z6558,(R u38 Z2065 38),(R u38 Z2065 38)⟩,⟨(R Z2835 u87 87),(R (R (R Z7376 u16 16) u64 64) u128 128),(R Z2835 u87 87),(R Z2835 u87 87)⟩⟩,⟨⟨Z330,Z4452,Z330,Z330⟩,⟨Z1341,Z5299,Z1341,Z1341⟩,⟨(R u43 Z2244 43),Z6843,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R Z3075 u64 64),(R Z7597 u94 94),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u45 Z622 45),Z4812,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R Z1541 u29 29),Z5777,(R Z1541 u29 29),(R Z1541 u29 29)⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z7004 u94 94),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3392⟩,⟨⟨Z933,(R (R Z4963 u12 12) u76 76),Z933,Z933⟩,⟨Z1858,Z6138,Z1858,Z1858⟩,⟨Z2648,(R Z7206 u94 94),Z2648,Z2648⟩,Z3707⟩⟩,⟨⟨⟨Z160,(R (R Z4088 u12 12) u76 76),Z160,Z160⟩,⟨(R u24 (R u23 Z1206 23) 24),(R Z5153 u78 78),(R u24 (R u23 Z1206 23) 24),(R u24 (R u23 Z1206 23) 24)⟩,⟨(R Z2098 u102 102),Z6634,(R Z2098 u102 102),(R Z2098 u102 102)⟩,⟨(R u113 Z2921 113),Z7405,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u24 Z363 24),Z4608,(R u24 Z363 24),(R u24 Z363 24)⟩,⟨(R u27 Z1375 27),Z5408,(R u27 Z1375 27),(R u27 Z1375 27)⟩,⟨(R u45 Z2307 45),Z6891,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z3105,(R Z7688 u94 94),Z3105,Z3105⟩⟩,⟨⟨(R Z747 u16 16),Z4891,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1602 93),Z5863,(R u93 Z1602 93),(R u93 Z1602 93)⟩,⟨(R u113 Z2509 113),(R Z7044 u94 94),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3489⟩,⟨⟨(R u24 Z1000 24),(R (R Z5017 u12 12) u76 76),(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨Z1885,Z6226,Z1885,Z1885⟩,⟨Z2671,(R Z7263 u94 94),Z2671,Z2671⟩,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3860,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1039,(R (R Z5045 u12 12) u76 76),Z1039,Z1039⟩,⟨Z2020,Z6318,Z2020,Z2020⟩,⟨(R u118 Z2762 118),(R Z7307 u16 16),(R u118 Z2762 118),(R u118 Z2762 118)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4156 u78 78),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u93 Z1287 93),(R Z5185 u78 78),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2204,(R (R Z6747 u64 64) u128 128),Z2204,Z2204⟩,⟨Z2985,(R Z7456 u94 94),Z2985,Z2985⟩⟩,⟨⟨(R Z405 u88 88),(R (R Z4745 u12 12) u76 76),(R Z405 u88 88),(R Z405 u88 88)⟩,⟨Z1457,Z5614,Z1457,Z1457⟩,⟨(R u109 Z2328 109),Z6933,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u118 Z3189 118),(R (R (R Z7775 u64 64) u94 94) u128 128),(R u118 Z3189 118),(R u118 Z3189 118)⟩⟩,⟨⟨(R (R Z825 u76 76) u78 78),(R (R Z4924 u12 12) u76 76),(R (R Z825 u76 76) u78 78),(R (R Z825 u76 76) u78 78)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z6032,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2551 113),(R Z7137 u94 94),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3601⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3882,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1112,(R Z5067 u78 78),Z1112,Z1112⟩,⟨(R u38 Z2052 38),Z6394,(R u38 Z2052 38),(R u38 Z2052 38)⟩,⟨(R u23 Z2797 23),(R (R (R Z7352 u16 16) u64 64) u128 128),(R u23 Z2797 23),(R u23 Z2797 23)⟩⟩,⟨⟨(R Z296 u102 102),Z4240,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1320,Z5242,Z1320,Z1320⟩,⟨(R u107 Z2230 107),Z6788,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u43 (R u27 Z3009 27) 43),(R Z7531 u94 94),(R u43 (R u27 Z3009 27) 43),(R u43 (R u27 Z3009 27) 43)⟩⟩,⟨⟨(R (R Z506 u76 76) u78 78),(R Z4767 u78 78),(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,⟨(R u93 Z1518 93),Z5652,(R u93 Z1518 93),(R u93 Z1518 93)⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6968,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3324,(R (R Z7817 u64 64) u128 128),Z3324,Z3324⟩⟩,⟨⟨Z907,(R (R Z4947 u12 12) u76 76),Z907,Z907⟩,⟨(R u107 Z1818 107),(R (R Z6098 u64 64) u128 128),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2605 113),(R Z7178 u16 16),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3656⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z4054 u12 12) u76 76),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u23 Z1159 23),(R Z5095 u78 78),(R u23 Z1159 23),(R u23 Z1159 23)⟩,⟨Z2080,(R Z6570 u94 94),Z2080,Z2080⟩,⟨(R Z2839 u87 87),(R Z7383 u16 16),(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨Z341,Z4468,Z341,Z341⟩,⟨Z1349,Z5305,Z1349,Z1349⟩,⟨(R u43 Z2250 43),(R Z6851 u94 94),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z3080,(R Z7602 u94 94),Z3080,Z3080⟩⟩,⟨⟨(R u109 Z659 109),Z4835,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1572,Z5788,Z1572,Z1572⟩,⟨Z2476,Z7011,Z2476,Z2476⟩,Z3451⟩,⟨⟨(R (R Z983 u87 87) u91 91),(R (R Z4982 u12 12) u76 76),(R (R Z983 u87 87) u91 91),(R (R Z983 u87 87) u91 91)⟩,⟨Z1867,Z6158,Z1867,Z1867⟩,⟨Z2654,Z7238,Z2654,Z2654⟩,Z3713⟩⟩,⟨⟨⟨Z177,(R (R Z4102 u12 12) u76 76),Z177,Z177⟩,⟨(R u24 (R u23 Z1210 23) 24),(R Z5158 u78 78),(R u24 (R u23 Z1210 23) 24),(R u24 (R u23 Z1210 23) 24)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6682,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u113 Z2937 113),(R Z7414 u94 94),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u24 Z372 24),Z4688,(R u24 Z372 24),(R u24 Z372 24)⟩,⟨(R u27 Z1384 27),Z5412,(R u27 Z1384 27),(R u27 Z1384 27)⟩,⟨(R u45 Z2311 45),(R Z6901 u16 16),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R u109 Z3134 109),(R (R (R Z7704 u64 64) u94 94) u128 128),(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩,⟨⟨Z752,Z4902,Z752,Z752⟩,⟨Z1625,Z5872,Z1625,Z1625⟩,⟨(R u113 Z2513 113),(R Z7055 u16 16),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3496⟩,⟨⟨(R u24 Z1006 24),(R (R Z5022 u12 12) u76 76),(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨Z1889,(R Z6240 u16 16),Z1889,Z1889⟩,⟨Z2675,Z7272,Z2675,Z2675⟩,Z3767⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3864,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u93 Z1076 93),(R (R Z5049 u12 12) u76 76),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z2026,Z6332,Z2026,Z2026⟩,⟨(R u118 Z2773 118),(R Z7312 u16 16),(R u118 Z2773 118),(R u118 Z2773 118)⟩⟩,⟨⟨Z244,(R Z4172 u78 78),Z244,Z244⟩,⟨Z1308,(R Z5191 u78 78),Z1308,Z1308⟩,⟨(R u43 Z2213 43),(R Z6765 u16 16),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2989,(R (R Z7467 u64 64) u128 128),Z2989,Z2989⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4749 u12 12) u76 76),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R (R Z1464 u76 76) u91 91),Z5619,(R (R Z1464 u76 76) u91 91),(R (R Z1464 u76 76) u91 91)⟩,⟨(R u45 Z2332 45),Z6940,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R Z3232 u64 64),(R Z7782 u94 94),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4931 u12 12) u76 76),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1771,Z6042,Z1771,Z1771⟩,⟨(R u118 (R u113 Z2555 113) 118),Z7146,(R u118 (R u113 Z2555 113) 118),(R u118 (R u113 Z2555 113) 118)⟩,Z3614⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3886,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u118 Z1140 118),(R Z5071 u78 78),(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨Z2056,Z6440,Z2056,Z2056⟩,⟨Z2815,(R (R (R Z7361 u16 16) u64 64) u128 128),Z2815,Z2815⟩⟩,⟨⟨Z300,Z4280,Z300,Z300⟩,⟨Z1324,Z5271,Z1324,Z1324⟩,⟨(R u107 Z2235 107),Z6801,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u107 Z3033 107),(R (R (R Z7538 u64 64) u94 94) u128 128),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨(R Z510 u78 78),Z4781,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1533,Z5768,Z1533,Z1533⟩,⟨(R u109 (R u107 Z2409 107) 109),(R (R Z6991 u64 64) u128 128),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3353,(R (R Z7831 u64 64) u128 128),Z3353,Z3353⟩⟩,⟨⟨Z922,(R (R Z4951 u12 12) u76 76),Z922,Z922⟩,⟨Z1833,Z6110,Z1833,Z1833⟩,⟨(R u113 Z2616 113),(R (R (R Z7187 u16 16) u64 64) u128 128),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3677⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4061 u12 12) u76 76),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u23 Z1164 23),(R Z5101 u78 78),(R u23 Z1164 23),(R u23 Z1164 23)⟩,⟨Z2084,(R Z6594 u94 94),Z2084,Z2084⟩,⟨(R u24 Z2859 24),(R Z7390 u16 16),(R u24 Z2859 24),(R u24 Z2859 24)⟩⟩,⟨⟨(R Z349 u87 87),Z4572,(R Z349 u87 87),(R Z349 u87 87)⟩,⟨(R Z1356 u94 94),Z5373,(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨(R u107 Z2273 107),(R (R Z6862 u64 64) u128 128),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3094,Z7612,Z3094,Z3094⟩⟩,⟨⟨Z688,Z4863,Z688,Z688⟩,⟨(R u23 Z1580 23),Z5802,(R u23 Z1580 23),(R u23 Z1580 23)⟩,⟨(R Z2484 u128 128),Z7022,(R Z2484 u128 128),(R Z2484 u128 128)⟩,Z3456⟩,⟨⟨(R (R Z988 u87 87) u91 91),(R (R Z4987 u12 12) u76 76),(R (R Z988 u87 87) u91 91),(R (R Z988 u87 87) u91 91)⟩,⟨Z1875,Z6174,Z1875,Z1875⟩,⟨Z2662,(R Z7248 u94 94),Z2662,Z2662⟩,Z3722⟩⟩,⟨⟨⟨Z186,(R (R Z4108 u12 12) u76 76),Z186,Z186⟩,⟨(R u24 Z1214 24),(R Z5163 u78 78),(R u24 Z1214 24),(R u24 Z1214 24)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R Z6708 u64 64) u128 128),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2959,(R (R Z7422 u64 64) u128 128),Z2959,Z2959⟩⟩,⟨⟨Z383,Z4704,Z383,Z383⟩,⟨(R u27 Z1414 27),Z5440,(R u27 Z1414 27),(R u27 Z1414 27)⟩,⟨(R u109 Z2315 109),Z6910,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u109 Z3143 109),(R Z7735 u94 94),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨Z758,(R (R (R Z4908 u12 12) u76 76) u78 78),Z758,Z758⟩,⟨(R (R Z1648 u16 16) u64 64),Z5962,(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨(R u113 Z2518 113),(R (R (R Z7067 u16 16) u64 64) u128 128),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3550⟩,⟨⟨Z1018,(R (R Z5026 u12 12) u76 76),Z1018,Z1018⟩,⟨(R u109 Z1931 109),(R Z6270 u16 16),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2679,(R (R Z7291 u64 64) u128 128),Z2679,Z2679⟩,Z3795⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3829,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1029,(R (R Z5038 u12 12) u76 76),Z1029,Z1029⟩,⟨(R (R u38 Z1967 38) u54 54),(R (R (R Z6291 u16 16) u64 64) u128 128),(R (R u38 Z1967 38) u54 54),(R (R u38 Z1967 38) u54 54)⟩,⟨(R u118 (R u113 Z2713 113) 118),(R (R Z7298 u16 16) u94 94),(R u118 (R u113 Z2713 113) 118),(R u118 (R u113 Z2713 113) 118)⟩⟩,⟨⟨(R Z193 u76 76),(R (R Z4117 u12 12) u76 76),(R Z193 u76 76),(R Z193 u76 76)⟩,⟨(R u24 Z1219 24),(R Z5177 u78 78),(R u24 Z1219 24),(R u24 Z1219 24)⟩,⟨Z2178,Z6718,Z2178,Z2178⟩,⟨Z2975,(R (R Z7443 u64 64) u128 128),Z2975,Z2975⟩⟩,⟨⟨Z392,(R (R Z4734 u12 12) u76 76),Z392,Z392⟩,⟨(R u27 Z1422 27),Z5496,(R u27 Z1422 27),(R u27 Z1422 27)⟩,⟨(R u109 Z2321 109),(R Z6922 u16 16),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3158,(R (R Z7753 u64 64) u128 128),Z3158,Z3158⟩⟩,⟨⟨Z775,(R (R (R Z4916 u12 12) u76 76) u78 78),Z775,Z775⟩,⟨(R (R (R Z1675 u88 88) u94 94) u128 128),Z5990,(R (R (R Z1675 u88 88) u94 94) u128 128),(R (R (R Z1675 u88 88) u94 94) u128 128)⟩,⟨(R u49 Z2525 49),(R Z7086 u94 94),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3572⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3875,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u24 Z1097 24),(R (R Z5054 u12 12) u76 76),(R u24 Z1097 24),(R u24 Z1097 24)⟩,⟨Z2044,Z6352,Z2044,Z2044⟩,⟨(R u118 (R Z2783 u102 102) 118),(R (R Z7323 u16 16) u94 94),(R u118 (R Z2783 u102 102) 118),(R u118 (R Z2783 u102 102) 118)⟩⟩,⟨⟨(R u38 Z266 38),Z4190,(R u38 Z266 38),(R u38 Z266 38)⟩,⟨Z1313,Z5207,Z1313,Z1313⟩,⟨(R u43 Z2223 43),(R Z6774 u16 16),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z2994,(R Z7492 u94 94),Z2994,Z2994⟩⟩,⟨⟨Z459,(R Z4755 u78 78),Z459,Z459⟩,⟨(R u93 Z1509 93),Z5639,(R u93 Z1509 93),(R u93 Z1509 93)⟩,⟨(R u45 (R u38 Z2337 38) 45),(R Z6950 u94 94),(R u45 (R u38 Z2337 38) 45),(R u45 (R u38 Z2337 38) 45)⟩,⟨Z3252,Z7797,Z3252,Z3252⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4936 u12 12) u76 76),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1780 u102 102),(R Z6066 u94 94),(R Z1780 u102 102),(R Z1780 u102 102)⟩,⟨(R u49 Z2578 49),(R (R Z7162 u64 64) u128 128),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4012,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u24 (R u23 Z1152 23) 24),(R Z5082 u78 78),(R u24 (R u23 Z1152 23) 24),(R u24 (R u23 Z1152 23) 24)⟩,⟨(R u38 Z2062 38),(R Z6534 u94 94),(R u38 Z2062 38),(R u38 Z2062 38)⟩,⟨Z2827,(R (R Z7368 u16 16) u94 94),Z2827,Z2827⟩⟩,⟨⟨(R u23 Z317 23),Z4432,(R u23 Z317 23),(R u23 Z317 23)⟩,⟨Z1335,Z5276,Z1335,Z1335⟩,⟨(R u107 Z2241 107),Z6813,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3067,(R (R Z7556 u64 64) u128 128),Z3067,Z3067⟩⟩,⟨⟨(R u107 Z556 107),Z4795,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1538,Z5774,Z1538,Z1538⟩,⟨(R Z2456 u64 64),(R Z7001 u94 94),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3376,(R (R Z7847 u64 64) u128 128),Z3376,Z3376⟩⟩,⟨⟨Z930,(R (R Z4960 u12 12) u76 76),Z930,Z930⟩,⟨Z1850,Z6126,Z1850,Z1850⟩,⟨Z2645,Z7197,Z2645,Z2645⟩,Z3684⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4072 u12 12) u76 76),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u24 (R u23 Z1203 23) 24),(R Z5126 u78 78),(R u24 (R u23 Z1203 23) 24),(R u24 (R u23 Z1203 23) 24)⟩,⟨Z2095,Z6620,Z2095,Z2095⟩,⟨(R u118 Z2878 118),Z7398,(R u118 Z2878 118),(R u118 Z2878 118)⟩⟩,⟨⟨Z354,Z4596,Z354,Z354⟩,⟨(R u27 Z1365 27),Z5402,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u45 Z2300 45),(R (R Z6882 u64 64) u128 128),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3102,(R (R Z7626 u64 64) u128 128),Z3102,Z3102⟩⟩,⟨⟨(R Z697 u16 16),Z4884,(R Z697 u16 16),(R Z697 u16 16)⟩,⟨(R u27 Z1591 27),Z5846,(R u27 Z1591 27),(R u27 Z1591 27)⟩,⟨(R u113 Z2506 113),(R (R Z7035 u64 64) u128 128),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3464⟩,⟨⟨(R u24 Z994 24),(R (R Z5014 u12 12) u76 76),(R u24 Z994 24),(R u24 Z994 24)⟩,⟨Z1882,Z6202,Z1882,Z1882⟩,⟨Z2667,(R Z7259 u94 94),Z2667,Z2667⟩,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3854,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1036 u88 88),(R (R Z5042 u12 12) u76 76),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z2015,Z6300,Z2015,Z2015⟩,⟨(R u113 Z2720 113),(R Z7302 u16 16),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u65 Z225 65),(R Z4124 u78 78),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1254,(R Z5182 u78 78),Z1254,Z1254⟩,⟨Z2201,Z6726,Z2201,Z2201⟩,⟨Z2982,(R (R Z7452 u64 64) u128 128),Z2982,Z2982⟩⟩,⟨⟨(R Z402 u88 88),(R (R Z4741 u12 12) u76 76),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1450,Z5608,Z1450,Z1450⟩,⟨(R u109 Z2325 109),(R Z6930 u16 16),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R Z3181 u64 64),(R (R Z7768 u64 64) u128 128),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z813,(R (R (R Z4920 u12 12) u76 76) u78 78),Z813,Z813⟩,⟨(R u49 (R u1 Z1694 1) 49),Z6022,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u49 Z2532 49),(R Z7128 u94 94),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3579⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3879,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u24 Z1106 24),(R Z5058 u78 78),(R u24 Z1106 24),(R u24 Z1106 24)⟩,⟨Z2049,Z6372,Z2049,Z2049⟩,⟨Z2787,(R Z7327 u16 16),Z2787,Z2787⟩⟩,⟨⟨Z285,Z4226,Z285,Z285⟩,⟨Z1317,Z5219,Z1317,Z1317⟩,⟨(R u107 Z2227 107),Z6780,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z2998,Z7523,Z2998,Z2998⟩⟩,⟨⟨(R Z483 u12 12),(R Z4764 u78 78),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R (R u93 Z1515 93) u94 94),Z5647,(R (R u93 Z1515 93) u94 94),(R (R u93 Z1515 93) u94 94)⟩,⟨(R u109 Z2358 109),Z6961,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R Z3261 u128 128),(R (R Z7807 u64 64) u128 128),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨Z904,(R (R Z4943 u12 12) u76 76),Z904,Z904⟩,⟨(R u43 Z1789 43),Z6090,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2602 113),(R Z7173 u16 16),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3652⟩⟩,⟨⟨⟨Z88,Z4048,Z88,Z88⟩,⟨(R u24 (R u23 Z1156 23) 24),(R Z5086 u78 78),(R u24 (R u23 Z1156 23) 24),(R u24 (R u23 Z1156 23) 24)⟩,⟨Z2066,Z6562,Z2066,Z2066⟩,⟨(R Z2836 u87 87),(R Z7377 u16 16),(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨Z331,Z4458,Z331,Z331⟩,⟨Z1342,Z5302,Z1342,Z1342⟩,⟨(R u43 Z2245 43),(R (R Z6847 u64 64) u128 128),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z3076,(R Z7598 u94 94),Z3076,Z3076⟩⟩,⟨⟨(R u45 Z631 45),Z4828,(R u45 Z631 45),(R u45 Z631 45)⟩,⟨(R Z1543 u29 29),Z5778,(R Z1543 u29 29),(R Z1543 u29 29)⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z7006 u94 94),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3395⟩,⟨⟨Z934,(R (R Z4964 u12 12) u76 76),Z934,Z934⟩,⟨Z1859,Z6140,Z1859,Z1859⟩,⟨Z2650,Z7209,Z2650,Z2650⟩,Z3708⟩⟩,⟨⟨⟨Z164,(R (R Z4096 u12 12) u76 76),Z164,Z164⟩,⟨(R u24 (R u23 Z1207 23) 24),(R Z5154 u78 78),(R u24 (R u23 Z1207 23) 24),(R u24 (R u23 Z1207 23) 24)⟩,⟨(R Z2099 u102 102),(R (R Z6650 u64 64) u128 128),(R Z2099 u102 102),(R Z2099 u102 102)⟩,⟨(R u113 Z2924 113),Z7406,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u24 Z365 24),Z4616,(R u24 Z365 24),(R u24 Z365 24)⟩,⟨(R u27 Z1381 27),Z5409,(R u27 Z1381 27),(R u27 Z1381 27)⟩,⟨(R u45 Z2308 45),(R Z6892 u94 94),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R u45 Z3108 45),Z7695,(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨(R Z748 u16 16),Z4894,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1608,Z5866,Z1608,Z1608⟩,⟨(R u113 Z2510 113),Z7045,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3491⟩,⟨⟨(R u24 Z1001 24),(R (R Z5018 u12 12) u76 76),(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨Z1886,(R (R Z6230 u64 64) u128 128),Z1886,Z1886⟩,⟨Z2672,(R (R (R Z7264 u64 64) u94 94) u128 128),Z2672,Z2672⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3861,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1040 u88 88),(R (R Z5046 u12 12) u76 76),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z2021,Z6324,Z2021,Z2021⟩,⟨(R u118 Z2764 118),(R Z7309 u16 16),(R u118 Z2764 118),(R u118 Z2764 118)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4161 u78 78),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u93 Z1299 93),(R Z5186 u78 78),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2205,Z6749,Z2205,Z2205⟩,⟨Z2986,(R Z7459 u94 94),Z2986,Z2986⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4746 u12 12) u76 76),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R (R Z1460 u76 76) u91 91),Z5615,(R (R Z1460 u76 76) u91 91),(R (R Z1460 u76 76) u91 91)⟩,⟨Z2329,Z6936,Z2329,Z2329⟩,⟨(R u118 Z3201 118),(R Z7776 u94 94),(R u118 Z3201 118),(R u118 Z3201 118)⟩⟩,⟨⟨(R (R Z826 u76 76) u78 78),(R (R Z4927 u12 12) u76 76),(R (R Z826 u76 76) u78 78),(R (R Z826 u76 76) u78 78)⟩,⟨Z1731,Z6034,Z1731,Z1731⟩,⟨(R u113 Z2552 113),(R Z7138 u94 94),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3602⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3883,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1127,(R Z5068 u78 78),Z1127,Z1127⟩,⟨(R u38 Z2053 38),(R (R Z6398 u64 64) u128 128),(R u38 Z2053 38),(R u38 Z2053 38)⟩,⟨(R u23 Z2802 23),(R (R Z7353 u16 16) u94 94),(R u23 Z2802 23),(R u23 Z2802 23)⟩⟩,⟨⟨(R (R Z297 u78 78) u102 102),Z4246,(R (R Z297 u78 78) u102 102),(R (R Z297 u78 78) u102 102)⟩,⟨Z1321,Z5246,Z1321,Z1321⟩,⟨(R u107 Z2232 107),(R (R Z6792 u64 64) u128 128),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u43 (R u27 Z3018 27) 43),(R Z7532 u94 94),(R u43 (R u27 Z3018 27) 43),(R u43 (R u27 Z3018 27) 43)⟩⟩,⟨⟨(R (R Z507 u76 76) u78 78),Z4769,(R (R Z507 u76 76) u78 78),(R (R Z507 u76 76) u78 78)⟩,⟨Z1530,Z5754,Z1530,Z1530⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6969,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3327,Z7820,Z3327,Z3327⟩⟩,⟨⟨Z908,(R (R Z4948 u12 12) u76 76),Z908,Z908⟩,⟨(R u107 Z1819 107),(R (R Z6100 u64 64) u128 128),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2612 113),(R (R Z7179 u16 16) u94 94),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3671⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4056 u12 12) u76 76),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u23 Z1160 23),(R Z5096 u78 78),(R u23 Z1160 23),(R u23 Z1160 23)⟩,⟨Z2081,(R Z6574 u94 94),Z2081,Z2081⟩,⟨Z2840,(R Z7386 u16 16),Z2840,Z2840⟩⟩,⟨⟨Z344,Z4556,Z344,Z344⟩,⟨Z1353,Z5306,Z1353,Z1353⟩,⟨(R u107 Z2269 107),(R (R (R Z6855 u64 64) u94 94) u128 128),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3082,(R Z7603 u94 94),Z3082,Z3082⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4836,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u27 (R u23 Z1577 23) 27),Z5797,(R u27 (R u23 Z1577 23) 27),(R u27 (R u23 Z1577 23) 27)⟩,⟨Z2479,(R (R Z7015 u64 64) u128 128),Z2479,Z2479⟩,Z3452⟩,⟨⟨(R (R Z984 u87 87) u91 91),(R (R Z4984 u12 12) u76 76),(R (R Z984 u87 87) u91 91),(R (R Z984 u87 87) u91 91)⟩,⟨Z1869,Z6160,Z1869,Z1869⟩,⟨Z2659,(R Z7239 u94 94),Z2659,Z2659⟩,Z3715⟩⟩,⟨⟨⟨Z179,(R (R Z4104 u12 12) u76 76),Z179,Z179⟩,⟨(R u24 (R u23 Z1211 23) 24),(R Z5159 u78 78),(R u24 (R u23 Z1211 23) 24),(R u24 (R u23 Z1211 23) 24)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R Z6686 u64 64) u128 128),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2942,Z7416,Z2942,Z2942⟩⟩,⟨⟨(R Z375 u16 16),Z4692,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R u27 Z1385 27),Z5415,(R u27 Z1385 27),(R u27 Z1385 27)⟩,⟨(R u45 Z2312 45),Z6902,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u109 Z3137 109),(R (R Z7726 u64 64) u128 128),(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨Z753,(R (R (R Z4904 u12 12) u76 76) u78 78),Z753,Z753⟩,⟨(R u24 Z1627 24),Z5956,(R u24 Z1627 24),(R u24 Z1627 24)⟩,⟨(R u113 Z2515 113),(R (R Z7059 u16 16) u94 94),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3546⟩,⟨⟨(R u24 Z1007 24),(R (R Z5023 u12 12) u76 76),(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨Z1890,(R Z6244 u16 16),Z1890,Z1890⟩,⟨Z2676,(R (R Z7277 u64 64) u128 128),Z2676,Z2676⟩,Z3774⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3866,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u93 Z1077 93),(R (R Z5050 u12 12) u76 76),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z2032,Z6338,Z2032,Z2032⟩,⟨(R u118 Z2775 118),(R Z7315 u16 16),(R u118 Z2775 118),(R u118 Z2775 118)⟩⟩,⟨⟨Z247,(R Z4176 u78 78),Z247,Z247⟩,⟨Z1309,(R Z5192 u78 78),Z1309,Z1309⟩,⟨(R u43 Z2214 43),(R Z6766 u16 16),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z2990,Z7474,Z2990,Z2990⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4750 u12 12) u76 76),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u93 Z1503 93),Z5621,(R u93 Z1503 93),(R u93 Z1503 93)⟩,⟨(R u45 Z2333 45),Z6941,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R Z3234 u64 64),(R (R (R Z7786 u64 64) u94 94) u128 128),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4932 u12 12) u76 76),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1772,Z6044,Z1772,Z1772⟩,⟨(R u113 Z2556 113),Z7149,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3615⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z3976 u12 12) u76 76),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z1142 u88 88) u94 94),(R Z5072 u78 78),(R (R Z1142 u88 88) u94 94),(R (R Z1142 u88 88) u94 94)⟩,⟨Z2057,(R (R Z6446 u64 64) u128 128),Z2057,Z2057⟩,⟨Z2816,(R (R Z7362 u16 16) u94 94),Z2816,Z2816⟩⟩,⟨⟨(R u23 Z308 23),Z4296,(R u23 Z308 23),(R u23 Z308 23)⟩,⟨Z1325,Z5272,Z1325,Z1325⟩,⟨(R u107 Z2236 107),(R (R Z6805 u64 64) u128 128),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u107 Z3037 107),Z7543,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R (R Z511 u76 76) u78 78),Z4782,(R (R Z511 u76 76) u78 78),(R (R Z511 u76 76) u78 78)⟩,⟨Z1534,Z5769,Z1534,Z1534⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6994,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3357,(R (R Z7832 u64 64) u128 128),Z3357,Z3357⟩⟩,⟨⟨Z923,(R (R Z4953 u12 12) u76 76),Z923,Z923⟩,⟨Z1837,Z6112,Z1837,Z1837⟩,⟨(R u113 Z2617 113),Z7191,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3679⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4062 u12 12) u76 76),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u23 Z1165 23),(R Z5117 u78 78),(R u23 Z1165 23),(R u23 Z1165 23)⟩,⟨Z2085,(R (R (R Z6598 u64 64) u94 94) u128 128),Z2085,Z2085⟩,⟨(R (R Z2861 u54 54) u64 64),(R (R (R Z7391 u16 16) u64 64) u128 128),(R (R Z2861 u54 54) u64 64),(R (R Z2861 u54 54) u64 64)⟩⟩,⟨⟨(R Z350 u87 87),Z4576,(R Z350 u87 87),(R Z350 u87 87)⟩,⟨Z1357,Z5376,Z1357,Z1357⟩,⟨(R u107 Z2274 107),Z6863,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z3098,Z7613,Z3098,Z3098⟩⟩,⟨⟨(R Z692 u16 16),Z4864,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u23 Z1581 23),Z5803,(R u23 Z1581 23),(R u23 Z1581 23)⟩,⟨(R Z2485 u128 128),Z7024,(R Z2485 u128 128),(R Z2485 u128 128)⟩,Z3458⟩,⟨⟨Z989,(R (R Z4988 u12 12) u76 76),Z989,Z989⟩,⟨Z1876,Z6176,Z1876,Z1876⟩,⟨Z2663,Z7249,Z2663,Z2663⟩,Z3724⟩⟩,⟨⟨⟨(R Z188 u76 76),(R (R Z4110 u12 12) u76 76),(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R u24 Z1215 24),(R Z5164 u78 78),(R u24 Z1215 24),(R u24 Z1215 24)⟩,⟨Z2155,(R (R Z6710 u64 64) u128 128),Z2155,Z2155⟩,⟨Z2962,Z7434,Z2962,Z2962⟩⟩,⟨⟨Z384,Z4708,Z384,Z384⟩,⟨(R u27 Z1415 27),Z5474,(R u27 Z1415 27),(R u27 Z1415 27)⟩,⟨(R u109 Z2316 109),(R (R Z6916 u64 64) u128 128),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u109 Z3145 109),(R Z7738 u94 94),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨Z762,(R (R (R Z4911 u12 12) u76 76) u78 78),Z762,Z762⟩,⟨Z1657,Z5970,Z1657,Z1657⟩,⟨(R u113 Z2519 113),Z7069,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3553⟩,⟨⟨Z1019,(R (R Z5027 u12 12) u76 76),Z1019,Z1019⟩,⟨(R Z1939 u102 102),(R Z6272 u16 16),(R Z1939 u102 102),(R Z1939 u102 102)⟩,⟨Z2680,(R (R Z7292 u64 64) u128 128),Z2680,Z2680⟩,Z3799⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35051 ok35051)
