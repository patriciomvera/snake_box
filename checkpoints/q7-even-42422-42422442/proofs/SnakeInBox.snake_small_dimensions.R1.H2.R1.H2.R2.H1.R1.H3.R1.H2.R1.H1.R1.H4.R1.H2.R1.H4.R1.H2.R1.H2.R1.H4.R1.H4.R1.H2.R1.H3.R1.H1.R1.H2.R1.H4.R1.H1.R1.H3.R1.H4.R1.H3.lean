import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1_H4_R1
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
private def s9585 : Store4 := (node (node (node (node (node (lf 1106053) (lf 9445854497302812229816) (lf 1106053) (lf 1106053)) (node (lf 7583834161) (lf 16107044931) (lf 7583834161) (lf 7583834161)) (node (lf 1663051) (lf 131948912050206) (lf 1663051) (lf 1663051)) (node (lf 6241820749) (lf 8322023482) (lf 6241820749) (lf 6241820749))) (node (node (lf 5301854223) (lf 17249009904) (lf 5301854223) (lf 5301854223)) (node (lf 35737953558553) (lf 136349643374616) (lf 35737953558553) (lf 35737953558553)) (node (lf 794701) (lf 109963377180726) (lf 794701) (lf 794701)) (node (lf 9445746397716005191840) (lf 101165807681592) (lf 9445746397716005191840) (lf 9445746397716005191840))) (node (node (lf 2080579607) (lf 3408193) (lf 2080579607) (lf 2080579607)) (node (lf 4362592315) (lf 900803493190172696) (lf 4362592315) (lf 4362592315)) (node (lf 679959) (lf 16643981376) (lf 679959) (lf 679959)) (lf 7449960491)) (node (node (lf 1288063580368977934) (lf 3375481) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 1441187619047669808) (lf 13825064990) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 14564368585) (lf 4295442478) (lf 14564368585) (lf 14564368585)) (lf 2007157))) (node (node (node (lf 10000343173) (lf 1007675) (lf 10000343173) (lf 10000343173)) (node (lf 2007219) (lf 900803493189894168) (lf 2007219) (lf 2007219)) (node (lf 1679437) (lf 475182) (lf 1679437) (lf 1679437)) (node (lf 15101305037) (lf 1008916274136809536) (lf 15101305037) (lf 15101305037))) (node (node (lf 106505) (lf 3375385) (lf 106505) (lf 106505)) (node (lf 1515703) (lf 954846689523777560) (lf 1515703) (lf 1515703)) (node (lf 925793) (lf 13825065018) (lf 925793) (lf 925793)) (lf 1925315)) (node (node (lf 10330573011789929414664) (lf 3547567) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 4362592303) (lf 8855337958876459368472) (lf 4362592303) (lf 4362592303)) (node (lf 2023641) (lf 136352864600136) (lf 2023641) (lf 2023641)) (lf 1941613)) (node (node (lf 417827) (lf 3219847) (lf 417827) (lf 417827)) (node (lf 1613893) (lf 16643981342) (lf 1613893) (lf 1613893)) (node (lf 16711950553) (lf 123153624596526) (lf 16711950553) (lf 16711950553)) (lf 16712114389))) (node (node (node (lf 11208302727) (lf 1711436586065756252) (lf 11208302727) (lf 11208302727)) (node (lf 2007189) (lf 10200924184) (lf 2007189) (lf 2007189)) (node (lf 1062970472097464460) (lf 13825065006) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 1810637) (lf 8265096218100487585864) (lf 1810637) (lf 1810637))) (node (node (lf 1220629) (lf 3490079) (lf 1220629) (lf 1220629)) (node (lf 16711622839) (lf 83567179153432) (lf 16711622839) (lf 16711622839)) (node (lf 102762974726248130400632900) (lf 16643981370) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 15906676933)) (node (node (lf 7969822190145161576596) (lf 3408215) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 4228341807) (lf 9150512885654113337368) (lf 4228341807) (lf 4228341807)) (node (lf 6510288981) (lf 131955623329876) (lf 6510288981) (lf 6510288981)) (lf 131957302001868)) (node (node (lf 11879637129) (lf 3506557) (lf 11879637129) (lf 11879637129)) (node (lf 8412670170696942895236) (lf 131948911902750) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16711884953) (lf 8265042165009354391606) (lf 16711884953) (lf 16711884953)) (lf 8121147447))) (node (node (node (lf 900803497552822404) (lf 210014909153342) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 1107986675685277862) (lf 109961363914776) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 647241) (lf 16643981358) (lf 647241) (lf 647241)) (node (lf 193520556802136) (lf 140746615668744) (lf 193520556802136) (lf 193520556802136))) (node (node (lf 14295441557) (lf 3277107) (lf 14295441557) (lf 14295441557)) (node (lf 11585104751532957909018) (lf 954846689523875864) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 9003002018649834406036) (lf 13825065024) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 136905372803273)) (node (node (lf 1319067) (lf 3408225) (lf 1319067) (lf 1319067)) (node (lf 4228309023) (lf 475166) (lf 4228309023) (lf 4228309023)) (node (lf 6510288921) (lf 136355548954736) (lf 6510288921) (lf 6510288921)) (lf 7584194609)) (node (node (lf 26941189349391) (lf 3441023) (lf 26941189349391) (lf 26941189349391)) (node (lf 128106595131529) (lf 136347495383070) (lf 128106595131529) (lf 128106595131529)) (node (lf 12765696388744587329562) (lf 116553870213178) (lf 12765696388744587329562) (lf 12765696388744587329562)) (lf 16712130743)))) (node (node (node (node (lf 1138821) (lf 9187586568371679461560) (lf 1138821) (lf 1138821)) (node (lf 1966257) (lf 1335420) (lf 1966257) (lf 1966257)) (node (lf 13893214411) (lf 136347495432222) (lf 13893214411) (lf 13893214411)) (node (lf 8389369941) (lf 1008916274136809530) (lf 8389369941) (lf 8389369941))) (node (node (lf 9597698182) (lf 17249009888) (lf 9597698182) (lf 9597698182)) (node (lf 66524816023607) (lf 10201563160) (lf 66524816023607) (lf 66524816023607)) (node (lf 925773) (lf 131953610063926) (lf 925773) (lf 925773)) (node (lf 1153045214564941984) (lf 17181179966) (lf 1153045214564941984) (lf 1153045214564941984))) (node (node (lf 3691241495) (lf 3440961) (lf 3691241495) (lf 3691241495)) (node (lf 35738356211743) (lf 927825091357048856) (lf 35738356211743) (lf 35738356211743)) (node (lf 974871) (lf 1015872) (lf 974871) (lf 974871)) (lf 16040960235)) (node (node (lf 15100813465) (lf 3408249) (lf 15100813465) (lf 15100813465)) (node (lf 1614019) (lf 14227767326) (lf 1614019) (lf 1614019)) (node (lf 16711885013) (lf 123151745286190) (lf 16711885013) (lf 16711885013)) (lf 68727597867093))) (node (node (node (lf 13221568645) (lf 16846307562) (lf 13221568645) (lf 13221568645)) (node (lf 1515669) (lf 954846689523646488) (lf 1515669) (lf 1515669)) (node (lf 7315497029) (lf 524334) (lf 7315497029) (lf 7315497029)) (node (lf 1843421) (lf 1080973869248479296) (lf 1843421) (lf 1843421))) (node (node (lf 401421) (lf 3424537) (lf 401421) (lf 401421)) (node (lf 12416639129) (lf 1008889885857529880) (lf 12416639129) (lf 12416639129)) (node (lf 696403) (lf 14227767354) (lf 696403) (lf 696403)) (lf 1990851)) (node (node (lf 10330573028832560988180) (lf 3375445) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 4362592287) (lf 9150485864056349065240) (lf 4362592287) (lf 4362592287)) (node (lf 1777815) (lf 13422788680) (lf 1777815) (lf 1777815)) (lf 68727060930637)) (node (node (lf 1368227) (lf 3375485) (lf 1368227) (lf 1368227)) (node (lf 117111747322053) (lf 1015838) (lf 117111747322053) (lf 117111747322053)) (node (lf 15101272217) (lf 1008906378532044854) (lf 15101272217) (lf 15101272217)) (lf 16443547861))) (node (node (node (lf 1122313) (lf 1711436586065690716) (lf 1122313) (lf 1122313)) (node (lf 93696104730989123407855638) (lf 100065759117336) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1071978770998051014) (lf 14227767342) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 1843423) (lf 1008916276016054344) (lf 1843423) (lf 1843423))) (node (node (lf 14295408787) (lf 3522847) (lf 14295408787) (lf 14295408787)) (node (lf 136901614297241) (lf 900803493190123544) (lf 136901614297241) (lf 136901614297241)) (node (lf 102762974726248130400632852) (lf 1015866) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 16443547845)) (node (node (lf 7969822186296669536392) (lf 3359067) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 4228341791) (lf 927825094444171288) (lf 4228341791) (lf 4228341791)) (node (lf 8120901717) (lf 14228095060) (lf 8120901717) (lf 8120901717)) (lf 1957999)) (node (node (lf 12416589961) (lf 3359103) (lf 12416589961) (lf 12416589961)) (node (lf 5302198343) (lf 100059450884126) (lf 5302198343) (lf 5302198343)) (node (lf 1007709) (lf 918834387863830582) (lf 1007709) (lf 1007709)) (lf 974963))) (node (node (node (lf 13758472331) (lf 210014909087806) (lf 13758472331) (lf 13758472331)) (node (lf 1107986675685277846) (lf 112160387203096) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 794703) (lf 1015854) (lf 794703) (lf 794703)) (node (lf 141302345441441) (lf 140746884104204) (lf 141302345441441) (lf 141302345441441))) (node (node (lf 14295408773) (lf 3424567) (lf 14295408773) (lf 14295408773)) (node (lf 11585104751532957843482) (lf 1008889885857628184) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 9002984002601856041108) (lf 14227767360) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 16712081641)) (node (node (lf 1319053) (lf 3490145) (lf 1319053) (lf 1319053)) (node (lf 4228243487) (lf 524318) (lf 4228243487) (lf 4228243487)) (node (lf 8120901705) (lf 16107143280) (lf 8120901705) (lf 8120901705)) (lf 141303419363565)) (node (node (lf 1450033) (lf 3506559) (lf 1450033) (lf 1450033)) (node (lf 1044953874296258756) (lf 109955995140126) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 9224371956932425629850) (lf 123151745286202) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 2039929)))) (node (node (node (node (lf 1138823) (lf 1024123) (lf 1138823) (lf 1138823)) (node (lf 11289920813158002606098) (lf 10200793112) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 15772262603) (lf 1080980466318344222) (lf 15772262603) (lf 15772262603)) (node (lf 8389369933) (lf 123153624596538) (lf 8389369933) (lf 8389369933))) (node (node (lf 122893) (lf 17248944352) (lf 122893) (lf 122893)) (node (lf 66524279136281) (lf 83567179055128) (lf 66524279136281) (lf 66524279136281)) (node (lf 794697) (lf 13422362682) (lf 794697) (lf 794697)) (node (lf 106994141370981130044981282) (lf 140749300023344) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 12282175639) (lf 3506497) (lf 12282175639) (lf 12282175639)) (node (lf 4362592311) (lf 1080947480969347096) (lf 4362592311) (lf 4362592311)) (node (lf 12618104419557378146326) (lf 112163608428616) (lf 12618104419557378146326) (lf 12618104419557378146326)) (lf 16846266603)) (node (node (lf 15033704600) (lf 3424633) (lf 15033704600) (lf 15033704600)) (node (lf 1630403) (lf 15033171998) (lf 1630403) (lf 1630403)) (node (lf 14564368537) (lf 131948912050222) (lf 14564368537) (lf 14564368537)) (lf 68727329300565))) (node (node (node (lf 2617319431) (lf 14020088513050675347548) (lf 2617319431) (lf 2617319431)) (node (lf 2007225) (lf 1116976278524903448) (lf 2007225) (lf 2007225)) (node (lf 1062970472097464516) (lf 13422362670) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 14832804045) (lf 123153624596544) (lf 14832804045) (lf 14832804045))) (node (node (lf 401417) (lf 3359007) (lf 401417) (lf 401417)) (node (lf 16711622839) (lf 83571205586968) (lf 16711622839) (lf 16711622839)) (node (lf 1745107) (lf 15033172026) (lf 1745107) (lf 1745107)) (lf 8929278100447367282850)) (node (node (lf 10330573028832560988168) (lf 3391829) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 34638576148511) (lf 900803496679899160) (lf 34638576148511) (lf 34638576148511)) (node (lf 1728711) (lf 136353133035596) (lf 1728711) (lf 1728711)) (lf 131957302051044)) (node (node (lf 1466531) (lf 3391869) (lf 1466531) (lf 1466531)) (node (lf 117111478853765) (lf 100059182383134) (lf 117111478853765) (lf 117111478853765)) (node (lf 16711885001) (lf 100063880101942) (lf 16711885001) (lf 16711885001)) (lf 2023543))) (node (node (node (lf 4899151881) (lf 1711436585663037532) (lf 4899151881) (lf 4899151881)) (node (lf 93696104730989123407757334) (lf 10201022488) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 999912930287337614) (lf 15033172014) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 1827023) (lf 1080987064193646688) (lf 1827023) (lf 1827023))) (node (node (lf 1253525) (lf 3211559) (lf 1253525) (lf 1253525)) (node (lf 1515673) (lf 918817891968040984) (lf 1515673) (lf 1515673)) (node (lf 9003002018649834406084) (lf 13422362688) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 7047274535)) (node (node (lf 7969822190145161560200) (lf 3391835) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 34638307647519) (lf 376862) (lf 34638307647519) (lf 34638307647519)) (node (lf 5973385241) (lf 131956428636256) (lf 5973385241) (lf 5973385241)) (lf 7584211023)) (node (node (lf 1044936280432230564) (lf 3383707) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 13893181639) (lf 112155286781982) (lf 13893181639) (lf 13893181639)) (node (lf 761883) (lf 8265069186607118663734) (lf 761883) (lf 761883)) (lf 974951))) (node (node (node (lf 1171471) (lf 210014640652350) (lf 1171471) (lf 1171471)) (node (lf 1107986675685179542) (lf 116558433779736) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 925775) (lf 12214288438) (lf 925775) (lf 925775)) (node (lf 1153045214564942040) (lf 140747018321934) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 1745045) (lf 3391803) (lf 1745045) (lf 1745045)) (node (lf 35738356244527) (lf 1080947480969297944) (lf 35738356244527) (lf 35738356244527)) (node (lf 974937) (lf 15033172032) (lf 974937) (lf 974937)) (lf 16175145161)) (node (node (lf 1288063580369010710) (lf 3514795) (lf 1288063580369010710) (lf 1288063580369010710)) (node (lf 175926223028280) (lf 13422362654) (lf 175926223028280) (lf 175926223028280)) (node (lf 8120901657) (lf 16644014200) (lf 8120901657) (lf 8120901657)) (lf 132507192107185)) (node (node (lf 4362477615) (lf 3539327) (lf 4362477615) (lf 4362477615)) (node (lf 972888033719779464) (lf 113254932676638) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 6510321749) (lf 131948912050234) (lf 6510321749) (lf 6510321749)) (lf 13872496543863466033208)))) (node (node (node (node (lf 7158066364012550996100) (lf 8389615675) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11289920815357025861650) (lf 83566776270872) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 13758980235) (lf 1117024657037197342) (lf 13758980235) (lf 13758980235)) (node (lf 15101305045) (lf 1117024657037197370) (lf 15101305045) (lf 15101305045))) (node (node (lf 3288457225) (lf 3285391) (lf 3288457225) (lf 3288457225)) (node (lf 66524816023577) (lf 918817891967942680) (lf 66524816023577) (lf 66524816023577)) (node (lf 925769) (lf 13690830906) (lf 925769) (lf 925769)) (lf 1925349)) (node (node (lf 31337759301653) (lf 3522881) (lf 31337759301653) (lf 31337759301653)) (node (lf 35738356146207) (lf 7822320290746845429784) (lf 35738356146207) (lf 35738356146207)) (node (lf 1777863) (lf 131954818023496) (lf 1777863) (lf 1777863)) (lf 15906726091)) (node (node (lf 319523) (lf 3449251) (lf 319523) (lf 319523)) (node (lf 1663171) (lf 16107044894) (lf 1663171) (lf 1663171)) (node (lf 15101272265) (lf 1008916274136809518) (lf 15101272265) (lf 15101272265)) (lf 16443662549))) (node (node (node (lf 9597689991) (lf 1711436586065756268) (lf 9597689991) (lf 9597689991)) (node (lf 2007205) (lf 83571205455896) (lf 2007205) (lf 2007205)) (node (lf 990904631520952460) (lf 13690830894) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 1810645) (lf 1117024657037197376) (lf 1810645) (lf 1810645))) (node (node (lf 3422724115) (lf 3408159) (lf 3422724115) (lf 3422724115)) (node (lf 12416639129) (lf 819738703387082776) (lf 12416639129) (lf 12416639129)) (node (lf 1728707) (lf 16107044922) (lf 1728707) (lf 1728707)) (lf 15638241477)) (node (node (lf 6789122479188201341064) (lf 3490133) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 4228341815) (lf 7822347312344609701912) (lf 4228341815) (lf 4228341815)) (node (lf 2023575) (lf 13691224140) (lf 2023575) (lf 2023575)) (lf 131957302051020)) (node (node (lf 10847144907794593103878) (lf 3416479) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 8412634141899923931268) (lf 3892690974) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 14564270233) (lf 1008906378532094006) (lf 14564270233) (lf 14564270233)) (lf 991351))) (node (node (node (lf 13490135177) (lf 210014909153390) (lf 13490135177) (lf 13490135177)) (node (lf 828762948696850582) (lf 10201071640) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 647245) (lf 16107044910) (lf 647245) (lf 647245)) (node (lf 1843297) (lf 792721504474628104) (lf 1843297) (lf 1843297))) (node (node (lf 14295441557) (lf 3195187) (lf 14295441557) (lf 14295441557)) (node (lf 16711622809) (lf 927825091356999704) (lf 16711622809) (lf 16711622809)) (node (lf 8117540287063797563540) (lf 13690830912) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 16175145191)) (node (node (lf 3959676955) (lf 3375457) (lf 3959676955) (lf 3959676955)) (node (lf 4228309039) (lf 12214255646) (lf 4228309039) (lf 4228309039)) (node (lf 8120967257) (lf 15033401440) (lf 8120967257) (lf 8120967257)) (lf 7584210991)) (node (node (lf 1044936280432214152) (lf 3408255) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 13490512007) (lf 116553870163998) (lf 13490512007) (lf 13490512007)) (node (lf 1007643) (lf 8855446061760190873654) (lf 1007643) (lf 1007643)) (lf 974903))) (node (node (node (lf 3154370575) (lf 141303956250849) (lf 3154370575) (lf 3154370575)) (node (lf 1515577) (lf 131951596797976) (lf 1515577) (lf 1515577)) (node (lf 630857) (lf 12214337590) (lf 630857) (lf 630857)) (node (lf 1013431976714764448) (lf 1062946279820984368) (lf 1013431976714764448) (lf 1013431976714764448))) (node (node (lf 1237015) (lf 3375425) (lf 1237015) (lf 1237015)) (node (lf 35738356244511) (lf 83571205685272) (lf 35738356244511) (lf 35738356244511)) (node (lf 729111) (lf 16107044928) (lf 729111) (lf 729111)) (lf 16712016073)) (node (node (lf 1288063580369010702) (lf 3260771) (lf 1288063580369010702) (lf 1288063580369010702)) (node (lf 175926223028272) (lf 13690830878) (lf 175926223028272) (lf 175926223028272)) (node (lf 15101272277) (lf 100059450884142) (lf 15101272277) (lf 15101272277)) (lf 7852679219)) (node (node (lf 62126769446959) (lf 819744752580083736) (lf 62126769446959) (lf 62126769446959)) (node (lf 1044953874296258696) (lf 116553870213150) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 8389402717) (lf 136347495432250) (lf 8389402717) (lf 8389402717)) (lf 13872496543862660726840)))))
set_option maxRecDepth 524288 in
private def p9585 : Prog := (q (q (ReplayFast.packedGroup 6 0x9e413d822b0776009c026421583de032c07083e7047e05dc13941ff83fe05dc1fb420f81820fd40bc41b380de0f3c02f817703fd03be09b816504de083a027c035026e063c0b2820f036603bc004808d009d069611381a4841f00dc0e7418181820602105c1ef01960efa0c0c1ef0302078c1df41f783c207a60c5815f007a0f5a06ac04301a902960ae80a4832308141e640fd82ba03f200dc191003500e6031803882f3082406081fe828301bc10383c100ae05040bc41db83de09b411b4137831e04da0bdc20b02f5071e06983bc826f059409b404b814e012a0b9c20f02e6085201cc18b0071019e119827d04350036033800c837f0384134821c837b032c06082f4835f032406080cb05dd03360fb80cc833f032c06280c105e5002e05681e9001504ee0fb815104c500e60b5819e801705c401c83d9001604ea07cc06302cd002e0fc80450406014c00581af01f203ba09bc037026d06660de83c480970574025415b82c2071a05cc3fb017103f60a9815b058d03c60c481a081b3072c103821281af004c07e40cf819e035c06d80d105e5035e17680d306bd033e06b80cf01b20bba076c24f046d00ee076803b01e1061e16f80e9064d05560f181fc827f000c00c410d81b6043206ac0d5021b007c03040fb80ae034c104813e81d3015c07440cd80860332032c10d00ca03ec0a2c16b04bd046e1e18144822705ac1fc410d81f6018c03240ff84b6066207ac0f50225038e07181b1022103ee07d8335024a0cf207dc065067a03ec00b81bd00ca05bc07f80f502360ce203ac03500e903ee19e8129067d01d605b804e8023004403a40e981a60fda032c34300ca0a5c074815502b20cec0da833c81d3061c19f8065037e0cf40c581b502ce0edc0ce81a106760cd41a081470306047c08c81e3066e0ce410281ef0206044c0e981db042e043413b80e901f506fe0bf81250242046c19a8337067203d40818113040a074c0cc830b04ae0f3c10d80db05b5061e0328129024e0cf419a81678316059c0ce40cd80ae0332058c15f030d019603282db01620d0c14b818b07560d040b1c041040a07bc1858107803e036c1d4806081f7093409840b180ca02c419d815f030e08840b180b180ca0b6c19f8343024e048c08e8335066e0ce420080f507620074110816703060a5c0aa8041037e03ec074820504320c7c05881e10262092c037825d00c1006e00d8106843303641ef83ca83ff07bc10c40a5814a07fa106c2050419041e083810e87d707bc13143df84f60eec03043ab82d2087c0ca43a783de09d6102821884df06cc07742678206044a132c16904bf062c0ce40cd841203341f542558202072408840098012002c09b4187830e0652129c05707dd094606983aa810b01a4042408780d2021a099c12b026504c60958130846b099c13241a384de068a0bcc27502f1069612f81a482f3094c0bc41a384aa05e20a2c251028906360f781358412015c1ef412d82c2063409a40f783e20e9a028c06300a103c60968234816302c407b40e381c603c20d0c1930345067e0c981a0833b064c0cf41958326067209bc12d026d04ee096813a81df038c0774113832a044a200c167075906e60b681b904050ffe0bf819882c70cec09cc163031e04b401e81e902710ff6081811087f708f411743f9832606240cf424f849e09c204cc09904210fbe02083ee87ef010402e43f584d203821f9c23f01bd0fa610483e884e709d41398218845b082406781f7043104fe116813f027a0faa0ffc1f103fd097606d830a849f097412743f1862e0474091831102060c3a09ac12d0269071e09681c687df081c0f783de84db07f404cc09904d90ee605f804101ba0ee41e043ed878609021efc0d307d5098e0bf820507bd053e0bb8218813309bc1314097812e053c04c43eb87520172028c16b008a02ac02843e983de03041e443e780ba0f961dc80e087c709a406f43e183de0efa1d9c17f076508f6137823c839f04b40e742498326059c0ce42478492091a1efc21907a30f440cc4051806a01421eec205079508ce12482328477099c11d422b84ce08aa1edc18b07ad0f4e137826d04250f1e06283c7079909a61348272846308c41e980de87b304b40c6813887af04b409c413581d604d20ecc17f047e09ac06f81d90425096e12e825a87ab081c108422d8332095c13a822d04e60ef2013c02700c10f4e12e824487a3095c1e7c27504e50f360fb80c504310f2e0fb80d904310f2610c83c784e609d411f80dc84b305fc11b83bf04da04f4137825903310f1607a80fe878709bc13643c1817e015c02e43bf840a08dc10c826d04de09da1dec14300b90ece1088199076609b21ddc25d04610ee6116826984ea08fa11cc0c301460e8211bc205042106d60c981b4846b05840c78136838f06340758136809b029c0ae804c81ef07e40b681bf0405001e07b8006838b07140e3817a844f089c11c41d1846a09a411b41cf831e04e20dac18702be067a0d3c1cf034e0742037c2750459003600681b500dd0ede0c98169043e068208ac19302290ed60b78052849b09bc12643b384de09620a1c14304310ec60ca80f5022b040c08a43af81ea064c08a43ad832606240ce43ab80ae082402f83a984320156118825d04f5013e02a814b009d0e9e0ae80a503f905f60a8817d0331) (ReplayFast.packedGroup 6 0x1aa077c18303c6054c0ed4005800a04fa076c267028e0eb205fc057017d03260c280a8812b02540648300812b032c069837c812301f418b408d81a60252045c15b012204b201dc03b04fd0136045808d00990316040806c816b031410280b5032102fe05f804a8193032417840e581920392074c0c101960be2035c0c900d5039603e801e808b07e402240dd841203641b440db81da04ca00bc1d70192081400b40d983ae032400b40d580fa0c62059c0b303f20352014c0290731031e0db81ac8173082402b80d3017203a204cc19d034205a411040278306081405381ef03c60264013401f81be08fc12283cf04b6007a051c07d019201fe1f183a68037006c0d340678412030406e83c901ca0912030c07d00c9008e0978022807f05a410f83ac803f0ffc09e8274802f01fc04b4007802e0a8c0038357003e0d740f78333026a0baa003c2eb00ce005c15182eb00820564141822904ae04840be8125069e0d4c003834a802f0bac01f801700c20d5a01fc01706ae00fc090834e807f0d4c051803f0695028e00b812506ad005e031816b07f20d3c00f835d032e005a030c17d00ce095a00fc18b003e0eac1ad401f84ca0bac03182a300820194040831b003e031c118806080cf02bc18d4017802e0baa001c02100ca059c14c80030692019c0cb806500fa0072001c167000603dc1a3406780ce0b72001c06502ce0a6409183450312065c00180db0691025e1f1821a8007029c001409584ee08bc1048143078101b606580cd07e501ae03e80de80cf01040538214807701b40358096806b060c0f183e08007000c00e402d81460f1a00ec315006a00740318290803b0c5416a801d0632019404a81e103d200ea00ec02d043e0c6c032820505aa01040658317023a048c09383f106220c3c18683b101ea00740e9806700c100b601680d7063100b601682d480770c4c06c831a806b00ec0c480350632036e0b4819c806b0c6c01a80da807703bc01d831901ef062c1db40ef861e048c18b403582d60fe401d8319006a087c01c403580ca00d418d409b82b2098a022c04501350296052827081d7055c1f540438086037a072c13d01fd038e0ab83d102f1028605083c681c307bc05383c8810b077c04240db85220b54129830880ab032c102821b00aa0fda06cc1e30129035e0b4818b032903560b882008077019400682d4806b0c3c18b81a70067020c0e58081073d00c60c280d8803700d4087400781d600ec0ad8161003600c4019800701ae0122057c0db015d033602b83cf00de08240e340af80de05dc05740c3829a099a05ac3cf03b102be1e7806f01b6050c08640a9840a084a052c25b07fd024e09281290715006600c837c80ef005c14d404381fe091201ac1b10399009e0a98154801b01dc0cb8043004e003405a81130472024a006c043004e00d400680cd00320aba021c04300a201da021c027014a029c15f804301960f8c0bc4043814a029c0138042814b02a406583a08127005c1b94077819607ec03b407981c6043a021c07d05590036013836d057e010c0d480c3001a090c06e402783f6009c065807784460e8a006c04103e2030c0064027828a009a02ec08101bd009e013805d00bf060c0f1820a80bb041c13e824704ee08f410280cb03de06d415c805704a202ec06f80790551014e1e98240809708c402e403f81d604da01bc18307a900d605180a7055d005e0258017004305ac0c580630339005e00b8021023e0e0c06683708043047c084804b002e0114010809f006a024c1c1839103020e4a01ac03700a5008600b8093023e01dc1b340178126012c02f81ef002e012c0498035065a02040b78251019a00841bb80a506e900d6107821500860daa00bc09f01460dac00b818d006a00fc1da40a5802e066202fc05f0095024e1c6809306de0f7413d83bb0149024e025809300bf00d402f40a581aa0d8a029c18f02ca03bc00480528127047c1c4405f808a005c05783b48097012c02f802d03de0afc128801f055901de065807d003e03840d9823e80bf024c016807700be078c065810704fa091c07b80de80bf01dc049802d00be045c05282ce80bf039403b8093030a00b402f82b9014b054c052407783ee01da02fc057017e0f54135806f00be050203bc093030a082a02fc10100ee017a072c093005a039407e811f058e02960f18185014a041c13b824d021604c2083c0cb074d03de03e82a881cb0614049802d023e032c1d38277078607a40f083d50565029606581be812700b4158802d041a0a92026c15f07b5001e0728006805b024c0538041019608540bd8229005a013204ac0a702ba07bc065814e812701040b1818d0701021e020801903de041c1b04077803a0eba025c1cf00ed00360538235045608ec05280f700960134049809503be00bc04381d1001900f601e81aa83d7078c10841cf839e029c1dc832c839f00641bd41ab83d6073a0d4c07d042d05ee03783cf03fd039e05383b8804706ac0d480e702f5003e0078022829f07f4130806f079e053c1fb420d83de08620dfc1bf04d6083210cc01f04a101de15d81ef04a2007c155401980820632008c077002200620dfc3cf074d05de0bb801f00bd04d60208134800701fc0f781d7019206fa000c0010006008a10bc01f018e0f9403040278082029c0658215074e)) (q (ReplayFast.packedGroup 5 0x3e0018401059200fc16580b1058e0a2406580350599001603280050013000c06b40058012049c002400980061004004800308020b72004c34901ce0c92002c00301ae001400b8008801b01dc1a44005800e000c1d6814b029203c402d80b1031210040088005001e0034014839a8023001c00180f100b602c40c484010002004c006c205002a01b40068010802b01d4074401380260e6a007c18901da07741fe4005800a01cc038800f013a033c1ce80250735004e01583a48003000c1d68147022a02c40c481a102061004000805b00f1004618182fb05fe0bf40ae81ef01b603bc057812b01e6011c08d400d840a04ac0c180a9010e0dfa004c38f00320c02001c0650042000c0048285001a031414f400d8012001c0018221050a032c0b4818b02020af406483f900b6016400d4003801208840b4818b033a000c0098009000e088409c800d002a062c02d80590021005606082050142010402b81350172033404680c500aa04f40f981f500d208a4135823d05020d440248037017600bc0f2808503820692008c0c10022006c173805d00620052008c04b05cd0036004822102d2062c0ce8009000e062c02d805905b2003400d832f0066072c00a400d80960cba004c21f00120a84004821f01aa014a004c00900c605ac02880f9033e0fe402780fd000d002600481b5000e003407b40098316064c02c802300b6066c0fd82210006065c0038205005a01dc0f4803d001201340f0808f03ce06bc1d3807f01c209dc03d803b078605cc0e4806f0116044408280c7002101de1028075006a03fa03ac0cb01ed01be03b828480db0bfc06983788007000c0324053866202fc174401785ce0d64073832e800703d4110818b000e03d4001801700a6016c02c804b0037064c08183fd0036070c06181c480a705a41fc404b8102081402580c100da025c0ea82e0809704741944033840a02040658041009601740ba8052802f000c00380f5002e018c14f80170272062c173832f06a204ac0c180a8802f062c04c4003800e03d4048800300c6005c040828500da0a5200bc123002b06f402e823f00de061a001c0750006069c0198017054d000e0018081002a020a048c0f5020e025404880de820f08fc17380cd065d032606482b480630fb401840c980ba072c12083c30191020e0418396817f010405f4101857a047415b40a980ae034c102805b07ee0334117826b0346095405440f580ca03d410f82e90662035403640ff81c20a7207ec00d006a0b8a07bc20501ee030401a80e1051503de143802705ed036e0a981e30306036a07ac007032e028c00e40af830607aa035c0af047e) (q (ReplayFast.packedGroup 4 0x304002813905c604ec16b4005801a02dc0bf80fb001207e400582e302a206ec002400d80ca05fc060800d01c6035400f400d80ca0304103817f001204e40338259003e027c0f0800d001e028404d81ed03720494190400f853a04ec149400d83c2027c0fc81b900fa04941864009800200240068385001a0004004838d01ba0e52006c009001a00041aa400d8012081403280d900390026003800102fe003409482250012003c009400980020894006812900120042009c09501d60e1c07d830680230044197817f01c60d62008c37d071e03ac0688364801302b400481f9040a0b140ac83b303c208040b68092801f02ac059808900890036032800d065e02d418e400d80ca05fc07d8129064608b413d825b001a04e40be8304801b0c8c103802d06b100260bf829f065e0c5c0ac80bd00c2010a002c171040607840bf80a507a9000e035801c80030024001803900ca00140008003001e0d3400380b1023e0032007c18b00060922002c005000e028c1484005800602c405383e9000e009c1954001800600e4007800500060004161840102320b02007c009001e020400280030802049c16682890596032c03f400f800a003c01f829e801f000400180b1000a004400782d105a6017c167400f800a0464007401180060a3414780b101ed) (ReplayFast.packedGroup 1 0x7000a0004032800305c90016032800501ca0c22002c17f00ca001407d80e305d100160bf806501f6))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok9585 : (runProg 5 (evenMask 217) (s9585,get4 s9585 0) p9585).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1_H4_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1551 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1562 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1564 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1587 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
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
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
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
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  intro h8 h16 h22 h40 h63 h64 h78 h79 h84 h87 h90 h94 h127
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u20 := (R u84 Z989 84)
  have u26 := (R u90 Z1307 90)
  have u30 := (R u94 Z1519 94)
  have u93 := (R u94 (R u90 (R u78 Z1551 78) 90) 94)
  have u96 := (R u94 (R u90 (R u78 Z1557 78) 90) 94)
  have u86 := (R u94 (R u90 (R u78 Z1562 78) 90) 94)
  have u126 := (R u94 (R u90 (R u78 Z1564 78) 90) 94)
  have u95 := (R (R (R (R (R Z1622 u79 79) u87 87) u93 93) u96 96) u127 127)
  have u104 := (R u40 Z2049 40)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u63 (R u45 (R u43 Z2394 43) 45) 63)
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s9585 := ⟨⟨⟨⟨⟨(R u65 Z19 65),Z3101,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u8 Z1221 8),(R (R Z4355 u22 22) u86 86),(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨Z1890,(R (R Z5273 u79 79) u96 96),Z1890,Z1890⟩,⟨(R u45 Z2334 45),(R (R (R Z5715 u93 93) u96 96) u126 126),(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨(R u8 Z309 8),(R (R (R Z3312 u96 96) u126 126) u127 127),(R u8 Z309 8),(R u8 Z309 8)⟩,⟨Z1419,(R (R Z4963 u22 22) u86 86),Z1419,Z1419⟩,⟨(R u40 (R u8 Z2064 8) 40),(R (R Z5445 u22 22) u86 86),(R u40 (R u8 Z2064 8) 40),(R u40 (R u8 Z2064 8) 40)⟩,⟨Z2484,(R (R Z7354 u16 16) u95 95),Z2484,Z2484⟩⟩,⟨⟨(R u43 Z519 43),Z3615,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u63 Z1576 63),(R Z5012 u96 96),(R u63 Z1576 63),(R u63 Z1576 63)⟩,⟨(R u43 Z2218 43),(R (R (R Z5470 u22 22) u86 86) u96 96),(R u43 Z2218 43),(R u43 Z2218 43)⟩,(R u49 Z2694 49)⟩,⟨⟨(R (R Z749 u16 16) u47 47),Z3858,(R (R Z749 u16 16) u47 47),(R (R Z749 u16 16) u47 47)⟩,⟨(R (R Z1650 u16 16) u64 64),(R (R (R Z5215 u22 22) u79 79) u86 86),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u107 Z2270 107),(R (R (R Z5532 u87 87) u93 93) u96 96),(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z2946⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u63 (R u45 Z3121 45) 63),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u94 (R u90 Z1340 90) 94),(R Z4928 u79 79),(R u94 (R u90 Z1340 90) 94),(R u94 (R u90 Z1340 90) 94)⟩,⟨Z1943,(R (R (R (R Z5420 u22 22) u86 86) u87 87) u93 93),Z1943,Z1943⟩,⟨(R u109 Z2357 109),(R Z5756 u96 96),(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨(R u40 (R u8 Z366 8) 40),Z3432,(R u40 (R u8 Z366 8) 40),(R u40 (R u8 Z366 8) 40)⟩,⟨(R u90 (R u84 Z1441 84) 90),(R Z4973 u87 87),(R u90 (R u84 Z1441 84) 90),(R u90 (R u84 Z1441 84) 90)⟩,⟨(R u40 (R u8 Z2069 8) 40),(R (R (R Z5457 u22 22) u86 86) u93 93),(R u40 (R u8 Z2069 8) 40),(R u40 (R u8 Z2069 8) 40)⟩,(R u113 Z2516 113)⟩,⟨⟨(R Z587 u16 16),Z3620,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u63 Z1581 63),Z5025,(R u63 Z1581 63),(R u63 Z1581 63)⟩,⟨(R u107 Z2229 107),(R (R Z5478 u22 22) u86 86),(R u107 Z2229 107),(R u107 Z2229 107)⟩,Z2734⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z3868,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1731,(R (R (R Z5219 u22 22) u79 79) u86 86),Z1731,Z1731⟩,⟨(R u107 Z2274 107),(R (R Z5579 u87 87) u126 126),(R u107 Z2274 107),(R u107 Z2274 107)⟩,(R u90 Z2988 90)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z3181 u30 30) u64 64),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u94 (R u90 Z1352 90) 94),(R (R (R Z4952 u22 22) u86 86) u87 87),(R u94 (R u90 Z1352 90) 94),(R u94 (R u90 Z1352 90) 94)⟩,⟨(R Z1993 u104 104),(R (R (R Z5424 u22 22) u86 86) u87 87),(R Z1993 u104 104),(R Z1993 u104 104)⟩,⟨(R u109 (R u78 Z2364 78) 109),Z5802,(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩⟩,⟨⟨Z459,Z3465,Z459,Z459⟩,⟨(R u84 Z1448 84),(R (R Z5002 u93 93) u96 96),(R u84 Z1448 84),(R u84 Z1448 84)⟩,⟨Z2176,(R (R (R Z5461 u22 22) u86 86) u93 93),Z2176,Z2176⟩,(R u113 Z2554 113)⟩,⟨⟨Z614,Z3718,Z614,Z614⟩,⟨(R u63 Z1587 63),Z5039,(R u63 Z1587 63),(R u63 Z1587 63)⟩,⟨(R u43 Z2243 43),(R (R Z5495 u22 22) u86 86),(R u43 Z2243 43),(R u43 Z2243 43)⟩,(R (R Z2786 u86 86) u126 126)⟩,⟨⟨(R u84 Z1021 84),Z3878,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1781,(R (R Z5231 u79 79) u87 87),Z1781,Z1781⟩,⟨(R u107 Z2278 107),Z5675,(R u107 Z2278 107),(R u107 Z2278 107)⟩,(R u43 Z3009 43)⟩⟩,⟨⟨⟨(R Z189 u72 72),(R (R u63 (R Z3234 u47 47) 63) u64 64),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R Z1408 u95 95),(R (R Z4957 u22 22) u86 86),(R Z1408 u95 95),(R Z1408 u95 95)⟩,⟨(R u40 (R u8 Z2056 8) 40),(R (R (R Z5428 u22 22) u86 86) u87 87),(R u40 (R u8 Z2056 8) 40),(R u40 (R u8 Z2056 8) 40)⟩,⟨(R (R (R Z2458 u16 16) u47 47) u64 64),(R (R Z6862 u64 64) u95 95),(R (R (R Z2458 u16 16) u47 47) u64 64),(R (R (R Z2458 u16 16) u47 47) u64 64)⟩⟩,⟨⟨(R u90 Z501 90),Z3559,(R u90 Z501 90),(R u90 Z501 90)⟩,⟨(R Z1489 u30 30),(R Z5006 u93 93),(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨Z2204,(R (R (R Z5466 u22 22) u86 86) u96 96),Z2204,Z2204⟩,Z2671⟩,⟨⟨(R u94 (R u78 Z700 78) 94),Z3759,(R u94 (R u78 Z700 78) 94),(R u94 (R u78 Z700 78) 94)⟩,⟨(R u63 Z1591 63),(R (R (R (R Z5211 u22 22) u79 79) u86 86) u93 93),(R u63 Z1591 63),(R u63 Z1591 63)⟩,⟨(R u43 Z2249 43),(R (R Z5503 u22 22) u86 86),(R u43 Z2249 43),(R u43 Z2249 43)⟩,(R u40 Z2856 40)⟩,⟨⟨Z1151,Z3883,Z1151,Z1151⟩,⟨Z1879,(R (R Z5265 u79 79) u93 93),Z1879,Z1879⟩,⟨(R (R u45 Z2312 45) u47 47),(R (R Z5711 u93 93) u96 96),(R (R u45 Z2312 45) u47 47),(R (R u45 Z2312 45) u47 47)⟩,(R u107 Z3035 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3102,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R (R (R Z1251 u72 72) u86 86) u87 87) u96 96),(R (R (R Z4362 u22 22) u86 86) u126 126),(R (R (R (R Z1251 u72 72) u86 86) u87 87) u96 96),(R (R (R (R Z1251 u72 72) u86 86) u87 87) u96 96)⟩,⟨(R u109 Z1918 109),(R (R Z5274 u79 79) u96 96),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u45 Z2335 45),(R Z5720 u93 93),(R u45 Z2335 45),(R u45 Z2335 45)⟩⟩,⟨⟨(R (R (R Z347 u72 72) u79 79) u87 87),(R (R (R Z3313 u96 96) u126 126) u127 127),(R (R (R Z347 u72 72) u79 79) u87 87),(R (R (R Z347 u72 72) u79 79) u87 87)⟩,⟨Z1420,(R (R (R Z4964 u22 22) u86 86) u126 126),Z1420,Z1420⟩,⟨(R u40 (R u8 Z2065 8) 40),(R (R Z5450 u22 22) u86 86),(R u40 (R u8 Z2065 8) 40),(R u40 (R u8 Z2065 8) 40)⟩,⟨(R Z2485 u104 104),(R (R (R Z7376 u16 16) u64 64) u95 95),(R Z2485 u104 104),(R Z2485 u104 104)⟩⟩,⟨⟨(R u43 Z531 43),Z3616,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1578,(R Z5014 u96 96),Z1578,Z1578⟩,⟨(R u43 Z2224 43),(R (R (R (R Z5471 u22 22) u86 86) u96 96) u126 126),(R u43 Z2224 43),(R u43 Z2224 43)⟩,(R u113 Z2708 113)⟩,⟨⟨(R u78 Z816 78),Z3859,(R u78 Z816 78),(R u78 Z816 78)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R (R Z5216 u22 22) u79 79) u86 86),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u107 Z2271 107),(R (R Z5546 u87 87) u96 96),(R u107 Z2271 107),(R u107 Z2271 107)⟩,Z2958⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R Z3153 u93 93) u126 126) u127 127),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u94 (R u90 Z1345 90) 94),(R Z4931 u79 79),(R u94 (R u90 Z1345 90) 94),(R u94 (R u90 Z1345 90) 94)⟩,⟨(R u40 Z1955 40),(R (R (R (R Z5421 u22 22) u86 86) u87 87) u96 96),(R u40 Z1955 40),(R u40 Z1955 40)⟩,⟨(R u109 (R u78 Z2359 78) 109),(R Z5757 u96 96),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩⟩,⟨⟨(R u40 (R u8 Z369 8) 40),Z3434,(R u40 (R u8 Z369 8) 40),(R u40 (R u8 Z369 8) 40)⟩,⟨(R u90 Z1442 90),(R Z4974 u87 87),(R u90 Z1442 90),(R u90 Z1442 90)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R (R Z5458 u22 22) u86 86) u93 93),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,(R u113 Z2518 113)⟩,⟨⟨(R Z588 u16 16),Z3707,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u63 Z1582 63),Z5026,(R u63 Z1582 63),(R u63 Z1582 63)⟩,⟨(R u107 Z2230 107),(R (R (R Z5479 u22 22) u86 86) u126 126),(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z2748⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z3873,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1768,(R (R (R (R Z5220 u22 22) u79 79) u86 86) u126 126),Z1768,Z1768⟩,⟨(R u107 Z2275 107),(R Z5658 u93 93),(R u107 Z2275 107),(R u107 Z2275 107)⟩,(R u90 Z2992 90)⟩⟩,⟨⟨⟨Z141,(R (R Z3182 u30 30) u64 64),Z141,Z141⟩,⟨Z1383,(R (R Z4954 u22 22) u86 86),Z1383,Z1383⟩,⟨(R Z2043 u104 104),(R (R (R Z5425 u22 22) u86 86) u87 87),(R Z2043 u104 104),(R Z2043 u104 104)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z5809 u126 126),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩⟩,⟨⟨(R u78 Z492 78),Z3467,(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1449,(R Z5003 u93 93),Z1449,Z1449⟩,⟨Z2178,(R (R (R (R Z5462 u22 22) u86 86) u93 93) u126 126),Z2178,Z2178⟩,(R u113 Z2556 113)⟩,⟨⟨Z615,Z3733,Z615,Z615⟩,⟨(R u63 Z1588 63),(R Z5040 u126 126),(R u63 Z1588 63),(R u63 Z1588 63)⟩,⟨(R u43 Z2245 43),(R (R (R Z5497 u22 22) u86 86) u126 126),(R u43 Z2245 43),(R u43 Z2245 43)⟩,Z2787⟩,⟨⟨(R u84 Z1032 84),Z3880,(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨(R u43 Z1789 43),(R (R Z5247 u79 79) u93 93),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u45 Z2300 45),(R Z5685 u126 126),(R u45 Z2300 45),(R u45 Z2300 45)⟩,(R u63 (R u43 Z3011 43) 63)⟩⟩,⟨⟨⟨(R u78 Z282 78),(R (R u63 (R Z3235 u47 47) 63) u64 64),(R u78 Z282 78),(R u78 Z282 78)⟩,⟨(R Z1409 u95 95),(R (R Z4958 u22 22) u86 86),(R Z1409 u95 95),(R Z1409 u95 95)⟩,⟨(R u40 (R u8 Z2058 8) 40),(R (R (R (R Z5429 u22 22) u86 86) u87 87) u126 126),(R u40 (R u8 Z2058 8) 40),(R u40 (R u8 Z2058 8) 40)⟩,⟨Z2480,(R (R Z7015 u64 64) u95 95),Z2480,Z2480⟩⟩,⟨⟨(R u78 Z503 78),Z3575,(R u78 Z503 78),(R u78 Z503 78)⟩,⟨(R Z1490 u30 30),(R Z5007 u93 93),(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨Z2205,(R (R (R Z5467 u22 22) u86 86) u96 96),Z2205,Z2205⟩,(R u84 Z2672 84)⟩,⟨⟨(R u94 (R u78 Z711 78) 94),Z3762,(R u94 (R u78 Z711 78) 94),(R u94 (R u78 Z711 78) 94)⟩,⟨(R u63 Z1592 63),(R (R (R (R Z5212 u22 22) u79 79) u86 86) u96 96),(R u63 Z1592 63),(R u63 Z1592 63)⟩,⟨(R u43 Z2250 43),(R (R (R Z5504 u22 22) u86 86) u126 126),(R u43 Z2250 43),(R u43 Z2250 43)⟩,Z2868⟩,⟨⟨Z1201,Z3885,Z1201,Z1201⟩,⟨(R Z1884 u104 104),(R (R Z5268 u79 79) u96 96),(R Z1884 u104 104),(R Z1884 u104 104)⟩,⟨(R u109 Z2328 109),(R (R Z5712 u93 93) u96 96),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3052⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u63 (R u45 Z3108 45) 63),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1278 u26 26),(R (R (R Z4922 u22 22) u79 79) u86 86),(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨(R u109 Z1924 109),(R Z5299 u79 79),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u45 Z2337 45),(R (R Z5745 u93 93) u126 126),(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨(R u40 (R u8 Z357 8) 40),(R (R (R Z3314 u96 96) u126 126) u127 127),(R u40 (R u8 Z357 8) 40),(R u40 (R u8 Z357 8) 40)⟩,⟨Z1423,(R (R Z4969 u87 87) u96 96),Z1423,Z1423⟩,⟨(R u40 (R u8 Z2067 8) 40),(R (R (R Z5455 u22 22) u86 86) u93 93),(R u40 (R u8 Z2067 8) 40),(R u40 (R u8 Z2067 8) 40)⟩,⟨(R u49 Z2505 49),(R (R Z7666 u64 64) u95 95),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u107 Z548 107),Z3618,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R u63 Z1579 63),(R Z5017 u96 96),(R u63 Z1579 63),(R u63 Z1579 63)⟩,⟨(R (R u43 Z2225 43) u47 47),(R (R Z5473 u22 22) u86 86),(R (R u43 Z2225 43) u47 47),(R (R u43 Z2225 43) u47 47)⟩,(R u113 Z2712 113)⟩,⟨⟨(R (R (R Z828 u72 72) u79 79) u96 96),Z3860,(R (R (R Z828 u72 72) u79 79) u96 96),(R (R (R Z828 u72 72) u79 79) u96 96)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R (R Z5217 u22 22) u79 79) u86 86),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u107 Z2272 107),(R (R Z5547 u87 87) u96 96),(R u107 Z2272 107),(R u107 Z2272 107)⟩,Z2963⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z3179 u64 64),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u94 (R u90 Z1346 90) 94),(R Z4934 u79 79),(R u94 (R u90 Z1346 90) 94),(R u94 (R u90 Z1346 90) 94)⟩,⟨(R Z1990 u104 104),(R (R (R Z5422 u22 22) u86 86) u87 87),(R Z1990 u104 104),(R Z1990 u104 104)⟩,⟨(R u109 Z2360 109),(R (R Z5781 u96 96) u126 126),(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨(R u40 (R u8 Z372 8) 40),Z3460,(R u40 (R u8 Z372 8) 40),(R u40 (R u8 Z372 8) 40)⟩,⟨(R u90 Z1443 90),(R (R Z4977 u87 87) u126 126),(R u90 Z1443 90),(R u90 Z1443 90)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R (R Z5459 u22 22) u86 86) u93 93),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,(R u113 Z2521 113)⟩,⟨⟨(R Z590 u16 16),Z3708,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1584,(R Z5027 u126 126),Z1584,Z1584⟩,⟨(R u107 Z2232 107),(R (R Z5485 u22 22) u86 86),(R u107 Z2232 107),(R u107 Z2232 107)⟩,(R (R Z2782 u86 86) u126 126)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z3874,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1772,(R (R Z5223 u79 79) u87 87),Z1772,Z1772⟩,⟨(R u107 Z2276 107),(R (R Z5661 u93 93) u126 126),(R u107 Z2276 107),(R u107 Z2276 107)⟩,Z2999⟩⟩,⟨⟨⟨(R u8 Z159 8),(R (R Z3184 u30 30) u64 64),(R u8 Z159 8),(R u8 Z159 8)⟩,⟨Z1385,(R (R (R Z4955 u22 22) u86 86) u93 93),Z1385,Z1385⟩,⟨(R Z2044 u104 104),(R (R (R Z5426 u22 22) u86 86) u87 87),(R Z2044 u104 104),(R Z2044 u104 104)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z5864 u126 126),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩⟩,⟨⟨(R u90 (R u78 Z497 78) 90),Z3500,(R u90 (R u78 Z497 78) 90),(R u90 (R u78 Z497 78) 90)⟩,⟨(R u90 (R u84 Z1453 84) 90),(R Z5004 u93 93),(R u90 (R u84 Z1453 84) 90),(R u90 (R u84 Z1453 84) 90)⟩,⟨Z2202,(R (R (R Z5464 u22 22) u86 86) u96 96),Z2202,Z2202⟩,(R u49 Z2579 49)⟩,⟨⟨Z617,Z3735,Z617,Z617⟩,⟨Z1589,(R (R (R (R Z5208 u22 22) u79 79) u86 86) u87 87),Z1589,Z1589⟩,⟨(R u43 Z2246 43),(R (R Z5499 u22 22) u86 86),(R u43 Z2246 43),(R u43 Z2246 43)⟩,(R u63 Z2795 63)⟩,⟨⟨(R u84 Z1037 84),Z3881,(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨(R u107 Z1815 107),(R (R Z5260 u79 79) u93 93),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u45 Z2301 45),Z5688,(R u45 Z2301 45),(R u45 Z2301 45)⟩,(R u63 (R u43 Z3016 43) 63)⟩⟩,⟨⟨⟨Z300,(R (R u63 (R Z3236 u47 47) 63) u64 64),Z300,Z300⟩,⟨(R Z1411 u95 95),(R (R Z4960 u22 22) u86 86),(R Z1411 u95 95),(R Z1411 u95 95)⟩,⟨(R u40 (R u8 Z2059 8) 40),(R (R (R Z5443 u22 22) u86 86) u93 93),(R u40 (R u8 Z2059 8) 40),(R u40 (R u8 Z2059 8) 40)⟩,⟨(R Z2482 u104 104),(R (R Z7151 u64 64) u95 95),(R Z2482 u104 104),(R Z2482 u104 104)⟩⟩,⟨⟨(R u90 (R u78 Z504 78) 90),Z3591,(R u90 (R u78 Z504 78) 90),(R u90 (R u78 Z504 78) 90)⟩,⟨Z1574,(R Z5008 u93 93),Z1574,Z1574⟩,⟨(R u43 Z2213 43),(R (R (R Z5468 u22 22) u86 86) u96 96),(R u43 Z2213 43),(R u43 Z2213 43)⟩,(R u84 Z2673 84)⟩,⟨⟨(R (R Z747 u16 16) u47 47),Z3763,(R (R Z747 u16 16) u47 47),(R (R Z747 u16 16) u47 47)⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z5213 u22 22) u79 79) u86 86),(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,⟨(R u43 Z2252 43),(R (R (R Z5506 u22 22) u86 86) u126 126),(R u43 Z2252 43),(R u43 Z2252 43)⟩,Z2870⟩,⟨⟨(R u8 Z1209 8),Z3886,(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨(R Z1885 u104 104),(R (R Z5270 u79 79) u96 96),(R Z1885 u104 104),(R Z1885 u104 104)⟩,⟨(R u45 Z2330 45),(R (R Z5713 u93 93) u96 96),(R u45 Z2330 45),(R u45 Z2330 45)⟩,(R Z3075 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R u45 Z3115 45),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1279 u26 26),(R (R Z4926 u79 79) u93 93),(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨(R u109 Z1925 109),(R Z5307 u79 79),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u109 Z2356 109),(R Z5747 u93 93),(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨(R u8 Z359 8),Z3324,(R u8 Z359 8),(R u8 Z359 8)⟩,⟨Z1432,(R Z4971 u87 87),Z1432,Z1432⟩,⟨(R u40 (R u8 Z2068 8) 40),(R (R (R Z5456 u22 22) u86 86) u93 93),(R u40 (R u8 Z2068 8) 40),(R u40 (R u8 Z2068 8) 40)⟩,(R u113 Z2507 113)⟩,⟨⟨Z568,Z3619,Z568,Z568⟩,⟨Z1580,Z5023,Z1580,Z1580⟩,⟨(R u107 Z2228 107),(R (R Z5477 u22 22) u86 86),(R u107 Z2228 107),(R u107 Z2228 107)⟩,(R u113 Z2713 113)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z3861,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R (R Z5218 u22 22) u79 79) u86 86),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u107 Z2273 107),(R Z5554 u87 87),(R u107 Z2273 107),(R u107 Z2273 107)⟩,(R u90 Z2982 90)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z3180 u30 30) u64 64),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u94 (R u90 Z1351 90) 94),(R (R Z4935 u79 79) u126 126),(R u94 (R u90 Z1351 90) 94),(R u94 (R u90 Z1351 90) 94)⟩,⟨(R Z1991 u104 104),(R (R (R Z5423 u22 22) u86 86) u87 87),(R Z1991 u104 104),(R Z1991 u104 104)⟩,⟨(R u109 (R u78 Z2362 78) 109),(R Z5783 u96 96),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩⟩,⟨⟨(R u1 Z414 1),Z3462,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u84 Z1447 84),(R Z5000 u126 126),(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R (R Z5460 u22 22) u86 86) u93 93),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,(R u113 Z2551 113)⟩,⟨⟨Z612,Z3713,Z612,Z612⟩,⟨(R u63 Z1585 63),Z5036,(R u63 Z1585 63),(R u63 Z1585 63)⟩,⟨(R u107 Z2240 107),(R (R (R Z5486 u22 22) u86 86) u126 126),(R u107 Z2240 107),(R u107 Z2240 107)⟩,(R (R Z2784 u86 86) u126 126)⟩,⟨⟨(R Z959 u20 20),Z3875,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1780,(R (R (R Z5224 u79 79) u87 87) u93 93),Z1780,Z1780⟩,⟨(R u107 Z2277 107),(R Z5667 u96 96),(R u107 Z2277 107),(R u107 Z2277 107)⟩,(R u63 (R u43 Z3005 43) 63)⟩⟩,⟨⟨⟨(R u84 Z187 84),(R (R u63 (R Z3232 u47 47) 63) u64 64),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R Z1407 u95 95),(R (R (R Z4956 u22 22) u86 86) u96 96),(R Z1407 u95 95),(R Z1407 u95 95)⟩,⟨(R u40 (R u8 Z2053 8) 40),(R (R (R Z5427 u22 22) u86 86) u87 87),(R u40 (R u8 Z2053 8) 40),(R u40 (R u8 Z2053 8) 40)⟩,⟨Z2435,(R Z6767 u16 16),Z2435,Z2435⟩⟩,⟨⟨(R u78 Z498 78),Z3555,(R u78 Z498 78),(R u78 Z498 78)⟩,⟨(R u90 Z1455 90),(R Z5005 u93 93),(R u90 Z1455 90),(R u90 Z1455 90)⟩,⟨Z2203,(R (R (R Z5465 u22 22) u86 86) u96 96),Z2203,Z2203⟩,(R u84 Z2661 84)⟩,⟨⟨(R u45 Z634 45),Z3758,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R u63 Z1590 63),(R (R (R Z5210 u22 22) u79 79) u86 86),(R u63 Z1590 63),(R u63 Z1590 63)⟩,⟨(R u43 Z2248 43),(R (R (R Z5501 u22 22) u86 86) u126 126),(R u43 Z2248 43),(R u43 Z2248 43)⟩,(R u63 Z2796 63)⟩,⟨⟨(R u84 Z1041 84),Z3882,(R u84 Z1041 84),(R u84 Z1041 84)⟩,⟨(R u107 Z1819 107),(R (R Z5262 u79 79) u93 93),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u45 Z2311 45),Z5698,(R u45 Z2311 45),(R u45 Z2311 45)⟩,(R u63 (R u43 Z3018 43) 63)⟩⟩,⟨⟨⟨(R u8 Z308 8),Z3307,(R u8 Z308 8),(R u8 Z308 8)⟩,⟨Z1413,(R (R Z4962 u22 22) u86 86),Z1413,Z1413⟩,⟨(R u40 (R u8 Z2062 8) 40),(R (R (R Z5444 u22 22) u86 86) u96 96),(R u40 (R u8 Z2062 8) 40),(R u40 (R u8 Z2062 8) 40)⟩,⟨(R Z2483 u104 104),(R Z7339 u16 16),(R Z2483 u104 104),(R Z2483 u104 104)⟩⟩,⟨⟨Z512,Z3614,Z512,Z512⟩,⟨Z1575,(R (R Z5010 u93 93) u126 126),Z1575,Z1575⟩,⟨(R u43 Z2214 43),(R (R (R Z5469 u22 22) u86 86) u96 96),(R u43 Z2214 43),(R u43 Z2214 43)⟩,(R u84 Z2674 84)⟩,⟨⟨(R (R Z748 u16 16) u47 47),Z3771,(R (R Z748 u16 16) u47 47),(R (R Z748 u16 16) u47 47)⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z5214 u22 22) u79 79) u86 86),(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨(R u107 Z2269 107),(R (R Z5521 u87 87) u93 93),(R u107 Z2269 107),(R u107 Z2269 107)⟩,(R u49 Z2902 49)⟩,⟨⟨Z1210,Z4074,Z1210,Z1210⟩,⟨(R Z1888 u104 104),(R (R Z5271 u79 79) u96 96),(R Z1888 u104 104),(R Z1888 u104 104)⟩,⟨(R u45 Z2332 45),(R (R Z5714 u93 93) u96 96),(R u45 Z2332 45),(R u45 Z2332 45)⟩,(R Z3077 u64 64)⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p9585 ok9585)
