import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1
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
private def s27896 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1116985077504344104) (lf 57349) (lf 57349)) (node (lf 1466419) (lf 136347495530526) (lf 1466419) (lf 1466419)) (node (lf 1728711) (lf 116556688949324) (lf 1728711) (lf 1728711)) (node (lf 16443547861) (lf 8781415881189735350308) (lf 16443547861) (lf 16443547861))) (node (node (lf 10134659219) (lf 113262784528460) (lf 10134659219) (lf 10134659219)) (node (lf 138001528610987) (lf 92367433072680) (lf 138001528610987) (lf 138001528610987)) (node (lf 1810645) (lf 116009483075620) (lf 1810645) (lf 1810645)) (node (lf 3350935) (lf 8707664936990316838954) (lf 3350935) (lf 3350935))) (node (node (lf 15369314469) (lf 783709906502271000) (lf 15369314469) (lf 15369314469)) (node (lf 116561655931074) (lf 9150485880549023481910) (lf 116561655931074) (lf 116561655931074)) (node (lf 16040911015) (lf 1062965523690389572) (lf 16040911015) (lf 16040911015)) (node (lf 3342661) (lf 936853181466918972) (lf 3342661) (lf 3342661))) (node (node (lf 7315365925) (lf 83571340443672) (lf 7315365925) (lf 7315365925)) (node (lf 61028197523471) (lf 900825487046672448) (lf 61028197523471) (lf 61028197523471)) (node (lf 132507192058031) (lf 8560226073697495678984) (lf 132507192058031) (lf 132507192058031)) (lf 3187075))) (node (node (node (lf 4765048839) (lf 954870335600754742) (lf 4765048839) (lf 4765048839)) (node (lf 1351829) (lf 1117024657037197342) (lf 1351829) (lf 1351829)) (node (lf 6510288921) (lf 1117005965742243918) (lf 6510288921) (lf 6510288921)) (node (lf 1693419988130267224) (lf 1071946878650122276) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 3691192343) (lf 1008922877850550356) (lf 3691192343) (lf 3691192343)) (node (lf 35738356244511) (lf 1080956277868068904) (lf 35738356244511) (lf 35738356244511)) (node (lf 1892581) (lf 1071979318001647654) (lf 1892581) (lf 1892581)) (node (lf 3408153) (lf 8560226092389193351210) (lf 3408153) (lf 3408153))) (node (node (lf 1384489) (lf 7822257240352062128152) (lf 1384489) (lf 1384489)) (node (lf 44535120453701) (lf 1008906380411404342) (lf 44535120453701) (lf 44535120453701)) (node (lf 132506789388489) (lf 7674485120582419595272) (lf 132506789388489) (lf 132506789388489)) (node (lf 3211601) (lf 1099008059235991612) (lf 3211601) (lf 3211601))) (node (node (lf 61027123585067) (lf 864786790262095902) (lf 61027123585067) (lf 61027123585067)) (node (lf 62127843434569) (lf 9150539929242110165056) (lf 62127843434569) (lf 62127843434569)) (node (lf 62129722499121) (lf 1153011674090078222) (lf 62129722499121) (lf 62129722499121)) (lf 878297595049787416))) (node (node (node (lf 9740205152083657170948) (lf 107214866972730) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 135801968418983) (lf 7822239234749645635624) (lf 135801968418983) (lf 135801968418983)) (node (lf 761931) (lf 123153759043680) (lf 761931) (lf 761931)) (node (lf 8523833451) (lf 8781713118765142343716) (lf 8523833451) (lf 8523833451))) (node (node (lf 14563877001) (lf 123158389571680) (lf 14563877001) (lf 14563877001)) (node (lf 69823216672799) (lf 8855301942174068244526) (lf 69823216672799) (lf 69823216672799)) (node (lf 1876069) (lf 116010288382000) (lf 1876069) (lf 1876069)) (node (lf 3211559) (lf 1071953475719888944) (lf 3211559) (lf 3211559))) (node (node (lf 128104984289447) (lf 7600959361861928157208) (lf 128104984289447) (lf 128104984289447)) (node (lf 128106595147973) (lf 864793391492759610) (lf 128106595147973) (lf 128106595147973)) (node (lf 16040960235) (lf 8560036922513145774088) (lf 16040960235) (lf 16040960235)) (node (lf 3490139) (lf 1153049061109858372) (lf 3490139) (lf 3490139))) (node (node (lf 105015105904783) (lf 100063880069150) (lf 105015105904783) (lf 105015105904783)) (node (lf 16174948553) (lf 1080973869248512072) (lf 16174948553) (lf 16174948553)) (node (lf 132507057856721) (lf 8781695092272004923406) (lf 132507057856721) (lf 132507057856721)) (lf 83571205496856))) (node (node (node (lf 9961593105863866925062) (lf 105564056027200) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 2039977) (lf 9150449844055423057960) (lf 2039977) (lf 2039977)) (node (lf 1728715) (lf 950352989393338382) (lf 1728715) (lf 1728715)) (node (lf 141303956250849) (lf 7231979452087373643814) (lf 141303956250849) (lf 141303956250849))) (node (node (lf 86441664369572064459407374) (lf 83571205455896) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 12953575601) (lf 7084387493895012302902) (lf 12953575601) (lf 12953575601)) (node (lf 16443547845) (lf 129749620514876) (lf 16443547845) (lf 16443547845)) (node (lf 3359031) (lf 8707908134668730171440) (lf 3359031) (lf 3359031))) (node (node (lf 90068884532267569981440010) (lf 927825094444171288) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 5167996939) (lf 8855446063959214129210) (lf 5167996939) (lf 5167996939)) (node (lf 131957302051044) (lf 8707655911099364409352) (lf 131957302051044) (lf 131957302051044)) (node (lf 3285391) (lf 9003083092232709718120) (lf 3285391) (lf 3285391))) (node (node (lf 62125695688745) (lf 1008911876090232862) (lf 62125695688745) (lf 62125695688745)) (node (lf 9003002018649834406084) (lf 1008916276150272072) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16443662515) (lf 9003074038853966594068) (lf 16443662515) (lf 16443662515)) (lf 113262784528414)))) (node (node (node (node (lf 1597575) (lf 900827139535339566) (lf 1597575) (lf 1597575)) (node (lf 12282388627) (lf 1080977167783411742) (lf 12282388627) (lf 12282388627)) (node (lf 1826967) (lf 123153758814284) (lf 1826967) (lf 1826967)) (node (lf 8121147447) (lf 7010555471708161441828) (lf 8121147447) (lf 8121147447))) (node (node (lf 46730922074131) (lf 131954482479180) (lf 46730922074131) (lf 46730922074131)) (node (lf 1126004372998078634) (lf 927833890537193512) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 778271) (lf 1044957720103157796) (lf 778271) (lf 778271)) (node (lf 3178761) (lf 936842186350624810) (lf 3178761) (lf 3178761))) (node (node (lf 88859811084653856798556166) (lf 819738700165857304) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1630279) (lf 1008906378532192310) (lf 1630279) (lf 1630279)) (node (lf 66528037642313) (lf 1062977070374420584) (lf 66528037642313) (lf 66528037642313)) (node (lf 3408201) (lf 936856480001851452) (lf 3408201) (lf 3408201))) (node (node (lf 26941189349415) (lf 864783491727163422) (lf 26941189349415) (lf 26941189349415)) (node (lf 100949364644900102929432590) (lf 1080969471202000960) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1080995317913600174) (lf 8707908112678497615880) (lf 1080995317913600174) (lf 1080995317913600174)) (lf 3416479))) (node (node (node (lf 13355786375) (lf 107214598537270) (lf 13355786375) (lf 13355786375)) (node (lf 1499191) (lf 136347898544158) (lf 1499191) (lf 1499191)) (node (lf 15101272277) (lf 1008922873220038740) (lf 15101272277) (lf 15101272277)) (node (lf 17249018101) (lf 1153025969217847332) (lf 17249018101) (lf 17249018101))) (node (node (lf 12282175639) (lf 116561319788628) (lf 12282175639) (lf 12282175639)) (node (lf 69823350956087) (lf 7084369475098456277038) (lf 69823350956087) (lf 69823350956087)) (node (lf 1876131) (lf 116009885728810) (lf 1876131) (lf 1876131)) (node (lf 3359007) (lf 8707908131370195288106) (lf 3359007) (lf 3359007))) (node (node (lf 26940786663433) (lf 837753101896597528) (lf 26940786663433) (lf 26940786663433)) (node (lf 44535120453641) (lf 1080963974583681078) (lf 44535120453641) (lf 44535120453641)) (node (lf 136905372803241) (lf 6125057697579801018376) (lf 136905372803241) (lf 136905372803241)) (node (lf 3391829) (lf 7674728344649111994430) (lf 3391829) (lf 3391829))) (node (node (lf 97318524510375) (lf 1116988373152940062) (lf 97318524510375) (lf 97318524510375)) (node (lf 62128917192781) (lf 9150593972437638709312) (lf 62128917192781) (lf 62128917192781)) (node (lf 13577312605488510795824) (lf 792711603769704462) (lf 13577312605488510795824) (lf 13577312605488510795824)) (lf 878304192119652376))) (node (node (node (lf 110511187370119) (lf 107215269232704) (lf 110511187370119) (lf 110511187370119)) (node (lf 1499289) (lf 7084387486198430908456) (lf 1499289) (lf 1499289)) (node (lf 1007699) (lf 136347898577016) (lf 1007699) (lf 1007699)) (node (lf 138004951548090) (lf 1153055656032239652) (lf 138004951548090) (lf 138004951548090))) (node (node (lf 2080595979) (lf 136352529088632) (lf 2080595979) (lf 2080595979)) (node (lf 106115691372719) (lf 7600959373956556062766) (lf 106115691372719) (lf 106115691372719)) (node (lf 7047258149) (lf 1044957720908464176) (lf 7047258149) (lf 7047258149)) (node (lf 3195179) (lf 7674701315354766327856) (lf 3195179) (lf 3195179))) (node (node (lf 11879653541) (lf 900803496679899160) (lf 11879653541) (lf 11879653541)) (node (lf 119310502109321) (lf 900822188377571386) (lf 119310502109321) (lf 119310502109321)) (node (lf 16040943819) (lf 765686707470549000) (lf 16040943819) (lf 16040943819)) (node (lf 3440993) (lf 1153055658179723332) (lf 3440993) (lf 3440993))) (node (node (lf 131403384938639) (lf 102259682131998) (lf 131403384938639) (lf 131403384938639)) (node (lf 1745107) (lf 8265069196502723313736) (lf 1745107) (lf 1745107)) (node (lf 132507057660081) (lf 6494019607249497178132) (lf 132507057660081) (lf 132507057660081)) (lf 89620399243288))) (node (node (node (lf 13892706439) (lf 107215269642304) (lf 13892706439) (lf 13892706439)) (node (lf 16711491737) (lf 7600959370658021179432) (lf 16711491737) (lf 16711491737)) (node (lf 1663131) (lf 122605076447246) (lf 1663131) (lf 1663131)) (node (lf 141303889133792) (lf 1153035864956862502) (lf 141303889133792) (lf 141303889133792))) (node (node (lf 6510092313) (lf 6862945483724127797272) (lf 6510092313) (lf 6510092313)) (node (lf 140750441922736) (lf 9150422830154240180278) (lf 140750441922736) (lf 140750441922736)) (node (lf 7449944167) (lf 130856044576828) (lf 7449944167) (lf 7449944167)) (node (lf 3522871) (lf 8781713125362212110384) (lf 3522871) (lf 3522871))) (node (node (lf 128654538793122) (lf 9150539907251877609496) (lf 128654538793122) (lf 128654538793122)) (node (lf 59928551710789) (lf 9150666026733141884986) (lf 59928551710789) (lf 59928551710789)) (node (lf 15906717924) (lf 936823494652952584) (lf 15906717924) (lf 15906717924)) (node (lf 3457393) (lf 1153052362329145452) (lf 3457393) (lf 3457393))) (node (node (lf 7583834161) (lf 105561572507678) (lf 7583834161) (lf 7583834161)) (node (lf 729171) (lf 1117002667207360584) (lf 729171) (lf 729171)) (node (lf 2007157) (lf 747687702123823140) (lf 2007157) (lf 2007157)) (lf 131952334995486)))) (node (node (node (node (lf 2483101701) (lf 1080971124630487086) (lf 2483101701) (lf 2483101701)) (node (lf 133603213631667) (lf 1008922871206674462) (lf 133603213631667) (lf 133603213631667)) (node (lf 9076798002143725928598) (lf 136347764326476) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 1117028513516142774) (lf 8707655926492527198244) (lf 1117028513516142774) (lf 1117028513516142774))) (node (node (lf 10268876947) (lf 13087244364) (lf 10268876947) (lf 10268876947)) (node (lf 9224227823600260169882) (lf 9150539916047970631720) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 12986944728738600517712) (lf 140751649669156) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3326217) (lf 1098971775351881770) (lf 3326217) (lf 3326217))) (node (node (lf 100617059360903) (lf 8855256894083166552088) (lf 100617059360903) (lf 100617059360903)) (node (lf 98531217785703672605851654) (lf 100064014467126) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 108807751488355205487820840) (lf 140753326932051) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3391821) (lf 1044949469739221052) (lf 3391821) (lf 3391821))) (node (node (lf 26941189316623) (lf 954855485616750622) (lf 26941189316623) (lf 26941189316623)) (node (lf 8781650092566125297806) (lf 7822347334334842257472) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 62129856946281) (lf 1153051256106614792) (lf 62129856946281) (lf 62129856946281)) (lf 3359103))) (node (node (node (lf 11208417415) (lf 900827140340645946) (lf 11208417415) (lf 11208417415)) (node (lf 11437512784544503480342) (lf 7379481348182792060968) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 15101272265) (lf 1117009264142909524) (lf 15101272265) (lf 15101272265)) (node (lf 16712016089) (lf 1153029267752779812) (lf 16712016089) (lf 16712016089))) (node (node (lf 1253401) (lf 1117015863829921888) (lf 1253401) (lf 1253401)) (node (lf 34638576148527) (lf 7822257252446690033710) (lf 34638576148527) (lf 34638576148527)) (node (lf 1892515) (lf 1004417077522071594) (lf 1892515) (lf 1892515)) (node (lf 3522847) (lf 1153051258388316202) (lf 3522847) (lf 3522847))) (node (node (lf 57727649128485) (lf 7600923333064909127704) (lf 57727649128485) (lf 57727649128485)) (node (lf 57729259970569) (lf 7379562422871689527354) (lf 57729259970569) (lf 57729259970569)) (node (lf 9150666052579048063144) (lf 7231862342004387381256) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3539285) (lf 8560226103384309628990) (lf 3539285) (lf 3539285))) (node (node (lf 105015240155303) (lf 864791188308672542) (lf 105015240155303) (lf 105015240155303)) (node (lf 123709085573321) (lf 1080969472007602240) (lf 123709085573321) (lf 123709085573321)) (node (lf 141303419363565) (lf 1071934784022216718) (lf 141303419363565) (lf 141303419363565)) (lf 107212584878104))) (node (node (node (lf 13490266249) (lf 1008911876090232867) (lf 13490266249) (lf 13490266249)) (node (lf 16711688375) (lf 9150422822457658785832) (lf 16711688375) (lf 16711688375)) (node (lf 104576584825608356753915930) (lf 1004399483054063624) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 14020088513050675216444) (lf 7010555472807673069606) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 12550627475) (lf 837753097467183128) (lf 12550627475) (lf 12550627475)) (node (lf 105565935550638) (lf 8265069182209072152622) (lf 105565935550638) (lf 105565935550638)) (node (lf 6778560549) (lf 1099000916437008432) (lf 6778560549) (lf 6778560549)) (node (lf 3506477) (lf 7674728336952530599984) (lf 3506477) (lf 3506477))) (node (node (lf 128104447385737) (lf 1008889885857775640) (lf 128104447385737) (lf 128104447385737)) (node (lf 7969930299079227113608) (lf 1116994970222952506) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1941613) (lf 8560054936911655288840) (lf 1941613) (lf 1941613)) (node (lf 3195235) (lf 8781713142954398154832) (lf 3195235) (lf 3195235))) (node (node (lf 8781505959783715651726) (lf 1080966172666970142) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1744981) (lf 8265096218100487585864) (lf 1744981) (lf 1744981)) (node (lf 141303419117745) (lf 8560081965106489327636) (lf 141303419117745) (lf 141303419117745)) (lf 100066497314846))) (node (node (node (lf 1450127) (lf 1008916280780783688) (lf 1450127) (lf 1450127)) (node (lf 34638710399019) (lf 9150485872852442087464) (lf 34638710399019) (lf 34638710399019)) (node (lf 6510321749) (lf 1062972117136277518) (lf 6510321749) (lf 6510321749)) (node (lf 1157561459784024256) (lf 792726996932493354) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 352291) (lf 7822176175558769311768) (lf 352291) (lf 352291)) (node (lf 1630403) (lf 7600923349557583544374) (lf 1630403) (lf 1630403)) (node (lf 7449927719) (lf 17180647484) (lf 7449927719) (lf 7449927719)) (node (lf 3350935) (lf 1153055656837546032) (lf 3350935) (lf 3350935))) (node (node (lf 4094042155) (lf 9150593950447406153752) (lf 4094042155) (lf 4094042155)) (node (lf 12249124497688531386436) (lf 102263038115898) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 69826572574799) (lf 7231979435594699227144) (lf 69826572574799) (lf 69826572574799)) (lf 3252619)) (node (node (lf 11879702697) (lf 1008916274136809502) (lf 11879702697) (lf 11879702697)) (node (lf 974919) (lf 1080977167783411788) (lf 974919) (lf 974919)) (node (lf 68727597867109) (lf 8707610890496253411364) (lf 68727597867109) (lf 68727597867109)) (lf 10939760670)))) (node (node (node (node (lf 1105927) (lf 864791194952532022) (lf 1105927) (lf 1105927)) (node (lf 1466517) (lf 116556688949278) (lf 1466517) (lf 1466517)) (node (lf 8120901717) (lf 8855446074954330406990) (lf 8120901717) (lf 8120901717)) (node (lf 1693419988264583272) (lf 882795691481989156) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 14295441557) (lf 1080977173353726030) (lf 14295441557) (lf 14295441557)) (node (lf 8389140541) (lf 9150593959243499175976) (lf 8389140541) (lf 8389140541)) (node (lf 1153045214564942032) (lf 122606687060006) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3293455) (lf 7674728333653995716650) (lf 3293455) (lf 3293455))) (node (node (lf 8486322024707362447522) (lf 7084387477402337886232) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 15503843527) (lf 9150539923744552026166) (lf 15503843527) (lf 15503843527)) (node (lf 132506789404841) (lf 140753864745076) (lf 132506789404841) (lf 132506789404841)) (node (lf 3359055) (lf 1062977062656868412) (lf 3359055) (lf 3359055))) (node (node (lf 34637770743847) (lf 92367298560030) (lf 34637770743847) (lf 34637770743847)) (node (lf 44535523156041) (lf 927847084676726848) (lf 44535523156041) (lf 44535523156041)) (node (lf 62129856913457) (lf 738668408241160206) (lf 62129856913457) (lf 62129856913457)) (lf 3473791))) (node (node (node (lf 40134926082057) (lf 1008913531397734458) (lf 40134926082057) (lf 40134926082057)) (node (lf 12819292327) (lf 783718702595293224) (lf 12819292327) (lf 12819292327)) (node (lf 14564270233) (lf 1080987064193646688) (lf 14564270233) (lf 14564270233)) (node (lf 8389615731) (lf 1153035864822644772) (lf 8389615731) (lf 8389615731))) (node (node (lf 1677893641) (lf 123153624596547) (lf 1677893641) (lf 1677893641)) (node (lf 69823216705583) (lf 864786791067549742) (lf 69823216705583) (lf 69823216705583)) (node (lf 1990851) (lf 1071979318270083114) (lf 1990851) (lf 1990851)) (node (lf 3227941) (lf 882802288551755824) (lf 3227941) (lf 3227941))) (node (node (lf 11342766245) (lf 9150449835259330035736) (lf 11342766245) (lf 11342766245)) (node (lf 99135164195684672269221896) (lf 8265006138411358617658) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 9150666052578913616040) (lf 1153011673687425032) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3490135) (lf 8560226106682844512324) (lf 3490135) (lf 3490135))) (node (node (lf 131404458762415) (lf 954863182198259742) (lf 131404458762415) (lf 131404458762415)) (node (lf 15101206735) (lf 105561572999232) (lf 15101206735) (lf 15101206735)) (node (lf 132507192074417) (lf 8781532962685419290638) (lf 132507192074417) (lf 132507192074417)) (lf 1008913529116033048))) (node (node (node (lf 1171471) (lf 1080969474624847936) (lf 1171471) (lf 1171471)) (node (lf 1581225) (lf 7600923341861002149928) (lf 1581225) (lf 1581225)) (node (lf 2056413) (lf 1062972116733624328) (lf 2056413) (lf 2056413)) (node (lf 14093884496544902398014) (lf 1153018272770555942) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 4228112411) (lf 954846689523646488) (lf 4228112411) (lf 4228112411)) (node (lf 4362592317) (lf 9150593962542034059310) (lf 4362592317) (lf 4362592317)) (node (lf 15638241445) (lf 116011630624828) (lf 15638241445) (lf 15638241445)) (node (lf 3326257) (lf 8560226095687728234544) (lf 3326257) (lf 3326257))) (node (node (lf 8560081976655523119240) (lf 83571340050456) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 8560262142083443753096) (lf 8855392020763685584954) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 8389533805) (lf 792708305234821128) (lf 8389533805) (lf 8389533805)) (node (lf 3309929) (lf 1153055658985029712) (lf 3309929) (lf 3309929))) (node (node (lf 3288719401) (lf 900825483422728222) (lf 3288719401) (lf 3288719401)) (node (lf 102762974726248130400632852) (lf 954873080621727816) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 9445818464107209818288) (lf 140747420958740) (lf 9445818464107209818288) (lf 9445818464107209818288)) (lf 107215269134366))) (node (node (node (lf 1712305) (lf 1117002666804314179) (lf 1712305) (lf 1712305)) (node (lf 94905178124558541550665754) (lf 1008898681950797864) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 8389369941) (lf 950352990869733412) (lf 8389369941) (lf 8389369941)) (node (lf 3260675) (lf 8560081977201117233194) (lf 3260675) (lf 3260675))) (node (node (lf 1400995) (lf 756688308603781144) (lf 1400995) (lf 1400995)) (node (lf 55531042086981) (lf 9150449851752004452406) (lf 55531042086981) (lf 55531042086981)) (node (lf 15638257863) (lf 1062972120357503038) (lf 15638257863) (lf 15638257863)) (node (lf 3522881) (lf 1153025970157371442) (lf 3522881) (lf 3522881))) (node (node (lf 7315365931) (lf 1080947481775046680) (lf 7315365931) (lf 7315365931)) (node (lf 1695823) (lf 8265042170506912530496) (lf 1695823) (lf 1695823)) (node (lf 69826438094895) (lf 1153025967338799112) (lf 69826438094895) (lf 69826438094895)) (lf 3449251)) (node (node (lf 12953460905) (lf 109959619084318) (lf 12953460905) (lf 12953460905)) (node (lf 1827033) (lf 1008922871206674508) (lf 1827033) (lf 1827033)) (node (lf 16712114419) (lf 7010528450110397169700) (lf 16712114419) (lf 16712114419)) (lf 13087260702))))) (node (node (node (node (node (lf 90119) (lf 1116999921246863400) (lf 90119) (lf 90119)) (node (lf 11289920813158002606098) (lf 8322121758) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 1728663) (lf 1080987063388209228) (lf 1728663) (lf 1728663)) (node (lf 1117027414004498644) (lf 1153014974101405732) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 12013723795) (lf 116561319460940) (lf 12013723795) (lf 12013723795)) (node (lf 102816351084699) (lf 8265069178910537269288) (lf 102816351084699) (lf 102816351084699)) (node (lf 794719) (lf 122606552842276) (lf 794719) (lf 794719)) (node (lf 3482023) (lf 1153019372550635562) (lf 3482023) (lf 3482023))) (node (node (lf 125355601207458) (lf 6863008534118911098904) (lf 125355601207458) (lf 125355601207458)) (node (lf 125357748953282) (lf 900819989354315830) (lf 125357748953282) (lf 125357748953282)) (node (lf 16577781927) (lf 1062972121565462608) (lf 16577781927) (lf 16577781927)) (node (lf 3211591) (lf 1062953972912341052) (lf 3211591) (lf 3211591))) (node (node (lf 1351139265060618276) (lf 783718697226534942) (lf 1351139265060618276) (lf 1351139265060618276)) (node (lf 100949364644900102929465414) (lf 927847081589702720) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 132507191861423) (lf 8707800026287440527368) (lf 132507191861423) (lf 132507191861423)) (lf 3219847))) (node (node (node (lf 9597689991) (lf 1008913531129298998) (lf 9597689991) (lf 9597689991)) (node (lf 2007205) (lf 131949717749790) (lf 2007205) (lf 2007205)) (node (lf 8120901705) (lf 8855446078252865290324) (lf 8120901705) (lf 8120901705)) (node (lf 17249018103) (lf 140748494700580) (lf 17249018103) (lf 17249018103))) (node (node (lf 3691241495) (lf 1080980471888609364) (lf 3691241495) (lf 3691241495)) (node (lf 69823350956091) (lf 1116985074887098408) (lf 69823350956091) (lf 69823350956091)) (node (lf 1925349) (lf 140752454991910) (lf 1925349) (lf 1925349)) (node (lf 3424537) (lf 8707800044979138199594) (lf 3424537) (lf 3424537))) (node (node (lf 26940786663461) (lf 8264979098121896673304) (lf 26940786663461) (lf 26940786663461)) (node (lf 57729259987013) (lf 1008906380545622070) (lf 57729259987013) (lf 57729259987013)) (node (lf 132506789388457) (lf 8559928836122088685576) (lf 132506789388457) (lf 132506789388457)) (node (lf 3244369) (lf 140753326932028) (lf 3244369) (lf 3244369))) (node (node (lf 61026049810447) (lf 927837185984806942) (lf 61026049810447) (lf 61026049810447)) (node (lf 62128917192783) (lf 954868682440998976) (lf 62128917192783) (lf 62128917192783)) (node (lf 62129454063665) (lf 747675607495917582) (lf 62129454063665) (lf 62129454063665)) (lf 819744752580083736))) (node (node (node (lf 10268778631) (lf 107214866989114) (lf 10268778631) (lf 10268778631)) (node (lf 9076653868811560468630) (lf 8264961092519480180776) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1007709) (lf 1117024657305698416) (lf 1007709) (lf 1007709)) (node (lf 8523833403) (lf 9003074047650059616292) (lf 8523833403) (lf 8523833403))) (node (node (lf 972861642219094152) (lf 1117024662070427760) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 69823216607263) (lf 9150449847353957941294) (lf 69823216607263) (lf 69823216607263)) (node (lf 7315726437) (lf 122607358148656) (lf 7315726437) (lf 7315726437)) (node (lf 3260711) (lf 1098975073886765104) (lf 3260711) (lf 3260711))) (node (node (lf 11342766217) (lf 7822320290746845429784) (lf 11342766217) (lf 11342766217)) (node (lf 110514274869385) (lf 7822320309438543102010) (lf 110514274869385) (lf 110514274869385)) (node (lf 16846266603) (lf 8707610875103090622472) (lf 16846266603) (lf 16846266603)) (node (lf 3318163) (lf 8781713136357328388164) (lf 3318163) (lf 3318163))) (node (node (lf 131404458746027) (lf 100064014286878) (lf 131404458746027) (lf 131404458746027)) (node (lf 16175079633) (lf 1117002666804346952) (lf 16175079633) (lf 16175079633)) (node (lf 132507057856689) (lf 9003074035555431710734) (lf 132507057856689) (lf 132507057856689)) (lf 89620399226904))) (node (node (node (lf 9961593105864873598986) (lf 105561438314560) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 2039961) (lf 864783495753891880) (lf 2039961) (lf 2039961)) (node (lf 2056403) (lf 1004396184921784334) (lf 2056403) (lf 2056403)) (node (lf 141303956250817) (lf 1153025969352065062) (lf 141303956250817) (lf 141303956250817))) (node (node (lf 4362330137) (lf 83571339673624) (lf 4362330137) (lf 4362330137)) (node (lf 17248559295) (lf 837769591349788726) (lf 17248559295) (lf 17248559295)) (node (lf 16443547813) (lf 129756532932668) (lf 16443547813) (lf 16443547813)) (node (lf 3408183) (lf 8781695110963702595632) (lf 3408183) (lf 3408183))) (node (node (lf 129205167055019) (lf 927825094578389016) (lf 129205167055019) (lf 129205167055019)) (node (lf 128656686538946) (lf 9150593969139103825978) (lf 128656686538946) (lf 128656686538946)) (node (lf 131957302051044) (lf 1153018270757289992) (lf 131957302051044) (lf 131957302051044)) (node (lf 3309935) (lf 1153052362060709992) (lf 3309935) (lf 3309935))) (node (node (lf 62126769446959) (lf 1080969471201902622) (lf 62126769446959) (lf 62126769446959)) (node (lf 8117540287063797563540) (lf 9150666034429723279432) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 16577880243) (lf 1153051256911921172) (lf 16577880243) (lf 16577880243)) (lf 116559171977246)))) (node (node (node (node (lf 1597587) (lf 107214061273134) (lf 1597587) (lf 1597587)) (node (lf 12550824083) (lf 1117005965339246622) (lf 12550824083) (lf 12550824083)) (node (lf 2023623) (lf 1117024657037197388) (lf 2023623) (lf 2023623)) (node (lf 8523800631) (lf 7231916400593078714404) (lf 8523800631) (lf 8523800631))) (node (node (lf 46730922074117) (lf 136350381572172) (lf 46730922074117) (lf 46730922074117)) (node (lf 1126004372998078618) (lf 927833890671411240) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1843423) (lf 1062965521542905892) (lf 1843423) (lf 1843423)) (node (lf 3211529) (lf 1044928579018129450) (lf 3211529) (lf 3211529))) (node (node (lf 88859811120685952352403462) (lf 7600878297068635340824) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 5302198343) (lf 1080963973643862070) (lf 5302198343) (lf 5302198343)) (node (lf 66528037642281) (lf 1071984269629177960) (lf 66528037642281) (lf 66528037642281)) (node (lf 3424585) (lf 1044942872669356092) (lf 3424585) (lf 3424585))) (node (node (lf 26941189349391) (lf 900812289282998302) (lf 26941189349391) (lf 26941189349391)) (node (lf 100949364644899552838074382) (lf 1116998268757835840) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1080995317645164718) (lf 8781695088973470040072) (lf 1080995317645164718) (lf 1080995317645164718)) (lf 3441021))) (node (node (node (lf 10134610055) (lf 107214598553654) (lf 10134610055) (lf 10134610055)) (node (lf 34638307680295) (lf 8456732702) (lf 34638307680295) (lf 34638307680295)) (node (lf 14564368585) (lf 9150666041026793046100) (lf 14564368585) (lf 14564368585)) (node (lf 16712114409) (lf 7674728330355460833316) (lf 16712114409) (lf 16712114409))) (node (node (lf 12282159251) (lf 116559172321364) (lf 12282159251) (lf 12282159251)) (node (lf 35738356146207) (lf 9150404811357684154414) (lf 35738356146207) (lf 35738356146207)) (node (lf 1925351) (lf 122606955495466) (lf 1925351) (lf 1925351)) (node (lf 3408159) (lf 1153049059365027882) (lf 3408159) (lf 3408159))) (node (node (lf 57727649128487) (lf 837753102030815256) (lf 57727649128487) (lf 57727649128487)) (node (lf 57729259986953) (lf 1116992771468492854) (lf 57729259986953) (lf 57729259986953)) (node (lf 132506789159081) (lf 6272631650169745866760) (lf 132506789159081) (lf 132506789159081)) (node (lf 3424597) (lf 8560172060188781084734) (lf 3424597) (lf 3424597))) (node (node (lf 105015240155307) (lf 95665833492510) (lf 105015240155307) (lf 105015240155307)) (node (lf 62128917192777) (lf 1008911877969543232) (lf 62128917192777) (lf 62128917192777)) (node (lf 13577312605488242360368) (lf 8707655914397899292686) (lf 13577312605488242360368) (lf 13577312605488242360368)) (lf 878307490654584856))) (node (node (node (lf 110512261111943) (lf 927848738507571264) (lf 110512261111943) (lf 110512261111943)) (node (lf 2039991) (lf 7379535391378320605224) (lf 2039991) (lf 2039991)) (node (lf 1007691) (lf 1004392885984198664) (lf 1007691) (lf 1007691)) (node (lf 68727329366077) (lf 6494019617145101828134) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 3959676955) (lf 136352529105016) (lf 3959676955) (lf 3959676955)) (node (lf 105015911309487) (lf 9150485876150976970798) (lf 105015911309487) (lf 105015911309487)) (node (lf 7315693637) (lf 1062965522348212272) (lf 7315693637) (lf 7315693637)) (node (lf 3309867) (lf 8560145030894435418160) (lf 3309867) (lf 3309867))) (node (node (lf 128104984289445) (lf 900803496814116888) (lf 128104984289445) (lf 128104984289445)) (node (lf 128106595131529) (lf 900822188511789114) (lf 128106595131529) (lf 128106595131529)) (node (lf 16040943787) (lf 7010528434717234380808) (lf 16040943787) (lf 16040943787)) (node (lf 3473761) (lf 8707908152260916215888) (lf 3473761) (lf 3473761))) (node (node (lf 7010555477762724118670) (lf 927843783054671902) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1728707) (lf 8855365006862502707272) (lf 1728707) (lf 1728707)) (node (lf 141303419314385) (lf 765693304540315668) (lf 141303419314385) (lf 141303419314385)) (lf 107212585287704))) (node (node (node (lf 13892968591) (lf 109964249628744) (lf 13892968591) (lf 13892968591)) (node (lf 1116998272919339160) (lf 7822320299542938452008) (lf 1116998272919339160) (lf 1116998272919339160)) (node (lf 2056347) (lf 1004407180038225934) (lf 2056347) (lf 2056347)) (node (lf 141303889133760) (lf 8707908129171172032550) (lf 141303889133760) (lf 141303889133760))) (node (node (lf 158336117375006) (lf 7084306412609045069848) (lf 158336117375006) (lf 158336117375006)) (node (lf 565315) (lf 837769594571014198) (lf 565315) (lf 565315)) (node (lf 7047274567) (lf 130856849883196) (lf 7047274567) (lf 7047274567)) (node (lf 3359035) (lf 9003074054247129382960) (lf 3359035) (lf 3359035))) (node (node (lf 128655344099490) (lf 954846692208443416) (lf 128655344099490) (lf 128655344099490)) (node (lf 59928820162629) (lf 1080966173472718906) (lf 59928820162629) (lf 59928820162629)) (node (lf 16108069092) (lf 1044909887320457224) (lf 16108069092) (lf 16108069092)) (node (lf 3482023) (lf 1153055660864077932) (lf 3482023) (lf 3482023))) (node (node (lf 62126769446953) (lf 109956263641118) (lf 62126769446953) (lf 62126769446953)) (node (lf 778329) (lf 109959619510344) (lf 778329) (lf 778329)) (node (lf 68727597867123) (lf 7010510435711887654948) (lf 68727597867123) (lf 68727597867123)) (lf 131954482479134)))) (node (node (node (node (lf 4630585349) (lf 1116999921649516590) (lf 4630585349) (lf 4630585349)) (node (lf 133603213598867) (lf 1080980466318344222) (lf 133603213598867) (lf 133603213598867)) (node (lf 1777753) (lf 136347898544204) (lf 1777753) (lf 1777753)) (node (lf 2039929) (lf 8781442902787499622436) (lf 2039929) (lf 2039929))) (node (node (lf 1220755) (lf 13087260748) (lf 1220755) (lf 1220755)) (node (lf 4362575931) (lf 954855488301465640) (lf 4362575931) (lf 4362575931)) (node (lf 9445746397716005191888) (lf 140752454975524) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3457291) (lf 140748897353770) (lf 3457291) (lf 3457291))) (node (node (lf 127005875364007) (lf 9150404799263056248856) (lf 127005875364007) (lf 127005875364007)) (node (lf 13893181639) (lf 9150512902146787754038) (lf 13893181639) (lf 13893181639)) (node (lf 108807456308923179341512744) (lf 140753327775852) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3440973) (lf 1062963868517138492) (lf 3440973) (lf 3440973))) (node (node (lf 61026184060967) (lf 1008898681950502942) (lf 61026184060967) (lf 61026184060967)) (node (lf 8781650092566125265038) (lf 8265069192104676802624) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 62129856946257) (lf 1153055654153191432) (lf 62129856946257) (lf 62129856946257)) (lf 3383707))) (node (node (node (lf 13356032135) (lf 107214866579514) (lf 13356032135) (lf 13356032135)) (node (lf 93696104730988573316399126) (lf 8264925063722461151272) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 16711950553) (lf 1117009264277127252) (lf 16711950553) (lf 16711950553)) (node (lf 9445854497302812360920) (lf 8560226089090658467876) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 1677910037) (lf 1117015865977405536) (lf 1677910037) (lf 1677910037)) (node (lf 34638576148511) (lf 8264979110216524578862) (lf 34638576148511) (lf 34638576148511)) (node (lf 1990891) (lf 1044951123436044330) (lf 1990891) (lf 1990891)) (node (lf 3277089) (lf 1153055656434892842) (lf 3277089) (lf 3277089))) (node (node (lf 57727112224777) (lf 7822284261949826400280) (lf 57727112224777) (lf 57727112224777)) (node (lf 57729796874249) (lf 864793388137316410) (lf 57729796874249) (lf 57729796874249)) (node (lf 8855486620552901755048) (lf 7674584199774221926408) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3359063) (lf 1153035866567475262) (lf 3359063) (lf 3359063))) (node (node (lf 97318524477583) (lf 900819985864507422) (lf 97318524477583) (lf 97318524477583)) (node (lf 132505178595529) (lf 1080969472141819968) (lf 132505178595529) (lf 132505178595529)) (node (lf 132507192107217) (lf 140747018305550) (lf 132507192107217) (lf 132507192107217)) (lf 927848735823216664))) (node (node (node (lf 900812294652502150) (lf 1008911880586788928) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 12282306713) (lf 837761898123837480) (lf 12282306713) (lf 12282306713)) (node (lf 1827037) (lf 122604673794056) (lf 1827037) (lf 1827037)) (node (lf 14020088513050138345532) (lf 7674638259462424887334) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 1269909) (lf 864774695634059288) (lf 1269909) (lf 1269909)) (node (lf 105015844192430) (lf 927837189206294574) (lf 105015844192430) (lf 105015844192430)) (node (lf 15906709733) (lf 140752455073840) (lf 15906709733) (lf 15906709733)) (node (lf 3178801) (lf 8560172052492199690288) (lf 3178801) (lf 3178801))) (node (node (lf 11879653513) (lf 1080947480969445400) (lf 11879653513) (lf 11879653513)) (node (lf 8560226109437932765320) (lf 102262903504954) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 62129722712141) (lf 8707628889501600137224) (lf 62129722712141) (lf 62129722712141)) (node (lf 3260771) (lf 9003074071839315427408) (lf 3260771) (lf 3260771))) (node (node (lf 8781505959783715618958) (lf 1116994970222805022) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 64327135043605) (lf 8855392028460266979400) (lf 64327135043605) (lf 64327135043605)) (node (lf 9445818464107210014928) (lf 8707655917696434176020) (lf 9445818464107210014928) (lf 9445818464107210014928)) (lf 107214597963806))) (node (node (node (lf 1712271) (lf 1080973874818842696) (lf 1712271) (lf 1712271)) (node (lf 33539064487979) (lf 900812292772921384) (lf 33539064487979) (lf 33539064487979)) (node (lf 6510321741) (lf 140752454795278) (lf 6510321741) (lf 6510321741)) (node (lf 1157561459784024256) (lf 7010555475006696325162) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 417827) (lf 8264898033328603856920) (lf 417827) (lf 417827)) (node (lf 1663171) (lf 7822284278442500816950) (lf 1663171) (lf 1663171)) (node (lf 6912794663) (lf 17181696060) (lf 6912794663) (lf 6912794663)) (node (lf 3375425) (lf 1062947375842558002) (lf 3375425) (lf 3375425))) (node (node (lf 7315267627) (lf 1008889887736987672) (lf 7315267627) (lf 7315267627)) (node (lf 12249124504285802504266) (lf 900825483691229248) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 69826572574767) (lf 7674701293364533772296) (lf 69826572574767) (lf 69826572574767)) (lf 3375481)) (node (node (lf 12953460911) (lf 1080973869248479262) (lf 12953460911) (lf 12953460911)) (node (lf 581655) (lf 1117005965339246668) (lf 581655) (lf 581655)) (node (lf 68727597867093) (lf 1153012775078117412) (lf 68727597867093) (lf 68727597867093)) (lf 8322048030)))) (node (node (node (node (lf 1006706695) (lf 878307492667850806) (lf 1006706695) (lf 1006706695)) (node (lf 2007219) (lf 1117015860944044062) (lf 2007219) (lf 2007219)) (node (lf 5973385241) (lf 9150593980134220103758) (lf 5973385241) (lf 5973385241)) (node (lf 1693419988264583256) (lf 936838887815741476) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 14295441557) (lf 1117005970372755534) (lf 14295441557) (lf 14295441557)) (node (lf 1564735) (lf 1008898683830009896) (lf 1564735) (lf 1564735)) (node (lf 1153045214564909264) (lf 1004407181648838694) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3178773) (lf 8560172049193664806954) (lf 3178773) (lf 3178773))) (node (node (lf 8486285992611741450374) (lf 7379535382582227583000) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 13893165191) (lf 954863185017077814) (lf 13893165191) (lf 13893165191)) (node (lf 136904835915977) (lf 6272532570977943535624) (lf 136904835915977) (lf 136904835915977)) (node (lf 3408207) (lf 1071984262045827132) (lf 3408207) (lf 3408207))) (node (node (lf 25841409253391) (lf 92367432777758) (lf 25841409253391) (lf 25841409253391)) (node (lf 53331750412365) (lf 927847084810944576) (lf 53331750412365) (lf 53331750412365)) (node (lf 62129856716849) (lf 7010501416418004992014) (lf 62129856716849) (lf 62129856716849)) (lf 3506559))) (node (node (node (lf 9740061028098481635332) (lf 1080971125435793466) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 16577454263) (lf 6863008542915004121128) (lf 16577454263) (lf 16577454263)) (node (lf 16711884953) (lf 1080987064327864416) (lf 16711884953) (lf 16711884953)) (node (lf 8389615723) (lf 8707908128071660404772) (lf 8389615723) (lf 8389615723))) (node (node (lf 10330573011789929414664) (lf 123158389555296) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 69823216705567) (lf 7600923345159537033262) (lf 69823216705567) (lf 69823216705567)) (node (lf 1990819) (lf 1098994318964588586) (lf 1990819) (lf 1990819)) (node (lf 3309861) (lf 936845484885508144) (lf 3309861) (lf 3309861))) (node (node (lf 92919941079177) (lf 864774699660869656) (lf 92919941079177) (lf 92919941079177)) (node (lf 99135754527527676485877768) (lf 8855301948771138011194) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1925227) (lf 6272640657369000624136) (lf 1925227) (lf 1925227)) (node (lf 3359067) (lf 8707800059272789360708) (lf 3359067) (lf 3359067))) (node (node (lf 105015105904807) (lf 1008906378532012062) (lf 105015105904807) (lf 105015105904807)) (node (lf 16174948559) (lf 927851479636213832) (lf 16174948559) (lf 16174948559)) (node (lf 141303419363537) (lf 8560226076996030562318) (lf 141303419363537) (lf 141303419363537)) (lf 1080971123154092056))) (node (node (node (lf 25840603750407) (lf 1080971125838446656) (lf 25840603750407) (lf 25840603750407)) (node (lf 1581209) (lf 7822284270745919422504) (lf 1581209) (lf 1581209)) (node (lf 1810587) (lf 140752454746120) (lf 1810587) (lf 1810587)) (node (lf 14093884496544365527102) (lf 1044926379994873894) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 2080563215) (lf 1008889885857398808) (lf 2080563215) (lf 2080563215)) (node (lf 4362592305) (lf 1008901982364893230) (lf 4362592305) (lf 4362592305)) (node (lf 16443613413) (lf 122609505796156) (lf 16443613413) (lf 16443613413)) (node (lf 3162419) (lf 8707800048277673082928) (lf 3162419) (lf 3162419))) (node (node (lf 1400875) (lf 7822347312344609701912) (lf 1400875) (lf 1400875)) (node (lf 1663051) (lf 9150539925943575281722) (lf 1663051) (lf 1663051)) (node (lf 7584194637) (lf 7231916385199915925512) (lf 7584194637) (lf 7584194637)) (node (lf 3342697) (lf 8781713156148537688168) (lf 3342697) (lf 3342697))) (node (node (lf 4362477615) (lf 105558217064478) (lf 4362477615) (lf 4362477615)) (node (lf 102762974708232082422267924) (lf 8855446071655795523656) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 9445818464106941382832) (lf 8560172037099036901396) (lf 9445818464106941382832) (lf 9445818464106941382832)) (lf 109962102112286))) (node (node (node (lf 14027202697) (lf 1117002671837872200) (lf 14027202697) (lf 14027202697)) (node (lf 94905178124558541550600218) (lf 1080956277062467624) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 8389369933) (lf 1004396186398179364) (lf 8389369933) (lf 8389369933)) (node (lf 3285391) (lf 8707655929791062081578) (lf 3285391) (lf 3285391))) (node (node (lf 1466531) (lf 7084333434206809341976) (lf 1466531) (lf 1466531)) (node (lf 46734412128261) (lf 864791192335286326) (lf 46734412128261) (lf 46734412128261)) (node (lf 15638257831) (lf 1071979319612260414) (lf 15638257831) (lf 15638257831)) (node (lf 3547567) (lf 8707746006181656166450) (lf 3547567) (lf 3547567))) (node (node (lf 4094042149) (lf 1080947481909264408) (lf 4094042149) (lf 4094042149)) (node (lf 61028331806791) (lf 8855337980866691924032) (lf 61028331806791) (lf 61028331806791)) (node (lf 110620845065368920025317422) (lf 7674728314962298044424) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 3473785)) (node (node (lf 16174686377) (lf 116553870311454) (lf 16174686377) (lf 16174686377)) (node (lf 1777863) (lf 1080980466318344268) (lf 1777863) (lf 1777863)) (node (lf 136905641205973) (lf 7674611236765148987428) (lf 136905641205973) (lf 136905641205973)) (lf 927833893154439208))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 878301994572759086) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11289920815357025861650) (lf 8456339486) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 1827015) (lf 1117015860944044108) (lf 1827015) (lf 1827015)) (node (lf 2023543) (lf 6567833613938326896676) (lf 2023543) (lf 2023543))) (node (node (lf 7748434236364146507923) (lf 123156241842252) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 138001260109995) (lf 8855364989270316662824) (lf 138001260109995) (lf 138001260109995)) (node (lf 778319) (lf 1004407181514620964) (lf 778319) (lf 778319)) (node (lf 3514795) (lf 855777391849996330) (lf 3514795) (lf 3514795))) (node (node (lf 1368103) (lf 7084369463003828371480) (lf 1368103) (lf 1368103)) (node (lf 1026937276696404162) (lf 900819989488533558) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 15503777959) (lf 140751650029648) (lf 15503777959) (lf 15503777959)) (node (lf 3293511) (lf 1071961172301299772) (lf 3293511) (lf 3293511))) (node (node (lf 1351139265865973796) (lf 819747494782369822) (lf 1351139265865973796) (lf 1351139265865973796)) (node (lf 100948774286038799349235726) (lf 954868679756578880) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1080995317913796814) (lf 9002947931467330224136) (lf 1080995317913796814) (lf 1080995317913796814)) (lf 3375485))) (node (node (node (lf 10134560903) (lf 1080963977066709046) (lf 10134560903) (lf 10134560903)) (node (lf 2007189) (lf 131949851967518) (lf 2007189) (lf 2007189)) (node (lf 5973286937) (lf 9150593983432754987092) (lf 5973286937) (lf 5973286937)) (node (lf 16712130793) (lf 8707718976887310499876) (lf 16712130793) (lf 16712130793))) (node (node (lf 10268893331) (lf 1117009266760155220) (lf 10268893331) (lf 10268893331)) (node (lf 35738356211759) (lf 1116985075021316136) (lf 35738356211759) (lf 35738356211759)) (node (lf 1990885) (lf 950356289807319082) (lf 1990885) (lf 1990885)) (node (lf 3490073) (lf 8781587021274110623786) (lf 3490073) (lf 3490073))) (node (node (lf 22542605918217) (lf 8855274908481676066840) (lf 22542605918217) (lf 22542605918217)) (node (lf 40136939708425) (lf 9150666024534118629430) (lf 40136939708425) (lf 40136939708425)) (node (lf 128108474212521) (lf 8781289765007005958152) (lf 128108474212521) (lf 128108474212521)) (node (lf 3342673) (lf 140753461166140) (lf 3342673) (lf 3342673))) (node (node (lf 61026049777679) (lf 954858784151683102) (lf 61026049777679) (lf 61026049777679)) (node (lf 53331750395977) (lf 954868682575216704) (lf 53331750395977) (lf 53331750395977)) (node (lf 13577312605488510992464) (lf 765690006005432334) (lf 13577312605488510992464) (lf 13577312605488510992464)) (lf 878301993096364056))) (node (node (node (lf 11342520455) (lf 900827140743299136) (lf 11342520455) (lf 11342520455)) (node (lf 1581239) (lf 9150404808059149271080) (lf 1581239) (lf 1581239)) (node (lf 761883) (lf 1117024657439916144) (lf 761883) (lf 761883)) (node (lf 16846315707) (lf 1153051257985663012) (lf 16846315707) (lf 16846315707))) (node (node (lf 1269787) (lf 131954482577520) (lf 1269787) (lf 1269787)) (node (lf 106115691405495) (lf 864786794288775214) (lf 106115691405495) (lf 106115691405495)) (node (lf 7852597349) (lf 1004407182319927344) (lf 7852597349) (lf 7852597349)) (node (lf 3309863) (lf 140749300006960) (lf 3309863) (lf 3309863))) (node (node (lf 15637749927) (lf 8265042148516679974936) (lf 15637749927) (lf 15637749927)) (node (lf 128107132035269) (lf 8265042167208377647162) (lf 128107132035269) (lf 128107132035269)) (node (lf 15906726091) (lf 1153012773199069192) (lf 15906726091) (lf 15906726091)) (node (lf 3375457) (lf 9003074065242245660740) (lf 3375457) (lf 3375457))) (node (node (lf 131403384971407) (lf 864793387331960862) (lf 131403384971407) (lf 131403384971407)) (node (lf 1080987069898670280) (lf 109959484899400) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 141303419347153) (lf 1153051256509267982) (lf 141303419347153) (lf 141303419347153)) (lf 83571205759000))) (node (node (node (lf 9961593105864873598982) (lf 107215269625920) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 16711688361) (lf 864783495888109608) (lf 16711688361) (lf 16711688361)) (node (lf 1728667) (lf 1004399483456716814) (lf 1728667) (lf 1728667)) (node (lf 141303956119745) (lf 8560226090190170095654) (lf 141303956119745) (lf 141303956119745))) (node (node (lf 6509813785) (lf 6420223625954293252120) (lf 6509813785) (lf 6509813785)) (node (lf 141300197744817) (lf 7822257256844736544822) (lf 141300197744817) (lf 141300197744817)) (node (lf 15369543845) (lf 129749620613180) (lf 15369543845) (lf 15369543845)) (node (lf 3424567) (lf 9003056039848619868208) (lf 3424567) (lf 3424567))) (node (node (lf 102266259726498) (lf 8265096191712208519192) (lf 102266259726498) (lf 102266259726498)) (node (lf 44535388921925) (lf 1008908579434659898) (lf 44535388921925) (lf 44535388921925)) (node (lf 131957302051044) (lf 7674647250169005228040) (lf 131957302051044) (lf 131957302051044)) (node (lf 3342703) (lf 1153055660595642472) (lf 3342703) (lf 3342703))) (node (node (lf 4362477609) (lf 1116998268757737502) (lf 4362477609) (lf 4362477609)) (node (lf 9003002018649834406036) (lf 1080973870054113352) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16846315699) (lf 6272640672762163413028) (lf 16846315699) (lf 16846315699)) (lf 116561319460894)))) (node (node (node (node (lf 106663500726406) (lf 954870335063883822) (lf 106663500726406) (lf 106663500726406)) (node (lf 16308986035) (lf 113258019799070) (lf 16308986035) (lf 16308986035)) (node (lf 1630359) (lf 131949717749836) (lf 1630359) (lf 1630359)) (node (lf 16712130791) (lf 7674638258362913259556) (lf 16712130791) (lf 16712130791))) (node (node (lf 1243006692703223812) (lf 136352529055820) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 1126004372998013082) (lf 8265096200508301541416) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1827023) (lf 1062972118612672548) (lf 1827023) (lf 1827023)) (node (lf 3227913) (lf 1062942977796046890) (lf 3227913) (lf 3227913))) (node (node (lf 96218610196615) (lf 7822239225953552613400) (lf 96218610196615) (lf 96218610196615)) (node (lf 6912811079) (lf 1116992771199696950) (lf 6912811079) (lf 6912811079)) (node (lf 62129453998121) (lf 140753059438696) (lf 62129453998121) (lf 62129453998121)) (node (lf 3457353) (lf 1062957271447273532) (lf 3457353) (lf 3457353))) (node (node (lf 61026184060971) (lf 92364077334558) (lf 61026184060971) (lf 61026184060971)) (node (lf 8781650092566125297862) (lf 105561438388288) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1076488969238724782) (lf 1153049057083326472) (lf 1076488969238724782) (lf 1076488969238724782)) (lf 3506557))) (node (node (node (lf 11208351879) (lf 864793393975787578) (lf 11208351879) (lf 11208351879)) (node (lf 11437512784544503578646) (lf 6715398561528040243240) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 16711885013) (lf 1080980467123880020) (lf 16711885013) (lf 16711885013)) (node (lf 17249018089) (lf 8560172045895129923620) (lf 17249018089) (lf 17249018089))) (node (node (lf 12282159239) (lf 116561319805012) (lf 12282159239) (lf 12282159239)) (node (lf 69823350956079) (lf 819750798149206062) (lf 69823350956079) (lf 69823350956079)) (node (lf 1990887) (lf 1004407181917274154) (lf 1990887) (lf 1990887)) (node (lf 3440927) (lf 8781713122063677227050) (lf 3440927) (lf 3440927))) (node (node (lf 57727112241161) (lf 7379562404179991855128) (lf 57727112241161) (lf 57727112241161)) (node (lf 57729796874309) (lf 1116992771602710582) (lf 57729796874309) (lf 57729796874309)) (node (lf 136904835670185) (lf 6493992579054663139336) (lf 136904835670185) (lf 136904835670185)) (node (lf 3473749) (lf 9002893917958615629886) (lf 3473749) (lf 3473749))) (node (node (lf 97318524510351) (lf 95665967710238) (lf 97318524510351) (lf 97318524510351)) (node (lf 12396716465226540220488) (lf 1008911878103760960) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 13577312604388730732592) (lf 1153018271159943182) (lf 13577312604388730732592) (lf 13577312604388730732592)) (lf 900827138058944536))) (node (node (node (lf 11342651529) (lf 954868685058244672) (lf 11342651529) (lf 11342651529)) (node (lf 12953510057) (lf 7822257249148155150376) (lf 12953510057) (lf 12953510057)) (node (lf 614427) (lf 1004393985495842824) (lf 614427) (lf 614427)) (node (lf 14020088513050675347548) (lf 765703200144965670) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 1269907) (lf 13087260796) (lf 1269907) (lf 1269907)) (node (lf 105565935583414) (lf 900815591307804718) (lf 105565935583414) (lf 105565935583414)) (node (lf 7315693605) (lf 1062972119417978928) (lf 7315693605) (lf 7315693605)) (node (lf 3391789) (lf 8707718983484380266544) (lf 3391789) (lf 3391789))) (node (node (lf 11342749833) (lf 927825091357147160) (lf 11342749833) (lf 11342749833)) (node (lf 128107668971721) (lf 1008908577555447866) (lf 128107668971721) (lf 128107668971721)) (node (lf 16846250155) (lf 7231889363602151653384) (lf 16846250155) (lf 16846250155)) (node (lf 3490145) (lf 8781695128555888640080) (lf 3490145) (lf 3490145))) (node (node (lf 8781505959783715651750) (lf 954865381221548062) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1990867) (lf 9150512912042392404040) (lf 1990867) (lf 1990867)) (node (lf 141303419314353) (lf 8707628896098669903892) (lf 141303419314353) (lf 141303419314353)) (lf 92369915805726))) (node (node (node (lf 113261375774854) (lf 927851487487967304) (lf 113261375774854) (lf 113261375774854)) (node (lf 1531963) (lf 8265042157312772997160) (lf 1531963) (lf 1531963)) (node (lf 9224371956932425629850) (lf 1004417075643023374) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 141303889002688) (lf 9003074048749571244070) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 303139) (lf 7379454317788934766616) (lf 303139) (lf 303139)) (node (lf 581699) (lf 837769594705231926) (lf 581699) (lf 581699)) (node (lf 7047274535) (lf 17180549180) (lf 7047274535) (lf 7047274535)) (node (lf 3391803) (lf 1153051258790969392) (lf 3391803) (lf 3391803))) (node (node (lf 1053944579064422562) (lf 954846692342661144) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 100344827939109294114947140) (lf 1080966173606936634) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1957999) (lf 1062924286098374664) (lf 1957999) (lf 1957999)) (node (lf 3506545) (lf 1153055660998295662) (lf 3506545) (lf 3506545))) (node (node (lf 11216124835161333678120) (lf 927851479636181022) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 729159) (lf 954876376337989708) (lf 729159) (lf 729159)) (node (lf 66528306159701) (lf 7674593222366639472676) (lf 66528306159701) (lf 66528306159701)) (lf 136350381572126)))) (node (node (node (node (lf 4630683653) (lf 107214061666350) (lf 4630683653) (lf 4630683653)) (node (lf 8929061901273685835922) (lf 1117009263874179102) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 6510288981) (lf 8456732748) (lf 6510288981) (lf 6510288981)) (node (lf 66528440393833) (lf 1153018272636338212) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 14295408787) (lf 954876383787122766) (lf 14295408787) (lf 14295408787)) (node (lf 68723839311931) (lf 954855488435683368) (lf 68723839311931) (lf 68723839311931)) (node (lf 1013431976714764496) (lf 1004399485067329574) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3162383) (lf 8707718980185845383210) (lf 3162383) (lf 3162383))) (node (node (lf 127005338427527) (lf 819738703387082776) (lf 127005338427527) (lf 127005338427527)) (node (lf 15503794375) (lf 8265096208204882935862) (lf 15503794375) (lf 15503794375)) (node (lf 136905372803303) (lf 140753327874156) (lf 136905372803303) (lf 136905372803303)) (node (lf 3457357) (lf 1071971067906097212) (lf 3457357) (lf 3457357))) (node (node (lf 34637904994319) (lf 1080956277062172702) (lf 34637904994319) (lf 34637904994319)) (node (lf 8781650092016033906830) (lf 8855365002464456196160) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 62129856946225) (lf 6272631653468280750094) (lf 62129856946225) (lf 62129856946225)) (lf 3408255))) (node (node (node (lf 7305658333200028598407) (lf 954870335869190202) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 12819292339) (lf 8855220874082240544808) (lf 12819292339) (lf 12819292339)) (node (lf 15101272217) (lf 116556689277012) (lf 15101272217) (lf 15101272217)) (node (lf 2056315) (lf 8707800041680603316260) (lf 2056315) (lf 2056315))) (node (node (lf 13745439023113) (lf 123153624596515) (lf 13745439023113) (lf 13745439023113)) (node (lf 69823216705591) (lf 9150422825756193669166) (lf 69823216705591) (lf 69823216705591)) (node (lf 1925315) (lf 1062965521945559082) (lf 1925315) (lf 1925315)) (node (lf 3178789) (lf 8707664940288851722288) (lf 3178789) (lf 3178789))) (node (node (lf 57727649128457) (lf 8265006119719660945432) (lf 57727649128457) (lf 57727649128457)) (node (lf 57730333745161) (lf 7600923351756606799930) (lf 57730333745161) (lf 57730333745161)) (node (lf 9150634525732254580904) (lf 8560027915313891016712) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3408215) (lf 9003074061943710777406) (lf 3408215) (lf 3408215))) (node (node (lf 131403519221927) (lf 100060658843678) (lf 131403519221927) (lf 131403519221927)) (node (lf 14027448521) (lf 1116998269026631744) (lf 14027448521) (lf 14027448521)) (node (lf 132507192107185) (lf 7674728318260832927758) (lf 132507192107185) (lf 132507192107185)) (lf 954852741401444376))) (node (node (node (lf 2885804043) (lf 1008911876090257472) (lf 2885804043) (lf 2885804043)) (node (lf 16711606441) (lf 7379562412976084877352) (lf 16711606441) (lf 16711606441)) (node (lf 1810643) (lf 1004407179635572744) (lf 1810643) (lf 1810643)) (node (lf 14020088509751603462204) (lf 8560081975002093977638) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 1810581) (lf 900803493189894168) (lf 1810581) (lf 1810581)) (node (lf 1581121) (lf 8265096203806836424750) (lf 1581121) (lf 1581121)) (node (lf 16443580645) (lf 140752455090226) (lf 16443580645) (lf 16443580645)) (node (lf 3244337) (lf 8707746005082144538672) (lf 3244337) (lf 3244337))) (node (node (lf 15637815465) (lf 1116976278525280280) (lf 15637815465) (lf 15637815465)) (node (lf 8560262138234951729288) (lf 8265069188806141919290) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 7315742797) (lf 8781415865796572561416) (lf 7315742797) (lf 7315742797)) (node (lf 3309923) (lf 1153051260938453072) (lf 3309923) (lf 3309923))) (node (node (lf 8781505959233624260750) (lf 102262903357470) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 102762974726248130400632900) (lf 9150539933640156676168) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 9445818464107210014896) (lf 1153018271562596372) (lf 9445818464107210014896) (lf 9445818464107210014896)) (lf 102265520603166))) (node (node (node (lf 1450121) (lf 1117002666804314147) (lf 1450121) (lf 1450121)) (node (lf 34638576115755) (lf 900812292907139112) (lf 34638576115755) (lf 34638576115755)) (node (lf 8389402717) (lf 140752454844436) (lf 8389402717) (lf 8389402717)) (node (lf 3187075) (lf 7231916403891613597738) (lf 3187075) (lf 3187075))) (node (node (lf 1351843) (lf 8855193843688383250456) (lf 1351843) (lf 1351843)) (node (lf 1613893) (lf 8265006136212335362102) (lf 1613893) (lf 1613893)) (node (lf 16040927463) (lf 1004417078864248894) (lf 16040927463) (lf 16040927463)) (node (lf 3440961) (lf 140749434224690) (lf 3440961) (lf 3440961))) (node (node (lf 4093992997) (lf 1008889887871205400) (lf 4093992997) (lf 4093992997)) (node (lf 12249124504285601153092) (lf 7600959383852160712768) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 62129856700463) (lf 8560145008904202862600) (lf 62129856700463) (lf 62129856700463)) (lf 3408249)) (node (node (lf 132504104607919) (lf 1117002666804314142) (lf 132504104607919) (lf 132504104607919)) (node (lf 103367511432038938879508502) (lf 113258019799116) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 66528306045013) (lf 6494019616045590200356) (lf 66528306045013) (lf 66528306045013)) (lf 13087244318)))) (node (node (node (node (lf 2617319431) (lf 107214598144054) (lf 2617319431) (lf 2617319431)) (node (lf 12013838485) (lf 123153624596510) (lf 12013838485) (lf 12013838485)) (node (lf 6510288969) (lf 1008919574550937678) (lf 6510288969) (lf 6510288969)) (node (lf 13872496543863466164312) (lf 1044925280483246116) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 1745045) (lf 113262784905294) (lf 1745045) (lf 1745045)) (node (lf 35738356244535) (lf 1008898683964227624) (lf 35738356244535) (lf 35738356244535)) (node (lf 843877) (lf 1044957720237375526) (lf 843877) (lf 843877)) (node (lf 3195157) (lf 8707746001783609655338) (lf 3195157) (lf 3195157))) (node (node (lf 8486322021408760414342) (lf 837753098675372056) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 8486430125394151096454) (lf 8855446061760190873654) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 128108608430249) (lf 7010402333927667777544) (lf 128108608430249) (lf 128108608430249)) (node (lf 3440975) (lf 140753058463804) (lf 3440975) (lf 3440975))) (node (node (lf 61026049810471) (lf 819750793317302302) (lf 61026049810471) (lf 61026049810471)) (node (lf 62127843434573) (lf 8265096213702441074752) (lf 62127843434573) (lf 62127843434573)) (node (lf 62129722695761) (lf 8560027918612425900046) (lf 62129722695761) (lf 62129722695761)) (lf 3539327))) (node (node (node (lf 9740205152082650513412) (lf 1116994973108994106) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 12282290327) (lf 7084369471799921393704) (lf 12282290327) (lf 12282290327)) (node (lf 9150593986187708924056) (lf 1117015861212676192) (lf 9150593986187708924056) (lf 9150593986187708924056)) (node (lf 8389615675) (lf 8781695104366632828964) (lf 8389615675) (lf 8389615675))) (node (node (lf 84122774184073) (lf 123153758814243) (lf 84122774184073) (lf 84122774184073)) (node (lf 34638307647519) (lf 7822284274044454305838) (lf 34638307647519) (lf 34638307647519)) (node (lf 1597603) (lf 140751649718314) (lf 1597603) (lf 1597603)) (node (lf 3326245) (lf 1044931877553012784) (lf 3326245) (lf 3326245))) (node (node (lf 128104447402149) (lf 864774699795087384) (lf 128104447402149) (lf 128104447402149)) (node (lf 99135754527527676485861384) (lf 9150449853951027707962) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 7449960491) (lf 6494001586253917896712) (lf 7449960491) (lf 7449960491)) (node (lf 3391835) (lf 8707908145663846449220) (lf 3391835) (lf 3391835))) (node (node (lf 96218744414351) (lf 1080963973643681822) (lf 96218744414351) (lf 96218744414351)) (node (lf 132506252353737) (lf 954873077803089992) (lf 132506252353737) (lf 132506252353737)) (node (lf 141303419363505) (lf 8707800029585975410702) (lf 141303419363505) (lf 141303419363505)) (lf 1116982327987077144))) (node (node (node (lf 43433863667727) (lf 1116999922857476160) (lf 43433863667727) (lf 43433863667727)) (node (lf 2040001) (lf 8265006128515753967656) (lf 2040001) (lf 2040001)) (node (lf 2056415) (lf 1004392886386851854) (lf 2056415) (lf 2056415)) (node (lf 14093884494345342271550) (lf 1062940778772791334) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 4228112407) (lf 1080947480969068568) (lf 4228112407) (lf 4228112407)) (node (lf 4362575921) (lf 1008901982499110958) (lf 4362575921) (lf 4362575921)) (node (lf 15906676933) (lf 127557509644348) (lf 15906676933) (lf 15906676933)) (node (lf 3195187) (lf 8781587024572645507120) (lf 3195187) (lf 3195187))) (node (node (lf 3959808043) (lf 8855364980474223640600) (lf 3959808043) (lf 3959808043)) (node (lf 5302231115) (lf 954865383906115642) (lf 5302231115) (lf 5302231115)) (node (lf 8389501029) (lf 7674638242969750470664) (lf 8389501029) (lf 8389501029)) (node (lf 3391851) (lf 9003074085033454960744) (lf 3391851) (lf 3391851))) (node (node (lf 7583703087) (lf 927847081589604382) (lf 7583703087) (lf 7583703087)) (node (lf 119311307415701) (lf 9150593976835685220424) (lf 119311307415701) (lf 119311307415701)) (node (lf 9445818463007429755056) (lf 8707745989688981749780) (lf 9445818463007429755056) (lf 9445818463007429755056)) (lf 109964249595934))) (node (node (node (lf 114361021612168) (lf 109964250021960) (lf 114361021612168) (lf 114361021612168)) (node (lf 105015911276715) (lf 1116985074618302504) (lf 105015911276715) (lf 105015911276715)) (node (lf 15101305045) (lf 950356289404665892) (lf 15101305045) (lf 15101305045)) (node (lf 3293443) (lf 9002803834970951778346) (lf 3293443) (lf 3293443))) (node (node (lf 1351717) (lf 7600842268271616311320) (lf 1351717) (lf 1351717)) (node (lf 97926681079912863791333380) (lf 864791192469504054) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16577847527) (lf 140752455188542) (lf 16577847527) (lf 16577847527)) (node (lf 3195205) (lf 9003074055346641010738) (lf 3195205) (lf 3195205))) (node (node (lf 7315267621) (lf 1116976278794076184) (lf 7315267621) (lf 7315267621)) (node (lf 61028331806735) (lf 9150485886046581620800) (lf 61028331806735) (lf 61028331806735)) (node (lf 132507192090799) (lf 8707745983091911983112) (lf 132507192090799) (lf 132507192090799)) (lf 3506553)) (node (node (lf 16174817457) (lf 123151745384478) (lf 16174817457) (lf 16174817457)) (node (lf 2023641) (lf 1117009263874179148) (lf 2023641) (lf 2023641)) (node (lf 16712114405) (lf 8560054952304818077732) (lf 16712114405) (lf 16712114405)) (lf 1008898686447255592))))) (node (node (node (node (node (lf 1204359) (lf 878307492130979886) (lf 1204359) (lf 1204359)) (node (lf 12550856883) (lf 954876376337989662) (lf 12550856883) (lf 12550856883)) (node (lf 2023647) (lf 123153624596556) (lf 2023647) (lf 2023647)) (node (lf 8523817079) (lf 792723698397610020) (lf 8523817079) (lf 8523817079))) (node (node (lf 1220629) (lf 123158389325900) (lf 1220629) (lf 1220629)) (node (lf 855786745484361882) (lf 9150512894450206359592) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1040479) (lf 1004417077119418404) (lf 1040479) (lf 1040479)) (node (lf 3547567) (lf 882798990016872490) (lf 3547567) (lf 3547567))) (node (node (lf 30239724216359) (lf 7379517368183718068248) (lf 30239724216359) (lf 30239724216359)) (node (lf 125358554259650) (lf 954863182198439990) (lf 125358554259650) (lf 125358554259650)) (node (lf 1908841) (lf 140752455336016) (lf 1908841) (lf 1908841)) (node (lf 3375433) (lf 140750239547452) (lf 3375433) (lf 3375433))) (node (node (lf 1433647) (lf 837761893560287262) (lf 1433647) (lf 1433647)) (node (lf 100949364644900102929465358) (lf 1008911876090331200) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1080995317913796782) (lf 1153035862943596552) (lf 1080995317913796782) (lf 1080995317913796782)) (lf 3391869))) (node (node (node (lf 11208302727) (lf 1080971125167358006) (lf 11208302727) (lf 11208302727)) (node (lf 134152365310100) (lf 136347764326430) (lf 134152365310100) (lf 134152365310100)) (node (lf 8120901657) (lf 1008922873085821012) (lf 8120901657) (lf 8120901657)) (node (lf 141303956283625) (lf 8781505953182282924068) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 10268893319) (lf 1117009268907638868) (lf 10268893319) (lf 10268893319)) (node (lf 35738356211743) (lf 6863008546213539004462) (lf 35738356211743) (lf 35738356211743)) (node (lf 1876163) (lf 1004399485335765034) (lf 1876163) (lf 1876163)) (node (lf 3522841) (lf 1153035865225297962) (lf 3522841) (lf 3522841))) (node (node (lf 57727112241189) (lf 9150422813661565763608) (lf 57727112241189) (lf 57727112241189)) (node (lf 57729796874311) (lf 1080963974449463350) (lf 57729796874311) (lf 57729796874311)) (node (lf 136905372803273) (lf 7674512142180183867400) (lf 136905372803273) (lf 136905372803273)) (node (lf 3375445) (lf 140753863868476) (lf 3375445) (lf 3375445))) (node (node (lf 61027123585039) (lf 1008901980485435422) (lf 61027123585039) (lf 61027123585039)) (node (lf 62127843418185) (lf 8855446067257749012544) (lf 62127843418185) (lf 62127843418185)) (node (lf 13577312605488510992432) (lf 8707628892800135020558) (lf 13577312605488510992432) (lf 13577312605488510992432)) (lf 837759151089598488))) (node (node (node (lf 13490004103) (lf 105564055633984) (lf 13490004103) (lf 13490004103)) (node (lf 1499305) (lf 819747499614322728) (lf 1499305) (lf 1499305)) (node (lf 680011) (lf 131949852065904) (lf 680011) (lf 680011)) (node (lf 16846250171) (lf 1153052357497307172) (lf 16846250171) (lf 16846250171))) (node (node (lf 2080595987) (lf 131954482593904) (lf 2080595987) (lf 2080595987)) (node (lf 106115691405487) (lf 864786794422992942) (lf 106115691405487) (lf 106115691405487)) (node (lf 7047258181) (lf 1004417077924724784) (lf 7047258181) (lf 7047258181)) (node (lf 3326247) (lf 7231979457584931782704) (lf 3326247) (lf 3326247))) (node (node (lf 128104447402121) (lf 9150485864056349065240) (lf 128104447402121) (lf 128104447402121)) (node (lf 128107668906181) (lf 9150485882748046737466) (lf 128107668906181) (lf 128107668906181)) (node (lf 15906726059) (lf 6494019600652427411464) (lf 15906726059) (lf 15906726059)) (node (lf 3408225) (lf 1153051260133146692) (lf 3408225) (lf 3408225))) (node (node (lf 131404458746023) (lf 900822184887795742) (lf 131404458746023) (lf 131404458746023)) (node (lf 696403) (lf 109959619117128) (lf 696403) (lf 696403)) (node (lf 141303419347121) (lf 6493992585651732906004) (lf 141303419347121) (lf 141303419347121)) (lf 107212585271320))) (node (node (node (lf 11745222791) (lf 105564056043584) (lf 11745222791) (lf 11745222791)) (node (lf 16711688345) (lf 900812289551695912) (lf 16711688345) (lf 16711688345)) (node (lf 2056395) (lf 116008006680590) (lf 2056395) (lf 2056395)) (node (lf 141303419248833) (lf 8707800042780114944038) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 6510092319) (lf 6715371531134182948888) (lf 6510092319) (lf 6510092319)) (node (lf 17248559281) (lf 8264979114614571089974) (lf 17248559281) (lf 17248559281)) (node (lf 9003074085041038983332) (lf 129757338239036) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3506487) (lf 1153049059767681072) (lf 3506487) (lf 3506487))) (node (node (lf 1053944579064422562) (lf 8855392002071987912728) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 59928820162635) (lf 1008908579568877626) (lf 59928820162635) (lf 59928820162635)) (node (lf 16108069098) (lf 882780298319200264) (lf 16108069098) (lf 16108069098)) (node (lf 3375473) (lf 9003083094431732973676) (lf 3375473) (lf 3375473))) (node (node (lf 7583703081) (lf 105561438289950) (lf 7583703081) (lf 7583703081)) (node (lf 9003002017000365523092) (lf 1117002667073142856) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 9224480056519836713138) (lf 6494001601647080685604) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 123158389325854)))) (node (node (node (node (lf 1409359877) (lf 1008913530592428078) (lf 1409359877) (lf 1409359877)) (node (lf 102816619585683) (lf 113258154016798) (lf 102816619585683) (lf 102816619585683)) (node (lf 2023575) (lf 131949851967564) (lf 2023575) (lf 2023575)) (node (lf 16712130743) (lf 8560081973902582349860) (lf 16712130743) (lf 16712130743))) (node (node (lf 10268876947) (lf 10939760716) (lf 10268876947) (lf 10268876947)) (node (lf 1126002723126591642) (lf 8855392010868080934952) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1843297) (lf 1071979317867429924) (lf 1843297) (lf 1843297)) (node (lf 3293449) (lf 1071950177185005610) (lf 3293449) (lf 3293449))) (node (node (lf 100616656707719) (lf 8264961083723387158552) (lf 100616656707719) (lf 100616656707719)) (node (lf 4899528711) (lf 100063880249398) (lf 4899528711) (lf 4899528711)) (node (lf 66527500509225) (lf 1071986468652433516) (lf 66527500509225) (lf 66527500509225)) (node (lf 3375437) (lf 140750642249788) (lf 3375437) (lf 3375437))) (node (node (lf 34637904994343) (lf 927833887449874462) (lf 34637904994343) (lf 34637904994343)) (node (lf 8191291231262545068174) (lf 105561572606016) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1974385) (lf 9003074032256896827400) (lf 1974385) (lf 1974385)) (lf 3539325))) (node (node (node (lf 13355835527) (lf 878307492936286266) (lf 13355835527) (lf 13355835527)) (node (lf 11437512780695877238806) (lf 7084333443002902364200) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 14564368537) (lf 1080980467258097748) (lf 14564368537) (lf 14564368537)) (node (lf 17249018073) (lf 8707745998485074772004) (lf 17249018073) (lf 17249018073))) (node (node (lf 819738705199775878) (lf 1080987068958376032) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 69823350956063) (lf 7084387489496965791790) (lf 69823350956063) (lf 69823350956063)) (node (lf 1892547) (lf 950373881993625642) (lf 1892547) (lf 1892547)) (node (lf 3490079) (lf 9003074050948594499626) (lf 3490079) (lf 3490079))) (node (node (lf 26940786647049) (lf 864774696439644184) (lf 26940786647049) (lf 26940786647049)) (node (lf 44535120437257) (lf 100064014860342) (lf 44535120437257) (lf 44535120437257)) (node (lf 9150666052579048063176) (lf 738665109706276872) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3490133) (lf 1153029269497610302) (lf 3490133) (lf 3490133))) (node (node (lf 131403519221931) (lf 837769590141796382) (lf 131403519221931) (lf 131403519221931)) (node (lf 12396716473473078771784) (lf 9150666030031676768320) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 132507192107241) (lf 1062927584633257998) (lf 132507192107241) (lf 132507192107241)) (lf 89620398833688))) (node (node (node (lf 13490135177) (lf 954870336271843392) (lf 13490135177) (lf 13490135177)) (node (lf 12953510041) (lf 8264979106917989695528) (lf 12953510041) (lf 12953510041)) (node (lf 1007643) (lf 950352988990685192) (lf 1007643) (lf 1007643)) (node (lf 14020088513050675347516) (lf 792724797909237798) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 1532059) (lf 756688302966554648) (lf 1532059) (lf 1532059)) (node (lf 105565935583406) (lf 1116988373153185838) (lf 105565935583406) (lf 105565935583406)) (node (lf 7852564517) (lf 1071979318672736304) (lf 7852564517) (lf 7852564517)) (node (lf 3457325) (lf 1153025970023153712) (lf 3457325) (lf 3457325))) (node (node (lf 15637749925) (lf 954846689524023320) (lf 15637749925) (lf 15637749925)) (node (lf 8560262142083443769540) (lf 1080966172667117626) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 15772246187) (lf 7674611221371986198536) (lf 15772246187) (lf 15772246187)) (node (lf 3514795) (lf 1153049061915164752) (lf 3514795) (lf 3514795))) (node (node (lf 8781442908838841073806) (lf 1008908577555300382) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1728659) (lf 927851482723237960) (lf 1728659) (lf 1728659)) (node (lf 132506789224625) (lf 792714902304587796) (lf 132506789224625) (lf 132506789224625)) (lf 107214061027358))) (node (node (node (lf 1171593) (lf 954873085252239432) (lf 1171593) (lf 1171593)) (node (lf 34638710399027) (lf 8855337967672552390696) (lf 34638710399027) (lf 34638710399027)) (node (lf 1810525) (lf 1044957718626762766) (lf 1810525) (lf 1810525)) (node (lf 141303352131776) (lf 1153051258119880742) (lf 141303352131776) (lf 141303352131776))) (node (node (lf 319523) (lf 756688305382555672) (lf 319523) (lf 319523)) (node (lf 1614019) (lf 864791189114060854) (lf 1614019) (lf 1614019)) (node (lf 7449927751) (lf 17181597756) (lf 7449927751) (lf 7449927751)) (node (lf 3522875) (lf 1153052358302613552) (lf 3522875) (lf 3522875))) (node (node (lf 3288686629) (lf 8855446045267516456984) (lf 3288686629) (lf 3288686629)) (node (lf 12249052440094493458500) (lf 1116994970625966138) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 69826572574827) (lf 140746615652360) (lf 69826572574827) (lf 69826572574827)) (lf 3178869)) (node (node (lf 106114751783081) (lf 954873077803057182) (lf 106114751783081) (lf 106114751783081)) (node (lf 974937) (lf 1008919572671742028) (lf 974937) (lf 974937)) (node (lf 68727329415253) (lf 8560036937906308562980) (lf 68727329415253) (lf 68727329415253)) (lf 136352529055774)))) (node (node (node (node (lf 4630814725) (lf 107214061682734) (lf 4630814725) (lf 4630814725)) (node (lf 1466533) (lf 116556554731550) (lf 1466533) (lf 1466533)) (node (lf 5973385289) (lf 9150539936938691559502) (lf 5973385289) (lf 5973385289)) (node (lf 13872496543863466164312) (lf 855774093315112996) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 1253525) (lf 1008919579315667022) (lf 1253525) (lf 1253525)) (node (lf 8389107771) (lf 8855446054063609479208) (lf 8389107771) (lf 8389107771)) (node (lf 1153045214564942040) (lf 116009617293350) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3244303) (lf 1153025969620500522) (lf 3244303) (lf 3244303))) (node (node (lf 6715398561535624495238) (lf 819738703521300504) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 13490512007) (lf 8855392018564662329398) (lf 13490512007) (lf 13490512007)) (node (lf 132506789404873) (lf 140753462091886) (lf 132506789404873) (lf 132506789404873)) (node (lf 3490125) (lf 140751447654460) (lf 3490125) (lf 3490125))) (node (node (lf 61026184060943) (lf 1116985074618007582) (lf 61026184060943) (lf 61026184060943)) (node (lf 1712209) (lf 9150512907644345892928) (lf 1712209) (lf 1712209)) (node (lf 62129856913489) (lf 6493992582353198022670) (lf 62129856913489) (lf 62129856913489)) (lf 3441023))) (node (node (node (lf 1122313) (lf 1008908582051905594) (lf 1122313) (lf 1122313)) (node (lf 12282388647) (lf 783718702461075496) (lf 12282388647) (lf 12282388647)) (node (lf 16711885001) (lf 9150666047623862812768) (lf 16711885001) (lf 16711885001)) (node (lf 8523849851) (lf 8781587017975575740452) (lf 8523849851) (lf 8523849851))) (node (node (lf 1677910025) (lf 123156242071648) (lf 1677910025) (lf 1677910025)) (node (lf 34638576082975) (lf 837765196658720814) (lf 34638576082975) (lf 34638576082975)) (node (lf 1925283) (lf 1062972119015325738) (lf 1925283) (lf 1925283)) (node (lf 3195173) (lf 855780690384879664) (lf 3195173) (lf 3195173))) (node (node (lf 97318121824421) (lf 8855301930079440338968) (lf 97318121824421) (lf 97318121824421)) (node (lf 99135754527527676485877828) (lf 7822284280641524072506) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 9150666052579047833768) (lf 8707601867903835865096) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3424599) (lf 1153051259730493502) (lf 3424599) (lf 3424599))) (node (node (lf 105015240155279) (lf 927841584031383582) (lf 105015240155279) (lf 105015240155279)) (node (lf 132506252353743) (lf 1116998269160849472) (lf 132506252353743) (lf 132506252353743)) (node (lf 141303419363561) (lf 8560172033800502018062) (lf 141303419363561) (lf 141303419363561)) (lf 954870333587488792))) (node (node (node (lf 9814001136677396004875) (lf 1008913531800387648) (lf 9814001136677396004875) (lf 9814001136677396004875)) (node (lf 16711606425) (lf 864783492532666408) (lf 16711606425) (lf 16711606425)) (node (lf 1810635) (lf 1044957718224109576) (lf 1810635) (lf 1810635)) (node (lf 14093884496544902529118) (lf 8707655927592038826022) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 14765211796) (lf 83567984230424) (lf 14765211796) (lf 14765211796)) (node (lf 35738356260913) (lf 8855446057362144362542) (lf 35738356260913) (lf 35738356260913)) (node (lf 15638241477) (lf 122608297689148) (lf 15638241477) (lf 15638241477)) (node (lf 3309873) (lf 1153029268558086192) (lf 3309873) (lf 3309873))) (node (node (lf 15637749897) (lf 83571205832728) (lf 15637749897) (lf 15637749897)) (node (lf 8560262142083443769480) (lf 8265096210403906191418) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 68727060930637) (lf 1153014972222357512) (lf 68727060930637) (lf 68727060930637)) (node (lf 3342691) (lf 1153052360450097232) (lf 3342691) (lf 3342691))) (node (node (lf 1450033) (lf 102263037575198) (lf 1450033) (lf 1450033)) (node (lf 102762089264516544363790356) (lf 954873080487510088) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 8892402629997261095088) (lf 1062930883168141332) (lf 8892402629997261095088) (lf 8892402629997261095088)) (lf 107214866432030))) (node (node (node (lf 1712265) (lf 1117002669690388552) (lf 1712265) (lf 1712265)) (node (lf 32439015923739) (lf 954855485617045544) (lf 32439015923739) (lf 32439015923739)) (node (lf 6241820749) (lf 1004393987374891044) (lf 6241820749) (lf 6241820749)) (node (lf 3195139) (lf 7674638261661448142890) (lf 3195139) (lf 3195139))) (node (node (lf 1368227) (lf 9150341748868272947224) (lf 1368227) (lf 1368227)) (node (lf 46734412161093) (lf 8855301946572114755638) (lf 46734412161093) (lf 46734412161093)) (node (lf 16577798375) (lf 1044957721847988286) (lf 16577798375) (lf 16577798375)) (node (lf 3473729) (lf 8707718984583891894322) (lf 3473729) (lf 3473729))) (node (node (lf 7315218469) (lf 9150666008041444212760) (lf 7315218469) (lf 7315218469)) (node (lf 12249124504285802504260) (lf 7822320312737077985344) (lf 12249124504285802504260) (lf 12249124504285802504260)) (node (lf 69826438291503) (lf 8781505937789120135176) (lf 69826438291503) (lf 69826438291503)) (lf 3424633)) (node (node (lf 16174686383) (lf 109959484866590) (lf 16174686383) (lf 16174686383)) (node (lf 1777875) (lf 113258154016844) (lf 1777875) (lf 1777875)) (node (lf 13724936101522781798484) (lf 765702100633337892) (lf 13724936101522781798484) (lf 13724936101522781798484)) (lf 10939777054)))) (node (node (node (node (lf 2617368583) (lf 927848737836482614) (lf 2617368583) (lf 2617368583)) (node (lf 16443138213) (lf 123153758814238) (lf 16443138213) (lf 16443138213)) (node (lf 8120967257) (lf 1117005965608026190) (lf 8120967257) (lf 8120967257)) (node (lf 1693419988264484952) (lf 1062939679261163556) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 2080579607) (lf 113262784921678) (lf 2080579607) (lf 2080579607)) (node (lf 35738356244527) (lf 9150666016837537234984) (lf 35738356244527) (lf 35738356244527)) (node (lf 106994141370981130044981282) (lf 1062972118746890278) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3375385) (lf 1153029268155433002) (lf 3375385) (lf 3375385))) (node (node (lf 8486322024707295297670) (lf 7600896311467144855576) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1646665) (lf 9150593966940080570422) (lf 1646665) (lf 1646665)) (node (lf 136905372803301) (lf 7231763262812585050120) (lf 136905372803301) (lf 136905372803301)) (node (lf 3457359) (lf 1071986461069115452) (lf 3457359) (lf 3457359))) (node (node (lf 34637770743823) (lf 837765192095219742) (lf 34637770743823) (lf 34637770743823)) (node (lf 53331750412361) (lf 8855392024062220468288) (lf 53331750412361) (lf 53331750412361)) (node (lf 62129722695729) (lf 8707601871202370748430) (lf 62129722695729) (lf 62129722695729)) (lf 107212584501272))) (node (node (node (lf 9740205152083657170950) (lf 102265521143866) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 16577388711) (lf 7600878305864728363048) (lf 16577388711) (lf 16577388711)) (node (lf 778333) (lf 1117015861346893920) (lf 778333) (lf 778333)) (node (lf 8523833459) (lf 1153049058962374692) (lf 8523833459) (lf 8523833459))) (node (node (lf 10268893321) (lf 123153758814275) (lf 10268893321) (lf 10268893321)) (node (lf 69823216672815) (lf 8265006131814288850990) (lf 69823216672815) (lf 69823216672815)) (node (lf 8929278100447367282850) (lf 140752455024682) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3162407) (lf 1062946276330930224) (lf 3162407) (lf 3162407))) (node (node (lf 11879653543) (lf 900803493458673688) (lf 11879653543) (lf 11879653543)) (node (lf 114912455614661) (lf 864793391358541882) (lf 114912455614661) (lf 114912455614661)) (node (lf 109412288176133265261412394) (lf 747672308961034248) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3440987) (lf 8781695121958818873412) (lf 3440987) (lf 3440987))) (node (node (lf 131403384971431) (lf 1116992771199516702) (lf 131403384971431) (lf 131403384971431)) (node (lf 15101206729) (lf 1008916274136842312) (lf 15101206729) (lf 15101206729)) (node (lf 141303419347177) (lf 8781587005880947834894) (lf 141303419347177) (lf 141303419347177)) (lf 1116999920173121560))) (node (node (node (lf 9961448981879698046982) (lf 105561438289955) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 1384601) (lf 8855301938875533361192) (lf 1384601) (lf 1384601)) (node (lf 1826971) (lf 1004393985898496014) (lf 1826971) (lf 1826971)) (node (lf 115457101795695841518534718) (lf 140748628918310) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 4228112399) (lf 1116976278524903448) (lf 4228112399) (lf 4228112399)) (node (lf 1441187619047702576) (lf 1116988373556199470) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 15906676901) (lf 127558314950716) (lf 15906676901) (lf 15906676901)) (node (lf 3277107) (lf 1153035865627951152) (lf 3277107) (lf 3277107))) (node (node (lf 7181131819) (lf 9150512885654113337368) (lf 7181131819) (lf 7181131819)) (node (lf 7181279307) (lf 954865384040333370) (lf 7181279307) (lf 7181279307)) (node (lf 8389501005) (lf 8560081958509419560968) (lf 8389501005) (lf 8389501005)) (node (lf 3211631) (lf 1153051262549065832) (lf 3211631) (lf 3211631))) (node (node (lf 35737416622121) (lf 954868679756480542) (lf 35737416622121) (lf 35737416622121)) (node (lf 121510330671253) (lf 1008916276016054344) (lf 121510330671253) (lf 121510330671253)) (node (lf 7852679219) (lf 8707800032884510294036) (lf 7852679219) (lf 7852679219)) (lf 13086851102))) (node (node (node (lf 3422724115) (lf 109964250038344) (lf 3422724115) (lf 3422724115)) (node (lf 105015911211163) (lf 92367298854952) (lf 105015911211163) (lf 105015911211163)) (node (lf 1843421) (lf 1004399484933111844) (lf 1843421) (lf 1843421)) (node (lf 3326211) (lf 1153018273038991402) (lf 3326211) (lf 3326211))) (node (node (lf 10773348921001831055364) (lf 783709906368053272) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 97926681115941660810297348) (lf 7822320307239519846454) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16040911047) (lf 1062957271447396420) (lf 16040911047) (lf 16040911047)) (node (lf 3227973) (lf 882809985133166652) (lf 3227973) (lf 3227973))) (node (node (lf 7315365937) (lf 1116976278928293912) (lf 7315365937) (lf 7315365937)) (node (lf 61028197556295) (lf 900825486912454720) (lf 61028197556295) (lf 61028197556295)) (node (lf 132507192058063) (lf 1153029265873731592) (lf 132507192058063) (lf 132507192058063)) (lf 3539321)) (node (node (lf 1080969475564880040) (lf 131948912148510) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 1777815) (lf 116556554731596) (lf 1777815) (lf 1777815)) (node (lf 16712114389) (lf 8707628904894762926116) (lf 16712114389) (lf 16712114389)) (lf 1008913530189774888))))))
set_option maxRecDepth 524288 in
private def p27896 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xf9a1f1c3c907c50d8e179836286030bbc180430385de0c0a1c7c48d071d126e245849a863b0bc418e416981f205a21c8c48d07210e36246838c872712341c94395891a0e52699c1671a65085607d82149acb03e46b24d7781f235da832c00d011e0294061500388fe400a831c47f092f122c2188496a0c3122c2198496a0bf11fc2458431077a12521f2c42d09020f2404e83e4a0bb0ea42ab8f54a0b70c4c1da835687cb17fc1f25059a01a186a256c4d50c0612b4298505788ea18dc3039044a0ab12047fa80d6a0a704b46f450518f1a1c5e3a78716a09f1cbc3c64fcd86163dec19c8fcd0e213f3e7e78336a09b0f0402780c3081a0d5a822c41f2089412e304861aa0931e1c3285047891619ac24b5045a03e1942821c7750c2d1a0e34182dea083143c30f470b8ef21c2a81fc61f0ee61e463c984870f22196281ec643090e0ad43058658a007122c801503b8c12187a1ebc3c707ad40e62458496a06f1d9c2d5503585ee3d0219dc30b067540ce17b83368cfb00143a1867ca063134c25f502f9eca0d4a816c1f7078201f2815c40d01851cbe3a7872e8e331e4c38c4fa981f23ea2814c2bf2049409e7f187668ed31dac3b45025820e08c2811c3b31ef1407e30d8787a03e1e1a810d0150c35401e1e48481013a401a394c4790e51407e3c487748e5318dc30383c7083217cc394501d88b2116c145501b878e17cc1ec501980ce01f280bc48b0cce400a394c3d90e521cbc3c4874f0eea1e543c686170cae164432650159efe1dd23b7c04300191bb63038fca8dc70f243b74279845a09e437187890dd9404e1e382f707a9404631b8fda8dc31e4c3704fdd89023f72807c093001940367f18772a0170c2c399c7930e660fd2804c20104591bfe1e486fea00f10bc1f246f98df61be2802c7990e3f1dac38f500387861262800c4230a12187a7ecc3591fb13fa624382c31fd13ffe20e83ab09213ff61e6846c9fb30b2c145828d04223f627ebc48b08663f5a7fdc3bb07253ece1e48fb28d631bec3584ff9845a1b963bc86e48d471de43514ff78aae3daa7fac09500193fce100828a9fe3068c7604fef87920f921f0c3c907c11d363a7874c9f6f15042d78fb68bfb0c5c20845f98bf217f425f4fed840e0a1a7f5c20705153fa62b9865a9fcf11fc06b46e98df61ba27e3cfc70e513f4624584331fa13f963a28fe38f261e427f0c4870c160aa432c4fdf812e035a7eec09901ad3f6e243860b058219627ecc163097d023e047800c9faf11fc24b4fd586260d5a7e9c7890f0d3f4623f8665092d3f3e3948fcd8f121c22395c7790e553f2e24386371f8619647e4c7871f8f1e243ca4f7d9efa1e1a357c74f0d5d3f163a6874f0ef93f0e31b86508ad7122c2b54fc1885612041f14fbf837e35527dec03d0d7f1afc3c086888a0b141428184109f77152c2c34fa181ee14147d04fb989a615a2352c74f0d4905ae269853081ff03e40b540ed81da03fa7dbc4d30ac13ea62a381688bc7170c2b3424181f6178c1208fa902393ed62e184d309f605042984fb388fa0f927d3c1671a663e9c6c181811ad13ec63ab86b49f5b0b8409f81b103fd3e9e7d38fad0acd3ebe10c80d69f5b171c6c34fab862e003217fc2eb07a60bfa7d4c00704293e9e6ae81671a6605ec6b44fa58b1e14c27d1c42b08213e86019811c9f3f15042b14f9d81a200327cdc1bd005a05a4255811e8d4f034414546778cee00120b3c1671aba1a9c6b481671aba05fc6c181711a9e1b6e2a385688da71b4c0f646a789be360c0bf8d688d371a6c3c086da8d0f1a1c353410381ea137c081430785de0c1a7ccc03308213e5e016811a8ec303d408147578f021afa340c49f0d021d5a359c7610d653e562a1854508d91b4e35f87810da51b263c186c89f2704dc07a81a90206128c0b446df81ea138c081467b8cf61b7a7b6c0cf0515361617784e5060535ee17784e5060d35962a3816a9a4f03d426c81028dbb1b043c186dc8edf10ac37fc48107c919d63b886fe8bef06ac0b2416782923d946bd80f50206088410b82230946130426f8d271aca36146b48d8300fe0f4c07985df0c9617dc3b786750db60814136827304de353c6b981ab02cd3d9607a84e502051ae63b886b89aef153c0b54d558a9605a22b5c47d085212522b3c567094615aa6a5c0f1003e066c08446a98f261aa268ec4f50a5d1a163428f649a370e9c2848f4a951f007427681088e1b2a8454f85f3151d1a167b585911ed905b62a3816c83431a140d08d25033e35520d0c1a70342346a342cd4b1a3a068c6bb46838eee1de437a45398a72262c4fa850b13e50fce3bd877d0d061a1438686a506760fcc05d4f918ef63e3e3b5870c9f1b122c21883bf092914e629c89970a12265229cc50d0a1e288229bc539094214da7c5c12b024634d27c4c48b0866198424b4f79891a3de27c3c54d02d13e1614783598c8e191425f435386b20fec1a94f83819a00327c0c7471eff1e243944f7d8f121d1a7bdc35d06dd3de618983928b17152c0b645898b1612ac2c44f778d5e1d3c3cd472182ca05a4067854d0dfb153c23642898dfa1e0c3904287851211ac1434f7589d214f42bd4f738392047a7b8c4270c353dbe2cb85931e3110fe21f89e51752039449c443f9ede286c071897087d70f1c1f5843f07b13dbe07480e711bd) (q (ReplayFast.packedGroup 6 0xd5a8b4c1690a96151c2ec5167895614ba8b2c4d302b141567c19054a2c7019c00646bd81da144c39e86bca0f70bdc2388f7b0e2241ea8b0c6430f21457e0228f82a2bb01f41e08300a2b70ffc2068354a2b30c6c034838ea2af24ac1598916a28301448a051558c361e1c32a51538a2600f48a8c68f0eb11e261d3835d06161e228a7c3b90931453620c84231285433e867861ea297121480551498c7a155c32951478c6e08228a2c0cf01ad450e2af8652a28314ac89fc3c106a544de3048607165d2cb64ea892901ca2d92574c16f02fa05ec7464ab582ea05dc75f4aab95562ad416182b9135d2ad64ce82bb154d2aae34382b50582267a398c73115d22cb415c8aaa8e631a1c55a82b313511a1e15e82b1057e275a30ec41f226d0f6e1e383db0e4e1cc47bf87330d0e1dd405d832b0c3943b6035807c9227244c58f477f8cba0fae806861e87b70f1c1f583db227e02ec34f86870e661dfc876513f864a0cc439987730c3944f632e913b9fca124289cc3810cbd44de20c842712c944d623b83d8a26711c41ec513192d21084612512f81ca2882896c97b01ca2892489c9bf01ca244a895c17502f639fa878d0f101751e463c88490a25311c4859512798920b04513512585ee0f5a891cfc72021448623c847b17f9447e31b911da0b2196288dc90d01ca26e288cc6070c122c6a88bc74d0921445630d91139f8a1242888c6070c12245a887c6070c122c8a886c5f32165442e14585e7050d442625181689fe70b8c7f946e98dd21e72883c419220b17cc23c90b2a207403481e40058d02008400251019fc640f27fcc60b1ff21e5a87fc31307660d5a249c3fb092543f6183834e8f231e443a250fb8be6186a87cc4370a4e0d3a841c417210543de3808004a1eb136409e8760a1e70bcc23650f1806e0d4a877c6370be60822876c3230c3943ae17b8f08a1d3058c14650e7886a4382872c4dd0605438e270830308fa3e3218ec31d0821438623f9038a1bf1e1432647658eca0dca86ec37321b71c5c3cd50d987aa405680a8616a1af18f439a50d58aae434e3878372a1a31cfc30f50cf8e061df23c7c0a32022182c1fa87968ddf1bbc3c746b18d621dfa835c099085e41aa866c40b06ad432e189838ca1930d7439a50c786162a3a83ec471082a0e9417b907ca18b01a400646fb805a1bea861c50f207543063059070a17f115406b50bd8e3e1d2a85dc4d7060d42e606190b7814e419285ac71f0f321972859d02107b142c604e83e2a15f413c32650ad8e220dda855c4870142182c381879b0cad40161c190050cad42a61b9844b0c99429e11280d6a14718dc30390a28bfb00ac2fe50a58c6e195a851c5710cad42862258656a117181c31b83f50e061e5c3c5877d2115427e31b909d8c0e195a84dc28508d908267ed900d1f7d02ae0558208a133190c84bc6070cb14256189838ea1270c2c1c250918866198424d508f88fe3e32846c5410ad11dde0568776a117195c30b864d0ada141c2a885d6a11310cc3308492a10f18dc3264f819f020f52842c051086e14b482d508385ee0f5c1b690818e2a1cb283fc389200a196a83ec3d71efe41ee3a384909f9f11dc17b8fcf07ad41e639b879aa0ef027430150758e223dea839c60720e318dc32c506f808a0032836c66b093508261048084a0d712041f18fef20d313841815067a02a0f52826c433208b11fc24a502983e201f27ffc4710be612447c083d88cfb19f439d4ffb86221cea7b9c4d70605355639f8d551ee60bd42f483e69f37152c07f4f8b8be63efa7b9c5090c413556385873f0a120cdc1f8861e951f0d741c14793857e19723c4c57107051e0e31b8fe8860b135c182478186260d3a014c02908211de626d84dd0c66102c1a74777815600323b8c39d0aae1dae1b683830ecb1c64387475d88ea41121f9c42507e51c8607c87208eb710e482647558c1640a23a9c48d1ff51d4607c8f9a8e9f03e46aa474382523e2a3a0c12d151d1bee07b8f72840703cc101420581e60812084c0ef0211042e077810a82c303c40b042fd85d60bf21edc3c707b50e16242838487b30f1c1ec43d5878e0f52248c48309211966243865881c31224070465b890e196a32bc4870cad197e243865e871712141c54389890a0e221c1c48507050e1e24283868ddf1bec37747378e9e1cda381c74f0e051a363b8868c8e731e0c39c46778f0619da34ec7830d391ade3c186b680af1dac02b47158ed61c52367c76b0d9d0fd63bc83f48e7f1de43bb453f8f1214fa382c7890e091c463c487108d9b1e2436647358f261cd2375c7930dd51bc637887648e7b1bc43ad47258de21c92380c6f10e010c463a183108d331d0c34c468f8e861a3a34ac7810d2914fe3ae853e893f1d4c24f473b8eaa127a39cc751093d114639f84508e6f1d0422847358e761142382c73d08a10fd639b83f48e071ce41fa46938e6a0fd2188c705062119fe381831080af1a4c02b40058cfe001233cc67900093f062418ffe8cbb121c32e4fbf8c123dc2281c3c91f81090628182409f2f03dc7cb4f8781f23efa0b6c0f902d9179e07c8f868b1703e42c5430585de0c121e6c3cd0bcd02161e78084823b03dc08e411f81ee047a0b2c0f902c912662458498892b122c24a44938916124a08dc0f70235046607b8118822f03dc08b43e78792) (ReplayFast.packedGroup 6 0x316c6838d0d19e60ccc14c8a729a2b17342e18c931a2a06046794ca3989a17346518c93024a316a62bcc7508be117410b876122120a3a626cc4d18ee32240968c4a989b48e4626812718ad48e60928133193948de10382d0a41f08649074a37946e48d663a82d508be114c7d79214a3ab47549015233823212ac0b4521588be1174145828f04724852663ccc702f6336a916ccd3192605ec6794a37a45228dc916845f08a618b451692318442035a916c263091648b44c9922f81c623ca916c0e7244b03a44674a3798ea489490e8cd319e6076c14c817f02e205ec51b8d15197e324c0b1922b89be15a2912c2d5091619b48eccca319a6048c094812b1926316c9098d0c99ab03e491280fe98eb0b5463a82cd0496122c3368cd49a2f05bc6414cd599aa0b5463a82cf03ee48a266ac2d518ea0b34124824b046a0b3c2458671245647640d581b900f2123466a8cf318e6341c65f8d1704e60df448f80e3139548ae16a8c75059a122c1258671245333cc16e8cd2a44f339c661817d1905177e20284090bbd489625a800ca44733cc65f81751925483e22f845301ad46d66798cbf02f2345263acc75236a04849078cf9a44633e46b28cad02ea040c642522382f206046568c85244303fc90fc4a30ec1483e16c8c7585aa335c63a91dca36b0b548da8fb519ad46d616a848b1f6a33f4336826104c60a4c8da420382fe05c41014fb5a3ba091c8ef4d19a41e03b263ac249091631d468c80e7055e25d268cc8d10546238a63ac48b01d2038c4e782a3143d1b760aa8fb50b5e170c0ff807103a9177e01a800c840733e46b28cac821731d466a8d19194631cc68b807f0bbe007c27882030dba042a90ec2d5091619b290dc23905a1486611c84fb0231485e2ef82048fff1ffc3fe876ea0f7108c83d521389b2484a90ac1bb05a1484e0a88760a3f3051c8fc52118076023434e868aa41f1a3c35d520d89561592905d1d505d2172c03e4b7199862dc49058cd2a3ab475462b812f1911475609891d4a41713ec90352098a0204728f3d1f923cd33460908c93024604c465191f91a192dc66628cd1199a192c5b852078b7e05aa5b8d20715d62dc416089d4a40f481c59782b31455481e15d82b51381481607287aa822b12bc08a800ca40731fc62881331991480627d811ca3ff117c22990a6a3fb277c17b89d8a3bb47848fe91dd23ae27a28fed1e113622bf48fdc2bb15c147e627d91f7804e04728edcadb1356039447f51d5826a312a8e8d1c723a247548ed51f58a0204628f9c02d022d47468f991c7a3a2471a8f9d1db138a47c61618b40a3df47bc64a8c51024a31fa8f7d1ef024604a462551ef989a04bc63b51db958e476c7f591ef13420aa44ce51ef855e0b0455451c7a38e2adc157899ea38f0a8415189ac955b2aac4d691c715593fae22f845d1fd547b66418cc3024632628f5c027023528e627d811a945b28b451c8c770262327251cc12b02463222516cc7f1992049c64a499b803600f24c2c99b130a260c1608a2c9337266c51c82bd148d261616182bf130928ee4c18a3301ca23924c3c245130e28ec4c282bb148d47a618f83c4a3cf16bc0e951e59f6247228f1c41d16ed47868f082af05520a8c4d751e1a3c22bb415089c2a3c30a7415389d6a3bf29248ef8989057629928efc2a10546266a8eec2c1056a27128edcaaf13420aec56351d9836e0b3a8e0c01d2381475e1598b40a3ab0adc15c89e8a3a7140408d51d1855a0aac14f89d6a39f16648e6c4e90a25472e13e82cca393007c0d291c0a37f46fc16851c785662ada51dc2b505660a744cd825913d1261e4c38a3b14a529265248987055e294a2d7c4f5091a15042d78584a38b19c464951c38b7e19c28e0c4f1021146fe8df82ce94770b0451d51bf88be1174103828ea37b297452c91bb8736295a36ac68d0da946e60848513236f1cf436351b58916293c4c380e511d146ce2808f96a36306f40b451af806600b41c751ad838a05a28d5c03d0e021a428d4c5790cb5469e185839f07092fc607280e712652f2e5e58bc1073e2fc25ddc3a917752efe1ce83a1177d2eee1d183ab17752f2e1cd83a5179502f601280bd00a54696027875b01861484206830706a1468e20e839f0921468620e919f88ea12428cec3a30ae20fb432b83ef07e2124485e838287db1e643cd871f0e9a0e0c1f68490a16b15c43c4860b216942e604c8481085e0f8c7f784e10606013c85c434b89ae0d2c181512d8a1614245364c3ba25a30ea8cdc1af02d1461604c83e2a0f70e9483d4d3d865a2f02694cd3d026204ac09a8d289a7b461409981271a7946168c28d2ca33346647458e1d02de3af28ccd19902e205ec6fe51999c1e05d473c519780e201e41c75195883e0ea488a519383fa0ba2755ceab02ea38fa8c8c1270256381a8c7c0e50f7523d647a80e5132946367398e0902ea3ada8c5d18b231a38940bf8e16a31b05ec0be8f02a317382476681811d6d4626093812b1c11461e889861ea30b04b46f346fb8a021bea8c1c47d085240e287fc52b21fd46062398490a2ff11cc1d48490a2fb11cc1d28490a2f703dc07a8158a2f312041f040f381de03cc1175177890245128bac44b0705436e1ae857106e6436c32b517388b2116c1465171878214ac1ab516f8c6e186c8068656a2db15141b1516b8856))) (q (q (ReplayFast.packedGroup 6 0x489c09b817b0302333209bcc7f02fe323208ac8fd022a03bc35a81af0bbe16d463a813708be117422980d7012e024c0d6800d131601bc013807723da28b40f7821904d605ec0bf828f0516327462e8c8d0386080c647498b91fa03bc0d785df0b6a47bc10c921491fb03bc35a81af0bbe04dc2458a5d091a296447e91bb03dd23f635a85df026e122c52e898908120fe403b80e511d6025c061411581de1ad40d785df026e12346618c7f02ea06046538ccd1f52061c08a81bb0382070c64a8c65199e13c400f88fd18a247bc0088a6514b204242b8837d0d82297c0f786b70b8203b42648cc891fb03bc35a81af18fe330c0ba8ca7030233347d481150386333c0e08c650bbe04dc246898b14b20df447e498b81de06bc63f8cc302ea329c0c08ccd1f5204540e18ccf038231940dd8a2d040623f603b81ee84071ad4246848b06fa27745c980e51262476413191c2822b03bc35a81af18fe330c0ba8ca7030233347d485df0b6a058c63a813708be117414584070416083410188fd001a019c08a91e7004e28b208ad1ef2406045481848fd94ca26241608a3c8dbb137418345df81de06bc36e8cc318fe05d40c08ca70bbe333236ec1af0dba320c0b8817f18f6177c64646dd81de06bc0bd816f244e32ac2efcfa91aca0b2c7f545b5859a4774203420390d21f64160881a826f048435a845f08a6097c0d680d70432024c09b80ef08be11741458fb5040504de22f845d059a0b4463a828f02c6003402281368407117c22e8cd7198a0a2c1014407990a335c0bd8cc483df331c64341b78b0215f425f41af88be114c91841ad8916215c90287d8826f117c22e84050812003407f8169051648540e080348217298452d85f314c503be2458137030e03bc0d881b7037206b40fb81f31316085c1108223059a08a41258671021506b609b81f3035e04dc07781b9036e06ac0d886b5035a07bc2da840724461b7403c85de8dbb12341be8a5918ae01d46264407826e03bc0d581ef080e28c22efccb102ea336a2dac5df18c507be09b80ef035631ec6418179191a07bc203c5c7244507be35a813701de06ac0db8c5d037206b40d781b1091a122c03c80751926321c338837d14b218b462641af83e204da0d6cceb197205d464740ef83de04dc0c381ad024204fc0a4815502a6326c6428cf718aa03bc00884c9146d06b609b81f70d6a12342da848b035a2e4c4ee81ef19fa19c413180e5126106b60f78137080e06b463581af19f60df403c8cf4880f335c22f845d051a33e20f7c071080e1ad42da848d03de2e6c2458bad026e07dc5d983a300f231b2203c6b50b6a2ab40f7c5b503de0a6c09b86b5091a117c22e8407036a06cc0d4828d18c632e447e89a3057632fc4ee85d106fa32c2203c5b50536117c22e840723ba483c14544078536101c204920f048507be0f785b583e604da0f7c13708be117414d815b051a07bc203840923ba477c56882430496085c2da81d50dba01bc62946dd82b605d40bc8c8d0dba01bc62645b582b6122c576817502f232342da91c495db32646418a31024e16bc66f4ad18d6a04dc22f845d0536056c14681ef036a06cc2ef88fd04e233ac0fb89a3155b037c4f449a3891a0aec4ee857113c523f606f89c48bbf31a40ba817918ba040c63841ef824207bc7da4137826e117c22e85df05360a348e882450d0f2aac5568d090d0e0adc5764137826e23f44d1807118e523f60388c6a826f177c47e8ad1026e3454650413791fa177c2468589194628c409b8cad03fa46fa09bc19b193e05e464c81371905327e6518c9f191a04de09b8d0c994332e4675819b02ea05e46508c8f1a1e04dc0814ad18bbe268c6568d0b091a16f42c449a38bbe0b948df48fd8bbe48747d88faf11fa0df44d1857115a2171c2e88d03196205e466d49a38bbe1ad422f845d13462b1a568c5df0d6a117c22e8ac1134707e4172828d19f2335a47ec48d08be122c22989a315a203947ef88fc9f5f177c67e8cf3197e46d48df81751f5e324a90ec48d0b12328c2de91b49f63177c67d8cb919d646fc0ba8179191e343c7d7c4df03f21d8268ac1a3197d34362468501243e1632685c1a319f5342655686871556270a2efc5df08be11742298c5902c9341e5d589e701ca24ea65bcbb70af22e5a651c48d0b6a1622644c98914ba039447545df8bbe322411c92328bbf01c42ef4c9d84960b422efc169096a03e42fb827d08be102403a85df01260212644c1f9048e0b4263bcfa9051931d622f845d18df03ec07c828e946328c4655817719cd28c60ba8181196d1ad651892290d6a098490e474181de1d0262fc20b010928c635a824718ea0b5422f845d08a6035c518821905a20a2a62ccfaf0515314e6298c83024a326251bc7411f6203b235aca3700ea28dc63a8a310d69315e2458c4b8c5a19c24c5c45f08ba085c4c54a3188be117422980d70432262e14581ab051d1ad691a8a3705aa10141fc81ff00f201c462b8ca31a2a0d5c68385c70b7a316435a8c771912312c6438c5d1a1a323a35ac40507f20d5c266818119b6314c00880ed0d6a1aec3ab868f13160ccc64e8c6f2392342a4c5c48d131628c4534803d00ba007462f4c59880a0fe41ab8c9f1a12343c6818c5918e2343619981a51461341e51b82d500f210141fc81ff18ae48d46518d1506ae) (ReplayFast.packedGroup 6 0x107c2f98c3b20b240427ffca231ffe096c4bc4fff81ca30e27f7cd8507cd3fae02784391fc301248324f438872013c0248f43018519f6023835286c30c5c24f4203819e0b1c101430f808e0d5a186c3d70116022402083f507aa0d7c1b0830f061a17d42f6867c9fab10c41d88fd49f9f17a42f98cdf15c9377e7a98ddf07a63cea5b5c55b0abe2daa7e5c4270c3d3bde2af855b14453bce30b87878f0e1932383c35d06161c1a73dc3b70b0612541fd83929b4f384455a8e7a9b3f36bc6cf81751b4d3a067408e951dee09cc7814e819de63a341378e809de709d41388ef29f6b0bc41e584109a07156c2d447fd8832340a0b5c16b09a648323e6c7cd01ce1ff27d8cfb11dce17047764fb18b9617147704faf87fe42da7d1c06702223152052c20b01493e4645080e70fc93d9e25184ab0a69029605280849c173ae470581811da93d3605380349e87188421c804f20ca12a425883070a62456a7a0c1f7077643b2780c2f70a1e3d02764ceb91d860f4c6e74ec79d8e0b6c16c8eb91d760dac75f4ec79e020b747648ecd06d63b1a780cf031dfe0dac7804c8d87f640aa62ac317006918860278c8d18a9127e1ab90bb06a10ef681c8495077a19aa020c3c708ee1c1201fc67b093d000601f80010081186630c83ef0c413cb62c190ca9cab11dc20c850905ee340e833862098d7032c86b47d1883231aa360c7d10fa600322b7c7f10fea0032024c0a70092030a2a9c0cf1fbd14fe04c86fe84ef181c20c861b0bda03cc118827704590bb615182951a0509de3038487078e106423b87030c3e186c17684eb0042131432184870a16042436087390aa615bc1af853f04ee1c1219ec3a7067937be30382af1f9535062f984190c0e0abc88f4d1788f6107c24887471a2b3f4c38885f31909343e24080cf1a1b027406b4d0b80d634261da90948e0f181c321857120090cde244835d06160cdc38387190e66036c1c2433d88ee0bdc21390010a121dd43bd8f7f1f1e0f5c05c833c9a07181c23b85f31f9533f621883b1092933ee23d82f7194d33e62f48cdf88fe337a67bd04f07a933d61fd849499d73fbc32785e905ea18847c8833699bf10a404e8fee99b7121c7f187330892425a66bc477224923b6285850911d9334e303916e99a311ec8a44ccf882e3f3a3bcc4d30ef1333626e856897972eec5e54bbf87462efa55ac16f1569332630e9130998f109c81d467f85da19fa188c2ed0621331623f914e8f0311c43c04cc38c6e3f8265fc54b233532e6213914c8bef03e42fb4729890e1ca2327c4290c9d32c632182a3212d32b62b891750cb532ae1e48fa2994f17cc651d02107a90e0e1cf830b07053286303901f1f851dae1ae876a8ee30d7423d8770993f0bbc24090b0993b0d748d34c9b852a452264ccea31db605c47894c9598f622442ad88c4991f142c7ae4c8d895e129c29a8aad0a61321e88b878c990b11ec8544c7f885a45e263dc55f0ab22222638c7951fa61932626c39d21b521ce2408c4c87d70aec83943d18592074a06ecfd118b20bbc25c84a7091231cc63183d11132230c4448873118a231c1cc835d0616181c23d84230c6e40142bc881118ee180c45183c70be60bdc3c783d5104e1c9c164873301ba3cb21e8cc6318e631c41e8888d10d6224c44085090c0e108c1f590a287a312bc25a8585094e14bc177855707a231fc64188a710de22b444a850918f5320e214847d07c131fe25382ef097231d43014c7b8ae23d6a1e8c4b9094e0f443018c7a98c70bcc25a82f1095e0ee4631838e98f7155c25384af0a5e0bbc25a858518f60bdc79e8f430a12232c2b8889a98f721ec43f886d0be615c47b34c7198e631dc4488c71115131de1778c75885211f48584c7385de0bc425784a708620efc1a7835100a214c2638c8cd11920bbc25a84af094e14bc43e83a705ee142479c83b9113a16142b88f3e98db0bbc6264c6b8be61ad2634cf4b1db216547a64c658c0e4582631c06b0b0e0e3262ec5870729316e124882298b312d4253856498af11cc8ca4aad87822dc23a1cd29155a1d0c6f7812f1a81315617782f108720d52629d18f115d09fe13f846c98a331441cd83a510d93146440839f10d53136217918496e30bbc178804f08720d42576c39921d52b4621c91a4955b34a46af8e0f024a3952532c2ef05e243e20a5c14b1a4d28f607287c6887710ec1e582f10c1e02a42084a3781ca1efa518c0e50fb128b607187e693470b1c174498b83ba39ea4c3c84905ee213a47ec89310fe0bdc4564781882a124235ac479215e0f6232ac3b30f01193e23e83e28bbf193c22186548b6b15642d445af883e3ffa22ec54b2359101e2139103207507be0f78407195605ec63d440782e2345a0f7ccc318fe05d465341af9f520b1c6b240ef81de48b40d7811504b203bc22f845d08a60b8c2038c59130d06be08a80ef035e47bc516824503de0b8c22f845d026e101c03785af03a631dc34341ef81de47640d7c1ef01de06bc09091d509f60454122811d005a097422f845d0916114c171866923fe035c10c828b24162dc2101c219051507be07781af1926316c0978cd2835f04540778245035e0b8c0f741af8242009c08a8245023a140425784ab022e03dc0d741ef99a2334a0d7c0ef08be117403781d1001a03fc105828a835b12842558568826f)) (q (ReplayFast.packedGroup 6 0x1e4e7968b67202218dc10487970bd217cc39f8b57198e1b8c12c87929bab07640838dd51cb202e408b80271ac53cb623d867d0566028c213847b0c12157c14b90db22aa1e142f485f30dc230a41168b2989021b8c1f382011b0a089a2fec0f30bfa09144dd4907890211b22fec0f30bfa091448747f39fa642523d3c58300d60e423c9cb450a1e293a2fec0f30bfa1cee1228b208bfb109c079824508f617f457390db0f0a3f8c1f58b228bfb11ec8bb8b151646443c80f44839fa6436a079c5fd0c12107c23980f309061cec46a83a509221d2439f825920811cee20f873b0f2646041d289f68f271cec3a4873f198e27dc287825913311cee304841f0e7646041cb83a507361f6c3ee89f913da41644f7848120aa035c18d806908d20e3a39dc2290e921cfc6638fbf1f1617a434e848122ee0f9c06b8d8506060334366c227094a085234ec9ef0a1e09644c84483883e0394241869d0d9a46041d289488d9b445c3a2469d88e61e9c8c083a51296246c33ed0110aab3f2486d44838c12107c2399177090626044a4896b05820e9417b84910f221d1c225871106dd120e304841f08e6120c16090110c6e1e443ca83a51fa63ffc4a14483929642dc4b6431189020f9a079c5fd10b21a7407988e311c2182423983110abe416431b88d90c9a45dc3c2910111a10c462f485f30dc62362079c31f0c12107c24180a10cfa1e4c483918107361f243ca87970d9a1cfc3728cc71f7e03cc26285e90dc6285c3f989d514560f1c2f682b507ea08b4118802109e6080418882270eb21cec07e85130aaa057c0958182920f1d147f187c993aa40f4515479387820284304841f019e4514877845708b228ac3e4890723020e6c5068b2921961e4c4d5874f0f2e0afc14786e52011241e0508609083e11cc3a287470e923f8c388873f0d46331c2838793141a1fdc1cd8f7a8fef0bd41e990f08f272ca486589ab0ada1e4a3e4c0a1083e11cc7df87730eea1df43708f7f0e9a0f548c082f507364504506899916521d544d5467d88e619f43e485e90be61b8c4e690db0f0a3f8c81e8a188f9311cc7df87730eea3f8c7e987c9207a241a3e4d0db13ad19f61e081fd083e033c8a2917708ae11643e485f30fca1f8c50c867d23020e6c8818a068cfb18dc1e086090e8a1d247f1873f2182195c663829b0ada141c80e85d704161b7433e800c8f93107c2398fbf0eea1df47e9874d23020e6c7c083c10ff21fdc8818a0e8d3b182420f84730906028c072869d0f92446c2f486e31252260487c896b0566032c32187950f361e4402086af07360d6c0708f2d12c1446e304841f22361dcc30d511b81ca1a743e491179fc643e6494903d13011f2634e83c101ca107c067914508ae11643e387c313021f243a291810736440c4b047c98582028c30486a91fc6336c7ed865d089e15b407090cb0702258234ec0e508e61f2434e85e90be61b8c490896d0f0a3f8c808469d88e603943e49117014624ac159869c8f4f1d143a38fe31fa6404486d892a8d3b0c7c304841f08e6120c30d87730eea1df43708f7f1fa61d34116823123020e6c34e8921090210ac64f80d708d2436c3d34921a1b6248234ec3c7226a0f54399807f05f60084279808d0d3a19fa3e4c3c101ca182420f8473019e45148bb845708b21f242f987b712da1ed416086370f220e6c881895a8f93107c23990f923020e6c3e49117a02218dc3ca8fd30abe19323e4c3c10f961f244b191039a122ca486580690e9e0034105828ea1f31d2439f904aa083410446750efa2ee285a833c3650e5e0f523d1c29b20e517f63d1885920ce120420f85fd228a091423989b3135e321c4e045fda0ce12041e4842b0dc617a40fe91450782035c22f80cd048a17f2483cf8113a91bbe86d829702ba1bba2fec41f08e627044d786c10bfa436a3d1c85920ce120420f91450f460394122890388e6241c4818915190f0e9464390db8c7a42523d1c48101ae117c8a281fd0dc60f042f480e5048a1e8a3d3c7a7123e41540348d088f4710ac64f83c9083e11cc48187a3122a18f482a90950bfb011c18b878b00fa0d5c39f85fd0a0e181430b40ab819a02aa86bc245138542de1d28ef6a16317cc4b75067848a419a857d0730c6e3f2484a46ef8dde09ea851c2bb2131425614b9142a10f3c5c75381791ea9419e88d906701ca270c30390591381419e48b9111122a416620f903188e6407e2f9901f1fff17cc7c0c55f210d3cb602c8d089def157c68b4c238abe0dca594c3b31e5924961cd8b94904f181c5944825904a209c0064859924a2ec44928c231dee2e9c42c8f809def17cc77b842f173d3e0620f847316f625bc8358b9e9def17a42f9853f173d2166611892510b6216485c80971877184c12f8f42984724945d389e301ca24da492c25b12492d8603581d286d33f4c7bf847b083217cc1ea8369008127462af8c9892df0e9417b8f8109212496492896f048a26f24b7c8dd1ffe184c61d86690c6e25bc5098d0f13a2159c77b8b6092df11ec2f98f8b0eea3f4c77b864c924b2494122896e96c30a5c791496f92de3ffc58e903116c2343c61d90ef184540c615985670abe0a5c815cf2305c63c0a810cfe320e52496122892486d30da4326492581ca24440728fff0c26159c2af902112ce343c49282970cd23c8a810cfff0c12) (ReplayFast.packedGroup 6 0x125c17382e30f69125e24c84971ebe378c47680b900ee3642373c7c30dce2b5420c842711e11f0e3048607148d1ed623f9145211e03fc3da850b23311f0625184b30c051ed674091990a12292a31fc73b091218fc39c861b0eea0da458b8967041230ba39dc419084e259a39cc609104d1b9e31e863714a51ac603c84988d3b181c67d44eb86ce114416a80210aae1a7412c856709d6378c7b585f312ca2a3405c81e70d611a7612c86130aaa12b4111869d1bc63c8c7af8e450a1623cc05c817b0d633644356c0751dd91a8e28581e71dc1138627083068aab1554117469d8c2619a2320c427013e186c35880e08c7f18f431b8b6c8beb120411188bc8bdb18f410190de8aef31c483943f987f211b22aac4a509661582228c4510a07337c8718c7488a30d9c2b38481228a0b5430980210aae13ac6f18f230a0602e42288d908a070a5c49144eb8c260d9c334445180ea01dc7768f550b463d7c0ab834b0a0614da1b3c2d50b1e0016002835f88fe405a101c48918d503ce2af8ad4800b2164002802101e6080c470820306ce11443048473010e07f4515809d142e41f404989f7078213ac14d82c713560d7c50684ef86ba0e6c2bc83ed0cb913ae1e0809303fa033c10c828b050e191c0b489170add114604e80a10c12107c2398087142e41f489489f707821f243ca87971efe1cfc35183d7198e141c3fb43f3862e0d5a1b3c24513810d7e228856e8407021c1af86090406027488388d8840713ac304841f08e6021c050910707e618dc04e809303fa0d9c24887910e920a6c15f873f0d46269466380bb0432088412c82030d3a00dc14389910c8e0f0403e91b11a510d9e3f287e3072e0e941cd89ef06ce281a275c3f30c12021c8838473013a27342aa903c87e718240439107013a28621afc35f21ad0d9621590fe86bf181c0438245013a441c4dc40f3943a021c50f8637013a1cec508405b8a1e0fca010c00510b203cc010835f06ca021c072841f08e6028c30481fd0f8a1f044c082c1013a024c4b5907d09d612443c887450e92113c31a86410c7e1aa47f18cdb0e7e080c070865d209623fc02d84ef0af217d47fd44eb8f861f1c487800c86cb216400280f300420d7c04380e5083e18244c084eb078e0b042398489125243e406586430f2a1e6c3c887371efe0d92275c09d12d50e061cd918086bf024c04e808701ca107c239860903fa0d7c16090110c6e1e543c88f7f072e0e941cd901b1286256c3da87b706cf1144006435f8c12021c883896c804303cc002836712e6216400280f306ce0d7c21380a30c12021c62084eb013a309c23b85ed0bea00843ca87971efe1cfc351912507ae331c05d8bdf05ea141c01b913e804302746138477078e310416088b51172033c0518489010e3f6c32e844f0c6a1904101838115b603842bb85790d561ab439c8f7f0dca0fd48928231004219fa1c0c56d00b23e04373870306120e027c0c22d046208040d2828b058e2b6a275c2c1084e028c3048fbf04121dcc22786a91fc6336c070865d061201642b6838187021d4c60e435f81e600141b38087013a3104613860908ee109c85985f50bda0f1c16080a3091222e445a8b650196190c81e87950f2e3dfc020873f0dca0fd4892835d06be331c118802109d63fea6eaccc7017604b41184367810e11ec1b3897520221e547bf809d0c3a406c4b243678c12021c88384270146027461482c120221e5c39f86a30dca331c05d8231025a096454640f3800a03cc072824506ce245248bc04720310d9e072841f08e6122404389170c6e0274486901b06ce1c9c06c902086cf107c2398366921f0e5c1d2839b121d3426034807c95ab1e1c30d436586ca0f5a487c94912c21146034804700f90d9e1e385af20361f441b3872b08a103ce00280f3121e25d40438ad51246033c162809d040e259414589730c6a1cea56ac48901960aec32190970f2a02744b2836912e503ce07980048f2718dc39dc55f0fa103ce079873a8cfb091459145fd86b63422079c087084e11ec04e8245221e443458a405780ae0aec1618ab280af2d9c15b8adc800b03cc2fe8005143a236c50f847b00ae45dc50885f31f7e1dd47e98ffe80af28744e78a1f207a1e5c39f8cc71f7e09642f485f31326284428786e313e100162fe80f310b219f4002897512e640443ca8fd308f645dc7ff8964800b0014067822903fa451445d88b718820b0412c8a9b00ae464c1638dd515b5015e22c81fd05c60a2c8b9820b042e00348c585c50b623ea403381d3004e01f2002c0a300ae001480886370f2e082437285f304b21e4a45fc481117b1b8c7f74793a32645dc1638a8d0eaa2b52002d14522ee1164002422f89b6180a02bc0cf014618248a2917708b2001416090110f2e1b947f9822c800b11ec21380cf04da028c2448609117e22f4614855f078e17cc65390b31f7e005417c80890ee61dd43bd86e10e663f4c326844f089618e431d8005007f08b4118820509e600fa002c0a30536037c145828d0402056c117805709e6001233ec67d12e62d943c98c409e5b3a4c73f817b1c051e4e06582b30146182481e864304121e5c3cd81fd0bd21cfc37286af198e08b411880e10a0e08040828059044e096454d87610eaa143c25184df15b62f7c07f83c103960b8c2ee467d8f26248c4ba847b0cf9)))) (q (q (q (ReplayFast.packedGroup 6 0x15ac2fec3c30cd500fe01f8973000a00fc49a85fd1a1e25946a089748c7317a459445fd807e248c002893512ea32c43ca8fd30bd625ca2f8c35d008117ae23d90da85f30abc1538b2283c7078c56b81eb1465078e0ef81e3152d00fe071803e82bf0abc1558adc81e704340ac4089851e48dc146403f800a2eac0798af50bd600140af8b390c1211ec42a8851013e109c2448d0f173a0f1c2f99107194e02247df82f90ee61b84399855f15aa18e431d803e8bd700140798af505822eb213dc6010dfd057e304847b000a2154428809f084e032c31e82b3052e157c86d91550f0a1e2c2f485f30be217ac35486e10dd61cfc5ce80e1046209ec663809d09da057c371868116f21b1c2878d4a81e700145d5847b084e17f41038bad0c0e18dc07985e90be62e7404e86e7917e089a2fec00517562ce433e87950c7a17f484b8bac8bfb00142fe46af8c7a11ec377467d8c7a11ec3f94659876a3de2327c64320f232c22fec5fd16720abc5b345fd85420aec5d6453181c6248a258c55719090cf6282811c866f129c257852e811f0bcc047430d895e0bc425a82f318b90b9625484b10a61001612d8004845b2c8c15e8adc820b1224065863d06d1016e29b85fc800b0414847800505ca041402d89810c0e25ac20c83c7045a163c30989490a120e9c17b830104b214dc79c83370772258202dc05b08fe0b9c358405b845a423c2c7847f0c26096429b8301067a0ba414d805b0bfa29cc2858ee703c22b341638b49061a2faa2fec50920690cf6847858f04b2109c23f82e300b60cf45398beb0a1605745a48245228a2c0c2b382210582462a19ec33d048a44da02dc42715262f5c61a850b00720e9c303815d0c3e016c5ae808722890c3630383c7013e109c24480cb0c86425c3ca87970f3601041fa86af06b60d7418480e1179e01641dc838e84ef01043ca422d8c26096423f9017211e14dc6168aa117ca0bdc287824506022c9c78082e3188e0b04795416b8c860aec84b87950f2e3dfc1864105800a04144b9415d8c0e190c15d903e820b041417082e705aa0084002864e820b027c12c82d50042001408280cf1536142c1228b210c12331c3b986e11fc605741608755045a196456d82010c6a0b1c145415d800a3102082c09f05ca096430e82d500421224082860702ba061c0b58b57149e0f1c28590cf0c3e0914184877306ce1aa47f186590cba0cf4227856d0ae22d140708b5500b20ed41c9416b8c0e027c12c86430576425c3ca87970f361cfc372861f0a162a3413b824514850576303805702ba2acc52785730a161dfa0aec6070912032c32190970f2a1e5c3cd873f0d5e187c070850b225a01645198a8d00ba01042fe8a82820b0b9430e82d5004205740b5810516cd05ae12c861305c62a742858a9d0b1e156c0f3816a820b19f4065809f04b22a742858245221e2c8c30f87730d521b84070823100b20414351c1cb1f36074a33ec2b30cf905765b382d50042096402b815d05c6163c3098a9d15ba142c0f0855b02d73b9c0b58eec82bb184c54e8add0a1607840ae8eca8d43128c255853082bb2b742c7816b02ca05722d6c55b0b5918fe066821482bb05742ad898a85cb0b942f48cdf0c7d193e2c781f30ace2b6c2ad8f370586310231fcd0f000a22dc45d82e50bd2120482a8007013a17d4122822707ce1b8c10a84a506050b9628182e4822f045c08c80310a090e1606f838489d73c842758eea8883027422044eb82f6390a24bc0d308d911062148fb320d2193a172c09d05c902ee213809f01750dde0bd8e4485cb12048a282e486e30dc4220837685cb0014172436786ce0aec1598b2286cf2d9c1608ae685cb25cc5b28c41084e181c32182bb223900161b384eb092e1a8423f863f019e17cc0028087211e09641108219048a163c2b38cb90aae1b9c88c828b0c8e0b948c586a3058229044868aff074e00e439c46a392da2a5458d8bd90a16331c1d3803900b518fe31f82590be600142ab858f0c26423c29b8221048a1a8c17182e70f911a8e79186a31ebd1b9e309858f0a6e0a6c17186e71ebe14245ec46a38a121a8a39cc05b20011b9e30390730f2e1cfc800861f0a1629aa351c29716851a8624b84eb0be60d9c002861d04b22a342858245162a40ec3b98fe3202230a21a2c3451ee513ae1b380050aae13ac12c82250c2615547b582e705c63bac79a80df1b86163c84780730a6e3d4c2d18f5c8d3f106480d44eb89d60d9c00285570b1e184c34f86691ed51a7e1b3863f800a15562c7856689d708941b34497813a0d9a228c4dd0a8a1582002c08708f6184c04e8259000a1cec24b85f30e1a09144b38b170c12027c617901105821e5c228873f0dca375224bc09d000a021c1228739220e259c6179147162d0b9603c81f3093205a4172828688a31a7c3508fe31efe41cc80d8c2e800b0b54002436788a213ac2aa863f06ce11ec2ab8567048a096423f91450c26423c29b849705ce0b8c37385f30f92085c3b084a301fe3a043518a4c8f9317cc3e4918b05820aec7e747c996362d7c159918a8dcf323c37347c59bc202e46c745778c6e15da3dac96d05ee252a31fc4eb08fe451422880d7018a09141b3847b0c7e17cc5ac8c2f057642ba2aac4eb08fe451422883670c2617a42aa80d7018a09641228223043612b431f85570f82) (ReplayFast.packedGroup 6 0x1b9e48c89330be604143ba861b0c0e24f231cc683070a0914397438581ca012213cc4131a1e0274240842b0dea0e1437380d7018a254448e89090c7a0a5c30480a305661d7431c82788dcf104c215809d0dea0e142408d0f013e035c06280e5169a2c2431e82970c120acc13c8201181208242f486e68fc7159c601855920550e16240809d1a1e1a0c23d804901ca240c30487e300420ea42ab8c57092217a43a383e70e220e123f1c47b125a321c48c46f58856104c34186f50ef60914497477b848a1a0c39746f59a1e11ec02480e50dea0914496472f81ca2e1a37ac3a509221d1c7e982450bd62462258c5e909611a0e34182f901ce122423f8005211e1bd421a824904be125453f888f178a10bc58783b90a1e108c5ff860901461f8c5fa46f581ce001417c80e312ad1a0e17c80e7000a301a31dc41921f50be607382f90d06184c16a86f50c76038c397468384921a0a397c005104e0a643bd894e85f3039c42f88b501ce001437a872f0f3a1be4157885f04a629e414c82f8909b17cc72a4717884633ea37ac717116e218c0738683886a11fc24a8005106e423c12f83c320d61f3442682a705321a0c53d8a7703d222f2341c1e505be1a0c37a85f30e7e22e45de484d9616213458381e905420a5445ec5f30d0522e621190c2916f1c5c43180e7116b097c0028a7916122214153829903ca0b7c37a873f085e2fe420c85f32095218e1248716904f17a42f98cdf104d1c5e42f80e305aa1c5c4ac485f81c6039c42ac00512a103460d18160814b03440524853a43e05a2428c2ab154d21360028ae28ffb0bd428387fc906f11fc2a94827800a253a3fbc47f22891aa61b686a90c991fce1cc90c68d3f11e434f477b88f237ba30cc5f30c3211e421187750ef63dfc7c7869f0676021c01b80c28fc70c2c1e390ce8d071a0c30c47cd8f9a2f042878a7a8f9b142c2848a668f9311d43c9c41f22291cee0f485b48bfb0f042ee403f858247ea002c049007e001423f8435092a439c30985fc8e5b0bdc20c847707a914fe270915a885f21cc17790b885f3079416f40998c12455202dc313076a127a024c03f00b61cb402487cd012e026461d40498e5a184c002866d007e1204636906b085e14fc24080970492343c02490a705f20b347c18f07106e0a5445b405b8e5a026430980050cda00fc18f906b0e76309c61c830104be016a396c005007e214c42b872d0f910266002803f0f261f8c04c87cd012e0f0456847cd97be2f846a08bd08133001401f86130cda1e4c3f1848118da41ac217853f01321204027875b04be092468780490a2e17d485382f9059a04747c18e291af2398c09287cc8fc7214c42b87c996f2013c21c87b5812e3f823c9c613000a19b401f831f0e5a41ac39d8c41184e097c15782f706022a6c79781e51dae07dc12482d08e771cec15790730c6e1e547e9877f88f60a648a1473b863e30a417b830105323c3a396c31f17562eb423d860720d6097c5ce8a5d0be60bdc287841921b11c560f48d028c9f0e9c819403f800a00fc38b816b0c26423c4a4877f0bd2193c4bc8cdf12d60bdc2b3866b0602156c7a3464f8e2e05ac3778613130218ec157896b0e2a193c4944715a11e2524309863b12d60bdc23b847f078612541fb89810846033c06b808707ae1c9c3968fe30e2a425c225863506de1cec1cc860112c1193e23b83c713020abc23f8489019632c4327879d06ba1be44b0860111fe0a4c0ed82de8eff1c5c0b5908f1292108c30989810c76181c4b5847705ee328a146c28d0eab153c1b14717a11e1c5a397c2af20e51c5e377816b0882157c23d8717055e18dc83987951fa60a643294717997211ec3da896d053217cc2efccf70bbd1bde3c6871706e51bbe0b5908f125a108c49d847b0c2624f431d893305ee17cc1ea872b0f163ffa367c6cf0ded1a76218831307620d42230c2f11f5505ae071816a88871c447e990a8870b0bd41b8416ba11e0e142c7816b019e11fc30980d70ab619ac2b38f23093201e4776817b044239121c2c16b019e11fc06b80871a1e0e145bf8b810f262dda1c2cd0f08fe033c06b808701261cbc04f842709120e145dc8bb11746181c1e183c708ee449424a872707ee1ccc39d830b0c021bba1c2c489013e343c23f80cf01ae021c22180930e5e31bc213869d0be60e141e1884f08c2003439d81f70c02019c03e8363004e15f42a781ce8e77033c23f848b0e731c840444443884e1cec39c844b0886157c31b8ba505ee1a7c84083748e5f109c31a875516fe2ddc2f9872e8eab119c31a809f084e122439d838510ca21845dc8ba3001a181c1e38477224a0fac393900b0ddd0e1604f842708f6157c2f9884f109a2e94006860707d61bbc1ae830b07320dcc3878719070a336a39dc4270e5e1ce65dc8ba30c0e0f6a397c47b0abe2b5435a860717491bbe5cc8b910f262e6a375c3b1062610c487e416b81c605aa300c06b1cf50ef62c185d682d70ef459f886310be423c5bf850317462ee417b8477078e032c04f84270912181c0b543eb877245621dec3bd084e423c1f586008d3b2ecc5cf869d16f5180659b8b410d3a2cc21f5c5eb052e1e143c68fe30e5e18042f983eb1749180623d8ca1174a404c5c043bd98ea337c300842908fe184c1de83028d530bd42f48c828d0305bc711463ba306)) (q (ReplayFast.packedGroup 6 0x29fc53d8a7d14ee1ca45404a8d883e461a541c3b51a1129ce20f85091f823f1430b436f85ee0dba070c0cb01460acc0704a6b89023432529c54d01fd0e1e38c8fe3070d292e00f81910211291e013813b00a50c76282831c8463182c1184389890a11cc864438787120e1c1f890a094870f0c8484a418a9e05a2519cb410ae22cea3bcc4370ef126e620a91329173105445c498b882e335a211c42321a125d6243908a92db11dc85643db884a0f6a4b5c4231aa91ffe02687fe8f1f121c3c7496787323f324a1c47b19352496145828f03820b42491c6370ca5197632e83f11959248631b865a922f149c1a941138596044c7ec490f82f638e227ec4fd0c2124361ff824292070adc57048f3858641ca1e5c3cb21e523c67908e9102e63b0a45ec4751f8522e623883d484f318f42ac82788227044c0e940ab812602aa45bc5f30c2d22d625f83591ff9223e18c875290c70c4c30c45178a2e0d4a2d6c50b0b59217e85e91a290a3360471981251cc9209e0f8901887b340541ec48199eee0382277c47309dd1ff61d489248fc7142c81d47b585862afa3c5c0e512591dee42c8b888ebb033c63740bb810e02ea2d6c1e70b5900fe01f91d715f91d6e17b8964821f043c01a472f854e214237ac3fb071d1bc637886c68ddf001453c46e78c0e40fa052c00512b1024604880a48dc3001449f46418a5619c231cc1292381186e7fa86e28bdb01448144385808e02b47d140d981f603e4143409b81c62512024c0d90d06012449d8639086a186c5d885ed16fe14241c28afb0c12028c04d8ba308320f1c3098489219e0c2c5cc83b920d918e634180490c362ec42f68b7f070a2bec04d8ba301b224ec5d584711f821d2439f88b90c71186e3418049070a2bec04d8ba308320f1c06c893b0bda2dfc30d863984be298a30dc6090146122445c850f0ee6433c370830906160dfc5cc8ac50c3301ac2c187528bdb03643418049127610e4027886110ca1ed21c2c0d90d060124124893a81533e3c3a5409b81b21a0c024893b10c210ba024c0d90d061224024809b070a24bc5c28435078e17cc20c908f16e6110c5c4850901522bbc05186090c2e1dcc399830b170612c61dc904481532e2428484350152411421a8397077218645c14443886a0f0c82243e386160e6419c409b809203643418385125e15ac1df8b7307722e0c185842307862e24284839708fa10a404d8cea870b0124247800486ff028c15e902481b31a0c06c80e5175602c43778b8c81b31a0c072838507c617cc23c80d906fe01242138005211e2dcc2848559171e18dc3038ef2870b01242b583b9077e0e5c23e84290d06039406c837f084e00145b98b830a120c2c04e8cea86ff00145c44369884e182486740d98d06039402483c30ad60f8c2f98427013e12241c286370c0e110c839865701b2186c2b68479078e1dcc3ba87330e6a0da4184835b06fe0e345c14443884e1e5c39f90fa87c700145c2438582d62e3a082c2b7158d0166072892e80930164341810500922e1a082c10500b3096c02c430f8f2e1cfc30b410580b2041468780cf08ea107c3418489012e097c8a280a508ae1164637830f04920e145778849170a1824051904b0ede3ebc1e38793194e1dcc061873308720c845b9438588ea107c309838512de3bdc1cb839b07c62b447a143e396ea2114006876f00d20c6c8d78f4c870b213c579876f1f5e1824061879308720e945bb430f812e033c8a2845918de029412f8475083e17cc1248b85109e296c579876f1f5e030c21c8b77074a444c45c410580b21a0c1878475083e0e142f98105166618f414b86510f161cfc825824915dd04162f9809708ea107c2af896f020a345c59883970872013c64683510ffa0d5a1c2c09708ea107c59b8b8521b61e343c5874d0e7e12441d483a510b22ddc3ad8507049240ec579430fa00e17a42178249105a206431e875c804311d420f80210aae0ea424884430e8d09ee8398fc70d3d09e614b8652820b107c23d83c70be604143a387810abe436c2f690670f190166341805904f2343c30e827b125e253c12285f312121824478427b84f2343c30e80590d0611ec024827b004209141d485571a2e22da13dc47b1a1e187449985f3127a181c31b885e84f3016413d895104f2016413d8827013a1bfc2f4891d0dea254213dc05904f21a0c23d8049083e09ec01083a90aae124468b87470e223f4c490809d09621bfa13dc049083e1b9c48c8049013a1bfc2f4829720ae24f202cc68300b2343c1c2872f01ca2fe42f98245111e2c2202cc279070a1dec072805910c50316230830e80b31dec341809d0902327c37f827b07c617a45c380d7060603145848b4d110a18241598f83052e190402387e300b20f040fe807c84f3104c13c8639116a22f4484894f0c1217cc478c61b0ee63f8c8088958917b1a0c13c8639116a104c23d8049116e22f401083a90aae345a45ec5f308f624143048ca70f260dac56a8637127922de0248683126624340108609075212443a4873f0c3e142c12c88f08ebb182414b875c916b18e413c838501ca2c245fc85f3111f3efc3b98fe320223022431cb09169a2fe431e84790be60a5c8248fbe8c7309e420986830c72091449e8935125e24cc303903090bf329c3c9836b15a9209e4a7891d0be61bd614b905712b1) (ReplayFast.packedGroup 6 0x3f4c8214203882a25ba020c041054209dc3e588c101ca1fe2020c20300821f64150820300821eac13b80e510ad0106005800900820fa412886c087d301041f4869308421ecc15a860b0c861f7c1cd84730f211a4e02082770fcd01061f482770f6609443d280e50081038623d88ba8083221c44c835d0c16027c15d80cb0c8612141e3841b00821aac3ca8693227203823d2c27701ca208a1f4c2a104a21e943cf82a104ee1ee432187b301961f1c23a90110f2a1e6c3a687b1090a0d741c083e90e090a8613b82030f66099c432884910ae0bbc439884f082a0f1c31e838901961f6213bc20304ee3f443ec427784061ecc13b8fd106ba032c242886505421c6c521885b211e21143c48868854318f41778041053b31d4427427784062e7c4244203912a080c3e382770406226c245843b105109de101889b053a032c15088950f6608a43e3889106ba121417790e710e61984454889f119a09dc4254203913622543d982030f620a5423d8a430f762d0c3e5420391361ecc1018295091610ec17790e710e619844108911105611e45a1881c8407226c245843b053a0b5413687b304060b3457f90e70cc20a5415084b5094e15642b18f02840718f4065848506ba11ec45183c70082080c3ca87851986250c8738661118d228e14a82ef21ce1984439847b115a2d0c451489b853a226c44a87b30f722f3c460835d01961214177864310e6228402087951176330c62d4bcf9136221a57fca431111227e321863d11990a7644d87e7112a1e7c57f800b0012122c21d86c1053a09b42b782950fd60b543d984b5095e1fe42c282cd0ae23c1244dc26311352276151881e91372254073879e91330f9445048958f6621b414a889501c603a43f38a430fd61f7c44bc47b1685225607187f891030f04532486d81c61fd2425d03d1222207e32185710cb51f860748a2c8797122c23f80cf07951ece40f87b3179e212c07187e0903f227c3f08bd7112e0bbc44d881f15a221cc1cb8895211e0f0c436888111320bdc44e90110aae25b43ca4bd9819e0b3244dcbcf0fc22f5c44b848b0876012444d4bd7979e212c07387e0979f1f8412d87b3179e039444b4bd184b21d825e7c25d1136123c0028880973f290c06e4b778a8e46c22bacb9b0aea2b1a0d9c1b31f2d0056262833100292db620d855708f60d741ce830b06730bdc841836d0e261c2c05c83388ee30c2c17b87708e6b12141ae873521a522de20b8509116d2d9e2428b5f87320c2c1e3847705ee41d43494b5d8ae22b8a5acc7990e3e1fca5abc30b074215c48ba909c92cf11dc4b34b55878615aa5a4cad107862c725a1c39d0aae18dc491857115c61e1204cc4190be6026218ecf9906391bf6307841085231bf414840af8012002c0578fb48337393c6d4819b1ce12d0611c91f4934707d44d14b3b8766432a4b3c2f712cd1b2e23f849885ff066c00f8d4b00be1a64362416180aa068c1be86cb02c1005600a82fe9663049c276801f23712ca603f92168817102c3194b27896615a2592cc1505f22812393c72713152c8e2bc907e961717cc303911e95ef011c00643f5813e0fd2393c7270e321fca329d0510ca50a0e141909a937b1994830491192222c9a37fc09d0dfd1526219866a86c715241b1491196462c945858af7137a038c131891096472c2c57b82f913792c7633590e696172c8c48889bd1616039458e4b0b9fa22c9424789bd000a2c2a591c9bd1616099c5918b1d1fa200145924b23964a123c07388591615214615c85790c86197a288c5111bda04b4428451181fa04cc4284109821246dc2884b1b963636ea590cdc11b720cc46924b1b9a420cc46da4b179d320cc46a74b15866238aa376c4790be61bb2587c2f706e1267646287eb05f2230a397c47b18450a9639782a5135e0a7c4ce42a5853a0a944cf47cd8f9a093c605850d17851cbe150872e960741ac1804aa981ee03e40e74aa7955e26841598aa884eb09d40cc822b154d2bfe33090e695fb2bf47b78f110b223c4a57ecf151e36167478f4ab595fa2ba455a8e7095fb381c70f81731bed2b8e38c8fe3151e0fc432b4ae18abe375a56ec14114712b6e20e83a50bd62b5e7be918095ab00cc08d4ad1886a4112566cf231c4605dc7494389873646041c48744954b05a416380fe954706f427d8f96953b0dac19782fc950f164c1be83ac94fb0ffc11e8a5094e312ac2994a519f4204740188410948b479407649978b9a19c21a6c631069a14da365c0610d321b2a400c4c901d9093e12788f710022984071899690070b0485a4801932e2a8c5228a9908fe405c54f908f14e2200c4008a7d074e155c54e84691f060fac543835d14a211045484a9d81ae021c04e8a9105ee262c8408370948b093c47b80e5132d093e5668a99132e039c5308a9d049e291254ecacd1532265c5518aa5153a2a4420a83c708ea18dc30582c10f1e1e441848397153a29f41d28a71009e10e424f465d9fc61c642b8838701be1972528c2f708f20f1c841836d010e1c3c8a2820314a12b3623f8997086a12541cb8aa31f1a0ee41e18a7d14e22a1c54f847b06ba155c54e8a91078e0bdc1b6870f0406154c5284ab38786199c24d4aa18b0617621b7c71106dd2a7640088032171023603f808c952b04940978e58952735bc1988f0e94ff16642cf8f688e53))) (q (q (ReplayFast.packedGroup 6 0x104241883901b60a7430982ef0972129c0728c590f5221cc64a88350c063dac7a383d31bc5120e06e829c889317cc66943cb8e3a1e5c5ab40a18c12028439942a18c4221ba14ec7f900821f5c06d829d0542002c00483cb0d82096c3ec87f505521f9c20f8b0b1a1e3e421e5c2490543036c14e80410fae1ecc00580090fce1e7c3fa82a10d8222241e5888322890f2e23a841f09221d147f18207203a1e8c3fc42a188ea107c44484910e921cfc1778f8b1f7e1f942f48310853b01043eb80db18ee11fc3f291450fea106404387f90c0e441206dc2a101b63f44020829d0fae0a8406d84330f661f6452187eb0ff215c41e586350fea41141cb87df15c61e143bf429d88920a7443480db1fa20a8214ec0db08fe112406d82a10f66120c32b866110ca216c245829d08763e3440d88451006212214ec2ef053a1eac847884516da212232bc2a120c2036a241c2a1137a036a224c6570542036c224848b0876120a32dc0e30f51195e32b82a101b6122c224843b01c6290c3dd465781b60a84224848b0876195c06d82a108661ecc1579045072e15c431b865b0f321da439d44498542036c3d9800b00121124521882510560abc2b888290c6e196c3ca8fd30efe2072224c0db054201043d9844910860a9c219847f092a3e241df883b106242d441944498892195c06d88cd05421ecc1e590e715a218d433083971fb623143cc85710ed21c54448465781c61f1a224c0db089220dc241c0e30f95112606d883719861e643b482a101b610cc3d9847f01c63e2424a87bb072e0fc62b8873a81b70a8406d83f104ba215a1f8c0db05421f9c07182630f710e0e3d08811155a202219dc39b08e60fbc1f88491217a2a3a06dc2a101b60cec1c180e501ce11221c1c2a101b60cec1c180e710b6039413387ba87071ecc1cd833b05de0e0c07280e70f5621a4439865d109e1d143c0438781ca1eda1c1c33b070603941c343838f660e04072867c86771fac3d987df0ff20e043fa40db854201043d9888118a20e0c06d87df0fae1fe42bc87cf11021f7419d87d90cc6268a19dc47306ba0bbc074879f234621cc3a3836f0fc9036e3d9804105422204628838301ca039c19d80db04a2095c3d540db81ce039406d838710d1036e44080e501ce120c224857901b5120e3f788448893212413387b081b7107418584850906198c3df87450e32327406d844913462012224cfe30c163f6c22487328907107407380e5090a0bbc3d5881b10e6028c3058b5f109d0e0e440865705de03940738383108a21243d5835d08e6120a1c1c0e5070e0e0c3f7c2670f590e1e13387ca87071efc3a287191fc60e1c1c180df0896196a3dfc41d23024684448467d84ce1f1a32bc8810fbe1f74239885f0fe5120e3f988730e360dbc427433b86761ea2210c47306ba0fb457186570e8a0fbc248438990160bdc404438188e60d7431b919c8677099c41743398a1a0cea150c2a1067222cc3f78ad10786037458e433985421fbc073825b10b90a863d982a111661efc07287ee85431efc446835d211e232463b887b2242229c2af830b0732109419c4041870201043f7838100820a8445988c90f6628dc065863d05de21cc45383c7082a0e2444642a180820e0424184210541120e1af82a0884303743f74381854222541af83811136120a1c0c41f0842120c3d980e50f8e1ec41c0867d0e8d225644c8895008219a244cc8950906226444dc005110d226644a87b30906108462980cb083e316407287c70c7a1ec42ab8d110711225624180dd05411e9645685f3119918862f9887c89070a843d982ef0c421e9443987e50832120a444c39b0fbd220e043809d0b5e1f923d2c6210f3e109c15087b309071fd43ef847b06be1f9c1c084830e8d1a4e7448e7702f637ea310c0410c4231dc3d984b5097212bc25387eb0fca1fd430185f318e61f7419b85090b0a1fe42b88f608c431ecc3f387eb083e1fe43218571213a1e6c3a683810fbd108612d82a180820a8434984210f4a18843d98c731106221c1ce88c1196215c43cc87690e29220e63988ae8c43108420f82a10f4a1a4c02087b30c42220c44a83810746222244ac41f23022262310c25f0c411e96210869305421ecc3d28aad083e226a3d2c69305421e948478a2d0f71212e21591788f4b2ab434942778be609da210c04105421e9445987b30d26225421088a710962ab4461484b91660e8c42547a5a11e1a4e15080410f4a1a4a44dc8830702226607487b091071d147f18cb11105212e3c087451fc6227446543c5878a3d3a1b4c0a106d11e9624787a50082212c3f588c3000a2222425c2a100821ecc425887b119622743cc871f0f122232425c7b300921f743fc83a10e0e1f7a3d2c2a100821e941e1884b15a215ac44c87bf01c61fba44cc0490fca1fd417687f89097223402487de8f4b0a8402086938f661a4c43d8871083e21fc658879b0e9a0e0443546938d261e943d982a10082212c328489581d21efa441c0e90f95212e07480e70f3e41ec177887300921f923d2c7b30d260a8402087a490433a4c76281731e451e961cf82ef111a1e943a2878101d2220c43987b08f4b3f8c6588b248d57039c3ef4311813a0c42349c041116601243f3465181ce1fba150c04105422172210c42b193d0fa62f9884e854301243ec42778ca2) (ReplayFast.packedGroup 6 0x21be1858399199d217e6d48ff11ce10ce61d08338909713fc31784108b4f155c2d348438eae1d0202dc439009e016a402c3a9074a2f4a3d3c3bb0f4d1b9e2af855b185919f60358d7703a119962338469051510d645688ab0019108e0ed867c84a73ea434041eb872a008203dc25313f6096c03d81eb17f1094e5c2825313f507ae072894e80f727ec0f58b8500f6253c21a8ab318022fec3328bfd00f6253c303908f15a22ef41dc850908462fb2332c1eb1fa22e1203dc1eb170a01ec7e88bfc80f7201453b81eb170a19948318bbd0072184c287835f08fe14dc373849900f63632373c66520c62ef44028a770a1e184c5fd853703ce3b9a332c80514ee07ac5c28bff0cca199c6008bfd17f618dc213850b0dce0b041228b06900b07ac12c8b8487e3013c402425383d6039c5fc41eb83d62fec3418a4317f907ae60081eb160e038c4a78bff15a2330c1cb83b90f322fb43b483f083d72ffc421894f13f6039c17c8bf917fa290c5688253211e2fec1cb83b914ee2ef45f681eb0a1a15c432e90369087038c4fd427f8eaa09fa18ec31d0a0a1842211c42307952106002899490770b0c02e8b22888f401422390aa8d5315c431b847b0aae0d74571870f0f0a1aa240fc2bb103d0ce621280390671120e2418a0c8aff15fc4474839a0a634ba417cd6f1c4604cc78e482b88b60a3a349c693105e05d4415482f905e386a1b0c04f087241942178360906f096408146b7825606460c886d30d6d20d600e84ed22a520ce6ac81751a8d20c674781971b4917c617985f0905f1a4c0b88e0c90573a240b78eba8d033cb441586811d8920ae89581711c2920a617882f3071a0082413cab5104e20a40b8817f1bfd20a670881791be9209e55a8ae90302369a412c14f1a4d1a9e10586a6903b0bc417980210776205a1b3c3671376273c15a8a1e902f205c1c6440b87f6102a40bc45d0b0629041c74815802e134452248138bb213d42ee480f9bca379c0b88de8901b2034726816f1c9d20360bd81751c95058629e81608be30bc44078020836f160c01081b680af203402b89a70572287a242c4850be120460c88e4c901f0eec1c7480d80ae273a405c3a7161d202620f8490900f0d741d143cd841a0f322a4c4950a921262402c43920b520062f488bc8feb429481385a48cfb07a40f28a34856311e431b86070be6412431d42a5854a19f43fa82b1057a27123fac9031361077e0ef82de8d7f0edc848465380761afc8e0442d885a1042227c43706a11136226844f0ca60dca30eccc90c3a105420d89708c670ea456b8cd0821313b426481088bf710b41f085fb0c650f8626b84d507c11fbe20f841518611fae1dc831c8f9f007c276819102111f2e26f91648f7f0ee487647bb8bae19ba3dbca3f15160b044c747b3990204c466e47a182561ada378c54109b6158a35dc13b23d5115622a8c7908cb088423246b789da292a31cc4c9024e13b4289446588ca42fa2bdc1930c7113c635b880088ab13c42bd845507ee01e424a44f1997a1ecc3dd8c4f00221e8437884cf0af603b435d868f0f6e32cc0388c61003601e4278803c8f7701d42bd47b38af61eec3d98cb28f7732f43d0857b0f6f18b44cb47b3826601d462747a3824a29123d0c57b05ce32f2378ccbb08ca1154853457b994a05ec65444f1866632ba1fcc3f9191605e463c43f9830205d465a43ad87ee0fe217ec12509e10a2617e828907590e261b5838889e313c48e486f10af51cee1be91c90d8a1a6403047238cea2e3a38ac3c9120d1b06043898a8ceb2c946094281863e439213fc28104fd0e26265832f0cea1c8c543438380421b041dd8389101e0e0c38a472d88ea1cea1c1c81700420bc4179838d0ada0e244078383102a11d439688130e77107c89d909e8e5b1b0440b88150712203c1c187cf14ca20248d087451fc64044128880487070e2440786c10f9e163c0728383074a202a30bc5f30e590e2601082f105e61b041db838d0ada205c25390910ad6204c40a880d0c0e427c20c85f308f21e543cb8f7f0e7e0f5430b85070dd60e22360c5f5101e1b0438ac80701ce1f3a383c3311b051b0640787cf01ca096c3d0440f881e29f233ec2a5154d0f1623c83c48997132c54e465b808e2a0a101c4730405038623980e08caf071c5a04621828a4862186c30d004117d66318020837b06f47cb84ab2361044e55481128b5f0eac4b543d988320f622c5c47b1ffd120e1ce8706878b106465343a388ee420a1c3c05122e10cde0228826853b02742fa41c989020c1a0e2c6dd22d6439206ec1c92365036e06d80dd1c1a04ac71940dd824e048c76c40db9cca394c0988dec808307142c540218746010468780db053a0cdc12d80dd004228f42f98386804328f416a802101ca1ec219bc0dd053a226c06d40dd853a0d7c06e4041853a036c02083370746184c1e286671072039412d87a8878b037433443a3853a012406d433780820e8c19b829d107220bc873865a8747010419b882f01ce0a7219bc33700820e8c41c829d078a20c455680e50f510f1606d8041074620e420f829d05de03943d4884110e611d441990b110690e8e1af8337853a037406d804110760e8c41885090f660e84309833707890e8e2418087008220ec06d86130f660bbc25c84a720c620e41d1884120ee16bc42588348907)) (q (ReplayFast.packedGroup 6 0x3c3c2508f93042e0884175801303663a4c77a8dd91b6603c402a807f002a006c87b41df829603d46b78f2303be01e41a982ef1af610ac1f9905483bf01e40388f171b66006c118403f869a35bc01f8ec503be048409a8d271e39077e7628d6f1e4620844128f1d0b3e130c266831f0bfa077c1a9829d853a35ea0efcec500e636cc2f58f250e9e070c78382e905b6077a2f5d1cf032e1d6439e868f0db2000407481ec899b3c8c78e84c31d8a167c4108d6f1b0a3c3c5498013106a397c7c385d51782157c5f242319b0a08c478780132356132a203c01d1f7a15ea1a6c34d06ff388c762817d1e450d367118d6f1e4633bc67981771d260d34090882f024a397c27d81a90c4205943908119046e40721a6cf231c4605dc7498d6f080e0dfc18f81771d2632fc79284cd00220e5c0388db31ef2006c1be803d0d121a443ab87250e7a4724543834d1cbe157c78e81411511101e1bf8cbf1e4a03e479183970b2608c441484071e1e0c0c1808f730946174c0b48a6f066e4152203c2311e4a3c8c2c9836b14ce07ec5e0437f80f23c5a1a6c59123990b1639e91cf1e4908c6199832f1e3a3dcc78740578c4a294201fc03f19de33cc02b847f21ce400c8478cc5093201e42b38ec5069a28f416d8f0704fe20820fac36b1e1d077e2b3896f1e45057e37088d480af00fc51a82c50462077c0af837f04c60f940fb81f500ad0dfe0fb8ec503ca09844c9423183be27841258bad170e2bd45d588c32021077e0af81f71d8a077c11882cb05b63c1a118c15f03ee077c1bf80cf080e1e7438280a30c1622540248fdd009a22cc60288b1184a3d041188c1b17ba105c5b34407943e286c4478d0f14221bb450e437f9d8a17ac341840683bf1bbc4f0415f9156092c0af405781c6015a0afc8ab02be092444a415f82be269c4f088ab03be092c50d41df83be264c0fd81db1d89077e50f86070536077c3798fe320e22872162c03f146a464c162894504ba464c16289a30f3a0964382829b05a6343c1bf800500f6240c603437f8c162b6461e837f0dd240424a2c29b13fa287c50e89bb2182230e3ca8fd30abe248a455c2d102bd078e2af809883c3078c52e8ba703c22afa3dacb87173a0bdc5bc415f9e0e22ac0af87b5175922ae0af89e08f9b2a4c78e475b81560032241cbbf17920e9c5f7405786021d6c787403f8906015c01f46e18dc2251a3adc9510eb625123cecc09000a30fa382cb09000a2c7a377cb87000a2ea201fd0030dde092c455803f13c11be601380528ddf1bbc024843f116222cc85c823113960c0478746ef93c2287c50d89cf11560a8c65886071e0e1e5c3ce873f0df21bbc76282391cbe092446d8fcb0256091c4c946ef83ae0b7a2f5cba903ca093a203c9e103ca264a118c3c106c1015e12e805683eb149c1e085fd0bb61de484640578906400c24180570bd6230c0fa8ced19e20ba416486ef1812096460290a30f2e1b941648b0905363b1412d87cd013e29e4203812b04611bbe0658005187e2c7c61e8643207a11ec3ca870506b60d743d38c1a8bd7286c50f89fd139e120c02b81f505d20a6c84c87951fa617ac50e42d38dde093a02bc0571e0e091416949cb980a309417b8bdc807f0b3401f8f06910728044418a14911322244e64939925e001449c48c3969a00145b14895809210fa3e6c951000a25c2241c48321ce28d2358c9f705ee285a241ca350d62460c8318a3f1496438466284330f9a22542418a1314420ac45114895912a2862241c4831396230a241c9f713aa120c51348c388f6225c46186ed140d1f3650287cd1402280c376807a9497012407190632306438418084331e1e251c4aa82f712d128fe8318a3da3060c0451e8f0f0092207a51ed0632306438418084331e1e2df45c582f71741248e23d89229397225c15189ca8f9b1c8c3e689c90546276a51bc2bb055e2cfa3e6c2af05762cca358ca35069b1ac4762825920c611fc8708fd109320d3478e85390f9a00141278135026204ac6b78e23148e397a358c47f0d6128d62b38f23137b26f461c855b180d09d67578efd1e6a09d47364a338ab2157c6074895912a28a2324c54d0c9109de303863704ed28b65da804913cd207e8fe89da890b190c2428795103d27ee59b8b3d0be62cfa4dec5590abe300a4d8c1291be5265e2528b26932b26544bc855f12a526562ac855b12ad162e2c5904f0c2d25be4b785590ab62e324b7cbb10abe2e224b5cb7b05ee2e224a7c4570721250e4a185730ae22aea4a1cb950af22b02223ca3316690e861d084250c16111a451c2b90f451aa61ce86a8888f15c4185844687df0fbc4518784912b28ac5128a05109a27e20afc15f112a287a483c50f17b510861cd84208713004c1c4490388322c2a207c403081d0f3632283cc8de316c437844cb8026132a1b7c47706dd026623c80988143109c05042ff80aa0bfa465c4c91661144601b8510918f11841ab48c3945228045a18a0a915b0d7445641eb85e20bcc0f548af80420eec41448ad8732424a455c2cd23c23c1a453c2a7165d113e189844e84d309a454d44ff89fe10423d1c57916b246a2267c4cf0f45228e7f19070913f00848b1489d85460abc4e94899874a40ca44ac2ad055e269a447c2a9055e26ea32ac527086e1952444c9c705ee2722282c4110a0a2b52441c2f713e9) (ReplayFast.packedGroup 6 0x3d6a5a0c5990b463d42598c1791b290f4e7698dd107a63b920ccc1d91c1237d40cc8de683a3227c0e84b2f82ca209a2bbc2c30aed2c8e26c8d1c92ef2c8c4bb45a5873a15d42b887670b49227e035889e954b03944aa4a9b954a303250fcaab22ad248e2868be68c6731240028c1487df248c1f786329353167475e43f380960fca15fc9a9057e28a2116c22d057e0b044d3422d845a287a187c6070be60c3c839479d8f3a287a54ac47308e201ea4d8c85913fd25c65b189cf000a2d3247cc9991536039447c42739df209cc74b48db92e2236c54a89b0889310642244b278c0e441a052c0a512fd127e218849e92e3236c69c81231a89236e6b18a951c2921564b8885511b52c9650e8c07000a30f2169c2d313252c8e42c8952961f181c31b85f30f0e18ea546c0a305823fe4808484b8a82161241ac4390a6d204625784b50b0e20a2407c50f15191dae2c88edc889f0ed4227467d87821762327c107057e3942306c1f70cf915d61ce8b5c8907163c2ba4057828a015a226c4170c9d103e1cc876a8463120c408410f826a08c2056c0ad021d1026204840e83d71834425411383d6044a222c12d10690d865b8836085fb111422642918c8e0a420d2c1a505f92036406880e8f9f04ac3e74b0b8c8e43a2583c0e313f92bfe010800c95d318647a0831b00a52b9e0738ad695c703a407289e885730a8c15c467d8b0619f43d3477b8ef62eba56cc25715cd2b5e07488d095ab039c4ea4ab581ce288a559cdd31daa0f4c7754aad83ba079c5174aa9882a478a47fc8ff056e2382553c0e911c12a9617b8be48ed70bdc23b876a953b0bdc4964967882e259a1bac55f06e91dae185876a952f02e41f14a93876e1b2a465c47911952a2e1dc8f3a95072a0c4be4a3d947a25da544c5590abe27fa543c601059d238e0718954890b032c24240a5814a238a541c8e1000a255a530ca610092262253ec0b91ac1228e32188a285730aec15c89a09187230c5db49438946459a2bac9430ae929e65c5804913b528de51b8bb894ef279c1608afa946f28dc4f34a6792320aec46948df91be29964bf82bb124d29562f9807a9497038c4e949cb939625da51fc0e31449248e2ab892285530aa415789c0947b038c5104a3580d60ee444749cb91ba00144a9494594460014606493986161e3a47ad00d1ee1232e23d807a918727a40028b8e916324e446948ab99f22732447c88f0725225631b82c30f45223e1c883fb08ae125242fccb7158520c64ee89e90af226823adc56b060109de20c82768dcf006c0b0423d8dce1d6a0d9c23d036520be0748a548ddf1bbc1d2839b16e920465e58bdb18060e6460c475b9e2235a41988f0889a723d454b44839776120a0c7c4d31f3d06260c4818f1d0904266b38f0b06663c2200fc01f02111c162a3922a8de707dc7d446ef96f20e645c9418d831a217a1a6c34d1c0e35640998ebc8da7064c369857a899b014c012c0250051066e266819a8ddb38840bb8e8e8dcf1b9c78583331acd1ba61cd8a688dcf0cb41978d6a8c43188478c46e19a5e35b40bb8d488bfb17f478946db9d0a385c0bb8f028db3046425087608d7302746bd45eb8bd63972310ce1d02ee3a2a30dcd9902ee3692216c3c9085917f674481771c3517ae6f481771c99178e373807a8bc3083414544cd899a36940c48da2899b062c40844c3954a0ba2230c33113350446088875a80af13ec3188056831b20c40c6818b1b610dfe0be8f18869b0d3469781351c390d36098812f1ad50b160dd862081db1ae40764231866208c211fc31f065e3dcc78640f181f20d645294015802a08fc03a80f0847f03c411f814d020506462d18190847f3b140788e2300ee3c5c0378db3047e0c7c1a68fb71e3a168c162434d80a201bc6d98f171c463b147928f790b360df40fa8f1d0bb604c4542423f81e201bc6d980771e2e388c76290e51e1e08fc7db8f1d0b460cb4162c6811f523e1c0c388cb1cbd08fe0fa85db0acd03c6078823f0292040a11fc0f11ade388c008823f1e2e0b1478e882f066613240388db300360bae68c803c858b178c078423f80f203c6078823f104a0b141a98ccd0ace15042ed42c5847e3c5c6b788251e3a0ccc76285a3020604846c28f0f0026131c41a81391cbd08fe081812109be3b140398db3104a3c7411f8f25058a36141e08566858b35bc7878a93046108fe2d98f9e8463004c26381df933645448e740f19d8a35bc6778cf31c46004409780f11e2e07d478e85a30666132441a8e5f01ee077c1a982ef0dba13740e281c9081a0c5418b84611f063fd430d8f95010a178425f41df83ea3c746b78e23002203c478b83331d8a04bc26485a3106a397c87281df1b662ddc34041f589a61b6c34040f19ade3b14711812f002201cc6d980f11e3a13240ef84dd21ca0c7c1e0899b1f3e0b1434841df9c4613246b78ec5025e0044549899b0d121a4434087570e7a1e848e78e5f1f0e3c92078c4d30b8215942a38680802b005403a80f0836708fc20840f1802a3c8c6798ec506fe03d4078812100ee484c78e85dd0256397c0138761044232542508217001a3e0c207808481e33b1479180771e2e16849098f1d0bba03c40288f6503ea29ea078cd851e1e0dac69e403f8a0206fc7dd40159ade0d3401f814b1e3a077c090812d0dbe3d943b08e5f1e4e))))) (q (q (q (q (ReplayFast.packedGroup 6 0x17cc31b82450412244221dc0051426162c5124435a11e123c5f18bc1000a27ca13bc2770a060d7c7e8908f0602159c21a848f04b2210453d4277a11e3f441af81210a6e140c180848f0ace10d4287894504ee28cc78c44359886302c61582f70abe3c3213bc5670a1e251478c88cb04ee178a1f4c8ed128e143447b43958ace14dc1f48329072a3d9411081e71536376a1f4c3e91886143c5f243e98a16248a1cacdd104420ca21c1c3831c7605d47544383830205e46fe437f86fe14342858bdc86ff241c61b4329865238741bf8ebc86530ca40bd81811dc10ca671d817f1c1d0c3e0b88d2a861b05e473a42fd9422001461242f380121dba178c1f7104d0bbe18f8532820b0ae408289e885af07f42b342a195120a82156cb6b169e15645a942a19446156c501426798860a5c0678b6884cb338417e873481c31f5417c883c815f03e407d829b050e0abc15187d4814712dc07c80f50952016e2b488268043002407c800c80173aac78e40098012008463b80e0801300841778873193e10ac004800b0f5a1ec456d8d0f0f51002e0048021193e10ac07287dd00421f7c56d8d0f0fad002601082ef10e61f1c005800901ca15ba010c02100b63314057805b0972028c253860300420bcc25a82f10ad209941db88171052160c2de85b707061bac0ed8ad104ce0a8414c855f055a23c2150c0af10da1f1a133c0af05de3b6c7708ed51d7e0cb414c887c84cb02bc16a80a30cd502be02d826510ca02bc33385f4815f02bc02d426584ce099402d86670541099613280a307d22172150c05b15260082132c26504ce008402d83b71052160c25c80a3094e180c25a88490cce05a42b48f271d6605e47b5426584ca099e2fa805a84cb016c0518021076e20a42b6826504ce199c42e884f10d2211484f8fc70c2d099e010805b076e12e405184a70c060bbc25a8f4906523d62132d05f00b7028c01082f300b60384132886510ba213c42485f3040621141338b3b0cda15b41ca426780b6099443280a310ba213c2f988490972129c30184b50ac219cc7fb885a84cb099c1c182a104c90ab60518a5511190996051805b0ce6129c25a856104ca31ec14c8f2284cb0384051805b11520ab43398264855b099c1c182a180420bc430c426780b6099c18782a084cf0a8413382f90fbd099e18680e10542107c133802105e60b5c4148b3b072e12443a28fe3055a03840058009086a1e94101887e855b0ab483942d7861a0a8402d80a30ada19b417c82d7072b038405184b9094e180c01082ef1e920e547ac872d076623f21cac2ef014612e425386031e9212d4194c36b0ad23daa186c187096a12bc2c382a100b60c34187c00b001201242b7430d9052028c02d8673094e12d42b082a10972180c01084af076a14bc4ce80490d0a0b5e2f987e485430384051865084cf11c423a88a880b7038425a80a300b6129c2b1866900420bcc25a82f1232e130c3ba405b80b60bc40108619070622bc2b685f1103a07f41dd80a3096a129c2b4806f0542099c446807b11261f7c435841f0be60f5439682c311720cb4187426788ea157c13383a513a10a8640e8021077622bc25382ef22820d4c3b085b70d01099e051887b10fe1f74150857680b7028c010800b05e2002446488a90fde11c4466860704ce22bc30c88910ada0e0c2b782c301ca44f43e383a500b621f2133c8a9014619a4132c8c5096a129c2b1802105de32544488f4707520bdc7aa83b510f90946122821481c3028c459889b0fcd02be662802081470bcc1788021232e02bc0518c58815f02bc07080a300420bcc25a800b097a0bc41288169113e0e5464a866f03863bb47918dc51e6e0b5c06f87d884a3129c41382610ec102be01082f305e2465c05180af061a01cc40840af8012002c0578cd5014612d42538565104e09943b040af80421234163826704a20ba43178623015d047e6b083311da903862fa80a380421afc07080a304ba28c442b40e1814603843dc826710ad038607080a305e2008430c838307761234177811f087621cc13382d1103621244c383a51e520af43ec411f81c2028c01083bb096a129c3d887ab074a198c2b487c70abe3d52070c0a31102211443887dd04ce03943d640a39102028c43880e70fb9028e05188c101ce1fe2051c7e105aa0bc4010861907060ab405186ab05aa1f8417880210c320e0c15680a3083a22bc2b6848d01c20e94073913d0f3e182c21d87d2820f10748be40a3890e0bc40108619070622bc2b683bb091a0bbc00584af00121ee43f3843b10e622ec41186e3023e0b4445088870146197c1e382f7082e1e6c7308f290e06041c19487ff1ae122ee31b88ba917f0cb46ba4821830238523bacb59104239fc0bc8eec8dc7208c30588c085ff037c17f42ab8556267c55b82af155d0aae37182ab23e11b8e4eb82ad13891b3604e83110dc6091445f86cd06051a7e20f8c64870b081c05582cb070a03643328d0b15fd0f563038f7f0eea18ea059c3970be60f1c34f83d501660c844ba4b5d8112119c1f5427b858609ea5a0c1d716822d0a5acc82102e205fc758434986860d242084acd959a2d6472281791c052d660ba81811d612d5e01981b28b2f165c2c98e3b1cd604946c4476b8ed63b6477085931dc51dae3b5859d0b2e3ba23b5c76b1db52d0e634859b0b42) (ReplayFast.packedGroup 6 0xe6c4f6439f81d2130c49f839f1299130e1d2839b128112fe1ea87fd171112f61ea80e504cd016602c8b868973276c2ad89e2896b23640748a10895f2b9c4e744a785fa01ea24bcf9519990fc631683f08913021400644718b062d821cac471072a3b340b88e94872b05fc1ca44719e063a140b98eb6889b1dac5a0859f168510ee2eb85d90a5219b221ac4d90bad05460a8807c87eb131c198844487d72a848b442678796099c49b88dd01ce0f52133c267091e0b5412e89768797123c132c26707aa0fac21983cb208a0e5c1dc826517662e245ca835d13c62ec45c4872f0e1e3f8c808824b12210996219904507720e5c1fa897b12f2254c4ae863708f6159c14c899504c90fd651f80e3144610cc822863707720e5c50489ff0abe11ec3bf835d0ded0f2e1ea8267079502d61cc82f708ee0f1c4b38f7b0e1e1c4c8a5872b016a262a1f5c26707aa0fac4a28c4287d719ac1fa83eb009228921facbaf163a28f21f5c60720c601241f589f30e2e27fa1f5d1831425099e13383d487b717cc1ed43d587aa300c16a885904ba30da1ebc0ff03990f565d38c39053219bc00a43d187a2096c4f143d185aa19bc1e5c263163905be22a83cb02e205bc64043cb998205d463e4251819e0334128439582f239ca1afc39506be3b821cac17102fe3aa21bdc97706f621648978c3686f727fc0728c0286d3263407288ee86bf05e473c435981aa125a192cf131c3605f475d432390c62ba2190c54b014100260048fea8223002408842fb8012403a078c00901e10b26004906e855b0024862428980122bda13cc009116909de004915e849b00247d7420980121dda102c0091f3905760049054819300242fc40c780123e0a05dc00906b102ce0048f848143002425f400d80120032045c0bb0032022c603815d0409022e1028019011627f400488850c6e091458482c10412240c126408b840a031c00c827705aa26c404590730f2a1e5c7e9873f014209b414b82b1117a01ec2f48a6b019a1b32050c0c9048a01ec7c589b4811707f423a84270c0e121c12289b5056a2724687807b078e17cc1ea89b9117218ec2248b0f0f26022c3b9855d016602841bd828884ef0394102c25b040a096c00c895112ae41cc3ca8fd304f209dc03d427984b6240c4ab42778012096c3d790551a1e001c48e86cd052e2002126c07b0bd241540038d0f0d99081646b82c1048a2422063c6130032096c2c786690ace02ec063895112ae265423a8f23052e24746878b0f00f5031e05d858f0c26006433480c70ab2163c0ae89bc818f031c603815d81ca280a063c58f0ace3c8c14b80c70193343c5a680e51391031e063807a8177006412d895918120394502401986be3f4484782670032032405d8c130a12159c60a855902ba2fdc66282590a6e2a040f382e71dc105760648fd10176304c281807b04ce281424480190a12096c4ac83c706160da41228b108177121c00c8503019201ec20b83c704ce3f4412d80bb040a0c2c0ae8a031822255c30383f507950576185857100f6105c1e3825b0ab2232c31b815d12aa42ac126420580f62fd45f985591196057205dc503019201ec00c82671fa202ec2ac88cb02ba0814305824d848a2c32102c0091fa2140c03d855911960574500888b040a1e543c19011214a2b3c586856d03e601ac08883d0840b00247e8850300f61564465815d1402222c1dc8417078e11fc7bf8fd304f22d448a28245010e024c58683d7218a1e3c1908323111e15b43fa415d8c6e181c2f98787116d02ee24380190a06032403d8417078e099c23f8fd1091e096c5018a831822027c284860702ba187c867877d0d4a08145a9832501764512102c0c91fa23314608826700321424281807b211e0c0423f835f040a0ab48a2808704b20b9c1ca8728840b159c79e82590a6d032600c82670a06423c180835f091e156c1d380c905ee08cc3848205109a1424226830b000a159c5458a0c840b099c00c855b019208cc38482f7074e140c84783011fa20d7c12d820512fe093461083b90ace3cea126c2f7082e0e9c2ad8a97100d08162ad82330e361e2417b83a70ab6140c84783011fa20d7c10285671516307a119c71110150816281908f06023f441af86370ace3cec1dc8a0b048a25b458987951fb50326004826700320e9c2ad8fd106be140c0648c33142a22942b38c31119618dc1028c1707723c4c14b8b5b0fee09148078b1907d63f6c1ad90dc840b156c2d288030a1a2c641268a908193099c00c8503091e03240028a18819314241d3855b0a06123c3038005142e18dc3fa85a50ada15cc5038a35134900668478fd10a06123c00c8bd500f600144f7401984ce423c7e8850300322f0c5e28bc70ab2031e4658b0e8033099c8478fd108ee156c00c89f513ee2c3c4fc4019891e0014004848904ce156c23b835f0ace0f1c8478fd104b62f9c4a3887517d221dc43c86370836027c13b8b470fee021c049800d0d6a00642f782451602182c7ed82c10f1e31343ca87970f362f347bf86e507d60f5c1ad82fb0e6e032406386770cf219fc33d84f3040a08ca13bc55b05760a5c13c80cb0d5e3c0c3c28acb05923f8c8608b0084cf0d7c7e8843504ee11fc281848f04b6272c21d8c43188a099c6058a211856035c04382451316448c488443b928a10ec03d8c0f13fe)) (q (ReplayFast.packedGroup 6 0x7be25b856880b70b5c02d41af86a61b740e2831702b9016e41b805b035d06660e6800c80b706640f782e300b603e47d4806f0ace16c40e9802705f507be0cc81ef00b603e47d485670b8a01f4144c093113d016e41b805a83df20dc0d7c2e9035e1a020c6c67702f606320ccc1990a8e20dc4cb856909b607bc14481991aca159c0d78fa901f2407417485c500fa082c44f42898332359412c8567035a06bc7d4806f228a464c80e85b103a608dc8fb41ef8c02035a0cec8e911ce0acc4674199906e016c340418d861e34b20b7c6ab031a26b202dc53902de06b402d416f8a72067433184df02dd016e173853903de05bc02d84db0ad215142a18714831315a42408f9480b70b9c29c819d0b8a1a4c2df86630cce05bc2f4855100b606640458427074a033c066824505ce096c29c819d0b7e4664333816f0de20b8c12c81d1023220340c48d2923120a24555852e884f14e40b7819d0cc6199c2f485510116096c0678b2510aa25c43ce847b084e0a5c30391548333096c0cc84d3187a30fc50d847b0c6e19343c28fe31fb6091458f44d3874a0e6c23480cd02ba45645e6842b0512231a0cccc05154a28020b7c539033205bc2b3436985a6134c1d4836882df0b8c17380d301aa006412d816f03de14e42d885c50cc616fc34981ad132e016c24b8a6b05f6096412280930c2207440e6811900fa0d4c3a18069049e0b4c2c3808a839b011c21e8024833b159c29c419985ce14e400c82e30ace16c42e285bf035a265c113825101ae115c8b9866323321a4c12c825b048a0854003811d039a20340c487432312049c037873106ce2aac0cc839101160e6c5694189930a28ec8c6818902f606722c3c3a50dd114e617388268577252c48d82bb11a90dfe1bf853887d30a844ca80e513790dfe25e83e901ca44b41bf8a9886330e3c1c883190b7a161a355ca2b052e275a352cd431a7e05e469d46859b1235ac0bc8d5086230c44386467b9c6606047a5464994a611b2201c40308020f3c324403587f60ffc01a463588e21b6a30dcd9f0c36060431a45fd8bfa19ec0bc81811bf519ee75181751c6919e669581791a6d18d65988d9e8c4325842f9895a8c03094411345e59d5a3c7c0ba8e408bab0e0c310452f96962c1415989f889bf265c11744bb82f637e20cecdf91c4e068c0ce8d9b23e637aa238c47102f205d471244719bf2060474a416d82da2cba20ec1b70ba90fd64c590811015032625d80c8870f107444c40b5884a02d2116c2290459064609581908643004c1fa42f183ee11c2158c399100d0a3e23c8b0e850b1794142421181ee14ba06cc0f9064102ee16580d901760a2c58582110141044607a90e50dba10ac0818567070e0c5c202848109be15a42a283c90a86031c236410981ee0442057d0030cc20424158848f0786110c847904507f60a3c07c80af0eba016c31a846703ee465c33c87ed01c61ef2147c47f02120f0c82283f7019e035c22182d50cc2122c04982fb0c020a3c3aa827f0e420eb40fb889f066e1914142807d04d6009c285428f88fe042406782d501ae0bec30083c3208a19ec1d6828f011245b410e82f08cf711fc08480cf01ae0bec1e1844305aa198433d8675066e09aa33dc47f0212033c16a866101ae0bec30083c3208a0ffc1fd8443056219ec0fd807100ea00d490d82d51fda09aa33dc63508fe033c06b821908fe033c06b908f091e0a1c14d82210d2619e433d86850732038c0af468581c6257a33dc9f50732282a33cc005212e1e547e9877f141a27dc3d189aa8c3300b403e460185aa185c3008b5c821319841e1908f0ad6042415782a3113a275444489cd0c0e0f12084c4430562123c30c8005021219e446841098c0e123c1588005078615ac847830108fe198465887950f2e3dfc39f867b15061fc44fb8a170d623f2c4c585070a1e021c4cc80d704ee0a4c084467b99621e547e986430efe0ac230cc3c3208a0fec2b5908f06020ac433082d50cf6274c51389f5142a220c14a8eff15da0b3c30c8a0a8cf7110c330848f0cf6198415884430786423c2b583010d0a11fc16a829501c625a44a38aed05ee257c5438efe8d0b038c4934679891e00144ea8679120622aa33fc459105519e630388f520e50ac622182b080b712a407a84b700b50ac65aa807b0cc219e45008a0305320ac233ccb5500f6198433c82af091e240c33dc0e3150519e633088e28cef20cc696445588aa19dc0b88179199519de660817319c5158e2b18d5a8c9300d40064285850a192233ac2cb1fd9197e32f8c7d191605fc640465f8cbe05ec0c08cca8cbf338c0be8cc087f30fe422a8ce302ee3202328cd6f1b26192c6c8463b88ae1bd230fc5b70931032606483cc8be317c456f453d8a7a0e3230bc48b076e17bc23f8a410e42100440b45f98e9e0e422fac3b7111d17c64d680050ce917be1db858300d6223a2c5c58b1db5178e055826a840f081c13545778bc617bc2bb8d2c8bdf05f40bf8d2e8bc7358469b817b1ad9162e0c08e0c8aef06046ac456f876e16fc365456582f638b22b1c17b1a6115860bd8e2a8abb024c010453d87f6411221ac4df086914ce51788e501c6260a068c53d00aa0342297c02d0019142e1fe890c864313d419045038a06166c2d08f688a073d542ca8f56817b0c7c029402980a602f401444f3874a) (ReplayFast.packedGroup 6 0x7340728c04832b06541cd80e512c60b044854195800a1e741608b1e824f006410682e700b61a9409382bd14360d9c3ce8b251a1e157c14782fc80c70b54173805b02de083400c825b00ee1a9412c81e3231605b4116825d048a0aec192806f01be049c031819504560ad415e8367203a3db406791450c8a08544d342bd8736282c2798a0d141e011c2af828f02ba281a15ac2f10bf108ae15a8368824f022c500406385aa0b9c02d816f041a006412d807704b2078c12e824505760c94031855f06d6382c1a58329024e096c00c82e711f22c944e08a2b0c9e0e6c8ed82f11419018e02d82e703c6462c0b68ebf1d6a395c137822b00c50aee7c391f9089a175c1bd4063848a078c0b6825b00320b544dd89bf135e0ea442c901d1eda033c88591450c8a0852001c0630006019215ac1e706f5049e1b4837b03ce16742268e111f0e049c72b427581260b22106c25902de078c0b682e3045a083422c846b214e096c0b781e302da0b8c116820d14a619142f3846b04ba089c12280190cd2085602d82e702de05b4116865f026e1a9453580930429093e16f807c845b19946bb420d84b6016c0f182e705c6462c12e865f026e05b40b78019041a093c7b6835902ca0b4c334808b044e3d0447c85e9048a1f0c3db839b0f91083602d81e305ce15dc12e801905aa08b413a820d06f509d6116805b02de078c173857704ba0064171918b0cbe04dc0b686a51eda0d640b282270bd21f040ae824500ce0d9c03e902d0dd60e5c2e5808b065211cc28787930c0e14ba116c16f03c60b8c0b6822c84a304cc09a8e10845b3db407f420d83ce109c3508329026638442c88e1283c70884106816e83a334040bf8cd8839b096c045895483973ae41968ebc833b05fc0bc8dc882df0b9c02d882702de033c12c825b048a09745e884e509c60b8c110845b07ce1a9406380cd08be129425184a1072a006422a819d06ce18440e681d10db212440f1419d85ce016c4138bd109ca138c171822102de116c1f38019019e096412e825b0c3a091412886a5018e033416a837b07d23a044b88b2d152a09d4116416f85ce016c41382e304422f4427284a309420e54412801901ae11bc240917304b2085c12e824504b605bc0038085023a19a4173836703c603940ce8a65143e4444045860d039601bc8ad82bb0986203a0f1c367056a281450c89c314521aac0f18a2a856b2aac30683d70ada0ad459689c913a626bc2f289cc856b0ad432189b5084226da0b7c2e700b6209c5e884a109020914252825d057a0b5400c825b06f618441719173072a0d9c22b8453104a1154352800d039a074455582bf0bae01cc0b7849181ca287a15fc4a3094216342dd915883a30b9c02d86a5001a074403385bb00f90af6240801905ce016c413825904ba096c30e8245042e0b8c8b9846f04422f4427284e30d4a163c00683e91d022cb4116897104eb074403386a30ada01f41cb84910e961da42da81e7057e12dc526422d9d020e5441386d904ea0af411685f303ce093a15ecab1139a0af457244eb82e2354a128cbd1094a0942253cdcd02e2374a21ec43d0b4226a221ecf110b3e3aea18ecebf1e32166478f42bf91e205fc0b88eae845b2acc764864b02f239f2106c2e317a2128c07f9145042e40720ccc59d0b463afa0b6c21b00b6086412c825b04ba091417382e32316209c32f813701f61ba422b847f090219a40b6820b041a0664334820101f6085418e8913045a0afc54680e5057a240218ed1271655066633482e72316209c32f8137063a48cc4c2816909561844006808b033215dc3a185cb064a456421e8b2507361bb44b0443d85ce157c27585f3094e0e6c3768620863b19a4173865f026e0856173800d113e1e9c10a8199004e13f40e9421580fa40b42dd843d03a600c418e416da316209c0b680ff1f3612ac2598215000e04741b3860d03a601bc0398577064a1bac045839b0dda242c48f82b512c51bb607280b9141e28345938a068dd7237c0728a27017228044e9829715c11ba610c914501ae03fc25982508dcb2a9c50e46e3896a2fc45ce46cf8abe27f216fc45d0bad06160c286cf05bd1b8600e833100260c8401e81dd10861a22257c4af138912d625a89de8c8314b432046db9dda20847624235846a472a366c43f0092264c9128a608b4b18dc2ab85a48d631ac40be817f1c411afe0e1874e8d633c7c0bd8e40897b099c1ea84bd01d2278a20ec1f708391a8e01180270d45090e10482428d5f1bbc2f8c05913b50ae61ae8571073a1d94547429f8556041414f82b90be1045e01980310dfa045a352c0f501f2209a146c28d08d919e61318b488cef11fc245882701a61d54142846c8b17099c498839d125d0c96192858b02fe05ec71a45e58c16416229cc5e50a7205e40c08e0083ab08d411b81d48ccf1b8433c818102ea354a331ca77177118066778c910302344a00fc01f1c45161e7148f0703023cda2a1c293053220fa00fcdb31e3a007c72f45398dda1792269c5d509a604cc09386a489a7134c29c812d0cf234ba29ccde502f220e409981271a7d134e6f88e3b025a34da25bc5f3049d109e2a58541104d100648185f305b2415a065c0cb10a2017440c42d785ae0c3e1e48d7a85af03d420083f705ae01cc03b840321ea0d5216bc40107ee0d44159d213069d))) (q (q (ReplayFast.packedGroup 6 0x175c0378daf0d6e3d9416d882709871afc78142118422397225bce5d027a35b425b80751e3204f46b68ebf098601bc6d744c38256131c276813d1ada163c3d086c70e7a144c19684bb80ee3c4a25bce5d027a06dc6b64211827a01d46b6413d827a04a4092812d1d7e387c0a58f18827b084409e831f096e3c346c28e1f1ee63c6419984c91e263c8c2dd8f1f00e629146d744b78b1e0c841978f1903b63c4a108c0130022003c7868e1f0d72375a09ec01d0b1e00f4348873d027a3c6431c84451c3e13141118f20827b3c8c2db85cd1e3e101c75f40bb83f604f405d8f190a56148c1818f0d03b63c4c1088d6d065e387c00b88271d7e048403e845d1e3e101c0a28e5c842302ec0db8f18817707ec09e8507042201dc02685dd0bae109c05d88268423141c1088daf03f604f44138e1f1d7e1a946b6815908b63e1c1e08f1f021e3c34181915d094605740868168842307ec09e882700de01cc12741db8b963c8a09ec13d029a35b209ec13d1e32163c1088f0d0642076c72e4211827a07ec3528d7b1b0a0f0421583f302b9076e09e8f1903f63afc0ed80731e4636bc2dd846e83b7004c09e8f190662076c0fd8ebf0242163c2eb8f871d1a117c6d7821101561bea22fc18b08bd076e09e81fb1d7e163c0ed84a502723972252cf19024213b419087411e1a1b1c6c2873d063e088c28984c51e4104f60fd8ebf024214ac909813d1ee635b472e8f0d003a004c79185b70b963c7c789857b065e3ef2248c31f06620c0c786446f821e3c7a22fc1ed0daa266a22dc0111e26163c78c85d7066613242228f871cb9114e3ba868108871504915442384c2091c12f82fb039a01dc079442181c628221f5c5c50b66170403b83d79e1e3b146d98f1d1e4a043c6b743cda31a05c425d43ad88462ab456081d914bd0e7e6408cd918ce33a440a8c9682eb38e478b81751d4d0da622e807c86cf01bc4a780d6869319b434043058e9e2b32178c1fb00ea052c81741b780ea1a9403b9213064a209c178900322d20afc40985d91f36070c4d1918b01921b6c16d81b70a421bbc53c41b79f36033c0e181b701e21782064c62b01910bc6178862701910bc6031866d242601d441386610886423c0ab8f6701750b8e909807500ee01bc1788063060a19e4171430580de01d403b921305e20bf60318c4a85e3209c36583d5137a3c8c178874f03860ba48c582d913c2037c6e242f18a061b6a171c0630cde01d4909882700ee4134847894301750b7e031866e834b1e2c4ec40c582ba025406240ef844e03bc1ac41638c6628aa06cc0cf02c900861c6831b004103260b180c9068a31fa064c5290c5a18c40b183c90a2a069469386250a3e2b3407882df058232fc21380d901923e6a16fcacd0ada17640fb807500e2059452082df1b220b8c125923285bf060464980cf0e290696693858f1e463c5c5668e2319e605f476281f70b7201d403881691e4a35bc6d9853b06fa069472f923316ae2b720b1c62d0a4e058c2dc85cf00ea01c416f8f231ade36cc7928f1707120c1478742df8c5a058c2dc81f70a52349c28a807100ea0b0416f86510496046417181810c963922171ce451ed637147378011099d0b7e31685291a4e058c2dc852703ee173c03a81fd00e2424456682c114820e4416f8dc51eaa0df460e8b9904c60e7a16fc1811a7238e46d08389060a38c2160ce4703023da215fc3bb07d5058e2948d27057e089c0b1882704ba092c11a91dd2315058e2948d27057e089c41385150a3e197c09b86a50c4a18c4316827d2316092c1e68a51014203640b185d900ee236c4c242bf8a52349c41385150a3e03c432f81370d4a189406980d506b2022c2a780c901410af640f87b501ca2a745f842bb9b223d1c7af83211cdd0ad615a8f631ebe165477342b594fe3bb42c8859f1ddd0a3e2458f8d0fd61252116c3fd219908ae78a81811c6d08566c48fa70b26362a109cdd31b9e06046e3420d914e28aa0f5cb151a65078e416829710c1050e0a181e31ae5059e0a1816703c73ca41988f308287050c6b883331e55050e19788be82270dc41b9835d17220bdc5ba40bb82d203fc03b807500c602ec9098221042e45143fb901d03861eea05dc07501f204dc32f80bb0226188c314862f0c5a139c012800d02ba0c041a480830102089a089c16901fe01dc07c8063041a01d432f80ff019e05a403b82cb00c619b4335908f208a11fc2f780d70cee142c0a186f8817701d432f813701fe033c0b4806f01f2018c0f18209022602ec2c081eb0cd5078e0b7816901fe01d432f813700ee03e403181e3041b07343fb866c83c7033c03b807501f2018c311862f0c5a0094822800d03c6035c3dd81c3203a084c04184ff0141078e012855c839b09ac19b82fa82df05bc0b1854b00ea197c09b807700c61c8423f866f032a18b42eb416f8a9612ac03a806f01f2018c0b2816f0d46074c006814323ee092c2f1416f8a96153c2a6807500ee03e40b7824b032a123c847904508fe0eb413b8f67089a175c132419580c619b20b7c063059905b60a68760824f037c4f1408b9aee1922031c2e3041a01dc037825b00320964173805b05aa078c192825d00c6022c1158dab1b2e06046d4408b85aa0b9c02d816f041a006412d807703c6462c0b6822d04ba091415d832500de0ad409381950116) (ReplayFast.packedGroup 6 0x51418e40dd817600fc0a3831d016d03062cd84ba817700ec75f80011e46018c1d6403b807e3c7c75f80311b5e018470f88270076166c7898f2300ee018c6b6812f0176030472e81bb1e060b6c06f8988818302ec0308e1f007e3c7c75f803b0b363c4c03b8d6d002204bc791831d0002101c18f862d0a6d02ee0308e1f007e00ec18e8f1f1d7e166c78983451e1a134403b8d6d002204bc0188daf028a291472e403b80c200ec05d80bf9c3e02dc6b6801102423afc01f8f1f0002051472e86d301ba03a413240bb80c200ec05b88271d7e00c46d7800102b206ec7818259024d02de01f8f1f006236bc000804d00ee099c7898f2306fa018c25e888f08422e5201dc0611c3e00fc78f8ebf006236bc00080bb1e3204c401d8f1306fa2a1432c8393072229bc1fd845714f60e9424a83d48077387c2648ebf026200fc78f80311b5e00046708ce519c60e5c03b8d6d003600440878f0d14f60dc438781df063e0cd41958491060241a42508f21017e00ec05c80b71bae1ccc1ef83dd0c0a185454f87cf0bf639740318409051e19ba05fc13109e21a2a05dc0611c3e00c46d7803f000202fc0608d6d0036004407583451e1a134405d8537063e0baa075cf1f006236bc0008f1306fa2a1432c823f14dd03060008f2300c6297c01982e2817f01844138e1f1d7e00c46d78001024639740dd8f031e46018c09340619d7e018472e80bf024204ac6938f18817f00fc05f8825063902fe05f814d104a35b40188daf1d7e00fc78f8197030902fe75f80311b5e00047b28d270ec23c6426084e30f9e3c84309831080c300fc78f8ebf006236bc00090f51e320c740308121026a35b403b8f131e460df403180bf148e19640f28b94817f009c0188daf0002338c67383d1018202fc06f833d04723c0a030c03f21ea0c7478c80311b5e3afc78f806101d635b40878d851e1903ae000807702763c4c5378f65065a3c32030c03f21ea0c7478c8f1f1d7e00c46d780010cb204e47b28a851e1a0df40878f1300ee35b201fc0eb1cba00fc87a8f19007e03ac72e85011d7e00c46d7800100c201dc35d8f131e46071c2d180631e06049e16d812680c300fc0758e5d006236bc75f8d6d026a01840e38f0305b6037c791806302722622030cebf007e00040758e5d1f0e3a346b6803100fa162409a80311b5e006c02a818b06f20ed40308d850d2e3c34346801308c100fe0758e5d000200fc41340eb81d63afc09e8129024635b49098e1e827b03ac75f80311b5e000409e8d6d2426209c3a7807703863c4c7918f0300c60b6c06f89e3131201444ec83ab05c504f607584f5000200dc4128827084e1d3c2c287bf05fa3c8a075cf1901d6209c09e80771ada3afc78c812b0dc20a7478641859e320c8478684a51ec904f675f80311b5e000409e40eb81d63c6209ecf131e4606442d1803304c903ae75f80eb05b6130a075c0311b5e1e8436186b300021d3c79181c300c63c0c06f80eb091e19ba018c07300610376094801d0326194a032c5f308f2177a018c03100ca423c3ad40659e46018c000867100e23c8c0318f130002019406e81990c5a3c6206ec3d500662dec1d28b8880cb01c479180631e263afc00080bb1e32168c1ea803300c902ee3168f22806302ec78980710062066478c8f2300020bf205dcf1300e200c40cc8f191d7e166c78f8001211e4134591845d104d00c67918f13000200c4847806307aa00cc3bd8065897e0fc425e403381ce03a41e8826680633c340388f2300c63c4c352800100620f5425e83d101ce2e244b5842f100900c600083ca805b3c4c78c8afd06661324222813f1cb900060198ebf00e204f405d802d00663afc0fb91d31e3e046c25580310422000456e83531ada3c34789832f1b5e15fc1be8ac9034605a47464033842235b40188f0d00023c4c197802d002604f405d81d701ba36bc0c28a3900ca17640df8032830b35b400d81d71e1a3c4c19780130b1e3c641a985d7026a474c4cd8187038e06fc3448f031d1a29d434a805508be0abc02f40658036163c2db8a391e3e061c1be834b13361a24348868f0d2a1c9436b8065075e039c0f640dd83ae000409e80bb01ba175c55180339a4e209a000c0311e1a08446b680bb07860f040ed8f231e3217442dd8331098e3afc78f813514da473c3ac868f00c620bc000402d80623c341088d6d027a00b46d7803303b63c8c78c85d10b7611bc75f4033827a00b4108807d042235b40188f0d1e260cbc09e802d1b5e00cc05d81d703fa07dc79185cd0b7a3c641a98f1f0ea60df45348ac916ea04cc0d38184806308446b680bb03663c640188f6500e201e470f8daf1e26004409984c900360ccc175403183663c641088d6d027a02ec75f81350062116c2ee85d700c6474c9048657037e08dc78182871d02292222dc031027a03dc1e0815d060100c610881b3027a00cc018845b07820c046c28827096f0c0c2518d0f01fd116e6b68ce7068e387c22d8826868f36146bd822d195506ce09e80bb19c6339c7b98347068212dc0d99200896f076c79185cd0422186409e434b825e209470f421180ea01dc10881b70bad084675f813d004e02ec06e91d3241236bc0e381bf1e06209c03b82db01be484c2ee867500c6271410b8e80827b02ec2c78e5d027a35b425b8f0d06963c641088ebf00ee)) (q (ReplayFast.packedGroup 6 0x4d417c8b2713dd066609a81b903b607520c6c135031a026c0dc8be704c6077a0c6c019038d057e0c681a5091e057c5f389f7000a2f120afc019034a123c33c818d02be06fc3359183026a07cc4fa89c713d60bb44f7418d803206fc0d2847f0a9207e4219818d026a12c40cc418d803219e409a802d123624fc14a8897077206320ccc0e3033107e600c81a5038f19e409a894901c627da0d2c09b038e04d40fc8295034a04d40dc81f904c604d45f38295168d07e60df81350372026c0fc826317c62f9c5a382a307de2f0a0fcc135013606fc0748949034a099c15183ef127d071e0fc89f6837f06fc13181c6837f04d4057809b037206fa0e3c135015e071a0fcc0e7026900b600c80af005907ce0718135803204d45be804913b104d60f98263026907ce00c847f13b22dcc0f9818d06ba07e45c0904d1f122dfc1cb8b7b0cba11ec86a41f9803219e44968b7313b205ac5be41f3803227641dc904d00922df20f7c297000107b68ac82048373026c07381b913ed071e0e3809a83bf03a44a441db8136098c0e3c0e7038d075604d81bf81ce27d2047c3bb0ea60e4418d8457011e035a04dc01916f227c404d82630d062f720ccc19913ea06340df89f1148627e44f589f30532225a0dfc19913ea098c0e34199833227c423a81bf13de17cc0ea89b30c121e4c27989ea83ab06644f880e9049223520dfc19913e206fc0e3c0e911a906fe3ed842e83731f6c20089ef01d210bc46a41b3803219cc00a41a5968a03a448d4199833206344f789f9015e11242b889f2833b006433c88d483330064214847d0c26411c05789f88323157c000418d803206345e4867912822dd407189ec831b27b400c80e716e9062e2df85c10279062675d8d59065e3ae20c3c03b1c9e04c46f441858c52089a0bac5c50acd058634991990666063411e4149819e18fa0a3c99709b60624117413f81fe209a09ecf0f1ade0cbc78b413b818e122209ac019034a2de2099c077209904be17d80d6825b12dc18041278c3617f41be8538818b10ac06240b7895207ba031c0191a0d016e22c846b01ad006600c81fd003209740964019803202dc02d806300c2049c3ba82c704b2214a096c019016e0b8412281f303f2018c02d80cf04b60b5403a80792216005410b8acd060a161c1f4837b246605a416089851eaa1a842cb412b84a60182093c06305d1048e00b8060821f128c53840618db601840878e2280c301841bb410f82fa000205bc05b016e0b9c087814b04b2097412d8f6503fa01d403c83e906a60dfc7af410f821e02dc1738acc821f02dc0f98164817f02fc0008dcb02e6373a076c29711fd037606e84eb1ac103760bc817f1a8d02fe0ce84a6816f018c12c80bf016e48843ba40bf80c61dd4031825b04ba096416a9221017e0dea05bc25d04b2018c05b8826817f03fc12c84270d420ad205bc0f902ca07dc07f84a3095612cc213841d0cfa14d2030c17f1041007e14d82870549005e0fa8017016e094c0c386811aca151c07c805b0b1e400c05f85db00c211740e185830ad201f4075801f01ba1abc3bc838504d503760f280dc803f007c8de40eb81220bca00fc8f90d9a0a64309801e817f07d400b85b300ee030403988db07d602fc76b8e151b5a396440a8eee81bb3b1416c8ece80c3018478b40178d02151c7dc868116ee3e1c2ed80770182005c1eb40c18782439200bc6811f0e176c03b8b77017e1a047c3858f0aa23b5c7d88e151dde134400b807709d2358c09983310d7902de3408d650a8e03e412980b7021a15a426d82fb044e082c00640bf82f638c469c8e3f1c8e043c6d040b79aca151c07c80b7008a0b242b482fb041602ee26d8226816f1f2c2b44061921e3b7a02fc055065e355c0b88d6280ab3b5c0b88e9e807f3b7c0b88ea680173ea412981750b86002c199832d1afd00ee8c88ebd02463872018c0630cd500b633c8266800300ec0188daf000201d403c8d6d1e26006c01f802d02963c6402a8121025a07fc72e821703523eb40da8e8d1d02058478f4055807601d46b6802d00aa003c1108dd680ab00ec03c8f1300ea35b4016814b1e320ccc01f80311b5e006c000803d0d121d5c02a8f6503fe0d4c0c38a6f0e822bf40da8e5c80ab00ec0a4802d8076387c03c8f13006236bc0168061030e02dc05d8e5d00aa3a3465f81ab1e3e3c0c1be91c901be1b1434c800280ab00ec03a8d6d005a02dc05d8e5d030e00c46d7801b00f23c4c02a805f1e0606e439d8f1e80bf0154008801b05fe037c24e805f01da1a5a05dc03b006236bc03a8d6d00f23c4c00081a91f5a06d47468f031e3e037c1be86e71d0207547d08393131d02de01d802d007e01e478980751ada00c46d7800119c6339c09281331cba3c640d48fad036a13ec7468f1f0dce09b474081d50482015c528883504d5018670f802d007e00ec00081fe807f00ec1738f22805b00ec03a8d6d002200c46d7801b00f23c4c09081f102aa00b409f874f1e32397474684ed06663ef46a5403b80023afc01f8f1f007602ec09080bf1cba018470f8827016e35b40ac8011080e0c7c791862d128605a205bc0bb007e3c7c75f80c1016d02fe05d813901ba35b405d8121007600c46d78ebf007e3c7c70f8827002202fc78c810f09923c340ef831f22120c0a05fc0eb017e02ea075c0bb007e) (ReplayFast.packedGroup 6 0x10406b847f011a0004097c29901071b94071808281db0104352806d14f9023604680e301d21b3c372408d8106157c1c6895081070edc4b94081898e157c031406d8446000416e80d708fe1204036922104be098403182bd05920a5c3e285f306fd01b606b848108fe000416e82171af61164136828b010201b4126825f018604ec42981bb038200d2036cd7b098e01b400c40819afa3d1477d80b9001e2ca434d808c80db20948ad8353027601cc1e08c55097a06ec09c84f28083033c07f84a30ec2036435280c7021a03347cd8247113e124c0e9402f9d720c3476a402b81ea00ac44f8067019a04bc015802f01ea019c06a806d038203d444f8209010619fc120402f81ea00ac033815d1af6227c066806f00e600bc1ff840d04120204041904506a2035c80e818d0082488425b843b04620b7c799402f81ea00ac033802f00db085c09d402f81ea0a24015c06f00e601b4017802b0862088402d80ed042e3db2076c11502ca02fc1ca8687049220940768347047b0d4c11e809a81db037416c80b901da0b82218c2cd019e088406b8459048a0b34044824710a50ef622684bc876f039c372438d91ae039c17f43138782026a050c7610a3202820b0c8270ace16fc36e8160857b0bf414b82e0842b03d407c80b7159906ae7b2807900ea040c0388353013608f410a8313065e3cf46db81791d36214c65f81ab03ee3cfc795859305790c4e7b2807500f20d4c04d823d00e2040c7a58dbb02f23a8442981ab03ee050c06f82d9097108567b2807500f20d4c04d823d00e2040c3428d2310a632fc0d581f7042a35d415ec0df05b20a520a4c149044d012e025809a855b0c4c04d423b896e09048c541e38ab206920efc03121c1076e218809a83ab3a1c744832f065a352474592130b7e076a0dfc23b0c46094a049c3b703aa024c0df81db0bde41143a783fb14820e320edc075104d06fe30b83b70ad60edc0df83010626127a0dfc09303aa209c1db869d01362a4c2e681be812711fc049415183ee0ef2049c15101ea01a415680c70126035a0a8c15103aa0edc0ef85d70b06076c245874f08aa078c2338cf5071d006600c82bc89e7006455644f180321b8a211c01908450d2600c8348803f006400f4235803208d2276c0190cc513ae00c86408227006408944af803212ba274c0190d99139e00c8c88839b00640e644b5803212d2271c0190d5d12f600c84bc89a300642c544cf803219e2263c0190be1131600c8532840f006410340598032016225cc019097110ee00c843a897f006425f410580320412155c0190555130e00c8a608983006455444bb80322b8a25bc01923b912c600c8a368957006453344838032120a253c0191061129600c885e893b0064461449b803222c224cc0192379124e00c8bd8892300644fd4489803228b20f0c01903c111f600c896e888f0064223447980321522237c0190e45042e00c810a88d70064492404980320122044c019011105ae00c816a88d300645f8446580322182230c01914b907fe00c81fe88bf006457d445b80322e3a224c01914ad10fe00c8b82885300644ed442780322e2a210c01915dd107600c8b8688130064423440780322e5a1f8c01917210fae00c8b9a87bf006455d43dd803224c21ebc01914b10f4600c8b34875f00644ee43ad80322bc21d5c01917250e1600c8ba486ff006459b437b803224ca1bcc01915e50dde00c8b9c869700645d0434580322e6219ec01917610cd600c8baa865700645d1432180322ed218ec01917190c6e00c89888633006452d43118032298a17fc019125d0bf600c893a85e7006449a42ed80322412175c01912790ba600c88ea85cf006459e42e380322cca170c01912310b6e00c8b3885ab006433842d18032219a167c01917710b3600c82ce8593006421f42c780322b12160c01915710ad600c8abc855f006455f42a5803223ea151c01915850a7e00c89e4853700644f042958032278a147c01913bd09ae00c89c484cb00644d0425d8032279a12dc01913d1096600c88d284a70064135424580320b42120c019059908fe00c8bb6846f006457c422f80322eba108c019175107f600c8ac683f300645d641f380322cfa0f6c01915e9077e00c83b703b607dc0ef84650916033c39c41e3803203d4390808908d207b20efc4670c8e0e3c18c849283b7076c1db85f50b7a12620edc15103aa0edc2eb85832112059400c848f053e0b3c1ca415183b633f426c83b7211215fc29a81fb02a1076e1db861f076e01a424a83fb071a11a407a812e83ab15bc1db86cb0b62171c0ea8fd5076e43940ed81612456151429e41db8bde3ea20eac3b703aa16c4037888e83ab0edc037849b0c7612620e3c0190a86078a0dfc6670bfa0ccc2ea40f1803207ec13080f10cda1772078c51901e200643368774822b006408a41b9809e026a0d2c2990001067615887270b2221ba0b0c16103330d4c04d418d80324774166839482bf432c04d41358f9a171411e409b8032057c09a8199013619e44a580e30319066609a80e7031906462b38299032106364fc815f803204d40c681bf0332123c23f854902be10cc81c826502eb156414c81750001057e00c818d033206fc335819d026a038c4fa81992306057a0cec0190cf204d44a382f90339057e0af80cf033211fc06b8087031a)))) (q (q (q (ReplayFast.packedGroup 6 0x36241978f3c820b0ccc1968d7d02f23532077c00b03f6062c03880750ba217342de85c703ee04140778353013604d408e81ab0272047c0d381a1033e0ccc752413986a6026c58d8333065a347a09ac105001607ec0c585c70b7a17342e8807500e203bc0fb885305b229041c88353013604d409c80df034e10a41d7839904563d4209cc1f7001617342e881fb00ea01c40c580ef0b7a29041c8813505b20d4c04d8b1b164204e41d782c307d504e62bc839908b504d616c83530136047c16083df07322c6a08fc2d901be0992077c00b03f6062c03885d10b9a16f42e381f71eca03bc08ec61b0a72037c0d382d904c904160fd8075001617442e685c703ee02dc7b2863501df03e40b280c582d2128c0678303060e072406280d6816f050c0cc400b83ee07ec00582cd01823c1c03a807902ca02dc2388f651a4e041205bc00b03ee0b34060807900ea3c1c0e385c3035e026c87281428017002c0fb80b7019e022422c855300f207ec03a9003159a421c69386df05e206ac041809b0666194205bc00b03ee07ec07c8a4100f2214c3a781691a1e179c2e984a3096603247b386030c020d8410380ee80171bcc0fd810303ee17242e180cf022a022422c846300ea02dc24b81af0016026a082c167033103068e38105055502ce20683ff1eca0aca01ec1ad016e15a42a380b2806712bc5738530802b047c77040139da20cc476c40098012004c019814b0269004e01980090182004c09a81b50b7205040ff40138012030465f81390b72063c09e8009018232fc09c85b9031e199c0198001023a004c2f5801d065e132c3808691007a048400a411d9c3205dc74340c1827200cc004807900e2047406085cd00023c3c6b78f171b660e24792411d8012055400ac11d002904f603c85fc827300cc004813580f208f2060c033001217242e1823c806700cc00480c103ee07ec7b28079031633bc6798305159a174c26b81c90e410306060830100660004847801505aa098c1f440c1801201e42b581cf002900ce00480330ace17242e181c4806743940048317062a0d0419f856703ee171c0e581fb0235002600480330dba0f248728567014604d406081c50b7e14ac6938122818300240608032826b13740e48405062e031c24b40f186aa026a019c0090ace002409a809b0782145c48b813d228208f49038122801300240be81391b0a209411e4009801200540c5908f0066421416a403382fa002400a80f1211e04c41ea8325006612fa078c17d000200540c5908f09d610f2004c17d001203c42ec85d70a56062a078c0f1104e05f41b440f1801205f435282d7027a35ec7b284e506ca10ac29581150bae0fcc84781c9018e0d8c078846c827b08f48a08d26801305f404d81391b0a002409e4139813615dc192813906663dcc194417d82fa0f040c38827024604b4004418782fa0f0c1e080011b0a061c0e68d26830f05f41e0809b00121f3207bc0f701a303441c6417d82fa00a4000417d802a097c0c541398aee00040c38188826300ac03e40098136000400485cb031205f40988139104a386209cc32f104a0c92098c17d104a34ba004c09b0316000400481bf02fa04e409841cf87ca0b520dfc1bf03160f0c2e28001039b097c04040099ab2002475e41bf837e062c0ac823d1b0a35ec21583f322f605720e5c1cb01363c746b783331e2d072e18f823d0b1e07ec7b28f1d1c4635bc72f84c9002211120dfc1fb031503de07b8950832f065c15741bb81ce48ba041c08300c5065e15280e504c9062e0468173899e098c0ca41318aee0ca41988e18811b04740018001011a04c4245905f212211fc04990450ad6026c18083f707fa065c11e80750df21a942eb818b02e607543a78f9b0386033c14682850486094a0cbc11d000600042e681b71a4e06242bb8187864a05f41978e188263000c0408000811b04740018001078602060468080823b000c0008029099e098c16a40f7960e1072068c48f01d2131a047c55b05fd00a64ca82a101c611f2001c0030acd00261988eb8800716fc2e285c7000601bc00490e5014606ba004c1350331000e2d885bf0b8a171c004800300fa00a4267804f01364394835826309860b4c073898d13220e948754029820600a4174831b0986039482684608013023c03e8ebd0206061c01380f702ba003436e818b05f6026c004811c811f3aec6d4807d1d820df4047844909860f5c826865908c20e9404d408f8b1e040c01481bf1606062c04d403b8986413424c40038b7e16c408181d7069a00ec00181311cb603dc013806f001a46646b280eb039d000e0eb85bf02060d3401d85b11c4237a4013806f1b32065c0f285b1020638842e28e1b1b320df42df8e1d0006023c6fb40039b32163c7ba875f0ec61b2434c80d1000609b406f8e1704720902047c1031b3203dc7d48d650376081470b80df075e023c19141bfa11e013c08184e9097a149c014418b83963aea014c0b70052439436e804702b900a603a80170052417c144808280531be405b856700ea01bc03b85b10316151c7d48d650ad2074c26d827d0596089c0e681bf0c5e0454014839f0f663302144c0b70ace01d40378299008e048c00685b1039f0bec08ec103035a02ac08e818b0a8e3ea46b2856903a609f405d418b839e066c8cc8187098904d60c581348383) (ReplayFast.packedGroup 6 0xca429b862d1fad007600e84cf001e209c08a8077004e1b2c01a816f027d00d603b904d08fe1254413865f0e42133c23c832304fe142c129401d8d4a001c08a88270cbe11fc390889f211e110418084cf001e007403b803505061d540498478806b209c11a86a2803b026c32f8827001215dc3df807d0eaa006c1e18283016e04fc198810f0651003e32f88270d4a045412f800f000e0114008847f0e42227c19b810d006a098400e401180120204041829900320042007c25f0d4a003406382fb01ae003c23f820b010200ec000402f832a018200ec3c303bd006e04083c30051003e12f81210d4a091c017800f04ee035c23f8080801f209c004857702fe06047028213001e01cc00e801b1bce1d446cb402f848e097c01780410fee08ea020c001025e0042017c0010d4a01dc022805102ae0c940ae809b06020ca419680b680230054413865f0d4a15dc017801104c2015c079842302ba04ec113853f003d004600a8577005e0484413865f0d4a04540a280411cae3ad4708801d002201cc6e9809d01aa034c17d801f0116196c292851d04fe1994148827880e702e403f921080af045452080d90bce05a453583590f82089a020c00102f600bc41381451be201040cb874f03261ac2020c00102f600bc0a28df104c2010416a8060808300bc09088270b1e14ac369801f0d62343c2be80fe805f00042738251065200bc0bd81e703b204a425e81971be203240848252805f094419488270cbe045470881251cae0b147c381bd23163ba46d580df034e0994084805704a500ae03b804700a2003417d813b0156089c1ff840d04a61384315834e803f000405f80f6802b0204000803b003e08848a2901d104a0104015824f005e0052020c82500ee05340b68853038610d41de401f80821dd200cc019042e209a00cc6a5003e290406c8a6b0102000401d827d0416003400c821d016600ac00ac01500e645a200fc6a501ba0204000803b0416007c00640dd810612f42ac8001007609f416f8061043a02cc015401f81f6001c44f8081000200ec0678a6b04fa163c077801f01da037422b81b700ee011c01383010f4e03e2077c081000200ec15f8123016600bc09840198102000407b874f02d2128c18380ef016e006407e80150cf903f616f806081df002c03c84bd22b20b7c2418f6881db0204000803b0432451206ec0f7001240b405fc301003202da059c0cf14d635ec07b80f50442035c03b845708b21a9c006804722b200642718f3a8077020c14b8299007601b613580e505b5010616f801f802a00bc00f402b87d201045358d7b02b603dc07e81c10056020c00c806d1dda374c0c18d6105aa02e4368844f09a20bcc1bd874d082a467a036c04107d203d403682df1bc5021613084e6805701040158ed480e701045358d7b01ee0f0400a808101060a6400c8f46805f002c1e0807700e60eec1cb802f0442037407b8d85013602fc05c8081010600ec14c8d0f0cea0064179825907ba0bac1768cff098224e201dc08305320af2017c0f71b0a03d43aa8041005e48845298a6b0076070404082bd003203b46ee403b822a0d6417d810d080500be02080f71b0a026c0408083053211ec687801902263b54389872b0056021c4c584f0805703d4017401f802a002c00f81310056021401d80ee810b03d402880470166003406382fb010a02ac105818c80570054005801f0262484c2eb802b01ea163c0e18f9b019e04042f680470166003417d8c5e8203484c6c28a4701f303dc01d8ec70102399c76d8f4b0d6e36f200fcf412426054200ac00b003e00547d480f910a61d3c21d40f9802a007c520800b026e197c3a780f701b205a42f387210bae020404184a30e2a072414c80b70032149c0ca40b781f2382a00ac01f00160f042e285cb013602dc19480770aee04b40408331002a03e60bd8e2e816f172c2e283c1003e002c6c2809b148201dc0b280410bce343c05b8081002902de6c2809b02fe03e405b80f705ba006479e40f99afa03dc16e8018816f045407c833103a20d64017c06d1bb9007e005801f078217142e5809b104e0d7c03b8d8501ba0cc4017817102fe3a7200fc00b003e209c34980f70b62020c14c80b705920f940b0806f020a04040fc82af05860f341258244820303941cd83a502020f72082c29b07360e941d78101a046026a05bc00b0c260d2200fc00b003e3d940818d2706be02dc1a980dd01360ccc077c081193102de005801f020611543b08435094612847b28115032a163431786230caa133200fc10102da053c1238217053a007c12280b6818b03941ee403b81060a64271400b801617442e685bd0b8e07dc0fd8071031603bc0828f65018a00ec2fe40c581f203142fb403b80e2002c2de81f70b8e17342e881fb00ea062c0828f65023a026c32c822d024e0fe401d830708560d5c2068405062e141426987fb02b900ee00585c703f607dc2de85cd0ba201c40c581051eca049c03a811d0136196407784a109520464269803b131e423c1b081ba823308e408c411d863e0c0c25181690cce17f41998382820b01d41a9809b023e047442981050355047e03a8353013604d442981ab162e05e408f413586a6026c33d811f030207aa08fc7071e75047608e8333065a34c40c08d7c823b04740c08e2d1c7a34d41c48d9c823b)) (q (ReplayFast.packedGroup 6 0xdd20d7c3990616069c38c8745020e0a6c0fc83350c6e20ea0d5c0cb018204b40d5829b03f20cd444a83aa835704b406081a5020e1d1438c81a7018b0ebc12b80c4834f22b43f9805d094d0696065819f84920b22065c48f020a02ac049847f099e15ac070802f093a032c06780d7010e067c05a8321094a101c1a581a18abe103a05ac16b0c0e0ebc05a828e833f10a4213831d04f601ea065c19f0852109c21f809f0c0e032a0cfc8a3075e0014203412587360e94247803d024a03120c9c14d028e004a079c05101e5064608d8006831f10740028210831b0a5c244406d88ba01b20c4cef11d8a192c77641198b1e212a024c1190091061e2c782ee8307163c8f440f381e6012205bc26d016d044e2c781128117022c024412982520122097c12f009104161e180488053163c014402f805e012200bc017009100f60828048803709b400d4011807a004201dc26d0075048e09180488303163c0d9411b82360122057c0af00910596136816482fb163c150417b84da12c20bcc26d095505de2c781fe82eb163c0f041718b1e11f20b7c58f08f105b6235801082d345140084089811200420b3c58f05c905862c7845082bb154c0084091812200420adc58f09590566687801082af45a402441518c8e00420a7c645002105362e28048829716c402441478b7e0122067c0cf0021051610780108063163c01841438b1e0b7a0a0c20b002104fe2ac81ee82330134909811882431d3c7db805681433ea43a7806c802700240098171014104662ee8103024504362ed804881ff13b4154811881f71b7441340eb8c1e0652025c0eb0096043409040b38cfe0042005c00b009100961878411004a03ea011c023017902860cc80b3014100ce09f803281e703cc07f811c827f09cc138826f1d0504f66df8dbb0b2236f2049c093009104e612e8005063904de08a81468243026c0cc815901da35ea080c00b0acd03e62ee804881d303e402440e188fe076c24a4025804a02f2060c3bb009101b622685d7009100ce1438010805b0ab407e8100802300cc0168010806701b4019409988fe0362016c02d01d2026205cc0f300910266060802c806700cc0f98033005a038c4ea4033805a00cc07080330132012401680b1015e02e204cc58f005a00cc52582f9024100ce173826b005a0b8c0728004805b02641708033026e0b84016892a826f24a4170891d0b1e0642098c2ad01fa0e4a036c06d08fe10cc52184951fae012404c812102ea038c49440c181ca09aa036c09905c209ac0368a43026101b613583e506fe0264170806d02620f44024847f0866125422381f301821dc4171406d80da04d623f843307721252036c09900da0b82098c0e5002104be1898198825b0c4c02440ab9486012204cc4cf002202641318043037201d4051842f001a02ac09680e7025d026604b84cf002209241318009038e10bc12680c3013204be1bf82e30922080a04cc09901ba2baa096c26b135e02660088ad505320262061c02b0372030a070c0e900210266008809915ae039c0084099825a026421780e1107d04b61f2809980222b54019812d0022039c131801113a618242f983c501321f241b589c8825b004407389cc825303fc093c2ad021d004609482db006625c456c82db139e0a9c1148a4f024e002c120801103ca3ada093c2db024e2d32094c2db002200240268032824f06445b24125855a0e4a090c9d50322272208fc0c9023b037c156809a81eb0ab41c7405380a61442045c0f50115015602a8f0e80cb1064032411b8b7e07d208cc20d059d032e15b80ca822f0c7c1804113863e14da04dc3570135043e1a7809a82030d4404d40ff8766026a07ec3b5013503ee1a1809a81f314ac04d40f38a4e026a028c051013503be28d809a808f011c04d40ed8856026a075c3170135037e21b809a80930f2c02440dd85320022024c049016212f2024c0df01ba0f54133804901ce03ac0764049852a012411740ed81ce1fa42178a1281d728942008a2081bf0f5455a833c81bb098c25e40d99f1a026a064c52d013503061df809a817f045c08d40b9891e11bc05289d702d62dba05bc0c1059a0e52059cb17065a0ccc6a640a19d423a6c1978d5080270d4c04d80a10166004c6ae40b3865a0ccc6ad40a186a6028404d407f86a6026c00480b300fe02dc1978d5f02f634d205bc5651da502ce1a9809b001202cc05b83330ac2004a05bc563001102ce19683311f4d028676c8d5f065e3b4a045c4d9014101fe719817b1db101ce25a846912ca038c1bb405f9ebe36441988f4680af052c2fe405380a618b471c4053824a18b4734404f85260022020c05f001100fe01f8f16806b0ec404d402f891e126c05780a48037030416683cc8023006c008402b8872026a00fc297064100760a6825280370a4c14c8b64803307e414c8c4080230cd414b82da801f13e427a8392800f1a9400380c705f63f9c00888270d4a001c17d80c7001e01dc192801900a6098c075813f1f363d9c1b385d70461006600386a502ba013c01580810106069400c40118d4a001c00680ab04761a94003800d01220042003c01b000e00440408083008e000414c803b1a1e007a00dc00704c600ba003c6a5000e0454413865f08fe1c8444f908f08820c0404d84cf001e0074004857700fa006c1e180b70662) (ReplayFast.packedGroup 6 0xce02f80eb0196065410d8223044a018405a8071191a00cc7a68215049a04ea075c05f002e088c075405f8bfe088c314862b04c603cc03080670053138403c802900be0662019c1a9036200ca079c2230c5203ae03a806180ce018203bc07700ce02b47aa406d89ba01b4846815e8007046400140e9827e000a06ec1870005036e0c1800281ab04f400140d38226000a014c0290005023e0478002819b067400140cb8302000a063c5a50005031615c800281830fd400140bd82fa000a05dc3ef000502e61198002816f15d400140b582ee000a059c175000502be2428002815b05c400140ab8742000a052c5a70005028e19c800281431aa4001409f9006000a04ac16f0005024e1c08002811b16b4001408b909a000a044d17f00050206539800280ff1974001407d8fc6000a039c167000501b60b0800280cf1554001406582b6000a02ed05d0005016e3c4800280b31e0c00140559f82000a026c5af0005012e7f480028093346c001404783ce000a022c1dd0005010e0f48002808315cc001403f8ae2000a01ec55b000500c62ab8002805f0e740014027874e000a012c3a90005008e2d4800280433e94001401d8a1a000a00dc509000500662d58002802f00c400140158286000a008c0030aaa078a005d03d03f1000e0088003091e04140558093099e15ac07080af014a11bc0b18299022e038c5078aed1431000e008800b002a037414c8019010200041308002802b002c13180828017002c00a80110532037400c82c8802b002c0088a2701ce30f2005c00b0146004400a800901ba0b740418b25085e009c073825f012e285c00389991eca349c36f812f0a1e0f4a00ac00b0146004400a80830086006400682930121005600580a300220a6400c80f70102000400180510502011400a80c7001a01cc1e78481012a04dc1f340038016040c0018016803301340c58022802b157c17b8064802700ec0ac40118022004c00c8009004a018c14b81588023006c0098019004a002c0088217002900466bd80090016028c08187050326015407b807300760bdc008812d017a03a4025401b8026006400480250016048c031829702b2001c0c8814d0dba01fa009c0190012006c005848f020a02ac23f86cb0ad6038403e801f022e033c06b8013000e051c03f4013843a05b40a8814f2456022c036801280330094005801b003202ac010801d000d0086082847f00161b2c2b580ab0146265c0a384df004200bc06b827504a500be0698148804311fc24a83f709161c14081922b004203347ca401980160064091921300ee03e4221810c803301dc0128063005e0a5c012800b01460064022803d0023033c00682fb0282035c05980110e0a02ea01ec0a3000e00540a0800c803300bc14b8159004a01cc07b8081019e00dc00580a30032001c6bd8015043a087c0a080d71bbe003422b804722b2259c1d283aa8033002c037802509ce00bc14b815900e60f1c07b801b035a051c0a586dd020647dc06d8253024a00f431782f303da006420d8a8d20221e3c1008795061206147bf86c1021d00be0128083010200040a3818b0002009407b800b0146006c0228051018e0a045358073078e0bdc20b8f091e160e94193829b03da1e3c0fc40258016028c0128027009a010c011800d0316098c0c68090804f002c051842f0dba009c091811b029a01fa013c25f0205009600580a3085e05cc0918d7b004600241268263012e097c24486df1a4e06240bf805f0185008e005812300ee012200dc2490496006c011800b032a048c040824700163d94693810302120aec03b80f88047006c00580a3091e0414055847f0d9612541fd802f004e035c06780c700460092013c105091e02ac24e80e10ad6024c043803f0852009c14f403f890e027c01f8427063a01ec30383da807f05ac19084070696157c1584025811a007e14b8139003d008e03380450159006e00d82c10016028c1638023085e133c12b82b5055e0a8c2f98195040602f2011c01b054a065c00d82c1020a02ac049856b01c20a8c05a81fc8037006c18e84290016028c065845b083a0b0c31b84750046109c0ca8607083e039405e812b0f220bfc1cb842f0092055c08b80408047006c065842904ae0162010c0a30222003402280128037002c0658025003606940348195020e0e943a287191fc6008406081a7068a0ebc47983ea8043055c01f401b804a008c30981ab00ba095402d800b0042006c09140218206214c05b80888037095c02d818500360594520874f028a008200dc00b011a006c044c0cf01110096065800b014604b410480bd032a03ac30982570172037c02e811d014204a424680f3055a009421680fa817b002c096812b02ae1dd4229810301d20432013c25b04ba157c31b87d1051d008e065800b0146009c0114069831e0a6a013c08701a603547ef808114d6184c24480730be6009a011c00b00ba06ac011807d00d20bea011c00b034a095c02e81ab019609d40114027810601cc20b907d0d6a18dc0fc4023817a008c013915901a6119c520819b0076022202ec1a50196017406283aa80bb06ac06581a5035e02e406f805d036612ec12b82ea83670e6c239835d0af20cec1f690a509de0b0c12e405d86ba0a6c0fc8335058601742bc847b12421e543cc87110e3e0e2c184810f05ea))) (q (q (ReplayFast.packedGroup 6 0x98451340118202002c01380110012001c4cc4011803a00f47a5400f8202002c00480710722009c003800f01aa004405e8999003a3d2a008c00903e202f452089ab1d46068c7a8400f801601c41c8845707260c241fd8027001e07c45208056801f00240058507000e003c06983e1026a287450b810701520e1a003c00b0022141c00381d70042009c00d856d00321db43a68107000a007c0048003099e04d4009401b8036001c038888f0029008604c801f802a006e00580090d96006c012808304c62c9200dc007002f002c080803d1ea900460058003002e009c00886cb01ce3d3c00e8009164a09a40414017801202641568017013600ac041401780ea001a008c01508fe0252003c003001600240088067008600f476d8027004a02640028c3d000e037c7b28d27024d004600580090006004424784cf026a0014009c0e312f90046004800b00060044028811f00262c9401280431dbd004e028811f03290046001800b004e019c0218010801f003c06e4011807a3b6a006c0e300050026008800380120f94009800303f20b3c1c28009000604d400683ea8027002c004801301be00942398003002e1e043a38711015a0dc41b982f506b60d741f580fd005a01bc07a40178012000c1f283848027002c23980550e8e000c16882cf006202e41c284bb085e0baa006c00b0042026404380cc8013005c247849d0007002c00680030036002412c801f091e126c09a83dd015e004a00fc00b0012000c006817900360bcc01d80ba8013002c267801b04c6002200dc00b001a190c00182fd08ca05ec267842f066a0cac2398025082a1e4434f860b0052095c22f400d8036097400f801b001a095c244400d8016006c00f84cf066a00940678fdd06561e043a2800d08be182c07f807f068a01ac00580250f021d1c20a84770f2244f4225856d06de04c200dc0030036098c00fc00b00060bf404786370036096412582ed1fb61e543cd83e50e9a0dec05c809905e600943c0401b8016002424784cf09350036006801b002e098c005800305fa0a941798259020e3f9402c401b801600340138003099e0bf4152808f04b201140208023204e016200bc03300150036006800b013200ca006c00d0132098c005800305fa0bcc04983dc801b03f4005800d002a000c00b811d00ee00940dc82f2802f002c06480ef0a0e123406f8015002e009468280bf00ee00b46c3801f1eca014c188401780160abc19a80b3008218dc05287671fc6012c14d40038016000c3098017003600ce00484888037002c23f816b230640e412e828f0116076a001c033013200cc00d80b10052020c0058003075e024c14d4003801600c400a8003072e00dc03b8034806f03941d54035801618dc23d803101be0d7406380b70a0e1c3c3c2836d0c9a0bd42f4840b01e1000e005801501ca0eac017803f1eaa3d5c0d680028067002c00d80b1004e00d401b80150052036c0318d870066039401c826108c100de005801b006e011c12e8345013e016c22f871d0e16028c12a8310808f002c018847b0042021c023804d07ca0fc2026c00b06160312023c00b0062030201bc00b004e0c8400b8407006200848c1835d010e0e8c1a540358016009c00d8035002e01da01ac0b1006a04cc0314035806e00cc02383e50069011e00586370062109417b80b90e121e541f18fdb04960eb201ac00b07e2024c09983768067002c1d78093007e0a6c0d080a1051d007e00580df01fa00b4036805c8037006c00f402980160024190401f801a005405882c90106002c018800d00ce0f9400f805109ce011c356401f81fa037c01690bb0239006e00580b1004e006c00a80770592020c01880671b2200e4042401b88fe0ee404a400d806a0382005c00d00160c72006c00d0016280a006c00d01c6002c60384cf0016255a006c00b01ce280a005c0110812007c210806701d2002c17f84cf085e025c048841d00f6232c0068263014e109c06186090be60202005c06701d2007c210815900f6232c019841d08fe03640108029010e109c304801b00160f62019c0b101a100a600f842108fe036409a845b087e18dc055401f803e092417f401f803e11fc0108067012a01e41108006804311fc06b806701d2033a00fc0b101ed002e2f485f319be01ea004c011001201a4012815900160a7c1a587810e8a3f8c0cf8237202208fa005c02508f62024005874b051e1da400f8379048e023418c401f90121d147f190110709002e23d802510121d1c0188d1480130044004800b003e17cc10880250f021d147f182c9049208dc81e823e803f0024008800b08f6007c0108377004a202420f87490e7e00a412f8249021601f41bc40298012004400f84f1004311ec37f8481013a03b40138069101201343a4401f84220d2c37f8adb01d9002e31e847b006219343c2878d1fc61d34005802501121e0440484130dfe0d2a005c01f001607b200fc24b00d1004e050837a8013002426a805f00260554069806500e6008407683c909ee13e408a8411085e082412940138446004a004c2230012004e0338006801300a412f8223044a017c0a98009091e11fc00f8168801300240ca80128053017c00b8028803f0024149801e805300a4111805f0d96460c03c84df000d00a602f803301d6032c0ca82230027018403380130051) (ReplayFast.packedGroup 3 0x2e4005403780122c9201ac09f00150016002800a80670bdc005403188e6002a017c0090fe1000e1498002805b010c001402b807a002a014c02f00150096012800a804f002460e402380122602010c00912c1007e00488e0803b00244be401b8012245200cc00912e5004e07380028023002450b400f80122872003c0fd000600240078099000e01c403a80f5009e115c0ae8082800f002c004800f000e026450e80250021003e0058007004e003c008c00300ce010c05e8eda801f002c0048027000e075c007856d0022141c00980d3026a00643b6874d020e2872009c1f102410046004800b000e004403380bd0092)) (q (ReplayFast.packedGroup 2 0x11fc003809502b2004401980128013002c05880088017002c00780188027001c03c802b005a019c08b8ed48017004c005400f84c600da005c00f0062001c02a8747005e002421780110056002a003c099005a00ac0338007002a3bb2003c0070132009403c8015002d00960128029004d002600480828017) (ReplayFast.packedGroup 1 0xe002424784cf0002007c002801d0496008c00d8035026a0082000c00d00ce00ac00080030012))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27896 : (runProg 6 (evenMask 217) (s27896,get4 s27896 0) p27896).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1.H2 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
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
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1609 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1628 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1633 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1639 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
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
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1843 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1844 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1857 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1944 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1946 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2002 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2008 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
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
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2074 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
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
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2199 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2211 := (m.upC 42 0 [43, 46] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2227 := (m.upC 42 1 [43, 46] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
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
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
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
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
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
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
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
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4113 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4581 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4609 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4610 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4705 := (m.poolC true [47, 62] [16] 0 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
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
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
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
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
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
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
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
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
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
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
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
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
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
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6388 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6585 := (m.poolC false [29, 53] [40] 0 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6587 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [30, 39] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6637 := (m.poolC false [33, 53] [40] 0 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6697 := (m.poolC false [53, 63] [40] 0 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [30, 33, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h22 h64 h70 h72 h78 h79 h90 h92 h94 h126 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u69 := (R u78 (R u72 (R u70 Z275 70) 72) 78)
  have u66 := (R u78 (R u72 (R u70 Z284 70) 72) 78)
  have u86 := (R u78 (R u72 (R u70 Z287 70) 72) 78)
  have u102 := (R u78 (R u72 (R u70 Z288 70) 72) 78)
  have u14 := (R u78 Z671 78)
  have u80 := (R u16 Z777 16)
  have u26 := (R u90 Z1307 90)
  have u28 := (R u92 Z1413 92)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s27896 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4302,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1254,(R (R Z5289 u79 79) u102 102),Z1254,Z1254⟩,⟨(R u107 Z2232 107),(R (R Z5827 u102 102) u127 127),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u90 Z2992 90),Z7420,(R u90 Z2992 90),(R u90 Z2992 90)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4624 u102 102),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1507,(R (R Z5396 u102 102) u127 127),Z1507,Z1507⟩,⟨(R u109 (R u78 Z2362 78) 109),(R Z6314 u94 94),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨Z3328,Z7584,Z3328,Z3328⟩⟩,⟨⟨(R u90 Z924 90),(R Z4978 u127 127),(R u90 Z924 90),(R u90 Z924 90)⟩,⟨(R (R Z1779 u66 66) u102 102),Z5677,(R (R Z1779 u66 66) u102 102),(R (R Z1779 u66 66) u102 102)⟩,⟨(R u113 Z2614 113),Z6638,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3641,(R Z7770 u94 94),Z3641,Z3641⟩⟩,⟨⟨(R u22 Z1113 22),(R (R Z5056 u126 126) u127 127),(R u22 Z1113 22),(R u22 Z1113 22)⟩,⟨Z2015,(R Z5760 u127 127),Z2015,Z2015⟩,⟨Z2820,Z6869,Z2820,Z2820⟩,Z3866⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4492,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u92 (R u90 Z1347 90) 92),(R Z5307 u79 79),(R u92 (R u90 Z1347 90) 92),(R u92 (R u90 Z1347 90) 92)⟩,⟨(R u43 Z2249 43),(R Z5851 u127 127),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R (R Z3078 u28 28) u64 64),(R Z7458 u94 94),(R (R Z3078 u28 28) u64 64),(R (R Z3078 u28 28) u64 64)⟩⟩,⟨⟨(R u43 Z522 43),Z4676,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1575,(R Z5413 u126 126),Z1575,Z1575⟩,⟨(R u113 Z2506 113),Z6392,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3433,Z7618,Z3433,Z3433⟩⟩,⟨⟨Z989,Z5006,Z989,Z989⟩,⟨Z1838,(R Z5700 u126 126),Z1838,Z1838⟩,⟨Z2666,Z6742,Z2666,Z2666⟩,⟨Z3690,(R Z7792 u94 94),Z3690,Z3690⟩⟩,⟨⟨Z1163,(R Z5225 u79 79),Z1163,Z1163⟩,⟨Z2055,Z5776,Z2055,Z2055⟩,⟨Z2856,(R Z7081 u64 64),Z2856,Z2856⟩,Z4068⟩⟩,⟨⟨⟨(R Z167 u8 8),(R Z4548 u126 126),(R Z167 u8 8),(R Z167 u8 8)⟩,⟨Z1401,Z5357,Z1401,Z1401⟩,⟨(R u45 Z2299 45),(R (R Z5868 u126 126) u127 127),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u45 Z3119 45),Z7483,(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩,⟨⟨(R u92 Z611 92),(R Z4708 u127 127),(R u92 Z611 92),(R u92 Z611 92)⟩,⟨Z1591,Z5547,Z1591,Z1591⟩,⟨Z2522,(R Z6458 u94 94),Z2522,Z2522⟩,⟨Z3500,(R Z7657 u94 94),Z3500,Z3500⟩⟩,⟨⟨Z1022,Z5022,Z1022,Z1022⟩,⟨Z1866,(R Z5716 u127 127),Z1866,Z1866⟩,⟨(R u113 Z2708 113),Z6801,(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3739,(R Z7826 u64 64),Z3739,Z3739⟩⟩,⟨⟨Z1188,(R (R Z5256 u79 79) u126 126),Z1188,Z1188⟩,⟨(R u72 Z2094 72),(R Z5792 u102 102),(R u72 Z2094 72),(R u72 Z2094 72)⟩,⟨Z2878,Z7164,Z2878,Z2878⟩,(R Z4113 u126 126)⟩⟩,⟨⟨⟨(R Z323 u8 8),(R Z4582 u126 126),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R u92 (R u90 Z1454 90) 92),Z5379,(R u92 (R u90 Z1454 90) 92),(R u92 (R u90 Z1454 90) 92)⟩,⟨(R u109 Z2322 109),Z6118,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3307,Z7539,Z3307,Z3307⟩⟩,⟨⟨Z750,(R (R Z4935 u79 79) u126 126),Z750,Z750⟩,⟨(R u92 Z1656 92),Z5653,(R u92 Z1656 92),(R u92 Z1656 92)⟩,⟨(R u113 Z2556 113),(R Z6585 u94 94),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3572,Z7678,Z3572,Z3572⟩⟩,⟨⟨Z1068,(R Z5040 u126 126),Z1068,Z1068⟩,⟨(R u45 Z1899 45),Z5743,(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨(R (R Z2781 u102 102) u126 126),Z6825,(R (R Z2781 u102 102) u126 126),(R (R Z2781 u102 102) u126 126)⟩,⟨Z3823,Z7846,Z3823,Z3823⟩⟩,⟨⟨Z1208,(R Z5272 u79 79),Z1208,Z1208⟩,⟨Z2202,(R Z5810 u127 127),Z2202,Z2202⟩,⟨(R u113 Z2928 113),Z7288,(R u113 Z2928 113),(R u113 Z2928 113)⟩,(R Z4228 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4388,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u90 Z1283 90),(R Z5294 u79 79),(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨(R u107 Z2237 107),(R (R Z5831 u102 102) u127 127),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u43 Z3009 43),Z7426,(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨Z463,(R Z4636 u102 102),Z463,Z463⟩,⟨(R Z1514 u94 94),(R Z5401 u126 126),(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6332,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3351,(R Z7599 u94 94),Z3351,Z3351⟩⟩,⟨⟨Z959,(R Z4994 u102 102),Z959,Z959⟩,⟨Z1784,(R Z5682 u102 102),Z1784,Z1784⟩,⟨Z2645,Z6676,Z2645,Z2645⟩,⟨Z3653,(R Z7776 u94 94),Z3653,Z3653⟩⟩,⟨⟨Z1149,(R Z5198 u79 79),Z1149,Z1149⟩,⟨Z2021,(R Z5764 u102 102),Z2021,Z2021⟩,⟨(R Z2837 u127 127),Z6874,(R Z2837 u127 127),(R Z2837 u127 127)⟩,Z3875⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4508 u126 126),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1360,(R (R Z5311 u79 79) u127 127),Z1360,Z1360⟩,⟨(R u107 Z2269 107),(R Z5856 u127 127),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u92 Z3091 92),(R Z7467 u64 64),(R u92 Z3091 92),(R u92 Z3091 92)⟩⟩,⟨⟨(R u107 Z548 107),(R Z4688 u126 126),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1579,Z5522,Z1579,Z1579⟩,⟨(R u113 Z2510 113),(R Z6414 u94 94),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3460,Z7623,Z3460,Z3460⟩⟩,⟨⟨Z995,(R Z5010 u126 126),Z995,Z995⟩,⟨Z1844,(R Z5704 u127 127),Z1844,Z1844⟩,⟨Z2672,Z6779,Z2672,Z2672⟩,⟨Z3708,Z7797,Z3708,Z3708⟩⟩,⟨⟨Z1175,(R Z5232 u79 79),Z1175,Z1175⟩,⟨Z2063,Z5780,Z2063,Z2063⟩,⟨(R Z2864 u64 64),(R Z7109 u94 94),(R Z2864 u64 64),(R Z2864 u64 64)⟩,Z4080⟩⟩,⟨⟨⟨Z176,(R Z4560 u102 102),Z176,Z176⟩,⟨(R u92 (R u90 Z1442 90) 92),Z5363,(R u92 (R u90 Z1442 90) 92),(R u92 (R u90 Z1442 90) 92)⟩,⟨(R u45 Z2307 45),(R (R Z5872 u126 126) u127 127),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R (R Z3153 u126 126) u127 127),(R Z7488 u64 64),(R (R Z3153 u126 126) u127 127),(R (R Z3153 u126 126) u127 127)⟩⟩,⟨⟨(R u45 Z633 45),(R Z4724 u126 126),(R u45 Z633 45),(R u45 Z633 45)⟩,⟨Z1603,Z5552,Z1603,Z1603⟩,⟨(R u49 Z2526 49),Z6476,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3519,Z7661,Z3519,Z3519⟩⟩,⟨⟨(R u92 Z1026 92),(R Z5027 u126 126),(R u92 Z1026 92),(R u92 Z1026 92)⟩,⟨Z1878,(R Z5723 u126 126),Z1878,Z1878⟩,⟨(R u113 Z2719 113),(R Z6809 u94 94),(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3760,(R Z7832 u64 64),Z3760,Z3760⟩⟩,⟨⟨Z1193,(R (R Z5260 u79 79) u102 102),Z1193,Z1193⟩,⟨(R u109 (R u107 Z2129 107) 109),Z5797,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2882,Z7215,Z2882,Z2882⟩,(R Z4118 u127 127)⟩⟩,⟨⟨⟨(R u72 Z333 72),(R Z4588 u127 127),(R u72 Z333 72),(R u72 Z333 72)⟩,⟨(R u92 Z1459 92),Z5383,(R u92 Z1459 92),(R u92 Z1459 92)⟩,⟨(R u109 Z2326 109),(R Z6136 u94 94),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R (R Z3311 u126 126) u127 127),(R Z7556 u64 64),(R (R Z3311 u126 126) u127 127),(R (R Z3311 u126 126) u127 127)⟩⟩,⟨⟨(R u16 Z796 16),Z4941,(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R (R Z1675 u80 80) u94 94),Z5660,(R (R Z1675 u80 80) u94 94),(R (R Z1675 u80 80) u94 94)⟩,⟨(R u49 Z2576 49),(R Z6590 u94 94),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3579,Z7682,Z3579,Z3579⟩⟩,⟨⟨(R (R Z1091 u69 69) u86 86),Z5044,(R (R Z1091 u69 69) u86 86),(R (R Z1091 u69 69) u86 86)⟩,⟨Z1949,Z5747,Z1949,Z1949⟩,⟨(R (R (R Z2785 u86 86) u102 102) u126 126),(R Z6850 u94 94),(R (R (R Z2785 u86 86) u102 102) u126 126),(R (R (R Z2785 u86 86) u102 102) u126 126)⟩,⟨Z3829,(R Z7850 u64 64),Z3829,Z3829⟩⟩,⟨⟨(R u22 Z1216 22),(R (R Z5276 u79 79) u127 127),(R u22 Z1216 22),(R u22 Z1216 22)⟩,⟨(R u43 Z2210 43),(R Z5815 u127 127),(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨Z2946,(R Z7402 u94 94),Z2946,Z2946⟩,(R Z4238 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4408,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1293,(R Z5298 u79 79),Z1293,Z1293⟩,⟨(R u107 Z2241 107),(R (R Z5835 u102 102) u126 126),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R Z3047 u127 127),Z7430,(R Z3047 u127 127),(R Z3047 u127 127)⟩⟩,⟨⟨(R u90 Z488 90),(R (R Z4644 u102 102) u126 126),(R u90 Z488 90),(R u90 Z488 90)⟩,⟨Z1518,Z5405,Z1518,Z1518⟩,⟨(R Z2456 u64 64),(R Z6346 u64 64),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3359,(R Z7603 u94 94),Z3359,Z3359⟩⟩,⟨⟨Z979,Z4998,Z979,Z979⟩,⟨Z1807,(R (R Z5686 u102 102) u127 127),Z1807,Z1807⟩,⟨Z2650,(R Z6697 u64 64),Z2650,Z2650⟩,⟨Z3672,(R Z7782 u94 94),Z3672,Z3672⟩⟩,⟨⟨Z1154,(R Z5202 u79 79),Z1154,Z1154⟩,⟨Z2046,Z5768,Z2046,Z2046⟩,⟨Z2841,(R Z6880 u64 64),Z2841,Z2841⟩,Z3880⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4520,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1385 u28 28),Z5331,(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u107 Z2273 107),(R Z5860 u126 126),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u92 Z3098 92),(R Z7473 u64 64),(R u92 Z3098 92),(R u92 Z3098 92)⟩⟩,⟨⟨Z565,Z4698,Z565,Z565⟩,⟨Z1583,Z5536,Z1583,Z1583⟩,⟨(R u113 Z2514 113),Z6428,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3467,(R Z7629 u64 64),Z3467,Z3467⟩⟩,⟨⟨Z1002,Z5014,Z1002,Z1002⟩,⟨Z1853,Z5708,Z1853,Z1853⟩,⟨Z2676,Z6786,Z2676,Z2676⟩,⟨Z3715,Z7803,Z3715,Z3715⟩⟩,⟨⟨Z1179,(R Z5248 u79 79),Z1179,Z1179⟩,⟨Z2080,(R Z5784 u126 126),Z2080,Z2080⟩,⟨Z2868,(R Z7142 u94 94),Z2868,Z2868⟩,(R Z4092 u102 102)⟩⟩,⟨⟨⟨(R u72 Z186 72),Z4569,(R u72 Z186 72),(R u72 Z186 72)⟩,⟨(R u92 Z1446 92),Z5370,(R u92 Z1446 92),(R u92 Z1446 92)⟩,⟨(R u45 Z2312 45),Z5984,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R Z3181 u64 64),Z7504,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u109 Z663 109),(R Z4926 u79 79),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R (R Z1623 u79 79) u127 127),Z5567,(R (R Z1623 u79 79) u127 127),(R (R Z1623 u79 79) u127 127)⟩,⟨(R u49 Z2532 49),Z6488,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3533,Z7667,Z3533,Z3533⟩⟩,⟨⟨Z1031,(R Z5031 u102 102),Z1031,Z1031⟩,⟨Z1885,(R Z5729 u102 102),Z1885,Z1885⟩,⟨Z2734,Z6813,Z2734,Z2734⟩,⟨Z3767,Z7837,Z3767,Z3767⟩⟩,⟨⟨Z1198,(R Z5264 u79 79),Z1198,Z1198⟩,⟨Z2155,Z5802,Z2155,Z2155⟩,⟨Z2886,Z7233,Z2886,Z2886⟩,(R Z4206 u79 79)⟩⟩,⟨⟨⟨(R u72 (R u70 Z382 70) 72),Z4604,(R u72 (R u70 Z382 70) 72),(R u72 (R u70 Z382 70) 72)⟩,⟨Z1468,Z5387,Z1468,Z1468⟩,⟨(R u45 Z2330 45),Z6156,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R Z3315 u127 127),(R Z7569 u94 94),(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4946,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5665,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2588 49),(R (R Z6599 u64 64) u94 94),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3613,(R Z7687 u64 64),Z3613,Z3613⟩⟩,⟨⟨(R u22 Z1097 22),Z5048,(R u22 Z1097 22),(R u22 Z1097 22)⟩,⟨(R Z1966 u6 6),(R (R Z5752 u126 126) u127 127),(R Z1966 u6 6),(R Z1966 u6 6)⟩,⟨Z2795,Z6856,Z2795,Z2795⟩,Z3854⟩,⟨⟨(R u72 Z1233 72),(R Z5280 u79 79),(R u72 Z1233 72),(R u72 Z1233 72)⟩,⟨(R u43 Z2222 43),(R Z5819 u102 102),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2957,Z7407,Z2957,Z2957⟩,(R (R Z4246 u79 79) u126 126)⟩⟩⟩,⟨⟨⟨⟨Z88,Z4474,Z88,Z88⟩,⟨(R u92 (R u90 Z1336 90) 92),(R (R Z5302 u79 79) u127 127),(R u92 (R u90 Z1336 90) 92),(R u92 (R u90 Z1336 90) 92)⟩,⟨(R u43 Z2245 43),Z5843,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R (R Z3074 u28 28) u64 64),(R Z7454 u94 94),(R (R Z3074 u28 28) u64 64),(R (R Z3074 u28 28) u64 64)⟩⟩,⟨⟨(R u78 Z498 78),Z4660,(R u78 Z498 78),(R u78 Z498 78)⟩,⟨(R u22 Z1534 22),Z5409,(R u22 Z1534 22),(R u22 Z1534 22)⟩,⟨(R Z2485 u80 80),(R Z6368 u94 94),(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨Z3388,Z7612,Z3388,Z3388⟩⟩,⟨⟨Z984,Z5002,Z984,Z984⟩,⟨(R u107 Z1827 107),Z5695,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2661,(R Z6712 u64 64),Z2661,Z2661⟩,⟨Z3680,(R Z7787 u94 94),Z3680,Z3680⟩⟩,⟨⟨Z1159,(R (R Z5206 u79 79) u126 126),Z1159,Z1159⟩,⟨Z2050,(R Z5772 u126 126),Z2050,Z2050⟩,⟨Z2847,(R Z7073 u94 94),Z2847,Z2847⟩,Z3884⟩⟩,⟨⟨⟨Z161,Z4536,Z161,Z161⟩,⟨(R u92 Z1391 92),(R Z5339 u127 127),(R u92 Z1391 92),(R u92 Z1391 92)⟩,⟨(R u107 Z2277 107),(R Z5864 u126 126),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R u45 Z3111 45),(R Z7478 u64 64),(R u45 Z3111 45),(R u45 Z3111 45)⟩⟩,⟨⟨(R u16 Z576 16),(R Z4703 u126 126),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1587,(R Z5543 u102 102),Z1587,Z1587⟩,⟨(R u113 Z2518 113),Z6440,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3491,(R Z7653 u94 94),Z3491,Z3491⟩⟩,⟨⟨(R u92 Z1017 92),Z5018,(R u92 Z1017 92),(R u92 Z1017 92)⟩,⟨Z1859,Z5712,Z1859,Z1859⟩,⟨Z2680,(R Z6792 u64 64),Z2680,Z2680⟩,⟨Z3722,Z7818,Z3722,Z3722⟩⟩,⟨⟨Z1183,(R Z5252 u79 79),Z1183,Z1183⟩,⟨(R u72 Z2084 72),(R (R Z5788 u126 126) u127 127),(R u72 Z2084 72),(R u72 Z2084 72)⟩,⟨Z2873,Z7155,Z2873,Z2873⟩,Z4104⟩⟩,⟨⟨⟨Z300,Z4574,Z300,Z300⟩,⟨(R u92 (R u90 Z1450 90) 92),Z5375,(R u92 (R u90 Z1450 90) 92),(R u92 (R u90 Z1450 90) 92)⟩,⟨(R u109 Z2316 109),Z6016,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R Z3234 u64 64),(R Z7511 u64 64),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u16 Z727 16),(R Z4931 u79 79),(R u16 Z727 16),(R u16 Z727 16)⟩,⟨(R u16 Z1628 16),Z5578,(R u16 Z1628 16),(R u16 Z1628 16)⟩,⟨(R u113 Z2552 113),(R Z6574 u94 94),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3551,Z7673,Z3551,Z3551⟩⟩,⟨⟨Z1038,(R (R Z5035 u102 102) u127 127),Z1038,Z1038⟩,⟨Z1889,Z5739,Z1889,Z1889⟩,⟨(R u22 Z2749 22),(R Z6820 u94 94),(R u22 Z2749 22),(R u22 Z2749 22)⟩,⟨Z3799,(R Z7842 u64 64),Z3799,Z3799⟩⟩,⟨⟨(R u22 Z1202 22),(R Z5268 u79 79),(R u22 Z1202 22),(R u22 Z1202 22)⟩,⟨Z2178,(R Z5806 u127 127),Z2178,Z2178⟩,⟨Z2890,(R (R Z7264 u64 64) u94 94),Z2890,Z2890⟩,(R Z4216 u79 79)⟩⟩,⟨⟨⟨(R u72 (R u70 Z395 70) 72),Z4611,(R u72 (R u70 Z395 70) 72),(R u72 (R u70 Z395 70) 72)⟩,⟨Z1489,(R Z5392 u102 102),Z1489,Z1489⟩,⟨(R u45 Z2335 45),Z6298,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3323,Z7573,Z3323,Z3323⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4950 u126 126),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1748,Z5669,Z1748,Z1748⟩,⟨(R u113 Z2604 113),Z6616,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3619,(R Z7711 u64 64),Z3619,Z3619⟩⟩,⟨⟨(R u22 Z1104 22),(R Z5052 u126 126),(R u22 Z1104 22),(R u22 Z1104 22)⟩,⟨Z1996,Z5756,Z1996,Z1996⟩,⟨Z2807,(R Z6862 u64 64),Z2807,Z2807⟩,Z3861⟩,⟨⟨(R u72 Z1244 72),(R (R Z5284 u79 79) u127 127),(R u72 Z1244 72),(R u72 Z1244 72)⟩,⟨(R u107 Z2227 107),(R Z5823 u102 102),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u90 Z2976 90),Z7415,(R u90 Z2976 90),(R u90 Z2976 90)⟩,(R (R Z4252 u79 79) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4304,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z1278 u26 26),(R (R (R Z5290 u79 79) u102 102) u126 126),(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨(R u107 Z2234 107),(R Z5828 u102 102),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R Z2993 u126 126),(R Z7422 u64 64),(R Z2993 u126 126),(R Z2993 u126 126)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4628 u102 102),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1509,Z5398,Z1509,Z1509⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z6316 u94 94),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3335,(R Z7587 u64 64),Z3335,Z3335⟩⟩,⟨⟨(R (R Z932 u66 66) u86 86),Z4991,(R (R Z932 u66 66) u86 86),(R (R Z932 u66 66) u86 86)⟩,⟨(R (R Z1780 u66 66) u102 102),(R Z5678 u126 126),(R (R Z1780 u66 66) u102 102),(R (R Z1780 u66 66) u102 102)⟩,⟨(R u113 Z2616 113),Z6660,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3644,(R Z7772 u94 94),Z3644,Z3644⟩⟩,⟨⟨(R u22 (R Z1118 u6 6) 22),(R Z5194 u79 79),(R u22 (R Z1118 u6 6) 22),(R u22 (R Z1118 u6 6) 22)⟩,⟨Z2017,(R Z5761 u102 102),Z2017,Z2017⟩,⟨Z2823,Z6870,Z2823,Z2823⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4496,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u92 (R u90 Z1348 90) 92),(R (R Z5308 u79 79) u126 126),(R u92 (R u90 Z1348 90) 92),(R u92 (R u90 Z1348 90) 92)⟩,⟨(R u43 Z2250 43),Z5853,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R u92 Z3085 92),(R (R Z7460 u64 64) u94 94),(R u92 Z3085 92),(R u92 Z3085 92)⟩⟩,⟨⟨(R u43 Z531 43),Z4680,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1576,(R Z5415 u126 126),Z1576,Z1576⟩,⟨(R u113 Z2507 113),(R Z6400 u64 64),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3434,Z7619,Z3434,Z3434⟩⟩,⟨⟨Z990,Z5007,Z990,Z990⟩,⟨Z1840,(R Z5701 u127 127),Z1840,Z1840⟩,⟨Z2667,Z6743,Z2667,Z2667⟩,⟨Z3691,(R (R Z7793 u64 64) u94 94),Z3691,Z3691⟩⟩,⟨⟨Z1164,(R Z5228 u79 79),Z1164,Z1164⟩,⟨Z2057,(R Z5777 u126 126),Z2057,Z2057⟩,⟨Z2859,(R Z7086 u94 94),Z2859,Z2859⟩,Z4074⟩⟩,⟨⟨⟨(R u72 Z172 72),(R Z4552 u127 127),(R u72 Z172 72),(R u72 Z172 72)⟩,⟨Z1412,Z5358,Z1412,Z1412⟩,⟨(R u45 Z2300 45),(R Z5869 u126 126),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u45 Z3121 45),Z7484,(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨(R Z613 u80 80),Z4712,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1592,Z5548,Z1592,Z1592⟩,⟨(R u49 Z2523 49),(R Z6460 u94 94),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3503,(R Z7658 u94 94),Z3503,Z3503⟩⟩,⟨⟨(R u92 Z1023 92),Z5023,(R u92 Z1023 92),(R u92 Z1023 92)⟩,⟨Z1867,Z5719,Z1867,Z1867⟩,⟨(R u113 Z2712 113),Z6802,(R u113 Z2712 113),(R u113 Z2712 113)⟩,⟨Z3756,Z7827,Z3756,Z3756⟩⟩,⟨⟨Z1189,(R (R Z5257 u79 79) u127 127),Z1189,Z1189⟩,⟨(R u72 Z2095 72),(R Z5793 u102 102),(R u72 Z2095 72),(R u72 Z2095 72)⟩,⟨Z2879,Z7168,Z2879,Z2879⟩,(R Z4114 u126 126)⟩⟩,⟨⟨⟨(R Z324 u8 8),(R Z4583 u126 126),(R Z324 u8 8),(R Z324 u8 8)⟩,⟨(R u92 (R u90 Z1455 90) 92),(R Z5380 u126 126),(R u92 (R u90 Z1455 90) 92),(R u92 (R u90 Z1455 90) 92)⟩,⟨(R u109 Z2323 109),Z6120,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3308,(R Z7545 u64 64),Z3308,Z3308⟩⟩,⟨⟨(R u16 Z783 16),(R (R Z4936 u79 79) u127 127),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R u92 Z1658 92),(R Z5655 u102 102),(R u92 Z1658 92),(R u92 Z1658 92)⟩,⟨(R u113 Z2557 113),(R Z6586 u94 94),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3574,Z7679,Z3574,Z3574⟩⟩,⟨⟨Z1083,(R Z5041 u127 127),Z1083,Z1083⟩,⟨(R (R Z1939 u69 69) u102 102),Z5744,(R (R Z1939 u69 69) u102 102),(R (R Z1939 u69 69) u102 102)⟩,⟨(R (R Z2782 u86 86) u126 126),(R Z6828 u64 64),(R (R Z2782 u86 86) u126 126),(R (R Z2782 u86 86) u126 126)⟩,⟨Z3824,(R Z7847 u64 64),Z3824,Z3824⟩⟩,⟨⟨Z1210,(R Z5273 u79 79),Z1210,Z1210⟩,⟨Z2203,Z5811,Z2203,Z2203⟩,⟨(R u113 Z2934 113),(R Z7289 u64 64),(R u113 Z2934 113),(R u113 Z2934 113)⟩,(R Z4230 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4392 u102 102),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u90 Z1286 90),(R Z5295 u79 79),(R u90 Z1286 90),(R u90 Z1286 90)⟩,⟨(R u107 Z2238 107),(R Z5832 u102 102),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u43 Z3018 43),Z7427,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨Z474,(R Z4638 u102 102),Z474,Z474⟩,⟨(R Z1515 u94 94),(R Z5402 u127 127),(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u109 (R u107 Z2409 107) 109),Z6334,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3352,(R Z7600 u94 94),Z3352,Z3352⟩⟩,⟨⟨Z962,Z4995,Z962,Z962⟩,⟨(R u43 Z1789 43),(R Z5683 u102 102),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨Z2646,Z6680,Z2646,Z2646⟩,⟨Z3654,(R Z7777 u94 94),Z3654,Z3654⟩⟩,⟨⟨Z1151,(R Z5199 u79 79),Z1151,Z1151⟩,⟨Z2022,(R Z5765 u102 102),Z2022,Z2022⟩,⟨(R Z2838 u127 127),Z6875,(R Z2838 u127 127),(R Z2838 u127 127)⟩,Z3876⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4512 u127 127),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1371,(R (R (R Z5312 u79 79) u126 126) u127 127),Z1371,Z1371⟩,⟨(R u107 Z2270 107),Z5857,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u92 Z3093 92),Z7468,(R u92 Z3093 92),(R u92 Z3093 92)⟩⟩,⟨⟨(R u107 Z554 107),(R Z4690 u127 127),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1580,Z5529,Z1580,Z1580⟩,⟨(R u113 Z2511 113),(R Z6416 u94 94),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3462,(R Z7626 u64 64),Z3462,Z3462⟩⟩,⟨⟨Z996,(R Z5011 u127 127),Z996,Z996⟩,⟨Z1847,(R Z5705 u126 126),Z1847,Z1847⟩,⟨Z2673,Z6780,Z2673,Z2673⟩,⟨Z3710,Z7798,Z3710,Z3710⟩⟩,⟨⟨Z1176,(R (R Z5233 u79 79) u126 126),Z1176,Z1176⟩,⟨Z2066,(R Z5781 u126 126),Z2066,Z2066⟩,⟨(R Z2865 u64 64),Z7114,(R Z2865 u64 64),(R Z2865 u64 64)⟩,Z4084⟩⟩,⟨⟨⟨Z177,Z4564,Z177,Z177⟩,⟨(R u92 (R u90 Z1443 90) 92),Z5364,(R u92 (R u90 Z1443 90) 92),(R u92 (R u90 Z1443 90) 92)⟩,⟨(R u45 Z2309 45),Z5972,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3176,Z7489,Z3176,Z3176⟩⟩,⟨⟨(R u45 Z634 45),(R Z4728 u127 127),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1609,Z5556,Z1609,Z1609⟩,⟨(R u49 Z2528 49),Z6478,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3524,Z7662,Z3524,Z3524⟩⟩,⟨⟨Z1028,(R Z5028 u127 127),Z1028,Z1028⟩,⟨Z1879,(R Z5724 u127 127),Z1879,Z1879⟩,⟨(R u113 Z2720 113),Z6810,(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3761,Z7833,Z3761,Z3761⟩⟩,⟨⟨Z1195,(R Z5261 u79 79),Z1195,Z1195⟩,⟨(R u109 (R u107 Z2139 107) 109),Z5798,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2883,(R Z7218 u94 94),Z2883,Z2883⟩,(R Z4120 u127 127)⟩⟩,⟨⟨⟨(R u72 Z336 72),(R Z4592 u102 102),(R u72 Z336 72),(R u72 Z336 72)⟩,⟨(R u92 Z1464 92),Z5384,(R u92 Z1464 92),(R u92 Z1464 92)⟩,⟨(R u109 Z2327 109),Z6140,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R (R Z3312 u126 126) u127 127),Z7557,(R (R Z3312 u126 126) u127 127),(R (R Z3312 u126 126) u127 127)⟩⟩,⟨⟨(R u16 (R (R Z801 u8 8) u14 14) 16),Z4942,(R u16 (R (R Z801 u8 8) u14 14) 16),(R u16 (R (R Z801 u8 8) u14 14) 16)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5661 u126 126),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2578 49),(R Z6592 u94 94),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3589,Z7683,Z3589,Z3589⟩⟩,⟨⟨(R (R Z1093 u69 69) u86 86),(R Z5045 u126 126),(R (R Z1093 u69 69) u86 86),(R (R Z1093 u69 69) u86 86)⟩,⟨Z1955,(R Z5748 u126 126),Z1955,Z1955⟩,⟨(R (R (R Z2786 u86 86) u102 102) u126 126),(R Z6851 u94 94),(R (R (R Z2786 u86 86) u102 102) u126 126),(R (R (R Z2786 u86 86) u102 102) u126 126)⟩,⟨Z3830,(R Z7851 u64 64),Z3830,Z3830⟩⟩,⟨⟨Z1219,(R (R Z5277 u79 79) u102 102),Z1219,Z1219⟩,⟨(R u43 Z2211 43),(R (R Z5816 u126 126) u127 127),(R u43 Z2211 43),(R u43 Z2211 43)⟩,⟨Z2947,Z7403,Z2947,Z2947⟩,(R Z4240 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4412,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1299,(R Z5299 u79 79),Z1299,Z1299⟩,⟨Z2242,(R (R Z5836 u102 102) u127 127),Z2242,Z2242⟩,⟨Z3052,Z7431,Z3052,Z3052⟩⟩,⟨⟨(R u90 (R u78 Z491 78) 90),(R (R Z4648 u102 102) u127 127),(R u90 (R u78 Z491 78) 90),(R u90 (R u78 Z491 78) 90)⟩,⟨(R u22 Z1521 22),(R Z5406 u126 126),(R u22 Z1521 22),(R u22 Z1521 22)⟩,⟨Z2482,(R Z6348 u64 64),Z2482,Z2482⟩,⟨Z3366,(R (R Z7604 u64 64) u94 94),Z3366,Z3366⟩⟩,⟨⟨Z980,Z4999,Z980,Z980⟩,⟨(R u107 Z1815 107),Z5690,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2651,(R Z6698 u64 64),Z2651,Z2651⟩,⟨Z3674,(R Z7783 u94 94),Z3674,Z3674⟩⟩,⟨⟨Z1155,(R Z5203 u79 79),Z1155,Z1155⟩,⟨Z2047,Z5769,Z2047,Z2047⟩,⟨Z2843,(R Z6883 u64 64),Z2843,Z2843⟩,Z3881⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4524 u102 102),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1386,Z5335,Z1386,Z1386⟩,⟨(R u107 Z2274 107),(R Z5861 u127 127),(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z3099,Z7474,Z3099,Z3099⟩⟩,⟨⟨(R u16 Z566 16),Z4700,(R u16 Z566 16),(R u16 Z566 16)⟩,⟨Z1584,Z5537,Z1584,Z1584⟩,⟨(R u113 Z2515 113),Z6430,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3472,(R Z7632 u64 64),Z3472,Z3472⟩⟩,⟨⟨Z1005,Z5015,Z1005,Z1005⟩,⟨Z1856,(R Z5709 u102 102),Z1856,Z1856⟩,⟨Z2677,Z6787,Z2677,Z2677⟩,⟨Z3716,(R Z7807 u64 64),Z3716,Z3716⟩⟩,⟨⟨Z1180,(R Z5249 u79 79),Z1180,Z1180⟩,⟨Z2081,(R Z5785 u127 127),Z2081,Z2081⟩,⟨Z2869,(R (R Z7144 u64 64) u94 94),Z2869,Z2869⟩,Z4096⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4570,(R Z191 u66 66),(R Z191 u66 66)⟩,⟨(R u92 Z1447 92),(R Z5372 u127 127),(R u92 Z1447 92),(R u92 Z1447 92)⟩,⟨(R u109 Z2313 109),(R Z5996 u94 94),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R Z3182 u64 64),Z7506,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u78 (R u70 Z702 70) 78),(R Z4927 u79 79),(R u78 (R u70 Z702 70) 78),(R u78 (R u70 Z702 70) 78)⟩,⟨(R (R Z1624 u79 79) u127 127),(R Z5571 u127 127),(R (R Z1624 u79 79) u127 127),(R (R Z1624 u79 79) u127 127)⟩,⟨(R u113 Z2549 113),(R Z6492 u64 64),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3545,Z7668,Z3545,Z3545⟩⟩,⟨⟨(R u92 Z1032 92),(R Z5032 u102 102),(R u92 Z1032 92),(R u92 Z1032 92)⟩,⟨Z1886,(R (R Z5730 u102 102) u126 126),Z1886,Z1886⟩,⟨Z2737,Z6814,Z2737,Z2737⟩,⟨Z3771,Z7838,Z3771,Z3771⟩⟩,⟨⟨Z1199,(R Z5265 u79 79),Z1199,Z1199⟩,⟨Z2175,Z5803,Z2175,Z2175⟩,⟨Z2887,Z7234,Z2887,Z2887⟩,(R Z4208 u79 79)⟩⟩,⟨⟨⟨(R u72 (R u70 Z383 70) 72),Z4608,(R u72 (R u70 Z383 70) 72),(R u72 (R u70 Z383 70) 72)⟩,⟨Z1471,(R Z5388 u126 126),Z1471,Z1471⟩,⟨(R u45 Z2331 45),(R Z6168 u64 64),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R Z3316 u126 126),Z7570,(R Z3316 u126 126),(R Z3316 u126 126)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4947,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5666,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2591 49),(R (R Z6600 u64 64) u94 94),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3614,(R Z7701 u94 94),Z3614,Z3614⟩⟩,⟨⟨(R u22 Z1099 22),(R Z5049 u126 126),(R u22 Z1099 22),(R u22 Z1099 22)⟩,⟨(R Z1967 u6 6),(R Z5753 u102 102),(R Z1967 u6 6),(R Z1967 u6 6)⟩,⟨Z2796,Z6857,Z2796,Z2796⟩,Z3858⟩,⟨⟨(R u72 Z1235 72),(R Z5281 u79 79),(R u72 Z1235 72),(R u72 Z1235 72)⟩,⟨(R u43 Z2223 43),(R Z5820 u102 102),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z2958,(R Z7410 u64 64),Z2958,Z2958⟩,(R (R Z4247 u79 79) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z4476,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u92 (R u90 Z1337 90) 92),(R Z5304 u79 79),(R u92 (R u90 Z1337 90) 92),(R u92 (R u90 Z1337 90) 92)⟩,⟨(R u43 Z2246 43),Z5844,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R (R Z3075 u28 28) u64 64),(R Z7455 u94 94),(R (R Z3075 u28 28) u64 64),(R (R Z3075 u28 28) u64 64)⟩⟩,⟨⟨(R u90 Z501 90),Z4664,(R u90 Z501 90),(R u90 Z501 90)⟩,⟨Z1572,(R Z5410 u126 126),Z1572,Z1572⟩,⟨(R Z2486 u80 80),Z6372,(R Z2486 u80 80),(R Z2486 u80 80)⟩,⟨Z3412,Z7613,Z3412,Z3412⟩⟩,⟨⟨Z985,Z5003,Z985,Z985⟩,⟨(R u107 Z1828 107),(R Z5697 u127 127),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2662,Z6735,Z2662,Z2662⟩,⟨Z3682,(R Z7788 u94 94),Z3682,Z3682⟩⟩,⟨⟨Z1160,(R (R Z5207 u79 79) u127 127),Z1160,Z1160⟩,⟨Z2051,(R Z5773 u127 127),Z2051,Z2051⟩,⟨Z2850,Z7074,Z2850,Z2850⟩,Z3885⟩⟩,⟨⟨⟨(R Z162 u8 8),Z4540,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R u92 Z1393 92),Z5352,(R u92 Z1393 92),(R u92 Z1393 92)⟩,⟨(R u107 Z2278 107),(R Z5865 u127 127),(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨(R u45 Z3113 45),Z7479,(R u45 Z3113 45),(R u45 Z3113 45)⟩⟩,⟨⟨(R Z589 u28 28),(R Z4704 u126 126),(R Z589 u28 28),(R Z589 u28 28)⟩,⟨Z1588,Z5544,Z1588,Z1588⟩,⟨(R u113 Z2519 113),Z6442,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3495,(R Z7654 u94 94),Z3495,Z3495⟩⟩,⟨⟨Z1018,(R Z5019 u126 126),Z1018,Z1018⟩,⟨Z1862,Z5713,Z1862,Z1862⟩,⟨Z2681,Z6793,Z2681,Z2681⟩,⟨Z3733,Z7819,Z3733,Z3733⟩⟩,⟨⟨Z1185,(R Z5253 u79 79),Z1185,Z1185⟩,⟨(R u72 Z2085 72),(R Z5789 u102 102),(R u72 Z2085 72),(R u72 Z2085 72)⟩,⟨Z2874,Z7158,Z2874,Z2874⟩,Z4108⟩⟩,⟨⟨⟨Z317,Z4576,Z317,Z317⟩,⟨(R u92 (R u90 Z1451 90) 92),Z5376,(R u92 (R u90 Z1451 90) 92),(R u92 (R u90 Z1451 90) 92)⟩,⟨(R u109 Z2317 109),(R Z6028 u64 64),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R Z3235 u64 64),(R Z7534 u94 94),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u16 Z729 16),(R Z4932 u79 79),(R u16 Z729 16),(R u16 Z729 16)⟩,⟨(R u16 Z1633 16),(R Z5579 u126 126),(R u16 Z1633 16),(R u16 Z1633 16)⟩,⟨(R u113 Z2553 113),(R Z6580 u94 94),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3553,Z7674,Z3553,Z3553⟩⟩,⟨⟨Z1042,Z5036,Z1042,Z1042⟩,⟨Z1890,Z5740,Z1890,Z1890⟩,⟨(R u22 Z2750 22),Z6822,(R u22 Z2750 22),(R u22 Z2750 22)⟩,⟨Z3800,Z7843,Z3800,Z3800⟩⟩,⟨⟨(R u22 Z1203 22),(R (R Z5269 u79 79) u102 102),(R u22 Z1203 22),(R u22 Z1203 22)⟩,⟨Z2179,Z5807,Z2179,Z2179⟩,⟨Z2891,Z7273,Z2891,Z2891⟩,(R Z4218 u79 79)⟩⟩,⟨⟨⟨(R u72 Z398 72),Z4612,(R u72 Z398 72),(R u72 Z398 72)⟩,⟨Z1490,(R Z5393 u102 102),Z1490,Z1490⟩,⟨(R u45 Z2337 45),Z6300,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3324,Z7574,Z3324,Z3324⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4969,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1749,(R Z5670 u126 126),Z1749,Z1749⟩,⟨(R u113 Z2605 113),Z6620,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3620,Z7714,Z3620,Z3620⟩⟩,⟨⟨(R u22 Z1106 22),(R Z5053 u127 127),(R u22 Z1106 22),(R u22 Z1106 22)⟩,⟨Z2002,Z5757,Z2002,Z2002⟩,⟨Z2810,Z6863,Z2810,Z2810⟩,Z3862⟩,⟨⟨(R u72 Z1246 72),(R (R Z5286 u79 79) u102 102),(R u72 Z1246 72),(R u72 Z1246 72)⟩,⟨(R u107 Z2228 107),(R Z5824 u102 102),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z2986,Z7417,Z2986,Z2986⟩,Z4286⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4376,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1279 u26 26),(R (R (R Z5291 u79 79) u102 102) u127 127),(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨(R u107 Z2235 107),(R Z5829 u102 102),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z2999,Z7423,Z2999,Z2999⟩⟩,⟨⟨Z455,(R Z4630 u102 102),Z455,Z455⟩,⟨Z1510,Z5399,Z1510,Z1510⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6320,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3337,(R Z7597 u94 94),Z3337,Z3337⟩⟩,⟨⟨Z936,Z4992,Z936,Z936⟩,⟨(R Z1781 u66 66),(R Z5679 u127 127),(R Z1781 u66 66),(R Z1781 u66 66)⟩,⟨(R u113 Z2617 113),(R Z6670 u64 64),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3649,(R Z7773 u94 94),Z3649,Z3649⟩⟩,⟨⟨(R u22 (R Z1121 u6 6) 22),(R Z5196 u79 79),(R u22 (R Z1121 u6 6) 22),(R u22 (R Z1121 u6 6) 22)⟩,⟨Z2018,(R Z5762 u102 102),Z2018,Z2018⟩,⟨(R Z2834 u127 127),Z6872,(R Z2834 u127 127),(R Z2834 u127 127)⟩,Z3873⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4498,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u92 (R u90 Z1349 90) 92),(R (R Z5309 u79 79) u127 127),(R u92 (R u90 Z1349 90) 92),(R u92 (R u90 Z1349 90) 92)⟩,⟨(R u43 Z2251 43),Z5854,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R u92 Z3087 92),Z7464,(R u92 Z3087 92),(R u92 Z3087 92)⟩⟩,⟨⟨(R u107 Z542 107),Z4682,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1577,(R Z5416 u127 127),Z1577,Z1577⟩,⟨(R u113 Z2508 113),Z6402,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3437,Z7620,Z3437,Z3437⟩⟩,⟨⟨Z992,Z5008,Z992,Z992⟩,⟨Z1841,Z5702,Z1841,Z1841⟩,⟨Z2670,Z6745,Z2670,Z2670⟩,⟨Z3696,(R (R Z7795 u64 64) u94 94),Z3696,Z3696⟩⟩,⟨⟨Z1167,(R Z5229 u79 79),Z1167,Z1167⟩,⟨Z2060,(R Z5778 u127 127),Z2060,Z2060⟩,⟨(R Z2861 u64 64),(R Z7098 u94 94),(R Z2861 u64 64),(R Z2861 u64 64)⟩,Z4076⟩⟩,⟨⟨⟨(R u72 Z173 72),Z4556,(R u72 Z173 72),(R u72 Z173 72)⟩,⟨(R u92 (R u90 Z1440 90) 92),Z5360,(R u92 (R u90 Z1440 90) 92),(R u92 (R u90 Z1440 90) 92)⟩,⟨(R u45 Z2301 45),(R Z5870 u127 127),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u109 Z3150 109),(R Z7485 u64 64),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨Z618,(R Z4716 u126 126),Z618,Z618⟩,⟨Z1599,(R Z5549 u126 126),Z1599,Z1599⟩,⟨(R u49 Z2524 49),Z6464,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3505,(R (R Z7659 u64 64) u94 94),Z3505,Z3505⟩⟩,⟨⟨(R u92 Z1024 92),Z5024,(R u92 Z1024 92),(R u92 Z1024 92)⟩,⟨Z1875,Z5720,Z1875,Z1875⟩,⟨(R u113 Z2713 113),(R Z6805 u64 64),(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3758,Z7828,Z3758,Z3758⟩⟩,⟨⟨Z1190,(R Z5258 u79 79),Z1190,Z1190⟩,⟨(R Z2096 u102 102),(R (R Z5794 u102 102) u126 126),(R Z2096 u102 102),(R Z2096 u102 102)⟩,⟨Z2880,(R Z7169 u64 64),Z2880,Z2880⟩,(R Z4115 u126 126)⟩⟩,⟨⟨⟨(R Z325 u8 8),(R Z4584 u126 126),(R Z325 u8 8),(R Z325 u8 8)⟩,⟨(R u92 Z1457 92),(R Z5381 u127 127),(R u92 Z1457 92),(R u92 Z1457 92)⟩,⟨(R u109 Z2324 109),Z6124,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3309,Z7552,Z3309,Z3309⟩⟩,⟨⟨(R u16 Z784 16),Z4938,(R u16 Z784 16),(R u16 Z784 16)⟩,⟨Z1660,Z5657,Z1660,Z1660⟩,⟨(R u113 Z2558 113),(R Z6587 u94 94),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3575,Z7680,Z3575,Z3575⟩⟩,⟨⟨(R (R Z1089 u69 69) u86 86),Z5042,(R (R Z1089 u69 69) u86 86),(R (R Z1089 u69 69) u86 86)⟩,⟨Z1944,(R Z5745 u126 126),Z1944,Z1944⟩,⟨(R (R Z2783 u86 86) u102 102),Z6833,(R (R Z2783 u86 86) u102 102),(R (R Z2783 u86 86) u102 102)⟩,⟨Z3825,(R Z7848 u64 64),Z3825,Z3825⟩⟩,⟨⟨(R u22 Z1212 22),(R Z5274 u79 79),(R u22 Z1212 22),(R u22 Z1212 22)⟩,⟨Z2204,(R Z5812 u126 126),Z2204,Z2204⟩,⟨(R u113 Z2937 113),Z7398,(R u113 Z2937 113),(R u113 Z2937 113)⟩,(R Z4232 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u69 69),Z4400,(R (R (R u65 Z34 65) u66 66) u69 69),(R (R (R u65 Z34 65) u66 66) u69 69)⟩,⟨(R u90 Z1287 90),(R (R Z5296 u79 79) u126 126),(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨(R u107 Z2239 107),(R (R Z5833 u102 102) u126 126),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u107 Z3033 107),Z7428,(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨(R (R Z480 u14 14) u26 26),(R Z4640 u102 102),(R (R Z480 u14 14) u26 26),(R (R Z480 u14 14) u26 26)⟩,⟨(R Z1516 u94 94),Z5403,(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6336,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3353,(R Z7601 u94 94),Z3353,Z3353⟩⟩,⟨⟨Z968,Z4996,Z968,Z968⟩,⟨(R u43 Z1792 43),(R Z5684 u102 102),(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨Z2647,(R Z6688 u64 64),Z2647,Z2647⟩,⟨Z3656,(R Z7778 u94 94),Z3656,Z3656⟩⟩,⟨⟨Z1152,(R (R Z5200 u79 79) u102 102),Z1152,Z1152⟩,⟨Z2043,(R (R Z5766 u102 102) u126 126),Z2043,Z2043⟩,⟨(R Z2839 u127 127),(R Z6877 u64 64),(R Z2839 u127 127),(R Z2839 u127 127)⟩,Z3878⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4514,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1383 u28 28),Z5328,(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u107 Z2271 107),(R Z5858 u126 126),(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨(R u92 Z3096 92),Z7469,(R u92 Z3096 92),(R u92 Z3096 92)⟩⟩,⟨⟨(R u107 Z558 107),(R Z4692 u127 127),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1581,(R Z5531 u127 127),Z1581,Z1581⟩,⟨(R u113 Z2512 113),Z6420,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3463,Z7627,Z3463,Z3463⟩⟩,⟨⟨Z999,Z5012,Z999,Z999⟩,⟨Z1849,(R Z5706 u127 127),Z1849,Z1849⟩,⟨Z2674,Z6781,Z2674,Z2674⟩,⟨Z3712,Z7801,Z3712,Z3712⟩⟩,⟨⟨Z1177,(R (R Z5234 u79 79) u127 127),Z1177,Z1177⟩,⟨(R Z2072 u8 8),(R Z5782 u127 127),(R Z2072 u8 8),(R Z2072 u8 8)⟩,⟨(R Z2866 u64 64),(R Z7117 u64 64),(R Z2866 u64 64),(R Z2866 u64 64)⟩,Z4088⟩⟩,⟨⟨⟨(R u72 Z184 72),Z4566,(R u72 Z184 72),(R u72 Z184 72)⟩,⟨(R u92 Z1444 92),Z5367,(R u92 Z1444 92),(R u92 Z1444 92)⟩,⟨(R u45 Z2310 45),Z5976,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R Z3179 u64 64),(R Z7492 u94 94),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R (R Z4732 u126 126) u127 127),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨(R (R Z1621 u79 79) u127 127),(R Z5557 u126 126),(R (R Z1621 u79 79) u127 127),(R (R Z1621 u79 79) u127 127)⟩,⟨(R u49 Z2529 49),Z6480,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3528,Z7663,Z3528,Z3528⟩⟩,⟨⟨(R u92 Z1029 92),(R Z5029 u102 102),(R u92 Z1029 92),(R u92 Z1029 92)⟩,⟨Z1880,(R Z5727 u102 102),Z1880,Z1880⟩,⟨(R u113 Z2725 113),Z6811,(R u113 Z2725 113),(R u113 Z2725 113)⟩,⟨Z3762,Z7834,Z3762,Z3762⟩⟩,⟨⟨Z1196,(R Z5262 u79 79),Z1196,Z1196⟩,⟨(R u109 (R u107 Z2140 107) 109),Z5799,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2884,Z7223,Z2884,Z2884⟩,(R Z4190 u79 79)⟩⟩,⟨⟨⟨(R (R Z352 u69 69) u79 79),Z4596,(R (R Z352 u69 69) u79 79),(R (R Z352 u69 69) u79 79)⟩,⟨Z1466,Z5385,Z1466,Z1466⟩,⟨(R u109 Z2328 109),Z6148,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R (R Z3313 u126 126) u127 127),Z7562,(R (R Z3313 u126 126) u127 127),(R (R Z3313 u126 126) u127 127)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4943,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u49 (R u1 Z1694 1) 49),(R Z5662 u127 127),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u49 Z2579 49),(R (R Z6597 u64 64) u94 94),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3591,(R Z7684 u64 64),Z3591,Z3591⟩⟩,⟨⟨(R Z1094 u69 69),(R Z5046 u127 127),(R Z1094 u69 69),(R Z1094 u69 69)⟩,⟨Z1964,(R Z5749 u127 127),Z1964,Z1964⟩,⟨Z2787,(R Z6852 u94 94),Z2787,Z2787⟩,⟨Z3831,(R Z7852 u64 64),Z3831,Z3831⟩⟩,⟨⟨(R Z1226 u8 8),(R Z5278 u79 79),(R Z1226 u8 8),(R Z1226 u8 8)⟩,⟨(R u43 Z2212 43),(R Z5817 u102 102),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2949,Z7405,Z2949,Z2949⟩,(R Z4242 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),(R Z4416 u126 126),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1306,(R Z5300 u79 79),Z1306,Z1306⟩,⟨(R u43 Z2243 43),(R (R (R Z5837 u102 102) u126 126) u127 127),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z3054,(R Z7433 u64 64),Z3054,Z3054⟩⟩,⟨⟨(R u78 Z492 78),Z4652,(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1523,(R Z5407 u127 127),Z1523,Z1523⟩,⟨(R Z2483 u80 80),Z6356,(R Z2483 u80 80),(R Z2483 u80 80)⟩,⟨Z3382,Z7608,Z3382,Z3382⟩⟩,⟨⟨Z981,(R Z5000 u126 126),Z981,Z981⟩,⟨(R u107 Z1818 107),Z5693,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨Z2659,(R Z6700 u64 64),Z2659,Z2659⟩,⟨Z3675,(R Z7784 u94 94),Z3675,Z3675⟩⟩,⟨⟨Z1156,(R Z5204 u79 79),Z1156,Z1156⟩,⟨Z2048,Z5770,Z2048,Z2048⟩,⟨Z2844,Z7069,Z2844,Z2844⟩,Z3882⟩⟩,⟨⟨⟨Z139,Z4532,Z139,Z139⟩,⟨(R u92 Z1387 92),Z5336,(R u92 Z1387 92),(R u92 Z1387 92)⟩,⟨(R u107 Z2275 107),(R (R Z5862 u126 126) u127 127),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z3105,Z7475,Z3105,Z3105⟩⟩,⟨⟨Z567,(R Z4701 u126 126),Z567,Z567⟩,⟨Z1585,Z5539,Z1585,Z1585⟩,⟨(R u113 Z2516 113),Z6434,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3488,Z7639,Z3488,Z3488⟩⟩,⟨⟨Z1008,Z5016,Z1008,Z1008⟩,⟨Z1857,Z5710,Z1857,Z1857⟩,⟨Z2678,Z6788,Z2678,Z2678⟩,⟨Z3718,Z7813,Z3718,Z3718⟩⟩,⟨⟨Z1181,(R (R Z5250 u79 79) u102 102),Z1181,Z1181⟩,⟨(R u72 Z2082 72),(R Z5786 u126 126),(R u72 Z2082 72),(R u72 Z2082 72)⟩,⟨Z2870,Z7152,Z2870,Z2870⟩,Z4098⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4571,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u92 Z1448 92),Z5373,(R u92 Z1448 92),(R u92 Z1448 92)⟩,⟨(R u109 Z2314 109),Z6000,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R Z3184 u64 64),Z7507,(R Z3184 u64 64),(R Z3184 u64 64)⟩⟩,⟨⟨(R u78 (R u70 Z715 70) 78),(R Z4928 u79 79),(R u78 (R u70 Z715 70) 78),(R u78 (R u70 Z715 70) 78)⟩,⟨Z1625,Z5572,Z1625,Z1625⟩,⟨(R u113 Z2550 113),(R Z6532 u64 64),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3547,Z7669,Z3547,Z3547⟩⟩,⟨⟨(R u92 Z1033 92),(R Z5033 u102 102),(R u92 Z1033 92),(R u92 Z1033 92)⟩,⟨Z1887,Z5733,Z1887,Z1887⟩,⟨(R u22 Z2744 22),Z6815,(R u22 Z2744 22),(R u22 Z2744 22)⟩,⟨Z3773,(R Z7839 u64 64),Z3773,Z3773⟩⟩,⟨⟨Z1200,(R (R Z5266 u79 79) u126 126),Z1200,Z1200⟩,⟨Z2176,Z5804,Z2176,Z2176⟩,⟨Z2888,(R Z7237 u64 64),Z2888,Z2888⟩,(R Z4210 u79 79)⟩⟩,⟨⟨⟨(R u72 (R u70 Z391 70) 72),Z4609,(R u72 (R u70 Z391 70) 72),(R u72 (R u70 Z391 70) 72)⟩,⟨Z1477,(R Z5389 u127 127),Z1477,Z1477⟩,⟨(R u45 Z2332 45),(R Z6232 u64 64),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3318,Z7571,Z3318,Z3318⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4948,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1731,Z5667,Z1731,Z1731⟩,⟨(R u113 Z2602 113),Z6608,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3616,(R (R Z7704 u64 64) u94 94),Z3616,Z3616⟩⟩,⟨⟨(R u22 Z1100 22),(R Z5050 u127 127),(R u22 Z1100 22),(R u22 Z1100 22)⟩,⟨(R Z1968 u6 6),Z5754,(R Z1968 u6 6),(R Z1968 u6 6)⟩,⟨Z2797,Z6858,Z2797,Z2797⟩,Z3859⟩,⟨⟨Z1236,(R Z5282 u79 79),Z1236,Z1236⟩,⟨(R u43 Z2225 43),(R (R Z5821 u102 102) u126 126),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z2960,Z7411,Z2960,Z2960⟩,(R (R Z4248 u79 79) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),(R Z4484 u102 102),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u90 Z1341 90),(R (R Z5305 u79 79) u126 126),(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨(R u43 Z2247 43),(R Z5845 u126 126),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R Z3076 u28 28),(R Z7456 u94 94),(R Z3076 u28 28),(R Z3076 u28 28)⟩⟩,⟨⟨(R u90 (R u78 Z504 78) 90),(R Z4668 u126 126),(R u90 (R u78 Z504 78) 90),(R u90 (R u78 Z504 78) 90)⟩,⟨Z1573,(R Z5411 u127 127),Z1573,Z1573⟩,⟨(R u49 Z2490 49),Z6384,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3413,Z7614,Z3413,Z3413⟩⟩,⟨⟨Z986,(R Z5004 u102 102),Z986,Z986⟩,⟨Z1833,Z5698,Z1833,Z1833⟩,⟨Z2664,Z6740,Z2664,Z2664⟩,⟨Z3683,(R (R Z7790 u64 64) u94 94),Z3683,Z3683⟩⟩,⟨⟨Z1161,(R Z5223 u79 79),Z1161,Z1161⟩,⟨Z2052,Z5774,Z2052,Z2052⟩,⟨Z2852,Z7077,Z2852,Z2852⟩,Z3886⟩⟩,⟨⟨⟨(R Z164 u8 8),Z4542,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u92 Z1394 92),Z5353,(R u92 Z1394 92),(R u92 Z1394 92)⟩,⟨Z2294,(R Z5866 u126 126),Z2294,Z2294⟩,⟨(R u45 Z3115 45),Z7480,(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩,⟨⟨Z593,(R Z4705 u127 127),Z593,Z593⟩,⟨Z1589,Z5545,Z1589,Z1589⟩,⟨(R u113 Z2520 113),(R Z6446 u64 64),(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3496,(R Z7655 u94 94),Z3496,Z3496⟩⟩,⟨⟨Z1019,(R Z5020 u127 127),Z1019,Z1019⟩,⟨Z1863,Z5714,Z1863,Z1863⟩,⟨(R u49 Z2694 49),Z6794,(R u49 Z2694 49),(R u49 Z2694 49)⟩,⟨Z3735,Z7823,Z3735,Z3735⟩⟩,⟨⟨Z1186,(R Z5254 u79 79),Z1186,Z1186⟩,⟨Z2092,(R Z5790 u102 102),Z2092,Z2092⟩,⟨Z2875,Z7159,Z2875,Z2875⟩,Z4110⟩⟩,⟨⟨⟨Z320,Z4580,Z320,Z320⟩,⟨(R u92 (R u90 Z1452 90) 92),Z5377,(R u92 (R u90 Z1452 90) 92),(R u92 (R u90 Z1452 90) 92)⟩,⟨(R u109 Z2320 109),Z6112,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R Z3236 u64 64),(R Z7535 u94 94),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩,⟨⟨(R u16 Z730 16),(R Z4933 u79 79),(R u16 Z730 16),(R u16 Z730 16)⟩,⟨(R u16 Z1639 16),(R Z5580 u127 127),(R u16 Z1639 16),(R u16 Z1639 16)⟩,⟨(R u113 Z2554 113),(R Z6582 u94 94),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3555,Z7675,Z3555,Z3555⟩⟩,⟨⟨(R u22 Z1044 22),Z5038,(R u22 Z1044 22),(R u22 Z1044 22)⟩,⟨(R u45 Z1892 45),(R Z5741 u126 126),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u22 Z2752 22),Z6823,(R u22 Z2752 22),(R u22 Z2752 22)⟩,⟨Z3803,Z7844,Z3803,Z3803⟩⟩,⟨⟨(R u22 Z1205 22),(R Z5270 u79 79),(R u22 Z1205 22),(R u22 Z1205 22)⟩,⟨Z2196,Z5808,Z2196,Z2196⟩,⟨Z2892,Z7274,Z2892,Z2892⟩,(R Z4220 u79 79)⟩⟩,⟨⟨⟨(R (R u72 Z404 72) u80 80),(R Z4616 u126 126),(R (R u72 Z404 72) u80 80),(R (R u72 Z404 72) u80 80)⟩,⟨Z1503,(R Z5394 u102 102),Z1503,Z1503⟩,⟨(R u109 Z2356 109),Z6302,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3325,Z7576,Z3325,Z3325⟩⟩,⟨⟨Z883,Z4972,Z883,Z883⟩,⟨Z1754,(R Z5671 u127 127),Z1754,Z1754⟩,⟨(R u113 Z2612 113),(R Z6628 u64 64),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3633,Z7728,Z3633,Z3633⟩⟩,⟨⟨(R u22 Z1108 22),(R Z5054 u126 126),(R u22 Z1108 22),(R u22 Z1108 22)⟩,⟨Z2006,Z5758,Z2006,Z2006⟩,⟨Z2817,Z6865,Z2817,Z2817⟩,Z3863⟩,⟨⟨(R u72 Z1247 72),(R (R Z5287 u79 79) u102 102),(R u72 Z1247 72),(R u72 Z1247 72)⟩,⟨(R u107 Z2229 107),(R Z5825 u102 102),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u90 Z2987 90),Z7418,(R u90 Z2987 90),(R u90 Z2987 90)⟩,Z4294⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4384,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u90 Z1281 90),(R Z5292 u79 79),(R u90 Z1281 90),(R u90 Z1281 90)⟩,⟨(R u107 Z2236 107),(R (R Z5830 u102 102) u126 126),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u43 Z3005 43),(R Z7425 u94 94),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨Z459,(R Z4632 u102 102),Z459,Z459⟩,⟨(R Z1513 u94 94),Z5400,(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6328,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3339,(R Z7598 u94 94),Z3339,Z3339⟩⟩,⟨⟨Z941,Z4993,Z941,Z941⟩,⟨(R (R Z1782 u66 66) u102 102),(R Z5681 u102 102),(R (R Z1782 u66 66) u102 102),(R (R Z1782 u66 66) u102 102)⟩,⟨Z2628,(R Z6672 u64 64),Z2628,Z2628⟩,⟨Z3652,(R (R Z7775 u64 64) u94 94),Z3652,Z3652⟩⟩,⟨⟨Z1148,(R Z5197 u79 79),Z1148,Z1148⟩,⟨Z2020,(R Z5763 u102 102),Z2020,Z2020⟩,⟨(R Z2835 u127 127),(R Z6873 u64 64),(R Z2835 u127 127),(R Z2835 u127 127)⟩,Z3874⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4500,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R u90 Z1358 90) u94 94),(R (R Z5310 u79 79) u126 126),(R (R u90 Z1358 90) u94 94),(R (R u90 Z1358 90) u94 94)⟩,⟨(R u43 Z2252 43),(R Z5855 u126 126),(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨Z3089,Z7465,Z3089,Z3089⟩⟩,⟨⟨(R u107 Z547 107),Z4684,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1578,Z5521,Z1578,Z1578⟩,⟨(R u113 Z2509 113),Z6404,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3439,(R Z7622 u64 64),Z3439,Z3439⟩⟩,⟨⟨Z993,Z5009,Z993,Z993⟩,⟨Z1843,(R Z5703 u126 126),Z1843,Z1843⟩,⟨Z2671,Z6758,Z2671,Z2671⟩,⟨Z3707,(R (R Z7796 u64 64) u94 94),Z3707,Z3707⟩⟩,⟨⟨Z1168,(R Z5230 u79 79),Z1168,Z1168⟩,⟨Z2061,Z5779,Z2061,Z2061⟩,⟨(R Z2862 u64 64),Z7103,(R Z2862 u64 64),(R Z2862 u64 64)⟩,Z4078⟩⟩,⟨⟨⟨(R u72 Z174 72),(R Z4558 u102 102),(R u72 Z174 72),(R u72 Z174 72)⟩,⟨(R u92 (R u90 Z1441 90) 92),(R Z5362 u127 127),(R u92 (R u90 Z1441 90) 92),(R u92 (R u90 Z1441 90) 92)⟩,⟨(R u45 Z2306 45),(R (R Z5871 u126 126) u127 127),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u109 Z3151 109),(R Z7487 u64 64),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨(R u45 Z631 45),(R Z4720 u127 127),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1600,(R Z5550 u127 127),Z1600,Z1600⟩,⟨(R u49 Z2525 49),Z6472,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3506,Z7660,Z3506,Z3506⟩⟩,⟨⟨Z1025,Z5026,Z1025,Z1025⟩,⟨Z1877,Z5722,Z1877,Z1877⟩,⟨(R u113 Z2714 113),Z6806,(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3759,(R Z7829 u64 64),Z3759,Z3759⟩⟩,⟨⟨Z1192,(R Z5259 u79 79),Z1192,Z1192⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R Z5795 u102 102) u127 127),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2881,Z7190,Z2881,Z2881⟩,(R Z4116 u126 126)⟩⟩,⟨⟨⟨(R u72 Z332 72),(R Z4586 u127 127),(R u72 Z332 72),(R u72 Z332 72)⟩,⟨(R u92 Z1458 92),(R Z5382 u102 102),(R u92 Z1458 92),(R u92 Z1458 92)⟩,⟨(R u109 Z2325 109),(R Z6134 u94 94),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3310,Z7553,Z3310,Z3310⟩⟩,⟨⟨(R u16 Z787 16),Z4940,(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R u92 Z1669 92),Z5658,(R u92 Z1669 92),(R u92 Z1669 92)⟩,⟨Z2574,(R Z6588 u94 94),Z2574,Z2574⟩,⟨Z3578,(R Z7681 u64 64),Z3578,Z3578⟩⟩,⟨⟨(R Z1090 u86 86),Z5043,(R Z1090 u86 86),(R Z1090 u86 86)⟩,⟨Z1946,(R Z5746 u127 127),Z1946,Z1946⟩,⟨(R (R (R Z2784 u86 86) u102 102) u126 126),(R Z6849 u94 94),(R (R (R Z2784 u86 86) u102 102) u126 126),(R (R (R Z2784 u86 86) u102 102) u126 126)⟩,⟨Z3826,Z7849,Z3826,Z3826⟩⟩,⟨⟨(R u22 Z1214 22),(R (R Z5275 u79 79) u126 126),(R u22 Z1214 22),(R u22 Z1214 22)⟩,⟨Z2206,(R Z5814 u126 126),Z2206,Z2206⟩,⟨Z2942,Z7399,Z2942,Z2942⟩,(R Z4236 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4404,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1292,(R (R Z5297 u79 79) u127 127),Z1292,Z1292⟩,⟨(R u107 Z2240 107),(R (R Z5834 u102 102) u127 127),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u107 Z3035 107),Z7429,(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨(R u78 Z486 78),(R (R Z4642 u102 102) u126 126),(R u78 Z486 78),(R u78 Z486 78)⟩,⟨(R Z1517 u94 94),Z5404,(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨Z2435,Z6340,Z2435,Z2435⟩,⟨Z3357,(R Z7602 u94 94),Z3357,Z3357⟩⟩,⟨⟨Z970,Z4997,Z970,Z970⟩,⟨(R u43 Z1793 43),(R (R Z5685 u102 102) u126 126),(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨Z2648,Z6692,Z2648,Z2648⟩,⟨Z3671,(R (R Z7781 u64 64) u94 94),Z3671,Z3671⟩⟩,⟨⟨Z1153,(R Z5201 u79 79),Z1153,Z1153⟩,⟨Z2044,(R (R Z5767 u102 102) u127 127),Z2044,Z2044⟩,⟨Z2840,Z6879,Z2840,Z2840⟩,Z3879⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4516,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1384 u28 28),Z5330,(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨(R u107 Z2272 107),(R Z5859 u127 127),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R u92 Z3097 92),Z7470,(R u92 Z3097 92),(R u92 Z3097 92)⟩⟩,⟨⟨(R Z559 u79 79),Z4696,(R Z559 u79 79),(R Z559 u79 79)⟩,⟨Z1582,Z5532,Z1582,Z1582⟩,⟨(R u113 Z2513 113),Z6426,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3465,Z7628,Z3465,Z3465⟩⟩,⟨⟨Z1001,(R Z5013 u102 102),Z1001,Z1001⟩,⟨Z1850,(R (R Z5707 u126 126) u127 127),Z1850,Z1850⟩,⟨Z2675,(R Z6784 u94 94),Z2675,Z2675⟩,⟨Z3713,(R Z7802 u64 64),Z3713,Z3713⟩⟩,⟨⟨Z1178,(R Z5247 u79 79),Z1178,Z1178⟩,⟨(R Z2074 u8 8),Z5783,(R Z2074 u8 8),(R Z2074 u8 8)⟩,⟨Z2867,(R Z7141 u94 94),Z2867,Z2867⟩,(R Z4090 u102 102)⟩⟩,⟨⟨⟨(R u72 Z185 72),Z4568,(R u72 Z185 72),(R u72 Z185 72)⟩,⟨(R u92 Z1445 92),Z5368,(R u92 Z1445 92),(R u92 Z1445 92)⟩,⟨(R u45 Z2311 45),Z5978,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R Z3180 u64 64),(R Z7503 u94 94),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R Z4921 u79 79),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨(R (R Z1622 u79 79) u127 127),(R Z5563 u102 102),(R (R Z1622 u79 79) u127 127),(R (R Z1622 u79 79) u127 127)⟩,⟨(R u49 Z2531 49),Z6484,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3531,(R Z7666 u64 64),Z3531,Z3531⟩⟩,⟨⟨(R u92 Z1030 92),(R Z5030 u102 102),(R u92 Z1030 92),(R u92 Z1030 92)⟩,⟨Z1884,(R Z5728 u102 102),Z1884,Z1884⟩,⟨(R u113 Z2726 113),Z6812,(R u113 Z2726 113),(R u113 Z2726 113)⟩,⟨Z3763,(R Z7836 u64 64),Z3763,Z3763⟩⟩,⟨⟨Z1197,(R Z5263 u79 79),Z1197,Z1197⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z5800 u126 126),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2885,(R Z7229 u94 94),Z2885,Z2885⟩,(R Z4200 u79 79)⟩⟩,⟨⟨⟨(R u72 (R u70 Z380 70) 72),Z4600,(R u72 (R u70 Z380 70) 72),(R u72 (R u70 Z380 70) 72)⟩,⟨Z1467,Z5386,Z1467,Z1467⟩,⟨Z2329,Z6152,Z2329,Z2329⟩,⟨(R (R Z3314 u126 126) u127 127),(R Z7563 u64 64),(R (R Z3314 u126 126) u127 127),(R (R Z3314 u126 126) u127 127)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4944 u102 102),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5664 u102 102),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2587 49),(R (R Z6598 u64 64) u94 94),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3596,(R Z7686 u64 64),Z3596,Z3596⟩⟩,⟨⟨(R u22 Z1096 22),Z5047,(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨(R Z1965 u6 6),(R Z5751 u127 127),(R Z1965 u6 6),(R Z1965 u6 6)⟩,⟨Z2789,(R (R Z6855 u64 64) u94 94),Z2789,Z2789⟩,Z3842⟩,⟨⟨Z1232,(R Z5279 u79 79),Z1232,Z1232⟩,⟨(R u43 Z2213 43),(R Z5818 u102 102),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2952,Z7406,Z2952,Z2952⟩,(R Z4244 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),(R Z4420 u127 127),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u92 (R u90 Z1335 90) 92),(R (R Z5301 u79 79) u126 126),(R u92 (R u90 Z1335 90) 92),(R u92 (R u90 Z1335 90) 92)⟩,⟨(R u43 Z2244 43),Z5840,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R Z3073 u64 64),(R Z7453 u94 94),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u90 (R u78 Z497 78) 90),Z4656,(R u90 (R u78 Z497 78) 90),(R u90 (R u78 Z497 78) 90)⟩,⟨(R u22 Z1528 22),Z5408,(R u22 Z1528 22),(R u22 Z1528 22)⟩,⟨(R Z2484 u80 80),(R Z6366 u94 94),(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3385,(R Z7611 u64 64),Z3385,Z3385⟩⟩,⟨⟨Z983,(R Z5001 u127 127),Z983,Z983⟩,⟨(R u107 Z1819 107),Z5694,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2660,(R Z6708 u64 64),Z2660,Z2660⟩,⟨Z3677,(R (R Z7786 u64 64) u94 94),Z3677,Z3677⟩⟩,⟨⟨Z1158,(R Z5205 u79 79),Z1158,Z1158⟩,⟨Z2049,Z5771,Z2049,Z2049⟩,⟨Z2846,Z7070,Z2846,Z2846⟩,Z3883⟩⟩,⟨⟨⟨Z141,Z4534,Z141,Z141⟩,⟨(R u92 Z1388 92),(R Z5338 u126 126),(R u92 Z1388 92),(R u92 Z1388 92)⟩,⟨(R u107 Z2276 107),Z5863,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨(R u45 Z3108 45),Z7476,(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨(R u16 Z570 16),(R Z4702 u126 126),(R u16 Z570 16),(R u16 Z570 16)⟩,⟨Z1586,(R Z5541 u127 127),Z1586,Z1586⟩,⟨(R u113 Z2517 113),Z6436,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3489,(R Z7652 u94 94),Z3489,Z3489⟩⟩,⟨⟨Z1016,Z5017,Z1016,Z1016⟩,⟨Z1858,Z5711,Z1858,Z1858⟩,⟨Z2679,Z6789,Z2679,Z2679⟩,⟨Z3719,(R Z7814 u64 64),Z3719,Z3719⟩⟩,⟨⟨Z1182,(R Z5251 u79 79),Z1182,Z1182⟩,⟨Z2083,(R Z5787 u127 127),Z2083,Z2083⟩,⟨Z2871,Z7153,Z2871,Z2871⟩,Z4100⟩⟩,⟨⟨⟨(R Z218 u6 6),Z4572,(R Z218 u6 6),(R Z218 u6 6)⟩,⟨(R u92 Z1449 92),(R Z5374 u102 102),(R u92 Z1449 92),(R u92 Z1449 92)⟩,⟨(R u109 Z2315 109),Z6012,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R Z3232 u64 64),Z7508,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R (R (R u78 Z720 78) u80 80) u94 94),(R (R Z4929 u79 79) u102 102),(R (R (R u78 Z720 78) u80 80) u94 94),(R (R (R u78 Z720 78) u80 80) u94 94)⟩,⟨Z1627,Z5577,Z1627,Z1627⟩,⟨(R u113 Z2551 113),(R Z6572 u94 94),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3550,(R Z7672 u64 64),Z3550,Z3550⟩⟩,⟨⟨(R u92 Z1035 92),(R (R Z5034 u102 102) u126 126),(R u92 Z1035 92),(R u92 Z1035 92)⟩,⟨Z1888,Z5738,Z1888,Z1888⟩,⟨Z2748,(R Z6817 u64 64),Z2748,Z2748⟩,⟨Z3774,(R Z7841 u64 64),Z3774,Z3774⟩⟩,⟨⟨Z1201,(R (R Z5267 u79 79) u127 127),Z1201,Z1201⟩,⟨Z2177,(R Z5805 u126 126),Z2177,Z2177⟩,⟨Z2889,(R Z7261 u94 94),Z2889,Z2889⟩,(R Z4212 u79 79)⟩⟩,⟨⟨⟨(R u72 (R u70 Z392 70) 72),Z4610,(R u72 (R u70 Z392 70) 72),(R u72 (R u70 Z392 70) 72)⟩,⟨Z1483,(R Z5391 u102 102),Z1483,Z1483⟩,⟨(R u45 Z2334 45),Z6296,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3319,Z7572,Z3319,Z3319⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4949,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1742,Z5668,Z1742,Z1742⟩,⟨(R u113 Z2603 113),Z6612,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3617,Z7708,Z3617,Z3617⟩⟩,⟨⟨(R u22 Z1102 22),Z5051,(R u22 Z1102 22),(R u22 Z1102 22)⟩,⟨(R Z1969 u6 6),Z5755,(R Z1969 u6 6),(R Z1969 u6 6)⟩,⟨Z2805,Z6860,Z2805,Z2805⟩,Z3860⟩,⟨⟨(R u72 Z1237 72),(R (R Z5283 u79 79) u126 126),(R u72 Z1237 72),(R u72 Z1237 72)⟩,⟨(R u107 Z2226 107),(R (R Z5822 u102 102) u127 127),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R Z2971 u26 26),(R Z7414 u94 94),(R Z2971 u26 26),(R Z2971 u26 26)⟩,(R (R Z4250 u79 79) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4488,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u90 Z1342 90),(R (R Z5306 u79 79) u127 127),(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨(R u43 Z2248 43),(R Z5850 u126 126),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R (R Z3077 u28 28) u64 64),(R Z7457 u94 94),(R (R Z3077 u28 28) u64 64),(R (R Z3077 u28 28) u64 64)⟩⟩,⟨⟨(R u43 Z519 43),(R Z4672 u127 127),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1574,Z5412,Z1574,Z1574⟩,⟨(R u49 Z2505 49),Z6388,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3432,(R Z7617 u64 64),Z3432,Z3432⟩⟩,⟨⟨Z988,Z5005,Z988,Z988⟩,⟨Z1837,Z5699,Z1837,Z1837⟩,⟨Z2665,Z6741,Z2665,Z2665⟩,⟨Z3684,(R Z7791 u94 94),Z3684,Z3684⟩⟩,⟨⟨Z1162,(R Z5224 u79 79),Z1162,Z1162⟩,⟨Z2054,Z5775,Z2054,Z2054⟩,⟨Z2853,Z7078,Z2853,Z2853⟩,(R Z4056 u79 79)⟩⟩,⟨⟨⟨(R Z166 u8 8),(R Z4546 u126 126),(R Z166 u8 8),(R Z166 u8 8)⟩,⟨(R u92 Z1395 92),Z5356,(R u92 Z1395 92),(R u92 Z1395 92)⟩,⟨(R u45 Z2297 45),(R Z5867 u127 127),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u45 Z3117 45),(R Z7482 u64 64),(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩,⟨⟨(R u92 Z599 92),(R Z4707 u127 127),(R u92 Z599 92),(R u92 Z599 92)⟩,⟨Z1590,Z5546,Z1590,Z1590⟩,⟨(R u113 Z2521 113),(R Z6448 u64 64),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3498,(R Z7656 u94 94),Z3498,Z3498⟩⟩,⟨⟨(R u92 Z1020 92),(R Z5021 u102 102),(R u92 Z1020 92),(R u92 Z1020 92)⟩,⟨Z1864,(R Z5715 u126 126),Z1864,Z1864⟩,⟨Z2705,(R Z6797 u94 94),Z2705,Z2705⟩,⟨Z3737,Z7824,Z3737,Z3737⟩⟩,⟨⟨Z1187,(R Z5255 u79 79),Z1187,Z1187⟩,⟨(R u72 Z2093 72),(R Z5791 u102 102),(R u72 Z2093 72),(R u72 Z2093 72)⟩,⟨Z2877,Z7160,Z2877,Z2877⟩,Z4112⟩⟩,⟨⟨⟨(R Z321 u8 8),(R Z4581 u126 126),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R u92 (R u90 Z1453 90) 92),Z5378,(R u92 (R u90 Z1453 90) 92),(R u92 (R u90 Z1453 90) 92)⟩,⟨(R u109 Z2321 109),Z6116,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3237,(R (R Z7538 u64 64) u94 94),Z3237,Z3237⟩⟩,⟨⟨(R u16 Z732 16),(R Z4934 u79 79),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨(R (R Z1647 u28 28) u64 64),(R Z5585 u127 127),(R (R Z1647 u28 28) u64 64),(R (R Z1647 u28 28) u64 64)⟩,⟨(R u113 Z2555 113),(R Z6584 u94 94),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3559,(R Z7677 u64 64),Z3559,Z3559⟩⟩,⟨⟨(R u22 Z1051 22),Z5039,(R u22 Z1051 22),(R u22 Z1051 22)⟩,⟨(R u45 Z1898 45),(R Z5742 u127 127),(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨(R u22 Z2754 22),Z6824,(R u22 Z2754 22),(R u22 Z2754 22)⟩,⟨Z3820,(R Z7845 u64 64),Z3820,Z3820⟩⟩,⟨⟨Z1206,(R Z5271 u79 79),Z1206,Z1206⟩,⟨Z2199,(R Z5809 u126 126),Z2199,Z2199⟩,⟨(R u49 Z2902 49),Z7279,(R u49 Z2902 49),(R u49 Z2902 49)⟩,(R (R Z4224 u79 79) u102 102)⟩⟩,⟨⟨⟨(R u1 Z414 1),(R Z4620 u127 127),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1506,(R (R Z5395 u102 102) u126 126),Z1506,Z1506⟩,⟨(R u109 (R u78 Z2359 78) 109),Z6304,(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨Z3327,(R Z7577 u64 64),Z3327,Z3327⟩⟩,⟨⟨(R Z907 u26 26),(R Z4977 u126 126),(R Z907 u26 26),(R Z907 u26 26)⟩,⟨Z1755,Z5674,Z1755,Z1755⟩,⟨(R u113 Z2613 113),Z6637,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3635,(R Z7769 u94 94),Z3635,Z3635⟩⟩,⟨⟨(R u22 Z1110 22),(R Z5055 u127 127),(R u22 Z1110 22),(R u22 Z1110 22)⟩,⟨Z2008,(R Z5759 u126 126),Z2008,Z2008⟩,⟨Z2819,(R Z6868 u64 64),Z2819,Z2819⟩,Z3864⟩,⟨⟨(R Z1249 u86 86),(R (R Z5288 u79 79) u102 102),(R Z1249 u86 86),(R Z1249 u86 86)⟩,⟨(R u107 Z2230 107),(R (R Z5826 u102 102) u126 126),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u90 Z2988 90),Z7419,(R u90 Z2988 90),(R u90 Z2988 90)⟩,Z4296⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27896 ok27896)
