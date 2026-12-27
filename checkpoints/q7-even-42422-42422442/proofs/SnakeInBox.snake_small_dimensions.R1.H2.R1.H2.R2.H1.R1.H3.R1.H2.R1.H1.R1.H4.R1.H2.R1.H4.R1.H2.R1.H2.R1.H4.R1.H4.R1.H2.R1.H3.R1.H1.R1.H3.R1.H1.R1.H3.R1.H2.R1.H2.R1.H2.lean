import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1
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
private def s22538 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3424565) (lf 57349) (lf 57349)) (node (lf 86441664369572064459407374) (lf 15033171996) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 117111747322053) (lf 747685508469276684) (lf 117111747322053) (lf 117111747322053)) (lf 7852597349)) (node (node (lf 84122371432583) (lf 3342701) (lf 84122371432583) (lf 84122371432583)) (node (lf 57728186064937) (lf 1135039055815114810) (lf 57728186064937) (lf 57728186064937)) (node (lf 8707854107422429315212) (lf 9002749779680795328532) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 68726792233005)) (node (node (lf 87420906365063) (lf 17046986878) (lf 87420906365063) (lf 87420906365063)) (node (lf 12819193999) (lf 116009215295500) (lf 12819193999) (lf 12819193999)) (node (lf 1728707) (lf 828760198708920370) (lf 1728707) (lf 1728707)) (lf 2007157)) (node (node (lf 83572884127876) (lf 9371720692151699734552) (lf 83572884127876) (lf 83572884127876)) (node (lf 4362543145) (lf 7674476113383164837896) (lf 4362543145) (lf 4362543145)) (node (lf 2056413) (lf 8560081975002093977638) (lf 2056413) (lf 2056413)) (lf 139654890127552))) (node (node (node (lf 1597587) (lf 3178821) (lf 1597587) (lf 1597587)) (node (lf 106113677861009) (lf 9371810767442782191646) (lf 106113677861009) (lf 106113677861009)) (node (lf 1646665) (lf 6494019602851450667020) (lf 1646665) (lf 1646665)) (lf 15369543845)) (node (node (lf 7379454313395251101828) (lf 3383707) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 128104447385737) (lf 9371900858127027437632) (lf 128104447385737) (lf 128104447385737)) (node (lf 1712209) (lf 7674674278363839266836) (lf 1712209) (lf 1712209)) (lf 1957999)) (node (node (lf 44533509398543) (lf 9663905808) (lf 44533509398543) (lf 44533509398543)) (node (lf 62125695639569) (lf 116009886548010) (lf 62125695639569) (lf 62125695639569)) (node (lf 729159) (lf 936856485370658884) (lf 729159) (lf 729159)) (lf 2056315)) (node (node (lf 31337759285257) (lf 7822347312344609701912) (lf 31337759285257) (lf 31337759285257)) (node (lf 1573036) (lf 828750301493657608) (lf 1573036) (lf 1573036)) (node (lf 8389369941) (lf 7010564485504485965872) (lf 8389369941) (lf 8389369941)) (lf 3211529))) (node (node (node (lf 10000375941) (lf 3539279) (lf 10000375941) (lf 10000375941)) (node (lf 1351717) (lf 7822338313941447966760) (lf 1351717) (lf 1351717)) (node (lf 8560262142083443769540) (lf 738678309348737038) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 108807456308923179341512744)) (node (node (lf 1155085) (lf 139651063988252) (lf 1155085) (lf 1155085)) (node (lf 1053936882281627786) (lf 138551887888456) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 62127843418129) (lf 882795697656070180) (lf 62127843418129) (lf 62127843418129)) (lf 62129856946281)) (node (node (lf 114908697043081) (lf 7527172381168909221904) (lf 114908697043081) (lf 114908697043081)) (node (lf 132503030833297) (lf 1004403882979688484) (lf 132503030833297) (lf 132503030833297)) (node (lf 1728663) (lf 6567806592340562624548) (lf 1728663) (lf 1728663)) (lf 2072827)) (node (node (lf 119307280490633) (lf 92362869375004) (lf 119307280490633) (lf 119307280490633)) (node (lf 8523341855) (lf 7674593206973476683784) (lf 8523341855) (lf 8523341855)) (node (lf 1827023) (lf 8781478939281100046386) (lf 1827023) (lf 1827023)) (lf 3522841))) (node (node (node (lf 13356032135) (lf 3490145) (lf 13356032135) (lf 13356032135)) (node (lf 31338833174565) (lf 9371954890327439704108) (lf 31338833174565) (lf 31338833174565)) (node (lf 44535388872717) (lf 738678309751390228) (lf 44535388872717) (lf 44535388872717)) (lf 1080992018976014504)) (node (node (lf 112709673787525) (lf 13422362659) (lf 112709673787525) (lf 112709673787525)) (node (lf 11879686309) (lf 139651802185806) (lf 11879686309) (lf 11879686309)) (node (lf 114912724066449) (lf 828755800662409258) (lf 114912724066449) (lf 114912724066449)) (lf 16175177937)) (node (node (lf 10403094675) (lf 131951059927056) (lf 10403094675) (lf 10403094675)) (node (lf 7852154917) (lf 950367285326413872) (lf 7852154917) (lf 7852154917)) (node (lf 14564368537) (lf 8781451909986754379812) (lf 14564368537) (lf 14564368537)) (lf 17114816751)) (node (node (lf 3959660571) (lf 12885426204) (lf 3959660571) (lf 3959660571)) (node (lf 12953526449) (lf 9002839845076273135624) (lf 12953526449) (lf 12953526449)) (node (lf 1990885) (lf 9002893914660080746552) (lf 1990885) (lf 1990885)) (lf 3326245)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3424567) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 105014032031887) (lf 16912449564) (lf 105014032031887) (lf 105014032031887)) (node (lf 125908377247941) (lf 882793497290637324) (lf 125908377247941) (lf 125908377247941)) (lf 7315693605)) (node (node (lf 110511187370119) (lf 3252619) (lf 110511187370119) (lf 110511187370119)) (node (lf 101716168335525) (lf 7600959383852160712768) (lf 101716168335525) (lf 101716168335525)) (node (lf 100948774286038799349235726) (lf 6567833605142233874452) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 110016824868412175078228012)) (node (node (lf 13892722831) (lf 7822104113566684741648) (lf 13892722831) (lf 13892722831)) (node (lf 16040386703) (lf 882782498349154316) (lf 16040386703) (lf 16040386703)) (node (lf 64327135043605) (lf 1062947379332612146) (lf 64327135043605) (lf 64327135043605)) (lf 7852564565)) (node (node (lf 116558434312324) (lf 954846689523875864) (lf 116558434312324) (lf 116558434312324)) (node (lf 4362543129) (lf 7674485120582419595272) (lf 4362543129) (lf 4362543129)) (node (lf 2056403) (lf 9002839861568947552294) (lf 2056403) (lf 2056403)) (lf 3162371))) (node (node (node (lf 1409359877) (lf 3342661) (lf 1409359877) (lf 1409359877)) (node (lf 864779649745617040) (lf 8265069173412979130398) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 57729796874249) (lf 8707655913298387664908) (lf 57729796874249) (lf 57729796874249)) (lf 7449927719)) (node (node (lf 2885804043) (lf 3506559) (lf 2885804043) (lf 2885804043)) (node (lf 128105521160329) (lf 139650862661696) (lf 128105521160329) (lf 128105521160329)) (node (lf 44535523155985) (lf 7674701299961603538964) (lf 44535523155985) (lf 44535523155985)) (lf 69826438291535)) (node (node (lf 44533509398537) (lf 7822176171160722800656) (lf 44533509398537) (lf 44533509398537)) (node (lf 11216124826914660876304) (lf 116010826072120) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 679959) (lf 1062963872007028816) (lf 679959) (lf 679959)) (lf 17114833147)) (node (node (lf 84628054252196339615170568) (lf 9371900836136794882072) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 2064556) (lf 1044923083607834632) (lf 2064556) (lf 2064556)) (node (lf 8389369885) (lf 7674674293757002055728) (lf 8389369885) (lf 8389369885)) (lf 3178765))) (node (node (node (lf 13221666949) (lf 3490133) (lf 13221666949) (lf 13221666949)) (node (lf 125905424130181) (lf 123156577386536) (lf 125905424130181) (lf 125905424130181)) (node (lf 8560262142083443769480) (lf 936836692953399310) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 132506789404873)) (node (node (lf 42333143965709) (lf 11275624488) (lf 42333143965709) (lf 42333143965709)) (node (lf 59926672416811) (lf 113263388508236) (lf 59926672416811) (lf 59926672416811)) (node (lf 62128917192721) (lf 1071946882005975076) (lf 62128917192721) (lf 62128917192721)) (lf 62129856716849)) (node (node (lf 97317584773257) (lf 8855337954478412857360) (lf 97317584773257) (lf 97317584773257)) (node (lf 8855301943827363070096) (lf 950356289807319082) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 1630359) (lf 6567833613938326896676) (lf 1630359) (lf 1630359)) (lf 2072813)) (node (node (lf 119309428072601) (lf 11274616860) (lf 119309428072601) (lf 119309428072601)) (node (lf 17114325151) (lf 6789194527430081380360) (lf 17114325151) (lf 17114325151)) (node (lf 12986944728738600517712) (lf 8707718984583891894322) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3473693))) (node (node (node (lf 40133315338247) (lf 3195235) (lf 40133315338247) (lf 40133315338247)) (node (lf 26940786663433) (lf 954868679756480570) (lf 26940786663433) (lf 26940786663433)) (node (lf 100344237589254090412032012) (lf 801728704534691860) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 7449960491)) (node (node (lf 918813498284261508) (lf 13826023502) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 15906218149) (lf 139652204838996) (lf 15906218149) (lf 15906218149)) (node (lf 123709085524113) (lf 1062942981286101034) (lf 123709085524113) (lf 123709085524113)) (lf 16175145137)) (node (node (lf 7748434236364146507923) (lf 864774695634042904) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 7852204053) (lf 950367285460631602) (lf 7852204053) (lf 7852204053)) (node (lf 761931) (lf 7674674287159932289060) (lf 761931) (lf 761931)) (lf 9408965512754617893054)) (node (node (lf 86871821664394) (lf 954873077803057180) (lf 86871821664394) (lf 86871821664394)) (node (lf 1581217) (lf 8781587002582412951560) (lf 1581217) (lf 1581217)) (node (lf 1990887) (lf 8707908139066776682552) (lf 1990887) (lf 1990887)) (lf 3309863)))) (node (node (node (node (lf 1335429) (lf 3506491) (lf 1335429) (lf 1335429)) (node (lf 8191210140627843072142) (lf 92369580261406) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 8412670170696942895236) (lf 1098966279404814348) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 16443580645)) (node (node (lf 110510650499205) (lf 3375485) (lf 110510650499205) (lf 110510650499205)) (node (lf 97318121824393) (lf 8265060184905422045248) (lf 97318121824393) (lf 97318121824393)) (node (lf 131405666967695) (lf 9002803822876323872788) (lf 131405666967695) (lf 131405666967695)) (lf 132507057627309)) (node (node (lf 113810124955783) (lf 756683904920027152) (lf 113810124955783) (lf 113810124955783)) (node (lf 1071961176731369614) (lf 116009215361044) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 134704470204565) (lf 936849888300892216) (lf 134704470204565) (lf 134704470204565)) (lf 138554908754132)) (node (node (lf 204823) (lf 9371810764144247308312) (lf 204823) (lf 204823)) (node (lf 12886417560) (lf 6789068426640514777096) (lf 12886417560) (lf 12886417560)) (node (lf 2056347) (lf 9002812842170206535722) (lf 2056347) (lf 2056347)) (lf 3227907))) (node (node (node (lf 2483134469) (lf 3391821) (lf 2483134469) (lf 2483134469)) (node (lf 303139) (lf 131951999451166) (lf 303139) (lf 303139)) (node (lf 110514274869385) (lf 7010591487311040937996) (lf 110514274869385) (lf 110514274869385)) (lf 15638257831)) (node (node (lf 11476770955) (lf 9664225296) (lf 11476770955) (lf 11476770955)) (node (lf 1400875) (lf 8855355999663247949896) (lf 1400875) (lf 1400875)) (node (lf 62128917192783) (lf 9002947938064399990804) (lf 62128917192783) (lf 62128917192783)) (lf 16175194343)) (node (node (lf 88520417992845) (lf 9371720687753653223440) (lf 88520417992845) (lf 88520417992845)) (node (lf 12953460909) (lf 127557510103144) (lf 12953460909) (lf 12953460909)) (node (lf 103367511432038938879508502) (lf 1099005863165591656) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 17114816747)) (node (node (lf 84122774184073) (lf 139648178307096) (lf 84122774184073) (lf 84122774184073)) (node (lf 35738356244511) (lf 6493992579054663139336) (lf 35738356244511) (lf 35738356244511)) (node (lf 14832804045) (lf 8707718983484380266544) (lf 14832804045) (lf 14832804045)) (lf 3326221))) (node (node (node (lf 2617319431) (lf 3359067) (lf 2617319431) (lf 2617319431)) (node (lf 1026913085091496068) (lf 1008900880973905964) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 7181295691) (lf 6789194530728616263694) (lf 7181295691) (lf 7181295691)) (lf 132506789388457)) (node (node (lf 81000834017446539126980612) (lf 1335354) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 26941055082509) (lf 131955086458956) (lf 26941055082509) (lf 26941055082509)) (node (lf 132505178595533) (lf 801732003874881574) (lf 132505178595533) (lf 132505178595533)) (lf 62129454063665)) (node (node (lf 6493974569610265067656) (lf 8855355968876922372112) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 12013813906) (lf 950373881993625642) (lf 12013813906) (lf 12013813906)) (node (lf 6510288981) (lf 8707655926492527198244) (lf 6510288981) (lf 6510288981)) (lf 16980484317)) (node (node (lf 7969822190145161576596) (lf 112155286781980) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1441187619047669808) (lf 6789203534629336137736) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1585320401457315920) (lf 9003074055346641010738) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3408159))) (node (node (node (lf 40134926016521) (lf 3178857) (lf 40134926016521) (lf 40134926016521)) (node (lf 57727112241161) (lf 1135017065582231610) (lf 57727112241161) (lf 57727112241161)) (node (lf 112713566560397) (lf 1044923084413141012) (lf 112713566560397) (lf 112713566560397)) (lf 16040943819)) (node (node (lf 918828891648401540) (lf 15033720928) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 16040468651) (lf 138554572243056) (lf 16040468651) (lf 16040468651)) (node (lf 8855378520966094717072) (lf 828759099197292592) (lf 8855378520966094717072) (lf 8855378520966094717072)) (lf 1990771)) (node (node (lf 46731190509587) (lf 10200776728) (lf 46731190509587) (lf 46731190509587)) (node (lf 4228325427) (lf 1062965522885083192) (lf 4228325427) (lf 4228325427)) (node (lf 1007699) (lf 9002839860469435924516) (lf 1007699) (lf 1007699)) (lf 17114734817)) (node (node (lf 1279072873654468620) (lf 13690830876) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 1614019) (lf 6789041407241773760524) (lf 1614019) (lf 1614019)) (node (lf 1925315) (lf 9003083065844430651448) (lf 1925315) (lf 1925315)) (lf 3244331)))) (node (node (node (node (lf 1597575) (lf 3440961) (lf 1597575) (lf 1597575)) (node (lf 123705863954585) (lf 1144001175226892318) (lf 123705863954585) (lf 123705863954585)) (node (lf 4899528711) (lf 6789140486433576091660) (lf 4899528711) (lf 4899528711)) (lf 15906676933)) (node (node (lf 110512261177481) (lf 3473789) (lf 110512261177481) (lf 110512261177481)) (node (lf 97318121808009) (lf 8855365002464456196160) (lf 97318121808009) (lf 97318121808009)) (node (lf 8191291231262545068174) (lf 8707664924895688933396) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 9298240007368016167084)) (node (node (lf 26939175854093) (lf 918813493921284112) (lf 26939175854093) (lf 26939175854093)) (node (lf 62126769446957) (lf 1062965520469164052) (lf 62126769446957) (lf 62126769446957)) (node (lf 9002984002601856041108) (lf 1044939577892864062) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 1040503)) (node (node (lf 10268893319) (lf 9371846792941266337816) (lf 10268893319) (lf 10268893319)) (node (lf 11585104751532957909018) (lf 738678308946083848) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 6510321741) (lf 8707800044979138199594) (lf 6510321741) (lf 6510321741)) (lf 3326211))) (node (node (node (lf 9463472261) (lf 3359055) (lf 9463472261) (lf 9463472261)) (node (lf 1351843) (lf 11274764328) (lf 1351843) (lf 1351843)) (node (lf 114912455598217) (lf 7231979437793722482700) (lf 114912455598217) (lf 114912455598217)) (lf 1908841)) (node (node (lf 13624270987) (lf 92369915805724) (lf 13624270987) (lf 13624270987)) (node (lf 90068884532266470469812234) (lf 113263120072776) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 62127843418185) (lf 792723705108496420) (lf 62127843418185) (lf 62127843418185)) (lf 17114718439)) (node (node (lf 114909770817679) (lf 8265006115321614434320) (lf 114909770817679) (lf 114909770817679)) (node (lf 16174686353) (lf 950352990869733412) (lf 16174686353) (lf 16174686353)) (node (lf 2023641) (lf 6567788577942053109796) (lf 2023641) (lf 2023641)) (lf 1711436586065756268)) (node (node (lf 101715094462601) (lf 1008893184392282140) (lf 101715094462601) (lf 101715094462601)) (node (lf 69823350956063) (lf 8560027915313891016712) (lf 69823350956063) (lf 69823350956063)) (node (lf 778319) (lf 7010591508201761865778) (lf 778319) (lf 778319)) (lf 3375385))) (node (node (node (lf 10134560903) (lf 3318163) (lf 10134560903) (lf 10134560903)) (node (lf 11342766215) (lf 7822320301741961707564) (lf 11342766215) (lf 11342766215)) (node (lf 15772278987) (lf 7674674275065304383502) (lf 15772278987) (lf 15772278987)) (lf 1080992019110461608)) (node (node (lf 95117487743115) (lf 12886237248) (lf 95117487743115) (lf 95117487743115)) (node (lf 11879686315) (lf 8855446074954330406990) (lf 11879686315) (lf 11879686315)) (node (lf 123709085573265) (lf 1062940782262845478) (lf 123709085573265) (lf 123709085573265)) (lf 16175194289)) (node (node (lf 7674638256168252833928) (lf 113259361976336) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 3825623077) (lf 1071972721200316458) (lf 3825623077) (lf 3825623077)) (node (lf 6510288921) (lf 7231925407792333471780) (lf 6510288921) (lf 6510288921)) (lf 14093884496544365527102)) (node (node (lf 1269787) (lf 139646432919580) (lf 1269787) (lf 1269787)) (node (lf 175926222979120) (lf 7010591485112017682440) (lf 175926222979120) (lf 175926222979120)) (node (lf 876647) (lf 8707718987882426777656) (lf 876647) (lf 876647)) (lf 3178789))) (node (node (node (lf 79791760605864921497911300) (lf 3178861) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 31338833158153) (lf 1135020364117164090) (lf 31338833158153) (lf 31338833158153)) (node (lf 8707854109071898132676) (lf 6567779561946705330196) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 1941613)) (node (node (lf 43432789794823) (lf 16107724912) (lf 43432789794823) (lf 43432789794823)) (node (lf 16040583345) (lf 950352988990685192) (lf 16040583345) (lf 16040583345)) (node (lf 696403) (lf 1044931881311469616) (lf 696403) (lf 696403)) (lf 16443662515)) (node (node (lf 1946329093) (lf 7527028270378879615000) (lf 1946329093) (lf 1946329093)) (node (lf 1515577) (lf 1098994320709419076) (lf 1515577) (lf 1515577)) (node (lf 1007643) (lf 9002947946860493013028) (lf 1007643) (lf 1007643)) (lf 16980517057)) (node (node (lf 10551960965571011592206) (lf 13825064988) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 46734412161093) (lf 6789068428839538032652) (lf 46734412161093) (lf 46734412161093)) (node (lf 1597603) (lf 9003074061943710777406) (lf 1597603) (lf 1597603)) (lf 3211569))))) (node (node (node (node (node (lf 90117) (lf 3506485) (lf 90117) (lf 90117)) (node (lf 105014166282395) (lf 1144037459110920220) (lf 105014166282395) (lf 105014166282395)) (node (lf 112713432342661) (lf 765699906978791436) (lf 112713432342661) (lf 112713432342661)) (lf 7047258181)) (node (node (lf 92918464454791) (lf 3162479) (lf 92918464454791) (lf 92918464454791)) (node (lf 57727649128457) (lf 16912449594) (lf 57727649128457) (lf 57727649128457)) (node (lf 8707854109071898083468) (lf 6567806583544469602324) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 110016824881924623630630988)) (node (node (lf 9731956871) (lf 17047249022) (lf 9731956871) (lf 9731956871)) (node (lf 16040583339) (lf 950352989259120652) (lf 16040583339) (lf 16040583339)) (node (lf 1990867) (lf 855781796473192498) (lf 1990867) (lf 1990867)) (lf 8389566579)) (node (node (lf 116558434312338) (lf 864774695634288664) (lf 116558434312338) (lf 116558434312338)) (node (lf 4362543129) (lf 8707493781512778776584) (lf 4362543129) (lf 4362543129)) (node (lf 1810587) (lf 6789203551122010554406) (lf 1810587) (lf 1810587)) (lf 139654889996480))) (node (node (node (lf 7158066364012550996100) (lf 3195205) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 123705863905425) (lf 109961766567966) (lf 123705863905425) (lf 123705863905425)) (node (lf 57729796874309) (lf 6789167508031340363788) (lf 57729796874309) (lf 57729796874309)) (lf 7449944167)) (node (node (lf 7379454317793297612932) (lf 3408255) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 101716705222793) (lf 123158187999296) (lf 101716705222793) (lf 101716705222793)) (node (lf 44535523156041) (lf 8707691946493453205524) (lf 44535523156041) (lf 44535523156041)) (lf 69826572574827)) (node (node (lf 26939175837705) (lf 1143993478645252112) (lf 26939175837705) (lf 26939175837705)) (node (lf 62126769446929) (lf 122606956314666) (lf 62126769446929) (lf 62126769446929)) (node (lf 974937) (lf 1044942876427747396) (lf 974937) (lf 974937)) (lf 8523849851)) (node (node (lf 10330428896601853558792) (lf 113259898847256) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 16913006764) (lf 855771899257929736) (lf 16913006764) (lf 16913006764)) (node (lf 6241820701) (lf 8707664940288851722288) (lf 6241820701) (lf 6241820701)) (lf 3227913))) (node (node (node (lf 11074117765) (lf 3244369) (lf 11074117765) (lf 11074117765)) (node (lf 88255274378863047984037892) (lf 112161460944936) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 7969930299079227113608) (lf 747685508603494414) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 13282128667113555558440)) (node (node (lf 15944059559947) (lf 10940039198) (lf 15944059559947) (lf 15944059559947)) (node (lf 1417261) (lf 139651399532616) (lf 1417261) (lf 1417261)) (node (lf 62128917192777) (lf 936838893184614436) (lf 62128917192777) (lf 62128917192777)) (lf 62129856946257)) (node (node (lf 97317584773261) (lf 7600959357463881646096) (lf 97317584773261) (lf 97317584773261)) (node (lf 106114751733905) (lf 1098994318561935396) (lf 106114751733905) (lf 106114751733905)) (node (lf 2023647) (lf 6789167521225479897124) (lf 2023647) (lf 2023647)) (lf 16980599029)) (node (node (lf 119309428007061) (lf 864783491727163420) (lf 119309428007061) (lf 119309428007061)) (node (lf 12953575583) (lf 8560036922513145774088) (lf 12953575583) (lf 12953575583)) (node (lf 2089183) (lf 9002839868166017318962) (lf 2089183) (lf 2089183)) (lf 3375389))) (node (node (node (lf 7305658333200028598407) (lf 3514795) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 22542605918217) (lf 131952938975276) (lf 22542605918217) (lf 22542605918217)) (node (lf 59928820162573) (lf 747685509006147604) (lf 59928820162573) (lf 59928820162573)) (lf 1925227)) (node (node (lf 112711552868493) (lf 13422362691) (lf 112711552868493) (lf 112711552868493)) (node (lf 11879686285) (lf 123159530176596) (lf 11879686285) (lf 11879686285)) (node (lf 132506252353741) (lf 882798996190953514) (lf 132506252353741) (lf 132506252353741)) (lf 16175177905)) (node (node (lf 12013707411) (lf 138548129792016) (lf 12013707411) (lf 12013707411)) (node (lf 7852154901) (lf 1098994319367241776) (lf 7852154901) (lf 7852154901)) (node (lf 15101272265) (lf 9002812838871671652388) (lf 15101272265) (lf 15101272265)) (lf 17114783983)) (node (node (lf 3959676955) (lf 1144019866924613660) (lf 3959676955) (lf 3959676955)) (node (lf 1581241) (lf 7674728314962298044424) (lf 1581241) (lf 1581241)) (node (lf 1876163) (lf 8560226100085774745656) (lf 1876163) (lf 1876163)) (lf 3162407)))) (node (node (node (node (lf 1106053) (lf 3522871) (lf 1106053) (lf 1106053)) (node (lf 8191075032088930599054) (lf 17046683676) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 117111747289221) (lf 936836692819181580) (lf 117111747289221) (lf 117111747289221)) (lf 7852564549)) (node (node (lf 110512261111943) (lf 3449251) (lf 110512261111943) (lf 110512261111943)) (node (lf 92919941079177) (lf 8265042170506912530496) (lf 92919941079177) (lf 92919941079177)) (node (lf 100949364644900102929465358) (lf 6789194534027151147028) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 139104127639757)) (node (node (lf 10671480971) (lf 8855121781696298680336) (lf 10671480971) (lf 10671480971)) (node (lf 855780697633505422) (lf 936825693877698572) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 102762089264516544363790356) (lf 1098976176351641650) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 139104664576213)) (node (node (lf 1237015) (lf 10201022488) (lf 1237015) (lf 1237015)) (node (lf 106115288604825) (lf 720657313366704136) (lf 106115288604825) (lf 106115288604825)) (node (lf 1728667) (lf 6789194546121779052586) (lf 1728667) (lf 1728667)) (lf 3187075))) (node (node (node (lf 2483101701) (lf 3408201) (lf 2483101701) (lf 2483101701)) (node (lf 1008911880453079192) (lf 113260301500446) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 99135754527527676485877828) (lf 6789203536828359393292) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 16040927463)) (node (node (lf 5033517067) (lf 3539327) (lf 5033517067) (lf 5033517067)) (node (lf 6789194545579406164104) (lf 7600977402648716738632) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 53331750412361) (lf 8560145015501272629268) (lf 53331750412361) (lf 53331750412361)) (lf 13503584177088541573222)) (node (node (lf 10035389090457605750796) (lf 9371702673355143708688) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 11216124835161333661712) (lf 122607895838776) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 974919) (lf 1098992669026058320) (lf 974919) (lf 974919)) (lf 16980599027)) (node (node (lf 10330573028832560988168) (lf 123155503644696) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 16913006764) (lf 1062937482117349384) (lf 16913006764) (lf 16913006764)) (node (lf 15101305045) (lf 8560118009296671146032) (lf 15101305045) (lf 15101305045)) (lf 3195149))) (node (node (node (lf 13221798021) (lf 3424599) (lf 13221798021) (lf 13221798021)) (node (lf 774711505958748292) (lf 9298167911833444024360) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 8560262142083443753096) (lf 6567779558648170446862) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 132506789404841)) (node (node (lf 42334217707533) (lf 918828892922937388) (lf 42334217707533) (lf 42334217707533)) (node (lf 24741897609229) (lf 116561923440716) (lf 24741897609229) (lf 24741897609229)) (node (lf 101553901283135817486237712) (lf 1098968479770247204) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 62129722695761)) (node (node (lf 114909770817673) (lf 109960827043856) (lf 114909770817673) (lf 114909770817673)) (node (lf 1466419) (lf 950357389318963242) (lf 1466419) (lf 1466419)) (node (lf 2023575) (lf 6789194542823244169252) (lf 2023575) (lf 2023575)) (lf 2072797)) (node (node (lf 119309428007049) (lf 1134999473395925020) (lf 119309428007049) (lf 119309428007049)) (node (lf 139650863194270) (lf 7674638242969750470664) (lf 139650863194270) (lf 139650863194270)) (node (lf 12986944728738600517712) (lf 9002866889763781591090) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3490077))) (node (node (node (lf 13745036271621) (lf 3228003) (lf 13745036271621) (lf 13745036271621)) (node (lf 57727649128487) (lf 12885426234) (lf 57727649128487) (lf 57727649128487)) (node (lf 100344827939109294114947084) (lf 828750302298963988) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 16040960235)) (node (node (lf 7527046280383705464964) (lf 14228414548) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 130303739076749) (lf 131956428636256) (lf 130303739076749) (lf 130303739076749)) (node (lf 132505178546321) (lf 1071950180540858410) (lf 132505178546321) (lf 132505178546321)) (lf 132506789224625)) (node (node (lf 1220629) (lf 918817891967795224) (lf 1220629) (lf 1220629)) (node (lf 7852040213) (lf 1062965522482430002) (lf 7852040213) (lf 7852040213)) (node (lf 1007709) (lf 8560118002699601379364) (lf 1007709) (lf 1007709)) (lf 17114833137)) (node (node (lf 1279038238836817932) (lf 13422362652) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 106115288670369) (lf 9002947931467330224136) (lf 106115288670369) (lf 106115288670369)) (node (lf 1892547) (lf 9003056044246666379320) (lf 1892547) (lf 1892547)) (lf 3326247)))) (node (node (node (node (lf 1597573) (lf 3350935) (lf 1597573) (lf 1597573)) (node (lf 8191210140077751713934) (lf 94568603549726) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 8412670172895966150788) (lf 6272631652368769122316) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 15638241477)) (node (node (lf 92919001325701) (lf 3391869) (lf 92919001325701) (lf 92919001325701)) (node (lf 128104984289447) (lf 8855355995265201438784) (lf 128104984289447) (lf 128104984289447)) (node (lf 113813078204559) (lf 6789203541226405904404) (lf 113813078204559) (lf 113813078204559)) (lf 130307497500845)) (node (node (lf 13892837519) (lf 79168729743376) (lf 13892837519) (lf 13892837519)) (node (lf 1071961176731336846) (lf 950352989795991572) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 9003002018649834406084) (lf 1044936279357980728) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 134706416615636)) (node (node (lf 253975) (lf 7822320290746845429784) (lf 253975) (lf 253975)) (node (lf 105565532782744) (lf 7674512142180183867400) (lf 105565532782744) (lf 105565532782744)) (node (lf 9224371956932425629850) (lf 7010591503803715354666) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3252619))) (node (node (node (lf 4630618117) (lf 3457357) (lf 4630618117) (lf 4630618117)) (node (lf 319523) (lf 138549069316126) (lf 319523) (lf 319523)) (node (lf 128107132035271) (lf 7674674273965792755724) (lf 128107132035271) (lf 128107132035271)) (lf 16040911015)) (node (node (lf 13624254603) (lf 13087408144) (lf 13624254603) (lf 13624254603)) (node (lf 10994520700901422022666) (lf 112163608428616) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 53331750412305) (lf 9003074038853966594068) (lf 53331750412305) (lf 53331750412305)) (lf 17114734831)) (node (node (lf 97316511015053) (lf 918813493921529872) (lf 97316511015053) (lf 97316511015053)) (node (lf 11879686289) (lf 129756533358700) (lf 11879686289) (lf 11879686289)) (node (lf 1777875) (lf 1071986464424575084) (lf 1777875) (lf 1777875)) (lf 1144052860663513322)) (node (node (lf 101715094462613) (lf 756691601501437980) (lf 101715094462613) (lf 101715094462613)) (node (lf 69823350956091) (lf 6567779555349635563528) (lf 69823350956091) (lf 69823350956091)) (node (lf 16980353237) (lf 9002866888664269963312) (lf 16980353237) (lf 16980353237)) (lf 3326223))) (node (node (node (lf 4764803079) (lf 3391835) (lf 4764803079) (lf 4764803079)) (node (lf 1026915284114751620) (lf 11543199788) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 13893214411) (lf 8707655914397899292686) (lf 13893214411) (lf 13893214411)) (lf 128108474212521)) (node (node (lf 81000834017453136398098442) (lf 548922) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 59926672416805) (lf 138552156323916) (lf 59926672416805) (lf 59926672416805)) (node (lf 114912858316945) (lf 828753601639153702) (lf 114912858316945) (lf 114912858316945)) (lf 16175194345)) (node (node (lf 7674638247921714299016) (lf 112159850332176) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 16241811618) (lf 1044951123436044330) (lf 16241811618) (lf 16241811618)) (node (lf 5973385289) (lf 9002803831672416895012) (lf 5973385289) (lf 5973385289)) (lf 2089087)) (node (node (lf 7969822186296669536392) (lf 123151745237020) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 175926223028280) (lf 7674647250169005228040) (lf 175926223028280) (lf 175926223028280)) (node (lf 15101206689) (lf 9003083062545895768114) (lf 15101206689) (lf 15101206689)) (lf 3473695))) (node (node (node (lf 40134926082057) (lf 3211625) (lf 40134926082057) (lf 40134926082057)) (node (lf 31339370061861) (lf 13690830906) (lf 31339370061861) (lf 31339370061861)) (node (lf 114912724033677) (lf 1062937482922655764) (lf 114912724033677) (lf 114912724033677)) (lf 16040943787)) (node (node (lf 1171471) (lf 15033172035) (lf 1171471) (lf 1171471)) (node (lf 12819243175) (lf 139654083887216) (lf 12819243175) (lf 12819243175)) (node (lf 8855446076609906966672) (lf 855780696961564720) (lf 8855446076609906966672) (lf 8855446076609906966672)) (lf 7852679219)) (node (node (lf 1946361877) (lf 1134990677302804504) (lf 1946361877) (lf 1946361877)) (node (lf 3825623079) (lf 1098994319904112696) (lf 3825623079) (lf 3825623079)) (node (lf 679963) (lf 7674701308757696561188) (lf 679963) (lf 679963)) (lf 17114734785)) (node (node (lf 10478164980977407000588) (lf 954876376337989660) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1630403) (lf 720657313635139596) (lf 1630403) (lf 1630403)) (node (lf 1925283) (lf 8781587032269226901566) (lf 1925283) (lf 1925283)) (lf 3309867)))) (node (node (node (node (lf 1204363) (lf 3506497) (lf 1204363) (lf 1204363)) (node (lf 106113677910161) (lf 7822284265248361283614) (lf 106113677910161) (lf 106113677910161)) (node (lf 13893181639) (lf 8707601870102859120652) (lf 13893181639) (lf 13893181639)) (lf 15906676901)) (node (node (lf 110512261243017) (lf 3506557) (lf 110512261243017) (lf 110512261243017)) (node (lf 128104984289445) (lf 8265096213702441074752) (lf 128104984289445) (lf 128104984289445)) (node (lf 8781650092566125297806) (lf 9002812830075578630164) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 9298240007368015970476)) (node (node (lf 44531361898509) (lf 927820693310242832) (lf 44531361898509) (lf 44531361898509)) (node (lf 62125695672337) (lf 116009483894820) (lf 62125695672337) (lf 62125695672337)) (node (lf 9003002017000365523092) (lf 1062953976402378814) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 17114783987)) (node (node (lf 10671546515) (lf 7822338305145354944536) (lf 10671546515) (lf 10671546515)) (node (lf 11585104751532957843482) (lf 747685508200841224) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 8389402717) (lf 8707908131370195288106) (lf 8389402717) (lf 8389402717)) (lf 3350935))) (node (node (node (lf 10000343173) (lf 3408207) (lf 10000343173) (lf 10000343173)) (node (lf 1368227) (lf 8265006128515753967656) (lf 1368227) (lf 1368227)) (node (lf 128107668906181) (lf 8707745985290935238668) (lf 128107668906181) (lf 128107668906181)) (lf 62129453998121)) (node (node (lf 11476885643) (lf 13086703644) (lf 11476885643) (lf 11476885643)) (node (lf 10994736881380117200906) (lf 116561655005256) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 44535388905489) (lf 801730904363253796) (lf 44535388905489) (lf 44535388905489)) (lf 17114718415)) (node (node (lf 114910844559503) (lf 8855301925681393827856) (lf 114910844559503) (lf 114910844559503)) (node (lf 106114751766697) (lf 950357388916310052) (lf 106114751766697) (lf 106114751766697)) (node (lf 1777815) (lf 6789149506826970382372) (lf 1777815) (lf 1777815)) (lf 1711436586065756252)) (node (node (lf 88520954912905) (lf 1080950779503951900) (lf 88520954912905) (lf 88520954912905)) (node (lf 4228341791) (lf 9002749773083725561864) (lf 4228341791) (lf 4228341791)) (node (lf 1040479) (lf 7231952437086679138354) (lf 1040479) (lf 1040479)) (lf 3408153))) (node (node (node (lf 11208302727) (lf 3375457) (lf 11208302727) (lf 11208302727)) (node (lf 1035920284480454790) (lf 8855355984270085161004) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 8634004080183119200394) (lf 9002839848374808018958) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 8855486620552901755048)) (node (node (lf 112709673787531) (lf 13087801408) (lf 112709673787531) (lf 112709673787531)) (node (lf 11611234469) (lf 123159127523406) (lf 11611234469) (lf 11611234469)) (node (lf 132505178595473) (lf 1098969579281874982) (lf 132505178595473) (lf 132505178595473)) (lf 132507191877809)) (node (node (lf 1204243) (lf 116557896908816) (lf 1204243) (lf 1204243)) (node (lf 3825623061) (lf 1098994318964588586) (lf 3825623061) (lf 3825623061)) (node (lf 5973286937) (lf 7674647265562168016932) (lf 5973286937) (lf 5973286937)) (lf 14093884494345342271550)) (node (node (lf 2080612379) (lf 954868679756480540) (lf 2080612379) (lf 2080612379)) (node (lf 12953575609) (lf 7674674271766769500168) (lf 12953575609) (lf 12953575609)) (node (lf 106994141370981130044981282) (lf 8781505964177399201848) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3195173))) (node (node (node (lf 79791760605869319544422404) (lf 3195245) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 57728185999397) (lf 14227767354) (lf 57728185999397) (lf 57728185999397)) (node (lf 8117504253868195217548) (lf 6789140490831622602772) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 68727060930637)) (node (node (lf 9961593089371192508422) (lf 16912769148) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 16040468623) (lf 1062972116733624328) (lf 16040468623) (lf 16040468623)) (node (lf 942163) (lf 1062946279820984368) (lf 942163) (lf 942163)) (lf 16577880243)) (node (node (lf 5704491029) (lf 7822176175558769311768) (lf 5704491029) (lf 5704491029)) (node (lf 532537) (lf 1071984268823871592) (lf 532537) (lf 532537)) (node (lf 104576584825608356753915930) (lf 9003074047650059616292) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 16980385985)) (node (node (lf 10551960982613777399830) (lf 1080980466318344220) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 97926681079912863791333380) (lf 8707529812508821061644) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 8929278100447367282850) (lf 9003056050843736145988) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3244337))))) (node (node (node (node (node (lf 90119) (lf 3359031) (lf 90119) (lf 90119)) (node (lf 105014166282383) (lf 16107044892) (lf 105014166282383) (lf 105014166282383)) (node (lf 125908377215173) (lf 792721504743063564) (lf 125908377215173) (lf 125908377215173)) (lf 7852630117)) (node (node (lf 110510650499207) (lf 3342703) (lf 110510650499207) (lf 110510650499207)) (node (lf 57728185999369) (lf 17046683706) (lf 57728185999369) (lf 57728185999369)) (node (lf 61028331806735) (lf 6789167512429386874900) (lf 61028331806735) (lf 61028331806735)) (lf 110016824881924623630630956)) (node (node (lf 10671497359) (lf 1144052856904466556) (lf 10671497359) (lf 10671497359)) (node (lf 16040419471) (lf 950357387305697292) (lf 16040419471) (lf 16040419471)) (node (lf 1728659) (lf 936846589766008882) (lf 1728659) (lf 1728659)) (lf 8389566565)) (node (node (lf 954846693886673028) (lf 900803493190123544) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 3825541145) (lf 720654014831771656) (lf 3825541145) (lf 3825541145)) (node (lf 1827019) (lf 9002812839971183280166) (lf 1827019) (lf 1827019)) (lf 139654084690112))) (node (node (node (lf 1089541) (lf 3227973) (lf 1089541) (lf 1089541)) (node (lf 123708011454617) (lf 8265060166213724373022) (lf 123708011454617) (lf 123708011454617)) (node (lf 44535120437257) (lf 8707628891700623392780) (lf 44535120437257) (lf 44535120437257)) (lf 7047274535)) (node (node (lf 1006739467) (lf 3441023) (lf 1006739467) (lf 1006739467)) (node (lf 128105521225897) (lf 131954281152576) (lf 128105521225897) (lf 128105521225897)) (node (lf 53331750412365) (lf 8781478922788425629716) (lf 53331750412365) (lf 53331750412365)) (lf 69826572574799)) (node (node (lf 44531361882121) (lf 7084261372214724771856) (lf 44531361882121) (lf 44531361882121)) (node (lf 11215908654132547092496) (lf 116010423418930) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 729111) (lf 1062957274937262148) (lf 729111) (lf 729111)) (lf 8389615675)) (node (node (lf 10330573011789929414664) (lf 8855392002071987912728) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 2064576) (lf 882793497022201864) (lf 2064576) (lf 2064576)) (node (lf 8389369933) (lf 9002812845468741419056) (lf 8389369933) (lf 8389369933)) (lf 3293449))) (node (node (node (lf 13221601413) (lf 3391829) (lf 13221601413) (lf 13221601413)) (node (lf 95119098552453) (lf 8855364989270316662824) (lf 95119098552453) (lf 95119098552453)) (node (lf 8560226109437932765320) (lf 765699907113009166) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 13282160193960348811304)) (node (node (lf 15944059559941) (lf 13087522846) (lf 15944059559941) (lf 15944059559941)) (node (lf 26941055131685) (lf 8265069198701746569292) (lf 26941055131685) (lf 26941055131685)) (node (lf 53331750363153) (lf 1044925284241702948) (lf 53331750363153) (lf 53331750363153)) (lf 62129856946225)) (node (node (lf 114909770817677) (lf 7822320286348798918672) (lf 114909770817677) (lf 114909770817677)) (node (lf 132503030800529) (lf 1099000915631702052) (lf 132503030800529) (lf 132503030800529)) (node (lf 1826967) (lf 8707628904894762926116) (lf 1826967) (lf 1826967)) (lf 16980549869)) (node (node (lf 101715631349897) (lf 954855485616750620) (lf 101715631349897) (lf 101715631349897)) (node (lf 17114341567) (lf 7674611221371986198536) (lf 17114341567) (lf 17114341567)) (node (lf 1826975) (lf 7674701316454277955634) (lf 1826975) (lf 1826975)) (lf 3391773))) (node (node (node (lf 1122313) (lf 3539297) (lf 1122313) (lf 1122313)) (node (lf 57727112241189) (lf 138550008840236) (lf 57727112241189) (lf 57727112241189)) (node (lf 59928551661581) (lf 765699907515662356) (lf 59928551661581) (lf 59928551661581)) (lf 7449976939)) (node (node (lf 112711552835717) (lf 13423370312) (lf 112711552835717) (lf 112711552835717)) (node (lf 15906250925) (lf 131955623329876) (lf 15906250925) (lf 15906250925)) (node (lf 123709085556881) (lf 936842191719497770) (lf 123709085556881) (lf 123709085556881)) (lf 132507057660081)) (node (node (lf 12013723795) (lf 139647641436176) (lf 12013723795) (lf 12013723795)) (node (lf 3825508373) (lf 950360688390766642) (lf 3825508373) (lf 3825508373)) (node (lf 15101272217) (lf 7010591500505180471332) (lf 15101272217) (lf 15101272217)) (lf 17114783935)) (node (node (lf 10671579283) (lf 918844280247222300) (lf 10671579283) (lf 10671579283)) (node (lf 12953460897) (lf 8560226073697495678984) (lf 12953460897) (lf 12953460897)) (node (lf 1876131) (lf 8707800052675719594040) (lf 1876131) (lf 1876131)) (lf 3211559)))) (node (node (node (node (lf 1138821) (lf 3359035) (lf 1138821) (lf 1138821)) (node (lf 8191210140627843104918) (lf 1144052852273938460) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 7822338331541218279556) (lf 1044923083876270092) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 6778560549)) (node (node (lf 84122371432581) (lf 3187075) (lf 84122371432581) (lf 84122371432581)) (node (lf 128104447402149) (lf 109964048269376) (lf 128104447402149) (lf 128104447402149)) (node (lf 100949364644900102929432590) (lf 7674638249566820237332) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 139104396091597)) (node (node (lf 113810124955787) (lf 83572547584016) (lf 113810124955787) (lf 113810124955787)) (node (lf 1071961176731369638) (lf 1062926485121818636) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 102762974726248130400632852) (lf 855785095008075832) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 139104664461525)) (node (node (lf 1677910035) (lf 7822284261949826400280) (lf 1677910035) (lf 1677910035)) (node (lf 105565532782744) (lf 6051198663690790535176) (lf 105565532782744) (lf 105565532782744)) (node (lf 2056395) (lf 8707655929791062081578) (lf 2056395) (lf 2056395)) (lf 3195139))) (node (node (node (lf 4630585349) (lf 3424585) (lf 4630585349) (lf 4630585349)) (node (lf 1008911880453079184) (lf 116558836432926) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 99135164195684672269221896) (lf 8707664920497642422284) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 16577798375)) (node (node (lf 9597722763) (lf 1597475) (lf 9597722763) (lf 9597722763)) (node (lf 8560118009301034123428) (lf 7822338331533634011208) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 62127843434569) (lf 9002866873271107174420) (lf 62127843434569) (lf 62127843434569)) (lf 13503521126143666995278)) (node (node (lf 10035389090457605750792) (lf 774698304637599760) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 91882494649641645356941328) (lf 107762877620292) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (node (lf 581655) (lf 1062977066146562152) (lf 581655) (lf 581655)) (lf 16980599019)) (node (node (lf 10330573028832560971784) (lf 131951596797976) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 1564735) (lf 1098966279136378888) (lf 1564735) (lf 1564735)) (node (lf 15101305037) (lf 8707691961886615994416) (lf 15101305037) (lf 15101305037)) (lf 3244301))) (node (node (node (lf 7231862348606289805445) (lf 3490135) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1026915284316102818) (lf 131952670539816) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 1663051) (lf 6789140487533087719438) (lf 1663051) (lf 1663051)) (lf 128108608430249)) (node (node (lf 42334217805837) (lf 13087637548) (lf 42334217805837) (lf 42334217805837)) (node (lf 59926403964965) (lf 8855446073854818779212) (lf 59926403964965) (lf 59926403964965)) (node (lf 114912858317001) (lf 765703206855852070) (lf 114912858317001) (lf 114912858317001)) (lf 62129722695729)) (node (node (lf 114910844559497) (lf 7600977371862391160848) (lf 114910844559497) (lf 114910844559497)) (node (lf 483379) (lf 950360687853895722) (lf 483379) (lf 483379)) (node (lf 9076798002143725928598) (lf 7674638258362913259556) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 16980549869)) (node (node (lf 6789122479188201341064) (lf 11543085084) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1581121) (lf 8560081958509419560968) (lf 1581121) (lf 1581121)) (node (lf 1585320401457348696) (lf 9002893911361545863218) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3522845))) (node (node (node (lf 22541666230281) (lf 3309923) (lf 22541666230281) (lf 22541666230281)) (node (lf 31338833174537) (lf 1144019866924613690) (lf 31338833174537) (lf 31338833174537)) (node (lf 114912724082885) (lf 882793497827508244) (lf 114912724082885) (lf 114912724082885)) (lf 15906726059)) (node (node (lf 918828891648401546) (lf 14228676692) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 8707655931444491223180) (lf 138553498501216) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 132506252353681) (lf 1098971778305130538) (lf 132506252353681) (lf 132506252353681)) (lf 16174948529)) (node (node (lf 15944596496403) (lf 1008889885857382424) (lf 15944596496403) (lf 15944596496403)) (node (lf 1387139474911428628) (lf 1098994319501459506) (lf 1387139474911428628) (lf 1387139474911428628)) (node (lf 761883) (lf 8707691955289546227748) (lf 761883) (lf 761883)) (lf 17114833121)) (node (node (lf 10478164980977407000588) (lf 1135017065582231580) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1597507) (lf 8707908112678497615880) (lf 1597507) (lf 1597507)) (node (lf 1892515) (lf 8781713129760258621496) (lf 1892515) (lf 1892515)) (lf 3162411)))) (node (node (node (node (lf 1138823) (lf 3375425) (lf 1138823) (lf 1138823)) (node (lf 88521357598865) (lf 864777994169171998) (lf 88521357598865) (lf 88521357598865)) (node (lf 1630279) (lf 6493992581253686394892) (lf 1630279) (lf 1630279)) (lf 15638241445)) (node (node (lf 92919001391241) (lf 3416479) (lf 92919001391241) (lf 92919001391241)) (node (lf 128105521160359) (lf 112163071557696) (lf 128105521160359) (lf 128105521160359)) (node (lf 131405532717199) (lf 7010564470111323176980) (lf 131405532717199) (lf 131405532717199)) (lf 139104127393965)) (node (node (lf 1187857) (lf 864770297587531792) (lf 1187857) (lf 1187857)) (node (lf 1450033) (lf 950356288330924052) (lf 1450033) (lf 1450033)) (node (lf 8117540287063797563540) (lf 1062950677867495480) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 1135041812513980628)) (node (node (lf 10268893331) (lf 8265042148516679974936) (lf 10268893331) (lf 10268893331)) (node (lf 11584834533905444192282) (lf 8707529810309797806088) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 1810525) (lf 8707691958588081111082) (lf 1810525) (lf 1810525)) (lf 3293443))) (node (node (node (lf 4630683653) (lf 3490125) (lf 4630683653) (lf 4630683653)) (node (lf 352291) (lf 139648580960286) (lf 352291) (lf 352291)) (node (lf 128106595147913) (lf 8707691942095406694412) (lf 128106595147913) (lf 128106595147913)) (lf 16577781927)) (node (node (lf 10403045515) (lf 10939990040) (lf 10403045515) (lf 10403045515)) (node (lf 10994736881380184383522) (lf 8265069196502723313736) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 62127843434513) (lf 747687708834709540) (lf 62127843434513) (lf 62127843434513)) (lf 16175194319)) (node (node (lf 114908697059469) (lf 9664151568) (lf 114908697059469) (lf 114908697059469)) (node (lf 11879653521) (lf 134154579869812) (lf 11879653521) (lf 11879653521)) (node (lf 1827033) (lf 1099008062188847212) (lf 1827033) (lf 1827033)) (lf 2072701)) (node (node (lf 88520954929289) (lf 86865311154204) (lf 88520954929289) (lf 88520954929289)) (node (lf 4362592287) (lf 6789140484234552836104) (lf 4362592287) (lf 4362592287)) (node (lf 16980353229) (lf 9002947953457562779696) (lf 16980353229) (lf 16980353229)) (lf 3522833))) (node (node (node (lf 2617368583) (lf 3473755) (lf 2617368583) (lf 2617368583)) (node (lf 1368103) (lf 105564659515436) (lf 1368103) (lf 1368103)) (node (lf 15772262603) (lf 6789203537927871021070) (lf 15772262603) (lf 15772262603)) (lf 132506789159081)) (node (node (lf 81000834017453136196747268) (lf 1597498) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 59926672416781) (lf 139651667968076) (lf 59926672416781) (lf 59926672416781)) (node (lf 123709085573321) (lf 882796797167697958) (lf 123709085573321) (lf 123709085573321)) (lf 132507192074449)) (node (node (lf 7674638256168252850316) (lf 9371864802941729341456) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 133052920774802) (lf 1062965521945559082) (lf 133052920774802) (lf 133052920774802)) (node (lf 5973385241) (lf 6789203550022498926628) (lf 5973385241) (lf 5973385241)) (lf 14093884496544902529118)) (node (node (lf 7969822190145161576584) (lf 475164) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 175926223028272) (lf 8707664918298619166728) (lf 175926223028272) (lf 175926223028272)) (node (lf 8302034753247350751392) (lf 7231979461982978293816) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 3490079))) (node (node (node (lf 79790579942186610048679940) (lf 3309929) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 26940786647049) (lf 1135019264605519930) (lf 26940786647049) (lf 26940786647049)) (node (lf 121510062301325) (lf 1098966279941685268) (lf 121510062301325) (lf 121510062301325)) (lf 15772246187)) (node (node (lf 43431850270731) (lf 15033983072) (lf 43431850270731) (lf 43431850270731)) (node (lf 11879637135) (lf 139654889193596) (lf 11879637135) (lf 11879637135)) (node (lf 8855446076609906933904) (lf 882802294725836848) (lf 8855446076609906933904) (lf 8855446076609906933904)) (lf 16577896691)) (node (node (lf 46731190542357) (lf 1143997876691763224) (lf 46731190542357) (lf 46731190542357)) (node (lf 4228325415) (lf 1099000916973879352) (lf 4228325415) (lf 4228325415)) (node (lf 1007691) (lf 9002866882067200196644) (lf 1007691) (lf 1007691)) (lf 17114603713)) (node (node (lf 1279072873654419468) (lf 1008919572671741980) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 1663171) (lf 6493920523659648335884) (lf 1663171) (lf 1663171)) (node (lf 1990851) (lf 9002947961154144174142) (lf 1990851) (lf 1990851)) (lf 3326251)))) (node (node (node (node (lf 1597579) (lf 3522881) (lf 1597579) (lf 1597579)) (node (lf 123705863954577) (lf 8855301933377975222302) (lf 123705863954577) (lf 123705863954577)) (node (lf 13490512007) (lf 9002749775282748817420) (lf 13490512007) (lf 13490512007)) (lf 16443547845)) (node (node (lf 6198790635083801870468) (lf 3539325) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 101716168319113) (lf 8855392024062220468288) (lf 101716168319113) (lf 101716168319113)) (node (lf 8781650092566125265038) (lf 7010591491709087449108) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 9298226494919463764140)) (node (node (lf 26939175854089) (lf 1008885487810871312) (lf 26939175854089) (lf 26939175854089)) (node (lf 35737416572945) (lf 122606553661476) (lf 35737416572945) (lf 35737416572945)) (node (lf 729171) (lf 1071961175657136190) (lf 729171) (lf 729171)) (lf 17114783975)) (node (node (lf 10671546503) (lf 112160387203096) (lf 10671546503) (lf 10671546503)) (node (lf 11585104749883086422042) (lf 765699906710355976) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 6510321693) (lf 9003074050948594499626) (lf 6510321693) (lf 6510321693)) (lf 3547567))) (node (node (node (lf 11074084997) (lf 3440975) (lf 11074084997) (lf 11074084997)) (node (lf 1400995) (lf 105564391079976) (lf 1400995) (lf 1400995)) (node (lf 128106595131529) (lf 8707908114877520871436) (lf 128106595131529) (lf 128106595131529)) (lf 13282160193960349040712)) (node (node (lf 13624500363) (lf 1335324) (lf 13624500363) (lf 13624500363)) (node (lf 15772000427) (lf 8855446071655795523656) (lf 15772000427) (lf 15772000427)) (node (lf 62128917192781) (lf 828752502127525924) (lf 62128917192781) (lf 62128917192781)) (lf 9372026984762366017742)) (node (node (lf 88520417976457) (lf 105562780467216) (lf 88520417976457) (lf 88520417976457)) (node (lf 97318390276241) (lf 1004400584444756004) (lf 97318390276241) (lf 97318390276241)) (node (lf 1728711) (lf 8560036937906308562980) (lf 1728711) (lf 1728711)) (lf 1711436586065690716)) (node (node (lf 101715631349909) (lf 10603446300) (lf 101715631349909) (lf 101715631349909)) (node (lf 8523341883) (lf 6494001586253917896712) (lf 8523341883) (lf 8523341883)) (node (lf 778271) (lf 7674674294856513683506) (lf 778271) (lf 778271)) (lf 3424537))) (node (node (node (lf 13355786375) (lf 3408225) (lf 13355786375) (lf 13355786375)) (node (lf 1384489) (lf 112161729380396) (lf 1384489) (lf 1384489)) (node (lf 1679437) (lf 9002947934765865107470) (lf 1679437) (lf 1679437)) (lf 1049465172316979368)) (node (node (lf 112711552835723) (lf 1080973872671359048) (lf 112711552835723) (lf 112711552835723)) (node (lf 11611234445) (lf 131955220676686) (lf 11611234445) (lf 11611234445)) (node (lf 123709085556937) (lf 792727003643379754) (lf 123709085556937) (lf 123709085556937)) (lf 16175177961)) (node (node (lf 3422724115) (lf 8855446040869469945872) (lf 3422724115) (lf 3422724115)) (node (lf 7852204083) (lf 950357389721616432) (lf 7852204083) (lf 7852204083)) (node (lf 15101272277) (lf 8560090981101837107236) (lf 15101272277) (lf 15101272277)) (lf 115457101795695841518534718)) (node (node (lf 1946378259) (lf 1008911876090232860) (lf 1946378259) (lf 1946378259)) (node (lf 1581247) (lf 8560117987306438590472) (lf 1581247) (lf 1581247)) (node (lf 1892581) (lf 9002866893062316474424) (lf 1892581) (lf 1892581)) (lf 3227941))) (node (node (node (lf 79791760605869320014209030) (lf 3244397) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 57727112224777) (lf 15033172026) (lf 57727112224777) (lf 57727112224777)) (node (lf 8707800064226900869260) (lf 7010501419716539875348) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 68727060930605)) (node (node (lf 87420906365067) (lf 16913031292) (lf 87420906365067) (lf 87420906365067)) (node (lf 11476983951) (lf 950340894631034892) (lf 11476983951) (lf 11476983951)) (node (lf 679955) (lf 1071953479075741744) (lf 679955) (lf 679955)) (lf 16846315699)) (node (node (lf 117108257235091) (lf 774702702684110872) (lf 117108257235091) (lf 117108257235091)) (node (lf 466985) (lf 1099008065611399276) (lf 466985) (lf 466985)) (node (lf 1810643) (lf 8707628905994274553894) (lf 1810643) (lf 1810643)) (lf 16175079617)) (node (node (lf 10551960982613777399822) (lf 14227767324) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 97926681115941660810297348) (lf 9002677717688710758412) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 1876069) (lf 3309873))))) (node (node (node (node (node (lf 548871) (lf 3408183) (lf 548871) (lf 548871)) (node (lf 105014032031895) (lf 1135039055815114780) (lf 105014032031895) (lf 105014032031895)) (node (lf 117111478853765) (lf 828750301762093068) (lf 117111478853765) (lf 117111478853765)) (lf 7315693637)) (node (node (lf 92919001325703) (lf 3482023) (lf 92919001325703) (lf 92919001325703)) (node (lf 97318121824421) (lf 1144052852273938490) (lf 97318121824421) (lf 97318121824421)) (node (lf 100949364644900102929465414) (lf 9002776801278559600660) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 110016382146554406048989228)) (node (node (lf 113810124972175) (lf 684626310076760080) (lf 113810124972175) (lf 113810124972175)) (node (lf 12819161231) (lf 950360685840629772) (lf 12819161231) (lf 12819161231)) (node (lf 1744981) (lf 1044932980823097394) (lf 1744981) (lf 1744981)) (lf 8389566549)) (node (node (lf 116558232961156) (lf 918817891968040984) (lf 116558232961156) (lf 116558232961156)) (node (lf 4362543145) (lf 6789041405042750504968) (lf 4362543145) (lf 4362543145)) (node (lf 1728715) (lf 8560118003799113007142) (lf 1728715) (lf 1728715)) (lf 138554573062336))) (node (node (node (lf 872488965) (lf 3293509) (lf 872488965) (lf 872488965)) (node (lf 123708011454609) (lf 112160789856286) (lf 123708011454609) (lf 123708011454609)) (node (lf 57729259970569) (lf 6789194529629104635916) (lf 57729259970569) (lf 57729259970569)) (lf 7449927751)) (node (node (lf 2885787659) (lf 3473791) (lf 2885787659) (lf 2885787659)) (node (lf 128104984289417) (lf 138551351017536) (lf 128104984289417) (lf 128104984289417)) (node (lf 62127843434573) (lf 9002839851673342902292) (lf 62127843434573) (lf 62127843434573)) (lf 69826438324303)) (node (node (lf 44533509398541) (lf 86871082516496) (lf 44533509398541) (lf 44533509398541)) (node (lf 11216124835161333661736) (lf 122607493185586) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 680007) (lf 1098986071956291652) (lf 680007) (lf 680007)) (lf 8523833403)) (node (node (lf 10330573028832560988180) (lf 116558433779736) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 16913006764) (lf 936836692550746120) (lf 16913006764) (lf 16913006764)) (node (lf 6241755165) (lf 7010591507102250238000) (lf 6241755165) (lf 6241755165)) (lf 3326217))) (node (node (node (lf 11074183301) (lf 3424597) (lf 11074183301) (lf 11074183301)) (node (lf 125905692598437) (lf 116559507521576) (lf 125905692598437) (lf 125905692598437)) (node (lf 8560262138234951729288) (lf 792721504877281294) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 13282160193960214593576)) (node (node (lf 24740957921293) (lf 1008898686447255592) (lf 24740957921293) (lf 24740957921293)) (node (lf 26941055131661) (lf 8855365009061525962828) (lf 26941055131661) (lf 26941055131661)) (node (lf 62127843385361) (lf 1062939682751217700) (lf 62127843385361) (lf 62127843385361)) (lf 62129856913457)) (node (node (lf 114910844559501) (lf 8265042144118633463824) (lf 114910844559501) (lf 114910844559501)) (node (lf 132504104607889) (lf 950352991003951142) (lf 132504104607889) (lf 132504104607889)) (node (lf 2023623) (lf 9002776810074652622884) (lf 2023623) (lf 2023623)) (lf 2072821)) (node (node (lf 119307817394313) (lf 1008898681950502940) (lf 119307817394313) (lf 119307817394313)) (node (lf 140200686117023) (lf 8707628889501600137224) (lf 140200686117023) (lf 140200686117023)) (node (lf 1843297) (lf 8560145031993947045938) (lf 1843297) (lf 1843297)) (lf 3440925))) (node (node (node (lf 13745036271623) (lf 3162467) (lf 13745036271623) (lf 13745036271623)) (node (lf 31339370061863) (lf 139649520484396) (lf 31339370061863) (lf 31339370061863)) (node (lf 100344827939109294114947140) (lf 792721505279934484) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 7315742763)) (node (node (lf 774698310208405636) (lf 13691805772) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 11611185293) (lf 138552693194836) (lf 11611185293) (lf 11611185293)) (node (lf 132505178579089) (lf 1044928582776586282) (lf 132505178579089) (lf 132505178579089)) (lf 16175145169)) (node (node (lf 12013756563) (lf 83566776254488) (lf 12013756563) (lf 12013756563)) (node (lf 7852204069) (lf 1004403883919212594) (lf 7852204069) (lf 7852204069)) (node (lf 14564270233) (lf 7231952429390097743908) (lf 14564270233) (lf 14564270233)) (lf 17114718399)) (node (node (lf 10671579275) (lf 927851479636181020) (lf 10671579275) (lf 10671579275)) (node (lf 1581233) (lf 8707800026287440527368) (lf 1581233) (lf 1581233)) (node (lf 1925351) (lf 9002947957855609290808) (lf 1925351) (lf 1925351)) (lf 3227943)))) (node (node (node (node (lf 1204357) (lf 3391803) (lf 1204357) (lf 1204357)) (node (lf 8191210140627843104910) (lf 7084306415907579953182) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 8412634141899923931268) (lf 1062937482385784844) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 15906709733)) (node (node (lf 92918464454789) (lf 3219847) (lf 92918464454789) (lf 92918464454789)) (node (lf 101716705222823) (lf 7600977398250670227520) (lf 101716705222823) (lf 101716705222823)) (node (lf 100949364644899552838074382) (lf 8707655917696434176020) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 139104396091565)) (node (node (lf 10671480967) (lf 711647907975233552) (lf 10671480967) (lf 10671480967)) (node (lf 1071953479747289230) (lf 1098994316951322636) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 134705007206549) (lf 882806692772347960) (lf 134705007206549) (lf 134705007206549)) (lf 138554908754148)) (node (node (lf 2080579607) (lf 105563317338136) (lf 2080579607) (lf 2080579607)) (node (lf 12886417576) (lf 6567707497755597504520) (lf 12886417576) (lf 12886417576)) (node (lf 1663131) (lf 6789203553321033809962) (lf 1663131) (lf 1663131)) (lf 3219847))) (node (node (node (lf 1409392645) (lf 3375437) (lf 1409392645) (lf 1409392645)) (node (lf 1008911880453030032) (lf 123155906297886) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 128106595147973) (lf 9002812825677532119052) (lf 128106595147973) (lf 128106595147973)) (lf 15638257863)) (node (node (lf 10403029131) (lf 10939924496) (lf 10403029131) (lf 10403029131)) (node (lf 8560118009301034107016) (lf 8265060189303468556360) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 44535523123217) (lf 9002893894868871446548) (lf 44535523123217) (lf 44535523123217)) (lf 16175194347)) (node (node (lf 79724190736521) (lf 7527046280379342618640) (lf 79724190736521) (lf 79724190736521)) (node (lf 11879686313) (lf 116011631378500) (lf 11879686313) (lf 11879686313)) (node (lf 974871) (lf 1071984265401319528) (lf 974871) (lf 974871)) (lf 17114816755)) (node (node (lf 88520954929301) (lf 138548666662936) (lf 88520954929301) (lf 88520954929301)) (node (lf 4362592315) (lf 6125057697579801018376) (lf 4362592315) (lf 4362592315)) (node (lf 16980386013) (lf 9002839867066505691184) (lf 16980386013) (lf 16980386013)) (lf 3293453))) (node (node (node (lf 1006706695) (lf 3539287) (lf 1006706695) (lf 1006706695)) (node (lf 8412490009117514285188) (lf 139649252048936) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 5302231115) (lf 9002749776382260445198) (lf 5302231115) (lf 5302231115)) (lf 132506789388489)) (node (node (lf 80999653353768227677749252) (lf 475171) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 59926403964941) (lf 123158993305676) (lf 59926403964941) (lf 59926403964941)) (node (lf 123709085573325) (lf 792724804620124198) (lf 123709085573325) (lf 123709085573325)) (lf 62129722499121)) (node (node (lf 114910844690577) (lf 8265060158517142978576) (lf 114910844690577) (lf 114910844690577)) (node (lf 942131) (lf 950367284923760682) (lf 942131) (lf 942131)) (node (lf 1777753) (lf 8560081973902582349860) (lf 1777753) (lf 1777753)) (lf 16980549853)) (node (node (lf 7969714099905612644488) (lf 105557411708956) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 35738356228145) (lf 8707655911099364409352) (lf 35738356228145) (lf 35738356228145)) (node (lf 1585320401457348688) (lf 9002947954557074407474) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3359007))) (node (node (node (lf 40133852274697) (lf 3342691) (lf 40133852274697) (lf 40133852274697)) (node (lf 57728185999399) (lf 13422362682) (lf 57728185999399) (lf 57728185999399)) (node (lf 114912724082829) (lf 936836693356052500) (lf 114912724082829) (lf 114912724082829)) (lf 16846282987)) (node (node (lf 918828891447050372) (lf 15033172003) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 11879669927) (lf 139653010145376) (lf 11879669927) (lf 11879669927)) (node (lf 8855446076609906966728) (lf 801737501433020464) (lf 8855446076609906966728) (lf 8855446076609906966728)) (lf 8892402629997261095088)) (node (node (lf 1946329107) (lf 1080947480969052184) (lf 1946329107) (lf 1946329107)) (node (lf 1387172460663029780) (lf 1099000916571226162) (lf 1387172460663029780) (lf 1387172460663029780)) (node (lf 680011) (lf 8781478931584518651940) (lf 680011) (lf 680011)) (lf 17114833089)) (node (node (lf 1279072873654468628) (lf 954875276826345500) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 565315) (lf 9003074032256896827400) (lf 565315) (lf 565315)) (node (lf 1990891) (lf 9003074058645175894072) (lf 1990891) (lf 1990891)) (lf 3195179)))) (node (node (node (node (lf 1204359) (lf 3408193) (lf 1204359) (lf 1204359)) (node (lf 106113677910169) (lf 10603675678) (lf 106113677910169) (lf 106113677910169)) (node (lf 5302198343) (lf 6567779557548658819084) (lf 5302198343) (lf 5302198343)) (lf 16443613413)) (node (node (lf 110511187435657) (lf 3441021) (lf 110511187435657) (lf 110511187435657)) (node (lf 101716705222821) (lf 8265069192104676802624) (lf 101716705222821) (lf 101716705222821)) (node (lf 8781650092566125297862) (lf 7674647256766074994708) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 9298240007368016167116)) (node (node (lf 9346855575561) (lf 900799095143366672) (lf 9346855575561) (lf 9346855575561)) (node (lf 35737416605713) (lf 950367283447365652) (lf 35737416605713) (lf 35737416605713)) (node (lf 9003002018649834406036) (lf 1098979474886524984) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 138554908639444)) (node (node (lf 10671562903) (lf 109961363914776) (lf 10671562903) (lf 10671562903)) (node (lf 11585104751532957909034) (lf 9002677715489687502856) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 6510321749) (lf 9002839863767970807850) (lf 6510321749) (lf 6510321749)) (lf 3318163))) (node (node (node (lf 4630814725) (lf 3539277) (lf 4630814725) (lf 4630814725)) (node (lf 417827) (lf 94569274638376) (lf 417827) (lf 417827)) (node (lf 128107132035269) (lf 9002839847275296391180) (lf 128107132035269) (lf 128107132035269)) (lf 15503777959)) (node (node (lf 11476787339) (lf 13087473688) (lf 11476787339) (lf 11476787339)) (node (lf 10994736873683535806474) (lf 8855365006862502707272) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 53331750395977) (lf 765702107344224292) (lf 53331750395977) (lf 53331750395977)) (lf 17114718443)) (node (node (lf 114908697059465) (lf 7600923328666862616592) (lf 114908697059465) (lf 114908697059465)) (node (lf 12953460881) (lf 134155385176180) (lf 12953460881) (lf 12953460881)) (node (lf 1777863) (lf 6494001601647080685604) (lf 1777863) (lf 1777863)) (lf 14020088513050675347548)) (node (node (lf 101715631349911) (lf 864777994168942620) (lf 101715631349911) (lf 101715631349911)) (node (lf 8523358271) (lf 7674584199774221926408) (lf 8523358271) (lf 8523358271)) (node (lf 794719) (lf 9003074054247129382960) (lf 794719) (lf 794719)) (lf 3358995))) (node (node (node (lf 9597689991) (lf 3490139) (lf 9597689991) (lf 9597689991)) (node (lf 10847144904496058220550) (lf 7527172396562072010796) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 13758980235) (lf 9002812826777043746830) (lf 13758980235) (lf 13758980235)) (lf 1080992019110461640)) (node (node (lf 81000834017453136398098436) (lf 1080969471201927232) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 59926403915789) (lf 116562057658446) (lf 59926403915789) (lf 59926403915789)) (node (lf 114912858284177) (lf 1044926383753330726) (lf 114912858284177) (lf 114912858284177)) (lf 132507192074417)) (node (node (lf 7674638256168252850312) (lf 8855364976076177129488) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 133052920774802) (lf 1062972119015325738) (lf 133052920774802) (lf 133052920774802)) (node (lf 6510288969) (lf 7010564478907416199204) (lf 6510288969) (lf 6510288969)) (lf 14093884496544902398014)) (node (node (lf 7969822190145161560200) (lf 138546787074076) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 1441187619047669808) (lf 9002812823478508863496) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 843877) (lf 7674701319752812838968) (lf 843877) (lf 843877)) (lf 3522847))) (node (node (node (lf 79791760533807327459983364) (lf 3342697) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 57727649128485) (lf 13825065018) (lf 57727649128485) (lf 57727649128485)) (node (lf 121509793800333) (lf 6493992585651732906004) (lf 121509793800333) (lf 121509793800333)) (lf 9224444023324234301610)) (node (node (lf 43432789811215) (lf 16107462768) (lf 43432789811215) (lf 43432789811215)) (node (lf 16040468647) (lf 630578720192692232) (lf 16040468647) (lf 16040468647)) (node (lf 8855446076609772716176) (lf 936845490254381104) (lf 8855446076609772716176) (lf 8855446076609772716176)) (lf 16846332147)) (node (node (lf 5704458261) (lf 86871619387416) (lf 5704458261) (lf 5704458261)) (node (lf 11437512784544570687510) (lf 1062965523690389572) (lf 11437512784544570687510) (lf 11437512784544570687510)) (node (lf 614427) (lf 9002893903664964468772) (lf 614427) (lf 614427)) (lf 16980517089)) (node (node (lf 1302559) (lf 1080977167783411740) (lf 1302559) (lf 1302559)) (node (lf 1613893) (lf 6567707499954620760076) (lf 1613893) (lf 1613893)) (node (lf 1990819) (lf 9003056047545201262654) (lf 1990819) (lf 1990819)) (lf 3178801)))) (node (node (node (node (lf 1335443) (lf 3547567) (lf 1335443) (lf 1335443)) (node (lf 123708011454623) (lf 105563719991326) (lf 123708011454623) (lf 123708011454623)) (node (lf 8486430125394151096454) (lf 8707610877302113878028) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 16443547813)) (node (node (lf 7379382255801213173892) (lf 3359103) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 128105521160357) (lf 116561118134336) (lf 128105521160357) (lf 128105521160357)) (node (lf 8781650092016033906830) (lf 7231952420594004721684) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 9298240007367613317292)) (node (node (lf 44531361898505) (lf 1080943082922541072) (lf 44531361898505) (lf 44531361898505)) (node (lf 62126769446953) (lf 116009618112550) (lf 62126769446953) (lf 62126769446953)) (node (lf 778329) (lf 1098982773421408318) (lf 778329) (lf 778329)) (lf 139654554599654)) (node (node (lf 1253401) (lf 9371864807339775852568) (lf 1253401) (lf 1253401)) (node (lf 16980123821) (lf 792721504474628104) (lf 16980123821) (lf 16980123821)) (node (lf 6241820749) (lf 6789203556619568693296) (lf 6241820749) (lf 6241820749)) (lf 3178761))) (node (node (node (lf 13221568645) (lf 3457359) (lf 13221568645) (lf 13221568645)) (node (lf 1466531) (lf 7822320299542938452008) (lf 1466531) (lf 1466531)) (node (lf 128107668971721) (lf 9003074034455920082956) (lf 128107668971721) (lf 128107668971721)) (lf 13282160193960349040680)) (node (node (lf 7453250302387237781643) (lf 1597468) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 129204227498123) (lf 131954818023496) (lf 129204227498123) (lf 129204227498123)) (node (lf 53331750395921) (lf 855774099891798052) (lf 53331750395921) (lf 53331750395921)) (lf 1974385)) (node (node (lf 97316510998665) (lf 9371810759746200797200) (lf 97316510998665) (lf 97316510998665)) (node (lf 106114751766673) (lf 950360687451242532) (lf 106114751766673) (lf 106114751766673)) (node (lf 2023635) (lf 6494019616045590200356) (lf 2023635) (lf 2023635)) (lf 1711436585663037532)) (node (node (lf 101715094446217) (lf 1144001175226662940) (lf 101715094446217) (lf 101715094446217)) (node (lf 69823216705567) (lf 6789149491433807593480) (lf 69823216705567) (lf 69823216705567)) (node (lf 1843423) (lf 8707691962986127622194) (lf 1843423) (lf 1843423)) (lf 3490073))) (node (node (node (lf 11208417415) (lf 3440993) (lf 11208417415) (lf 11208417415)) (node (lf 26940786663461) (lf 123156845821996) (lf 26940786663461) (lf 26940786663461)) (node (lf 59928820162629) (lf 9003074035555431710734) (lf 59928820162629) (lf 59928820162629)) (lf 1080992019110232232)) (node (node (lf 95117487743109) (lf 1080973874818842696) (lf 95117487743109) (lf 95117487743109)) (node (lf 130303739125901) (lf 138552290541646) (lf 130303739125901) (lf 130303739125901)) (node (lf 132505178579145) (lf 801734202898137130) (lf 132505178579145) (lf 132505178579145)) (lf 132507057856689)) (node (node (lf 82814444134824463330082835) (lf 123154966773776) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 3422855189) (lf 950360688256548912) (lf 3422855189) (lf 3422855189)) (node (lf 14564368585) (lf 8707664933691781955620) (lf 14564368585) (lf 14564368585)) (lf 17114816759)) (node (node (lf 1946378251) (lf 1080969471201902620) (lf 1946378251) (lf 1946378251)) (node (lf 12953575609) (lf 8707691939896383438856) (lf 12953575609) (lf 12953575609)) (node (lf 1925349) (lf 8707746009480191049784) (lf 1925349) (lf 1925349)) (lf 3309861))) (node (node (node (lf 79791760605869320014209028) (lf 3309933) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 31339370061833) (lf 16107044922) (lf 31339370061833) (lf 31339370061833)) (node (lf 8707854109071898132620) (lf 7674584206371291693076) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 62129722466349)) (node (node (lf 9731956875) (lf 17046683683) (lf 9731956875) (lf 9731956875)) (node (lf 16040419495) (lf 87970326142988) (lf 16040419495) (lf 16040419495)) (node (lf 1745107) (lf 1098975076840013872) (lf 1745107) (lf 1745107)) (lf 9224480056519836713138)) (node (node (lf 117108257235077) (lf 94568200896536) (lf 117108257235077) (lf 117108257235077)) (node (lf 466969) (lf 720652915320127496) (lf 466969) (lf 466969)) (node (lf 1810635) (lf 6789194543922755797030) (lf 1810635) (lf 1810635)) (lf 139654890127584)) (node (node (lf 10551960982613777367054) (lf 1080987063388209180) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 97926681115943859833552900) (lf 738678309214519308) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 7315726437) (lf 3326257))))))
set_option maxRecDepth 524288 in
private def p22538 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2f4c11c86f906a5001e11b834d000d1e2e34388790f161fb415b479b8f3622021abc88d0fc508de11a8bc505b608dc5e9823506ae2f123c7c2db064d001e1778bcb0472001c3c782c3049a092c30d804317ce1e5e16a8b808f1f001c11c878f0c360ba4126478f800e1bcc5f183ef04722f9c1238beb0c0a092419382db178a1e3c12880250086011c5c08b93014e1194725886705711e3e003824717d60c9c16d8bc504922f9c30286f317c60bbc5e5861517ca1b343c7879385ce2e023c7c0a708ca391c15c46f38472012c3108250869f18141f7803308ca0ffc3838688864f2f9c11c8e5104962f8c02188cb170109265f382ef179608e4332866717d22f1416d8e5104962f8c0218b8108fa0c14232892e848f2f9c17782390c3e093412880250086012c0238b8117c62e4c19382490cce091a193cbe717961afc3668e0717ca0ad6315865884932f9c303846507de1a1c43e887f0f261e5c41287af07fe05ec06a80a7048f0b6c5e2400785de2f2c12e824717a6001c5ed8e731ce22f1416182e91cd22f9c3f6878b0fee0924159c37b064d09261778bcb0d9a2f9414683731781001e12482db049239b414f8be505122f04312824717a609745e28e69069e1fbc3c787e504ae001c1598be70bfe0ad2159c2e9049339b414f8be505122f04312824717a60bbc5e582390de6003400780250086012c124804717022f8c5c983ef0c060d8c5f58a5d178a0acc726834f0fe21174232879317ce21ac3a685db0cc61a7252ece7717c62e045f388cb88fa119452e46f39cda0a7c5f28289178218941238bd30472094c2ef85fd0c36188430f8be717c62fac1f786f3056a2f1446580b105811f9e3c987e6919708e4129862117c6186c5f382ef17962e0423e8465119624ba15ac2b50cce1fd4437c5db0f3621ba736c2ef179608e41618e751cda2f1273ac2c3047239d473c82530bbe0b0273cce7505860bbc5e5823900862e0416a8be71cef19b41604e7585860bbc5e58239001a02c41298b810c360b545f34e7184720d6c1ae8b931ce22faa739c23906b60d745c98beb05b639c6023861f04a50ad633382b49cdf2e9c0de83909cd30b0c1778e691795091e1238e499726058c11c8350848f091c5e282db06af08e472485df0bc20d5c00d82c09c9308e4129800d001e0d5c2f782c0848f0bbc5e58239048e3924736c2c705922e045f380430c36094a724c24714b62fac1b48bdb053e2f94177825d179608e473685e10c3618841248e4906aa2f9c5f1845d0036199c3668465056a2e043f680eb0f1604543fb83289cdb296c5f586010472094c00780250086012c1aa8b8117c617bc1f78e4d08ba11945f387490d39091e12e82ef17960b0c1238bdb05120a7c5e08be50c4a0ba45f386670bfe1b3415a8e6b8fda1e2c438863e9cd30acc15a8b810cce0bac5f34247848e0da45f586f91ccf1d1c38742b3814e0b1c1594a5b8472296a732c7e50907223c3f742ef89060a1c1708e5117c608e412682ef0495120e5e082e109062e245e94e6390ce1ea25c4c239171139861f8804b0c42103a72fc7670f0939761f8804b0c421042433c88d0fd9120e170886706e62f6a23ec4830afe11f272dc45708fd396642c87ae9caf1eb472ac8891049219e14b82391ca22f8c72a824d05df011c5c980431702009400783ef047217842fe86150c36187c5f28be717d6119428483ff104220943c5879310ce21f41778bc50cce0b3c344873507510bbe17882ef17d22f0433286230466176c379835517a5395614b8e538472092a728c2390096188412747dd91121f7205ec675017a0b02727c6f906ad296e30f86f906ae003c12948cb862a18e446582530c362f9c18286cd0dde296a726c0a71c961e2c3f682b3069a0d445e94e4b8f52208406a817b07fd39262fe861b17ce199c36682b51c8f1a1c3f6888d10f12e261a88353001e1784129492f97020c545c48153023224ba34fc5ab0aba175234dc69b0bbe1a7a721c23500aa095a4abc8a10f9d253631586569287250c721894d0972128c4ab49439c8e25344a484a71285391e7238ab109522ada723c4c1096a2aaa722c95b0e0e258a721c4c7097612bc563494d929a254425689409c83014431282569c7f02f42c946618b7e158c27485d48cbf19842ee865e9c4b16fc27f855d0a992ee6135825f17712e365c68b9706be2eea5c6c36306c22e3221dc5c11c4910be21d842f0a9938f671e86d10d9e37a271ecdab0d9636b271dce170426112e0f38022888b112c29b84449c730fc4288861d082519c63b287848cdf19c433785929c6f159c0e94e358ace0752719c85d0c8f225442246458c8e175c3224e31908e222c3e34e2f8f8a38b644a885c9c57113c2344e2999820a5c67a4e2797fe0a5c6024e2588361272711c45308f138865de8bc904de2f3270fc7cf11421ee270ec7571c371f5443188a883af07841cc41cd83ae14ec0e64e198cce1a12356c6230cd21ab270bc19b03ca084a70ac6110cad38462de81db1c21384e1bd83af069a0dda1b7c34d06dd38461da8e089c1f073c0e88095071d38362db85510b2e17326e2c3af069a3712705c37f06f6263a704c19303f5381e5f48be70d8a2f2a702c5990b6e12fc059c5590b9102be05780b30b25380e02382529c03058c1aa4dff8462090a6fec04101d1) (ReplayFast.packedGroup 6 0x385e2e28e169e3b06540e742138b8a084a78dcdef0a12377a78cc191016715642db81ab1d5e02ca78bc03901391d163a2847c8e1b17a432c440589fe1c342024f158b82106c2a64f1383a207540be8ed49d0317147404edd8a122d8a423c707108d1f3e3e788a11db920962df85ad09ba17523c7c78f10493c462d48e989e131c1c7844f0f83b639da786c89b106b218c41a484789f216a44234f0b83b607ba724c5b71c91211e39d817b108d39ce2db8e7281fb03f408080229e1316a472645cd8b6e173274ace9503453c1e10c81d09e0b16f40c781fa9e07168c0ba8e989c9f08e4727472d82d63a92395c72d0e5617ea416c88b1059142e27c81751d3238c4285481f90ca3a643e6c81f0f993c060ed8e08913f22842dd889f0ead3bf6450889f1cd31c9c2dd83bd1df9203e734880e9dff167439381e1077e3a0e74185250a46387277ec7190ead3bee39383bd03ad3be610a81970b8a0ce408281570416020404681e508953bde07080229dd313e4285483982e63ba41ec47bd90721ef2422c5a302ea211277ac2230cc13bce0bd81ee9c9b05ec7264795801221643ca438187020f5a778c59d03b63ade2de8eb68a2f13fc2d985169ddf025c27581569c1316f41e08e088f8b217444a87c503e13bb61c781cc9dcf159c04b815902ae02b407780450082110c2a481ce9073222c77347b5903e1ed20d6c8a11071068e0d6852503453bae2bc856b03dd3ba60d38ea39d5a206231bc4ff1d45144e27f8636880b10142894ee790320f62763c5551d8d38866c082851c412186430886310360f62701c17503dd38062de8e02912f0f4c70088969d2f16a40b98e969dcb3a4c0d34ee3877e38762dd8e1c9ce316ec7384ee183c23af276fc4530b253b763e181f09db71f2c431889a9c3b38740fd4ed997d60f5276bc0971c693b56046808100453b4e39288489da30ddc1cc8807900e3b3e44a880e900b2284402471d8e361c742fd4ecd8af239d228bc5610a2d207640f881c9d97229c41fc887107d3b2619183d89d8f05d40d34e778b7a0f0473b4ec5875e0f4a2e4c55709861722761c0af00453b0626d849c9d7f1c8c73a4ebd82e607ba0d2c06f0349393e30a824c976f07bc5db8e4e9cef1c8c73b8e089d77155c26285ca9ce716747394eb9820a08ba5c0c4ff17013ade739818f10ca07ec3ebc81f0fad3ad62d684e50ba920261bb888b10113ace2ce85591ce63ac60d38eaf90be3ab644587bc9cef386c73a4e039c0607ea737c3b71cde39da5f5cbeb113d3a1674287ce9d5701040c0801b01dd3aa6281872f0dfd3a9e27f85b10a2d3a9627f85169d4710042894ea189fe144a74fc86310c13a760b183509d3706440d34e9983c207ba74bc1a71d2b07bc749ce390f752f6e0ed818f17b607ea70fce1f034d3a461d683d49d1f1f3c4508e8d902a0f5235bc6b70d7217ea726c4f91c993a2e392873a9d1316dc706885b11421f3c7044e8786fe0dda741c5bb1d053a16450885a9c9f16ec7274e838b9a216c4508e4f8f9e227c7274be98b522fa2740c1e701fa082a0ebc34d03ad21162aa84f91089202e40f880a9cff383473ec3d310c2218c40d4e7b90b639e6450889e9cef16ec38c83b70ead39d62dd871907821d5a5f4c3b917d139ce2ac85cc9ce31d5c737c89f114220541e94e6d83c61c942de8193069a0eec1cc880f112a1f440fd4893912a224a44bc5bd0762078c0fd4847912e211c28648499092218c44d873a908f222c4234e3389f215442868e331c1939ae4498e69912a228a422c50d034e211444a87ba97d316ec3918be9112622543e888a31c9f07ec29787569c9b1434423888b0f8e07ba724c73b0b9a38b671688928fab218c3ea4e479c5e07ba71cc8950f89381e1da8e111c070f4c700c7cf17d7228440a4be98e461cea5f2c1db1c222f6e0f78bd38f9e2ede45087c28d3f16fc34f424383ce083201bc037048518de2d884010a2918d631b86350a99018611d863700c12e4e02080ee8f7f218c3df4007800e2edc3f38bd306b22f6c1af8b9307c639ba5f1c295071d2f2e39a83a4978b04cc07342df847e003c1a842378cda02c416f82c081e308dc3ed40ed81da00340784bc18c3a1c3a5c4c0a9056d2e062d5851694bb0fbc23283fe925f219c3ec48cb847e393a413c859104d2206020818090d7199c34447ef883a008a3f6c3ef0a120ff23f3c23f000e2edc1a983510df2058c5f5836b17251f8e11f8e008f83029408c80ce80c3018412d47af809238e23d5c88f0f551e763f887e71c851e263c480088f2f0464192478d8f1a00223c9c6c70c7d1e3e444887c8c170fbc305850907fd1e2e11c8e0288271e743e0432787e2104a177c62b0cb5092e11b887a849308e402182e70495091e3d58237911e1fe2003c007064e0b0c11b8beb05d2091a11bc00704720bbc12880471726010c5c08025064e0b0c3798be307de08dc30582db05d22f145f38249014e119415b88671c950bbe1938793064e0b0c003861b0f1e2f141778bcb0c2a2f945f386cd049217f43798be3046e029c232878a864f001c1778bcb04720934125861b00862f9c3cb8326800f001c5e98b8904ba08dc1778bcb05860b6c5e287af17b60a2414f8bc117ca189417382e917022f9c05386670bfe1b3473582b68f5f001c5e987af17d60da472447af800e)) (q (ReplayFast.packedGroup 6 0x113c20b8bb89fc704141074fe182ea155421fc1db087d3f7e77d8ecf114639a27eec3c31fb704141084fd9878608427ebc44f10951f3e3e781f89fa719ec7e94fd58192169c0f84fd38e4a1cf27e8c45b0b253ec67d88200909f213c44d4849909214327e7c7310ed13d4e3ee87ac9da715542d087071da63d4a782c0471c3f187c129443f831e387c78240b380de02ca219c43f086615327e6c62f0c5a15324cacfcd0aa215542a989949f9b269c2ac8ae29f97187c3894efd906211aa44fc89f0b953ac630d82eb04a538167588e0490170fe477447bf901622aa0d3c7bf034d202677e8890900f1c6440488a486ef06441a683bd0e323bec40383768907120c3fc4fc983c216a40f84fc78992173a7e2c59d1e153f0e1bf8e96911705cc4454fc18f361a1a7dfc867056d3ebe0b98fae9c471a34711489f913e216a7dece851f5106262da868d08f1060e0c4800f03053eee0ba888a8f2b1e543ef8dfe9f6b168c7da8e0c9f473e8c3e145db8f2a176a4c0c0c901860fec004c829001125f64c08e6912f921be089849e8d4721bc03380088bb71a8c2ed4fb382ea168c7d94fb99e223ede7178e729f6b217471c8f0a9f67391c7394fb19e8a12327d7c37f034d3eb6704885a9e2f016c78b4fab87ea164a7d4c5970b953e9e7428e0c9c37386c3ad4fa58e0e3a2a7d1c9571ec13e862a582129e470eec0f1885b12ae3c8a741c1e3077e1c9c7414f9f8086094a326c64d0ca617ea7cec5db104e0fea72bce5707f53d7e07b8f5f09153d6e0f18f5a94bb01b452e4f9b83ce04341054f9983b607ea7cbc41f0a993b8e0c98ee29f2b1c944264f638f86255c0d68f6303f13e4e05780e69c2b184470a8f918bd21c3a7c7ce9f0b993e3602780089f1702b4073441b8836125a7c4ce81111d3c8671c88931e413e1e2ba846a9f0b226c7c1ce9f0b9d3e06227884c9eff14e42a581ce9efb01142064f7b8f1221e27bcc58f08fd3dde20b8e4c9e5b165c2a884b707f23cb27bac4110c3211fa085c10b021e008a711c4d11c453dce74285ca9ee302540e64f6f812a07527b6c5370a92074a7b5c1150459111632a84eb068a111415780491ed318841934f678a9607527b2c19703a93d8e29684889ec30eec0f18f229ebf15dc0fc4f5d907e229c3ad4f5b877e3c12207c045081d1e662dd81910e321e6445487549eb3121c76587549eaf22841574f55905a10b27a9c5a102ee1c1c2864f5187ee05ac28a4f4f818212027a6c46b1e9720cc3e44f49813e3d1e00b81809e8b20fc3e9472b8e56164a7a1c7230ea93d062bb84689e7f01040734ecd8aea1d52704c9571cf23b347044f3d80360602396c7010e591256337849508b53cee0c8837f03553ce622b847a9e6f105c24448518c7e21444394f3586121da23a2c63708021d12799c10902ad3cc62ce85cd03b63cbe42d895703f139ee73d85cc9e5b3ba43238f2b90ba172a794c19b00453c9e39187569e4b163c24f4f219dd61cea78cc61d081d1c5e22984968e2303cc20b848c865b1c5c2f0871081e337fc078832c9e27184c2074ec18b523a2a3fec7fd06493af633982c09d77012c759c62104a5393622784869c9738e44414e418b3a3c8271dc4670aea1cf2719c049081d1e463c880d097b7114c24c4bb98d4a121a3c8c7910f591e363c687a0971305ac7534a5d870a3c62450c03b007e145244ac3ef1c95223e2b08f1290730e2441c488d8b463932445c5b71d6522262de8bda910f171471d48858b2e38ca441c5a91d7921ee1bd836e90ef1704760460d8b6e3aea01bc60d006d21b61198b8890d3181c52e486384d22ee242cc2711c8107f62de81fc8ba316dc2e842578466095a15bc235056d0ae611a82b8857708d415d43fb87de0fea1fec3ef07f90ffe1f783fe891316e4244450d89f214322e7c5b70b9d1d5e2dd8756840316f410041f98b7a07e20ffc5bd03fd1d662dd87588eab16ec3aa475d8b761d72247c5b9091d12362dc848c890f16e4243448b8b72122a427c863109d1e6643187988f97218c3e5479191121e423d1c8890f45214644788508f1b223c3c64823911e208a3edc88f0fb5215e447887a9067221c41947b791161eda400c88b1001212e44a884a90632254418484d914221320afc8a102bd2036450880c9027204c4424855902621da414c81310511e9642c87a48f1322343c44853911a220a2edc86d0bb5214643485da8af721542bd484f90ae15ea426c8510af5212e429857a8a63213c29847b7909614c23ccc84d0a61057e3db815e80131e6400447918f220022771c72703c63b8a2e4c5b70b91399e3088e669e47064c0fdc5bd03f53c862ac85cb8b6e172a31bc55f0b6218da78fc19704191d6e2dd875a880b16cc2024eb58b7e3ad2121c5c504853a7611f8e9c8c1700d430542538472094a128c23904a110461f884108dff140c37f41698a0a05a2126c2390499093e11c824e84b708ec12d45d58b7e175228dc4ff0a35145627f85148a3313fc28c445b87ea116a206c3f10819103e1f8840e8933170424c441f87e6107a160c23d0581126e2e0849a892f170424b449d8b82127224fc5c1093d1da62e1876886ab08fc1aa4351847e0d421a9c23f06a508462e2821084171714105420d8b8a0832107c5c5041d20962b188249d531c6c7544237847a08da05ec23d0179) (q (ReplayFast.packedGroup 6 0xabc7b4c04b1ed142c62ef85e70cb142be02382509e67135c79950ad808e427a855ce6121113c662ae8b811e321cfa336c66d05813c4e21b8f12a153186c12850a7814e120a20ec6111f221962045c41d0116111a34bc6972009429668a8c7303422eaa851cdad1bd21b1c6f645358a6a164a34bc5e10bde1a5a7cac5bd1f291486290875aa143129480a44458132111284fc61b04a510ee084843aa13b187c128509b8c423e7a770c3bb1dc142667168e8aa12f0cb46535095894a2a627e7c61f0e1d19ae3358fcf0d2d19be2c9866f0d76116a4a4c4b71291424e45081ce94330edc1d78a18a12334342e98dd69e8b113c07b81f91e8a1222700c3b91c0215e47384f878e7a15ac7c3508f8cf61ce2845c3b108613c761f985010a9937de06c80df0045371e2b0817d1e390bce17b82f30ed132ae6e38cab06c637da841c29f086e01320b4c19502d1415604b908b2105167e2b381cf03a2026c1c7407f91463b3c1cc407d89f2167c425400180fa000403f4f9583c63e522b1c1990112073a26ac56309aa175281cc211041e14ec2c185d4a06713642ea85370a7612642c7820a9017167c40550098bda08ec11e85f30d7a0c3271ec59d20112ef671e8bbc9fa716947e94faf83223eba817c3b720a9408e1639022958f2aac5634fb5896240e25f4c03b2065057e27e815e8c3b076c5f443978c3a0e5a78bc2911e2d3e8e0cb902e846300f47d14037846200da434c03310d11cfe2ae873e880b157c20245758d4a15d43ac449582f63ed2218ce8f03f902e62c980b90929017602e8431083d3c267848579108d423610a819703aa3a0476a508b8bd6178c32e88630cb121263838848a11315742d58ea0a10f0fd41f984d902121262842c3f107e617ac2f1856309d2110422180990cb141de1f885f50bc615843878ea0a0df154c4764c81836215325d7cc79194e0d64640486389d641da13acbaf20de218c69e82751785420e1f883f30ace111a840c3bf20ff1d5c29781faa0fb004c00e80e701de06262738188a0f741e46ca82d31b1541e616282cd1b591346268818987e20fd40c4507787e20fcc04b8567088541d61f883f50b6a1a34240506f975e2f346a782631b011f162cb87c51f513ef614d906e9dc3078c7de4e419c8238bc7704fbd9f7a07ea839c17b0b462f92634cc6906c2318239fc5ab0a290e5e2888410872b0e5c2bc83948e731ce42b5873e9f5b173c74281fc8d633eb42e746af8d621abc2fd48598cee17ea119c23310b13c5e09f8f16a0e308f416085f1004541be30a8043049d41b6027807520d71e8c3f850698c2a41a23d5c7ab01a141a6150803d049d176616385d894af119452b50678c62096a832c25b061d29b682a8a6d1441418e02d825aa0c3199c15b4fbf8cd23efa82fc6650d0d417624286aca0b700ec0505059809e01e282bc117009e01d2771c7191dc53a0e2cd8e82a0ab0f041de8a148c5301443144a6d877629b2829c0a9056d41462e185bf0f09413e33482b6a09b015412b46298c52095a0f6c1db0b3a07b2522c4b3099229127d4c5511f51412e3e285cea09316fc2e2822ca08f1904822c8550fd5410e054848389060c92497c92f056d41060158dfe8bb3029c2ec503f806237fa2ecc6690652120e24182b6848f0ca412380d08baf175c2ec8686a07b01e481dc8290f4d408e05382b686ef0dfc1bb4fe387863f8a75ac56504463ad27f1c21b1fc5403e01c812f201d2b1e8118ab109562b1a555c4bd155540e625384ad155d2aae25884c31555408e25284b7156d19ae3358696a00f01640d880a28e5716d43954f5d8aae12ac2e540b582c202d40114de38aae401a290c8a7115220fc74f84870a42172a699c6a517721c647ae4d2f8ac202340bf81ce99fb167473e85cc913f155c261889e977b37946d486cd1bc52ec66998cfd0d9a34ba5d7cbb104ee09ac1418bae97632ec413e826517792ec68118bb0a06f10841fd40a38076028a81accbb19a20994683503383760272818c7b510c940be10b820c9f7b15447de49d18c3e0932499c9d1019a031c49949d19226032c4e8502d8086394a815c0af1e7d22360f0888c9e5738e479550299c8e1732813cc1d1af60b546a950258126021c011502384e234da810c34d13a93e8e14c8e529e1716747d18f0aa03f0d3453e4ee583221564772501d8036061a80dc0af1ffa039a649cea1030d31e6649901b1ac60da463c501b86ce0d9464d4c939b86324c1b58d54a033186c12641f58082061a0f5c1eb0ada07d280bc62d0e3d40562cc85caa0270f1c07e50118b3212f42e5410d82220434011500f815a03a2806c0470a35402e023804b0a2940267d685cc9dfb3bf442e50078b36172a2bac575090d401630b870ea0073a8475280490301386e1e08e1b1e01400627a84f30a27157c2894fff8bce195a7fec041008a145207ecff701f9096612c830a81fb03f4225cff70422083c0ce844a820703fc08180228107023c04180229d63010c75840b3898a02ca7fdc5e106a53f7610d8fdc9f4f064c0ed83c11f4e07ea7fcc53b0a92111a7fbc1e5033608327fac70711093fce27581589117063c4454981818a26027f8c64100f23fbe3d288749fdb06444454ee582e616747728ee09fd712442794fe9807203a27f3c44f09153f96352875a9e5306747944bb98972) (ReplayFast.packedGroup 6 0x166422784bd0d4a1482193c22107c63b5a13ac5510e0e223200fc66b0efd00460f68221012e0cfc42085670bca17b4008801f080e0c9c13a8187039d09d604b85670a923fe486b865883db107419f822104ea3bbc0798527018207b48a088c3117a076c0c9859d0f9d107611081ed218223c2203c23904760e2c155427583da08e411d85ed0bca025c19f8407071609d2203c239047617b42f282ab04eb196413a88c883db025c0f690550716445c1cf88c511aa39b447e41ed873e025c1108dc7080e37dc2b180df033205ac060833f10823f74799810302ae3bbc25084e903da289c51989bd145628c42d2844f0cf611ac41b88330f9a22640f985790e7907b606081ed15da2b6c5008acf15d6076c2d4844f0cf611ac7a581f283db03040f689f9140a27c420e8a0883db03042ce81ed1c7221742e74efd94ee39b456f441d8b4a3bf2203c221012e371c19f852702a240c4899838b0206025c2b384071a5e05fc28c841d1ff144ce04b8221067e05446e381cd02fe040a7d6d13314fa27542cd8faca2671c940f182010fa238e47678399203e3f148104fad83b63eb2818c09704420cfc0a88dc70b6601340814efd889e129433d8efd0b9d198610e8660825740c40955131a26244ca81dc603084e000481d83faa29738bc788514991363a7c7d440b583aa074402b803b0169434611c90d104a1451e28284ff030d45168498fd90786090c8a391449fb3065c10b8fd8a28f005c08550938ac205fc84951458ac2008c0f2817d02d23a948a1c6f906a545060cb8fdc8403078c0c983bb04013cae2d280c91e563f2289fc04f004e045c03c513d8bfe189421486cb0c8144ee301823307f6208c3f24ab789662ada89cc1ad1cf2122a89bc03d226b18541284d6b9a9635ac1358d3aa26732e465e8281198931ee63d83631ae144c6898827704e6344a898ccf904f633c2897c3cd1c1522260b98888a22f065c10b8e349d9b166425f85ce8ebb16e42cc8f808aff05840c0456989fe140c38a452d820a0ccc10981531c2e06746fb448b891a122c2958ecc891f041c819821d0afe160c24c81ff8a92082a0fcc4b30ad2216c88b81f883fb07fc0fe852d0a5e15dc2bc848f1d961d72896c1970432084244ac60708ca2252895c0270bfe1194894c42707f5449e1f38cf09d1f0ed40c981db1d1d449619188611f8d3d762ce85cc8ad306b44ab8f5c83f3173c2e8856903f1448e2cd85cea2432174449911f8b3643f288ec3e3072128661da8a18a0670874819480b8aa6202a2b1c5670ac5406e27f901a912b00cc44a4fc383223f0a55bc4c9098a2ada33bc4550ced446e2cd9099217d42060f18e7912ae1c9c84051198e0e29ea70ec1931c3907e629281f8a22f15b42e741f981ee07e4245511586f60f4a864d0c910c9444e37386dd08f9444634884df08fd38061bd8e00a21f1c8c886c37b1cdd24a6494806f147d102670f840904a53e1e3808f86a2170fd41f88480a2131414281835489a71aec26945758eb614ac2ba4f838b36165c57341ab80da06aa52ec4c914b9387638c8e1c8c9f3e0c45441ab870a06aa324c64f0c9217ea883c457017d3eae2808faaa20b13242e84a8989662a22881c48108fa114c27a51018d1a137c23c44d38212134c87fc453093538b6716873ca1fb1c9487dc67d0e793b7e2e08ede8817102c28a4f5f904621ca7aec0f71ebe14b4246441b88a6133420d4f5589563d547ae50dd866a4372761c54103323b0a84ac4bd21293d9e29c8f66a1cf05d4286483d8182439a3dbc011003e06022b8c4b917721a942278417107a3d642b887b6a1f33a9428d855f1cc143de73890e507a543d60238186872f01241cb50f385ae33ea878c4c30ba143be3108410a1db16d40718695219943ae0238e52a1d303fc0578150809b159c0bf804ca1cf05440ac80f309421222872c8171c723baa862c6550f09210627090c48c33186430b8ea083f321043eb81f89db70ccc0a846818b521a048698edb0e792f6e2698bdaa1c70b0c1d34eb787763ada870cfb71f91437e04a834502b1437608181509007168440150db811e054275bc59b1d6d436637487868dc71b8c34d50d789d6110a7bacf7508f53df62398f7ca1ab139434f50d38b4e03340f84081810237dc0aa50d18bc6008a204c4090a35433e2738154a19b114c269847ea19727ec18f89c4a19320741ea50c7818e07c2845c32301ee422a7c3c67d0e711cde23390bd0e6d013620388a11ffa402c0264e8f9d1e07ea3e4c67b0b52032426081f10f921f34419889d1f0d3dde2518f7688d3113c7a58468a18b038c0ac4431864603dc21850c3899e1752860c4e90d3d3d567aa885ea17f166c2e64ff3854a197a7b1c3cd07492f0628a8bc11d4938ee2d28e3a9e8b3b6c0f845bd81ee113c7b181f08a5303247a68fd48a4f0d047f943b181ee113c2d285bd03c60ec439281fd0a4e1f44294884a970315745c047ef87e61fba1c9c2a50725149e2de844f01ee12a47a281f90a4e212c3e850bd87ee1c04844484989b21a7a401c1771091069e0d388029f23113c0d6884d0a4e39322fbc5e50bee1c3a38fc5dd1f2118d631a825a8bd717ac2fa871f1e3942ee2f185eb0cad42e67e68656a16f17942f68658a16b17942f6823b0472195c1564ff3812e3fca484c97b00e22422859c439086e)))) (q (q (ReplayFast.packedGroup 6 0x32f41668ce08dc30b0c4e88f050c3e387c7cf825d004a012c01e913921ce2eac7c18287052e453c6748c731a4a1b848528cd9046a029c1f7805100f61e7c3c4815d14b634228a7c2cf18ca338c6738ce1199a109c89581a100a2453641487a700f544e612e82c317e6435c6078c0916fe3e0c14382970c0e30346008c07084e189402881a100f61e843d38855904621541fd867f0c8144ce67682cd1a69446659082cd16651b8e69282cd19c50c6e67382cd1a590c5e18d83170586446416682c301da1b8c607511981da300a5d5cbab059e2e7287fc461024a2502371c7490dc53fbe3218fef00f5032e161878b0bfa186c0654c0ba08a190a4cdc35704651d4623285091335032e1618f83004e011c729825d050e07241678d2d1a4a1b8466c862500a2190c439887510461e941fd80cb00f107266748ce719c6333489584270c4a072218dc31b018e032c4f846e19a5a109c6924317a1f627bc8949119007a0c5c1638b9d02460c6e4a980cd12410c5e87d89ef225243dc30d82c3062e43fc6084317a1f627bc8949119007a2dfc0258c09058643dc30d878b17e614243a8895b062e0c6c0948c0b0dc22a741f18369180d1d463808751201944a68948c03058a2ffa894c2d1058e32da88cc2c3213e43da4f7d0fb21ee33744f782c30ea31d441d451179ebe19124f7cc05059632e430d82c313de43fe3a6870f0bde1a724f7c2c30c361e2c633909f19fe40340258cf50a12256c06380cb13dd43ee16180eca1ef0b0c87380ed21ad1bf637e8354a1cf439c16a82cf19b9439e67482c719f5435e6028c0f0592300a840c3d31032412e75684d68faf042c44347d38b3a0784063904a89171f5c45587d3107e03dc352848a8d4701ac351500d809640327f0c3e719e53a361da83831fc138ae1dc90811d1920f620b844f107a38aa861c343012a0542246c417095e1232567cacf1f512dee36286cd16f53ff60ba8ee89e1b06b47bb48a1820a03f47fe88a102a13a8e786873c87b3168c87341a387b23a8c0d150b3802a03a2846c03d039910760cb82151d02107476a412b8256173a748c0f302323a4410945bd83b6032425485bc97d7065c5f5505f8c3e42ba82ac54d086a0752829c6032251095e12b90450c7d40c62d8840108f140561e481130ed216342c8849f0a92084a7fcc09b1c693f9e2ac8e7310be3ab47d74fd786b23742497c6671e5e029c4974fb9a2322a0a274cd1b0d8213a27d8c65f054a0a9c0e64fad94661c1c5164fa190521e9c03b4f9d9f3a32e269fc2cf1a7d3e7666e82cb18093e56578870715c93b0e0ca8ec28cdf170c3b0866e9f1f18b4217865e9f070a6c7274f67882e12bc07b8fb09eab0dec7034ef38b463bca7a5c29520cd3ce60148601084e14241fe81c99ebe190a0dbc1c9036e153241bc297106d3cce17082309e5f182416b903e8a5706b473c8e4d0a561d52777c5ad21853b862d490fa9d7339ac7e94e9b82e63ee2737c727077a01fe1a6807f1cd137ce2918f8e899f044c26790fe97d708642b28beb2259371e1c481731a571c641db90f69a3b1c9c5454beb816a0832568c2b105d92b3e89c885a95170e0c737499397d639a24a2cfa10ed124a62ab84171ea924262d588a11e3121b625290150eba216a42cc20d1d72084a3cec3ef1f3914063ce886c80e7140428185870b122162036c909125201cc0368944921324244c948998cce414a446c45f084a0fea265c6c3090a132a435c14701d921061af8363199520de170824c8573199c15c40618d2211f202fc06104b6017c2a647ef8a1234aa3e7ca8b095e2a5a335c015001a02822f6c015001a02722ccc6c320bd149e3f587f504ae001415b44e99be6174c68e44d787063a6a0c5c3470442062c773448f8ace1fbc0118089088511a61e08d32888b065c0ea908d083b04dc1edc1e504150c9e6358e9d1a010c1e2d38b81211205ac1fb846903d5080626c848e809b025c2b385b10802144c270804d088605f43f780db1e7107b61ed839081ff0b34435401187c6004200fc16103d100460c580110442025c19f8e35039a445c0ca819902d6007c82a8df702a2056425084e901e60e7c5178aed14fa0eec7d6401f8442025c0e6833f108207b42228e35033206547b3818b002208040a88159073e03fc27490b31ff2194c00f824511ea008a100c221012e073419f884103da111471a8199032a062c0088df7210a23d20c5c1ed0442025c1f18e35039a06540c580df030d062e0c58221012e0cfc42081ed07c607342228e35032a3d9c2e3815102b242cc7fc8653073e080400fc2ab060e0bf400f82ec840309140c3418b802207b41108097067e210482a83270316065c0ca81991bee149c0a8815901e6128426b8563040210742cc8a31144e28ac51685510b96216c0d68fe70d4a1dbc51a459982b212840a880f30b6d1076502841d0ede282a2b1c5970b3216744f742018316065c1008563146508067c182008b6f076c79785ce840303cc0cb818b0bda08043358a16840316dc10089bc8b6f1c942db81e10402289c5158a2d1fa6113c27c884e8cd729ec4ea85511e61080639285b703c608043e8895710b6172c7d4851d15963f5c56b45ed95ca29fc56e8ad1146213e47d4844f1f2a216a2b1ca831dc22b9a290c06104b618c4223441d93e227e44de83c10e32) (ReplayFast.packedGroup 6 0x3ac1fd415d805a2e6409f80ec806b00ac03c80cb059e2ffc02a8cb505ea310458e8b1b0c0e117417b8cc901d60fec012802d006a2e64630813f00b63c5c05081b10ace18d2075c6230d82199c410882710a621fc35586ad0d061d4c242873507ce1e043768cc280ab00ac02a8b9904e2072202ac0eb0c4a00ac06582cf17fe01e431c86070cce0b0c09f803904fa32f41d58c4101da039c22e85ed00aa06fc630405580aa02a412a83ef046a1e741fd86f110420d5c3c48e4302b605741aa903484fb0b3c5ff80390c4a0b0c13784091c863e2c62040eb8c4a00ac06582cf17fe01e430382c3004a00b401a8b9918c204fc0738f8b0bda31040df879f04de03aa03cc60701960b3c01582c304ba01e4012802d04fa0a44312839717fe2e6409f8f8b01d631021cbc27d0522189412e8607059e0b2414c80eb074509f612e8607059e0b2465c8b9f05160e5c667862501d7302c721407981960b3c164802b058601e431280eb1972301466780430512387c6788cff06d20d747cf8c6704fa33ba075c0790c4a032c16782c301d60a5c1438cd31802010c70f8cdb06d20d747cf8c6319a209f62f087e281d700ac03c86250c46143a03cc25d0c0e032c16782c900560b0c03c80eb197230141cb80430746387c67f8f390c861b8c63340eb80f20ff412e860701960b3c1618645050e30046218643008602b4099887301d6208c13e4645805601e41fe8c410a230bd465a407984ba102430380cb059e00ac1618e430a2221cc43a88230f4a0fec22e86450522013c03c81150cd60a1c0768bfe8cd703b4600464584ba032c164802b1972333c4f7828b022a41645cf451184ba181c321450f996a0bdc664429185222e6c1438b9885230a4414c8cb48813181c3f288550fd50ff612e81c901960b3c164802b05860e8c1cb829917fe31041d5c039027e3e2a1cbc2c319723014623803d072d0e8e1618b99173e2dfc5c28043178907263128427005a181c89d82330cfe411a065c0cb19c210246718607005632dc33c82c30dc2072414e8297053e2e748738cdd19ce0e8c86b8511075507266768e53049a003c02385e10a1e3192065c02b196e19e416180cb0dc233b4729804706d23192065c25d0812338c30380cb084200ac65b867905860ff43708f831e660a1c6768ce7173a333431281c90c863ce4601851190e63194021866a87fb00ac65b840919c6181c065842104ba19e416190e719ba435c0218e1f19da3e7c30a8ce70d9a1914439882308ee31941fe8b9d0132026c87b8637030511de01a87ec881300ac1478cb6819700ac65b80cb19c60a3e02582c31d65032e204802b196e144414d8ce7050e3334312828f0bfe0a5c12e8679173a109c1fb82c30dc233b423b80470196190c60186e390e619ae41183fc8a2300ac65b82c321d600ac65b82c318ca394c00789d1049a33b42f0850f86c60d5466f447798ca0da46704409805632dc33c82c321ce435c0218e53058600ac65b867921ce435c0218cdd1c3e33b4302828f173a0974204878b0c2a18846738ce3084e1b3488b83fd805a109c1fe90530a0e11740c3801b17251026161802b196e19e487390d700860a3c5ce8c650746338c73090ef08ee10221d1c02904ba0b0c0158cb70cf2439c86b804319ba387c67686050746209c41488750f4e0eac67081a118e6109c67384cb8c2a3e7a1d5c25d05120a7c6668ce70c4a109c3668640874700a4161802b196e19e487390d70086387c67686050fda109c673861504a50a3e0158cb70cf20b0c01e906919ce17fc14790e719ba435c366831b04ba0a2c66686250c7e21c41ab904d188a0e5e0978f8a86370b0c18bc03d1ca50a3e0158cb704830b0c11841b98cd6039a015c2d3059a33740158b9d04820f84151838e813b01640dc809c84fb11741fd42638e861d3c7c9424184821e7c33c82cd05a6337416b8c0300562e7413e813f00722c8c88c82c301da039c1478477015e1d04131428f859a0b5c60182c305a633740158b9d027e03b401c80e708ae19e423c85b504c509f609f803916464464161827d226603b40738475003602bc1ae86fd19bd09f609f80391646446416180ed01ce11d405787430751098e1f383aa84af015412b402b859a0b5c60182d319ba182433c8241058600ac1cb86e304c61e7c13c8cd918ca010413e8ce5084a0e8c07680e70036115c1b3818708f2143c676427d8082051c07680e708ea006c0c381810ac23a84465835919bd098e16982cd19ba19e41f08241072e1b8c16b8c03058609f415286e90692098c0a3842519c9098e0158609069204540998147074631146728263111a117c6668e5505ee210c2658cea84fb19e412083970dc600ac16682d718060b4c66e8609063609f4213828f0746144422e83168a23109c13e802b0c12445c1fd43a3822a04cc0a38c4519ca013c81e888c851f19e412083970dc6109c16982cd19ba0f8401582d718060b0c35f867f0d9633940a38349051e44ec6664397859a0b5c601806505a6337433c913918ca2c8c88c82c3072e44cc1b390a519c10e5e02287af0a220e5c23b8471030e060c0ca81611c6a164c1f083a2a2730b341698cdd05863364852c3e107410e8e3a183a2978b02b45e24cd984820d943cf4c7380f6000402781151f1631125d5c45d10d51b8e3718cc08f3f)) (q (ReplayFast.packedGroup 6 0x13b6276821d0d3d1ece39f8f052111138e2d684e308f211ec34880e68dc71b8c63c835d06c231ea2ecc1230bb1193e3278e688f5f3dcc7cc47a787863e8a3cfc7250b523f24788873d005e029c0688e6320c11e7608a85b908ba113c2d38fd5019203a43e18aff10991e26393872512091d661bd8e7e8e9f0ecc3874743894a1d7442d91228e1f1c9c35287588dfb3c0c0ba904b0f8d1bc62aa88028dd716ac83b46e398f22ebc1ad835f1ae11b8615091368d67038404881588d5b306461182cd18691aae7ea8ad48d0716cc75044778c02109c23b467f8b3645247d2463389921f4a128cffb04a10c4e1e183118b8a04147f18fdd066e0c4c2c581e70a76152c02f85e70c660b041884313820a3f8c19b830b0626079c75e466b866e08f411d810507860c2a322c5b51dbd18f63528ace8a1f0ef438c850f1cd117b6453883f1eed15d653285750ef60dec52a45758ef629545298ec5102a39e4734876d14cd068e0b981a28aa709846d545118b1e11e2287c7bf09951436276869e899706441a68e86891719e47a7435786ae3b32242c0c91d9a38bc0f5447380923c4a204c4b50811103e73c81ad0d4a12d42ba4409877207f21ffc84f1fa50ff60cb810504150f861918ec907aa0de41d68bea83fb1a9424580f703f90eae76c87588747019441e41a58ab606921d0c3f918710e5e010801303023c620fdc1db1f8a2f4c0fd43579c5e3f520d5cf0103561f4217cc5b51c450aee6c48d3b06c2360a0e4c5a103910a8e66b827b19690a665e48bbf04be2ed2149c8051c250a461bf8ee484fb00ec7a440ad815a37f213bc19104c73c0c7498ec684af1c6c1a941e984423dba0e5cd8704ee35fa0e4c5530a1906e6270847e835738e47ea418b80760612099c55901f706440d540ed89d6062a065c01d004207a47d540a98bd2197204ec1db031e3a5a03cc5231da101de75784d6805711cc78940098056032c00482c919720f9c02dc2c307410156309840e806b18941378256801300d400480cb059e0b241478cf5181201546908d0f0586010c70f8d27028e016c1b48c6c80b7010c70f81c880ab0b3c604824905860b3c60482c919ea3ef4691825d05320a1c5d28cd501f644f201ac00901960b3c164802b058600d402a8c091c4e394202acf9f049218847144035806a32e45ff8cc100ee0154661847301d9015603b8045163a2c6c02a8b990546027403c8cb500b63c5c0e5863480f30a8c1f083ab0692011404e86cb0bfe199c03c8871015210840dc40a98c4a18f203ccc410152219c42982bb00f2417466440798d660be465f8211205e0eec1d78a2080ab1b2c2ff842900aa310403c82f5196a04cc17d8cc88267188c32080fb933621c203cc2710a21015603280f30152013c08f805480ef17fc08a813f0266051c5cc8c41198602a402786cb00ab015466484850d5a01dc07d405597323104214805505ee32d202ac62504e219048228e42806b00d402a407790261eca01ac07719ea426c602400981960b3c164802b058600d4004805500ee30142658cf880ef0a5c7c18249181901568528cb88013015401a80cb059e0b2401582c304fa32e45ff879f198a002463081a100ee32d414982f51882098c66186eb028e01e2131c04f005a181c212888d023e3e8203bcc6103420b3c5ff82c9197200b4303805104da01dc6618425229a223203bcc61163a2c6c161814706e632ec07586110df21c3c131800f11950026015827d01960b3c5ff82c9197201541618041178a31040278009163a00b430383f70522067c0c385070ac20d5c41487a7075216cc7508743203604540a38077084a330a1abc02d0c0e22341ff8bab19850026016860707de08d400d815b01ce04cc0a38c41198602a4027800911190a46020802d07de08d40c18eab0302141c22e801b02b60ffc0738829026631040548f8c84fb00d406582cf05920b0c13e8cf9181a344c148878b0bc209241438cd70fc60dcc68342918586010c70f8d311a260da4638427d81960b3c33c82c304fa3e0c86b427d8586132a02ac03501960b3c16482c300aa09f45cf8b7f1f7a2ea213ec2c320d23ccc67c405580562e640158035198a0b0c06582c919720b3c5ff82a7027e015403cc3e70691015601a802b198a032c16486e9197100d61fb80cb059e0b2401582c3006a1084213842304fa01e402a82910492394c01e8b7e85230a5c14e8b9e80ab32e45ff8b9900aa0a8c01c81b884fb09f458d8b1d19722ffc5cc8cc300aa010407680e708ea005400d809f0382324c13183a884fb011c782827d180a2e7c67b814101da039c23a80150036027c0c381c11d4109f678280471e662dfc5d38055039303b407384750036061c0c081b18ac23a8203cc035084e032c164802b00f231845c58f3318cd01e601580790f3e03ac01a84230056330c06582c919720fdc3a3832d0e7e0f9c0aec6ed0f0d03ae1b48cca80f300d421380cb059219e4370807901d60da467840eb80f23ccc1b48ba080f333fc7998bac80ab04fc0a38ba6806b032c16782c9005601e401a8cb90492301201ac079006a09240658079006a181c167867905861b847298f33049a3044005804716fe17745f9847710420d5c119825b180100d606582cf00560b0c5ff8055196a00d40ae82f518820bdc66480eb08be21ac66140eb8c0e) (q (ReplayFast.packedGroup 6 0x7612f82650aa5006611e8ff7003a41c400c810f0895007611e800d003a02dc225424d849a394c2ef800d058113f66e78cb106b6379a27dcbe1172e0d6c5eb44e997f22ff41ae8bf689c725ac4c38fdf133d135e3bd83a889572ec425586c50d8e34b2255ccfb0d8233e2201c47f09ea100c24044a586be0dac1b28d9f228636ba228c5e10e1910fe35d901488633f4c3cf43f187921aec08990150ebe25121d8c6bb032e0f2408990150426151c79243a1843a139481c40f9814a03e43c84199830e008c0cc888e80f30d341dd81e303260dfc444843f0ad601e21cbc197076107a61c581e883fb12d40fe43779e021f4471c8ef285cb0e0c3de84d684eb025c71b41899d0a448a065c3831f7501de2ac80768043008446a40619c962172010c8e900c2008406588f90ede240c0c488f5096222fc2ce864e831300843bd80608197008403080cb1ec21f4476788bf0ede3bec48140cb80c2008446285c50ede240c06581970bd60ef42b3856111ca23b41e188bf07e20e7c466907d20ea239c06683a0819722dc0308021117e1dbc1bb89028043018447488bf019623e4010877d11e9008647e85a903c21c941f88275116e062417287eb11ce173c42d885d0eba147401042e591fa09d445b818911fa19fc476427583c209d473988ed10ba38e42284189896612ac459886311c9032e47e88bf0b52078447480cb03121bac3f588f511ce3f4c1cb889b0a3a3a7c8084189819622fc47e806111d222dc13a818911e909d60f0872507e21564739885d0042239c2d882e483130fc421840cb91fa1c9447680cb0de222da065c8e911fa22fc0f085a911da13e41cb88e700c209d447a85ad0b7e17c42fa85650eea1ccc0c480ca84eb23f413a88ec8917154442344518b3a380a172ce7305ca2172218c73f21120fb60b5870107fd0b962d483f107ea38e444981f109161cf20b8ce6b0e7900864498e390b3a07843928fc910da1cf423283e91659004e2d983f1002600840c0851481eb0f1c7d140c3853e42ba03ec215032e0fb2034c215032e3b5a030c06911b623a403e88ed01ea23d42cb88bf00c223e425880c30b9d01860f0807d11da0fc40b888b309661f1406080c9018e239c46684df00c105c643188b71f6e3c0a07ac8e911b601a403e88ed05ca22dc27c88bf0b4603d421888f881eb22fc0f08013003a218c3bb8171116623f447380f50e4a08643ce4431917e078435f9085116610c410c908b118910c635f9085116622fc0f08013003a209447383970f3a23f4393876d12050b9603488e911b601f447685550dfa22fa03ec07d05ca23d21ffc5a91e220e8e3e6889d1d150b961d185ab0dd63bd43b687771166240c47c826386461c9c1d986a5075501f62af807d117e078413188fd0fd61c944738743094a14748918f2b10ba22cc44988631fa623e2131c3f1117e16742d985151d4205ac3808e990f8e200443d407d916e004c01081810abe0fc428a8519117e16542d987011ce6426447e406991d201a403e826305ca16cc47c88f511ca12c41ff88b7117e167472043ff8aae0fc42b088bf0a2a16740b5881f21e10b9646d806900fa0b921f6c3c91fb50ec610a8fda85cb23a447c88f5096223b40618fa884c701f403488e904c623e447a88fd11da12c433f426391f223a41f883f511ea239447e84b11bc61c942cd885d11263f4c39e90fd11ce19e446685b1221611e407184f480fb01a485d88db11d201f447c82e504c50e8e1f8801300420e8a131c3f10026008445f88b70706064413188ed0747060439f42e58eda1bac47288bf11fa23b425681e10b460ebc27c839711ce3ad4459832305ca10c446242e58eda15942df8219032e3c743b187651a3213a467982e5074d0e5e39285b9089e0ffa03ec06911f2236c47488e5117e240c0f087270e9e229c41f8bb911ce01f44628397151622da1cbc5bf0fa501f63a788a90faa0ecc7ad843100f906260cb85ea80fb22dc75a88b280d323a403488e500fa22fa07ac8e7116623f41d888c480fb03d403e877707e2200c473407d81ea01f40cf845d072e062203ec5a70946113c3b887770f12078420b85b9116e088c375906f11da13e41fc807d0af60e9c415883b10660d041d1842c8313169c83788b711da0fe428540f583c216e4009801d003205c407480f511ce22cc22785a70ed603247ea88fd0b7a1f0c39288c50f3a213410c809f116e01bc57b40f582e20624009801d01d2078420b85b907e20fb400c88ad11ce22cc481844f0946169c0648fd50b7a1c9c3e188c50f3a06b44268f910432122427d84fd161a2c2435486a7013e22dc07a86070d462bda0c4c17103c219e40c484a111ce22cc22785a70a51062633c817103c217c42f181890d3a1cd42ba88e7089e128c2d390d3019a3d320c4c17103c21a3c3c48013003a03a447388b30b4e113c2dc84af1faa03243e18b0b109905c61f8801307ea0074271406991ca236c47488f50aae01a485080c390ca20741d7911480d3239c47488f5031212ac2ab86bf0b720fb445f81e10b3a174442e8e3911263a640f8802f018241d445980c7018622b447e88cd0e4a1cec39e86910c0a442c2d888ed09f214240b8884b125211440348f7b0d0d06261f888e70312200e1d387ed89ce038c03047eb8b6241da3e9c1970aca17aa3dfc21d21a9) (ReplayFast.packedGroup 6 0xdba3a1c559033e1604396821b124202cc4f5855f0c6e2f044f8816b1c091cb62c88581041a3fdc29d90028db7067c3978729065a0d4c88e90210db60dfc6e146e58e5228242c8872d0e8603d437247438e521d0c2b48aa70e521dd457647438e521d0c51947518c26184475047438e5a1ca43a187c31c72255c42e8f5d0a4a3e641dd8a828e871cbc394858103b63f14779816b0bae2b9a396c729074a1cb43ba87291fce2bb2396c729135d1b962b48729154d1b5e2ce8f230b91028600780a08d4f16743064643940205cc4d5464195c6086451646398aba2f022ebc561178116262d487210b0238e444981ef0e5a1cea265cfaf0a46132a2b4c7291ec514fe40688148853025419a82ae884f1c9c1d983d31ce237cc40d43eb87921e121b9c205027208b21a4cb1916fa14245bb42978c0e0a0e362866508ca1a1a140c58709fe15f47b48e5d086e11fa124c6230c020a043c9418b840a08aa012c74316720094281850504622d6c124818b16260d8c3c842498e862ce41188b5b169a44241ae8b4a8463140c27f8fca804b08c45a487431672161c27f857d15f200940cf824916a60fac141837305d22c0c5aa81230d9a0a5c5a78f691cba11fc26f84e112c10a5e23286a684931d0c59c8349169a2be41188b490b0e13fc2be86150cd20a7c14b8b5b0492393c37990af00162c0c1748b4f09022c4c5aa84650a1229041348f4b168d00963a18b3906922d3457c82311692161c27f857d084e1854334829f052e2d6c1248e4f0de642bc0128b0305860ba45a784811626048c5aa84650ea2182c41481730f62035a213c74316722be41188b4916a60a0c1b98b0302460fac16182e916aa17fc3668429169e109c8958465104e21fc43a85d70c8110a63a18b390b0e13fc282857d1ed23974025847f030a137c2708b13121605dc4ad43eb96a60dcc3a18b3915f214f42998ebb169e111c21384290ad242b45ad83eb162510a65a78b0304622d242c3857d16aa120416a8a5687d72be43a18b3906922d3475d8b4f084e08c45a4828309fe142423b8a3f10420a243af437384622d2457c82830e862ce41a48b4d00860b9c21482491d621d341298e1f1d760a245aa8b130bfa2d6c5a78b470d9a11dc3128f5f0c810d263a18b39050e2c4c1a48b0300860b9c70f836916b50d261a48b5315f21d0c59c8379050e2c4c0d085330a82074c1188b4909fe14f409183731ed2397475d844905d2137c2708b550d9a242a1b9c23116922be4091834916a61d0c59c82871626068413f8b4f0d4e11945aa83690ad22d6a1a4caf90e862ce41bc828716260684299854103a608c45a4827f06920dcc1468b030e862ce42c3857d1c9e1bcc1748b4f09022d54232897886e71d745a343498e862ce4179c61500860b9c129429b89c2054a14bc29f22690a1e27f850521e908c63a18b3905c208c2136c4211cb908c63a18b39046227443a18b3904620a1c14b8b47169a0dcc52d8b4a846308c43a18b3916b609b4179825d050e0a5c14d8b47169a2d4c30083490c421e2a1a4cb530c4a2be40288b4f005a109c32188750f4a0dfc03d42f38e8643ac59c426d8e862ce41368b4d05e62d4c30a883685e72c4c3a18b3904da2d3414b8e51169e14241188af90a7a15042998639084e111c17981cf07d60d248168b02869313fc52c85870afa030429f8aad08f612040a786e5069114fe06689e885e714f429982310c72111c57c8b4f084e161c27f857d00da2c840a1814f16062d4423d8461155909b61188af9162600a43a18b3909fe150429983790342074c136825d050e0a6c5a38b5300a218943008f39169e39742108fee84db08c457c81a10e862ce411c85890b0e13fc29e853f1ca22d3c284897b04da0a145a38b530c2a0bd431882f705e61b5c5ac849f1352269435289a084631d0c59c82310e860b8459c479186aa2d2a36fc14d02820bb236bc6df0dae01ca36ac6d51fd51e263098442885313fc214418b89fe14140df818a8cd3140c27f86688ebf266c5a3474389fe1d0c3af8b5a8e870d843a144298842109c2148b4f1efa2d423afc74706591d3602091468ad31d342b4475d86e61d0a3aac58709fe15f47ba840c8e8744245a545358a6614d2399c73305a20b541638d448e671ccc60d82c518491cce16482d318251c36730905f1d411bf61b38fd68c2f1bb427b45698c2e15a2375c4c509922ac22e0c5c1098212f44a345c1928213245574425884a43fa249c5c10a7a124c2c946db94121c1c4fe46698c221c4a314c6690c52399415b46c7a2523e72359c6db1fd51aa610d90128d4f00b481d45b78b3a16da351c4bf1e551a7601390568d1f138435945f18442430a2f5c5551ff917462ae890881ff182407f45bd859222621ecc55507b1168684380208b2b041c81944d189a200822b8c5bb0ae10fbe1f789808af70aa484145538b6a4402294c5a11f4914562ab90f0891b1d54765848c8a1716743d7440b832e34bc07e42c1832607ea14cc2991ea63cba14cc03108c6046c068427b85a60b545ff426784d2099c14c41cb8b62102a05bc0b703963884140827f1785072e05b8bbf1afe0a0c6c340b7816e072c134826b17b9072e05b8bc904e236aa05bc26704de09b45e6401d816e00746b5826704de353a05bc0b7039609cc13d8d80816f34ec69b82811a79))))) (q (q (q (ReplayFast.packedGroup 6 0x173c2ab890115e62ba425e84c915862b540268964817b16740ed8fc503e2434c0b580c1018e439c13d80bd1d7609342408f7112a918f600c876f0ef62bba319c0190ede1dec5058aef10062a121a5c0190ede0f743bd877907d228d45058a8515de2bcc319829112ca26c40cb8fda858f367c6aa82d31b7d00661f383e30e920f743bc874707d218f400c81db058e1c9c1df834b10223b3c3ea88a30eae14bc7cc42c787ba29fc38c83c11c361fac7f04019803218f4145cfdf142d006631e83e707c60f743a3874b07d20e7c415828b07d20f747fb83e707c61d043a487470e960e7c1a88ff700321e3c41a86e31d761cbc8068837058e13a43e58813126520de0bd8173131120d63c7804704f500662e28019106a1604371874d205520d67fb823904a6178c419c10b08950a2e7fb8fdd020a0e5c33583510a76400c0c186e310660c440a8801905160c2a419c0431f3e178c07e482b9fbe18f2397c2391fb2044c010872f021518f63bd863d14011cee39d8d4a8c7b1ccc31e43118622041486d478f8082010c37147338a1e275231ec3e30ef20fa439988bd117e28144b8819722821e9c7ec8921016a03cc08984c90ac227e431e89fc8e670f9c1f1874907ba1d1c4ea89bd0e4e078c1df834b10223b3c3ea88a320fd0d2e1cd839906961e3a004c00910561ccc67d482b801233a2399c2c5198d09ee399827b198e0b446074733997243cc60245818e661602410c1130041204e05e848090070a444d8451b8b66146a145c03d0516394a3e5c7cb190a365c1b18d8e8f971f2c643835b1b211f2e1b4835d19050b1e3e582c7059e323a3e5cbf505922fea3c7c78f059237246ec835d1bf116062c087cb05ae34fa3e5cc15059a30823dbd07b1a860b246b6400d801a40723d7c35d16751e7e16a8b5e8f3b0b546b647919bba32741b58d648f1f1e3c6d3461f8c3e3e7a3c7cdb306ba36823b0cdbf06c237ba39dd0791b151cc602c8e248aff1e442bf8fd08547185432c426584ca0a8c669426584ca344c1308cc484cb09941378cbc831313240c4472f808e4232396ccc31a220d646824721844202340e6471589c21a5423e45b58d2a16d488146e59d7239a20fdc1fb1421190e2cd8fd3097a3e120ebc3af03ae14fc88a41fb947229242cd83bb03c6064c4e481fb1ec23a240b587d112ae291c71c889310b607c42cd87251d821734891873d0e02153c2318ea7148517c639281db077638443e88ecf0736224c71c8fd31d1e0c8c3cf4079898219ec03c4591871640940e6458d844e43522c0c7331aa236341658c288ad303243e588351e823f520f9c60703e61e3c3444521876a0ebc50b44f38b3a11ae40f8e0c864f0c9c65e83611a2d0a6616b829888071ab416782d71a8502e605c821287f70fec2018da506b2354a201c36706ba35221fdcdaf1a960d846cf43f18b523c821d1d0891c662e0211fc17b1de638c440541f38c0e00cc1fd411f823e04840948b84823f2e7c08f8c46816716d423f40798aee15e4751846a80db01b42c883f103e602cc372856900f23a6c3ce40798b2201b41f881f30e2a02cc2b489ab0c8601e4517406d8e2a07cc2b480b30dca01b43d7409d946202744d6420fa006060a036c06d0e521cbc802873b078a17c40f9873106a6083c1f4872c841f060c88e86e30c360ba434c406d8ec21edc2c8873b1fc6008438a823f078a17c40f9856901661b9439787290b1a1c842c08803041a3fdc107853b033a042c40983e307463f3c16d82e700960914806803d061a100c29084f312862654003884700d90e8e1a983a303060cb437143a38b2208347fb85810745204e39483a890070fa439d47b78e521cec19883a8874714ec0f085a91782400c0b5870107451c563ba873a847f07cc05986e50ad208fc74d88b4847f07cc3db823f0e5e1ca42c0863911e108fe11c85e5047e1cbc3948715223a1b8a3f5c6c51a351f4e1f48d0c8f8b07842d48f451d811ef62ae90028f131e2432f47af8f3a05cc03c8291145d1e7673689768be31dcc39d45d781822b422c4c17300f1122e0058f4683e71cec3b986e50ad21cec0f987750b2203d43ce41f38b221cec07a85690dca39b451886e5016615a439d8e6d0b2203d439787290e42122c0f08581145a15842eb816b02fa05fc2c48927069a158446288c303c216a43d78a230b92216c42e880d1c72224c1ce81f3223e3a2c39e82b10182284c3808679067e3a8408182ed0be21bca2c4c4c90b111ebe00883a88f3b39b451745898b52173c2c4885c8863447c218479382f605cc4c64791801a3cf23c5cfcf21551d0e0b9898e8e771ca41d243a3874607ba2b4c56914d61cec3b98a7e8e7715a453586e501661cec3ba8a7c8e771cec7f3898a8e771cbc39485910b0203d43a1873a8ebf285c24a8a7a8e7716a4390873b0e7a1c047dc867b142e158453981db0b1218dc42e85c914dd1d0e44d87cb142e12547e28a7b02d6175a059c0b313a9172e71685ca816702cc73686e4816716443a180b301ea26f2059c97101661d0c3ba8a008ebb275473689bc8e8715a44f046db82ee276a059c569016627820d3c1e31d6d02ce1bf86e513aa1b6c2ac859b0e5e1ca42c88581032239b44de83c70e861c04059820d0a76069a059ce6d137a06442ac859b0436248405989eb0abe069e5e0816b034e) (ReplayFast.packedGroup 6 0x16e47c04383828e014c2d18aef07062a12242c1db03c2285a235c63d07ea21bc010438382f611aa172c7191c3505d653c8eef14e9051e0bd812d86f634aa029c053079a032e3b683a480a7014c065817b0b46141c706881f0ebd032e0299073145d014e0bd80cb032e3d8c2d1814705ca05d42a88e0d110a121442d885d10ca1c240d68e390c8e20743da8ef31d3207ac77481d90aee077406080c707ee3a4453988cf14a61dac34a85b514fe11f42108323099213341f7812d14ee014c244417585ca05ec7b185a30ed62bac1918a7d1d3238e440b817507a90b960a3817b0b46257c706885d1c723a6449a414780fa032a066c69b142628cc5188a27145619f418c80cd094e33ec60781471a5105d61d78a7c819705d40bd83cd072244bc2838183019609dc3b689ae84ef141c39a8707212d05d60658771225e032c13b8191108a05d43b6838282eb05d42d185070e6a2f947d642778a0e060c89783cd072205d463580cb043a0b943b6827685cb05d42aa85070e6a0cb46538e4505ca3e522e8ce110fa2224c87e85f087073a345194277870609dc54140cb879a032c70585d08bef385c1aa45d184ee03644d545cb879210fc7fb80211065032e4c580cb14f910fe1e4843f0226152c10845a18e921e1a23ac5a10ed111be23784750b25065600b81951f2d16fe35d80210d6d16960fd8a4a8b2305ec7fa42e586460b922b7c10717b5032e0c880ca8a470e0c84041119f36044401143ab88ba403a149c6910ddd0406572856f0a4615942e38429153e0a4c516864114f607840808ae90e4e0ecc2d2895b06460eac1ea86a5102e2b5c71c8eef0b2116960cb8eb5040204145658ad7041634cc2c18ef515750406291876d08520e92031c10100c5168639487868adf15bc4d345919faa2b2a2b7c56f14f6132e1c183af1d8a205440c88051d5a132a2c6c3831c0d15e653d85718e4a075a2b7c429153d002e00590b281f73ab407d453f83c2434a214c42914f511263c48448885327f421487750a4514ae1e1912c891b1a9424645238a462b8a292c59b0e4a172a291c07113f911a689283d30ada15ac234449f9e464412234c53f073111162ce8fc680e329ec06c8071153d10c671c889308610f7e77f8aa080e30f7c53d844508d21dcc0cb8217078e084407982431fee1dbc8a0895b15ce167447688eb15ca13242e7885d10ca38e43da8f1102d616445238321025a019403881cf0ace2aea234ca7b088a1dbc5168e6d15cd111653d84299fbe2ba2205c12319e10f7e53d8291134d0e8e19190c91f8d0abe071869305d90a4e7aa8a9e844f127c01041e981b63bda0d4c5c70efd066686385791dc103661bd83af19fa3b1429285230526205204ec32310c101fe1f1809d00fe05fc390407f844e43042ae85ab0b1a02743be807f0b421dec20581a90bee05c419b8a4d003a136c27f85bf1e3205f40cc8103002a0364803863481b3054406c80b106fa0d2c53141a9866e089c860877b0b1a16ac3be8171081616842ae81e9071602540ca8429055e43742228e6101b21eca04ec77d00fe26b41bf807f044e1df48608abf135a156c2348a0503520272157d00b1ead06a611390c10aba16ac2c6877b081616841f383dd114101fe03f822721821dec2c685ab0efa05c423484db0eea0e8c0d482af07161862157c2270d3e13643ba85ab0efa43043bd858d03521e2c2f485ef0d7a398484486f70aba136c234817115aa19ec1d183430816168427f85bf21460dfc4d8809521d211120d4c227218216ac2c687750d3e1df43bd84db08d205c426c8ae115aa19ec1d1834315860f8c15780650ba202540b589b10ab60dfc0c881a921461ee43508f0c87472b5433d8ac3149e18ec1be83e31bd105c62d5855d1c2a1d441d1407f88d2089c860877b0b1a102c2d0869f09b215742b783df00fe2b2451585a50cf61c8c0b88e7480ff089c34f90c10b1a15bc234872309421a942958ab3082e1c647ac85770b1a089c2ae869f0b4243043bd840b07be289c1e084690e4601fc539456f88d2163411390c10d3e1364250856f1346143c53b456f8e461a942958ab3133a1c6420b855b1eb215bc3cc452b8d4a1c8c2d2867b089e14ac41788910e6d11a6113869f09b21df43ba858d0ef643045608af515e22b4c56f8469135e156c38c8570877f0efc3874469844e1dec3be8af10eea2bd42c68ad30d3e136456f90c11582102c2d0855d07be11a45194571832215c230cc69f09b216ac2ae90c109fe16fc730900b0f161cfc84485ef0dee15fa2fbd00b0e1a427487c444583d20e2c39d819502fe0662205c5e50bee0e8a1efc40b07be111226dc55d0d2e18641d1449b803a02dc01e90a888071e4c36d89688073055c01c8154868b18cc1a2808302ad0b2e2018d950d5a0b2c6b641ff8d6a041c26d849b10ee163c0ff40ef81de07d23abc7d50eae0b4c37e47d586b20d7481347b786d636923abcc171a920b546af40a98bc202a239dc22107163dc2397cc3f06c630b2357c0510c4a3fc2319c3f50c65125e1f983f5092e0082319c3f30c66008231ec6b500421aba285c4b70a1503be00d800f01dd18ce26d849886971edc39d424d8382451c64040bd802e002c0c3401980321dbc5058633069600641f383e30e921dbc3bc874b07d20e7c31e859d092a02f471c885d1eba)) (q (ReplayFast.packedGroup 6 0x87c412877d00f21c8c37884290b5601fc26a80c912c208fc4a940c99fbe032453940798b520694579807915a906964b2807f08521bc43928a84818b069439186f108521df403f83191fbe17ac53788d3119e03120d2c173043e067c561855b1e1210a42d583dd150a3fdc2bb83fe818b1c640c885bb02e6156c0d28fc30f721eec209857303ba077c73c8e3907e214c47a181eb0c4e10643818705018a176a256c053143d12ae029893c874f0e9c30c877b08d50fbe5308a5103c20fba1d3c3a9074e1862254c05315450e9e235833101b212a41d3828a895328d41d3c52b0786044c3be900907c60e9a235c05308ce3f7c535446780a62aa2227cfdf144110ee029898e8867158483b80b487fb014c4c18fdf132102e62e280b883cb066c0f2885887df39bc52843d58b06424a1dcc4330cad0e9e896882117d502060408156860f075c77c42cd81b618d214cc0e30e2908a6166892e814b029414c413b82761aca0ebc3f308d505fe21489da808b15840bf402b808a00aa0b8c56720a903362a28ec280ef107c0db405380a601dc066810102e21ddc5734171819a014c2bc40d993163f7c4d840cd9ec601dc0eb80cd0eee17aa066c1d7045205c4066832307aa205440b8e791c7203640f08e690d5503660b880cd00ee16ac2ae80d914e5075e1838f6282e301dc7b18777060e17ac0668f63060e01dc11483231d1e0f5440a8e7902e21c642078e690eb629dc50b86a1099d05c67b1830700ee2a140eb816b0e8e2e0206cc37b01b10336066817112ca0c667ef893482e305c4183c76d00ed03360b880cd00ee16ac2ae83cd0f7e13b42ca8661043a1db418c81971c1e05ac2f5822903ae0c1a18cc17100ee03343b685ab0cc2165427687bf063226b45798d1d14fd0c66114830706321c9c545899d134634cc4cb4319899626c2183ca7314ee29bc6998a8484530ebc1db8a8482e303340b889630ae224d20b8c0770b5615741e684ed0b2a08740108781079204b419983a6825b04141c188a0819b01dc0668777019a01dc09681710452249c4b18f0f12c908a6111850c82e303343b88076825b033403b877100ee04b421d40cd845203340b883071eaa01dc2d589271462155477a8a2b0eda288c1f7863282e30f347058e07095225da066c229098214540668f55146503367aa85a900ee088c34f84a10b563bd42aa8a27146228ac20b80cd089e0ccc233883b1c9a1a8426d8171095504b6319812d0b4d0c1e7aa8a26845301dc2b4858d00ee15741e6876d060e249c4b0822912ca0b9477786a512b10c1e1e680770eda0c6427290ed01c628641e5874500ee0f341fe83b9060e12b4705839121210c6639a80770aea0ff418c86331d1e169e6e389768b1b01dc26085699d6a1452260c3fd087616a4260898b0ba225da260c58d0953132c50b443b946616344d743fd946216344d643b9945616344d14307932e163451140c98192169c03c8a7f15ba1f14254830681b3032426085a71d92205c40d8e3901b104b62d481db077218743918701170205ac5db40d98ad23d440f5407780ee29f406c8fdf15dd03667b1876b087501de029807100ee167421d80d9126a3d8c1bd812d0ed62a141db83fd222a29cc40d85131d3e1834537412d9ec610ec0b5876b025916e6262864e891f1a3426f848f206101de2dc83cd00ee18f42b085f102d601f4096463d80a6036453d463589ce396a247c4570a26100426f817d091d11ae2f185f508d516ce4d78ef11465105e5158417144510ee2d9843b0bd72bcc7ef8a7e8b5f0c8c715443b8bd616cc2d7859d0c660edc1d1843b0a2b3d54493443b8bd616cc31983b70b5e167421d82e50d621b24747443b8e32167488a8815103639e474f8fe50eb6173c28a8a2b0d42128421d8a228c673d5451a45eb8b66014c08080770ac218641e6812d02d617c42f5412d825a075c542461995de3f7c53e45f1832e085470745b38b6629fc06c8aea8b6716cc2d785b99eaa036450b45b380a6040403b8f630b6601f41e483b10b7217ae2ce80d906f6449449a45b980a6040403b856114fa257c56d81d7096a05ac8008ea5228637122dac557144516be7aa8a2e80ef16bc03b80d9131501de0b980768b5f29f426589aa88cf19ec418889308ce42f484745a39fbe2a022bbc7010f79155611188488a5337746b283611b7113e668f8cbf06c2340a26cccef19fe0d8465c44cd8e022e220bfc17f03950c1e3808306893306b479b41d7875e075c872911489131c0475344319d5216fa1fece7d1d99042e0be817f021501e606480790f910fbe1db8d3287db08541fe416982fa05a21cdc80d10ba10c41cd43e1893200821ecc51307da18da1c1c23b047a0c2a03bc0771ce50dde26c85d4847f1b9449a414783b60dda029c14700a5068e39186f0831b0084081405380a606348398a34831b014c48089030706168c0bd818d047e25945428e991c721f3440b889d07c214a40d1423f831a05ec1c180530b4613e41008eb515c22b5454281e11d3208fc3e18ac309123bd439285af15e9068e1ec8af4831b014c47f8383136215547848af5034625940c683d98eee2bca0d1c05313620e24283818302f60e0c1e684cc831b0e242aa817b0b460c8c76481a31072205c0378067031a38e432381eb07b217ac38483ee899b08741c88c6a8913) (q (ReplayFast.packedGroup 6 0x14ec25084d1002604b2268c4291f52216c1cf80191cf225f224dce7310ba38e414888831501123e0968428887b26647ef8984825b086c1e18fdd025a3f8a0ccc19912fd078e2d481e2808b1344022428b851610f2209c11508250d0e02e85a0852f0b5414b4255862a09520ebc5f903ad0c468a3857e81f303dc07c428387860c42138c3150ead0116022848e832b14140ca424d84e21aba01dc03b0499099e12e849a83e711940f9425584aa099a01cc283007203f20ccc199135d0c4e19f83430625127e2a8859d0895123671c885d1ce6263a12cc33504b1119e2ab844b9cf639a2224c69101c6139c2334147832e051c78f42238476088a20ec05313a9103e1ab8a9484f70b0c363866d04f50fd602e83f4881b452c85f440993aa3c3c50b43f994263bfc4e643dd80a60f4602e8a008747165c1d143bf9d9a27c21cdc1e10e4a0e6c42d43b38aae127a1c0c59b1c9104b62c1853b02590dde02e8aa2833316a40cc4263820e15bc2a48210844b076c1dd8e88844700744634199888a217471c88930331087e8908e7284331d7450441fd8a8e14e422441e38e4a078442641cb8e4e4432081c7230e4e275a065c05313d5027e0f189ce811b28240298aa6810f2864536405d813e014c02e877714121dc48878a0a80bb0174265809f00a6021c04684e512e102363b6808c810f072c081808d0eda1d2c04f80530196282c4de89d500a622f445f85650432175420e89210646065c4f883b3043e3e6c26a89eb1cd2228c4558647103a0f441bc838703fa27240b5803b010e202c011817d13f9087e029892106461afc4fc84f1081e026c40a83811391072e081808d0eda1d2c04f80530196282c4f889d500a615940e589f90b5e248411183768397014c20483bf1242229c04b883f177227aa081c08d0eda027c0818eb500a615945058921137a086477789f904c62752081ceb5011a1db404f8053141624841918e2b13a9027e02e85c7011a1db426b408d80ba0e92040c3330206020203fc92500a6243a02ec77d0eea171c28a877d0ef61dd406585c700ba01fc2148079065a28242888707012a023404b8eb51392197c20689eb13e218ec1fc8dfa80bb1dd402e85c700f2282a02ec7750b8e01e43bd8a090eea171c03c805d013e13b202ec7750b8e01e43be877b07c60f9c1f483dd0196209410f827d00ba072a10fc8250e46159410f8eef124227544f589bd089608944fc81e3091a3d9a0e5c5110851027e40489d480bb20942d6855d03962e0439f86391dde027c38f805d0dea1cc2288c511141115160f4847c8a630df451e42778b8e01e2100c37f12d1032e13b820113c209dc065452f83b6285213bc27707ba1dd4297837f06f2171c03c88bd117e2fac4b8452f8eea171c295c079141626f4293cee313a9145603c8a048a2325c40d18a0a8897112c505450d9082342c1b58cba8a17177c7ff448d81ee14bc246440b9742102c60344cf92d2278c28789ce84ef080426789e1099e032e2e380cb00f105de504897102ee09da267c77507c60fa41ee84ce8a03143c4b944cf8b8e01e450587d3099e1ccc4b844cf8aca3d94225c3c113790f367fb883287070f2408284cf0706037c225420184020f345e544ed93e23f4c4ea431f80a60c7c191891089b70fdc41888931c75133e0828eda8403136c3b6820100a6282a100c4db0e9613b428084cf0946159410c8f650a163bd41008eb500a627544fc89f1044a27ac2f6874e8a170de402989d512420ecc191899307a1140626d876d00a626f40298a0b03261c6470044ed80a625c426d876d00a613965058d1d13a9136e0298a08899f171c3be8771099e135e03c89e0899f1dc40298a0b0eee443c50444cb954a128e0298a04887b2b1c55e8acd09462b621facaa307e7014c50043e182ca0d42145caab05150f6e0cd83da85070fcc1fa83e0807f10f401f865b0eaa401c7c7424b8c0e1b1416a81190506092c19542a38c620a8a263c5570a15130648f80531275039e16180e68973160c288446b8f561e82233c5831ef111861168213832e084a20cd03709e9089e2fa83f50b7e089a209c4c70b8106d60e381b50a990ffe794821283f707ec4e540d78086012c24040d381a6000c06b422787e6089a167c667059e14021f8c6671f82149a1f7c4371cc10c6618c83b7897e1baa1d3c033024e118472b80d686330c6425e894886332544261894085a30b441d783b713b10b464e783bd13c50a2e7da8ab509722b1211fc4b9129d089650286a513f1087e2b2821f1dde008210fc56517d63bbc80441fd8aca065c78341ab85a21e7203cc0790c3103260bd842880f301e406481aa83d71c1c4d741df85860ea20eec053153d058e0b181f48357016c03c4147816a0842064c2c309ad01e603c80c9028e01e406485891509051e0b981468193032430c414783b6051c70487c31dd505d61a080e3219d032606487350aea0e7c235414787823872064c079019207740ef807902ea051c214417580f207ac03f89630efa08942b285a303b60f0477181ab03fa05d20f5cf0f00f1077e78789ae83bb01e457a8e6d1509069606681d48193119c0ed80531cee2a9a03cc079019206941cf83ee834b1cd41cf857481930e9c233850f018b014c5354079874e11ac30c8079051628d203cc07915ea3f7c5414079818a) (ReplayFast.packedGroup 6 0x2bb20c4ca091cda27520bcc1891ec101ae035897082e70b7c128415f80c201e206cca0920420362055c39f00c101ae2878a0a80cf05cc0c888ef11e6257c53e8aed203e07842d487251e223f0c74a87c30f8e147c28e806b00ce20340af880103c60e741b7836d01561c143ca41718c6e27c20b7ca0b12e2248407dc0fb02db15645004133802601e207dce6901f62292088c501141903e64b3891313ae15640998eaf217d03de03080f7085103b6504859b01da25c207bca090cfe2752076ca0514ba248206cca0b137a064c1e088071d7d031e5248013139103164fb89bb03f2247a046c4b10992246a032c02102120442030c045002628cc0268065008a0182026c06503c201140268ad307763d840c984c70fa22b0471c853f1faa2994008896280cb2a0c022c0c500ca0134063808d0ac2004c513872503c2190c1ab86811462249c50980ed068e288c2ab8045096e103488d885b10ba14940b5870106c6203471c86790e7614641ce8fc90de6175a063c0c500ca05c2062c0c700cb39b4062804d011a03642b08a7300ca29fa06cc1db03d5019625e867b2246217471c88931f8a1ce4380816b09b61462026c16d0ee605b4036806501f2013404685b114fe1324222819310ba16dc71c80f7078a3f1477e816b0d7603643b4416d82de01940b6416f80ca07520b6ca8701f201342ce8e3d0d620b942ab84b30d4229c420d8a7880cb01943b9816e80cb02340b680f9009a0194289816b1e1505be0b680f91dfe2bd20b6ce6d01f3004c50b8013146605c4046856100260f642da81a6818b004c3b981a880cb2bc41d98ac080c3004c0c7404d818a1dcc062845d011a004c2ce848500c215840328935150629fc46988cf11a2285c0268a6f0b92130c0c9885d0b6e38e444984d314ee3f140f8816b02f205bc7538f8701f10196046801300ca258c47d8a3315e2013436b8ac080cb39b4392808d0b62004c2ce8a311186249c110804d1446155c2e484c310b6217442f81ad112620b4760911f0e7a1c0450986790362038c19f83f7219a28ac20b842d08560194360871102a101860b68a831316004c242806082db03140b881ef02da0a444d7416d811a0f640b6859d0b920eec1cd416d82da252a0f7c013090a126c4d6418f877616ca0b6c45d157e265c47188e109a615640c7821f21c22ae42068f31005e05b407c417180260a444bb40c5811a03142b0817112ca2bd44808a85009a2b0c2ab81a7a2361334206417180263f7c0b840c58026031457a8a35150a069c4d840c5802612140628a8303d701844c540c58026167477f80c482e306a454140c592ee1564062406180c239ca062c5cd10b638242258a16811b07ac3b78171150a0314046417182e202360098a1703d61dbc04640a1802e02820f5c429002605ec24a8fad1109075600981a988122a120b8c225085104462f1822681eb0d9c63040c78026285a046c013011a28d2062cfa70851023624f84288027004c06380c4808b12dc6f14013818e014c46c81710222004c04681a903c2031c02980f5008a103a088c111018e12aa046c1110352031c009859d00a605c42b084ab151a0754353885d1c723a640b5876b00a62a3449e808d0aae1c94351838109122a520eac59d00a624f454685b9155106a60f080c7002616740298111127a2a94222885d1c72224c0ff8e9906ae2a7c0b58a950ac23a9c3808ec10e8e02320b8c1ff00e104ae7ef893e8223004c03e80c700a63f7c55440f5874a031e0888013042e065c06380f50b061dbc54188d111aa16448a2842882230f8c0098217032e031c1e3821101ea07642c1876f03321dcc0ff84290ac210cc0e8816b115e07ac47b40c7818e1de40098111042e065c54188d111aa164421480c907aa1e9a088c013018e085c0cb81d70f4e160c0ff8429212603247ef890081930f0c1e640c78786004c7d181d9042e065c063838b1ff206a40958093022205ac0e885610191044600982171f4607640cb82111fee16740f781eb1c7221742e786a7156e237c46e81108257004c0cb859d03aa07342a7816b2051031e1f183c30026085c0cb85c50b8e3e8c7fb82110486162c13d805702e20c4c17a80c704ca00f486840c7862a03cc0d4859d066228dc08980c7148a04aa189c77f00320e7c51b8317226105c60b8865e84f7004c10b8197042203cc1218ff7035216742e381d5039a38d42b0865f030e07d4023827b062a0bd41328331146e044c0638ab7025509ee13d91310efe0e7c51b41eb8b3a391c222417188a2405c0b841a9833206a41cf8019125a3f7c4984199a282004e0098e0b1fda014c4c780139fce004a06cc5390e362f02009c98b01b21dcc06c876f135e078400980d90ede24341ab81eb0b3a1c9445a89ad133a0d3422281990b62216c42e880d1c72224c1ce81f11d821cf415880c10e0219e419882ed201a0fa42e541eb885205ec0f5888483ff05ec27940138026382c7f6843b00273f9c009821b087e008400983c70ede086c7fb835103fe10a40c1832d223a05ec0f58ca7195a0dc464d41ff862604b2009cfe708763f9c009821b03fe00841a383c3020a19ac0968039085213ac273817b087a3cb427140139fce0ff410d81a900260f0c7ee8fe31fee14ec2c181d90e8e3ecc8018428802706a410d83c3020a19ac7ee83370072)))) (q (q (ReplayFast.packedGroup 6 0x46008804c85d3112402642e785863cfa0bac175009903be16180ee85070b0c14142af855e0132172c2c30c3d0a6614c804c85c71b7c02642e18586393a16fc7ed00990b761618f8285b70b0c7cf41db83b6013216cc2c31c3d0b1e161909e83af075c02642bf858641a215ec2c320310a4e1618ee684f70b0c728427785d20132138c2eb00990916122804c84a70b0c129426b85c20132134c2e70099099e16e804c84cb0b8c02640e581ca0132131c2db0099097e15e804c84a30b64026424f857e013206ec0dd0099090e161824e847f0d04026423b8d220132113c2ed0099089619e804c81bf037c02642238d2a0132110c9fb00a62a72040c0810099038e071804c843f281410f8a3100262baa10fca05094609dc3ba8aa4843336d4646836b1a99085e08089fc84234084009901e81c3038407e417982f235046a3835d1a8507fe1ae8cca83f70044161805314760c940098f6a8147122c051410d8ce60692022c0450219032602280c88103011404041ef808a0ffa085c045021507ae02287d683d301140f44083808a020a0f1c0451e51033602280cc83b7011429641d9808a19220ebc0451bed0756022872a81fb011407e41c9808a19320d5c0451da906a6022871c834f011444341a5808a17ea011c0450045040e73c8102827f011409f80e1034906060228544809306040c180490d0503ae116806b80d6069c1b280ea834f345c1b58cbc80d701ac63a419980ba014c0cc8a3a834704b41d2419980a601c424a8a0e8323063c59f8b7306c22d920c7c18f0f5e2d0a0c7c35906ce2db20c6c18d186e0d84615418d86b20d9c617418996c23b7458a417982f2365c1ac8d9082f30d9c1b08d8e82ef05dc0bc8dbf06c637ba0bcc17706d20d6c6e84177996632641ae8ca28033004400c804c82e300440268019075105be1fd8271058e06ac61b8361183102de6ad8d7906ba35a204ec09d2209002605b800911b1057e197804c80130fa41f38011009a08f411c80090be60f8c2f283e70022013400c823904761a6436e82ad04ce2322096c0110751043e73781d90f4d040e4ea8e691415011608788fd117e040c02e804511e9043e087805d11e9043e45f8103002616743b788c512061ac417284a10d42125a081c8bf00a6236a07dc333009903d66a48d5306c631da06cc3cb010e33ca033c3af069a0f4c40a881b101a3a7c06c85cc809b017452f89cd00a629540098a1301da25fc02689cd002603d40338a5281eb014c3b78a5481db0dfc44540d98ada15ac1cc40b780a622f205ac41d14d502ce50f89e105822a8a055c0db08ae02ca049ca0f00a626ca048c09102320484619409198b2049c5f8408f829e174c30b406f870e2722035c0f518d5019e1fc8a6680cb0d8465e40618c2a2532010c4e705250046032801100ba01e45004011804200443bc806100ca01aa008c0210ef20184504806700421de40308065141622fc0498011075a0e5c1de89b48023019c047822107c602540328011067e101c39d816b137a01bc04884288127149c505408f8126023c0328078812702ac0474091832e3e22047c06700421de402e833f07c6023c0eb9141025a060c21480c706fa05da047c0210ef20174032818f06fa0362032c773004100e66c48daf04be09a41358d7117c21b846f54021873e00e4010807907a200e601c802100ce0f8c0cc8065141a275c503809302060ef4737871900d215b444f89ec80cb023c032802100ce00e40cc833f1fc6076473788c1021e123a047c0650042019c01c8199067e276445d89670346123a032c067228200e605b852b0043008402e8aed016a0086036805d00ce0cfc1e280ed04363f74335843f020a152c2e5806500721da41c186b90122023c831802109dd03b602e80ed016f018410c4021878e019c10d805d067e0f8c131802101f602dc11c819081f70f1c033821b04c6008402e833f07c601840af80b78d521a3c32f80c701f602da0afc239216e007445c41478b6206c2088c1090319043e4ec8ed312e903de07b8319128e08fc4ae40f99242004c4af4067873e019a07bc3b708262af425d8acc80cf017403340b580c22822033c0671412018457640938222275a033c05d00cd01be38c8a0b1e4e228c4f586470e0e0722033c06f02be1dcc0378061016a0974161809313560dfc033409380da02d4049806f00c203b65178e6d14f901be500806f01da02d41f1806b042e065c505859b1ff2275423389ea80d701ac4ea40ed81ee01be3b9877f016a03b403680931402248407c885d10be224c75689d512e205b42cd8ed31e763a2c214806f140a1c044f58fd302e1024e1e1833b07c6085c7ec819707623fdc0878ff9004242d43eb81470126091429c8f35055502d61f480b481f700f400e40f9a24642fc264855912dd03b65008921140a26f40bc89d4816b017405a80c7031d02d605a80ed01f201e44b689d3123a03ec50140f980c205bc07c40ed8ee602d4076806107c626ac4af8aeb070a0c8489340ed81da280207bca01141227544de8e831415031606289fe816b017407b8061031228bc5768a7d0e4a065c47888f507c63f643d380b50a9e15844238428832342dc11140f783120f8c4de8a01124222fc45e8fd90786044c0a389f90ac212cc07b418f8b4a01840fd418980ba06240308a7d1cda) (q (ReplayFast.packedGroup 6 0x357c30280330f361ffc159403383f6357c0088bcb1c3100c60018d6303f6357c1bc80c1006205e4113803f1aba00cc6b086c10c46023c1be81fb1abe199c11a8605002218fc43988571c321c0c42884a311ad023e0fd8d5f1ac60de404786ed016d023e05380578c0a118c2cc80359f7e21e2019c1fb018200c411386d90006358c01f8d5d03f6357c01880c1044e1814019803505f6312a01ac03505ee34e2019c003007e35741bc803102f2029c0fd80c1044e357c02e86cb016e00cc22e84650276356462590610fe21e8c02b808f1975015e210843917660a1489f403380ba000c0fd803106f205e401f8d5d1abe1b2c05b80330cce03041138d630c0a0044371812500ad00ce06082271abe009c0198bb31ab20b8c17b84391a7213d4137862509220b3c6254057814e00440c7403f83f60304018822706f205e40018d5f1ac6017437180f1014a1afc01f815d1ac204e402b415d814e199c3028011209e1fd43cd86890e6a057202bc0a70022015c6ac8033031f034408a82fb1896045c124414d837632ea02bc613086e0bbc11282a709ea2ecc24880271896045c068403f814a1afc1bc800303f6357c078803102f2029c06082270dc602dc02b813901a2009c0198bb31ab20a9c309803e82730de400181fb1abe03c401881790cce358c3028011024b1ec43cd8bcb0d11015e08a812502362ecc65d8c4b054e015c5f440a586f2000c0fd8d5f006205e40538667014a0ada078c6e308ba11940a640a59ac6181437187f10fea39543cd8687069e063a018c00303f6357c0088d6300ba0de4371825107f602940188d6101e2357409c82290f361ffc19581150246092665d81bb176508a63328d630c0a1b8c3438297031f11740a6c4631ab211cc05b413986f209441fd805301920e2465d84a30dce02dc09389bd12e2085449040f183f6357c332860500220924439885717961a12018c003006102961bc825107f6000c0fd8d5f0d8a3584018c30305fe355c1ba8d3880070de41b38359046e07ec37e86090006090c01880f1014a364412883fb04e61b1481f8dd30fbe1f6c1828e590ff2315c3e080530f2d02961bc824303f61bf41ac836700ba1b8c158822702722f5c0c78c57045205346e780a50d8609846e982f71b0908a600881bb1a15063e1ac83670452098417a8d84827307ec0c786fc81e30de40018243046e07ec37e835906ce1b8c0788da504a204e40bc418f84f208a209cc1fb0dfa0df411440f1806218240088273207e1f7c72c8139050603c40c780530f82315a141c05d0246342c0dd8bd6831f1824139903f0fbe3964018801100ba03c402983cf01a6342c6e5846306e6373a09cc60904e640fc3ef8e5900620454078805301a61f04685846318ae04e46e74003846e00441d2836706b208dc0fd86fd06f209941fd826702f209cc00182830cce1e3c304818f0e6a1a143678dcf0e821d2c05780e9028a342a141c60910f221f443387dd0b7a410462b900f17ad000e11b81fb0dfa0de413381790cce09941fd82730c12004422e83a50e6a000c07f423786b20d9c1bc828305420fec16982c51ba208dc6c842a186b20d9c02d83e51a150a0e1ac836706f2090c16b81fb1ba109ee13d836706b22dba13dcb4506ba2cf2121c18d048505265ba83611681000e43c887d10ce1f746ff8003056d04f60a4813d044d09de58e8b2b06b22c9a12ccb29164a0d6c5884243982e0d7460e41bb837608ba11fc1bf037a05620f7c4230c060e9a07ac0f503de32241b08c9083df0d7c3db41e983de07a20ccc199043908ee2868c6918e908764d980c91385086e5da8b9106d62f82032cd1700ca340206ac0330022182c28488290f620354029807180e22a6a0b3c16706a1082e1058c7f1af20da46b4420b841632c41b38ca084170d941b58de68403021c1e58df519520dac6b941fb8e92068a0f7c1ef1aea0d8c6ab41ef86d60d7c6e541e9992a31f41b08cac834f069c6bc8d5b06c631fa0d3c1a71b9e0d7c65841e79b7a35a40eac3611bcd069e1b0836b192d064e0c98a97096a24e20c9c4c9096224da0c0c49500e105d602e8193034e05d42538180834f42542588a8e83272bac84a8a928303017451480c9152d05d602e8a2501922a420aac0c913bd03865c68bb281af05ac193406f80a601ba064c37b03260ed4029889713a902ae897820080bf017c02d80fa80bf005435c805b002a0f2408283a100fa08e4071826304ee0c2c0f3805f0b06163c06b848103c6069c12c86f280bf041411c85c510b207bc29d85410a96091402f405987b606aa00ac239002a086c00883c301920cdc0708282802b005402e87848043179c22a81d4802b08e4273810500b2004411f823b05d205d40718313043a054c0558155002a0a840f780210ece1e0a0aac0590de60b7a055c05905d208e408284e7047e0c4c11d80ab03de0eb40ba821500221dac0998e0b0207133c06dc3d30206205202cc0590ef2016a02cc339020a139c11c90e304360f6c0aa815700b207a200ac4e70472005400d80db059a06040a985b1048507a62738105062608e4176820b04f607ec25c41e781b6079c883405980b207a2176c4e702aa036c1764313808600f40a942ed87b60d12121c0991cb907ee30d8243047501360fd804c85870b0c816402180420132175d1110099) (ReplayFast.packedGroup 6 0x2c43c1874b000e06c412c40078bc21f8c0c683fb0bba02f412d905b057609540428123024e001a058c76b0749002e05f80b1110207d41338147001602b483240b182de0d2c3c780b101cd04b602e851b025903be30986110c1e18542f0805d07ce1ba412082730f0a436409f80ef0ca60a9c0a78fb10dc60d540b281d30a7211d419a822d05f617da0a7c74b03621f8c19a800d00ba053c88182e704c9053e1f3805d0c2e03dc05b814f03760dec0eac1d51b79053e02e822d0e5903be09f86110482184c1f3805d21b21d2c0d886e90f0a01b4139860f0c2a178432f80bf0ace09843f180ef03d6053c0d7806483d70f9c05f814380ba07ac0a1414f812e3b5c0a781fd08ea0bc416580fa84e7184430a85e1027e09843f1825307ce1ba4138c05d07d5094e1f3805b00ba057c07d80bf028708b4032413f87ce0a941c740ef801a002413280ef05ce050c09f408f80ba271c0478e7f1389090612983e700b609c4120818304dd09c61f3839284df184430a85e104c30d4c37142418dd20f9c30986110c2a178402e81a3080a146c12087e30cbe089412cc22f00c9094e1f38e0a84831ba47f941f987c2074a062caeb098203140298a9903f228720c9c22d18dd02360468053032508f61b3835d045108e611c836906b6369211ccc9106ba3222118c231185e0d6c61b423186d20d8c61541419b6e323c1b18da2820301740a08100817702ec71f422186020c1423a41eb837206ec0e7c05d016a408450080f909960ebc23441bb80ba04320dcc05d00a604320c3c2c1143d061650f8141892a2a8a09cc9bd01922782021c043124504de0098053143e012c160412b97c60c3a089ca3b00a6271a087c0090b95035635a8113093902fe0378530811f04e451d408b8f9e13145444089808624fa042c043125501c6021893f00a6248a025c04b0a420eec50f404b8a4229aa021c93500861d4c038804b0026143c483810f039604aa038cee31269012e7ef890e808701743a98079123900964ad8221064601c40bf40238046012c27f8f690b0e140c28285410afa017414786f3002209a40fd81b908fe10e41aa8187004a0a2471b822f04b10096021850509fe008c025828f030e140c1aa8f6904d2161c2be81fb08fe10e414081b905d6004402e8621047215042998025039e08b438981f7030a087c3c285bf16f500960218023051e098c012826903f60a042c384ff1ed215f40dc86f304ba004402e845d045e2cc458f8b330d9a17fc31281ba8087141427f802300960a3c02181870a060d541358b1516ba0d8c3a38b628087008c27f8f69051e09a42c3857d05d6004402e8786807f10c41e4830c8047010c06a8287028200f401182d9058e00fc0478241047a2bf41b48b0e804708e40218141007a14f429986e10882098c042802503f608c402e8011050e162c2c385050a82094c0448023017e022c1b981eb0459022e02e81fb011502162c585870a0a021409b80bf0045094e008822f0115092608090cb02fd062614f838e828314cc29e844708860a1c06a80430842092413180250cd207ec00885030a0a0e941aa8735028206140c4866703e5092630a854104a60b842bd86551c6e05c41248e0b011d09260b883428483023c58c836916f908f633c82d5011e2c541b48b6283132bf458783631609061658c8b7d06c62daa0a0cb79162e0d8c5b440d58a7a14cc799844705ba09aa045cb0116662cbc23280d4808714f4299804305e6111a021c0430a7a14cc3708441028243ec1344043847213fc282853d0a66092411e80431d620b9416182db0c2a111c04582410136008c0c280b1004a0624214805a83130d241648188847b092411e84dd09be08e42c385030a7a15f42998481058e0af401e844703921a2c096c12d0f0d035627f8b01165e2cd458880a701a909262c3857d04d207ec240424393ba24741918aea847b161c29e857d0a6611e423d844308820afc138418d8486063460c42379416004c57742299aaa2cf400141ff80ca09dc11b81ff0005088e11189e5098a2462111c4bf096e245a046c223011a12d44fa4223811a24720cec4010c6e154c202870b08aa0692041ce8107b6020a010c5df0041018e0ce8062826304c4056404d847a01320efc581044d06ee16483f0831f1dac168415d82e217c2065c0cb1519046e4f984af13d102460488c2718a2046c6d4411f823e33dc624811d174d04ae09589148243001c5c38121179105366188bd91bae10946ea413b844611f209cc0131385049605281de821b2784078c0131545029600c805a811f2c1c3cf8b7080ef1204322858500ed0136315810c807f0a7418d4033845a332a018c93900262452015c05d0375000e015805b00060fa465d402b8006358c02e83790dc607ec6af86050062090c132826707f605e401986bf0d9e1b1436680b71ac235740158d59007e2ecc016804d0ff61fdc72a88670b7a312c09a86d50922117420c404d8d9a35740158d59176600b413f86c51ac200441bc8cbb028a08bc0cf804d0612312c2de811d20d9013600882ab063e01344e1403f80220b8c0a6403386f200c4121826702f209941fd86e30006358c0fd8d5f0c0a004402e8033070e09fc5d9803f065604540a6403f8cce1fdc3fc886710ae16f434383ab189500ce1bc826702f209941fd8d6303f6))) (q (ReplayFast.packedGroup 6 0x65c1074023804605cc013402382e2017401190c5004e059c011829f051a0974092826b04d2098c370817100ba1e0c3c287470e961d0437386d31d3a0d4c1a885ef003600d47b681f90ac2073429a8e5d2226116c24e807f0796021c116806f0173014c03c80c702f60394534406f81de01bc64e8ddd1baa14240bf407f82660fb4102818f01de053201ac0d10069018603f80c91279008e06987670ec61b4c03685c3024a0a7c12e802704d609a40fd82630dc205c402e878700c21d2c01180e707c210bc0b38e9d08fa02e471b803481cf0014069862b004e170c369806100461d8c1f083b881a701b42e1802702e2001402e803f2212030c33880d307c20ee42f48353004d034e01f8171024a009c14f825d04d609a413186e1000a01b40618e9d06a60f842f486571c6e0f2401a40c384ae1da201fc1710161009e0b88027074900d60fd805d0456382c0ac80d30816032403f4027824a00d40239135051a097400280c302d609ac13482630dc205c402e8027007e1b4c3b58e0b01a20f2c043822b1a19034609986bf1c16063c0688da717b230c46c985d91bb5034602e830f031604142058042807f1d1c0fd800900ba1e1470580d100a600fc069c22b19e234546038ce10816034a068c9e100eb017405a8971075e05b42914027824a00d40239135051a097400280c302d609ac13481fb04c61b840b8819f01a2039c01980ef13c240846df8d9f17a230ac6c78d830646009c02880750cce41ac81140ef86f62782073c05300ba025a069c667214d034601a816b02e21dac068813700f103460b889e102e21dac0c7837b01b5031e02980790266061a01ac171031200d2037c0c900ba056410a89b9137e26d42b1842680af048c0938be6807339fc008403581a6034409281fb03461d1c0bb82630f96199c13480c7014e1cd413586e102e2001402e87850d7e1b9c3698039051a18c4379865d00de108402b81f3006a378201cc37b014e07ec0bb8057006a13ec01c8d890c5237c2069c0d10192014c09281a3000a1dac06989bd0346098c3a3826b001200fa069c28d054503460b8805d021a04940d1874701a205c402e80d301b903960f080e5143638347178ef281cb12541ef40dd80ba2a8c4f08a1f0522040428b898e81a71dac55189e1143e3bfc55440358cce18141b18685006a329202bc0a71b8636f402b8dc081a309ac13481fb04c61b8406381770f96029c33382b90fe21fcc3fa88671caa1e8c72c879b01ba034c5c88ca71916009c091834f01a2327c22e846307de3282069c1fb02ee098c3e5866704d2031c053826b0dc208e4072835d171e09fc013812301a5039627d80270246034422e846308ca13f41f78cae81bb098c3e58269018e029c0fd817704d61b8444a802f01ba08e41b4835b17ae373413f812303421bcc03a828d00a2361206ec269018e00bc0fd817704c61f2c33380a704d61b8406e84fb1b5e378409180d108ba118c1f784fc81bb00bc053826b0dc20d8c6cf8dbb17a21bcc091825d01a7033c0298482818f08c4274400784f6001a05ec22b00c9028e249841e8143014c09680958202287a032c065047a332c1ac827b0005024e02e822b00d5011602e8053021a0612008c1dd13f90016309861100ba00141bc83e3071e0e4432887870e9606c4006c21700ba1e141fa8551001a0044019c155043d00b606489bc80232784064809d137a01f4490400d80ba014c0dc8a1f03022a8a002c6110c2a178413787e3000a00441f481fe800f05245b34005800e03bc30a86110bc209bc3f183fb0c26183c2fe805d20a21e143c3806d0e6a1d2c006825d0ca60014016823d00060d641088032805b00b43b08d6c805b016c02e802d2206099c0bc80e501ba11740c880090cce1a2443c887d10ce1f742de8037189a024c27a846f02c2011400f4093805a017423c80b708a602342654037806e0252016c05d09ee03dc0f3400580b609742f087e302d6017408a8005005a025401b87df1cb21d84049817904ce063423280d300a6025e09b8aa281271d841fd82b10126077a04acde106c236ea049c0370fb21f84433879b0b7a03fc22f8093026a0752049cc5b06c23152016c11504ba17843f183fb00ba359c6b6802d02f2077c1578667010a410c6268135016e04241454085810a08a2016c22907f6099c0c6802d010b014c810402d9ada045412e802d012a060c2838869104e1ff2016cd6d05560bf417f8c4d049635ba002c11504ba0fec11e8e0b00060dec0cf809506b20aac5dd8d7b1aee00b419287fb0fee1e8c4338075000a013c8308c4f05fa05e2006c05d000e1e1c07786150c22178413787e307f6177432f80bf080a060c05e824904b60aec0a1805d012e01a412a81130126125410e400781de185430885e104de1f8c1fd86130c1e177c2ee80090dce1b4c0ec865102e202fc003801704b60aec02d800d014209540b080a3010a05a40cc400d817e0584007800d0749028e05f805d01460954042822b00c9021602e80c6801b0b7c3a5876b0e82002c2e283ed03060c4475081070a6e21da005c3cb010e14a2003c171000e002c44081f50ac21a0c1d2400b817e0e942f087e307f61774004874b001606c405e800d04b606ac15d830704aa0662005c05d014605640a981050455001e2ee85e10fc605c405f805d0016) (q (ReplayFast.packedGroup 6 0xf8474e81670bd217bc00d85930cae167c2b3842f1e2a116c14c83c90459001e006816700ba05c43c286bb00460d0c3c3874b00da0034092910920a2000c00282b5054a001c154862b0cae397c3b186a1001619bc31b800f03be0c1414d817100ba1e1c09283430046000c00282b5054a002c00686a10f0a1d8c72f86bb0e9601b48849051000e19bc31586570c6e003c0ef830500ba0e4474e83e108c2167a007c05d0f0e44243c2806d0e9641442c9844d02c6038c2378471001e07dc1f0820d0722087c0db808d0372105410c89fd0486383442d81ad090e27e2007c05d045a0314050808d13fa064c3f78d20801b05c402d800502e2000c007805d0f0a04fc006838f052a00841e4801e80430014007805d02e21e140058009086100360018171001a01741168023001608ec0b5800f0f0a001400484d908620e3c14a801f075a01840598053064600ca00fc00900ba11d401d830c801f05c4058801f001a002c0118171001d007e37486dd0da61b9c006801f0016000c0118171000a0174058878302661d2c3a080430042192c1c740218b8a00240d2805b0012097c11380730cee04ac0578fe9015a008407a8129034d00860708b8d17ae0dac5c7400d82e2000c1c8817100ba008482887850686000c0118005001a06fc0de81c303660e3c15280270cae42e4316874d03be08840a84027800605c4010805d0f0e00341c782a5036606f43a5800b0012009c01a909302fa06c431b843705260202013c05d0f0a014c064807d137900360b8805d00421e1c005851700060de4006402182e202c40018171072205c4001800b0dce1ba402e8783004201140df823f037a01040ab80f70012009c01a40458a2e00de07b803593c2011454f402b82e2000c32a838e80430e440048306803f002c001802302e201742818ea90f061e143a587410dce1b4c37486ff0a72151c1c7829505521954010801e804f05f4088402187220e3c02d80210796021c1c881e9037a13e2010c00907da08540ae806302c2075c86f401f8722151c1bc805d001e04cc021818f1402007c0de81a704461314259871713cd007e09985470a8600247bf84f901aa047c0798209021627842c983d31cfe113440a89e913e6046c24c400f80ba0f2c043822d09f1002e0b887470749000e001800b0df2399a005c171074a000c74e800b0006059c884802302e20014004805d00b60d4c1f085e90df6003c3c290510cb20ee432b809904ea024c1e481da801f1dac0078133010e024c28b80b8801f059c077818f0f220f2c1f681028017000c0b391090e821d2c0118171000a008474e835106a60f840698517001e17a437d800b0cae104437386e90ed6082c00f80270266010c077802b0252086c0e3806a8057352c2528c8a804f0174075401f801e006c02e81d10a9a065411682f9092604cc074804301de0242005c0d30016007a003c0af000d00862e2807e803f38dc0e88435209206d2005c0e70ace034a003c0bb044d000e0118171000a068c3a487470e961d040c88007006a031c0ef80af003e1b9c369876b000600843718009017e002c0828307061e122c833402183be0fec37180091bfa19dc05f800b02660134021818f004217a4054819d03760c740474021801600240d28631061e081403240038346007c3b586d30dce1d0401187470322001c3a580350e92031c0ef80af0dc605c4002800900ba195432580211bfa19dc0d286ff0a8e1c5c013823d00060dec1ac8089011635e2013c6e307f6002c099804d008601940158205024204740948c588043007c32a81a30ed61d1c01a80230e92031c0ef812502e2038c02a86bf00ca045412e83fb004202f409980ab06521fec3ee84cf006e0212010c21501a1007e0d1874100461d1c0c880070e9600d43a480c703be02bc1fd812502f21b8c0b88005001201743c28ea9004e097403780cd010607247fc8663004237f4098811500d2051400f859308b202dc07bc053005902de0ba9043016e31641b38c5c8043002431b802102c207d2041d0b90cae070431882aa80df00140b8802303461d1c3a58741024a00d43a480c703be009c0c88007015e1e3c3718009017a078c03786570c620aac13e812f027a020a037c1a30e82008c3a38191000e1d2c01a8749018e077c05780090f1e05c405e81e300ba1e1437188810306039c341842f0eca0792013c0070dc601bc01380cd0179031e00281710046068c3a3874b024a1ba406380070dc6017405e8027044a08bc03240278cbe01bc0738026818f1ba40d1812500461d1c3718007000a031c0cb815f00df196432f80e700dd031e0d187470046094a01ac17100b6008c0d1874702e2017401a87850dce094413386e302d6031c00483cb02660c04077809100860c1c03a84ce818f001c0268133018d0136077818f0a5100d60d1874700461d043a58171000a00243b580350077097c0d440359d520134128800703221b8c3b480352162142c33a824f01ce164c0b0801f040e080c7fc820e806b3aa400381910dc600240d2862f0c6203dc01d82ab0cbe159c01a8fcc81ef0f2405ec05d0179039e2b3855f0305034e02e822f00d5034600383cb018d0336004878f0199031e0058087047a000c1ac8d7480ff01741168b37163a0d9c595406f8bd23f343f18190806b06bc03240278336) (ReplayFast.packedGroup 6 0xd180010026000a000c37b00ba0fcc00c80230ed60014001800d014a03ec000400381ee004400c8377002a00644c7801900ba2a8c00c801100061d1c005851702d604da001c76b000d000600c800f13c20004007802c8003000c02e82370006006400082b1001e00240e580b480130b444e789e3069a007c73440038ed60294000826300321d043a380090722000c02e83c903ca030c23a86e30a720122001c0a50002098c3a380090032000c1c8800f002202ac18287671c2e0bfc1a8801d055a14a41d789c080131dac00780a50002099c00c800900260dec01281ce802700640dd400f8032017402980f1003201740078053095a12a40768016801f014c00d400b80a60252003c05300321d1c0074001801600040038013003700643a3801b001f00840b5817b0a2e003a00dc0190e8e01743b58a6b009602cc0b580dc8027006402e80f0800f006400589e08003002c00080c1003200441bb80130b3a001c24681f0802b0a4400d400b8002002c052826900321d1c02e912f002a08bc1c880d701a5008e029801900450056897805300320054011c2d100a6036a00ac019014a03dc1c880df225e1d24001876b021e05145de84ca8017000405280090016008c00a80f7042a037c07e40238192014c4de837b00a600643b581ce800300040058022804b065c08282151d0201640a8400b8032014c05a81cb1415000601180010e92029411383dd00a6006403a876b0192014c4de80a500320024006800b042a03f401e8047048a3bb2011c0010032017404b8010804301e409980870582113c50a401b81da285200bc019131d000600c8001000a1d0c008c01913c10016029897113aa006402980ab00a60174500855900cd00060b587470a2e004400c874702d6145c01a805300ba280400c8001000a1dac3a3816b0a2e00d402982d10eb1003e02e817f14d22a6c09980e4800b1d1c0b58517003200d40b5800f02f6017400c8785019200144e989b500fa0032002c0c902d6003c0bd83af137a00640b5800f02f603bc0028215039d001600c816b001e05ec019805d0f0a1d1c00180151e3e059c002400f8e8e145c008400582d632ac3668db306c63682000c74702d6003c28b80050e92029411380190e821d2c0018c0f1a6a33ec017836306d2342468a800100363492007c0050e9200643a38d3506d20e4468a400582d6001400780190e921d1c1c88176801f05ac3a4874702ee1cbc0a0801900ba07140078123002e08b4018807100a61dac006891c802f085401040158032008a002c749014a089c0028c291b1a08d40538015002e0082011c76b001500863a3816b0a2e008a00bc7490e8e36dc1b48dad038a2f3c0cf802f042a005c6d8874702d6145c1b48019006e014c0c781ce802f0d44102817302b6314c12e8117009e1a74458878c802b1d243a38db706d200ac6d640058e92029411380190e821d2c3a3800300ba009c00b8025045e08ac0b5802121f2017c002801480430454017816b0806014c8978d951bde37a405380cf0f5a1ea472a8867209e37b402f8f691bbe07bc23b8de502960082012c16b0e8e145c01286f31cba159c04d81f8804b1d1c0b58517003200d43a3816b0a2e1d2402e80530192004478d8369079e26f46fc8215040a03e408c8c5e80230064008401b8a12004200bc749014a089c013802f02d600a401581730e8e05ac28d8379014a44243a4822700321d2c02e828906a20d4c0b38017003617a437d8025006e014c00880391cfe280201cc3ad05a219bc1864037803200d2012c74702d6146c05280190e921d043a5805d027601dc26f84e1004a08b40bd8243001a0432014c0a50e921d043a58747000600ac000c6f305120a7412e9109033e145c72e8f6902ce10840008b571b3a2f1c6be8d9b0b26048c300846d049a1b446cc400188ba029c0008afb0b2611b402b87e7048e1b445f64001824611ac000402782d600643a48747000630fc61e8369186a05cc12e829d05122e0c60f802900a208cc3f287e910461e940138c3b0056067c28b826d00f500ae00c8390804f11dc5c181c5053a0e32011c019006d00865ef8bef06d22e52007cbef172a0d8c5ea400d8b8e03e41bd81f7043e00340658557013900362e381f7043e1e1c1bd8567001a003c00885972249003e3a38682801b171c07c800d075e02d2006c32300a60f5c1d1881b00223a7c20083be801701743c283c900ba1e1c3a3800b0a2e05ac1d680f70165002e1388036800f001c0f0852e800f027c4db40058792030a001c171000600340028007001607b40b381a30ed60fb41e5400b800e001437486d30dce0034005800302e2068c3b5838f0722059c14a83ed001e0c3200fc80f0729003e09c805b04ce068c0298079006a12b4076898f047e145a003c0050da60034010801f0042003c0038005001a000c0b8805d0f061d2c3a083e1221217141c7839102ce0d4c1a8864b0426083437d8017014606da010c00f000a0034005800306f205c402e83ad03da3a740d185170ed604cc500813300722782007c0050dd21b4c373800d0016000c0118171071e0aa4007803f0795003e007801f80da030a007c05d045a018474e80d9010e08040948ba2800f00ac002c00d000605c4002805d0f0a41443c3806d0e9604948848007018619c41a981ed06a2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22538 : (runProg 6 (evenMask 217) (s22538,get4 s22538 0) p22538).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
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
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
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
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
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
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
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
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1664 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1666 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1667 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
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
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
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
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2200 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2211 := (m.upC 42 0 [43, 46] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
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
  have Z2236 := (m.upC 42 1 [46, 58] (by decide))
  have Z2237 := (m.upC 42 1 [46, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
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
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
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
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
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
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3962 := (m.poolC true [59] [16, 32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4541 := (m.poolC true [28, 59] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [28, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4575 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4609 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4611 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4697 := (m.poolC true [47, 59] [16] 0 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4725 := (m.poolC true [59, 62] [16] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5953 := (m.poolC false [3, 5] [40] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6037 := (m.poolC false [5, 15] [40] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6073 := (m.poolC false [5, 33] [40] 0 0 (by decide))
  have Z6077 := (m.poolC false [5, 39] [40] 0 0 (by decide))
  have Z6085 := (m.poolC false [5, 53] [40] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6265 := (m.poolC false [15, 33] [40] 0 0 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 27] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 27, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 30, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 30, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [30, 39, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [30, 51, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  intro h16 h26 h27 h30 h60 h64 h78 h87 h90 h91 h93 h94 h124 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u23 := (R u87 Z1148 87)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s22538 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3566,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z750,(R (R (R Z5184 u60 60) u78 78) u124 124),Z750,Z750⟩,⟨Z1768,(R Z6918 u16 16),Z1768,Z1768⟩,(R u49 Z2524 49)⟩,⟨⟨Z172,Z3817,Z172,Z172⟩,⟨Z1007,(R Z5748 u93 93),Z1007,Z1007⟩,⟨Z1994,Z7200,Z1994,Z1994⟩,Z2754⟩,⟨⟨Z331,(R (R Z4726 u60 60) u124 124),Z331,Z331⟩,⟨(R u87 Z1188 87),(R Z6038 u16 16),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z7343 u16 16),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,Z2946⟩,⟨⟨(R (R Z506 u78 78) u90 90),Z4965,(R (R Z506 u78 78) u90 90),(R (R Z506 u78 78) u90 90)⟩,⟨(R u27 Z1418 27),Z6725,(R u27 Z1418 27),(R u27 Z1418 27)⟩,⟨(R u109 Z2316 109),Z7507,(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R u128 (R Z3312 u124 124) 128)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3632,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z820,Z5276,Z820,Z820⟩,⟨Z1837,Z6959,Z1837,Z1837⟩,(R u113 Z2558 113)⟩,⟨⟨Z190,Z3881,Z190,Z190⟩,⟨Z1031,Z5778,Z1031,Z1031⟩,⟨Z2049,Z7251,Z2049,Z2049⟩,Z2787⟩,⟨⟨Z363,(R (R (R Z4765 u60 60) u78 78) u124 124),Z363,Z363⟩,⟨Z1220,(R Z6242 u16 16),Z1220,Z1220⟩,⟨(R u43 Z2212 43),(R Z7377 u16 16),(R u43 Z2212 43),(R u43 Z2212 43)⟩,Z3105⟩,⟨⟨Z579,Z5036,Z579,Z579⟩,⟨(R u94 (R (R (R Z1566 u78 78) u90 90) u93 93) 94),(R Z6769 u16 16),(R u94 (R (R (R Z1566 u78 78) u90 90) u93 93) 94),(R u94 (R (R (R Z1566 u78 78) u90 90) u93 93) 94)⟩,⟨(R u45 Z2335 45),Z7635,(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3352⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3688,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z883,Z5391,Z883,Z883⟩,⟨Z1884,(R Z7053 u16 16),Z1884,Z1884⟩,Z2651⟩,⟨⟨Z247,(R Z4188 u78 78),Z247,Z247⟩,⟨(R Z1093 u93 93),(R (R Z5814 u60 60) u124 124),(R Z1093 u93 93),(R Z1093 u93 93)⟩,⟨Z2065,(R Z7300 u16 16),Z2065,Z2065⟩,Z2841⟩,⟨⟨Z392,Z4868,Z392,Z392⟩,⟨Z1243,Z6312,Z1243,Z1243⟩,⟨(R u107 Z2234 107),Z7412,(R u107 Z2234 107),(R u107 Z2234 107)⟩,(R u128 (R u94 Z3188 94) 128)⟩,⟨⟨Z606,(R (R Z5077 u78 78) u93 93),Z606,Z606⟩,⟨(R u27 Z1591 27),Z6800,(R u27 Z1591 27),(R u27 Z1591 27)⟩,⟨(R u109 (R u107 Z2419 107) 109),Z7694,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3439⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3762,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z991,Z5502,Z991,Z991⟩,⟨Z1956,(R Z7173 u16 16),Z1956,Z1956⟩,(R Z2680 u124 124)⟩,⟨⟨Z286,(R (R Z4609 u60 60) u124 124),Z286,Z286⟩,⟨(R u94 Z1132 94),(R (R Z5851 u60 60) u124 124),(R u94 Z1132 94),(R u94 Z1132 94)⟩,⟨Z2088,(R Z7322 u16 16),Z2088,Z2088⟩,(R u128 Z2880 128)⟩,⟨⟨(R u65 Z437 65),(R (R Z4898 u60 60) u124 124),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u26 Z1316 26),Z6466,(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨(R u107 Z2272 107),Z7441,(R u107 Z2272 107),(R u107 Z2272 107)⟩,(R u128 Z3239 128)⟩,⟨⟨(R u45 Z628 45),(R (R (R Z5154 u60 60) u78 78) u124 124),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨(R u94 Z1662 94),Z6846,(R u94 Z1662 94),(R u94 Z1662 94)⟩,⟨(R u113 Z2508 113),Z7752,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3496⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3575,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z764,(R (R (R Z5190 u60 60) u78 78) u124 124),Z764,Z764⟩,⟨Z1774,(R Z6925 u16 16),Z1774,Z1774⟩,(R u49 Z2529 49)⟩,⟨⟨Z176,Z3854,Z176,Z176⟩,⟨Z1017,Z5754,Z1017,Z1017⟩,⟨Z2018,Z7227,Z2018,Z2018⟩,Z2759⟩,⟨⟨(R u87 Z336 87),Z4745,(R u87 Z336 87),(R u87 Z336 87)⟩,⟨(R u87 Z1193 87),Z6073,(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z2175,(R Z7349 u16 16),Z2175,Z2175⟩,(R u26 Z2966 26)⟩,⟨⟨(R (R Z511 u78 78) u90 90),(R Z5006 u93 93),(R (R Z511 u78 78) u90 90),(R (R Z511 u78 78) u90 90)⟩,⟨(R u26 Z1425 26),Z6742,(R u26 Z1425 26),(R u26 Z1425 26)⟩,⟨(R u109 Z2323 109),Z7529,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3317⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3641,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z824 u78 78),Z5293,(R Z824 u78 78),(R Z824 u78 78)⟩,⟨Z1856,Z6978,Z1856,Z1856⟩,(R u49 Z2588 49)⟩,⟨⟨(R u1 Z206 1),Z3885,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1035,(R (R Z5787 u60 60) u124 124),Z1035,Z1035⟩,⟨Z2053,Z7266,Z2053,Z2053⟩,Z2804⟩,⟨⟨Z372,Z4793,Z372,Z372⟩,⟨(R Z1224 u23 23),(R Z6254 u16 16),(R Z1224 u23 23),(R Z1224 u23 23)⟩,⟨(R u43 Z2218 43),(R Z7384 u16 16),(R u43 Z2218 43),(R u43 Z2218 43)⟩,(R u109 Z3134 109)⟩,⟨⟨Z589,Z5046,Z589,Z589⟩,⟨(R u94 (R (R (R Z1570 u78 78) u90 90) u93 93) 94),(R Z6774 u16 16),(R u94 (R (R (R Z1570 u78 78) u90 90) u93 93) 94),(R u94 (R (R (R Z1570 u78 78) u90 90) u93 93) 94)⟩,⟨(R u45 Z2339 45),Z7646,(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3372⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3713,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z925,(R (R Z5409 u60 60) u124 124),Z925,Z925⟩,⟨Z1888,(R Z7062 u16 16),Z1888,Z1888⟩,Z2660⟩,⟨⟨Z262,(R (R Z4302 u60 60) u124 124),Z262,Z262⟩,⟨Z1099,(R (R Z5820 u60 60) u124 124),Z1099,Z1099⟩,⟨Z2069,(R Z7304 u16 16),Z2069,Z2069⟩,Z2850⟩,⟨⟨Z396,Z4872,Z396,Z396⟩,⟨Z1253,Z6402,Z1253,Z1253⟩,⟨(R u107 Z2239 107),Z7423,(R u107 Z2239 107),(R u107 Z2239 107)⟩,(R u128 (R u94 Z3199 94) 128)⟩,⟨⟨Z610,(R (R (R Z5085 u60 60) u78 78) u124 124),Z610,Z610⟩,⟨(R u87 Z1618 87),Z6819,(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R Z2456 u64 64),Z7708,(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3455⟩⟩,⟨⟨⟨Z148,Z3767,Z148,Z148⟩,⟨Z995,(R Z5711 u93 93),Z995,Z995⟩,⟨Z1965,(R Z7177 u16 16),Z1965,Z1965⟩,(R u49 Z2694 49)⟩,⟨⟨(R Z295 u78 78),(R (R Z4664 u60 60) u124 124),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u94 Z1139 94),(R (R Z5861 u60 60) u124 124),(R u94 Z1139 94),(R u94 Z1139 94)⟩,⟨Z2093,(R Z7328 u16 16),Z2093,Z2093⟩,(R u128 Z2884 128)⟩,⟨⟨Z455,(R Z4911 u78 78),Z455,Z455⟩,⟨(R u26 Z1323 26),Z6506,(R u26 Z1323 26),(R u26 Z1323 26)⟩,⟨(R u45 Z2299 45),Z7447,(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3263⟩,⟨⟨(R (R Z665 u78 78) u93 93),(R Z5159 u78 78),(R (R Z665 u78 78) u93 93),(R (R Z665 u78 78) u93 93)⟩,⟨(R u128 (R u94 Z1667 94) 128),Z6871,(R u128 (R u94 Z1667 94) 128),(R u128 (R u94 Z1667 94) 128)⟩,⟨(R u113 Z2512 113),Z7759,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3505⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3595,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z775,(R (R Z5205 u60 60) u124 124),Z775,Z775⟩,⟨Z1781,(R Z6930 u16 16),Z1781,Z1781⟩,(R u113 Z2550 113)⟩,⟨⟨Z180,Z3873,Z180,Z180⟩,⟨Z1021,Z5763,Z1021,Z1021⟩,⟨Z2032,Z7236,Z2032,Z2032⟩,Z2776⟩,⟨⟨Z344,(R Z4752 u78 78),Z344,Z344⟩,⟨(R u87 Z1198 87),(R Z6170 u16 16),(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨Z2201,(R Z7356 u16 16),Z2201,Z2201⟩,(R (R Z2995 u90 90) u124 124)⟩,⟨⟨(R u43 (R u27 Z522 27) 43),Z5020,(R u43 (R u27 Z522 27) 43),(R u43 (R u27 Z522 27) 43)⟩,⟨(R (R (R Z1462 u90 90) u91 91) u124 124),Z6754,(R (R (R Z1462 u90 90) u91 91) u124 124),(R (R (R Z1462 u90 90) u91 91) u124 124)⟩,⟨(R u109 Z2327 109),Z7586,(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3321⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3672,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u49 (R u1 Z840 1) 49),(R (R Z5307 u60 60) u124 124),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1867,Z6993,Z1867,Z1867⟩,(R u113 Z2605 113)⟩,⟨⟨(R u65 Z226 65),(R (R Z4039 u60 60) u124 124),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1042,Z5792,Z1042,Z1042⟩,⟨Z2057,Z7281,Z2057,Z2057⟩,(R u87 Z2820 87)⟩,⟨⟨Z381,Z4812,Z381,Z381⟩,⟨(R u87 Z1229 87),(R Z6274 u16 16),(R u87 Z1229 87),(R u87 Z1229 87)⟩,⟨(R u43 Z2225 43),(R Z7390 u16 16),(R u43 Z2225 43),(R u43 Z2225 43)⟩,(R u109 Z3145 109)⟩,⟨⟨Z593,(R (R Z5055 u60 60) u124 124),Z593,Z593⟩,⟨Z1575,Z6781,Z1575,Z1575⟩,⟨(R u109 Z2360 109),Z7663,(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3380⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3733,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z933 u90 90),(R Z5459 u93 93),(R Z933 u90 90),(R Z933 u90 90)⟩,⟨(R u45 Z1904 45),Z7108,(R u45 Z1904 45),(R u45 Z1904 45)⟩,Z2667⟩,⟨⟨Z270,(R (R (R Z4542 u60 60) u93 93) u124 124),Z270,Z270⟩,⟨Z1107,(R (R Z5832 u60 60) u124 124),Z1107,Z1107⟩,⟨Z2078,(R Z7309 u16 16),Z2078,Z2078⟩,Z2859⟩,⟨⟨Z400,Z4879,Z400,Z400⟩,⟨(R (R (R Z1301 u90 90) u91 91) u93 93),Z6426,(R (R (R Z1301 u90 90) u91 91) u93 93),(R (R (R Z1301 u90 90) u91 91) u93 93)⟩,⟨(R u43 Z2243 43),Z7430,(R u43 Z2243 43),(R u43 Z2243 43)⟩,(R u94 Z3204 94)⟩,⟨⟨Z614,(R (R Z5140 u78 78) u93 93),Z614,Z614⟩,⟨(R (R Z1647 u30 30) u64 64),Z6829,(R (R Z1647 u30 30) u64 64),(R (R Z1647 u30 30) u64 64)⟩,⟨(R (R Z2460 u16 16) u64 64),Z7728,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3462⟩⟩,⟨⟨⟨Z160,Z3793,Z160,Z160⟩,⟨Z999,(R Z5723 u93 93),Z999,Z999⟩,⟨Z1976,(R Z7183 u16 16),Z1976,Z1976⟩,(R u113 Z2719 113)⟩,⟨⟨(R Z299 u78 78),(R (R Z4698 u60 60) u124 124),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R u87 Z1178 87),(R (R Z5869 u60 60) u124 124),(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z2098,(R Z7333 u16 16),Z2098,Z2098⟩,Z2893⟩,⟨⟨Z466,(R (R (R Z4918 u60 60) u78 78) u124 124),Z466,Z466⟩,⟨(R u27 Z1361 27),Z6554,(R u27 Z1361 27),(R u27 Z1361 27)⟩,⟨(R u45 Z2307 45),Z7451,(R u45 Z2307 45),(R u45 Z2307 45)⟩,(R u128 Z3298 128)⟩,⟨⟨(R (R Z695 u16 16) u30 30),(R (R (R Z5169 u60 60) u78 78) u124 124),(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z6891,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2516 113),Z7766,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3521⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3616,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z810,(R Z5267 u93 93),Z810,Z810⟩,⟨(R u43 Z1793 43),Z6936,(R u43 Z1793 43),(R u43 Z1793 43)⟩,(R u113 Z2554 113)⟩,⟨⟨Z186,Z3877,Z186,Z186⟩,⟨Z1027,Z5770,Z1027,Z1027⟩,⟨Z2044,Z7244,Z2044,Z2044⟩,Z2782⟩,⟨⟨Z356,(R Z4760 u78 78),Z356,Z356⟩,⟨Z1216,Z6218,Z1216,Z1216⟩,⟨Z2205,(R Z7372 u16 16),Z2205,Z2205⟩,(R u43 (R u27 Z3018 27) 43)⟩,⟨⟨(R u107 Z547 107),Z5028,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R Z1489 u30 30),(R Z6764 u16 16),(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u45 Z2331 45),Z7619,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3327⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3680,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R (R Z5370 u60 60) u93 93) u124 124),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1876,Z7009,Z1876,Z1876⟩,Z2628⟩,⟨⟨(R u65 Z233 65),(R Z4126 u78 78),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1067,(R (R Z5799 u60 60) u124 124),Z1067,Z1067⟩,⟨Z2061,(R Z7295 u16 16),Z2061,Z2061⟩,(R u87 Z2831 87)⟩,⟨⟨Z388,Z4863,Z388,Z388⟩,⟨(R u87 Z1237 87),Z6298,(R u87 Z1237 87),(R u87 Z1237 87)⟩,⟨(R u107 Z2229 107),Z7400,(R u107 Z2229 107),(R u107 Z2229 107)⟩,(R (R Z3180 u30 30) u64 64)⟩,⟨⟨Z599,(R Z5068 u78 78),Z599,Z599⟩,⟨Z1582,Z6788,Z1582,Z1582⟩,⟨(R u45 (R u43 Z2393 43) 45),Z7689,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3432⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3756,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u87 Z968 87),Z5475,(R u87 Z968 87),(R u87 Z968 87)⟩,⟨(R u109 Z1930 109),Z7131,(R u109 Z1930 109),(R u109 Z1930 109)⟩,(R Z2676 u124 124)⟩,⟨⟨Z276,(R (R Z4578 u60 60) u124 124),Z276,Z276⟩,⟨(R u94 Z1123 94),Z5843,(R u94 Z1123 94),(R u94 Z1123 94)⟩,⟨Z2084,(R Z7316 u16 16),Z2084,Z2084⟩,(R u128 Z2875 128)⟩,⟨⟨Z405,(R (R Z4886 u60 60) u124 124),Z405,Z405⟩,⟨(R u26 Z1309 26),Z6438,(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨(R u43 Z2249 43),Z7437,(R u43 Z2249 43),(R u43 Z2249 43)⟩,(R Z3235 u64 64)⟩,⟨⟨Z618,(R (R Z5147 u78 78) u93 93),Z618,Z618⟩,⟨(R (R (R Z1651 u16 16) u30 30) u64 64),Z6840,(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z1651 u16 16) u30 30) u64 64)⟩,⟨(R u49 Z2495 49),Z7744,(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3488⟩⟩,⟨⟨⟨Z164,Z3810,Z164,Z164⟩,⟨Z1003,(R Z5736 u93 93),Z1003,Z1003⟩,⟨Z1990,Z7191,Z1990,Z1990⟩,Z2734⟩,⟨⟨Z318,(R (R Z4712 u60 60) u124 124),Z318,Z318⟩,⟨(R u87 Z1183 87),Z5978,(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z7338 u16 16),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,(R u113 Z2928 113)⟩,⟨⟨(R u26 Z476 26),Z4944,(R u26 Z476 26),(R u26 Z476 26)⟩,⟨Z1413,Z6646,Z1413,Z1413⟩,⟨(R u45 Z2311 45),Z7477,(R u45 Z2311 45),(R u45 Z2311 45)⟩,(R u128 Z3305 128)⟩,⟨⟨(R Z746 u16 16),(R (R (R Z5175 u60 60) u78 78) u124 124),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1742,Z6907,Z1742,Z1742⟩,⟨(R u113 Z2520 113),Z7813,(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3569,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z753,(R Z5186 u78 78),Z753,Z753⟩,⟨Z1770,(R Z6919 u16 16),Z1770,Z1770⟩,(R u49 Z2525 49)⟩,⟨⟨Z173,Z3818,Z173,Z173⟩,⟨Z1008,(R (R (R Z5750 u60 60) u93 93) u124 124),Z1008,Z1008⟩,⟨Z1995,Z7216,Z1995,Z1995⟩,Z2755⟩,⟨⟨(R u87 Z332 87),(R (R Z4728 u60 60) u124 124),(R u87 Z332 87),(R u87 Z332 87)⟩,⟨(R u87 Z1189 87),Z6050,(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z7345 u16 16),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,(R u26 Z2953 26)⟩,⟨⟨(R (R Z508 u78 78) u90 90),(R Z5002 u93 93),(R (R Z508 u78 78) u90 90),(R (R Z508 u78 78) u90 90)⟩,⟨(R u27 Z1419 27),Z6727,(R u27 Z1419 27),(R u27 Z1419 27)⟩,⟨(R u109 Z2317 109),Z7512,(R u109 Z2317 109),(R u109 Z2317 109)⟩,(R u128 (R Z3313 u124 124) 128)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3633,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z821,(R (R Z5282 u60 60) u124 124),Z821,Z821⟩,⟨Z1849,Z6961,Z1849,Z1849⟩,(R u49 Z2576 49)⟩,⟨⟨Z191,Z3882,Z191,Z191⟩,⟨Z1032,(R (R Z5780 u60 60) u124 124),Z1032,Z1032⟩,⟨Z2050,Z7253,Z2050,Z2050⟩,Z2789⟩,⟨⟨Z365,(R Z4767 u78 78),Z365,Z365⟩,⟨Z1221,(R Z6244 u16 16),Z1221,Z1221⟩,⟨(R u43 Z2213 43),(R Z7378 u16 16),(R u43 Z2213 43),(R u43 Z2213 43)⟩,(R u45 Z3108 45)⟩,⟨⟨(R Z586 u16 16),(R (R Z5039 u60 60) u124 124),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u94 (R (R Z1567 u90 90) u93 93) 94),(R Z6771 u16 16),(R u94 (R (R Z1567 u90 90) u93 93) 94),(R u94 (R (R Z1567 u90 90) u93 93) 94)⟩,⟨(R u45 Z2336 45),Z7639,(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3353⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3691,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z906,(R (R Z5394 u60 60) u124 124),Z906,Z906⟩,⟨Z1885,(R Z7054 u16 16),Z1885,Z1885⟩,(R Z2652 u60 60)⟩,⟨⟨Z249,(R (R Z4242 u60 60) u124 124),Z249,Z249⟩,⟨Z1095,(R (R Z5815 u60 60) u124 124),Z1095,Z1095⟩,⟨Z2066,(R Z7301 u16 16),Z2066,Z2066⟩,Z2843⟩,⟨⟨Z393,Z4869,Z393,Z393⟩,⟨Z1244,Z6342,Z1244,Z1244⟩,⟨(R u107 Z2236 107),Z7413,(R u107 Z2236 107),(R u107 Z2236 107)⟩,(R u94 Z3191 94)⟩,⟨⟨Z607,(R Z5078 u78 78),Z607,Z607⟩,⟨(R u87 Z1606 87),Z6801,(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R u109 (R u107 Z2420 107) 109),Z7695,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3451⟩⟩,⟨⟨⟨Z139,Z3763,Z139,Z139⟩,⟨Z992,(R (R Z5503 u60 60) u124 124),Z992,Z992⟩,⟨Z1959,(R Z7174 u16 16),Z1959,Z1959⟩,Z2681⟩,⟨⟨Z289,(R (R Z4611 u60 60) u124 124),Z289,Z289⟩,⟨(R u94 Z1135 94),(R (R Z5854 u60 60) u124 124),(R u94 Z1135 94),(R u94 Z1135 94)⟩,⟨Z2089,(R Z7325 u16 16),Z2089,Z2089⟩,(R u128 Z2881 128)⟩,⟨⟨(R u65 Z440 65),(R (R Z4901 u60 60) u124 124),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u26 Z1317 26),Z6486,(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨(R u107 Z2273 107),Z7442,(R u107 Z2273 107),(R u107 Z2273 107)⟩,(R u128 Z3242 128)⟩,⟨⟨(R u45 Z634 45),(R Z5156 u78 78),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R u128 (R u94 Z1664 94) 128),Z6863,(R u128 (R u94 Z1664 94) 128),(R u128 (R u94 Z1664 94) 128)⟩,⟨(R u113 Z2509 113),Z7754,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3498⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3579,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z772,(R (R (R Z5191 u60 60) u78 78) u124 124),Z772,Z772⟩,⟨Z1775,(R Z6926 u16 16),Z1775,Z1775⟩,(R u49 Z2530 49)⟩,⟨⟨Z177,Z3861,Z177,Z177⟩,⟨Z1018,Z5756,Z1018,Z1018⟩,⟨Z2020,Z7228,Z2020,Z2020⟩,Z2768⟩,⟨⟨(R u87 Z340 87),Z4747,(R u87 Z340 87),(R u87 Z340 87)⟩,⟨(R u87 Z1195 87),Z6077,(R u87 Z1195 87),(R u87 Z1195 87)⟩,⟨Z2177,(R Z7351 u16 16),Z2177,Z2177⟩,Z2978⟩,⟨⟨Z512,(R (R (R Z5009 u60 60) u93 93) u124 124),Z512,Z512⟩,⟨Z1456,(R Z6748 u16 16),Z1456,Z1456⟩,⟨(R u109 Z2324 109),Z7568,(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3318⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3653,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z826 u78 78),(R (R Z5295 u60 60) u124 124),(R Z826 u78 78),(R Z826 u78 78)⟩,⟨Z1858,Z6982,Z1858,Z1858⟩,(R u113 Z2602 113)⟩,⟨⟨(R u1 Z213 1),Z3886,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1036,Z5789,Z1036,Z1036⟩,⟨Z2054,Z7267,Z2054,Z2054⟩,(R Z2809 u23 23)⟩,⟨⟨(R Z377 u16 16),Z4798,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R Z1225 u23 23),(R Z6256 u16 16),(R Z1225 u23 23),(R Z1225 u23 23)⟩,⟨(R u43 Z2222 43),(R Z7386 u16 16),(R u43 Z2222 43),(R u43 Z2222 43)⟩,(R u109 Z3137 109)⟩,⟨⟨(R Z590 u16 16),(R (R Z5048 u60 60) u124 124),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u94 (R (R Z1571 u78 78) u90 90) 94),(R Z6775 u16 16),(R u94 (R (R Z1571 u78 78) u90 90) 94),(R u94 (R (R Z1571 u78 78) u90 90) 94)⟩,⟨(R u109 Z2356 109),Z7647,(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3373⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3719,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z930 u90 90),Z5410,(R Z930 u90 90),(R Z930 u90 90)⟩,⟨Z1889,Z7071,Z1889,Z1889⟩,Z2661⟩,⟨⟨Z263,Z4338,Z263,Z263⟩,⟨Z1101,(R (R Z5825 u60 60) u124 124),Z1101,Z1101⟩,⟨Z2072,(R Z7305 u16 16),Z2072,Z2072⟩,Z2852⟩,⟨⟨Z397,(R (R Z4873 u60 60) u124 124),Z397,Z397⟩,⟨Z1254,Z6406,Z1254,Z1254⟩,⟨(R u107 Z2240 107),Z7424,(R u107 Z2240 107),(R u107 Z2240 107)⟩,(R u128 (R u94 Z3200 94) 128)⟩,⟨⟨Z611,(R Z5086 u78 78),Z611,Z611⟩,⟨(R (R Z1621 u91 91) u93 93),Z6823,(R (R Z1621 u91 91) u93 93),(R (R Z1621 u91 91) u93 93)⟩,⟨(R Z2457 u16 16),Z7710,(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3456⟩⟩,⟨⟨⟨Z152,Z3769,Z152,Z152⟩,⟨Z996,(R (R (R Z5714 u60 60) u93 93) u124 124),Z996,Z996⟩,⟨Z1967,(R Z7178 u16 16),Z1967,Z1967⟩,(R u113 Z2708 113)⟩,⟨⟨Z296,(R (R Z4682 u60 60) u124 124),Z296,Z296⟩,⟨Z1140,(R (R Z5863 u60 60) u124 124),Z1140,Z1140⟩,⟨Z2094,(R Z7329 u16 16),Z2094,Z2094⟩,Z2885⟩,⟨⟨Z459,(R Z4913 u78 78),Z459,Z459⟩,⟨(R u26 Z1327 26),Z6518,(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨(R u45 Z2300 45),Z7448,(R u45 Z2300 45),(R u45 Z2300 45)⟩,(R u128 Z3292 128)⟩,⟨⟨(R (R Z692 u16 16) u30 30),(R (R (R Z5162 u60 60) u78 78) u124 124),(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨Z1668,Z6872,Z1668,Z1668⟩,⟨(R u113 Z2513 113),Z7761,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3506⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3613,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z776,(R (R Z5219 u60 60) u124 124),Z776,Z776⟩,⟨Z1782,Z6933,Z1782,Z1782⟩,(R u113 Z2551 113)⟩,⟨⟨Z181,Z3874,Z181,Z181⟩,⟨Z1022,Z5764,Z1022,Z1022⟩,⟨Z2035,Z7238,Z2035,Z2035⟩,Z2779⟩,⟨⟨(R u87 Z346 87),(R (R Z4757 u78 78) u93 93),(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R u87 Z1199 87),Z6182,(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨Z2202,(R Z7357 u16 16),Z2202,Z2202⟩,(R (R Z2996 u90 90) u124 124)⟩,⟨⟨(R u43 (R u27 Z531 27) 43),Z5023,(R u43 (R u27 Z531 27) 43),(R u43 (R u27 Z531 27) 43)⟩,⟨(R (R Z1465 u90 90) u124 124),Z6758,(R (R Z1465 u90 90) u124 124),(R (R Z1465 u90 90) u124 124)⟩,⟨(R u109 Z2328 109),Z7589,(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3322⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3675,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R Z5310 u60 60) u124 124),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1869,Z6995,Z1869,Z1869⟩,(R u113 Z2614 113)⟩,⟨⟨(R u65 Z227 65),(R (R Z4040 u60 60) u124 124),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1063 u23 23),(R (R Z5793 u60 60) u124 124),(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨Z2058,Z7288,Z2058,Z2058⟩,(R u87 Z2822 87)⟩,⟨⟨Z382,(R Z4851 u93 93),Z382,Z382⟩,⟨(R u87 Z1230 87),(R Z6278 u16 16),(R u87 Z1230 87),(R u87 Z1230 87)⟩,⟨(R u107 Z2226 107),(R Z7392 u16 16),(R u107 Z2226 107),(R u107 Z2226 107)⟩,(R Z3153 u93 93)⟩,⟨⟨Z594,(R Z5057 u78 78),Z594,Z594⟩,⟨Z1576,Z6782,Z1576,Z1576⟩,⟨(R u109 Z2361 109),Z7665,(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3390⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3735,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z934 u90 90),(R (R (R Z5461 u60 60) u93 93) u124 124),(R Z934 u90 90),(R Z934 u90 90)⟩,⟨(R u109 Z1918 109),Z7114,(R u109 Z1918 109),(R u109 Z1918 109)⟩,Z2670⟩,⟨⟨Z271,(R (R (R Z4543 u60 60) u93 93) u124 124),Z271,Z271⟩,⟨Z1108,(R (R Z5835 u60 60) u124 124),Z1108,Z1108⟩,⟨Z2079,(R Z7310 u16 16),Z2079,Z2079⟩,(R u128 Z2871 128)⟩,⟨⟨Z402,(R (R Z4880 u60 60) u124 124),Z402,Z402⟩,⟨(R (R (R Z1302 u90 90) u91 91) u93 93),Z6430,(R (R (R Z1302 u90 90) u91 91) u93 93),(R (R (R Z1302 u90 90) u91 91) u93 93)⟩,⟨(R u43 Z2244 43),Z7432,(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z3211⟩,⟨⟨Z615,(R (R Z5143 u78 78) u93 93),Z615,Z615⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),Z6833,(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,⟨(R u128 Z2481 128),Z7730,(R u128 Z2481 128),(R u128 Z2481 128)⟩,Z3464⟩⟩,⟨⟨⟨Z161,Z3794,Z161,Z161⟩,⟨Z1000,(R (R (R Z5729 u60 60) u93 93) u124 124),Z1000,Z1000⟩,⟨Z1982,(R Z7184 u16 16),Z1982,Z1982⟩,(R u113 Z2720 113)⟩,⟨⟨Z300,(R (R Z4699 u60 60) u124 124),Z300,Z300⟩,⟨(R u87 Z1179 87),(R (R Z5870 u60 60) u124 124),(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z2099,(R Z7335 u16 16),Z2099,Z2099⟩,(R u49 Z2902 49)⟩,⟨⟨(R u26 Z471 26),(R Z4919 u78 78),(R u26 Z471 26),(R u26 Z471 26)⟩,⟨(R u27 Z1362 27),Z6562,(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨(R u45 Z2308 45),Z7462,(R u45 Z2308 45),(R u45 Z2308 45)⟩,(R u128 Z3299 128)⟩,⟨⟨(R Z696 u30 30),(R Z5172 u78 78),(R Z696 u30 30),(R Z696 u30 30)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z6901 u16 16),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2517 113),Z7805,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3524⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3618,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z811,Z5271,Z811,Z811⟩,⟨(R u107 Z1815 107),Z6942,(R u107 Z1815 107),(R u107 Z1815 107)⟩,(R u113 Z2555 113)⟩,⟨⟨Z187,Z3878,Z187,Z187⟩,⟨Z1028,Z5774,Z1028,Z1028⟩,⟨Z2046,Z7246,Z2046,Z2046⟩,Z2784⟩,⟨⟨Z357,(R Z4761 u78 78),Z357,Z357⟩,⟨Z1217,(R Z6234 u16 16),Z1217,Z1217⟩,⟨Z2206,(R Z7373 u16 16),Z2206,Z2206⟩,(R u107 Z3037 107)⟩,⟨⟨(R u107 Z551 107),Z5030,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R Z1490 u30 30),(R Z6765 u16 16),(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨(R u45 Z2332 45),Z7623,(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3328⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3682,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z5377,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1877,Z7018,Z1877,Z1877⟩,Z2647⟩,⟨⟨(R u65 Z237 65),(R (R Z4148 u78 78) u93 93),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z1068 u23 23),(R (R Z5804 u60 60) u124 124),(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨Z2062,(R Z7296 u16 16),Z2062,Z2062⟩,(R u87 Z2833 87)⟩,⟨⟨Z389,Z4864,Z389,Z389⟩,⟨Z1238,Z6306,Z1238,Z1238⟩,⟨(R u107 Z2230 107),Z7401,(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R (R Z3181 u30 30) u64 64)⟩,⟨⟨Z602,(R Z5069 u78 78),Z602,Z602⟩,⟨(R u27 Z1584 27),Z6791,(R u27 Z1584 27),(R u27 Z1584 27)⟩,⟨(R u45 (R u43 Z2394 43) 45),Z7690,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3433⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3758,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z986 u91 91),Z5484,(R Z986 u91 91),(R Z986 u91 91)⟩,⟨Z1939,Z7135,Z1939,Z1939⟩,Z2677⟩,⟨⟨Z277,(R (R Z4580 u60 60) u124 124),Z277,Z277⟩,⟨(R u94 Z1126 94),(R (R Z5844 u60 60) u124 124),(R u94 Z1126 94),(R u94 Z1126 94)⟩,⟨Z2085,(R Z7318 u16 16),Z2085,Z2085⟩,Z2876⟩,⟨⟨Z406,(R (R Z4891 u60 60) u124 124),Z406,Z406⟩,⟨(R u26 Z1310 26),Z6442,(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨(R u43 Z2251 43),Z7438,(R u43 Z2251 43),(R u43 Z2251 43)⟩,(R Z3236 u64 64)⟩,⟨⟨(R u45 Z622 45),(R Z5151 u78 78),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R u94 Z1652 94),Z6842,(R u94 Z1652 94),(R u94 Z1652 94)⟩,⟨(R u49 Z2505 49),Z7745,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3489⟩⟩,⟨⟨⟨Z165,Z3811,Z165,Z165⟩,⟨Z1004,(R (R (R Z5740 u60 60) u93 93) u124 124),Z1004,Z1004⟩,⟨Z1991,Z7192,Z1991,Z1991⟩,Z2748⟩,⟨⟨(R Z323 u23 23),(R (R Z4722 u60 60) u124 124),(R Z323 u23 23),(R Z323 u23 23)⟩,⟨(R u87 Z1184 87),Z6016,(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨(R u45 (R u43 Z2114 43) 45),(R Z7339 u16 16),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,(R u113 Z2934 113)⟩,⟨⟨(R u26 Z478 26),Z4946,(R u26 Z478 26),(R u26 Z478 26)⟩,⟨(R u27 (R u26 Z1414 26) 27),Z6678,(R u27 (R u26 Z1414 26) 27),(R u27 (R u26 Z1414 26) 27)⟩,⟨(R u45 Z2312 45),Z7484,(R u45 Z2312 45),(R u45 Z2312 45)⟩,(R u128 Z3306 128)⟩,⟨⟨(R Z747 u16 16),(R Z5179 u78 78),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1754,Z6913,Z1754,Z1754⟩,⟨(R u113 Z2521 113),Z7825,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3572,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z758,(R (R (R Z5187 u60 60) u78 78) u124 124),Z758,Z758⟩,⟨Z1771,(R Z6920 u16 16),Z1771,Z1771⟩,(R u49 Z2527 49)⟩,⟨⟨Z174,Z3825,Z174,Z174⟩,⟨Z1009,(R (R (R Z5751 u60 60) u93 93) u124 124),Z1009,Z1009⟩,⟨Z2006,Z7217,Z2006,Z2006⟩,Z2756⟩,⟨⟨(R u87 Z334 87),Z4732,(R u87 Z334 87),(R u87 Z334 87)⟩,⟨(R u87 Z1190 87),Z6058,(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z7347 u16 16),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,(R u26 Z2964 26)⟩,⟨⟨(R Z509 u90 90),(R Z5003 u93 93),(R Z509 u90 90),(R Z509 u90 90)⟩,⟨(R u27 Z1421 27),(R Z6732 u16 16),(R u27 Z1421 27),(R u27 Z1421 27)⟩,⟨(R u109 Z2319 109),Z7520,(R u109 Z2319 109),(R u109 Z2319 109)⟩,(R u128 (R Z3315 u124 124) 128)⟩⟩,⟨⟨⟨Z35,Z3635,Z35,Z35⟩,⟨Z822,Z5287,Z822,Z822⟩,⟨Z1850,Z6967,Z1850,Z1850⟩,(R u49 Z2579 49)⟩,⟨⟨(R u1 Z195 1),Z3883,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1033,(R (R Z5783 u60 60) u124 124),Z1033,Z1033⟩,⟨Z2051,Z7254,Z2051,Z2051⟩,Z2795⟩,⟨⟨Z366,Z4774,Z366,Z366⟩,⟨(R Z1222 u23 23),(R Z6250 u16 16),(R Z1222 u23 23),(R Z1222 u23 23)⟩,⟨(R u43 Z2214 43),(R Z7379 u16 16),(R u43 Z2214 43),(R u43 Z2214 43)⟩,(R u45 Z3115 45)⟩,⟨⟨(R Z587 u16 16),Z5043,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u94 (R (R (R Z1568 u78 78) u90 90) u93 93) 94),(R Z6772 u16 16),(R u94 (R (R (R Z1568 u78 78) u90 90) u93 93) 94),(R u94 (R (R (R Z1568 u78 78) u90 90) u93 93) 94)⟩,⟨(R u45 Z2337 45),Z7641,(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3357⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3708,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z921,Z5399,Z921,Z921⟩,⟨Z1886,(R Z7055 u16 16),Z1886,Z1886⟩,(R Z2653 u60 60)⟩,⟨⟨Z258,(R (R Z4244 u60 60) u124 124),Z258,Z258⟩,⟨Z1096,Z5818,Z1096,Z1096⟩,⟨Z2067,(R Z7302 u16 16),Z2067,Z2067⟩,Z2844⟩,⟨⟨Z394,Z4870,Z394,Z394⟩,⟨Z1246,Z6344,Z1246,Z1246⟩,⟨(R u107 Z2237 107),Z7419,(R u107 Z2237 107),(R u107 Z2237 107)⟩,(R u128 Z3195 128)⟩,⟨⟨Z608,(R Z5082 u78 78),Z608,Z608⟩,⟨(R u87 Z1607 87),Z6812,(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨(R u109 (R u107 Z2421 107) 109),Z7706,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3452⟩⟩,⟨⟨⟨Z141,Z3764,Z141,Z141⟩,⟨Z993,(R (R Z5506 u60 60) u124 124),Z993,Z993⟩,⟨Z1962,(R Z7175 u16 16),Z1962,Z1962⟩,(R u49 Z2682 49)⟩,⟨⟨Z292,(R (R Z4612 u60 60) u124 124),Z292,Z292⟩,⟨(R u94 Z1136 94),(R (R Z5857 u60 60) u124 124),(R u94 Z1136 94),(R u94 Z1136 94)⟩,⟨Z2090,(R Z7326 u16 16),Z2090,Z2090⟩,Z2882⟩,⟨⟨(R u65 Z446 65),(R (R Z4902 u60 60) u124 124),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u26 Z1321 26),Z6494,(R u26 Z1321 26),(R u26 Z1321 26)⟩,⟨(R u107 Z2275 107),Z7445,(R u107 Z2275 107),(R u107 Z2275 107)⟩,(R u128 Z3244 128)⟩,⟨⟨(R u109 Z657 109),(R Z5157 u78 78),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u94 Z1665 94),Z6869,(R u94 Z1665 94),(R u94 Z1665 94)⟩,⟨(R u113 Z2510 113),Z7755,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3500⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3589,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z773,(R Z5192 u78 78),Z773,Z773⟩,⟨Z1779,(R Z6927 u16 16),Z1779,Z1779⟩,(R u49 Z2532 49)⟩,⟨⟨Z178,Z3866,Z178,Z178⟩,⟨Z1019,(R (R Z5758 u60 60) u124 124),Z1019,Z1019⟩,⟨Z2021,Z7232,Z2021,Z2021⟩,Z2774⟩,⟨⟨Z341,(R (R Z4748 u60 60) u124 124),Z341,Z341⟩,⟨(R u87 Z1196 87),Z6085,(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨Z2178,(R Z7354 u16 16),Z2178,Z2178⟩,Z2989⟩,⟨⟨(R u43 Z516 43),Z5015,(R u43 Z516 43),(R u43 Z516 43)⟩,⟨(R (R Z1460 u90 90) u91 91),Z6749,(R (R Z1460 u90 90) u91 91),(R (R Z1460 u90 90) u91 91)⟩,⟨(R u109 Z2325 109),Z7574,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3319⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3654,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z827 u78 78),(R (R Z5300 u60 60) u124 124),(R Z827 u78 78),(R Z827 u78 78)⟩,⟨Z1859,Z6988,Z1859,Z1859⟩,(R u113 Z2603 113)⟩,⟨⟨(R u65 Z221 65),(R (R Z3962 u60 60) u124 124),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1037,Z5790,Z1037,Z1037⟩,⟨Z2055,Z7270,Z2055,Z2055⟩,(R Z2810 u23 23)⟩,⟨⟨(R Z378 u16 16),(R Z4802 u93 93),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1227,(R Z6265 u16 16),Z1227,Z1227⟩,⟨(R u43 Z2223 43),(R Z7388 u16 16),(R u43 Z2223 43),(R u43 Z2223 43)⟩,(R u109 Z3139 109)⟩,⟨⟨(R Z591 u16 16),(R (R Z5051 u60 60) u124 124),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1572,(R Z6777 u16 16),Z1572,Z1572⟩,⟨(R u109 Z2357 109),Z7648,(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3375⟩⟩,⟨⟨⟨Z87,Z3722,Z87,Z87⟩,⟨(R Z931 u90 90),(R (R Z5412 u60 60) u124 124),(R Z931 u90 90),(R Z931 u90 90)⟩,⟨Z1890,Z7072,Z1890,Z1890⟩,Z2664⟩,⟨⟨Z267,(R (R Z4360 u60 60) u124 124),Z267,Z267⟩,⟨Z1102,Z5828,Z1102,Z1102⟩,⟨Z2076,(R Z7307 u16 16),Z2076,Z2076⟩,Z2853⟩,⟨⟨Z398,Z4876,Z398,Z398⟩,⟨(R u27 (R u26 Z1255 26) 27),Z6410,(R u27 (R u26 Z1255 26) 27),(R u27 (R u26 Z1255 26) 27)⟩,⟨(R u107 Z2241 107),Z7428,(R u107 Z2241 107),(R u107 Z2241 107)⟩,(R u94 Z3202 94)⟩,⟨⟨Z612,(R (R (R Z5099 u60 60) u78 78) u124 124),Z612,Z612⟩,⟨Z1625,Z6824,Z1625,Z1625⟩,⟨(R (R Z2458 u16 16) u64 64),Z7716,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3458⟩⟩,⟨⟨⟨Z158,Z3773,Z158,Z158⟩,⟨Z997,(R Z5716 u93 93),Z997,Z997⟩,⟨Z1970,(R Z7181 u16 16),Z1970,Z1970⟩,(R u113 Z2714 113)⟩,⟨⟨(R Z297 u78 78),(R (R Z4684 u60 60) u124 124),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1144,(R (R Z5866 u60 60) u124 124),Z1144,Z1144⟩,⟨Z2095,(R Z7330 u16 16),Z2095,Z2095⟩,(R u128 Z2886 128)⟩,⟨⟨Z460,(R Z4916 u78 78),Z460,Z460⟩,⟨(R (R u26 Z1328 26) u30 30),Z6526,(R (R u26 Z1328 26) u30 30),(R (R u26 Z1328 26) u30 30)⟩,⟨(R u45 Z2301 45),Z7449,(R u45 Z2301 45),(R u45 Z2301 45)⟩,(R u128 Z3293 128)⟩,⟨⟨(R Z693 u16 16),(R Z5163 u78 78),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1678,Z6874,Z1678,Z1678⟩,⟨(R u113 Z2514 113),Z7763,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3517⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3614,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z808,(R Z5258 u93 93),Z808,Z808⟩,⟨Z1784,Z6934,Z1784,Z1784⟩,(R u113 Z2552 113)⟩,⟨⟨Z184,Z3875,Z184,Z184⟩,⟨Z1024,(R (R Z5765 u60 60) u124 124),Z1024,Z1024⟩,⟨Z2038,Z7240,Z2038,Z2038⟩,Z2780⟩,⟨⟨Z353,(R Z4758 u78 78),Z353,Z353⟩,⟨Z1201,Z6186,Z1201,Z1201⟩,⟨Z2203,(R Z7358 u16 16),Z2203,Z2203⟩,(R Z2997 u90 90)⟩,⟨⟨(R u107 Z542 107),Z5024,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R Z1487 u30 30),Z6760,(R Z1487 u30 30),(R Z1487 u30 30)⟩,⟨Z2329,Z7593,Z2329,Z2329⟩,Z3325⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3677,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u49 (R u1 Z849 1) 49),(R (R Z5311 u60 60) u124 124),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1873,Z6997,Z1873,Z1873⟩,(R u113 Z2616 113)⟩,⟨⟨(R u65 Z231 65),(R (R Z4110 u60 60) u124 124),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R Z1064 u23 23),Z5797,(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨Z2059,(R Z7293 u16 16),Z2059,Z2059⟩,(R u87 Z2823 87)⟩,⟨⟨Z383,(R (R (R Z4856 u60 60) u93 93) u124 124),Z383,Z383⟩,⟨(R u87 Z1233 87),(R Z6286 u16 16),(R u87 Z1233 87),(R u87 Z1233 87)⟩,⟨(R u107 Z2227 107),(R Z7393 u16 16),(R u107 Z2227 107),(R u107 Z2227 107)⟩,Z3158⟩,⟨⟨Z596,(R (R Z5062 u78 78) u93 93),Z596,Z596⟩,⟨(R u27 Z1578 27),Z6783,(R u27 Z1578 27),(R u27 Z1578 27)⟩,⟨(R u109 Z2363 109),Z7676,(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3399⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3738,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z936,(R (R Z5470 u60 60) u124 124),Z936,Z936⟩,⟨(R u109 Z1924 109),Z7118,(R u109 Z1924 109),(R u109 Z1924 109)⟩,Z2673⟩,⟨⟨Z272,(R (R (R Z4544 u60 60) u93 93) u124 124),Z272,Z272⟩,⟨Z1111,(R (R Z5836 u60 60) u124 124),Z1111,Z1111⟩,⟨Z2080,(R Z7313 u16 16),Z2080,Z2080⟩,Z2872⟩,⟨⟨Z403,Z4882,Z403,Z403⟩,⟨(R (R Z1304 u90 90) u91 91),Z6434,(R (R Z1304 u90 90) u91 91),(R (R Z1304 u90 90) u91 91)⟩,⟨(R u43 Z2246 43),Z7434,(R u43 Z2246 43),(R u43 Z2246 43)⟩,(R Z3232 u64 64)⟩,⟨⟨Z616,(R (R (R (R Z5145 u60 60) u78 78) u93 93) u124 124),Z616,Z616⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),Z6835,(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨Z2483,Z7741,Z2483,Z2483⟩,Z3465⟩⟩,⟨⟨⟨Z162,Z3799,Z162,Z162⟩,⟨Z1001,(R Z5730 u93 93),Z1001,Z1001⟩,⟨Z1984,(R Z7186 u16 16),Z1984,Z1984⟩,(R u113 Z2726 113)⟩,⟨⟨Z304,(R (R Z4700 u60 60) u124 124),Z304,Z304⟩,⟨(R u87 Z1180 87),(R (R Z5872 u60 60) u124 124),(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z2100,(R Z7336 u16 16),Z2100,Z2100⟩,(R u113 Z2921 113)⟩,⟨⟨Z472,(R Z4920 u78 78),Z472,Z472⟩,⟨(R u27 Z1365 27),Z6564,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u45 Z2309 45),Z7466,(R u45 Z2309 45),(R u45 Z2309 45)⟩,(R u128 Z3300 128)⟩,⟨⟨(R (R Z697 u16 16) u30 30),(R Z5173 u78 78),(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z6905,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2518 113),Z7806,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3525⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3619,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z812,Z5273,Z812,Z812⟩,⟨(R u107 Z1819 107),Z6944,(R u107 Z1819 107),(R u107 Z1819 107)⟩,(R u113 Z2556 113)⟩,⟨⟨Z188,Z3879,Z188,Z188⟩,⟨Z1029,Z5775,Z1029,Z1029⟩,⟨Z2047,Z7249,Z2047,Z2047⟩,Z2785⟩,⟨⟨Z359,(R Z4763 u78 78),Z359,Z359⟩,⟨Z1218,(R Z6236 u16 16),Z1218,Z1218⟩,⟨(R u43 Z2210 43),(R Z7374 u16 16),(R u43 Z2210 43),(R u43 Z2210 43)⟩,(R u107 Z3042 107)⟩,⟨⟨(R u107 Z556 107),(R (R Z5033 u60 60) u124 124),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R Z1491 u30 30),(R Z6766 u16 16),(R Z1491 u30 30),(R Z1491 u30 30)⟩,⟨(R u45 Z2333 45),Z7628,(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3339⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3683,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R Z5379 u60 60) u124 124),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1879,Z7027,Z1879,Z1879⟩,(R Z2649 u60 60)⟩,⟨⟨(R u65 Z239 65),(R (R (R Z4178 u60 60) u78 78) u124 124),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u87 Z1072 87),Z5807,(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z2063,(R Z7297 u16 16),Z2063,Z2063⟩,Z2834⟩,⟨⟨Z390,(R (R Z4865 u60 60) u124 124),Z390,Z390⟩,⟨Z1239,Z6308,Z1239,Z1239⟩,⟨(R u107 Z2232 107),Z7406,(R u107 Z2232 107),(R u107 Z2232 107)⟩,(R (R Z3182 u30 30) u64 64)⟩,⟨⟨Z603,(R (R (R Z5070 u60 60) u78 78) u124 124),Z603,Z603⟩,⟨(R u27 Z1585 27),Z6794,(R u27 Z1585 27),(R u27 Z1585 27)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z7691,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3434⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3759,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z989,(R (R Z5485 u60 60) u124 124),Z989,Z989⟩,⟨Z1943,Z7161,Z1943,Z1943⟩,(R Z2678 u124 124)⟩,⟨⟨Z283,Z4606,Z283,Z283⟩,⟨(R u94 Z1129 94),(R (R Z5847 u60 60) u124 124),(R u94 Z1129 94),(R u94 Z1129 94)⟩,⟨Z2086,(R Z7320 u16 16),Z2086,Z2086⟩,(R u128 Z2877 128)⟩,⟨⟨(R u1 Z414 1),Z4894,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u26 Z1311 26),Z6450,(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨(R u107 Z2269 107),Z7439,(R u107 Z2269 107),(R u107 Z2269 107)⟩,Z3237⟩,⟨⟨(R u45 Z625 45),(R Z5152 u78 78),(R u45 Z625 45),(R u45 Z625 45)⟩,⟨(R u128 (R u94 Z1655 94) 128),Z6843,(R u128 (R u94 Z1655 94) 128),(R u128 (R u94 Z1655 94) 128)⟩,⟨(R u113 Z2506 113),Z7746,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3491⟩⟩,⟨⟨⟨Z166,Z3813,Z166,Z166⟩,⟨Z1005,(R (R (R Z5744 u60 60) u93 93) u124 124),Z1005,Z1005⟩,⟨Z1992,Z7194,Z1992,Z1992⟩,Z2749⟩,⟨⟨Z328,(R (R Z4724 u60 60) u124 124),Z328,Z328⟩,⟨(R u87 Z1186 87),Z6034,(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨(R u45 (R u43 Z2115 43) 45),(R Z7340 u16 16),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,(R u113 Z2937 113)⟩,⟨⟨Z489,(R Z4955 u93 93),Z489,Z489⟩,⟨(R u27 (R u26 Z1415 26) 27),Z6694,(R u27 (R u26 Z1415 26) 27),(R u27 (R u26 Z1415 26) 27)⟩,⟨(R u109 Z2314 109),Z7497,(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R u128 Z3310 128)⟩,⟨⟨(R Z748 u16 16),(R (R (R Z5180 u60 60) u78 78) u124 124),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1755,Z6915,Z1755,Z1755⟩,Z2522,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3574,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z762,(R Z5188 u78 78),Z762,Z762⟩,⟨Z1772,(R Z6922 u16 16),Z1772,Z1772⟩,(R u49 Z2528 49)⟩,⟨⟨Z175,Z3830,Z175,Z175⟩,⟨Z1016,(R Z5752 u93 93),Z1016,Z1016⟩,⟨Z2017,Z7225,Z2017,Z2017⟩,Z2757⟩,⟨⟨Z335,(R Z4733 u78 78),Z335,Z335⟩,⟨(R u87 Z1191 87),Z6062,(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨Z2155,(R Z7348 u16 16),Z2155,Z2155⟩,(R u26 Z2965 26)⟩,⟨⟨(R (R Z510 u78 78) u90 90),(R Z5004 u93 93),(R (R Z510 u78 78) u90 90),(R (R Z510 u78 78) u90 90)⟩,⟨(R u26 Z1424 26),Z6738,(R u26 Z1424 26),(R u26 Z1424 26)⟩,⟨(R u109 Z2322 109),Z7526,(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R u128 (R Z3316 u124 124) 128)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3639,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z823,(R (R Z5289 u60 60) u124 124),Z823,Z823⟩,⟨Z1853,Z6972,Z1853,Z1853⟩,(R u49 Z2587 49)⟩,⟨⟨(R u1 Z200 1),Z3884,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1034,(R (R Z5786 u60 60) u124 124),Z1034,Z1034⟩,⟨Z2052,Z7255,Z2052,Z2052⟩,Z2801⟩,⟨⟨Z369,(R (R Z4781 u60 60) u124 124),Z369,Z369⟩,⟨(R Z1223 u23 23),(R Z6252 u16 16),(R Z1223 u23 23),(R Z1223 u23 23)⟩,⟨(R u43 Z2216 43),(R Z7381 u16 16),(R u43 Z2216 43),(R u43 Z2216 43)⟩,(R u45 Z3121 45)⟩,⟨⟨(R Z588 u16 16),(R (R Z5044 u60 60) u124 124),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u94 (R (R Z1569 u78 78) u93 93) 94),(R Z6773 u16 16),(R u94 (R (R Z1569 u78 78) u93 93) 94),(R u94 (R (R Z1569 u78 78) u93 93) 94)⟩,⟨(R u45 Z2338 45),Z7644,(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3359⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3710,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z922,(R (R Z5405 u60 60) u124 124),Z922,Z922⟩,⟨Z1887,(R Z7056 u16 16),Z1887,Z1887⟩,(R Z2654 u60 60)⟩,⟨⟨Z261,Z4294,Z261,Z261⟩,⟨Z1098,Z5819,Z1098,Z1098⟩,⟨Z2068,(R Z7303 u16 16),Z2068,Z2068⟩,Z2847⟩,⟨⟨Z395,Z4871,Z395,Z395⟩,⟨Z1247,Z6350,Z1247,Z1247⟩,⟨(R u107 Z2238 107),Z7421,(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R u128 (R u94 Z3197 94) 128)⟩,⟨⟨Z609,(R Z5083 u78 78),Z609,Z609⟩,⟨Z1608,Z6814,Z1608,Z1608⟩,⟨Z2435,Z7707,Z2435,Z2435⟩,Z3454⟩⟩,⟨⟨⟨Z146,Z3765,Z146,Z146⟩,⟨Z994,(R (R Z5507 u60 60) u124 124),Z994,Z994⟩,⟨Z1964,(R Z7176 u16 16),Z1964,Z1964⟩,(R u49 Z2688 49)⟩,⟨⟨(R Z294 u78 78),(R (R Z4640 u60 60) u124 124),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u94 Z1138 94),(R (R Z5860 u60 60) u124 124),(R u94 Z1138 94),(R u94 Z1138 94)⟩,⟨Z2091,(R Z7327 u16 16),Z2091,Z2091⟩,(R u128 Z2883 128)⟩,⟨⟨(R u65 Z449 65),(R (R Z4910 u78 78) u93 93),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u26 Z1322 26),Z6496,(R u26 Z1322 26),(R u26 Z1322 26)⟩,⟨(R u107 Z2277 107),Z7446,(R u107 Z2277 107),(R u107 Z2277 107)⟩,(R u128 Z3246 128)⟩,⟨⟨(R u109 Z659 109),(R Z5158 u78 78),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u128 (R u94 Z1666 94) 128),Z6870,(R u128 (R u94 Z1666 94) 128),(R u128 (R u94 Z1666 94) 128)⟩,⟨(R u113 Z2511 113),Z7757,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3501⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3591,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z774,Z5198,Z774,Z774⟩,⟨Z1780,(R Z6928 u16 16),Z1780,Z1780⟩,(R u113 Z2549 113)⟩,⟨⟨Z179,Z3868,Z179,Z179⟩,⟨Z1020,Z5761,Z1020,Z1020⟩,⟨Z2022,Z7234,Z2022,Z2022⟩,Z2775⟩,⟨⟨(R u87 Z343 87),(R Z4751 u78 78),(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R u87 Z1197 87),Z6094,(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨Z2200,(R Z7355 u16 16),Z2200,Z2200⟩,(R (R Z2994 u90 90) u124 124)⟩,⟨⟨(R u43 Z519 43),(R (R Z5018 u60 60) u124 124),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R (R (R Z1461 u90 90) u91 91) u124 124),Z6753,(R (R (R Z1461 u90 90) u91 91) u124 124),(R (R (R Z1461 u90 90) u91 91) u124 124)⟩,⟨(R u109 Z2326 109),Z7578,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3320⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3671,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z829 u78 78),(R (R Z5304 u60 60) u124 124),(R Z829 u78 78),(R Z829 u78 78)⟩,⟨Z1866,Z6990,Z1866,Z1866⟩,(R u113 Z2604 113)⟩,⟨⟨(R u65 Z225 65),(R (R Z4038 u60 60) u124 124),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1041,Z5791,Z1041,Z1041⟩,⟨Z2056,Z7276,Z2056,Z2056⟩,(R u87 Z2817 87)⟩,⟨⟨Z380,Z4805,Z380,Z380⟩,⟨(R u87 Z1228 87),(R Z6266 u16 16),(R u87 Z1228 87),(R u87 Z1228 87)⟩,⟨(R u43 Z2224 43),(R Z7389 u16 16),(R u43 Z2224 43),(R u43 Z2224 43)⟩,(R u109 Z3143 109)⟩,⟨⟨Z592,(R (R Z5054 u60 60) u124 124),Z592,Z592⟩,⟨(R u27 Z1573 27),Z6779,(R u27 Z1573 27),(R u27 Z1573 27)⟩,⟨(R u109 Z2358 109),Z7650,(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3378⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3724,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z932,(R (R Z5416 u60 60) u124 124),Z932,Z932⟩,⟨(R u45 Z1892 45),Z7080,(R u45 Z1892 45),(R u45 Z1892 45)⟩,Z2666⟩,⟨⟨Z268,(R (R (R Z4541 u60 60) u93 93) u124 124),Z268,Z268⟩,⟨Z1105,(R (R Z5829 u60 60) u124 124),Z1105,Z1105⟩,⟨Z2077,(R Z7308 u16 16),Z2077,Z2077⟩,Z2856⟩,⟨⟨Z399,Z4878,Z399,Z399⟩,⟨(R u27 (R u26 Z1258 26) 27),Z6422,(R u27 (R u26 Z1258 26) 27),(R u27 (R u26 Z1258 26) 27)⟩,⟨Z2242,Z7429,Z2242,Z2242⟩,(R u94 Z3203 94)⟩,⟨⟨Z613,(R (R Z5138 u78 78) u93 93),Z613,Z613⟩,⟨Z1630,Z6825,Z1630,Z1630⟩,⟨(R (R Z2459 u16 16) u64 64),Z7721,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3460⟩⟩,⟨⟨⟨Z159,Z3774,Z159,Z159⟩,⟨Z998,(R (R (R Z5722 u60 60) u93 93) u124 124),Z998,Z998⟩,⟨Z1973,(R Z7182 u16 16),Z1973,Z1973⟩,(R u113 Z2718 113)⟩,⟨⟨(R Z298 u78 78),(R (R Z4697 u60 60) u124 124),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u87 Z1175 87),(R (R Z5867 u60 60) u124 124),(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z2096,(R Z7332 u16 16),Z2096,Z2096⟩,Z2889⟩,⟨⟨(R u26 Z465 26),(R Z4917 u78 78),(R u26 Z465 26),(R u26 Z465 26)⟩,⟨(R (R u26 Z1330 26) u30 30),Z6528,(R (R u26 Z1330 26) u30 30),(R (R u26 Z1330 26) u30 30)⟩,⟨(R u45 Z2306 45),Z7450,(R u45 Z2306 45),(R u45 Z2306 45)⟩,(R u128 Z3294 128)⟩,⟨⟨(R (R Z694 u16 16) u30 30),(R Z5166 u78 78),(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z6879,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2515 113),Z7764,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3519⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3615,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z809,(R (R (R Z5265 u60 60) u93 93) u124 124),Z809,Z809⟩,⟨(R u43 Z1789 43),Z6935,(R u43 Z1789 43),(R u43 Z1789 43)⟩,(R u113 Z2553 113)⟩,⟨⟨Z185,Z3876,Z185,Z185⟩,⟨Z1026,Z5769,Z1026,Z1026⟩,⟨Z2043,Z7242,Z2043,Z2043⟩,Z2781⟩,⟨⟨Z354,(R Z4759 u78 78),Z354,Z354⟩,⟨Z1215,Z6206,Z1215,Z1215⟩,⟨Z2204,(R Z7360 u16 16),Z2204,Z2204⟩,(R (R Z2998 u90 90) u124 124)⟩,⟨⟨(R u107 Z545 107),(R (R Z5026 u60 60) u124 124),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R Z1488 u30 30),Z6762,(R Z1488 u30 30),(R Z1488 u30 30)⟩,⟨(R u45 Z2330 45),Z7595,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3326⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3679,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u49 (R u1 Z850 1) 49),(R (R Z5324 u60 60) u124 124),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1875,Z6999,Z1875,Z1875⟩,(R u113 Z2617 113)⟩,⟨⟨(R u65 Z232 65),(R (R Z4112 u60 60) u124 124),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1065 u23 23),Z5798,(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z2060,(R Z7294 u16 16),Z2060,Z2060⟩,(R u87 Z2828 87)⟩,⟨⟨Z386,Z4861,Z386,Z386⟩,⟨(R u87 Z1235 87),(R Z6288 u16 16),(R u87 Z1235 87),(R u87 Z1235 87)⟩,⟨(R u107 Z2228 107),Z7399,(R u107 Z2228 107),(R u107 Z2228 107)⟩,(R Z3179 u64 64)⟩,⟨⟨Z597,(R Z5063 u78 78),Z597,Z597⟩,⟨(R u27 Z1579 27),Z6787,(R u27 Z1579 27),(R u27 Z1579 27)⟩,⟨(R u45 (R u43 Z2383 43) 45),Z7683,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3401⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3739,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z959 u23 23),Z5473,(R Z959 u23 23),(R Z959 u23 23)⟩,⟨(R u109 Z1925 109),Z7126,(R u109 Z1925 109),(R u109 Z1925 109)⟩,(R Z2675 u124 124)⟩,⟨⟨Z273,Z4575,Z273,Z273⟩,⟨Z1114,(R (R Z5840 u60 60) u124 124),Z1114,Z1114⟩,⟨Z2082,(R Z7315 u16 16),Z2082,Z2082⟩,Z2873⟩,⟨⟨Z404,Z4885,Z404,Z404⟩,⟨(R (R Z1305 u90 90) u93 93),Z6436,(R (R Z1305 u90 90) u93 93),(R (R Z1305 u90 90) u93 93)⟩,⟨(R u43 Z2247 43),Z7436,(R u43 Z2247 43),(R u43 Z2247 43)⟩,(R Z3234 u64 64)⟩,⟨⟨Z617,(R (R Z5146 u78 78) u93 93),Z617,Z617⟩,⟨(R (R Z1650 u16 16) u64 64),Z6837,(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u49 Z2490 49),Z7742,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3467⟩⟩,⟨⟨⟨Z163,Z3800,Z163,Z163⟩,⟨Z1002,(R (R (R Z5735 u60 60) u93 93) u124 124),Z1002,Z1002⟩,⟨Z1987,Z7190,Z1987,Z1987⟩,Z2731⟩,⟨⟨Z309,(R (R Z4710 u60 60) u124 124),Z309,Z309⟩,⟨(R u87 Z1181 87),Z5953,(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z2101,(R Z7337 u16 16),Z2101,Z2101⟩,(R u113 Z2924 113)⟩,⟨⟨(R u26 Z475 26),(R (R Z4934 u60 60) u124 124),(R u26 Z475 26),(R u26 Z475 26)⟩,⟨(R u27 Z1383 27),Z6638,(R u27 Z1383 27),(R u27 Z1383 27)⟩,⟨(R u45 Z2310 45),Z7472,(R u45 Z2310 45),(R u45 Z2310 45)⟩,(R u128 Z3304 128)⟩,⟨⟨Z724,(R Z5174 u78 78),Z724,Z724⟩,⟨Z1731,Z6906,Z1731,Z1731⟩,⟨(R u113 Z2519 113),Z7810,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3545⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3620,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z813,(R (R Z5274 u60 60) u124 124),Z813,Z813⟩,⟨Z1833,Z6955,Z1833,Z1833⟩,(R u113 Z2557 113)⟩,⟨⟨Z189,Z3880,Z189,Z189⟩,⟨Z1030,(R (R Z5776 u60 60) u124 124),Z1030,Z1030⟩,⟨Z2048,Z7250,Z2048,Z2048⟩,Z2786⟩,⟨⟨Z360,(R Z4764 u78 78),Z360,Z360⟩,⟨Z1219,(R Z6238 u16 16),Z1219,Z1219⟩,⟨(R u43 Z2211 43),(R Z7375 u16 16),(R u43 Z2211 43),(R u43 Z2211 43)⟩,(R (R Z3047 u91 91) u124 124)⟩,⟨⟨Z565,Z5035,Z565,Z565⟩,⟨(R u94 Z1560 94),(R Z6767 u16 16),(R u94 Z1560 94),(R u94 Z1560 94)⟩,⟨(R u45 Z2334 45),Z7633,(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3351⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3684,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z5384,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1880,Z7032,Z1880,Z1880⟩,(R Z2650 u60 60)⟩,⟨⟨Z244,(R (R (R Z4180 u60 60) u78 78) u124 124),Z244,Z244⟩,⟨Z1078,(R (R Z5811 u60 60) u124 124),Z1078,Z1078⟩,⟨Z2064,(R Z7299 u16 16),Z2064,Z2064⟩,Z2840⟩,⟨⟨Z391,Z4867,Z391,Z391⟩,⟨Z1241,Z6310,Z1241,Z1241⟩,⟨(R u107 Z2233 107),Z7411,(R u107 Z2233 107),(R u107 Z2233 107)⟩,(R (R Z3184 u30 30) u64 64)⟩,⟨⟨Z605,(R Z5072 u78 78),Z605,Z605⟩,⟨Z1588,Z6796,Z1588,Z1588⟩,⟨(R u109 (R u107 Z2409 107) 109),Z7693,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,Z3437⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3760,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z990,(R (R Z5500 u60 60) u124 124),Z990,Z990⟩,⟨Z1955,Z7168,Z1955,Z1955⟩,(R Z2679 u124 124)⟩,⟨⟨Z285,Z4608,Z285,Z285⟩,⟨Z1131,(R (R Z5850 u60 60) u124 124),Z1131,Z1131⟩,⟨Z2087,(R Z7321 u16 16),Z2087,Z2087⟩,Z2879⟩,⟨⟨Z429,(R (R Z4895 u60 60) u124 124),Z429,Z429⟩,⟨(R u26 Z1315 26),Z6454,(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨(R u107 Z2270 107),Z7440,(R u107 Z2270 107),(R u107 Z2270 107)⟩,(R u128 Z3238 128)⟩,⟨⟨(R u45 Z627 45),(R Z5153 u78 78),(R u45 Z627 45),(R u45 Z627 45)⟩,⟨(R u128 Z1658 128),Z6844,(R u128 Z1658 128),(R u128 Z1658 128)⟩,⟨(R u113 Z2507 113),Z7750,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3495⟩⟩,⟨⟨⟨Z167,Z3816,Z167,Z167⟩,⟨Z1006,(R (R (R Z5747 u60 60) u93 93) u124 124),Z1006,Z1006⟩,⟨Z1993,Z7196,Z1993,Z1993⟩,Z2750⟩,⟨⟨(R u87 Z329 87),(R (R Z4725 u60 60) u124 124),(R u87 Z329 87),(R u87 Z329 87)⟩,⟨(R u87 Z1187 87),(R Z6037 u16 16),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z7341 u16 16),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,Z2942⟩,⟨⟨Z500,(R (R Z4963 u60 60) u124 124),Z500,Z500⟩,⟨(R u27 (R u26 Z1416 26) 27),(R Z6715 u16 16),(R u27 (R u26 Z1416 26) 27),(R u27 (R u26 Z1416 26) 27)⟩,⟨(R u109 Z2315 109),Z7502,(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R u128 (R Z3311 u124 124) 128)⟩,⟨⟨(R Z749 u16 16),(R Z5183 u78 78),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1756,(R Z6917 u16 16),Z1756,Z1756⟩,(R u49 Z2523 49),Z3551⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22538 ok22538)
