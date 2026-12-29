import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
  | n + 1, v => if v == 0 then 0 else (1 <<< (v &&& 511)) ||| mkLits n (v >>> 9)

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
  let st := stepTok depth mask st (w &&& 16383)
  let w := w >>> 14
  let st := stepTok depth mask st (w &&& 16383)
  let w := w >>> 14
  let st := stepTok depth mask st (w &&& 16383)
  stepTok depth mask st (w >>> 14)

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
  have h1 := stepTok_sound depth n hs ha (w &&& 16383)
  have h2 := stepTok_sound depth n h1.1 h1.2 ((w >>> 14) &&& 16383)
  have h3 := stepTok_sound depth n h2.1 h2.2 (((w >>> 14) >>> 14) &&& 16383)
  exact stepTok_sound depth n h3.1 h3.2 (((w >>> 14) >>> 14) >>> 14)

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
    let mask : Nat := 72057594037927935
    .w4 (x &&& mask) ((x >>> 56) &&& mask)
      ((x >>> 112) &&& mask) (x >>> 168)
  | d + 1, x =>
    let n := 224 * 2 ^ d
    .seq (packedGroup d (x &&& ((1 <<< n) - 1))) (packedGroup d (x >>> n))

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 524288 in
private def s29530 : Store4 := (node (node (node (node (node (node (lf 3589) (lf 34560143552) (lf 9023988852385828) (lf 3589)) (node (lf 12392635386500) (lf 10877029858320) (lf 12392635386500) (lf 12392635386500)) (node (lf 66944687) (lf 17477328748584) (lf 66944687) (lf 66944687)) (node (lf 124647) (lf 28371355704) (lf 124647) (lf 124647))) (node (node (lf 27015844487) (lf 207155) (lf 16386402865200) (lf 27015844487)) (node (lf 45438603) (lf 27693980696) (lf 45438603) (lf 45438603)) (node (lf 31329718921) (lf 27699232846) (lf 31329718921) (lf 31329718921)) (node (lf 62772939) (lf 9776431897608) (lf 62772939) (lf 62772939))) (node (node (lf 27824823947) (lf 213361) (lf 15968179900476) (lf 27824823947)) (node (lf 63792787) (lf 13765120637980) (lf 63792787) (lf 63792787)) (node (lf 21271057) (lf 16383592160268) (lf 21271057) (lf 21271057)) (node (lf 16807930421) (lf 9020687096252428) (lf 16807930421) (lf 16807930421))) (node (node (lf 8139287) (lf 26213924894) (lf 8139287) (lf 8139287)) (node (lf 7664849433) (lf 28479367196) (lf 7664849433) (lf 7664849433)) (node (lf 65385161) (lf 14523743888422) (lf 65385161) (lf 65385161)) (node (lf 66451179) (lf 8386957150813204) (lf 66451179) (lf 66451179)))) (node (node (node (lf 68101) (lf 203021) (lf 17614499770406) (lf 68101)) (node (lf 31052357287) (lf 7262018771392528) (lf 31052357287) (lf 31052357287)) (node (lf 104131) (lf 27425554508) (lf 104131) (lf 104131)) (node (lf 64344805) (lf 15971287879740) (lf 64344805) (lf 64344805))) (node (node (lf 11279883) (lf 198981) (lf 8386823738390578) (lf 11279883)) (node (lf 6589011495) (lf 24184383512) (lf 6589011495) (lf 6589011495)) (node (lf 10891856397) (lf 14595934693452) (lf 10891856397) (lf 10891856397)) (node (lf 32139746991) (lf 6626087655197704) (lf 32139746991) (lf 32139746991))) (node (node (lf 6581132809) (lf 212349) (lf 16383181641808) (lf 6581132809)) (node (lf 7664323093) (lf 17339889242140) (lf 7664323093) (lf 7664323093)) (node (lf 15725791765) (lf 29967833102) (lf 15725791765) (lf 15725791765)) (node (lf 33484548789) (lf 16374323245070) (lf 33484548789) (lf 33484548789))) (node (node (lf 41760395) (lf 50380835) (lf 41760395) (lf 41760395)) (node (lf 49632923) (lf 6415534129699870) (lf 49632923) (lf 49632923)) (node (lf 114379) (lf 17622160179238) (lf 114379) (lf 114379)) (node (lf 6849983639568037948) (lf 6274247689784356) (lf 6849983639568037948) (lf 6849983639568037948)))) (node (node (node (lf 43326085) (lf 217373) (lf 12942106982442) (lf 43326085)) (node (lf 7661178377) (lf 28476192792) (lf 7661178377) (lf 7661178377)) (node (lf 8036632797480068) (lf 17068245708846) (lf 8036632797480068) (lf 8036632797480068)) (node (lf 64872167) (lf 14527778299972) (lf 64872167) (lf 64872167))) (node (node (lf 9434638162336266) (lf 215375) (lf 14318905096248) (lf 9434638162336266)) (node (lf 14914706959) (lf 33336389656) (lf 14914706959) (lf 14914706959)) (node (lf 15146256012428) (lf 15346759126024) (lf 15146256012428) (lf 15146256012428)) (node (lf 29151793) (lf 16785836371976) (lf 29151793) (lf 29151793))) (node (node (lf 19498866824) (lf 51132440) (lf 19498866824) (lf 19498866824)) (node (lf 32932981397) (lf 14042147085340) (lf 32932981397) (lf 32932981397)) (node (lf 45591) (lf 14527765717012) (lf 45591) (lf 45591)) (node (lf 65400551) (lf 6274520420209684) (lf 65400551) (lf 65400551))) (node (node (lf 15281266963598) (lf 33337176160) (lf 15281266963598) (lf 15281266963598)) (node (lf 16793233949) (lf 25811271710) (lf 16793233949) (lf 16793233949)) (node (lf 32815701) (lf 55341104) (lf 32815701) (lf 32815701)) (node (lf 6886012574028577854) (lf 16377276031012) (lf 6886012574028577854) (lf 6886012574028577854)))) (node (node (node (lf 43851399) (lf 207143) (lf 32779563056) (lf 43851399)) (node (lf 31317117577) (lf 17063668104216) (lf 31317117577) (lf 31317117577)) (node (lf 14112033289) (lf 17066620928052) (lf 14112033289) (lf 14112033289)) (node (lf 33481411273) (lf 16798746208360) (lf 33481411273) (lf 33481411273))) (node (node (lf 10615537167) (lf 211297) (lf 16386402865208) (lf 10615537167)) (node (lf 12869161) (lf 28479367192) (lf 12869161) (lf 12869161)) (node (lf 8389164252632206) (lf 29966260232) (lf 8389164252632206) (lf 8389164252632206)) (node (lf 124531) (lf 6624438924614668) (lf 124531) (lf 124531))) (node (node (lf 7121154581) (lf 26218093596) (lf 7121154581) (lf 7121154581)) (node (lf 5588619561984091158) (lf 27430787100) (lf 5588619561984091158) (lf 5588619561984091158)) (node (lf 102039) (lf 14525085546532) (lf 102039) (lf 102039)) (node (lf 34559356661) (lf 12251959419924) (lf 34559356661) (lf 34559356661))) (node (node (lf 20003) (lf 17061789052944) (lf 20003) (lf 20003)) (node (lf 17062194735) (lf 13217537481768) (lf 17062194735) (lf 17062194735)) (node (lf 114335) (lf 14525357653042) (lf 114335) (lf 114335)) (node (lf 33881721) (lf 22040047652) (lf 33881721) (lf 33881721))))) (node (node (node (node (lf 4650039322884967428) (lf 203659) (lf 14315952300070) (lf 4650039322884967428)) (node (lf 15692245060228) (lf 12530067991568) (lf 15692245060228) (lf 15692245060228)) (node (lf 34275683999) (lf 12392904812590) (lf 34275683999) (lf 34275683999)) (node (lf 124611) (lf 31197024312) (lf 124611) (lf 124611))) (node (node (lf 27022135941) (lf 220471) (lf 32779589680) (lf 27022135941)) (node (lf 16103756617354) (lf 34136456216) (lf 16103756617354) (lf 16103756617354)) (node (lf 8177644761352328) (lf 17345812691028) (lf 8177644761352328) (lf 8177644761352328)) (node (lf 28628557) (lf 6273006981097480) (lf 28628557) (lf 28628557))) (node (node (lf 6132957785691270) (lf 202101) (lf 17617452587068) (lf 6132957785691270)) (node (lf 7664330277) (lf 17063668104220) (lf 7664330277) (lf 7664330277)) (node (lf 28105872017) (lf 14521858541582) (lf 28105872017) (lf 28105872017)) (node (lf 6705727369733253172) (lf 9023573314296844) (lf 6705727369733253172) (lf 6705727369733253172))) (node (node (lf 48049811) (lf 33874073724) (lf 48049811) (lf 48049811)) (node (lf 16255314473) (lf 33317503004) (lf 16255314473) (lf 16255314473)) (node (lf 63069) (lf 15349719791654) (lf 63069) (lf 63069)) (node (lf 130811) (lf 14313543737364) (lf 130811) (lf 130811)))) (node (node (node (lf 18092549) (lf 203023) (lf 9020140830095398) (lf 18092549)) (node (lf 15829952975015) (lf 8740312165951504) (lf 15829952975015) (lf 15829952975015)) (node (lf 5840189336398889988) (lf 33868019808) (lf 5840189336398889988) (lf 5840189336398889988)) (node (lf 64342693) (lf 25261293116) (lf 64342693) (lf 64342693))) (node (node (lf 44898955) (lf 206149) (lf 9020279879662642) (lf 44898955)) (node (lf 8468586023) (lf 14043220831256) (lf 8468586023) (lf 8468586023)) (node (lf 5984022775292528652) (lf 17345794850900) (lf 5984022775292528652) (lf 5984022775292528652)) (node (lf 17486886587598) (lf 11700579357704) (lf 17486886587598) (lf 17486886587598))) (node (node (lf 4463113) (lf 221565) (lf 16386402867304) (lf 4463113)) (node (lf 15719492133) (lf 24472742940) (lf 15719492133) (lf 15719492133)) (node (lf 6128982939130169364) (lf 14521860114452) (lf 6128982939130169364) (lf 6128982939130169364)) (node (lf 32943483573) (lf 17611278571534) (lf 32943483573) (lf 32943483573))) (node (node (lf 16005659) (lf 34142519422) (lf 16005659) (lf 16005659)) (node (lf 65896115) (lf 8878440194268190) (lf 65896115) (lf 65896115)) (node (lf 128723) (lf 28364533802) (lf 128723) (lf 128723)) (node (lf 34560404189) (lf 8174203796737060) (lf 34560404189) (lf 34560404189)))) (node (node (node (lf 51726981) (lf 218399) (lf 23905461296) (lf 51726981)) (node (lf 6587435529) (lf 34124347416) (lf 6587435529) (lf 6587435529)) (node (lf 60658375) (lf 14591908161582) (lf 60658375) (lf 60658375)) (node (lf 60657319) (lf 16383606840388) (lf 60657319) (lf 60657319))) (node (node (lf 27552717451) (lf 212309) (lf 16792815695928) (lf 27552717451)) (node (lf 32123999911) (lf 14595394670616) (lf 32123999911) (lf 32123999911)) (node (lf 14918915599) (lf 14523736024072) (lf 14918915599) (lf 14918915599)) (node (lf 28627537) (lf 12937543579656) (lf 28627537) (lf 28627537))) (node (node (lf 27955370120) (lf 26220194840) (lf 27955370120) (lf 27955370120)) (node (lf 16792832795796) (lf 17340694551580) (lf 16792832795796) (lf 16792832795796)) (node (lf 111315) (lf 29969405972) (lf 111315) (lf 111315)) (node (lf 66973415) (lf 12251944214548) (lf 66973415) (lf 66973415))) (node (node (lf 8141329) (lf 19334705168) (lf 8141329) (lf 8141329)) (node (lf 50690741) (lf 13765126950942) (lf 50690741) (lf 50690741)) (node (lf 32815645) (lf 29980392496) (lf 32815645) (lf 32815645)) (node (lf 34560929519) (lf 6626916047021092) (lf 34560929519) (lf 34560929519)))) (node (node (node (lf 6977933276680327) (lf 204075) (lf 15968178829360) (lf 6977933276680327)) (node (lf 15965644998792) (lf 12392068042776) (lf 15965644998792) (lf 15965644998792)) (node (lf 5912387943877872648) (lf 25817563190) (lf 5912387943877872648) (lf 5912387943877872648)) (node (lf 17073763371208) (lf 32002333804) (lf 17073763371208) (lf 17073763371208))) (node (node (lf 4866635143709728266) (lf 218465) (lf 34393348152) (lf 4866635143709728266)) (node (lf 91699) (lf 33317503000) (lf 91699) (lf 91699)) (node (lf 10892384841) (lf 16797518587912) (lf 10892384841) (lf 10892384841)) (node (lf 65923827) (lf 8595176093132812) (lf 65923827) (lf 65923827))) (node (node (lf 4973805503337735172) (lf 50365980) (lf 4973805503337735172) (lf 4973805503337735172)) (node (lf 25683650215) (lf 33336389660) (lf 25683650215) (lf 25683650215)) (node (lf 25473621) (lf 15971281588260) (lf 25473621) (lf 25473621)) (node (lf 34559355609) (lf 13488899518484) (lf 34559355609) (lf 34559355609))) (node (node (lf 10277415441155076) (lf 11564209944592) (lf 10277415441155076) (lf 10277415441155076)) (node (lf 50691759) (lf 7190141419416616) (lf 50691759) (lf 50691759)) (node (lf 58981) (lf 15972895871026) (lf 58981) (lf 58981)) (node (lf 17346916961) (lf 7331290688813092) (lf 17346916961) (lf 17346916961))))) (node (node (node (node (lf 99973) (lf 222127) (lf 17614499766310) (lf 99973)) (node (lf 5299825684777029154) (lf 12388858357776) (lf 5299825684777029154) (lf 5299825684777029154)) (node (lf 34410429628) (lf 17065829265454) (lf 34410429628) (lf 34410429628)) (node (lf 27576901) (lf 32002333752) (lf 27576901) (lf 27576901))) (node (node (lf 7048438653193348) (lf 205113) (lf 12943168139314) (lf 7048438653193348)) (node (lf 25412586125) (lf 23379074072) (lf 25412586125) (lf 25412586125)) (node (lf 20748875) (lf 34141699168) (lf 20748875) (lf 20748875)) (node (lf 33349227) (lf 5851894024521736) (lf 33349227) (lf 33349227))) (node (node (lf 7259959083474566) (lf 213369) (lf 8388199738548286) (lf 7259959083474566)) (node (lf 8201201173) (lf 11979749609500) (lf 8201201173) (lf 8201201173)) (node (lf 28105609360) (lf 14523737596942) (lf 28105609360) (lf 28105609360)) (node (lf 34021435093) (lf 6626363338413070) (lf 34021435093) (lf 34021435093))) (node (node (lf 12528190825606) (lf 26218119214) (lf 12528190825606) (lf 12528190825606)) (node (lf 10985778093516840) (lf 17488603052060) (lf 10985778093516840) (lf 10985778093516840)) (node (lf 38427) (lf 15971282112550) (lf 38427) (lf 38427)) (node (lf 16809519725) (lf 8600949602963476) (lf 16809519725) (lf 16809519725)))) (node (node (node (lf 9710085) (lf 199957) (lf 17614499797030) (lf 9710085)) (node (lf 86569) (lf 45103128) (lf 86569) (lf 86569)) (node (lf 27567426181) (lf 6415948594047022) (lf 27567426181) (lf 27567426181)) (node (lf 27577895) (lf 16795921606716) (lf 27577895) (lf 27577895))) (node (node (lf 44906123) (lf 214345) (lf 8389847395389490) (lf 44906123)) (node (lf 14914708015) (lf 17066889341976) (lf 14914708015) (lf 14914708015)) (node (lf 28105348749) (lf 58500656) (lf 28105348749) (lf 28105348749)) (node (lf 17486885526702) (lf 14311925768200) (lf 17486885526702) (lf 17486885526702))) (node (node (lf 10884489741) (lf 215423) (lf 17624163474540) (lf 10884489741)) (node (lf 25414690469) (lf 27693980700) (lf 25414690469) (lf 25414690469)) (node (lf 8600134121530564) (lf 28358762516) (lf 8600134121530564) (lf 8600134121530564)) (node (lf 8742593090398388) (lf 7329639273875476) (lf 8742593090398388) (lf 8742593090398388))) (node (node (lf 8194894349) (lf 26894712904) (lf 8194894349) (lf 8194894349)) (node (lf 65889963) (lf 12390737405982) (lf 65889963) (lf 65889963)) (node (lf 128667) (lf 14526160865322) (lf 128667) (lf 128667)) (node (lf 17626208790748) (lf 11704337454116) (lf 17626208790748) (lf 17626208790748)))) (node (node (node (lf 10228231) (lf 199973) (lf 16379155080240) (lf 10228231)) (node (lf 14103628297) (lf 12390725860376) (lf 14103628297) (lf 14103628297)) (node (lf 60657287) (lf 12531129150516) (lf 60657287) (lf 60657287)) (node (lf 31773285) (lf 28374521936) (lf 31773285) (lf 31773285))) (node (node (lf 27560059533) (lf 221525) (lf 16793889441848) (lf 27560059533)) (node (lf 25681546895) (lf 14183613110296) (lf 25681546895) (lf 25681546895)) (node (lf 6020685853485730830) (lf 15349711927304) (lf 6020685853485730830) (lf 6020685853485730830)) (node (lf 28615217) (lf 7331836686534664) (lf 28615217) (lf 28615217))) (node (node (lf 40708755) (lf 27700010008) (lf 40708755) (lf 40708755)) (node (lf 8470687283) (lf 14592710305820) (lf 8470687283) (lf 8470687283)) (node (lf 111255) (lf 14522132745252) (lf 111255) (lf 111255)) (node (lf 127609) (lf 15962810114068) (lf 127609) (lf 127609))) (node (node (lf 25443857) (lf 12388846809104) (lf 25443857) (lf 25443857)) (node (lf 66419381) (lf 17338547093534) (lf 66419381) (lf 66419381)) (node (lf 33880910028) (lf 58513456) (lf 33880910028) (lf 33880910028)) (node (lf 9024756340341950) (lf 8175028430464036) (lf 9024756340341950) (lf 9024756340341950)))) (node (node (node (lf 9808654857) (lf 198961) (lf 15968447265840) (lf 9808654857)) (node (lf 20484589372426) (lf 22573764632) (lf 20484589372426) (lf 20484589372426)) (node (lf 31325523593) (lf 17479207796790) (lf 31325523593) (lf 31325523593)) (node (lf 17073763356840) (lf 16799551514734) (lf 17073763356840) (lf 17073763356840))) (node (node (lf 27821153931) (lf 209251) (lf 8386962519522364) (lf 27821153931)) (node (lf 10774258872239122) (lf 17488066179096) (lf 10774258872239122) (lf 10774258872239122)) (node (lf 21274185) (lf 28356665356) (lf 21274185) (lf 21274185)) (node (lf 8813030826419378) (lf 17611010105356) (lf 8813030826419378) (lf 8813030826419378))) (node (node (lf 28635900549) (lf 51167260) (lf 28635900549) (lf 28635900549)) (node (lf 13081309170838) (lf 26868748316) (lf 13081309170838) (lf 13081309170838)) (node (lf 25473609) (lf 16383598451748) (lf 25473609) (lf 25473609)) (node (lf 17625670871256) (lf 16787446984724) (lf 17625670871256) (lf 17625670871256))) (node (node (lf 10280715586651140) (lf 25807566864) (lf 10280715586651140) (lf 10280715586651140)) (node (lf 25954184863) (lf 25813893160) (lf 25954184863) (lf 25954184863)) (node (lf 58987) (lf 16795918985266) (lf 58987) (lf 58987)) (node (lf 34560932545) (lf 8597928093448228) (lf 34560932545) (lf 34560932545))))) (node (node (node (node (lf 75403) (lf 206089) (lf 14315952304166) (lf 75403)) (node (lf 24606232199) (lf 25807601680) (lf 24606232199) (lf 24606232199)) (node (lf 67207868) (lf 24472764470) (lf 67207868) (lf 67207868)) (node (lf 28625445) (lf 34418262072) (lf 28625445) (lf 28625445))) (node (node (lf 71179) (lf 207165) (lf 16379155083314) (lf 71179)) (node (lf 25278370956) (lf 13768073439256) (lf 25278370956) (lf 25278370956)) (node (lf 54367883) (lf 7262026287585352) (lf 54367883) (lf 54367883)) (node (lf 29138479) (lf 6625950216243208) (lf 29138479) (lf 29138479))) (node (node (lf 4464141) (lf 219513) (lf 17618526328900) (lf 4464141)) (node (lf 15717393941) (lf 14041341775900) (lf 15717393941) (lf 15717393941)) (node (lf 108227) (lf 14525348215822) (lf 108227) (lf 108227)) (node (lf 34022484693) (lf 8386131711779854) (lf 34022484693) (lf 34022484693))) (node (node (lf 14955017) (lf 17343527843892) (lf 14955017) (lf 14955017)) (node (lf 50166427) (lf 11566103679006) (lf 50166427) (lf 50166427)) (node (lf 113363) (lf 16383598976038) (lf 113363) (lf 113363)) (node (lf 16805837373) (lf 17612083877908) (lf 16805837373) (lf 16805837373)))) (node (node (node (lf 39129733) (lf 213273) (lf 8597241703982122) (lf 39129733)) (node (lf 14103629349) (lf 50346008) (lf 14103629349) (lf 14103629349)) (node (lf 30789700229) (lf 12530323844142) (lf 30789700229) (lf 30789700229)) (node (lf 62771943) (lf 17622165946428) (lf 62771943) (lf 62771943))) (node (node (lf 10342375949) (lf 216397) (lf 16791473543218) (lf 10342375949)) (node (lf 14910510607) (lf 27430787096) (lf 14910510607) (lf 14910510607)) (node (lf 29717011085) (lf 15343537888264) (lf 29717011085) (lf 29717011085)) (node (lf 29153873) (lf 8597237140579336) (lf 29153873) (lf 29153873))) (node (node (lf 19499129481) (lf 26210218000) (lf 19499129481) (lf 19499129481)) (node (lf 32930883237) (lf 33868019740) (lf 32930883237) (lf 32930883237)) (node (lf 8600133718083732) (lf 29969379348) (lf 8600133718083732) (lf 8600133718083732)) (node (lf 31780407) (lf 11427312061460) (lf 31780407) (lf 31780407))) (node (node (lf 5155429569463331854) (lf 17482178690124) (lf 5155429569463331854) (lf 5155429569463331854)) (node (lf 17205419922586) (lf 8949358694788126) (lf 17205419922586) (lf 17205419922586)) (node (lf 25475661) (lf 16795916888106) (lf 25475661) (lf 25475661)) (node (lf 17419646122172) (lf 12941289087012) (lf 17419646122172) (lf 17419646122172)))) (node (node (node (lf 39654023) (lf 208165) (lf 27938287664) (lf 39654023)) (node (lf 14107824649) (lf 14039999593496) (lf 14107824649) (lf 14107824649)) (node (lf 9816541705) (lf 14042957649972) (lf 9816541705) (lf 9816541705)) (node (lf 6489412817325690920) (lf 31193880680) (lf 6489412817325690920) (lf 6489412817325690920))) (node (node (lf 14041896524426) (lf 210267) (lf 16383181627448) (lf 14041896524426)) (node (lf 13080233331854) (lf 14596199980056) (lf 13080233331854) (lf 13080233331854)) (node (lf 32132404879) (lf 15352396292104) (lf 32132404879) (lf 32132404879)) (node (lf 12956659814027344) (lf 8599298724896776) (lf 12956659814027344) (lf 12956659814027344))) (node (node (lf 47003283) (lf 33874049048) (lf 47003283) (lf 47003283)) (node (lf 8470687255) (lf 14592978742300) (lf 8470687255) (lf 8470687255)) (node (lf 114375) (lf 14523743364132) (lf 114375) (lf 114375)) (node (lf 6777925770117427256) (lf 17612083847188) (lf 6777925770117427256) (lf 6777925770117427256))) (node (node (lf 25440785) (lf 14038120542224) (lf 25440785) (lf 25440785)) (node (lf 34007775917) (lf 8954169058195486) (lf 34007775917) (lf 34007775917)) (node (lf 65119) (lf 34418262064) (lf 65119) (lf 65119)) (node (lf 131713) (lf 9019453366887460) (lf 131713) (lf 131713)))) (node (node (node (lf 4758337233296296964) (lf 197939) (lf 16383181627440) (lf 4758337233296296964)) (node (lf 10492233332311050) (lf 24472742936) (lf 10492233332311050) (lf 10492233332311050)) (node (lf 31329718981) (lf 14183642995788) (lf 31329718981) (lf 31329718981)) (node (lf 32299627) (lf 5005819820644360) (lf 32299627) (lf 32299627))) (node (node (lf 23529857679) (lf 207213) (lf 8177093236006972) (lf 23529857679)) (node (lf 47539859) (lf 11978407427100) (lf 47539859) (lf 47539859)) (node (lf 21273161) (lf 14526153000972) (lf 21273161) (lf 21273161)) (node (lf 16808995429) (lf 16786373242892) (lf 16808995429) (lf 16808995429))) (node (node (lf 14592727393412) (lf 13423693290526) (lf 14592727393412) (lf 14592727393412)) (node (lf 16930540702870) (lf 17482160576540) (lf 16930540702870) (lf 16930540702870)) (node (lf 23368217) (lf 17622159654948) (lf 23368217) (lf 23368217)) (node (lf 128635) (lf 12939154192404) (lf 128635) (lf 128635))) (node (node (lf 24337795717) (lf 19352533008) (lf 24337795717) (lf 24337795717)) (node (lf 50163375) (lf 7473128226723880) (lf 50163375) (lf 50163375)) (node (lf 120549) (lf 28369254456) (lf 120549) (lf 120549)) (node (lf 17695063011520) (lf 8599302482993188) (lf 17695063011520) (lf 17695063011520)))))) (node (node (node (node (node (lf 5637) (lf 199555) (lf 6626366559638566) (lf 5637)) (node (lf 15692245061797) (lf 13216725880848) (lf 15692245061797) (lf 15692245061797)) (node (lf 66944671) (lf 8883526777761832) (lf 66944671) (lf 66944671)) (node (lf 118467) (lf 28374507576) (lf 118467) (lf 118467))) (node (node (lf 27022135943) (lf 212277) (lf 16798721298480) (lf 27022135943)) (node (lf 61692587) (lf 28499290136) (lf 61692587) (lf 61692587)) (node (lf 8177645701663940) (lf 17345007384654) (lf 8177645701663940) (lf 8177645701663940)) (node (lf 62772907) (lf 6624438387743752) (lf 62772907) (lf 62772907))) (node (node (lf 23529856647) (lf 215409) (lf 9023167439884348) (lf 23529856647)) (node (lf 16654588274322) (lf 14039999593500) (lf 16654588274322) (lf 16654588274322)) (node (lf 25469457) (lf 16795909023756) (lf 25469457) (lf 25469457)) (node (lf 6705727369736931380) (lf 9021511729979404) (lf 6705727369736931380) (lf 6705727369736931380))) (node (node (lf 14430743) (lf 17343522076702) (lf 14430743) (lf 14430743)) (node (lf 16255315497) (lf 17070915889180) (lf 16255315497) (lf 16255315497)) (node (lf 33342990536) (lf 28363485222) (lf 33342990536) (lf 33342990536)) (node (lf 129787) (lf 8598063384919060) (lf 129787) (lf 129787)))) (node (node (node (lf 3412485) (lf 206093) (lf 8175715893671974) (lf 3412485)) (node (lf 31050256007) (lf 14038125811728) (lf 31050256007) (lf 31050256007)) (node (lf 100933) (lf 28499296340) (lf 100933) (lf 100933)) (node (lf 61196997) (lf 15972898492476) (lf 61196997) (lf 61196997))) (node (node (lf 19668491) (lf 200005) (lf 8597929972496434) (lf 19668491)) (node (lf 8468586027) (lf 17066620905496) (lf 8468586027) (lf 8468586027)) (node (lf 14651005453) (lf 8881057708419148) (lf 14651005453) (lf 14651005453)) (node (lf 34288291535) (lf 7329775102217224) (lf 34288291535) (lf 34288291535))) (node (node (lf 10876100105) (lf 213919) (lf 17620136941648) (lf 10876100105)) (node (lf 15718443557) (lf 17477328719900) (lf 15718443557) (lf 15718443557)) (node (lf 6128983214411523140) (lf 16383592684558) (lf 6128983214411523140) (lf 6128983214411523140)) (node (lf 34021427925) (lf 17611278544910) (lf 34021427925) (lf 34021427925))) (node (node (lf 81563) (lf 50380867) (lf 81563) (lf 81563)) (node (lf 65895083) (lf 13217534860318) (lf 65895083) (lf 65895083)) (node (lf 128735) (lf 28364529706) (lf 128735) (lf 128735)) (node (lf 6849983638762731580) (lf 11429459545124) (lf 6849983638762731580) (lf 6849983638762731580)))) (node (node (node (lf 51714693) (lf 220445) (lf 9020141366966314) (lf 51714693)) (node (lf 14107824679) (lf 25180184) (lf 14107824679) (lf 14107824679)) (node (lf 101959) (lf 17343123617838) (lf 101959) (lf 101959)) (node (lf 62770887) (lf 15971289976900) (lf 62770887) (lf 62770887))) (node (node (lf 9434638161548292) (lf 216399) (lf 15968178829368) (lf 9434638161548292)) (node (lf 5444222897855679502) (lf 33873262616) (lf 5444222897855679502) (lf 5444222897855679502)) (node (lf 15145852569740) (lf 14522662278152) (lf 15145852569740) (lf 15145852569740)) (node (lf 33873457) (lf 17610473238536) (lf 33873457) (lf 33873457))) (node (node (lf 14313150027912) (lf 26213891096) (lf 14313150027912) (lf 14313150027912)) (node (lf 32930876053) (lf 14179586563100) (lf 32930876053) (lf 32930876053)) (node (lf 60999) (lf 15971277393940) (lf 60999) (lf 60999)) (node (lf 65400503) (lf 11702189970452) (lf 65400503) (lf 65400503))) (node (node (lf 15281266961550) (lf 33874049120) (lf 15281266961550) (lf 15281266961550)) (node (lf 42428819484) (lf 17068241514526) (lf 42428819484) (lf 42428819484)) (node (lf 24422941) (lf 58486832) (lf 24422941) (lf 24422941)) (node (lf 6886012574026480702) (lf 16789594464292) (lf 6886012574026480702) (lf 6886012574026480702)))) (node (node (node (lf 52240007) (lf 197931) (lf 34393321520) (lf 52240007)) (node (lf 22726396040) (lf 17338547059736) (lf 22726396040) (lf 22726396040)) (node (lf 14114132489) (lf 17341499883572) (lf 14114132489) (lf 14114132489)) (node (lf 33481411241) (lf 16798749354088) (lf 33481411241) (lf 33481411241))) (node (node (lf 4865508142411944966) (lf 213345) (lf 17623358165048) (lf 4865508142411944966)) (node (lf 12869137) (lf 17070915889176) (lf 12869137) (lf 12869137)) (node (lf 8389164252630158) (lf 16383591111688) (lf 8389164252630158) (lf 8389164252630158)) (node (lf 30729779) (lf 7328126371634188) (lf 30729779) (lf 30729779))) (node (node (lf 11416121877) (lf 26219669532) (lf 11416121877) (lf 11416121877)) (node (lf 5588619149531696150) (lf 27699223580) (lf 5588619149531696150) (lf 5588619149531696150)) (node (lf 126615) (lf 15349719267364) (lf 126615) (lf 126615)) (node (lf 33485089513) (lf 8597238751192084) (lf 33485089513) (lf 33485089513))) (node (node (lf 22051) (lf 17336668008464) (lf 22051) (lf 22051)) (node (lf 17062194719) (lf 13218342791208) (lf 17062194719) (lf 17062194719)) (node (lf 6345578553394901072) (lf 14526162962482) (lf 6345578553394901072) (lf 6345578553394901072)) (node (lf 17347441249) (lf 16377276035108) (lf 17347441249) (lf 17347441249))))) (node (node (node (node (lf 69253) (lf 205711) (lf 15965226033190) (lf 69253)) (node (lf 85543) (lf 25814966288) (lf 85543) (lf 85543)) (node (lf 34275679903) (lf 12530343767086) (lf 34275679903) (lf 34275679903)) (node (lf 16661580728514) (lf 55367736) (lf 16661580728514) (lf 16661580728514))) (node (node (lf 27022140041) (lf 198969) (lf 34393348144) (lf 27022140041)) (node (lf 25412589221) (lf 12392873352216) (lf 25412589221) (lf 25412589221)) (node (lf 8177645701663880) (lf 17483251645524) (lf 8177645701663880) (lf 8177645701663880)) (node (lf 32823885) (lf 10188750858248) (lf 32823885) (lf 32823885))) (node (node (lf 7258857692533894) (lf 205173) (lf 9023579756747836) (lf 7258857692533894)) (node (lf 7664330261) (lf 17338547059740) (lf 7664330261) (lf 7664330261)) (node (lf 28105347729) (lf 15346760698894) (lf 28105347729) (lf 28105347729)) (node (lf 34022484723) (lf 6274107298039822) (lf 34022484723) (lf 34022484723))) (node (node (lf 41758343) (lf 13424502794286) (lf 41758343) (lf 41758343)) (node (lf 16255314457) (lf 33855422492) (lf 16255314457) (lf 16255314457)) (node (lf 47643) (lf 15349988228134) (lf 47643) (lf 47643)) (node (lf 128755) (lf 8599300335509524) (lf 128755) (lf 128755)))) (node (node (node (lf 5511685) (lf 204047) (lf 8177090283216934) (lf 5511685)) (node (lf 15828877659782) (lf 8883523556536336) (lf 15828877659782) (lf 15828877659782)) (node (lf 5840189336935760900) (lf 34136456288) (lf 5840189336935760900) (lf 5840189336935760900)) (node (lf 60132005) (lf 29979891772) (lf 60132005) (lf 60132005))) (node (node (lf 53287563) (lf 209221) (lf 8598479728314418) (lf 53287563)) (node (lf 6589009423) (lf 14180660309016) (lf 6589009423) (lf 6589009423)) (node (lf 5984586550283113484) (lf 17483234328660) (lf 5984586550283113484) (lf 5984586550283113484)) (node (lf 17486886587566) (lf 7330049980126216) (lf 17486886587566) (lf 17486886587566))) (node (node (lf 6581131785) (lf 210303) (lf 17623358167144) (lf 6581131785)) (node (lf 15719492117) (lf 50419740) (lf 15719492117) (lf 15719492117)) (node (lf 32940337813) (lf 14522128550932) (lf 32940337813) (lf 32940337813)) (node (lf 8883537143515348) (lf 6274108103346196) (lf 8883537143515348) (lf 8883537143515348))) (node (node (lf 7612941) (lf 14045667956808) (lf 7612941) (lf 7612941)) (node (lf 50157211) (lf 8948808938970142) (lf 50157211) (lf 50157211)) (node (lf 108187) (lf 29975146538) (lf 108187) (lf 108187)) (node (lf 34560404157) (lf 8385310030842916) (lf 34560404157) (lf 34560404157)))) (node (node (node (lf 6907426824589445) (lf 220447) (lf 12943168136240) (lf 6907426824589445)) (node (lf 14105727525) (lf 11566088993816) (lf 14105727525) (lf 14105727525)) (node (lf 52792967) (lf 17340694577198) (lf 52792967) (lf 52792967)) (node (lf 8671741968485542) (lf 16795923703876) (lf 8671741968485542) (lf 8671741968485542))) (node (node (lf 27560057483) (lf 214357) (lf 17617452562488) (lf 27560057483)) (node (lf 25681548943) (lf 26868748312) (lf 25681548943) (lf 25681548943)) (node (lf 6020685853485732934) (lf 28355620872) (lf 6020685853485732934) (lf 6020685853485732934)) (node (lf 28627505) (lf 8386818101245960) (lf 28627505) (lf 28627505))) (node (node (lf 75283) (lf 51216408) (lf 75283) (lf 75283)) (node (lf 16791892478100) (lf 17478134029340) (lf 16791892478100) (lf 16791892478100)) (node (lf 114393) (lf 16383594257428) (lf 114393) (lf 114393)) (node (lf 66973367) (lf 19878928404) (lf 66973367) (lf 66973367))) (node (node (lf 25443869) (lf 10877012553744) (lf 25443869) (lf 25443869)) (node (lf 50690733) (lf 14177443814430) (lf 50690733) (lf 50690733)) (node (lf 58043085) (lf 28371355696) (lf 58043085) (lf 58043085)) (node (lf 34560929471) (lf 6697284791723044) (lf 34560929471) (lf 34560929471)))) (node (node (node (lf 70153) (lf 207147) (lf 25261275184) (lf 70153)) (node (lf 31182900360) (lf 25813864472) (lf 31182900360) (lf 31182900360)) (node (lf 28104298181) (lf 17068247806006) (lf 28104298181) (lf 28104298181)) (node (lf 17073763371176) (lf 32804497516) (lf 17073763371176) (lf 17073763371176))) (node (node (lf 4866635143709728262) (lf 220075) (lf 17624163474488) (lf 4866635143709728262)) (node (lf 10770135703634962) (lf 33855422488) (lf 10770135703634962) (lf 10770135703634962)) (node (lf 13040393805) (lf 17622152314888) (lf 13040393805) (lf 13040393805)) (node (lf 64349875) (lf 6274107029604364) (lf 64349875) (lf 64349875))) (node (node (lf 4974933052512019460) (lf 51216412) (lf 4974933052512019460) (lf 4974933052512019460)) (node (lf 33201942195) (lf 33873262620) (lf 33201942195) (lf 33201942195)) (node (lf 23374409) (lf 15972892200996) (lf 23374409) (lf 23374409)) (node (lf 34559349465) (lf 14313536385044) (lf 34559349465) (lf 34559349465))) (node (node (lf 10280715587439138) (lf 23123212304) (lf 10280715587439138) (lf 10280715587439138)) (node (lf 50691743) (lf 7471616398224424) (lf 50691743) (lf 50691743)) (node (lf 54887) (lf 28366657586) (lf 54887) (lf 54887)) (node (lf 33880673) (lf 8175715625236516) (lf 33880673) (lf 33880673))))) (node (node (node (node (lf 71303) (lf 198921) (lf 12254361707558) (lf 71303)) (node (lf 5299825134215644166) (lf 8738113142679568) (lf 5299825134215644166) (lf 5299825134215644166)) (node (lf 34410429628) (lf 25817077812) (lf 34410429628) (lf 34410429628)) (node (lf 27576869) (lf 32804497464) (lf 27576869) (lf 27576869))) (node (node (lf 13766479907972) (lf 198973) (lf 13492926050354) (lf 13766479907972)) (node (lf 12942525941900) (lf 17340694551576) (lf 12942525941900) (lf 12942525941900)) (node (lf 54368971) (lf 17350644529272) (lf 54368971) (lf 54368971)) (node (lf 33349223) (lf 11288260397064) (lf 33349223) (lf 33349223))) (node (node (lf 7259959083209862) (lf 214393) (lf 9023580025183294) (lf 7259959083209862)) (node (lf 15719492147) (lf 12529507520540) (lf 15719492147) (lf 15719492147)) (node (lf 28105085072) (lf 28357193742) (lf 28105085072) (lf 28105085072)) (node (lf 34021435061) (lf 12938336296974) (lf 34021435061) (lf 34021435061))) (node (node (lf 6564361) (lf 17480965225518) (lf 6564361) (lf 6564361)) (node (lf 10985778093516824) (lf 6133646834028574) (lf 10985778093516824) (lf 10985778093516824)) (node (lf 63003) (lf 15972892725286) (lf 63003) (lf 63003)) (node (lf 16809515581) (lf 9023162071175188) (lf 16809515581) (lf 16809515581)))) (node (node (node (lf 18098693) (lf 202005) (lf 12942094393386) (lf 18098693)) (node (lf 6587436581) (lf 23365957656) (lf 6587436581) (lf 6587436581)) (node (lf 28641168005) (lf 13218344364078) (lf 28641168005) (lf 28641168005)) (node (lf 29150759) (lf 17617452574268) (lf 29150759) (lf 29150759))) (node (node (lf 53302923) (lf 216393) (lf 8600953629495346) (lf 53302923)) (node (lf 14911036943) (lf 17341768297496) (lf 14911036943) (lf 14911036943)) (node (lf 27567950477) (lf 14518635730952) (lf 27567950477) (lf 27567950477)) (node (lf 8953285932850350) (lf 15961199501320) (lf 8953285932850350) (lf 8953285932850350))) (node (node (lf 12853769) (lf 217471) (lf 17624968783980) (lf 12853769)) (node (lf 25414690453) (lf 28499290140) (lf 25414690453) (lf 25414690453)) (node (lf 7755433910044820) (lf 29969375252) (lf 7755433910044820) (lf 7755433910044820)) (node (lf 8883330578753716) (lf 8596276678510612) (lf 8883330578753716) (lf 8883330578753716))) (node (node (lf 5119330265992800268) (lf 17344202864712) (lf 5119330265992800268) (lf 5119330265992800268)) (node (lf 13081980261530) (lf 13218608606238) (lf 13081980261530) (lf 13081980261530)) (node (lf 8811378329097370) (lf 14527771484202) (lf 8811378329097370) (lf 8811378329097370)) (node (lf 17626208790716) (lf 8596691142857764) (lf 17626208790716) (lf 17626208790716)))) (node (node (node (lf 10231303) (lf 202021) (lf 16791473513520) (lf 10231303)) (node (lf 7663276553) (lf 12528165338136) (lf 7663276553) (lf 7663276553)) (node (lf 8106588688450694) (lf 14594346100788) (lf 8106588688450694) (lf 8106588688450694)) (node (lf 31773257) (lf 29985134672) (lf 31773257) (lf 31773257))) (node (node (lf 27560057477) (lf 210263) (lf 17618526308408) (lf 27560057477)) (node (lf 32128196263) (lf 14595931543576) (lf 32128196263) (lf 32128196263)) (node (lf 32132931275) (lf 14525346642952) (lf 32132931275) (lf 32132931275)) (node (lf 33870385) (lf 8177086256685064) (lf 33870385) (lf 33870385))) (node (node (lf 47000211) (lf 28505319448) (lf 47000211) (lf 47000211)) (node (lf 7664854567) (lf 24184383516) (lf 7664854567) (lf 7664854567)) (node (lf 108231) (lf 15346766466084) (lf 108231) (lf 108231)) (node (lf 16271069753) (lf 19892559892) (lf 16271069753) (lf 16271069753))) (node (node (lf 7614993) (lf 12526286286864) (lf 7614993) (lf 7614993)) (node (lf 66419373) (lf 17475986571294) (lf 66419373) (lf 66419373)) (node (lf 114271) (lf 32002333744) (lf 114271) (lf 114271)) (node (lf 9024756338244798) (lf 12254106903588) (lf 9024756338244798) (lf 9024756338244798)))) (node (node (node (lf 4757210232804084740) (lf 201009) (lf 17618526308400) (lf 4757210232804084740)) (node (lf 20492643227170) (lf 17065010286616) (lf 20492643227170) (lf 20492643227170)) (node (lf 29180138181) (lf 14045667170376) (lf 29180138181) (lf 29180138181)) (node (lf 17073762832552) (lf 16799554660462) (lf 17073762832552) (lf 17073762832552))) (node (node (lf 21378702983) (lf 209257) (lf 9020281221839932) (lf 21378702983)) (node (lf 10774259140674578) (lf 17488603052056) (lf 10774259140674578) (lf 10774259140674578)) (node (lf 25469519) (lf 29967278092) (lf 25469519) (lf 25469519)) (node (lf 125557) (lf 12250872046604) (lf 125557) (lf 125557))) (node (node (lf 24198325380) (lf 33337176092) (lf 24198325380) (lf 24198325380)) (node (lf 16930540709030) (lf 17481623703580) (lf 16930540709030) (lf 16930540709030)) (node (lf 31769177) (lf 16385209064484) (lf 31769177) (lf 31769177)) (node (lf 17144231350488) (lf 17612083851284) (lf 17144231350488) (lf 17144231350488))) (node (node (lf 24338846373) (lf 14038120544272) (lf 24338846373) (lf 24338846373)) (node (lf 34276212407) (lf 17068244135976) (lf 34276212407) (lf 34276212407)) (node (lf 58947) (lf 16797529598002) (lf 58947) (lf 58947)) (node (lf 34560930497) (lf 9020140561659940) (lf 34560930497) (lf 34560930497))))) (node (node (node (node (lf 99979) (lf 208137) (lf 15965226037286) (lf 99979)) (node (lf 31052354215) (lf 17068237844496) (lf 31052354215) (lf 31052354215)) (node (lf 35395) (lf 17066903007286) (lf 35395) (lf 35395)) (node (lf 30722629) (lf 14525360274492) (lf 30722629) (lf 30722629))) (node (node (lf 3938827) (lf 208189) (lf 16791473516594) (lf 3938827)) (node (lf 12942525941900) (lf 14042952394776) (lf 12942525941900) (lf 12942525941900)) (node (lf 8247326714725514) (lf 14045642004552) (lf 8247326714725514) (lf 8247326714725514)) (node (lf 17074789935) (lf 8174062599686152) (lf 17074789935) (lf 17074789935))) (node (node (lf 6581132813) (lf 221561) (lf 15970864255056) (lf 6581132813)) (node (lf 8202250789) (lf 14591099686940) (lf 8202250789) (lf 8202250789)) (node (lf 124627) (lf 15349981936654) (lf 124627) (lf 124627)) (node (lf 34022484661) (lf 8597237945885710) (lf 34022484661) (lf 34022484661))) (node (node (lf 5047131659050690568) (lf 14044993460278) (lf 5047131659050690568) (lf 5047131659050690568)) (node (lf 65896125) (lf 8948396622106654) (lf 65896125) (lf 65896125)) (node (lf 113355) (lf 16385209588774) (lf 113355) (lf 113355)) (node (lf 6849983639570143324) (lf 9023574388038676) (lf 6849983639570143324) (lf 6849983639570143324)))) (node (node (node (lf 43324037) (lf 214297) (lf 13491852308522) (lf 43324037)) (node (lf 7663276583) (lf 26862434328) (lf 7663276583) (lf 7663276583)) (node (lf 7473132551373956) (lf 8878992097569838) (lf 7473132551373956) (lf 7473132551373956)) (node (lf 64869095) (lf 14527776727102) (lf 64869095) (lf 64869095))) (node (node (lf 9431338016052228) (lf 218445) (lf 8601365946358834) (lf 9431338016052228)) (node (lf 8468057615) (lf 27699223576) (lf 8468057615) (lf 8468057615)) (node (lf 15146256012484) (lf 14519709476872) (lf 15146256012484) (lf 15146256012484)) (node (lf 29153841) (lf 12937530994696) (lf 29153841) (lf 29153841))) (node (node (lf 28089589389) (lf 26210220048) (lf 28089589389) (lf 28089589389)) (node (lf 32930883221) (lf 34136456220) (lf 32930883221) (lf 32930883221)) (node (lf 48729) (lf 14525081352212) (lf 48729) (lf 48729)) (node (lf 33353271) (lf 6626089265810452) (lf 33353271) (lf 33353271))) (node (node (lf 25677344399) (lf 27700019278) (lf 25677344399) (lf 25677344399)) (node (lf 17205148865690) (lf 13769706606622) (lf 17205148865690) (lf 17205148865690)) (node (lf 32817757) (lf 17620550615082) (lf 32817757) (lf 32817757)) (node (lf 17626207205564) (lf 14315683864612) (lf 17626207205564) (lf 17626207205564)))) (node (node (node (lf 43848327) (lf 197927) (lf 31165804592) (lf 43848327)) (node (lf 22726658697) (lf 14177439071256) (lf 22726658697) (lf 22726658697)) (node (lf 14112034313) (lf 14180396604468) (lf 14112034313) (lf 14112034313)) (node (lf 33481412297) (lf 31197026408) (lf 33481412297) (lf 33481412297))) (node (node (lf 14041895736452) (lf 212315) (lf 16795500060728) (lf 14041895736452)) (node (lf 16378768215182) (lf 27674057752) (lf 16378768215182) (lf 16378768215182)) (node (lf 32132402831) (lf 15971274248200) (lf 32132402831) (lf 32132402831)) (node (lf 12956659814015024) (lf 9021511193108488) (lf 12956659814015024) (lf 12956659814015024))) (node (node (lf 7400970914441363) (lf 34142485528) (lf 7400970914441363) (lf 7400970914441363)) (node (lf 15988453943) (lf 24452819996) (lf 15988453943) (lf 15988453943)) (node (lf 126687) (lf 15348377084964) (lf 126687) (lf 126687)) (node (lf 6777679273082794040) (lf 12251945788436) (lf 6777679273082794040) (lf 6777679273082794040))) (node (node (lf 19795243184144) (lf 14175560019984) (lf 19795243184144) (lf 19795243184144)) (node (lf 34006723245) (lf 14591658600488) (lf 34006723245) (lf 34006723245)) (node (lf 48671) (lf 28366630962) (lf 48671) (lf 48671)) (node (lf 17347443321) (lf 12941289091108) (lf 17347443321) (lf 17347443321)))) (node (node (node (lf 4758337233298133510) (lf 199987) (lf 16795500060720) (lf 4758337233298133510)) (node (lf 45963947) (lf 50419736) (lf 45963947) (lf 45963947)) (node (lf 31325522569) (lf 14595959859276) (lf 31325522569) (lf 31325522569)) (node (lf 28628523) (lf 9638992943112) (lf 28628523) (lf 28628523))) (node (node (lf 27824824975) (lf 209261) (lf 14318912446524) (lf 27824824975)) (node (lf 63793843) (lf 12390725860380) (lf 63793843) (lf 63793843)) (node (lf 25469517) (lf 14527763619852) (lf 25469517) (lf 25469517)) (node (lf 16808995413) (lf 17611010109452) (lf 16808995413) (lf 16808995413))) (node (node (lf 14592727393412) (lf 26222869534) (lf 14592727393412) (lf 14592727393412)) (node (lf 7664855593) (lf 14596199980060) (lf 7664855593) (lf 7664855593)) (node (lf 31765017) (lf 14522670142502) (lf 31765017) (lf 31765017)) (node (lf 33356411) (lf 8386819711858708) (lf 33356411) (lf 33356411))) (node (node (lf 30783394469) (lf 17061789054992) (lf 30783394469) (lf 30783394469)) (node (lf 50163359) (lf 8740315387177000) (lf 50163359) (lf 50163359)) (node (lf 124645) (lf 29979867192) (lf 124645) (lf 124645)) (node (lf 17695063011520) (lf 9023164218658852) (lf 17695063011520) (lf 17695063011520)))))) (node (node (node (node (node (lf 5639) (lf 201607) (lf 22294847526) (lf 5639)) (node (lf 15691170269828) (lf 11980312173584) (lf 15691170269828) (lf 15691170269828)) (node (lf 25683648159) (lf 8953895522463784) (lf 25683648159) (lf 25683648159)) (node (lf 124651) (lf 29985120312) (lf 124651) (lf 124651))) (node (node (lf 22720877189) (lf 210231) (lf 17623358165040) (lf 22720877189)) (node (lf 45962891) (lf 45137944) (lf 45962891) (lf 45962891)) (node (lf 7614145052117128) (lf 17482446339150) (lf 7614145052117128) (lf 7614145052117128)) (node (lf 61707947) (lf 7328125834763272) (lf 61707947) (lf 61707947))) (node (node (lf 27824823943) (lf 216433) (lf 16380497287228) (lf 27824823943)) (node (lf 92725) (lf 14589757504540) (lf 92725) (lf 92725)) (node (lf 28105874121) (lf 17620542750732) (lf 28105874121) (lf 28105874121)) (node (lf 6705586425683814452) (lf 9023160997433356) (lf 6705586425683814452) (lf 6705586425683814452))) (node (node (lf 14433815) (lf 17480961031198) (lf 14433815) (lf 14433815)) (node (lf 16255315481) (lf 17345794844700) (lf 16255315481) (lf 16255315481)) (node (lf 48733) (lf 29974097958) (lf 48733) (lf 48733)) (node (lf 66975475) (lf 8598475701782548) (lf 66975475) (lf 66975475)))) (node (node (node (lf 5509637) (lf 208141) (lf 12941570111526) (lf 5509637)) (node (lf 31052353159) (lf 14175564766224) (lf 31052353159) (lf 31052353159)) (node (lf 11428729413) (lf 17070929539156) (lf 11428729413) (lf 11428729413)) (node (lf 61196965) (lf 25261286972) (lf 61196965) (lf 61196965))) (node (node (lf 37558923) (lf 202053) (lf 9020142440708146) (lf 37558923)) (node (lf 6589011471) (lf 17341499861016) (lf 6589011471) (lf 6589011471)) (node (lf 14649952781) (lf 14596203128910) (lf 14649952781) (lf 14649952781)) (node (lf 34288291503) (lf 8174200038640648) (lf 34288291503) (lf 34288291503))) (node (node (lf 12853775) (lf 215421) (lf 9023582441102416) (lf 12853775)) (node (lf 15718443541) (lf 23398997020) (lf 15718443541) (lf 15718443541)) (node (lf 6128138514200037396) (lf 16385203297294) (lf 6128138514200037396) (lf 6128138514200037396)) (node (lf 34021427893) (lf 12938348886030) (lf 34021427893) (lf 34021427893))) (node (node (lf 79507) (lf 51216480) (lf 79507) (lf 79507)) (node (lf 50161323) (lf 7259959066123294) (lf 50161323) (lf 50161323)) (node (lf 114331) (lf 29975142442) (lf 114331) (lf 114331)) (node (lf 34560407285) (lf 6626091413294116) (lf 34560407285) (lf 34560407285)))) (node (node (node (lf 43330181) (lf 213279) (lf 9023165023965226) (lf 43330181)) (node (lf 14103629321) (lf 33317468184) (lf 14103629321) (lf 14103629321)) (node (lf 20746823) (lf 17480562572334) (lf 20746823) (lf 20746823)) (node (lf 62770855) (lf 28371376196) (lf 62770855) (lf 62770855))) (node (node (lf 9434638162336260) (lf 218447) (lf 25261275192) (lf 9434638162336260)) (node (lf 25681548967) (lf 34141699096) (lf 25681548967) (lf 25681548967)) (node (lf 15146256009356) (lf 28355616776) (lf 15146256009356) (lf 15146256009356)) (node (lf 29139505) (lf 7331286930716680) (lf 29139505) (lf 29139505))) (node (node (lf 27955371148) (lf 26218093592) (lf 27955371148) (lf 27955371148)) (node (lf 12943601780884) (lf 14591904996380) (lf 12943601780884) (lf 12943601780884)) (node (lf 36375) (lf 15972888006676) (lf 36375) (lf 36375)) (node (lf 66973427) (lf 6626364143719444) (lf 66973427) (lf 66973427))) (node (node (lf 7824008685366414) (lf 34142485600) (lf 7824008685366414) (lf 7824008685366414)) (node (lf 42445339188) (lf 17343119423518) (lf 42445339188) (lf 42445339188)) (node (lf 32815693) (lf 28369254448) (lf 32815693) (lf 32815693)) (node (lf 6886012573489609790) (lf 17614231330852) (lf 6886012573489609790) (lf 6886012573489609790)))) (node (node (node (lf 43855495) (lf 199979) (lf 13494268229680) (lf 43855495)) (node (lf 31182900388) (lf 17475986537496) (lf 31182900388) (lf 31182900388)) (node (lf 14116229641) (lf 17478939361332) (lf 14116229641) (lf 14116229641)) (node (lf 31332864681) (lf 17623383081064) (lf 31332864681) (lf 31332864681))) (node (node (lf 4866634042318787590) (lf 215393) (lf 31972710456) (lf 4866634042318787590)) (node (lf 12866065) (lf 17345794844696) (lf 12866065) (lf 12866065)) (node (lf 8389164117101710) (lf 16385201724424) (lf 8389164117101710) (lf 8389164117101710)) (node (lf 31254067) (lf 6273007517968396) (lf 31254067) (lf 31254067))) (node (node (lf 11422413333) (lf 26220194844) (lf 11422413333) (lf 11422413333)) (node (lf 5588619561984085014) (lf 28504533020) (lf 5588619561984085014) (lf 5588619561984085014)) (node (lf 8670640303869078) (lf 14525353983012) (lf 8670640303869078) (lf 8670640303869078)) (node (lf 34559356649) (lf 9019451219403796) (lf 34559356649) (lf 34559356649))) (node (node (lf 26147) (lf 17474107486224) (lf 26147) (lf 26147)) (node (lf 17062190623) (lf 12392079583272) (lf 17062190623) (lf 17062190623)) (node (lf 52837) (lf 14527773581362) (lf 52837) (lf 52837)) (node (lf 33881697) (lf 16789594468388) (lf 33881697) (lf 33881697))))) (node (node (node (node (lf 71301) (lf 209815) (lf 22308479014) (lf 71301)) (node (lf 7394316839) (lf 14041896491024) (lf 7394316839) (lf 7394316839)) (node (lf 8950050333482142) (lf 25815504942) (lf 8950050333482142) (lf 8950050333482142)) (node (lf 117349) (lf 58513464) (lf 117349) (lf 117349))) (node (node (lf 11564235426948) (lf 201017) (lf 17624163474480) (lf 11564235426948)) (node (lf 23264578189) (lf 25815440408) (lf 23264578189) (lf 23264578189)) (node (lf 8177645701662856) (lf 33336389728) (lf 8177645701662856) (lf 8177645701662856)) (node (lf 12815647313021004) (lf 7328538151626760) (lf 12815647313021004) (lf 12815647313021004))) (node (node (lf 7259957204161670) (lf 203659) (lf 9023992073611324) (lf 7259957204161670)) (node (lf 15718443571) (lf 17475986537500) (lf 15718443571) (lf 15718443571)) (node (lf 28105611464) (lf 14522663851022) (lf 28105611464) (lf 28105611464)) (node (lf 33484564181) (lf 6626088460504078) (lf 33484564181) (lf 33484564181))) (node (node (lf 48053911) (lf 13424771230766) (lf 48053911) (lf 48053911)) (node (lf 16255308313) (lf 34124382236) (lf 16255308313) (lf 16255308313)) (node (lf 42571) (lf 14526159816742) (lf 42571) (lf 42571)) (node (lf 128747) (lf 15962811191316) (lf 128747) (lf 128747)))) (node (node (node (lf 9705989) (lf 206095) (lf 14315959656486) (lf 9705989)) (node (lf 15829951401606) (lf 21214279704) (lf 15829951401606) (lf 15829951401606)) (node (lf 28642218693) (lf 17350639286392) (lf 28642218693) (lf 28642218693)) (node (lf 16798750967972) (lf 16383604743228) (lf 16798750967972) (lf 16798750967972))) (node (node (lf 44899979) (lf 211273) (lf 8599304362041394) (lf 44899979)) (node (lf 14911036967) (lf 14592978742296) (lf 14911036967) (lf 14911036967)) (node (lf 5984586550283110412) (lf 17488066179168) (lf 5984586550283110412) (lf 5984586550283110412)) (node (lf 16455422287022) (lf 18268315656) (lf 16455422287022) (lf 16455422287022))) (node (node (lf 10876099081) (lf 211867) (lf 9023585662327912) (lf 10876099081)) (node (lf 15717386773) (lf 26888671260) (lf 15717386773) (lf 15717386773)) (node (lf 32941386389) (lf 15346762271764) (lf 32941386389) (lf 32941386389)) (node (lf 8883537143515316) (lf 11289873106964) (lf 8883537143515316) (lf 8883537143515316))) (node (node (lf 16005653) (lf 14183106911304) (lf 16005653) (lf 16005653)) (node (lf 65896107) (lf 13218340169758) (lf 65896107) (lf 65896107)) (node (lf 128715) (lf 14525087119402) (lf 128715) (lf 128715)) (node (lf 34560391869) (lf 8596416264948772) (lf 34560391869) (lf 34560391869)))) (node (node (node (lf 69127) (lf 205089) (lf 15966836646960) (lf 69127)) (node (lf 7661177353) (lf 23126883352) (lf 7661177353) (lf 7661177353)) (node (lf 60661447) (lf 17478134054958) (lf 60661447) (lf 60661447)) (node (lf 119401) (lf 17620557430852) (lf 119401) (lf 119401))) (node (node (lf 23257750149) (lf 217429) (lf 16380765699128) (lf 23257750149)) (node (lf 32128196267) (lf 17069305270296) (lf 32128196267) (lf 32128196267)) (node (lf 6020121941324106766) (lf 29966233608) (lf 6020121941324106766) (lf 6020121941324106766)) (node (lf 33872465) (lf 9020136803563528) (lf 33872465) (lf 33872465))) (node (node (lf 13380115) (lf 26894700568) (lf 13380115) (lf 13380115)) (node (lf 16792832788628) (lf 12531118139420) (lf 16792832788628) (lf 16792832788628)) (node (lf 111303) (lf 16795911120916) (lf 111303) (lf 111303)) (node (lf 64868023) (lf 12939141603348) (lf 64868023) (lf 64868023))) (node (node (lf 8139281) (lf 23123210256) (lf 8139281) (lf 8139281)) (node (lf 66421437) (lf 14589760677918) (lf 66421437) (lf 66421437)) (node (lf 66435797) (lf 31197024304) (lf 66435797) (lf 66435797)) (node (lf 34560925375) (lf 6908391025828900) (lf 34560925375) (lf 34560925375)))) (node (node (node (lf 9808646661) (lf 208171) (lf 16380497262640) (lf 9808646661)) (node (lf 31182899336) (lf 14041341775896) (lf 31182899336) (lf 31182899336)) (node (lf 31325523653) (lf 14592981903414) (lf 31325523653) (lf 31325523653)) (node (lf 16042568028328) (lf 32807643244) (lf 16042568028328) (lf 16042568028328))) (node (node (lf 21378702987) (lf 197987) (lf 17624968783928) (lf 21378702987)) (node (lf 10774259140945442) (lf 34124382232) (lf 10774259140945442) (lf 10774259140945442)) (node (lf 21274189) (lf 14519710525452) (lf 21274189) (lf 21274189)) (node (lf 64874163) (lf 8596275604768780) (lf 64874163) (lf 64874163))) (node (node (lf 4974933053049678340) (lf 27700010012) (lf 4974933053049678340) (lf 4974933053049678340)) (node (lf 25683644055) (lf 34141699100) (lf 25683644055) (lf 25683644055)) (node (lf 31765077) (lf 28362987556) (lf 31765077) (lf 31765077)) (node (lf 9024343486091480) (lf 15962810118164) (lf 9024343486091480) (lf 9024343486091480))) (node (node (lf 10280713976038404) (lf 11976528377872) (lf 10280713976038404) (lf 10280713976038404)) (node (lf 66945727) (lf 14044587137064) (lf 66945727) (lf 66945727)) (node (lf 58983) (lf 16383602121778) (lf 58983) (lf 58983)) (node (lf 33878625) (lf 12941301676068) (lf 33878625) (lf 33878625))))) (node (node (node (node (lf 75399) (lf 200969) (lf 8597241167111206) (lf 75399)) (node (lf 5299825683971458054) (lf 8878850632083472) (lf 5299825683971458054) (lf 5299825683971458054)) (node (lf 34410429628) (lf 14042977572916) (lf 34410429628) (lf 34410429628)) (node (lf 30726757) (lf 32807643192) (lf 30726757) (lf 30726757))) (node (node (lf 13766481744518) (lf 203069) (lf 15966836650034) (lf 13766481744518)) (node (lf 25278370980) (lf 12531118139416) (lf 25278370980) (lf 25278370980)) (node (lf 61709003) (lf 17488083483768) (lf 61709003) (lf 61709003)) (node (lf 33349199) (lf 6274106492733448) (lf 33349199) (lf 33349199))) (node (node (lf 74257) (lf 215971) (lf 9021519246172228) (lf 74257)) (node (lf 7126927893) (lf 25813864476) (lf 7126927893) (lf 7126927893)) (node (lf 43603) (lf 29967806478) (lf 43603) (lf 43603)) (node (lf 32947153589) (lf 14312731074574) (lf 32947153589) (lf 32947153589))) (node (node (lf 14955029) (lf 14594748753972) (lf 14955029) (lf 14955029)) (node (lf 50166451) (lf 6415121812836382) (lf 50166451) (lf 50166451)) (node (lf 6237280849675981850) (lf 28363511846) (lf 6237280849675981850) (lf 6237280849675981850)) (node (lf 17346910781) (lf 16375128578068) (lf 17346910781) (lf 17346910781)))) (node (node (node (lf 18106885) (lf 205077) (lf 17615036637226) (lf 18106885)) (node (lf 7661178405) (lf 24172836888) (lf 7661178405) (lf 7661178405)) (node (lf 30791801541) (lf 12392884889646) (lf 30791801541) (lf 30791801541)) (node (lf 31247911) (lf 17620555333692) (lf 31247911) (lf 31247911))) (node (node (lf 7118946179815563) (lf 212301) (lf 9023166097707058) (lf 7118946179815563)) (node (lf 6319525391) (lf 17479207775256) (lf 6319525391) (lf 6319525391)) (node (lf 29717011141) (lf 15343269451784) (lf 29717011141) (lf 29717011141)) (node (lf 29153897) (lf 12250335175688) (lf 29153897) (lf 29153897))) (node (node (lf 10884489737) (lf 219519) (lf 9023998784497774) (lf 10884489737)) (node (lf 32932981427) (lf 45137948) (lf 32932981427) (lf 32932981427)) (node (lf 8600134121530516) (lf 14523739169812) (lf 8600134121530516) (lf 8600134121530516)) (node (lf 8883537139837108) (lf 9018489146722324) (lf 8883537139837108) (lf 8883537139837108))) (node (node (lf 81439) (lf 14183643782220) (lf 81439) (lf 81439)) (node (lf 17205419926698) (lf 7260508821941278) (lf 17205419926698) (lf 17205419926698)) (node (lf 113245) (lf 15971283161130) (lf 113245) (lf 113245)) (node (lf 9024618900863164) (lf 12254091698212) (lf 9024618900863164) (lf 9024618900863164)))) (node (node (node (lf 18632199) (lf 204069) (lf 17616110380080) (lf 18632199)) (node (lf 14107828777) (lf 25811237912) (lf 14107828777) (lf 14107828777)) (node (lf 102985) (lf 25817038900) (lf 102985) (lf 102985)) (node (lf 31773225) (lf 16385220598864) (lf 31773225) (lf 31773225))) (node (node (lf 11839114384516) (lf 214359) (lf 15970863194168) (lf 11839114384516)) (node (lf 32123997839) (lf 27405621272) (lf 32123997839) (lf 32123997839)) (node (lf 28105873039) (lf 14526151952392) (lf 28105873039) (lf 28105873039)) (node (lf 27566641) (lf 14311933124616) (lf 27566641) (lf 27566641))) (node (node (lf 40709779) (lf 51167256) (lf 40709779) (lf 40709779)) (node (lf 15986880051) (lf 17341499861020) (lf 15986880051) (lf 15986880051)) (node (lf 126675) (lf 14522669618212) (lf 126675) (lf 126675)) (node (lf 6777925770117435480) (lf 16375128547348) (lf 6777925770117435480) (lf 6777925770117435480))) (node (node (lf 25442841) (lf 25807564816) (lf 25442841) (lf 25442841)) (node (lf 25953659565) (lf 8883525435584542) (lf 25953659565) (lf 25953659565)) (node (lf 49759) (lf 32804497456) (lf 49759) (lf 49759)) (node (lf 9024755801373886) (lf 8386134664569892) (lf 9024755801373886) (lf 9024755801373886)))) (node (node (node (lf 4758336132710927364) (lf 203057) (lf 15970863194160) (lf 4758336132710927364)) (node (lf 10492233332311050) (lf 23398997016) (lf 10492233332311050) (lf 10492233332311050)) (node (lf 31327621829) (lf 14183106124872) (lf 31327621829) (lf 31327621829)) (node (lf 120427) (lf 17624188387438) (lf 120427) (lf 120427))) (node (node (lf 23526186631) (lf 199021) (lf 13494278719548) (lf 23526186631)) (node (lf 48065203) (lf 11566088993820) (lf 48065203) (lf 48065203)) (node (lf 21274129) (lf 28356669452) (lf 21274129) (lf 21274129)) (node (lf 16808995443) (lf 8597237677450252) (lf 16808995443) (lf 16808995443))) (node (node (lf 28493292676) (lf 33874049052) (lf 28493292676) (lf 28493292676)) (node (lf 16930540709014) (lf 14595931543580) (lf 16930540709014) (lf 16930540709014)) (node (lf 25473561) (lf 16795915315236) (lf 25473561) (lf 25473561)) (node (lf 17625670865112) (lf 6697969839011860) (lf 17625670865112) (lf 17625670865112))) (node (node (lf 23264053893) (lf 14175560022032) (lf 23264053893) (lf 23264053893)) (node (lf 25954180767) (lf 17343122044968) (lf 25954180767) (lf 25954180767)) (node (lf 6381115388755739682) (lf 17620552712242) (lf 6381115388755739682) (lf 6381115388755739682)) (node (lf 34560406209) (lf 9020278000614436) (lf 34560406209) (lf 34560406209))))) (node (node (node (node (lf 99987) (lf 198925) (lf 16377544470566) (lf 99987)) (node (lf 31048683143) (lf 17343115753488) (lf 31048683143) (lf 31048683143)) (node (lf 101059) (lf 50419808) (lf 101059) (lf 101059)) (node (lf 30722597) (lf 14526165583932) (lf 30722597) (lf 30722597))) (node (node (lf 11278859) (lf 209815) (lf 17616110383154) (lf 11278859)) (node (lf 25278367884) (lf 14180391872536) (lf 25278367884) (lf 25278367884)) (node (lf 105037) (lf 14183080959048) (lf 105037) (lf 105037)) (node (lf 34288293583) (lf 11425699351560) (lf 34288293583) (lf 34288293583))) (node (node (lf 10876100109) (lf 199555) (lf 8389851421921360) (lf 10876100109)) (node (lf 8202250773) (lf 22573764636) (lf 8202250773) (lf 8202250773)) (node (lf 108179) (lf 15972886433806) (lf 108179) (lf 108179)) (node (lf 33484557013) (lf 12938336301070) (lf 33484557013) (lf 33484557013))) (node (node (lf 8141339) (lf 26220216374) (lf 8141339) (lf 8141339)) (node (lf 49637035) (lf 23126917150) (lf 49637035) (lf 49637035)) (node (lf 128733) (lf 16795915839526) (lf 128733) (lf 128733)) (node (lf 6849983639570143292) (lf 9023986704902164) (lf 6849983639570143292) (lf 6849983639570143292)))) (node (node (node (lf 51712645) (lf 220441) (lf 16790399774762) (lf 51712645)) (node (lf 6587436553) (lf 27400353816) (lf 6587436553) (lf 6587436553)) (node (lf 8036082504795268) (lf 14182027664430) (lf 8036082504795268) (lf 8036082504795268)) (node (lf 61198023) (lf 28369803326) (lf 61198023) (lf 61198023))) (node (node (lf 4830534739116168196) (lf 210255) (lf 9023990731434034) (lf 4830534739116168196)) (node (lf 14914706983) (lf 28504533016) (lf 14914706983) (lf 14914706983)) (node (lf 7754883078391948) (lf 15346490689544) (lf 7754883078391948) (lf 7754883078391948)) (node (lf 33873513) (lf 14311925772296) (lf 33873513) (lf 33873513))) (node (node (lf 28089589385) (lf 12388846814736) (lf 28089589385) (lf 28089589385)) (node (lf 25414683285) (lf 12530312829980) (lf 25414683285) (lf 25414683285)) (node (lf 45639) (lf 14525349788692) (lf 45639) (lf 45639)) (node (lf 65400563) (lf 7329776712829972) (lf 65400563) (lf 65400563))) (node (node (lf 15277104901262) (lf 28505325652) (lf 15277104901262) (lf 15277104901262)) (node (lf 17205417301146) (lf 14044584515614) (lf 17205417301146) (lf 17205417301146)) (node (lf 25475613) (lf 28366627888) (lf 25475613) (lf 25475613)) (node (lf 130687) (lf 15964957597732) (lf 130687) (lf 130687)))) (node (node (node (lf 52236935) (lf 200999) (lf 28340272) (lf 52236935)) (node (lf 31317118629) (lf 14589757504536) (lf 31317118629) (lf 31317118629)) (node (lf 14114132549) (lf 14592713467956) (lf 14114132549) (lf 14114132549)) (node (lf 33481412265) (lf 16386429344872) (lf 33481412265) (lf 33481412265))) (node (node (lf 14041896524420) (lf 218459) (lf 17620136927288) (lf 14041896524420)) (node (lf 16380782793870) (lf 17070110579736) (lf 16380782793870) (lf 16380782793870)) (node (lf 8389164252632262) (lf 15972884860936) (lf 8389164252632262) (lf 8389164252632262)) (node (lf 12956659812966448) (lf 9023160460562440) (lf 12956659812966448) (lf 12956659812966448))) (node (node (lf 76309) (lf 26213891100) (lf 76309) (lf 76309)) (node (lf 7395364375) (lf 17479207775260) (lf 7395364375) (lf 7395364375)) (node (lf 114327) (lf 28362960932) (lf 114327) (lf 114327)) (node (lf 6777925770114281528) (lf 6626913899537428) (lf 6777925770114281528) (lf 6777925770114281528))) (node (node (lf 19804102078480) (lf 14587878453264) (lf 19804102078480) (lf 19804102078480)) (node (lf 97855) (lf 23129538600) (lf 97855) (lf 97855)) (node (lf 114383) (lf 29977243698) (lf 114383) (lf 114383)) (node (lf 33881725) (lf 14315683868708) (lf 33881725) (lf 33881725)))) (node (node (node (lf 4758337233298133508) (lf 202035) (lf 17620136927280) (lf 4758337233298133508)) (node (lf 23533541003) (lf 26888671256) (lf 23533541003) (lf 23533541003)) (node (lf 31329723081) (lf 27430797388) (lf 31329723081) (lf 31329723081)) (node (lf 29152811) (lf 6624300948789256) (lf 29152811) (lf 29152811))) (node (node (lf 27829019279) (lf 205711) (lf 8388199470112828) (lf 27829019279)) (node (lf 48064147) (lf 12528165338140) (lf 48064147) (lf 48064147)) (node (lf 21273105) (lf 15971275296780) (lf 21273105) (lf 21273105)) (node (lf 16808995381) (lf 12938080450572) (lf 16808995381) (lf 16808995381))) (node (node (lf 28501420676) (lf 14044987168798) (lf 28501420676) (lf 28501420676)) (node (lf 7664855577) (lf 27674057756) (lf 7664855577) (lf 7664855577)) (node (lf 56994505) (lf 28363481126) (lf 56994505) (lf 56994505)) (node (lf 66976507) (lf 8597925945964564) (lf 66976507) (lf 66976507))) (node (node (lf 24338844293) (lf 17474107488272) (lf 24338844293) (lf 24338844293)) (node (lf 66944695) (lf 17065010315304) (lf 66944695) (lf 66944695)) (node (lf 117443) (lf 28369779768) (lf 117443) (lf 117443)) (node (lf 34560669888) (lf 16789594495012) (lf 34560669888) (lf 34560669888)))))) (node (node (node (node (node (lf 9735) (lf 201987) (lf 12941557522470) (lf 9735)) (node (lf 15692244011652) (lf 12392629037072) (lf 15692244011652) (lf 15692244011652)) (node (lf 34275684015) (lf 8954170400372776) (lf 34275684015) (lf 34275684015)) (node (lf 120515) (lf 31193878584) (lf 120515) (lf 120515))) (node (node (lf 27015844485) (lf 214327) (lf 31972710448) (lf 27015844485)) (node (lf 61693611) (lf 33868019736) (lf 61693611) (lf 61693611)) (node (lf 8177095005538440) (lf 28504539220) (lf 8177095005538440) (lf 8177095005538440)) (node (lf 17211874710698) (lf 5991532002289672) (lf 17211874710698) (lf 17211874710698))) (node (node (lf 27829026447) (lf 218023) (lf 16792815720508) (lf 27829026447)) (node (lf 8202250803) (lf 21231582236) (lf 8202250803) (lf 8202250803)) (node (lf 28105874065) (lf 14519711049742) (lf 28105874065) (lf 28105874065)) (node (lf 6705727163172169780) (lf 17611010136076) (lf 6705727163172169780) (lf 6705727163172169780))) (node (node (lf 41758355) (lf 26222874664) (lf 41758355) (lf 41758355)) (node (lf 7664325145) (lf 17483234322460) (lf 7664325145) (lf 7664325145)) (node (lf 47691) (lf 14525086070822) (lf 47691) (lf 47691)) (node (lf 66975467) (lf 8177087867297812) (lf 66975467) (lf 66975467)))) (node (node (node (lf 9703941) (lf 197903) (lf 8386822127777830) (lf 9703941)) (node (lf 12530342776454) (lf 14587881629712) (lf 12530342776454) (lf 12530342776454)) (node (lf 5840188786643076100) (lf 33331146848) (lf 5840188786643076100) (lf 5840188786643076100)) (node (lf 64342725) (lf 28369279036) (lf 64342725) (lf 64342725))) (node (node (lf 40704651) (lf 204101) (lf 8598067411450930) (lf 40704651)) (node (lf 14911036971) (lf 25817541656) (lf 14911036971) (lf 14911036971)) (node (lf 5984586550283113540) (lf 17070915895380) (lf 5984586550283113540) (lf 5984586550283113540)) (node (lf 34288279215) (lf 8385306272746504) (lf 34288279215) (lf 34288279215))) (node (node (lf 10884489743) (lf 219517) (lf 9023994757965904) (lf 10884489743)) (node (lf 8201194005) (lf 24204306460) (lf 8201194005) (lf 8201194005)) (node (lf 6128983214411523092) (lf 16795909548046) (lf 6128983214411523092) (lf 6128983214411523092)) (node (lf 34021419701) (lf 9020137608869902) (lf 34021419701) (lf 34021419701))) (node (node (lf 79499) (lf 33337213048) (lf 79499) (lf 79499)) (node (lf 50161307) (lf 11978420542494) (lf 50161307) (lf 50161307)) (node (lf 108235) (lf 14523744937002) (lf 108235) (lf 108235)) (node (lf 34560407229) (lf 7329778860313636) (lf 34560407229) (lf 34560407229)))) (node (node (node (lf 51718789) (lf 217375) (lf 17615036667946) (lf 51718789)) (node (lf 7663276581) (lf 33855387672) (lf 7663276581) (lf 7663276581)) (node (lf 54366919) (lf 14179591298094) (lf 54366919) (lf 54366919)) (node (lf 64868007) (lf 29981988932) (lf 64868007) (lf 64868007))) (node (node (lf 23257750155) (lf 211285) (lf 16380497262648) (lf 23257750155)) (node (lf 23533014671) (lf 14183076237336) (lf 23533014671) (lf 23533014671)) (node (lf 106063) (lf 29966229512) (lf 106063) (lf 106063)) (node (lf 33872489) (lf 8175711867140104) (lf 33872489) (lf 33872489))) (node (node (lf 27955371144) (lf 26219669528) (lf 27955371144) (lf 27955371144)) (node (lf 16792832795812) (lf 23379074076) (lf 16792832795812) (lf 16792832795812)) (node (lf 6165082517612825622) (lf 28358793236) (lf 6165082517612825622) (lf 6165082517612825622)) (node (lf 64874167) (lf 8596688995374100) (lf 64874167) (lf 64874167))) (node (node (lf 8141337) (lf 17488621141116) (lf 8141337) (lf 8141337)) (node (lf 21732013664284) (lf 17480558378014) (lf 21732013664284) (lf 21732013664284)) (node (lf 24418845) (lf 29979867184) (lf 24418845) (lf 24418845)) (node (lf 34560931567) (lf 12254093272100) (lf 34560931567) (lf 34560931567)))) (node (node (node (lf 52252295) (lf 203051) (lf 14318905096240) (lf 52252295)) (node (lf 15965644998792) (lf 23129509912) (lf 15965644998792) (lf 15965644998792)) (node (lf 5912387943877872708) (lf 8953897133076532) (lf 5912387943877872708) (lf 5912387943877872708)) (node (lf 33481396905) (lf 31999188076) (lf 33481396905) (lf 33481396905))) (node (node (lf 4866635141830415366) (lf 217441) (lf 32779589688) (lf 4866635141830415366)) (node (lf 20897309675536) (lf 17483234322456) (lf 20897309675536) (lf 20897309675536)) (node (lf 107089) (lf 16795907975176) (lf 107089) (lf 107089)) (node (lf 64875251) (lf 10189287729164) (lf 64875251) (lf 64875251))) (node (node (lf 11422415381) (lf 50349596) (lf 11422415381) (lf 11422415381)) (node (lf 5588619561848556566) (lf 50380828) (lf 5588619561848556566) (lf 5588619561848556566)) (node (lf 111193) (lf 14527769911332) (lf 111193) (lf 111193)) (node (lf 34559355625) (lf 12939141607444) (lf 34559355625) (lf 34559355625))) (node (node (lf 84517) (lf 10877012555792) (lf 84517) (lf 84517)) (node (lf 50691767) (lf 13218611227688) (lf 50691767) (lf 50691767)) (node (lf 54885) (lf 15971285258290) (lf 54885) (lf 54885)) (node (lf 33880697) (lf 17614231334948) (lf 33880697) (lf 33880697))))) (node (node (node (node (lf 75397) (lf 220075) (lf 16789862899750) (lf 75397)) (node (lf 5298136284355380230) (lf 23123247120) (lf 5298136284355380230) (lf 5298136284355380230)) (node (lf 50691260) (lf 23399022638) (lf 50691260) (lf 50691260)) (node (lf 28627557) (lf 31999188024) (lf 28627557) (lf 28627557))) (node (node (lf 13763258682500) (lf 202041) (lf 17624968783920) (lf 13763258682500)) (node (lf 25412589197) (lf 14591904996376) (lf 25412589197) (lf 25412589197)) (node (lf 104011) (lf 33873262688) (lf 104011) (lf 104011)) (node (lf 122479) (lf 8595175556261896) (lf 122479) (lf 122479))) (node (node (lf 7259959083474570) (lf 211321) (lf 14319180881982) (lf 7259959083474570)) (node (lf 8201201189) (lf 23129509916) (lf 8201201189) (lf 8201201189)) (node (lf 28105611408) (lf 29967802382) (lf 28105611408) (lf 28105611408)) (node (lf 33484564149) (lf 8385307078052878) (lf 33484564149) (lf 33484564149))) (node (node (lf 48049799) (lf 14044991363118) (lf 48049799) (lf 48049799)) (node (lf 10981448363298840) (lf 17488066179100) (lf 10981448363298840) (lf 10981448363298840)) (node (lf 63051) (lf 15352404156454) (lf 63051) (lf 63051)) (node (lf 129661) (lf 8389843368857620) (lf 129661) (lf 129661)))) (node (node (node (lf 18094597) (lf 198933) (lf 9023164487094310) (lf 18094597)) (node (lf 15829952974470) (lf 22559078424) (lf 15829952974470) (lf 15829952974470)) (node (lf 30789702341) (lf 17488615111804) (lf 30789702341) (lf 30789702341)) (node (lf 118375) (lf 16385215355964) (lf 118375) (lf 118375))) (node (node (lf 53288587) (lf 213321) (lf 15966837723186) (lf 53288587)) (node (lf 8468585999) (lf 24452819992) (lf 8468585999) (lf 8468585999)) (node (lf 28105348805) (lf 17488603052128) (lf 28105348805) (lf 28105348805)) (node (lf 17486886575278) (lf 12937530990600) (lf 17486886575278) (lf 17486886575278))) (node (node (lf 12853773) (lf 213375) (lf 9023997979191400) (lf 12853773)) (node (lf 5552520258781471764) (lf 27425544220) (lf 5552520258781471764) (lf 5552520258781471764)) (node (lf 32939281045) (lf 14522665423892) (lf 32939281045) (lf 32939281045)) (node (lf 8883537143507124) (lf 6625951826855956) (lf 8883537143507124) (lf 8883537143507124))) (node (node (lf 16005645) (lf 14595423774792) (lf 16005645) (lf 16005645)) (node (lf 47011483) (lf 7190002638284830) (lf 47011483) (lf 47011483)) (node (lf 104091) (lf 14525355555882) (lf 104091) (lf 104091)) (node (lf 34021423805) (lf 6274522567693348) (lf 34021423805) (lf 34021423805)))) (node (node (node (lf 3936775) (lf 198949) (lf 23919092784) (lf 3936775)) (node (lf 14107824677) (lf 11978407427096) (lf 14107824677) (lf 14107824677)) (node (lf 54365831) (lf 13218614373428) (lf 54365831) (lf 54365831)) (node (lf 31773287) (lf 15971293122640) (lf 31773287) (lf 31773287))) (node (node (lf 27552717445) (lf 218453) (lf 17617720998968) (lf 27552717445)) (node (lf 32123999887) (lf 17344184225816) (lf 32123999887) (lf 32123999887)) (node (lf 6020685853485732878) (lf 14525078206472) (lf 6020685853485732878) (lf 6020685853485732878)) (node (lf 33872433) (lf 7331424369671176) (lf 33872433) (lf 33872433))) (node (node (lf 39660179) (lf 27431573528) (lf 39660179) (lf 39660179)) (node (lf 93751) (lf 25817016348) (lf 93751) (lf 93751)) (node (lf 126681) (lf 17620544847892) (lf 126681) (lf 126681)) (node (lf 8953906156129462) (lf 14313536380948) (lf 8953906156129462) (lf 8953906156129462))) (node (node (lf 25443865) (lf 11976528375824) (lf 25443865) (lf 25443865)) (node (lf 49638061) (lf 17063668138014) (lf 49638061) (lf 49638061)) (node (lf 66435789) (lf 55367728) (lf 66435789) (lf 66435789)) (node (lf 9024756340350174) (lf 7330603494040612) (lf 9024756340350174) (lf 9024756340350174)))) (node (node (node (lf 9808650761) (lf 216367) (lf 17617452562480) (lf 9808650761)) (node (lf 87595) (lf 14591099686936) (lf 87595) (lf 87595)) (node (lf 31327621831) (lf 17341768319030) (lf 31327621831) (lf 31327621831)) (node (lf 8741766846058664) (lf 34415116396) (lf 8741766846058664) (lf 8741766846058664))) (node (node (lf 23526186635) (lf 202083) (lf 13081961856060) (lf 23526186635)) (node (lf 5516420680164066322) (lf 17350626701336) (lf 5516420680164066322) (lf 5516420680164066322)) (node (lf 13040393801) (lf 14522663326732) (lf 13040393801) (lf 13040393801)) (node (lf 65922739) (lf 14312462639116) (lf 65922739) (lf 65922739))) (node (node (lf 28635900563) (lf 28505319452) (lf 28635900563) (lf 28635900563)) (node (lf 33201942183) (lf 14183076237340) (lf 33201942183) (lf 33201942183)) (node (lf 23374361) (lf 29973600292) (lf 23374361) (lf 23374361)) (node (lf 17625670871272) (lf 19892563988) (lf 17625670871272) (lf 17625670871272))) (node (node (lf 5263726380768838660) (lf 12388846811152) (lf 5263726380768838660) (lf 5263726380768838660)) (node (lf 25954184879) (lf 14594342955048) (lf 25954184879) (lf 25954184879)) (node (lf 52803) (lf 16385212734514) (lf 52803) (lf 52803)) (node (lf 34560932601) (lf 8386821859342372) (lf 34560932601) (lf 34560932601))))) (node (node (node (node (lf 99975) (lf 201993) (lf 12941557526566) (lf 99975)) (node (lf 24607806119) (lf 14044580845584) (lf 24607806119) (lf 24607806119)) (node (lf 67207870) (lf 24204329012) (lf 67207870) (lf 67207870)) (node (lf 28625477) (lf 34415116344) (lf 28625477) (lf 28625477))) (node (node (lf 13766481744516) (lf 205117) (lf 23919095858) (lf 13766481744516)) (node (lf 23264315532) (lf 25817016344) (lf 23264315532) (lf 23264315532)) (node (lf 53843595) (lf 17488620354684) (lf 53843595) (lf 53843595)) (node (lf 33349167) (lf 11288262494216) (lf 33349167) (lf 33349167))) (node (node (lf 2285640201) (lf 217465) (lf 9023168513626180) (lf 2285640201)) (node (lf 15717393957) (lf 13766462820380) (lf 15717393957) (lf 15717393957)) (node (lf 109267) (lf 14525079779342) (lf 109267) (lf 109267)) (node (lf 34022484709) (lf 17611278540814) (lf 34022484709) (lf 34022484709))) (node (node (lf 7656974857) (lf 26219692084) (lf 7656974857) (lf 7656974857)) (node (lf 50166443) (lf 13216729550878) (lf 50166443) (lf 50166443)) (node (lf 114397) (lf 29974124582) (lf 114397) (lf 114397)) (node (lf 16807942717) (lf 16787447011348) (lf 16807942717) (lf 16807942717)))) (node (node (node (lf 37032581) (lf 211225) (lf 12254898578474) (lf 37032581)) (node (lf 5513169417) (lf 24441796632) (lf 5513169417) (lf 5513169417)) (node (lf 28642216581) (lf 13218612800558) (lf 28642216581) (lf 28642216581)) (node (lf 27037223) (lf 17617452580412) (lf 27037223) (lf 27037223))) (node (node (lf 72205) (lf 215373) (lf 16379155109938) (lf 72205)) (node (lf 14910510631) (lf 26893914136) (lf 14910510631) (lf 14910510631)) (node (lf 28105345677) (lf 14518904167432) (lf 28105345677) (lf 28105345677)) (node (lf 33873517) (lf 7330599735944200) (lf 33873517) (lf 33873517))) (node (node (lf 21258769) (lf 221567) (lf 21258769) (lf 21258769)) (node (lf 24340417173) (lf 33331146780) (lf 24340417173) (lf 24340417173)) (node (lf 8599858840176788) (lf 28358766612) (lf 8599858840176788) (lf 8599858840176788)) (node (lf 33354359) (lf 6274245542300692) (lf 33354359) (lf 33354359))) (node (node (lf 16530959) (lf 17344739735628) (lf 16530959) (lf 16530959)) (node (lf 17205419926682) (lf 12528176360478) (lf 17205419926682) (lf 17205419926682)) (node (lf 25475669) (lf 28364560426) (lf 25475669) (lf 25475669)) (node (lf 17626208778428) (lf 22026412068) (lf 17626208778428) (lf 17626208778428)))) (node (node (node (lf 37556871) (lf 207141) (lf 25248690224) (lf 37556871)) (node (lf 14105727497) (lf 13765120637976) (lf 14105727497) (lf 14105727497)) (node (lf 14112034373) (lf 17068247281716) (lf 14112034373) (lf 14112034373)) (node (lf 27562537) (lf 16795926849616) (lf 27562537) (lf 27562537))) (node (node (lf 14038137640068) (lf 218455) (lf 27945639992) (lf 14038137640068)) (node (lf 32128196239) (lf 17069842143256) (lf 32128196239) (lf 32128196239)) (node (lf 32132931215) (lf 14527762571272) (lf 32132931215) (lf 32132931215)) (node (lf 33858097) (lf 8388192490790920) (lf 33858097) (lf 33858097))) (node (node (lf 47001235) (lf 33337176088) (lf 47001235) (lf 47001235)) (node (lf 8470687271) (lf 25817541660) (lf 8470687271) (lf 8470687271)) (node (lf 108183) (lf 29973569572) (lf 108183) (lf 108183)) (node (lf 6777925770117435448) (lf 16787446980628) (lf 6777925770117435448) (lf 6777925770117435448))) (node (node (lf 25442833) (lf 13763241586704) (lf 25442833) (lf 25442833)) (node (lf 34007775925) (lf 8953894180286494) (lf 34007775925) (lf 34007775925)) (node (lf 48719) (lf 32807643184) (lf 48719) (lf 48719)) (node (lf 8989227831901374) (lf 8597240898675748) (lf 8989227831901374) (lf 8989227831901374)))) (node (node (node (lf 4758337232222555140) (lf 207153) (lf 27945639984) (lf 4758337232222555140)) (node (lf 20492642436106) (lf 24204306456) (lf 20492642436106) (lf 20492642436106)) (node (lf 28104297097) (lf 26893926472) (lf 28104297097) (lf 28104297097)) (node (lf 29153899) (lf 17624990548084) (lf 29153899) (lf 29153899))) (node (node (lf 27821153927) (lf 204141) (lf 9020693538703420) (lf 27821153927)) (node (lf 32662973107) (lf 23126883356) (lf 32662973107) (lf 32662973107)) (node (lf 13040392777) (lf 14525079255052) (lf 13040392777) (lf 13040392777)) (node (lf 16271074901) (lf 14312462643212) (lf 16271074901) (lf 16271074901))) (node (node (lf 28501420690) (lf 34142485532) (lf 28501420690) (lf 28501420690)) (node (lf 16929599868054) (lf 27405621276) (lf 16929599868054) (lf 16929599868054)) (node (lf 31765065) (lf 16797525927972) (lf 31765065) (lf 31765065)) (node (lf 17625670340824) (lf 7331288541329428) (lf 17625670340824) (lf 17625670340824))) (node (node (lf 30781297317) (lf 14587878455312) (lf 30781297317) (lf 30781297317)) (node (lf 34276212383) (lf 17480560999464) (lf 34276212383) (lf 34276212383)) (node (lf 118501) (lf 17622163324978) (lf 118501) (lf 118501)) (node (lf 34560669944) (lf 8177090014781476) (lf 34560669944) (lf 34560669944))))) (node (node (node (node (lf 13351210519684) (lf 199949) (lf 16789862903846) (lf 13351210519684)) (node (lf 24607805063) (lf 17480554707984) (lf 24607805063) (lf 24607805063)) (node (lf 102083) (lf 14595954616396) (lf 102083) (lf 102083)) (node (lf 26511909) (lf 14527776202812) (lf 26511909) (lf 26511909))) (node (node (lf 7085579) (lf 222127) (lf 12943180724274) (lf 7085579)) (node (lf 89647) (lf 14592710305816) (lf 89647) (lf 89647)) (node (lf 14651005509) (lf 14183617829964) (lf 14651005509) (lf 14651005509)) (node (lf 34288293551) (lf 11425701448712) (lf 34288293551) (lf 34288293551))) (node (node (lf 4464137) (lf 201607) (lf 9023170124238928) (lf 4464137)) (node (lf 15719494197) (lf 17065010286620) (lf 15719494197) (lf 15719494197)) (node (lf 109141) (lf 28357220366) (lf 109141) (lf 109141)) (node (lf 33484556981) (lf 14312731078670) (lf 33484556981) (lf 33484556981))) (node (node (lf 41760403) (lf 27431632972) (lf 41760403) (lf 41760403)) (node (lf 49637019) (lf 17340435068958) (lf 49637019) (lf 49637019)) (node (lf 113307) (lf 16797526452262) (lf 113307) (lf 113307)) (node (lf 6849983639570135100) (lf 11429457447972) (lf 6849983639570135100) (lf 6849983639570135100)))) (node (node (node (lf 39131781) (lf 212253) (lf 17615036641322) (lf 39131781)) (node (lf 14105727527) (lf 27669313560) (lf 14105727527) (lf 14105727527)) (node (lf 8036632260609156) (lf 25815466030) (lf 8036632260609156) (lf 8036632260609156)) (node (lf 61197991) (lf 16385215880254) (lf 61197991) (lf 61197991))) (node (node (lf 9434636550935556) (lf 213327) (lf 13081949796408) (lf 9434636550935556)) (node (lf 14910508559) (lf 50380824) (lf 14910508559) (lf 14910508559)) (node (lf 14321218848908) (lf 14522125405192) (lf 14321218848908) (lf 14321218848908)) (node (lf 29151825) (lf 15961199505416) (lf 29151825) (lf 29151825))) (node (node (lf 28089588361) (lf 26210254864) (lf 28089588361) (lf 28089588361)) (node (lf 32932981413) (lf 25815440412) (lf 32932981413) (lf 32932981413)) (node (lf 61017) (lf 14526155098132) (lf 61017) (lf 61017)) (node (lf 66974455) (lf 8596414117465108) (lf 66974455) (lf 66974455))) (node (node (lf 15281266963606) (lf 17345813477460) (lf 15281266963606) (lf 15281266963606)) (node (lf 96829) (lf 14182023470110) (lf 96829) (lf 96829)) (node (lf 24422989) (lf 29977240624) (lf 24422989) (lf 24422989)) (node (lf 6886012574028586078) (lf 22040043556) (lf 6886012574028586078) (lf 6886012574028586078)))) (node (node (node (lf 39657095) (lf 202023) (lf 31972683824) (lf 39657095)) (node (lf 31317118601) (lf 21231582232) (lf 31317118601) (lf 31317118601)) (node (lf 10890807817) (lf 8881054487193652) (lf 10890807817) (lf 10890807817)) (node (lf 31333388969) (lf 16386432490600) (lf 31333388969) (lf 31333388969))) (node (node (lf 73231) (lf 207763) (lf 31166877752) (lf 73231)) (node (lf 6589010449) (lf 17344989535256) (lf 6589010449) (lf 6589010449)) (node (lf 7825252091006094) (lf 28355647496) (lf 7825252091006094) (lf 7825252091006094)) (node (lf 12956659544530992) (lf 9776968768524) (lf 12956659544530992) (lf 12956659544530992))) (node (node (lf 11415071251) (lf 45123100) (lf 11415071251) (lf 11415071251)) (node (lf 8470154775) (lf 26893914140) (lf 8470154775) (lf 8470154775)) (node (lf 126663) (lf 29973573668) (lf 126663) (lf 126663)) (node (lf 6777925769845846072) (lf 6908388878345236) (lf 6777925769845846072) (lf 6777925769845846072))) (node (node (lf 18979) (lf 19352530960) (lf 18979) (lf 18979)) (node (lf 8470158879) (lf 17065559781416) (lf 8470158879) (lf 8470158879)) (node (lf 130783) (lf 14525089216562) (lf 130783) (lf 130783)) (node (lf 17347443297) (lf 15964957601828) (lf 17347443297) (lf 17347443297)))) (node (node (node (lf 22720877191) (lf 205107) (lf 31166877744) (lf 22720877191)) (node (lf 31587130027) (lf 27425544216) (lf 31587130027) (lf 31587130027)) (node (lf 31327621769) (lf 17344738949196) (lf 31327621769) (lf 31327621769)) (node (lf 65920747) (lf 7327988395808776) (lf 65920747) (lf 65920747))) (node (node (lf 23529856651) (lf 211313) (lf 9021518172430396) (lf 23529856651)) (node (lf 63794867) (lf 25811237916) (lf 63794867) (lf 63794867)) (node (lf 25469513) (lf 28356696076) (lf 25469513) (lf 25469513)) (node (lf 16271059509) (lf 9020137340434444) (lf 16271059509) (lf 16271059509))) (node (node (lf 77335) (lf 14594742986782) (lf 77335) (lf 77335)) (node (lf 16255315509) (lf 17482429013020) (lf 16255315509) (lf 16255315509)) (node (lf 65385173) (lf 29974093862) (lf 65385173) (lf 65385173)) (node (lf 66451187) (lf 9020138414176276) (lf 66451187) (lf 66451187))) (node (node (lf 30783396517) (lf 13215383698448) (lf 30783396517) (lf 30783396517)) (node (lf 50159263) (lf 17339889270824) (lf 50159263) (lf 50159263)) (node (lf 120551) (lf 29980392504) (lf 120551) (lf 120551)) (node (lf 34560667840) (lf 17614231361572) (lf 34560667840) (lf 34560667840)))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x75891f67629db676c9daa3cba36230a85e673f84024859d6e19b9d1a0d8878e44a912e404901648491ee3468be2381521745391f67629db676c9daa3cba3621799cfe10085d266c91ee405921566cc83a76d9db247d9d8a76a8f2e30a9d6266b99b23468cea365a27a7698c723058cd63368e7a2368de22d68f0a3558d5216789bd453dd6247d9d8a76d9db276aa36230a85e673f84027688836017894a8c59d1a022840e19b9d6e371914e21388aa365a27a769a34731c8cd9485d12e0d7878d453ddb676c91f67629daa3cb8c2a1009d6245390164858e073818d9689e8ea2769a33331c8cd58c5c94a01788363cb8c2a0d88a421e3885645291295edc5e647d9d8a8c197b6022a315179d1f67629db676c840202097b61469d561799daa0f18f2e8dba2f78cc87895efd23a44957b7758a34e10251f776d9db275899ae47d867a7469d7a8bd8082148840a8c18c4a7689da629084aa3a997b68c797bd8bdd1f675e866275b867a7469db676c840273f80568bda306768883630d8a42382a3462154e0b0a68dc60f29142453900640590f241a921638285dd8bdd1f619e9d1a1989d6e0a69db676c8dc60f284021459d561799daa33d813a13a90ce40490fa1784e0b382870a0b551f7758a34e76d9db28de9da230d8836101840e1458522010808a75585e673f9daa74683c604e8cf62528a4213a8856431923a450501b0308455179dd567588ce615285e60309d09179dd56758853e339854e1158c8a76b440310085e533bd01a47d476348e90b5100c60a0f183ca7559d6e1009d7a33b83ee1459d8a18e863e7469db23758502141874a1d8875e8dd4cef75e83ca75b83c6755860a8bd9d1a02284123149db21ce863e76244030f19d5676d84028df9db1179c60a179a37a768883676a9db676c8c2a33b84028df9d568d8840e01080820229cfe746813a252a2ee8c684ed8d8ddaa7588c4a8d8637b0248c56103541b30a8836017894a2158e02346440376d9db21828402022a37a7464cef76d9db276a860a7588cea33b8cf676b9d568dfa3061009da200680821449cfe25f859e25294198dfc5168df5db73149daa7588d96367a27a7699db68d2cc723b38cd5179c60a8d29d6e8e59d7a183861a8e4a38e7629db275583ee8db9daa43290ce402901242e90fa1189d623658d9e7699db612ea3567518dc21a985e6003841d42fd01242f62f38bc9d61478cbea40691e18e3c60a185861a746a38e76c63978d29d6e758a3968d48ce58e5e39275e509b47e90998e4c60a18386161869d8a7469db2145a38f02289b73148411031c83e03189b632188a58d3cc4a8d3637f8df9d898e2ccf6139634b8d29d1a0a9808a18282e58e1c852768638342d923a438637f18f9d798dde2760a9808a66b99b23a688422d98a5a0bd4e9b305803e1128c1600f8e9a8d7c31e1bc634b8d2a2f6755634b182a34a1a7a35e8dd9db28dec64a75e63773148dd6104801e18163733758e598d2e34a8d7e35e75e636f139a36b33d9da98d7c3ee1829d6218e864a7629db23759daa8d7a36712ea3633659da58d7dd62135a3568d6cd9e76d63573d58ece396634b75e863a1929d8a76c84621829d62314841201080820249cfe768872a04e9d9e15184e243190ca401900a42ea34a751a35312ea34f8bc9da58d2c8361088bca8bba3472529da98d0d0ba8cfd23e432633b0a685d543fd01643f63370d8813a1e184e28cce31a449632f8c690398cac83a0248c5621e63273e68ffd8c8c83a0248c5621f631f2bf8a6d8c5dcfe74683628c59da18c6d23a431631776a897e252965d8c4d23e43d630f00385dd262c026144497f2628b3625f51f3346818647c904746f90458c2d042452d21a45263070248c56102630302081a98bfc6a675e50a748690a58becc3201883e18bddd7a18e8616762873a75b62f33659da98bbd03a45081860b38855477d0124778be98bac556156a2e77429dae056a2e33418511506dcfe742828608d9419088c3c6029856a109421f08780260885457375867239854531c1871a5535427509945238094558b7c0a231884258b6c4d61318c4a33462d70598b658b4c15e2d951674839165339dd4675885427554ce33398bee33849c72ee89c58b3c5928b162cb23c88da2b262c73418d598b0e2c236a8da286f62c382d8d9282e62bf1dda2bb3c68f1630562b70d0803d246c892225845d243c91a2a6890d8acc83a2978c4e2204d033408cfe2d962af471a2ab49191918a9c34205a518b49191c5254c922254501f40791898a8cbba223892628289bd8a7cf0613d87a61dc49c722389c58a6cf123e94d633c18f71357dd3a7568486759476b3588bfe35747671da8b621d962970c3833e0e2629334e8d3e086628f16a845d8a2cc4233462870d1837d8a0caf61c28eb12c2cd7e35ca20129dca2a29d8b0a29358af56098d61be98ad89fdd1a0ca9d7989eddae76a8d76758415705381562d962770a9860589cc3be0f6626f01f81ad) (ReplayFast.packedGroup 6 0xd890c943dc3be30e86520f550cb04d823605d50c72be8ac9404c08e29782f5402c0ce1165007023a2b13bbc16e14c4edf3b78a9e3bb45e70d3834a00f41ab75885e68d481a9339cc8a030a28d2f7c3c68cd4403026803d06ad27a3399d4675583c617984621009d7a2f781aa75b86a610890ba40290ca43da34e2f884e506ac5e6118927a75583c67518ce62f79d7a06a9d9e1ab91e906ad0122f7914e49e8ce67519d5617984621009d621ca9d8a48583f219b86727469db276a8cf63cb90c640190e244985ce06a878d485d21660950c70f190b6431842600284e9485c7d2604501389e85e62f7927a3399d4675583c611890121a791eb66c8421404d27a3399d560f190128db503f48f903d404c5e61358c720f98bde453927a3399d4675584621009d6243190ca401900a43890ba0889d0a173822a4044bdf49e8ce65ef90c640190e275e9d462f786ae76786a675b869e17991ea0f98c6676b8c5e453927a33984621009d62173822a485901316b9866505802a1f582112f7c5e6751927a3399d560f184622f7800a66c841d2f7c5e647a83e60fa9d463178bde2f58bca75e914e49e8ce675583c6118840240484ea75b90c64329006402911645090ba1078002026940e1c89d1a3a882a60bca2da00f8a3e22a883a8e1540f0ae927a3399d560f185e61188bd613a90c6401911675e84025ed51eb7518c6676b8c5e2f78bd62f285e61358c4a75e927a3399d560f1846210091ea0108082024808a0fc9cfe5039da2746981204e85ae40484ea7679d6e43186ae401911645087223a8a2da22a885228f8a425159db147acbd649e8ce675583c61399d7a47a85e61358c4a1049d4649e8ce675583c6118840243190ca401900a44590ba1c7841e002901275b866e89f51eb17984d631284127518bd675e927a33986a675b866219c9d8a47a9db106ac22a0d881aa73f51eb49e9d560f1840213990c64019126504514f6069d6e590801a49e8ce6179846275884d6312841219b866219c9d1a7629db28b990c640190e244991ea173822a8bc914e2f2a2fe742823673f81ba24e9daa3cb8d198bfc4020529cfe76dc3621e1514f6069d6e006964217984d63128412198927a118a2e6431900640e866e7469db6751914e75562f3006964217984d631284128b990c6401903a6069d6e198866e7469db649e9d4675584622f5914f0889d0a052914d8b9c13249e8ce675584e30f184e176dc13249e8ce675583c642e900a432a36a13a581b04c927a3399d560f1981a42e900a43284e1606c132404927a3399819404d27a3399d4675583c617984621008bd62f684ea43290ce402901275e90ba43e86a68c3841d606dd4675583c617984628bf84215efd27a75583c68db564304c927a3399d4675583c6179846260696425ef5da743390be08859b342e900a432a36d590c5e6118927a3399d560f181322f584ea43190064389d6260685ce5908531606c5e604c927a3399d560f18462758852273f9daa33d84ea4319006438981709785cd5efc4e2432900a42e8222742814a14c57b789f871d505c7da1818c0a35554131e28f2e76a527b49e99b2751527b5ed9d9e75e927a1a9874a75b527b5ed9d9e49e9d625ef81520569cfe0a19d0a08d855650294161f794115efd7b676797be166a2795efd7b6767927a75885123419dae156981a1f398155edd27a75e85e61189d625ed900642d99b275183c215486ae5ef84221078c66029a2e566ce2f217957b743897b6179846275881520569cfe742855e618c23617357b761890e217997b60fc927a1189d62144853e173a27a08a859e06a9d0a08d9cfd5edd27a76d97b6312841202099b2503dcfe1009d62742828608d940d5edddb61799d6276984d616497b576dd27a1799db6751a2f312ea2f27695863341a27949edd6276a85e649ea36675153170d2876d49ed27a7589daa1798416135a27a34193161549d9e8d6901731c90154c5dd7a17983ee0f9927a10584d689e8d0631c84024c59866305a36275b86a661887ce3a386e58d8c74a17f9d9e1ab98618d3c3c21a985d949ed27a66cc59e89e527b14f9d6275e851a73f85e60f984621009d0a0a1823649e85ce438900642d99b2751859289e59b314f97be0299d9e66c84258c5d0b648ea2eb43885cd76dc402758a2ea60459b3319859a76b57bf14f83c21ab84221078c660299dae1679d095edcd8276b564305292170929d09484c83630d8a4221551f7022867a10450f32be8a6941ed23a43c50234089079179c5e675e51ef2d689813ddd7be43c4f673d98b3a3dd514f73f813a7629d620d880563814e130d78785381c25e05d488320e8881179c5e673f91f67629db676c840276a8c2a3cb97b68d8914e20e80928de8e0614c4e0f0338ac9381ce0624e88828ca8a3e2be8e1219b9d6e3718e0e484901244a8789405cf9a3554e1328f9db23cb8c2a66b9d1a29a83620158b9a1e3964244a901241992120b6871a3844e07453a37a)) (q (ReplayFast.packedGroup 6 0x178c3ca17845d70f285d5109c3c210944230f0842113bc3c613b44e70f184e513cc3c613c484f20d884d214c836214485720d8855294ca2a29443d70ef83d50f8c3be0f8499b2eb8999293ca2a2934a4728a8a452eacbaa2f14f832ec8f810dccbb60dc4f872ec8f853dfcbb23df49a32eb89a1265cbae265499f2eb899d0f7c3be0f743d30ef83d12cad1d62ca500f475900d004d21a0045067486906540bd21a40b511f486911d451d23e451506348f9061428d23e428517348391712a3d22a2a351b348a922546ad24646a516b4919169441d24644151af49691ad44ed13a479515744e9155416d1be416503346f9031448d1fa448506b47e90692fad23a2fa504f48e904d2fad1da2fa4b2b46e8b2946bd1b22ca51ab46d8b292a3d1aa2a3500f46b8a8d004d00e00464a7318842b0f084298f3cbaa8f36357310a355298cafa2e58a613e2cbb23e2628339ca28176bcbbe76b5213019921113ac3c613a545731494558b3cc8a8b3629b2efa29921fc83a21f4de328d8de10adca3a0ad4a7328b8a71299ca2e2994a6f28b8a6d24dc84224d487720e887521ec83a21e49bf2ee89bd229c83e22949c32ee89c126ecbba26e49cb2ee89c93ebcbbe3eb4f9f2ef8f9d3e9cbbe3e943872f083850decbc20de437f2f0837d3e8cbbe3e84fab2ef8fa9903c7f690364273bea4258e7ce8a8e762972f0a2950e2cbc20e264a32248ac9927c9f6345a245926c88e2848915925c92225364932498981923c1f2922c3461ff83832f08381921cc423958c0233564830c186c976bce9276b627b2ee888e2b2519f192865a7ed51972f0a279238c8e22b2516f1fd831a1ba4f3f2909ba9292ce023cf495b2b58a2a2e48d16212a482292919e46591d648a924e45b8f420d78959920cb920d683563d0895a45dd24e47591753cfca2a2e487823cf524b3128cd93cfcf3e0b3924991fcaf637da3fe8fe8eb591ec1da079803d8ffcaf62e4a3fd91dcf023bf8c15458cb3e2d88f7144fd22a458508744f908591cc41a802646f3ae921e495d25a2ec92563e050fb48690f991ace863ba63972f0888e284a395919c706918ce723ae5d472f08812751645f067803d916ca2a292645732aa109914c88a2344a6b2bf8a69913cfde912ce7e3b864470d3892e2d95d572ef9d5545ed25a45e64433c187a238d8f6990fcc72354643b3c187a28d864371f0a41d29aca2e29a64332a08a7e1b2642f28a8ada0b38dfe2e18a4d298ca2e2985d7b28b9d79482d20e482642b32a8eb9909cbbe3f78e7e3e850f328b8b9a39390f129ace3229a62872f0a285357e01612c8d5d908cb9e3db641f10686c9906d266437d20e43754f70ea94f5490c4de1dd46e71b99241905e3fa3ac63ff28a82c68ff64130b882de00f640f2f0831a0d18389902cb9a3dc64072498b651b9d24648846e31b88ac61b964032ce8b3e1db63ff37d8a4d755c7fa75563fb8aa92218a3cbc28a363f728a884a29163f33bda2fd442d25a4424d3f34fa3e98fbe30e48751a749691a62a363eb3a28e9230563e7499918748391858f8ce4e2e68f698f7c7da1e688298f6cbc2201a2858f5caee3298eb98d6cbb21f2a3598f4c5ea1a463cf2b889fe2f163cb07da2a18f1ca362d963c331f8cd98eac79a8ea63bb2f0a3b98efcab62b1a3bb1f5a28529acb9a29a63b707ea2a1425d13e42563b31b0910f48a910d41dd22a41d63af3a08e7a30563ab3c18f698e9cbbe1fb8fa22d8837d8e8cf0e3c28c158e7ca363c28de18c7ca2e8c7639b2ef8f122018fad8e5c1f626f639328b8b9629a638f28b8a69298c85a2986387283892625e637f28b8a61474d1d647463770c5812f2258ac904ac12a005812d8dbcd3e3528c158dace1e38f8c158d9c5ea1d9636317a876d8d6cd2e3e163532f087e20c6837d89ec3420768379444d13e444519389e91918cdd1c28c3d25a49557bb3a1831a17a86e9587c3462f0a2861db830e0c68605533d7ba53383aa58762ff2ec8e761f18f818bcc88e24562e74628f3d8acd246490524b492a2b229362e34658f3e48a92498acd22a465628f1fd831a8a1627f490a27b491925d41cd192491907176ccf1239f8bbe3f987da3e85daf31c8f9d462d18a4905dab3858e2e3055093475909141fd24641f5da347491d648c5d9f3bd8f3d762cafe3b843db01a83d975ecb962168a6575bc152164a2e142dd0b648e9025324cc923238ac9758cd063555d573c49d473a58fa1402cc924025d1b2ff9d0b02d8455606cc4e2978e693e5cc4233546d71ab8c6660641bb31f86d506cc1b200681b93a7cb022b2498b3228d06262845d1b5c0c2117457331d8dda1b58f963b28e9d13accfa15c814213a5cff08480be2b2512f47e912d66cc3ae51c5867050856a13a58273a18b023338ee5606c3be11a857a108581320d894a21557bf8c6909d454d1be45457b71d8909d590c892245541757d946a0e796a5504c2a6503c07e0b9527b33d8d19485c89600f51eb20d8a42214514f) (ReplayFast.packedGroup 6 0x74d67439d0846a1269d499d0dd7e11ba0359cfd20a473671f2e68b9e2205d3b22a8cd1748dd3a125847e12b9d2174ee71e128847274e671f9c79d25977cd06977673b22a884d9cdc0720496733005802a0ba672f2b989f63f6a61d9cac592114440731484059c9e632335672318c9e7181dca4281d5feb86786127fa661b9868eb99c7c48a7cf671b0e5839e522671700c82f553ad64a0ea94e99c4cfe220b5ec79c49ec67eb864a7955ec719186427b1671384d9eb61969f8d9c3c07e0bd48b33de956a22c670b28189f64ec67070eb94699c0cb722ea66ff1fba4799becb7227d8ba9082c20a080803d9bdc0869bcc14a06b66ef3798a619bac15206b66e7022809229966e33018c0e35666df2fc8d594b1c3aa4b166db1178e923228fad9b5cb1a26566cf8dfa6ce8e366d38e3a37e0a9a6cf02382e59b2e47637466c7324845d9b0cac20c589be24c803d75ecafa75e66bf01f8086299647b9a2a47994dc77294d876591ee47a8ade68a0e183820c5a2b59aec1de07a803d9adc10a03f803d9acc14a0864d3f3e88d3e3e966af045828d9aac79a1f588299a9cb5a25d66a30d183819a7c7c261a669b2a88ac2244489f22781ee26f66970e795f59a4c3a24e4668f3028e619a2c33e0c3837d7c0cd661f08d367c0668718986c19a0e5aa21364b70cfa4b599fc30e8ee46e73ac86e63d1667b13d853199dc38e57466733c4a3be3e8666f0cf8b6599ac9ae287666701b81ad998c9d6997c922267665b3f095d9995c3a6513c3aa513665313d8765993cdde18164d30c5a4d1992c7d61e5882998fc1f20e0495b27c89590c0c3060c095f98e9ca9e2a8a3a5403d00e3ae647f39ca47d889c20e0e05237429904141bcdfa37d98b90c8c29e0c84eb73008e6129dcd2e8894a532b9a63d22bca2a22b918e468a2aa4699022488833622d8eb522cce7655848af28a8a7629488b20cd906e40891a648d88ad22cc8b223091a64878eb5991cf8a990e3362ea663f2b68af657048df23e88de2b2663b31e8c762b266372b48ade2b59595989d5c62ba994d633e6263f298cd98ccc423d9662f0f183d998ace760bec2fa2ea66273f68fc26326623212a45950acdfe50a661f3aca61b7688ba955ace6e39c9569985ce6e39c98e1984c14215284e1983c7d2982c4f61dc66071418c15444d11249b660337f8dfa57263b339da3b249865ff8cf90e597ae31a13c52571e6a5e90bed25647042ef0be801e0bb65fb95489a197dcc7e11765f334b8f8997bc15a00f65eb1f38821979c9ae28865e33bd8a49977c15214465db2108b65951cdfa95165d73148e5522bc8ae3ad65d31f48821973cc728e84f0f10ba35e1b885fa00f4f0b3ba8f0e3c2a5cb31c8c42305585b3f6985990ec34690e65c70208411332ccbe3328c15970cf121db65bf3bd8e6e3cd8eaa35a8f7d96ee30a21365b7143877196ccc7e005845996bcfce614585b3f5985996ad15642c65a73518d3a30565a38c3a54e3e181be1ee8385967c8a62b2659b0b39efd8feca468fe8ea948cce020b387827be500f4039231965cc428a2a5933008e59963c92e2614dd33748e59962c6fe3ac65873c48fad960c88e26e4f6391d8f612c7cb1e255657f167a2c595ec08621d6577222a38995cc1ee00f42070e281ff07f820600f656f9488f7195acf061e88f71959ce7e3e7656317f8de1957ce76932655b3318c15955cc56220655346191cd953e30e45e8ef634a8f7e2a189a1952c8120df65471c58eb1950cb5a3dc653f46192663e264179058a4d94ec3061be833594dcdde89d65332ec830639d900e49a8f7d94bc9968f98f7d94acac60df65272e082ca3808a4d948cb5a261651f01e811d946ce962048fad945c0d624465133338cc621e650f201a501942c11e941c02a0b965033c48fa1423d186423412f02f812d93fe4762d964fb01e806e25f64ab24a8c15202c80a92a64f724a897517bce8e17b8de193ccb1e3df4113044886624264ef3bd8e6e3df64eb8bfa3ee8a064e700c82e5938cc428a2924f3008e55407d01e49349b334089b224d64631c2a461937c88e26f499b2228999936caa20e2522b24a8b650c7c31e48a64d70458b02333a499934c30e00f64cf39ba4cb3bd8f81931c3460de64c33458db58cecb02333a33a24464bf313887992ec92626e583b22289a139acd322684e5f39a8bf639756578ab8a4d53dd83a53d965592dc30e0ad64b330990a689c64af311887992ac42e1bc635f10ca35d90dcd1636c63df3be8f9d8e2c922265637717a86e18cecabe3b962fb2c78f418bbe37e8b7c08e21e586724989bd604cd2e1f08f89496ccce2435247004904148fc88e24140bb02b80ba26f523b01c807a299486b21aa37d48ac31200f522720da2ed382c61a382521b39da435483c5462f7519f195919d47ecfe28f743db30f83d9479cbc28dd51db0f09865475cc2e60451bf0f2a33946ec48a8b751b70f1a3892f1c3be8be441f0f0841d177c3ca17745db0f285d9))) (q (q (ReplayFast.packedGroup 6 0x67559a31189b8e6fd84a612a99a2711a38302d9ceb31f8455739dce66e384766fd5ce76ec8476736dc1a3ca9c316ecdbb23ca9ba16d0db126d08f2a6cb5cd319b8775085c2169f15cab72a8fbe3ed97f972ad8063f197fd085c79e085816e729c3e614e5c8f08b9c7f02780e5717c6a65895b278e09861692c7ba20757973b38e5515eda4a5e5856215e57975e59b91692da4a71f855e6e95a436909ac76a496ce0e794716a4c3960e3957d690cbc268dd5fe5e083aa52a523748d8175672c456658c02e305588f0e5972d61bc58e9eb4583028a7fd15ec53e160857a687a7ae6bf579714f85661569a369eb9b155d5c6a21764b2b1ab8421085c79e08543530eb9781085c3522ca860a6b1804e0f490a243992f214f8bba2ef876a085572b0288429085c3520858b2a1829ac601383d242a912e7179cd23658d9e72f9cea5ca9ce63cb87895cadc5e1828bbe3b3a43d4bcc2661734b2b9f88b2a14a4f832ee8bc20528f813c9c5929fd4b2b08583526b1a7e21828bba14e8f2642890e62ca92f26729cd23658da272f9caa23f827e28852f314fa7f943dcbba2f080ae0894f270f58f2630c9c552cae8061828bba2ca8f26427876243d99ca7348d963689cbe72a88fe28850f72ee8bbe341876a8b38d521678c5e31c90f63659a42a029b2d43ddb26a029a392cacbba2ef9c567178d963418d5231c9c45085c3526b18b2a5ca821643d8d765d599c143dd2f235d99c13c9c3be0f683d20f590f60188c263c952f309f92f15d5cbba35d8d824bc8a2223f9cb5085c2164bccd8a35d9ca5085c60a01383d242b903205492f222a82165d5822a09d80ee35d809e69057572ee8a1d085c04e2ee8bc2068826603b8d76026809e0859a414bccbba4bc81a2288572b9f885295c9ccfa13c52f32ee8a193e0c2729f94f3308a81ad3c9cc326a49cb52cae7e214e4993029857e9ff46ab2ef8bc29fa88190d4e7e214a972a6e499e66b1a7e21829ba230c83d642787620d4853e165858a1669a1e6bf9ba6029a7fd0d4c60a6e88c320f590aa44b909e41e9b920d489926e3860a1e1878a3cb9bae1aa835a69986766df87ce2caa7c52e9c0b600f4b2b6e18bbe2f08b2a2e99afe13286a69fc977234d9ba52e9e7f634c9ba52cacbba2f097960ea94b51aacbbe2f0972e4bd86aa20649930d4860a6e88c320f590aa44b91226e49b8e264874a1e19b7e1828bba0e39b861c786a66bfa7ae68781c256d49936e3860a72346ab1a79cd90d4c60a6e88c320f590aa44b9b926589b8e2e98bbe2f092f21d287861e29b7e3cc8f263ca9b860d486a61aa9afe9eba7f66879ba65c989922ca926a3e0974b5d5839662657272ee8bc25d2839662352f31829ba230c83d6427907a6e48bc261b97424bc9726736c1521828ab62ae874a6df86ee1a285d610c807e0a5803d61bc60a6e88c320f590aa4489b861c7838e5dac39e5a3572b6b1a7e21828b4a2d187ba1dc876e13d85ea6e39ba230c83d642a912e5ca976a207986d5dadb8e1828bbe5da87c672398995dac7ba2f0881e5d1572b5ca9b861ab9afe9eba7f668785826e9572b1828bba2ef8bc2736972a5da977234d9ba69fca7f61325cdb2ef87ca6389c8f0e587856a4d9c26a49cda7238a5e9dc680b0298425a01c22a17368030cc80e59ffcc6610967fb2ee8bbe1da67ef64883965b65adf33ea5fd6b1e7e26b79ac56b9d72e0e597e16b1dae61e79ac56b9c77e14a5adf9f89ade6aba7ee13f9ae69fe643f3fb8f1e1e25ae72ee8bbe35da43e6b967ef6ab9ade9fba7fb6aba7fa6b767f72ee8bbe9fd67fb3659ad59fdcd063228d659fbe7ee9fccbba2ef8d0631c8d659fbcd766b967eb2d28b4617a87759f9c0ae08567e30f9a7c59f7db4a9f4c51a67967c79f7a7d29f196399f7cbc29f795e99f4c38e9f467df2f0a7db5cc83aa52567d7517a7d30e594e19f3d63a9f2d5ea9f1c39e51767c30ca945d9efc142152a5ff97f85cd9eed7e25cb839658a67b732290199ecc05a0f467af2ee8bc205680c208967a79e99c126e184966af67ab18e86427f867a79e99b9a1279aad9e9c48e12a9ad59e8c4961289d599e7cb02049417b017884e8c281799e6c04e89c6797016a2719e4c8ee8ca65ff97f84f19e3c59e144503745590359e2c13a15084f17ade78a7ad864e7e3678b188861e796663f1faa63d9e1cd363e1678334c89e6267677f37586059dec06e09ca6f1543d6720ea950d64cc9f664c593727689e264d593327989fe64c649f3f5a49d9ddc0b29cd637f2bf8b9a38ca37d080c2028a964cf3eda4cd93fcb9e93f677323d8c4601e887d9dbcae22778ba99dacae29d9cb762ea676355b8a6255c675f030a6d99d6c9e634aa7523df8a7e2a18baa9d5e5522656753499926a46191d22658a7a2ea674f2b889fe0be674b3318ee58d3cdc68d3674701e8c4623d88799c6e1ae82c8d9686a41b7146808206d667758683aa53254c3530979e99d9711530e71a58483aa53067439d09fbe7d48482) (ReplayFast.packedGroup 6 0x4bb9bb30ea92b54b5d2960ea92d56ebc31a1bc5ba70f984d96e4cc166e493496e8dba26e99fc6187a18d6e9c6121839fdd6e8dfaa84c86368505b9b4aa838e4b85b933058fb220c9b924e0879a4e18fba76c93896e4cfda3f08fce4e2934a47e93856e3c6e210c8436179a2ba1db5b871e79b7f0f9868d6d5c1e224c89bd6d2cad22ea5b3f27ea4c16cddf7a82d86368345b2f748a7416c7c42e1fc86f16c5ca5e21f5b13200a5016c2ccba9564f4731c8cfe3054f0b3ea8f0a3e84f3b3ce8b123d15aff0568d069e35ad73ec88316abcaf639c8306918870a487910a1b15a8b5ce9a73542838e59a5a670ea9739696c39e5185a3b08594f568ad7e65f78df65fa5a1f005801a0895a170ca9461679d3960eb9459675c3960e7a691674cd0e30551bb0f091b9670c0b604659a38da8ee5666cc4a0208409663cc7e114598337185e165ec49653359732ef8ff9658cc4a1308076102457f12f857d61ddad661d9abd641c946597587766684a2704586f40c90ad0e8c3a25b3481b13f84fa2069962116576b0ea94c55d4cc8a116514f015914d2d2c38e57542172d18b4a1e782169839a4148dd2365d49aae126998d5d4c4a6123997948ddb866af849266650f723f8121370c39e5814b2f48d83e1206cc06111803d1aacc7e116457b02d80ae16d444b15e8449175cbd2177457f31f80b6116457733d84f1085c79e085444b2f0991e5e283965b54217085857e170844a61b857e085881a6ec85761a186aa17545772f085762d18b2e3dc98965d483965a446ab0d686a9206c462114844e31f80b6206444b112878b1f3881d1aacbc25da9465175da7211d9a59112d8761a7986e0ff83fa15f857608584621829bb22a586aa1d28502141a7f61e2912a43e85d611299ca37099721768e2643d9bdd175c4621158c0631f803e0a585d66ee84aa6f458772ad8aba1bc86ee1d286a961bdaa608550f72ee8bbe621992e34d99053e0cc8a114457f6e390f66e9857e6e68d6a6e8457f43d9ba60859aa63e09a1e15f8576118860a31f845602d998e61ba7de04d804608b835e1e38176411913161be2f613a50f715f8216118a7f6322a7ea114457f3e082166879b866bf84866e690f615f856a6e9a7f26d250f743da7fa6e950f73e09a1e0859aa615d860a2ee8bbe8bd84ea9f790f6699836266850f76bf9b862d18ab62ae8b2e19b86866df86ee3dc86a661d4f8315d821618281be6e39b8661b9afe120998e3e090f66798132056835e6d2a7fa1e39ba64498cfa15ba5e915dc2162ee8bbe15d99c21da99826879ba661b9afe6e184826638f8243d99e6056835e6d2856e668d69634a9685660cbc22ee99a2087821615d986e2ef876a6749b0a6cd84a6660827a3629b1d674cbc22ee821e2ef876a11d847a708999a09e8d8a70259a3085857661b99a1670dbb208559bb030844d668da1611d9a2965ccb462ad85f6378586f118997261b9a1d65cc46266899ba68e8c7e11580b668a84a665c59bb12a9a29668c46261bd86e030a7ea113481b20699d266e481b12b84a6704457b3ee8bbe6cf45772068b4a2d1877220681be668857a9fd85766c5855e6bf457715d85566e459a32068a96085881a6a999a267099d62d28b466c49bf67068f2e6a29c296c4cb4a2d184766c49b2e6a2c6721db59d70859aa66e39b869f49afe6e886ae3cb967a6eb83621a19a65668daa61188b4a2d199a2114844e1db8c7e02d867273199d26e184b266359d312a84ae66659c31189b926ff847612984aa7329b152a5cb4a2d1a361206d9c21aa8bc22ef881a17a8f1e0858ab62ae86ee9fd99d22a586926758ff66689cda3b384aa72f9a8a15995192a5cbc22ef881a17a8aba2ad86ee1aa85060858a966a95ad76d584b21269ad56d5d9ba12799796cfcfd66484a973c782161188b462ad8bbe2a583fe67586863fd85ee8e08ee5674d9c21aa8bc22ef881a17a8aba2ad86ee9fd9c2208599d26cf9aa5674dbf667485666e159c30859aa66709bf66e19ce66c29b3e67485661529c229fd9b556cfdb3e6fd5ce76709b866fd82166a985566749b3f1a19c2a3cb9c19674cbc269c835a6cf976b5da95f1670c216739847667099a26c459c30859ce612a84a611d9aa611899c21a199d21f39cc96cfdb3e5195a8b2f0871a0ca94c23b39a896cfcbba2f0947e0709459674da5a9fe832a0d69b361599465670c21673984aa12984766a983fe11899c26cb86d273259c32d18ab63789cc66cba38274699c23cb99d16cbdb2e3cb9b3d8e0cc7e6725cc772d8f2e7315ce70859aa66e39cda1a19bae3cb9ba1736cbba2f09a660ca835a51f945a07094656a9e7a66a99ce67369b856a9e7a61189aae6af84761299aa68e09979739c462119848e1249b0a8e09999736c46a12684629e99afe8e0998d732c4521138c7e02d99b9711c0b61135bb36fd9b8e66884766c45b4319c8775675c2167399b426689bb2736846212984aa67580b61158c7e72d8f2a73259d76708f2a)) (q (ReplayFast.packedGroup 6 0x3eda5bd489c05e489674f3f2a74d9b0c30e9b0693b24a8d0da4dce32298693319c8dd6399543f3f2943da4be77201e887e3138ee5a4accb62248905a49cfca5794803200a585a48cc523995ce732b9ce5a47c03a00882f1a46cf063fa8f6da45c72a1bc69133c58f1a6c2a2ba3a08ee5a43cf3618f8f4117ec5fe17e5e2b3bd8f41771ddc60959e29a42ca3a28d8605a41c50a05a59273f5992564acfca64a69033f28fd664b68ff64a8fbe64968fb3408d55a3dc70248655e33f295e163ac9fe63a68f36c284d9910cfea91068ef2bfa391949cae6949589f627952e1bf954d97aca1297a68eb0f98689a39c92e05a65db28ca5d9975e5d61a268e33298db1a37ca0ea36c926270654337fa589949cb6e9494a5f25f8982297a541a35cb6e29168d334ca0f1901cbba9014a6721b8a65a33c9264ed68cb87f8f2e89165832498a0a9604d3f2008d3d8f1cc168aea3c52a3ca8e9db58eb27998e9a31c89a2b268c31e994f594fcd2a94fa389a2fc08e242672f2dca72da2ee5522ea646732aa465a2dcd2a5b15c0b3799c09a2cc2c629368af06887b672968ab1eda7f1a29c116a1764f72e78a160458a622168e22243a4f63324a8f2a391c929ce38e29c8afa8ca58e727f89f663957c75f194d61c4952d5f1c7161c697c5a28c04e30c83dda27c08a0bd689b30c83d56c5c08e6c56897068828991bce6e91b68932e781a2994688f0a082922848225a22e73e36e508717a9085a21c47a160685f285a85da20ce4e902687f22785e5907c9da64047bf0c287be907687b37ea589a1dc07e0ba500f2bd870a39c900d619ca0e61968730e596bda1bd1d29db4e6b2228e69731cb827314e2b285885a25e45ef38a85eda1ac0ae00f6867329947595ec96e95e66532498a0e260657730983e1494d4620f9945d421c7f21e7a651420e6be06b4097219923a9afa6e60254b1f420908645c92522c749d3274a575203e36e20368632168afa4858102242685f0688291a16c85a25d675722289de9d568572dda61f2b9a61da14c4f614b684b9558911953e54e2d9506fa12906e631684f3a587fa961684b182906e37f9951a11ce4a3898c158fecada8fe654f3c4a54e1dc89373428935a10c5c6546683f3299cc9485c83e485589f1c5870a627683b1408531a0de4763db480f3a5880e3eb5cc70b29cc5a0cce463dc49c728489c5423c9da0708372423a4dda0bd186466682b0a489ae0a06827020a68d964cbee9646823864864e7f25eb77ad9fb6848862a7b3681f2fe8c123965f237ab9f2e3659f21a06dc962529cd5a05e63a33468133018455905cada90558e30528211626d8e21ef9899084c0ae0846557024a555a03ddae9c9680b022840d9fec8fe33867f704584d59fcc3e61a667eb05282119f8c44e11480ca32461b335da1b19f7c4da332a7c517ec5fa3a667d382b862282467c713684c631fa2899ebc74a14a67ab20c881e1f68fed92bc8ea92b67a70f99b86872c74a14961af82ea1ca362a1ad9e8cf2e8954a9f2a78aa21ba48972258106244678f2fc8c0a396411b02b81199d6c32a7bc4f773dd878586fe0ba86f8d82872488331380862206743831a1d6360a1c59cbc9222758d369cae7523e2671b225891595cc9d69c041ef07b828d078c1e295c669310d84d59a3cc5210366732ee888e43166271f6a501988c7da208660f3bd82f997ac88e6d5658b39ca589956c0b6048654f2ef8f128b58771952cbf29a3652737f8a4d6c7ca9e2a89b1d937cd329974b1f3d08b122c74f3b37e8d163ce63771fca375930db9e72c8d82733646320f8a322b2643f063819a00f643b22580d16c4d0026c4544b27e89f627694493afd2de00f40fb4b2803d03dc0f600080f93abceae29f8ebd8f9ce6e8f8cd2a3e2a3e699763834c1803d8d8c7fe8a1634f284a4dd8d2ce963a286058bdcb7e98862e33f2a7598b0e2c29c6623b3eea54d64dc9e664d6237310a349883c49e9e86143186a34d604ce7660461330c383797fec64a9ea5fc7201a6717f0ca5298941132be8111732caf691847af1eb9cc96d2cb6e6d25b173139b15748cc8a9ca493302c8321080c93208041b705481b5746c31a95251d71fda4390f6cade94943bf0ef83d9377c05e475498b1648989376cdda3028c023568dde3eb47a33c187a28f85ce78f389fe473920a36f5b8f17a83f60fc9b8d431ca2e43149b3277888a265415f2d9815e26c5cdb0d18bc23c18b9e2d95ccb3fa937f38d8f654ccd3324df863e1949fc14dfe18a88386467f653338739ffa18da20d4cad37e4ca8df64cc537f37f8dfa4df5cc7380a2e22935cbf88da0ea35da23970adec67b886127995c232d88f6d706cd3234a9325704c79a2075c0b2dca72d6ffc7d22075bf73fa879a20c5b9b6e6839e0e592816f7c7b220c536b0e992e14d6c7562d949ef4da89d627b93594dad36a27793556eed172473534f4d38fc64d45b936e48c166ee92d56f4cafe2995bbb3f59bba4ba83aa4ac5bbb47e8fca) (ReplayFast.packedGroup 6 0xde8b5e8e5490f245890e2189215a5bc2c22e1aa59a3dc46a82d58532d78975543d50e614666f083a489202c31a3a1880996bc32a0d59461383ce0ea5b650b0eb93b9912ca3a99b4f0b53d8f0a1e6a44980fe03e7d1862e809644b3ec883253d63a7375a9ad617cb3a3434f0b61798523c28fba615585f3c2985d1f7c7de742585f3f58fca617626f0c1a8f56b5dd5a74f846674b5a5b1f5882d143c50e1de4f632e6a37e38c8ede762883a3118e823d8585b1e69ad55cfc0729425673052a26d4c4da5a69c4f0bab1aaca96b94f64c48fb26168e7e59c973e1fba3a63c2a449ab3d10e1b36947014a945ab2e5ae614aac747e94f5ab0cfb27f15a676969a65a7ecafe3ba662780d849680265af96b8e7e3eca62653d65af3c7a5ad973ddb253d606739fa9fa9738fa115ae00e789856a8196abf1698f81696c39669656730e59671aaec4523e08c8e3ea65270b2a525101c4063d9507341c833596bd85a96b984d430c1c641690c192bc96e92b51eb01991e95cac29a5ca59830a69981aadcbbe3ff4e0b290805e3828dddaacc94a29095a526dc67e26d6aaf30f885296ae5aa0ef6aab3ec882d946c3a65505d1b7468b629466aa79348ac9a81ea066d26433443a4316bedb826de86a66be5cbb35d8d9672e6aa36e28f2e6ea6a9f9db8d36470917a8c3a4f393c89b1aa6cb9ea806a970b1a459aa4ce7e9406a8f8f688063c48ac6a84838145dd1763d068b32e1a8b1aa2ce7e9436a87390a8ed047c06e047aa8300981ada9fcccea9c6413904a38da9ecb9a2d96a231d987720d2a77d98ee63a3364e3b3868e3a8db627b2c0a279a18cb72275aa2138aea762d78b3e2859d7a38a82a2a568192a18a411a9dcb5e2cf8a16218819e25e656f2e7a56da9ccb022456a6f26b8769953cc529536947308a945a9ac3463c488061dc51db094a801088c7628c682222f591d9a99c806909685b2e5a859272c8160838fae2d68b622728ac20e2641737fa415a98c5c21c6a0ada97c52653d59273f69925a96cdfe1c5a415699d49a69995eda95c61285c6a538c2818550ac23e08c9cf505ec94a05e4b2f30c8b2d509d42650a93b9a93dd020949dbd50acdf650a6a4b1fd97b9a35cc7698ea2ca21f8afe3384e9f3368cd63a18e9d2c2cb0a87c8d6a87d68230d083799e8e7a2897680f3bea80d467e8d6467a821a91c6527e36a431899fe1848e12218686467e461237ed862e8486a3f0e39521a8ecc329e56a3745ea30e8e28a863df6a333a186e9974c79297453ef1e487894eed3ee4ee6a2f2fb8c7ea8ace663b947bf1bd87bd513cc723558bf233553ef51393eda89c16ea836a2334d89229d4a785a85c346a856a1f7518b627466a1b48a8c15a85c7fe8a76a130578fada83c53219e852da82c0ce1156a07a5491c1a80cf061e98f6da7fc196069803d8d7cf123a587728d785e5769dda647669fb39f8fa9a7dc58e31f9019674ca3228d8b4e2d499d1a40e9026488fba64769f3311887da7bc93e22f884da7ae31a46d592b64a8fda3f09921a79c13aa78ccf613b69df31fa9db402845a0328ac9337c8f633743a33618dae367a2410d4c352a7683a24f869db0e4839650c435357f83524ff69d7009801a04842d70a682d5a74cc3a19680620f769cf009801a11584fa10269cb30983dd5cac6a65ca66f711a83dd889e6f69de890958fcb620e24cdf3118cdd1fac7ea88954e75fe94e60ea963da71c7ee9c466b302ba6b18f8c9da8f869c31489999a6fd57e0eb93a9a6ee9ba190862a84e69bb7b986127b269b70a682d1a6cc89224469af19da275a6acc423b18e59a69cd82365a26164ad92a646653f276a53d8f9c9da8f969a31f4a965a67cd2aa54699b2db8b722de96e9601cfda601699705685319cacd2a9ca58073f59805a63cfd2a63661b2b9a619a15cfd237e8e72a1541ef28481ed61de7e21148c7e61d69938de840e3128911a63cdfaa15698b13684ca02d845d5cac76241e972a2f685dd768cae6329a3ce7688ea9a02c0769d7cc4a10366db28e8a2e0bd623f88fa10a35fa0f988fcd8a360a23d953c686a0251bb027804608b80ed451cc2246e884e45190b9864c8060d1a1473c48bbe95361379b6a75e0c58389025cafa0255b8f1f39b8d2cac4762ca5fe37f89fae851863684d5fe3a629fe2184a191a62c60e1879fc9a61c1f2903695345ea30ea5445871068585a60c0560d88175a5fc4969e5697b04d817da5dc0a61558425a5cdf6e7ef847e7d15e5b79686327f2696f324a59da5ace761b269671e5881da58c7b64df523f282923da57df3a8768642800695b0a882e5a55ca2e28d8e65a54c9a22678a8693c694f3c48f9da52d69e62a83965d6522730b894a4896947230884da50c6d233968d77b39ee21949e59342cb9a38ca3a9144cd0a14465d79758691621cfd6621480f8e8880d645d9123ef991521ace3a2bf8869937c9da93765632b4a8d53a3ce8e95862f72b5a2f5a4fc33e84c4f0f1fc8f0d22bcaf222b65bf)))) (q (q (q (ReplayFast.packedGroup 6 0x1cf8d014b9d69262583aa54952e34b994224b893a14b9d2e694696a54b9e7064b8c3b20ea93dd4b7c47a11d9ad54b2c8662188ba1299cb9629952c74b192ca7dd847e7fb52cb11c846683a52c7815a0121259f4d357d2c64b28d5e12a84a675252cb4b19d3e80284ae80d52c74b192ca11e847e75f52cb4b19d5a122a0b54b1c476121848275952b73b392a34ad92a2a5c84761219f794add2b6989848e127a0154addf467cf84aa7d452a31198472a3d529f9c293be27e95a94a3e15a7c5861686d52837609d1e1859d7149fce769d34fef7739dd21869dc93dfcc329e64e07119824a17390ea42990be89c8bcaa5d4d670d58e052fec8aa2294a4b6b19a3527bc7d607da6a1272cd4e27248af2b48a4903ec7929ea40376e680364d280364aa92e235980fa4ad937a0b1802200e82ea4a88c0e30187d6a71938a8a3933a0e9927e9239f024c840fb00d92e24aa8d6603e92a22eb938627b937a0b18df68ff91a2408934a2bd883a20fa28e8ee933a2a882fe39c870a91f88ae0cd8c9a945936127bc0364d280fa3598ea24b2403735992d61f580fa3a8a3ba2a8929e1f5a6a227ba28e704803600b821a03e929a3048ea22fe8e56008803a181a91ea68841270a92c64a349ef1f5a6a206fa3be0d1928203e8ea298f92ca27b9a5a03e8ea23038c063fb8d5a96149ef0d1a63e3df92a22108a32736a9c6a669c1a27b52cb8ee8aa21f5929f4ad929a4a7528303e8ea21f592824b7929a4b252df1f5a28e0d1929a304803a181932a3c1879a1db52cb4ad8afa4a7528303e92823a892b62be92da4a7c83a008803a0b9a81e29b52833df80fa4a892824a783aa4b7529f8a38b6e0ea92ca39c870a279a61d4a0c7d620e883e4a0929e8eea6a22a883ae49c8a16242827225f529f4a092a63df80fa2b992a24a7a572471a2aa90b928e4b6c7924aec7d620752b72e692d94a4e3da2b1900294349ef03e8ae64a489eea2e52af201834694a9b113e2cf8a8e652934a889ee99789a222293553dfc0fa3a88fb23df934e4a2e50e3e2cac68f64f7f03e8fc63f48fb2ab0a6aa4e34ebf1f49299359d286790930103ec0fa3599b9a4c04d6735980fa4aa936a49f4d6703e92ae4a88c0e301934a0d187d676ca35298f92aa4e2933a4c88d6634d87c2866881e1be87924cb40fb4ab80fa4bb92ba3e28ebe0d192a22488c0e3048c062fe8f7e4d49b921f5a63e0e092b64c981be2baa782954a6f93dfe48e4b94ebf4ab80fa4bb92ba3e292a23af89d62dc89224a28f7e39da7293dfcf7e8a3a48e4c6528b1ee8f7e2758b72923a6a24a281be2ba8baaa6791c13dfc9d62dc8d363df8ef64bda72eaa787ba1f0a6a206fa952a8191c24d7a5722c08aea91892914bdc9d62dc8a7e2a18baa954a3893e2d2a24bea28e92393364b9931e4dc8d361f08e764bf92f63e2926a4748baa2ba929d4bfcfb23ef933e9aa936d4bec9e64a852f72da8b122dd92da75152bb4ab80fa6e692a220e80223038c1200e8c062fe92fa6e492f676c8d524c2938234a93064bfa37e3fa92864ae82ea0b19f356f4c4aa1279d253dfcb72248a752a8d8f7e4708a7e2ea5bb32c089114bbd2ee78c53832dc89223bda2e103ed2ae4bb80fa78c52ef0ec9e6d4bace7634aa4f14b0ccae91440fb6e680fa4ae83aa4a152b32e59bd13afcc122fe8c0e3019b9103ed2a22108c0e28c8c06736a48e4b98d6603e8ebe0ea92b23ef92b53afd2ea3ef92ed03ee28e923884228c9cda03e8ebe0ea92913afc84228c9cda923a28e03e8ebe6ec529b1e4881d3afcebe0ea92893afce763af87c234daa9e0ea92964a687d62798a1688840fb3af802200e803600b92ea27992ee03e92c239d8ef61f0aade4a052e739fa6e28e652af4b993820ea92ad751d3864dba8624e358033f09801274e6fa95489d1403c306403563f2049d460c6963d7b1c5aa0865e6f0eb9281796de927a0854279b5c2b70a9ec6186862e7965e430ea92b978cd2720ea9275787de3279086a678753777f89366a91a1214d9dfe218fa1214bfc83a008803a00d802e4bfa37e8e04ebf3af92e22e48b864dd535f20e935e8df93653afcb762de8b6e3af537720e93868df93793afc83a008803a00d802e3afa37e4ba52db3c18bc20d1a5d94a8d2da4dd83aa4a85fcb1ea9ca570adec670a861618a9fc9a02c4c2a0248271f98825918ce862f0831a9186aff2d48b462b25c23067810e0a4595b2cf9c21642d90a34c988964bd92ea3f9959600cfda600592f64b8fd26486afb3a18e963ff6933314a931abdccf69e26af325b81adabbdd5eabac24a74151e319fa68d0f0c3c231991e1ab9cc0a181676f07da3962d7838197dc4c697d84d997ecb9e90163e39db888a97e451359d950e53d8512ab1964b1f0a48e59245139238f0a3c1a28e0d1a3ba1f5879a9a896522ab877206f81f60768e7614496628f89cda5976ae3105a7f5ab7caea0be6adb34aaa35ab5c9e634aaa05ab4c7ba9a86acb1f0a72dab1e28e59469af) (ReplayFast.packedGroup 6 0x6d194ce1299b51760db526d39b462aa8aae6bd86ee756c4761a997cd752c53253d5d472d58b527345ad70039aaa28b8a3aa279b5a28e8a362d48b561dd86061dc87ce6b599de6d49a5e18e83625a75ad76d1800e6aa9b6e6b5a80a6d7cd966da5ad70039aaa0209b5228b8a3a66182f2697832e18e952d68dca2e2a98a92244891625ba55560aca2e28e82e9539cc62a5d51470d69b59448c27e14b412b22a81293edc55aa21400f0039b51231ca2e2314667290894a60f40f33eda8fe64640432309145003c3ce0039af601080f26d1848e476866642a90a244890e653985ce14f982a686855e6d7852a53d94ce1f799860cc9a3560acc7e06e901a1a784be1c7833266154e76d190126868266097998674f99dd404c22a08d824209399de6619b6601b80b612f90f5199db4612380421994cb36dc8aaa2a49b6a3b98ea65394bcb6779a5e0d5a7c103cc00e6bd9b4612380f22f2982a32c4bcb6d199de097848e010a7b242890e6173853e42b903242a9122016800e6bd99860cc8bca1c780e631f869e026845d03cdb4612380f240499860cc826668d94d61ea94cd68dd9860139b4612380426dba8a242b9a3640c809a0395a3712383ce0f490aa4289122439871e173869e14fa5f5404db4612380f20039af602d9d3e686824a4048a3228e94ce1eaa43e50148c722a88c22319b6295e9b6565ec09e09080ed60ac3ce12f852e5334bcb6da9b460f384da14b997903ccbca697832a010800e6bd80f26619b4612394d2404c4be32cdb6a3659b6d03ccbca697804228b849a0cb953e03c9b72a748a4242b9b6240c8cb26d190120f3852e53b501328b8086a7ca4ae22a9b6609a80f532cdb722aa8a926da8ee63a9954503cc0422f29a5e0cb849a53480620039af60f39b6ea2890ae454903203c99de32c9a1a027823e0394cb36db80d62d48b4e28c8a3a030814a00f80866d893566d993863438a3628c8a2e136a8f26b540f301083ce05b852e03c4bcb28b82ed03cdb6e6778b4e2cc8f0a6dd8f56a558c4e6d889862529829010c60a18d864219186126d69a5e6dc9b4e0109b6a12786826778a3a4049d466d880f2661468301fa6d903cdb6e0109b6a2309a35010ca36310a356a559b761e98f09003c00e01086361849b5a1ca9b4d010c0422f290ae40c80f26d8806a1a099de7529d3e66180a232c82666d15d4b2f280f26d8806a6869b46381c5563814cb311aa8011a0c00e2f2909e41e80f26d8806a32c90aa41a868244b8e11751ca2e28e807219d82f5484cb522d587751a0db5a4849b721ca9b4e1a09a5e0ca8356a6d468301c86829b652136d6872a8509b4d0b6c32a0d58a420b64cb32f280f26d8806a42b903211a8cb266148772d38a2e2cc887544ecf2e54340f342b903203c99de28b913a661a772476db6a6db8d966d1513b016846a32cc0a24764877260887503cd0b244e90ae40c846a28b808632c9b664849b6a9dca9f266188aa01380a20cc80f132cc08628ba4ae25b9b6a22088763189b7222a8ea632c52133649b6d2f2c46a199c0420f5400f003804330c9b6d003c00e42e90a22aa8aae10586f21998a2e28ea6f601080620ba9a5d003caaa2ab84161bc86666d786ae11a8a2e003907a4279212929842a6da8bca9bd806a0139b629dc9985484c46a28b8002028a6f6a72998630f9b6a9dc9b61199c60a184a90a6d3400f6d786ae11a800e7528421003dd466d69b5e1ab846a2f686666d385de0039d59199cc626da9b5e1ab8aaa2ab84161bc846a28d8a3a181866619a9a5e6dca9d26db90ae4549212756c41e752c5526d1521328b80a60289a1a661a77274f9b62677894a4845d472d58b521df877174fc06e28c8a3a052a869749da7a0cb99a5747da760cb999d662da620cb9989723c646a955c232529c81706cbee2fc8d5564bc9467224fb73a8992e3f18fb66475b9b467872a70a5b132b5a3f5696da5a780a22a251a231696da5a89189427835a5b24f894a781519f4679a5a7fe9e5e1919ef94ddd3768489fe14ddea424dd5ad73108e61696d19e7fe863618f9e6561bc04e0f4986e03c5a37252930515bccfa15b85828d084f14d6c75a4d659830a982e9638d57e549d4320e996cd35ecd7a8408d8e8434d7b35b8d7a83f538f0d1a5c14e2cb762b9a6424cd5387052827626b80c27b14d3f3c48d3d2cbc05a2cb514701491454dec14aa6553733f69da14c1c06a4c1536f0119c8d4bdc5ae4bd536b2859c214d8c06aaab535f2b7aa954d5cc2ea7b41ef04081ed4d4cda6a6953232e79321215cc3e215534f18c99814cfc272638533b2b7a8b147acc3647a53373eda4ed4cbcdcea6a4d0b3fa8d0924dc16624d486b2e588694cae8f29f753271e6a8c1297cb9a29753231e6a9194c7caf6951531b3f0a3e53cecfce3ce4adb2b6a541215c06a21547df31f84be1f7857d4c2cbee3008e8232ea9fa3994e8f3c58e8d4c1cc3e9a083bd4c0c5aa9ed52ff30ca2714bec54a05085754bdcf9aa9b52ef)) (q (ReplayFast.packedGroup 6 0x42990e22f686a269d86aa694867e6a6800e1e39a7d1aac05a12383d11a8d0fa429813a0f1860a015829a4d391be178869e1a986a22f48be60f8801202687aa11886aa6c39b3a19f9aa11ead8621ea9a126a89aca16881b92f6c13a1c88d8243390fa429860a2f69a867109cc2015829a19f85e26b48bd2123a2712f6d34e2f2cd826a149b728d8a2e3108f565e547ab1ea84ba0f983f26c389b66ce47ab53386aa0fe9b0e4789b39104cc4a2d58b52104800e1ea84ba0f98bca47d9cd12f2db8228b8aaa2ab8bca698998a1988a426be86ee5564bcb6e09b8a28b9a626628a420d894811eac412003816e2cc88462d3898628b87aa6989b826e7998aaac47ab104800ea898c4a102808a0f09a621c9c16e2cc88462d3898628b8a42541983e0cb894a70543c305b8b322118b4e2618a2e66f866665d400f104884605b8c4a2d38a2e2cc89860f0872666f894a003840a60f808a2909975003d9be252816e2cc88462d3898614caa0e1ea800e65d472705b8b322118b4e2618a2e1c98532a8387aa2f284a62f69a8e290832e5374bdb25297d92f2c16e2cc88462d389867059a6e252800f290800d1c9c16e2cc88462d3898628b840a533808a1299a6e1999c150f0c002104805e04e8c4a12e83e61c982560f09c166c1894aabd88c78cb817d0f0c002312841212e83e61c98a2e0f08a420cb95050f0c00231284ba0f987261188c3637988362d48a3628c8b320f08c723058cea2319b2a69591f63dc913a6c348c7095813a1f7c54297f472705b8b322118b4e2618c3628b99be65f894a33daaf660f90da2908cee65d8d1a47d867b3cb999d0f0c4ba118800204e83c219e9a9665d856e69543c312e8462000813a1c98cfa1c890da1f7997665f866e0f08dc666447df04e825616fc54e6b7457b2d58b5273499750b6ca42017800204e8a2e0d887de45591ea22a857aa60904240e90668c687220b69c1d15ed63608a85be048857a5a247df04e904a35947272d58b527349a951c8c54e5c944131048eee65844131309962211816e2d38a2e2cc867a19887aa26187221049bb66f59a6a6c09b7a2528a4211d97f1104caaa2ab87221bb816e2cc88462d3898613084122909a6e6989a8e2529a5611d86a65f447231308c4a2aa8aae31f9d0a15f99d216986e9104c16e2cc88462d3898628b98f61308a2e2aa8aae250894a6e79ca270588fe10486ee6ca84761a997d5104c4c20bccc4a8f0400f28b98f5000ca2e0039aaa00082f24769962a02a772148867e19e86626d899de6db9b726d49a5e6d38c3638242f36d491da661800e6aa80020bc9a5e0cb9b461298b4e28b8b3210499de1c884ba537872619f9b722909b621e3e5568c888ea2604727677800e6aa8b4e2cca37a6d889866db894a53642f328b8a3a022867a0bc47236bd80a20119b4609584a6000832e03990261c887266d386165ca472728d8a3a2aa8aaea4586051c8db4612980020039aaa18286625ca9b4d104c00e6aa8c4a66180022aa8aae0208522a70841247d84ba1989a5e6bd86ee6d3871f0cb86a653c40030039aaa6b59d46000800e6aa9ad66d68b562d49b6e3cb9b41000c0021f79ad66d1800e6aa8b522cc9b6e6d494f60f983fe1c78f723db86727609b5e88d8c7e674471f6d18a3228e97ea12a84761299b6a6bd998602d9d3e90f9a1a4049439177c93a9554003697800e6aa9ad600086726dc871e17787226d88a422d48a2e2cc8f7257247230039aaa1f79b4628ba55625b9b6e3689b651c7db726d68f2e6db40036978002177c32a6d440031c884622f29a5e6d3829a6d49ad618287266bd86a61c79116446876241e9062177a9b62f6800210a47271c88bca1f7800e6aa84b612e998668d9b6a23194751c8cbca6979b526b58f2a0ca945e52387ae1c8870652247236979b4e2f29b5a6b5860a1a48f2a1e3912a4199b520caa9b60199b4651784aa28b948244d8cee44788323ec9b6e379829a1c8907a1778bd22f88dca1c98d1a2dfa3f93cadb5a6b586926db9b4628d8a2e3c78f2a9759b763b39b5d1c8dad61a49b6e2f29b521829b5a6d18a3628b9116449878e3c78f2a9759b763a88ece768872132cc6a23dd91bd2f2d14669747df60a9d4a6d19b522f28cb211d9af61f7881d32cd82a28b8bca9dc9b6260d99de6b59b5a0039aaa2d58b5232c9a5e0d896362909b436d09b7132cc00e6aa9b5a677982a60d9b522f29d4a6b58aaa2ab866e6d3881e0d787de6bd86ee7174bcb6d498360039aaa6b59b466da84aa2f2868632c4bcb6d19b526da84aa60d8bc9768c4aa6da583760a9b5a6779ad60039aaa2aa8a920f984b61309b526da9836697836276886726dc8ee63a9966d768daf66d48aaa2ab9b4e1bb86a659458376da9af66d4800e6aa8aaa2ab8a921a1866e6dc8ee66d386ee3a986a660d582b6b5800e6aa9da20fc982a7735da366185327685dcf6619b466d484a66d699de6b5800e6aa9a5e0d892530cb9251772cfb6156847a8c55da3) (ReplayFast.packedGroup 6 0x3856e1aa909e42aa31a44b9db6713813aabd85764be8546153400f05b84de14c845219c83ce00382da1378a2e2aa8a920049c620f19c3a29084123b99c423a998490f1ca2e8c888ea0afdc4e3659c41004cf0a2cc813a13783c62d48a2e2aa8a920d896660af80123da9cee3b8950e37d966d0afc81e53d401328b836259992be015816e2d58b4e28c8a3a4bd825e05aa9824f5946241082820af8076100801115bc16e1379ac2149836268543cf11483ce16884de05b853215b45a31989ab915bcf0a11483ce69b800e0b6860a28b9bf26ae9c2e483836219c9bfa59992f61789a26955a32208d8a164f543cf00382da0f3856e69b8f0a04e860a6fc9c2e48383626fe92f668982362cb9c1515bc05a114813a182856d0f3c3ce137816e14b456f19a9a6e30d9c25153dc366c3a94268b400f11482da182800e198866a16a856e16f854e7018da2705454f04e86aa123909e42ba31a41190321538da215d85461ca9c75153c13a28b9a8e728826205f857a27ca77215399bd15bc56e72c8da2727456f2a48aaa3b984de05b852e04e8a3628ca2c212a85a25338c5a1328c8a1ca8c1633a85be95d909e8c684f214f856d16fdada3689acd16ac05a0159a51168ca922aa8ee6137816e2d58b4e28c8a3a12a94ce13284da1ca80b601e803e05a85aa15bcdaa72b9c763a9854660844ef12a9ab9003c00e6a09a7605b8b321378b4e14c9a8e26089460d7965d003c00e0d89c3e3689c4d003cb3205b8b4e26084de14c965e0039c3e2519c4d003c16e2cc84de14c8b4e260965e114860a28b84ee15b8672955857a7279cae0039c8115ec94264b456f015813a28b856e0988942251a9826b69c8a72c90429dc90a666f84920f4456f28b9c9e7289ace2cb894a0959c829dc99ad13bc60a483816e2cc84de14c8b4e260965e11484ee15b9c162519c0515bcc9a11482da12a94ce13284da02d856e71e894671d456f1b48bd913bcc9a5978a2e5998aa62aa8a9219ca5563b98906178966e5968ea62129c95114c5da1379a6a1149bbe0d884ee6f2816e2d38b326f58532260990513bc5da1829a6a0b684526ef920e6f0813a137816e097a98240ea31a6f585324be8f0a68892f66fa4453015813a13784526ac87aa18286aa6ed445328b8aaa2a4867e6ed9be21149bc61048a423b99bce12a8ea65fd83e661244530158a2e955a32224e88aa114817e410902e13b9992129854f0cb80f513bca2e9dc88ee6f38daa6f2445309882566f288ee66442db176813a13b82da19884510b6c5da04e82da114dbda1689a690b6c4ee114813a137860a28b86722f283e60fe856e1539a6e7079b0670980560d8872243390d642f90463ed8186665893a0b6a556700454f11484ee15b860a1538be26a5454f11484ee15b867204e84de28b87224359046360854e6959b3a6c880560d8800e1778185153c45213b856e153813a1c88d8243390be2f283fa0f984de18284763ed85be9ff822a098809a2f79a8615e90f66a0456f19c813a1378a2e6c39c5a7189bf211d8bce15b9c42667800e9dc9c392f2c4ee114813a2f29b0e7169bf211d8bce533856e71084c26674bcb114813a1828bca6a59a6e695854e33e847630ec25e97f4bcb2f28be36cc85422f74bcb1538bdd178dc262909c0113bc13a13b9a526b885a301585e113bc452182805a13b909e1aa8c3a0f444ef04ea31a1c89b3215084e1114c5da04e860a11484ee69d9a6a6a59a6e198872269497be1aa44ef17684522f284de2f884ee19885a271044ef015813a18285e204e9c1e6b886aa427a31a13b8cf67334be30158bca04e860a2f386623609c1e2f89ae12f3cd827164bcb04e84de1829bda1c890ce4299bb61aa9ab21688d826f345a331f8c4a67444531148c7e1688bca6a545a30d880561df813a137860a2d58b521e18bde44a912644c877617a853e153854a429a31a4119a4613ba98266e8bce09583e267184b66b844532d5877e137860a2d484521dd85ea2f7853e153854a11780c269144531df813a6a5854e1c8a31a43885da69a84de2d58b521dc85ea16887d2117845203084626189a0d168c5da69a85ea1378b562d4877205b94f6a9783e6114845a69b85a202d9a0e65d84a661845db1378b562d485d2176877e1dd4c3b1199b0530dcc3a1ea83e12f8c6aa1eac7aa42b4bdb32285a61174bd312d9d09177c5de6c646a311d86a6108cc6610845e31a88721176c5da69b813a0158bd20a6805604e860a1788be213b86a31ea90d5176c13a18286a22f6903a176805635945db182813a1a88bda42786aa69d9a5219f85da43f90d22f9e9e26a345db6a68dc6182813a2f690e285085da5d59a561a79a7a339aabe683846215298612f6e31a41e84ee138a6122f8854217685e21a7829a6838ce669546a31a8813a1829a96716829a2f69ae21aa909e8c6907a13b8be21784bdb015813a19f9ce24d38bd344087ab4118d651a8c13a137816e1828b4e28b8b321538722433a31a))) (q (q (ReplayFast.packedGroup 6 0x18ba0912f8e9be0ea98e12f7c8064e34bcf16780ae26b827a2f14bcb30b805e2134bc705682192e9d4d65f3870a5f9458303990b61604b2f30984a289c4b2b27d948528cd46634c947d26de8725dd498b3858de1255cb9e26047231c8987d212cafe21f4837621987d1ead7460e5967d1e3cb9690147872bf8ac91c9cb9692447233f698811c7cb0224246d312e93011aacb222c9917625546a39de9d991a5dfc22948ad22b795d119fc52a3c246639b382ed178c5e252e465f37e871619745df19894bd176c5de176466b005a505199c38e198c3960e493bd178c39657045df0e3839655045db52883aa5d845bf0e9940116ac1a226045a37f386167ec43c30f09d4115ec30e9b345770b382c255e456f006a4e5158c3965e1450b3f9882d13bc39e582439b0e693f1116c2ca5b244530e7961110ac39e58544230e397a1104c396531440b0eb93c50fdc6167bf43c30f0a0450f4c08a9d743c31289f490b5c2ee966429b15e9c22728400f00380131e78011026caaa2ab86e9003c2d60038002026874a1a2409b182829a0b585aa0f083d242a912e0268e1270d409b182829a0b585aa0f083d242a912e02683f61589a9676d9c590fdc60a0a682d616a83c20f490a243998150f8c25606243cf15684210f0c2d602683cd0b5c2d602683c293043c76a39cd62909c890f0c2d60269cb90b5c29a026800e000816e1828b4e2cc83f626183c2145873a19f99620b594ce12e83c635d9a950f1caaa2ab86ee0f199aa6f19c021c79b190f1ca2e252983e53f8a42178832e67342d705b83f628b9a8e66f9c8a6f59cd67058056290832e0b594de41784ba5ca9b290f0c16e0fd829a02683c20f1841215e83621029c8a10a84c20f8442b66f9252705440b2528d7672443c702683c60f0440315686a10f8ca2e58d894a2129ca223f962d0f1c16e2cc8b4e0fd89860a6835e58c83e659743c37138d76716429b0a684760269c1e35d9c150a6c29a6ca809a35d9b310a6c462026800e000860a28b83c6015829a0f0a9f60f3848e12499969dc9c162f18d7642b9a46724904604d8236252817d0f3dae235d9ad90f0c29a0f084ee6b443c31238496703429b0f18462003800205b8b4e28b8b320f3829a0f08bd202d840a162845a13ea9ce8c18c5226183e27139c621999c390f8caaa2ab873a1ba43c30a6800e00084620f8840266799ce145a3060f099a9100c29a0f8800e00083c611884a66fc85168c19c261c99c010f8c67e66784a66fc429b00380020f383c6118809a05b860a2d38b320d8829a0f88672314a9ce10299c666f999266584aa66d8cb2a7d83f6669996e26199aa162856625296810f8c3621df8b5228d8a322cc8f721008c16a73840a67199be67383e23cb84fe4069692159996d102ca3228e80762e944032cc8b521df8f720d8816e2d38a2e31583fe2619666543965ea068a423cb9c890f2cf2e730429b11884a612b84020d8805605b86726ed9c0e0f2829aa7d83f6689840a70044031009c25102c13602790ca20d9245100cb322d4877e3dc816e2d38a2e70383f62619c0270585e23cb894a65143f72d38a2e2cc878d0f3cc7e0f384a612b9c0d0f3cc7e0f399b612a99950f8ca2e8c1966629099a90f3c46200380022fb80761028a3228e80b6140803d0f1c3c631f9a8612a9a6d0f1c60a00380020f183ce65d84a669b43cf28c8a3a01d8bd202d850a00f43c71188a2e16a9a5212584926a19976a7da7726839a7e04d823630f83e242b9046104817d0b6c592742409b026877e0f1816e14e83cd0afc47e539409b0af809a1e79bf10afc09a00380020b69bf26c1873a0af42db0f1809a00380021059bf21ce8f0a0b6869626d9c2d0f1c09a003800234183c67038d9670543c728d8a3231c8c4a305409b0f1800e000809a14580110afcaaa2ab8401026c3c600380023418a3628c809a3228c160fd8c528f49d21026c3c600380023418a3628c809a30583f60ff8c4a15b94cd026cc7202685766c8409b31c856e31783c600380021828a320269afe533842a0af83621e194f644a9b8e42f9652153a9761a99a321d29a2110ada0e08da976155a315026c56e00380021828a3228e83e60fe850213d803e026842a02b84520d585bd114caae2aa96225178552749874a1bb96261a99a6a0cb999110ac5be0af9db60d8912a44c962242f9046154842a114869e1d285a116fda863659a8d168d62658886a61559a2115dcd966ca456f11d84aa6c8445370d9a7a4539a310f1c16e0f1845214e454f1548b29114c79e0f144136a3894a69f43c700380023418aaa2ab83ce1ce86960f18403262872e1ba43cf0038002341868a1a685ea26283c70b68a3628ca5c90b6c4ca4a894cd004c79253d400f18284520f3800e1988012137816e14ba5ad004c13a69486aa427a31a6a38576151872a69e400f11484de05b800e00486726a69a762d48b326a38f7214c9139004c3ce04e860a69486aa427a31a2f9400f0f384520b6860a) (ReplayFast.packedGroup 5 0xec83461f593ba0e089ee06f96f62798baa47091ca88e91b25c3a87a54fddb25c152a70ea819f0bb84ee3839626520957a54f92a6572955a56495ce76c8e5e5718dfa1bf9ee245383ae0d593ba77c819e9bf559339d8b7a4a9914e0eb83461f593ba91ea63e27b951e4da95b2aa7959158dcaae0e144ef13b96ca13b962f0ea957913bc4ee451c79a4ae4e171e687d63c18b9e3fa8e168ea44ef451914e13b51474519481589cfb2589962e58d928a6455637589962e58d8fb27f195ce0ea970d58dcfbe5c283aa572562f58b957a58cc3aa5b2562f5898fb29aa4e17385961d589cfca44c8a4a76c8fda530562347e95cd383d6ea3839941569c8063c483462b08abe2a9aa120e14e0f0ea95a51b7e86e49a46db1b686de3834f373bd8e760c287c68bf925e498a2b24438f363d0a90e9a14b1b94b8b1a94c52c32bc80e24b055e75c897b20e395e5541c7461d089362d954e796a885515dc0829d7445b15d845a51c54df76a8f65536e72280954bb5f386fa535545f00d8bba9764cb332ca13a7ec864685e43f7517860e0fd545f852863a7b24cb332c9fce18ba1d94e3d9ba71182814d3c38e58e53173c187754afcb362cf8169494c83e21089ba00d524f17c9315491c3aa0e795e92dfcb7e6c4520f0e3979947dc38e55051eb47d91ea7a551f79f491eb47a863a185a09547ade9a1839e91478c39652551db155a00546fca2ea9e5177520960a0e79701455d14e5e6838e570514f0ea91470e594b944eda666a2513399d839644c42f700a80160bd51370e395d944cc39e524512f01f808270a512b8eb8ee1449cfca9be511f5d7839662c432b44783260ca9d51447dd0e0cc9e85446cfea20b51172b98ba9440d1027a1a07a18ca06d440d1027a3861681c5103192861a7a045a3a6e85a279a50ff3a186f143eccce13650d3006a71542fc61a6ac50b7a568b6541ee95e41e86461929e6941edee61969fcd418c26a0909dc5417cbee493502739c9371335cc4a3354d4b3528e9220050133a5831a1bc9d1a4c083853ddcfd6a4947671d9a64e1dc4f573c18f2b2e78f713bbdcaa6028fce6034ea73a997fa3f298069c498093a9d8029c498063f397fd10fc5ea10f86e1384ca1625f4e0b382849a1299f79382e0b61249fbd372c2ce29346ab27e8d161aa43f300583f297d4dc727da435359c1168ce4ceb3be8fde3db4cb3184861a8004c370bb99821a34be72f98c3682986127e14c37191861a7da4be78309f6e)) (q (ReplayFast.packedGroup 4 0x383a65647e99561f583469aaa63e3faa6a28a389ee624994e06f98da65287c24c64e17453920d294c43675846e70678ba245586e657095ca94287d60d18bc2383a6a20df89ee2ab95b24e095ce3c4815e3e246e71b983aa65446e75a882ee38591560678e0e41b83aa1f58b8e62e98da62482c21e086fa34586e66538a5276c9eea1f0995541bd06e455551f39d96ea547aaca56c83ae27b93b95bac34698fa5095a8c7924ae915541bc34698fa655385e28e455419f24e819e57097025a8a28e1f598da5d582ee62e82c2294906e76c8e1665599521e09eea1f0972541bc93a06791465ba4a531e598451b9ca5239c906e1b957574b696a15cac7c286657270e9989292393b95a8c93a06796a15bad9525c098ba1e0994e5c095c20bb8e5e41b98ba0b09ef95a8d5c248397015a4cfd657256833f295cd599d1ca46ca87a4a696a158ccfca60441df064892e0d381dea414f571e98f554a9cc4a3148ee513bc7ce704419f06784ee8a3917513bc19e8a3914d067c19e13b92a658c562739f8fad582c19291752a74a984ed571cac20e1559325b85394a9c7920e783aa4ae960913bd57a1e494824ae914d067c4ee589819e4a996a25c296ca2dd96b22ba9176) (ReplayFast.packedGroup 3 0x1e487da2074e179ba8529143e2ba1438c152c7cb1e0d947eb47491251b9c5c284245e3005aa81067c5e25c087ea47e970e3f285e21fa91fa5c394825c086e6385819d1fac5e25c0970a1fa8fbe3f4953e5c3419f5ac8e761f583460678e0e0eca6a24eea63e07d968aab296f51fac5e25c294825c08aea0678e0e9be91c28c386e60d18e165ac906e5c19db25c3938260496f61fa968941bd6b21f5819e3838aea599a6f9385e28e1b9d176178c5e21b995c25a491fa5a046e70ea920e1f5aaaa178c6e63859622570819e38385e28a3951e55645e31788e170ea86e6385819e))))) (q (ReplayFast.packedGroup 1 0x36d91fe480917a8aca2fa2674baf2eb8e721c28ca6278a3d6222921e403917a9b55177067962e455c19e643514fa9d85e541bc79ea3a4793) (ReplayFast.packedGroup 0 0x100f)))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(0,55399466),(3,14524141822477),(4,96949),(13,105667),(16,3699591022661129),(37,15146926024837),(38,28369841842),(46,14321487254151),(49,32130567823),(60,17488635068545),(61,9293627408785417),(62,33887978165),(68,7508591935836805),(70,11564237001348),(71,14045654620809),(74,22586397257),(75,4439367835581750919),(85,8811378329066123),(87,2310156276534588028047),(94,1007151529888315349514),(103,55673428),(106,14315832778760),(108,27425579149),(109,27425327757),(110,16036111404687),(119,27560583819),(120,7296516234747524),(123,27835835015),(127,6837815472627332),(128,14247790450827),(129,1792763079078849356932),(130,7296517979840132),(132,6132957785691273),(133,58550957),(135,14179607584911),(136,26737658318351),(166,14527778298381),(173,12252775786643),(175,20217631886863),(181,1210884567535356663065117),(182,8424893404237449),(187,55666837),(188,16038525750949),(189,28501420679),(190,605636479971047367548990),(192,12528158519831),(199,13356179985540),(200,12528190827142),(202,11702210941977),(212,50412688),(220,10066995192540174),(222,21381065870),(223,25543128214),(224,25543128206),(225,25543126158),(226,13078081645710),(230,9908497692697),(232,31998411313),(239,39209685029),(240,2143214871364120891942),(241,8599512944793685),(242,4403690527253647421),(243,10351840516657191),(244,16035841395349),(245,20079522631717),(246,23381421615641),(247,10280715587439108),(248,4830536183835791876),(252,6416017343713413),(253,4618312932344754741),(256,10351840919839271),(257,4620600608031854757),(258,8876374039476760),(260,8877336112151064),(263,10347922430381574),(264,8877336111888921),(265,10351220965264902),(266,8877336112150553),(271,13081309961863),(274,33881424001),(276,8736598086924313),(278,28504517141),(312,40008963594),(313,40024693803),(314,40026002959),(315,66421431),(316,20492643227146),(322,34290893502),(323,2236207379969999462042),(324,8948671639255068),(339,10351223251427879),(344,8738939655471645),(346,3392699689545523247),(347,47262347),(348,17694118477491),(349,16035841395341),(350,4403268670215765655),(351,31320526473),(352,524607676662008246438916),(353,2787442124183280833038),(360,9019453372170293),(362,7754883078380177),(367,5569039287466521),(373,10773365787747858),(374,24200636445),(375,10877029857816),(376,27418237575),(377,26078940292),(379,17212540022453),(382,2162383178333674083460),(407,2843054648604274209300),(408,8600134112848530),(409,37764637),(410,47262343),(414,3807662110110177800),(415,25277581441),(416,28367202957),(421,65120345),(424,2364864803238553090056),(426,1182846662792788582924),(436,16455271533199),(437,10351841726713381),(438,2051487105161052909223),(439,13484423646322249),(440,25549431974),(441,9023159380500009),(455,8775229331048584),(456,17068245713454),(457,14665220201100),(472,199463),(473,3429362909902877842),(474,34154060974),(481,4494255868762229910),(482,50690231),(483,8810758510844570),(484,66945717),(488,34426170037),(490,13217534886446),(491,34022458037),(495,5588619080542999071),(503,1911253236553883658),(506,29497726644301),(512,34290130095),(514,17135757513375),(515,4602202074095644335),(518,586198478063903916389377156),(521,17626462255287),(525,17343123620398),(530,8776605868591748),(531,11406618723912196),(532,11406619797654020),(533,22276404709925),(538,33480354509),(541,7438223057164420),(542,15695473642116),(543,15696547383940),(544,16864779537037),(549,8177644760814215),(551,14321487258247),(553,15833181032070),(555,2310249452542388765),(556,17066891210264),(561,10525352085689348),(567,4439755275993715350),(568,2273154701721233337481),(579,2143720755092259411080),(582,13839371951271),(588,12528190827145),(589,27702433451),(596,5984022775561750540),(597,17413998744716),(598,2310249450929689117),(607,27971127436),(610,8918859492484786),(612,20218434833935),(613,11759150178276422),(614,11757088458445326),(615,11759150178276366),(616,11759150178274318),(620,11759152459977801),(621,13769706619464),(622,16383207118022),(623,14321487285390),(624,16383207117966),(625,16383071298190),(626,17556538482335),(628,2309719967764617801),(635,27833745041),(652,14179595204632),(657,11970670340647492),(658,98462),(659,11970670340647444),(660,4584078885400695463),(663,4565151415369017996),(664,32805067465),(665,14872049166469),(666,34022468244),(667,16796599290004),(668,8600133716494996),(669,4620072972898303023),(675,158742090460163964025488837654),(677,15349994057397),(679,29175148210),(694,13238136261078581),(706,15970885230140),(710,158763969405764287012009438745),(711,158759067349006574997564041228),(714,10891835416),(715,20080189772292),(722,17333976317469),(735,23380213668425),(745,8738942889259560),(746,12393708111573072),(747,2310107888001248793),(753,7259960828305030),(754,11407237199202829),(755,16452051345033),(756,15828877396617),(758,16449638321798),(759,34274895007),(760,50405405),(761,16791486097968),(762,7011619336587609122),(766,15833180736585),(781,8599580594743940),(782,1911253443115227658),(804,8142874722520726),(812,9023990740877365),(818,8530729728574633),(821,17073763340453),(823,8741766837915785),(824,33347178664),(825,32125832847),(826,17557489039548),(827,208749),(832,8425243860378778),(834,34022468289),(847,17626471433391),(850,66965167),(855,31182098473),(856,34021161148),(857,8777703231672977),(862,32004702768),(880,7188482622502937),(881,6633810855842595405),(882,6128983214411508253),(884,8883743705385140),(886,8988741414250158),(887,22279762250253),(888,17212950832818),(897,3372498558468),(898,15964957594121),(899,28507678796),(900,14114521948812),(901,3681563868406028932),(906,7508385776350865),(910,4602449396973798575),(919,17350658468020),(922,11757088458169870),(931,64087735),(934,1144975072032787807147140),(935,1102436881185352412123286),(937,8739012682514984),(939,13238136269230136),(941,8742591614003380),(943,50686639),(951,34425137384),(955,8954181148803624),(962,88193),(963,4438380400714519684),(969,32136582823),(970,17419646114492),(972,14037734197265),(973,1182883854808692582943),(974,13378667588909109),(975,8599498025885717),(977,8847939646900418),(981,34021153453),(984,34426188501),(985,34426185916),(989,17488603824664),(991,20080727443977),(992,16448428265639),(993,13449243308645438),(994,66968735),(997,17075374771368),(999,17626477227246),(1000,17626477227198),(1001,17626477223102),(1002,17626476174526),(1003,17557085609150),(1005,20218437193225),(1019,4401786243832358924),(1025,32936921749),(1026,26757124263),(1027,310076322151425337835151374),(1028,17549015994527),(1029,9058839049895598),(1030,15828877659791),(1031,195407),(1032,221977),(1033,4265293525324343),(1035,203529),(1036,207625),(1037,166665),(1039,201485),(1041,207629),(1043,199439),(1046,207631),(1047,17350658477780),(1048,7328126363509257),(1049,203541),(1050,204565),(1051,12462161482388),(1052,6146009968129091592),(1053,215833),(1054,9023988857634869),(1055,213789),(1056,3970782161124006538),(1057,24609382061),(1059,1425850945823847446),(1060,219935),(1061,221983),(1062,204577),(1064,201509),(1065,203557),(1069,2309849960702907853444),(1071,3807312189445138980),(1072,5315868105148994566),(1073,8670639898856598),(1074,9432782736202244),(1076,28501420683),(1079,217903),(1084,17414668774036),(1085,4204719950711295108),(1086,17138171857032),(1087,17136699133078),(1088,8597241712372266),(1089,213813),(1090,211767),(1091,215863),(1092,196407),(1093,12393711334111312),(1094,34022458046),(1095,7190002638284829),(1096,7365445096120969),(1097,24206326935629),(1098,4620463726096658626),(1099,16791480109621),(1100,34132786273),(1101,17471683706397),(1102,88222),(1103,215881),(1105,66421407),(1106,203589),(1107,7226634971980422),(1108,207685),(1109,55623764),(1112,34021144731),(1113,217929),(1114,213837),(1115,33065624735),(1116,217933),(1117,55617565),(1118,211791),(1121,217935),(1122,195425),(1124,196437),(1125,21380014731),(1127,16792828323893),(1129,7444104811786046486),(1130,7516303143849202714),(1131,7444245549811274778),(1132,215929),(1133,40025480235),(1134,9293627406424585),(1135,8918855859934362),(1140,220001),(1141,34005150367),(1142,1737062235410834150415),(1143,7155734524663464994),(1144,5921845217868312),(1145,8670227179323015),(1146,12943191206448),(1147,17278171191948),(1148,586580704477758832776196),(1149,12382404361757),(1150,66976449),(1154,217969),(1156,28369314986),(1157,13839362495620),(1158,5588935808879710742),(1161,6993426466999638538),(1162,4511883240118262426),(1164,4402138085548386845),(1165,29973614633),(1166,15147331818117),(1167,8177645568496324),(1168,17205148857387),(1169,11566103941145),(1170,16042560671909),(1171,17205419928211),(1172,62496963),(1173,34426159799),(1174,8775229330510472),(1182,12815647311435819),(1183,2292127782255492151),(1184,4401786243312019976),(1186,67239583),(1187,4402843837669613621),(1188,17557354545311),(1190,50691253),(1191,27418206744),(1192,31182112809),(1193,17144227410085),(1195,8989365527207583),(1196,17139791923348),(1197,9059527703480361),(1198,50690207),(1199,15209858668683),(1200,11545982225633817),(1201,8177090298945577),(1202,17347023047301),(1205,51216481),(1206,50686623),(1207,5851894027407911),(1208,47259700),(1209,33868544046),(1210,3529349439520732123703),(1211,4313724856513952435),(1212,20897309675529),(1213,17693038444175),(1214,20493046666767),(1215,20080727443972),(1216,32122162831),(1217,5232362016805),(1218,4620569624287471785),(1220,88095),(1221,17411307295898),(1223,6777926045398493721),(1224,34022464193),(1225,129725),(1226,4422058359308765320),(1227,17350524261044),(1228,16792828303413),(1229,26267918594670),(1230,23380213643801),(1231,11978432912009),(1235,11557767495193),(1236,34422182449),(1237,11407237869474308),(1238,7826077127376555),(1239,11969020128410137),(1240,5782117830693),(1241,8597929985077813),(1242,27567399557),(1243,9291426235685385),(1244,4265433515735113),(1245,16792832002101),(1246,25278357131),(1247,17626208499893),(1248,8744176229965),(1249,16452050296461),(1250,2310320030672798288),(1251,6415535501550220),(1262,28491950096),(1275,50687669),(1283,24198325389),(1284,24206191245),(1285,24200636444),(1286,3363148210608413108749),(1289,4548368741393558032),(1290,9638992945679),(1295,8950044011315728),(1298,27686642253),(1299,8953905079999656),(1300,13218598908457),(1301,17075369240229),(1303,33612203674),(1326,6767928949369384),(1328,65092728),(1331,45174824),(1334,3212413726655277606),(1335,4620604807182910652),(1337,5782654701605),(1338,23399023150),(1341,98476),(1345,4006951489757084331),(1347,66148476),(1353,25807601689),(1370,17479206497816),(1380,7367647749560996),(1385,8987300187967135),(1393,26759216782),(1400,8953890286387736),(1401,17488611441788),(1410,7226147490568838),(1415,8812748686321823),(1417,17557086395582),(1420,26267911220783),(1421,28369829518),(1423,17626459618958),(1424,8178677569393288),(1426,3104080840179346972),(1429,12428067177802260),(1436,14038809517709),(1482,4294120618105794095),(1487,13768093671561),(1490,8948808938970141),(1492,16448426692230),(1498,8877336112151581),(1517,151333),(1518,17136699140767),(1521,13218342826553),(1540,26268053302831),(1542,8883537131694229),(1545,17143951617705),(1550,11759150178275854),(1556,15146256009371),(1558,66421377),(1559,16386834666666),(1560,10699422553873933),(1561,14252498297486),(1563,1298869033782743558),(1565,1021971353181759667769385),(1571,6766965544996893),(1574,4582072751254175263),(1575,13218614407737),(1579,8738942892437561),(1587,8953897133851188),(1592,50405472),(1593,14045667181137),(1594,14183106134609),(1602,8951012538252399),(1609,17350644531809),(1610,34156413057),(1612,14183645102673),(1613,27432886863),(1622,34426157211),(1624,31317904009),(1628,34560130752),(1630,4758337853920645636),(1632,28501158532),(1635,16036111405223),(1638,16034767653517),(1640,2301059428327085933749),(1644,25795244049),(1648,11567324271236),(1650,4367733418490417319),(1652,16386165417642),(1653,37798431),(1657,10877030120472),(1671,14179607584389),(1674,4548368743010462248),(1678,58556597),(1680,114368),(1682,50690111),(1686,9021519249342541),(1692,45137951),(1700,50347549),(1705,29976250409),(1707,2310107472457124889),(1713,98335),(1721,13216729550877),(1727,32123213455),(1730,8777570231616681),(1733,32935873173),(1735,29173309097),(1737,10382763205074445),(1739,15965241806889),(1741,8175715625232944),(1743,6633810855835492369),(1746,24206461151824),(1749,14321486209675),(1759,8597930391460521),(1761,16791892482729),(1764,16661580728449),(1766,16793230977077),(1768,8386823752571957),(1769,15967257449096),(1771,16930540702879),(1772,8776878598490248),(1774,181069),(1780,5779596979229192),(1783,34426159789),(1789,66450113),(1791,50690223),(1794,8628502081608248),(1798,34154072750),(1802,16791486146613),(1809,12530342776457),(1823,4757210232805659140),(1827,8597233367018021),(1833,12943600472716),(1839,16386428555344),(1841,1182847719083229604377),(1842,13238136266059289),(1846,17414267180191),(1849,2309649599555723305),(1850,16035036089990),(1855,595841864647956746922434186),(1858,15828877659785),(1863,3807662936205324825),(1864,16448427479207),(1870,17073763371081),(1871,28357499529),(1877,67239607),(1878,3465179622076604967),(1880,17486885510315),(1883,16447085301389),(1886,28642218644),(1890,17625670871253),(1895,6849983777411741756),(1897,3736558609911311),(1898,8918790232984770),(1899,17626477220583),(1900,66974401),(1905,3752000702277491721),(1906,7634448818185),(1927,4293701090009443854),(1930,6849983777409644604),(1942,3212555705253387796),(1965,6626916070092853),(1992,16798729693204),(2034,13287197856396),(2042,4618382336314599987),(2063,4401787484004968998),(2073,4620675175792346302),(2077,3536811502715556885),(2124,21381064334),(2125,2356470166586377715354),(2129,2355930439971835050138),(2148,4601426640569989279),(2155,31998400568),(2156,8388188859035697),(2159,32004692024),(2162,6733158401001612),(2179,18281157157),(2185,1996002546301737705101),(2191,17623379148911),(2203,10915890115400217),(2205,16654588274325),(2206,8777841881485974),(2207,196477),(2208,13238136269205017),(2209,49888918),(2210,17075374771400),(2211,93855),(2212,4602096853289079942),(2213,25543124622),(2214,34426707134),(2215,17411574946458),(2216,27836912270),(2217,7118946850904203),(2218,213845),(2219,181077),(2220,213885),(2221,13357121608836),(2222,33749059778),(2223,4151347050875278490),(2224,60923960),(2225,16454879108267),(2226,4439755275991616150),(2227,32132126375),(2228,4511425704485265035),(2229,4511425704489727115),(2230,8741556645612680),(2231,15695473642133),(2233,6363594879814121532),(2234,26669745721360),(2235,2254617815286635663509),(2236,8177645703238280),(2237,23376050819604),(2240,11841933744778),(2242,166669),(2243,211839),(2244,201523),(2245,20278834384912),(2246,199467),(2247,17143954770068),(2248,28506688165),(2249,17694254268607),(2250,27432946341),(2251,153357),(2252,17074569463976),(2253,196449),(2255,201515),(2257,16455287541928),(2258,17556665624210),(2259,14252096430734),(2262,13449243308613151),(2263,2355461360683372335748),(2264,45956758),(2265,13081981577898),(2266,8777776389260469),(2267,8988677133927599),(2268,8883537139820723),(2269,24609382054),(2270,26488164517),(2271,34022468292),(2273,7754814357316236),(2274,11759150178277958),(2275,16797136956052),(2276,16796599294612),(2277,14252096437905),(2278,34290130079),(2279,34289608370),(2280,17557215627458),(2281,32931145365),(2283,17144362944706),(2284,6903987312525075478),(2285,14252499099281),(2286,50675350),(2287,64848543),(2289,2162420405603339437210),(2290,14252499091089),(2291,24206461155401),(2293,13238136269738552),(2294,66928278),(2295,17626478013678),(2296,1182576623770496963086),(2298,17556679805122),(2299,196473),(2300,13449243309403679),(2304,29712021682),(2305,8811239547181722),(2306,17419646118588),(2307,48053902),(2308,2254473559152356824198),(2309,1182775521026580179476),(2310,196399),(2311,14182007218765),(2312,17626208770748),(2313,34291970750),(2314,6777925770110070825),(2316,14818745019035174),(2318,7083486392946823),(2319,6837676288580230),(2320,17419505599157),(2321,8811378329098891),(2322,8811378326978195),(2323,17557489051864),(2325,9023159384956969),(2326,11969020535539732),(2329,13238136261865001),(2330,17625667186871),(2331,1182883750150548782136),(2332,5844461452025385),(2333,17419776673986),(2334,13357121610372),(2336,5588619561984085017),(2337,8883537141147816),(2338,45956750),(2339,45956753),(2340,15146256538252),(2341,5984586550283639364),(2342,8177645567419016),(2343,17620136149581),(2344,4439684908055106198),(2346,8530454180632258),(2347,16039741299332),(2348,27295735630340),(2349,23932512403),(2350,16383207119558),(2351,16863704746628),(2353,41757838),(2354,13449243309435966),(2355,26267918594622),(2356,13352958760068),(2357,17138985554577),(2358,14937669579918),(2359,22962928639502),(2360,8883537141147848),(2362,1182883750152150728217),(2365,4565151208675299985),(2366,27971097221),(2367,1196884210842746260915354),(2368,34426711230),(2371,34426711199),(2372,8776947720344196),(2375,13770374058630),(2376,17278170400908),(2377,11971014608316953),(2378,33201667738),(2380,605636479688952568639001),(2381,3429362909902877845),(2382,5047131594090096648),(2383,2310319543990651966),(2386,17075375286452),(2387,32927468181),(2389,28507736741),(2390,7048441742037636),(2391,13449243309407287),(2392,23380216818244),(2393,17626477228782),(2394,34021161141),(2395,8918441256908940),(2399,16454879106703),(2400,31998188233),(2401,34290130110),(2402,6777925769841634869),(2403,15145850968203),(2404,17350658477748),(2405,8883537141141684),(2407,1163827537165161588665478),(2408,999324969088585530919657551),(2409,8988677133934274),(2412,16036109831813),(2413,8812267649982106),(2414,9471478259026436),(2415,1807455655721070312339544),(2417,15692245060237),(2419,66974380),(2420,34410425007),(2423,16447354001037),(2424,2310320026237037085),(2425,16452058947727),(2426,27835835019),(2427,6837538849098884),(2428,13449243307572271),(2429,6415535634976902),(2430,8918854247750298),(2431,1911253443115229194),(2432,8881046566496792),(2433,8530454177733291),(2434,8809175001684634),(2435,605636534014242895994942),(2436,40009750031),(2437,17479206497888),(2438,1182775521852833964088),(2439,1182775522677467684920),(2440,34426684092),(2442,605636479231831417322551),(2443,20075359522853),(2444,17626204326588),(2445,52474453),(2446,2153160793249573589142),(2449,605636407631978352910398),(2450,34410420895),(2452,15146121765516),(2454,17472092946456),(2455,11759150178277902),(2456,11759152459979278),(2457,14038137640073),(2458,16452059996303),(2459,54353567),(2460,16933634019990),(2462,25278896780),(2463,50675347),(2465,1465024077460194977409558),(2466,49888915),(2467,16860475116164),(2468,15973970956936),(2469,6344057686079513),(2470,15969947823752),(2471,3248722552725204532),(2472,49888910),(2473,17278171192004),(2475,14320673301134),(2476,7259957204163209),(2477,6837401410671753),(2478,6837813727534724),(2479,15147331820165),(2480,3754291407953403012),(2481,2051487103508289498246),(2482,4530356617359754420),(2483,8600134121515154),(2484,8600134121515187),(2486,28367202948),(2487,16454885153966),(2489,15147331832453),(2491,28642218613),(2492,14038138165892),(2494,24206461153357),(2495,8985372406915716),(2496,12393708110520397),(2498,14038126076440),(2499,14592727393421),(2500,34291942078),(2502,8177645701632135),(2503,17416687291012),(2505,4620604738329213096),(2508,55650951),(2509,13766483055238),(2510,11413562613336580),(2511,189281),(2512,17624190746680),(2513,31326309001),(2514,8777846450663593),(2515,2292129226040578622),(2517,12427655529665609),(2518,6624846946529817),(2519,16035841395332),(2520,8599649827983384),(2521,12393711870980176),(2522,12393711870976073),(2523,14251959336593),(2524,31328406153),(2525,13766483585673),(2526,27417975433),(2527,16860746704530),(2528,11758256689536526),(2529,6886012574018337839),(2530,10492233734966797),(2531,17350658479796),(2532,14389802781321),(2533,20079519484429),(2535,8775843361131652),(2536,4620286965348356157),(2537,4402246394983043724),(2538,33887978172),(2539,13150700001956),(2542,25813924904),(2543,3732916477632527),(2545,8742587437762696),(2546,11566103941148),(2547,22590017564),(2549,22559079960),(2550,11566088993821),(2552,4006810749039628455),(2553,7258857692533897),(2554,6132957785692806),(2555,34141699103),(2556,8597930390147732),(2557,15969940753553),(2558,17073757835401),(2559,10351839440555526),(2560,4757809466641222660),(2561,20910195366952),(2562,31320001161),(2563,4620675452684826792),(2564,13423695974022),(2565,2291601657314299973782),(2568,21380013195),(2569,16860475116173),(2570,16451776092296),(2571,174927),(2572,8918856801299132),(2573,4620603500704924860),(2574,25278355595),(2575,13238136257932825),(2576,13217506275345),(2577,8918513877615797),(2578,2143720895761041934984),(2579,66968759),(2580,23533537420),(2581,2256063799249366581),(2582,14665219675337),(2583,14114515919496),(2585,13760163231768),(2589,28493292685),(2591,3754291962407887492),(2592,17419637979317),(2594,12428894231633968),(2595,1857037853862400692358),(2596,17413864512145),(2597,14321211220622),(2598,20080730591269),(2601,14114515931793),(2602,8918438029644436),(2603,8915757970051729),(2605,14182015360540),(2607,3898442266671648901),(2609,4439684908055109270),(2610,4619017304296188496),(2611,7226765679800336),(2612,8388184966455343),(2613,1102446104557389128739972),(2614,16383207119502),(2615,16383072346766),(2616,6633810580965728329),(2617,7224499296082059),(2619,17143954774676),(2620,4494115953346693256),(2622,2347050046295766555802),(2624,34157461633),(2626,28367743155),(2628,4530391732740785321),(2632,8883330574543013),(2634,8776811894903492),(2635,4494255456308529801),(2636,17350247147173),(2637,17419503770313),(2638,17211874712234),(2639,41756302),(2641,22279223282185),(2642,25817070644),(2643,34426711278),(2645,17350251357876),(2646,24199899780),(2648,17626208496301),(2649,50691245),(2650,5588936221332884502),(2651,2310108438557112857),(2653,10351221367918095),(2654,9434636551461380),(2655,10281065629633037),(2657,24607800977),(2658,8178604277584548),(2659,2256065244646371381),(2660,1995876232958808756356),(2662,28507685469),(2664,50683565),(2667,7296999017226894),(2668,8178677567555720),(2669,4973807084423358980),(2673,34291942047),(2677,13766481745545),(2678,2273100658525699920039),(2679,2273154701721228365991),(2680,40025478666),(2681,40025478669),(2682,52239293483),(2685,16034633436815),(2687,7226151114709638),(2688,34426173613),(2689,1182883326286264049166),(2690,15832234676391),(2693,34003049119),(2694,605607847986846455383295130),(2695,34426678943),(2696,4512232880513575082),(2698,1192337413392952388069556),(2699,1192337413392882056915111),(2700,17136699139222),(2702,20080727443981),(2703,11970085928477),(2706,33468279455),(2707,5005819829559822),(2708,11440147370611716),(2710,1182775521026579378708),(2712,6622985074790937),(2713,34291970719),(2714,34274890911),(2715,17486880005263),(2716,8776879538801800),(2719,8775229331034760),(2721,17139791915668),(2722,34426712735),(2723,4601497697045790362),(2724,34426712766),(2726,34426165933),(2727,1182883607762180018735),(2728,8599511865023024),(2729,1163753641890543205946500),(2733,34559082176),(2734,4620671114483945639),(2735,16449638322343),(2737,23127157788),(2739,7588217796401056790),(2740,41753663),(2741,4512340042358286),(2742,7444458927812550221),(2744,15969940742695),(2745,16173551937170),(2746,3391712454533980680),(2747,6624438387745288),(2748,7367090867868804),(2749,10492439893397005),(2750,34558804151),(2751,17281662946454)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s29530,get4 s29530 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s29530 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x16fc38e16f4b1f0e397a5294daa65ef480b1f0a55d1f8cf061f5a67e8ee961e2a88e229b347bf2838926a1fa4051e6ce0298095dd16ed4a297894c515edfda184a13d13ec2a69c342d715e838e0b595090d9c4fa16e975216c42d755f999e55f87961ef857a0ce836a0b598ca628830a1f183925089bfe20c986a3fa9812631925e49a8b923bda2b24248f420dc8d1606f98b64478a0ea2542d715e957e1ef95da1e5833a0b5955e575830a1f18e762e4a3f23cd8666497926249a907e8ac910e42492aa0dc879a06f836605ba67a0a2952207095b63458a0e56a47bf542957e15e833a576866666795d2550955e1efa9a254847bf1bf87c60c28e6e60487a6498926a53891b2424a3d60dc959606f81c29ab8a1256d47a739d981244487bd1e6c63219286c11e2ca2e42046db0b3a2f515ec57a1f886da1e2976260b98ca66b87b2628879a671a1963d8870a630479b6288fea630870a1ec87d6a85a69e85f478b15e87e21b6879a5ce87b21e287b25db86fa86597a61ec8fea5e7976e1be82c20e99ece500866a2078af65db8e761f4974ea98981234b9732498a18e46c8bdaa0f8eba5e48c9a9fd479b8a3857a1f886da2c782c260c86fa3c1879a1f583461db9ece0bba3a690246db62a94f61f8857a5e095261b6980e1be98d21e9951e64047a71be98d2648990e669991a1c397e2202987e0bb82c234d880a61f87a61fd8a51603c6da0bb82c21e99ecd1b6cbc228b8b9a603870e1c586fa5f8991a6348afe29aa37e38c8e860c6a6d260986ee9d286ea1b6a8928b7580f2e687a68658ffe38c8d61549d52615e541f34b8d2a61e47e360387e250797615cae2ba653541f4ae879660b47e315e980e507950e5e8995e5ca87e2a59572b0b098de1be87961f583467b3a17e94d87c213d9895507c57a603941e5ca9739486d26244392195cad7a66679729294deea7a69ef615185527a28a5279d572b3bd8b920b0976e1be87968659ece82b866aa68881e5d38d2e604a18e4978bda8aca02e3d085563689e3a4bda181507d85664583a6507a28e60c86fa1f5a48e27b981e1da8d2e5ca58576459855671c19e0bb82c67bf59a739ba96d645c7964ae580f15e94f66479782648980e63e98e26698ef62e4a48e61f87c2957925e8ac8d163d0580f62a991e6488ef6645990e603885a0e98e1250c580f64898aa6478ef6645990e2e58a2e63b83a650c99a66488346923980e6408b1b2788b1966ec29e9b34b1b2bc8e7634a888a2c659b73fa9bdd161c5c216142d755f95425428fea1ec8d0a0b559af1f887b220759a78a398d115ec57a52f950a55f8b1f1ec92b915ed50a15ea9a255f46ab27e86aa2c752ab2e49d9d15ec57a4aa999f1e587894aae28e5e0457b55f87964aa95da55795d655094be5488e762e48ef62f087d60d187c29329c36497a2b27678f423798dfa38095d20678afe34b8d1687895aa1da9c1a2e5857a61242d70b5819d654c6fe65459973459571664c31e99c598b0f984cd30dcffe1e847b70f987b630d57f738997f5661ce6e97ca3ee91958b761a81c262d597f2378cd165bd28a29257f717d97f5655c8464d74c3730da8a9654cb860b3a415653e6061dc55a7021aaf1404cbbe56948132049011384c1a2384538b3f493895accf125ac4b2f0138b2d2f2c94a2f2498b39e89894d7cb864d753570149355309cc26a5f56cb06796c9652c08692b5947300aa2d650cbeea35592f1fea35d4bacfca4ba49d32b889d1645cade73142cb0b2aa59485d2162455083055908117bcf1617b59070d1aa8d299c2e22994f0f10b8f0e48ea6e613158f70318385143c7b6a20444307d89c510fce8e1fca37610f8442179850d636c116496450f17a87f214358bb343a93a2cda2ee8e358b35998801624c7fe08395c626f58872bf8e42904588328b886a2e598678aeaa1948ace828eba2ba48a584b9018f1a8aea3aea3158472198a6d60fcb9a35858372e68e3295a582b26f8035556cd1655658232bf8e329135817285a929603cbc207d8a0e570a8da321a8f9602c1a2076892e140a2a5601c0369ae580317aa3661b88a9e026850632499c95ffdb829f8a0095fec1a295b57f71ed9b7d5fccb9e8e157d70e593955f4c97e260885e92a57bf2b28c92a82420706581a693482055e6c3461ffa6095e5d05a07157878a38a4921ccb9e21c89755dde50e5c18e928b1575f8a586055d5e6b613156eb3a588126eb49cb20589ca08396e95c9ce962048fa95bdcc729b7a331483d6f68e64fab3ea920e3eb570f1e7aa695c1c8068a6570394396f720196eb2b183855acc8060d187795a8c06ea7581ad5a4c96225c8b655a2c52aa0985315a0cade52f4d9b366a0cd302cc02302566735380368db562f2cf8379588ce7e3eca50d302cc0a35655cf07da8dd572c0160fa810a97d55c307d986556cccae36e52c327892c1057cba205749b334c89b1556c9f636d553f3538801547c1f6903531b07980d1483cefa4005203201a6a1) (ReplayFast.packedGroup 6 0x101c67e5a28405502cd0653753df3538036166a0654f6ce1a76253d33f3991d36bcd9e36ba1f54dbcc4a8cc52ff3678da688052772f0aaa5476c51a97751af934838944ad12a7888542786512b15291d9432c4ca322a989230c8c265e50b301d99c1429cd6e8364fd325296c1062d7e25fa8fd25f94183020809226140070608006062507f01180ed413c00e67b501b0ec96cd3c8c5323c24ef309082567704d1b0959df933ed6ce5b58fbe5b64cf311d9d75337c4a680b4c6b7189c3a2909a75309c266aba4bd709ba1f52b5c55a9ff487b22a8879234c53a3c2483b3678d8688246bf40ba8010b6ccf6769418704e818504fcc7212f82d904cc4bea7d405b837a212653805a04f8132312996213086be14c83e231c86a2341897e20ea7723378c163868afe44a412302b81211afc13e01699621308076837813206899c281486be215c47686546bf837813e01683e21a8a1fe65884c204c81a209b93d11a8c8fe49243e383786a288441473228d06164845e7558d55016e2128379896884a0de7f9814677f853a016a0521af994d016c05a837813e11992fe42790ae8c69046abd83e11afc13e7f9a0de12f86bb61094cd0f8d0ca35d8cfa8214147884a0de04f813224e896e87b994e02adfe601aa2128378c9a072a05211992fe4c194e64278ad61d88d7688580aa821854205140ab27380d67199c6e2f39e4e15580a6a5d80aa1078c6a234915a46986be1ae99a687941cb02d84be64d413f04f9d9a837813224ea2120729dfe0118256062903a411a31a43b885682183e2625485733d901a65343e335da216653825631c96fe79383e2814847a16bc55617343e331c8c4a8b384ba8a88cd9072e2128379896884813e766a0de072994e837a21235da216312999a971846212ea0520f8a08633d85420998bd6215827616b94092f5c82253d43e3977a5d253d41cb837994e04f851a8218cf604c81a28379d9a35da216072981e04fa0de4f484ba81485424f683e216b88579ef9e4d0f8c8224f841cb6039d99051e9ea427413f766a0de7f98492013813224ea2124bf90ae411813e0f89dfd04fe0de8849896837a2127f99d9a01384924bf8d7688590a2439909e8c6813e0519e4e09092fa821a5de14f85cd051dfe68379d9a12494ce4e184c504fc13224ea0de8849fe630c804e12492fe35da21642b915225ba1eea51a20631c884e22a885640c852a0688d065bf9e4e090809e03993f249d813224e90b233b8d768858c7228f89ce7199c6e2db9b4a28891c2471898e8aa81ca051813e46b8ef233ca42234683da3c893de886a36a93841cb427904e0e781c905ecc2e05e44e723aa32904ce212837989604c9dfe8848bd676684e69e4a1ee2529825139c4e62f59d9a09e9e4e04c9dfe884a0de7f9853a016965e432894a410a1ee429a746309a2052f5c9ce139822a04c9dfe884a0de2f5936e22a985641f536f04c9dfe884936e5d44bd777f804608aa2128379fe614e8492a8e90ae4118bd605d9e4e04ea0866bf86a335da215139e0de04c9dfe88484e687f86a225193e5139c4e6766a0de04c9dfe884968614ea79287b986a28956871399d9a04c9dfe884965e5e48a25139c13277fa212837825613993e64f5a1fe252979e41fe1ee23a994d04cd93a837a212766968606d80828218132625822a33d8276793981e9ef413341f81ae04c814a793824202792fa15293e6435905a073898e2758a1e87f5687766a0de8849fe601384923df90ae40c99ae628822a09d9e4e027968603959af766a2128379fe61248f7e42b9032454804e06c852a05481ae021a1ee4d5a1fe35da21699a8a2679388aa65e59a71d2a149657e73e9be593b884a0de625a0de884993a23f994f365a20564ec27e289593701b827e43d58cb24f9305630e21262de206365a0dd628e0de8849897368a1fd61ac8aa5e48c2e615894261e823687f813a793986a82149430178262250a5ba062587b017aa52213586b23f8bce8818d6a885501b04ea78a13ca05214f854a31f84ba4069e4d615c05e2528bca8c28189048c27a0485843123a195492cc7213092494dbe1fe011825641f894a062904240e902e4138d768858a1a26389ae793809e04d81ca86584a60e7936d609c8325b0581f129a195603c26683757bf8cb81755e7c16e884853a25297515e4c946252a1fe23ba1ed139c9461394cfb8858bce7934bd704d822e05d44e709693e5138c7628c6a61213884e6793800a2f58cfa109a2164c0a0515d4e32a87b53ff4ff85c65d14c6f634987e10697e102acc6e02a84255bfc9ae95f56ef5f885c261f56870cca195479cb024795527a2d96d9547d67e17193e1420d08234a8d2e5a1542364d993a27c993d1a8c262093826a1a85403a199489447d6123299601420d69634c96fd41fc8325b346ab1aa991d3d0cb8a78a46a379386a277f4d375198d2e52445df177950d2f6d71634596ed1aacd1663e45df345984116fc5be17741732e48d1605c86a9)) (q (ReplayFast.packedGroup 6 0x112cc8a1649d6106cc07e121844a1388f82209807e1218c8a1388456178930206c87d9138c44a01f882a121444b01f84864c08c8a1c88f8211580161af867e11284e11c8c48601f859219f87da337982631285765e4872200888faa408ee2387966520ac5a620a488312e88fe01da55920edd56339483731f9cea0338e9d1afcc8a6039d6116be79e3ba44e3a4094e664a449f127a189112d63e0d441b3706876a8a8a34502ad63e292407f20c807e88498b601fa05288480aa11884e232e8cce8378d76368a21687f81b277f94f614e853213096fe7669e4e3bc804615585ce439903ea5e893a5e741b301fa2128378da287f8d7688580aa1388cce3318cba118844a1309d9a06c856a793827697941b306c81b634191da28393de354456b837a2128218cf611a44e301fa05288480aa118a0de1389dfe53d853a14c84c2766825635da21631c856a43a8da2173a1fe15596fe793456b01fa0de81484e277f80aa11894f614e84c2766804609580a21afa195138c07e837a05288480aa1188d76368a21687f8c72652a1ee30b844a1309d9a8b6805222a84e279382765bfa66a821893a150884e45490ee4bc44e30148556090997a120d03243b85cd112c07e652a1ee31ca0de8149fe601a94f614a96fe3819e4d01fc07e1204233088a2e906cc152146a30101fc83202a807e23481b201f84e22348f225a180aa12187da3378d0631c8cc61c896fe6e48a3630493da537a902112a0665d489a64d68ba228382323f58cf1138c8d202a81b25a193d264a8efa3db8b362348f663148f2212187da3378d0631c96fe3349b923738fa2166a2c68d384e208cc23250c44e33f683ae50d407f02a807e13884861f68cde1308cba3318cce09f8a2219f8a262ee89a634189726e48a36304940aa40935a81944e301f80aa16b84861f68cde31c8cc61c88276138883a0688a0e97180364dfa9028e88fa25d4856a20d8816292483b02a87da3338cc61218c723378a1a06d856a20e9b9230494dea408d4e20d483b34e8d4261a45af01f80aa12187da3378cce2898a2225c89ae08fc23e16b47233b18e7e64e45af50c8fd650f8cea50e423f08faaed01fc07e16b827e33745af02a84d601f93d264a8efa3db8b9a2e78f6622080aa1189dae98ca28a16b995a3be8f6e2e781b62e68f66515931516bc67e1218d066e48dce3e8859a8b18a1216b407f4f4992a3be8f6e2e780aa01fa666054867e06cc4c21f6407f1f680aa4f4992a3be8f6e2e78b9a06c8f6676ba6328a288aa01f808214683e606b8e620528dce15a8fa2610872101fc0aa5a193d264a8efa3db8b9e2e691763d98882118867e05481ae01f88be2878bca20e8d9e99a8d4e79285561c84bcb7dc9d5e7a680a20b382c661b48bf02a846216bcdae16b48570ea93a916be0d67dc9d5e833a0ca22f98c9138c4c602a423f309823e789446f3bea421101cc7226ba2c503bd9b263840ab10198c2101a052837a21203b9d9a02a8da235da1fe1a8a21502ac0ee766a2128378856533853a368a1fe23f827e65296a287b893a02a40ef837885688480ee368a1fe35da2165e488aa23aa1ee11b9dfe095907e40d8bc911bcda287f885635da2165e488ea87b805230b88aa533851a821854233d846a79389ae09d8a1e24e884e138914111ac2429ef40ef884a0de21594ce7f9852a03b8f7e22a909e42b90a21d891524398fb68858c728d18c4687b935687f96fe793824216b40ef028a0de8849fe614a804e3df909e42b876240c8fb603b997a885826a7938c725bfa1fd101c7da11b846a101446f11b87da9fe8cdf36b8cdd15ad12a15a4d8f01da68d11bc46e1f6d2fe363a0d511bc46a11b84071218c7220c981e4c38f6638d840511bc46a6098ea61218c729c9936e121867e16687da11b448720e90a6835446b11a84838038d9e812446b11a848611f8476861446b11a8476367a18911ac48211aa0d633786a24294cdf366a0d5120c482337593b3d9a901337e00e3379d4133cc3ae50e448333c9d5e120a0ad33cc47a33c446b11a9f7211d9fb5614cb3e614446b11a846682b507f028907d08cc232770823e73e54e75398f65649e37a393a555628cafe2c0a32147bcb3a47b58972cea521622c37a292586b6228fca61f585731ca2c5610c8160d457ef5f88fca5fb582764aa80e4f44e9f0328e9d607d7e23f597e9603dd567485793312a3453ddcf765758fba576544f7479bf13bbe73a288446f3bb944e11b53d364993d26464d6f49d9cfd11bd79235b9fda812846e76457938139fde11b9d952f1c0c22f1448b11c9f921859e5d11cc6121909eb9094d7c61c3958108cc2320949d050f0c3c25e484721229d315e4dfd6763846e811478728b87855d4cd0631c8c4a4f78d595a2c88e88956875a1968a76caa8a29244075028405363cd8e8344487834848682b44071018f655a2c05a20c96ce3f296d95a1c05a20c96ce3f696d1008cf6638d8c7215da75e3c8802250254e738da68d) (ReplayFast.packedGroup 6 0x5ac48d32348a4e1bf8e72a638c365674a4f56689d256b48d356f95ba5638dfa409479b559956255595521e088d11c8e28e2688a6629d87ee142a68aa718f122f08a4e0d18f8a8f6a48e84d8aa22ab872206782ee3978d260b3879a7b88df27c186ae79f47232e58d021c8a6cd3c8c9e627f958d37cc9e65554d270678d268ab9b49372c9f627995a1268ca6629d87ee14295462b9a9c65528b7a3f5a28e54a8f8a27ba48e9a88d1e54e951606f89e62ea91c2472917a46ca4de268a46654d888a5349532a2994ed366c3aa54b4d272de819e1a5879a3724a770ea8a764bf8a764c2958a299952e2de951a34b8d9a4bc954e604925e499926a0d1a2b246191d2350a3ce2b38ae655b958237c95862e6a93638c95729b38d2684c4df31e09d9e1af8de69d84d9b5e18a774518a7533cdc0a9b34c3727f8ca69864a7730d87d6992a28e27ba48e0ea876a3dd94f253a95121f08a7530dc3aa6458fb22dea28e1f589ee92394f21da94ea543951234b950239d87c24e089e6aa7a22253f8a1653e4a670ea8a664b68f2229992da5889309299c3aa4b688564b68a665608ae64a583464b780122de8cf23c191d6a85954e30d88062f7aa6a84d85f21408d4247291b291994d60f9975530dd2da2998cf247592dea858c364bc4cf34b68a664a492da561958a4b68a665608ae62de92fe5e1951a55387c2933926a4748d41299d2da33c8a662154cf3a9292de4b69836a99aa164bc4bcb170920a4074a674b695862de92fe5468cf22bf8e42a92954e4a58d9a56288063e2a6a291e8d1e07d82e229995762f29572274956d366ce424a58e763bd87c29d3956e9d893823664cf34b6957a2b492fe546aa4a4a583460048bc22de92f235088063c4aa6a3e2a3da470a6a291e8d1e2ab917a06f81f605795768b18cf29e089a2247888a2d9956e4b2914137ac0127294d2706f81f69989575348d33696f8d263488df237a91dd366d57607b8d99350e3ce350530b3f295894bccb7a546954e562957a58c8e7634b87c22b492f11f6c7da58c52ff92388554bcd26a99191d227f8d414b7d2da53d522b37982ba1a651ab276aad902ac4ba02a425311882511e6ca3e1e6423f08fa6c1457cfcaab546d31c286d103bc22a03b4407167840511cc63611c515b00482d5454c0129fc51432c098152f1c58e2f150b312d90b139ece7a4f6512b004a8813bfc0128d94a970048a951a4c0121a4469b00486991a3c0121a3468b0048689262cefe262479f1e798012eecbba61250fb2aa92292fccbf262e50f33a09945429cbc26414dc73f58dc541fd30a964420f10592dd07fc20e00d81fd416cf1a96d504f279a70aa3389ce27998924ed503f1f0998540dc3e604590f9407cfd6556458790685853dfcae66614f433ec80213cecad22ba94813c9cfca5e34f233f69581350e6fa3504ef3524839e58643f304283f13b8cee20ea83b24fe4ee35248ec70eb93c93add76e3a9c38e5574d4355c8d4255b4e9f0e594c9387c71a90a4b2b2ca9479373d766106974536bc1be1614d9b8e5a5ea2cd988533cc9fe2798cf255b4d430eb8baa4ea89e633ce3ca55d4ceb170870291c442b67983b20ea93cd104c42a104948d10ac3aa10a4cdf0ea839e2ea89fe580485703b88564f84cd30e59789309ca2a2e091a9304c3b259a4bcb2be9845293c1f657195c1289ce7265448fb2fb8eb5234cf3a407a65d21ddde221da11522fe40e5d746bf3ee86bd21dc94a839484345d970920fd15a457917a8aa89962c38a4d19fcb8219f43670d9803d20ed89e62b48375148702635482b34c8bad209c82650aaa4d209c266092825e73c482350799091f9d99656147db89f9e291e1e5ea66447239648d591b4ce7292046bf3458f411aec1f20a0467f2e28e0d098c24e0989cf1096c25a76f45af5148ba5109e316109456b0b790f1138c642860448709ca6b1115c80629241472ef935903bc14603b43e364c942108fc83e210982906ec8f601e8cda21da77665041b301d85ad051c3b263840eb4139b8901fe65a574405b3f695e1008c832016807e0088c8a1649d6220e9702292402300883e102dc5921af405b008805a8849c7271a807e82180b68378da23658d7687fa20688586a212e979202a86d276688aa23a853e793809e87b81424be824201490ce435902e41680ea0e381c502dc022884807e7f9a0de14a8da23658d7653da1fe881a2161ae846212f882276685a615a9e4e06e87e6a9b40ab3128836663402320c80b601f84861f68cde05184ba1b48c4a60997920088a12a40803681980aaaaf414701f84863228cde1f680b6234867e05181ca112980e3c98d0675ba2ce00b80ce03281a207b89a606c8e7ea3c94deaa4878628d8ba24d641b34f4a7c63d940b701f80b63c888d206c84861f684ba60341b301f80b63c8844a12140b706c807e11584e2121807e19f81468b3883a02d80ce17889263c489be908a62225c823e4f444e301f848606c844a19f845712e87d9))) (q (q (ReplayFast.packedGroup 6 0x3a7ce9e57647071c1841a60487c240fa43249851e300d91e1477e9a259e8d2e8d68f86ab495f920bc82e207515b45687c21f1974d456d89a5e945871f08d2e1614f7f3df8f753bfc832803915a9538efe80748af22ba639456d2b61a3482f20b877e3ec9159475c77e456511b57c95fa40f9619444d7a203e9615437d7a603e96193afe7ae1a3405b53895d20168ebd423cfe244c504f39c8fda30d4f773dd9639409caea2bd97113eed69610696b9114c4525224f7f5c58fba5c64f775c697165ad968e2b394853bfcf2e80649375a9960e24d97193b8c39e27d96053b1d46a51b946651687a65244ebf576903e55749c326f89c22269d613ace69651a4e9b04382820a48a126874e5351994761708d36219439b5db903e5d3407f1f58399016c05a01f4e1747d976137ccd2e5a34dcb3f0981136bd4a21e094c535be3ea940440b0d38409356d6f23459721102c0321024d4351b946652287c23df4d273d082d52b4d1365e948b30c287c68eca3f11e1c786586945a57c8ad2585478722c91321e1839e51947871e18cf30e7946d303d45a301d5f22b4d5fa2b3e26e1f0911295747870c2921a8fc42e30b587860b882d52a5d5d61e09541299c7ca1f19679293c8b258549ef23897c924dd68e1e996b5238c7820b548b30e7948d1efdc4661d479f10686c510ac9e628193e90e6c39a10a45bf16fa7da57a47875d887825e846671e085d90e6d9d6199839a52142e30b885d916fe7d6491934d10ac42a16f960d1b8d55e0e5946d1a2c68a5c78fca5c4468b3f68fc25c645ef98594be5db974e5e983061f0981249891b2443a6868a043930e3833a574955e57695aa548956a97c830a0e4908e49893be56d91b23ac8eae8f58ace3269596045a4990b8c7822d2402f17a86e20b8802ea0442e33bf850614085ea17b87861a2868e0b882de3948e991e1cefe1408a960fe83fe0c7879d044ca1222381121e147932168a624508a1638697d116ec7be53243af37da5bd03ec3ae03e44ef3e1a55e34b974103ec0fa61680fa00d84ee3de9db21e444ef03e80360e58fd63f297b103ec39616e80fa06784ee00d83aa29394c113bc5ba13b80fa0bb819e00d8e5e0ea94a253192321e5949916edbf676c80fa0678ad200d83aa16e913103ec0fa24d47930e58fda3f58a6647e97ad03ec0fa0e580360ea879253240fb3f2839603e41ef004924d03ec19e29d80fa4fb89ee2b481ed1efd4a6604949d07bc01200d83aa53088b26ff80360ea94a64a18f062de949e34b87c2661a64652589e627d89fe0fc88e252c94ae97a81ee2e7803e28e87bd03eca763c780f929dc9360e59db200d8a763f58fca1eb97b129dc0126ff8a764fb819e2b480362de83aa76c94ca53194a65278e769108d2e1f08b9e99189f652c4a774fb819e2b49db200d83aa44c94a63bd8a763af949d29dce760ea80362de8d2e1f09812991a74e49989e627d94ae43788e252ca4d68a88dae5254a673f697a9293d4a228994a527bc0365da46e732a86e5268e5828ed9142355493700d83aa5f548e300d83aa0e594b5234cc063038d564944587161981122bceca238486f3858539219e3ce27f8caea2247e707da9ad1e6c4ca3b393751e3c35e784476735aa0f1057ce82928403700d88560ea815d102c5021d9415f05787d600d8fd63f6840aa71850a577440b3f28ec5057ca66057840a8a387d6142a9c600d83ae4f193a24f093a641386fea15440b0eb84091c8ca2e1e3440b8a387d6299815e142a9c600d8bc22de93c64e892724f093a639c8dfa28986fe4dc819ea6393ae28ba3da9a8a3be273929e2be885a2b0a85a2e5892e25fa6be35b415f00d8ee20eba28e10288b21f583460578f0600d8a662f08b7a4e893c24e98ae6289819e46f87228a793991c8d39e1f08d2e991929e279a8cd102c7d6446815f0578036102415f0eb815e00d93ca3bd88ae067a28e1e0a67e00d93a64f287d60d18a661c8939e4e6879613d87651c8ce763bd8b7a1f098121f6a74e4978d164eba2b24eca6ee4aa415f00d8a664b8403729d80363ec928900dc3aa299a28e00d872220e815e29d95825538a2639c957a201879a07d83865c0a2962a88ac2570900255c8b9a33c479b00d95760d1815e8a3954e1c89582289957a39c8a6620e8a763c48bc22de8c36279956ea63a61e2be95863798b9a46fa6d229889365ac47230ea8a761c881f6480472329d8e7e00d92961c8a39a34788060d19576279815e60895861e08f122f08b7a4bfa3da9a8a47a54681be1e695721f989d2403956e170810e219a69a33394d51e6cd1e55d89e628b8b9621b8d022d98d5a2479142267956e45e91c28f34723057803629d8b7a116957a2b4aa665618e025958d41057c0362998d9900dc3aa29d87ee142a9c600d8fd63f695dd00de28e2688a6629d87ee142a68aa718f122f08b7a1c883463e2a3da27ba48e9a88d1e2a88aae2b0803637281be9bf815e1e688d2219810e9a6890a31c8406356aae6) (ReplayFast.packedGroup 6 0x1ee8fe63ec85bea17815e217a2be14192fd0adc81e1f4810a01f82b60b9819a02285390ade7aa20c8fe63ec82b60ae8a9619984210aec2b620787ce9ea88323f98fb226882ba0ad807e20787ce9ea87ba20c8fe6a2986e10aec2b6042866a01f881e1f3832215b82ee9ea844e0ae84129ea88323f98fb20e587da27b42bb0d2803a2bf8a2e0688b9621a8bba089828a0a08a169cd42b704282a60d2803a01f881e1f3866a15b82ba1eea7aa20c8fe63ec82b65c694865c58f765a996b61e183021be926241d910ea5a84161e683ee0b8a4d65b88af20cd80d618384d68aea2be3b38eca378a6050b8d71a37c968e583876a08996fa0709e1d0adc10a19a807e20787ce9ea856e1ee88323f98fb229382b619fa7ce06892f20ce41fb07e9805042e7aa0428afe01f881e1ee88323f98fb21f487ce13b83720b8aa863908a6e1a6a38e8ca83e62cd875222cc4222c78eb60e38acd1d4d4be1d495d90dcd71a521971658396b65a38f7e37c87860c09262499926a443918642483725a98e4245443735c586fa22ca96a17491ea15583722c58b223cd8bda36881a22e5899e99496f913bc10a20787ce1f4a7aa2bf8a2e1ee88323f98fb213b895a2688216390869a0f98a339f884120e589ee0ea94b216e949e478926634b8bc927bd74a3a7977233a9735268c4120e591321f6c3aa2de94b25278dae1f694a5256dd7a1b8c4122de83961b887a73bd83aa52b927e52946e30ea8e9d13bc81e1f387d29ea810a2bf87ba20c8fe63ec8a4e2dd84ee19f821639086921a685d20f9a7ce24688d22a08a7e2baa4ca519946e498841aab3467f2938b763bc8ef619f960651695fa27d8aea98a467f2dd87a513bcfb275e833b2dd91323bd833a2ba839e337a33613b433b51b927e51d410b067807e20787ba9ea88323f98fb21f487ce0428ba219f86e20be8f7e2688e9a0ce91363bd838e56a895a56549a32d291110cecf7e0678e9a2ed833a44d8ef61e1925e309891e0e3875316181be8d38a450becfe63ec807e08a8a763cea99a10489a20be46e301f881e20c83e641b8a321a685f21d387520638ece517a6b66e942fb9f382fa1b849a30858b0240d891b9f388d20becc0e3bd8cf20e78e762ca82f9234d6ba5a594923ee870240f47873bda55e3e18d2e61c46e335689ed19fc07e9ea810a20c881e1f387d21ee8fe63ec87861b888d2246928a19f86665a9971a5ad8bda3cd491b03ea99a10487a70e7947a3458a991e1c7ce1f48b263f98fb21e989a203e82b51b8cb020458cce13590f2246a8490adcfe63ec8ec61e1870e1c09699042c07e20787ce1f487ba9ea88323f98fb206882b60428a321b88b272c991111b8c5be2e08e99161d4e21b885865484e9b43794be5db8acf5d38ace5cc4b833df838e53886e25488abe4a795d92afd52201f81a20a28a0e44d8586291d5b6070952116fc19e2e0807e08a8a769f38e520e7819e2e090de3bd85bd28cc3e6872906d27bd6965b996461709ce5042c2b601f81a220787ce1f487ba9ea88323f98fb2234810a0a0829206f8a0e28c8b25234c19e44490de2e08ef623485bf03e95fa49f9601042c07e16f810a9ea82b620787ce1f488323f98fb227b8b2601f827a06f81a228c892629189ba706887e25f4a9b51a94923cd946d291ca9a2afa92e25f4a33067a63628a8a4603e839e28c947e5248f22a8149ef0ad807e068828a2738a0e27b8b27104928927be7aa20c8fe620787d2067a6361f38a2a1ee8fb227b8a4719996fa5c694865b88df25ad888a3bda53127bc19e03e9b4a470a30e44c8ef695791dd16fc2b616f47a79f380fa27b45bf207a7aa20c87d21f385be0678fe63ec91122e087a6234c66658347a73f98fb203ea7ca39487861c395f516fc81e1f387d29ea88323f98fb22349252579841216f92e61e998dd234c19e2e088d2268cf7e199c6660b548d303ea7ca0e78e510adc07e068881e1f387d206787ba9ea88323f98fb22c08e9aa29a85e2858102234828a17981be268930a078a58217c82b634786920bf8de63b3923e211908a2c991124378b823bd8f86497a2aa9589682291508b42290968aaa5625c5935e5754b270dc8b260ce8f7e44ca5624648f85425cb8242290968aa926e9588a4629f8ade93295d94c2e83a08952ff8eb8b0222b815e66849a3068810214c937a1418226268a37a14e52f3045a88d4a4c07e04592914b8c9fea3852db32ea691183ccba13544737ad847218e860e7954fe33ec9bdd387cb9aa0d4af72bd8e1d38fce6e2b9a61a2c4a46d316cfe26f7485f38f83fe2178cc231647eb1fa92694adcd2e2dc92ab27da6454a7c1be16147db34587d94a5c4aa76e52933329ba501fc07ea59528b2d2971543cc4ca43ca98949ccc0232e8e82a8a52535aa80fa631524f364a0d1491dcee7268a426a7476f18e9f39041c1069c6440b102a2ba179803e1db86025ca52330909425486d99e5ad51f71a682a61a3503f17097fd057cb020574a972a58d25)) (q (ReplayFast.packedGroup 6 0x44e439b9738399114cde6359439b0fb9a720e683ee5ce83ee8a398310e6c3ee613839a543807e11483ee13b982e39c973a53d87ee1e08f0a9a88f8a5429afe0b0931e5ac9222174910619744ef5438f0a238982d0e6c3ee114807e53d8f0a613982e5ce8a26a71839a4758b9a1f844534b791390fbc07e00d913901fd4f64c495eeab1807e59d83ee4c495ee59284ed01fd31257b946213b87ba9c4950e59a807e594929a593850a1be966e114a85513bd4f61439db253d966a01f965259d8e765188aea0e784ee57b450f59a966e51894f601f965239c8ae61c2839e57b845213ba9c61fb950e4a6a98e59344ef11483ee3c296761088511114c3ee27989f627f9662597a3ca59644232dda60d0fce4fa24343ef4f58c12518439b06794f50bac2ea0c043932e6a8310dcc19224b89550cde23e846a25a36aa2490c8c6f21ca86ed0c2c30a83aa0fe35ca1010c2c30a3648d7e843430b1d9a0ed0c0dcbe3628da289442eb3608daa89042cb3618d9e894421700d82d503ed67e5b687ca57f407f8a3803a44e405b1f5882d00ec03a66d803a3f8999e00e87b24ae94c20b2805a00e8f06143405b0c0803a1a587b24ae91fa03ea9a22b4805aa68803a1ec807e2079bde0b292ba3c182165fd83e657287b63d48e4a14a85061d5874a517906e4ca92920baa73224c8b0628ea6c6a0584c9016c30aa8f838e016430b0e697310b2c03a3f8999e00e87b24ae94c20c080fa00e87b247e8d264ae82ca45d830a5d894be0cd871617b430b0c080fa00e91fa1ec92ba0b2917634985da03e803a47e87b24ae830201f83363a9a6160c286fe456838e5769522372870649894e246c910e8f586c25658626a2983910b2e6163858b8628982ca55743030c0803a0c88feaa58432303e921a03e8322a68968d0c8c0fa00e91fa5c687b24ae960e1f194865c4870a4098e6e1a2807e1c18dca58e926246c910e3aea3d60c8430300e8fe200e99b666780fa00e96a65c494861c591fa5c68e6e1ec92ba583807e5ad87c60c0819e0cd968e24d8dca58e926246c910e8f59cca0c8c6d25b88c9aab8430339b8dfe0b28b1293a40fb00e87b24ae837203e8d0a530999ea6883f20dc80fa00e8e4e3d5830247e8d0a0fb83222b987b24ae83960ea85ba1fa94b10fcc03a0c083721ec92ba17643ef3ec87a2633437300e87b24ae83720fb92563fa84510fbc3223f2837200e87b24ae83ee34284510fbe9a200e819e2db8f3a0c087b24ae83223ac83720fb95fa58495f239d93221f08d2e4aa96050fbc39e1eb94890dcd99e00e83ee0c887b24ae91fa0c0807e5058e4e3d5a9a20dc8b7237094790fbd99e00e819e2db83221ec92ba47e830201f9416a6883733f18ae639b837257e945a44695f29f287c234ba8ae3b8a6450dccfc63a8839e2998372350a8ae9f2430300e9bde3ec83010cdcf0618287b21f484f6a88983d0c0c30203e803a34283363de8b7a00d807e53083aa0e5999ea688e6e2b9928652985ba52786fe49a870630d91d252594ae9bea4f652c433b0d385024c5433700e9bde00e830200d908d0c0c03a66d999e00e8302522839e45196110c0c03a1ec92ba0cd832200e87b20ce9a4a0fb87160e7911e0c096010fbd46e50094761bf83010cec3360c8833a2b98e6e00e87b201f881ea68a8a61ee83720e795f24ad96050dccae639b8f7a51e8b2a34d8b72991433b0cd83229f28ae63dea9a2350839e44643373f880390c8c03a1ec92ba00e8c5a44c430327f8e3d0bec1a22e5879100ec79600e42e32baa76500ed2ba00e42df17095b10aec85a28598d90adc7be4a8410b216914100ec81e1f482b6042807e20788329ea87ce00e83f20f982fa9cc82ea660832228e82b900ec2e20b7803a01f881e1f382b604287ba9ea88323f98fb222c95aa55794be57595da16195225388d1639da55e0c281be34b841a1709262499910e48286ce36d85d22738efe711828d0b8c8320b7803a20787ce0ada7aa3f98fb203e8afe39082e20f98ebd0b8c0fa28b821628c42df00e807e20787ce0ad8216042a7aa20c8fe63ec81a20b782e20fc83e6149874a1a38ed23b38e426e984caa6282ea24c8a3a32442e322c955e52f95da16194e206f8abd0b7c07e068803a20787ce0ad87ba9ea88323f980fa3908a629e9807e4e384122de83961e989ed00ec81e1f382b61eea7aa20c8fe60b7803a0b88f7d00ec07e00e881e1f382b6042a7aa0fc83e60ba82fb3908ebd0b8cfb23f98a4e2dd82160bea7ce2bf88d22468a7e2baa4ca519947a4998d362f242df01f881e1f382b69ea88323f98fb206882de7f28f750b7c07e068803a20787ce0ad821604287ba9ea88323f98fb229382de2bf8e42298a7a62dda7ce2348e520e78c050b7c07e0ba83f201f82ea4da85bd00ec81e1f382b604287ba9ea88323f9802a28e829e17c82de0ae8f7e00e82f90aec2160f99b863b48ece9b184c900ec07e9ea88320ad810a0b7881e1f3841217c829e0d28a3a00e8216) (ReplayFast.packedGroup 6 0x4975908bc43e5f040b71128f9a02d41ef4189dc608b9ddd057c07e201815e0fa87e9077d4725a786fa5ab415f068a48e01f8c0e077897e2838c0a07b8516057977507bca0e30288062f68699077c8063c48346024a37a29b81ee2f681e614c4193844a0f6364a105057c07e3e68f8e1fa83fa587407f057807e28381f624995c22278ac222698922708d560d08cfe58b897901fc15e1da81f201f803610f990216a99223bd8192a4091d60d187fe077a9860e1905a29b957e6348aa2354809201d8b1a31ca9b263b415f10f815e01f8036648830a064a902475a216068878d0c2cd1e34a95ce640407f01f8d1e573a48e420407f923843e5b685aa057843e064a90201f96ce59f860e0c2876a5b189e6202a24a2b88a165af430b28381f6a3681a20c2480b2dd8ef62798baa96891c1183cac20c695c251c96ae5b18aea1f08e76279842101fe9025b38b962da8ef63ce947259f898a18391c2471807e8c3a2aa5b4880a3e183da5ab87ba5ee969d183cb6a2cda3ce0b896be279a3965b145ab10f81920dcc99e5b5430b99487690c0cc2e49e41932e0815f10f81923fe815e024830a02097f22e78fb20c0877e004821625f8986273891e26296ce5b196be549a7566d2430305781923fe80920c280825fc830200d87a2262957e64898ee640a6360b1888a34a83ea5f892c220f8de630143033fe815e06480920c280825fc8fb20c0898a5b396da5b196be6d2915e47081be45ea30e4baa40e5ab43030c096fa27896e10c0c9fe27996dd064c15e0248bb9057cffa0648ffe2858b9e2f08bba2f285aa0dc8c562d3892a22c895a057a2ca35482e9064c3022f08b9e3ff81a2064898625f98962d3892a24b88b24c98f729a38ed21f28c92183895609ea93d064cb9e0048e363dc916214d989609d8192291c8b20de498b5b28036643430b8df8ffd0c0e3223fe83020c283710c0e3223ff8ffa0c0830a6288e322e581a226291ee44aa379262c02a0f9a6cd0c2ca2e2579cd90c0e3223fe8ffe38ca8ee6288b9628b8c562f08a4600f840e0cf82a62628cd62c142eb0c282ea3658301335cbfe24a87f10d0c1920d0a8e5267c036647497b2f0a44a00f899e0248979334c3965de4ccb6478036334433b3a087d23dc405b0ce805916ac5aa0164c5b57280592a5ca9601642fb0be8059102c40a0164a832a0805921bc86e0164c37564805900bc02e0164c2737a80590d9c3660164c176628059304e8520164c0f6028059081c2060164c075fe80592fcd79a0164bdb5c380592f2e8920164bbb38480592edd1220164b83aa680592dbea020164b4b99e80592cae8ae0164b27a1780592c8d086016483320c8059206c81a01643eb0fa80590fec3fa01645231488059146c51a016451f1478059069c1a60164517145805913fc4fe01645071418059065c19601643e70f9805914bc52e01643ff0ff805913dc4f6016418f0638059066c19a0164b1f6559259068c1a20164b173eca902aa293d12c4e82200f4b072078af32568ee52b4cc7e335467f19f9f5e7d9861a7d84acf3d0a21119ac66a9cd4abf341870d1bcce8613bc31e1bc439b13b83992a7c4ee3874a9b13ba8352a5c4ee98142fb13b82f9102c4ee1024a8313ba9fd082c4ee0824a7f13b8d6d203c4ee203411313b81110d9c4ee0d94a7713b927529bc4ee46b4a6713b9865293c4ee3c3420713b8205291c4ee6214a3313b90f927bc4ee62049a313b914d267c4ee582495b13ba3ad255c4ee9ad41e313b81e124dc4ee38e491b13b8e29234c4eea1148b313ba4d1229c4ee34f486b13b992d217c4eea44485713ba3c517ec4ee17e483313ba43d0c7c4ee0c7482f13b8f45207c4ee6c247f313ba4fd179c4ee17947ef13ba6c91fac4ee91e47e313ba2b51f6c4ee33247d713ba5a51f4c4ee91d47cf13ba3691f2c4ee76a47c713ba3e91edc4ee8e847b313ba2b91c3c4ee305403f13b803d1bdc33286246ab1bd8712635453b14e8059177d4ba1bd870e553403b177803a1aa450314080591ebc8aa33647a713b8aba2ab80be179a2d200f47a363a98ee27899011e6c85663842b711882b51e5d7c65f947937e2a0c6184a0a91e1c43e29247678a68e7e4004757a408ffa32c462f1d49aba709862e6ed47531d490be6ba475318486466f846e370c9af21849bed1a6e68a8a386065ac46971a59df218b9de51a5c6121919de91a2db963cf9a6119fc67e81e861281c467f191862e81b4667199867e84b8632873467f199864a185a171199df2e7b0861a7b7465f7e79ff21869fb917bd44a17b89e627a944517bd44a5108a0664f45db01ca8bd16fd3264c5448b23588a511cc472122452b14a805916ecf5601645873408bf114dcb3a9a9453313ba5ed149cd9a62a4513753a03a1269f55143d95e40744ef10f84ed142ea1601644ef4b5934910fc03a01643ef14c80590ebc536016439b17a868e1fc843e2a792a501fd1ca46c91c68ac91c28c383ad016c3ee0e6807e53d805a)))) (q (q (q (ReplayFast.packedGroup 6 0x104943a17297e905ac11a03480122d58a2e2ab830231a816a0d782760de819e292435f28e8aa62a4835e242416b28b93ba0348a2e10f83e605a430304681b60008082034801225e8b522cc843e0f9817a3dc83c62908f2e104867e74f9a0e4be90da33b830224f8d966a088fe6a1467f28e997650e8242683867e695847a5fa44130f18b5628e8aa62ab8a920d7890a09d803a0de841106dc97a06d417b04680d228b8a3a10f83e605e835e05a93b90d7c10220c417b10f8b5628b8aa62ab8a92242816a4ee8276622416b17297dd03ac01203a411b034801225e8b5228b8b323dc843e05e835e2258a9a644811a2d48b320048f7228b816a6444a9b28b88423cb8c6a383489767f9c4e0d89a8d05ec0d225e80122d48b323dc8a2e05e8e0e5c2884267f800e6e74843210894a7258f2e70e484367b8f2e681417b034817a046816a034417b681816b0038689046d9da29099f1034c0d205e80762a98a92a02890604685162708b562d38a3a040827a05a803d0d7da9a6818362718411b05ea80a2d5843e2a98a9224180762ab835e292837a09e81190d7c0d20fb8b5610f8a9205ea80a01d8a3a2ab889614c988905ec43e03488aa28d835e1df85160008a4a03b93261a68b163fe821605e435f2a48aa62448c4a28d8a2e2cc8a9a29380d228b88422af969e54b98a60b1835e6764a9ba558e623b38cb62a64abf2af9a9a18e9c252afc63e1959a6d210ca2e31a944e2ad47db2d58b5228d8a3a1dc87761fd86051a0c5c259f417b6829c9a737813a05e40d31a0843e020897a2d48b4e28d8aa62a48af2244890aa648c4a1f684ba333851a1488d0e210827606380d1210e6f228b8a363988abe2d48b323dc8ba62108a2e7359a3e48c99bd210ca2e3679cee4919c6a3cb88412e9ca363fc8f9a59987e254793fe0e38ba92bccaa62a4a80a241827e1e64abf2d48b323dc8a2e6989b8a6e7aaa21a29baa19598bd25ec43e079cb562d48b4e2ab8b321e68a4a28591960de81e625e4ab70679579293c08a9b64a3327d8a064f949ef7e39ab604f49e31078351275cbfe2fb89e112cc4b26f4442b275842a27a96f9278cafe2bc49d710a93f1034caae2a98a3a034491b00d98a9149c43e149969d238c9d6925446f3f7846d0e6ce860e6450f3f5850d1a6c8061a648373f692e1108cfbe10843a30e88c051c1cfc21c1480b0c593191efc9e239a405b4c980591eacdd61c347976c78a4d1abcab628c45af16b86ae2e943f3006801e0fc475306982591abc836560459b18288e1034c0d200f43cb7a1a07681e42636ca9b3a3cb9b0d08ecb522d3859a0f29c4107bc0ae14c41ab07b81aa098823a740425b0fa853907bc1ee096469700d962919fc14a030803d098c26241881a9158d6d264681ae158465f659996a2d9459b72d9cb22d942634188261147cc722af410b042880a24689ed137c6fe11ad8d200d96ad107d43200d93e1094c60a094879506bd91a00d96d104fc1ae7eb936670a860a7e98c2a04f86961478be619f8da235d8d961979faa7e8994a7e6841e74a805211a90ea438914a8c692fa785827699a89ae24e8eed11add2a35d9faa3679fb233d84a6099846a1739e1615192f67e5441f2ed88fe5cf413f05b813e14b41bb31181b904fcbe606b9fa63678da235d8d967ec865e7ea9fa210784761299f4204f9d29107cd061019e16137843e1d4859a1649f967d080a61ab9b261074753341840678584de61f967e00d87a9137c53e15790167e541af19186127238c3206b8696137a0722f9848e3678da235d8d969e5a17a856a1761ef90a234184064399e36618853e157901685344df137852d06bdc8e184864606b936670a843e2f9912e147860a3678d761d5a17a85d8f123e6a95a1de41af19186124d99c8e2f9851e19f848e308912e1d48d9e3688d9685ea15a1ef8f4e3d6994a055a15606b806a98b822a2ed827642b9d7278d90320cc9c7d308d36610f81a20d4851e4c996b21d54bcb2f286461849be52f2daee1869ab51a5c6962f24c073018d8a368a261301e24635da2492f6cbda301a0ba82786167a94c073018c0e1859eaa35a9ea1303e0b635aa0bd301e0a235aa0992f6cbda35d8d967c7a162185a1c12f6e1be2f686167c68d827ca4bdb8578d8285b493739f8936200412722a81252f2ddd61869dd9294c7c6a5349430318a7522ec48e75947bf1848646859424f22e8c2225040cf4a887be0c68a51009c0260338a75091c7f6a8c423b093823a73d41ef09181ed096ddc609a82592eae8424ea4b0727c98ed128ce0a2c184a27db465b1969e627fc864a7ee465b1969f161919ed5196c642196a1b52dac9fa1e14b1b4b1827a6cb4b0712b8e0927ee48a07c89c310f879924bcb52a428779227c9f627e9431226c036334483f10f878e90798f9202ce1a298478f27d89e663c47675e089e65df460f1d9a58516acbee49c430b004830a0d0c43e62a430b10f80120d0830a00d969d0d0c36a004a9490c2c43e) (ReplayFast.packedGroup 6 0x7ec32a0f28ab506ad6d21c5947102fc0be10f80c74c98ff902fc3ea12e80561488516004a80a10f820e0de8c723e48f9a1878ece3b58cce02f80c606a860207e89ae0a0882627841fb3028a2207e85b106ae90a2ef87d6181802a0aba59d031c4ba5ba8a4902fcbbe03180be17f96ea20386f211c87d64af829208740bf0ab8ac22ab801218180be29d820230281fe16c40bf2b081aa02f803e0d49b5607e8c09031c0120c8a90a2b280c606ac28606a89e10dec05610f81e74c98379015c43e4c9900210f8012015808a9d7932665c820e1458ece3b58eca333885e3788ffa20785862cf81e63e68779161c012217a6daa5685860bb44e79a28a490ffd6d21bf96ad0f1ccce8c8432f0178c2e25291f1095c4ba2b44057145843e4c980563b38ff65ac8a49015c5221458012a02830a0f18666440813a33da9e243390d6436a31a452902e4118cee015832e7459ee27a58046095941a05f9ed224e89461399ed50cbc30a19985164408cf614883c604e8012a0283fe0cb861a5069d127af84a6095a37a12e9e5a97f432f4a08046095817e24e8946252928e1399f09015c30a145910214883c604e8666004a80a489805617783fe192861675ca15612982560cba37a03984ba028a029177c30a14883c60158666145910233d813a004a80a1779282830a1a2095817e24e8946139928d177c13a004a80a0c28632824a12675aa37a095846212e87de53643c70f18fed083c43e5e1820d15fd41214b44ff5ab96d241396bd083c43e0c28c4231280122fd84fe89d8be62fb85de3b58eca3318cc218a820e15f864518bc17a6b9457f18b8be6119a03e15f9236a77420f0c28be618a862e0049abea76a03e191866a08346475f8962a05e988d18ac62e1048bca04fa9da1849d5a7d644ff13f861f10f85df4c99001167c43e40044ff2fd8c4a31084fe004830a70aa90a181859e3118ed63b2a31e0c29c2a1ce852e004a90a4c9801e00c843e0688a4a3fe8ba24048a75167cc4a0c28c4270a82ae10f93263fe90022ef860e3b58eca3308aca63d8351147e7ba31b841a0e58dcd106d6ae106967d13fdb9a0c244733a383221c38aae4bb425b0668259016c05a0b54413191861a27b43ff0ff864a185a0a50ffdeae1869e910f1c3c677a861677c43c71928632779437b1ca860d0d8c15a052852d058c1628b5435f165859e3ea43034528ddd0b3c2ce3f2805a5b642cf5b3805b0d7a90264a830238d98aa38c990e0b38a2a37999222ec9a925e0957e0bb8ade4ce918e468910a40883623c18bf261fa28e6348e760c186fa89ba53a1f091a61b0a96a5fb879a03588861748416202805a92d803e20c82590d8d326a40435f6a480363c9435b4c98f690c0e9023ec829b4c98f65098d896908425355d89da55c423b0c2990e0f6957d079cb3661741b71aa97e61bf97cd067c5de094831a43f417b1a597e1010e202010a1e905ac4727ad40d3034816a69a864e6ac416b188861e69440eb3418529034dbbe6b0862a69d40b74e480b64e583964ef40b74ef80364e4409b02b803d019c43e2784003000843e28b81e6955400f150847a5f040032d58b5225e80d2004800e1a1866e10f80b601980026e5aaa263f894a05a99e1000c97a0348012003868619b80b601980020ff8b5628d8b3203a817a12a84a611d823a0988c7e1c3819e2f4809a13f99d1067c67a673409b31f857e2f485a6026417b03a80b601980d20f9843e003866e1a1801225e8b562d497da210816b146877503ac97a0348012003868619b83e602d8066000843e03a851a48440eb63f97ea12a84a603a99f272199aa23f829903ac93e25299f667e88fe659400310f9bf27009c263cb80ea000851a67a894a63f40b72d480d200380121a18b323dc406701980026e780d20039c161a19cd62aa8aae19b816a1bb809a0f9843e28b80b6733817a68a84aa2b49cb105ec0660009b9e034800e705866e05a809a2aa8aae1bb858a0f9843e1a18a923b98cb6a7d8bd268f99be15984a65f04067034800e19b806505ac0d2003866e0048b562d4877603483fe0f9843e003866e0229b9e7059bd605a9d5a6ca416b28d8a3a2a98a92206998e7118911019cb522d58012490400f00380d2004897a10f9b8a019800206d9a626e59b9e67883623f440670348012019867203acb562d49241003c0d201986720048b562d4877605a80d2003806631481b667a80ea67699fe0348a362a98a920f9817a241851e35d9a0105ec43e23f99fa12a835a58a416b034800e2d58b522d38b3205a81b667a99da19784a60cb843e0f994d505acb522d580d201986720048775046c54a4be82420279796435406705a9baa03483e610f9a9a01999ce70984a60cb94d5019c16a725811a06d80026ea9cd630b9a9a01988aa74f9a4e4be90ce452884e24f9cae23f8d96730416b034816a1a2843e0049b8a2d48a2e2cc8f726e78f2e644416b04680d2004897a2d48b3205a9c3a10f83e63dc9c8a3cb817a)) (q (ReplayFast.packedGroup 6 0x95681228189e5211f8221061c17e06d813a004819e8de80769a3816e003830a33d825e8478876839805e0cb82b6061425f09780650a8c00e0019042412914a33b82da0be417f10f817e1e64203097a11505fc1b601d8012067840e306a37a9a3816e10fa80a003822a05f887669682fa09e894a0d582027cc417f04e843e00382a20be805e05f9042412914a33b884e0b6a25632b862d0b6c00e0c28cf6365941a89742a305b80c600382a106dc012a0280c600381b50add0423808301067c012a0280c6003819e06de08a8238d9681a419f12d800e067a022004a80a8428c6204e846210fa11602f8c1e0b68d9278ba0fa09e89ae99a8a2224e88aa23ba0e62f89879067c462004a80a003843e067854206d8d9636aa24609785ce4388222794827a27841b7150813a003a25633d8c39067c4b6004a80a003a05e365a06103cc0c60038012831852e874a80a365a1c5031d326003830a145873a0de85a2004843e03c872e08e8e5e1e18a561d0837e8a38ac60de801210f80f21cb823a3978a2e96484f61ce8516003830a031819e1e486e2a6282b606da9da5f08552810437b10f872e08e93d10b2cd7a36982c902fc0be896a25635da109091c05e377a30a05d418b157836e5d140f31cb823a1458246003818a755932603c423b003aa92016418b08e843e0038112091932613d872e1d1818a03c90ca3e9418b10f800e4c984f61cb818a03caaba4a84247003830a1ce8cb108ec43e003805a1cbaa9102fd3528458d6a365a119016c79a292805a00d96da003837a3d896d63bd8b7633e81e62ba8bc21df823a5b08b9604280be5af8de68b9a3cd08ec6be462912502fca4a016803600380120de8f625b583465b681e62ba8afe8e3a6d29b380be8d8967e09196ae39d87c21398422a4f873608e405b1df801201696cd0dec2ce0de80121df8a4a08582ee00397860779ee50dec45a0c243771a096290d4c4fe5b3432b87686567b9432389e8b4e8d3419f003819e0c2430f7838d9678242fb88c8d9688b42a38459de2839a06a017813aa79894a231428724a8181075c00e3b741d33ecaa91059c1664d6400b074800a075421f3888e461c3417b05e8da2493417b87c8d968334173835a202360a209030c0c29fa40cf3648daa835400f10f8a4a4c98ffa48080ce4c98ffa4008e7e00381720c6830e05ea39a1e68ce600481f207681f6302869a1458b1a087962908ec23a07d828508ec42a1c88a3105ec1720dd8aa2033800e5b389ce27d89e628189e207d87ea1e883f263c41734c9a3da3fe40cf4c98ffa8f68fb24c98ffa20181e600d800e40082a263ba6a206f8e7e8e68d1e0c282c22678b921df831a339817a03398fa00e817227c943207c81f661f9902286900e8168552887417b06f823a463879a45e81f207d987e1ef9901033d3263fe880600390029a88e7e8e6831a339830e2ab8aa20048f122e5a6ce1e9a6e624d923a13480ce05e42a3201a6a22c0879a8f681da2ab8ac222c810e2448b264b290a50a1c7a20be878d087c956133420f75fa20e74b420727d8b05080c01207fca4aa56856e29140eb07f83e603a41ff20581f29a840eb00480eaa928bde43285f620741e751c803655f419f7faa151047c17a31b803610641134c980c7003843e06780f20c280c632c873a047800e0c28cb2004857d031c00e0c2843e06780f20048c428dc86e20478e5e2968a3e4cba78e9648dd2a55981a9658f9622a84620798112031879620e4113003830a1b8811e10f801235581fa45b835204487920e88a1665f95060a7940e14b41fb10f8839079dfce4d8a1a5067c11e10f800e004830a2ef8f127559dae06793d232c8c426068e5e9e3932e9658e5a2298a5a2958a7e294a50e302873299c888e21589322698909067c0120a9872a8d28fa1047c43e003830a047907a058d3264f4413f10f9929047cc420038012047813e8dc411f003811e04fcf5e2db411f0c2800e168843e4f440ff0f1a379031c156058852d003d32600340330a8a70d003c59e4c980c604f82ae00c8cce3b28ece003843e3fe873a047852e0d4883203f80ca131411f1ce82ae004831a0c58606067953e14ba5f620c8a82047419f079872a1cf8dda30482060f881f904fc0c610f872a8a18a49031c0323b3800e10f820e4c9830a32e875606796b21e1403310f803203140bf0c3866100cceca3b3800e10f830a2ef8032079a39aa138802663851e80f841204f86127d640333b28ed63b3800e0838f9a1e188128d183460048c72067892e47981fe27396b2004852e00c88322a0a6a25a285ed00cc032180a29662c870e02fa29107fc346004892e5ac8bbe0c2852e07e82a60ab88de19641fb0c288322a0a6a299a9672196419f2a5873a8e740bf07da2c63028699015d78227d9779003c0be015843e0038ffe4db81e5003cece00480be8dea75e022a31e27080160158522145a80a10f830a29286ba73a800e1ca819d003c30a07e845a7a59e720039d15) (ReplayFast.packedGroup 6 0x792a0d6014a20a1599c4e7158c7e74280aa7649fda124822d013c00e014a20a835804679280567f6852a14e8d8a05ca1f609f843e764849201a804e812858a877836e5cba98696c87e1013c00e0159fda14e8052882a0d6362a1f609f9d92013822a033406b00380567f6805205c853a882a0d6362a1f6652a1ea30f827e76484920119e4a027822a131800e7f6804e10ba18a0cc80e640a90a20f7933215e86428e99ef1015c00e011a0d6014805681285b603c805f0038046792a0d6014a20a15989921d890e2146986277e4057015805e0039dfa0119e4a8358052882856608a8d8a05ca1f612e82f222a88fe764848246e405f0038052882a0d61188d8a05ca1f60bc88fe0449d91015c00e01481720038082014a20a8359c4e715825612e8c4a31f8cda0638b020178ecaa77831e36288de87d40530039c4e7158056812806a01480aa09584ba16497920fb808215d805e0038b027139c563b38eca0e6a9dd014c00e880800e01a8056812a0d602883ee014827e36aa1f5014c00e01a805681280a20fb80820119e4a8208142835854a08a9c4a7149d920a3809e12b805204e85a687787e20db81c6414905640b909a369843e5df972e10ba18a5d983321ac86b603d83b60ee88ca22d8b7a2a3413b003a0d601a805681280a28209d92011828e01483ee0209e4a1da8ace10f8f9a87787e2062405300384ae0119e4a0278142152822a2638a1228381ce8ca905287a902e01488c1028cc8a164a2ce4768bd2a0a406b0038056812852a14e843e0548592066844a8358046792817e06280a28774057003a0d60119e4a015813a7f6853a0688e06013806a764a74687a413b0038046792a0d6155822a04e9d920a0847a1468232820413b003805631280467139c56a02924a13086a204089024db828a01788323b388ae0ab829e1a4412f31087a9015c00e015a201028cf9a2b34057003a0d6003804679282be1d890e211f8556a014047003822a835805609e827676483ee01780465bf84064bd89ae8b38c5e880a1de81284ae02885521094047003805609e9d9209d9dfa01183ee14ea0d608a9c4e715a20a05c812e81280cf1bd80cd04bc58e02a40cf11e80a21568581015c00e10fa1f6058800e015a1f6017843e033a202311a0d6362a20a31c9c4e71588f623c829204e81b62598ffe4008f921fc812e268413b003805687d805e10f80ce88088f60a4a0d6362a20a05d8ffe3e3900200380ce8808c46021a71e3dc800e09c9d9210f90067bc832604e878505dc00e10fa0d69d18cce764a18a0cc84a65354057003817687d80ce880a0d6362a20a017843e71381b63ff90028c98f8e6b1805607d81f21fa825a5bd40571d98056614a5f906dc00e8358cce4c0a18a81284761914177003a1f610f81631e881f61e1413b07d8251046c00e044c4a686240f311da189031e93e1e1405f0038acd016c00e14e404b0fb800f003804a10f82cd012c43e003804a11581d1012c1620034013128820d003c0f214881b61e1836a10f89c208a805e031800e004805a08e8112a87883a831a1d2761a07e77da19e33d804a046813a1519e4613c81f2435987e411803605d411310f805a08e80f21488786270822a01780c6003830a004877e08581aa8749d86044a07d016c7861fd80f214881b610f89c208a805e031800e004805a20ea1d2761a07e77d8356075405b1e1843e201805903cc78610f800e08080f210f830a07f81b61e1843e088830903cc1b61e1843e0c280f2088c2c207940f3088843e0c281aa03c42231e1843e003820106dc78610f800e06d8203aa2805906dc20200381b610f89c208a805e031830a06aa1d2761a07e03c8522044c1d677d40f31e189c2003836a031a07e874805e761811a79180f204482768b0420306d843e0c281ff06a800e83141d704e80465efa9e5046c14204641b71e1843e031800e0c280121df82163c4aa1e06d81ae1379ee607587ba3e88e8a89d96b1075c30a10f878600380121df8216a8781b606b84de201a19d06dc78600380121dfaa8a085419f10f9ac5061c43e158417f22ca4c501bd7023399705017c43e1e6843e017817e01b801209c81fd05fc00e0c2817e16881867f39ee6018800e874a0c605f9fce031a07e10f872a867823a151811246da1c6433849692c418705f800e0c281867ff86427cc4187003830a05f85a210f81867e2872a08e81123659ff5061c00e0c286427ac817e168843e1ca823a0448d967c9417f148805f017800e00480f2a02830e778409b01b814a02641239a2a7e5017c05e05b80f3031852d017c12208a817e06d813a01d8012067a37a9a3816ea02800e061a116895a23236a805e891817609e904679490ee15285ce12a80f1061c13a0038cf606182fa25282a1061c00e0c2a11e839832e3808245048c17e06d813a01d8012067840e306a37a9a3a80a003830a061a116895a26688c8202017824e05da246410903a452812222a88520758dfe4fd4123))) (q (q (ReplayFast.packedGroup 6 0x3a82df10f81e503ac3a610f9019015c9c201580e9057c3fa01640eb10f81d22018f1202a81e6057962692382ca48081be07d990237687be460913e4b097e203a8159057c43e3c792ae3c7809f10f809e400970207d9775015c2de10f88063c7860e347826a2dd803602a89fe8f391c245e815e90397020159001057c43e06f81f660e96c5015c43e02a826a2018f1e183815e2dda3ce471a2aa00d805627e8375015c43e51c80ea5a783da5b28afe07480eaa428e7e02784f61408c5a0d18942015415f3478ae21438296068815e01642df10f841e0ec81e50b6e28e11a42d310f83750b3cd3227782de21991fe2c3917a26c420b10f88060d18f1297e89264808aaa28e8a363ea820a1f589ae21c40ab10f82ce02a89b50b3c43e63b42cb10f987e00d967d02ac43e02a42c3205a52a3eb42bf228844632542b710f864503bc43e03b42a30ca863e1db429710f96c200d98f90a3c43e639426b10f826a0b3427722696c109be2c614b426b10f8fb265b42670bb816905ecede3ba8e821f3400f0038179098c00e1f640d300380d1097c00e098425b0038751095c00e11b42530039959093c00e908424b0038339091c00e95b42430038f2908ec00e0e442330038a9d08bc00e1024223003886d085c00e30d40230038021084c00e851420f0039161080c00e47a41ff00383f5075c00e4dd41d30038bdd073c00e21a41cb003a191071c00e35841b70038a5d062c00e2d24177003a8c905ac00e05a41730039ba1058c00e6cd415b003961d052c00e90041430039c4104ec00e3dc41370038f6d04cc00e87e4123003a0d9046c00e7bb4113003877103dc00e83440f3003a185039c00e83340c3003877502fc2ca02f40b706b8ca602ad8ee00d96bd029c03664040a32c08cb6590409f003aa69026c00e46740835b4871a51c407700380767ee863a7f44077003864e1384073246969d01ac8f69dca746aa18ce1018c31e1ba40572018a6d013c43e3fc404310f804201a404704d80a615590c20af4043003a0d601c800e013a20a01d804626ba66a288893a22a80427f6852a14e80561018bce25b83c201840430038076835804e88280422f39d921468d19010c00e01d8046013a20a2b3a66a0fb896e4e1a04a052a0d64bda1de820854626b893a0208042764812202640830038076013a20a83586a20999d9101dc00e2f5a0d501cc24a79240634c1a1e9017c8aa28840570038c8a4e196fe0eb404f003804e87d8d8a835404f013843e0039d92835826601a404f10f800e013a0d601584c20184057003805602b805e0fb8d1e64d8171015c00e017804e8358046015a04a2208063360a201015c00e792a0d68208056319a97642ea33e13a405f003804e1469dfa8358d1e0189e4a08d805e1308171018c00e0138076347804602b817213090f5017c0560119405015c00e835804e0118056764a18a11d90b28124057003811a835404f0039fda0158062017804e76480ae14e800e1189936127a201013c00e013405f003853a14aa0d601880560119c4e715843e020805e81280c201c809a764826610740732f189aa030a68a1d2935a92d897259c405f003805e01c9d91017c00e14ea0d60189fda3ed97b601740730038082015a0d614e8072877836214a80620119c4e715848626a935a25ca66501cc00e1ee8072764809a9a2933d020c00e14e852a01880567f68d1e1638596812a1de02090ba42883be87a994a05c4083003a0d6319854e86240730999dc9018c00e7f6a18a018848e835406300380560209d9286280a202b9fda01180727bc8062033809e02a83de30fa1ea23da51d02ac00e0209d920158132812815a7f69ef201880a287d804642790aa1d8906a42686d687785969d6821202a809a14e40ab003836a7bc82960b480360ee826e835409f0038b0901cc00e86280b6880809e427852a0038082764807201580a202b813214ca04a0a582a684f86a683583ce42e80aa8c485d5027c00e02da2020209d92015a18a02887620338132812852600380728628056027867684f840283540cf0038529027c00e02b91f602740b70038d7e87d40ab00383d67f640a300380ae7f6857a1909ef201c82a6027c53202683ad020c00e835800e10fa1f609a806b01189e1015c00e792a0d60159d9209080461bd80b5017c00e2cb83be880994a87a4057003a0d6017800e016852a054a0d67929fda011805681280a61198ad642e90a20ef95a687a4057003805a34781ca05c405322a9b15013c49a8624047015804e01184c6003806a014a20a835827e017cd8a87d4047003805611880467928052882804e812899242ea33e01784ea820406b003804e81280561188081013c00e0119e4a01a9d92013a0d6014a20a159a18a10f8332546406b003805601484be05c4057003805205c800e835805681280f2003806a764a0d6014a20a362a1f609f808314e805e0fb406b0038046792804e8358052882856611e822d015c00e0138046) (ReplayFast.packedGroup 6 0x328786025805600d8bc20e48306007982202883be0f8870204280360e68d3209a829620f803a36d91fe074910a45e85d28e28a861e740a31e1853e015811633383462018f1284d84d5007c78600d839214f80ca025839a34c8056455801e2738a160a580a20458cce0359bb2221a38a45fa2aa1149339035cb86211a5564d7919a45c895205b8059028c78600d839245582c60e68d320158b022f0853e0288f82113a7e29cc9a95028c53e1e18036047aa6600e8ba26ca81c9007c78600d839245582c62e180ca0c1853e025839a34c8056007811a0ef811e1c0813e035998e02840d72c0aa7224180d6211832504fc11e00d839245582c640280a30289e71046c7860158116a9f810f2b0a3d9028d982074401f00d839245582c6025839a0158b02006801e043811a22180a2333925a24388460a5883e4d7a82e8e240a30058056028845e00780360e491560b183be047870279ca876022826e144411b00580a211780360e68b02a9f85da1c7811e79e88620ec40970158b0239f803607d8a12223a39693589c60c88b360ef811e3e0823e025839217691561c082c679c41133798df60b08b9e11540cb0c281ae0e58329003c00e010407b01e80928ca80ca046992612e8cbe9558e22315870e3938e321fb823204f851a9c788da0538afa00083d62b2815616f857204441572d785e60d28d0e178a43a3e481e207a8769053cc561fb80020f58156024843d04fe556046a32a03299263158cbe3888a96012411b0248c569c7813a0a6a32a0328c563be87d232d8351041cda235ca0bd032e5568ca8afa0248c569c7807a08880ca08c81060d68b463be811a0f981860ad813e32aa1c6111a109046e5568ca8afa000a37a135848232441078ca8c5695580ca08c80929c78afa088807a6498e4e13584363238c8a07ea3de04fa741032cc5695580929c7a32a2be8222000807a09299263938f4a13580ca590821e046a2c22be89162ac815648581068bc81fa10b82ea340833e1e282269ab411b0128d060ba40cb01e824a64984d63d2a5563938c56024a71e8ca8afa0888002235846e032827207e843204683d62b2411b2ae831e0c4815604640cb322821e0f58d0634090c6012814e0aa80ca00f446f3938afa08883523e48e9607e827386f8c0e35d8d96870424b024a5568ca8c569c78afa088813a3be8351088ce320928ee5046c04a14c8131031cbbe3a48ac901dc0760319e6218d8119031c0767b5407b01e822211f818e09c846e92f8102031446f01e846d11fc47e016422311f807a088448766ea38d120d9ba29c447f8caa556315807a11f89c20458102103856a20c447f8caa55601e8c569e4804a2708116103856a07b828911ecb4e00089750ecc9e627683b10a3c0aa0a389f20ec44770f684ed0c9cade41ca4590bec2fa0c944732059625004c4da0ad801212c8e0a22e9d35031c0c620c446f083846b2918785119c05a068a77a03381520668429081c4ca08144630d58021116c91202a430f0b7830d01fc05601f44573be8139111c4a64a54283589835504cc2822098065048ce7e0d540e70398da235c8121039c0e635d813110fc8b21e1442b05f8785109e93e2c444230e889e60df43fb22380a90ebc3fa0ec8a060eb4373141850217e42c30b08371020c43e02040b710f80b5107c43ea40407310f8071106c43e139411f10f811d104c43e10641ab10f81a90ffc43e0ff435f10f835d102c43e5a7440710f85ad100c43e26243fb10f889d077c43e07740fb10f80f90fdc43e61f43f310f95250fbc43e20843e310f96ed0f7c43e8c943db10faaf90f5c43eaad43cf10f9a390f2c43e6a443c710f9a410f0c43e65c43bf10f97e10eec43e4d143b710f93410ecc43e63e43af10f942d0e8c43e5b1439b10f99010e4c43e55f437f10f96cd0dec43e5ab437710f94710dcc43e5b5436f10f92d10d8c43e4b3435710f8ff90d4c43e3ff433b10f967d0ccc43e57f432f10f97810cac43e5d9432710f978d0c3c43e52a430b10f98d105dc17689343030d187850bfcb02212400328b80028c842cb1b7a785079c43e079870a1a78ea200d8352470a30e0bf82f227e98120b242ff10f81e61c28e722b991ca46c8eba326a282471879a2bd82b604582fe02987e62a8a4990bfc43e1e682b63be8de68aa916a0798ae600d82fe5b2a5260c0969e290830a2ca96c10c2c9e6254816e30943030ad81168aaa45a211a69a8f642ff2e681390bec43e9fb42f310f96da00d992109dc43e09d98f90b6cde60a642c310f8cc9082c9de8f840971768095081d2a20ad41af10f846903ac43e11a870a079405710f805603a841e0bc843ea9981ae07981d2174880602a826a32982c234782da35381f608282ca90383860a5846a0bf820639c870aa0f9aae487922e442920a1b0855236e42db10f80aa0b08d1e09a81ae07980a62eb82d90b0c43e09a81ae07983463c4972648382c211a81f60b2882a029c43e02996c50bcc43e0dc40eb)) (q (ReplayFast.packedGroup 6 0x8a83d63d2840a05aa6da42d426708a85ba38c80e6102805e09941730fb876a05c40e708a840a16e82620178b9e1468c5203983ea03b810207a826e09c8e320478986963825e2d0892a3b48ece1f284d68b3843a3248bda0a7803d09cc22a27385ba379840a098851a03b810207a826e08a81863298aee09a8b9e06a8eae487922e45e916608f888a2338846261891e06f899909bc22a03b826a04083ea16e8c52098851a102805ea0281e209b818606a8ca609c80f287183de10682e509bc5ba2e78e3204789869638b5e11a41f704c835e07d42032fe8ac903dc0f607583d208040f703da106189a099098c0ee09440f37b6a12a18880f1094c1a2012415f01caafd017c05e03b8101050c2ae0c7a77d039cb9e2d38002261405f16e8b9e0178b5e09482b29df834e1d7874e03381829a385e610c8475017cf06017895e03983c646f40e716e8c4e0478092085405f09385ba37589ce2e7805e28b8e3239187220f591be299891e057405f0bb85ba2e780e638b805e2d3a90a26181a605382621e1405f16ea5fa01781a20508049092c4f61da41431e18dd61d2815904bc1a201640e708a840a09385ba0f5818695288fa5158ca604b80e66a181421939ad1057c22a10281aa0618de609a83523298eae487917a08f8d4a057423f08a83a1057c22a222899634c8339039d69201640430398041055c156057423714282c108ac22a0f2830d08ac3aa0e9838e0cb801e072838e0cba48a0074227040821d06ec4325ba401f0fd801e0df406b06e8069054c1523cc42132498211088c1a225f421f0688065086c19a10941bf06f8131084c3fa26f405f08a805d07ec22a28741f708a821904ac22a04a40670a4806507cc28a0194103040806503ac0ea01940cb0328065025c09601941a3068806507aca0e01941e309e8065076c27e01941cb07c8065066c1f6019418f076806505bc18e01941570668065053c74a0dc414b17082cd011c236011413f2dc88e104ecb3211e406f755806d047c8aa21f411b22a8ce102ac90602a411728280a9044c8ea02a410b21680a9040ca1602a40eb28480a9035c8d602a40cb04580a902dccb602a40a733080a9028c8f602a409f23980a9025c10202a407f2be80a901cc89202a40572c080a900bcb2200b401f007878500eccce02a401f8a3801d00dc2f20be401f032878600d801e061807e015803a01c8de60448a62455407300d8392061805609aa282488a2aa4ce915675e8a628e981d100ec78601c803a1e1807e015801e032853e025809e201a76d027cd1e48191b247f917a0a5818600d826a0e6883e302a65e8e281be29ea4660ad82de015811648191b209a9cca326834620181d23c4a13630588bd025c03a47f917a1e1829601f805600d84420e6883e34ca65e06f920d00ec78601f805600e8d1e34c80a611080721e1403b1e1803a01cc0660e982dd00ec78601f801e01c82de20f803a487917a1e1829600d839a8e28a8a99781be442807e032801e0618e721c280961b286c61ee85d258d814a0d18211025c78601f805609a853e105811e155811636e8c9a135407301581f6271a76e0f7970100ec78601f8056032801e0618e7209a803a0eb883e07da34e2718b5e0b79cca2bd8c9a0ad81165c0a49a0f7a4d900ec78601f801e061803609a80ca01c803a028829900ec26a14f803a36d85c6027806501cc07e007859e3be81860258caa0ad8c9a1e18056032803609a853e01c80b636d85c6019811630583928a08de6083880684d40b71e1803601f8efa44a9156007818632a82b60f9860a3288c9e326829601583ba0ed826a0328d1236583928a08de637b813a2fa8b36427a89a2708116305a396033a2ce7e040731678efa061803609a807228991562e6813a028cde68a082dd025c786007818609a80ca73282dd01fc0ca007818639c878600d826a0bc83526048d2e498926646c920a01f809602a828e02d8aeea388eaa0b68039025c78609a80ca0bc9812498910e46c801e06187060ad87c20618e7200d826a0e480ea0c186d28a09cca1b08416326809601c86260b540972708116305407f09a80ca1e182f2604926246c925e8aa801e061803601f83928a08de629884024d789c22118bb901fc26a03287860bc981249891b2007818639c80aa03aa3d5007c78600d826a032801e0bc9812498910e01f83be89b82dd01fc26a032878600782f26049262443925e8aa87c239d809601f80a20a580aa0bc8036035810a100a2f648a8b7d042ce7639083921a3830617486ce0e98416019846613140d70a580aa00d826a01c82d61e082c23c186da455a37e29a823a8b740a30a580aa00da32a028a37e0f984021b68071028c26a0b0859a0f9834101fc78600780ca0bc8e761f0826a604925e02589c201f81a201640978aa916a0bc803627081160e480960a582ba2858b1e1004097935839a0458cce09a893a2e389da94f89222219bb22118952253816e00e807a016401f270853e) (ReplayFast.packedGroup 6 0xbf80468de80021e1831a0138bc20178aca21e80d5018c1ce140814e1fe8061013ce863a5804d017c31a2f080ee04081ea16783560f682fe4b681ba0804047019800600b809200080469e4896e25a895e012878603b81e20d581461f8404731580068de84b6130826a00b82c2024805e03b80ca21e81a21e1836a8a380fa77ba03286aa0b201180c678fa76a06691c208f917a3609839017c0068de80ee01780c9019c26a001a37a0248c5600080ee01e81a201984c2032811e01f809686ea1c636aa0c5025c52603e81160bfa46901fcb96078804a1e183c605f81661f8406700180ee01e81a209a802e0b0806604081ea01284f6031823e0108b7634c81be082407b00180ee00b82c20248c56211887a01e82c2031a49e09d407b09a89ce03a808e031827608f8aea9d98d166ee813d01cce7a2a5405f27f80c5003c00e260892a1c3402f0178079001c0069558c56024887a01f80020f982b61e180ee02383ce00b81ae1c0807204ea7e2041a00901cc7fe8d881ca9a283160d9402f1fd802d01ae54e19ca4b5001c0ee00183ce000806a25a895e0c08b6501ac21e068809201a807201281ee17c8083074878501cc3ce00181a207c8092000896a078a44610a406b00183ce02480020208b96911806a078842901ac3e606883ce01a800202480060208b9601c81ea901892602e85e5020c1a20248c56047a7720408072084819a1e14073012824a0ba4007001807202080a208940833c18f1201c835609a80060408c561ec83e60cd8c82089809606c826a0ad81861b98b6a0104073001810a3c58f063c483e6315826a0d5807202798a21188e5602c40733c18f120d5808231587b200180720428f162d683e620b80b626ea48609a82c205d8a0627a8399027cf063c4835609a83e602b82b606185ca9154083001810a31587b23c18f123c683e6027811209a84620d5808202b80b30ad82c20618caa9e840af2d88b3a1ab8ee9020c17a417400702b83e6315809204787b23c18f120018c760468e420d59d89001c3e63c18f1210782b632b80b21ec83560f982b624e860a76ea16a03780da03881a2782800641090660399f26953a1c6275808102ccf063c4867219b85eaa3b84060d5811a87140af0f98b6231580920ad80023c487b232b83ce04a84f61d6810604980b202b838a65080f2838412b0f9812a094408308a808104ec22a104411708a81a9041c22a0b440fb08a81dd03cc22a03e40e708aa9b5001c22a00140c708a837d030c22a0de409b08a96c9023c22a0dd407708a836d014c22a0d8404308a833900cc22a0cc401b0a0859d003c22a01782c23008bee0068e669648afe3a0803232ea9560ba825a3478c86003897e0128726042850213d83a229d833a0cc81c209a837e2dd8209003c22a01781a200c801a9648cba0ba8c86322800e102a2c2081863a0398a020109f127c38d967a7404300c805e006a59232e82ea32180e6146805214d985250480c1006c22a0108536614897e006840a069800e026851a030a2c218f863a01d9f21010c08e006cc7231ea4ba30080322ff881e0178042006822a10282c206183fe18f8fcea1383f2013a269023c2ea08a840a01782c22fb808e00c83ea0418c8203c8c8604e859e0d580e6031811e2e5848503cceda09a80f206141070b098a2061826a16780f337e81768978d92899409b08a805e0b0840a033805a00381a213d80d203c8191023c22a102809a08a840a02381d601dc2a60b9403301d8bee06881a610382b617280ce00c8c7232292a103ccf2e1949f7d00cc22a00c82ea02d8c7a280a4ba13d833aa3483a100cc22a01782c2102a5920618dfa00ca0f5039c05e01580aa04285a901dc07625f40d308a85c60ce40778de8059017c0ee005401b86b8106006403308a8a060df401b86ca0b1005c016068801a00c822a102805aa0281aa8b04033005821d006c016006803229a85ba38b805e03b80ca089405f03b8222096811d00ccb9e01781c5006c22a10280160958b9e006803206d897e92490d20bda37a023803e03382a605c40332e781c608a801a069a6da01d840a0958b9e38c8f4aa0984fa00c80ce901817101dc29a017ce320bb401b08a840a005826a29a801a093829a3c091ee14d8e2ea0987ca06581a60bf895a1688142047815d006c22a10280162e7801a25fa4928de842201d401b005801aa09a37a14d8241006c22a102801609580ce0268ece0ba844a081401708a805e09885ba10280e60ad80d2146a54e363a37a09780160958ece2f6844a357401708a80e60ad826216e840a034851a8de825e061871232a8b9e9a3818224982860068016363a54e314805e0d487c607d810204680f1034c05a16e816a0458b820f58f4a0178b9e069896203490b5045c22a04b80e60ad840a16e82620178b8209585ca3b381720458cae058417313d817105ac22a05a40d308a840a9b680d1039c0e62e0416b102805e05a40e709985ba039805e2e7805a0968962))))) (q (q (q (ReplayFast.packedGroup 5 0x48f1e16780ee01d80520108b8a27d911647291b2471a2b2470a30e2b981ca5c0a40e00d80164e08d227919052002401306189f63c7859e2e28d1644591ce482802e00a8032347853e5c1801100ac02a0ad8db24e288363268036032803201b84d500bc9f62e29116473920a14f80d26cf80320048d1e5c1402b1708caa36f400300081f9009c00209d40233bd8235007e28e00c401b8a380c1001c0060314017023870a030400303b802200981ea040801a0058b9e06880026258136261a58e091892a3928e3638988d20d4801e01683e600e401f3a49666055805a0af803e0f9802d006c02a0b0802609a81ea040801a1da83ee0d5a11a08f801e2dd8036010820a3bd855e0b2401b04b802607a8102006803b0ad826a08f80c60528041006c3e6008802607a8f12068804a0068c0a1e18806056401b3c480be006874a0204023008802b0688189008c02a0098002068989609a81ea040805a012985600883e6041811a0138ece09086921d28019008c02607a81a201298560168c4a00a80026258c9a09a8102005852600e92b200881061eb8c02a488046013e5660134047006874a03d4023016852601298563128cba00883560068ece1d2a39e2a5402309aa56600882a20fba93207fa1d500ec2c21498c4a09a8186167805e046402b0098002068989609a81ea040803a0b0812e312808a012985601185269d7802a061859e017dd3a37e9dae41f83ee89a402b022a75e293802607a810232e805e3b58eca0f082e600a829e080405f022a75e32e8c4a01c82ed011c02607a81a2000989600e812e0129856312826a04083e604187ae31d80463e7804f0fba119011c3568e6878500ec02600081a209180161a1805900bc06a1e14027068802625f400f0108d3208f40070e78031000c0060008216003400700080266528005009c00201640130108d2e00d400f01680ce0218151001c1da0044003000800600b835601940030248c56009800201980068de8e7e0038ece01880fa8b0400f009809231582fe001a37a39f80023b9a51203f8b9603ba6d2068a39e0034027019800600b859d000c00600b82c214989ce01380fa0008186031a856030400300080068de80460248c560bf803a0198ece1e18bc23b080ee135802601788b229d8c920868489017c16e063813100ec7860248c560bf8066001802e8de80022f083563c48e7e3b9a51200e896a25790b60248c5621ea392047404f0248c56001802e019859e) (ReplayFast.packedGroup 3 0x47291b200b802a0068786083838100bcde6234a58a149402b00980c609a89f62dc8012061911647291b2001803600282c23be80c20088d4634e8f9a00a809a2b68526234829900ac23a08c4013009800600d8e7e0088d4634e8d1e006878627280c627d826a0238aea9c091ce482802a90982c2371850e326810643283ea0e18aa20c580121f392a608b402b001880600d40230068786001920e00d401b1e180ee06640171e180060438035001c08e001802609a80c627d8aea9c091c28c38016010802299b91aa08f4017031963200640133b981223b7400b031819e0618032)) (q (ReplayFast.packedGroup 2 0x3191c645a813e21191ce482800600d826a002805600880aa11680020789201008c026001803632680b60298dc61ed8d1e11c800d006c026030826a0318786006818627d8b720799115006c006a998035004c026030826a00180360088d3a351801206180c62b9800a0b089f62dc9116) (ReplayFast.packedGroup 1 0x1e1826a03189f6005801200682c200180020b8808d001c0260068012001803609a82c20028e7e08f80c62748d1e200800d000c026345823e))) (ReplayFast.packedGroup 0 0x2067801d000c026)))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check1 : (runProg 6 (evenMask 217) (after0,get4 after0 0) part1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  have zu := m.upC
  have zp := m.poolC
  have zl := m.lowC
  have zb := m.bitC
  let f := assign z
  dsimp only
  have Z18:=zl 0 0 [1,2,4,8,16,32] (by decide)
  have Z34:=zl 0 1 [1,2,4,8,16,32] (by decide)
  have Z35:=m.sepC 1 (by decide)
  have Z87:=zl 1 1 [3,5,9,17,33] (by decide)
  have Z88:=m.sepC 2 (by decide)
  have Z139:=zl 2 1 [3,6,10,18,34] (by decide)
  have Z141:=m.sepC 3 (by decide)
  have Z157:=zu 3 0 [1,19,35] (by decide)
  have Z160:=zu 3 0 [7,19,35] (by decide)
  have Z161:=zu 3 0 [11,19,35] (by decide)
  have Z162:=zl 3 0 [2,1,7,11,19] (by decide)
  have Z163:=zl 3 0 [2,1,7,11,35] (by decide)
  have Z164:=zl 3 0 [2,1,7,19,35] (by decide)
  have Z165:=zl 3 0 [2,1,11,19,35] (by decide)
  have Z166:=zl 3 0 [2,7,11,19,35] (by decide)
  have Z167:=zl 3 0 [1,7,11,19,35] (by decide)
  have Z173:=zu 3 1 [2,7,19] (by decide)
  have Z174:=zu 3 1 [2,7,35] (by decide)
  have Z177:=zu 3 1 [2,19,35] (by decide)
  have Z179:=zu 3 1 [1,7,19] (by decide)
  have Z180:=zu 3 1 [1,7,35] (by decide)
  have Z183:=zu 3 1 [1,19,35] (by decide)
  have Z186:=zu 3 1 [7,19,35] (by decide)
  have Z188:=zl 3 1 [2,1,7,11,19] (by decide)
  have Z189:=zl 3 1 [2,1,7,11,35] (by decide)
  have Z190:=zl 3 1 [2,1,7,19,35] (by decide)
  have Z191:=zl 3 1 [2,1,11,19,35] (by decide)
  have Z192:=zl 3 1 [2,7,11,19,35] (by decide)
  have Z193:=zl 3 1 [1,7,11,19,35] (by decide)
  have Z194:=m.sepC 4 (by decide)
  have Z244:=zl 4 1 [5,6,12,20,36] (by decide)
  have Z247:=m.sepC 5 (by decide)
  have Z262:=zu 5 0 [7,13,37] (by decide)
  have Z268:=zl 5 0 [4,7,1,13,21] (by decide)
  have Z269:=zl 5 0 [4,7,1,13,37] (by decide)
  have Z270:=zl 5 0 [4,7,1,21,37] (by decide)
  have Z271:=zl 5 0 [4,7,13,21,37] (by decide)
  have Z272:=zl 5 0 [4,1,13,21,37] (by decide)
  have Z273:=zl 5 0 [7,1,13,21,37] (by decide)
  have Z276:=zu 5 1 [4,7,21] (by decide)
  have Z277:=zu 5 1 [4,7,37] (by decide)
  have Z283:=zu 5 1 [4,21,37] (by decide)
  have Z285:=zu 5 1 [7,1,21] (by decide)
  have Z286:=zu 5 1 [7,1,37] (by decide)
  have Z289:=zu 5 1 [7,21,37] (by decide)
  have Z292:=zu 5 1 [1,21,37] (by decide)
  have Z294:=zl 5 1 [4,7,1,13,21] (by decide)
  have Z295:=zl 5 1 [4,7,1,13,37] (by decide)
  have Z297:=zl 5 1 [4,7,13,21,37] (by decide)
  have Z298:=zl 5 1 [4,1,13,21,37] (by decide)
  have Z299:=zl 5 1 [7,1,13,21,37] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z320:=zu 6 0 [14,22,38] (by decide)
  have Z321:=zl 6 0 [7,4,2,14,22] (by decide)
  have Z322:=zl 6 0 [7,4,2,14,38] (by decide)
  have Z323:=zl 6 0 [7,4,2,22,38] (by decide)
  have Z324:=zl 6 0 [7,4,14,22,38] (by decide)
  have Z325:=zl 6 0 [7,2,14,22,38] (by decide)
  have Z328:=zu 6 1 [7,4,14] (by decide)
  have Z329:=zu 6 1 [7,4,22] (by decide)
  have Z330:=zu 6 1 [7,4,38] (by decide)
  have Z331:=zu 6 1 [7,2,14] (by decide)
  have Z332:=zu 6 1 [7,2,22] (by decide)
  have Z333:=zu 6 1 [7,2,38] (by decide)
  have Z334:=zu 6 1 [7,14,22] (by decide)
  have Z335:=zu 6 1 [7,14,38] (by decide)
  have Z336:=zu 6 1 [7,22,38] (by decide)
  have Z340:=zu 6 1 [4,14,22] (by decide)
  have Z341:=zu 6 1 [4,14,38] (by decide)
  have Z343:=zu 6 1 [2,14,22] (by decide)
  have Z344:=zu 6 1 [2,14,38] (by decide)
  have Z346:=zu 6 1 [14,22,38] (by decide)
  have Z347:=zl 6 1 [7,4,2,14,22] (by decide)
  have Z348:=zl 6 1 [7,4,2,14,38] (by decide)
  have Z349:=zl 6 1 [7,4,2,22,38] (by decide)
  have Z350:=zl 6 1 [7,4,14,22,38] (by decide)
  have Z351:=zl 6 1 [7,2,14,22,38] (by decide)
  have Z352:=zl 6 1 [4,2,14,22,38] (by decide)
  have Z353:=m.sepC 7 (by decide)
  have Z354:=zu 7 0 [6,5,3] (by decide)
  have Z355:=zu 7 0 [6,5,15] (by decide)
  have Z356:=zu 7 0 [6,5,23] (by decide)
  have Z357:=zu 7 0 [6,5,39] (by decide)
  have Z358:=zu 7 0 [6,3,15] (by decide)
  have Z359:=zu 7 0 [6,3,23] (by decide)
  have Z360:=zu 7 0 [6,3,39] (by decide)
  have Z361:=zu 7 0 [6,15,23] (by decide)
  have Z363:=zu 7 0 [6,23,39] (by decide)
  have Z364:=zu 7 0 [5,3,15] (by decide)
  have Z365:=zu 7 0 [5,3,23] (by decide)
  have Z366:=zu 7 0 [5,3,39] (by decide)
  have Z367:=zu 7 0 [5,15,23] (by decide)
  have Z369:=zu 7 0 [5,23,39] (by decide)
  have Z370:=zu 7 0 [3,15,23] (by decide)
  have Z372:=zu 7 0 [3,23,39] (by decide)
  have Z373:=zu 7 0 [15,23,39] (by decide)
  have Z380:=zu 7 1 [6,5,3] (by decide)
  have Z383:=zu 7 1 [6,5,39] (by decide)
  have Z386:=zu 7 1 [6,3,39] (by decide)
  have Z392:=zu 7 1 [5,3,39] (by decide)
  have Z400:=zl 7 1 [6,5,3,15,23] (by decide)
  have Z402:=zl 7 1 [6,5,3,23,39] (by decide)
  have Z403:=zl 7 1 [6,5,15,23,39] (by decide)
  have Z404:=zl 7 1 [6,3,15,23,39] (by decide)
  have Z405:=zl 7 1 [5,3,15,23,39] (by decide)
  have Z406:=m.sepC 8 (by decide)
  have Z455:=zl 8 1 [9,10,12,24,40] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z463:=zu 9 0 [8,11,41] (by decide)
  have Z471:=zu 9 0 [11,13,25] (by decide)
  have Z472:=zu 9 0 [11,13,41] (by decide)
  have Z475:=zu 9 0 [11,25,41] (by decide)
  have Z478:=zu 9 0 [13,25,41] (by decide)
  have Z480:=zl 9 0 [8,11,13,1,25] (by decide)
  have Z483:=zl 9 0 [8,11,1,25,41] (by decide)
  have Z485:=zl 9 0 [11,13,1,25,41] (by decide)
  have Z495:=zu 9 1 [8,25,41] (by decide)
  have Z505:=zu 9 1 [1,25,41] (by decide)
  have Z506:=zl 9 1 [8,11,13,1,25] (by decide)
  have Z507:=zl 9 1 [8,11,13,1,41] (by decide)
  have Z508:=zl 9 1 [8,11,13,25,41] (by decide)
  have Z509:=zl 9 1 [8,11,1,25,41] (by decide)
  have Z510:=zl 9 1 [8,13,1,25,41] (by decide)
  have Z511:=zl 9 1 [11,13,1,25,41] (by decide)
  have Z512:=m.sepC 10 (by decide)
  have Z559:=zl 10 1 [11,8,14,2,26] (by decide)
  have Z576:=zu 11 0 [9,15,3] (by decide)
  have Z577:=zu 11 0 [9,15,27] (by decide)
  have Z579:=zu 11 0 [9,3,27] (by decide)
  have Z582:=zu 11 0 [15,3,27] (by decide)
  have Z589:=zl 11 0 [10,9,3,27,43] (by decide)
  have Z660:=zu 12 1 [14,28,44] (by decide)
  have Z663:=zu 12 1 [8,28,44] (by decide)
  have Z664:=zu 12 1 [4,28,44] (by decide)
  have Z674:=zu 13 0 [12,15,29] (by decide)
  have Z682:=zu 13 0 [15,9,5] (by decide)
  have Z683:=zu 13 0 [15,9,29] (by decide)
  have Z685:=zu 13 0 [15,5,29] (by decide)
  have Z688:=zu 13 0 [9,5,29] (by decide)
  have Z696:=zl 13 0 [12,9,5,29,45] (by decide)
  have Z724:=m.sepC 14 (by decide)
  have Z732:=zu 14 0 [15,6,30] (by decide)
  have Z750:=zl 14 0 [12,10,6,30,46] (by decide)
  have Z767:=zu 14 1 [10,6,30] (by decide)
  have Z772:=zl 14 1 [15,12,10,6,46] (by decide)
  have Z773:=zl 14 1 [15,12,10,30,46] (by decide)
  have Z774:=zl 14 1 [15,12,6,30,46] (by decide)
  have Z775:=zl 14 1 [15,10,6,30,46] (by decide)
  have Z776:=zl 14 1 [12,10,6,30,46] (by decide)
  have Z778:=zu 15 0 [14,13,11] (by decide)
  have Z779:=zu 15 0 [14,13,7] (by decide)
  have Z781:=zu 15 0 [14,13,47] (by decide)
  have Z782:=zu 15 0 [14,11,7] (by decide)
  have Z784:=zu 15 0 [14,11,47] (by decide)
  have Z786:=zu 15 0 [14,7,47] (by decide)
  have Z788:=zu 15 0 [13,11,7] (by decide)
  have Z790:=zu 15 0 [13,11,47] (by decide)
  have Z792:=zu 15 0 [13,7,47] (by decide)
  have Z795:=zu 15 0 [11,7,47] (by decide)
  have Z798:=zl 15 0 [14,13,11,7,31] (by decide)
  have Z802:=zl 15 0 [14,11,7,31,47] (by decide)
  have Z883:=m.sepC 17 (by decide)
  have Z904:=zl 17 0 [16,19,21,25,1] (by decide)
  have Z905:=zl 17 0 [16,19,21,25,49] (by decide)
  have Z906:=zl 17 0 [16,19,21,1,49] (by decide)
  have Z907:=zl 17 0 [16,19,25,1,49] (by decide)
  have Z908:=zl 17 0 [16,21,25,1,49] (by decide)
  have Z920:=zu 17 1 [19,21,25] (by decide)
  have Z921:=zu 17 1 [19,21,1] (by decide)
  have Z922:=zu 17 1 [19,21,49] (by decide)
  have Z923:=zu 17 1 [19,25,1] (by decide)
  have Z924:=zu 17 1 [19,25,49] (by decide)
  have Z926:=zu 17 1 [21,25,1] (by decide)
  have Z927:=zu 17 1 [21,25,49] (by decide)
  have Z930:=zl 17 1 [16,19,21,25,1] (by decide)
  have Z931:=zl 17 1 [16,19,21,25,49] (by decide)
  have Z932:=zl 17 1 [16,19,21,1,49] (by decide)
  have Z933:=zl 17 1 [16,19,25,1,49] (by decide)
  have Z934:=zl 17 1 [16,21,25,1,49] (by decide)
  have Z936:=m.sepC 18 (by decide)
  have Z941:=zu 18 0 [19,22,26] (by decide)
  have Z957:=zl 18 0 [19,16,22,26,2] (by decide)
  have Z958:=zl 18 0 [19,16,22,26,50] (by decide)
  have Z959:=zl 18 0 [19,16,22,2,50] (by decide)
  have Z960:=zl 18 0 [19,16,26,2,50] (by decide)
  have Z967:=zu 18 1 [19,22,26] (by decide)
  have Z970:=zu 18 1 [19,26,2] (by decide)
  have Z971:=zu 18 1 [19,26,50] (by decide)
  have Z972:=zu 18 1 [19,2,50] (by decide)
  have Z979:=zu 18 1 [22,26,2] (by decide)
  have Z980:=zu 18 1 [22,26,50] (by decide)
  have Z981:=zu 18 1 [22,2,50] (by decide)
  have Z982:=zu 18 1 [26,2,50] (by decide)
  have Z983:=zl 18 1 [19,16,22,26,2] (by decide)
  have Z984:=zl 18 1 [19,16,22,26,50] (by decide)
  have Z985:=zl 18 1 [19,16,22,2,50] (by decide)
  have Z986:=zl 18 1 [19,16,26,2,50] (by decide)
  have Z988:=zl 18 1 [16,22,26,2,50] (by decide)
  have Z989:=m.sepC 19 (by decide)
  have Z990:=zu 19 0 [18,17,23] (by decide)
  have Z991:=zu 19 0 [18,17,27] (by decide)
  have Z992:=zu 19 0 [18,17,3] (by decide)
  have Z993:=zu 19 0 [18,17,51] (by decide)
  have Z994:=zu 19 0 [18,23,27] (by decide)
  have Z995:=zu 19 0 [18,23,3] (by decide)
  have Z996:=zu 19 0 [18,23,51] (by decide)
  have Z997:=zu 19 0 [18,27,3] (by decide)
  have Z998:=zu 19 0 [18,27,51] (by decide)
  have Z999:=zu 19 0 [18,3,51] (by decide)
  have Z1000:=zu 19 0 [17,23,27] (by decide)
  have Z1001:=zu 19 0 [17,23,3] (by decide)
  have Z1002:=zu 19 0 [17,23,51] (by decide)
  have Z1003:=zu 19 0 [17,27,3] (by decide)
  have Z1004:=zu 19 0 [17,27,51] (by decide)
  have Z1005:=zu 19 0 [17,3,51] (by decide)
  have Z1006:=zu 19 0 [23,27,3] (by decide)
  have Z1007:=zu 19 0 [23,27,51] (by decide)
  have Z1008:=zu 19 0 [23,3,51] (by decide)
  have Z1009:=zu 19 0 [27,3,51] (by decide)
  have Z1018:=zu 19 1 [18,17,3] (by decide)
  have Z1019:=zu 19 1 [18,17,51] (by decide)
  have Z1025:=zu 19 1 [18,3,51] (by decide)
  have Z1031:=zu 19 1 [17,3,51] (by decide)
  have Z1036:=zl 19 1 [18,17,23,27,3] (by decide)
  have Z1037:=zl 19 1 [18,17,23,27,51] (by decide)
  have Z1038:=zl 19 1 [18,17,23,3,51] (by decide)
  have Z1039:=zl 19 1 [18,17,27,3,51] (by decide)
  have Z1040:=zl 19 1 [18,23,27,3,51] (by decide)
  have Z1041:=zl 19 1 [17,23,27,3,51] (by decide)
  have Z1042:=m.sepC 20 (by decide)
  have Z1063:=zl 20 0 [21,22,16,28,4] (by decide)
  have Z1064:=zl 20 0 [21,22,16,28,52] (by decide)
  have Z1065:=zl 20 0 [21,22,16,4,52] (by decide)
  have Z1067:=zl 20 0 [21,16,28,4,52] (by decide)
  have Z1068:=zl 20 0 [22,16,28,4,52] (by decide)
  have Z1070:=zu 20 1 [21,22,28] (by decide)
  have Z1071:=zu 20 1 [21,22,4] (by decide)
  have Z1072:=zu 20 1 [21,22,52] (by decide)
  have Z1076:=zu 20 1 [21,28,4] (by decide)
  have Z1077:=zu 20 1 [21,28,52] (by decide)
  have Z1082:=zu 20 1 [22,28,4] (by decide)
  have Z1083:=zu 20 1 [22,28,52] (by decide)
  have Z1091:=zl 20 1 [21,22,16,4,52] (by decide)
  have Z1126:=zu 21 1 [20,17,29] (by decide)
  have Z1127:=zu 21 1 [20,17,5] (by decide)
  have Z1129:=zu 21 1 [20,29,5] (by decide)
  have Z1138:=zu 21 1 [17,29,5] (by decide)
  have Z1142:=zl 21 1 [20,23,17,29,5] (by decide)
  have Z1143:=zl 21 1 [20,23,17,29,53] (by decide)
  have Z1144:=zl 21 1 [20,23,17,5,53] (by decide)
  have Z1145:=zl 21 1 [20,23,29,5,53] (by decide)
  have Z1146:=zl 21 1 [20,17,29,5,53] (by decide)
  have Z1147:=zl 21 1 [23,17,29,5,53] (by decide)
  have Z1148:=m.sepC 22 (by decide)
  have Z1149:=zu 22 0 [23,20,18] (by decide)
  have Z1150:=zu 22 0 [23,20,30] (by decide)
  have Z1151:=zu 22 0 [23,20,6] (by decide)
  have Z1152:=zu 22 0 [23,20,54] (by decide)
  have Z1153:=zu 22 0 [23,18,30] (by decide)
  have Z1154:=zu 22 0 [23,18,6] (by decide)
  have Z1155:=zu 22 0 [23,18,54] (by decide)
  have Z1156:=zu 22 0 [23,30,6] (by decide)
  have Z1157:=zu 22 0 [23,30,54] (by decide)
  have Z1158:=zu 22 0 [23,6,54] (by decide)
  have Z1160:=zu 22 0 [20,18,6] (by decide)
  have Z1161:=zu 22 0 [20,18,54] (by decide)
  have Z1164:=zu 22 0 [20,6,54] (by decide)
  have Z1165:=zu 22 0 [18,30,6] (by decide)
  have Z1166:=zu 22 0 [18,30,54] (by decide)
  have Z1167:=zu 22 0 [18,6,54] (by decide)
  have Z1168:=zu 22 0 [30,6,54] (by decide)
  have Z1173:=zl 22 0 [23,18,30,6,54] (by decide)
  have Z1185:=zu 22 1 [20,18,30] (by decide)
  have Z1186:=zu 22 1 [20,18,6] (by decide)
  have Z1187:=zu 22 1 [20,18,54] (by decide)
  have Z1188:=zu 22 1 [20,30,6] (by decide)
  have Z1189:=zu 22 1 [20,30,54] (by decide)
  have Z1190:=zu 22 1 [20,6,54] (by decide)
  have Z1191:=zu 22 1 [18,30,6] (by decide)
  have Z1192:=zu 22 1 [18,30,54] (by decide)
  have Z1193:=zu 22 1 [18,6,54] (by decide)
  have Z1194:=zu 22 1 [30,6,54] (by decide)
  have Z1195:=zl 22 1 [23,20,18,30,6] (by decide)
  have Z1197:=zl 22 1 [23,20,18,6,54] (by decide)
  have Z1198:=zl 22 1 [23,20,30,6,54] (by decide)
  have Z1207:=zu 23 0 [22,19,7] (by decide)
  have Z1208:=zu 23 0 [22,19,55] (by decide)
  have Z1211:=zu 23 0 [22,7,55] (by decide)
  have Z1220:=zu 23 0 [19,7,55] (by decide)
  have Z1222:=zl 23 0 [22,21,19,31,7] (by decide)
  have Z1254:=m.sepC 24 (by decide)
  have Z1275:=zl 24 0 [25,26,28,16,8] (by decide)
  have Z1276:=zl 24 0 [25,26,28,16,56] (by decide)
  have Z1278:=zl 24 0 [25,26,16,8,56] (by decide)
  have Z1279:=zl 24 0 [25,28,16,8,56] (by decide)
  have Z1280:=zl 24 0 [26,28,16,8,56] (by decide)
  have Z1281:=zu 24 1 [25,26,28] (by decide)
  have Z1284:=zu 24 1 [25,26,56] (by decide)
  have Z1286:=zu 24 1 [25,28,8] (by decide)
  have Z1287:=zu 24 1 [25,28,56] (by decide)
  have Z1292:=zu 24 1 [26,28,8] (by decide)
  have Z1293:=zu 24 1 [26,28,56] (by decide)
  have Z1299:=zu 24 1 [28,8,56] (by decide)
  have Z1304:=zl 24 1 [25,26,16,8,56] (by decide)
  have Z1307:=m.sepC 25 (by decide)
  have Z1308:=zu 25 0 [24,27,29] (by decide)
  have Z1309:=zu 25 0 [24,27,17] (by decide)
  have Z1310:=zu 25 0 [24,27,9] (by decide)
  have Z1311:=zu 25 0 [24,27,57] (by decide)
  have Z1312:=zu 25 0 [24,29,17] (by decide)
  have Z1313:=zu 25 0 [24,29,9] (by decide)
  have Z1314:=zu 25 0 [24,29,57] (by decide)
  have Z1315:=zu 25 0 [24,17,9] (by decide)
  have Z1316:=zu 25 0 [24,17,57] (by decide)
  have Z1317:=zu 25 0 [24,9,57] (by decide)
  have Z1318:=zu 25 0 [27,29,17] (by decide)
  have Z1319:=zu 25 0 [27,29,9] (by decide)
  have Z1320:=zu 25 0 [27,29,57] (by decide)
  have Z1321:=zu 25 0 [27,17,9] (by decide)
  have Z1322:=zu 25 0 [27,17,57] (by decide)
  have Z1323:=zu 25 0 [27,9,57] (by decide)
  have Z1324:=zu 25 0 [29,17,9] (by decide)
  have Z1325:=zu 25 0 [29,17,57] (by decide)
  have Z1326:=zu 25 0 [29,9,57] (by decide)
  have Z1327:=zu 25 0 [17,9,57] (by decide)
  have Z1330:=zl 25 0 [24,27,29,9,57] (by decide)
  have Z1338:=zu 25 1 [24,29,17] (by decide)
  have Z1339:=zu 25 1 [24,29,9] (by decide)
  have Z1340:=zu 25 1 [24,29,57] (by decide)
  have Z1341:=zu 25 1 [24,17,9] (by decide)
  have Z1342:=zu 25 1 [24,17,57] (by decide)
  have Z1343:=zu 25 1 [24,9,57] (by decide)
  have Z1350:=zu 25 1 [29,17,9] (by decide)
  have Z1351:=zu 25 1 [29,17,57] (by decide)
  have Z1352:=zu 25 1 [29,9,57] (by decide)
  have Z1353:=zu 25 1 [17,9,57] (by decide)
  have Z1354:=zl 25 1 [24,27,29,17,9] (by decide)
  have Z1355:=zl 25 1 [24,27,29,17,57] (by decide)
  have Z1356:=zl 25 1 [24,27,29,9,57] (by decide)
  have Z1357:=zl 25 1 [24,27,17,9,57] (by decide)
  have Z1359:=zl 25 1 [27,29,17,9,57] (by decide)
  have Z1360:=m.sepC 26 (by decide)
  have Z1361:=zu 26 0 [27,24,30] (by decide)
  have Z1362:=zu 26 0 [27,24,18] (by decide)
  have Z1364:=zu 26 0 [27,24,58] (by decide)
  have Z1365:=zu 26 0 [27,30,18] (by decide)
  have Z1366:=zu 26 0 [27,30,10] (by decide)
  have Z1367:=zu 26 0 [27,30,58] (by decide)
  have Z1374:=zu 26 0 [24,18,10] (by decide)
  have Z1377:=zu 26 0 [30,18,10] (by decide)
  have Z1383:=zl 26 0 [27,24,30,10,58] (by decide)
  have Z1384:=zl 26 0 [27,24,18,10,58] (by decide)
  have Z1385:=zl 26 0 [27,30,18,10,58] (by decide)
  have Z1386:=zl 26 0 [24,30,18,10,58] (by decide)
  have Z1397:=zu 26 1 [24,30,18] (by decide)
  have Z1399:=zu 26 1 [24,30,58] (by decide)
  have Z1403:=zu 26 1 [30,18,10] (by decide)
  have Z1404:=zu 26 1 [30,18,58] (by decide)
  have Z1407:=zl 26 1 [27,24,30,18,10] (by decide)
  have Z1408:=zl 26 1 [27,24,30,18,58] (by decide)
  have Z1409:=zl 26 1 [27,24,30,10,58] (by decide)
  have Z1410:=zl 26 1 [27,24,18,10,58] (by decide)
  have Z1411:=zl 26 1 [27,30,18,10,58] (by decide)
  have Z1415:=zu 27 0 [26,25,19] (by decide)
  have Z1416:=zu 27 0 [26,25,11] (by decide)
  have Z1417:=zu 27 0 [26,25,59] (by decide)
  have Z1421:=zu 27 0 [26,19,11] (by decide)
  have Z1422:=zu 27 0 [26,19,59] (by decide)
  have Z1423:=zu 27 0 [26,11,59] (by decide)
  have Z1427:=zu 27 0 [25,19,11] (by decide)
  have Z1428:=zu 27 0 [25,19,59] (by decide)
  have Z1429:=zu 27 0 [25,11,59] (by decide)
  have Z1433:=zu 27 0 [19,11,59] (by decide)
  have Z1434:=zl 27 0 [26,25,31,19,11] (by decide)
  have Z1435:=zl 27 0 [26,25,31,19,59] (by decide)
  have Z1436:=zl 27 0 [26,25,31,11,59] (by decide)
  have Z1493:=zu 28 1 [29,30,24] (by decide)
  have Z1494:=zu 28 1 [29,30,20] (by decide)
  have Z1495:=zu 28 1 [29,30,12] (by decide)
  have Z1496:=zu 28 1 [29,30,60] (by decide)
  have Z1497:=zu 28 1 [29,24,20] (by decide)
  have Z1498:=zu 28 1 [29,24,12] (by decide)
  have Z1500:=zu 28 1 [29,20,12] (by decide)
  have Z1501:=zu 28 1 [29,20,60] (by decide)
  have Z1503:=zu 28 1 [30,24,20] (by decide)
  have Z1504:=zu 28 1 [30,24,12] (by decide)
  have Z1505:=zu 28 1 [30,24,60] (by decide)
  have Z1506:=zu 28 1 [30,20,12] (by decide)
  have Z1507:=zu 28 1 [30,20,60] (by decide)
  have Z1509:=zu 28 1 [24,20,12] (by decide)
  have Z1510:=zu 28 1 [24,20,60] (by decide)
  have Z1513:=zl 28 1 [29,30,24,20,12] (by decide)
  have Z1514:=zl 28 1 [29,30,24,20,60] (by decide)
  have Z1515:=zl 28 1 [29,30,24,12,60] (by decide)
  have Z1516:=zl 28 1 [29,30,20,12,60] (by decide)
  have Z1517:=zl 28 1 [29,24,20,12,60] (by decide)
  have Z1518:=zl 28 1 [30,24,20,12,60] (by decide)
  have Z1519:=m.sepC 29 (by decide)
  have Z1538:=zu 29 0 [25,13,61] (by decide)
  have Z1540:=zl 29 0 [28,31,25,21,13] (by decide)
  have Z1541:=zl 29 0 [28,31,25,21,61] (by decide)
  have Z1545:=zl 29 0 [31,25,21,13,61] (by decide)
  have Z1546:=zu 29 1 [28,31,25] (by decide)
  have Z1547:=zu 29 1 [28,31,21] (by decide)
  have Z1549:=zu 29 1 [28,31,61] (by decide)
  have Z1550:=zu 29 1 [28,25,21] (by decide)
  have Z1552:=zu 29 1 [28,25,61] (by decide)
  have Z1554:=zu 29 1 [28,21,61] (by decide)
  have Z1556:=zu 29 1 [31,25,21] (by decide)
  have Z1558:=zu 29 1 [31,25,61] (by decide)
  have Z1560:=zu 29 1 [31,21,61] (by decide)
  have Z1563:=zu 29 1 [25,21,61] (by decide)
  have Z1572:=m.sepC 30 (by decide)
  have Z1589:=zu 30 0 [26,22,14] (by decide)
  have Z1590:=zu 30 0 [26,22,62] (by decide)
  have Z1591:=zu 30 0 [26,14,62] (by decide)
  have Z1592:=zu 30 0 [22,14,62] (by decide)
  have Z1599:=zu 30 1 [31,28,26] (by decide)
  have Z1600:=zu 30 1 [31,28,22] (by decide)
  have Z1601:=zu 30 1 [31,28,14] (by decide)
  have Z1602:=zu 30 1 [31,28,62] (by decide)
  have Z1603:=zu 30 1 [31,26,22] (by decide)
  have Z1604:=zu 30 1 [31,26,14] (by decide)
  have Z1605:=zu 30 1 [31,26,62] (by decide)
  have Z1606:=zu 30 1 [31,22,14] (by decide)
  have Z1608:=zu 30 1 [31,14,62] (by decide)
  have Z1609:=zu 30 1 [28,26,22] (by decide)
  have Z1610:=zu 30 1 [28,26,14] (by decide)
  have Z1611:=zu 30 1 [28,26,62] (by decide)
  have Z1612:=zu 30 1 [28,22,14] (by decide)
  have Z1613:=zu 30 1 [28,22,62] (by decide)
  have Z1614:=zu 30 1 [28,14,62] (by decide)
  have Z1615:=zu 30 1 [26,22,14] (by decide)
  have Z1616:=zu 30 1 [26,22,62] (by decide)
  have Z1617:=zu 30 1 [26,14,62] (by decide)
  have Z1618:=zu 30 1 [22,14,62] (by decide)
  have Z1623:=zl 30 1 [31,26,22,14,62] (by decide)
  have Z1672:=zl 31 1 [30,29,27,23,15] (by decide)
  have Z1673:=zl 31 1 [30,29,27,23,63] (by decide)
  have Z1674:=zl 31 1 [30,29,27,15,63] (by decide)
  have Z1675:=zl 31 1 [30,29,23,15,63] (by decide)
  have Z1676:=zl 31 1 [30,27,23,15,63] (by decide)
  have Z1677:=zl 31 1 [29,27,23,15,63] (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1742:=zu 33 0 [35,37,41] (by decide)
  have Z1754:=zl 33 0 [32,35,37,49,1] (by decide)
  have Z1755:=zl 33 0 [32,35,41,49,1] (by decide)
  have Z1756:=zl 33 0 [32,37,41,49,1] (by decide)
  have Z1768:=zu 33 1 [35,37,41] (by decide)
  have Z1769:=zu 33 1 [35,37,49] (by decide)
  have Z1770:=zu 33 1 [35,37,1] (by decide)
  have Z1772:=zu 33 1 [35,41,1] (by decide)
  have Z1774:=zu 33 1 [37,41,49] (by decide)
  have Z1775:=zu 33 1 [37,41,1] (by decide)
  have Z1776:=zu 33 1 [37,49,1] (by decide)
  have Z1779:=zl 33 1 [32,35,37,41,1] (by decide)
  have Z1780:=zl 33 1 [32,35,37,49,1] (by decide)
  have Z1781:=zl 33 1 [32,35,41,49,1] (by decide)
  have Z1782:=zl 33 1 [32,37,41,49,1] (by decide)
  have Z1784:=m.sepC 34 (by decide)
  have Z1833:=zl 34 1 [35,32,38,50,2] (by decide)
  have Z1837:=m.sepC 35 (by decide)
  have Z1840:=zu 35 0 [34,33,51] (by decide)
  have Z1841:=zu 35 0 [34,33,3] (by decide)
  have Z1847:=zu 35 0 [34,51,3] (by decide)
  have Z1849:=zu 35 0 [33,39,51] (by decide)
  have Z1850:=zu 35 0 [33,39,3] (by decide)
  have Z1853:=zu 35 0 [33,51,3] (by decide)
  have Z1856:=zu 35 0 [39,51,3] (by decide)
  have Z1857:=zu 35 0 [43,51,3] (by decide)
  have Z1858:=zl 35 0 [34,33,39,43,51] (by decide)
  have Z1862:=zl 35 0 [34,39,43,51,3] (by decide)
  have Z1864:=zu 35 1 [34,33,39] (by decide)
  have Z1866:=zu 35 1 [34,33,51] (by decide)
  have Z1869:=zu 35 1 [34,39,51] (by decide)
  have Z1873:=zu 35 1 [34,51,3] (by decide)
  have Z1874:=zu 35 1 [33,39,43] (by decide)
  have Z1875:=zu 35 1 [33,39,51] (by decide)
  have Z1876:=zu 35 1 [33,39,3] (by decide)
  have Z1877:=zu 35 1 [33,43,51] (by decide)
  have Z1879:=zu 35 1 [33,51,3] (by decide)
  have Z1880:=zu 35 1 [39,43,51] (by decide)
  have Z1882:=zu 35 1 [39,51,3] (by decide)
  have Z1883:=zu 35 1 [43,51,3] (by decide)
  have Z1884:=zl 35 1 [34,33,39,43,51] (by decide)
  have Z1885:=zl 35 1 [34,33,39,43,3] (by decide)
  have Z1886:=zl 35 1 [34,33,39,51,3] (by decide)
  have Z1887:=zl 35 1 [34,33,43,51,3] (by decide)
  have Z1888:=zl 35 1 [34,39,43,51,3] (by decide)
  have Z1889:=zl 35 1 [33,39,43,51,3] (by decide)
  have Z1890:=m.sepC 36 (by decide)
  have Z1939:=zl 36 1 [37,38,32,52,4] (by decide)
  have Z1943:=m.sepC 37 (by decide)
  have Z1955:=zu 37 0 [39,33,53] (by decide)
  have Z1956:=zu 37 0 [39,33,5] (by decide)
  have Z1959:=zu 37 0 [39,53,5] (by decide)
  have Z1962:=zu 37 0 [33,53,5] (by decide)
  have Z1964:=zl 37 0 [36,39,33,45,53] (by decide)
  have Z1965:=zl 37 0 [36,39,33,45,5] (by decide)
  have Z1967:=zl 37 0 [36,39,45,53,5] (by decide)
  have Z1969:=zl 37 0 [39,33,45,53,5] (by decide)
  have Z1970:=zu 37 1 [36,39,33] (by decide)
  have Z1973:=zu 37 1 [36,39,5] (by decide)
  have Z1976:=zu 37 1 [36,33,5] (by decide)
  have Z1980:=zu 37 1 [39,33,45] (by decide)
  have Z1982:=zu 37 1 [39,33,5] (by decide)
  have Z1984:=zu 37 1 [39,45,5] (by decide)
  have Z1990:=zl 37 1 [36,39,33,45,53] (by decide)
  have Z1991:=zl 37 1 [36,39,33,45,5] (by decide)
  have Z1992:=zl 37 1 [36,39,33,53,5] (by decide)
  have Z1993:=zl 37 1 [36,39,45,53,5] (by decide)
  have Z1994:=zl 37 1 [36,33,45,53,5] (by decide)
  have Z1995:=zl 37 1 [39,33,45,53,5] (by decide)
  have Z1996:=m.sepC 38 (by decide)
  have Z2012:=zu 38 0 [36,54,6] (by decide)
  have Z2017:=zl 38 0 [39,36,34,46,54] (by decide)
  have Z2018:=zl 38 0 [39,36,34,46,6] (by decide)
  have Z2020:=zl 38 0 [39,36,46,54,6] (by decide)
  have Z2021:=zl 38 0 [39,34,46,54,6] (by decide)
  have Z2025:=zu 38 1 [39,36,54] (by decide)
  have Z2026:=zu 38 1 [39,36,6] (by decide)
  have Z2032:=zu 38 1 [39,54,6] (by decide)
  have Z2038:=zu 38 1 [36,54,6] (by decide)
  have Z2041:=zu 38 1 [34,54,6] (by decide)
  have Z2043:=zl 38 1 [39,36,34,46,54] (by decide)
  have Z2044:=zl 38 1 [39,36,34,46,6] (by decide)
  have Z2046:=zl 38 1 [39,36,46,54,6] (by decide)
  have Z2047:=zl 38 1 [39,34,46,54,6] (by decide)
  have Z2048:=zl 38 1 [36,34,46,54,6] (by decide)
  have Z2049:=m.sepC 39 (by decide)
  have Z2050:=zu 39 0 [38,37,35] (by decide)
  have Z2051:=zu 39 0 [38,37,47] (by decide)
  have Z2052:=zu 39 0 [38,37,55] (by decide)
  have Z2054:=zu 39 0 [38,35,47] (by decide)
  have Z2055:=zu 39 0 [38,35,55] (by decide)
  have Z2057:=zu 39 0 [38,47,55] (by decide)
  have Z2059:=zu 39 0 [38,55,7] (by decide)
  have Z2060:=zu 39 0 [37,35,47] (by decide)
  have Z2061:=zu 39 0 [37,35,55] (by decide)
  have Z2063:=zu 39 0 [37,47,55] (by decide)
  have Z2065:=zu 39 0 [37,55,7] (by decide)
  have Z2066:=zu 39 0 [35,47,55] (by decide)
  have Z2068:=zu 39 0 [35,55,7] (by decide)
  have Z2069:=zu 39 0 [47,55,7] (by decide)
  have Z2076:=zu 39 1 [38,37,35] (by decide)
  have Z2079:=zu 39 1 [38,37,7] (by decide)
  have Z2082:=zu 39 1 [38,35,7] (by decide)
  have Z2088:=zu 39 1 [37,35,7] (by decide)
  have Z2096:=zl 39 1 [38,37,35,47,55] (by decide)
  have Z2099:=zl 39 1 [38,37,47,55,7] (by decide)
  have Z2100:=zl 39 1 [38,35,47,55,7] (by decide)
  have Z2101:=zl 39 1 [37,35,47,55,7] (by decide)
  have Z2155:=m.sepC 41 (by decide)
  have Z2175:=zu 41 0 [33,57,9] (by decide)
  have Z2176:=zl 41 0 [40,43,45,33,57] (by decide)
  have Z2177:=zl 41 0 [40,43,45,33,9] (by decide)
  have Z2178:=zl 41 0 [40,43,45,57,9] (by decide)
  have Z2179:=zl 41 0 [40,43,33,57,9] (by decide)
  have Z2197:=zu 41 1 [43,57,9] (by decide)
  have Z2200:=zu 41 1 [45,57,9] (by decide)
  have Z2201:=zu 41 1 [33,57,9] (by decide)
  have Z2202:=zl 41 1 [40,43,45,33,57] (by decide)
  have Z2203:=zl 41 1 [40,43,45,33,9] (by decide)
  have Z2204:=zl 41 1 [40,43,45,57,9] (by decide)
  have Z2205:=zl 41 1 [40,43,33,57,9] (by decide)
  have Z2206:=zl 41 1 [40,45,33,57,9] (by decide)
  have Z2225:=zl 42 0 [43,40,46,34,58,10] (by decide)
  have Z2241:=zl 42 1 [43,40,46,34,58,10] (by decide)
  have Z2242:=m.sepC 43 (by decide)
  have Z2294:=zl 43 1 [41,47,35,59,11] (by decide)
  have Z2312:=zl 44 0 [45,46,40,36,60,12] (by decide)
  have Z2328:=zl 44 1 [45,46,40,36,60,12] (by decide)
  have Z2329:=m.sepC 45 (by decide)
  have Z2381:=zl 45 1 [47,41,37,61,13] (by decide)
  have Z2382:=m.sepC 46 (by decide)
  have Z2456:=zl 47 0 [46,45,43,39,63] (by decide)
  have Z2505:=zl 48 0 [49,50,52,56,32,16] (by decide)
  have Z2521:=zl 48 1 [49,50,52,56,32,16] (by decide)
  have Z2522:=m.sepC 49 (by decide)
  have Z2574:=zl 49 1 [51,53,57,33,17] (by decide)
  have Z2575:=m.sepC 50 (by decide)
  have Z2626:=zl 50 1 [51,54,58,34,18] (by decide)
  have Z2628:=m.sepC 51 (by decide)
  have Z2633:=zu 51 0 [50,55,59] (by decide)
  have Z2639:=zu 51 0 [49,55,59] (by decide)
  have Z2645:=zu 51 0 [55,59,35] (by decide)
  have Z2646:=zu 51 0 [55,59,19] (by decide)
  have Z2647:=zu 51 0 [55,35,19] (by decide)
  have Z2652:=zl 51 0 [50,49,59,35,19] (by decide)
  have Z2662:=zu 51 1 [50,59,35] (by decide)
  have Z2663:=zu 51 1 [50,59,19] (by decide)
  have Z2664:=zu 51 1 [50,35,19] (by decide)
  have Z2668:=zu 51 1 [49,59,35] (by decide)
  have Z2669:=zu 51 1 [49,59,19] (by decide)
  have Z2670:=zu 51 1 [49,35,19] (by decide)
  have Z2674:=zu 51 1 [59,35,19] (by decide)
  have Z2675:=zl 51 1 [50,49,55,59,35] (by decide)
  have Z2676:=zl 51 1 [50,49,55,59,19] (by decide)
  have Z2677:=zl 51 1 [50,49,55,35,19] (by decide)
  have Z2678:=zl 51 1 [50,49,59,35,19] (by decide)
  have Z2679:=zl 51 1 [50,55,59,35,19] (by decide)
  have Z2680:=zl 51 1 [49,55,59,35,19] (by decide)
  have Z2681:=m.sepC 52 (by decide)
  have Z2731:=zl 52 1 [53,54,60,36,20] (by decide)
  have Z2737:=zu 53 0 [52,55,37] (by decide)
  have Z2748:=zu 53 0 [55,61,37] (by decide)
  have Z2759:=zl 53 0 [52,49,61,37,21] (by decide)
  have Z2787:=m.sepC 54 (by decide)
  have Z2789:=zu 54 0 [55,52,62] (by decide)
  have Z2792:=zu 54 0 [55,50,62] (by decide)
  have Z2795:=zu 54 0 [55,62,38] (by decide)
  have Z2796:=zu 54 0 [55,62,22] (by decide)
  have Z2797:=zu 54 0 [55,38,22] (by decide)
  have Z2807:=zu 54 0 [62,38,22] (by decide)
  have Z2827:=zu 54 1 [52,62,38] (by decide)
  have Z2828:=zu 54 1 [52,62,22] (by decide)
  have Z2829:=zu 54 1 [52,38,22] (by decide)
  have Z2830:=zu 54 1 [50,62,38] (by decide)
  have Z2831:=zu 54 1 [50,62,22] (by decide)
  have Z2833:=zu 54 1 [62,38,22] (by decide)
  have Z2834:=zl 54 1 [55,52,50,62,38] (by decide)
  have Z2835:=zl 54 1 [55,52,50,62,22] (by decide)
  have Z2836:=zl 54 1 [55,52,50,38,22] (by decide)
  have Z2837:=zl 54 1 [55,52,62,38,22] (by decide)
  have Z2838:=zl 54 1 [55,50,62,38,22] (by decide)
  have Z2839:=zl 54 1 [52,50,62,38,22] (by decide)
  have Z2841:=zu 55 0 [54,53,51] (by decide)
  have Z2842:=zu 55 0 [54,53,63] (by decide)
  have Z2843:=zu 55 0 [54,53,39] (by decide)
  have Z2844:=zu 55 0 [54,53,23] (by decide)
  have Z2845:=zu 55 0 [54,51,63] (by decide)
  have Z2846:=zu 55 0 [54,51,39] (by decide)
  have Z2847:=zu 55 0 [54,51,23] (by decide)
  have Z2849:=zu 55 0 [54,63,23] (by decide)
  have Z2850:=zu 55 0 [54,39,23] (by decide)
  have Z2851:=zu 55 0 [53,51,63] (by decide)
  have Z2852:=zu 55 0 [53,51,39] (by decide)
  have Z2853:=zu 55 0 [53,51,23] (by decide)
  have Z2854:=zu 55 0 [53,63,39] (by decide)
  have Z2855:=zu 55 0 [53,63,23] (by decide)
  have Z2856:=zu 55 0 [53,39,23] (by decide)
  have Z2858:=zu 55 0 [51,63,23] (by decide)
  have Z2859:=zu 55 0 [51,39,23] (by decide)
  have Z2860:=zu 55 0 [63,39,23] (by decide)
  have Z2861:=zl 55 0 [54,53,51,63,39] (by decide)
  have Z2864:=zl 55 0 [54,53,63,39,23] (by decide)
  have Z2865:=zl 55 0 [54,51,63,39,23] (by decide)
  have Z2866:=zl 55 0 [53,51,63,39,23] (by decide)
  have Z2893:=m.sepC 56 (by decide)
  have Z2942:=zl 56 1 [57,58,60,40,24] (by decide)
  have Z2946:=m.sepC 57 (by decide)
  have Z2947:=zu 57 0 [56,59,61] (by decide)
  have Z2949:=zu 57 0 [56,59,41] (by decide)
  have Z2957:=zu 57 0 [59,61,49] (by decide)
  have Z2958:=zu 57 0 [59,61,41] (by decide)
  have Z2959:=zu 57 0 [59,61,25] (by decide)
  have Z2962:=zu 57 0 [59,41,25] (by decide)
  have Z2965:=zu 57 0 [61,41,25] (by decide)
  have Z2968:=zl 57 0 [56,59,61,49,25] (by decide)
  have Z2970:=zl 57 0 [56,59,49,41,25] (by decide)
  have Z2971:=zl 57 0 [56,61,49,41,25] (by decide)
  have Z2972:=zl 57 0 [59,61,49,41,25] (by decide)
  have Z2973:=zu 57 1 [56,59,61] (by decide)
  have Z2975:=zu 57 1 [56,59,41] (by decide)
  have Z2976:=zu 57 1 [56,59,25] (by decide)
  have Z2978:=zu 57 1 [56,61,41] (by decide)
  have Z2979:=zu 57 1 [56,61,25] (by decide)
  have Z2982:=zu 57 1 [56,41,25] (by decide)
  have Z2983:=zu 57 1 [59,61,49] (by decide)
  have Z2984:=zu 57 1 [59,61,41] (by decide)
  have Z2985:=zu 57 1 [59,61,25] (by decide)
  have Z2986:=zu 57 1 [59,49,41] (by decide)
  have Z2987:=zu 57 1 [59,49,25] (by decide)
  have Z2988:=zu 57 1 [59,41,25] (by decide)
  have Z2989:=zu 57 1 [61,49,41] (by decide)
  have Z2990:=zu 57 1 [61,49,25] (by decide)
  have Z2991:=zu 57 1 [61,41,25] (by decide)
  have Z2992:=zu 57 1 [49,41,25] (by decide)
  have Z2993:=zl 57 1 [56,59,61,49,41] (by decide)
  have Z2994:=zl 57 1 [56,59,61,49,25] (by decide)
  have Z2995:=zl 57 1 [56,59,61,41,25] (by decide)
  have Z2996:=zl 57 1 [56,59,49,41,25] (by decide)
  have Z2997:=zl 57 1 [56,61,49,41,25] (by decide)
  have Z2998:=zl 57 1 [59,61,49,41,25] (by decide)
  have Z3047:=zl 58 1 [59,56,62,50,26] (by decide)
  have Z3052:=m.sepC 59 (by decide)
  have Z3067:=zu 59 0 [57,51,27] (by decide)
  have Z3073:=zl 59 0 [58,57,63,51,43] (by decide)
  have Z3074:=zl 59 0 [58,57,63,51,27] (by decide)
  have Z3075:=zl 59 0 [58,57,63,43,27] (by decide)
  have Z3076:=zl 59 0 [58,57,51,43,27] (by decide)
  have Z3077:=zl 59 0 [58,63,51,43,27] (by decide)
  have Z3078:=zl 59 0 [57,63,51,43,27] (by decide)
  have Z3079:=zu 59 1 [58,57,63] (by decide)
  have Z3080:=zu 59 1 [58,57,51] (by decide)
  have Z3083:=zu 59 1 [58,63,51] (by decide)
  have Z3089:=zu 59 1 [57,63,51] (by decide)
  have Z3090:=zu 59 1 [57,63,43] (by decide)
  have Z3095:=zu 59 1 [63,51,43] (by decide)
  have Z3099:=zl 59 1 [58,57,63,51,43] (by decide)
  have Z3100:=zl 59 1 [58,57,63,51,27] (by decide)
  have Z3101:=zl 59 1 [58,57,63,43,27] (by decide)
  have Z3102:=zl 59 1 [58,57,51,43,27] (by decide)
  have Z3103:=zl 59 1 [58,63,51,43,27] (by decide)
  have Z3104:=zl 59 1 [57,63,51,43,27] (by decide)
  have Z3105:=m.sepC 60 (by decide)
  have Z3141:=zu 60 1 [61,44,28] (by decide)
  have Z3147:=zu 60 1 [62,44,28] (by decide)
  have Z3150:=zu 60 1 [56,44,28] (by decide)
  have Z3151:=zu 60 1 [52,44,28] (by decide)
  have Z3158:=m.sepC 61 (by decide)
  have Z3163:=zu 61 0 [60,57,53] (by decide)
  have Z3167:=zu 61 0 [60,53,29] (by decide)
  have Z3173:=zu 61 0 [63,53,29] (by decide)
  have Z3176:=zu 61 0 [57,53,29] (by decide)
  have Z3178:=zu 61 0 [53,45,29] (by decide)
  have Z3179:=zl 61 0 [60,63,57,53,45] (by decide)
  have Z3180:=zl 61 0 [60,63,57,53,29] (by decide)
  have Z3181:=zl 61 0 [60,63,57,45,29] (by decide)
  have Z3182:=zl 61 0 [60,63,53,45,29] (by decide)
  have Z3184:=zl 61 0 [63,57,53,45,29] (by decide)
  have Z3185:=zu 61 1 [60,63,57] (by decide)
  have Z3188:=zu 61 1 [60,63,29] (by decide)
  have Z3196:=zu 61 1 [63,57,45] (by decide)
  have Z3197:=zu 61 1 [63,57,29] (by decide)
  have Z3200:=zu 61 1 [63,45,29] (by decide)
  have Z3203:=zu 61 1 [57,45,29] (by decide)
  have Z3205:=zl 61 1 [60,63,57,53,45] (by decide)
  have Z3206:=zl 61 1 [60,63,57,53,29] (by decide)
  have Z3207:=zl 61 1 [60,63,57,45,29] (by decide)
  have Z3208:=zl 61 1 [60,63,53,45,29] (by decide)
  have Z3209:=zl 61 1 [60,57,53,45,29] (by decide)
  have Z3210:=zl 61 1 [63,57,53,45,29] (by decide)
  have Z3211:=m.sepC 62 (by decide)
  have Z3232:=zl 62 0 [63,60,58,54,46] (by decide)
  have Z3234:=zl 62 0 [63,60,58,46,30] (by decide)
  have Z3235:=zl 62 0 [63,60,54,46,30] (by decide)
  have Z3236:=zl 62 0 [63,58,54,46,30] (by decide)
  have Z3239:=zu 62 1 [63,60,54] (by decide)
  have Z3242:=zu 62 1 [63,58,54] (by decide)
  have Z3244:=zu 62 1 [63,58,30] (by decide)
  have Z3246:=zu 62 1 [63,54,30] (by decide)
  have Z3258:=zl 62 1 [63,60,58,54,46] (by decide)
  have Z3260:=zl 62 1 [63,60,58,46,30] (by decide)
  have Z3261:=zl 62 1 [63,60,54,46,30] (by decide)
  have Z3262:=zl 62 1 [63,58,54,46,30] (by decide)
  have Z3263:=zl 62 1 [60,58,54,46,30] (by decide)
  have Z3264:=m.sepC 63 (by decide)
  have Z3265:=zu 63 0 [62,61,59] (by decide)
  have Z3266:=zu 63 0 [62,61,55] (by decide)
  have Z3267:=zu 63 0 [62,61,47] (by decide)
  have Z3269:=zu 63 0 [62,59,55] (by decide)
  have Z3270:=zu 63 0 [62,59,47] (by decide)
  have Z3272:=zu 63 0 [62,55,47] (by decide)
  have Z3275:=zu 63 0 [61,59,55] (by decide)
  have Z3276:=zu 63 0 [61,59,47] (by decide)
  have Z3278:=zu 63 0 [61,55,47] (by decide)
  have Z3281:=zu 63 0 [59,55,47] (by decide)
  have Z3291:=zu 63 1 [62,61,59] (by decide)
  have Z3294:=zu 63 1 [62,61,31] (by decide)
  have Z3297:=zu 63 1 [62,59,31] (by decide)
  have Z3303:=zu 63 1 [61,59,31] (by decide)
  have Z3311:=zl 63 1 [62,61,59,55,47] (by decide)
  have Z3312:=zl 63 1 [62,61,59,55,31] (by decide)
  have Z3313:=zl 63 1 [62,61,59,47,31] (by decide)
  have Z3314:=zl 63 1 [62,61,55,47,31] (by decide)
  have Z3315:=zl 63 1 [62,59,55,47,31] (by decide)
  intro h16 h22 h32 h56 h76 h78 h81 h88 h92 h93 h112 h118 h120
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u80 := (R u16 (m.sepC 15 (by decide)) 16)
  have u29 := (R u93 (m.sepC 28 (by decide)) 93)
  have u43 := (m.pinC 42 0 (by decide))
  have u107 := (m.pinC 42 1 (by decide))
  have u45 := (m.pinC 44 0 (by decide))
  have u109 := (m.pinC 44 1 (by decide))
  have u49 := (m.pinC 48 0 (by decide))
  have u113 := (m.pinC 48 1 (by decide))
  have bk1 := C4Bank424224423x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk43 := C4Bank424224423x43 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u43 (@R f) m.upC
  have bk45 := C4Bank424224423x45 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u45 (@R f) m.upC
  have bk49 := C4Bank424224423x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk65 := C4Bank424224423x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk107 := C4Bank424224423x107 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u107 (@R f) m.upC
  have bk109 := C4Bank424224423x109 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u109 (@R f) m.upC
  have bk113 := C4Bank424224423x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have good : Claims4 f s29530 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.1.2.1,(R (R (zl 63 1 [61,59,55,47,31] (by decide)) u112 112) u120 120),(zp false [17,57,63] [] 0 0 (by decide)),bk1.1.1.1.1.2.1⟩,⟨(R Z930 u81 81),(R (zp true [7,14,47] [] 0 0 (by decide)) u112 112),(R Z930 u81 81),(R Z930 u81 81)⟩,⟨(R u93 Z1613 93),(R (zp true [19,47,62] [] 0 0 (by decide)) u112 112),(R u93 Z1613 93),(R u93 Z1613 93)⟩,⟨bk113.1.1.2.2.1,(R (zp false [27,33] [40] 1 0 (by decide)) u92 92),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩⟩,⟨⟨Z174,(zb 24 4 (by decide)),(R (zp false [23,51,54] [] 0 0 (by decide)) u88 88),Z174⟩,⟨(R u93 Z1076 93),(R (R (zp true [11,21,38] [] 0 0 (by decide)) u22 22) u76 76),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1883,(R (R (zp true [31,38,47] [] 0 0 (by decide)) u32 32) u112 112),Z1883,Z1883⟩,⟨bk113.2.2.1.2.2.2,(R (zp false [3,6,23] [] 0 0 (by decide)) u88 88),bk113.2.2.1.2.2.2,bk113.2.2.1.2.2.2⟩⟩,⟨⟨Z341,(zb 55 1 (by decide)),(R (zp false [29,51,53] [] 0 0 (by decide)) u118 118),Z341⟩,⟨(R u93 Z1299 93),(R (zp true [13,14,35] [] 0 0 (by decide)) u78 78),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u56 Z2068 56),(zp false [5,54] [40] 1 0 (by decide)),(R u56 Z2068 56),(R u56 Z2068 56)⟩,⟨Z2965,(zp false [5,33,63] [] 0 0 (by decide)),Z2965,Z2965⟩⟩,⟨⟨bk43.1.1.1.1.1,(R (zp true [14,47] [32] 0 1 (by decide)) u112 112),bk43.1.1.1.1.1,bk43.1.1.1.1.1⟩,⟨Z1421,(R (R (zp true [13,41,47] [] 0 0 (by decide)) u78 78) u112 112),Z1421,Z1421⟩,⟨bk107.2.1.1.2.2.2,(zp false [18,24] [40] 1 0 (by decide)),bk107.2.1.1.2.2.2,bk107.2.1.1.2.2.2⟩,⟨bk109.2.2.2.1.1,(zp false [9,30,54] [] 0 0 (by decide)),bk109.2.2.2.1.1,bk109.2.2.2.1.1⟩⟩⟩,⟨⟨⟨Z35,(zb 5 2 (by decide)),(R (zp false [18,27,63] [] 0 0 (by decide)) u92 92),Z35⟩,⟨Z980,(zp true [7,37,38] [] 0 0 (by decide)),Z980,Z980⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(R (R (zp true [21,37,47] [] 0 0 (by decide)) u22 22) u112 112),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,⟨bk113.1.2.2.1.2.1,(zp false [29,51] [40] 1 0 (by decide)),bk113.1.2.2.1.2.1,bk113.1.2.2.1.2.1⟩⟩,⟨⟨bk1.2.2.1.2.2.2,(zb 33 0 (by decide)),(zp false [24,29,54] [] 0 0 (by decide)),bk1.2.2.1.2.2.2⟩,⟨Z1149,(R (R (zp true [11,25,47] [] 0 0 (by decide)) u76 76) u112 112),Z1149,Z1149⟩,⟨Z1956,(R (zp true [37,41,47] [] 0 0 (by decide)) u112 112),Z1956,Z1956⟩,⟨Z2829,(zp false [3,18,29] [] 0 0 (by decide)),Z2829,Z2829⟩⟩,⟨⟨Z359,(zb 61 1 (by decide)),(R (zp false [39,53,54] [] 0 0 (by decide)) u118 118),Z359⟩,⟨Z1321,(R (zp true [13,19,61] [] 0 0 (by decide)) u78 78),Z1321,Z1321⟩,⟨Z2175,(R (zp false [6,53] [46] 0 1 (by decide)) u118 118),Z2175,Z2175⟩,⟨Z2988,(R (zp false [6,27,54] [] 0 0 (by decide)) u92 92),Z2988,Z2988⟩⟩,⟨⟨bk109.1.1.1.1.2,(R (R (zp true [31,47] [16] 0 0 (by decide)) u32 32) u112 112),bk109.1.1.1.1.2,bk109.1.1.1.1.2⟩,⟨(R u93 Z1500 93),(zp true [14,22,26] [] 0 0 (by decide)),(R u93 Z1500 93),(R u93 Z1500 93)⟩,⟨bk109.2.1.1.2.1,(zp false [18,63] [46] 0 1 (by decide)),bk109.2.1.1.2.1,bk109.2.1.1.2.1⟩,⟨Z3182,(zp false [17,18,24] [] 0 0 (by decide)),Z3182,Z3182⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.2,(zb 13 3 (by decide)),(R (zp false [20,29,53] [] 0 0 (by decide)) u118 118),bk65.1.2.1.2.2.2⟩,⟨Z997,(R (R (zp true [11,13,41] [] 0 0 (by decide)) u76 76) u78 78),Z997,Z997⟩,⟨Z1782,(R (zp true [22,31,59] [] 0 0 (by decide)) u32 32),Z1782,Z1782⟩,⟨bk113.2.1.1.2.2.1,(zp false [33,39] [40] 1 0 (by decide)),bk113.2.1.1.2.2.1,bk113.2.1.1.2.2.1⟩⟩,⟨⟨(R Z271 u22 22),(zb 38 2 (by decide)),(R (zp false [27,29,39] [] 0 0 (by decide)) u92 92),(R Z271 u22 22)⟩,⟨Z1168,(R (R (zp true [11,31,59] [] 0 0 (by decide)) u32 32) u76 76),Z1168,Z1168⟩,⟨(R Z1993 u118 118),(zp false [3,18] [46] 0 1 (by decide)),(R Z1993 u118 118),(R Z1993 u118 118)⟩,⟨(R u56 Z2847 56),(R (zp false [3,27,57] [] 0 0 (by decide)) u92 92),(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),(R (R (zp true [11,13] [32] 0 1 (by decide)) u76 76) u78 78),(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨Z1352,(R (zp true [13,22,37] [] 0 0 (by decide)) u78 78),Z1352,Z1352⟩,⟨bk43.1.2.2.2.1.1,(zp false [9,39] [40] 1 0 (by decide)),bk43.1.2.2.2.1.1,bk43.1.2.2.2.1.1⟩,⟨bk107.2.2.2.1.2.2,(zp false [9,20,24] [] 0 0 (by decide)),bk107.2.2.2.1.2.2,bk107.2.2.2.1.2.2⟩⟩,⟨⟨(R Z774 u80 80),(R (zp true [47,59] [32] 0 1 (by decide)) u112 112),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1538,(R (R (zp true [14,31,47] [] 0 0 (by decide)) u32 32) u112 112),Z1538,Z1538⟩,⟨bk45.2.1.2.2.2.1,(R (R (zp false [23,27] [40] 1 0 (by decide)) u88 88) u92 92),bk45.2.1.2.2.2.1,bk45.2.1.2.2.2.1⟩,⟨Z3234,(R (zp false [17,23,54] [] 0 0 (by decide)) u88 88),Z3234,Z3234⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(zb 18 4 (by decide)),(R (R (zp false [23,27,57] [] 0 0 (by decide)) u88 88) u92 92),bk65.2.1.1.2.1.2⟩,⟨Z1031,(R (zp true [11,14,59] [] 0 0 (by decide)) u76 76),Z1031,Z1031⟩,⟨Z1853,(R (zp true [25,47,59] [] 0 0 (by decide)) u112 112),Z1853,Z1853⟩,⟨Z2668,(zp false [51,57] [40] 1 0 (by decide)),Z2668,Z2668⟩⟩,⟨⟨Z320,(zb 47 0 (by decide)),(R (zp false [27,51,54] [] 0 0 (by decide)) u92 92),Z320⟩,⟨(R u56 Z1208 56),(R (R (zp true [11,41,47] [] 0 0 (by decide)) u76 76) u112 112),(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨Z2046,(R (zp false [3,53] [46] 0 1 (by decide)) u118 118),Z2046,Z2046⟩,⟨Z2893,(zp false [5,6,29] [] 0 0 (by decide)),Z2893,Z2893⟩⟩,⟨⟨Z471,(R (zp true [13,22] [32] 0 1 (by decide)) u78 78),Z471,Z471⟩,⟨Z1383,(R (R (zp true [13,31,37] [] 0 0 (by decide)) u32 32) u78 78),Z1383,Z1383⟩,⟨bk107.1.2.1.2.2.1,(zp false [17,29] [40] 1 0 (by decide)),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩,⟨Z3079,(R (zp false [9,24,53] [] 0 0 (by decide)) u118 118),Z3079,Z3079⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.1 49),(R (zp true [7,11,59] [] 0 0 (by decide)) u76 76),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨Z1590,(R (zp true [19,22,31] [] 0 0 (by decide)) u32 32),Z1590,Z1590⟩,⟨(R u109 bk107.2.2.1.1.2.1 109),(zp false [24,30] [40] 1 0 (by decide)),(R u109 bk107.2.2.1.1.2.1 109),(R u109 bk107.2.2.1.1.2.1 109)⟩,⟨(R u56 Z3269 56),(R (R (zp false [17,27,53] [] 0 0 (by decide)) u92 92) u118 118),(R u56 Z3269 56),(R u56 Z3269 56)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(m.conC 2 (by decide)),(R (zp false [18,23,39] [] 0 0 (by decide)) u88 88),(R u1 Z18 1)⟩,⟨(R Z934 u81 81),(R (zp true [7,21,26] [] 0 0 (by decide)) u22 22),(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1617,(R (zp true [21,22,25] [] 0 0 (by decide)) u22 22),Z1617,Z1617⟩,⟨bk113.1.2.1.1.2.2,(R (zp false [27,51] [46] 0 1 (by decide)) u92 92),bk113.1.2.1.1.2.2,bk113.1.2.1.1.2.2⟩⟩,⟨⟨Z183,(zb 26 5 (by decide)),(R (R (zp false [23,53,57] [] 0 0 (by decide)) u88 88) u118 118),Z183⟩,⟨(R Z1091 u81 81),(R (R (zp true [11,21,62] [] 0 0 (by decide)) u22 22) u76 76),(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨Z1887,(R (zp true [31,41,61] [] 0 0 (by decide)) u32 32),Z1887,Z1887⟩,⟨(R u56 Z2737 56),(zp false [3,9,24] [] 0 0 (by decide)),(R u56 Z2737 56),(R u56 Z2737 56)⟩⟩,⟨⟨Z347,(zb 57 2 (by decide)),(R (zp false [29,53,63] [] 0 0 (by decide)) u118 118),Z347⟩,⟨Z1309,(R (zp true [13,14,59] [] 0 0 (by decide)) u78 78),Z1309,Z1309⟩,⟨Z2082,(zp false [6,17] [40] 1 0 (by decide)),Z2082,Z2082⟩,⟨Z2972,(zp false [5,54,63] [] 0 0 (by decide)),Z2972,Z2972⟩⟩,⟨⟨bk107.1.1.2.1.2.1,(R (zp true [21,61] [32] 0 1 (by decide)) u22 22),bk107.1.1.2.1.2.1,bk107.1.1.2.1.2.1⟩,⟨Z1428,(R (R (zp true [13,47,59] [] 0 0 (by decide)) u78 78) u112 112),Z1428,Z1428⟩,⟨bk45.2.1.1.1.1,(zp false [18,29] [46] 0 1 (by decide)),bk45.2.1.1.1.1,bk45.2.1.1.1.1⟩,⟨(R u109 (R u93 Z3147 93) 109),(R (zp false [9,39,53] [] 0 0 (by decide)) u118 118),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.1,(zb 6 2 (by decide)),(zp false [18,29,63] [] 0 0 (by decide)),bk1.1.2.1.2.1.1⟩,⟨(R Z984 u81 81),(zp true [7,41,59] [] 0 0 (by decide)),(R Z984 u81 81),(R Z984 u81 81)⟩,⟨Z1755,(R (R (zp true [21,47,61] [] 0 0 (by decide)) u22 22) u112 112),Z1755,Z1755⟩,⟨bk113.1.2.2.2.2.2,(R (zp false [29,53] [46] 0 0 (by decide)) u118 118),bk113.1.2.2.2.2.2,bk113.1.2.2.2.2.2⟩⟩,⟨⟨bk65.2.2.1.1.2.2,(zb 33 4 (by decide)),(zp false [24,30,63] [] 0 0 (by decide)),bk65.2.2.1.1.2.2⟩,⟨Z1153,(R (zp true [11,26,37] [] 0 0 (by decide)) u76 76),Z1153,Z1153⟩,⟨Z1965,(R (zp true [41,47,61] [] 0 0 (by decide)) u112 112),Z1965,Z1965⟩,⟨(R Z2834 u120 120),(R (zp false [3,20,27] [] 0 0 (by decide)) u92 92),(R Z2834 u120 120),(R Z2834 u120 120)⟩⟩,⟨⟨(R u16 Z364 16),(zb 61 5 (by decide)),(R (zp false [51,53,54] [] 0 0 (by decide)) u118 118),(R u16 Z364 16)⟩,⟨Z1325,(R (R (zp true [13,21,26] [] 0 0 (by decide)) u22 22) u78 78),Z1325,Z1325⟩,⟨Z2179,(zp false [9,17] [40] 1 0 (by decide)),Z2179,Z2179⟩,⟨Z2992,(R (zp false [6,53,63] [] 0 0 (by decide)) u118 118),Z2992,Z2992⟩⟩,⟨⟨(R u16 Z674 16),(R (zp true [31,62] [32] 0 1 (by decide)) u32 32),(R u16 Z674 16),(R u16 Z674 16)⟩,⟨(R u93 Z1505 93),(zp true [14,22,61] [] 0 0 (by decide)),(R u93 Z1505 93),(R u93 Z1505 93)⟩,⟨bk109.1.2.2.1.1,(R (zp false [20,27] [40] 1 0 (by decide)) u92 92),bk109.1.2.2.1.1,bk109.1.2.2.1.1⟩,⟨Z3196,(zp false [17,18,51] [] 0 0 (by decide)),Z3196,Z3196⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(zb 14 4 (by decide)),(R (R (zp false [23,24,27] [] 0 0 (by decide)) u88 88) u92 92),bk65.1.2.1.1.2.1⟩,⟨Z1001,(R (R (zp true [11,13,62] [] 0 0 (by decide)) u76 76) u78 78),Z1001,Z1001⟩,⟨bk107.1.1.2.2.1.2,(R (zp true [22,41,47] [] 0 0 (by decide)) u112 112),bk107.1.1.2.2.1.2,bk107.1.1.2.2.1.2⟩,⟨bk113.2.1.1.1.2.1,(zp false [33,54] [40] 1 0 (by decide)),bk113.2.1.1.1.2.1,bk113.2.1.1.1.2.1⟩⟩,⟨⟨Z277,(zb 41 1 (by decide)),(R (zp false [27,29,57] [] 0 0 (by decide)) u92 92),Z277⟩,⟨Z1187,(R (zp true [11,35,41] [] 0 0 (by decide)) u76 76),Z1187,Z1187⟩,⟨Z2012,(zp false [3,24] [40] 1 0 (by decide)),Z2012,Z2012⟩,⟨(R u56 Z2852 56),(R (zp false [3,29,53] [] 0 0 (by decide)) u118 118),(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨(R (R Z405 u80 80) u88 88),(R (zp true [11,26] [32] 0 1 (by decide)) u76 76),(R (R Z405 u80 80) u88 88),(R (R Z405 u80 80) u88 88)⟩,⟨(R Z1356 u92 92),(R (zp true [13,22,61] [] 0 0 (by decide)) u78 78),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨bk107.1.2.2.2.2.1,(R (zp false [9,53] [46] 0 1 (by decide)) u118 118),bk107.1.2.2.2.2.1,bk107.1.2.2.2.2.1⟩,⟨bk107.2.2.2.2.2.2,(R (zp false [9,23,24] [] 0 0 (by decide)) u88 88),bk107.2.2.2.2.2.2,bk107.2.2.2.2.2.2⟩⟩,⟨⟨(R u16 Z779 16),(R (R (zp true [7,11,13] [] 0 0 (by decide)) u76 76) u78 78),(R u16 Z779 16),(R u16 Z779 16)⟩,⟨(R u93 Z1546 93),(R (zp true [14,35,47] [] 0 0 (by decide)) u112 112),(R u93 Z1546 93),(R u93 Z1546 93)⟩,⟨bk45.2.2.1.2.1,(R (zp false [23,30] [46] 0 1 (by decide)) u88 88),bk45.2.2.1.2.1,bk45.2.2.1.2.1⟩,⟨Z3242,(zp false [17,24,29] [] 0 0 (by decide)),Z3242,Z3242⟩⟩⟩,⟨⟨⟨Z139,(zb 20 3 (by decide)),(R (zp false [23,29,51] [] 0 0 (by decide)) u88 88),Z139⟩,⟨(R Z1039 u92 92),(R (zp true [11,19,25] [] 0 0 (by decide)) u76 76),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z1862,(R (R (zp true [26,31,47] [] 0 0 (by decide)) u32 32) u112 112),Z1862,Z1862⟩,⟨(R Z2675 u120 120),(R (zp false [53,54] [46] 0 1 (by decide)) u118 118),(R Z2675 u120 120),(R Z2675 u120 120)⟩⟩,⟨⟨Z324,(zb 47 4 (by decide)),(R (R (zp false [27,53,63] [] 0 0 (by decide)) u92 92) u118 118),Z324⟩,⟨Z1254,(R (R (zp true [11,47,59] [] 0 0 (by decide)) u76 76) u112 112),Z1254,Z1254⟩,⟨Z2050,(zp false [3,57] [46] 0 1 (by decide)),Z2050,Z2050⟩,⟨bk113.2.2.2.2.1.1,(zp false [5,9,57] [] 0 0 (by decide)),bk113.2.2.2.2.1.1,bk113.2.2.2.2.1.1⟩⟩,⟨⟨Z480,(R (R (zp true [13,31] [32] 0 0 (by decide)) u32 32) u78 78),Z480,Z480⟩,⟨Z1397,(R (R (zp true [13,31,59] [] 0 0 (by decide)) u32 32) u78 78),Z1397,Z1397⟩,⟨bk43.2.1.2.1.2.2,(zp false [17,51] [40] 1 0 (by decide)),bk43.2.1.2.1.2.2,bk43.2.1.2.1.2.2⟩,⟨Z3090,(R (zp false [9,27,33] [] 0 0 (by decide)) u92 92),Z3090,Z3090⟩⟩,⟨⟨(R Z904 u22 22),(R (zp true [7,13,19] [] 0 0 (by decide)) u78 78),(R Z904 u22 22),(R Z904 u22 22)⟩,⟨(R u93 Z1600 93),(zp true [19,26,37] [] 0 0 (by decide)),(R u93 Z1600 93),(R u93 Z1600 93)⟩,⟨bk49.1.1.1.2.2.1,(zp false [24,51] [46] 0 1 (by decide)),bk49.1.1.1.2.2.1,bk49.1.1.1.2.2.1⟩,⟨Z3276,(zp false [17,29,39] [] 0 0 (by decide)),Z3276,Z3276⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(m.conC 11 (by decide)),(R (zp false [18,23,63] [] 0 0 (by decide)) u88 88),bk65.1.1.1.1.2.2⟩,⟨Z958,(R (zp true [7,25,47] [] 0 0 (by decide)) u112 112),Z958,Z958⟩,⟨(R (R Z1673 u88 88) u92 92),(R (zp true [21,22,59] [] 0 0 (by decide)) u22 22),(R (R Z1673 u88 88) u92 92),(R (R Z1673 u88 88) u92 92)⟩,⟨bk49.1.2.1.2.2.1,(R (zp false [27,54] [46] 0 1 (by decide)) u92 92),bk49.1.2.1.2.2.1,bk49.1.2.1.2.2.1⟩⟩,⟨⟨Z190,(zb 27 3 (by decide)),(R (zp false [24,27,29] [] 0 0 (by decide)) u92 92),Z190⟩,⟨Z1138,(R (R (zp true [11,22,47] [] 0 0 (by decide)) u76 76) u112 112),Z1138,Z1138⟩,⟨bk45.1.1.2.2.1,(R (R (zp true [31,47,62] [] 0 0 (by decide)) u32 32) u112 112),bk45.1.1.2.2.1,bk45.1.1.2.2.1⟩,⟨(R u56 Z2789 56),(zp false [3,17,18] [] 0 0 (by decide)),(R u56 Z2789 56),(R u56 Z2789 56)⟩⟩,⟨⟨Z351,(zb 59 1 (by decide)),(zp false [30,39,54] [] 0 0 (by decide)),Z351⟩,⟨Z1313,(R (zp true [13,19,22] [] 0 0 (by decide)) u78 78),Z1313,Z1313⟩,⟨(R (R Z2100 u112 112) u120 120),(zp false [6,24] [40] 1 0 (by decide)),(R (R Z2100 u112 112) u120 120),(R (R Z2100 u112 112) u120 120)⟩,⟨Z2978,(zp false [6,20,29] [] 0 0 (by decide)),Z2978,Z2978⟩⟩,⟨⟨(R Z559 u76 76),(R (zp true [22,47] [32] 0 1 (by decide)) u112 112),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R Z1435 u32 32),(R (zp true [13,61,62] [] 0 0 (by decide)) u78 78),(R Z1435 u32 32),(R Z1435 u32 32)⟩,⟨bk45.1.2.1.2.1,(zp false [18,51] [40] 1 0 (by decide)),bk45.1.2.1.2.1,bk45.1.2.1.2.1⟩,⟨Z3163,(zp false [9,51,57] [] 0 0 (by decide)),Z3163,Z3163⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.2,(zb 9 1 (by decide)),(R (zp false [18,53,63] [] 0 0 (by decide)) u118 118),bk1.1.2.2.1.2.2⟩,⟨Z989,(R (R (R (zp true [11,13,21] [] 0 0 (by decide)) u22 22) u76 76) u78 78),Z989,Z989⟩,⟨Z1770,(zp true [22,25,26] [] 0 0 (by decide)),Z1770,Z1770⟩,⟨bk49.2.1.1.2.2.2,(zp false [29,57] [40] 1 0 (by decide)),bk49.2.1.1.2.2.2,bk49.2.1.1.2.2.2⟩⟩,⟨⟨bk65.2.1.2.2.2.2,(zb 35 2 (by decide)),(zp false [24,51,54] [] 0 0 (by decide)),bk65.2.1.2.2.2.2⟩,⟨Z1157,(R (zp true [11,26,59] [] 0 0 (by decide)) u76 76),Z1157,Z1157⟩,⟨Z1973,(R (zp false [23] [40,46] 0 1 (by decide)) u88 88),Z1973,Z1973⟩,⟨(R Z2838 u120 120),(R (zp false [3,23,39] [] 0 0 (by decide)) u88 88),(R Z2838 u120 120),(R Z2838 u120 120)⟩⟩,⟨⟨Z369,(zb 62 2 (by decide)),(R (zp false [53,54,63] [] 0 0 (by decide)) u118 118),Z369⟩,⟨Z1338,(R (R (zp true [13,21,38] [] 0 0 (by decide)) u22 22) u78 78),Z1338,Z1338⟩,⟨Z2202,(R (zp false [9,23] [40] 1 0 (by decide)) u88 88),Z2202,Z2202⟩,⟨Z2996,(zp false [9,17,39] [] 0 0 (by decide)),Z2996,Z2996⟩⟩,⟨⟨Z688,(R (zp true [35,47] [32] 0 1 (by decide)) u112 112),Z688,Z688⟩,⟨(R u93 Z1510 93),(R (zp true [14,25,47] [] 0 0 (by decide)) u112 112),(R u93 Z1510 93),(R u93 Z1510 93)⟩,⟨bk109.2.1.2.1.1,(zp false [20,33] [40] 1 0 (by decide)),bk109.2.1.2.1.1,bk109.2.1.2.1.1⟩,⟨(R Z3205 u118 118),(R (zp false [17,20,27] [] 0 0 (by decide)) u92 92),(R Z3205 u118 118),(R Z3205 u118 118)⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(zb 17 1 (by decide)),(R (zp false [23,24,54] [] 0 0 (by decide)) u88 88),bk1.2.1.2.1.1⟩,⟨Z1005,(R (zp true [11,14,25] [] 0 0 (by decide)) u76 76),Z1005,Z1005⟩,⟨bk107.1.2.1.1.1,(R (zp true [25,26,47] [] 0 0 (by decide)) u112 112),bk107.1.2.1.1.1,bk107.1.2.1.1.1⟩,⟨(R u56 Z2639 56),(R (zp false [39,53] [40] 1 0 (by decide)) u118 118),(R u56 Z2639 56),(R u56 Z2639 56)⟩⟩,⟨⟨Z289,(zb 41 5 (by decide)),(R (zp false [27,33,57] [] 0 0 (by decide)) u92 92),Z289⟩,⟨Z1191,(R (zp true [11,37,38] [] 0 0 (by decide)) u76 76),Z1191,Z1191⟩,⟨Z2021,(zp false [3,29] [46] 0 1 (by decide)),Z2021,Z2021⟩,⟨(R u56 Z2856 56),(zp false [3,33,39] [] 0 0 (by decide)),(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩,⟨⟨bk65.2.2.2.2.2.2,(R (zp true [11,38] [32] 0 1 (by decide)) u76 76),bk65.2.2.2.2.2.2,bk65.2.2.2.2.2.2⟩,⟨Z1361,(R (zp true [13,25,41] [] 0 0 (by decide)) u78 78),Z1361,Z1361⟩,⟨bk107.1.2.2.2.1.1,(zp false [17,18] [40] 1 0 (by decide)),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩,⟨Z3052,(R (zp false [9,23,51] [] 0 0 (by decide)) u88 88),Z3052,Z3052⟩⟩,⟨⟨(R u16 Z786 16),(R (zp true [7,11,25] [] 0 0 (by decide)) u76 76),(R u16 Z786 16),(R u16 Z786 16)⟩,⟨(R u93 Z1552 93),(R (zp true [14,47,61] [] 0 0 (by decide)) u112 112),(R u93 Z1552 93),(R u93 Z1552 93)⟩,⟨(R (R Z2381 u78 78) u112 112),(R (R (zp false [23,53] [46] 0 1 (by decide)) u88 88) u118 118),(R (R Z2381 u78 78) u112 112),(R (R Z2381 u78 78) u112 112)⟩,⟨Z3260,(zp false [17,24,51] [] 0 0 (by decide)),Z3260,Z3260⟩⟩⟩,⟨⟨⟨Z161,(zb 23 0 (by decide)),(R (zp false [23,30,51] [] 0 0 (by decide)) u88 88),Z161⟩,⟨(R (R Z1063 u22 22) u29 29),(R (R (zp true [11,19,47] [] 0 0 (by decide)) u76 76) u112 112),(R (R Z1063 u22 22) u29 29),(R (R Z1063 u22 22) u29 29)⟩,⟨Z1873,(R (zp true [26,47,62] [] 0 0 (by decide)) u112 112),Z1873,Z1873⟩,⟨(R Z2679 u120 120),(zp false [54,57] [40] 1 0 (by decide)),(R Z2679 u120 120),(R Z2679 u120 120)⟩⟩,⟨⟨Z330,(zb 48 5 (by decide)),(zp false [29,30,54] [] 0 0 (by decide)),Z330⟩,⟨(R Z1279 u29 29),(R (zp true [11,59,62] [] 0 0 (by decide)) u76 76),(R Z1279 u29 29),(R Z1279 u29 29)⟩,⟨(R u56 Z2055 56),(R (zp false [5,23] [40] 1 0 (by decide)) u88 88),(R u56 Z2055 56),(R u56 Z2055 56)⟩,⟨Z2942,(R (zp false [5,23,63] [] 0 0 (by decide)) u88 88),Z2942,Z2942⟩⟩,⟨⟨Z505,(R (R (zp true [13,47] [32] 0 1 (by decide)) u78 78) u112 112),Z505,Z505⟩,⟨(R Z1407 u92 92),(R (R (zp true [13,35,47] [] 0 0 (by decide)) u78 78) u112 112),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨bk43.2.1.2.2.2.1,(zp false [17,54] [40] 1 0 (by decide)),bk43.2.1.2.2.2.1,bk43.2.1.2.2.2.1⟩,⟨(R Z3101 u92 92),(R (zp false [9,27,57] [] 0 0 (by decide)) u92 92),(R Z3101 u92 92),(R Z3101 u92 92)⟩⟩,⟨⟨(R Z908 u22 22),(R (R (zp true [7,13,31] [] 0 0 (by decide)) u32 32) u78 78),(R Z908 u22 22),(R Z908 u22 22)⟩,⟨Z1604,(R (R (zp true [19,31,47] [] 0 0 (by decide)) u32 32) u112 112),Z1604,Z1604⟩,⟨bk49.1.1.2.2.2.2,(zp false [24,57] [40] 1 0 (by decide)),bk49.1.1.2.2.2.2,bk49.1.1.2.2.2.2⟩,⟨Z3294,(zp false [17,29,57] [] 0 0 (by decide)),Z3294,Z3294⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.2.1,(zb 3 4 (by decide)),(R (zp false [18,27,39] [] 0 0 (by decide)) u92 92),bk65.1.1.2.2.2.1⟩,⟨Z970,(R (R (zp true [7,31,47] [] 0 0 (by decide)) u32 32) u112 112),Z970,Z970⟩,⟨(R (R (R Z1677 u80 80) u88 88) u92 92),(R (R (zp true [21,26,47] [] 0 0 (by decide)) u22 22) u112 112),(R (R (R Z1677 u80 80) u88 88) u92 92),(R (R (R Z1677 u80 80) u88 88) u92 92)⟩,⟨bk49.1.2.2.1.2.1,(R (zp false [27,63] [46] 0 1 (by decide)) u92 92),bk49.1.2.2.1.2.1,bk49.1.2.2.1.2.1⟩⟩,⟨⟨Z194,(zb 29 4 (by decide)),(R (zp false [24,27,54] [] 0 0 (by decide)) u92 92),Z194⟩,⟨(R (R Z1145 u88 88) u118 118),(R (zp true [11,25,35] [] 0 0 (by decide)) u76 76),(R (R Z1145 u88 88) u118 118),(R (R Z1145 u88 88) u118 118)⟩,⟨bk109.1.1.2.2.2.1,(zp true [35,37,38] [] 0 0 (by decide)),bk109.1.1.2.2.2.1,bk109.1.1.2.2.2.1⟩,⟨(R u56 Z2797 56),(zp false [3,17,29] [] 0 0 (by decide)),(R u56 Z2797 56),(R u56 Z2797 56)⟩⟩,⟨⟨(R u16 Z355 16),(zb 59 4 (by decide)),(R (zp false [33,53,63] [] 0 0 (by decide)) u118 118),(R u16 Z355 16)⟩,⟨Z1317,(R (zp true [13,19,37] [] 0 0 (by decide)) u78 78),Z1317,Z1317⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(zp false [6,30] [40] 1 0 (by decide)),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩,⟨Z2984,(zp false [6,24,54] [] 0 0 (by decide)),Z2984,Z2984⟩⟩,⟨⟨(R u16 Z582 16),(zp true [25,61] [32] 0 1 (by decide)),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R u93 Z1495 93),(R (zp true [14,19,47] [] 0 0 (by decide)) u112 112),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨bk109.1.2.2.2.2.1,(zp false [18,54] [40] 1 0 (by decide)),bk109.1.2.2.2.2.1,bk109.1.2.2.2.2.1⟩,⟨Z3178,(R (zp false [9,53,63] [] 0 0 (by decide)) u118 118),Z3178,Z3178⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,(zb 11 1 (by decide)),(zp false [20,24,57] [] 0 0 (by decide)),bk65.1.2.1.2.2.1⟩,⟨Z993,(R (R (R (zp true [11,13,31] [] 0 0 (by decide)) u32 32) u76 76) u78 78),Z993,Z993⟩,⟨Z1776,(R (zp true [22,26,47] [] 0 0 (by decide)) u112 112),Z1776,Z1776⟩,⟨bk113.2.1.2.1.2.2,(zp false [29,63] [46] 0 1 (by decide)),bk113.2.1.2.1.2.2,bk113.2.1.2.1.2.2⟩⟩,⟨⟨Z262,(zb 37 3 (by decide)),(R (zp false [24,53,57] [] 0 0 (by decide)) u118 118),Z262⟩,⟨Z1164,(R (R (zp true [11,31,37] [] 0 0 (by decide)) u32 32) u76 76),Z1164,Z1164⟩,⟨Z1984,(zp false [3,6] [46] 0 1 (by decide)),Z1984,Z1984⟩,⟨(R u56 Z2843 56),(zp false [3,24,57] [] 0 0 (by decide)),(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨Z380,(R (zp true [7,11] [32] 0 1 (by decide)) u76 76),Z380,Z380⟩,⟨Z1342,(R (R (zp true [13,21,61] [] 0 0 (by decide)) u22 22) u78 78),Z1342,Z1342⟩,⟨Z2206,(R (zp false [9,27] [46] 0 1 (by decide)) u92 92),Z2206,Z2206⟩,⟨bk43.2.2.2.1.2.1,(R (zp false [9,18,27] [] 0 0 (by decide)) u92 92),bk43.2.2.2.1.2.1,bk43.2.2.2.1.2.1⟩⟩,⟨⟨Z750,(zp true [37,62] [32] 0 1 (by decide)),Z750,Z750⟩,⟨(R u93 Z1516 93),(zp true [14,26,62] [] 0 0 (by decide)),(R u93 Z1516 93),(R u93 Z1516 93)⟩,⟨bk45.2.2.1.1.1,(zp false [20,57] [40] 1 0 (by decide)),bk45.2.2.1.1.1,bk45.2.2.1.1.1⟩,⟨(R Z3209 u118 118),(R (zp false [17,23,29] [] 0 0 (by decide)) u88 88),(R Z3209 u118 118),(R Z3209 u118 118)⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.2,(zb 17 5 (by decide)),(R (R (zp false [23,27,39] [] 0 0 (by decide)) u88 88) u92 92),bk65.2.1.1.2.2.2⟩,⟨Z1009,(R (zp true [11,14,37] [] 0 0 (by decide)) u76 76),Z1009,Z1009⟩,⟨Z1841,(R (zp true [25,37,47] [] 0 0 (by decide)) u112 112),Z1841,Z1841⟩,⟨Z2652,(R (zp false [51,53] [40] 1 0 (by decide)) u118 118),Z2652,Z2652⟩⟩,⟨⟨(R Z297 u78 78),(zb 44 0 (by decide)),(R (zp false [27,39,54] [] 0 0 (by decide)) u92 92),(R Z297 u78 78)⟩,⟨(R Z1195 u88 88),(R (zp true [11,38,41] [] 0 0 (by decide)) u76 76),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2038,(zp false [3,39] [46] 0 1 (by decide)),Z2038,Z2038⟩,⟨(R u56 Z2861 56),(zp false [3,39,57] [] 0 0 (by decide)),(R u56 Z2861 56),(R u56 Z2861 56)⟩⟩,⟨⟨bk65.2.2.2.2.1.1,(R (zp true [11,61] [32] 0 1 (by decide)) u76 76),bk65.2.2.2.2.1.1,bk65.2.2.2.2.1.1⟩,⟨Z1366,(R (zp true [13,26,41] [] 0 0 (by decide)) u78 78),Z1366,Z1366⟩,⟨bk107.2.1.1.1.2.2,(zp false [17,24] [40] 1 0 (by decide)),bk107.2.1.1.1.2.2,bk107.2.1.1.1.2.2⟩,⟨Z3075,(R (zp false [9,23,63] [] 0 0 (by decide)) u88 88),Z3075,Z3075⟩⟩,⟨⟨(R u16 Z795 16),(R (zp true [7,11,37] [] 0 0 (by decide)) u76 76),(R u16 Z795 16),(R u16 Z795 16)⟩,⟨Z1560,(zp true [14,61,62] [] 0 0 (by decide)),Z1560,Z1560⟩,⟨(R u45 bk43.2.2.1.2.1.1 45),(R (zp false [23,63] [46] 0 1 (by decide)) u88 88),(R u45 bk43.2.2.1.2.1.1 45),(R u45 bk43.2.2.1.2.1.1 45)⟩,⟨Z3264,(zp false [17,24,63] [] 0 0 (by decide)),Z3264,Z3264⟩⟩⟩,⟨⟨⟨Z165,(zb 24 0 (by decide)),(R (zp false [23,39,54] [] 0 0 (by decide)) u88 88),Z165⟩,⟨(R Z1068 u29 29),(R (R (zp true [11,21,26] [] 0 0 (by decide)) u22 22) u76 76),(R Z1068 u29 29),(R Z1068 u29 29)⟩,⟨Z1877,(R (zp true [31,37,38] [] 0 0 (by decide)) u32 32),Z1877,Z1877⟩,⟨bk49.2.2.1.1.2.1,(zp false [3,5,6] [] 0 0 (by decide)),bk49.2.2.1.1.2.1,bk49.2.2.1.1.2.1⟩⟩,⟨⟨Z334,(zb 53 4 (by decide)),(zp false [29,39,51] [] 0 0 (by decide)),Z334⟩,⟨(R u93 Z1286 93),(R (zp true [13,14,22] [] 0 0 (by decide)) u78 78),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u56 Z2061 56),(zp false [5,33] [40] 1 0 (by decide)),(R u56 Z2061 56),(R u56 Z2061 56)⟩,⟨Z2957,(R (zp false [5,27,57] [] 0 0 (by decide)) u92 92),Z2957,Z2957⟩⟩,⟨⟨(R Z509 u76 76),(zp true [14,22] [32] 0 1 (by decide)),(R Z509 u76 76),(R Z509 u76 76)⟩,⟨(R Z1411 u92 92),(R (zp true [13,37,62] [] 0 0 (by decide)) u78 78),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨bk43.2.1.1.2.2.1,(zp false [17,63] [46] 0 1 (by decide)),bk43.2.1.1.2.2.1,bk43.2.1.1.2.2.1⟩,⟨Z3105,(R (zp false [9,29,53] [] 0 0 (by decide)) u118 118),Z3105,Z3105⟩⟩,⟨⟨Z923,(R (R (zp true [7,13,47] [] 0 0 (by decide)) u78 78) u112 112),Z923,Z923⟩,⟨(R u93 Z1609 93),(zp true [19,37,41] [] 0 0 (by decide)),(R u93 Z1609 93),(R u93 Z1609 93)⟩,⟨bk113.1.1.1.2.2.1,(R (zp false [27,29] [40] 1 0 (by decide)) u92 92),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩,⟨(R Z3312 u120 120),(zp false [17,39,57] [] 0 0 (by decide)),(R Z3312 u120 120),(R Z3312 u120 120)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.1,(m.conC 0 (by decide)),(zp false [18,20,29] [] 0 0 (by decide)),bk1.1.1.1.2.1⟩,⟨(R Z931 u81 81),(R (zp true [7,19,31] [] 0 0 (by decide)) u32 32),(R Z931 u81 81),(R Z931 u81 81)⟩,⟨(R u93 Z1614 93),(zp true [19,59,61] [] 0 0 (by decide)),(R u93 Z1614 93),(R u93 Z1614 93)⟩,⟨bk113.1.1.2.1.2.1,(R (zp false [27,39] [40] 1 0 (by decide)) u92 92),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩⟩,⟨⟨Z177,(zb 25 1 (by decide)),(R (zp false [23,51,57] [] 0 0 (by decide)) u88 88),Z177⟩,⟨(R u93 Z1077 93),(R (R (zp true [11,21,41] [] 0 0 (by decide)) u22 22) u76 76),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1884,(R (zp true [31,38,61] [] 0 0 (by decide)) u32 32),Z1884,Z1884⟩,⟨bk113.2.2.1.2.2.1,(zp false [3,6,29] [] 0 0 (by decide)),bk113.2.2.1.2.2.1,bk113.2.2.1.2.2.1⟩⟩,⟨⟨Z343,(zb 55 2 (by decide)),(zp false [29,51,63] [] 0 0 (by decide)),Z343⟩,⟨(R Z1304 u81 81),(R (zp true [13,14,37] [] 0 0 (by decide)) u78 78),(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨(R u56 Z2069 56),(zp false [5,57] [40] 1 0 (by decide)),(R u56 Z2069 56),(R u56 Z2069 56)⟩,⟨Z2968,(zp false [5,39,63] [] 0 0 (by decide)),Z2968,Z2968⟩⟩,⟨⟨bk43.1.1.1.1.2.2,(zp true [14,61] [32] 0 1 (by decide)),bk43.1.1.1.1.2.2,bk43.1.1.1.1.2.2⟩,⟨Z1422,(R (zp true [13,41,59] [] 0 0 (by decide)) u78 78),Z1422,Z1422⟩,⟨(R (R Z2294 u76 76) u112 112),(R (zp false [18,27] [40] 1 0 (by decide)) u92 92),(R (R Z2294 u76 76) u112 112),(R (R Z2294 u76 76) u112 112)⟩,⟨(R u109 (R u93 Z3141 93) 109),(zp false [9,30,57] [] 0 0 (by decide)),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.2,(zb 5 4 (by decide)),(zp false [18,29,51] [] 0 0 (by decide)),bk1.1.2.1.2.1.2⟩,⟨Z981,(R (zp true [7,37,47] [] 0 0 (by decide)) u112 112),Z981,Z981⟩,⟨Z1731,(R (R (zp true [21,41,47] [] 0 0 (by decide)) u22 22) u112 112),Z1731,Z1731⟩,⟨bk113.1.2.1.2.2.2,(zp false [29,51] [46] 0 1 (by decide)),bk113.1.2.1.2.2.2,bk113.1.2.1.2.2.2⟩⟩,⟨⟨bk1.2.2.2.1.1,(zb 33 1 (by decide)),(zp false [24,29,57] [] 0 0 (by decide)),bk1.2.2.2.1.1⟩,⟨Z1150,(R (zp true [11,25,59] [] 0 0 (by decide)) u76 76),Z1150,Z1150⟩,⟨Z1959,(zp true [37,41,61] [] 0 0 (by decide)),Z1959,Z1959⟩,⟨Z2830,(zp false [3,18,39] [] 0 0 (by decide)),Z2830,Z2830⟩⟩,⟨⟨Z360,(m.conC 7 (by decide)),(R (zp false [39,53,63] [] 0 0 (by decide)) u118 118),Z360⟩,⟨Z1322,(R (zp true [13,19,62] [] 0 0 (by decide)) u78 78),Z1322,Z1322⟩,⟨Z2176,(zp false [6,54] [40] 1 0 (by decide)),Z2176,Z2176⟩,⟨Z2989,(R (zp false [6,27,63] [] 0 0 (by decide)) u92 92),Z2989,Z2989⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R (zp true [31,47] [32] 0 0 (by decide)) u32 32) u112 112),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1501 93),(R (zp true [14,22,31] [] 0 0 (by decide)) u32 32),(R u93 Z1501 93),(R u93 Z1501 93)⟩,⟨bk109.2.1.1.2.2.2,(R (zp false [20,23] [40] 1 0 (by decide)) u88 88),bk109.2.1.1.2.2.2,bk109.2.1.1.2.2.2⟩,⟨Z3184,(R (zp false [17,18,27] [] 0 0 (by decide)) u92 92),Z3184,Z3184⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.1,(zb 13 5 (by decide)),(zp false [20,29,63] [] 0 0 (by decide)),bk65.1.2.2.1.1⟩,⟨Z998,(R (R (R (zp true [11,13,47] [] 0 0 (by decide)) u76 76) u78 78) u112 112),Z998,Z998⟩,⟨Z1784,(R (zp true [22,31,61] [] 0 0 (by decide)) u32 32),Z1784,Z1784⟩,⟨bk113.2.1.1.2.1,(zp false [33,51] [40] 1 0 (by decide)),bk113.2.1.1.2.1,bk113.2.1.1.2.1⟩⟩,⟨⟨(R Z272 u22 22),(zb 38 3 (by decide)),(R (zp false [27,29,51] [] 0 0 (by decide)) u92 92),(R Z272 u22 22)⟩,⟨Z1173,(R (R (zp true [11,31,61] [] 0 0 (by decide)) u32 32) u76 76),Z1173,Z1173⟩,⟨(R Z1994 u118 118),(zp false [3,20] [40] 1 0 (by decide)),(R Z1994 u118 118),(R Z1994 u118 118)⟩,⟨(R u56 Z2849 56),(R (zp false [3,27,63] [] 0 0 (by decide)) u92 92),(R u56 Z2849 56),(R u56 Z2849 56)⟩⟩,⟨⟨(R Z402 u88 88),(R (zp true [11,14] [32] 0 1 (by decide)) u76 76),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1353,(R (zp true [13,22,38] [] 0 0 (by decide)) u78 78),Z1353,Z1353⟩,⟨bk43.1.2.1.2.2.2,(zp false [9,51] [40] 1 0 (by decide)),bk43.1.2.1.2.2.2,bk43.1.2.1.2.2.2⟩,⟨bk107.2.2.2.1.2.1,(R (zp false [9,20,27] [] 0 0 (by decide)) u92 92),bk107.2.2.2.1.2.1,bk107.2.2.2.1.2.1⟩⟩,⟨⟨(R Z775 u80 80),(R (zp true [47,61] [32] 0 1 (by decide)) u112 112),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨(R (R (R Z1540 u22 22) u29 29) u32 32),(R (zp true [14,31,59] [] 0 0 (by decide)) u32 32),(R (R (R Z1540 u22 22) u29 29) u32 32),(R (R (R Z1540 u22 22) u29 29) u32 32)⟩,⟨bk45.2.1.2.1.2.2,(R (R (zp false [23,27] [46] 0 1 (by decide)) u88 88) u92 92),bk45.2.1.2.1.2.2,bk45.2.1.2.1.2.2⟩,⟨Z3235,(R (zp false [17,23,57] [] 0 0 (by decide)) u88 88),Z3235,Z3235⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.1,(zb 20 0 (by decide)),(R (R (zp false [23,27,63] [] 0 0 (by decide)) u88 88) u92 92),bk65.2.1.1.2.2.1⟩,⟨(R (R Z1036 u88 88) u92 92),(R (zp true [11,14,61] [] 0 0 (by decide)) u76 76),(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨Z1856,(R (zp true [25,47,61] [] 0 0 (by decide)) u112 112),Z1856,Z1856⟩,⟨Z2669,(zp false [51,57] [46] 0 1 (by decide)),Z2669,Z2669⟩⟩,⟨⟨Z321,(zb 47 1 (by decide)),(R (zp false [27,51,63] [] 0 0 (by decide)) u92 92),Z321⟩,⟨(R u56 Z1211 56),(R (zp true [11,41,59] [] 0 0 (by decide)) u76 76),(R u56 Z1211 56),(R u56 Z1211 56)⟩,⟨Z2047,(zp false [3,54] [40] 1 0 (by decide)),Z2047,Z2047⟩,⟨bk49.2.2.2.1.1,(zp false [5,6,39] [] 0 0 (by decide)),bk49.2.2.2.1.1,bk49.2.2.2.1.1⟩⟩,⟨⟨Z472,(R (zp true [13,25] [32] 0 1 (by decide)) u78 78),Z472,Z472⟩,⟨Z1384,(R (R (zp true [13,31,38] [] 0 0 (by decide)) u32 32) u78 78),Z1384,Z1384⟩,⟨bk107.2.1.1.2.1.2,(zp false [17,29] [46] 0 1 (by decide)),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩,⟨Z3080,(zp false [9,24,57] [] 0 0 (by decide)),Z3080,Z3080⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.2 49),(R (zp true [7,11,61] [] 0 0 (by decide)) u76 76),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨Z1591,(R (zp true [19,25,31] [] 0 0 (by decide)) u32 32),Z1591,Z1591⟩,⟨Z2456,(zp false [24,33] [40] 1 0 (by decide)),Z2456,Z2456⟩,⟨Z3270,(R (zp false [17,27,54] [] 0 0 (by decide)) u92 92),Z3270,Z3270⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.1,(m.conC 3 (by decide)),(R (zp false [18,23,51] [] 0 0 (by decide)) u88 88),bk65.1.1.1.1.2.1⟩,⟨Z936,(R (R (zp true [7,21,31] [] 0 0 (by decide)) u22 22) u32 32),Z936,Z936⟩,⟨Z1618,(R (zp true [21,22,26] [] 0 0 (by decide)) u22 22),Z1618,Z1618⟩,⟨(R u113 (R Z2521 u81 81) 113),(R (R (zp false [27,53] [40] 1 0 (by decide)) u92 92) u118 118),(R u113 (R Z2521 u81 81) 113),(R u113 (R Z2521 u81 81) 113)⟩⟩,⟨⟨Z186,(zb 27 0 (by decide)),(R (R (zp false [23,53,63] [] 0 0 (by decide)) u88 88) u118 118),Z186⟩,⟨Z1126,(R (zp true [11,22,25] [] 0 0 (by decide)) u76 76),Z1126,Z1126⟩,⟨Z1888,(R (zp true [31,41,62] [] 0 0 (by decide)) u32 32),Z1888,Z1888⟩,⟨(R u56 Z2748 56),(R (zp false [3,9,27] [] 0 0 (by decide)) u92 92),(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩,⟨⟨Z348,(zb 57 3 (by decide)),(zp false [29,54,63] [] 0 0 (by decide)),Z348⟩,⟨Z1310,(R (zp true [13,14,61] [] 0 0 (by decide)) u78 78),Z1310,Z1310⟩,⟨Z2088,(zp false [6,18] [46] 0 1 (by decide)),Z2088,Z2088⟩,⟨Z2973,(zp false [6,17,24] [] 0 0 (by decide)),Z2973,Z2973⟩⟩,⟨⟨bk107.1.1.1.2.1.2,(zp true [22,25] [32] 0 1 (by decide)),bk107.1.1.1.2.1.2,bk107.1.1.1.2.1.2⟩,⟨Z1429,(R (R (zp true [13,47,61] [] 0 0 (by decide)) u78 78) u112 112),Z1429,Z1429⟩,⟨bk45.1.2.2.1.2.2,(zp false [18,30] [46] 0 1 (by decide)),bk45.1.2.2.1.2.2,bk45.1.2.2.1.2.2⟩,⟨(R u109 (R u93 Z3150 93) 109),(zp false [9,39,57] [] 0 0 (by decide)),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.1,(zb 6 3 (by decide)),(zp false [18,39,51] [] 0 0 (by decide)),bk1.1.2.2.1.2.1⟩,⟨(R Z985 u81 81),(zp true [7,59,61] [] 0 0 (by decide)),(R Z985 u81 81),(R Z985 u81 81)⟩,⟨Z1756,(R (R (zp true [21,47,62] [] 0 0 (by decide)) u22 22) u112 112),Z1756,Z1756⟩,⟨bk113.1.2.1.2.1,(R (zp false [29,53] [46] 0 1 (by decide)) u118 118),bk113.1.2.1.2.1,bk113.1.2.1.2.1⟩⟩,⟨⟨bk65.2.2.1.2.1.1,(zb 33 5 (by decide)),(zp false [24,33,57] [] 0 0 (by decide)),bk65.2.2.1.2.1.1⟩,⟨Z1154,(R (zp true [11,26,38] [] 0 0 (by decide)) u76 76),Z1154,Z1154⟩,⟨Z1967,(R (zp true [41,47,62] [] 0 0 (by decide)) u112 112),Z1967,Z1967⟩,⟨(R Z2835 u120 120),(zp false [3,20,39] [] 0 0 (by decide)),(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨Z365,(zb 62 0 (by decide)),(R (zp false [51,53,63] [] 0 0 (by decide)) u118 118),Z365⟩,⟨Z1326,(R (R (R (zp true [13,21,31] [] 0 0 (by decide)) u22 22) u32 32) u78 78),Z1326,Z1326⟩,⟨Z2197,(zp false [9,18] [40] 1 0 (by decide)),Z2197,Z2197⟩,⟨Z2993,(zp false [9,17,24] [] 0 0 (by decide)),Z2993,Z2993⟩⟩,⟨⟨(R u16 Z682 16),(zp true [35,37] [32] 0 1 (by decide)),(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R u93 Z1506 93),(zp true [14,22,62] [] 0 0 (by decide)),(R u93 Z1506 93),(R u93 Z1506 93)⟩,⟨bk109.1.2.1.2.2.1,(R (zp false [20,27] [46] 0 1 (by decide)) u92 92),bk109.1.2.1.2.2.1,bk109.1.2.1.2.2.1⟩,⟨Z3197,(zp false [17,18,54] [] 0 0 (by decide)),Z3197,Z3197⟩⟩⟩,⟨⟨⟨Z87,(zb 14 5 (by decide)),(R (zp false [23,24,29] [] 0 0 (by decide)) u88 88),Z87⟩,⟨Z1002,(R (zp true [11,14,19] [] 0 0 (by decide)) u76 76),Z1002,Z1002⟩,⟨bk107.1.1.2.2.1.1,(R (zp true [22,47,61] [] 0 0 (by decide)) u112 112),bk107.1.1.2.2.1.1,bk107.1.1.2.2.1.1⟩,⟨Z2626,(zp false [33,57] [40] 1 0 (by decide)),Z2626,Z2626⟩⟩,⟨⟨Z283,(zb 41 2 (by decide)),(R (zp false [27,29,63] [] 0 0 (by decide)) u92 92),Z283⟩,⟨Z1188,(R (R (zp true [11,35,47] [] 0 0 (by decide)) u76 76) u112 112),Z1188,Z1188⟩,⟨Z2017,(R (zp false [3,27] [40] 1 0 (by decide)) u92 92),Z2017,Z2017⟩,⟨(R u56 Z2853 56),(zp false [3,29,54] [] 0 0 (by decide)),(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨Z406,(R (R (zp true [11,31] [32] 0 1 (by decide)) u32 32) u76 76),Z406,Z406⟩,⟨(R Z1357 u92 92),(R (zp true [13,22,62] [] 0 0 (by decide)) u78 78),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨bk107.1.2.2.2.2.2,(zp false [9,54] [40] 1 0 (by decide)),bk107.1.2.2.2.2.2,bk107.1.2.2.2.2.2⟩,⟨bk107.2.2.2.2.2.1,(R (R (zp false [9,23,27] [] 0 0 (by decide)) u88 88) u92 92),bk107.2.2.2.2.2.1,bk107.2.2.2.2.2.1⟩⟩,⟨⟨(R u16 Z781 16),(R (zp true [7,11,14] [] 0 0 (by decide)) u76 76),(R u16 Z781 16),(R u16 Z781 16)⟩,⟨(R u93 Z1547 93),(R (zp true [14,38,47] [] 0 0 (by decide)) u112 112),(R u93 Z1547 93),(R u93 Z1547 93)⟩,⟨bk109.2.1.2.2.1,(R (zp false [23,33] [40] 1 0 (by decide)) u88 88),bk109.2.1.2.2.1,bk109.2.1.2.2.1⟩,⟨Z3244,(zp false [17,24,30] [] 0 0 (by decide)),Z3244,Z3244⟩⟩⟩,⟨⟨⟨Z141,(zb 20 4 (by decide)),(R (R (zp false [23,29,53] [] 0 0 (by decide)) u88 88) u118 118),Z141⟩,⟨(R (R Z1040 u88 88) u92 92),(R (R (zp true [11,19,31] [] 0 0 (by decide)) u32 32) u76 76),(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,⟨Z1864,(R (zp true [26,31,59] [] 0 0 (by decide)) u32 32),Z1864,Z1864⟩,⟨(R Z2676 u120 120),(R (zp false [53,57] [40] 1 0 (by decide)) u118 118),(R Z2676 u120 120),(R Z2676 u120 120)⟩⟩,⟨⟨Z325,(m.conC 10 (by decide)),(R (zp false [27,54,63] [] 0 0 (by decide)) u92 92),Z325⟩,⟨(R Z1275 u29 29),(R (R (zp true [11,47,61] [] 0 0 (by decide)) u76 76) u112 112),(R Z1275 u29 29),(R Z1275 u29 29)⟩,⟨Z2051,(zp false [3,63] [46] 0 1 (by decide)),Z2051,Z2051⟩,⟨bk113.2.2.2.1.2.1,(zp false [5,17,24] [] 0 0 (by decide)),bk113.2.2.2.1.2.1,bk113.2.2.2.1.2.1⟩⟩,⟨⟨Z483,(R (R (zp true [13,31] [32] 0 1 (by decide)) u32 32) u78 78),Z483,Z483⟩,⟨Z1399,(R (R (zp true [13,31,61] [] 0 0 (by decide)) u32 32) u78 78),Z1399,Z1399⟩,⟨bk43.2.1.2.1.2.1,(zp false [17,51] [46] 0 1 (by decide)),bk43.2.1.2.1.2.1,bk43.2.1.2.1.2.1⟩,⟨Z3095,(R (zp false [9,27,39] [] 0 0 (by decide)) u92 92),Z3095,Z3095⟩⟩,⟨⟨(R Z905 u22 22),(R (R (zp true [7,13,21] [] 0 0 (by decide)) u22 22) u78 78),(R Z905 u22 22),(R Z905 u22 22)⟩,⟨(R u93 Z1601 93),(zp true [19,26,41] [] 0 0 (by decide)),(R u93 Z1601 93),(R u93 Z1601 93)⟩,⟨bk49.1.1.2.1.2.1,(R (zp false [24,53] [40] 1 0 (by decide)) u118 118),bk49.1.1.2.1.2.1,bk49.1.1.2.1.2.1⟩,⟨(R u56 Z3278 56),(zp false [17,29,51] [] 0 0 (by decide)),(R u56 Z3278 56),(R u56 Z3278 56)⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,(zb 3 0 (by decide)),(R (zp false [18,24,27] [] 0 0 (by decide)) u92 92),bk65.1.1.2.1.2.1⟩,⟨Z959,(zp true [7,25,59] [] 0 0 (by decide)),Z959,Z959⟩,⟨(R (R Z1674 u80 80) u92 92),(R (R (zp true [21,25,31] [] 0 0 (by decide)) u22 22) u32 32),(R (R Z1674 u80 80) u92 92),(R (R Z1674 u80 80) u92 92)⟩,⟨bk49.1.2.1.2.1,(R (zp false [27,57] [40] 1 0 (by decide)) u92 92),bk49.1.2.1.2.1,bk49.1.2.1.2.1⟩⟩,⟨⟨(R Z191 u76 76),(zb 29 0 (by decide)),(R (zp false [24,27,33] [] 0 0 (by decide)) u92 92),(R Z191 u76 76)⟩,⟨(R Z1142 u88 88),(R (zp true [11,22,61] [] 0 0 (by decide)) u76 76),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨bk109.1.1.2.1.1,(R (zp true [31,59,61] [] 0 0 (by decide)) u32 32),bk109.1.1.2.1.1,bk109.1.1.2.1.1⟩,⟨(R u56 Z2792 56),(R (zp false [3,17,23] [] 0 0 (by decide)) u88 88),(R u56 Z2792 56),(R u56 Z2792 56)⟩⟩,⟨⟨Z352,(zb 59 2 (by decide)),(zp false [30,54,63] [] 0 0 (by decide)),Z352⟩,⟨Z1314,(R (zp true [13,19,26] [] 0 0 (by decide)) u78 78),Z1314,Z1314⟩,⟨(R (R Z2101 u112 112) u120 120),(R (zp false [6,27] [40] 1 0 (by decide)) u92 92),(R (R Z2101 u112 112) u120 120),(R (R Z2101 u112 112) u120 120)⟩,⟨Z2979,(R (zp false [6,23,29] [] 0 0 (by decide)) u88 88),Z2979,Z2979⟩⟩,⟨⟨(R u16 Z576 16),(zp true [22,62] [32] 0 1 (by decide)),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R Z1436 u32 32),(zp true [14,19,22] [] 0 0 (by decide)),(R Z1436 u32 32),(R Z1436 u32 32)⟩,⟨bk45.2.1.1.2.2.2,(zp false [18,51] [46] 0 1 (by decide)),bk45.2.1.1.2.2.2,bk45.2.1.1.2.2.2⟩,⟨Z3167,(zp false [9,51,63] [] 0 0 (by decide)),Z3167,Z3167⟩⟩⟩,⟨⟨⟨bk1.1.2.2.2.1.1,(zb 9 2 (by decide)),(R (zp false [20,23,29] [] 0 0 (by decide)) u88 88),bk1.1.2.2.2.1.1⟩,⟨Z990,(R (R (zp true [11,13,22] [] 0 0 (by decide)) u76 76) u78 78),Z990,Z990⟩,⟨Z1772,(R (zp true [22,25,31] [] 0 0 (by decide)) u32 32),Z1772,Z1772⟩,⟨bk49.2.1.1.1.2.1,(zp false [29,63] [40] 0 0 (by decide)),bk49.2.1.1.1.2.1,bk49.2.1.1.1.2.1⟩⟩,⟨⟨bk65.2.2.1.1.1,(zb 35 3 (by decide)),(zp false [24,51,57] [] 0 0 (by decide)),bk65.2.2.1.1.1⟩,⟨Z1158,(R (zp true [11,26,61] [] 0 0 (by decide)) u76 76),Z1158,Z1158⟩,⟨Z1976,(zp false [3,5] [40] 1 0 (by decide)),Z1976,Z1976⟩,⟨Z2839,(R (zp false [3,23,51] [] 0 0 (by decide)) u88 88),Z2839,Z2839⟩⟩,⟨⟨(R u16 Z370 16),(zb 62 3 (by decide)),(R (zp false [53,57,63] [] 0 0 (by decide)) u118 118),(R u16 Z370 16)⟩,⟨Z1339,(R (R (zp true [13,21,41] [] 0 0 (by decide)) u22 22) u78 78),Z1339,Z1339⟩,⟨Z2203,(R (zp false [9,23] [46] 0 1 (by decide)) u88 88),Z2203,Z2203⟩,⟨Z2997,(zp false [9,17,57] [] 0 0 (by decide)),Z2997,Z2997⟩⟩,⟨⟨Z696,(zp true [35,61] [32] 0 1 (by decide)),Z696,Z696⟩,⟨(R u93 Z1513 93),(R (zp true [14,26,31] [] 0 0 (by decide)) u32 32),(R u93 Z1513 93),(R u93 Z1513 93)⟩,⟨(R u109 Z2328 109),(zp false [20,39] [40] 1 0 (by decide)),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R Z3206 u118 118),(zp false [17,20,57] [] 0 0 (by decide)),(R Z3206 u118 118),(R Z3206 u118 118)⟩⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(zb 17 2 (by decide)),(R (zp false [23,24,57] [] 0 0 (by decide)) u88 88),bk1.2.1.1.2.1.2⟩,⟨Z1006,(R (zp true [11,14,26] [] 0 0 (by decide)) u76 76),Z1006,Z1006⟩,⟨Z1833,(R (zp true [25,31,41] [] 0 0 (by decide)) u32 32),Z1833,Z1833⟩,⟨(R u56 Z2645 56),(R (zp false [39,53] [46] 0 1 (by decide)) u118 118),(R u56 Z2645 56),(R u56 Z2645 56)⟩⟩,⟨⟨Z292,(zb 42 0 (by decide)),(R (zp false [27,33,63] [] 0 0 (by decide)) u92 92),Z292⟩,⟨Z1192,(R (zp true [11,37,41] [] 0 0 (by decide)) u76 76),Z1192,Z1192⟩,⟨Z2025,(zp false [3,30] [40] 1 0 (by decide)),Z2025,Z2025⟩,⟨(R u56 Z2858 56),(zp false [3,39,51] [] 0 0 (by decide)),(R u56 Z2858 56),(R u56 Z2858 56)⟩⟩,⟨⟨bk65.2.2.2.2.1.2,(R (zp true [11,41] [32] 0 1 (by decide)) u76 76),bk65.2.2.2.2.1.2,bk65.2.2.2.2.1.2⟩,⟨Z1362,(R (R (zp true [13,25,47] [] 0 0 (by decide)) u78 78) u112 112),Z1362,Z1362⟩,⟨bk107.1.2.2.1.2.1,(zp false [17,18] [46] 0 1 (by decide)),bk107.1.2.2.1.2.1,bk107.1.2.2.1.2.1⟩,⟨Z3067,(R (R (zp false [9,23,53] [] 0 0 (by decide)) u88 88) u118 118),Z3067,Z3067⟩⟩,⟨⟨(R u16 Z788 16),(R (zp true [7,11,26] [] 0 0 (by decide)) u76 76),(R u16 Z788 16),(R u16 Z788 16)⟩,⟨(R u93 Z1554 93),(R (zp true [14,47,62] [] 0 0 (by decide)) u112 112),(R u93 Z1554 93),(R u93 Z1554 93)⟩,⟨Z2382,(R (zp false [23,54] [46] 0 1 (by decide)) u88 88),Z2382,Z2382⟩,⟨Z3261,(R (zp false [17,24,53] [] 0 0 (by decide)) u118 118),Z3261,Z3261⟩⟩⟩,⟨⟨⟨Z162,(zb 23 1 (by decide)),(R (zp false [23,33,63] [] 0 0 (by decide)) u88 88),Z162⟩,⟨(R (R Z1064 u22 22) u29 29),(R (zp true [11,19,59] [] 0 0 (by decide)) u76 76),(R (R Z1064 u22 22) u29 29),(R (R Z1064 u22 22) u29 29)⟩,⟨Z1874,(R (zp true [31,35,37] [] 0 0 (by decide)) u32 32),Z1874,Z1874⟩,⟨(R Z2680 u120 120),(zp false [54,57] [46] 0 1 (by decide)),(R Z2680 u120 120),(R Z2680 u120 120)⟩⟩,⟨⟨Z331,(zb 51 5 (by decide)),(zp false [29,30,63] [] 0 0 (by decide)),Z331⟩,⟨(R Z1280 u29 29),(R (zp true [11,61,62] [] 0 0 (by decide)) u76 76),(R Z1280 u29 29),(R Z1280 u29 29)⟩,⟨(R u56 Z2057 56),(R (zp false [5,23] [46] 0 1 (by decide)) u88 88),(R u56 Z2057 56),(R u56 Z2057 56)⟩,⟨Z2946,(R (zp false [5,24,27] [] 0 0 (by decide)) u92 92),Z2946,Z2946⟩⟩,⟨⟨(R (R Z506 u76 76) u78 78),(R (zp true [13,59] [32] 0 1 (by decide)) u78 78),(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,⟨(R Z1408 u92 92),(R (zp true [13,35,62] [] 0 0 (by decide)) u78 78),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨bk43.2.1.2.2.2.2,(zp false [17,54] [46] 0 1 (by decide)),bk43.2.1.2.2.2.2,bk43.2.1.2.2.2.2⟩,⟨(R Z3102 u92 92),(R (zp false [9,27,63] [] 0 0 (by decide)) u92 92),(R Z3102 u92 92),(R Z3102 u92 92)⟩⟩,⟨⟨Z920,(R (zp true [7,13,37] [] 0 0 (by decide)) u78 78),Z920,Z920⟩,⟨Z1605,(R (zp true [19,31,59] [] 0 0 (by decide)) u32 32),Z1605,Z1605⟩,⟨bk49.1.2.1.1.2.1,(zp false [24,57] [46] 0 1 (by decide)),bk49.1.2.1.1.2.1,bk49.1.2.1.1.2.1⟩,⟨Z3297,(zp false [17,29,63] [] 0 0 (by decide)),Z3297,Z3297⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.1.2,(zb 3 5 (by decide)),(R (zp false [18,27,51] [] 0 0 (by decide)) u92 92),bk65.1.1.2.2.1.2⟩,⟨Z971,(R (zp true [7,31,59] [] 0 0 (by decide)) u32 32),Z971,Z971⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(R (zp true [21,26,59] [] 0 0 (by decide)) u22 22),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,⟨bk49.1.2.2.2.2.2,(zp false [29,30] [40] 1 0 (by decide)),bk49.1.2.2.2.2.2,bk49.1.2.2.2.2.2⟩⟩,⟨⟨bk1.2.2.1.2.1.2,(zb 29 5 (by decide)),(R (zp false [24,27,57] [] 0 0 (by decide)) u92 92),bk1.2.2.1.2.1.2⟩,⟨(R Z1146 u118 118),(R (zp true [11,25,37] [] 0 0 (by decide)) u76 76),(R Z1146 u118 118),(R Z1146 u118 118)⟩,⟨Z1939,(R (zp true [35,37,47] [] 0 0 (by decide)) u112 112),Z1939,Z1939⟩,⟨Z2807,(zp false [3,17,51] [] 0 0 (by decide)),Z2807,Z2807⟩⟩,⟨⟨Z356,(zb 59 5 (by decide)),(R (zp false [39,51,53] [] 0 0 (by decide)) u118 118),Z356⟩,⟨Z1318,(R (zp true [13,19,41] [] 0 0 (by decide)) u78 78),Z1318,Z1318⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(zp false [6,30] [46] 0 1 (by decide)),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,⟨Z2985,(zp false [6,24,57] [] 0 0 (by decide)),Z2985,Z2985⟩⟩,⟨⟨Z589,(zp true [26,37] [32] 0 1 (by decide)),Z589,Z589⟩,⟨(R u93 Z1496 93),(zp true [14,19,62] [] 0 0 (by decide)),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨bk109.1.2.2.2.1,(zp false [18,54] [46] 0 1 (by decide)),bk109.1.2.2.2.1,bk109.1.2.2.2.1⟩,⟨Z3179,(zp false [9,54,63] [] 0 0 (by decide)),Z3179,Z3179⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,(zb 11 2 (by decide)),(R (zp false [20,27,33] [] 0 0 (by decide)) u92 92),bk65.1.2.1.1.2.2⟩,⟨Z994,(R (R (zp true [11,13,35] [] 0 0 (by decide)) u76 76) u78 78),Z994,Z994⟩,⟨Z1779,(zp true [22,26,61] [] 0 0 (by decide)),Z1779,Z1779⟩,⟨bk113.2.1.2.2.1,(zp false [30,39] [40] 1 0 (by decide)),bk113.2.1.2.2.1,bk113.2.1.2.2.1⟩⟩,⟨⟨(R Z268 u22 22),(zb 37 4 (by decide)),(zp false [24,54,57] [] 0 0 (by decide)),(R Z268 u22 22)⟩,⟨Z1165,(R (R (zp true [11,31,38] [] 0 0 (by decide)) u32 32) u76 76),Z1165,Z1165⟩,⟨(R Z1990 u118 118),(zp false [3,9] [40] 1 0 (by decide)),(R Z1990 u118 118),(R Z1990 u118 118)⟩,⟨(R u56 Z2844 56),(R (zp false [3,27,29] [] 0 0 (by decide)) u92 92),(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨Z383,(R (zp true [7,13] [32] 0 1 (by decide)) u78 78),Z383,Z383⟩,⟨Z1343,(R (R (zp true [13,21,62] [] 0 0 (by decide)) u22 22) u78 78),Z1343,Z1343⟩,⟨bk43.1.2.2.2.2.2,(zp false [9,29] [40] 1 0 (by decide)),bk43.1.2.2.2.2.2,bk43.1.2.2.2.2.2⟩,⟨bk43.2.2.2.2.2.1,(zp false [9,18,29] [] 0 0 (by decide)),bk43.2.2.2.2.2.1,bk43.2.2.2.2.2.1⟩⟩,⟨⟨Z767,(R (zp true [38,47] [32] 0 1 (by decide)) u112 112),Z767,Z767⟩,⟨(R u93 Z1517 93),(R (zp true [14,31,35] [] 0 0 (by decide)) u32 32),(R u93 Z1517 93),(R u93 Z1517 93)⟩,⟨bk45.2.2.1.1.2.2,(zp false [20,63] [40] 1 0 (by decide)),bk45.2.2.1.1.2.2,bk45.2.2.1.1.2.2⟩,⟨(R Z3210 u118 118),(R (zp false [17,23,39] [] 0 0 (by decide)) u88 88),(R Z3210 u118 118),(R Z3210 u118 118)⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(zb 18 0 (by decide)),(R (R (zp false [23,27,51] [] 0 0 (by decide)) u88 88) u92 92),bk65.2.1.2.1.1⟩,⟨Z1018,(R (zp true [11,14,38] [] 0 0 (by decide)) u76 76),Z1018,Z1018⟩,⟨Z1847,(R (zp true [25,38,47] [] 0 0 (by decide)) u112 112),Z1847,Z1847⟩,⟨Z2662,(R (zp false [51,53] [46] 0 1 (by decide)) u118 118),Z2662,Z2662⟩⟩,⟨⟨(R Z298 u78 78),(zb 44 1 (by decide)),(R (zp false [27,39,57] [] 0 0 (by decide)) u92 92),(R Z298 u78 78)⟩,⟨(R Z1197 u88 88),(R (R (zp true [11,38,47] [] 0 0 (by decide)) u76 76) u112 112),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2041,(zp false [3,51] [40] 1 0 (by decide)),Z2041,Z2041⟩,⟨(R u56 Z2864 56),(zp false [3,39,63] [] 0 0 (by decide)),(R u56 Z2864 56),(R u56 Z2864 56)⟩⟩,⟨⟨Z455,(R (zp true [11,62] [32] 0 1 (by decide)) u76 76),Z455,Z455⟩,⟨Z1367,(R (R (zp true [13,26,47] [] 0 0 (by decide)) u78 78) u112 112),Z1367,Z1367⟩,⟨bk107.2.1.1.2.1.1,(zp false [17,24] [46] 0 1 (by decide)),bk107.2.1.1.2.1.1,bk107.2.1.1.2.1.1⟩,⟨Z3076,(R (zp false [9,24,27] [] 0 0 (by decide)) u92 92),Z3076,Z3076⟩⟩,⟨⟨(R (R u16 Z798 16) u32 32),(R (zp true [7,11,38] [] 0 0 (by decide)) u76 76),(R (R u16 Z798 16) u32 32),(R (R u16 Z798 16) u32 32)⟩,⟨Z1563,(R (zp true [19,21,41] [] 0 0 (by decide)) u22 22),Z1563,Z1563⟩,⟨(R u45 bk43.2.2.1.1.2.1 45),(R (zp false [24,27] [40] 1 0 (by decide)) u92 92),(R u45 bk43.2.2.1.1.2.1 45),(R u45 bk43.2.2.1.1.2.1 45)⟩,⟨Z3265,(R (zp false [17,27,29] [] 0 0 (by decide)) u92 92),Z3265,Z3265⟩⟩⟩,⟨⟨⟨Z166,(zb 24 1 (by decide)),(R (zp false [23,39,57] [] 0 0 (by decide)) u88 88),Z166⟩,⟨(R u93 Z1070 93),(R (R (R (zp true [11,21,31] [] 0 0 (by decide)) u22 22) u32 32) u76 76),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1879,(R (zp true [31,37,41] [] 0 0 (by decide)) u32 32),Z1879,Z1879⟩,⟨bk49.2.1.2.2.2.2,(R (zp false [3,5,23] [] 0 0 (by decide)) u88 88),bk49.2.1.2.2.2.2,bk49.2.1.2.2.2.2⟩⟩,⟨⟨Z335,(zb 53 5 (by decide)),(R (zp false [29,39,53] [] 0 0 (by decide)) u118 118),Z335⟩,⟨(R u93 Z1287 93),(R (zp true [13,14,25] [] 0 0 (by decide)) u78 78),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u56 Z2063 56),(zp false [5,39] [40] 1 0 (by decide)),(R u56 Z2063 56),(R u56 Z2063 56)⟩,⟨Z2958,(R (zp false [5,27,63] [] 0 0 (by decide)) u92 92),Z2958,Z2958⟩⟩,⟨⟨(R Z510 u78 78),(R (zp true [14,31] [32] 0 1 (by decide)) u32 32),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1415,(R (zp true [13,38,41] [] 0 0 (by decide)) u78 78),Z1415,Z1415⟩,⟨bk43.2.2.1.1.1,(zp false [18,20] [40] 1 0 (by decide)),bk43.2.2.1.1.1,bk43.2.2.1.1.1⟩,⟨bk45.2.2.2.2.1.1,(zp false [9,29,54] [] 0 0 (by decide)),bk45.2.2.2.2.1.1,bk45.2.2.2.2.1.1⟩⟩,⟨⟨Z924,(R (zp true [7,13,59] [] 0 0 (by decide)) u78 78),Z924,Z924⟩,⟨(R u93 Z1610 93),(zp true [19,41,59] [] 0 0 (by decide)),(R u93 Z1610 93),(R u93 Z1610 93)⟩,⟨bk113.1.1.1.2.2.2,(R (zp false [27,29] [46] 0 1 (by decide)) u92 92),bk113.1.1.1.2.2.2,bk113.1.1.1.2.2.2⟩,⟨(R Z3313 u112 112),(zp false [17,51,63] [] 0 0 (by decide)),(R Z3313 u112 112),(R Z3313 u112 112)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.1,(m.conC 1 (by decide)),(R (R (zp false [18,23,27] [] 0 0 (by decide)) u88 88) u92 92),bk1.1.1.2.1.2.1⟩,⟨(R Z932 u81 81),(R (zp true [7,21,22] [] 0 0 (by decide)) u22 22),(R Z932 u81 81),(R Z932 u81 81)⟩,⟨Z1615,(zp true [19,59,62] [] 0 0 (by decide)),Z1615,Z1615⟩,⟨bk113.1.2.1.1.1,(R (zp false [27,39] [46] 0 1 (by decide)) u92 92),bk113.1.2.1.1.1,bk113.1.2.1.1.1⟩⟩,⟨⟨Z179,(zb 26 0 (by decide)),(R (zp false [23,51,63] [] 0 0 (by decide)) u88 88),Z179⟩,⟨(R u93 Z1082 93),(R (R (R (zp true [11,21,47] [] 0 0 (by decide)) u22 22) u76 76) u112 112),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1885,(R (zp true [31,38,62] [] 0 0 (by decide)) u32 32),Z1885,Z1885⟩,⟨bk113.2.1.2.2.2.1,(zp false [3,6,39] [] 0 0 (by decide)),bk113.2.1.2.2.2.1,bk113.2.1.2.2.2.1⟩⟩,⟨⟨Z344,(zb 55 3 (by decide)),(R (zp false [29,53,54] [] 0 0 (by decide)) u118 118),Z344⟩,⟨Z1307,(R (zp true [13,14,41] [] 0 0 (by decide)) u78 78),Z1307,Z1307⟩,⟨Z2076,(zp false [5,63] [40] 1 0 (by decide)),Z2076,Z2076⟩,⟨Z2970,(zp false [5,51,63] [] 0 0 (by decide)),Z2970,Z2970⟩⟩,⟨⟨bk43.1.1.1.2.2.1,(zp true [14,62] [32] 0 1 (by decide)),bk43.1.1.1.2.2.1,bk43.1.1.1.2.2.1⟩,⟨Z1423,(R (zp true [13,41,61] [] 0 0 (by decide)) u78 78),Z1423,Z1423⟩,⟨bk45.1.2.2.2.2.2,(R (zp false [18,27] [46] 0 1 (by decide)) u92 92),bk45.1.2.2.2.2.2,bk45.1.2.2.2.2.2⟩,⟨bk109.2.2.2.2.2.2,(zp false [9,33,57] [] 0 0 (by decide)),bk109.2.2.2.2.2.2,bk109.2.2.2.2.2.2⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.1,(zb 5 5 (by decide)),(R (zp false [18,29,53] [] 0 0 (by decide)) u118 118),bk1.1.2.1.2.2.1⟩,⟨Z982,(R (zp true [7,38,47] [] 0 0 (by decide)) u112 112),Z982,Z982⟩,⟨Z1742,(R (zp true [21,41,59] [] 0 0 (by decide)) u22 22),Z1742,Z1742⟩,⟨bk113.1.2.1.2.2.1,(R (zp false [29,53] [40] 0 0 (by decide)) u118 118),bk113.1.2.1.2.2.1,bk113.1.2.1.2.2.1⟩⟩,⟨⟨bk65.2.2.1.2.1.2,(zb 33 2 (by decide)),(zp false [24,29,63] [] 0 0 (by decide)),bk65.2.2.1.2.1.2⟩,⟨Z1151,(R (zp true [11,25,61] [] 0 0 (by decide)) u76 76),Z1151,Z1151⟩,⟨Z1962,(R (zp true [38,41,47] [] 0 0 (by decide)) u112 112),Z1962,Z1962⟩,⟨Z2831,(zp false [3,18,51] [] 0 0 (by decide)),Z2831,Z2831⟩⟩,⟨⟨(R u16 Z361 16),(zb 61 2 (by decide)),(zp false [39,54,63] [] 0 0 (by decide)),(R u16 Z361 16)⟩,⟨Z1323,(R (R (zp true [13,21,22] [] 0 0 (by decide)) u22 22) u78 78),Z1323,Z1323⟩,⟨Z2177,(zp false [6,54] [46] 0 1 (by decide)),Z2177,Z2177⟩,⟨Z2990,(R (zp false [6,29,53] [] 0 0 (by decide)) u118 118),Z2990,Z2990⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R (zp true [31,47] [32] 0 1 (by decide)) u32 32) u112 112),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1503 93),(zp true [14,22,38] [] 0 0 (by decide)),(R u93 Z1503 93),(R u93 Z1503 93)⟩,⟨bk109.2.1.1.1.2,(R (zp false [20,23] [46] 0 1 (by decide)) u88 88),bk109.2.1.1.1.2,bk109.2.1.1.1.2⟩,⟨Z3185,(zp false [17,18,29] [] 0 0 (by decide)),Z3185,Z3185⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.2,(zb 14 1 (by decide)),(zp false [20,51,63] [] 0 0 (by decide)),bk65.1.2.2.1.2.2⟩,⟨Z999,(R (R (zp true [11,13,59] [] 0 0 (by decide)) u76 76) u78 78),Z999,Z999⟩,⟨bk43.1.1.2.1.2.2,(R (zp true [22,31,62] [] 0 0 (by decide)) u32 32),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,⟨bk113.2.1.1.1.2.2,(R (zp false [33,53] [40] 1 0 (by decide)) u118 118),bk113.2.1.1.1.2.2,bk113.2.1.1.1.2.2⟩⟩,⟨⟨(R Z273 u22 22),(zb 38 4 (by decide)),(R (R (zp false [27,29,53] [] 0 0 (by decide)) u92 92) u118 118),(R Z273 u22 22)⟩,⟨Z1185,(R (R (zp true [11,31,62] [] 0 0 (by decide)) u32 32) u76 76),Z1185,Z1185⟩,⟨(R Z1995 u118 118),(R (zp false [3,23] [40] 1 0 (by decide)) u88 88),(R Z1995 u118 118),(R Z1995 u118 118)⟩,⟨(R u56 Z2850 56),(zp false [3,29,39] [] 0 0 (by decide)),(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨(R (R Z403 u80 80) u88 88),(R (zp true [11,22] [32] 0 1 (by decide)) u76 76),(R (R Z403 u80 80) u88 88),(R (R Z403 u80 80) u88 88)⟩,⟨(R Z1354 u92 92),(R (zp true [13,22,41] [] 0 0 (by decide)) u78 78),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨bk43.1.2.1.2.2.1,(zp false [9,51] [46] 0 1 (by decide)),bk43.1.2.1.2.2.1,bk43.1.2.1.2.2.1⟩,⟨bk107.2.2.2.1.1,(zp false [9,20,29] [] 0 0 (by decide)),bk107.2.2.2.1.1,bk107.2.2.2.1.1⟩⟩,⟨⟨Z776,(R (zp true [47,62] [32] 0 1 (by decide)) u112 112),Z776,Z776⟩,⟨(R (R (R Z1541 u22 22) u29 29) u32 32),(R (zp true [14,31,61] [] 0 0 (by decide)) u32 32),(R (R (R Z1541 u22 22) u29 29) u32 32),(R (R (R Z1541 u22 22) u29 29) u32 32)⟩,⟨bk45.2.1.2.1.2.1,(R (zp false [23,29] [40] 1 0 (by decide)) u88 88),bk45.2.1.2.1.2.1,bk45.2.1.2.1.2.1⟩,⟨Z3236,(R (zp false [17,23,63] [] 0 0 (by decide)) u88 88),Z3236,Z3236⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(zb 20 1 (by decide)),(R (zp false [23,29,33] [] 0 0 (by decide)) u88 88),bk65.2.1.1.1.2.1⟩,⟨(R (R Z1037 u88 88) u92 92),(R (zp true [11,14,62] [] 0 0 (by decide)) u76 76),(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨Z1857,(R (zp true [25,47,62] [] 0 0 (by decide)) u112 112),Z1857,Z1857⟩,⟨Z2670,(zp false [51,63] [46] 0 1 (by decide)),Z2670,Z2670⟩⟩,⟨⟨Z322,(zb 47 2 (by decide)),(R (R (zp false [27,53,54] [] 0 0 (by decide)) u92 92) u118 118),Z322⟩,⟨(R u56 Z1220 56),(R (zp true [11,41,61] [] 0 0 (by decide)) u76 76),(R u56 Z1220 56),(R u56 Z1220 56)⟩,⟨Z2048,(zp false [3,54] [46] 0 1 (by decide)),Z2048,Z2048⟩,⟨bk49.2.2.2.2.1,(zp false [5,9,24] [] 0 0 (by decide)),bk49.2.2.2.2.1,bk49.2.2.2.2.1⟩⟩,⟨⟨Z475,(R (zp true [13,26] [32] 0 1 (by decide)) u78 78),Z475,Z475⟩,⟨Z1385,(R (R (zp true [13,31,41] [] 0 0 (by decide)) u32 32) u78 78),Z1385,Z1385⟩,⟨(R u107 Z2241 107),(zp false [17,30] [40] 1 0 (by decide)),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3083,(zp false [9,24,63] [] 0 0 (by decide)),Z3083,Z3083⟩⟩,⟨⟨(R u49 bk1.2.1.1.1.1 49),(R (zp true [7,11,62] [] 0 0 (by decide)) u76 76),(R u49 bk1.2.1.1.1.1 49),(R u49 bk1.2.1.1.1.1 49)⟩,⟨Z1592,(R (zp true [19,25,47] [] 0 0 (by decide)) u112 112),Z1592,Z1592⟩,⟨bk49.1.1.1.1.2.2,(zp false [24,39] [40] 1 0 (by decide)),bk49.1.1.1.1.2.2,bk49.1.1.1.1.2.2⟩,⟨(R u56 Z3272 56),(R (zp false [17,27,57] [] 0 0 (by decide)) u92 92),(R u56 Z3272 56),(R u56 Z3272 56)⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.1,(m.conC 5 (by decide)),(R (R (zp false [18,23,53] [] 0 0 (by decide)) u88 88) u118 118),bk65.1.1.1.2.1⟩,⟨Z941,(R (zp true [7,21,37] [] 0 0 (by decide)) u22 22),Z941,Z941⟩,⟨Z1623,(R (R (zp true [21,22,31] [] 0 0 (by decide)) u22 22) u32 32),Z1623,Z1623⟩,⟨Z2522,(R (R (zp false [27,53] [46] 0 1 (by decide)) u92 92) u118 118),Z2522,Z2522⟩⟩,⟨⟨(R Z188 u76 76),(zb 27 1 (by decide)),(R (zp false [23,54,63] [] 0 0 (by decide)) u88 88),(R Z188 u76 76)⟩,⟨Z1127,(R (R (zp true [11,22,31] [] 0 0 (by decide)) u32 32) u76 76),Z1127,Z1127⟩,⟨Z1889,(R (R (zp true [31,47,59] [] 0 0 (by decide)) u32 32) u112 112),Z1889,Z1889⟩,⟨(R Z2759 u22 22),(zp false [3,9,39] [] 0 0 (by decide)),(R Z2759 u22 22),(R Z2759 u22 22)⟩⟩,⟨⟨Z349,(m.conC 2 (by decide)),(zp false [29,57,63] [] 0 0 (by decide)),Z349⟩,⟨Z1311,(R (zp true [13,14,62] [] 0 0 (by decide)) u78 78),Z1311,Z1311⟩,⟨(R (R Z2096 u112 112) u120 120),(zp false [6,20] [40] 1 0 (by decide)),(R (R Z2096 u112 112) u120 120),(R (R Z2096 u112 112) u120 120)⟩,⟨Z2975,(zp false [6,18,29] [] 0 0 (by decide)),Z2975,Z2975⟩⟩,⟨⟨bk107.1.1.1.2.2.1,(zp true [22,26] [32] 0 1 (by decide)),bk107.1.1.1.2.2.1,bk107.1.1.1.2.2.1⟩,⟨Z1433,(R (R (zp true [13,47,62] [] 0 0 (by decide)) u78 78) u112 112),Z1433,Z1433⟩,⟨bk45.1.2.2.1.1,(zp false [18,33] [40] 1 0 (by decide)),bk45.1.2.2.1.1,bk45.1.2.2.1.1⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (zp false [9,51,53] [] 0 0 (by decide)) u118 118),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.2,(zb 6 4 (by decide)),(R (zp false [18,39,53] [] 0 0 (by decide)) u118 118),bk1.1.2.1.2.2.2⟩,⟨(R Z986 u81 81),(R (R (zp true [11,13,14] [] 0 0 (by decide)) u76 76) u78 78),(R Z986 u81 81),(R Z986 u81 81)⟩,⟨Z1768,(R (zp true [21,59,61] [] 0 0 (by decide)) u22 22),Z1768,Z1768⟩,⟨(R Z2574 u118 118),(zp false [29,54] [40] 1 0 (by decide)),(R Z2574 u118 118),(R Z2574 u118 118)⟩⟩,⟨⟨bk65.2.2.1.2.2.2,(zb 35 0 (by decide)),(zp false [24,39,57] [] 0 0 (by decide)),bk65.2.2.1.2.2.2⟩,⟨Z1155,(R (zp true [11,26,41] [] 0 0 (by decide)) u76 76),Z1155,Z1155⟩,⟨Z1969,(R (zp true [47,59,62] [] 0 0 (by decide)) u112 112),Z1969,Z1969⟩,⟨(R Z2836 u120 120),(R (R (zp false [3,23,27] [] 0 0 (by decide)) u88 88) u92 92),(R Z2836 u120 120),(R Z2836 u120 120)⟩⟩,⟨⟨Z366,(m.conC 6 (by decide)),(zp false [51,54,63] [] 0 0 (by decide)),Z366⟩,⟨Z1327,(R (R (zp true [13,21,35] [] 0 0 (by decide)) u22 22) u78 78),Z1327,Z1327⟩,⟨Z2200,(zp false [9,18] [46] 0 1 (by decide)),Z2200,Z2200⟩,⟨Z2994,(R (zp false [9,17,27] [] 0 0 (by decide)) u92 92),Z2994,Z2994⟩⟩,⟨⟨(R u16 Z683 16),(zp true [35,38] [32] 0 1 (by decide)),(R u16 Z683 16),(R u16 Z683 16)⟩,⟨(R u93 Z1507 93),(R (zp true [14,25,31] [] 0 0 (by decide)) u32 32),(R u93 Z1507 93),(R u93 Z1507 93)⟩,⟨bk109.1.2.1.2.1,(zp false [20,29] [40] 1 0 (by decide)),bk109.1.2.1.2.1,bk109.1.2.1.2.1⟩,⟨Z3200,(zp false [17,18,57] [] 0 0 (by decide)),Z3200,Z3200⟩⟩⟩,⟨⟨⟨Z88,(zb 15 3 (by decide)),(R (zp false [23,24,51] [] 0 0 (by decide)) u88 88),Z88⟩,⟨Z1003,(R (R (zp true [11,14,21] [] 0 0 (by decide)) u22 22) u76 76),Z1003,Z1003⟩,⟨bk107.1.1.2.2.2.2,(R (zp true [22,47,62] [] 0 0 (by decide)) u112 112),bk107.1.1.2.2.2.2,bk107.1.1.2.2.2.2⟩,⟨Z2628,(zp false [33,63] [40] 1 0 (by decide)),Z2628,Z2628⟩⟩,⟨⟨Z285,(zb 41 3 (by decide)),(R (zp false [27,30,54] [] 0 0 (by decide)) u92 92),Z285⟩,⟨Z1189,(R (zp true [11,35,59] [] 0 0 (by decide)) u76 76),Z1189,Z1189⟩,⟨Z2018,(R (zp false [3,27] [46] 0 1 (by decide)) u92 92),Z2018,Z2018⟩,⟨(R u56 Z2854 56),(zp false [3,29,63] [] 0 0 (by decide)),(R u56 Z2854 56),(R u56 Z2854 56)⟩⟩,⟨⟨bk1.2.2.2.2.1.2,(R (zp true [11,35] [32] 0 1 (by decide)) u76 76),bk1.2.2.2.2.1.2,bk1.2.2.2.2.1.2⟩,⟨(R Z1359 u92 92),(R (zp true [13,25,26] [] 0 0 (by decide)) u78 78),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨bk107.1.2.2.2.1.2,(zp false [9,57] [40] 1 0 (by decide)),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩,⟨bk107.2.2.1.2.2.1,(R (zp false [9,23,29] [] 0 0 (by decide)) u88 88),bk107.2.2.1.2.2.1,bk107.2.2.1.2.2.1⟩⟩,⟨⟨(R u16 Z782 16),(R (R (zp true [7,11,21] [] 0 0 (by decide)) u22 22) u76 76),(R u16 Z782 16),(R u16 Z782 16)⟩,⟨(R u93 Z1549 93),(R (zp true [14,41,47] [] 0 0 (by decide)) u112 112),(R u93 Z1549 93),(R u93 Z1549 93)⟩,⟨bk109.2.1.2.2.2.1,(R (zp false [23,51] [46] 0 1 (by decide)) u88 88),bk109.2.1.2.2.2.1,bk109.2.1.2.2.2.1⟩,⟨Z3246,(zp false [17,24,33] [] 0 0 (by decide)),Z3246,Z3246⟩⟩⟩,⟨⟨⟨Z157,(zb 20 5 (by decide)),(R (zp false [23,29,54] [] 0 0 (by decide)) u88 88),Z157⟩,⟨(R (R Z1041 u88 88) u92 92),(R (zp true [11,19,37] [] 0 0 (by decide)) u76 76),(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,⟨Z1866,(R (zp true [26,41,47] [] 0 0 (by decide)) u112 112),Z1866,Z1866⟩,⟨(R Z2677 u120 120),(R (zp false [53,57] [46] 0 1 (by decide)) u118 118),(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨Z328,(zb 48 0 (by decide)),(R (zp false [27,57,63] [] 0 0 (by decide)) u92 92),Z328⟩,⟨(R Z1276 u29 29),(R (R (zp true [11,47,62] [] 0 0 (by decide)) u76 76) u112 112),(R Z1276 u29 29),(R Z1276 u29 29)⟩,⟨(R u56 Z2052 56),(zp false [5,9] [40] 1 0 (by decide)),(R u56 Z2052 56),(R u56 Z2052 56)⟩,⟨bk113.2.2.2.2.1.2,(zp false [5,17,57] [] 0 0 (by decide)),bk113.2.2.2.2.1.2,bk113.2.2.2.2.1.2⟩⟩,⟨⟨Z485,(R (zp true [13,38] [32] 0 1 (by decide)) u78 78),Z485,Z485⟩,⟨Z1403,(R (R (zp true [13,31,62] [] 0 0 (by decide)) u32 32) u78 78),Z1403,Z1403⟩,⟨bk43.2.1.2.2.1.1,(R (zp false [17,53] [40] 1 0 (by decide)) u118 118),bk43.2.1.2.2.1.1,bk43.2.1.2.2.1.1⟩,⟨Z3099,(R (zp false [9,27,51] [] 0 0 (by decide)) u92 92),Z3099,Z3099⟩⟩,⟨⟨(R Z906 u22 22),(R (zp true [7,13,22] [] 0 0 (by decide)) u78 78),(R Z906 u22 22),(R Z906 u22 22)⟩,⟨(R u93 Z1602 93),(R (zp true [19,31,37] [] 0 0 (by decide)) u32 32),(R u93 Z1602 93),(R u93 Z1602 93)⟩,⟨bk49.1.1.2.1.2.2,(zp false [24,54] [40] 1 0 (by decide)),bk49.1.1.2.1.2.2,bk49.1.1.2.1.2.2⟩,⟨(R u56 Z3281 56),(R (zp false [17,29,53] [] 0 0 (by decide)) u118 118),(R u56 Z3281 56),(R u56 Z3281 56)⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(zb 3 1 (by decide)),(zp false [18,24,57] [] 0 0 (by decide)),bk65.1.1.2.1.2.2⟩,⟨Z960,(zp true [7,25,61] [] 0 0 (by decide)),Z960,Z960⟩,⟨(R (R Z1675 u80 80) u88 88),(R (zp true [21,25,37] [] 0 0 (by decide)) u22 22),(R (R Z1675 u80 80) u88 88),(R (R Z1675 u80 80) u88 88)⟩,⟨bk49.1.2.2.2.1,(R (zp false [27,57] [46] 0 1 (by decide)) u92 92),bk49.1.2.2.2.1,bk49.1.2.2.2.1⟩⟩,⟨⟨(R Z192 u76 76),(zb 29 2 (by decide)),(R (zp false [24,27,51] [] 0 0 (by decide)) u92 92),(R Z192 u76 76)⟩,⟨(R (R Z1143 u88 88) u118 118),(R (zp true [11,25,26] [] 0 0 (by decide)) u76 76),(R (R Z1143 u88 88) u118 118),(R (R Z1143 u88 88) u118 118)⟩,⟨bk109.1.1.2.2.1,(R (zp true [31,59,62] [] 0 0 (by decide)) u32 32),bk109.1.1.2.2.1,bk109.1.1.2.2.1⟩,⟨(R u56 Z2795 56),(zp false [3,17,24] [] 0 0 (by decide)),(R u56 Z2795 56),(R u56 Z2795 56)⟩⟩,⟨⟨Z353,(m.conC 8 (by decide)),(zp false [33,39,63] [] 0 0 (by decide)),Z353⟩,⟨Z1315,(R (R (zp true [13,19,31] [] 0 0 (by decide)) u32 32) u78 78),Z1315,Z1315⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(R (zp false [6,27] [46] 0 1 (by decide)) u92 92),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,⟨Z2982,(R (zp false [6,23,39] [] 0 0 (by decide)) u88 88),Z2982,Z2982⟩⟩,⟨⟨(R u16 Z577 16),(zp true [25,41] [32] 0 1 (by decide)),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨(R u93 Z1493 93),(zp true [14,19,26] [] 0 0 (by decide)),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2312 45),(R (zp false [18,53] [40] 1 0 (by decide)) u118 118),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3173,(R (zp false [9,53,54] [] 0 0 (by decide)) u118 118),Z3173,Z3173⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(zb 9 3 (by decide)),(R (zp false [20,23,63] [] 0 0 (by decide)) u88 88),bk1.1.2.1.1.2.1⟩,⟨Z991,(R (R (zp true [11,13,25] [] 0 0 (by decide)) u76 76) u78 78),Z991,Z991⟩,⟨Z1774,(R (zp true [22,25,47] [] 0 0 (by decide)) u112 112),Z1774,Z1774⟩,⟨bk49.2.1.1.2.2.1,(zp false [29,63] [40] 1 0 (by decide)),bk49.2.1.1.2.2.1,bk49.2.1.1.2.2.1⟩⟩,⟨⟨Z244,(zb 37 1 (by decide)),(zp false [24,51,63] [] 0 0 (by decide)),Z244⟩,⟨Z1160,(R (zp true [11,26,62] [] 0 0 (by decide)) u76 76),Z1160,Z1160⟩,⟨Z1980,(zp false [3,5] [46] 0 1 (by decide)),Z1980,Z1980⟩,⟨(R u56 Z2841 56),(R (zp false [3,24,27] [] 0 0 (by decide)) u92 92),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨Z372,(zb 62 4 (by decide)),(zp false [54,57,63] [] 0 0 (by decide)),Z372⟩,⟨Z1340,(R (R (R (zp true [13,21,47] [] 0 0 (by decide)) u22 22) u78 78) u112 112),Z1340,Z1340⟩,⟨Z2204,(zp false [9,24] [40] 1 0 (by decide)),Z2204,Z2204⟩,⟨Z2998,(zp false [9,17,63] [] 0 0 (by decide)),Z2998,Z2998⟩⟩,⟨⟨Z724,(zp true [37,38] [32] 0 1 (by decide)),Z724,Z724⟩,⟨(R u93 Z1514 93),(zp true [14,26,38] [] 0 0 (by decide)),(R u93 Z1514 93),(R u93 Z1514 93)⟩,⟨Z2329,(zp false [20,51] [40] 1 0 (by decide)),Z2329,Z2329⟩,⟨Z3207,(R (zp false [17,23,24] [] 0 0 (by decide)) u88 88),Z3207,Z3207⟩⟩⟩,⟨⟨⟨bk1.2.1.1.1.2.2,(zb 17 3 (by decide)),(R (zp false [23,24,63] [] 0 0 (by decide)) u88 88),bk1.2.1.1.1.2.2⟩,⟨Z1007,(R (R (zp true [11,14,31] [] 0 0 (by decide)) u32 32) u76 76),Z1007,Z1007⟩,⟨Z1837,(R (R (zp true [25,31,47] [] 0 0 (by decide)) u32 32) u112 112),Z1837,Z1837⟩,⟨(R u56 Z2646 56),(zp false [39,54] [46] 0 1 (by decide)),(R u56 Z2646 56),(R u56 Z2646 56)⟩⟩,⟨⟨(R Z294 u78 78),(zb 42 2 (by decide)),(R (zp false [27,39,51] [] 0 0 (by decide)) u92 92),(R Z294 u78 78)⟩,⟨Z1193,(R (R (zp true [11,37,47] [] 0 0 (by decide)) u76 76) u112 112),Z1193,Z1193⟩,⟨Z2026,(zp false [3,33] [40] 1 0 (by decide)),Z2026,Z2026⟩,⟨(R u56 Z2859 56),(R (zp false [3,39,53] [] 0 0 (by decide)) u118 118),(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨bk65.2.2.2.1.2.2,(R (R (zp true [11,47] [32] 0 1 (by decide)) u76 76) u112 112),bk65.2.2.2.1.2.2,bk65.2.2.2.1.2.2⟩,⟨Z1364,(R (zp true [13,25,61] [] 0 0 (by decide)) u78 78),Z1364,Z1364⟩,⟨bk107.1.2.2.1.2.2,(zp false [17,20] [40] 1 0 (by decide)),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩,⟨Z3073,(R (zp false [9,23,54] [] 0 0 (by decide)) u88 88),Z3073,Z3073⟩⟩,⟨⟨(R u16 Z790 16),(R (R (zp true [7,11,31] [] 0 0 (by decide)) u32 32) u76 76),(R u16 Z790 16),(R u16 Z790 16)⟩,⟨Z1556,(zp true [14,59,61] [] 0 0 (by decide)),Z1556,Z1556⟩,⟨(R u45 bk43.2.2.1.2.1.2 45),(R (zp false [23,57] [40] 1 0 (by decide)) u88 88),(R u45 bk43.2.2.1.2.1.2 45),(R u45 bk43.2.2.1.2.1.2 45)⟩,⟨Z3262,(zp false [17,24,54] [] 0 0 (by decide)),Z3262,Z3262⟩⟩⟩,⟨⟨⟨Z163,(zb 23 2 (by decide)),(R (zp false [23,39,51] [] 0 0 (by decide)) u88 88),Z163⟩,⟨(R Z1065 u22 22),(R (R (zp true [11,21,22] [] 0 0 (by decide)) u22 22) u76 76),(R Z1065 u22 22),(R Z1065 u22 22)⟩,⟨Z1875,(R (zp true [31,35,38] [] 0 0 (by decide)) u32 32),Z1875,Z1875⟩,⟨Z2681,(zp false [54,63] [46] 0 1 (by decide)),Z2681,Z2681⟩⟩,⟨⟨Z332,(zb 53 0 (by decide)),(R (zp false [29,33,53] [] 0 0 (by decide)) u118 118),Z332⟩,⟨(R u93 Z1281 93),(R (zp true [13,14,19] [] 0 0 (by decide)) u78 78),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u56 Z2059 56),(R (zp false [5,27] [40] 1 0 (by decide)) u92 92),(R u56 Z2059 56),(R u56 Z2059 56)⟩,⟨Z2947,(zp false [5,24,57] [] 0 0 (by decide)),Z2947,Z2947⟩⟩,⟨⟨(R (R Z507 u76 76) u78 78),(R (zp true [13,61] [32] 0 1 (by decide)) u78 78),(R (R Z507 u76 76) u78 78),(R (R Z507 u76 76) u78 78)⟩,⟨(R Z1409 u92 92),(R (zp true [13,37,41] [] 0 0 (by decide)) u78 78),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨bk43.2.1.2.2.1.2,(zp false [17,57] [40] 1 0 (by decide)),bk43.2.1.2.2.1.2,bk43.2.1.2.2.1.2⟩,⟨(R Z3103 u92 92),(zp false [9,29,30] [] 0 0 (by decide)),(R Z3103 u92 92),(R Z3103 u92 92)⟩⟩,⟨⟨Z921,(R (zp true [7,13,38] [] 0 0 (by decide)) u78 78),Z921,Z921⟩,⟨Z1606,(R (zp true [19,31,61] [] 0 0 (by decide)) u32 32),Z1606,Z1606⟩,⟨(R u49 Z2505 49),(zp false [24,63] [40] 1 0 (by decide)),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3303,(zp false [17,30,63] [] 0 0 (by decide)),Z3303,Z3303⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.2.1.1.1,(zb 5 0 (by decide)),(R (zp false [18,27,54] [] 0 0 (by decide)) u92 92),bk65.1.2.1.1.1⟩,⟨Z972,(R (zp true [7,31,61] [] 0 0 (by decide)) u32 32),Z972,Z972⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(R (R (R (zp true [21,31,47] [] 0 0 (by decide)) u22 22) u32 32) u112 112),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,⟨bk49.1.2.2.2.2.1,(zp false [29,33] [40] 1 0 (by decide)),bk49.1.2.2.2.2.1,bk49.1.2.2.2.2.1⟩⟩,⟨⟨bk1.2.2.1.1.2.2,(m.conC 5 (by decide)),(R (zp false [24,27,63] [] 0 0 (by decide)) u92 92),bk1.2.2.1.1.2.2⟩,⟨(R (R Z1147 u88 88) u118 118),(R (zp true [11,25,38] [] 0 0 (by decide)) u76 76),(R (R Z1147 u88 88) u118 118),(R (R Z1147 u88 88) u118 118)⟩,⟨Z1943,(R (zp true [35,38,47] [] 0 0 (by decide)) u112 112),Z1943,Z1943⟩,⟨Z2827,(R (zp false [3,18,23] [] 0 0 (by decide)) u88 88),Z2827,Z2827⟩⟩,⟨⟨Z357,(m.conC 0 (by decide)),(zp false [39,51,54] [] 0 0 (by decide)),Z357⟩,⟨Z1319,(R (R (zp true [13,19,47] [] 0 0 (by decide)) u78 78) u112 112),Z1319,Z1319⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(zp false [6,51] [46] 0 1 (by decide)),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,⟨Z2986,(R (zp false [6,27,29] [] 0 0 (by decide)) u92 92),Z2986,Z2986⟩⟩,⟨⟨bk45.1.1.1.1.1,(R (zp true [26,47] [32] 0 1 (by decide)) u112 112),bk45.1.1.1.1.1,bk45.1.1.1.1.1⟩,⟨(R u93 Z1497 93),(R (R (zp true [14,21,47] [] 0 0 (by decide)) u22 22) u112 112),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨bk109.2.1.1.1.1,(zp false [18,57] [40] 1 0 (by decide)),bk109.2.1.1.1.1,bk109.2.1.1.1.1⟩,⟨Z3180,(zp false [9,57,63] [] 0 0 (by decide)),Z3180,Z3180⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(zb 11 5 (by decide)),(R (zp false [20,27,57] [] 0 0 (by decide)) u92 92),bk65.1.2.1.2.1.1⟩,⟨Z995,(R (R (zp true [11,13,37] [] 0 0 (by decide)) u76 76) u78 78),Z995,Z995⟩,⟨Z1780,(R (zp true [22,31,38] [] 0 0 (by decide)) u32 32),Z1780,Z1780⟩,⟨bk113.2.1.2.1.2.1,(R (zp false [30,53] [40] 1 0 (by decide)) u118 118),bk113.2.1.2.1.2.1,bk113.2.1.2.1.2.1⟩⟩,⟨⟨Z269,(zb 38 0 (by decide)),(zp false [24,57,63] [] 0 0 (by decide)),Z269⟩,⟨Z1166,(R (R (zp true [11,31,41] [] 0 0 (by decide)) u32 32) u76 76),Z1166,Z1166⟩,⟨Z1991,(zp false [3,17] [46] 0 1 (by decide)),Z1991,Z1991⟩,⟨(R u56 Z2845 56),(R (zp false [3,27,39] [] 0 0 (by decide)) u92 92),(R u56 Z2845 56),(R u56 Z2845 56)⟩⟩,⟨⟨Z386,(zp true [7,25] [16] 0 0 (by decide)),Z386,Z386⟩,⟨Z1350,(R (zp true [13,22,26] [] 0 0 (by decide)) u78 78),Z1350,Z1350⟩,⟨bk43.1.2.2.2.1.2,(zp false [9,30] [40] 1 0 (by decide)),bk43.1.2.2.2.1.2,bk43.1.2.2.2.1.2⟩,⟨bk107.2.2.2.2.1.1,(zp false [9,18,39] [] 0 0 (by decide)),bk107.2.2.2.2.1.1,bk107.2.2.2.2.1.1⟩⟩,⟨⟨(R Z772 u80 80),(R (zp true [41,47] [32] 0 1 (by decide)) u112 112),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u93 Z1518 93),(R (zp true [14,31,37] [] 0 0 (by decide)) u32 32),(R u93 Z1518 93),(R u93 Z1518 93)⟩,⟨bk45.2.1.2.2.2.2,(R (zp false [23,24] [40] 1 0 (by decide)) u88 88),bk45.2.1.2.2.2.2,bk45.2.1.2.2.2.2⟩,⟨Z3211,(R (zp false [17,23,51] [] 0 0 (by decide)) u88 88),Z3211,Z3211⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.1,(zb 18 1 (by decide)),(R (R (R (zp false [23,27,53] [] 0 0 (by decide)) u88 88) u92 92) u118 118),bk65.2.1.2.1.2.1⟩,⟨Z1019,(R (zp true [11,14,41] [] 0 0 (by decide)) u76 76),Z1019,Z1019⟩,⟨Z1849,(R (zp true [25,41,47] [] 0 0 (by decide)) u112 112),Z1849,Z1849⟩,⟨Z2663,(zp false [51,54] [40] 1 0 (by decide)),Z2663,Z2663⟩⟩,⟨⟨(R Z299 u78 78),(zb 44 4 (by decide)),(R (zp false [27,39,63] [] 0 0 (by decide)) u92 92),(R Z299 u78 78)⟩,⟨(R Z1198 u88 88),(R (zp true [11,38,59] [] 0 0 (by decide)) u76 76),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2043,(zp false [3,51] [46] 0 1 (by decide)),Z2043,Z2043⟩,⟨(R u56 Z2865 56),(zp false [3,51,63] [] 0 0 (by decide)),(R u56 Z2865 56),(R u56 Z2865 56)⟩⟩,⟨⟨Z459,(R (zp true [13,14] [32] 0 1 (by decide)) u78 78),Z459,Z459⟩,⟨Z1374,(R (zp true [13,26,62] [] 0 0 (by decide)) u78 78),Z1374,Z1374⟩,⟨bk107.2.1.1.1.2.1,(R (zp false [17,27] [40] 1 0 (by decide)) u92 92),bk107.2.1.1.1.2.1,bk107.2.1.1.1.2.1⟩,⟨Z3077,(zp false [9,24,29] [] 0 0 (by decide)),Z3077,Z3077⟩⟩,⟨⟨(R (R u16 Z802 16) u32 32),(R (zp true [7,11,41] [] 0 0 (by decide)) u76 76),(R (R u16 Z802 16) u32 32),(R (R u16 Z802 16) u32 32)⟩,⟨Z1572,(R (R (zp true [19,21,47] [] 0 0 (by decide)) u22 22) u112 112),Z1572,Z1572⟩,⟨(R u109 bk107.2.2.1.1.2.2 109),(R (zp false [24,27] [46] 0 1 (by decide)) u92 92),(R u109 bk107.2.2.1.1.2.2 109),(R u109 bk107.2.2.1.1.2.2 109)⟩,⟨(R u56 Z3266 56),(R (zp false [17,27,39] [] 0 0 (by decide)) u92 92),(R u56 Z3266 56),(R u56 Z3266 56)⟩⟩⟩,⟨⟨⟨Z167,(zb 24 2 (by decide)),(R (zp false [23,39,63] [] 0 0 (by decide)) u88 88),Z167⟩,⟨Z1071,(R (R (zp true [11,21,35] [] 0 0 (by decide)) u22 22) u76 76),Z1071,Z1071⟩,⟨Z1880,(R (R (zp true [31,37,47] [] 0 0 (by decide)) u32 32) u112 112),Z1880,Z1880⟩,⟨bk49.2.2.1.2.1,(zp false [3,5,29] [] 0 0 (by decide)),bk49.2.2.1.2.1,bk49.2.2.1.2.1⟩⟩,⟨⟨Z336,(m.conC 3 (by decide)),(zp false [29,39,54] [] 0 0 (by decide)),Z336⟩,⟨(R u93 Z1292 93),(R (zp true [13,14,26] [] 0 0 (by decide)) u78 78),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u56 Z2065 56),(zp false [5,51] [40] 1 0 (by decide)),(R u56 Z2065 56),(R u56 Z2065 56)⟩,⟨Z2959,(R (zp false [5,29,53] [] 0 0 (by decide)) u118 118),Z2959,Z2959⟩⟩,⟨⟨(R (R Z511 u76 76) u78 78),(zp true [14,37] [32] 0 1 (by decide)),(R (R Z511 u76 76) u78 78),(R (R Z511 u76 76) u78 78)⟩,⟨Z1416,(R (R (zp true [13,38,47] [] 0 0 (by decide)) u78 78) u112 112),Z1416,Z1416⟩,⟨bk107.2.1.2.1.2.1,(R (zp false [18,23] [40] 1 0 (by decide)) u88 88),bk107.2.1.2.1.2.1,bk107.2.1.2.1.2.1⟩,⟨bk109.2.2.2.1.2.2,(zp false [9,29,57] [] 0 0 (by decide)),bk109.2.2.2.1.2.2,bk109.2.2.2.1.2.2⟩⟩,⟨⟨Z926,(R (zp true [7,13,62] [] 0 0 (by decide)) u78 78),Z926,Z926⟩,⟨(R u93 Z1611 93),(R (zp true [19,47,59] [] 0 0 (by decide)) u112 112),(R u93 Z1611 93),(R u93 Z1611 93)⟩,⟨bk113.1.1.1.1.2.2,(R (zp false [27,30] [40] 1 0 (by decide)) u92 92),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩,⟨(R (R Z3314 u112 112) u120 120),(R (zp false [17,53,57] [] 0 0 (by decide)) u118 118),(R (R Z3314 u112 112) u120 120),(R (R Z3314 u112 112) u120 120)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.2,(zb 0 2 (by decide)),(R (zp false [18,23,29] [] 0 0 (by decide)) u88 88),bk1.1.1.2.1.2.2⟩,⟨(R Z933 u81 81),(R (zp true [7,21,25] [] 0 0 (by decide)) u22 22),(R Z933 u81 81),(R Z933 u81 81)⟩,⟨Z1616,(zp true [19,61,62] [] 0 0 (by decide)),Z1616,Z1616⟩,⟨bk113.1.1.2.2.2.2,(R (zp false [27,51] [40] 1 0 (by decide)) u92 92),bk113.1.1.2.2.2.2,bk113.1.1.2.2.2.2⟩⟩,⟨⟨Z180,(zb 26 2 (by decide)),(R (R (zp false [23,53,54] [] 0 0 (by decide)) u88 88) u118 118),Z180⟩,⟨(R u93 Z1083 93),(R (R (zp true [11,21,61] [] 0 0 (by decide)) u22 22) u76 76),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1886,(R (R (zp true [31,41,47] [] 0 0 (by decide)) u32 32) u112 112),Z1886,Z1886⟩,⟨(R Z2731 u118 118),(zp false [3,9,20] [] 0 0 (by decide)),(R Z2731 u118 118),(R Z2731 u118 118)⟩⟩,⟨⟨Z346,(m.conC 9 (by decide)),(R (zp false [29,53,57] [] 0 0 (by decide)) u118 118),Z346⟩,⟨Z1308,(R (R (zp true [13,14,47] [] 0 0 (by decide)) u78 78) u112 112),Z1308,Z1308⟩,⟨Z2079,(zp false [6,9] [40] 1 0 (by decide)),Z2079,Z2079⟩,⟨Z2971,(R (zp false [5,53,63] [] 0 0 (by decide)) u118 118),Z2971,Z2971⟩⟩,⟨⟨bk107.1.1.2.1.1,(R (zp true [19,31] [32] 0 1 (by decide)) u32 32),bk107.1.1.2.1.1,bk107.1.1.2.1.1⟩,⟨Z1427,(R (zp true [13,41,62] [] 0 0 (by decide)) u78 78),Z1427,Z1427⟩,⟨bk45.1.2.2.2.1,(zp false [18,29] [40] 1 0 (by decide)),bk45.1.2.2.2.1,bk45.1.2.2.2.1⟩,⟨bk109.2.2.2.2.2.1,(zp false [9,39,51] [] 0 0 (by decide)),bk109.2.2.2.2.2.1,bk109.2.2.2.2.2.1⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.2,(zb 6 0 (by decide)),(zp false [18,29,54] [] 0 0 (by decide)),bk1.1.2.1.1.2.2⟩,⟨(R Z983 u81 81),(R (zp true [7,41,47] [] 0 0 (by decide)) u112 112),(R Z983 u81 81),(R Z983 u81 81)⟩,⟨Z1754,(R (R (zp true [21,47,59] [] 0 0 (by decide)) u22 22) u112 112),Z1754,Z1754⟩,⟨bk113.2.1.1.1.1,(R (zp false [29,53] [40] 1 0 (by decide)) u118 118),bk113.2.1.1.1.1,bk113.2.1.1.1.1⟩⟩,⟨⟨bk65.2.2.1.1.2.1,(zb 33 3 (by decide)),(zp false [24,30,57] [] 0 0 (by decide)),bk65.2.2.1.1.2.1⟩,⟨Z1152,(R (R (zp true [11,26,31] [] 0 0 (by decide)) u32 32) u76 76),Z1152,Z1152⟩,⟨Z1964,(R (zp true [41,47,59] [] 0 0 (by decide)) u112 112),Z1964,Z1964⟩,⟨Z2833,(zp false [3,18,54] [] 0 0 (by decide)),Z2833,Z2833⟩⟩,⟨⟨Z363,(zb 61 4 (by decide)),(zp false [39,57,63] [] 0 0 (by decide)),Z363⟩,⟨Z1324,(R (R (zp true [13,21,25] [] 0 0 (by decide)) u22 22) u78 78),Z1324,Z1324⟩,⟨Z2178,(zp false [6,57] [40] 1 0 (by decide)),Z2178,Z2178⟩,⟨Z2991,(zp false [6,29,63] [] 0 0 (by decide)),Z2991,Z2991⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (zp true [31,59] [32] 0 1 (by decide)) u32 32),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1504 93),(R (zp true [14,22,47] [] 0 0 (by decide)) u112 112),(R u93 Z1504 93),(R u93 Z1504 93)⟩,⟨bk109.1.2.1.2.2.2,(zp false [20,24] [40] 1 0 (by decide)),bk109.1.2.1.2.2.2,bk109.1.2.1.2.2.2⟩,⟨Z3188,(zp false [17,18,39] [] 0 0 (by decide)),Z3188,Z3188⟩⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(zb 14 3 (by decide)),(R (zp false [20,53,63] [] 0 0 (by decide)) u118 118),bk65.1.2.2.2.1.1⟩,⟨Z1000,(R (R (zp true [11,13,61] [] 0 0 (by decide)) u76 76) u78 78),Z1000,Z1000⟩,⟨bk107.1.1.2.1.2.2,(R (zp true [22,38,47] [] 0 0 (by decide)) u112 112),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,⟨bk113.2.1.1.2.2.2,(R (zp false [33,53] [46] 0 1 (by decide)) u118 118),bk113.2.1.1.2.2.2,bk113.2.1.1.2.2.2⟩⟩,⟨⟨Z276,(zb 41 0 (by decide)),(R (zp false [27,29,54] [] 0 0 (by decide)) u92 92),Z276⟩,⟨Z1186,(R (zp true [11,35,38] [] 0 0 (by decide)) u76 76),Z1186,Z1186⟩,⟨Z1996,(R (zp false [3,23] [46] 0 1 (by decide)) u88 88),Z1996,Z1996⟩,⟨(R u56 Z2851 56),(zp false [3,29,51] [] 0 0 (by decide)),(R u56 Z2851 56),(R u56 Z2851 56)⟩⟩,⟨⟨(R (R Z404 u80 80) u88 88),(R (zp true [11,25] [32] 0 1 (by decide)) u76 76),(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨(R Z1355 u92 92),(R (R (zp true [13,22,47] [] 0 0 (by decide)) u78 78) u112 112),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u43 Z2225 43),(R (zp false [9,53] [40] 1 0 (by decide)) u118 118),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨bk107.2.2.1.2.2.2,(zp false [9,20,57] [] 0 0 (by decide)),bk107.2.2.1.2.2.2,bk107.2.2.1.2.2.2⟩⟩,⟨⟨(R u16 Z778 16),(zp true [61,62] [32] 0 1 (by decide)),(R u16 Z778 16),(R u16 Z778 16)⟩,⟨(R (R Z1545 u22 22) u32 32),(R (zp true [14,31,62] [] 0 0 (by decide)) u32 32),(R (R Z1545 u22 22) u32 32),(R (R Z1545 u22 22) u32 32)⟩,⟨bk45.2.1.2.1.1,(R (zp false [23,29] [46] 0 1 (by decide)) u88 88),bk45.2.1.2.1.1,bk45.2.1.2.1.1⟩,⟨Z3239,(R (zp false [17,24,27] [] 0 0 (by decide)) u92 92),Z3239,Z3239⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(zb 20 2 (by decide)),(R (zp false [23,29,39] [] 0 0 (by decide)) u88 88),bk65.2.1.1.1.2.2⟩,⟨(R Z1038 u88 88),(R (R (zp true [11,19,21] [] 0 0 (by decide)) u22 22) u76 76),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1858,(zp true [25,59,62] [] 0 0 (by decide)),Z1858,Z1858⟩,⟨Z2674,(R (zp false [53,54] [40] 1 0 (by decide)) u118 118),Z2674,Z2674⟩⟩,⟨⟨Z323,(zb 47 3 (by decide)),(R (R (zp false [27,53,57] [] 0 0 (by decide)) u92 92) u118 118),Z323⟩,⟨(R (R Z1222 u22 22) u32 32),(R (zp true [11,41,62] [] 0 0 (by decide)) u76 76),(R (R Z1222 u22 22) u32 32),(R (R Z1222 u22 22) u32 32)⟩,⟨Z2049,(zp false [3,57] [40] 1 0 (by decide)),Z2049,Z2049⟩,⟨bk113.2.2.2.1.2.2,(R (zp false [5,9,27] [] 0 0 (by decide)) u92 92),bk113.2.2.2.1.2.2,bk113.2.2.2.1.2.2⟩⟩,⟨⟨Z478,(R (R (zp true [13,31] [16] 0 0 (by decide)) u32 32) u78 78),Z478,Z478⟩,⟨Z1386,(R (R (R (zp true [13,31,47] [] 0 0 (by decide)) u32 32) u78 78) u112 112),Z1386,Z1386⟩,⟨Z2242,(zp false [17,39] [40] 1 0 (by decide)),Z2242,Z2242⟩,⟨Z3089,(R (zp false [9,27,29] [] 0 0 (by decide)) u92 92),Z3089,Z3089⟩⟩,⟨⟨Z883,(R (zp true [7,13,14] [] 0 0 (by decide)) u78 78),Z883,Z883⟩,⟨(R u93 Z1599 93),(R (zp true [19,26,31] [] 0 0 (by decide)) u32 32),(R u93 Z1599 93),(R u93 Z1599 93)⟩,⟨bk49.1.1.1.2.1,(zp false [24,51] [40] 1 0 (by decide)),bk49.1.1.1.2.1,bk49.1.1.1.2.1⟩,⟨(R u56 Z3275 56),(R (zp false [17,27,63] [] 0 0 (by decide)) u92 92),(R u56 Z3275 56),(R u56 Z3275 56)⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.1,(m.conC 10 (by decide)),(R (zp false [18,23,57] [] 0 0 (by decide)) u88 88),bk65.1.1.1.2.2.1⟩,⟨Z957,(R (R (zp true [7,21,47] [] 0 0 (by decide)) u22 22) u112 112),Z957,Z957⟩,⟨(R (R (R Z1672 u80 80) u88 88) u92 92),(R (R (zp true [21,22,47] [] 0 0 (by decide)) u22 22) u112 112),(R (R (R Z1672 u80 80) u88 88) u92 92),(R (R (R Z1672 u80 80) u88 88) u92 92)⟩,⟨bk49.1.2.1.2.2.2,(R (zp false [27,54] [40] 1 0 (by decide)) u92 92),bk49.1.2.1.2.2.2,bk49.1.2.1.2.2.2⟩⟩,⟨⟨(R Z189 u76 76),(zb 27 2 (by decide)),(R (zp false [23,57,63] [] 0 0 (by decide)) u88 88),(R Z189 u76 76)⟩,⟨Z1129,(R (zp true [11,22,41] [] 0 0 (by decide)) u76 76),Z1129,Z1129⟩,⟨Z1890,(R (R (zp true [31,47,61] [] 0 0 (by decide)) u32 32) u112 112),Z1890,Z1890⟩,⟨Z2787,(zp false [3,9,57] [] 0 0 (by decide)),Z2787,Z2787⟩⟩,⟨⟨Z350,(zb 59 0 (by decide)),(R (zp false [30,39,53] [] 0 0 (by decide)) u118 118),Z350⟩,⟨Z1312,(R (R (zp true [13,19,21] [] 0 0 (by decide)) u22 22) u78 78),Z1312,Z1312⟩,⟨(R (R Z2099 u112 112) u120 120),(R (zp false [6,23] [46] 0 1 (by decide)) u88 88),(R (R Z2099 u112 112) u120 120),(R (R Z2099 u112 112) u120 120)⟩,⟨Z2976,(zp false [6,18,54] [] 0 0 (by decide)),Z2976,Z2976⟩⟩,⟨⟨bk107.1.1.1.2.2.2,(zp true [22,37] [32] 0 1 (by decide)),bk107.1.1.1.2.2.2,bk107.1.1.1.2.2.2⟩,⟨(R Z1434 u32 32),(R (zp true [13,59,62] [] 0 0 (by decide)) u78 78),(R Z1434 u32 32),(R Z1434 u32 32)⟩,⟨bk45.1.2.1.2.2.1,(zp false [18,39] [46] 0 1 (by decide)),bk45.1.2.1.2.2.1,bk45.1.2.1.2.2.1⟩,⟨Z3158,(zp false [9,51,54] [] 0 0 (by decide)),Z3158,Z3158⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.1,(zb 9 0 (by decide)),(zp false [18,51,63] [] 0 0 (by decide)),bk1.1.2.2.1.1⟩,⟨(R Z988 u81 81),(R (R (zp true [11,13,19] [] 0 0 (by decide)) u76 76) u78 78),(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1769,(R (zp true [21,61,62] [] 0 0 (by decide)) u22 22),Z1769,Z1769⟩,⟨Z2575,(zp false [29,54] [46] 0 1 (by decide)),Z2575,Z2575⟩⟩,⟨⟨bk65.2.2.2.1.1,(zb 35 1 (by decide)),(R (zp false [24,51,53] [] 0 0 (by decide)) u118 118),bk65.2.2.2.1.1⟩,⟨Z1156,(R (R (zp true [11,26,47] [] 0 0 (by decide)) u76 76) u112 112),Z1156,Z1156⟩,⟨Z1970,(R (zp true [47,61,62] [] 0 0 (by decide)) u112 112),Z1970,Z1970⟩,⟨(R Z2837 u120 120),(R (zp false [3,23,29] [] 0 0 (by decide)) u88 88),(R Z2837 u120 120),(R Z2837 u120 120)⟩⟩,⟨⟨(R u16 Z367 16),(zb 62 1 (by decide)),(zp false [51,57,63] [] 0 0 (by decide)),(R u16 Z367 16)⟩,⟨Z1330,(R (R (zp true [13,21,37] [] 0 0 (by decide)) u22 22) u78 78),Z1330,Z1330⟩,⟨Z2201,(zp false [9,20] [40] 1 0 (by decide)),Z2201,Z2201⟩,⟨Z2995,(zp false [9,17,29] [] 0 0 (by decide)),Z2995,Z2995⟩⟩,⟨⟨(R u16 Z685 16),(zp true [35,41] [32] 0 1 (by decide)),(R u16 Z685 16),(R u16 Z685 16)⟩,⟨(R u93 Z1509 93),(zp true [14,25,37] [] 0 0 (by decide)),(R u93 Z1509 93),(R u93 Z1509 93)⟩,⟨bk109.1.2.1.1.2,(zp false [20,30] [40] 1 0 (by decide)),bk109.1.2.1.1.2,bk109.1.2.1.1.2⟩,⟨Z3203,(zp false [17,20,24] [] 0 0 (by decide)),Z3203,Z3203⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.2,(zb 17 0 (by decide)),(R (R (zp false [23,24,53] [] 0 0 (by decide)) u88 88) u118 118),bk1.2.1.2.1.2.2⟩,⟨Z1004,(R (zp true [11,14,22] [] 0 0 (by decide)) u76 76),Z1004,Z1004⟩,⟨bk107.1.1.2.2.2.1,(R (zp true [25,26,31] [] 0 0 (by decide)) u32 32),bk107.1.1.2.2.2.1,bk107.1.1.2.2.2.1⟩,⟨(R u56 Z2633 56),(zp false [39,51] [40] 1 0 (by decide)),(R u56 Z2633 56),(R u56 Z2633 56)⟩⟩,⟨⟨Z286,(zb 41 4 (by decide)),(R (zp false [27,30,63] [] 0 0 (by decide)) u92 92),Z286⟩,⟨Z1190,(R (zp true [11,35,61] [] 0 0 (by decide)) u76 76),Z1190,Z1190⟩,⟨Z2020,(zp false [3,29] [40] 1 0 (by decide)),Z2020,Z2020⟩,⟨(R u56 Z2855 56),(zp false [3,30,39] [] 0 0 (by decide)),(R u56 Z2855 56),(R u56 Z2855 56)⟩⟩,⟨⟨bk65.2.2.2.2.2.1,(R (zp true [11,37] [32] 0 1 (by decide)) u76 76),bk65.2.2.2.2.2.1,bk65.2.2.2.2.2.1⟩,⟨Z1360,(R (R (zp true [13,25,31] [] 0 0 (by decide)) u32 32) u78 78),Z1360,Z1360⟩,⟨bk107.2.1.1.1.1,(zp false [9,63] [40] 1 0 (by decide)),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩,⟨Z3047,(R (zp false [9,23,39] [] 0 0 (by decide)) u88 88),Z3047,Z3047⟩⟩,⟨⟨(R u16 Z784 16),(R (zp true [7,11,22] [] 0 0 (by decide)) u76 76),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R u93 Z1550 93),(R (zp true [14,47,59] [] 0 0 (by decide)) u112 112),(R u93 Z1550 93),(R u93 Z1550 93)⟩,⟨bk109.2.1.2.1.2,(R (R (zp false [23,53] [40] 1 0 (by decide)) u88 88) u118 118),bk109.2.1.2.1.2,bk109.2.1.2.1.2⟩,⟨Z3258,(zp false [17,24,39] [] 0 0 (by decide)),Z3258,Z3258⟩⟩⟩,⟨⟨⟨Z160,(zb 22 3 (by decide)),(R (zp false [23,29,63] [] 0 0 (by decide)) u88 88),Z160⟩,⟨Z1042,(R (zp true [11,19,41] [] 0 0 (by decide)) u76 76),Z1042,Z1042⟩,⟨Z1869,(R (zp true [26,47,61] [] 0 0 (by decide)) u112 112),Z1869,Z1869⟩,⟨Z2678,(R (zp false [53,63] [40] 1 0 (by decide)) u118 118),Z2678,Z2678⟩⟩,⟨⟨Z329,(zb 48 2 (by decide)),(R (zp false [29,30,53] [] 0 0 (by decide)) u118 118),Z329⟩,⟨Z1278,(R (zp true [11,59,61] [] 0 0 (by decide)) u76 76),Z1278,Z1278⟩,⟨Z2054,(zp false [5,20] [40] 1 0 (by decide)),Z2054,Z2054⟩,⟨bk113.2.2.2.2.2.2,(R (zp false [5,23,39] [] 0 0 (by decide)) u88 88),bk113.2.2.2.2.2.2,bk113.2.2.2.2.2.2⟩⟩,⟨⟨Z495,(R (zp true [13,41] [32] 0 1 (by decide)) u78 78),Z495,Z495⟩,⟨Z1404,(R (zp true [13,35,38] [] 0 0 (by decide)) u78 78),Z1404,Z1404⟩,⟨bk43.2.1.2.1.1,(R (zp false [17,53] [46] 0 1 (by decide)) u118 118),bk43.2.1.2.1.1,bk43.2.1.2.1.1⟩,⟨(R Z3100 u92 92),(R (R (zp false [9,27,53] [] 0 0 (by decide)) u92 92) u118 118),(R Z3100 u92 92),(R Z3100 u92 92)⟩⟩,⟨⟨Z907,(R (zp true [7,13,25] [] 0 0 (by decide)) u78 78),Z907,Z907⟩,⟨Z1603,(R (zp true [19,31,41] [] 0 0 (by decide)) u32 32),Z1603,Z1603⟩,⟨bk49.1.1.2.1.1,(zp false [24,54] [46] 0 1 (by decide)),bk49.1.1.2.1.1,bk49.1.1.2.1.1⟩,⟨Z3291,(zp false [17,29,54] [] 0 0 (by decide)),Z3291,Z3291⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.1,(zb 3 2 (by decide)),(R (zp false [18,27,29] [] 0 0 (by decide)) u92 92),bk65.1.1.2.1.1⟩,⟨Z967,(R (zp true [7,31,37] [] 0 0 (by decide)) u32 32),Z967,Z967⟩,⟨(R (R (R Z1676 u80 80) u88 88) u92 92),(R (R (zp true [21,25,47] [] 0 0 (by decide)) u22 22) u112 112),(R (R (R Z1676 u80 80) u88 88) u92 92),(R (R (R Z1676 u80 80) u88 88) u92 92)⟩,⟨bk49.1.2.2.1.2.2,(R (zp false [27,63] [40] 1 0 (by decide)) u92 92),bk49.1.2.2.1.2.2,bk49.1.2.2.1.2.2⟩⟩,⟨⟨(R Z193 u76 76),(zb 29 3 (by decide)),(R (R (zp false [24,27,53] [] 0 0 (by decide)) u92 92) u118 118),(R Z193 u76 76)⟩,⟨(R (R Z1144 u88 88) u118 118),(R (R (zp true [11,25,31] [] 0 0 (by decide)) u32 32) u76 76),(R (R Z1144 u88 88) u118 118),(R (R Z1144 u88 88) u118 118)⟩,⟨bk109.1.1.2.1.2,(R (zp true [31,61,62] [] 0 0 (by decide)) u32 32),bk109.1.1.2.1.2,bk109.1.1.2.1.2⟩,⟨(R u56 Z2796 56),(R (zp false [3,17,27] [] 0 0 (by decide)) u92 92),(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨Z354,(zb 59 3 (by decide)),(zp false [33,51,63] [] 0 0 (by decide)),Z354⟩,⟨Z1316,(R (zp true [13,19,35] [] 0 0 (by decide)) u78 78),Z1316,Z1316⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(zp false [6,29] [40] 1 0 (by decide)),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,⟨Z2983,(R (zp false [6,23,63] [] 0 0 (by decide)) u88 88),Z2983,Z2983⟩⟩,⟨⟨Z579,(R (zp true [25,47] [32] 0 1 (by decide)) u112 112),Z579,Z579⟩,⟨(R u93 Z1494 93),(R (zp true [14,19,31] [] 0 0 (by decide)) u32 32),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨bk109.1.2.2.2.2.2,(R (zp false [18,53] [46] 0 1 (by decide)) u118 118),bk109.1.2.2.2.2.2,bk109.1.2.2.2.2.2⟩,⟨Z3176,(R (zp false [9,53,57] [] 0 0 (by decide)) u118 118),Z3176,Z3176⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.2,(zb 11 0 (by decide)),(R (zp false [20,24,27] [] 0 0 (by decide)) u92 92),bk65.1.2.1.2.1.2⟩,⟨Z992,(R (R (zp true [11,13,26] [] 0 0 (by decide)) u76 76) u78 78),Z992,Z992⟩,⟨Z1775,(R (zp true [22,26,31] [] 0 0 (by decide)) u32 32),Z1775,Z1775⟩,⟨bk49.2.1.1.1.1,(zp false [29,63] [46] 0 0 (by decide)),bk49.2.1.1.1.1,bk49.2.1.1.1.1⟩⟩,⟨⟨Z247,(zb 37 2 (by decide)),(R (zp false [24,53,54] [] 0 0 (by decide)) u118 118),Z247⟩,⟨Z1161,(R (R (zp true [11,31,35] [] 0 0 (by decide)) u32 32) u76 76),Z1161,Z1161⟩,⟨Z1982,(zp false [3,6] [40] 1 0 (by decide)),Z1982,Z1982⟩,⟨(R u56 Z2842 56),(zp false [3,24,39] [] 0 0 (by decide)),(R u56 Z2842 56),(R u56 Z2842 56)⟩⟩,⟨⟨(R u16 Z373 16),(zb 62 5 (by decide)),(R u16 Z373 16),(R u16 Z373 16)⟩,⟨Z1341,(R (R (zp true [13,21,59] [] 0 0 (by decide)) u22 22) u78 78),Z1341,Z1341⟩,⟨Z2205,(R (zp false [9,27] [40] 1 0 (by decide)) u92 92),Z2205,Z2205⟩,⟨bk43.2.2.2.2.1.2,(zp false [9,18,24] [] 0 0 (by decide)),bk43.2.2.2.2.1.2,bk43.2.2.2.2.1.2⟩⟩,⟨⟨(R u16 Z732 16),(zp true [37,61] [32] 0 1 (by decide)),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨(R u93 Z1515 93),(R (zp true [14,26,47] [] 0 0 (by decide)) u112 112),(R u93 Z1515 93),(R u93 Z1515 93)⟩,⟨bk45.2.2.1.1.2.1,(R (zp false [20,53] [40] 1 0 (by decide)) u118 118),bk45.2.2.1.1.2.1,bk45.2.2.1.1.2.1⟩,⟨(R Z3208 u118 118),(R (R (zp false [17,23,27] [] 0 0 (by decide)) u88 88) u92 92),(R Z3208 u118 118),(R Z3208 u118 118)⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(zb 17 4 (by decide)),(R (R (zp false [23,27,29] [] 0 0 (by decide)) u88 88) u92 92),bk65.2.1.2.1.2.2⟩,⟨Z1008,(R (zp true [11,14,35] [] 0 0 (by decide)) u76 76),Z1008,Z1008⟩,⟨Z1840,(R (zp true [25,31,59] [] 0 0 (by decide)) u32 32),Z1840,Z1840⟩,⟨(R u56 Z2647 56),(zp false [39,57] [40] 1 0 (by decide)),(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨(R Z295 u78 78),(zb 42 4 (by decide)),(R (R (zp false [27,39,53] [] 0 0 (by decide)) u92 92) u118 118),(R Z295 u78 78)⟩,⟨Z1194,(R (zp true [11,37,59] [] 0 0 (by decide)) u76 76),Z1194,Z1194⟩,⟨Z2032,(zp false [3,39] [40] 1 0 (by decide)),Z2032,Z2032⟩,⟨(R u56 Z2860 56),(zp false [3,39,54] [] 0 0 (by decide)),(R u56 Z2860 56),(R u56 Z2860 56)⟩⟩,⟨⟨bk65.2.2.2.1.2.1,(R (zp true [11,59] [32] 0 1 (by decide)) u76 76),bk65.2.2.2.1.2.1,bk65.2.2.2.1.2.1⟩,⟨Z1365,(R (R (zp true [13,26,31] [] 0 0 (by decide)) u32 32) u78 78),Z1365,Z1365⟩,⟨bk107.1.2.2.1.1,(R (zp false [17,23] [46] 0 1 (by decide)) u88 88),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩,⟨Z3074,(R (zp false [9,23,57] [] 0 0 (by decide)) u88 88),Z3074,Z3074⟩⟩,⟨⟨(R u16 Z792 16),(R (zp true [7,11,35] [] 0 0 (by decide)) u76 76),(R u16 Z792 16),(R u16 Z792 16)⟩,⟨Z1558,(zp true [14,59,62] [] 0 0 (by decide)),Z1558,Z1558⟩,⟨(R u45 bk43.2.2.1.1.2.2 45),(R (zp false [23,57] [46] 0 1 (by decide)) u88 88),(R u45 bk43.2.2.1.1.2.2 45),(R u45 bk43.2.2.1.1.2.2 45)⟩,⟨Z3263,(zp false [17,24,57] [] 0 0 (by decide)),Z3263,Z3263⟩⟩⟩,⟨⟨⟨Z164,(zb 23 4 (by decide)),(R (R (zp false [23,39,53] [] 0 0 (by decide)) u88 88) u118 118),Z164⟩,⟨(R (R Z1067 u22 22) u29 29),(R (R (zp true [11,21,25] [] 0 0 (by decide)) u22 22) u76 76),(R (R Z1067 u22 22) u29 29),(R (R Z1067 u22 22) u29 29)⟩,⟨Z1876,(R (R (zp true [31,35,47] [] 0 0 (by decide)) u32 32) u112 112),Z1876,Z1876⟩,⟨bk49.2.2.1.1.2.2,(zp false [57,63] [40] 1 0 (by decide)),bk49.2.2.1.1.2.2,bk49.2.2.1.1.2.2⟩⟩,⟨⟨Z333,(zb 53 3 (by decide)),(zp false [29,33,63] [] 0 0 (by decide)),Z333⟩,⟨Z1284,(R (R (zp true [13,14,21] [] 0 0 (by decide)) u22 22) u78 78),Z1284,Z1284⟩,⟨Z2060,(zp false [5,29] [40] 1 0 (by decide)),Z2060,Z2060⟩,⟨Z2949,(R (zp false [5,27,39] [] 0 0 (by decide)) u92 92),Z2949,Z2949⟩⟩,⟨⟨(R (R Z508 u76 76) u78 78),(R (zp true [13,62] [32] 0 1 (by decide)) u78 78),(R (R Z508 u76 76) u78 78),(R (R Z508 u76 76) u78 78)⟩,⟨(R Z1410 u92 92),(R (R (zp true [13,37,47] [] 0 0 (by decide)) u78 78) u112 112),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨bk43.2.1.1.2.2.2,(zp false [17,57] [46] 0 1 (by decide)),bk43.2.1.1.2.2.2,bk43.2.1.1.2.2.2⟩,⟨(R Z3104 u92 92),(zp false [9,29,39] [] 0 0 (by decide)),(R Z3104 u92 92),(R Z3104 u92 92)⟩⟩,⟨⟨Z922,(R (zp true [7,13,41] [] 0 0 (by decide)) u78 78),Z922,Z922⟩,⟨Z1608,(R (zp true [19,31,62] [] 0 0 (by decide)) u32 32),Z1608,Z1608⟩,⟨bk113.1.1.1.2.1,(zp false [24,63] [46] 0 1 (by decide)),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩,⟨(R (R Z3311 u112 112) u120 120),(zp false [17,39,51] [] 0 0 (by decide)),(R (R Z3311 u112 112) u120 120),(R (R Z3311 u112 112) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u81 81),(zb 5 1 (by decide)),(R (zp false [18,27,57] [] 0 0 (by decide)) u92 92),(R (R u65 Z34 65) u81 81)⟩,⟨Z979,(R (zp true [7,31,62] [] 0 0 (by decide)) u32 32),Z979,Z979⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(R (zp true [21,37,41] [] 0 0 (by decide)) u22 22),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,⟨bk49.1.2.1.1.2.2,(zp false [29,39] [40] 1 0 (by decide)),bk49.1.2.1.1.2.2,bk49.1.2.1.1.2.2⟩⟩,⟨⟨bk1.2.2.1.2.2.1,(m.conC 11 (by decide)),(R (zp false [24,29,53] [] 0 0 (by decide)) u118 118),bk1.2.2.1.2.2.1⟩,⟨Z1148,(R (zp true [11,25,41] [] 0 0 (by decide)) u76 76),Z1148,Z1148⟩,⟨Z1955,(R (zp true [37,38,47] [] 0 0 (by decide)) u112 112),Z1955,Z1955⟩,⟨Z2828,(R (zp false [3,18,27] [] 0 0 (by decide)) u92 92),Z2828,Z2828⟩⟩,⟨⟨(R u16 Z358 16),(m.conC 1 (by decide)),(zp false [39,51,63] [] 0 0 (by decide)),(R u16 Z358 16)⟩,⟨Z1320,(R (zp true [13,19,59] [] 0 0 (by decide)) u78 78),Z1320,Z1320⟩,⟨Z2155,(R (zp false [6,53] [40] 1 0 (by decide)) u118 118),Z2155,Z2155⟩,⟨Z2987,(R (zp false [6,27,39] [] 0 0 (by decide)) u92 92),Z2987,Z2987⟩⟩,⟨⟨bk109.1.1.1.2.1,(R (zp true [31,37] [32] 0 1 (by decide)) u32 32),bk109.1.1.1.2.1,bk109.1.1.1.2.1⟩,⟨(R u93 Z1498 93),(R (zp true [14,21,61] [] 0 0 (by decide)) u22 22),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨bk109.1.2.2.1.2,(zp false [18,57] [46] 0 1 (by decide)),bk109.1.2.2.1.2,bk109.1.2.2.1.2⟩,⟨Z3181,(R (zp false [17,18,23] [] 0 0 (by decide)) u88 88),Z3181,Z3181⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.1,(zb 13 1 (by decide)),(R (zp false [20,27,63] [] 0 0 (by decide)) u92 92),bk65.1.2.2.1.2.1⟩,⟨Z996,(R (R (zp true [11,13,38] [] 0 0 (by decide)) u76 76) u78 78),Z996,Z996⟩,⟨Z1781,(R (R (zp true [22,31,47] [] 0 0 (by decide)) u32 32) u112 112),Z1781,Z1781⟩,⟨bk113.2.1.2.1.1,(zp false [30,54] [46] 0 1 (by decide)),bk113.2.1.2.1.1,bk113.2.1.2.1.1⟩⟩,⟨⟨(R Z270 u22 22),(zb 38 1 (by decide)),(R (zp false [27,29,30] [] 0 0 (by decide)) u92 92),(R Z270 u22 22)⟩,⟨Z1167,(R (R (R (zp true [11,31,47] [] 0 0 (by decide)) u32 32) u76 76) u112 112),Z1167,Z1167⟩,⟨(R Z1992 u118 118),(zp false [3,18] [40] 1 0 (by decide)),(R Z1992 u118 118),(R Z1992 u118 118)⟩,⟨(R u56 Z2846 56),(R (zp false [3,27,51] [] 0 0 (by decide)) u92 92),(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨Z392,(R (zp true [7,47] [32] 0 1 (by decide)) u112 112),Z392,Z392⟩,⟨Z1351,(R (R (zp true [13,22,31] [] 0 0 (by decide)) u32 32) u78 78),Z1351,Z1351⟩,⟨bk43.2.1.1.1.1,(zp false [9,33] [40] 1 0 (by decide)),bk43.2.1.1.1.1,bk43.2.1.1.1.1⟩,⟨bk107.2.2.2.2.1.2,(zp false [9,18,57] [] 0 0 (by decide)),bk107.2.2.2.2.1.2,bk107.2.2.2.2.1.2⟩⟩,⟨⟨(R Z773 u80 80),(zp true [41,61] [32] 0 1 (by decide)),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1519,(R (zp true [14,31,38] [] 0 0 (by decide)) u32 32),Z1519,Z1519⟩,⟨bk45.2.1.2.2.1,(R (zp false [23,24] [46] 0 1 (by decide)) u88 88),bk45.2.1.2.2.1,bk45.2.1.2.2.1⟩,⟨Z3232,(R (R (zp false [17,23,53] [] 0 0 (by decide)) u88 88) u118 118),Z3232,Z3232⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.1,(zb 18 2 (by decide)),(R (R (zp false [23,27,54] [] 0 0 (by decide)) u88 88) u92 92),bk65.2.1.1.2.1.1⟩,⟨Z1025,(R (R (zp true [11,14,47] [] 0 0 (by decide)) u76 76) u112 112),Z1025,Z1025⟩,⟨Z1850,(zp true [25,41,61] [] 0 0 (by decide)),Z1850,Z1850⟩,⟨Z2664,(zp false [51,54] [46] 0 1 (by decide)),Z2664,Z2664⟩⟩,⟨⟨Z300,(m.conC 4 (by decide)),(R (R (zp false [27,51,53] [] 0 0 (by decide)) u92 92) u118 118),Z300⟩,⟨Z1207,(R (zp true [11,38,61] [] 0 0 (by decide)) u76 76),Z1207,Z1207⟩,⟨Z2044,(R (zp false [3,53] [40] 1 0 (by decide)) u118 118),Z2044,Z2044⟩,⟨(R u56 Z2866 56),(R (zp false [5,6,23] [] 0 0 (by decide)) u88 88),(R u56 Z2866 56),(R u56 Z2866 56)⟩⟩,⟨⟨Z463,(R (R (zp true [13,21] [32] 0 0 (by decide)) u22 22) u78 78),Z463,Z463⟩,⟨Z1377,(R (R (zp true [13,31,35] [] 0 0 (by decide)) u32 32) u78 78),Z1377,Z1377⟩,⟨bk107.1.2.1.2.2.2,(R (zp false [17,27] [46] 0 1 (by decide)) u92 92),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩,⟨Z3078,(zp false [9,24,33] [] 0 0 (by decide)),Z3078,Z3078⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.1.2 49),(R (R (zp true [7,11,47] [] 0 0 (by decide)) u76 76) u112 112),(R u49 bk1.1.2.2.2.1.2 49),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨Z1589,(R (zp true [19,21,59] [] 0 0 (by decide)) u22 22),Z1589,Z1589⟩,⟨(R u109 bk107.2.2.1.2.1.1 109),(zp false [24,29] [40] 1 0 (by decide)),(R u109 bk107.2.2.1.2.1.1 109),(R u109 bk107.2.2.1.2.1.1 109)⟩,⟨Z3267,(R (zp false [17,27,51] [] 0 0 (by decide)) u92 92),Z3267,Z3267⟩⟩⟩,⟨⟨⟨Z173,(zb 24 3 (by decide)),(R (R (zp false [23,51,53] [] 0 0 (by decide)) u88 88) u118 118),Z173⟩,⟨Z1072,(R (R (zp true [11,21,37] [] 0 0 (by decide)) u22 22) u76 76),Z1072,Z1072⟩,⟨Z1882,(R (zp true [31,37,61] [] 0 0 (by decide)) u32 32),Z1882,Z1882⟩,⟨bk113.2.2.2.1.1,(zp false [3,5,39] [] 0 0 (by decide)),bk113.2.2.2.1.1,bk113.2.2.2.1.1⟩⟩,⟨⟨Z340,(zb 55 0 (by decide)),(zp false [29,39,63] [] 0 0 (by decide)),Z340⟩,⟨(R u93 Z1293 93),(R (R (zp true [13,14,31] [] 0 0 (by decide)) u32 32) u78 78),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u56 Z2066 56),(R (zp false [5,53] [40] 1 0 (by decide)) u118 118),(R u56 Z2066 56),(R u56 Z2066 56)⟩,⟨Z2962,(zp false [5,29,63] [] 0 0 (by decide)),Z2962,Z2962⟩⟩,⟨⟨Z512,(zp true [14,41] [32] 0 1 (by decide)),Z512,Z512⟩,⟨Z1417,(R (zp true [13,38,62] [] 0 0 (by decide)) u78 78),Z1417,Z1417⟩,⟨bk107.2.1.2.2.1.1,(R (zp false [18,23] [46] 0 1 (by decide)) u88 88),bk107.2.1.2.2.1.1,bk107.2.1.2.2.1.1⟩,⟨bk109.2.2.2.1.2.1,(zp false [9,29,63] [] 0 0 (by decide)),bk109.2.2.2.1.2.1,bk109.2.2.2.1.2.1⟩⟩,⟨⟨Z927,(R (zp true [7,14,31] [] 0 0 (by decide)) u32 32),Z927,Z927⟩,⟨(R u93 Z1612 93),(R (zp true [19,47,61] [] 0 0 (by decide)) u112 112),(R u93 Z1612 93),(R u93 Z1612 93)⟩,⟨bk113.1.1.2.1.2.2,(R (zp false [27,30] [46] 0 1 (by decide)) u92 92),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩,⟨(R (R Z3315 u112 112) u120 120),(R (zp false [17,53,63] [] 0 0 (by decide)) u118 118),(R (R Z3315 u112 112) u120 120),(R (R Z3315 u112 112) u120 120)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) part1 check1)
