import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s18092 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 837768494790950964) (lf 57349) (lf 57349)) (lf 16040583311) (lf 15906676901) (lf 3424597)) (node (node (lf 5301723143) (lf 9298086860234290741312) (lf 5301723143) (lf 5301723143)) (lf 105016045559987) (lf 132507192058063) (lf 1080956277062393896)) (node (node (lf 10551960982613777399822) (lf 114359142055956) (lf 10551960982613777399822) (lf 10551960982613777399822)) (lf 6912794631) (lf 8121147507) (lf 1144052856904466556)) (node (node (lf 92919941079177) (lf 129753513033766) (lf 92919941079177) (lf 92919941079177)) (lf 778263) (lf 3178773) (lf 10604183582))) (node (node (node (lf 1409392645) (lf 12885590080) (lf 1409392645) (lf 1409392645)) (lf 106114751766697) (lf 66528037642281) (lf 3228003)) (node (node (lf 5436219405) (lf 7010402333927667777544) (lf 5436219405) (lf 5436219405)) (lf 139101174472877) (lf 62129722695761) (lf 1144021519816441908)) (node (node (lf 1400995) (lf 12617777208) (lf 1400995) (lf 1400995)) (lf 13624713357) (lf 8255266875) (lf 1144006672784883740)) (node (node (lf 10994736881380117200906) (lf 8707908134668730171440) (lf 10994736881380117200906) (lf 10994736881380117200906)) (lf 2056347) (lf 3227941) (lf 7084387486198430908456))) (node (node (node (lf 1006706695) (lf 138552290541646) (lf 1006706695) (lf 1006706695)) (lf 31339638579237) (lf 7315742763) (lf 3457393)) (node (node (lf 10182836931262867980292) (lf 10738565132) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 140200686117023) (lf 1085498367919587504) (lf 1597536)) (node (node (lf 8412526037914533249156) (lf 91270471270436) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 61028331806735) (lf 139105067245757) (lf 16912449564)) (node (node (lf 97318390243469) (lf 15570108472) (lf 97318390243469) (lf 97318390243469)) (lf 193520556818524) (lf 3244337) (lf 12886310976))) (node (node (node (lf 5033271307) (lf 139654889193596) (lf 5033271307) (lf 5033271307)) (lf 846776247694688404) (lf 132507057823917) (lf 3539325)) (node (node (lf 3959660571) (lf 12617629710) (lf 3959660571) (lf 3959660571)) (lf 106115624304800) (lf 64329148440629) (lf 1144021520621748288)) (node (node (lf 26940786663433) (lf 114360215797796) (lf 26940786663433) (lf 26940786663433)) (lf 6510223439) (lf 17114710206) (lf 1144052852273938460)) (node (node (lf 11879669903) (lf 8781695128555888640080) (lf 11879669903) (lf 11879669903)) (lf 1876069) (lf 3440961) (lf 113261241368654)))) (node (node (node (node (lf 1138821) (lf 1144013269855305780) (lf 1138821) (lf 1138821)) (lf 1450033) (lf 9003074085041038983332) (lf 3391835)) (node (node (lf 10671480967) (lf 1080969471739166784) (lf 10671480967) (lf 10671480967)) (lf 9224227824150620029098) (lf 17114718443) (lf 1409187)) (node (node (lf 104464343359642) (lf 747687708834709540) (lf 104464343359642) (lf 104464343359642)) (lf 57729796874249) (lf 66528306077753) (lf 837756396002066460)) (node (node (lf 128104447402121) (lf 134151828045866) (lf 128104447402121) (lf 128104447402121)) (lf 12618104422855913029654) (lf 3375389) (lf 9371783745845017919518))) (node (node (node (lf 4630683653) (lf 138551351017536) (lf 4630683653) (lf 4630683653)) (lf 1466419) (lf 108807456308923179341512744) (lf 3178857)) (node (node (lf 1225023082331226120) (lf 91268592222216) (lf 1225023082331226120) (lf 1225023082331226120)) (lf 1564735) (lf 13577312605488510992464) (lf 13087752250)) (node (node (lf 10773348921001831055364) (lf 114361827065936) (lf 10773348921001831055364) (lf 10773348921001831055364)) (lf 14832771213) (lf 16980598971) (lf 837768490630152220)) (node (node (lf 12550758539) (lf 129754184122416) (lf 12550758539) (lf 12550758539)) (lf 8389402717) (lf 3162407) (lf 864783493069537320))) (node (node (node (lf 9597689991) (lf 983124) (lf 9597689991) (lf 9597689991)) (lf 64324987412517) (lf 16040960235) (lf 3375481)) (node (node (lf 98966046916740) (lf 7010555458514021908492) (lf 98966046916740) (lf 98966046916740)) (lf 17114325151) (lf 1085497268139327664) (lf 1335416)) (node (node (lf 10847144904496058220550) (lf 8560081973902582349860) (lf 10847144904496058220550) (lf 10847144904496058220550)) (lf 100949364644900102929432590) (lf 1139548161054572732) (lf 1135009369000722460)) (node (node (lf 130304007577741) (lf 12752224318) (lf 130304007577741) (lf 130304007577741)) (lf 876647) (lf 3178809) (lf 1409120))) (node (node (node (lf 11476770955) (lf 9371810782835944980538) (lf 11476770955) (lf 11476770955)) (lf 1098981675319459988) (lf 16980484325) (lf 3473791)) (node (node (lf 12550660251) (lf 134149948997646) (lf 12550660251) (lf 12550660251)) (lf 1597507) (lf 66528305913909) (lf 138551552344136)) (node (node (lf 57727112241161) (lf 792724797640802342) (lf 57727112241161) (lf 57727112241161)) (lf 7583965257) (lf 3195139) (lf 9371702681051725103134)) (node (node (lf 16040468647) (lf 130855843250256) (lf 16040468647) (lf 16040468647)) (lf 7852630117) (lf 3178821) (lf 1144046258291196016)))) (node (node (node (node (lf 1597575) (lf 12482936890) (lf 1597575) (lf 1597575)) (lf 7583834161) (lf 16040927463) (lf 3408225)) (node (node (lf 1006739465) (lf 139646433230932) (lf 1006739465) (lf 1006739465)) (lf 106115557187765) (lf 9372026984762366017742) (lf 138551552737404)) (node (node (lf 12953329823) (lf 91270202982438) (lf 12953329823) (lf 12953329823)) (lf 12101532530700077006856) (lf 1693419988130267192) (lf 11274616860)) (node (node (lf 128104984289417) (lf 11811618864) (lf 128104984289417) (lf 128104984289417)) (lf 614427) (lf 3522845) (lf 102265856147496))) (node (node (node (lf 11074084997) (lf 16107044936) (lf 11074084997) (lf 11074084997)) (lf 133602810945683) (lf 1080992019110461608) (lf 3178861)) (node (node (lf 10403094675) (lf 9127264264) (lf 10403094675) (lf 10403094675)) (lf 69823216705567) (lf 132507192107241) (lf 1597512)) (node (node (lf 125905692598437) (lf 15570567272) (lf 125905692598437) (lf 125905692598437)) (lf 15906414733) (lf 16846315707) (lf 1144013269854748700)) (node (node (lf 97318390292621) (lf 104465550524466) (lf 97318390292621) (lf 97318390292621)) (lf 8389369885) (lf 3326247) (lf 9298023796645367906344))) (node (node (node (lf 1122313) (lf 983136) (lf 1122313) (lf 1122313)) (lf 64325255864341) (lf 68727060930661) (lf 3506553)) (node (node (lf 10805747849) (lf 12617613324) (lf 10805747849) (lf 10805747849)) (lf 175926223028280) (lf 16846332147) (lf 16913031292)) (node (node (lf 15503515783) (lf 936838887815708708) (lf 15503515783) (lf 15503515783)) (lf 1071971074416656526) (lf 2089087) (lf 1144019866924613660)) (node (node (lf 6936768500368374268044) (lf 15570796648) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 1925349) (lf 3391803) (lf 17047060606))) (node (node (node (lf 1155085) (lf 1135009369001033786) (lf 1155085) (lf 1155085)) (lf 66524816023593) (lf 9298240007368016167084) (lf 139651063988259)) (node (node (lf 1279038238836817932) (lf 96766955749396) (lf 1279038238836817932) (lf 1279038238836817932)) (lf 1663171) (lf 139104664576181) (lf 138551552344148)) (node (node (lf 31338833158153) (lf 936839987327336486) (lf 31338833158153) (lf 31338833158153)) (lf 696403) (lf 3326211) (lf 1144008873956327454)) (node (node (lf 11476983951) (lf 130857453863016) (lf 11476983951) (lf 11476983951)) (lf 7852564517) (lf 3342661) (lf 12080185396)))) (node (node (node (node (lf 1089541) (lf 138550948364346) (lf 1089541) (lf 1089541)) (lf 16174686381) (lf 66528037642343) (lf 3514795)) (node (node (lf 5435940873) (lf 5239505895649074839560) (lf 5435940873) (lf 5435940873)) (lf 139100906021045) (lf 62129856946225) (lf 107214464090164)) (node (node (lf 352291) (lf 96767761121328) (lf 352291) (lf 352291)) (lf 12175328513094792527882) (lf 8389615723) (lf 92365419511836)) (node (node (lf 1044931881915941000) (lf 8560226095687728234544) (lf 1044931881915941000) (lf 1044931881915941000)) (lf 2056413) (lf 3490079) (lf 131952670539816))) (node (node (node (lf 13221601413) (lf 13825114190) (lf 13221601413) (lf 13221601413)) (lf 1089970077883973778) (lf 131957033566376) (lf 3342701)) (node (node (lf 1220629) (lf 6493893502061884063756) (lf 1220629) (lf 1220629)) (lf 106115691405471) (lf 132507192074417) (lf 1597524)) (node (node (lf 125905692565637) (lf 6494001601647080685604) (lf 125905692565637) (lf 125905692565637)) (lf 1062970472298791052) (lf 1711436586065756268) (lf 688156)) (node (node (lf 130303739125925) (lf 1540152) (lf 130303739125925) (lf 130303739125925)) (lf 1040479) (lf 3309867) (lf 9298239969427482083368))) (node (node (node (lf 11342520453) (lf 138554572243056) (lf 11342520453) (lf 11342520453)) (lf 99517816152213) (lf 1639378441600868452) (lf 3391869)) (node (node (lf 10738630792) (lf 10738581518) (lf 10738630792) (lf 10738630792)) (lf 106115691421857) (lf 2007157) (lf 17047249022)) (node (node (lf 31338833174565) (lf 12617809956) (lf 31338833174565) (lf 31338833174565)) (lf 53331750412361) (lf 14093884494345342271550) (lf 138546787385372)) (node (node (lf 8707709974640019669132) (lf 114361960628286) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 1990887) (lf 3309887) (lf 102266125090874))) (node (node (node (lf 11610988677) (lf 1080969471201968192) (lf 11610988677) (lf 11610988677)) (lf 34638576115755) (lf 69826438324303) (lf 138551552344092)) (node (node (lf 1279072873654419468) (lf 1098981673104474132) (lf 1279072873654419468) (lf 1279072873654419468)) (lf 11953940565910645915652) (lf 138554908754100) (lf 138551552344160)) (node (node (lf 57728186064937) (lf 12617826342) (lf 57728186064937) (lf 57728186064937)) (lf 12544200348022960848916) (lf 3244301) (lf 105563719991326)) (node (lf 16040419471) (lf 15638241477) (lf 3293515) (lf 131953475846196))))) (node (node (node (node (node (lf 90117) (lf 864790092555223092) (lf 90117) (lf 90117)) (lf 1071961176731369638) (lf 16443547845) (lf 3490133)) (node (node (lf 5301854223) (lf 105561170018368) (lf 5301854223) (lf 5301854223)) (lf 103916399648939) (lf 16175194343) (lf 107213658980392)) (node (node (lf 10551960982613777367054) (lf 127553281785876) (lf 10551960982613777367054) (lf 10551960982613777367054)) (lf 57729796874309) (lf 8523817079) (lf 756691601501437980)) (node (node (lf 128104447402149) (lf 6567833617236861780010) (lf 128104447402149) (lf 128104447402149)) (lf 974919) (lf 3227925) (lf 138549069316126))) (node (node (node (lf 2483134469) (lf 12885688384) (lf 2483134469) (lf 2483134469)) (lf 132503030833321) (lf 62129453998121) (lf 3260771)) (node (node (lf 5436219401) (lf 10738532360) (lf 5436219401) (lf 5436219401)) (lf 139100905971885) (lf 62129722695729) (lf 12482723875)) (node (node (lf 1466531) (lf 127554087092280) (lf 1466531) (lf 1466531)) (lf 15906463885) (lf 17114833147) (lf 1409052)) (node (node (lf 12550774955) (lf 8781695110963702595632) (lf 12550774955) (lf 12550774955)) (lf 137453719077018) (lf 3260709) (lf 837761897721184296))) (node (node (node (lf 2617319431) (lf 139651802185806) (lf 2617319431) (lf 2617319431)) (lf 31339638579221) (lf 7449960523) (lf 3482023)) (node (node (lf 10182981059645083369476) (lf 90169349013516) (lf 10182981059645083369476) (lf 10182981059645083369476)) (lf 12819325087) (lf 8892402629997261095088) (lf 16107462768)) (node (node (lf 8412526040113556504708) (lf 93469494558756) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 61028197556239) (lf 139104664395965) (lf 17046683676)) (node (node (lf 130304007577765) (lf 15838576696) (lf 130304007577765) (lf 130304007577765)) (lf 193520556818512) (lf 3309873) (lf 1409096))) (node (node (node (lf 2885804043) (lf 864793388674187322) (lf 2885804043) (lf 2885804043)) (lf 1098981675319574692) (lf 16980517101) (lf 3359103)) (node (node (lf 3959676955) (lf 104463134605326) (lf 3959676955) (lf 3959676955)) (lf 869299194305052832) (lf 68727597867109) (lf 13087014984)) (node (node (lf 57727649128487) (lf 127554355527716) (lf 57727649128487) (lf 57727649128487)) (lf 7583965263) (lf 140204511707326) (lf 92369580261406)) (node (node (lf 16040468651) (lf 127557308317776) (lf 16040468651) (lf 16040468651)) (lf 7315726437) (lf 3506497) (lf 11543707744)))) (node (node (node (node (lf 1204357) (lf 105565599039546) (lf 1204357) (lf 1204357)) (lf 4362477609) (lf 7449944167) (lf 3490139)) (node (node (lf 13892706439) (lf 9298239982621621616704) (lf 13892706439) (lf 13892706439)) (lf 9224227824150620029082) (lf 17114718439) (lf 1597612)) (node (node (lf 855771900802187406) (lf 90170691354660) (lf 855771900802187406) (lf 855771900802187406)) (lf 12101532530700077023300) (lf 1693419988264583272) (lf 86867861291036)) (node (node (lf 97318121808009) (lf 97868346441776) (lf 97318121808009) (lf 97318121808009)) (lf 1007709) (lf 3391773) (lf 11544100904))) (node (node (node (lf 4630814725) (lf 139650862661696) (lf 4630814725) (lf 4630814725)) (lf 11289920812058490978322) (lf 132506789404841) (lf 3211625)) (node (node (lf 1225023082331209736) (lf 846773496096096264) (lf 1225023082331209736) (lf 1225023082331209736)) (lf 35738356244511) (lf 13577312605488510795824) (lf 12885426211)) (node (node (lf 88255274414891845003001860) (lf 1540256) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (lf 15906513037) (lf 17114816755) (lf 864790088797028380)) (node (node (lf 8633913990596238000266) (lf 130853695766576) (lf 8633913990596238000266) (lf 8633913990596238000266)) (lf 6510321693) (lf 3211559) (lf 864783493874843688))) (node (node (node (lf 11208302727) (lf 16912449620) (lf 11208302727) (lf 11208302727)) (lf 64324987412501) (lf 16040943787) (lf 3408249)) (node (node (lf 2080563219) (lf 7674638245168773726220) (lf 2080563219) (lf 2080563219)) (lf 1144019871287689374) (lf 1990771) (lf 983107)) (node (node (lf 10847144904496058220550) (lf 96768029491236) (lf 10847144904496058220550) (lf 10847144904496058220550)) (lf 131405666967695) (lf 1139548160517701820) (lf 1144016568389681180)) (node (node (lf 103915460010125) (lf 13154877508) (lf 103915460010125) (lf 103915460010125)) (lf 942183) (lf 3227961) (lf 16107536496))) (node (node (node (lf 13624254603) (lf 102261024522298) (lf 13624254603) (lf 13624254603)) (lf 35737953542185) (lf 139104127590573) (lf 3506559)) (node (node (lf 12550627475) (lf 846766899831537684) (lf 12550627475) (lf 12550627475)) (lf 565315) (lf 68727329300565) (lf 13087014996)) (node (node (lf 31339370061861) (lf 7674638259462424887334) (lf 31339370061861) (lf 31339370061861)) (lf 7584096337) (lf 3227907) (lf 11544018974)) (node (node (lf 16040583345) (lf 134154378182736) (lf 16040583345) (lf 16040583345)) (lf 7315693637) (lf 3195205) (lf 139649520484472)))) (node (node (node (node (lf 1597579) (lf 12483035194) (lf 1597579) (lf 1597579)) (lf 1369155863667154984) (lf 15638257831) (lf 3440993)) (node (node (lf 3288457229) (lf 138546787582036) (lf 3288457229) (lf 3288457229)) (lf 106115557187757) (lf 1974385) (lf 12080021539)) (node (node (lf 12886220958) (lf 1044926383753330726) (lf 12886220958) (lf 12886220958)) (lf 1663051) (lf 2056315) (lf 837761893560287260)) (node (node (lf 792726454291169416) (lf 936852088397889584) (lf 792726454291169416) (lf 792726454291169416)) (lf 1007643) (lf 3359007) (lf 105564391079976))) (node (node (node (lf 13221568645) (lf 983112) (lf 13221568645) (lf 13221568645)) (lf 133603213598867) (lf 1080992019110461608) (lf 3195245)) (node (node (lf 12013707411) (lf 1044938476770623496) (lf 12013707411) (lf 12013707411)) (lf 1432213955031851066) (lf 132507192107217) (lf 13826023502)) (node (node (lf 99517145063557) (lf 15839002732) (lf 99517145063557) (lf 99517145063557)) (lf 1062970472298791108) (lf 16846250171) (lf 12482723868)) (node (node (lf 130304007577771) (lf 134152364916786) (lf 130304007577771) (lf 130304007577771)) (lf 2072797) (lf 3162411) (lf 9371810772940340330536))) (node (node (node (lf 4899020807) (lf 16912449632) (lf 4899020807) (lf 4899020807)) (lf 64324987297813) (lf 13429788193594314408036) (lf 3187075)) (node (node (lf 1319061) (lf 127552744914956) (lf 1319061) (lf 1319061)) (lf 175926223028272) (lf 16443662515) (lf 17046683683)) (node (node (lf 1035920284480454790) (lf 1044925280483213348) (lf 1035920284480454790) (lf 1035920284480454790)) (lf 130855844044942) (lf 14093884496544902529118) (lf 113256140750876)) (node (node (lf 8707709976289488486564) (lf 15839232108) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 1990885) (lf 3506491) (lf 102266124697658))) (node (node (node (lf 1946263563) (lf 1144016568390189114) (lf 1946263563) (lf 1946263563)) (lf 1405158271937314856) (lf 1957999) (lf 1335324)) (node (node (lf 10478164980977407000588) (lf 97866467393556) (lf 10478164980977407000588) (lf 10478164980977407000588)) (lf 1613893) (lf 139104664461493) (lf 139651063988308)) (node (node (lf 57728185999397) (lf 1044926379994841126) (lf 57728185999397) (lf 57728185999397)) (lf 680003) (lf 3350935) (lf 98966650126366)) (node (node (lf 16040419495) (lf 134155988795496) (lf 16040419495) (lf 16040419495)) (lf 6778560549) (lf 3424585) (lf 113261777895476)))) (node (node (node (node (lf 872488965) (lf 139650460008506) (lf 872488965) (lf 872488965)) (lf 12953460905) (lf 62129454243913) (lf 3539297)) (node (node (lf 5436219407) (lf 6493884492663606050824) (lf 5436219407) (lf 5436219407)) (lf 139100906021037) (lf 62129856913489) (lf 1080971125033140276)) (node (node (lf 417827) (lf 103365905481776) (lf 417827) (lf 417827)) (lf 1695947) (lf 8389615675) (lf 1080956277062172700)) (node (node (lf 1400875) (lf 8707800048277673082928) (lf 1400875) (lf 1400875)) (lf 1810587) (lf 3522847) (lf 11275272232))) (node (node (node (lf 11074183301) (lf 13825212494) (lf 11074183301) (lf 11074183301)) (lf 8929061900174174208146) (lf 7449976939) (lf 3285391)) (node (node (lf 46731190509587) (lf 7010402336126691033100) (lf 46731190509587) (lf 46731190509587)) (lf 140200686117051) (lf 132507057856721) (lf 786467)) (node (node (lf 6641602578041397330052) (lf 747687701855387684) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 1062970471896088716) (lf 1711436586065756252) (lf 786460)) (node (node (lf 103915460059277) (lf 12751192120) (lf 103915460059277) (lf 103915460059277)) (lf 778271) (lf 3326251) (lf 1134999473396580392))) (node (node (node (lf 92368171745412) (lf 139654083887216) (lf 92368171745412) (lf 92368171745412)) (lf 134702322573477) (lf 16980484331) (lf 3416479)) (node (node (lf 1269787) (lf 7010555459613533536270) (lf 1269787) (lf 1269787)) (lf 106115557105825) (lf 68727597867123) (lf 105557948629027)) (node (node (lf 22542605918217) (lf 104464611000356) (lf 22542605918217) (lf 22542605918217)) (lf 62127843434569) (lf 17114808558) (lf 139646433230876)) (node (node (lf 8707709976289488437388) (lf 134153170223166) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 1892547) (lf 3350935) (lf 1144016571477246010))) (node (node (node (lf 94567463469188) (lf 1135012667535720512) (lf 94567463469188) (lf 94567463469188)) (lf 11585104751532957909018) (lf 69826438291535) (lf 139651063988252)) (node (node (lf 1302559) (lf 12617678868) (lf 1302559) (lf 1302559)) (lf 125357547602052) (lf 134706416615604) (lf 131954482544752)) (node (node (lf 57727649128457) (lf 8560226090190170095654) (lf 57727649128457) (lf 57727649128457)) (lf 12544308438262509879316) (lf 3293453) (lf 10603888670)) (node (lf 12819161231) (lf 15638241445) (lf 3359055) (lf 12080578612))))) (node (node (node (node (node (lf 90119) (lf 9298023803242437673012) (lf 90119) (lf 90119)) (lf 1071953479747289230) (lf 16443547813) (lf 3359063)) (node (node (lf 10671480971) (lf 1135012667535818816) (lf 10671480971) (lf 10671480971)) (lf 103916399648923) (lf 17114734831) (lf 107214464712756)) (node (node (lf 105014166282383) (lf 129752305074196) (lf 105014166282383) (lf 105014166282383)) (lf 44535120437257) (lf 8121147495) (lf 810734797835190300)) (node (node (lf 97318121824393) (lf 11408965674) (lf 97318121824393) (lf 97318121824393)) (lf 581655) (lf 3277077) (lf 139648580960286))) (node (node (node (lf 4630618117) (lf 131954281152576) (lf 4630618117) (lf 4630618117)) (lf 132504104607917) (lf 66527500509225) (lf 3309923)) (node (node (lf 1225023080049508360) (lf 90169080578056) (lf 1225023080049508360) (lf 1225023080049508360)) (lf 1135012671898730676) (lf 62129722499121) (lf 12483584058)) (node (node (lf 10773132748219717271556) (lf 1310776) (lf 10773132748219717271556) (lf 10773132748219717271556)) (lf 15906513093) (lf 16980599027) (lf 131952938975260)) (node (node (lf 11611234443) (lf 127555160834096) (lf 11611234443) (lf 11611234443)) (lf 1810525) (lf 3309861) (lf 9371783751342576058408))) (node (node (node (lf 4764803079) (lf 786516) (lf 4764803079) (lf 4764803079)) (lf 64325255864371) (lf 7449960491) (lf 3506545)) (node (node (lf 12147925139) (lf 91268860657676) (lf 12147925139) (lf 12147925139)) (lf 17114325179) (lf 1085498367919390896) (lf 16107724912)) (node (node (lf 1324080283297005574) (lf 792723698129174564) (lf 1324080283297005574) (lf 1324080283297005574)) (lf 100948774286038799349235726) (lf 1139548161054703836) (lf 102261024309276)) (node (node (lf 103915728511117) (lf 16375513144) (lf 103915728511117) (lf 103915728511117)) (lf 843877) (lf 3162419) (lf 13825835086))) (node (node (node (lf 9597722763) (lf 864793391090106426) (lf 9597722763) (lf 9597722763)) (lf 1098981675319574676) (lf 139104396091565) (lf 3383707)) (node (node (lf 10671579283) (lf 127552879132686) (lf 10671579283) (lf 10671579283)) (lf 106115624206496) (lf 68727597867093) (lf 131954482479176)) (node (node (lf 31338833174537) (lf 129753378816036) (lf 31338833174537) (lf 31338833174537)) (lf 62128917192777) (lf 3162371) (lf 6862945487022662680606)) (node (node (lf 12819243175) (lf 8781713142954398154832) (lf 12819243175) (lf 12819243175)) (lf 7047258181) (lf 3522881) (lf 139649520484448)))) (node (node (node (node (lf 1597573) (lf 12482838586) (lf 1597573) (lf 1597573)) (lf 62126769446953) (lf 7047274535) (lf 3318163)) (node (node (lf 13892837519) (lf 1135012667536113728) (lf 13892837519) (lf 13892837519)) (lf 9224227824150619963546) (lf 16040911055) (lf 11543707683)) (node (node (lf 104464343359630) (lf 1044925284241702948) (lf 104464343359630) (lf 104464343359630)) (lf 12101424440460528091144) (lf 1693419988264583224) (lf 86869471903772)) (node (node (lf 128104984289445) (lf 936845484885475376) (lf 128104984289445) (lf 128104984289445)) (lf 761883) (lf 3440925) (lf 94569275260968))) (node (node (node (lf 9463472261) (lf 688200) (lf 9463472261) (lf 9463472261)) (lf 102816485367955) (lf 132506789388457) (lf 3309929)) (node (node (lf 1812111379) (lf 7010555456314998652936) (lf 1812111379) (lf 1812111379)) (lf 69823350956091) (lf 13577312605488242360368) (lf 12886237248)) (node (node (lf 10773348927598900822020) (lf 12751994942) (lf 10773348927598900822020) (lf 10773348927598900822020)) (lf 15906611397) (lf 17114816747) (lf 98962489376796)) (node (node (lf 97318390292645) (lf 11945836594) (lf 97318390292645) (lf 97318390292645)) (lf 8389369941) (lf 3227943) (lf 8855301938875533361192))) (node (node (node (lf 11208351879) (lf 17046683732) (lf 11208351879) (lf 11208351879)) (lf 31339638464533) (lf 1941613) (lf 3424633)) (node (node (lf 2080563207) (lf 96766418878476) (lf 2080563207) (lf 2080563207)) (lf 1581121) (lf 7852679219) (lf 1597560)) (node (node (lf 11342766215) (lf 97867541135396) (lf 11342766215) (lf 11342766215)) (lf 130855844045002) (lf 9335178535360133824700) (lf 105559559241756)) (node (node (lf 130304812884133) (lf 1044949475376562256) (lf 130304812884133) (lf 130304812884133)) (lf 106994141370981130044981282) (lf 3277113) (lf 1409144))) (node (node (node (lf 11476885643) (lf 1144016568389894202) (lf 11476885643) (lf 11476885643)) (lf 66524816023605) (lf 15906676909) (lf 3539327)) (node (node (lf 12550627467) (lf 90169885884436) (lf 12550627467) (lf 12550627467)) (lf 614467) (lf 68727329169461) (lf 131954482479188)) (node (node (lf 26940786647049) (lf 8560081975002093977638) (lf 26940786647049) (lf 26940786647049)) (lf 16174948559) (lf 3252619) (lf 837764099294576670)) (node (node (lf 16040468623) (lf 8781713156148537688168) (lf 16040468623) (lf 16040468623)) (lf 7315693605) (lf 3227973) (lf 102266661453876)))) (node (node (node (node (lf 1597587) (lf 131953878499386) (lf 1597587) (lf 1597587)) (lf 11879686313) (lf 16040911015) (lf 3473761)) (node (node (lf 5435940877) (lf 1540179) (lf 5435940877) (lf 5435940877)) (lf 139101174472891) (lf 62129856946281) (lf 12080144436)) (node (node (lf 303139) (lf 11141382182) (lf 303139) (lf 303139)) (lf 7181295691) (lf 8523849851) (lf 864783491727163420)) (node (node (lf 1044931881915957412) (lf 1044938479454978096) (lf 1044931881915957412) (lf 1044931881915957412)) (lf 104576584825608356753915930) (lf 3408159) (lf 11274977320))) (node (node (node (lf 10000375941) (lf 16912449608) (lf 10000375941) (lf 10000375941)) (lf 837768498751226002) (lf 128108541542568) (lf 3244397)) (node (node (lf 12013756563) (lf 12617580552) (lf 12013756563) (lf 12013756563)) (lf 1432213954964701214) (lf 132507192107185) (lf 688163)) (node (node (lf 99517413499013) (lf 15973220462) (lf 99517413499013) (lf 99517413499013)) (lf 990906280788394124) (lf 2072701) (lf 12885426204)) (node (node (lf 103915460059301) (lf 114361826410552) (lf 103915460059301) (lf 103915460059301)) (lf 794719) (lf 3195179) (lf 92367030583336))) (node (node (node (lf 4899282953) (lf 17046683744) (lf 4899282953) (lf 4899282953)) (lf 103915996995749) (lf 1639371844329750628) (lf 3219847)) (node (node (lf 1220745) (lf 129751768203276) (lf 1220745) (lf 1220745)) (lf 1441187619047669808) (lf 16846315699) (lf 17046986878)) (node (node (lf 1384489) (lf 11006312484) (lf 1384489) (lf 1384489)) (lf 130855776895118) (lf 14093884496544902398014) (lf 1080977167783411740)) (node (node (lf 8707655931444491223180) (lf 15973449838) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 1876163) (lf 3211583) (lf 102266124894266))) (node (node (node (lf 1946263557) (lf 9372080998813587701818) (lf 1946263557) (lf 1946263557)) (lf 1405189058262892584) (lf 69826572574827) (lf 1597468)) (node (node (lf 1279072873654468628) (lf 103364025581588) (lf 1279072873654468628) (lf 1279072873654468628)) (lf 55531042054213) (lf 138554908754148) (lf 131954482479200)) (node (node (lf 57727112224777) (lf 11140530214) (lf 57727112224777) (lf 57727112224777)) (lf 64327135043605) (lf 3178765) (lf 810734802398773278)) (node (node (lf 12819193999) (lf 130857722298476) (lf 12819193999) (lf 12819193999)) (lf 15906709733) (lf 3457353) (lf 12080283700)))) (node (node (node (node (lf 2483101701) (lf 12885491776) (lf 2483101701) (lf 2483101701)) (lf 16174686377) (lf 66528037642341) (lf 3162467)) (node (node (lf 3288440841) (lf 7010393326728413020168) (lf 3288440841) (lf 3288440841)) (lf 106115557138605) (lf 62129856913457) (lf 107214464286772)) (node (node (lf 1351843) (lf 11812470832) (lf 1351843) (lf 1351843)) (lf 14027415693) (lf 8523833403) (lf 92367030124572)) (node (node (lf 1342130966965346338) (lf 8781587024572645507120) (lf 1342130966965346338) (lf 1342130966965346338)) (lf 2056395) (lf 3178789) (lf 138549740404776))) (node (node (node (lf 13221666949) (lf 131955220676686) (lf 13221666949) (lf 13221666949)) (lf 1089973376418857106) (lf 8255283307) (lf 3342703)) (node (node (lf 46731190509573) (lf 7674485122781442850828) (lf 46731190509573) (lf 46731190509573)) (lf 12953575583) (lf 132507057856689) (lf 1335392)) (node (node (lf 8412526040113757855906) (lf 7674593222366639472676) (lf 8412526040113757855906) (lf 8412526040113757855906)) (lf 1062970472298741900) (lf 1711436586065690716) (lf 16107044892)) (node (node (lf 130303739125901) (lf 13153894456) (lf 130303739125901) (lf 130303739125901)) (lf 1585320401457348688) (lf 3178801) (lf 12081004596))) (node (node (node (lf 1006739467) (lf 16912449656) (lf 1006739467) (lf 1006739467)) (lf 134702322573461) (lf 139104127639725) (lf 3441021)) (node (node (lf 2080612379) (lf 7674638246268285353998) (lf 2080612379) (lf 2080612379)) (lf 869299194305052832) (lf 68727329415253) (lf 927847087293972544)) (node (node (lf 57727112241189) (lf 107763145932836) (lf 57727112241189) (lf 57727112241189)) (lf 5436465225) (lf 17114808510) (lf 138546787581980)) (node (node (lf 11879669927) (lf 127556503011396) (lf 11879669927) (lf 11879669927)) (lf 1990851) (lf 3375425) (lf 11543511112))) (node (node (node (lf 1171471) (lf 927847082797678656) (lf 1171471) (lf 1171471)) (lf 11585104751532957843482) (lf 13503521126143666995278) (lf 10940039198)) (node (node (lf 10551960965571011592206) (lf 104463537258516) (lf 10551960965571011592206) (lf 10551960965571011592206)) (lf 5302198343) (lf 1135041812513980596) (lf 1135039060579942512)) (node (node (lf 57728185999369) (lf 114360350015526) (lf 57728185999369) (lf 57728185999369)) (lf 974931) (lf 3490065) (lf 10603986974)) (node (lf 16040583335) (lf 16443613413) (lf 3457359) (lf 138550545711156))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 1144013269855109172) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 1071961176731369614) (lf 15369543845) (lf 3359067)) (node (node (lf 13892706443) (lf 105561170116672) (lf 13892706443) (lf 13892706443)) (lf 7010609527555859234970) (lf 16175194319) (lf 1409059)) (node (node (lf 87971601793166) (lf 134150351650836) (lf 87971601793166) (lf 87971601793166)) (lf 57729259970569) (lf 8523800691) (lf 10603446300)) (node (node (lf 128104984289447) (lf 12617859114) (lf 128104984289447) (lf 128104984289447)) (lf 974871) (lf 3293463) (lf 837756400163045406))) (node (node (node (lf 2483200005) (lf 12885884992) (lf 2483200005) (lf 2483200005)) (lf 1080969475564863656) (lf 108807751488355205487820840) (lf 3342691)) (node (node (lf 1225023082331226124) (lf 846767998537875464) (lf 1225023082331226124) (lf 1225023082331226124)) (lf 1135012671898681516) (lf 62129454063665) (lf 12482797626)) (node (node (lf 10773348927599102173218) (lf 104466222415934) (lf 10773348927599102173218) (lf 10773348927599102173218)) (lf 14027366541) (lf 16980599019) (lf 12080021532)) (node (node (lf 15772000427) (lf 8781713125362212110384) (lf 15772000427) (lf 15772000427)) (lf 6510321749) (lf 3326245) (lf 864783492264230952))) (node (node (node (lf 2617368583) (lf 16107044948) (lf 2617368583) (lf 2617368583)) (lf 29140480991253) (lf 7181262891) (lf 3252619)) (node (node (lf 12147925125) (lf 93467883945996) (lf 12147925125) (lf 12147925125)) (lf 140200551866527) (lf 1085498367650955440) (lf 983075)) (node (node (lf 1324114368224616482) (lf 7674638258362913259556) (lf 1324114368224616482) (lf 1324114368224616482)) (lf 100949364644900102929465358) (lf 1139548161054703804) (lf 102262634922012)) (node (node (lf 130304812916909) (lf 936853188714823742) (lf 130304812916909) (lf 130304812916909)) (lf 876645) (lf 3227955) (lf 1409108))) (node (node (node (lf 10403029131) (lf 9298023806540972556346) (lf 10403029131) (lf 10403029131)) (lf 1098977826827436180) (lf 16175177901) (lf 3408255)) (node (node (lf 10671579275) (lf 129751902421006) (lf 10671579275) (lf 10671579275)) (lf 106115489988768) (lf 68727597867061) (lf 13087211592)) (node (node (lf 57728185999399) (lf 134151425392676) (lf 57728185999399) (lf 57728185999399)) (lf 6510223433) (lf 3187075) (lf 7084306415907579953182)) (node (node (lf 11879637135) (lf 129756331606096) (lf 11879637135) (lf 11879637135)) (lf 7047258149) (lf 3547567) (lf 131952939040880)))) (node (node (node (node (lf 1138823) (lf 113262180548666) (lf 1138823) (lf 1138823)) (lf 7583703081) (lf 7449927719) (lf 3375457)) (node (node (lf 927828394254614662) (lf 113257751511118) (lf 927828394254614662) (lf 927828394254614662)) (lf 9224227823600260169882) (lf 17114718415) (lf 13087637624)) (node (node (lf 104464276209806) (lf 11007164452) (lf 104464276209806) (lf 104464276209806)) (lf 12101532530700077023240) (lf 1693419988264484920) (lf 1134993975837704220)) (node (node (lf 128104447385737) (lf 1044931877552980016) (lf 128104447385737) (lf 128104447385737)) (lf 1007691) (lf 3490077) (lf 98967321215016))) (node (node (node (lf 10000343173) (lf 786504) (lf 10000343173) (lf 10000343173)) (lf 133603213615283) (lf 131957033582820) (lf 3342697)) (node (node (lf 3422724115) (lf 96766150443016) (lf 3422724115) (lf 3422724115)) (lf 69823350956063) (lf 13577312604388730732592) (lf 13087801408)) (node (node (lf 99517413531813) (lf 13154648132) (lf 99517413531813) (lf 99517413531813)) (lf 14832672909) (lf 17114816699) (lf 1135006070465789980)) (node (node (lf 103915728511147) (lf 12617924658) (lf 103915728511147) (lf 103915728511147)) (lf 6241820701) (lf 3260711) (lf 864783495485456424))) (node (node (node (lf 91268995678343) (lf 16107044960) (lf 91268995678343) (lf 91268995678343)) (lf 64325255864357) (lf 68727060930667) (lf 3449251)) (node (node (lf 1252017190627065862) (lf 9395699724) (lf 1252017190627065862) (lf 1252017190627065862)) (lf 35738356228145) (lf 7986896947) (lf 16912769148)) (node (node (lf 15503532199) (lf 103365099323428) (lf 15503532199) (lf 15503532199)) (lf 114363102478478) (lf 1139544861982818492) (lf 105561169854492)) (node (node (lf 130303739076749) (lf 13960183888) (lf 130303739076749) (lf 130303739076749)) (lf 1892581) (lf 3359035) (lf 16912842876))) (node (node (node (lf 13624500363) (lf 102262635233338) (lf 13624500363) (lf 13624500363)) (lf 66524279119913) (lf 16980484269) (lf 13087211555)) (node (node (lf 837756402512576650) (lf 93468420816916) (lf 837756402512576650) (lf 837756402512576650)) (lf 1614019) (lf 64328208916533) (lf 13087211604)) (node (node (lf 57727649128485) (lf 96768163708966) (lf 57727649128485) (lf 57727649128485)) (lf 16107839694) (lf 3293443) (lf 94568604172318)) (node (node (lf 12819194023) (lf 129757942218856) (lf 12819194023) (lf 12819194023)) (lf 7852564549) (lf 3293509) (lf 105565196386356)))) (node (node (node (node (lf 7158066364012550996100) (lf 12483231802) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 12953460909) (lf 1908841) (lf 3490145)) (node (node (lf 3288457225) (lf 1540191) (lf 3288457225) (lf 3288457225)) (lf 103916399665325) (lf 62129856946257) (lf 107214463991860)) (node (node (lf 319523) (lf 11409817642) (lf 319523) (lf 319523)) (lf 5302214667) (lf 8389615731) (lf 92364614205468)) (node (node (lf 1044931881915957384) (lf 12617908272) (lf 1044931881915957384) (lf 1044931881915957384)) (lf 1810635) (lf 3473695) (lf 11275075624))) (node (node (node (lf 11074117765) (lf 17046683720) (lf 11074117765) (lf 11074117765)) (lf 1089973376486105250) (lf 131957033582760) (lf 3309933)) (node (node (lf 97866870849683) (lf 114358336749576) (lf 97866870849683) (lf 97866870849683)) (lf 12953575611) (lf 132507192074449) (lf 688195)) (node (node (lf 125906229502117) (lf 16375873652) (lf 125906229502117) (lf 125906229502117)) (lf 1062963874826322060) (lf 68727732084845) (lf 589852)) (node (node (lf 95119232770189) (lf 134153036005432) (lf 95119232770189) (lf 95119232770189)) (lf 778319) (lf 3244331) (lf 1134999473396383784))) (node (node (node (lf 11342520455) (lf 16107110512) (lf 11342520455) (lf 11342520455)) (lf 134702859460787) (lf 1639378441399517284) (lf 3375485)) (node (node (lf 1319049) (lf 134149814779916) (lf 1319049) (lf 1319049)) (lf 175926222979120) (lf 137455330025650) (lf 17046683715)) (node (node (lf 26940786663461) (lf 1098981674178215972) (lf 26940786663461) (lf 26940786663461)) (lf 1712209) (lf 14093884496544365527102) (lf 8053850140)) (node (node (lf 8707709976289488486540) (lf 16376103028) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 1925351) (lf 3244351) (lf 1080966176693944378))) (node (node (node (lf 1206980094170578948) (lf 927847081589669952) (lf 1206980094170578948) (lf 1206980094170578948)) (lf 1531963) (lf 69826572574799) (lf 13087211548)) (node (node (lf 1279072873654468620) (lf 9932570644) (lf 1279072873654468620) (lf 1279072873654468620)) (lf 11953940559313576148996) (lf 1135041812513980596) (lf 13087211616)) (node (node (lf 31339370061833) (lf 882808892198256678) (lf 31339370061833) (lf 31339370061833)) (lf 12544308438262509879364) (lf 3195149) (lf 102265185058846)) (node (lf 16040583339) (lf 16443580645) (lf 3244363) (lf 12080382004)))) (node (node (node (node (lf 4630585349) (lf 113262583201856) (lf 4630585349) (lf 4630585349)) (lf 16174817457) (lf 66528037642313) (lf 3195235)) (node (node (lf 5435924489) (lf 6493893499862860808200) (lf 5435924489) (lf 5435924489)) (lf 139101174472885) (lf 62129856716849) (lf 1135014320561684532)) (node (node (lf 1368227) (lf 11946688562) (lf 1368227) (lf 1368227)) (lf 15906463941) (lf 8255332411) (lf 1134999473395925020)) (node (node (lf 1342130965958639626) (lf 114361021104176) (lf 1342130965958639626) (lf 1342130965958639626)) (lf 1663131) (lf 3195173) (lf 139649252048936))) (node (node (node (lf 13221798021) (lf 13825409102) (lf 13221798021) (lf 13221798021)) (lf 1482805) (lf 7315742795) (lf 3375473)) (node (node (lf 46732801187861) (lf 81373255860236) (lf 46732801187861) (lf 46732801187861)) (lf 17114341567) (lf 132506789224625) (lf 786499)) (node (node (lf 8412490009117514285188) (lf 8560036937906308562980) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 1695823) (lf 1711436585663037532) (lf 983068)) (node (node (lf 103915728511141) (lf 13959299128) (lf 103915728511141) (lf 103915728511141)) (lf 1585320401457348688) (lf 3211569) (lf 12483657786))) (node (node (node (lf 2885787659) (lf 17046683768) (lf 2885787659) (lf 2885787659)) (lf 134702322458773) (lf 15906726061) (lf 3506557)) (node (node (lf 1946378259) (lf 96766553096206) (lf 1946378259) (lf 1946378259)) (lf 106115624304816) (lf 68727329415221) (lf 1080969474624847936)) (node (node (lf 31339370061863) (lf 8560226089090658467876) (lf 31339370061863) (lf 31339370061863)) (lf 62128917192783) (lf 140204511707326) (lf 139646433427484)) (node (node (lf 12819243179) (lf 8707908152260916215888) (lf 12819243179) (lf 12819243179)) (lf 8929278100447367282850) (lf 3408193) (lf 11543707720))) (node (node (node (lf 2080497675) (lf 927847084408291392) (lf 2080497675) (lf 2080497675)) (lf 11585104749883086422042) (lf 16175194347) (lf 13087522846)) (node (node (lf 10551960982613777399830) (lf 107762072190996) (lf 10551960982613777399830) (lf 10551960982613777399830)) (lf 6912860231) (lf 138554908639412) (lf 138551552344184)) (node (node (lf 97318121824421) (lf 127554489745446) (lf 97318121824421) (lf 97318121824421)) (lf 679959) (lf 3522833) (lf 131951999451166)) (node (lf 16040386703) (lf 15906676933) (lf 3391829) (lf 139650057355316))))))
set_option maxRecDepth 524288 in
private def p18092 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x156e1ac8ad8899f133c2ad87c10f92148c3c583b5075617cc10683c10c2e18642f1864505a60b5c15482710ac61f7c3c684730c930d9425645f38fca1f9a09ec11d0279133e3e4855b0f822ae43c587d3099e1fac13885f28a4f149c29283de8be70ed454d86170c32178c32885f3099e0b5c10687e88be71f5c3ed84210a06143a2b6c64f0be5156e3e08ab90f1615b4291855a8bcf186c54585918bce16422b6c649076a15b43e946498c921f723e9cae70fa51f961388ac28fc7148c2c547d587721f8a324c6490fa91f8e28e8aa48c931f8c3f2842504e2140c28e82ad0a1e1924331c6650772198c2aa458b890a2b7a2b6c4cf0fd609c455b44cf81c20eac1da851d055a0f0430786110c2e199432d86190b9e198c2c585e304f609f42aa8557151603dc569811b015e133c222856c95cf0ed43ec87db04e22a6c212850315cb29742874ae1875614740708ae095c71474570c2b114d12b7e164855e86f30dc41bc42d584e2082c16a4add841609c44c84adb8846269256cc2fd061d2b5e05f80f48b1b02fc2c6456f800e18342b74ad58a522b5255ccab90f992b4e13582d095732ae43e080fb02262b4a56ac2c50c852b4e3c5827112492b461b880b906f52b3e308865b0b1603da566c0b900e203ca565c2991255180e30c86028aff179c2bf45fb8cca17ea564c393071603d2125c24b01e92b1e1b880bf09d20ebc1bd4ac5884a015417e835d061d29fe1da8a9b14fe11a255ccab905321ef43e0878b04d61f243c58ac3876a2ada321c4850abd1906321864095830ecc2318544957f0ecc2a24ab995722afc3b54aa1876a2a8255fc529058e03a414680e9058e043c0fc8a0495732ae43e64abd8766152a55cc7d115721f0255dc6170c32178c16b4ab98f1609c41dc87c9156f2a6c30b86190bc62ad610582d695432a8454d4a5b8776296a4ffc2b1077227fa532ca650a1929ce1dc8a729567139c3024ab1843e0b7a557c39f06752a661da83a90a2a2a62556c0bf075e13a42c64aab89ce14ea554ca950a1527fe4ff80fe954f0dc4272837a954b140c1568a7294b329641694aa381260b4a532c5ff0c9518161da83a914c9174632d85d087130bf4332860507112a8653f82d48bcb179c2f246698cd217f632185fc953f148c2ae4a9d89ce143254dc3ab07812a662aa8a7d07810ef61b283bc952f104c2194a9587060c3a311c5cd079a18ec311413d87f604f2549c367077d0ae615c89fa9523178c30c86170781166e2f3859a8b2717742f186650c32164c30b80ff071a0f0252dca5b01fd296652c8662951f0b0c4fd452d8a5a14ac1ef44d78a56135a546c6190c2d08d605982349517038407a4a8985520b4a543c2c90ab9292620883f514911226244848b07bd156e242855a8b1b0dc42c644fd87ee13f2542c51b0a7529a61dc83c10c1e19942c9866314d12a0e4478a8185a229fe30b86190bc529f63078a7b8cca198a53cc52914ef0ecc231854a94eb02fc5364a738aaa198c33285dd05a1298e1dd83a914c6295a538c65b0cb119761dd82ab01c603fa300c65d0c020dea537c53b1412223a300c64f0c0129b61d78a6b86e20dec507888e94d303fc1c3855494cf0b142ae458d86f61804327858d01e9299629d8a638782282650486588b3318642cc4a618cb6162a52fc50d14bb185c30c865094b70b442c98a598cca177252bc5150a75039e0738108825300ac094425d8246097252ac44514a50976059825d144d294e031819e85f30bac17c4a51867a16722f7c60d0bdd293e2d4859c865f0cbc1d14a4d8882115a525c05f00ed27e609189f8949312c42194a478b7a128c10940ed81da03ac00b4a45856e0a1a2bbc6550aed290e1d985488c7316dc2d681488acb15940034147822e103c0a3428b81d60a2a2b4c569000d0fbe3238634865b0bac1f7837505f10c7e196831f0745171632985c48b8f0e7419c454f8b8e191c2db45478a8e0e642a745b3882210c22b6c05f033e16dc2b685c70455159e220811900be159a005c11d0015159e22a86310ace16cc0cf45738ae618e22d4c6530b51290608e803f080e050251fc63108a916b62b685ac947b28ec22085bb0c4f0f342b98626947711040ce4a39842628de2d486530b7928d626984f6946716ac2dac6550b6915d619e857494630bbc01f840705f528be08b8146867b194c2d94337867a0e5c19b4a2d88ae01dc515c6370af718342bd4a298c8e17b2513c4d30475289608e803f080e04fa511c6350b43191c2d04a2187da009c096400b880a134c11d800b028518862b686210799287e22a8a1d8b66194c31841498232011c0a44a1b8cca164a50cc4d304b613ea508c04314211e363c684230fbd285e0cb8193142b0fec217406f80de0e8a2fac4d307ee13d221cc6430be910de21c83cf086d14ce03481b100f514c6299853107bd284e4fe810f01ce005a508c40d0295283e30885ff8cb617fa506c3ab01e60efc505c58b1413196c3084381870e0e042aa4a078a52068c14d828c940b14bc2af4a0386360cca500c3bb01c6147408089ff8aaa166430c866a8513038413d428785120e8414349fd81ca043a235c3f7085d11a613682d088b7116c23483de88bb117423583de93f703a4084488f876a0e9c1e0406b876a0edc447406780ce01ac1d149f9816608e24fbc1150251) (ReplayFast.packedGroup 6 0x89a20ac41502a505461ed8151002d2f3e025804904092f3622e81a703a51de63bc882b0562202a5e5c5a10785159e1f585669793153c08d4bc788262f160258152978711040cf4bc1887611525dfca4f17592e06091814d17020f7400b4bbd829e06525ddc3a90c792ee615782ad0eed2ede10985c1176b16b45174bb380862e925d8c063033d2ebe021814a94a311140cf412594a204925d6c04717492eae02381449753011c0a54b7188822dc42ce4ba78b3a16a40a24ba5881e052a5d1c45f07bd2e86023894e973f03741d580f2973b183c58c4b9b8c1216c25ccca51033d255e1268956972f00744fb4b9587da2e445c9ca2308a92e4601189f6878b0f141e48454971f017c0cf47df81060d843ef8100937f0bf41ac8344920324044b0824d137d1206240834c971b0fe401982fa97170d641df4b8987562a0654083c0970f190430a4b8587fe100c2a34b8384d22e06059823c8dc71bdc20f86e296ff100409f4b7d84420b7a5bdc21705bd2de613c898696ef15fc30d4b75822204225b9c0e10b192b96120890e8277108457283c081f3062c09d4035806a0322078c0f1071a03e25b8c33d03392dbe1d483be96db134c1fe84f696d70e641cd828c96d30e74199410b81d2042a5b3c0e502112d96276863a96c72c3417b4b6181ca02da5afc1a303ad2d761d98b5b88de152a003c075000d2d66232854a96af068c1434b5590ba13b43fd4b538a061d0a5a8c2bd02190e261db838896730a4c59c4b4f89ce185a5a6c5a10af117ce27385f296970f6427d4b4988ca074a5a3c38b07812d1623781da96870e9c1bd4b41823204a259fc9d7135e09244ac46638cc60efa59ec7d714ad14362868a5d077d2cee281885496730adc59bc1a305192cd611081da96671fec27287fc966303841d880f6965f0dac1df47d387561f4a596c57308a9287622a8a1d033d2cae07080f69407118c50146638cc6183a507ca0f158d2ca61d9846306652c8e1d78b23111d17c6272853a800f01cc17b85f1000d2c9e01b807a964b14542f64b238c2229843e94b1b85222c6a590c22f07bd2c7e17883a2963b13943024b1b843e0adc16f4b19874e0efa58bc4ed1509050e01b81428c0f181c2f782f6962b0c6c0f6834c95df020c577834681fb020c07e4b1384360b7a588ca71075a14ea587c16d13212c362f885a69617146c2fb4af795ee03f2188c37506212c261ec84f6960f282c1e04b0580ca01ea581c60b0a1915962b286309603043c57fc0850112005a52ac36d0636295256fcadf0a992bf629482990a99280e1b68a02947f0f3451f4afb887e17da554c055084a2aa2027c14d009d2be618d83548beb09842fa826895ef0e141a24af5882e142a579c47715e30d241a3838515df0e4407e4aed85521572575c2a915d311cc2b14ae7810618ca571c4730aa50c362b6830c95bf0e7419d4a878a462a1a56cc515156f140c55b4ad385922b46297855c958713645684ab9870e143255bc4770aa5299656384e914c92a961c78552835306a41464a9b8cce29c45004a998a2a140c2a94a9381d2043a548c3f708d60f6427a4a6f8a3a29ae281855494cf140c54c4a55890e0d42529c3a709ca223c5078376947b0eac1e080dd0c1e286c07e4a3b94fa0f02513c50309ff14542aa44f989fe0f4c27c4a2187220d1250cc3bf141e0dea508c3e7141b16844fb4a0187622a123efca1b0ccb183c115465b882e066232ac3b70fbd194e08c8a3c8b1b0ebc2c6464f875229ba2c9c3b50b2519361da8a908c8f0ed4506463d81c62b8a31dc3a714d518ce1588a008c5f0ed4549412987e604a2312c3b51535187e08b8a528c3b05a45084619823228ea1e1c115144104061dd8100828b045c0a2422b876a0f0a08dc11b0455067e08c819e833b04640ce41a18232068217bc2eb05ed049e08a8126825b04540964345876e0d121bdc37106f50dde1b883768aab0ee42aa40fd877603f2081c3bb0205155e1dc85568aa70ee42a94349876e0d221a3c3b7068d04ae08a812a824b045409243958c320e522bec6190af9163e30c858e8ad7191c2b545838c8e160a2e5c6470b9517e632a85f88ad319542b445eb8caa17aa2cfc6550b3d183632a86328c17193c32645878cb6161a2fbc6650bed173e33285ce8bb7176c31e46098bb618ba2f8c5db0be10c663068318819f183406745cd8c7617322c2c63b0b090f3632983cc8acb194c2b243cd8c3a0f32303c625079917e630f83cc872b182c1ca45f78c0e0e522c3c60907290c662fc83188ae317dc18c40cf8b0e033a003c571000d15ae2b5800693ff147407189fe929f10340a5c11702950ef61da83bc81ff0eec07f43bf876a0efa2acc3b90ab108d60918234865b00a419647eb823229523f4c40514311f960918a268017096c0054143823a050a0a0c11d02810bee17782fa827f047409f413b823a04ea0a9c11f02a506ae09081aa8477048c11d423d824608f211cc123047108de09182368fbf03f41c883448be70ea428a85030be51f761288253129d1806179844d066d17b6276860087df11541f785ec8fb70ec4545464b89da192a300c371076218023ebc6030cbd1f4e06e80f48f1b0fec21946598a2a0ec429d46018a7602fc30046518a5e299a325c3b10b190f061da83c08c2f146c30245f38a1a192c32d86590a75)) (q (ReplayFast.packedGroup 6 0x2372449c3a9074e224a510c5fb1436020c0818101070a2882628c46b083e31422fac5f5033131ae272886c90ef0d8443b4c6986ce0dac43c44a9883e12a2633c33b066e0c6c1b74c658752295a32ac08306c219525dcc12317710d4618d835098c711bc2a64c61941214f2606cc0d109613a43fe4c5f874e0dda62ec2110f95314e1b5836110792a761368a9c95ef0d8404185fb14360e4c1c78af695e7020c5794aef98a62bba62dc5eb0c552bbe1b08aee95e3020c5784c53870a0d22313c4db0c4d308e02a8425061d2e2e0418af6861b0d641868b8a97eb0eac61183be973f107c5fa4a0f98a6199a287c3ab160e2e7a0d4ca0f111d03b607681a9002d03d6287850b04a203d262cc52314ed315e1518c1e98ab0a8c3e04c538ba209f2628c051061d2d5e14d8b56989f00f417d4a37946e05122edc5db0b61192620f8648989b228c487815b122902de06280b6989716343fb419d8bba178c53d8a8d0339312631e8742988f09b43fb4b7d855e2df23f8c26d0fe12e1e5c384ac98830a8c4954c3f826a07420b0c1611765246e167891a987b108410684ac9857048c09082869853148c560443988721852588c51b162117262e482729847184453087d297e7081c026c04d02a52fc609781a3052e074a5c4c41f084a1eb252cc65f151a296a3acc4e50c2d153e52c8bf6833b2d1c53540eb8a9e1d640ce8551059a03ec157892d059629cc3e740b781d602da3acc75915db153c42947598a9e218457680e305561d641d586250c9a183c30882d3143629845b5c1011607024c07b4aed8a9e194440c47598a9e1d02335c2ab1711153e2a78c2b0cd62a3452d873b0b3330ac33685e50cd616643338a61055e1d62551c3ad09ca2a122a7c54f10aa067411f854f15da19445f88813154621142728a010cae198450d85e50eb12bb639d854f833a08fc2a78aed103624ac14b87d095db19440ce823f0a9e296c30d85e50c2229c4530860f14360ea4399881109ca14ec2898aed0eb12aae1ea8016954f0a5c5b5454f94b61844538860f0b9e286c1d480e30a9d2a8e2c886610b12173c50d83b101ba153e155851b150a2fcc32e827d020209ec29e84db087e032c031854e94e70a5c4954871858a092a3acc0dd076203dc2f0caa30201092e14b8b56833b06743fe819d049630ac3358a8d14b61fda1c5c3ad154d092e555819d100e0ea461f8730833b1784157819d18820abc496826d0faa140c438875901ba11a44958b0314e6177c140838b14c2092c48f45e1955621840cec4e715560b34136892b18520a9415385e114b6181430886130c361464538860b0bca14e428882d707c6128c22a8631067a067461e45e198461782622c3ad15092aae55587fd155619443f6851b0fee310e6068604861b0c343094c4194fe1d0255cc5130c092aae136892494b70ea41e045e189ce09b416885e10c162ae4555838d14b5153e08d854f033d30fe06e87f714d21ffa61ec1a3122d30ee48e88a302da243a2c6c4e90b192dae0d18b6a8b1b03742c64c3984da1fd209dc503027530de210841f0f4d30d6138879696070abc28182d116061782619c9b111fa091c4ad4c3189e613c41ef4afd89b2113457e4c298556038c136846914b630a42f04c2f84da1f52616c41709b2142a615c2af144d30a63058ab8984f107c2574487890e130a612c2150f8121a628a851b10d110be1fa842e98470abc42a4bf18556204a1fec26907fa2fc25acc4f309e21222584c52316b113de1e78b0888630f541ee84f687b70f541ed842e87af062c5ed43d187a20f5c2184c218076050260fc12f04d12e0e5c18262847702cc11d4c1d90260ac442a446b8332064c209846a966b04bc59a4c1b891e28125edc40503822f6a60cc21705b919fe1dd867e982f11340eb4c15880a0502609c4d904520992608c1a30405303e15d8a04981b139427387f4981704d40ed4c09856229ba171c21f05c5301e15f82de980b140c42d4bb9823a09825bec2ab10351e265dc8b7d0f112aae1688a5b0bbe0e4c5388aaa980708343c54c01943629ec080839314d52ffe215842d0a592ff6281882a816f08b405b4b7d85562df25fdc049161700b402d46758cea19cc00b467f81c62c2a11ec26904c2134c11e467d8cfa19fc00b410b8586042a5fcc2ad0e852df615687848c9f13b43274151823e054250cc29d16f9255e1d38a188ae309444ab431985da0c62201c2ed0ae10bee20182fa81f300c407c4129822a04a25fbc51d055a29aa26bc22f09ad0956114827f0336075c12a81d4964702fc5914a698a2a0abc5344bf5877a0d9430a8641095d0ae608882b897e7286c1dd851b0cba038c1bf85f697e309a413084d309e917b632583930bd92fbe0748529138f0ecc1d149b5938e0b3c4da4bed857e2a7a34bcbed0d2e139434f4bed89d2139c37849f389ca27ca4f0c2bf05c9277e4ef8999093227825f5c18b027d2fa61d0854a8dc71b8c37a4be7856215545f2c38701fd2ca61b682ef05e22ca2231c2ef05e20ecc231833a97c711941518546959f0e9c5678b1897c306345ee4bdf825e098a29fc2970346074c12d82868a7314e41c5853e8c3b045c30e4b7f806e2dfa5eec3fb17b700dc09f4bd99576223a5dacbb50b6d2f5e222819c97ab160c2db4bd387f6063c018813e978f06245e34bd1897a) (ReplayFast.packedGroup 6 0x143e287877f0b970b0c549450f8692216c07a873d07560d4c1ab83bf0c1e0abc51085dd107a11cc57c435381ea0d2442d873d109e0eac287877f055e31bc41e8847111e183c08185dd00fa11cc1a94275833e082c2db85cb04e9143e39e80f5109e0d2442d83ab10ae18946028ca30c1e184440a8a7b0bfe03a42878a991986154c42c82a90a26043c423807d011a32a454e8c5318ba029a287c84f10ae143c41e88310e7a0eac1a4885b01ea328c40a80e90586043c03e86250c1e17ec3098c05137e0c4c5f78859136a1f2a287c473032f02341a940f5909e209407a850f14c21cf41d5819701ee18bc2f088148c5f0d2442d862f16a21dfa317cae10e79178639e87cb00e20eac2878a710692216c14982170346075c471844d11ba2162287c73d075618443178830832f1cf406e80e10efe0ae440a40f58e7a20941a4885b01ea20540cb8ae10efd065e40a819710b21cf436186c502220af40468089010a2d9c629801710ae211c11586110bfe2b1c3fc829f018e08f401880d8832f1cf41d5834910b62b843bf808d18a60efc42b861114e2281207ac73d104a0eac1a4885b10ae0f0430d857f0bc203d420b883106ce065c42c851515661e620cbc21b13b20ae43bf82b700fa0a540cb850e93b3068c3e541978a521cf436186c5050e0a3405a88e3014a01440cb87f9017e211a471c0710f9611bc0eb450f8e7a143c03887cb08de2d7a07ac82510ae178439e834905721dfc60280f50f332c4c3fc45e18e7a0ae43bf807d147a0eac1e086130ada0e143cc883106ce308a1a4c5e10692209415c8c97102a2164427885714b228121a4c5e106922b4c40a43498e7a213c1d585e101c232dc30786110c3617ec53085e501ee238c16b8071012602741648ae3109e20c41b3873d075620f41b7830d05fa26fc1a482f3062611cc19a855f8732157a471c73d109e0eac0708cb70c22298407b85e1188a0b3c16480930142238c4ec8cc5811a0dba65bc73d0c4a213a622cc450c2229c43e5885704da1fe410a89970546281442c4c458e7a213c3cc820b10ae2aee31282711575029e05383be953b01c43e5846f05460ecc19b854d05e6136462f4a8980fa024c544810e940b1cf465b8a00872b146c1b884e5072a197c62245e18bc2213a4dac35d0c1615b45628799153a08543fc8297136a264a2f0c77f0bc21cf415f8a9f10b2215c52d861114e20eac50285630a2614ec65bc4e5108d2816239848f0cca20f22f0c77f108e1cf41d5882501ba223c3088a6101ee183c50d861b0bca1cf406e85e10e7a0eac1548cb7140a14bc6624cc7822603aa662caef091e20f256fc3b308de2b7a12fc40504bd31e61f28c78993303a429782c70519187e207844519310f262d4833d02920f2430f4b9b82962e6c2134cc38a0615621aac2c9011a158c1ce835499832bfc0fa8b66832f06640cb8133029a03b25ccc4411966017c5cc4cbf804632f6220805f00ee32ee2ba819e9973048c090828e996f0aac40a47bb89da1eea4dbc211133d06760ce82d28faf139450087d7071523d64dc895902b225e2284c9d70a1227423eec8f50fba26da09ec18d027932d615d8a9e95af0ebc56b40f9837e03e2659c3ed172119a623b866915b132c62818a5c96270a4415b8b128beb016406381330be903d606e83ab078218443098a610c1603d2171c2bd05c532be28d8288995303a46544cad8c9a0b4a655ca01017208a426c826699530b0c5034ca783360752652cc7d0c1d328e51d8bf6924f14a414d854a861b0bf4186460785d6181a48dc92712362482650c2130b8216b45d646398c72187a5d8c4411761327e2e2811a977f017c22081a082570adc125400f977e04aa004c00f0012016a64ec4991781326e24b8bc091ff009c01588fe899b02bc061411b899a046a2d8c5b10b7632660a58005033d325e1608a9e91e70394083424791e6093412389ac91e723dc12088f2992b256447d8247135d324e45a83071395324624e84a313e903be05880ee98f70adc63d4c8f88ee31f2646c4ed16e52dde5308611077d029e5bb80a6879716a42e28baf0796046a505ca0b0fb5297620f83bd14ba142a645c65f151a2c62555c11d15560502644c03107f60502643c2bd05c9321664289a50936267a642c49f093a278a5a8c11116a1308626982368cd319a41a4425f84be3082184c3e3081a0c24250842899070f9430e8c8185ee31fe2f585aa94fb08ac53e8bf698fb17ec53d8aa49413223c5048a0092a705bc5c84945928a254c0b1893a98f7085c14982dc971717ec50d8b8a920f241c4e2824d12cd2a961a4834707062a92332c36115e2199263cc30705ed31de1088abb165d040607182ab0201040e157810296fb022c57c410394f6286c0814af18bf6286c578478996fa1e2253cc29514f1190e15f864294d30ea45344b8181662e02571c48f0ac10c3e107842301520c3c03e838315c60d52630c3a918c12f9e0718a7b143614745f34b9d86c228845ce4c75855e2132639c2f3089a319a577c08306c231bc1df82a90c1e158c50d85fb08e62bba510c3611441040e080810307260e02638c367045531be1b083bf1442183a5a3c48d06a9178e1628a048bbb286c53d85570ab20e4c5f24593855e17742f1859314f62a345a3838098db183c1df48dd8a2a14f245ec8bd013a))) (q (q (ReplayFast.packedGroup 6 0x1f9218ac3150666251c0b1895e866705740ab8998862b25ec4b5816f12790ba618a82e9128a057c0b38948862b0c542fe816b02e625b218ac93b127205e449f42e982ae057442c428f9162056c4aa410187da2e5a07ac5ad0289030e10a8bf080430eac07080210ef6020e155864d0c4a0b4c307861114362984581810080430eac041884d160e0ab428e80e107560ed4416836718e2198c307861b06fa173c53d85e50bee008422185568107020c0d4883881070d841d583bf0c361794070861114c203dc061809301061dec16482d300e218543208a71067e0b34544839b073e0e8407a83490472113457484aa84730dbc19c40f58fc6212c07a8a0081870eac0708361077e184453080f700e229c43078a1b02021dec11c83490fc6212c4248a010a362d3c27181270a790086070851d055a2a2c07b827b04fa0b4401080af00e6090c0cf8bd5018508e61b083bf0c2615b419f849304222124416836f083e2e7c17e8601061506a6247835481eb0aa407a86250c2229c424983a9090a06a429e85130ac506a607d884909ce138c15480f50aa2189430785fb075214dc0d4812710220ad454985d500fa0234306883906c20d1c18a8454824f14dc3088a610c1e173c0708a8b166200840398127088209fc26680af193e16020d4c8490c4a184453883a90a7a139c27180f514c2183c2e7843b0ca220440708a8b16620084039812788aa18c431a833d0b06067c266827e81eb208442486250c2229c43078a7b0d6e0ea44268a670a2a143c6518a990cb2237415480f30ef6204427184db1526023441c847b0f8e194c0d18297130d03ce4248ab30fe901d61d78075017a03ca047c6cd024e08e404786af01f6331a047c6cd047203d42188385144e0f5409380fb0d66004c008808f03521be434c808309ce23a20d4c6250c1e0ba4312860f07560a3c6378af708e611dc154833303522acc37843338d36087c10381a30d090ba638086a115ee2aca07ac0f5144e1b041d5812707aa03ec35980130022023c1478c6f0552087c19940f5870a049c51380dd04721b3435986c101ea1b64368836105d10e16360812707aa1acc60784730cc90cce23983cc85ff278c4f3849513d10ba604186690b2a0e1407e423987aa0ba411c86af0d160a542948465136a2ce211cc1270d6608e436086d9055e0bfc1c68c6e85ff08e436081270d661b6415787de84730f5456a82e8824f1b0433e812704710ae6028865a847319f41ea82391406144c50286d10d722c743664239874a08e407486cd0d660ae417f83dd066619e21eec3dd06661bc21eec6250c2229c42ff8ac707ba106c1618aa70d21106e272865887bb1a5c32c869e87b7145458e43338a2a118c30242ff8dc219c4379870106660bfc33d423984721a2a052c61b0afe0292085c6c502150ae6654868a824f049c15c86a885ff0d841df861b0bca184453885ff0c1e17ec1bb89570a7614e40148393071e146428b83eb159e2a244df834505fe181a1eac1270d510f3610381a30d150a3e1d5836115e231b211cc52f14060b1c07483dd002a2a9c0d18239051d0d6615e8a18866b0b045ba43338de6139438042ef87621f6c2c886611509049e19a812705d30ecc177800d05e2004c1b78332824f0cd41ed86b305d20d641ea86f70cde1b9c44986ff0dde0d7c5b7851b12d2184434e8a6114e22a1429e84eb09ba113c34785650846106c2518683079a04bc2ce8127042a252a2b2c2ef13ba0dd43ed867687ab0f741ea833509ea0f6c2b286e30df227cc37545658d660cd41ac83db06be1594374841f06de278a2b2c6b3066a0d641af83a9077e18445388a8508c7139435c43598dca1bec37a86fd0dda0d6458c84e51622184219ac6b10d661b041ac8493076e0ba451380e1075608ac3088a6114e22a2c07b802100e2118c03983350cde1bfc28d853b0a7a0fa4377837106ea02ec2c3830d062a014c2b28454866b118c36887590d710cce19a833308de01ea51ec2bf16f528ee10b82e49063044441845458742151233ec00d002a004c008867c944f003400a8013002219d2502c529140703a458f49e1853a2cd24ecc18f191126d61cd8be88baf15ac2eb498f83ea0b7a4c6c1ad0cb925ce2208b8e92e3024c47049698752322c58b4951944e139454d49278a3a28ec535491382d625ba484c35f08ee1b0a471c2af0fa1216e0468a5490b305644c7485790ae2eca2a7c2ad0a9d215e5278b96909f0ecc5014847922605cc484483d907a26344b8815712a120f641e894702be24f241ec15902d625aa418c21f190d205610f89e08ff3007c63c45fd92e605bc4b4447187ea12c42384309861217f431447cb805a2c123ccc5a9175d0f2e05783ca8eff061c54b466d881a2e6a32ec03117d517f62d4861c8b372bfc5094597842a07422cac59b0cda165c2fe808308ee2a921c0c6670b2a14741c0865c8e7b2c3409446c59526044a361cca5163118be1d9846f124d1786272863a8bbb0a7460c43538bce0efa1a4c34910b60d4c42c884f01ea1fe428a864f108d143e06e8a6886a7213c423873d075603d43fc888f017e29b430884d914c217fc54580f106f2205403882f30f960a6c56f40f5909e0d2442d835306ae03d439e83ab077e183c287807d020633143bf450f8692216c07a835306ae143c40a8a7d10ad) (ReplayFast.packedGroup 6 0xebc1b888510782183c30885cf14c229c440b80e10a3611ec5958a8b150a146429e807100e602e405d84d909d61154233863104aa0cf42e282671786046c0da8982821319440d4822b0f9a082c1d78851078218445308a71021217345958a85107e0dd404e830d1065042616484850432080c0d4808f0f4604bc2b183a117fe042406b8198845719441d782c903520dc44288595102e314c30780e10a362b3c115845d00e2113411c83990ab91ae64e482cf13711176189831b00d617da1d1c45d01850ca618e832907451a6653886988d6f288c1c646b58bce1eda359c0bf16c91a762378abe8d3332bc65587da8d2f30b40cc4479902211e44224683854224aa240c36d109e2e14240464d84ca2b340eb453b8a7621122e9c19b182d14ee1fe8738824f113409344cf87562cba1fec3fd099e11e2041c0e10756020a267c3fd099e0eac5f6853b0c9a174c3e3829d042e1894308847b1095193654686248a7721243128c0d0a75190e07986428a7718445388a011095133e1fe84cf0d062134088851d07562124493862506920aa4307810d14f6023455b8838899f0ff426788310ef511ee5388a610a361f6c29d864d01c211ec13f46838ef6133e570884c88f7066c34b4479804220821fec73907fa20421f4c47b07d10ff6341869908f21a743bd8a8f05861b1404684cf0f8e023c16180e9016e0a5c0d18aa718560a34580839d018e01e409a83fd0471133e046808f01120b0c07480b70a5232a414c8cb901da0a340f081f1099e1ac609986b08d3b11e434e882088f311e405b877b151e0b0c36287c70d430864046808f05860a5c3598c2b15fd11e635084930ef62a3c16186c500fa023432884788d670a5c233807918151ac602c81928d431dec65487c689bf32a43e04479909a212c35b86b50fea20e41b08b6f0c1e31f423d84790c2229c428a83ab18ca14f426f83e88d3f09b416b469d87560d244248c3918ed18b614d862c8d331a0c07d88210d322124425869b822603aa34cc62f0f8d1a5e5308a7101ee14f4347c071182d1a0e341868e8d23122c061887108da117c590468f909a0aec3e3868585262dea341c6831096212428a8a6715660aa43fa829116f61f1a341c2b70cf21f1a33ec079187d0d7e1af8c7c8cf7119c2604679852a11bc3168b57042e068c3f481d28cef0c9c0ed4671852e068c64c466f8e7a0be2334c1210246291211ac2350b2316444d6894d049e26ca177c2ef135d16462c8895504922712026c183082601321a6c669069a2f1c337899102ae25d2337c159122519a64aa894b02ee057c4528bc7128119961a68955129605dc452434d869a22c40b588ae869b05c458742f185e20d34047428b845a0a2a331cc1d0ef919862628411099112061ce84810a4d196e57f810c8cb30c6c240456584a2233a123c2470aca23b2129c90704a6093c12888ec84a723dc12989548ca702d41d145e38412028c04b88bc8917122c2f1464f8c9e211c488464f8c9e248c0ac890c8c9f05740b3890a8c9b02e4609452b8a56158a325c3a107362d6a316c5290c030ecc631423b807608ec1e981408bfb14a414c80ec8bdb11bc1d98c6687d30fa451f45e78f2e1e6c3c887590f29176e14e8a3c8bab189430a864104e2083461e8aeb1541146628c8afb0a7902960528b188b9b214439f88490b5f0eac2f3888e8b2b214444788488b230904122896684b7096c60a4583892a2f020bac3e702ea27da2c0c05f02b60f522bbc3b3067115c61fd818d086515be1d58b7701e1122629584888a6f103431c44ed87ba08ec59f433593922de44d74203823e0484101412780e2329a079c0f3066a049c2768537108a02fc3eb88508a6f03cc19a81270a6e13b22b2c9550486253229bc0e10c96144c559884889db1fdc079851318861fea271c7f70bda2112093c1270a5e1fb2093c0f3066a0ec42978513024e21bc273853b0cbe180c563886a824f14bc0938816866b14bc399872701e61cfc5a7873a84f308544cb412789ce2ae2079c5230e820e84093833501e5049e09385230f06217406e8aad109503ce07985231051049e29187fc81e7148c07987fd01e614dc297852b046e148c16682a5074226bc09382c91392043c3f68279130e0d240f084ec824f124c29780f30a6e1fdc28981a90fda0ea439387fb0fe61814312875909c60d84093822a8a6f14bc29182cd054a145e089892a89db08444cb42ef848623ea079c5170a6e144c2b284ed01e602fc17740f381e62112276c4e709da21222b2c73b0c9e1ce229bc5170a5e144c409864f1021122624485608a2f14bc29182cd054a148c42e826d137113fe5f284fe8a1f0b0c580450d855a2a02040c05d0af601dc04080bb0add1336082811289570e9c286447d82c62e82238c5cd0b5d03d607a85b688c717bc31b862d078a10a2183cc5b0851007e183801e8887103c5d685db08f910c6314862b0b5215dc4a7800100ed106e138876287bb1f742b888eb049e23e21eac445176628cc0cf43cd86060a12115cc610455007e00f8c82850b00ac14243a587622372027c057009d0e361f68a4c85f30fcc17c4385889211c2075c53501d50df60e08be086ab073c5bf43479652023a003c2eb000d0cfe1b18af285f300ac17c433382220b92142c3f316c604a212bc3ed13ed02d612b8285016a)) (q (ReplayFast.packedGroup 6 0x40a09ac12f042a0a8c2858b43082e02e40ca823d18ae053c1188bcd1861049600380190756328c28182cd0fda09b4532847881d3189400380190c2229c41d58ca3059a206428a85f108f101162e2800700320eac65187908033172c04482c7011e0b0c07481a9016e006414c8ca90a520a3407681e103e21ac402240198c4a184453883ab000e00643e785150be21f1a022c5c50f1500660d480b7047e0b1c04782c301d218943078a7b000e0eac6518503052e092c0d180450a26143c2a98019026a17144c38959024a2f5a0d4c1a91952001c28187bd04da29943e341a9858e06a400385030ffa09b4532884a835318943088a710c1e29ec0038c6509ce2a641d284db08761a4c34a87f315b20fa2079c02101e6111c0038239035230d43e48813042a04bc070851d17ee153c33382110ba208ac1a4827d10a6066c2ca41a981e606a211cc007188e06a612c881281e7001c07981a90f920a5c4dc8c35059e09e20d4c2c30f920a5c4e440f3800e140c62387f714ca2112040c0e90a1d0086079833b004202043f183490a4606a431286150c82186c2f286130ada1844530860f0bf6001c1d58c530422175434f825515162cac05c80710472099c3e283b30f860bf420f835b18e60c2a133c5230352023c1518bb90c0213cc13a42398692084416b80710f7a1fcc1d9846f04720c4c1cf8a89137e1fc212ac7ed0f7e1e44151821506ed020619d8021072206a431286150c82184c2b6861114c2183c2e7800707560b3404080e115162cac2e280b900e217343e786cf10821e741b08215025e20d417e8479056a099c12a8375061a0ae4185425584aa0dbc4f5425588ce0954289858a856b08540d482b506920dbc5488211190a192215ac2150352023c164848508ce14ac0ea84f5085a06540cc814d03e21662040c6250c2229c42ff8a610c1e17ec00383ab01f60b3440786a30d4e206423c838b0be202f41c9838f01ee20344df8093010232b42ec82b48723189430885ff000e0b341c88ac708f10e463fe85cd0fd9008619d87d10722189430885ff000e008456387ff054629841d5881b16561714038879f042a04bc5a24021804221b21c8c00707220e54010875910c10e5663588748723206c30b8860867719441c887d105e618943088a71000e0eac14b83450a2621842f8884c85e721843ff86b3109903ce2f6885501e606a417987e30a46001c19d87c9107619ec1a482a3042a08441b1837786de264a19dc53b075e177c53085ff10262cac03887c90546180426c847706ed0bce3e48671000e204c33d821510a60ec40d4883b076e0384166855d0cbe163c30180f7105e0d7423c84e5072a0ddc18982f306760d241b789b6867701c4164848508ce157c19d467b986a2ad43cb46718bbe29c4409855d800e214c551884481e70b24079855c8bdb17b442a86710f9117b63288007188e201c59d8a65112101963e58065164e064a2e6c6250c22001c53882cd154611e22e2c20b0aad166602c8a128b2f189430d85e5000e155c34f878e88ef0bcc2f6435f88ee0d7a2cac2a3169116362458485043201821c0c54f000e140c1c0863314c2024c595458384161e72035c4e500d50d6e1ad8c2687970f8c2c1424384860f2a2abcabb000d153e2a7800684b31f54003423b84b208ea0bac01d02e915561f389528a1b1634003450794fe001a244c599000d03b661580ec879705941e5438185620e0223dc1211981117610c867a87730a9c4dc43a1843230421bdc34108850ab6061879e851309b43b9427b8946274213ac2c90489092e14b8344800f001c424412781c20ec428d8b3104fa049c29e424589121572084c2a31391040e151845d0c02048c293406183460422022c12304961a22003c00700c20114122881680c321440038061008a040c40042458a3a0ab405f83af151616242e7828914c2177c168824516e50116030885104ea01143fd427584ea32a43e6427580c20e82116c37b04c5040e447861114c2183c53d85cf075e038428e82ad165609f413d8a8b0aaa155c02f8445033e02ec2838bc880c3001c1d78851111e183c3088a6100c208b43c080dd055e1654081406190a2001c447861114c2183c2e783b9047e0ebc1b8881701c21474156850d165609f42fb8cad00c209d2116c851000e223c3088a71075e0b3436682c3021601f4046883f06c21b0c3e684771952092c1a4885d045a11ea003c00710bd16565818cac89df031c09a826089af044c48d4447855a204a13ac44704e911ee161829704320d14615851315fe14f422681a3052e04d40e9445d85462f7a1c8cca90fa10dee561826086f30a5c09781a30b2d0d1607482c3166d0b1e04685ca81bf07844c340db87f210ca035cb3d06f5001e0358851000e01165918780800f01ac05f845d075e2144447863b0c1e184430d84d909de17ec53085ff0bca15fc56b8a8b01e20de406d839101be01c417980070fb230a42f6400795120b1c3f181a9140e1f9c10887e10d1a0dac05489bf068a0114003406b80d61fea22ec06b07432d543fd8a7510a108ae53085d10d31080e2368ba2823713c426b406b8f9a01ac1668851022629cc40b80830f0104265f98c1080d71f3403581a9011e0b24364885d076611bc29182a30a9a2d642b0406b821219440d4822b0f9a0864249806b047e) (ReplayFast.packedGroup 6 0x3064ea89cf11c20d441a08754815b274c4cb8959015a23440608979028a2744251816f172a10ec22089d503e6261a060c023132e0fb40ab82570b3a169c19e857312e603020a2cbc7003903060498c9d045502b64e9899712b20fb400e8895112e0c9c4e5802b02862744251816f04ae19bc2d185a70b0a15cc30483c508b211542138535075a10f421f84e50be2275c32b865f09f217dc301823f071602b4060414392b200ac4e9899707da03d44bc815704ae16742d385a9067a15cc64e89d50286261c5e18005174d050e0fc8bab11c103d602581891615007600e88b5132e01341958266803b22d44cb8267132e22d400e804d8146273a00ec9d3003a22d44cb832713960fac02680f513a2128c0bd8c9308c61fe207ac99713a601044ea83fb17ba050c0aa818312f2010c0a289870356080447080f5176106ae4cb86b905be1f020a2c069089606ac0fb8b130d721f02026c32713960fac00e88b5132e06dc4c38441009a274425183ef0ff1013600e8997116a01044ea801d082212dc50a4041864e272c1f58c9d0c6218d42d4833d145205843fc897913a2060c5ee81b7130e2ec402688e0803b22d44cb801d04ce265c4ac816d06560cc44e789cb060a0a1200ec99713a625641f688b5003a05b412b85a70ae632744ea859d067a16a40a288e100822ec41858986828b25644cb88b502da007412b859d0b5207fc4bc804302890c2e0f9814512f1051e2d4814685fb15e42d0827085e704a44e542dd92f20b5e0b389b885ab05944dc4279896e09e20b9c9cf11c2275424d8341088a05cc2218979030a0022169ca51000627da168cb410b3a16a419e861f0fd625e4470818917f50b2e1bd88e08593103421486090b610b160f489d4857310040e1865c845727541158986856b027445a429981220a360f388e085130c0c17b427192b204a42aa827084f310440c7878c84eb07b447040df80be017406f427182ae27445e3897884cf02744684259812e238206fc0df11c1095604f89ce8497079c4bc417382e626e2118c5b70b4208c4080423981a226e447d824d078508c60b889b8845707e4470420d8e6a2fe439941a98252256209dc1e912f104d60f488f4824f15d452841258f9a30243b5411b90c6219427288668213001c3c94035816600d200cc53b0032312c42840ff800e209a079c007103903ae23983a0810701c42e94021841e0d2200cc02100321df408887c90542085c15e82dc80d7001c4054045800e2092010c53b10aa214c3fb83b1017e01ac42840199046001e0108007010603ac01086250c2229841d58007165601c4079804500321dac2e6812f042a1e0c23782a303b503ae01080070106008400c85c50ec5001e07987bf00320b34089810901e6011401086250c26182c30885ff0c1e286c00383ab023603740758125025e085435286a910320a8c2918479123608b415480ff070e04d426c8600824b001c00c82cd0226046c07580210c4a0424079861b0bca1e4440c82d505522a7a08dc01901e61dda084c021024a046c57081090fa1046e08480f30f7d04260928109055e03cc00c82cd0596044c496410982360854022812f00421894307812501e618445388a610b9e0064166881b0556049c165810910c1049600380f300420eac00c812519461dda092c0190f09046e010811b024a046c01080f3000e04ec13880830f4904ee00380190042189430d85e501e6046c335878905aa1e4208dc0f300420eac00c8007027609c408d413b8ed2328c3b2411b803203cc01086250c3617943c482d081e7194400c804504560aa4079811b11c6083208dc2cd052e08c2079c0f3004204ec1a4822b055e194408d419d89ca14ea08dc11b0f3d04ee0798021000e0eac00c865108360d243b1813b0f0903ce0ce822b000e083415787d115aa06a40108625041a186c2f28007003203cc16b422b8042189430d85e50c2229843078a1b07560b4c10680dd16d508360ce80190ed506a6138878a833b011414b8019059a145a092c0dd0c4a183c15780071802184453083ab024a03da08dc20d0aad03a65b68246808b008407480450236020c3f6411b859a046a074c0210c4a1844530860f000e0eac02280dd01ee03a41578c01024b024c0ce40e981d2006409281a904561ffc3de82c5059a0a6c118c21509ad08ae0108349000e0eac1368c7683530494010804515aa1ffc283850d18e904960228651000e0064166869b10c103a609280210c4a18442ff8007003203a41578773158e1dea092c021008a165c07482cf024a06a41a48c03053626e20d4cad50ffe143442641258042165c0928349041a19443cf412580420b342cb80e9059e0ee401080e90552163417940f3859a044c075858281d3189430d85e5000e141c16882710f1d011600382cd00320a2408989248043008402280e910260e041d7884481d30064166811301d2008402284891596214a010c02101e60064166811318821f22079c0f3059a01143fb811b8a1a11e2079c0e900320b340898021000e215436087c905320b14615811b09160e8c61a892081d301143fb850d1089011600c877c8043001c00c82cd02262bb43be4019804203cc0748019000e0eac6518503024a011431286130c1618442ff83ab000e1aa435288110f7e0a8c097822d026a13645c183d307b2)))) (q (q (q (ReplayFast.packedGroup 6 0x7a44bc82890612273a144c32704e3007c4e5425583d225e40ae81bd83d225e420681e3130e110431c8274824f0f8c0ba85a50b4e17bc2b987f908aa272c25080af864e273a03dc05d000612e420885710006017403d8979015e23444e9895901b632fc4c340db8006078c02e40af93a60df409a837d12b2078c4c38411097207b447083c90b3a040409488b51396064406d407b80ba07a4001405d8006275402e807b057222d405789d1024e25e40b4817311a2007c4e5818d864a09520b9c40b116a0cac19889cf1396324c24d83e5060e1fe2093c00300ba01ec15c88b502fe0d5414c88d0815f000c02e807b057222d420081c313aa0df40c688d1027e289406f801b0076272c47d8127130e111414689790086002e00585ab05aa2eca005c11905d616d42f5856903420cb4057827713ae002c4d7412780f60174001837d11a2078409388e080570f9c1958331139e272c015828882af0fcc015815b00860c146408ba4824f12f404888b5032210da08acbc7116901ee4ac805d037a27441f38127130e01ec4bc815d022a23440a2c1ab169a2e4208ac32b0662055c4e7407b80ba09c445a89d5088a051400181150656079c016817300f509c60ba85a50af617bc0d587f904e1049e4ac81bd13a20f9c02e89d500060784470812712f205745d685ab0b3e04a45c8827193960cc446841bd92b2051402e8003037a09c414688f4822b234406f8114851b01741fa8003097a1dfa138c98713aa1e2c0c88187116a25e42c08bb311a216ac198859f05e506f60018959028a06f40ee8191046323d43c541bd8006078447088b5037a073e04888d0837b000c02e81e111c20cac0d9c099139d051602e89d5000607240d988d1130e037c2228115997606aa03bc9cb05d6274c4ea89d113ae2f144bc8077008e051a03bc117092a102c21d8ba50cda16ac30685f909b6114a007c04707da10ec5d285ab001e272c03b8327092e273a007c5eb081e0454175802b05f217e400784e1099608fc27e89d680ef0c9c0f082cb139d01764ea89d3000601744e883cb0c620cf40a28077116a06f44bc81cf130e1fac52888e100be23440e087ca839f062c0d682d70f1506f60ee89870fd60a3203bc14513aa0f2c31b857b0c6a28a431885a90ff2272c03b861d12f101de001817f03ba28944c381c111a2017c00d8076828b27541e58631067a16a40018959028a261c3f588e103ce25e40ae861e8357008c5254145879618d42d0895902ea22d431885a90006049c4bc815d19662eb446888e103621f2a02ec9d313aa000c02e837d07f623440a288b5131a261c02f8a510b7215ec03b8025171a272a0a2c00306fa234400d81bd031a07740d6897905aa1e2a02ec9d313aa000c4ac8145116a06ac468802300ba06f665e898680bb256400189d513a6051445a81ab11a2008c0ee81e111c2017403b85790b4223d465941ab832210ec0d5898701ea25e42078bfb11c223d431c41ab832206c43c581dd11e905164ac83ed13aa000c0d58987028a06e60f388e104621faa0d5c3ed024e05164bc815b10ad049e0ee8003932e049c4e7814513a206ac001801d06c2265c253833106aa272c0aa818107ca0c0c4bc840d085218a431585a90bd6052c00082f6835725644cb814513a205bc09389cf0356000a0a2c003028a12c4208842e828b049c4e7899713aa127c001801d028a06f44e881b9130e11141b0833106aa272c0aa818106060f9416489788373049c4ea8145037a131c00189cf132e127c0dc8724837b049c4e78003003a265c5e981cf06c1051609389cf0006265c4ac814513a205bc0d5c0a111a20cc40abc3cd139505164ac8127139e265c0a2809b11c1051609389cf132e2754001801d028a25e40ab80a111a20cc40d589cb05a2261a0d5c1bd03ea06aa093c00304e2007419588d1064a272c0128997024e2754259827913a20bf44c3805f00ee15e42d6835112f211f4470830b86960dba17ec12713aa000c19588d106ee265a093c00304e20cac4688325139600944cb8127130e06e40d581f512e1049e02f812700ed09c6001832b11a20c944e5801d132e0bf413889d500060cac4688325139600944cb809300ee238402f830a84e3000c195895911a20c944e58025003a265c138859d0b4a16a42bd809300ee2384002805f130e07c44bc815717490d8605088d0861707e44c341478f962382001c9d3061627441f189970946000c00e835b11a2051c4ea836112f2058c20680c1130e0dde0fc8970828f274c00e80030616265c0a389d086b7274c4e8835b07c6265c251836112f2058c20680c1130e0dd60db81f703550d86025818108290d6e4e989d1132e27540a3c35112f2058c1e581470c610d46018804b0302016a185c9970616234400e8003031e00c41a0c9710677012402d430b932e0074001830b04f2273c0c7830d81362fec470430b800600745e981b7031e0c2a0afc15f13710c2e00e8bcf16150a164c380c1888202b659685b08007274c4cb80ad139e12944ac83ed018225e40ab822b13aa026c47081f9130e110422a86310c6a0cf42d08bc30006095a115c15707da326c31886350b5216845d2800104ad03064e98997015a273c252895907da03040ff81f311c2261c220817b943e2ec2060c9d3132e02b44e784a5098a03040f881d30e49) (ReplayFast.packedGroup 6 0xc00384c11049002600289d3130e11040018007000225643e081d903a6061c0c289d1024e22d2002c003000e00040028009132e1f040eb801f03fe238404b809b116a273c13c835a803f00140048003000e1f040eb89b90006001c4cb8001003e1eb40bc8177004704544e8401f93aa265c4e980010982131407a8041116900260a48045000500160018007130e25643e081d30006001c4e987c10002079c10c88e10f5a26e45d881710b6e24ac45a85a1047100060048001008e0014011899711a2024c00f402392f2008c01b81948047265c4e98023093212944ea89cf03f223841ba8997064e01a44e54023932e013400fc98f11c1001602389970006001c4e9800902aa261c220800511a22e3c5cc833d12b202742de88b50426063c13d4005808e261c4cb897913a600240aa800513a210341f184a301810016023800503a625e44cb80010006001c4e9800902aa063c45a82df00ee008c470820113a9001602389970006001c4bc89d30012055400289d10946007c0ad8147116900160238987132e25e44e98009000a12944e78327139602bc03288e0815f261c0aa8077079222d42ce818f035100162208003000e055410985c10b7a16fc2d6833d0c1a067c00283c50295011e000821b001100064bc89d30012055400089d1081a011c4cb84a30006001c5db401f93a6265c2518003000e007a054c003000e309203bc097132d000600180070012011c4cb800111a21f040ed818f05690006023899713a600240008493093212944ea89cf082201dc0c78a1680ef0c9c4e589970006001c3e081d303f22384034c097028622d2000c9790002063c45a8043132e000c0038155146e084a000c9d312f2265c02688e10006001c0aa89590f82074c0fc89d5000208ac057404d82aa000c00382130b8216fc2d6860d078a2ea2023c003000e3094004403780d206dc5934009801225e44cb804701b6274401b804d006201dc1a088d080ef2744023803706b601364cb816313a6128c00180070f16076c10985c117f616b423e88e0806f265c0b18003000e103445a804d04ce058c3c5804313a6128c34083e3081a045c01b81b70152261c2a389d7088216c43dc86270cd9013645a89d3132e128c03b804c81b700244bc8047132e274c06d88b502520d242528499139e09e44ea412981b622d44cb815f0f16076c18689cf064e050c4e540db808e000c4cb89d301b6001c0af80230252275206dc9d3132e057c3c5895903a604042ce85a902c227540fc82588047126401140478926265c02389d10982058c06d817506b623443c5837703ad05d64cb81630006001c3c581d303f223840adca3908f9036e249804713a21324206899702c601dc45a8267092600dc4cb89d102c6274c1f1840d012e238458281b7050902a612f825b11f626e44d782ef0486172203bc8b513a60f8c4ac81750f16169c0ed860908520c9c6494047932e000c003804700ee22d405484b7139e026c47080db0f162fec0ed40a9932e1e2c2498003000e275465088e106762fec01881da80ef124c01189d5096e0132023c15f132d007e51c861c8013056c03b800911a225e44e98209008e1e2c0d6818b130e110410b88b50006001c3d687ab099e0dac30d89cf0afe007c054853713a1062e10b8003044e06b40398091130e23841ea81ed13a9011e4bc8077001223444e989590f160764659859d0b5207840c5804711c1062e0f18ba513a9056e03b82190f1501de03b8979086e056a03bc8f512f20b5445a807702b70b5c4e8407784322f4a00fc03104f20dbc19d8af8801f0e642e340098012274c0f189d512f201a40d88533164e00e401681e1035625644e588b511c2007c0ad800f13a1018e3d680070e35002600489d3130e062c10b823112f2274c1be803717b628944e8813f13960f8c00f8063079e22d416b80768357151c5ed8230831725e400180710412089c0e0895911ea001c3d687ab07560dac053856f0792009c2ce82568013062c4bc81c1144a272c1be89d1164e007c00488b4831b0c84197418b8292089411841498432000c00387c0827707dc1224135881a109a094c3fb0b65036e20883fb086901ee2f3871e804728e40b04001804618c431a85a90b4204a412b897700022e9202ec43b00570fb45c9810080470fb464e40038006017403d84b500460ae445a80db13a200ac0b4813a8057000c03d8023057222d401588d1031a000c02e807b00460ae445a84b501b627440f4827112f1036e208857080570ae445a833106fa0d544e589d102fe1fe44bc85e9081a1e62011c05d000604d44ac807b00ba000c0c588b5037a036c4c3802b11a2008c0d585790b4227dc1f389d103222922015c1e912f2256419181c903da238411d89d1081a00ac63f81488477112425a841103222f441c28bed069e12420dec07b00ba000c192832b139623440f1898703562d34094418b80ba000c0c589cf013209d20c5c95900f60c9419589cb11a20fcc06d898703562d345cb407b80ba000c03d89d1031606f20f5c4551456292a0dec00300ba274c03d81bd13a10686220863880c7018c0c5c1e905b9018e12a895903c6261c2208289116a07a44bc840d0382062c51289cb07ae275c0f4897903c6261c3e581eb11c2018c0a485ab0b6a17ac0d0832d04ee0cd411d88fa8513)) (q (ReplayFast.packedGroup 6 0x184430985ff0ada0ff40228143015e21ec440888b158e2b1440287b1016e08740018080808b0ff428a80690756007c00383c10c1e172c03e888301b62c940228803111202dc35087c0814f007c029800710ce046c4348604814b001c00f880b00a7014c00f80d880a7007c0038023017a0ff40298c5901ca06da029c01f000e0ff405e87c108ce03fc42d801f000e03cc5fe882b000e007c1d583c10f8202f410c83670c2615b43078a7b06e2008c24980e101f60ed428e85f70aa6207c1a18ac507121e4c09781db00e2191c05380a50176084c02980cf0b85045e1b38876817b14ec0db83ab017a007c0038c69077e18442ff8ac70fdd03963ac8828817b02f405c83ab000e007c6348352817b0d240db81bd0a760dc408b8523037205541d58007003e31a41df86130c1618442ff860f047e038413b83b5039e13645a18c5f017a1f04097818301ca07ec2fb8313138d07ee003851f0a4207ec20c841f083a1b6c30341fb85d6144428585050d56207413982f50c45073e0dc8007003e05ec3e041bd83720eac003801f18d20efc3088a71003e001c3e0817b09b2280441441b9836e001c00f80230371045e00f81b70756001c63483bf0c26182c01181bd17fa1f040bd84d9022e142a0dec007037310dc4e88c37171221e20dbc01f01fd06ce21181ad80aa0c4206cc00701b21fba073c3bd06ca108c5c340d9830e14ea01dc0d9030600c401d404995ca247a00fc831003d00ee15e8064803f0af40d682bd02222d9c08680e7036600ec024843705ca079c00f864f00622aaa01dc1b3022204345b380d9086e032401d82e503ce193c00f41b38222008c17041ad84360cca0d5c1e7189906a624a899c83170af451d40698c4a01a43084187817e16ba0c2c13302e5020e0418a008297146c535866714c21744538814a8107020c26c80b9045205d2078c12f075603c403889e1089a14f429c8185159103c61d580f701e20e4c05c81870c09020e0708b310a3614f4041827e830f13640b9418589b202e40b9415782ae29da0c1c023047905fe011801882fb008c277417b8046307a0bbc0230cf905d6011826482e7008c134416d8046098a0b4c02304c1058601182a682bf008c15240f9804603e20adc0230459055e1a384808007000c2fa414b8a2a008c0708caf14ae237413e822909b211340cd864c8047052c00182a30045052e001829f18a9052609e8822824f29bc093414787362aba0a1c8670b960b1c03e88851212220209fca0b14b5049e3c08ae10e7d036e163887e8007036c00380030e7d036e0938003104d0026176837301b5000e0018009000604fa06fc1990e21000e001813d000e296c3088a710e460a5c06f413d800e1cea001c1270f820a5c09e880b14b61844538851b0006208209fc127105104f64118127853a1f3c14e81270f9904ee05c87d70a75049e14e8291024e1efc3ac853a82532a5452e4127853a1f2208bc349103a107c4134115879e2d2a07ac34d0e21037e3998aa30e71036e28d80e10bed02be3ae8007111902ae3c48778815315f405540a18016209a04fc0070e6501de28e8a0e80d329c4001406596ce196a026c0070e6d011e0038726808b0d8c6474043800e1ce2020c0070e85008e0038722803b026c05088988037027c45c400b800e1cfa004c0070e81000e1d685f08003000c00e800b044e00244ea801d000201040f08987116a07240e188d112b21604125400980120072005c01d0152000e005800303ce0102005c047000725e445a8001003a000c4e881690012275401188e103c2261c005817311a1002e0b480df07a900260f680408007007400488b512f2010c00083f5008207844c381ed13aa111400189cf008a234406f801b0b0225640e1813f144a00ec4e5800b11f50116000835503922c144ac803902ae272a001c00103c2261c0018007065623442c08959038604f411f89b902ca2ecc2388272808322d447080238366000419581ce8013086c00e4005891e023c090813a8003000400281f313a6000400281dd132e275424c834903ba265c26081f1178e0102002c9d3000200140048023132e12942518499139e27444ea827903fe010612c88b48047002400289d300020b14249849513a2104c2b84009800a000c00389d3000200244cb81d3093201143e04009800200244e9818713a2001424a82c48013008c00f8001058a008c4c389d312b200240004023930e274c4ac80050006001c00087c103b20b1424a89d101ea06e445a400580020014011804102fe060402340418046055400289d3130e11040018007000225641f68041132e0134022c04513a9013610985c10b7a168419e82d2808b07f416f404182aa061401588b480470d240228997004600144c380010082075c02681ff11c2026c04b89cf116a12dc1ad404d83ae130407a804785be22d40fd807711c101064e98441144a272c1f5804103fe05ec4704041944a272c4e984c117ba0102022c9d3130e0014011821f003e085c4dc8a25139601144e8817d116a197420285090fcd01161be80418ace2342011c00112b201044cb81d30f1605b40b780228083261c4ac800500020b144e980010012007e10b878a801326e40b881e503ce22d417088e101a21fac47d85b7049a2f2a002c001000a00240bf8183030222d403b88e103fe) (ReplayFast.packedGroup 6 0xb6414980230042020c07d8023014a0184039876100f61cba010c03b0032008c16d864300a600240108991010e2142029c0af0e81006600c82bd16f50066029800910a2014c0048217147a01f400c877d10a6204c42a8c1d011d02ee0ac88a4816f178429d4053947a00ec088821705be0adc39980530e0d02be39d873f0692296c309856d0c160dac0ce8aa90e6d029e15f85dc814b1d5c3ae87470e1a2eec3af406180c21d12039c0730eb61cb403dc2b104de26ea039c3a9169e18f439840618e5209bc030403b80e631ec03d800910a61df4428881300760aa4160885512a214ea01dc6bd0d82204c5b3853b0fae323405c803b0fed01ee039818b0e0d01ce0398c7b0d6a002403d407380e6022e39f800910a101ce63d80730012022c40a8c1d042e204c42988550762052c00c408f8762052a045c009042e022c15f817f05cd022e00482170bba021c010891880e731ec03988150e66014e39d80530c1e2f9c3a14073842e01ca043c26f0fed020e00480188103000c00c407380422472034c2b10e0d01863a387490e9617cc3944059864a19da029ca5b0e8101163da80030e390026004804514f214ec1d583c100d200245f680590c2217fc3078053158e1ffc5f387ec80a714ec1d5800917da016400187fb00a60182034c05900d101860c3887280b314ec00480450046016410f8bed163601cc1548061173a020436a8157108502061d583c10c1e29ec00181270d4a055c407406180061e141d583c10c26182c3078a7b0a061564030847317c6119426c8af5098101ce0118ab080c3000c093876c80b30eac022800900062fb458d885f00a70f04307878117ce205a022c53b07560f0430885ff00b22b1c0048053008a1ef415b8678808b018429d83ab078218442ff8059158e00245f68053008901a6052853a80c30164029853b07560f0430885ff158e023a02cc53b00b200245f6805300c201a405f863b09b20a5429486010f9901a602987fa80c32c8c4048ae110010166029853b00061dd402c80bf010101660018775030e1e1a029c34900c2014c04383ab001201cc1d983c10c26182c30785fb143632d43e8868b067e140c3e280590f16083c03487c280b314a415b8083004619a402c804f0bf9021e15b86850f9901ce15b8072810314ec31d84d90012000c316876e80a7014c03040738c5a11bc10b853e80b3086c02c4069973e2bf4658406187560f043088a6100c21f4c1a4800917da01a440d8069017214ec1d58009102e1efc039879118ae1364658880c80e70eac1e086130ada182c039880c80d301a41a4407386ce2aa421281ac80d314ec1d5806115c200245f68081042e021c1b580b90782184c2b6860b00e61e7c62b812f09b211ac034883680e701cc41b408780122fb442f408180122fb43e8407383662aa2030c0030eee01841d583c10c1e29ec011800900062fb410b82df0552049c3c2406180122fb4001877707560f043078a7b000604943b840458fda2b843ff40098a760024591853b00121acc0404009808a1ff4004804500e601841d582b7183614bc57787f280c301cc00480450ffe03741d583c10c22298453887bd0526029a022c009056e011434287ce808b011458d8008808b00240228087069214ec06e83ab0782184453080750c1e001c1b582bb00c2022c15d86848117294c175836b0aa209dc34380af18361f12030c48b00460aec615855104ee1b1c36687cd0d9602bc10b8691107e123c0304087808a002400182bb0d0a1daa03ec2b70d0901161a4800900e601141d5853b078218442ff807d016e0dac15b853b01ba0eac1e0861114c201d43078277000e1f4436b86d30db220dc0d1812b042e08bc0bb80af1086021c239848d0116080c15640af943628845c580fd062e0acc06680cb0bad022e10780e6808b0024039853b07560f043088371076a037428a85870626183c50d85fb06920cfc1b58a7b09fe0aa430d857f0c2615b458986850f161f0c02287c4810f068c6088207010e022c0a8801702a60bc4061832b06f1029e0d18217014d01ce0048053856e1a14057404580aa0c3a004c0090fda0024029853a8013002440c8009008a2b843e785db10c101a6028841f0251002602280230a7601cc004821f180e205c1d583c10c2201a440d4073808a0d2429d83ab0782184c305861114c200243df80dd00ea1854320856d14e20dac03984e514a602ec07885e68177083c2108aa90d4602f2039c81700130eac1e0861114c2037403a8a710c1e17ec2e78a1b06e20ed4504813f0a36002433f8b3109b213ac26e80b9017614640398175045209fc08c819f0b6e16e42b58621063203341808654817b142c25785050a0211442278606808b0204057821707560f0430780030b9e18445388a61008902be001876a808b01143bb40a791ba1a3c07b40a58006023c05f863b09d21e02047c0030ee5016609980590d2e007a027c08b009d020e011828a8103000c3c1407d824604740ad406994e20eac2728a5680a7061c5998a090ff9011601183ab010604fa001c00315a6029200fc0c70309000e00f800710560294163801f000e045c00184df0149000e1d583bf0c1e02942a8801f000e000c08f86dd0b960b0c03e8c2b06be31f40b080eb0dbd000e00f80071056029c163808f00a6007c1d580070782))) (q (q (ReplayFast.packedGroup 6 0x15e50686348077130c1a4403598e209b452f402f83f205d2015c02b02fa00d40308015022602ec063825d009100ae01d817d005e04dc01580d5032500ae0be802f006a018405d80c704ba00ec0aa8137019604ec00a805900a60624005873512aa270c4c288b104221104015403b805e04dc00a805901e900be00a8059007604ac07a803b00d204ac0be803500c215042a18053016e064c017806700ae00bc06880ec80d302ec01a80c7002a016454381ef001608344dd403b8176005401a817d00c2016429a8053010201bc01d806904de05da037c9c3130a233c02f844100de313c4de408180a6055400a808112aa270c4c288cf07da0512040c00b0175018601a80c702fa02ec0118234807702ec0348184806b05f405d8023027a033c06c8591016600d4064802f00a602ec2c8828302220a0400a802300c2020408581e70076002c4e28955130a233c1f8814480c3044c030417d8176094c036c17d07ee008c0738a3480cf019c03681108017002c39a406f804a0fac5164045810206140228713185e1c82036c06d00dd03b607688f28147028c4d489ab092e267a0d2c2530175068e08e8121015d02a6054864482d305a404c416d82da0262062c069018a1e4a0cec113030b06143d541998a0612aa032c7af0f661d9c03287a080af015c00b417382e60f7404c4047808e1caa04cc0150131062e25f84bb022d026602387ee812b08fc276400b84da002a00ec12309a6036a00dc01b116e025400e889e8037026400d418780ee0cda0c2c0030e2905de3a78003110d00762f1801c81cf031c610404980922492051c0a3093e12944fa40a393ce12644f4409b81ce158a04ac09b012a226a04cc09902ed006e45e80a30035060e381808f0e29014e03b811900a505fe12980d100c105f612380ba82f7276c4ad8249136104f600a815e813f00540a4405380a602ea047c13d011e0aac00380bb001609b4541873880d3001c034408f813e001c16680bb02921d0c047873e813f194404f40bb802a05ec00380ba82f7008c3f741778bc622f404888ca80f70fac526407580ee151a039c07b00e6128c03a417583ee043a02cc0030291002602c800882e305f400440fb81f600220b3c45d001103ce079800882cb0d1400441618d3a00220adcb5d00110566317800882af2c24004415397c600220a8c45f0011052e0e18008828706fc004413f8396002209dc1bb001104e60e08008826f071400441358392002203cc079001104ce0da8008826306c4004412f834e0022095c1af001104a60d28008824f04bc00441258446002208dc219001104662338008822f076c004411183aa0022084c46d0011041609880088207118400440ff8272002207ec1370011038e0e8800880ef11bc004406581c601da006c00d00c903ee006810281ef00342cd40f3801a080a078c00d186103b6006847a81d7003407640e9801a149a073c00d0a590396006853081c3003422d40db801a0f7a00bc00d002d034e1fc8018818f0a6c00440c584de209a029c0c500a600540b081cd004603a2062c053002a05840e68252810704243884053802a05840e681c702be008c05c80c701aa034c27c81990cca1644031828115a227ec0418007018a014c38b40d9804613e2067c0150ca2057a066c0690e69032e4a589910482262a063c0c707b210ba063c01502c2073401189f90b22003400a8161004602dc27b8202818b1c0c390871f14c61c62030c92500c2243a05dc0230e4d00ee01d828f02ca02ea05fc465001102de05b80be8187192c00440bf802a1ab205ec215001102de0038672815f074c00440a78c5a002200cc39916d10036006801580320022009c1a3001100460eb8008801b003400a801300221abc0038674814b0764004408f8b260abc23440098e46001c3e080090f9101de158807714dd022e4708105139101ce104807300e9021e0b3813481071e9c38a87670f560d945fa407f8ece001c381407d990a26ac4f884a713d101ee03d89991342125c4d1407b80f6128424d89a680f706a44cd407593be127c25289ec80e7127425389e480d309ac136871c80c3093c49b405389d21eea00cc053022201843be806900c2014c088801905420eec06e8bed10a21af435d88550d7e140c03e866310262b9c53789ff17ce18cc28e883b0cce0dfc06580cd0b1218fc03f853b00ea15ac1d7858702ae0d24201882f087e11d41b484a880d31cec030c00900a60444383807d00322fb4399853b074e3122029c683003100ee4ba88a902e2250200cc01910a600243a040218942265200cc05300420d6400c402180760184004801900a6088401088510cc6204c04788548043008401d800910a200ec030800900d204ec409406980a6029c00c812f044205ec06b846a80c30adc039805380760024271403b8e76018403d80530076021c1d480690105021e011811105c501a6052873300d2249a041c0610e8501ee01d82b700e7286400c40618042014e00c807d00761cec1a483a9025e08841b58b6f0c2615b439f8061025e0314029817b0706314439b4061830602e405b4053818a05ec26c8a5d0e6d00ee03e873b01161c9c5a78732803300ec00c80090f2d00ee00c87108043176c321401980320a4c011803b00a6008404181110e161c3c382870d169e1c22029c03b0032) (ReplayFast.packedGroup 6 0x1d605f80c100ea0ecc19c866102720442081c0fd020602ba0a2c151015d050e09780ae828303c40a9412b8256001c3a9413f81d22afa048c8ad1192024446d413d82960cda09dc1f903da032a034c11b090d005600a8068801700540054047802a011a055c015015504de00a84cc82670054415412d802a207a095c01510f9047600a874c822f00543a84113802a208a088c0eb004e04c400740c1872e0e7406040a1802a0282066c4390ab5019600a8064809b013400a881c817302f406a40b5802a20a2056c015019900c605680b902c602d2016c02d00620352086c0150e69042e02a80608203017c04e807e81f306540f980ae8107005404140c9823a04840134005800a0322010c005004103d600281a281db00140c540c3800a030a075c00502b5039e002816481c700140ab408b800a022a04ac00501290026002800881bf001419a4011800a004206ec00501d5036600288f481ab001408b40cf800a30aa065c00501c5031e00289ca818b00142a640c1800a152a05dc00512b1029600280a4815f001405740b9800a22ca05ac005114d02b600288aa810f0014143407f800a2342039c005137100ee039803a80f700144cb897111a101d600283b301d201d4278854880eb001407480e1157901ae002892880cb01ac3994027800a01dc0ac8065130e001429a854711f601644ac83ed071a009c31a85a1025a08fc6108c9480df00144ea406d800a261a032c0b9002a018c26c81490c7614ea02bc01500ad018e002807480c3001445a405f800a265a02cc00513a5015e089802a80a700144e74049800a2742021c0050a8d00ae002892a8053001408d811680030004002c0150009008e08d8348800b0014089802b0052050c01180bb00b2002c4c888cf013a22c2015c005022601640a4802900be082405d800b0e6a2f6402140058052008c00288c1122e228c01582770122027446c891d0092243c0298933177e16dc2d081ab1965012601488c100460124451402b827a00a44608023114600ac04888d8805714d401188a30052230401580498286027448e402b80a624cc01188a3000a245c01488c100be243c0158935071a18d42d08cb303fe3132015c58103ce2452014c023000a04fc0158029027a04dc0298535122e228c4878c3b12661adc080402984ee04fc0158023000a04dc0298917121e30ec4998b71005100ae00a8113026e008c015866500b2037a022c7e5048d00a601188a300a60404499402381aa02ec022825300a6008c09b8005005226144aa8991138623dc220802700ae04f42a0804902de01b44e0405780a6270c0118137132201144aa8005130a09dc0158619138216dc0b78a108053014c02280bb005225941268904805302ec0228247004604dc00a800500ae250c4a5802902be09dc140895b059e00ac30c8963067a05e45234029808a23b40118005128602ec1298247016a14d42a185410ca60ca4190890112ba00a41f5807b0c6a28a417b830300da258a02bc0450176094c0118137000a093447888ef02d6110402b813d0a82012202bc023026e02ec12688f102d600144778045048e09dc14088fd059e00ac30c8903067a291a024c3ed017601141238253004614d42a186530642115c47f8056808b04fc011c049000a008c46388cf00ca03e401889d9119a234c02988d500de01844628181182a235c031804480c30f8c0bc806080cb012446780bb1186093445f806381a2230202fc00500c5012602f80bb00ca091c068804880cb019401180e701b2019602f817f0175018e029811080bf035c03280f900462764018805300be29040a083e100c624744998931125e1104251802503d5018e02f807101f2005401180c500c5019600280230062017c60a898901f201c405d891701a223bc128806280bf001402f80d7122d017e07c818102aa014c01189d900be01944d2896f1352103422083e301590196249818101f2017c4b7802313b22694206815500a626a406781a10942237c185899e80bf03e401189d900a6017c24980cf00ca128c25389e700a6024c18588e680cb124c02989ef094a278c049830b11c9017e032805300be03e4038806302aa008c4ec80bb00fe27bc2068bb5033e0f1c2068bb7000e09b42188086811f13241a4407f80ca05544b985b70b7616b42b983c5145d0196029805f0302008c4ec897f1302128c1f184411439018e0028023132226140298111138627644e084a300c629042b389bc80c7270c1f184a302aa06044ba8061881a0302022c0bb0aca22fa002c0dd000a04cc095802b05d207cc07a4005800a018406380150336011403280070305011600a8061000a031c05d802300890016030807f0a46162c099808f0256042c03080c701da01fc0868195002a008c174819d000a0f4c11b80bb00c60844065410d83f207dc086407f811e042c099812b01ba0ba403f40dd811e042c099812b0329023e0f980ec800b0014076407f802a02ec03f8183011e03743d78aad0f51042e099802a81db04cc029812b005603b207ac053025603b62608349019f033c4f889ef09322692067cc911352125425189aa818b001c06287ee81930f641e980e9148502ce0d2817281030054089406f91aa128c469406981560164106406787361512010c067094a0082033c9cd0946264a030c0130279)) (q (ReplayFast.packedGroup 6 0x2401180bd03d2020c00e80050069002603d8007800e000c0008009025e023a004c00b000f008c09a81390006000405e8083000a00d417f81e900390016000813e8007001402b804d000600b40234003813e028400180b5000e2dbc3088a71154614ea003c057000a001c01180010029001e0028001004e104401280f50062034c0144005805e0004029400380ee00040018131030e00e405281e30025000e03b80030002008400180c9000a001c208800900b203c2004c0770766032400080c501a60272003c00100ee028c001c00100ee00140648003000e050c004805d01a603a2004c0010022104c026804f002e020a003c0030002001406483fb0089000e0008077000a00ec001812701f1000e00080770076032400280830096007c00c805d01d203f4021804d03e6011c18a40018002020c0038023001200040018079009a016c0288209010601c41ab842300aa2df423980a909590026000806b0099000600083570056020405a809f01420ea41df86110a7629c455183db007a0102000c001000604c41958005024e050c0648009177a03c420480fa8003000c098832b000a049c0a180c90092003c001832b063a00040068b4700a9012600880488037006c1a44015802a0d2202ec06306910166249813280ab124c1b7404f8cb20d22025c069069101260a08348808b01d41a4404382060d2201bc167069100c60738064805b216c1a4402981ca0192013c4b9069100962588348803f11fc1a4401989060d22008c42b0691002e033805e8003001c0058000801f0014001832b01e2010a005c493096e02840058099004e09b4039400b8006020c195812700c202ec02c805d00dd001e003810b0099001e0018007016a055403c805700b6022406180d7020d001e02680070006055403c804b05d2105c028815506ae10dc1b6811100f9001e0aa8007000601e41ab8037009a012c102827900320db404580a0800f2fec001c0030212007c003804d0016003c04180550236035400880ff03e20cec01840078006042400381050171001e1a4801f00060424041800707f6012421080a0800f001c06a401f8056000c084801f014a035400481470102077c087401f800603f400f40198692083c56d40038056000c04080090232046c00881470032043c04481f90982040403080850059006608d80810552021a001c019026e002403d80c700fe02f40f281df004a020c06c806d0296000c02c401f813201ec05e802900e5006600c836f0132002404082c7011a043c4fe807b0002051c0a580d100890066004801901020d24026836f063602345a3810f028e03cc00f80830866108c024401f811a27f4027801f01ed022e02a842515ba01f2016c02d00b5021e02f807f0126022a042c18f0322035203ec12d022603345b7401b8232006a01ecad300c900e6518813c8067017c02484a700a5006e19b8a3101a9004e009811b0692006c017c369009900764b0897d02ba278a00dc00900a5004e0048013005e0024263801380260554004807d1462013421a84370826196400bc0471079005608c84c48027004c0418a31002a2e340c94015801200ec08c802e802700245188015010a004a00ac0390066032c0f8801a802700f400a811f001201f451880bf0106053c0a680db012a004c0578129002e0074058818c802728c405f814f01aa032c0948013003a03bc18f401d816600746198168807b00545188083007a02160f780ae807b002403e8a31017e047c0a780db010a00f42698087007200cc0484087829a047c00b8c4f16c100f6518800900fa02fc08f814f01b6025401e80868123032c0f88090810b02140948206807b039c51880b3007a2e0409480ae812b28c426a84d1010f05ec0b64015823e002403e82a9010e020c0a7809b002a03940734087810e053c04140878552047c004807d146202fc06d809b010605340558013010e039411980dd019501f61ff83f900750116022825280d7042c041400994620c941938009014a01ac04181dd01b101ae51880bd0011019e108802680c703c4560403f80a600d61b58363025500be03e83488007000c65e4029800602b2013c003021900660918121019e037c032400f824a041406a400b87f603b2002c077001600140608096800b001408a803502620014005807702c200640078a410856120c01d400f814e00141ec80950131001601a800b076601dc05b8029000a058403380e1001e006420383f902620134013803b00d200bc023808100d500a601a800b00ee018c0c382fb007e00a2031c077001604c403184c90069018e05b83f70291011e1ae81448017000c01a83b301c60134023806309b20d5c00540358142018c1a480eb0a4a013420f84fb07ee0122005c0030142002c5a98117006a027a08bc003023a14ec0cc8116829303a4075401f803e134c0b84131826204e4013400783c20292001c003000e044a0a2c3670255037601c80dc827f2c5409f40af815e0cc4065413f86360d3a099c0bf024e0f42025c04b00b504be08c83488223082c02f409d80ee04fa001c00300ad025e03b85768083010409940918122044404b809d1175044644e80931141038607480e1018900860108058816b1d0400380b4817f04bc0a2400d817a03d4016818f015e004c0fa81f901ae00342b080ab1259) (ReplayFast.packedGroup 1 0x57000e001400080390002000c0038033003500160018001000a00dc0cb803e800b001c00180010276)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18092 : (runProg 6 (evenMask 217) (s18092,get4 s18092 0) p18092).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.H4 := by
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
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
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
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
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
  have Z1148 := (m.sepC 22 (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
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
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1598 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1804 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 0 [42, 44, 32] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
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
  have Z2242 := (m.sepC 43 (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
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
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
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
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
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
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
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
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3962 := (m.poolC true [59] [16, 32] 0 1 (by decide))
  have Z3970 := (m.poolC true [62] [16, 32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4321 := (m.poolC true [21, 26] [16] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4421 := (m.poolC true [25, 26] [16] 0 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4469 := (m.poolC true [26, 28] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 28] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4473 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4489 := (m.poolC true [26, 41] [16] 0 0 (by decide))
  have Z4491 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4501 := (m.poolC true [26, 59] [16] 0 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4509 := (m.poolC true [26, 62] [16] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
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
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h16 h22 h27 h30 h64 h76 h78 h87 h91 h92 h102 h108 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u12 := (R u76 Z565 76)
  have u23 := (R u87 Z1148 87)
  have u38 := (R u102 Z1943 102)
  have u43 := Z2208
  have u107 := Z2209
  have u105 := (R u108 (R u107 Z2226 107) 108)
  have u111 := (R u108 (R u107 Z2227 107) 108)
  have u99 := (R u108 (R u107 Z2228 107) 108)
  have u123 := (R u108 (R u107 Z2229 107) 108)
  have u75 := (R u108 (R u107 Z2230 107) 108)
  have u44 := (R u108 Z2242 108)
  have u106 := (R u108 (R u107 (R u76 Z2272 76) 107) 108)
  have u112 := (R u108 (R u107 (R u76 Z2275 76) 107) 108)
  have u100 := (R u108 (R u107 (R u76 Z2277 76) 107) 108)
  have u124 := (R u108 (R u107 (R u76 Z2278 76) 107) 108)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s18092 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z5605 u124 124),(R u1 Z3 1),(R u1 Z3 1)⟩,(R u87 Z1194 87),(R u113 Z2555 113),Z3710⟩,⟨⟨(R u8 Z307 8),Z5772,(R u8 Z307 8),(R u8 Z307 8)⟩,Z1493,Z2819,Z4299⟩,⟨⟨(R Z748 u16 16),(R (R Z7282 u64 64) u128 128),(R Z748 u16 16),(R Z748 u16 16)⟩,(R u43 Z1804 43),(R u43 Z3002 43),Z4732⟩,⟨⟨Z1018,(R (R Z7563 u64 64) u128 128),Z1018,Z1018⟩,(R u43 Z2221 43),Z3412,(R (R (R Z5255 u27 27) u91 91) u124 124)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z5666 u27 27) u91 91) u106 106),(R u1 Z40 1),(R u1 Z40 1)⟩,Z1238,Z2646,Z3769⟩,⟨⟨(R u8 Z369 8),Z6740,(R u8 Z369 8),(R u8 Z369 8)⟩,Z1560,Z2852,Z4468⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R (R Z7353 u16 16) u30 30) u92 92),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,(R u102 Z1976 102),(R u45 Z3125 45),(R Z5087 u78 78)⟩,⟨⟨(R Z1068 u23 23),Z7678,(R Z1068 u23 23),(R Z1068 u23 23)⟩,(R u109 Z2327 109),Z3491,Z5363⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z5691 u27 27) u91 91),(R u1 Z89 1),(R u1 Z89 1)⟩,Z1309,(R u49 Z2688 49),Z3829⟩,⟨⟨(R Z480 u12 12),(R (R (R Z6931 u16 16) u64 64) u128 128),(R Z480 u12 12),(R Z480 u12 12)⟩,Z1608,(R Z2888 u128 128),(R (R (R Z4496 u27 27) u91 91) u112 112)⟩,⟨⟨Z933,(R (R Z7410 u64 64) u128 128),Z933,Z933⟩,Z2006,Z3191,(R (R (R Z5136 u27 27) u78 78) u91 91)⟩,⟨⟨Z1133,(R (R (R Z7762 u64 64) u92 92) u128 128),Z1133,Z1133⟩,(R (R (R Z2458 u16 16) u44 44) u64 64),Z3547,(R (R (R Z5444 u22 22) u27 27) u91 91)⟩⟩,⟨⟨⟨(R u1 Z201 1),(R (R Z5707 u27 27) u91 91),(R u1 Z201 1),(R u1 Z201 1)⟩,(R Z1354 u92 92),Z2773,Z3879⟩,⟨⟨(R u45 Z628 45),(R (R (R Z7144 u30 30) u64 64) u128 128),(R u45 Z628 45),(R u45 Z628 45)⟩,(R (R Z1674 u92 92) u128 128),Z2956,Z4588⟩,⟨⟨Z995,(R (R Z7478 u64 64) u128 128),Z995,Z995⟩,(R u8 Z2058 8),(R (R (R Z3262 u111 111) u123 123) u128 128),(R Z5192 u78 78)⟩,⟨⟨(R u87 Z1177 87),Z7834,(R u87 Z1177 87),(R u87 Z1177 87)⟩,Z2522,Z3616,(R (R Z5491 u22 22) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z5651 u124 124),(R u65 Z20 65),(R u65 Z20 65)⟩,Z1201,Z2574,Z3735⟩,⟨⟨(R u87 Z343 87),(R Z5783 u124 124),(R u87 Z343 87),(R u87 Z343 87)⟩,Z1514,(R u87 Z2828 87),(R (R (R Z4322 u22 22) u27 27) u91 91)⟩,⟨⟨(R (R Z773 u75 75) u111 111),(R Z7293 u16 16),(R (R Z773 u75 75) u111 111),(R (R Z773 u75 75) u111 111)⟩,Z1856,Z3067,(R Z5062 u78 78)⟩,⟨⟨Z1025,(R (R Z7632 u64 64) u128 128),Z1025,Z1025⟩,(R (R u43 Z2225 43) u44 44),Z3451,Z5267⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5670 u27 27) u91 91),(R u1 Z44 1),(R u1 Z44 1)⟩,Z1254,Z2651,Z3793⟩,⟨⟨(R (R u8 Z378 8) u16 16),(R (R Z6805 u64 64) u128 128),(R (R u8 Z378 8) u16 16),(R (R u8 Z378 8) u16 16)⟩,Z1572,(R Z2861 u64 64),(R (R Z4472 u27 27) u91 91)⟩,⟨⟨(R Z906 u22 22),(R (R Z7364 u16 16) u30 30),(R Z906 u22 22),(R Z906 u22 22)⟩,(R u102 Z1984 102),(R u109 Z3141 109),(R Z5116 u78 78)⟩,⟨⟨(R u87 Z1082 87),(R (R Z7684 u64 64) u128 128),(R u87 Z1082 87),(R u87 Z1082 87)⟩,(R u45 Z2332 45),Z3498,(R Z5376 u106 106)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R (R (R Z5695 u27 27) u91 91) u106 106) u124 124),(R u65 Z115 65),(R u65 Z115 65)⟩,Z1316,(R u113 Z2708 113),Z3858⟩,⟨⟨(R (R Z510 u78 78) u106 106),Z6974,(R (R Z510 u78 78) u106 106),(R (R Z510 u78 78) u106 106)⟩,(R u87 Z1618 87),(R Z2892 u128 128),(R (R (R Z4502 u27 27) u91 91) u124 124)⟩,⟨⟨(R Z959 u23 23),Z7429,(R Z959 u23 23),(R Z959 u23 23)⟩,Z2021,(R Z3207 u128 128),(R Z5146 u78 78)⟩,⟨⟨Z1137,(R (R (R Z7775 u30 30) u64 64) u128 128),Z1137,Z1137⟩,(R u49 Z2495 49),Z3581,(R (R (R (R Z5449 u22 22) u27 27) u91 91) u112 112)⟩⟩,⟨⟨⟨(R u65 Z226 65),Z5716,(R u65 Z226 65),(R u65 Z226 65)⟩,(R Z1359 u92 92),(R u102 Z2777 102),Z3884⟩,⟨⟨(R u109 Z660 109),(R (R Z7172 u64 64) u128 128),(R u109 Z660 109),(R u109 Z660 109)⟩,Z1678,Z2962,(R Z4616 u100 100)⟩,⟨⟨Z999,(R Z7502 u92 92),Z999,Z999⟩,(R u8 Z2068 8),Z3319,Z5207⟩,⟨⟨(R u87 Z1181 87),(R (R Z7841 u64 64) u128 128),(R u87 Z1181 87),(R u87 Z1181 87)⟩,(R u49 Z2527 49),Z3632,(R Z5505 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R (R Z5657 u27 27) u91 91) u106 106),(R u65 Z27 65),(R u65 Z27 65)⟩,(R u8 Z1221 8),(R u113 Z2602 113),Z3759⟩,⟨⟨(R u8 Z354 8),(R (R Z5856 u106 106) u112 112),(R u8 Z354 8),(R u8 Z354 8)⟩,Z1546,Z2834,(R Z4364 u22 22)⟩,⟨⟨(R u76 Z809 76),(R (R Z7310 u16 16) u92 92),(R u76 Z809 76),(R u76 Z809 76)⟩,(R Z1863 u44 44),(R (R Z3078 u44 44) u64 64),(R (R (R Z5076 u27 27) u78 78) u91 91)⟩,⟨⟨Z1034,(R (R (R Z7651 u64 64) u92 92) u128 128),Z1034,Z1034⟩,(R u45 Z2310 45),Z3458,(R (R Z5352 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R Z5676 u27 27) u91 91) u100 100),(R u65 Z64 65),(R u65 Z64 65)⟩,Z1290,(R Z2676 u124 124),Z3810⟩,⟨⟨(R u65 Z437 65),(R (R (R Z6847 u64 64) u92 92) u128 128),(R u65 Z437 65),(R u65 Z437 65)⟩,Z1588,Z2867,(R (R (R Z4480 u27 27) u91 91) u100 100)⟩,⟨⟨Z922,(R (R (R Z7391 u16 16) u64 64) u128 128),Z922,Z922⟩,(R u102 Z1988 102),(R u109 Z3150 109),(R Z5126 u78 78)⟩,⟨⟨Z1124,(R (R Z7711 u64 64) u128 128),Z1124,Z1124⟩,(R u45 Z2339 45),Z3506,Z5380⟩⟩,⟨⟨⟨Z141,(R (R (R (R Z5699 u27 27) u91 91) u112 112) u124 124),Z141,Z141⟩,Z1323,Z2745,Z3863⟩,⟨⟨(R u76 Z602 76),(R (R (R Z7008 u30 30) u64 64) u128 128),(R u76 Z602 76),(R u76 Z602 76)⟩,(R (R (R Z1648 u16 16) u30 30) u64 64),(R u113 Z2924 113),(R (R Z4508 u27 27) u91 91)⟩,⟨⟨(R u87 Z981 87),(R Z7447 u92 92),(R u87 Z981 87),(R u87 Z981 87)⟩,(R Z2046 u111 111),Z3211,(R Z5156 u78 78)⟩,⟨⟨Z1142,(R (R (R Z7790 u30 30) u64 64) u128 128),Z1142,Z1142⟩,(R u113 Z2507 113),Z3591,(R (R (R Z5453 u22 22) u27 27) u91 91)⟩⟩,⟨⟨⟨Z247,(R Z5745 u112 112),Z247,Z247⟩,Z1431,Z2782,Z3970⟩,⟨⟨(R (R Z692 u16 16) u30 30),(R (R Z7237 u64 64) u128 128),(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,(R u113 (R u65 Z1723 65) 113),Z2979,(R Z4688 u106 106)⟩,⟨⟨Z1003,(R Z7525 u92 92),Z1003,Z1003⟩,(R u45 (R u43 Z2103 43) 45),Z3327,(R Z5221 u22 22)⟩,⟨⟨(R u87 Z1186 87),(R (R Z7847 u64 64) u128 128),(R u87 Z1186 87),(R u87 Z1186 87)⟩,(R u49 Z2531 49),Z3641,(R (R (R Z5589 u27 27) u91 91) u100 100)⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z5661 u27 27) u91 91),Z35,Z35⟩,(R u87 Z1231 87),Z2633,Z3763⟩,⟨⟨(R u8 Z360 8),Z6713,(R u8 Z360 8),(R u8 Z360 8)⟩,Z1552,Z2844,(R Z4452 u112 112)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z7333 u16 16) u92 92),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,(R Z1913 u38 38),(R u45 Z3113 45),(R (R Z5083 u78 78) u112 112)⟩,⟨⟨(R Z1041 u92 92),Z7673,(R Z1041 u92 92),(R Z1041 u92 92)⟩,(R u109 Z2316 109),Z3465,(R (R Z5359 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z5687 u27 27) u91 91) u106 106),(R u65 Z68 65),(R u65 Z68 65)⟩,(R Z1304 u91 91),(R (R Z2680 u100 100) u124 124),Z3817⟩,⟨⟨Z459,Z6889,Z459,Z459⟩,Z1601,Z2873,(R (R (R Z4492 u27 27) u91 91) u106 106)⟩,⟨⟨Z928,Z7399,Z928,Z928⟩,(R u102 Z1993 102),(R (R Z3180 u30 30) u64 64),(R (R (R (R Z5132 u27 27) u78 78) u91 91) u106 106)⟩,⟨⟨Z1128,(R (R (R (R Z7740 u30 30) u64 64) u92 92) u128 128),Z1128,Z1128⟩,(R u45 (R u43 Z2394 43) 45),Z3524,Z5413⟩⟩,⟨⟨⟨(R u76 Z181 76),(R (R Z5703 u27 27) u91 91),(R u76 Z181 76),(R u76 Z181 76)⟩,Z1341,(R (R Z2760 u22 22) u38 38),Z3874⟩,⟨⟨(R (R u76 (R Z612 u75 75) 76) u92 92),(R (R (R Z7067 u16 16) u64 64) u128 128),(R (R u76 (R Z612 u75 75) 76) u92 92),(R (R u76 (R Z612 u75 75) 76) u92 92)⟩,Z1654,Z2946,(R (R Z4512 u27 27) u91 91)⟩,⟨⟨Z991,(R (R (R Z7460 u30 30) u64 64) u128 128),Z991,Z991⟩,Z2054,(R Z3236 u64 64),(R (R Z5185 u78 78) u112 112)⟩,⟨⟨Z1146,(R (R Z7807 u64 64) u128 128),Z1146,Z1146⟩,(R u113 Z2512 113),Z3611,(R (R Z5461 u22 22) u124 124)⟩⟩,⟨⟨⟨(R u102 Z292 102),(R Z5757 u100 100),(R u102 Z292 102),(R u102 Z292 102)⟩,Z1477,Z2801,(R Z4184 u78 78)⟩,⟨⟨(R (R Z697 u16 16) u30 30),(R Z7263 u30 30),(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,(R Z1756 u38 38),(R (R Z2995 u106 106) u124 124),(R Z4704 u112 112)⟩,⟨⟨Z1007,(R (R (R Z7538 u30 30) u64 64) u128 128),Z1007,Z1007⟩,(R Z2177 u44 44),Z3375,(R (R Z5248 u27 27) u91 91)⟩,⟨(R u87 Z1190 87),(R u113 Z2551 113),Z3668,(R (R Z5594 u27 27) u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z5614 u124 124),(R u1 Z4 1),(R u1 Z4 1)⟩,(R u87 Z1196 87),(R u113 Z2556 113),Z3713⟩,⟨⟨(R u8 Z309 8),(R (R Z5776 u106 106) u124 124),(R u8 Z309 8),(R u8 Z309 8)⟩,Z1497,(R u87 Z2820 87),(R Z4304 u124 124)⟩,⟨⟨(R Z749 u16 16),(R (R Z7286 u64 64) u128 128),(R Z749 u16 16),(R Z749 u16 16)⟩,Z1849,(R u43 Z3005 43),(R Z5057 u78 78)⟩,⟨⟨Z1019,Z7567,Z1019,Z1019⟩,(R u43 Z2222 43),Z3415,(R (R Z5256 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z5667 u27 27) u91 91) u112 112),(R u1 Z41 1),(R u1 Z41 1)⟩,Z1240,Z2647,Z3771⟩,⟨⟨(R u8 Z372 8),(R (R (R Z6778 u16 16) u64 64) u128 128),(R u8 Z372 8),(R u8 Z372 8)⟩,Z1563,Z2853,(R (R Z4469 u27 27) u91 91)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z7357 u16 16) u92 92),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,(R u102 Z1979 102),(R u109 Z3134 109),(R (R (R (R Z5090 u22 22) u27 27) u78 78) u91 91)⟩,⟨⟨(R u87 Z1070 87),Z7679,(R u87 Z1070 87),(R u87 Z1070 87)⟩,(R (R u109 (R Z2328 u105 105) 109) u111 111),Z3493,(R Z5370 u124 124)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z5692 u27 27) u91 91),(R u1 Z91 1),(R u1 Z91 1)⟩,Z1310,(R u49 Z2693 49),Z3830⟩,⟨⟨(R Z483 u12 12),(R (R Z6945 u64 64) u128 128),(R Z483 u12 12),(R Z483 u12 12)⟩,(R u87 Z1612 87),Z2889,(R (R Z4498 u27 27) u91 91)⟩,⟨⟨Z934,(R (R Z7422 u64 64) u128 128),Z934,Z934⟩,Z2012,Z3203,(R (R (R Z5137 u27 27) u78 78) u91 91)⟩,⟨⟨Z1134,(R (R (R Z7765 u64 64) u92 92) u128 128),Z1134,Z1134⟩,(R (R (R Z2460 u16 16) u44 44) u64 64),Z3550,(R (R (R (R Z5445 u22 22) u27 27) u91 91) u100 100)⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z5711 u106 106),(R u1 Z206 1),(R u1 Z206 1)⟩,(R Z1355 u92 92),(R u102 Z2774 102),Z3880⟩,⟨⟨(R u45 Z634 45),(R (R Z7151 u64 64) u128 128),(R u45 Z634 45),(R u45 Z634 45)⟩,(R Z1675 u128 128),Z2957,(R (R Z4604 u100 100) u112 112)⟩,⟨⟨Z996,(R (R Z7482 u64 64) u128 128),Z996,Z996⟩,(R u8 Z2059 8),(R (R Z3263 u111 111) u123 123),(R (R Z5196 u27 27) u91 91)⟩,⟨⟨(R u87 Z1178 87),(R (R Z7836 u64 64) u128 128),(R u87 Z1178 87),(R u87 Z1178 87)⟩,(R u49 Z2523 49),Z3618,(R (R (R Z5500 u22 22) u112 112) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5653 u27 27) u91 91),(R u65 Z21 65),(R u65 Z21 65)⟩,(R u8 Z1218 8),(R u49 Z2576 49),Z3739⟩,⟨⟨(R u87 Z345 87),Z5784,(R u87 Z345 87),(R u87 Z345 87)⟩,Z1515,(R u87 Z2831 87),(R (R (R Z4324 u22 22) u27 27) u91 91)⟩,⟨⟨(R Z774 u111 111),(R (R Z7297 u16 16) u92 92),(R Z774 u111 111),(R Z774 u111 111)⟩,(R Z1858 u44 44),(R (R Z3073 u44 44) u64 64),(R (R Z5068 u78 78) u112 112)⟩,⟨⟨Z1027,(R (R Z7642 u64 64) u128 128),Z1027,Z1027⟩,(R u45 Z2300 45),Z3452,(R (R (R Z5315 u22 22) u27 27) u91 91)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5671 u27 27) u91 91),(R u1 Z45 1),(R u1 Z45 1)⟩,(R Z1278 u27 27),Z2661,Z3794⟩,⟨⟨(R (R u8 Z379 8) u16 16),(R Z6820 u30 30),(R (R u8 Z379 8) u16 16),(R (R u8 Z379 8) u16 16)⟩,Z1575,(R Z2864 u64 64),(R (R Z4473 u27 27) u91 91)⟩,⟨⟨Z907,(R (R (R (R Z7369 u16 16) u30 30) u64 64) u128 128),Z907,Z907⟩,(R u102 Z1985 102),(R u109 Z3143 109),(R Z5117 u78 78)⟩,⟨⟨Z1093,(R (R Z7686 u64 64) u128 128),Z1093,Z1093⟩,(R u45 Z2333 45),Z3500,(R Z5377 u112 112)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R (R Z5696 u27 27) u91 91) u106 106),(R u65 Z117 65),(R u65 Z117 65)⟩,Z1317,(R u113 Z2720 113),Z3859⟩,⟨⟨(R u43 Z525 43),Z6976,(R u43 Z525 43),(R u43 Z525 43)⟩,(R Z1621 u91 91),Z2893,(R (R (R Z4503 u27 27) u91 91) u124 124)⟩,⟨⟨(R Z960 u27 27),(R (R Z7433 u64 64) u128 128),(R Z960 u27 27),(R Z960 u27 27)⟩,Z2032,(R Z3208 u128 128),(R Z5147 u78 78)⟩,⟨⟨Z1138,(R (R (R Z7781 u30 30) u64 64) u128 128),Z1138,Z1138⟩,(R u49 Z2496 49),Z3583,(R (R (R Z5450 u22 22) u27 27) u91 91)⟩⟩,⟨⟨⟨(R u65 Z227 65),(R (R Z5738 u106 106) u112 112),(R u65 Z227 65),(R u65 Z227 65)⟩,Z1424,Z2778,Z3885⟩,⟨⟨(R u109 Z663 109),(R Z7193 u30 30),(R u109 Z663 109),(R u109 Z663 109)⟩,(R u49 (R u1 Z1688 1) 49),Z2963,(R (R Z4676 u106 106) u112 112)⟩,⟨⟨Z1000,Z7506,Z1000,Z1000⟩,(R u8 Z2069 8),Z3321,(R (R (R Z5210 u22 22) u27 27) u91 91)⟩,⟨⟨(R u87 Z1183 87),(R (R Z7842 u64 64) u128 128),(R u87 Z1183 87),(R u87 Z1183 87)⟩,(R u49 Z2528 49),Z3633,(R (R Z5507 u22 22) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R (R Z5658 u27 27) u91 91) u112 112),(R u65 Z30 65),(R u65 Z30 65)⟩,(R (R Z1223 u22 22) u23 23),(R u113 Z2605 113),Z3760⟩,⟨⟨(R u8 Z356 8),(R (R Z5860 u106 106) u124 124),(R u8 Z356 8),(R u8 Z356 8)⟩,Z1547,Z2840,(R (R Z4421 u27 27) u91 91)⟩,⟨⟨(R (R (R Z827 u72 72) u78 78) u112 112),(R Z7315 u16 16),(R (R (R Z827 u72 72) u78 78) u112 112),(R (R (R Z827 u72 72) u78 78) u112 112)⟩,Z1890,Z3105,(R Z5077 u78 78)⟩,⟨⟨(R Z1036 u92 92),(R Z7654 u30 30),(R Z1036 u92 92),(R Z1036 u92 92)⟩,(R u45 Z2311 45),Z3460,(R (R Z5353 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R (R Z5677 u27 27) u91 91) u100 100) u124 124),(R u65 Z65 65),(R u65 Z65 65)⟩,Z1299,(R Z2677 u100 100),Z3811⟩,⟨⟨(R u65 Z440 65),(R Z6851 u30 30),(R u65 Z440 65),(R u65 Z440 65)⟩,(R (R Z1594 u23 23) u27 27),Z2869,(R (R Z4488 u27 27) u91 91)⟩,⟨⟨Z923,(R (R (R Z7394 u16 16) u64 64) u128 128),Z923,Z923⟩,(R u102 Z1990 102),(R u109 Z3151 109),(R (R (R Z5127 u27 27) u78 78) u91 91)⟩,⟨⟨Z1125,(R (R Z7732 u64 64) u128 128),Z1125,Z1125⟩,(R u109 (R u102 Z2363 102) 109),Z3517,Z5381⟩⟩,⟨⟨⟨(R u8 Z148 8),(R (R (R Z5700 u27 27) u91 91) u112 112),(R u8 Z148 8),(R u8 Z148 8)⟩,Z1327,(R Z2755 u38 38),Z3866⟩,⟨⟨(R u108 (R u76 Z604 76) 108),(R (R Z7030 u64 64) u128 128),(R u108 (R u76 Z604 76) 108),(R u108 (R u76 Z604 76) 108)⟩,(R (R (R Z1649 u16 16) u30 30) u64 64),(R u113 Z2928 113),(R (R Z4509 u27 27) u91 91)⟩,⟨⟨(R Z986 u91 91),(R Z7448 u92 92),(R Z986 u91 91),(R Z986 u91 91)⟩,(R (R Z2047 u99 99) u111 111),(R Z3232 u64 64),(R (R Z5173 u78 78) u112 112)⟩,⟨⟨Z1143,(R (R (R Z7793 u30 30) u64 64) u128 128),Z1143,Z1143⟩,(R u113 Z2508 113),Z3595,(R (R Z5455 u22 22) u100 100)⟩⟩,⟨⟨⟨(R u8 Z249 8),(R Z5751 u124 124),(R u8 Z249 8),(R u8 Z249 8)⟩,(R (R Z1434 u12 12) u27 27),Z2787,(R (R (R Z4142 u27 27) u78 78) u91 91)⟩,⟨⟨(R Z693 u16 16),(R (R Z7247 u64 64) u128 128),(R Z693 u16 16),(R Z693 u16 16)⟩,Z1731,Z2990,(R Z4692 u106 106)⟩,⟨⟨Z1004,(R Z7526 u92 92),Z1004,Z1004⟩,(R u45 (R u43 Z2113 43) 45),Z3328,(R (R Z5235 u27 27) u91 91)⟩,⟨⟨(R u87 Z1187 87),(R (R Z7848 u64 64) u128 128),(R u87 Z1187 87),(R u87 Z1187 87)⟩,(R u49 Z2532 49),Z3654,(R (R Z5591 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z5662 u27 27) u91 91),(R u1 Z36 1),(R u1 Z36 1)⟩,(R u87 Z1232 87),Z2634,Z3764⟩,⟨⟨(R u8 Z363 8),Z6719,(R u8 Z363 8),(R u8 Z363 8)⟩,Z1554,Z2846,Z4456⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z7334 u16 16) u30 30),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,(R u109 (R u102 Z1918 102) 109),(R u45 Z3115 45),(R Z5084 u78 78)⟩,⟨⟨Z1042,Z7674,Z1042,Z1042⟩,(R u109 Z2317 109),Z3467,(R (R (R Z5360 u27 27) u91 91) u124 124)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z5688 u27 27) u91 91) u112 112),(R u65 Z69 65),(R u65 Z69 65)⟩,Z1305,(R u49 Z2682 49),Z3823⟩,⟨⟨Z466,Z6893,Z466,Z466⟩,Z1602,Z2878,(R (R (R Z4493 u27 27) u91 91) u112 112)⟩,⟨⟨Z930,(R Z7401 u92 92),Z930,Z930⟩,(R u102 Z1994 102),(R (R Z3181 u30 30) u64 64),(R (R (R (R Z5133 u27 27) u78 78) u91 91) u112 112)⟩,⟨⟨Z1129,(R (R (R Z7747 u64 64) u92 92) u128 128),Z1129,Z1129⟩,(R u45 (R u43 Z2395 43) 45),Z3525,(R Z5415 u124 124)⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u100 100),(R (R Z5704 u27 27) u91 91),(R (R Z190 u72 72) u100 100),(R (R Z190 u72 72) u100 100)⟩,Z1342,(R u102 Z2768 102),Z3875⟩,⟨⟨Z618,Z7110,Z618,Z618⟩,Z1665,Z2947,(R Z4553 u100 100)⟩,⟨⟨Z992,(R (R Z7467 u64 64) u128 128),Z992,Z992⟩,Z2055,(R (R (R Z3258 u111 111) u123 123) u128 128),(R (R Z5186 u78 78) u112 112)⟩,⟨⟨Z1147,(R (R Z7817 u64 64) u128 128),Z1147,Z1147⟩,(R u113 Z2513 113),Z3613,(R Z5463 u22 22)⟩⟩,⟨⟨⟨(R (R Z294 u72 72) u78 78),(R Z5759 u100 100),(R (R Z294 u72 72) u78 78),(R (R Z294 u72 72) u78 78)⟩,(R Z1489 u30 30),Z2804,(R Z4188 u78 78)⟩,⟨⟨Z724,(R (R (R Z7264 u30 30) u64 64) u128 128),Z724,Z724⟩,(R (R Z1781 u100 100) u106 106),(R (R Z2996 u106 106) u124 124),(R Z4712 u124 124)⟩,⟨⟨Z1008,Z7552,Z1008,Z1008⟩,(R Z2178 u44 44),Z3378,(R (R (R Z5252 u27 27) u91 91) u106 106)⟩,⟨(R u87 Z1191 87),(R u113 Z2552 113),Z3680,(R (R (R Z5595 u27 27) u91 91) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z5615,(R u1 Z8 1),(R u1 Z8 1)⟩,(R u87 Z1197 87),(R u113 Z2557 113),Z3716⟩,⟨⟨(R u87 Z340 87),(R Z5777 u106 106),(R u87 Z340 87),(R u87 Z340 87)⟩,Z1498,(R u87 Z2822 87),(R Z4320 u22 22)⟩,⟨⟨Z758,(R (R Z7289 u64 64) u128 128),Z758,Z758⟩,Z1850,(R u43 Z3007 43),(R Z5060 u78 78)⟩,⟨⟨Z1021,(R (R (R Z7596 u64 64) u92 92) u128 128),Z1021,Z1021⟩,(R u43 Z2223 43),Z3417,(R (R Z5257 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5668 u27 27) u91 91),(R u1 Z42 1),(R u1 Z42 1)⟩,Z1242,Z2648,Z3773⟩,⟨⟨(R (R u8 Z375 8) u16 16),(R (R Z6792 u64 64) u128 128),(R (R u8 Z375 8) u16 16),(R (R u8 Z375 8) u16 16)⟩,(R Z1568 u78 78),Z2856,(R (R Z4470 u27 27) u91 91)⟩,⟨⟨(R Z904 u22 22),(R (R (R (R Z7361 u16 16) u64 64) u92 92) u128 128),(R Z904 u22 22),(R Z904 u22 22)⟩,(R u102 Z1981 102),(R u109 Z3137 109),(R (R Z5098 u22 22) u78 78)⟩,⟨⟨(R u87 Z1071 87),(R (R Z7681 u64 64) u128 128),(R u87 Z1071 87),(R u87 Z1071 87)⟩,Z2329,Z3495,Z5372⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R (R (R Z5693 u27 27) u91 91) u106 106) u112 112),(R u1 Z92 1),(R u1 Z92 1)⟩,Z1311,(R u49 Z2694 49),Z3831⟩,⟨⟨(R u76 Z488 76),(R (R Z6958 u64 64) u128 128),(R u76 Z488 76),(R u76 Z488 76)⟩,(R u87 Z1613 87),(R Z2890 u128 128),(R (R Z4500 u27 27) u91 91)⟩,⟨⟨(R (R Z957 u23 23) u27 27),(R Z7424 u92 92),(R (R Z957 u23 23) u27 27),(R (R Z957 u23 23) u27 27)⟩,Z2018,(R Z3205 u128 128),(R (R Z5143 u78 78) u112 112)⟩,⟨⟨Z1135,(R (R (R Z7768 u64 64) u92 92) u128 128),Z1135,Z1135⟩,(R u49 Z2490 49),Z3553,(R (R (R Z5447 u22 22) u27 27) u91 91)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z5714 u124 124),(R u65 Z221 65),(R u65 Z221 65)⟩,(R Z1356 u92 92),Z2775,Z3881⟩,⟨⟨(R u109 Z657 109),(R (R Z7166 u64 64) u128 128),(R u109 Z657 109),(R u109 Z657 109)⟩,(R (R Z1676 u92 92) u128 128),Z2958,(R Z4608 u100 100)⟩,⟨⟨Z997,(R (R Z7485 u64 64) u128 128),Z997,Z997⟩,Z2066,Z3317,Z5197⟩,⟨⟨(R u87 Z1179 87),Z7837,(R u87 Z1179 87),(R u87 Z1179 87)⟩,(R u49 Z2525 49),Z3619,(R (R Z5502 u22 22) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z5654 u27 27) u91 91) u100 100),(R u65 Z23 65),(R u65 Z23 65)⟩,Z1219,(R u49 Z2579 49),Z3756⟩,⟨⟨(R u87 Z346 87),(R Z5786 u124 124),(R u87 Z346 87),(R u87 Z346 87)⟩,Z1516,(R u87 Z2832 87),(R (R Z4357 u22 22) u124 124)⟩,⟨⟨(R (R Z775 u75 75) u111 111),(R Z7302 u16 16),(R (R Z775 u75 75) u111 111),(R (R Z775 u75 75) u111 111)⟩,(R Z1859 u44 44),(R (R Z3075 u44 44) u64 64),(R (R Z5070 u78 78) u124 124)⟩,⟨⟨Z1028,(R Z7646 u92 92),Z1028,Z1028⟩,(R u45 Z2301 45),Z3454,(R (R Z5324 u22 22) u124 124)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R (R Z5674 u27 27) u91 91) u100 100) u106 106),(R u65 Z62 65),(R u65 Z62 65)⟩,Z1286,Z2667,Z3799⟩,⟨⟨(R u1 Z411 1),Z6821,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1576,(R Z2865 u64 64),(R (R Z4474 u27 27) u91 91)⟩,⟨⟨(R Z908 u22 22),(R (R (R Z7376 u16 16) u64 64) u128 128),(R Z908 u22 22),(R Z908 u22 22)⟩,(R u102 Z1986 102),(R u109 Z3145 109),(R (R Z5122 u78 78) u112 112)⟩,⟨⟨Z1122,(R (R (R Z7696 u64 64) u92 92) u128 128),Z1122,Z1122⟩,(R u45 Z2335 45),Z3501,Z5378⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R (R Z5697 u27 27) u91 91) u106 106),(R u65 Z126 65),(R u65 Z126 65)⟩,Z1321,Z2734,Z3860⟩,⟨⟨(R u43 Z530 43),(R (R Z6981 u64 64) u128 128),(R u43 Z530 43),(R u43 Z530 43)⟩,Z1625,(R u49 Z2902 49),(R (R (R Z4504 u27 27) u91 91) u124 124)⟩,⟨⟨(R u87 Z968 87),(R (R Z7443 u64 64) u128 128),(R u87 Z968 87),(R u87 Z968 87)⟩,(R (R Z2043 u99 99) u111 111),Z3209,(R (R Z5152 u78 78) u112 112)⟩,⟨⟨Z1139,(R Z7782 u30 30),Z1139,Z1139⟩,(R u49 Z2505 49),Z3585,(R (R (R (R Z5451 u22 22) u27 27) u91 91) u124 124)⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z5742 u106 106),(R u65 Z237 65),(R u65 Z237 65)⟩,Z1426,(R u102 Z2779 102),Z3886⟩,⟨⟨(R u109 Z664 109),(R (R Z7201 u64 64) u128 128),(R u109 Z664 109),(R u109 Z664 109)⟩,(R u49 (R u1 Z1697 1) 49),Z2965,(R Z4680 u106 106)⟩,⟨⟨Z1001,Z7507,Z1001,Z1001⟩,(R u102 Z2078 102),Z3322,(R Z5211 u22 22)⟩,⟨⟨(R u87 Z1184 87),Z7843,(R u87 Z1184 87),(R u87 Z1184 87)⟩,(R u49 Z2529 49),Z3635,(R (R Z5587 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z5659 u27 27) u91 91),(R u65 Z32 65),(R u65 Z32 65)⟩,(R u87 Z1228 87),(R u113 Z2614 113),Z3761⟩,⟨⟨(R u8 Z357 8),(R (R (R Z6597 u30 30) u64 64) u128 128),(R u8 Z357 8),(R u8 Z357 8)⟩,Z1549,Z2841,(R (R Z4423 u27 27) u91 91)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R (R Z7319 u16 16) u64 64) u128 128),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,(R u45 Z1904 45),(R u45 Z3108 45),(R Z5078 u78 78)⟩,⟨⟨(R Z1037 u92 92),(R Z7655 u30 30),(R Z1037 u92 92),(R Z1037 u92 92)⟩,(R u45 Z2312 45),Z3462,(R (R (R Z5357 u27 27) u91 91) u106 106)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z5678 u27 27) u91 91) u100 100),(R u65 Z66 65),(R u65 Z66 65)⟩,(R Z1301 u91 91),(R (R Z2678 u100 100) u124 124),Z3813⟩,⟨⟨(R u65 Z449 65),(R (R (R Z6855 u30 30) u64 64) u128 128),(R u65 Z449 65),(R u65 Z449 65)⟩,(R (R Z1598 u23 23) u27 27),Z2870,(R (R (R Z4489 u27 27) u91 91) u106 106)⟩,⟨⟨Z926,(R (R (R Z7396 u16 16) u64 64) u128 128),Z926,Z926⟩,(R u102 Z1991 102),Z3158,(R (R (R Z5128 u27 27) u78 78) u91 91)⟩,⟨⟨Z1126,(R (R Z7735 u30 30) u92 92),Z1126,Z1126⟩,(R u45 (R u43 Z2383 43) 45),Z3519,(R (R Z5409 u112 112) u124 124)⟩⟩,⟨⟨⟨(R u8 Z160 8),(R (R (R Z5701 u27 27) u91 91) u112 112),(R u8 Z160 8),(R u8 Z160 8)⟩,Z1338,(R (R Z2757 u22 22) u38 38),Z3868⟩,⟨⟨(R u108 (R u76 Z606 76) 108),(R (R Z7033 u64 64) u128 128),(R u108 (R u76 Z606 76) 108),(R u108 (R u76 Z606 76) 108)⟩,(R (R Z1650 u16 16) u64 64),(R u113 Z2937 113),(R (R Z4510 u27 27) u91 91)⟩,⟨⟨Z989,(R (R (R Z7452 u64 64) u92 92) u128 128),Z989,Z989⟩,(R (R Z2048 u99 99) u111 111),(R Z3234 u64 64),(R Z5174 u78 78)⟩,⟨⟨Z1144,(R (R (R Z7795 u30 30) u64 64) u128 128),Z1144,Z1144⟩,(R u113 Z2509 113),Z3608,(R (R Z5459 u22 22) u112 112)⟩⟩,⟨⟨⟨(R u8 Z258 8),Z5752,(R u8 Z258 8),(R u8 Z258 8)⟩,(R (R Z1437 u12 12) u27 27),Z2789,(R (R (R Z4144 u27 27) u78 78) u91 91)⟩,⟨⟨(R (R Z694 u16 16) u30 30),(R (R Z7248 u30 30) u92 92),(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,Z1745,(R (R Z2993 u106 106) u124 124),(R Z4696 u112 112)⟩,⟨⟨Z1005,(R (R (R Z7530 u64 64) u92 92) u128 128),Z1005,Z1005⟩,Z2175,Z3372,(R Z5244 u124 124)⟩,⟨⟨(R u87 Z1188 87),(R (R Z7850 u64 64) u128 128),(R u87 Z1188 87),(R u87 Z1188 87)⟩,(R u113 Z2549 113),Z3656,(R (R (R Z5592 u27 27) u91 91) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R (R (R Z5663 u27 27) u91 91) u100 100),(R u1 Z38 1),(R u1 Z38 1)⟩,(R u87 Z1234 87),Z2639,Z3765⟩,⟨⟨(R u8 Z365 8),Z6723,(R u8 Z365 8),(R u8 Z365 8)⟩,Z1556,Z2847,(R Z4460 u124 124)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R (R Z7342 u16 16) u64 64) u128 128),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,(R u102 Z1973 102),(R u45 Z3121 45),(R (R Z5085 u78 78) u124 124)⟩,⟨⟨(R (R Z1064 u22 22) u23 23),Z7675,(R (R Z1064 u22 22) u23 23),(R (R Z1064 u22 22) u23 23)⟩,(R u109 Z2325 109),Z3488,(R (R Z5361 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5689 u27 27) u91 91),(R u65 Z70 65),(R u65 Z70 65)⟩,(R Z1306 u91 91),(R u49 Z2686 49),Z3825⟩,⟨⟨Z477,Z6895,Z477,Z477⟩,(R u87 Z1606 87),Z2879,(R (R (R Z4494 u27 27) u91 91) u112 112)⟩,⟨⟨Z931,Z7405,Z931,Z931⟩,(R u102 Z1995 102),(R (R Z3182 u30 30) u64 64),(R (R (R Z5134 u27 27) u78 78) u91 91)⟩,⟨⟨Z1131,(R (R (R Z7753 u64 64) u92 92) u128 128),Z1131,Z1131⟩,(R (R Z2456 u44 44) u64 64),Z3545,(R (R (R Z5431 u22 22) u27 27) u91 91)⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R (R Z5705 u27 27) u91 91) u124 124),(R u1 Z195 1),(R u1 Z195 1)⟩,Z1343,Z2769,Z3876⟩,⟨⟨(R u45 Z622 45),Z7112,(R u45 Z622 45),(R u45 Z622 45)⟩,(R Z1672 u92 92),Z2952,Z4562⟩,⟨⟨Z993,(R (R Z7473 u64 64) u128 128),Z993,Z993⟩,(R u8 Z2056 8),(R (R (R Z3260 u111 111) u123 123) u128 128),(R (R Z5190 u78 78) u124 124)⟩,⟨⟨(R u87 Z1175 87),(R (R Z7826 u64 64) u128 128),(R u87 Z1175 87),(R u87 Z1175 87)⟩,(R u113 Z2518 113),Z3614,(R (R (R Z5476 u22 22) u100 100) u112 112)⟩⟩,⟨⟨⟨Z300,(R Z5769 u112 112),Z300,Z300⟩,(R Z1490 u30 30),(R Z2810 u23 23),(R (R Z4206 u27 27) u91 91)⟩,⟨⟨(R Z746 u16 16),(R (R Z7271 u64 64) u128 128),(R Z746 u16 16),(R Z746 u16 16)⟩,(R u43 Z1789 43),(R Z2997 u106 106),Z4716⟩,⟨⟨Z1009,(R (R Z7556 u64 64) u128 128),Z1009,Z1009⟩,(R u43 Z2217 43),Z3397,(R (R (R Z5253 u27 27) u91 91) u112 112)⟩,⟨(R u87 Z1192 87),(R u113 Z2553 113),Z3684,(R (R Z5596 u27 27) u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z5646 u112 112),(R u1 Z18 1),(R u1 Z18 1)⟩,(R u87 Z1198 87),(R u113 Z2558 113),Z3733⟩,⟨⟨(R u87 Z342 87),(R (R Z5780 u112 112) u124 124),(R u87 Z342 87),(R u87 Z342 87)⟩,Z1513,(R u87 Z2823 87),(R (R (R Z4321 u22 22) u27 27) u91 91)⟩,⟨⟨(R (R Z772 u75 75) u111 111),(R (R Z7292 u64 64) u128 128),(R (R Z772 u75 75) u111 111),(R (R Z772 u75 75) u111 111)⟩,Z1853,(R u43 Z3011 43),(R (R (R Z5061 u27 27) u78 78) u91 91)⟩,⟨⟨Z1022,(R (R (R Z7604 u30 30) u64 64) u128 128),Z1022,Z1022⟩,(R u43 Z2224 43),Z3428,(R Z5265 u124 124)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R Z5669 u27 27) u91 91) u124 124),(R u1 Z43 1),(R u1 Z43 1)⟩,(R Z1253 u72 72),Z2650,Z3774⟩,⟨⟨(R (R u8 Z377 8) u16 16),(R Z6797 u30 30),(R (R u8 Z377 8) u16 16),(R (R u8 Z377 8) u16 16)⟩,(R Z1571 u78 78),Z2859,(R (R Z4471 u27 27) u91 91)⟩,⟨⟨(R Z905 u22 22),(R (R Z7362 u16 16) u30 30),(R Z905 u22 22),(R Z905 u22 22)⟩,(R u102 Z1982 102),(R u109 Z3139 109),(R (R (R Z5115 u27 27) u78 78) u91 91)⟩,⟨⟨(R u87 Z1072 87),Z7682,(R u87 Z1072 87),(R u87 Z1072 87)⟩,(R u45 Z2330 45),Z3496,(R Z5373 u100 100)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R (R Z5694 u27 27) u91 91) u106 106),(R u1 Z100 1),(R u1 Z100 1)⟩,Z1315,(R u49 Z2700 49),Z3854⟩,⟨⟨(R u76 Z499 76),(R (R Z6970 u64 64) u128 128),(R u76 Z499 76),(R u76 Z499 76)⟩,Z1614,(R Z2891 u128 128),(R (R (R Z4501 u27 27) u91 91) u124 124)⟩,⟨⟨(R (R Z958 u23 23) u27 27),Z7428,(R (R Z958 u23 23) u27 27),(R (R Z958 u23 23) u27 27)⟩,Z2020,(R Z3206 u128 128),(R (R Z5145 u78 78) u124 124)⟩,⟨⟨Z1136,(R Z7770 u30 30),Z1136,Z1136⟩,(R u49 Z2491 49),Z3557,(R (R (R (R Z5448 u22 22) u27 27) u91 91) u106 106)⟩⟩,⟨⟨⟨(R u65 Z225 65),Z5715,(R u65 Z225 65),(R u65 Z225 65)⟩,(R Z1357 u92 92),(R u102 Z2776 102),Z3882⟩,⟨⟨(R u109 Z659 109),(R (R Z7169 u64 64) u128 128),(R u109 Z659 109),(R u109 Z659 109)⟩,(R (R Z1677 u92 92) u128 128),Z2959,(R (R Z4612 u100 100) u124 124)⟩,⟨⟨Z998,(R (R Z7488 u64 64) u128 128),Z998,Z998⟩,(R u8 Z2067 8),Z3318,Z5198⟩,⟨⟨(R u87 Z1180 87),(R (R Z7839 u64 64) u128 128),(R u87 Z1180 87),(R u87 Z1180 87)⟩,(R u49 Z2526 49),Z3620,(R (R Z5503 u22 22) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z5656 u27 27) u91 91),(R u65 Z24 65),(R u65 Z24 65)⟩,(R u8 Z1220 8),(R u49 Z2588 49),Z3758⟩,⟨⟨(R Z348 u72 72),(R (R Z5844 u112 112) u124 124),(R Z348 u72 72),(R Z348 u72 72)⟩,Z1518,(R u87 Z2833 87),(R (R Z4360 u22 22) u124 124)⟩,⟨⟨(R (R Z776 u75 75) u111 111),(R (R (R Z7306 u16 16) u64 64) u128 128),(R (R Z776 u75 75) u111 111),(R (R Z776 u75 75) u111 111)⟩,(R Z1862 u44 44),(R (R Z3077 u44 44) u64 64),(R Z5071 u78 78)⟩,⟨⟨Z1031,(R Z7647 u92 92),Z1031,Z1031⟩,(R u45 Z2309 45),Z3456,(R (R Z5340 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R (R Z5675 u27 27) u91 91) u100 100) u112 112),(R u65 Z63 65),(R u65 Z63 65)⟩,Z1287,(R (R Z2675 u100 100) u124 124),Z3800⟩,⟨⟨(R u1 Z414 1),(R (R Z6828 u64 64) u128 128),(R u1 Z414 1),(R u1 Z414 1)⟩,Z1582,(R Z2866 u64 64),(R (R Z4476 u27 27) u91 91)⟩,⟨⟨Z920,(R (R (R Z7382 u16 16) u64 64) u128 128),Z920,Z920⟩,(R u102 Z1987 102),(R u109 Z3147 109),(R Z5125 u78 78)⟩,⟨⟨Z1123,(R (R (R Z7704 u30 30) u64 64) u128 128),Z1123,Z1123⟩,(R u45 Z2336 45),Z3503,(R Z5379 u124 124)⟩⟩,⟨⟨⟨(R (R Z139 u75 75) u99 99),(R (R (R Z5698 u27 27) u91 91) u112 112),(R (R Z139 u75 75) u99 99),(R (R Z139 u75 75) u99 99)⟩,Z1322,Z2736,Z3861⟩,⟨⟨(R (R Z533 u12 12) u27 27),(R (R (R Z7000 u64 64) u92 92) u128 128),(R (R Z533 u12 12) u27 27),(R (R Z533 u12 12) u27 27)⟩,Z1630,(R u49 Z2908 49),(R (R Z4506 u27 27) u91 91)⟩,⟨⟨(R u87 Z969 87),(R (R Z7444 u30 30) u92 92),(R u87 Z969 87),(R u87 Z969 87)⟩,(R (R Z2044 u99 99) u111 111),(R Z3210 u128 128),(R (R Z5154 u78 78) u124 124)⟩,⟨⟨Z1140,(R (R (R Z7786 u30 30) u64 64) u128 128),Z1140,Z1140⟩,(R u113 Z2506 113),Z3589,(R (R (R Z5452 u22 22) u27 27) u91 91)⟩⟩,⟨⟨⟨(R u65 Z239 65),(R (R Z5744 u112 112) u124 124),(R u65 Z239 65),(R u65 Z239 65)⟩,Z1428,(R u102 Z2780 102),(R Z3962 u124 124)⟩,⟨⟨(R Z665 u78 78),(R (R Z7226 u64 64) u128 128),(R Z665 u78 78),(R Z665 u78 78)⟩,(R u113 (R u65 Z1714 65) 113),Z2966,(R (R Z4684 u106 106) u124 124)⟩,⟨⟨Z1002,(R (R Z7511 u64 64) u128 128),Z1002,Z1002⟩,(R (R (R Z2100 u72 72) u100 100) u112 112),Z3325,(R (R Z5219 u22 22) u124 124)⟩,⟨⟨(R u87 Z1185 87),(R (R Z7845 u64 64) u128 128),(R u87 Z1185 87),(R u87 Z1185 87)⟩,(R u49 Z2530 49),Z3639,(R (R Z5588 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R (R (R Z5660 u27 27) u91 91) u124 124),(R u65 Z34 65),(R u65 Z34 65)⟩,(R u87 Z1229 87),Z2628,Z3762⟩,⟨⟨(R u8 Z359 8),(R (R (R Z6599 u30 30) u64 64) u128 128),(R u8 Z359 8),(R u8 Z359 8)⟩,Z1550,Z2843,(R Z4448 u106 106)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R (R Z7331 u16 16) u64 64) u128 128),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,(R u45 Z1905 45),(R u45 Z3111 45),(R (R Z5082 u78 78) u106 106)⟩,⟨⟨(R Z1040 u92 92),(R (R (R Z7659 u30 30) u64 64) u128 128),(R Z1040 u92 92),(R Z1040 u92 92)⟩,(R u109 Z2315 109),Z3464,(R (R (R Z5358 u27 27) u91 91) u112 112)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z5679 u27 27) u91 91) u100 100),(R u65 Z67 65),(R u65 Z67 65)⟩,(R Z1302 u91 91),(R (R Z2679 u100 100) u124 124),Z3816⟩,⟨⟨(R (R Z455 u75 75) u105 105),(R (R Z6873 u64 64) u128 128),(R (R Z455 u75 75) u105 105),(R (R Z455 u75 75) u105 105)⟩,(R u87 Z1600 87),Z2872,(R (R (R Z4491 u27 27) u91 91) u106 106)⟩,⟨⟨Z927,(R (R (R Z7397 u16 16) u64 64) u128 128),Z927,Z927⟩,(R u102 Z1992 102),Z3163,(R (R (R (R Z5129 u27 27) u78 78) u91 91) u100 100)⟩,⟨⟨Z1127,(R (R Z7739 u30 30) u92 92),Z1127,Z1127⟩,(R u45 (R u43 Z2393 43) 45),Z3521,(R Z5410 u112 112)⟩⟩,⟨⟨⟨(R u76 Z175 76),(R (R (R Z5702 u27 27) u91 91) u124 124),(R u76 Z175 76),(R u76 Z175 76)⟩,Z1340,(R (R Z2759 u22 22) u38 38),Z3873⟩,⟨⟨(R u108 (R u76 Z609 76) 108),(R (R Z7036 u64 64) u128 128),(R u108 (R u76 Z609 76) 108),(R u108 (R u76 Z609 76) 108)⟩,(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R Z2942 u105 105) u123 123),(R (R Z4511 u27 27) u91 91)⟩,⟨⟨Z990,(R Z7459 u30 30),Z990,Z990⟩,Z2049,(R Z3235 u64 64),(R (R (R Z5184 u78 78) u112 112) u124 124)⟩,⟨⟨Z1145,(R (R (R Z7796 u30 30) u64 64) u128 128),Z1145,Z1145⟩,(R u113 Z2511 113),Z3609,(R Z5460 u22 22)⟩⟩,⟨⟨⟨(R (R Z272 u22 22) u38 38),(R Z5754 u100 100),(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,Z1466,Z2795,(R (R Z4180 u78 78) u124 124)⟩,⟨⟨(R (R Z695 u16 16) u30 30),(R (R (R Z7256 u64 64) u92 92) u128 128),(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,(R Z1754 u38 38),(R Z2994 u124 124),(R (R Z4700 u112 112) u124 124)⟩,⟨⟨Z1006,(R Z7532 u30 30),Z1006,Z1006⟩,(R Z2176 u44 44),Z3373,(R (R Z5247 u27 27) u91 91)⟩,⟨(R u87 Z1189 87),(R u113 Z2550 113),Z3665,(R (R (R Z5593 u27 27) u91 91) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R (R Z5665 u27 27) u91 91),(R u1 Z39 1),(R u1 Z39 1)⟩,(R u87 Z1236 87),Z2645,Z3767⟩,⟨⟨(R u8 Z366 8),Z6736,(R u8 Z366 8),(R u8 Z366 8)⟩,Z1558,Z2850,Z4464⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R (R Z7352 u16 16) u64 64) u128 128),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,(R u102 Z1975 102),(R u45 Z3124 45),(R Z5086 u78 78)⟩,⟨⟨(R (R Z1065 u22 22) u23 23),(R (R Z7677 u64 64) u128 128),(R (R Z1065 u22 22) u23 23),(R (R Z1065 u22 22) u23 23)⟩,(R u109 Z2326 109),Z3489,(R (R Z5362 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z5690 u27 27) u91 91) u124 124),(R u65 Z71 65),(R u65 Z71 65)⟩,Z1307,(R u49 Z2687 49),Z3826⟩,⟨⟨Z478,(R (R Z6916 u64 64) u128 128),Z478,Z478⟩,(R u87 Z1607 87),Z2885,(R (R (R Z4495 u27 27) u91 91) u112 112)⟩,⟨⟨Z932,Z7406,Z932,Z932⟩,Z1996,(R (R Z3184 u30 30) u64 64),(R (R (R (R Z5135 u27 27) u78 78) u91 91) u124 124)⟩,⟨⟨Z1132,(R (R (R Z7758 u64 64) u92 92) u128 128),Z1132,Z1132⟩,(R (R Z2457 u16 16) u44 44),Z3546,(R (R (R Z5443 u22 22) u27 27) u91 91)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R (R Z5706 u27 27) u91 91) u124 124),(R u1 Z200 1),(R u1 Z200 1)⟩,Z1353,(R u102 Z2770 102),Z3878⟩,⟨⟨(R u45 Z625 45),(R (R Z7117 u64 64) u128 128),(R u45 Z625 45),(R u45 Z625 45)⟩,(R (R Z1673 u92 92) u128 128),Z2953,Z4574⟩,⟨⟨Z994,Z7474,Z994,Z994⟩,Z2057,(R (R Z3261 u111 111) u128 128),(R (R Z5191 u78 78) u124 124)⟩,⟨⟨(R u87 Z1176 87),Z7833,(R u87 Z1176 87),(R u87 Z1176 87)⟩,(R u113 Z2521 113),Z3615,(R (R (R Z5478 u22 22) u100 100) u124 124)⟩⟩,⟨⟨⟨(R u8 Z302 8),(R Z5771 u124 124),(R u8 Z302 8),(R u8 Z302 8)⟩,(R Z1491 u30 30),(R u87 Z2817 87),(R (R Z4208 u27 27) u91 91)⟩,⟨⟨(R Z747 u16 16),(R (R Z7277 u64 64) u128 128),(R Z747 u16 16),(R Z747 u16 16)⟩,(R u43 Z1801 43),(R (R Z2998 u106 106) u124 124),(R Z4724 u124 124)⟩,⟨⟨Z1016,(R (R Z7560 u64 64) u128 128),Z1016,Z1016⟩,(R u43 Z2218 43),Z3399,(R (R Z5254 u27 27) u91 91)⟩,⟨(R u87 Z1193 87),(R u113 Z2554 113),Z3708,(R (R Z5597 u27 27) u91 91)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18092 ok18092)
