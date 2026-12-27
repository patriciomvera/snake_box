import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1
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
private def s28612 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 100066497314832) (lf 57349) (lf 57349)) (node (lf 4094042155) (lf 9150666008041444212760) (lf 4094042155) (lf 4094042155)) (node (lf 12322920488879339913230) (lf 7231754255613330292744) (lf 12322920488879339913230) (lf 12322920488879339913230)) (lf 132507192074449)) (node (node (lf 10403029131) (lf 864791194952532022) (lf 10403029131) (lf 10403029131)) (node (lf 16443187365) (lf 9372026953419035902006) (lf 16443187365) (lf 16443187365)) (node (lf 1827015) (lf 90169483231246) (lf 1827015) (lf 1827015)) (lf 2089211)) (node (node (lf 1745045) (lf 1080980471888609364) (lf 1745045) (lf 1745045)) (node (lf 8523341879) (lf 9372062995410194464846) (lf 8523341879) (lf 8523341879)) (node (lf 193520556818524) (lf 114360215633956) (lf 193520556818524) (lf 193520556818524)) (lf 3178789)) (node (node (lf 8191075032088930599054) (lf 1080976068271767568) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 5302181895) (lf 1062972118612672548) (lf 5302181895) (lf 5302181895)) (node (lf 136904835899593) (lf 127555697705016) (lf 136904835899593) (lf 136904835899593)) (lf 3318163))) (node (node (node (lf 1089541) (lf 123151745310736) (lf 1089541) (lf 1089541)) (node (lf 7315365925) (lf 8855301933377975222302) (lf 7315365925) (lf 7315365925)) (node (lf 123709085556937) (lf 96766150443016) (lf 123709085556937) (lf 123709085556937)) (lf 1675403390463279188)) (node (node (lf 13758472325) (lf 900827140743299136) (lf 13758472325) (lf 13758472325)) (node (lf 9076626847213796245654) (lf 8855365002464456196160) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 5973286937) (lf 93468420816916) (lf 5973286937) (lf 5973286937)) (lf 115457101795695841518534718)) (node (node (lf 10671546503) (lf 1144050653250650179) (lf 10671546503) (lf 10671546503)) (node (lf 35738356260913) (lf 950350790235832332) (lf 35738356260913) (lf 35738356260913)) (node (lf 1892547) (lf 127554489745446) (lf 1892547) (lf 1892547)) (lf 3277113)) (node (node (lf 303139) (lf 7084261376612771282968) (lf 303139) (lf 303139)) (node (lf 128107132035271) (lf 1004403883784994864) (lf 128107132035271) (lf 128107132035271)) (node (lf 16846282987) (lf 13960200254) (lf 16846282987) (lf 16846282987)) (lf 3342697))) (node (node (node (lf 13221601413) (lf 864780748853870616) (lf 13221601413) (lf 13221601413)) (node (lf 11476983951) (lf 9150593953745941037086) (lf 11476983951) (lf 11476983951)) (node (lf 1990867) (lf 7010501415318493364236) (lf 1990867) (lf 1990867)) (lf 8523800679)) (node (node (lf 13892837519) (lf 1116999922857476160) (lf 13892837519) (lf 13892837519)) (node (lf 16711622839) (lf 9371864833728054919240) (lf 16711622839) (lf 16711622839)) (node (lf 761883) (lf 114360619106346) (lf 761883) (lf 761883)) (lf 3178761)) (node (node (lf 7969714099905612644488) (lf 918821190502694928) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 106115221553312) (lf 1004396184921784334) (lf 106115221553312) (lf 106115221553312)) (node (lf 15906709733) (lf 1062963872678117418) (lf 15906709733) (lf 15906709733)) (lf 3342661)) (node (node (lf 10847144912192639614982) (lf 9371765728147973521432) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 7181295691) (lf 116010825252920) (lf 7181295691) (lf 7181295691)) (lf 1957999) (lf 3277173))) (node (node (node (lf 40133852209157) (lf 819744752982736926) (lf 40133852209157) (lf 40133852209157)) (node (lf 62126769446929) (lf 9150485880549023481910) (lf 62126769446929) (lf 62126769446929)) (node (lf 680007) (lf 9395732492) (lf 680007) (lf 680007)) (lf 13872496543863466164280)) (node (node (lf 1220629) (lf 954875282128011340) (lf 1220629) (lf 1220629)) (node (lf 8254890035) (lf 9150512914241415659596) (lf 8254890035) (lf 8254890035)) (node (lf 1126021966727823514) (lf 13154648132) (lf 1126021966727823514) (lf 1126021966727823514)) (lf 3178773)) (node (node (lf 10403094669) (lf 918839882200645648) (lf 10403094669) (lf 10403094669)) (node (lf 97926681115941660810297348) (lf 122607895838776) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16577798375) (lf 936856486444302384) (lf 16577798375) (lf 16577798375)) (lf 3440975)) (node (node (lf 15637815461) (lf 8265060162915189489688) (lf 15637815461) (lf 15637815461)) (node (lf 112713566560397) (lf 778300) (lf 112713566560397) (lf 112713566560397)) (lf 140203773452495) (lf 3441023)))) (node (node (node (node (lf 1138821) (lf 105564055535632) (lf 1138821) (lf 1138821)) (node (lf 2885984269) (lf 7379517371482252951582) (lf 2885984269) (lf 2885984269)) (node (lf 131405532717199) (lf 765699906710355976) (lf 131405532717199) (lf 131405532717199)) (lf 132507057660081)) (node (node (lf 11476787339) (lf 918841538581725238) (lf 11476787339) (lf 11476787339)) (node (lf 134152768077988) (lf 7822320312737077985344) (lf 134152768077988) (lf 134152768077988)) (node (lf 1630359) (lf 9529950222) (lf 1630359) (lf 1630359)) (lf 17114816747)) (node (node (lf 2080579607) (lf 1144030862041055299) (lf 2080579607) (lf 2080579607)) (node (lf 106115691372703) (lf 9150666041026793046100) (lf 106115691372703) (lf 106115691372703)) (node (lf 1013431976446263456) (lf 1062963872275464228) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3162407)) (node (node (lf 8191210140077751713934) (lf 1117005965339246608) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 13490512007) (lf 116009617293350) (lf 13490512007) (lf 13490512007)) (node (lf 16712081641) (lf 12751192124) (lf 16712081641) (lf 16712081641)) (lf 3473761))) (node (node (node (lf 4630585349) (lf 131954482479120) (lf 4630585349) (lf 4630585349)) (node (lf 11068532865974057385996) (lf 7822320294045380313118) (lf 11068532865974057385996) (lf 11068532865974057385996)) (node (lf 8855446076609906966728) (lf 1044949471886901256) (lf 8855446076609906966728) (lf 8855446076609906966728)) (lf 16712114405)) (node (node (lf 17043571204103) (lf 927848738507571264) (lf 17043571204103) (lf 17043571204103)) (node (lf 35737953558553) (lf 8855392024062220468288) (lf 35737953558553) (lf 35737953558553)) (node (lf 16711885013) (lf 13959856148) (lf 16711885013) (lf 16711885013)) (lf 1148553160883421374)) (node (node (lf 1253401) (lf 864774695634010128) (lf 1253401) (lf 1253401)) (node (lf 11806208975238779568176) (lf 950360685840629772) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1990851) (lf 96768432144426) (lf 1990851) (lf 1990851)) (lf 3350935)) (node (node (lf 1351843) (lf 8264852997332330070040) (lf 1351843) (lf 1351843)) (node (lf 128107668971721) (lf 950367285326413872) (lf 128107668971721) (lf 128107668971721)) (node (lf 15772246187) (lf 13960249412) (lf 15772246187) (lf 15772246187)) (lf 3211631))) (node (node (node (lf 1006706695) (lf 900827138058944536) (lf 1006706695) (lf 1006706695)) (node (lf 12819161231) (lf 9372062969021915398174) (lf 12819161231) (lf 12819161231)) (node (lf 102762974726248130400632900) (lf 7010510422517748121612) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 16712130791)) (node (node (lf 26939175854089) (lf 927851485340483656) (lf 26939175854089) (lf 26939175854089)) (node (lf 16711688377) (lf 9150512912042392404040) (lf 16711688377) (lf 16711688377)) (node (lf 1007691) (lf 1062946279820984368) (lf 1007691) (lf 1007691)) (lf 3326217)) (node (node (lf 7969822190145161560200) (lf 1080950779503951888) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 614467) (lf 122609506304014) (lf 614467) (lf 614467)) (node (lf 15906676933) (lf 129753781469226) (lf 15906676933) (lf 15906676933)) (lf 3375433)) (node (node (lf 12282290311) (lf 7822284261949826400280) (lf 12282290311) (lf 12282290311)) (node (lf 15772278987) (lf 14966784056) (lf 15772278987) (lf 15772278987)) (lf 13503521126143666995278) (lf 3408249))) (node (node (node (lf 110511187370119) (lf 900809546275553310) (lf 110511187370119) (lf 110511187370119)) (node (lf 16174817457) (lf 8855355989767643299894) (lf 16174817457) (lf 16174817457)) (node (lf 974919) (lf 104463000387596) (lf 974919) (lf 974919)) (lf 13872496542763149099064)) (node (node (lf 10182981044251920580612) (lf 1117004870861127756) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 11585104751533025017882) (lf 9150539935839179931724) (lf 11585104751533025017882) (lf 11585104751533025017882)) (node (lf 794719) (lf 1071984265401319528) (lf 794719) (lf 794719)) (lf 3326229)) (node (node (lf 10738679948) (lf 1080969471201902608) (lf 10738679948) (lf 10738679948)) (node (lf 117111478853765) (lf 14161674400) (lf 117111478853765) (lf 117111478853765)) (node (lf 66528037642343) (lf 129754184122416) (lf 66528037642343) (lf 66528037642343)) (lf 3375445)) (node (node (lf 12416589961) (lf 7822347312344609701912) (lf 12416589961) (lf 12416589961)) (node (lf 130306155323533) (lf 1062972120357503038) (lf 130306155323533) (lf 130306155323533)) (lf 9372026984762366017742) (lf 10939293712)))) (node (node (node (node (lf 1138823) (lf 109964249595920) (lf 1138823) (lf 1138823)) (node (lf 7315218445) (lf 8855256897381701435422) (lf 7315218445) (lf 7315218445)) (node (lf 8781650092566125265038) (lf 7010501413119470108680) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 7852679219)) (node (node (lf 7453250302387237781643) (lf 1008906383028650038) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1499191) (lf 9371846814931498893376) (lf 1499191) (lf 1499191)) (node (lf 6510288981) (lf 1044949472289554446) (lf 6510288981) (lf 6510288981)) (lf 2048236)) (node (node (lf 2080563207) (lf 1117015865977405536) (lf 2080563207) (lf 2080563207)) (node (lf 140200686117023) (lf 9372026976508780085344) (lf 140200686117023) (lf 140200686117023)) (node (lf 942183) (lf 134151425392676) (lf 942183) (lf 942183)) (lf 3326247)) (node (node (lf 106113677910169) (lf 1117009263874179088) (lf 106113677910169) (lf 106113677910169)) (node (lf 1646665) (lf 1004407181917274154) (lf 1646665) (lf 1646665)) (node (lf 1925227) (lf 127557308317756) (lf 1925227) (lf 1925227)) (lf 3162467))) (node (node (node (lf 4630683653) (lf 139646432731152) (lf 4630683653) (lf 4630683653)) (node (lf 16040468651) (lf 9371846796239801221150) (lf 16040468651) (lf 16040468651)) (node (lf 1080987069898670280) (lf 129751499767816) (lf 1080987069898670280) (lf 1080987069898670280)) (lf 2007269)) (node (node (lf 9961593089371192508422) (lf 1008911880586788928) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 1405189058732695606) (lf 9150593972437638709312) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 15101272217) (lf 114360216453156) (lf 15101272217) (lf 15101272217)) (lf 3252619)) (node (node (lf 10330573011789929414664) (lf 954846689523597328) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 1441187618913452080) (lf 1004407179904008204) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 7852597349) (lf 114360618287146) (lf 7852597349) (lf 7852597349)) (lf 3506497)) (node (node (lf 1351717) (lf 7084369463003828371480) (lf 1351717) (lf 1351717)) (node (lf 8560226109437932765320) (lf 1062965522348212272) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7584194637) (lf 1062977069367787624) (lf 7584194637) (lf 7584194637)) (lf 3375473))) (node (node (node (lf 4764852231) (lf 1008895936929988632) (lf 4764852231) (lf 4764852231)) (node (lf 1071961176731369638) (lf 7822284278442500816950) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 1098997070630109380) (lf 8707628891700623392780) (lf 1098997070630109380) (lf 1098997070630109380)) (lf 17114783975)) (node (node (lf 1225005488064806920) (lf 1008916274136809539) (lf 1225005488064806920) (lf 1225005488064806920)) (node (lf 12953526425) (lf 9150539933640156676168) (lf 12953526425) (lf 12953526425)) (node (lf 2056415) (lf 104464342564924) (lf 2056415) (lf 2056415)) (lf 3162383)) (node (node (lf 221195) (lf 900819985864507408) (lf 221195) (lf 221195)) (node (lf 1613893) (lf 116008409333780) (lf 1613893) (lf 1613893)) (node (lf 15369543845) (lf 936849889374437424) (lf 15369543845) (lf 15369543845)) (lf 3375437)) (node (node (lf 11879637157) (lf 9371810764144247308312) (lf 11879637157) (lf 11879637157)) (node (lf 59928551710789) (lf 14161674300) (lf 59928551710789) (lf 59928551710789)) (lf 140203907735783) (lf 3506553))) (node (node (node (lf 13490004101) (lf 954870333990141982) (lf 13490004101) (lf 13490004101)) (node (lf 12282388627) (lf 9371873831031705026614) (lf 12282388627) (lf 12282388627)) (node (lf 1777875) (lf 13959790604) (lf 1777875) (lf 1777875)) (lf 1121531563521802424)) (node (node (lf 1220755) (lf 1144026468625399884) (lf 1220755) (lf 1220755)) (node (lf 1564735) (lf 9371954907919625748556) (lf 1564735) (lf 1564735)) (node (lf 1843423) (lf 765702100633337892) (lf 1843423) (lf 1843423)) (lf 3490073)) (node (node (lf 10551960965571011592206) (lf 927851479636181008) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 7822338331541218279556) (lf 1004396186398179364) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 13282160193960349040712) (lf 882806686598266936) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3359063)) (node (node (lf 1044931881714614408) (lf 9371873814539030609944) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 1062963875027697804) (lf 129756533751916) (lf 1062963875027697804) (lf 1062963875027697804)) (lf 62129856913457) (lf 123158389325859)))) (node (node (node (node (lf 1335435) (lf 113254932701200) (lf 1335435) (lf 1335435)) (node (lf 4094042125) (lf 7527136360068471586846) (lf 4094042125) (lf 4094042125)) (node (lf 132505178595533) (lf 7010528434717234380808) (lf 132505178595533) (lf 132505178595533)) (lf 2007157)) (node (node (lf 5167521805) (lf 1080971125167358006) (lf 5167521805) (lf 5167521805)) (node (lf 93696104730989123407757334) (lf 9150503900445091135552) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 6510288969) (lf 134149948997646) (lf 6510288969) (lf 6510288969)) (lf 14093884496544902529118)) (node (node (lf 10268893319) (lf 1144046255204073507) (lf 10268893319) (lf 10268893319)) (node (lf 17114325151) (lf 116007604027400) (lf 17114325151) (lf 17114325151)) (node (lf 1990885) (lf 792724797909237798) (lf 1990885) (lf 1990885)) (lf 3424567)) (node (node (lf 15100813465) (lf 1144037459110920208) (lf 15100813465) (lf 15100813465)) (node (lf 12101532535098123534404) (lf 14161362986) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 16040960235) (lf 15838576700) (lf 16040960235) (lf 16040960235)) (lf 3178857))) (node (node (node (lf 11074084997) (lf 878288798956634136) (lf 11074084997) (lf 11074084997)) (node (lf 12819243151) (lf 9150512888952648220702) (lf 12819243151) (lf 12819243151)) (node (lf 942163) (lf 114359947853836) (lf 942163) (lf 942163)) (lf 8523817079)) (node (node (lf 13892706443) (lf 1080969474624847936) (lf 13892706443) (lf 13892706443)) (node (lf 16711622839) (lf 9372062987713613070400) (lf 16711622839) (lf 16711622839)) (node (lf 9150593986187708924056) (lf 801734202898137130) (lf 9150593986187708924056) (lf 9150593986187708924056)) (lf 3326211)) (node (node (lf 10330573028832560971784) (lf 1143997876691730448) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 106115624272048) (lf 1098994316951322636) (lf 106115624272048) (lf 106115624272048)) (node (lf 7315693605) (lf 8560145027595900534826) (lf 7315693605) (lf 7315693605)) (lf 3195205)) (node (node (lf 1368103) (lf 7822239225953552613400) (lf 1368103) (lf 1368103)) (node (lf 1663051) (lf 14966718512) (lf 1663051) (lf 1663051)) (node (lf 16175177957) (lf 16376266868) (lf 16175177957) (lf 16175177957)) (lf 3482023))) (node (node (node (lf 7305658333200028598407) (lf 1080947480969371672) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1450033) (lf 9371810780636921724982) (lf 1450033) (lf 1450033)) (node (lf 729171) (lf 96766418878476) (lf 729171) (lf 729171)) (lf 2039929)) (node (node (lf 82814444134824463330082835) (lf 1117002669690388552) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 4228358195) (lf 9150666034429723279432) (lf 4228358195) (lf 4228358195)) (node (lf 1728667) (lf 114361961283646) (lf 1728667) (lf 1728667)) (lf 3440913)) (node (node (lf 10671579283) (lf 1080963973643681808) (lf 10671579283) (lf 10671579283)) (node (lf 46734143692805) (lf 122606956314666) (lf 46734143692805) (lf 46734143692805)) (node (lf 7047274535) (lf 114361020940336) (lf 7047274535) (lf 7047274535)) (lf 3490125)) (node (node (lf 15637815463) (lf 8855337958876459368472) (lf 15637815463) (lf 15637815463)) (node (lf 12249052438445024641036) (lf 130856044576828) (lf 12249052438445024641036) (lf 12249052438445024641036)) (lf 17114734831) (lf 3416479))) (node (node (node (lf 1006739467) (lf 1080971123556745246) (lf 1006739467) (lf 1006739467)) (node (lf 12013838485) (lf 8855446061760190873654) (lf 12013838485) (lf 12013838485)) (node (lf 1777815) (lf 134149814779916) (lf 1777815) (lf 1777815)) (lf 2056315)) (node (node (lf 14295441557) (lf 1144027563506122787) (lf 14295441557) (lf 14295441557)) (node (lf 35738356211743) (lf 9150539936938691559502) (lf 35738356211743) (lf 35738356211743)) (node (lf 1843297) (lf 792723698397610020) (lf 1843297) (lf 1843297)) (lf 3440927)) (node (node (lf 86441664369572064459407374) (lf 1117002666804314128) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 5302198343) (lf 122606552842276) (lf 5302198343) (lf 5302198343)) (node (lf 16175145191) (lf 936856486981173304) (lf 16175145191) (lf 16175145191)) (lf 3359067)) (node (node (lf 1400875) (lf 9371900836136794882072) (lf 1400875) (lf 1400875)) (node (lf 61028197556295) (lf 15973736558) (lf 61028197556295) (lf 61028197556295)) (lf 1657386792527921200) (lf 107212584452112))))) (node (node (node (node (node (lf 155655) (lf 100060054863888) (lf 155655) (lf 155655)) (node (lf 3288686605) (lf 9372026936926361485336) (lf 3288686605) (lf 3288686605)) (node (lf 100949364644899552838074382) (lf 936825697433911304) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 132507191877809)) (node (node (lf 11476770955) (lf 878307492667850806) (lf 11476770955) (lf 11476770955)) (node (lf 16443187349) (lf 9372062982216054931510) (lf 16443187349) (lf 16443187349)) (node (lf 2023647) (lf 936842190511226894) (lf 2023647) (lf 2023647)) (lf 2056435)) (node (node (lf 14295408773) (lf 1117009268907638868) (lf 14295408773) (lf 14295408773)) (node (lf 8523341855) (lf 8855446078252865290324) (lf 8523341855) (lf 8523341855)) (node (lf 193520556818520) (lf 1062939679261163556) (lf 193520556818520) (lf 193520556818520)) (lf 3195173)) (node (node (lf 8191210140627843104918) (lf 1117004865827602448) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 98531217785703672605851654) (lf 14161313828) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16712016101) (lf 129754720993336) (lf 16712016101) (lf 16712016101)) (lf 3375457))) (node (node (node (lf 872488965) (lf 123158389325840) (lf 872488965) (lf 872488965)) (node (lf 7315169293) (lf 9150449838557864919070) (lf 7315169293) (lf 7315169293)) (node (lf 132505178579145) (lf 9127297032) (lf 132505178579145) (lf 132505178579145)) (lf 1675405039932047444)) (node (node (lf 112159649513604) (lf 918839888039215168) (lf 112159649513604) (lf 112159649513604)) (node (lf 9076653869361651826838) (lf 9150512907644345892928) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 8120901657) (lf 96766955749396) (lf 8120901657) (lf 8120901657)) (lf 1148555360443678942)) (node (node (lf 12282224791) (lf 1144050657881211000) (lf 12282224791) (lf 12282224791)) (node (lf 35738356228145) (lf 950356287794053132) (lf 35738356228145) (lf 35738356228145)) (node (lf 1892515) (lf 792726996932493354) (lf 1892515) (lf 1892515)) (lf 3359035)) (node (node (lf 319523) (lf 7379409281792660979736) (lf 319523) (lf 319523)) (node (lf 114912455614601) (lf 116010288382000) (lf 114912455614601) (lf 114912455614601)) (node (lf 16040943819) (lf 129755123646526) (lf 16040943819) (lf 16040943819)) (lf 3178861))) (node (node (node (lf 11074183301) (lf 864774695835664408) (lf 11074183301) (lf 11074183301)) (node (lf 12819193999) (lf 9371954882630858309662) (lf 12819193999) (lf 12819193999)) (node (lf 1728659) (lf 7231862344203410636812) (lf 1728659) (lf 1728659)) (lf 8523800631)) (node (node (lf 927828394254614662) (lf 1144019869408149568) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 136901614297241) (lf 7822347338732888768584) (lf 136901614297241) (lf 136901614297241)) (node (lf 680011) (lf 1062942981286101034) (lf 680011) (lf 680011)) (lf 3211529)) (node (node (lf 7969822190145161576596) (lf 927828389891653648) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1597507) (lf 116008006680590) (lf 1597507) (lf 1597507)) (node (lf 16443580645) (lf 1098992669697146922) (lf 16443580645) (lf 16443580645)) (lf 3211591)) (node (node (lf 1499303) (lf 7379562404179991855128) (lf 1499303) (lf 1499303)) (node (lf 5302214667) (lf 122607895019576) (lf 5302214667) (lf 5302214667)) (lf 69826572574799) (lf 3309941))) (node (node (node (lf 40133852274697) (lf 878301993499017246) (lf 40133852274697) (lf 40133852274697)) (node (lf 1581233) (lf 9371846809433940754486) (lf 1581233) (lf 1581233)) (node (lf 679959) (lf 7231979437793722482700) (lf 679959) (lf 679959)) (lf 13872496543863466033208)) (node (node (lf 46730922074131) (lf 954875284275494988) (lf 46730922074131) (lf 46730922074131)) (node (lf 4228276267) (lf 9371873843126332932172) (lf 4228276267) (lf 4228276267)) (node (lf 6510321749) (lf 127557308776552) (lf 6510321749) (lf 6510321749)) (lf 3195157)) (node (node (lf 10805747853) (lf 927847081589604368) (lf 10805747853) (lf 10805747853)) (node (lf 97926681115943859833552900) (lf 14161281084) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16040911015) (lf 107763951239216) (lf 16040911015) (lf 16040911015)) (lf 3457359)) (node (node (lf 12416491657) (lf 8855355973274968883224) (lf 12416491657) (lf 12416491657)) (node (lf 130305886871693) (lf 1826876) (lf 130305886871693) (lf 130305886871693)) (lf 17114718439) (lf 3473791)))) (node (node (node (node (lf 1204357) (lf 105557613084688) (lf 1204357) (lf 1204357)) (node (lf 7315218469) (lf 7527091324072197799966) (lf 7315218469) (lf 7315218469)) (node (lf 8781650092566125297862) (lf 87970057519112) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 132506789224625)) (node (node (lf 13624270987) (lf 927848737836482614) (lf 13624270987) (lf 13624270987)) (node (lf 134152768077972) (lf 8265042170506912530496) (lf 134152768077972) (lf 134152768077972)) (node (lf 2023575) (lf 104463134605326) (lf 2023575) (lf 2023575)) (lf 16846332141)) (node (node (lf 1677910023) (lf 1144030866671910996) (lf 1677910023) (lf 1677910023)) (node (lf 140200686117047) (lf 9372026969911710318676) (lf 140200686117047) (lf 140200686117047)) (node (lf 123709958062240) (lf 13959987236) (lf 123709958062240) (lf 123709958062240)) (lf 3211559)) (node (node (lf 10805829785) (lf 1144027563506122768) (lf 10805829785) (lf 10805829785)) (node (lf 15503843527) (lf 1062965521677123622) (lf 15503843527) (lf 15503843527)) (node (lf 16175145161) (lf 114362363183164) (lf 16175145161) (lf 16175145161)) (lf 3490145))) (node (node (node (lf 2483134469) (lf 136350381572112) (lf 2483134469) (lf 2483134469)) (node (lf 11879669927) (lf 8265042151815214858270) (lf 11879669927) (lf 11879669927)) (node (lf 1008921229322191048) (lf 1062963870396416008) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 16712114389)) (node (node (lf 43432789811215) (lf 954868685058244672) (lf 43432789811215) (lf 43432789811215)) (node (lf 66524816023607) (lf 9150539929242110165056) (lf 66524816023607) (lf 66524816023607)) (node (lf 14564368537) (lf 765702107344224292) (lf 14564368537) (lf 14564368537)) (lf 9408965512754617893054)) (node (node (lf 13745439023113) (lf 900803493189845008) (lf 13745439023113) (lf 13745439023113)) (node (lf 1441187619047702584) (lf 116007872462860) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1597603) (lf 97867943788586) (lf 1597603) (lf 1597603)) (lf 3375425)) (node (node (lf 1368227) (lf 8855148807692109463576) (lf 1368227) (lf 1368227)) (node (lf 128107132035209) (lf 116012436815920) (lf 128107132035209) (lf 128107132035209)) (node (lf 1941613) (lf 127556503011396) (lf 1941613) (lf 1941613)) (lf 3244399))) (node (node (node (lf 2617319431) (lf 918841536568459288) (lf 2617319431) (lf 2617319431)) (node (lf 16040386703) (lf 7379562420672666271798) (lf 16040386703) (lf 16040386703)) (node (lf 102762089264516544363790356) (lf 91268860657676) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 16712130743)) (node (node (lf 26939175837705) (lf 954873085252239432) (lf 26939175837705) (lf 26939175837705)) (node (lf 1515673) (lf 9371873840927309676616) (lf 1515673) (lf 1515673)) (node (lf 614427) (lf 11812470832) (lf 614427) (lf 614427)) (lf 3178765)) (node (node (lf 1269787) (lf 1116979577059786768) (lf 1269787) (lf 1269787)) (node (lf 1614019) (lf 1062972117136277518) (lf 1614019) (lf 1614019)) (node (lf 15906676901) (lf 130853293113386) (lf 15906676901) (lf 15906676901)) (lf 3408201)) (node (node (lf 15503646887) (lf 8265006119719660945432) (lf 15503646887) (lf 15503646887)) (node (lf 13893197963) (lf 116011227922492) (lf 13893197963) (lf 13893197963)) (lf 13503584176538450182222) (lf 3424633))) (node (node (node (lf 13490004103) (lf 900827138461597726) (lf 13490004103) (lf 13490004103)) (node (lf 1466419) (lf 9371864823832450269238) (lf 1466419) (lf 1466419)) (node (lf 581655) (lf 936856484028383244) (lf 581655) (lf 581655)) (lf 136905775554745)) (node (node (lf 1243039678052057092) (lf 1144026463994478627) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 11585104751533024952346) (lf 9371900864724097204300) (lf 11585104751533024952346) (lf 11585104751533024952346)) (node (lf 778319) (lf 15570567272) (lf 778319) (lf 778319)) (lf 3375385)) (node (node (lf 10335977612) (lf 1116998268757737488) (lf 10335977612) (lf 10335977612)) (node (lf 125908377247941) (lf 129757338665068) (lf 125908377247941) (lf 125908377247941)) (node (lf 66528037642341) (lf 134152230699056) (lf 66528037642341) (lf 66528037642341)) (lf 3391829)) (node (node (lf 15637815433) (lf 8265069170114444247064) (lf 15637815433) (lf 15637815433)) (node (lf 130305886822541) (lf 14966833214) (lf 130305886822541) (lf 130305886822541)) (lf 1974385) (lf 107212584542232)))) (node (node (node (node (lf 1335431) (lf 112161125400592) (lf 1335431) (lf 1335431)) (node (lf 4094042149) (lf 9150404802561591132190) (lf 4094042149) (lf 4094042149)) (node (lf 8781650092016033906830) (lf 7231862342004387381256) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 111830139851395719213236274)) (node (node (lf 1155085) (lf 1008906378532118582) (lf 1155085) (lf 1155085)) (node (lf 31339772796967) (lf 7822338327135587500096) (lf 31339772796967) (lf 31339772796967)) (node (lf 5973385289) (lf 13959806990) (lf 5973385289) (lf 5973385289)) (lf 16779215084)) (node (node (lf 3691241495) (lf 1144037461594194016) (lf 3691241495) (lf 3691241495)) (node (lf 12819292319) (lf 9372063005305799114848) (lf 12819292319) (lf 12819292319)) (node (lf 106994141370981130044981282) (lf 6494019617145101828134) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3391789)) (node (node (lf 123705863954585) (lf 1144030862041055248) (lf 123705863954585) (lf 123705863954585)) (node (lf 40136939708425) (lf 116012436766762) (lf 40136939708425) (lf 40136939708425)) (node (lf 7449976939) (lf 129756331606076) (lf 7449976939) (lf 7449976939)) (lf 3195235))) (node (node (node (lf 4630814725) (lf 139648916504592) (lf 4630814725) (lf 4630814725)) (node (lf 12819243175) (lf 7822338308443889827870) (lf 12819243175) (lf 12819243175)) (node (lf 1080987069898653896) (lf 130851011411976) (lf 1080987069898653896) (lf 1080987069898653896)) (lf 2007253)) (node (node (lf 9961593097067773902854) (lf 1008911876090257472) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 12953526455) (lf 9371954901322555981888) (lf 12953526455) (lf 12953526455)) (node (lf 16711885001) (lf 1062939682751217700) (lf 16711885001) (lf 16711885001)) (lf 3260675)) (node (node (lf 10330573028832560988180) (lf 1008889885857349648) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 106115691389089) (lf 950367282910494732) (lf 106115691389089) (lf 106115691389089)) (node (lf 7047258181) (lf 1062942977796046890) (lf 7047258181) (lf 7047258181)) (lf 3522881)) (node (node (lf 1315106069256880132) (lf 7379517368183718068248) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 8560262138234951729288) (lf 1062972119417978928) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 13429734148749317144652) (lf 15570960488) (lf 13429734148749317144652) (lf 13429734148749317144652)) (lf 3408241))) (node (node (node (lf 4765048839) (lf 1008913529116033048) (lf 4765048839) (lf 4765048839)) (node (lf 1071953479747289230) (lf 8265006136212335362102) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 972894631594852500) (lf 93467883945996) (lf 972894631594852500) (lf 972894631594852500)) (lf 17114783927)) (node (node (lf 1225005488064790536) (lf 1008916280780783688) (lf 1225005488064790536) (lf 1225005488064790536)) (node (lf 16711688377) (lf 9371900862525073948744) (lf 16711688377) (lf 16711688377)) (node (lf 1826971) (lf 13959954492) (lf 1826971) (lf 1826971)) (lf 3293455)) (node (node (lf 1302683) (lf 918834384642424848) (lf 1302683) (lf 1302683)) (node (lf 46734412161093) (lf 1004407180440879124) (lf 46734412161093) (lf 46734412161093)) (node (lf 1892455) (lf 101166881374256) (lf 1892455) (lf 1892455)) (lf 3391821)) (node (node (lf 11208532105) (lf 7600959361861928157208) (lf 11208532105) (lf 11208532105)) (node (lf 59929625468997) (lf 127557509644348) (lf 59929625468997) (lf 59929625468997)) (lf 132507192058063) (lf 3539321))) (node (node (node (lf 13490135177) (lf 1008895937332641822) (lf 13490135177) (lf 13490135177)) (node (lf 16308953267) (lf 8265096208204882935862) (lf 16308953267) (lf 16308953267)) (node (lf 1827033) (lf 127552744914956) (lf 1827033) (lf 1827033)) (lf 9187586568371679461560)) (node (node (lf 14295408787) (lf 954876383787122766) (lf 14295408787) (lf 14295408787)) (node (lf 4362592311) (lf 9372026965513663807564) (lf 4362592311) (lf 4362592311)) (node (lf 1827023) (lf 936842191987621924) (lf 1827023) (lf 1827023)) (lf 3522841)) (node (node (lf 10551960982613777399830) (lf 954873077803057168) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 8412634141899923931268) (lf 950356289404665892) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 13282196222757368004680) (lf 114361557811256) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 3424599)) (node (node (lf 1044936279761125512) (lf 8265096191712208519192) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 1062962225558880396) (lf 130856045379694) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 1657386792662171752) (lf 139651063988259)))) (node (node (node (node (lf 1597579) (lf 116559171977232) (lf 1597579) (lf 1597579)) (node (lf 7315365937) (lf 7600923336363444011038) (lf 7315365937) (lf 7315365937)) (node (lf 123709085573321) (lf 936842190108573704) (lf 123709085573321) (lf 123709085573321)) (lf 66528306159701)) (node (node (lf 5167489029) (lf 1116999922186387510) (lf 5167489029) (lf 5167489029)) (node (lf 7010591510958326464662) (lf 9371864829330008408128) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 8120967257) (lf 765699907515662356) (lf 8120967257) (lf 8120967257)) (lf 14093884496544902398014)) (node (node (lf 12282175639) (lf 1144046257687216240) (lf 12282175639) (lf 12282175639)) (node (lf 1144019871287656606) (lf 950337596096102412) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 1876163) (lf 114360349851686) (lf 1876163) (lf 1876163)) (lf 3506487)) (node (node (lf 15101075617) (lf 1117024657037197328) (lf 15101075617) (lf 15101075617)) (node (lf 12101460469257547055112) (lf 14966669354) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 16846266603) (lf 15972810812) (lf 16846266603) (lf 16846266603)) (lf 3211625))) (node (node (node (lf 13221568645) (lf 819744752580083736) (lf 13221568645) (lf 13221568645)) (node (lf 16040583345) (lf 8265096195010743402526) (lf 16040583345) (lf 16040583345)) (node (lf 679955) (lf 6272631652368769122316) (lf 679955) (lf 679955)) (lf 8121147495)) (node (node (lf 10671480967) (lf 1080969471201927232) (lf 10671480967) (lf 10671480967)) (node (lf 12953526455) (lf 7600977402648716738632) (lf 12953526455) (lf 12953526455)) (node (lf 778333) (lf 828755800662409258) (lf 778333) (lf 778333)) (lf 3350935)) (node (node (lf 88520954929301) (lf 819741997224149008) (lf 88520954929301) (lf 88520954929301)) (node (lf 106115624272032) (lf 14161117196) (lf 106115624272032) (lf 106115624272032)) (node (lf 7852564549) (lf 936856486041649194) (lf 7852564549) (lf 7852564549)) (lf 3227973)) (node (node (lf 1324087979878400006) (lf 8264961083723387158552) (lf 1324087979878400006) (lf 1324087979878400006)) (node (lf 5302231115) (lf 116010422599730) (lf 5302231115) (lf 5302231115)) (node (lf 16175177933) (lf 129757942218856) (lf 16175177933) (lf 16175177933)) (lf 3506545))) (node (node (node (lf 1122313) (lf 1080971123154092056) (lf 1122313) (lf 1122313)) (node (lf 4362477585) (lf 7600959378354602573878) (lf 4362477585) (lf 4362477585)) (node (lf 729159) (lf 97865930522636) (lf 729159) (lf 729159)) (lf 66528440393833)) (node (node (lf 10134659219) (lf 1117002671837872200) (lf 10134659219) (lf 10134659219)) (node (lf 4228358187) (lf 9372026963314640552008) (lf 4228358187) (lf 4228358187)) (node (lf 2056395) (lf 12751994942) (lf 2056395) (lf 2056395)) (lf 3457297)) (node (node (lf 10671579275) (lf 1116992771199516688) (lf 10671579275) (lf 10671579275)) (node (lf 55531042086981) (lf 116010289201200) (lf 55531042086981) (lf 55531042086981)) (node (lf 7449927719) (lf 1062946276330930224) (lf 7449927719) (lf 7449927719)) (lf 3539277)) (node (node (lf 15637733513) (lf 9150485864056349065240) (lf 15637733513) (lf 15637733513)) (node (lf 12249124496039062568972) (lf 134154579509308) (lf 12249124496039062568972) (lf 12249124496039062568972)) (lf 16175194319) (lf 3359103))) (node (node (node (lf 2885787659) (lf 1116982328389730334) (lf 2885787659) (lf 2885787659)) (node (lf 16443138213) (lf 9150593966940080570422) (lf 16443138213) (lf 16443138213)) (node (lf 1728711) (lf 828750301896310798) (lf 1728711) (lf 1728711)) (lf 1040507)) (node (node (lf 10268876933) (lf 1144027568137027662) (lf 10268876933) (lf 10268876933)) (node (lf 69823350956087) (lf 9371900865823608832078) (lf 69823350956087) (lf 69823350956087)) (node (lf 1585320401457348696) (lf 8707655926492527198244) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3473695)) (node (node (lf 105014166282391) (lf 1144024264971190288) (lf 105014166282391) (lf 105014166282391)) (node (lf 6912811079) (lf 950363985986175012) (lf 6912811079) (lf 6912811079)) (node (lf 16712016103) (lf 107764488110136) (lf 16712016103) (lf 16712016103)) (lf 3391835)) (node (node (lf 352267) (lf 8855446045267516456984) (lf 352267) (lf 352267)) (node (lf 12322920488879339946054) (lf 16376389748) (lf 12322920488879339946054) (lf 12322920488879339946054)) (lf 132507192107241) (lf 89620801110032))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 107214597963792) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 7315267627) (lf 9372062965723380514840) (lf 7315267627) (lf 7315267627)) (node (lf 131405666967755) (lf 76974940848136) (lf 131405666967755) (lf 131405666967755)) (lf 132507057856721)) (node (node (lf 13624254603) (lf 900819991971561526) (lf 13624254603) (lf 13624254603)) (node (lf 16443023509) (lf 7527172407557188288576) (lf 16443023509) (lf 16443023509)) (node (lf 1826967) (lf 96766553096206) (lf 1826967) (lf 1826967)) (lf 2056427)) (node (node (lf 1237015) (lf 1144030862041055267) (lf 1237015) (lf 1237015)) (node (lf 69823216672799) (lf 9150593983432754987092) (lf 69823216672799) (lf 69823216672799)) (node (lf 123709622460577) (lf 11006345252) (lf 123709622460577) (lf 123709622460577)) (lf 3260709)) (node (node (lf 8191210140627843104910) (lf 1144026463994478608) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 13893181639) (lf 14966620196) (lf 13893181639) (lf 13893181639)) (node (lf 15638241481) (lf 130854232637496) (lf 15638241481) (lf 15638241481)) (lf 3408225))) (node (node (node (lf 1409359877) (lf 131952334995472) (lf 1409359877) (lf 1409359877)) (node (lf 7315365901) (lf 9371810767442782191646) (lf 7315365901) (lf 7315365901)) (node (lf 132506252353741) (lf 104462731952136) (lf 132506252353741) (lf 132506252353741)) (lf 16712114419)) (node (node (lf 1171471) (lf 918841539252813888) (lf 1171471) (lf 1171471)) (node (lf 9076653868811560468630) (lf 9371873836529263165504) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15101272277) (lf 101165002326036) (lf 15101272277) (lf 15101272277)) (lf 1148555360443547838)) (node (node (lf 12282159239) (lf 711652306021711888) (lf 12282159239) (lf 12282159239)) (node (lf 35738222010417) (lf 1004399483322499084) (lf 35738222010417) (lf 35738222010417)) (node (lf 1990891) (lf 936845490925207594) (lf 1990891) (lf 1990891)) (lf 3391803)) (node (node (lf 352291) (lf 7526983234382605828120) (lf 352291) (lf 352291)) (node (lf 114912455598217) (lf 122607358148656) (lf 114912455598217) (lf 114912455598217)) (node (lf 16040943787) (lf 1044949475913433156) (lf 16040943787) (lf 16040943787)) (lf 3195245))) (node (node (node (lf 13221666949) (lf 878307490654584856) (lf 13221666949) (lf 13221666949)) (node (lf 16040583339) (lf 9150666011339979096094) (lf 16040583339) (lf 16040583339)) (node (lf 1744981) (lf 8707601870102859120652) (lf 1744981) (lf 1744981)) (lf 16712130803)) (node (node (lf 9346855575561) (lf 1144021520621748288) (lf 9346855575561) (lf 9346855575561)) (node (lf 1581241) (lf 8265069196502723313736) (lf 1581241) (lf 1581241)) (node (lf 1007699) (lf 11409817642) (lf 1007699) (lf 1007699)) (lf 3227913)) (node (node (lf 7969822186296669536392) (lf 954849988058529808) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 565315) (lf 122605076447246) (lf 565315) (lf 565315)) (node (lf 15638241477) (lf 13960036394) (lf 15638241477) (lf 15638241477)) (lf 3293511)) (node (node (lf 1368199) (lf 7527136356769936703512) (lf 1368199) (lf 1368199)) (node (lf 13893214411) (lf 1004407182856798264) (lf 13893214411) (lf 13893214411)) (lf 69826438324303) (lf 3252619))) (node (node (node (lf 9740205138888510980100) (lf 864780749256523806) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1974449) (lf 7822338321638029361206) (lf 1974449) (lf 1974449)) (node (lf 778311) (lf 8560145011103226118156) (lf 778311) (lf 778311)) (lf 113643491687329514818043960)) (node (node (lf 46730922074117) (lf 1008918479804039244) (lf 46730922074117) (lf 46730922074117)) (node (lf 4228276251) (lf 8265096220299510841420) (lf 4228276251) (lf 4228276251)) (node (lf 6510321741) (lf 130855843659886) (lf 6510321741) (lf 6510321741)) (lf 3277077)) (node (node (lf 87971266199692) (lf 954868679756480528) (lf 87971266199692) (lf 87971266199692)) (node (lf 117111747322053) (lf 14966587452) (lf 117111747322053) (lf 117111747322053)) (node (lf 9076870068535266164902) (lf 13960085552) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3490127)) (node (node (lf 15637880997) (lf 9150503878454858579992) (lf 15637880997) (lf 15637880997)) (node (lf 130306155323589) (lf 116012436930622) (lf 130306155323589) (lf 130306155323589)) (lf 16040911055) (lf 3506559)))) (node (node (node (node (lf 1335429) (lf 107215269134352) (lf 1335429) (lf 1335429)) (node (lf 4093992973) (lf 7822239229252087496734) (lf 4093992973) (lf 4093992973)) (node (lf 8191291231262545068174) (lf 1071944681372106760) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 8892402629997261095088)) (node (node (lf 11476885643) (lf 954870335600754742) (lf 11476885643) (lf 11476885643)) (node (lf 134152365310100) (lf 8855337980866691924032) (lf 134152365310100) (lf 134152365310100)) (node (lf 9076798002143725928598) (lf 936856484162600974) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 16779215084)) (node (node (lf 3691192343) (lf 1080987066810892384) (lf 3691192343) (lf 3691192343)) (node (lf 12953575583) (lf 9372062998708729348180) (lf 12953575583) (lf 12953575583)) (node (lf 123709957996704) (lf 127554355527716) (lf 123709957996704) (lf 123709957996704)) (lf 3227943)) (node (node (lf 12953329823) (lf 1008922871206674448) (lf 12953329823) (lf 12953329823)) (node (lf 13893165191) (lf 1004399485335765034) (lf 13893165191) (lf 13893165191)) (node (lf 16712016073) (lf 1044942872669356092) (lf 16712016073) (lf 16712016073)) (lf 3514795))) (node (node (node (lf 4630618117) (lf 136347495456784) (lf 4630618117) (lf 4630618117)) (node (lf 12819243179) (lf 8855337962174994251806) (lf 12819243179) (lf 12819243179)) (node (lf 1080978823360118984) (lf 13959757832) (lf 1080978823360118984) (lf 1080978823360118984)) (lf 2040053)) (node (node (lf 43432789794827) (lf 954870336271843392) (lf 43432789794827) (lf 43432789794827)) (node (lf 66524279136281) (lf 9371900858127027437632) (lf 66524279136281) (lf 66524279136281)) (node (lf 15101272265) (lf 792723705108496420) (lf 15101272265) (lf 15101272265)) (lf 3162371)) (node (node (lf 31337759285257) (lf 918817891967762448) (lf 31337759285257) (lf 31337759285257)) (node (lf 1441187619047702576) (lf 122604942229516) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 8929278100447367282850) (lf 936849888971784234) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3440961)) (node (node (lf 1400995) (lf 9150296712871999160344) (lf 1400995) (lf 1400995)) (node (lf 8560262142083443769540) (lf 122609506582576) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 62129722712141) (lf 129755526299716) (lf 62129722712141) (lf 62129722712141)) (lf 3285391))) (node (node (node (lf 4764803079) (lf 927848735823216664) (lf 4764803079) (lf 4764803079)) (node (lf 16040583311) (lf 7527136373262611120182) (lf 16040583311) (lf 16040583311)) (node (lf 102762974726248130400632852) (lf 6494019602851450667020) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 17114783987)) (node (node (lf 1224988445433233416) (lf 1008916274136809507) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 2039993) (lf 8265096218100487585864) (lf 2039993) (lf 2039993)) (node (lf 1007643) (lf 97867272781874) (lf 1007643) (lf 1007643)) (lf 3195149)) (node (node (lf 253979) (lf 1144001175226662928) (lf 253979) (lf 253979)) (node (lf 1630403) (lf 14966439950) (lf 1630403) (lf 1630403)) (node (lf 16443547845) (lf 801737494722134064) (lf 16443547845) (lf 16443547845)) (lf 3424585)) (node (node (lf 12282290311) (lf 8855301930079440338968) (lf 12282290311) (lf 12282290311)) (node (lf 8634004080183119200394) (lf 122608297689148) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 140203907735787) (lf 3449251))) (node (node (node (lf 10268778629) (lf 918841536971112478) (lf 10268778629) (lf 10268778629)) (node (lf 7717969971) (lf 8855364996966898057270) (lf 7717969971) (lf 7717969971)) (node (lf 974871) (lf 107761535320076) (lf 974871) (lf 974871)) (lf 1121531563521933528)) (node (node (lf 1243039678253408260) (lf 1144026466477916236) (lf 1243039678253408260) (lf 1243039678253408260)) (node (lf 11585104751532353863706) (lf 8855446073854818779212) (lf 11585104751532353863706) (lf 11585104751532353863706)) (node (lf 1040479) (lf 15973220462) (lf 1040479) (lf 1040479)) (lf 3424537)) (node (node (lf 10738630796) (lf 1144019866924613648) (lf 10738630796) (lf 10738630796)) (node (lf 117111747289221) (lf 1826976) (lf 117111747289221) (lf 117111747289221)) (node (lf 66528037642313) (lf 11945869362) (lf 66528037642313) (lf 66528037642313)) (lf 3424597)) (node (node (lf 828759099600830600) (lf 8855364980474223640600) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 1062963875027697860) (lf 116012436979780) (lf 1062963875027697860) (lf 1062963875027697860)) (lf 62129856946281) (lf 107212987195422)))) (node (node (node (node (lf 1597575) (lf 112155286855696) (lf 1597575) (lf 1597575)) (node (lf 3288637453) (lf 9371765731446508404766) (lf 3288637453) (lf 3288637453)) (node (lf 114912858317001) (lf 90169080578056) (lf 114912858317001) (lf 114912858317001)) (lf 16443662515)) (node (node (lf 42332338626571) (lf 1008913531129298998) (lf 42332338626571) (lf 42332338626571)) (node (lf 93696104730989123407855638) (lf 8265060184905422045248) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 8120901717) (lf 8781695092272004923406) (lf 8120901717) (lf 8120901717)) (lf 1999084)) (node (node (lf 10268893331) (lf 1144037463741677664) (lf 10268893331) (lf 10268893331)) (node (lf 17114325175) (lf 9372063014101892137072) (lf 17114325175) (lf 17114325175)) (node (lf 1892581) (lf 936842192121839654) (lf 1892581) (lf 1892581)) (lf 3162419)) (node (node (lf 123708011454623) (lf 1080987063388209168) (lf 123708011454623) (lf 123708011454623)) (node (lf 57729259986953) (lf 122609506533418) (lf 57729259986953) (lf 57729259986953)) (node (lf 7315742763) (lf 1703996) (lf 7315742763) (lf 7315742763)) (lf 3309923))) (node (node (node (lf 9463472261) (lf 139646432993296) (lf 9463472261) (lf 9463472261)) (node (lf 11879637135) (lf 9150503881753393463326) (lf 11879637135) (lf 11879637135)) (node (lf 696403) (lf 7010402336126691033100) (lf 696403) (lf 696403)) (lf 2023543)) (node (node (lf 10671480971) (lf 1008913531800387648) (lf 10671480971) (lf 10671480971)) (node (lf 1515703) (lf 9150666030031676768320) (lf 1515703) (lf 1515703)) (node (lf 14564270233) (lf 11007164452) (lf 14564270233) (lf 14564270233)) (lf 3293443)) (node (node (lf 84628054252196339615170568) (lf 1080947480969019408) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 106115691323553) (lf 1044951121422778380) (lf 106115691323553) (lf 106115691323553)) (node (lf 7047258149) (lf 11408998442) (lf 7047258149) (lf 7047258149)) (lf 3547567)) (node (node (lf 1351813) (lf 7527091320773662916632) (lf 1351813) (lf 1351813)) (node (lf 8560262142083443769480) (lf 1098994319367241776) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16175177963) (lf 15839395948) (lf 16175177963) (lf 16175177963)) (lf 3441009))) (node (node (node (lf 9597689991) (lf 1080947480969109528) (lf 9597689991) (lf 9597689991)) (node (lf 1071961176731369614) (lf 8855301946572114755638) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 1098997070630109332) (lf 792710504258076684) (lf 1098997070630109332) (lf 1098997070630109332)) (lf 16577781943)) (node (node (lf 1204243) (lf 1080973872671359048) (lf 1204243) (lf 1204243)) (node (lf 136902151184537) (lf 9150593976835685220424) (lf 136902151184537) (lf 136902151184537)) (node (lf 1728715) (lf 129753110380604) (lf 1728715) (lf 1728715)) (lf 3375377)) (node (node (lf 1269907) (lf 954863182198259728) (lf 1269907) (lf 1269907)) (node (lf 42336097181701) (lf 116009483894820) (lf 42336097181701) (lf 42336097181701)) (node (lf 7449944167) (lf 855780690384879664) (lf 7449944167) (lf 7449944167)) (lf 3440973)) (node (node (lf 15637733541) (lf 7822320290746845429784) (lf 15637733541) (lf 15637733541)) (node (lf 59928551661581) (lf 129756532932668) (lf 59928551661581) (lf 59928551661581)) (lf 16175194343) (lf 3187075))) (node (node (node (lf 900803497552822404) (lf 1008913529518686238) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 1089971177395601554) (lf 8855392018564662329398) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 1777863) (lf 129751768203276) (lf 1777863) (lf 1777863)) (lf 1121531562716496056)) (node (node (lf 10268876933) (lf 1008919579315667022) (lf 10268876933) (lf 10268876933)) (node (lf 4362592287) (lf 9372062994310682837068) (lf 4362592287) (lf 4362592287)) (node (lf 2089183) (lf 8707628904894762926116) (lf 2089183) (lf 2089183)) (lf 3359007)) (node (node (lf 10551960982613777399822) (lf 1008916274136809488) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 8412670170696942895236) (lf 1004399484933111844) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 136905372803303) (lf 12348522552) (lf 136905372803303) (lf 136905372803303)) (lf 3473751)) (node (node (lf 1044936280432230536) (lf 8855392002071987912728) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 1062963875027648652) (lf 1728720) (lf 1062963875027648652) (lf 1062963875027648652)) (lf 1657386792662171696) (lf 89620398407696)))) (node (node (node (node (lf 1597587) (lf 116561319460880) (lf 1597587) (lf 1597587)) (node (lf 7315267597) (lf 7822284265248361283614) (lf 7315267597) (lf 7315267597)) (node (lf 132505178595529) (lf 93467615510536) (lf 132505178595529) (lf 132505178595529)) (lf 66528306045013)) (node (node (lf 9887797105876965343236) (lf 1144021519950659638) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 9076653869361651925158) (lf 7822347334334842257472) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6510288921) (lf 747678906030800916) (lf 6510288921) (lf 6510288921)) (lf 14093884496544365527102)) (node (node (lf 10671546515) (lf 1144046259834699888) (lf 10671546515) (lf 10671546515)) (node (lf 1581121) (lf 122606285062156) (lf 1581121) (lf 1581121)) (node (lf 1925351) (lf 11140562982) (lf 1925351) (lf 1925351)) (lf 3178809)) (node (node (lf 123708011454617) (lf 1144046255204073488) (lf 123708011454617) (lf 123708011454617)) (node (lf 12101532535098123534344) (lf 950357389721616432) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 15906726091) (lf 16375513148) (lf 15906726091) (lf 15906726091)) (lf 3228009))) (node (node (node (lf 10000375941) (lf 878301993096364056) (lf 10000375941) (lf 10000375941)) (node (lf 16040468623) (lf 9150539910550412492830) (lf 16040468623) (lf 16040468623)) (node (lf 1745107) (lf 6493992581253686394892) (lf 1745107) (lf 1745107)) (lf 8121147447)) (node (node (lf 113810124955783) (lf 1080971125838446656) (lf 113810124955783) (lf 113810124955783)) (node (lf 136902151184567) (lf 7822338331533634011208) (lf 136902151184567) (lf 136902151184567)) (node (lf 761931) (lf 93469226270762) (lf 761931) (lf 761931)) (lf 3514795)) (node (node (lf 88520954912905) (lf 864777994168942608) (lf 88520954912905) (lf 88520954912905)) (node (lf 106115624206496) (lf 14966423564) (lf 106115624206496) (lf 106115624206496)) (node (lf 7852564517) (lf 107763548586026) (lf 7852564517) (lf 7852564517)) (lf 3260741)) (node (node (lf 1324114369164140578) (lf 8855256894083166552088) (lf 1324114369164140578) (lf 1324114369164140578)) (node (lf 7181279307) (lf 1004407182454145074) (lf 7181279307) (lf 7181279307)) (node (lf 15906676941) (lf 130857453863016) (lf 15906676941) (lf 15906676941)) (lf 3359091))) (node (node (node (lf 40133315338247) (lf 1116999920173121560) (lf 40133315338247) (lf 40133315338247)) (node (lf 7583834161) (lf 8265042165009354391606) (lf 7583834161) (lf 7583834161)) (node (lf 974937) (lf 101164465455116) (lf 974937) (lf 974937)) (lf 66528306077753)) (node (node (lf 12013707411) (lf 1144024267454660680) (lf 12013707411) (lf 12013707411)) (node (lf 4094058539) (lf 9372062992111659581512) (lf 4094058539) (lf 4094058539)) (node (lf 1663131) (lf 114362363936836) (lf 1663131) (lf 1663131)) (lf 3522833)) (node (node (lf 10805797013) (lf 1144014369366392848) (lf 10805797013) (lf 10805797013)) (node (lf 46734412128261) (lf 122607358967856) (lf 46734412128261) (lf 46734412128261)) (node (lf 6912794663) (lf 1071953475719888944) (lf 6912794663) (lf 6912794663)) (lf 3359055)) (node (node (lf 12416589989) (lf 9371846792941266337816) (lf 12416589989) (lf 12416589989)) (node (lf 12249124504285601153036) (lf 679996) (lf 12249124504285601153036) (lf 12249124504285601153036)) (lf 140203773485263) (lf 3383707))) (node (node (node (lf 2885804043) (lf 1116999920575774750) (lf 2885804043) (lf 2885804043)) (node (lf 16443138197) (lf 9371954895824997842998) (lf 16443138197) (lf 16443138197)) (node (lf 2023635) (lf 1044923084010487822) (lf 2023635) (lf 2023635)) (lf 1007731)) (node (node (lf 1220741) (lf 1008922875703066708) (lf 1220741) (lf 1220741)) (node (lf 69823350956063) (lf 9150593980134220103758) (lf 69823350956063) (lf 69823350956063)) (node (lf 1585320401457348696) (lf 96768029491236) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3490079)) (node (node (lf 105014166282383) (lf 954875276826345488) (lf 105014166282383) (lf 105014166282383)) (node (lf 4899528711) (lf 1004407181514620964) (lf 4899528711) (lf 4899528711)) (node (lf 15638257865) (lf 1044949475108126776) (lf 15638257865) (lf 15638257865)) (lf 3490139)) (node (node (lf 128654337392778) (lf 9150593950447406153752) (lf 128654337392778) (lf 128654337392778)) (node (lf 12322848423038629232654) (lf 6493884492663606050824) (lf 12322848423038629232654) (lf 12322848423038629232654)) (lf 132507192107217) (lf 86865915133968))))) (node (node (node (node (node (lf 1106053) (lf 105557411520528) (lf 1106053) (lf 1106053)) (node (lf 4093992997) (lf 7084369466302363254814) (lf 4093992997) (lf 4093992997)) (node (lf 131405666967695) (lf 78074452492296) (lf 131405666967695) (lf 131405666967695)) (lf 132507057856689)) (node (node (lf 10403045515) (lf 900827140072210486) (lf 10403045515) (lf 10403045515)) (node (lf 101167016476820) (lf 7600959383852160712768) (lf 101167016476820) (lf 101167016476820)) (node (lf 2023623) (lf 114358739238926) (lf 2023623) (lf 2023623)) (lf 17114816755)) (node (node (lf 1677910035) (lf 1144030864524427348) (lf 1677910035) (lf 1677910035)) (node (lf 12953575607) (lf 9371954912317672259668) (lf 12953575607) (lf 12953575607)) (node (lf 123709958062288) (lf 107763145932836) (lf 123709958062288) (lf 123709958062288)) (lf 3326245)) (node (node (lf 8191210140627843072142) (lf 954876376337989648) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 15503794375) (lf 950356289538883622) (lf 15503794375) (lf 15503794375)) (node (lf 136905372803273) (lf 134152767569976) (lf 136905372803273) (lf 136905372803273)) (lf 3440993))) (node (node (node (lf 2483101701) (lf 131948912074768) (lf 2483101701) (lf 2483101701)) (node (lf 11068532859376584917004) (lf 7600959365160463040542) (lf 11068532859376584917004) (lf 11068532859376584917004)) (node (lf 132506252353737) (lf 107761266884616) (lf 132506252353737) (lf 132506252353737)) (lf 2007283)) (node (node (lf 17043571204107) (lf 927847087293972544) (lf 17043571204107) (lf 17043571204107)) (node (lf 1515577) (lf 8265096213702441074752) (lf 1515577) (lf 1515577)) (node (lf 14564368585) (lf 9932603412) (lf 14564368585) (lf 14564368585)) (lf 1148555359906676926)) (node (node (lf 6715326495144419672198) (lf 819738698689216528) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 11806208975238779568176) (lf 950357387305697292) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1925315) (lf 8707655929791062081578) (lf 1925315) (lf 1925315)) (lf 3506491)) (node (node (lf 417827) (lf 7822131139562495524888) (lf 417827) (lf 417827)) (node (lf 128106595131529) (lf 1004407182319927344) (lf 128106595131529) (lf 128106595131529)) (node (lf 16846250155) (lf 1062963874422947908) (lf 16846250155) (lf 16846250155)) (lf 3162479))) (node (node (node (lf 13221798021) (lf 900809545872900120) (lf 13221798021) (lf 13221798021)) (node (lf 16040419471) (lf 9372026940224896368670) (lf 16040419471) (lf 16040419471)) (node (lf 64327135043605) (lf 90169349013516) (lf 64327135043605) (lf 64327135043605)) (lf 17114800375)) (node (node (lf 26939175854093) (lf 918844288233209928) (lf 26939175854093) (lf 26939175854093)) (node (lf 12953526425) (lf 8855365006862502707272) (lf 12953526425) (lf 12953526425)) (node (lf 679963) (lf 96767761154096) (lf 679963) (lf 679963)) (lf 3293449)) (node (node (lf 7969822190145161576584) (lf 1008893184392282128) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 581699) (lf 1004407180038225934) (lf 581699) (lf 581699)) (node (lf 16443613413) (lf 127554758180906) (lf 16443613413) (lf 16443613413)) (lf 3342663)) (node (node (lf 1892519) (lf 7600923333064909127704) (lf 1892519) (lf 1892519)) (node (lf 13758980235) (lf 1062965522885083192) (lf 13758980235) (lf 13758980235)) (lf 69826438291535) (lf 3375481))) (node (node (node (lf 10268778631) (lf 878307491057238046) (lf 10268778631) (lf 10268778631)) (node (lf 16174817457) (lf 8265060179407863906358) (lf 16174817457) (lf 16174817457)) (node (lf 778263) (lf 8781505939988143390732) (lf 778263) (lf 778263)) (lf 13872496543862660726840)) (node (node (lf 1243006692703223812) (lf 1080976073842098252) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 8254906419) (lf 8855392030659290234956) (lf 8254906419) (lf 8254906419)) (node (lf 6241820749) (lf 1704096) (lf 6241820749) (lf 6241820749)) (lf 3293461)) (node (node (lf 10738679956) (lf 1008911876090232848) (lf 10738679956) (lf 10738679956)) (node (lf 125908377215173) (lf 122608298491966) (lf 125908377215173) (lf 125908377215173)) (node (lf 1908841) (lf 127555160834096) (lf 1908841) (lf 1908841)) (lf 3539279)) (node (node (lf 15637717129) (lf 9371864807339775852568) (lf 15637717129) (lf 15637717129)) (node (lf 114912724033677) (lf 1044957721847988286) (lf 114912724033677) (lf 114912724033677)) (lf 17114718415) (lf 3539327)))) (node (node (node (node (lf 1597573) (lf 109955995164688) (lf 1597573) (lf 1597573)) (node (lf 7315365931) (lf 8264961087021922041886) (lf 7315365931) (lf 7315365931)) (node (lf 8781650092566125297806) (lf 10738532360) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 1085498367650955440)) (node (node (lf 13624500363) (lf 1008906378532012067) (lf 13624500363) (lf 13624500363)) (node (lf 134152767963284) (lf 9150485886046581620800) (lf 134152767963284) (lf 134152767963284)) (node (lf 1777753) (lf 107761669537806) (lf 1777753) (lf 1777753)) (lf 2048244)) (node (node (lf 2080563219) (lf 1080987068958376032) (lf 2080563219) (lf 2080563219)) (node (lf 17114341567) (lf 9150666047623862812768) (lf 17114341567) (lf 17114341567)) (node (lf 843877) (lf 129753378816036) (lf 843877) (lf 843877)) (lf 3309863)) (node (node (lf 15100813471) (lf 1080980466318344208) (lf 15100813471) (lf 15100813471)) (node (lf 15503777927) (lf 122606955495466) (lf 15503777927) (lf 15503777927)) (node (lf 9150666052579048063176) (lf 13153894460) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3539297))) (node (node (node (lf 2483200005) (lf 136352529055760) (lf 2483200005) (lf 2483200005)) (node (lf 11879669903) (lf 9150485867354883948574) (lf 11879669903) (lf 11879669903)) (node (lf 1080987069898670284) (lf 127552476479496) (lf 1080987069898670284) (lf 1080987069898670284)) (lf 16712114405)) (node (node (lf 43432789794823) (lf 1008911876090232867) (lf 43432789794823) (lf 43432789794823)) (node (lf 66524816023577) (lf 8855446067257749012544) (lf 66524816023577) (lf 66524816023577)) (node (lf 16711950553) (lf 90170691387428) (lf 16711950553) (lf 16711950553)) (lf 3195139)) (node (node (lf 10330428896601853558792) (lf 927825091356721168) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1441187619047669808) (lf 950363984375562252) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 7315726437) (lf 101166478721066) (lf 7315726437) (lf 7315726437)) (lf 3473729)) (node (node (lf 1466531) (lf 9371657641756916432920) (lf 1466531) (lf 1466531)) (node (lf 7969930299079227113608) (lf 1044951123838697520) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 62129722662989) (lf 130855037943876) (lf 62129722662989) (lf 62129722662989)) (lf 3342703))) (node (node (node (lf 2617368583) (lf 954870333587488792) (lf 2617368583) (lf 2617368583)) (node (lf 855780697633505422) (lf 7600923349557583544374) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 134704470204565) (lf 765688906493804556) (lf 134704470204565) (lf 134704470204565)) (lf 16577880247)) (node (node (lf 1225005488064806924) (lf 1008916278633300040) (lf 1225005488064806924) (lf 1225005488064806924)) (node (lf 16711622809) (lf 8855392028460266979400) (lf 16711622809) (lf 16711622809)) (node (lf 104576584825608356753915930) (lf 855781796473192498) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3244301)) (node (node (lf 221203) (lf 864791188308672528) (lf 221203) (lf 221203)) (node (lf 1663171) (lf 950356288330924052) (lf 1663171) (lf 1663171)) (node (lf 16443547813) (lf 97868346441776) (lf 16443547813) (lf 16443547813)) (lf 3457353)) (node (node (lf 15503646887) (lf 9150449835259330035736) (lf 15503646887) (lf 15503646887)) (node (lf 1679437) (lf 116011630624828) (lf 1679437) (lf 1679437)) (lf 16175194347) (lf 3473785))) (node (node (node (lf 110511187370117) (lf 927848736225869854) (lf 110511187370117) (lf 110511187370117)) (node (lf 11289920813158002606098) (lf 9150512902146787754038) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 103367511432038938879508502) (lf 1044949472155336716) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 1121531563521933496)) (node (node (lf 10268876947) (lf 1144026463994478659) (lf 10268876947) (lf 10268876947)) (node (lf 532541) (lf 9150593979034708475980) (lf 532541) (lf 532541)) (node (lf 778271) (lf 6494019616045590200356) (lf 778271) (lf 778271)) (lf 3473689)) (node (node (lf 1302559) (lf 918844280247222288) (lf 1302559) (lf 1302559)) (node (lf 8412670172896167502018) (lf 950352990869733412) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 13282196226605860044900) (lf 127555295051826) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3473749)) (node (node (lf 1044936280432230564) (lf 9150512885654113337368) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 936861435992506508) (lf 14161576004) (lf 936861435992506508) (lf 936861435992506508)) (lf 62129856946225) (lf 107214597963811)))) (node (node (node (node (lf 1204363) (lf 112163272884240) (lf 1204363) (lf 1204363)) (node (lf 7315267621) (lf 7379562407478526738462) (lf 7315267621) (lf 7315267621)) (node (lf 123709085573325) (lf 91268592222216) (lf 123709085573325) (lf 123709085573325)) (lf 9224480056519836713138)) (node (node (lf 42332338626565) (lf 1080963977066709046) (lf 42332338626565) (lf 42332338626565)) (node (lf 93696104703966975552176150) (lf 8855355995265201438784) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 5973385241) (lf 127552879132686) (lf 5973385241) (lf 5973385241)) (lf 2089087)) (node (node (lf 10671562903) (lf 1117024662070427760) (lf 10671562903) (lf 10671562903)) (node (lf 140200551833759) (lf 950356287525617672) (lf 140200551833759) (lf 140200551833759)) (node (lf 1925349) (lf 6567833615037838524454) (lf 1925349) (lf 1925349)) (lf 3359031)) (node (node (lf 12953329817) (lf 1117015860944044048) (lf 12953329817) (lf 12953329817)) (node (lf 57729259970569) (lf 1062965521945559082) (lf 57729259970569) (lf 57729259970569)) (node (lf 7449960491) (lf 15570108476) (lf 7449960491) (lf 7449960491)) (lf 3342691))) (node (node (node (lf 10000343173) (lf 139651063988240) (lf 10000343173) (lf 10000343173)) (node (lf 16040468647) (lf 9371864810638310735902) (lf 16040468647) (lf 16040468647)) (node (lf 680003) (lf 78074720927756) (lf 680003) (lf 680003)) (lf 8121147507)) (node (node (lf 113810124955787) (lf 1080969471201902627) (lf 113810124955787) (lf 113810124955787)) (node (lf 12416639129) (lf 9372026958916594040896) (lf 12416639129) (lf 12416639129)) (node (lf 16711884953) (lf 792727003643379754) (lf 16711884953) (lf 16711884953)) (lf 3318163)) (node (node (lf 10330573028832560988168) (lf 1116976278524854288) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 869299194036617376) (lf 1062965519932293132) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 7315693637) (lf 7231979454286396899370) (lf 7315693637) (lf 7315693637)) (lf 3178821)) (node (node (lf 1876133) (lf 7600878297068635340824) (lf 1876133) (lf 1876133)) (node (lf 8560262142083443753096) (lf 14161412144) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 15906726093) (lf 15973613678) (lf 15906726093) (lf 15906726093)) (lf 3457393))) (node (node (node (lf 13355786375) (lf 1080953530968047640) (lf 13355786375) (lf 13355786375)) (node (lf 1071961176731336846) (lf 9150449851752004452406) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 1098995421161226388) (lf 8707655913298387664908) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 9372063017957968363702)) (node (node (lf 3422724115) (lf 1080973874818842696) (lf 3422724115) (lf 3422724115)) (node (lf 16711622809) (lf 9371954905720602493000) (lf 16711622809) (lf 16711622809)) (node (lf 2056403) (lf 1310780) (lf 2056403) (lf 2056403)) (lf 3408145)) (node (node (lf 1269899) (lf 1008906378532012048) (lf 1269899) (lf 1269899)) (node (lf 55531042054213) (lf 122606553661476) (lf 55531042054213) (lf 55531042054213)) (node (lf 7047274567) (lf 882802288551755824) (lf 7047274567) (lf 7047274567)) (lf 3457357)) (node (node (lf 11879637129) (lf 8265042148516679974936) (lf 11879637129) (lf 11879637129)) (node (lf 12249124504285601153092) (lf 129757338239036) (lf 12249124504285601153092) (lf 12249124504285601153092)) (lf 140203907735759) (lf 3219847))) (node (node (node (lf 1138699) (lf 1080953531370700830) (lf 1138699) (lf 1138699)) (node (lf 12416606373) (lf 9371900852629469298742) (lf 12416606373) (lf 12416606373)) (node (lf 2023641) (lf 130851279847436) (lf 2023641) (lf 2023641)) (lf 1121530463204868280)) (node (node (lf 1253525) (lf 1117005970372755534) (lf 1253525) (lf 1253525)) (node (lf 8523358271) (lf 8265096221399022469198) (lf 8523358271) (lf 8523358271)) (node (lf 1826975) (lf 93469494558756) (lf 1826975) (lf 1826975)) (lf 3408159)) (node (node (lf 10551960982613777367054) (lf 1080973869248479248) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 8412670172895966150788) (lf 116009483075620) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 132506789404873) (lf 7231979461982978293816) (lf 132506789404873) (lf 132506789404873)) (lf 3490135)) (node (node (lf 1044936280432214152) (lf 9150539907251877609496) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 1695823) (lf 15571083368) (lf 1695823) (lf 1695823)) (lf 1657386792662138928) (lf 83567380201488)))) (node (node (node (node (lf 7158066364012550996100) (lf 123156241842192) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 4093943821) (lf 8265006123018195828766) (lf 4093943821) (lf 4093943821)) (node (lf 132506252353743) (lf 792708305234821128) (lf 132506252353743) (lf 132506252353743)) (lf 1675405039932162148)) (node (node (lf 13758472331) (lf 900825489529700416) (lf 13758472331) (lf 13758472331)) (node (lf 9076653869361651925142) (lf 8265069192104676802624) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 8120901705) (lf 91269397528596) (lf 8120901705) (lf 8120901705)) (lf 14093884494345342271550)) (node (node (lf 12282159251) (lf 1144050653250650147) (lf 12282159251) (lf 12282159251)) (node (lf 35738356260921) (lf 1004392886252634124) (lf 35738356260921) (lf 35738356260921)) (node (lf 1990887) (lf 107763280150566) (lf 1990887) (lf 1990887)) (lf 3211577)) (node (node (lf 1008911880453079192) (lf 1144050653250650128) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 12101532535098123517960) (lf 950360688256548912) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 15906726059) (lf 107764890763326) (lf 15906726059) (lf 15906726059)) (lf 3309929))) (node (node (node (lf 11074117765) (lf 864774695634100248) (lf 11074117765) (lf 11074117765)) (node (lf 12819194023) (lf 8855446048566051340318) (lf 12819194023) (lf 12819194023)) (node (lf 1728707) (lf 738667308729532428) (lf 1728707) (lf 1728707)) (lf 8523800691)) (node (node (lf 13892706439) (lf 1116998271643877440) (lf 13892706439) (lf 13892706439)) (node (lf 12416639129) (lf 9150503904843137646664) (lf 12416639129) (lf 12416639129)) (node (lf 1007709) (lf 855777398426681386) (lf 1007709) (lf 1007709)) (lf 3547567)) (node (node (lf 6789122479188201341064) (lf 900806791724777488) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 869299194036617376) (lf 122606285078542) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 6778560549) (lf 1044949474168602666) (lf 6778560549) (lf 6778560549)) (lf 3293509)) (node (node (lf 1324114368157466630) (lf 9150404799263056248856) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 5167996939) (lf 1062965522482430002) (lf 5167996939) (lf 5167996939)) (lf 1080994218402152652) (lf 3195253))) (node (node (node (lf 40133315338245) (lf 1144021517937393688) (lf 40133315338245) (lf 40133315338245)) (node (lf 7583703057) (lf 8855337975369133785142) (lf 7583703057) (lf 7583703057)) (node (lf 729111) (lf 1062926485121630220) (lf 729111) (lf 729111)) (lf 13872496543863466164312)) (node (node (lf 7748434236364146507923) (lf 1144024269602144328) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4094058523) (lf 7822347340931912024140) (lf 4094058523) (lf 4094058523)) (node (lf 2056347) (lf 1071964474192019524) (lf 2056347) (lf 2056347)) (lf 3358995)) (node (node (lf 10805797005) (lf 900825483422728208) (lf 10805797005) (lf 10805797005)) (node (lf 97926681079912863791333380) (lf 116010826072120) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16040927463) (lf 11811651632) (lf 16040927463) (lf 16040927463)) (lf 3408207)) (node (node (lf 11879620745) (lf 7822338305145354944536) (lf 11879620745) (lf 11879620745)) (node (lf 12249124504285601103884) (lf 1728572) (lf 12249124504285601103884) (lf 12249124504285601103884)) (lf 17114718443) (lf 3408255))) (node (node (node (lf 9597722763) (lf 1144021518340046878) (lf 9597722763) (lf 9597722763)) (node (lf 12416491669) (lf 9150666024534118629430) (lf 12416491669) (lf 12416491669)) (node (lf 1728663) (lf 7010501416418004992014) (lf 1728663) (lf 1728663)) (lf 1007723)) (node (node (lf 14295408773) (lf 1008922877850550356) (lf 14295408773) (lf 14295408773)) (node (lf 4228309023) (lf 9372026966613175435342) (lf 4228309023) (lf 4228309023)) (node (lf 1585320401457348696) (lf 101166076067876) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3522847)) (node (node (lf 105014031999119) (lf 1008918473160097808) (lf 105014031999119) (lf 105014031999119)) (node (lf 6912860231) (lf 1062965521542905892) (lf 6912860231) (lf 6912860231)) (node (lf 136905372803301) (lf 13960151096) (lf 136905372803301) (lf 136905372803301)) (lf 3539291)) (node (node (lf 3288686629) (lf 9371954879332323426328) (lf 3288686629) (lf 3288686629)) (node (lf 12322920488879339945998) (lf 7010393326728413020168) (lf 12322920488879339945998) (lf 12322920488879339945998)) (lf 132507192107185) (lf 107212987154448))))))
set_option maxRecDepth 524288 in
private def p28612 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1ccc1984f1d8bb21a9a3dbc7b90f6d3c6e23c848b0ce13c662dd868c9e2f19242ba866c9e2b13d432386a488ab18ac22a4f138e560cba748c43d1d21378620e8de09c6713bc7194e2d856e38b2788c2f502120cac7188e4a9e1f179c6f14f0d860605262768148853b128c14e4f0b9dda198a729c4ed1ca5040e30c868e81e7040c0794f0984ce0ce2783c3c509c13c162b683989e070ee42704f01814205aa14ec1330e0a198a14dc29b09160a720a4c14902e53bfe3298ed09dfb03e408d84ab02853b4627a8ed09df718cc22a4ef989623ae608d82b71d713bde31c82f71ca53bd60b98ef39c620cba778c4ed0c720bdc33d82610d363bbe717832c9ddb379c3e44e0b887a382a392c7d90e493bae21a835308913ba601a80a28e2f1f7438b4ee789ee12c42854ee58bbe1932771c28302cd3b8673287c69dbf0de43b8c7dd0ee211ba326c64d0ca214b276ec5470b7d3b6e737832e9caf133472b4ed9887a03e425584549daf13c421384ad0a0d3b5637a86190fba1f1c33147338e6a1cca72fc6eb1cbe04ca769c7e30ec71ee43b14ed18d021a92767c063026d3b36319868e9d970b1c09f4ec9858e0d02763c4e90c7a19ec180869b1cce13fa762c49f1d8715b43334ebf89e2063c75f430982a60c22760cc43003d3afe09183131b8d3af6183833a9d0715d47418ebb8d061a3a75cc0f702853ade32586709d6b10942834e838afe3a0c2964eb388d604c2758c06302613a0e2da86850d1913f624c84fc8f171cac39887dd0f1a1bd43c58e8302e53abe27d81090f1e05cc37fc7350dfd3ab626f868e8e331f3438c4eab82663aa63c38ea78f9a1bb2722c7dd1c8903ce079801e9c6738cc0b94ea58e561cc43ee878d0dea1e2c0b984c109fd394617d8e511cc138be71787da9d47175c2054ea189ea0c440c184df0d4939d673a86f49d3f1a24343852c9d3b1bf4736832c9d3710f422a4e9986ca114274bc1131c953a5621e84509d271e343c54e9181f21152747c2b90ce13a366ec81329d1704247254e8989ea0c642ec86a89d0f13d418c86a49c7f15fc71f4e858b8217da741c45f09fd3a0615386749cff177c2f1852c9cfb17643514e7b8c8e13d431286290d021a8c73cc5cd0ba214b273bc4b7028539ce2768e729ceb1f743c14e4589da3912184c4f70612048c0c14e7389fe1e0c3ee8e458dea1f6c7224e3d896e38f2738cdc9065639be3c58e6d8f1a1cc26fbc4f1033237da735c4b30b0e19d2734c119003d395627884af1ca9399e3c18e658fba1f6a731c5bb0d213986276864305f61a6a72fc0e102cd39763c18dc89cb703dc0b34e5981f2059a72bc4ed0c860c1434d4e558336142a729c69b1ca31f6c3ee872b0655393e07a80ef003d3936278850a9c9713bc17a814d02e51dae3b5874b8fb21d2a3b6c7cd0ed9392621a8491089a391e6f48dc89c8b05cc236869a9c87045c0a14e418abe1a8a71fc64709ea15d429686890b9a1a8a71ec11b028538ee05580d09c731894314852c9c6f1e3437e4e358f161e343e84e33865638c637a8e2f8fba1caa716c11b0ca60a7a715c4a708a51c861b284528e130abc25181368d83019438487d50d811c7632986a48e0b1f44378c78d0de106f62a085be836706b40de41a1834206ca287c03d003d06f604181fc811b0234270400183421c7439087d50f5a1c2438281bd0376143c00081b29bf711d423b8dfa9c531b943d687049c4f12cc2c686728e7f1e0439f47018e1a1c02712c3e309c1388e1c383b48cef0e2400f4361868a111c1b0466f8cde11dc33b479d8f8a1e72366c7d70d991ab635680048d5f1abc0024e178106385a3e1c34f09c11c563df87d70f350dde1a583eb06ed0d8e1a2853b088e0d8a379c7d50e291afe09b86b78d7e1bca310c62101d61adc3e14e2186960dda3e0c73d0f2f1eb43e0470d8faa1c22358c6b10e191aee28986bb0f2d387e2cd859d09c1387609282a29c370d2c023855106e538661a580470aa20dd270bc59f03f91b9e0d181bc8d6f1adc3734e158b3e16fa709c479054538461e383f09c1f12d41da4e0d9bda05aa705c4a708a91cee36785a98f8a1cea047c5a9011e07f2704c1a5009e06fa36ac6d51c0f1f7437a4e0588de1be43e687729c07012c2ac81be9c03066c16283408ba714b42e985be9bff0cbc6fec7cb0f9a1cb26fdc4f10a0a1a8c26d840a8e9f1ee43a74df989e237de257850a9beb13c420b83c5081937ce0a981809bc313cc6f043b7965e2cc4246415b82b6007a1d8c3b708ea0ec22d1c34b07ce154408083768b43168c2d084e09be30f2427085a1082537be25a81449bdb05540ab801e9bd712d40a34de98f0a379e3ec876a8ecb0eec1ec43cb8796104a35ec6bd0ec9119e23684670d3537962798385078a10542064de389e2106c6f0c3850821377e1c284f1083610326eec4f10842141a6edc3c507d9376637a87dd0dd5375e277814d0cf605d40a4c69b0dfa1e343f2413f829211e409f45978aaa165c2e44159823a05640c445438a86163a6eac5b70b7a14b26e9c0730765374625182ad0cc5373e17c8dc49b9b122c23b807301ee372e16581449b9313a424884e309fd371e0a981829b8b044c0b94dc389ca0f626e0c4e9093a140a6dfc4e509d213ee24e84fa9887020404284e09827304c01580271801304e62180231825) (q (ReplayFast.packedGroup 6 0x3efe25285069f7b18e434c4fbb9f461c1479a4f8b806e01d23b5c39f0ed6112208fc11f1f150f1e04f83c69f731be43b087b89f6f11ac32e81369f6b19343514fb389523c8431580e11d2a04c41a8846b07353ec601a80a3002201d27d7c5ab0be93eb633d8fab8c721a6a204c5a108120f3279ac2ad1e693ea630c868c9f4f129c77d4fa59e961a3a1e3c3c707dd3e8e08682ad026d3e861bc83fc9f3f15bc7cec7770f351ef609287bc9f3712bc2834f999c4215242a686929f2f176c2074de99bd21122733ce6709fd3e56769869c9f27112c6f3878509fd1dd63ba87e48d7b0fec2f986bd0f753e4608e801e9f1f0c6478a4f8d88f237ca7c5c27101bd3e262a683729ddb3bb42244f87878a102a7c2c67b05fe05227c1c3bb07f93e0626583fc9eff115c70d828e9efb0b843944f7b8d021a9a7bcc6b50ef13b9e0e182a29c3b072470e4ec79dce197a6f8c7731be23b1c1a8861908ad3dde0e181f49eeb02b435686e09ecb16940fe4ea5826e3a9c7524f379c6a140a773c46907313b1e2b686689d4b1e1c2814ea39c0e39263c185029be31d343b9856d073211a43334dd78d021a8a3eec3bb07f51f6613c81d505411f5e02283728fab070c14d47cd8a8a0dba3e5c1b7036a3882361c02501c6019435786c28f8b00dc01d84528f7f049402b848c8f7b047c00f47b989d63d921b3c43d06cd174e2cc85d28f5f13a4752478b89d21e2a3d6c14d1e6d1e9e2718e488f4b126c76347a1832e3b9a3cac4f31be1168e01f85a28f270c0c6eb478d883a3a8a0bac4ef02e906ee0d181ba8a0713a4281426f834e09ba0dfc1a3037d0d7e1a2835e87fb13ac1fe444d886a1132224c4350891140627485008d3713b434d417989de05e20b8c4ef02e105de27781768d3b13b434e469989da1a62350c4ed0d41100e2758402880313ac20043fb89d60fea1ffc4eb07fd1dd63c687748e871e343a146c58f8a1b123bbc7d70eed1abe3eb86ae8f231f5c3df47398fae1ce2371c7d70dc51c0e3eb87028f031f5c3d247578f721d5a36dc7b90db51d163e687448ee71f343e547478fb21d1a3a9c7d90ea51c4e3ec87128c271f7430947298fba1dca06cc7dd01b11c8e3ee87228d731ca435c477f8e521eba3bec7290f411d06394874087071e041c146d38f021b4a363c7810d8d1b963d686e48a271f5428946ad8faa1ab23bdc7d50f4d1b463ea86d08c271ef430945138f22144a3bcc7950a251dde3c98512899f1dfc26747758efa133a3b9c779099d1d1e3bd84ce88df1dd423747458ee611ba3a1c77708dd0e0e3a283828dbf1d0c1c146b98e8e0e0a06cc6df01b1001635c80048d671acc0024f738c723c3633d814d1e1907060d181c089fb13a427e4f71822605ce27781729edf054c0c5811703051a7e276869e9ba318f46e84dcf89de373a328c4f50ca13ce625b8f389e3b1a0478e4ef983323be271ec2c31c7938ae21e8e2a8a1713d4285436380620d8a6f9c4f71be50f2e27983ca86df0d2c1b7437586960dd230bc4410c2d037e22180de8a1b13c4286450989e21422283c4f10a0d115e21e845688a710f422943cd869e0f321b8c34b06e10dce1a58372881b13cc20641fd835a07f2207c4f3081d102e279840a882313cc208441389e6104a355c4f50d551a8e27a86a28d4f13d43534275835e09d20c3c4f7030d371e27b8dc6830313dc0c0418389ee060a0c2c4f703091a9627a86a48d5313d43544f57895a3d5a7b6c18d06113c563408f149dff0c2c77f4e17835a385a047c1ad011d37762568ddc82b313dc0ac4f6b82a63da60918313031313dc0c44e838c5a3a0c3374455895211522c0c4b30c5a19c4337868f0c9216047a54455887a040422a4f67870e12327b2c17109960ff227dc49d09d204dc75484fa8d7f12746e486bf0f1d3c5e3168f170d1e3d747a54e41821a0a62328c6511c811c76340871c9ec73d747af86909ec3189c73c4efb887a040477d4f5f8b6a19327aec5b90c621a527adc4f3070a12327acc44717693d5e27884210a111d663c687589d6b13c475a474b86f21d941cd874b0ea513fe27484fe9eab105c1f64efd856e3bf27a9c4ef021205ca7a8cdfd06513d3e717832e8deb117c37a4f4d8e560cb27a5c6850d0614b27a4c4df0d251d363e6874c9e8b3aa40974e6d8b723d12376c6ed0f9a1cb419546fd8dfa39b41934f478b8209427a2c5b50a593bde2768ef69cfb1a0473e4f438d020c6478e4ef78cf63bda7a0c6670f8e1f6e3ee84ed0fb61a6a73ec4f51cf93cfe34084f50c8e39f2747c64b0c5a3a3a79ec67b09da0c04321869a9ce739cc79dc45f08ba052279cc64b058619d279bc49b0cf60c0c7394f358c7a199a799c5670cc93ca62558f288e3b13dc18b871c9d33024c1ee44518eba1d22225c4350895064e27b84b10326142a1b3c4511d320d9c2df4f259e4a0cc277ac4ef1de91bd6277832f0e561cb43ee87cd0dea1f2c0b9846d0ccd36ae1a98daa9e630de41ce4f2189523c82797c1a905113cb632386709e570d4c1cc46b5800a1e0435a4eaf89de3aba794c6331d21371627783051b893a8e1c28ea28e6b12240a046ef8e9e1bba36ec7350db91d763ee875c9e4f18b434741398c321992097c13908be04ba78ec4f51e393c960998f239d4e1cb2790c43d08a93a6621e8e988e4310f43904f1f8f1e) (ReplayFast.packedGroup 6 0x87c62c512fa25e341410a8c60a25f084c10c8c46a25b16f43485119a23233dc629821f1a69446688c820d040e311a88cd1191a0944ae14780dd04e9444e8959113189e082c61f51138422444a895cc5f1a0608246995129a252083410f8cf4a25331441038c44a24f0b1483051258d021a42891c1b70c620a22890c9110ada234a88fc3e9085d447636e878ea237105c283511998c2445e1048d34a22b15b46cb419d833a3932889c22319e141368268666a22301b4887c067003d44362528e4ca21706347725109893613fa883c3ff220b12f427f4e8988ee3a22881c479061a371a880c4e509fd02f605e80b7003d3aa624e80630a063aa47d14f9d9f3a15c2858c043008e114a841c1130c7a126c18290b11e6f420c27f429789363cdc76141a78346069c14b50c58f6e17d2377d0c50f090e7e251856d00c604dc377839ea1ff128c09950fd89920fea82cc3bb0b860f7482c8698853b18f414e50fb8b160ed287cc57921ef071c2b24721894e1c8287ac5670ccd43ce01e804108a53b960a9816882b704740c381850242056a74fc64d0d511de674f83838d4a3b94353404d89860eec1de87710ef201341c1507fa0fe15c2878c67b214943be23c8489076543b683e8f70a1d706348744fff89c612447ff411d823a371a874c15302cd439e2b8806521cb1b1c3cf50e3880e10ba870c3bb07fd411e82386f8a1bf136c35350b5821a42d27c8c1211f21437624a849f13a9436e726847708f23a823a1c7430ccd43662e086a29dbf13ac76f446f87321d3c23750d78ee6199a86ac0c103093c2e1a98f0b0891434e29285bea11342240bc50cda19a43548698d23043e313286ac1ff042a084c62750d3840e082462a50cda19a33e461e820d19dd43368668c3b043233c2868c1ff042e084c69950cf840e082c6ad50cd8406080461f509fa13e04ca4f9c49b13e53a360848e8d1ea5432e25f84fe93e7125425189f28753139c22643a187520e8424650c7a18e1032864cb0513ee126c251849f13ad2c1624884970926275a4fbc9f7093a2c12863c24d081543163a983dca187081c1098d28a18316ec05150bf8c86429685284fe9d573aac6df50bd821a04ca85dc353089542e631c863d14f942de25187731d4e199c2368132a16b042450950b3883e1432858c4c1097e052214ec10d053942be212850ca15b12b472650ab9ba242a67708f3c86d301cc15f811b1bd503fe1b480ff1c55429e2dd8ddaa14b1f6c3c150a38b760fb2850c0c11bc9427e75387871b91427615d9060a1371a3c34885b70a8e193284cc00900e93ade15e8eb68c4b12bc312509784c63dda84ac7410009424e044801ea123159c12c85f8a11f0c4478a508d883e176c307508b8ca64202844cfdb08013c2615983071e11421e30c87731ba142166e490839cae1e0a7b0cf610d4539e67af8e790d4542062ec86a8a0ff1df4002507d9cea3722312c6810c8e3c5435183331e5a19d434886290c4a157c834507b8af63d2a83cc30f1e2941de18785e70d5141d62458188a0e73724838c2ff029a1e0c7038f709b8b1f846e2506f829a0c0c33d8e72a0db070c0f745858afa1614296506b8d021a3a834c5990a59419e004809f1c194036055900d07fd16362c68674a0cb02ac0b850638f0e3a9c3c18717021a04cc09b80e100b60a2c0fa826b03720a5a830c26306713ff60a68ffca0bf0c1c19c47078e821c1a2f0c5890cdd17762f085dd0a5941762a483729f0b044c7c2505b81563e8282cc7590fc9051e3b9874d0e8a199c1ce8105054e051a82bc46d0cbd41563b386ff02e91d0e3a187d0a0a7190c3a287e0a02b40540b8505185e23b9a827c6ff0fa541363e8904b9d2613fa824c2cb027d411e3b98662a08b3fe40b5414780b6051a821c385081541060338119028140fe74d84530c320d44763503d89920f7281dce930a013d7e2dc8f5ea07301041b850378916050a81ac4dd07e140ce020854d06e940c60558174a05f0de43ee502d896e162416b8674a057138c24883531f2540a61ba854907e1409e0c49025816a02ec00f4f499e92059a7cbc0a508320f147cb50239bda059a3dcc3790f71376e20c8ddaa0431a0480fc6470d45407620080c90bed406e23a84890289160e2c1852ca03302940648e85082538462dd8423013e384280bc7630f11405623583fca0270bfc0a68f70a0230f542fc500f8b8610041ff846b201b132c0b8500b870a10ba804c5e30bbe38e2803c5990b7d4016243841283070c5c0c1500386a20f62800c0ab0f253ffe75584fe9ffb0c0c7a94ffb9c4a05a27fcc04106e53fde1fd8ed30d313fd63e281f69f733a9c7dc4ff3817a37ca7f8c07f01453fbe21384ad0a113fb60a981230626060a7f5c37901563ee43a6839c9fd31d341cd4eb3873e0e742238eb29fcf04040b54fb78942186422b8351073e3edc1cd41cb839619542b24fe5836a028a7f1c0a503113a1e3408e869f0b05347c24fe18c5a19ba7efc05500e91ee605587b89fbb1a9435182f10b8205dc1ff8fdb8ec61bea7eccf4b09c13f5e1f480a29fab11b43314fd3856a3b9a7e8c56707653f3e2dd8e631eba136c1f883ed00820dd27e6c3131dcd185e32782730c2d3f2e26486989f93133434d4fc79886028a72bce071cca371672b8dc49f8b129477d4fc38d023f0632983150d49))) (q (q (ReplayFast.packedGroup 6 0x433e17982f712b93eee17982f714293b0e24c8ec29f47128c7dd4f5589463d5279ac1ff219d27de4f989f68c27128c79a443b89463e8a06cc43b01b110e621c86128d730d1c35c46df868e1b7a73ac4f51ce9113e2a6844ea1bb128c86e41838246060a3c6c4f50f193e4e24884e31f25443e2528452a1b706648a5419d89620672854c19521b5428e33d82f71f5518963128df89743170c87e869c8e4f0ba439387251c6e1f7c5d0507d9d3a05d2818c1530316059a7c2c4fd0f121edc2fc440986f20fea045c4e101161022721c18b1c853d5631e82ad0cc93d261a58f2d8202114a757c3bb1f4139d621f834d096e191c2464e3d861e449a701c62d0d29374e48a8bc31129325624e849711fd2fee07b8e3c97f30d2c1a78f5497ef129474a4beb86962dd25f3c1010c663d225ebc0f702d92f3631c90f097931a3c5e2c4df02cd2ef62e180ab19292ee626f8690976721742b68848974f44844874ba589c642925d0c14d17230c0c34d8b8f88da05ca134c269068106c60d89113044244a25c6c4b506960d342c58dd2970b13d421f834d16c3194c5b04b81860640c25bec34b069e428a5bcc4bd07fd2dd6255913696e31a0427a8b6b869e10fc0a984e08ddf13941dd86ef1b912d9e25b8e8e96cb12dc21f834d0c962d8608d848c96bb0b5473b4b59a0fa05ca5a5c62d096e0b3c7964b47914a0d4c4564583855e43fa227c44f06e915ee2bd8582968b39d40ba4b41897e13347574b31894642a479a4b25964a2cc45c7821316e12cc61008bd6964b2e945ba820717192c7e003801101452c765c28b1d042608845d94b1d96ea086c5c04377808215241bb429f965a0a7c58f8b1d174a2dd41038221171a385c5d94b1d965a0a7c58f8b1d16f2080410d8b711c2e2e0258ecb2d053e2c7c10981ff170a385c5c7429f89e213dc58e8b2516620a7c13d8b408b9f17542e7852c96632c745989153036a134c27a84f701062d1418d8b47023e2fa25a2cb3122a6385c5968ba116892d1e278848509ee11cc0cf806702892cc68b58b1c853f120c2428b4716960a7c8b88bcd16622e425a5c48309ea121427b831b1693070c1504b47965a120c27a848509ee2d145a382a106352c765968b5d16ca2c74100821b16b2385c5b54b47965a13d427b8b4503860c6a5a2c483090a0a7c8b88ba7178a2f3258ecb5d16ca086458e4b4189a21a3a596cb45045a2d9c5a2823b17f2098c1328b2d03c22d2c5a48b4116c209645a984f3168e2fdc32e8bfb04f62ee25a5c48308e619d25a4cbc9165b098c5a2822d165a07745f34b47956a170c5514b4596c22faa598c20d16612d065b08beb1f0a2d845a98b7d168208b47018b4696832df45a08b5309ea13cc55284f7144a25b48b78b3e96832df45a98e03168209947018b451692083c7148b4a96fb2d842688239045e2e445e6820716fa0b745de827b0d1d38a627984f1223d380e27984f509ee289455280ab12d92d861788483090a098c5b04b5796ba2d941098b568347068c7014b9b81ae0094308862096db1ebc1974b53863a13d427884f716a60c6c5cd82b7033e2db25f4c1ad03fa149c00f4bd783fe2de25cdcb9b22da2f5c5b64be796ca2d641038b5697af0c74278848509ee11cc8b5819f028a077c5b34ba184f645f25cdc4f709ea0c745a9831b090a120c0e182a104e206bc8bc8083045a07f48b4852722f20c74278848509ee11cc8b5819f028a00d48874b8597ae2e9410b8b7896cf2f8c5cd820717092d4e18e8483090a2d4c5e68b61a2e22e847734b5396a62f9c5b08b6697cf2d4c18e8ba116cd2d4e18e84f109ee2c945a94bc5843608045f44ba1856a45c25a9c31d090613c424284f708e62e840cf916b025205145a9917103af075c1514b539742120c24281d703d60a8c5f381df16a62df41478287005e185413a853501aa068471480e697432e845e24bb997d6458c5dc51839e3e37225f4cbe91c2e2e42596c4f109ee2c96165819e963f460c5928b2d04262c7a8c1d18316ea08645bc5183842a087c5d25181829a3d4a8bcd18122f1458e24184f5090a13dc8b14bc5974e2f141928bcca3030c748b7517f8a3a16fa8bec4d10d2545ee140868ea2f3134c0b4516da2da2f8a8bbc4f509ee23141818866a2e70bd44a64b3f81562cfa8b8c4f509ee45c48b9830122eb0bfc5125173a2e213d427b8a07060629627c2c33516d92f0e3218f848e031c048ae4ba197862e9418f8ba096c30c7c5b04f7d85be3df28b8c2f709ea13dc17982f5142945be269916b02d545b65e48325177145ae27884f701ee067a8b4cb6516ba0c945b0516789c641ba8b2c04b22b5458e18d82330541070602581c097870c841918bc2a2c317c48afc5550ae14576027915b8ab606fa8acc07f018541b615a906ca2af013c8aac559037d454e269816aa2a3140428184bd08b60ff28a7c571229b1df4388514b896239328a4c4b70ce91cee016835f0e7602728a3c3a51c3545160cb816ca28702ac7518174a28312a43158e9486d70dac1f643a7874e151401d83748cdb15042a3866ca27f1264281467d88b611ac27f8e7502e5119623084650cfa0534394513d98aa33e41118d5aa277167c89cc54b0b7d44de07c8452a26b17fc2df50c58936431428151338f6e1e22862d0c50f1144c62a4854d0d2944be8978d5f19fa) (ReplayFast.packedGroup 6 0x197423584fa809b00140578aaf093627341388a55055a0134070829c809b0434156863d0722126c27284e9116e22ec0a984ff0f061e143c3829d0ea61dcc27d86131ba214c430c8e0b155210d430d84470ee2155c026816b0126370a138c005015e054c20480f101fa048c55784e5117a22e4138902688cb2e4c5f282db17a1102600280af08123e9c5544409800a048c0578aaf093613944e68153079e05ac04984ff12d21e3c36e82710312029403f80cd056a102430c8fe5051d102602d8aaf093613fc3c387730f0a379c3d3844906a204b433186610c6a18e42b38ab707621a0487186aa84e3126c1788317179a2ada057c0af121a243c0c690eb01fa442c18680da815f02bc875827101c2126c08089f5055a0a760868eaa84e33db40808a74815f02bc30c90eb01fa09c483580e10936139427f87831cca0a74156810d1ffd0a7679e8a0284e3126c2728f6d031a225c44c906b22162a0431c80db05e243c206dc15301b6371a057c0af04e1036e0c2807f01b509c67b6818d02a6059c070810113ea29d4156829c815f126c27290eb01c211346f38785220102b644b8899003d00161388aaf14420014056840908ca18640578271155e001451080ad0812119430c849b09ca2a3427f87870e9a0f3c1a9902b01c20adc1478e1b08662bfc6c58d79029a34ec32e82db0cfa0e62232c49b09ca2a3408d83cf1bd2026c554440984e22abc5108005015a0b9e07b80d8857f0ecc80583b081b312d408d82b700e60512057ced9155102b652a849b09ca246a04dc4ab01f23a443e282bf028900161388aaf1442273484b8a551b7e1e0c3ae8e070f0a13943d68ab70d02194c8c082f10d5617042f38aa1077600142048aa91f4e2a32002c6810ca6381c8c082f10d56179c55083bb029a1d4c084849b09ca13a433482e7015a186430e86930b561bbc1eb809b088e036400240ad9bce13941d4844901c603941ad80058eba381c08484e509d222dc45d86810ca605348c0817105e21aac2e085e715420eec05680af0fba19a4232800506fe19fc35d509784e227345108aaf20e236fa7bfcfa706ee0ec2765c19701ee3b2a0ebc1d7066d37a61a98de909fd3ba62078413070a10ca43bce9b094e3dfa1dfce1b08ad09c61be8270877b06a4143437d879e065c07b8e5b058e45140ab8ee885770aec84b4271877a26ac51f84e5079e0df425184ff077e284477f8a470c721e0c732867b0d32170434d82f110f221dc7d3827095ff44ec34984df0d0a06cc0b542718566098c0e1825104ae0a6c044827103da1ef400f82a300d602fc23b842f0712461a0f6c071036a07b21dfc4a309fe1e1c3b98dd10f4a18648358a46877b0ef41df89fb09ca2bfa836c3b908192bfe4fd849b137a246e83884fe877f0efc1dec37d077a042477f91b91dfe13946df87831c0e1eb41598109123624740a6918102e20bc4052899d01562bfc13181c30536095c12782730b4a17942968585036e41b21deceff23610d9e253836686fb0df44d58a3f145a0ef45088ea912910ef61be8eff148e18e44d584a3147e139451684ff0f06399433d86990b821a6c178878f0dba098c0e18257014a2524031809901990df61be83bd077f0efc53c8bc320262c4437c908720d50efe6df912705e246f21dec9fb13b2139424d84ff0f0a379c8d8906b0d023b3430c8eeb13e90df677f91b323610dee22580e501c619a43a28449077a0efc1be837b0c3a186c7bc51c1820218cc7bf51b382123bfc8d991b90212128c77f82b309ca36fc3c187871c0e1d7475387ad123624740a6918102e20bc4052826303860a6c12b824f04e616944ce80630f7204c457f80e10bca14b48dfc631036e0a3a8dec7832377381c8c051b99ee62c428dbc30321e146d62d58fa8a3673dcc56d51b193f6280c27287aca35f042478651ad8cba0cba86cc72d0e5e1dcc3db86630bea18d486c46f5829a0bd437a903ca3570eec05581711fb60ff24f8c9dd13e202643ac51a59c0e39948d251a985fa38cc2668e52a34f0bbc788503d829a0bd477a47b38f621ecc73287530d3612fc81e47db8c720bf41978ef50e5613343ed51a585fa468e7d584cd1ea516be2d785ad0eed468617b8f4f2145467e17a810923023764384519d9c0e39940ba84cd1f553cb62528f2c9bc7128c15786668eb316c46ef8de3077217041ee8759232141f60a682f505de41f28cdc0990b620f7c2fc87598eb21eea8ccc3bb06f245b28cbc5d9062a095a8caccfb1e6a349a8bcc0f722f1464e1a6843f091946462d885f4a31f43bc3e581f69d232dd42558f891d2146368518b06a06f11dc81b518b823201628c4c1af03560a826c3c4df02d11cd623a8734994b361c65284471af53eee17a8fbaa30f0ed41d785451c410dce07b8b7509563a442a6837321e605b28c2c15701ee0b2c774cee9027d19a621a84e70e8d1986330845d0cd145f631c85c30d3e3b4c8704eed89ce12542b683531dda19a2431c3150ca6046c15f8ee68c2b0a3c143861504e902e605c83ca90c32184431801e828304640348140a2f301cc82451719c9a11dc743450f82ce03c42878168a2df04040b3516d8c7219ec2e18ff6a2d70bbc12e8328a2d312b420d8508a2c7040474d515384b60bbc194513789da39943b89121898a3eaa88fc4e72175036e09080db003d)) (q (ReplayFast.packedGroup 6 0x3b5c52a47d38d022a8445388a91ec11d666fd8a55117a22e4382c65323dd0dee7e2810906f61c147b98e33155a139c0a6875923fa2a923accaad09ce05343ac470582123dcc7198aad1522139c2eec35323c50e7e0a6810909460e7c3408fc50d1e186431886270fa6413c2ee84ad0a0e106c3d488b7015646ac0b88469208d17762f583cf24061c14450889f1496194c15a86a31afe1774216520392ca3bb44af47d38d021a3c30c86910212128c82788bb0fa604dc03185911dae3f0c52a47d389461bac35b8e070fa6460433182f10c6a3b422c8c8a1113e164454648bb8d0220244068f6112d122de7e18a4e8f533f0c4a7439f829a04242518fc506f60e7c7b98e33155a139c3d483bb015646ac0b884690dee1be437d87530ee63a9c3b186670cc643fc87084470bda0f5a3d4c1091ee62ab4273814d0eb22a922e5c7a90b950e7e0848f731c662ab45488353073d0dee084837b1dae3dcc55b437b829a04241e7837b23ba3dcc7198aad1522480c1a98ce10a0a36a21bdc8b711762adc554837b1519480e76b8a910a0e360c20f8aa4a4031cb419750818ca60c548404fc9855e128c31c82fd1f9147fe0558c06a3fb0eec05591fb82e247e637b91f78ea647d604c91f38b620f723acc09904be1d6405281710daa033a8f1c56d23c50dee1a984e7086a053408484a309de18e41bd4dfb8bae107c8598dfb0a0d465e0e18265232d47be2ee86a29ec713bc7b151238ca61a8a7b1c3bb015646ac0b884610e8e1bda719cf7312d91c1625180630ada04dc3828660953f162c30648b3954215b454348af8ca60c54354477783fe3412359c6b30dca039a327c63d0556198a136c5410b1d093e136814d06fa47bc4e582ef049e26ec194c2ab022638ca127c26d06fa272c8f7824f05de05bc18a819f19a1093e1be826d139627fc85187e70e661f9471b87e10e321f7c392867b0c7205348f7816f05de0bac0fc864f13760c6c155811305320ca40bc81b904b20294127464f84da0df44e589ff21461f7c0a687250cf647bc17782eb03f20ba413587e70e661f9471b863910a2214c7258ef70f260cb408282a7014a096412e89fb0386448c15082530c9e173a360c3bb0cd11af60d1804b0d8116467af8f1c84db09b414dc2af234d09b6084837d04da0ab4529814d12ce3dcc5598681062a194c35585c10bce2a7c05581711fb64382136c37d116a22cc45788b10212128c1e786bd1ee6460455986f90df61a0402687731d4e1c643b18005026604dc070829b14a618f4827861305320a5430c85690ad6012c0df826b04da1a4c385828d036e1ddc2c885be85371a0418a865305361aac33385c10bce11a43ee8a9e9ec33d8c73e4f5d89ba05aa78ec6811eba3d8434746bd86fa22d445882f123e20bfc78e868114a6001432986ab0b82179c54f83bb05361af42d58693234718c43138e7e85371a0432986ab0bce3c7400288b511620f3c2b3856d1516070c15a82a3053611e424482731cfe18c43498549085e0eb286bc6b50e1d1ed67038e6523451dd633d877521451af62f986bd0f6a11a486b51f185ea0c0c55951ef85ea272a8f6c4df02d547ae70381728ac7158c0fa448d89b212328f4c5210a52195c8c94dd98a3614842c7437d86fa37628f3c3b30c0a0eba264c4c907b1479607c8b75032e0b4409f807300763a426ecd1e11bb1478e12f919a9b57399434f43718ada36aa0fbc37106de386c01d854503ed47861318e00a3bf17f43514c0f80c6303a8eed13106dd0dee33d83031f561f7c3f08de706f5476e0cd83409bb30b146ec51d98c7219ec1818f409bb3098c6ec8e3d13fe47645e189baa3b30c0c33d8fab029a1f7c3928639060e1e4c05281c30536093c13581f905d93f2633187c71c0e39947e48f529bb338f4084905f217247246ec51d7836a0a3a6eccf0d021229f46ec918101c23f9437c512ba2560a228eac04102d5411622b8e0b212e41126eccdd914f9474e22b8e0b02da425c7fc4877820221da8e8c15703f9473e2528e9b1f12443a8e6c19b2219434e0b084e08a33146486943df8b3e07f21edc3db097a0f7a8e5ce651f55472618182ff14f9413e6e8904f2025471e2b68db2a38b3b8476251c384c60d028e0c2c5237b098c19b4389871201ac1d951b981560ff28d9c9f906a627728d8c495094627d23dec91b0ca61ef400f81cd054541960849064877f0a041df518784be255a6c2cd531b0a17c46c050f188e6138284bc5470a92115a845c495093e2b32805c3890769376615681132026376487f4fff8106028a1dfce0b077d371637c8dc49fcb0ab431e87730e32374414a86191d6709ac1454eab9a6a34a41098cf69cf30c3c6c44e13871a104a199c33319ad370e31c91ae9b070de48d546e387761b8a697ca7d21723c32371c0ab1fb91b7e697820f1b051576044825680a710d41d484490ee2035c1ae80530aba039c37186de97cb070c1284bcd9ffa298a5c9c4771c25246e0aa811e90770c3c84047ad89ca41ba35dc3031f5919fe0418fe48aaf0c2c84544fb85e21026133833c853b20ec41e804da0d61a047ae86271cf21a42002c005009a09c60c580af82a6396a026c005015e2abc4e6804d151a09c452a8ea912d109c64b48a8d056a0f3c031827123822aa2138c49b09ca13fc3c38ea70e9a37a41a98eb30736) (ReplayFast.packedGroup 6 0x23fc47e87930fc20294055877315ee197c0e185670ada2c0c13285db03ea07bc129803900ce3ffc70644c98c72139c1a984490ed21dbc2648e071cca46743a780c50d360e6c266846b02e50ea68458639119a234456690a30f263c3427387df0152029c0878de708920ea41ae86b289931da43b78e650eae132434d49c996ea3a4407c91d4938f316461080c5190926c604b82ed012a0b9c4d889b714fa044c12d903c936f025c37a82ec93630a9c15580731a5e03dc4cac1051bdd229e81e846d1afd0b9e1738094908f044c3ed483f8caa3d9a3e6cf29160d1f167948a728f53070c13281f485db0254176837d0f522acc5e182e714a51ea61be8095053e03dc45a88b105da0f3c3408f610f52186403982cb1bde0a3c23f8119036a3f1c70647a986fa025417682e714a618f47948aa709ce125425a83cf00e6404c37b86f91bce1dcc224865f06a2159c15f405385320a54055805285db0df445a88b1012e02545458f29154e0bb41a984e70d023d848f1800485db0df40a68a8b012a3ca4553835309ce03dc04b849f156647c431c867b1f561f7c3f087e50e4a1d4c6f3874d1c6e112430c82cb05162a841358727041e0bb22c8c4ab1d221f140a24097812a0df41e78967012e16443d4895701ee263424a8073059637bc08982ab0c7a404c81e86f904b21dcc87a918e8f53025417380968b233ca404a436f8a920dba04bc0970d0225d4411881f06fa259c04a83cf1e5226341a9886312ae0aac1658f61132a10cc2b68d7d0f9a35e21e9c49f1b05025e04a899901ee025c5e180d912ad025e04b80951e52263427380f7133225d41a9849505fa053433d90a317861f7c4ab8de7056e112430c83d1851609ac1778726853b428c127ce2f22d5025e1be8966812b0df4127837b0f5202547e283d1012e0a741e982ab0b223f0c4d989bd137212b4273850708363bcc4db43d3853a1a047e183d304c23b4481e80a50156044c4db8f0f13650f4e8d889bd0d1e18f476a9012853b1a0476b8849108e3d8204bc3d11f8a02541bd83910d020f3c32c83d305560a747e189bd13721a3c8ee8631012d1dd631886270a5916461308fc313790f4e1c883cf0b220f4c4fa835323ba10461778d8e87a70bd40a6825b1dea044c14ecfc305390f467e2809506f60f4417a83d3082218e485187930fce02ac399877504c23b1a3bacf7308c627644fa89ed09ce377a208c9f91406139c130841120f91bd612d91a08823029405589f087a73b5c4ee89d50c7210d4273879320aa029405583b913a6176c20f840e87a3127c7e2809506f613bc0a684110dea20fc8518f730fbe1f843f1846308d6379c3a687b7108627d4130856d0bf20e641e883d30ee9210e24f84e706a6112432e8398907f0e444fc91b31406139c130856d23351bd624f8591140627d431c90a31ee646841a987930fc211ac0648fe88b2309842b686f48823025417a83911f8a0dec1e7841123ba20fc6c7859110830c941328d628b2305bc2c8483f87220d4c8d9837113d1104617a841f0a0e368423a85db082208e42eec25b1ac90dc631c9000812b0dec04a89d11f8a27242738371138612b476b8507139a106c4e383bb1f8626c48fc901286e30dec7e2809513a21a0442088451ec227241a984e723c6273204bc3710ca2163a04ac37b108620fc31c85dd138e0eec0558fc51392139c04a89c31dae27342e183ff23ee1d7a04ac4e7092a10d41dd84ef06f20d4c453875f0ec21d4c6f3874507b242ec0878111012e025435945dd86f63f144e4843509ce17746ef89c29ddb097c2fc4ddf8c7213bc0a683030cf61e4c7d580a50fbe377c1dc87468bbb0dec7e289c909ce3bb42ee89cc9ddb0f3c76b841f13863efc4e483531b5240e404c8c708f530df4127837b208e3bb4340906d126a0bd47e28931092a1a3c34886190b5609743d482ab20b541b634087f90fea3d8282dcfc3124d3bb61bd8eed20b624e2358c6b10d9d416e49783bb1f8a24c421a84e720ab13bc0a687749e5709748c84eed86f6415449a8f2b12721a047e2893120b63bb474c892aa0b71a043fc87f50556249c34786530d22151c31391ee9ddb040c7764f2b829a13bc31c867b21461f7c3f0874d1e1a1e4c22f846b014a3f1449886690772377c495856d1e5541561bd8dfb083e24e47df8507126211d421a84e70c7213bc0a687930eea0294836504786fa093c1bd89289de70eec382c0ab01321c148fa4ed1829a0bd477981749d8f0bbc1964e99895a106c2834e3385ea02ac82a88a69bff0bbc77b4d8388921dbc6f3874f0f923b1a6bfcdff0cc52a861eb83db099605240ba846b018a0e6a45cc74d073122de39988b384b60cb2453c3bb20b51ea686c832e8ed715b4309475b894a3a6a33bc34d0ced1d6674c816a8e0b033c36e875a8d7306fc35c87108dc7129487991ce8b2335ec6cf82b506350dee14d837a873f15242a083ac86f704240a6839f055a3f141bd86810d1e18c431385910dc612b4283841b0f523f0c5278a51077602ac27391fa8dc717ac34086910b561a3c30c82ad02120f3c38287a9085a141c23b8ed10d460bc42e091810df61edc2f986e311651c1634084a30e0a3f0c5258a510ada018c1a984e70ed51c16404880d0e0a253a2c8c6810d1e189c318869111761d643e983bb0156360c7ee85910ca6)))) (q (q (q (ReplayFast.packedGroup 6 0x67c7948a511b92138c8378a590d021e243db87851bce053452a8881110603dc24d825f075205ac77986930b5616f42db85f51e4619342e08a4b0d5640041789143149d3bce34086190c4e18c42248e7f06a2411c2db8fb48753416c4a7809714aa097c0b784f9033e3ca452884e320de29643408dc90f1e1b744408883053e024c0af809f0142033c1d480ab003e293c2218f0687a30bd444943a994aa253c528825f1b921e3c3c486dd0f6e034c06780a50156293c1e2838d1bca40642b68a4a838b07148c54097a0b6126c27c816f1de63e5c15582f907a20ea430c826b012e067a7cbcef320b613e40b7819f09363ca478582f521e6257453b8dc9029a1e0c8a18e0714e23e5c0ba50f3a1e6459c4aa50f385ea2344459c2ef11653bce879905b09f205bc0cf81131e523c2c8398ef2a1e7416c0b784f9033e3ca45288f0b09c641bc52c50d980e637ba85dc6bb213b1f947498502a0db162c1d6500f89e63c1a36fc6df1ae93a960318ea49be302ac8074891893615b42818787112237c2831c3e907c6102a43bc63310ed416e71e81970936416c7f485030f06381c73290130d76270282dc2c504c637043c191bb05e20ce282ac5c10be941163199044a08f13740af83f2a08b040422b8ecd20871a5426f83eb02d541062d58694a0530acc19c50158e721e6a808c0ab2019246e078891aa01b40342358400a007159c8315001878a10548214fe9860e42727eac06301a13e2637d8e070ec61e0c88283fc889f136c1f8842309be136c227816a9f0b1a8c35285c105e23d9c0ba84c1099613fc80b83fe9ee3139427f87831c0e1d747b8475981c21d627b8c3bb015640527b3c6fb1c0e1d8c3c191069ebb1a3c30c8449089a0d440708f5d07dd3d0631981011d9a1a5426f90449e4715b47c24ed59daa1f7a78ec01f039a462a07dc2cb01f53b0623f81191d813c6631a846d08d218f40b98a4d05e21aac2e085e70fba293a787c6811142227c7b04f0b8d02398a66cc31519b13bd62f18d8c9de73dcc5564ed58e4a0baa768c5491c4122ae34088ad11563d82763c005152d194618182ff14b1150e255904108a60db400f426d8ca209b42a1868c9d0b3a143554eb385560abc4dd444f87e60114227489385de224a1c7c38f00b13a763c5832c864b332c1928cd69d231dfc3884e8d88a63e2474d4ddf86f244fc3c1875d0fb9373e82587309b4318e47a04d8d8c2e360e6ea86929afb1f1c25f91ca91a3126c39587311cca3a4c4684d718e0606826abc6330eb534be0528de4990b44c47104c218c661a4a583c20719892bde3408f18959b040431991d317cd2a861bc839a8ecf1d9c37f817093e30294206474389460ab431e874293d30eec80149d181ee45124e4d013149526de7b98a9a93630ad431d48fd80aa007a468d0cb1f55233681483ee81f701b407d813e91730be40898ef4914f0bbc195489384ba0cb2448c0e1216d223e130832c8f9b05345c047c59e460cc23dec261015641f23d4c3150f791dbe62183cc8eaf3a740b9471b9cfe448a31dc1c30ca60c54151463789360bf431c8109234a2d042e5c78305da05222d7c36516e916b61578e8c89930abc78843d3882e14221d4c63d02260a5438d8e931c6e0ea21e8c64f0f8e1f447038e930753373c176c4c109fd0b9e22f8fd4812b179c891405380a602540cc80f7079e059c8c2816c813716ac34940538136014c0f7c61920d5025e07b82cb0515014e0f7809b012e0bb404a8129079e0b9c31e82ab05f2014c1e8849f1afe198c13087c70752381c7b8814b13910f467948acc80a70be4155863d092a139c785805285cf025417387c505ce07bc52e8891112a026c273835307a615b40268a7885cf026c431809483df026c1768095079e0b9c0f782ab07a207bc153809505da0b9c155807301ee37bc082901b1b9a224444a8893111e12d404d8697012e392c37b86f90df6379c3b986db0f6e3ca478e8a7314f212542c8826106a213241d980ab0ace197c2fb85f90c7618dc2d685af0b95164624a84e7089113261a883b30ace162c53c9011019d07be173809b012e0bb404a83cf05ea07bc1e8863d0c32096c089832f0e561c5c07b82cb1d660a521e8c619112a224403980f71b9a0b2c3408f1d1bde1a4c14581150a3209d21d4c8ff11fa013458141ef812e07bc1764053822618f4277849509ce198c3e387c91c0e1c5c6f3805302ed07be12d81ee86fb448c0fbc617051e1a4c2a58e7e83df07bc22f903c83df0bd4453409b85da02541be83cf02de26c48f881ef15ae026c18d8a7d0556044c81e82591e521f341a982cb03ee35da04dc9b1012a0f3c08d809b136207bc56b809705da02541e78b0709ce0d4c1d4861901ee0adc1478e1b07a2197412d82ef1b1a07846ab43d185de35c21d4c49f07a611242b3856d0ed21dbc15b8b111c0e1d3c725846b0736016c3d441ef93620bb404a81ef0752186476c908b099226dc155865d07a229ca264cbc314b90ea60f7863906fa47c44d8809705da025409483cf075226dc1538591020a3c321d4d08b17860ea42648a7287a30d4c31c90a31e1a1f8423588b883df0f3c04a89b1023626dc153859103de1864176837d23e2053433d80f707a1164607c859083df0bb44db82a70c720df48f889b1012e025409483cf211603dc1d484c9231a) (ReplayFast.packedGroup 6 0x10cc1be834b115a37644508b470f710df6340837d0d02468c89143d9856e194c08d91891e521a044558f6106df12d45c242bf8936416c04b81cd1d3a03dc0fb84e509fe1e1c3b987851bce1e0c3ae8e071e521a0448c87a907b205ac0a5815702aa3c643c6836f057e186416583bd059601cc1478def036a39a215fc49b09f23ed432f8351057d0dbe27c8ec70936139427f87831c0e1ea44e4843306a637a414b8619054e1a4c14785ab06de2bfc7918d8b040234ea3c6c4dd029617ac455878d11763dc43e943d9a0b6126c04b81cd1d3a03dc0fb84e509fe1e0c70389190f0e1dcc3ae8f290d020a7c27c809302be372c1ec88a31d8e262c78c82bf0cce197c1538619051e0a2c349803f0a323f1c2218274857f12d42b38073057d262e24d84e509fe1e143a984cb23e5228e3408f610d22006400690c087b3139427f87831c0e1ea43c287530d020a7c27c88ab139210cc1ec47a9a02629420fbcf290d0222944518a931b921e0c70387a92246468c15b81f69233404c44148ab89ca1a0445589191e1d073682d829f012e126c74e80f71e52363427284ff0f06399477989f11bb6046c15b898b09ae47b40e684b5107e46fc7a547b98b2235e432e8da4839b024c7948d8d09ca126c27f87831cca1ee43c28753039a37a41a9861920820f6a716c03f1fe1262e7948d8d09ca376c24d84ff0f06399407b80d91315376e24d84ff0f06381c83788f89b9701047cc498b8f72126c4c581cc9b1b2a6c8b38a9293e31aec462498b89ca24660818de891f3404c52c483188e211fc6e547c3896a43bc0a243d986a60f645f68f028f53404c52642e985560be419742739b1a189c3d4409785d2025c034905b09f205bc139819e8e4712d47ad4273856e194c08d91890d020c5489185df0bce1c8c71685e309ba057c13987a906962e141f784b508611ea629686311b191c8e15b86530236462407b84f502d6027c05087a90d6710fc3e145f3841a34a2226c109055e40f2174cf0b00d33c742f98e9d00d2025c174844d13262674271814d05ea1e2c449444d856e03dc1e7849b0d6637243c1872305ea113430c88f90d1d1ba61308f22889b37243c387730f0a379c3c18e0709c604a424d844d1f6a0d14018814d1c9605d42368111021e029c32f80e70a661b8437486ad0e8224642b6835e8d673e5c58542e9812e3a7403482b701ee3c742f98129093616ec35989931b92053417a87830f0a381c3918de71c9605d4088810f10621864349828b0cf209ac174483189c620c441a844d1f6a0d440188ddb01ce3dd44c546b38b76025c74e8069056e03dc48d8f1d0be6126c4f88dc90f061c8c17a86b30c321a4c47cc28b0cf209ac0a682e985de0ba2359c49b012e01a478e8e9d0be6246c2dd89f11b921e146f382f50f06381c2718129089a3ed41a283510062376c0a68e4b228605d4088810f11f2029c35949f19216241c0a682f522862bec1e2841907e2027c050801f071a096c4f8907c9e3b01a477ac49b0a061e0c73290a28be73ca474e43f58ada17ca1f9c3f307ea0f142184ef38d76230a742c5bb08460fb23dcc6bb1559073635d8a9080d3126c2818069012e3a7407b905b09361e0c3c287870f12381c7328de70ee61d343db86bb039a1ee42b6903f1d0a2034404848d12da138c0b586811de53a162b6814d01ee126c77a86530d02462c236846902e605c41ce82f101923a1277ac56d0bd60e4424d84f91186231455684e302d6137426f918b0d221a3c8968f5d08da11a42db86270a5a10c40b8839d071640623dcc0971d3a126c82d80f70f0a379c3c18e650d76073479488630f713bce7798ef522451ee655b8aad0b76411a0e6c7831cca1aec3c487b70f1e1b7403480971d3a0adc07b905b0126027c05081cd0ada1ee440688090f5225b23dcc2b7023603dc48d825f019e034c2fb80a500b6170480d814508ee462445788c51e3907363c18e650d761e1c3b987851bce1d747038f2923360adc08d80f71236469415b8ab71186231455685bb003e07343dc86190d291ee624d8fb506a2019c1328ddb03ea2a942b390570f71411e0b5904709be0d4434986191f69466e45d896ca07f1d343b984ab207d0ef60d783bc80d3126c0348502891b3ca44b24069812e3a7415b811b01ee246c82d87831cca1aec034919d02d6055c24691b120b6025c74e87831cca1aec03480f702360adc0b584df123646740a687851bce126c4af8f291512448c2f384e32336450c543448d856e046c329918909ea03dc48d91b3096a19dc246816aa33b03dc8ce88c3118a00448334069856e046c07b891b013e02848ce8653231246cc25a8def170a01a28d9c8a10f5146768ce8a91236301bc6f751a58ca63c2c8c488bd0f51467654888c3118a37bc034c069003d466e26f82f10ca61aac450889f0bc63bcc6c6518f8556126c08982f922d71ebc8b54097812e463624d9071a0e2140a8c5c65f0c32451634985ab1dd93a7682d84f902de067a5cdcdc917350ea60848582812f05bc27c905b033e025c79483a91d3a256417a8955029a441e44984e30f153a7604b8e9ca20b1b9439e50f58f1e1ccc879c2f511653ed627184489d3b126c794825b1d3a3e5e281878f0e660f4274eca7505de053417a84e31d393c1e1778d8891031ccc44943a9a0b6253c04b816f09f2)) (q (ReplayFast.packedGroup 6 0xd442b3814504be3bb402d80d30b560fca207c1971186231425b8a4e878b0f1420c85db081e0294828817494e3191c8164a579bca4004125824d0545293e3398a4f0d061a142bd4a4f8ace45121f9c09307e527c63e981970f06381c0b880972026295c4f889f98bce22ba4f8c09715fe2ae23e9c7831c0e05c44fc809709f205bc0cf806120261f4c4df865320ed1f4e323907682e305c43e982f50a06117c7258e070e5622ca3e9d0f502e329c40b889f1032e1f4c52787831b922a92527ce072026293c18a8f1494ef0bd45854a7196161f4c0b882f11e2905c64f881970fa605c45388a771b922b4c4848afa95a7053433d8f3b0a052a964848a9c94ef27c40cb817114e21e0c3c7873311662bfc5524a7186060bd4552417193e2065c3e981711b9229c20b8c0ab0fa627c40cb87831c0e0734178814d20261f3417a817114b2041432582c31dcd29c63dc830305ea115455642ed82ee05d422f82ec94df1d74703901093e31f4c03084f902de41e40cf498b8df63d9c3b1845b080124662808503097a2462421c0ab1c0e1d740e682f110861aa2455c64d1cf91f4e4f8809711561f4c6e4898a8fa7025c3e987831c0e404c7e18a6e91571f4c34089f11616065c04b82ff05ea295c32991230b8222ac80b89048fa727c453b809713e2065c538814d15462c0433d8e730fa6138c3c1898b95f244fc4c54a77812e065c5388a7715a52c2e0e68ad38f061ee2538c30314e129de70387cd039a29c617a8ab893e313e40b789f093f313e40b7812913e3067c71e806093ab12447da49c98936422a4e0c493223d050625a8140828f127c0a347d983ca1f6241dc647107526e680286a892430e2c209467d860605340558b810cfa3e22400c4991001247e23486a0900302ac40040a9a3da1a3a030c061015212cc48f892108aa27e46e487831c0e404c74789c092430184054891f096605340848dc10f06381c8098171014a02ac6f28e8f14e1247e2598bc320de2bfc27187831b82038c74789b8815301840b784f9033e02a448f89dd227e1e0c70390131fd2270248fc16f09f2067c0308109093a140c3c187870f1e381c75386dd20264604178891f026e04c415380e106720964069809323da3c9a48fc0631fd22f32054cbc320de2bfc2718783227e1c7c4ea89b3095202a238fcaff0d5f1e0c6e040e386ca4502054c62b1d6d029e15e905e80c313e482280610f0637244fb850280c341140b784f9033e0c7404b8e0700c227c469789c880c3381c27c90c914ee140c3c38ea715fe27248098a05123e248458680a7015204240318ea500c204c407186af0e3e0ac24f8c9f115a52bfe0a68e651c0e19ec5c84ad396023ff44f74a7795ba3ff44ed49c9829a05d40b88303139127c6055814d170205c44e4c10914092656896864c87b3044c1ec498b8b5e2b223dcc0ab0f72140c26084bd08b605d47ed91b89233117c3b3490981f23c82482cdc9227e2aac2d78a8e91771304280476781561d9c1ff48ab81562de405587b90a020bc43c186ab1c0e1d74421c5c120191a9635282f101563e1422f845b1fba132c844480186f23e223e9c2fd1c891ee628081cd0f051ed624c849115851eb62c486748f53381c732869d0d3e13345c7478d871602e23c5c21d187d1ad60e381f48b971a7c2348ba08aff16247bb4305878a384a0a4c49d02120c143218f37168213040a443d98c860522072d03b0fc9018603080e502610df62bf866e839b1d7470380ab037705dc0ba846b1f0104467378502821f2d04084849b0c721ed42e540e989120a8a06cc0fd02d5025e07481cd20b6025c27c816f033e03dc08880d902223ca407b810f231a25546e487831c0e1ea2087c2f5029a06ec272810e86b30b2c86c41bb896a3ca407b81bb1b921e0c703837d1c950446431849b0222139427f87831c0e392c236846b0f0e1d343c28de7231a3ca4340835912aa200440289511ec2210c14b895886b3044424d84e521ea13fa1aac78f03ef1ccc459411190c60bd479481bb09c604448c6895283771a041ec88e311c23d82088c14d021f1e2c45940e9839a025c0fb8e9d01ee036415b8f290252126c1ac84e509fe1e0c3c287870f1e381c6f3874d0e661eb407482f51c9611ac0878843114d043e459897a81d3126c27284ff0f0e1d343c18e070522264c56989051212053417a8e4b0cfa05d4088810f014e070c3c683550d6a1ab438786e1037603a464f478d87360e6402d85670ada07d41328b0a86b30a4417a8ef5130a23bc4758aeb158205342718dc90f162d6433e87830222043c70381750386029c3c683590d6a1ab438786e10376039c1778c9c8f1b37243c3874d0f0a379c24d8fb507360e6406491ac857f16448da83d683ef073404b905b093607dc07b8f29057e139427f87831c0e1e343d4ce4b059601cc4ca478d85ea126c79482bf09ca13fc8c687831cca1e343c3874d0f0a379c07b816f06361ea41a98de90c321a3c8f69039029a0b2c33e88431aed1ea68518a628f1b428c53b42bf857e138c8c6906f14d507de17a849b231a07dc27284ff0f0639948dd90a313810f66532918f15cd0df61658073020a051215fca6521062baa0fbca6b0c6e26d20e6d05b012e126c0e68e9d01ee3ca40fb82bf0ca6046c15b918907b2036427c849b09ca13fc3c28de70cb2) (ReplayFast.packedGroup 6 0xc647b74b5d89621422528c11711a303dc1678e76910329443c14645931a15844c8867b098e22044c785010c8a1e0a440c81d103619c615c8e828ac3126c73390a2898f2634057c06912fa13944aa80af12621274182c4ff11021e0a057c955015e062c6f240af80d225f4272906f015e2512034c4c7132601a44c7830512ca09742b089910ce224c415791a08ce3131c4c98561132218e4034898f060a259412e8b5d11a206642588f570a1225cc20b856d130e170c33885f696bb0bc417e8e9a91a30c1426380690ac2264c4c789651322263417b88d1112519c66d587b08ac30c144b28561126219c44aa82a9098e264c17d8069049e263a440ce651e7919c62b086710f5f12bc7474671926201a44c7830512ca131c4c9898d093a19c44a282fd02121ebc4494671860a131c4c98069131e259433d82f711261cac322ce651d3a1a722bdc313193d093e1278f3c8ac318b416784b7098e264c034898f060a25942b086930cf21a1434182f70af619cc31a869b11021f9a2bdc81d103615ea2b0c4b7103a206c2de83f4889f13dc0a98ffa87eb1a3c33786710ac23d2a182c81d1036113c5ae830513220b544c586950c8a19246ea430596ba01a44c784c71326113c0ce898d032e207440d863901ee43ac0b3816d128a137c0ab815501421aec349801f0fc21f8c2d581410ee61edc4b98ec3054e0fd409f85c10b860154182898696f30c347b74b5d889e065c5eb8619089e06744c6819700d2263c2638993103a206c0508b7909a6137c0a9815502c237b4760894502820c0c4b9865f16ba26425bcc44f032e396a32fc49b0c7215b45bc8d7d0cbd113e4988def098e264c1808303089d37be26389931d9e2644251867b1bde3eac37587e51c6e3ff44a28f6d21d625540708133821a0ab40994ecf898e264c72a898d1d43127428187831bdf399457f8f3d089f25147b6895480d3131c2dd844f1bde25940c6819b128a26340348e03132137be22784c7132637bc17b898d1d42062c56989449d43131c4c982ef0cf624c475089551d8f0aa47284ea1898e264c2278def05de0bdc18e819f06263622227c5bb089e1a52731c639055e394a227c5bb089e027c7508167050a398c2d38eb705de259414182689d6f36646828ea3841634d2750c4df1cc5113e2dd844f0d213a762e18313193e261a569cad315fe1e0a74dcf6f1289131e2638e699c7a2592263ce690d02207440d84c7132239ce804868e898f131c4a28e730e3a2552739c4c7128a0c647b789310e8626342518e690bb2263c28187870ee61704340864f0c321a4c2d5825d21891d0e0c79170898f39a42ec898f0bce261c2758e73131a377486d8fc312e624c44aa83790ada043417c86130e861f1c26391ea9ce7126c281918d0f06255470388631d1624c2734c6811036207484d8dd69c8b19346eb4e35a0ea1aaa1f8c47f088613540c483ed07e201048124e13855e3bda6f7c18f0332066c4a289651c2624c42648def1321384e0cd82ef12c937be40e881b095e3c5a19ec19b1c9a143423b85fd0c12375c4c9833d060e0c344aa8de597862512317c62f0a8219ba65ac6470d511f0684b84571d360fac2538ff88c4714ec31145458a8a0dd2311c44706c21f0431146218c22035c3104b07996a2c1c66b42d9997e334416c82e3197932fe16c82dd197d1c061108cc883431c040d04ddb882610b261dd113225208941078c3a8a7b14f401781a09b8f14d40d041c1852607026c6d1a320d535de15490bc9ae312847674d2f861a4352188c311224d327e09180c1193b054c0c44c4586263dba61fc68101161a8a073c0d701cd30f661183971b1d2f361c383b29743006c00780a2801b006400680a2972315347fc4b8f896612bc219473980661ce42d8835e87930f242094b818b862942379c49b2099144604c846104df447406741c18e1a1bcc0e0851104dd2de624d856d09fa38d432f4b6b8322045c3238ea0867f0c3419f4b419ace19746b54b0d829a044c17f817881b7058c06d4b018092008c062806495f714cc0d1835f0e721c2a3c5c53f1ae1085610a878a95f3022c83a4aad88be11ac1ce455d8aba07f2552c15322dd169e2d381fc94df13dc5b54a578936140a528c75d1cca13321b9c4a3055e198a1b6cb75095603e40cb8373058e27440b3836d0286293e26f81551d810df632486450a5a38e41be49f18bae40824c5c4b70ce106160a98184842b262c4f88213042a317a4f8c98b18ae087c89e498b8442088c10b8c548f17262c3c58c3d044a44f23c5c21b0f15262e67d8c450432340a48cc64305311eee8f6869088c31394280445b8f621eec3ae8e930a02140c25e845b07f50fe623083f90e8d22ee32986aa899b10041ff84691f95132e0c78fee880729bc3c188bb123105de0bb817508d611b426584cd08063b4c3504905839a262c176c78305d923e60cd8e4c9187063c6e347d3872e0d7a20cc2d52291103e17a814d09360f167518f5282e3053417a817480c3025c0b883c500c2103c0cb913f1b9210645e1890914a22a2408d864b0586295a20cca910b5e2ab2207c19712090f160b889f1078a0fce34085e7203d0f163c18e07029a1f4c4f884b7032e1e243db878f0dba1e146f3817109f22bfc47c811b0c960b0c52b83c5156e2424556840f0c321e9c4ea8f3901c2))) (q (q (ReplayFast.packedGroup 6 0x379c75387330dba0cbc1788e7d14ea138c74e8a5f1b961a0435585c1015a029406780d10126016c0b580e10b0642dc225846b0ace0d4420083b1080e29b2056c68114ea01bc52a8d0314fe36344de82af089e29e43d08a1102a613dc0c4815908f2041423f8489024243fc35f80e100b605ac1e68c43014202b26e5c06f14aa340c53f8d8d137a0abc8d08a80879b1a0435584e11886372c1e683ae9d3b3a947ea81051fc539f6734878f0dba36344de87a11422054c7f38fa70126297c739c06301a539a62278a791b9244fc53a8fa714bd36363d08271142129460c58a509a07115453a8d8d0f1e1ccc6814e678c5a1a54347862f20f619ba6d7c62d20d536362278dc914f135f64ac806f04b62952681c9590c5a01bc52a868f0d022a0467cc2f711651e8667c8a750f422a043408ecc8f43113c53c8cf914ea3ca44de806f14aa18dc3d08a7e99f3113c61c8a7899bb3ca44de4c3980de256452a8b5fa1ea372245bc1d504a51e862278a790c8b11548b38a74889f113c86d89bc889f19143168a7f00de29541578c39116e28440a98ee316be113c3d08a80889f1a04393844f0d2122de322862d14fe18640378a55112e226445b4c398c8a18b453f861900de295444b8899031e284445bcfc915021a046c686a28fb7042415787da8c8b3ab48358a8100de295417b8645137a1e840c7895914220534084825b05de1d5a3d0cfc514ea19144de849700de295444b889902d2059c6fc803d01e229fc85182af0fca399471b8ffd142240946f981051cbd19160cc8e5a86db3a9c900430f89fe22dc3c7406f92b20db4508806f137a0c3c5408ffd0df23a9c03789bd0c8a29e40cd90ad14be0db450881091ae20a9c8e14645861e2a0432282f106da284403789bd021205347fe8f730df2381c53f874d1d4e1e0c6df8a690f42297c0718b5914e91e8624e80631b923ecc53a430f861e19161b68a11063a47040cd8a79012e29fc67c906086db0c340c6889711321912037c36d14d201bc53c8d030f422842037cd7d14ea0db4534806f14be0d4c27c843312b2065c66e9039013230e2037c0f7112e22640cb82c700dd35f68f2836d912e22646be836d1b5e29e21b6c5af09e20db26d7cd7d01f240c450885af14be225c44c84990a061e0c57f8a8109ea0db26beca7516f228440ce8a791b921e0c57f8e3d1501340e53c8e5500a629fa67cc2c105a629523e9c5330fa515be0c58df2837f06fc8a6856e986730cc6de83971b5d1a7e31c869e983734ec1cb8c1a982700a46094cf1812e014a61fc31901821aac26d84df082612240c44b6180e637aa527ce751189265608c8ff293273d1427f408d811e167c04681fc932318b416685e0931f380c33783410b5642420a1c197028526361558e5087af0f5c2f68398930f096c414497d80a62ad24b9c93d00a625824b2c0f72091255627a8b60928b054c43388651bd9021e0438153018506ae0d581ad04a5101608a8ec0879b168420283cc926324c48688f351a4524c667c8d03040a33c20ebc4a907e9050e08d82c71d723b2c23b81d680df12d409f814302da059c0378485149d234607b8ecb03be0a1a40ecd9d0cba365a40dc48b11a11d661bc80ab211118063008d7c8e4f1a040a984f7031e142c238847708f21a8c0458df288131d7473287dd08d21a6219ec2971cd102be186840880d302bc4c6829712ca01a472a899080d302bc4c6829712ca066c057898d00d2123c7264069815e01a44be833d00a6251219ec0af131a0a5c4b290ad12e6067449883110612264c4aa867b06023cf415687e11b421dcc2b68dd1131e186419e869481b703f418680da815f0a5c4b29127015e264c14b830f12c919160a981672216131e07e80da815f02bc263811b052e2594159819701ee3b2c81b830703ad131e49882971d4225921cfc67b029a0c0c39342978c8a30fc14b84c713250a5e40e881b0d020a5c4c88e73203d0a5e14b86810c8a25547338c3f131a126c27f87850f0e1d4c3b98ea7231a193c4a2861906321aac2f3898700d2054c7b7897d0d2624c41dd85ab0eb235da14bc64512aa30fc4c68647132246344a2864512aa191c4c882ab1cfa263c61f898d1cce126c27f87870ee6193c30c8635052e25cc24384770d02207440d83190d4e0e0c2f385df0d2a2654217839e9cfb1a0432289551cce30fc4c6881d103639f43238f5f1322126c27f87870ee63ea432746458c8a3f0c4c946459d3a1e0c17b8e67187e2bfc32289449d3b399c61f85011319399e61f898d09ca399a74dcdcf065939ee22e904a9b571a0480f8f9b1b56191c25790090bbe1a3433685be987f30fc4a284f91cf6264c5e1895500d225f402987af132139ee3408c3f128a13e4034897d00a63c9c4c84e77883e3e6a733c06912f930fe7338c3f12e5399e71f89911cce263c0c78f57095a45a44be89870a16264c85185c30fc61edc7954c3f80d238fc4c88ebf12aa063c733898f055618f476287c71cca428c4c9815309e2142c238847708f230fc6f94e679c7e26440c78fef12e6127c0a98ebf12aa18f427880691c9a42cc4be847108ee11e42588987118637cc49884eb06f20eec17880a5187e04341fe89930ec21d8c3a287e3224138fe2578de49bdf19ec7634de5831e39326d5c6810c8e477c73d868c9afb38fc343901e993f) (ReplayFast.packedGroup 6 0x2d92268c4d11c7a23ea268cc431116134447a88f908f2230c5e1886e89a3310c44584d111ee35bc47d90830f4a21bc27188f31a062a926b7cc4311160c44893868110de0bc4766814d21da23ca621cc43109a134447b8f6d10de04247b98eff11f5310e62188f51e523bfc47988fb09c63db468cd06f10dd310e159819b1d79134622a88f30a5200741648e5511ea36bc47d84d1111609d4842886f031a310a268c62d0d1e13446d788fb1caa23d422a88f31eda2d94437884d029a0c0c0848b589a2f192c689c4f70246464a681d05b031a21ba66ec4991e613326298839706c1330e0638c88931f0b24316898e95434074798445186f20d4c1dd8aa108a20ff2621c62d0cde0a241a04c399ade36041498d2096bb170c3d04af38cf6398a571c56d1b412ab623c88c3861a230a1b6c10d06d92a6e17d810d1ae244dc3754a818c561a3a3e8ced71d6a10942528fce86db018c25082a906da04da3e7c26105f6172c789474f855a4682136c68104d91bc61bc85c321fa3ef2331c0630ada3b143e787d10e9e1bc433145118c4e14423d6c64b05821eb233ac64b0b120b0433a469f8c720abc8e2869e94ff048c31d44ab81f23b64255818b02a63b8c7214a7992b2397253ac09719cd1eb625787ac94db2bfc7a645cb9cca1d742e185ca86170c2c0a144cd822e15ba0bbc5c3099a02ac0bb4a6b9dde1a72534c61d0c363e7252fc30d03092956091864b1f9920062508eb08c9302ac1bc81091f7235c20d5c0130032030c0d542ed815620040e682ec8aeb19242ba8674867f099c19f428983c20a223e9c0290fa5049e00a801d024e464a1dec0f707791d2e1a9874a946f344c68c82dd1a2d28460868d7093cf016c8cf49bd81c235da4c9c1cd0dd523be86b915a907f166489a47978ab215c48a68e088ef71dec2e441a38ab20e5c014853715f6068c2d8914e8c4700c431146078e7a1e5c30f436180620d820e0c0d7038115361b18031088e15320dfc559009e06fa0dec60703791e2e3c5879a8a9b441407644638b7e1a1462143a9998a335c1008cca86d30da41d48cc3040233521d4c21b040a32f21b4ccb71992083c66342e98a9a28dc4c2825b05d220fc22689e685d30ba457888eb15e6261412d854d146e13bc1b480ab15c645a4560856d05ea0534177844d11661d5c4f3872d08c611ac23684b1028d0da64c2825b0a9a41f451b42e991d6261412d854d146e0c7427c849b012e140c3c783a919ce1ccc4f3843305d20da453548eb930a096c2a68a3711d62bc424d82f5029a41f44599143014a1cc45718e930bb644fc6f08ac091d7261486d88eb13cd23b6033896491d7153451b840f233e2bc40318ed7158120fe04b819915e11ab603182af0ada0cbc396874d1d4e198e5568d708a9b09c44f3898509460c742a6818f15e20ea4281454d9fda29ac13889e7130a054c25182af05e6059c0708d771d4e1cb48a943a98f0e3a9c2a680e102020ea4575454d907e29ac3c38ea70e9a1dcc3c18e0715360abc356866315d6153456080631ae23edc173483f8f1e1ccc54d82f311651ab641f8a9a8cc7196433143a99536128c32c83a91aee28dc5358663856a198a2a6c1010f0e1dcc3c18e071536382c71586190a9a37441b98a6b0c6a11a4356883f9d1628da356c4a7087a1e0c3ae88f111da13dc0a98123062620fc7ad818915c602941fe83b91fb1198e54d8af50cc626f4535466395ea2a6c6e487871d4e1e146f384e3055e126c47888eb11da23bc48d866301c203f42c18993216e112c083810b0ace0d4401483970fa62b0439b86ad062601dc00f8e1d08ee0e22331c78f0e661e1c3b98af515360abc331863502463f32331c1231236054c3318619051e26140b58a1105e222ca508c03f11e223b481349bd9b921e1c7538773088a26140a9849b0c9e04347548613087635dc30c8ac10ace016c070828f02d63f943e581b505e2028c877807f031126e63258ee692b30bf43d4489983322d72266c6ff0fce1bec3b180ab0b8613323afc7df0dee19ec2338e4a83771d7c37b81ba912f3e2c03a803502c922060798f208dfb0bd415586fd20251e864408dc88dbb1b74399832f01a20a9c02d8dea8c8b138c2b0463789ee3fb48f446178316045c0608df28a231a0c30b444f8c66040422b8ecd20863d02203d0df13710f3603a8c2c864f105c1f7426f832a39320acc26f0a0104868049020815b02b486d8a79024228447948c3914e904860678c9f015b033c0568477024228440ac818f0a15056605680cf0c8e29fc0378a5514f226f415784a30d0218d423b8efb14ea37243c387730206198a090c06f14aa26f44ac80ad019e191c53f82af04b60bd417780e3864e38c474540cf9502033c50880e30242191453f412180de29540718c390c6e337453a40e381c6029453c80ad090e25640558a6d1bea29a431a805314fe37dc8d789bc81c702b431a8792819f02b424588971132054c0678a79031e37cc0b380fd01e24092067ca81015a18d40378a55019e29fc09082f70cf61a6c3f28e931b9244fc53a80e314bd048653484e50a021e0c7328a6912b2054c0568635091619ec34d82f1031202946be8510819f2a040378ef514a902b60378a5512b2096c0378a551a0629fc6c689bd055e113c53c849b0f4228440a98e690f061e143c3878f0eba)) (q (ReplayFast.packedGroup 6 0x159c33746ef8592190631685e08aff134406782c100c206140d888b50592380c316857f0c821784487464189a2149c29085eb0b8617a42178db68aff1344293801b0a4216ec0fe85e9121e170c6db8d9b1a960fa41068c7686af334465f8cce867f19ec1ab41b1918a06c442f42d5829a41920d8c91508aa242c6e487890f6e0b24701862d0d1e16ac33786790ace06c447886410dde21fc049910a836316ac2dd8eed123906160d881851c7a20da0d8c185019e36bc4624185819e20340d887ff031a0614164833e830b06c416a87ff061a06340c280a509a220a42e187a1078b115403442d58582208a0d8c1b105821c7c41141bb829a12741e241b180c21fe20c8c1b1187501860c88061037603dc0cb82d5003a14a41488275027e079c14341bb8376064222cc14d05222f0c55244199052243c58588788377065c40d84188323018416080cf09a20d2c45a880d0322219c08b8a4f0cf6190c1808b75115a12445d240e581ca3cf20c8c8b505fe2c2a030c4b70582033c268843f069a006c00a8191116a2034441811b12aa2d9468b8a4f22ee219c061867b167e06ec03088a483230b040c8830705e21344007801d0036005444a857f1009064616a82c109a2003c00e801b002a1d1c44a8805032229c45c68459113a221c430830305d9064626882c10e8e225440282d5001e149c00e801b0a420054056876710c22dac0c88117113a17a45b085c3086233923a3c2d5023626e222cc191067d06ee27283bb09d6053405581bb1ee211643a347679616100c18185c1196a227235bc00f003a006c00a8805161621822bfcb0b061a2182160cdf7019e0b0472a857e8cb322242c388f08aff38fc43342c1819e13441608e55108a20341a59141115a139c08483bb029a15fc3b386790cf6170480f88c48c830eec0a684eb09ce19a42bf86f71ffa20da2bfc1091ec50b0606782c11caa2032160c16f019e134400d801501860b0472a88a48583003c00a8ddd00ea0b040558e551142018c60343578dfe1f9c37d87630b860c0c48f84008583395442240cf819e0b0425783570afe3a3c41e457f9bee0b021abc2c10afe0d5c0678df7052212bc27881270c8e2f0c42f42c18582033c429857f06ae230c5a58dd28aff0b040678a511c7e214a233c4930e890d5e1608875019e436c41c42c189a20b041ab834b08ce45044388dc90f0639942bf88790c7e2d2c43f463f85ee22322bfc00f003a006c00a8f3f10fe3cf45b3886088cf0bd426883570a26119c73a81051c96381c3c187b91b920d2c5ba80688a270bd45694467829a0bd427c834b2282230c5524357819e0b0441c814d05ea0d2c8a08ad3109e217c5ac8f1502260c5441e42c19f1e033c268834b0686450452887eb10be213c33d82f70922138c6e490bf214a1e0c41e86410c7e399468b888d0d3a12cc42d85c510920c4c6cf835306ae212c28985bb0f4616cc6d140cf91ee0bdc33d888b09a219641a58343001e007400d80152282033c3f68871092e1adc43a8dc90f061e1c732874d1d4e1a7434d8f3d111a171c2e2863f10c221e4233886b11ea016c16082650afd1ade33d800f003a006c00a87af10c20aa41778e50819f23dc06787e70f1e3cf41a591411c7e32542818e3f0d6d033e39988f705ee033c45387ef11f722cc40847ef89a229543f748f586f223ea3f7c2f70cf60d2c8a08e3f192a140c3c18e650d3618fc34e85c50b8e223479e87870e9a0de432c83430fde23d447dccdd073614cc7cf48f580c62012453c8f7019e0d2c8a084d11c7e325427588f511a610d41bc85870d6f295444a4587821a414c79e40cf8d6e1ccc1a591411c7e325417b84b31a2e033c44a82a9114d033e17b867b09a236bc233909d1e7a2234067446789660d2c1a685870a060ecc3c1805b1cca1a6c2338635026e0a9c73548f7911636bc43f88fb1c7e24546e4878f0e6623dc459883691ef0bcc52a889c911713446d782f51d16381c37f87830fce115447b888b111a24546e4890a911b19ec2e1869c911736bc17a8e8b1c0e1e0c22a88f711163254281890f0c5a0ae42f0488b829a2a945e1888b11192a9648a890b21da227247bc2f502de13446d7831d0036005425788f7018620dc74780ab0636322a47bc4af09e23a2c37f87e702de04a433d8bc311ee3a3c09348fb8696450448548f5869623d247bc6350c96227417b869a91eb450447f48f3829a43b2454c3171e29222e6e4889488a3018c228486f86960d3c1f6484d85de39c2268c86f11f613446d788f689a321bc47d8c01154a2134268829b115121be552884d11ea21bc084888b1ee623da445c8f3095e23d44378bc31d1e222a47ac8f311ea38fc47b48f5954a213426888a911e6310c44582a9021a23d4251818f02a6397a621cebf11e523d647984d11152399457f886f0cf60bdc8518f3d0d3623dc4458635095e344a479c4d1115223d462188fb1a3223cc271856111ee41bc4378dc90f06399479e888b14ab0ae452a4d1989a222a462188fb05ee19ec552884d0696450447b8d0385de398a621cb711b5e23dc47a886f154a2134268840f115130065b8886e96fb10945be4b5380c63002552caa521b623d2552c4d111520d2c5ba88f3154a23ec27a8b710d0221bc359814b05ea43b4431888a954b0d2c5ba88f309c609c468c48c396a6) (ReplayFast.packedGroup 6 0x6c6067810716e2436c00a806109a2006c06181b081a33a2c37d86db0212053417a806301561d648cf8feb01a217c448b41b1801e005403a84f11bb20d3c21f868109c2052c0d887f91072216c0558bb3192d06c61bc834b094206c417a8e8b0df21dcc3a682bf105e20a415785ad0ada03841cc8661221e111c14b42bf80c647fa0d8c87d0ffe21e4031856d185d041e067806109a2003c1a7843f0036005408384f106c60f3486d807503622df434080a309c2052c2128409055e114415f87ff00c6096c04c8bfd1806182489242bf87761284278834f087e1a04270814b06f20d2c17a81851d1616b437b80e10ea6379c887833d09ce0d4c15f44258ff220e4719884a879b003c00a90db00ea2df403084d1079a436c1bc84f91096217442f83bb2146014c3f188390ec6063c6f283fd08f202946f943cd80c213441e68409055e1094228c8170c9221b2212c4f9084a014c3ff442586f20d2c0318185184e0d4c796887088130de4474882f030a21f21e6c4a100c213440c78fed1bca443423c8df3014a0f34474882f08a2240a1e6c4a106f213ac1e683fd09860eec32c43cd855e1d843b18ea70fc6428c41b8a1111390dc608b863686c7041c067806111b613e41b1886b00a62df4463436380c2236c0c78fed110e0bcc1b1831919b50d8e537867911be0bbc4c64107819e0184268810711b6234c12b886b16e2237c17b90a30fce1ccc47d425789360bd40a691431021041e083825709a20f3c06780610856126488087830eba3abc7328363014a20bc1b88b7112463cf47b5889a873b048c64e4363893244043c18e6521460d8c41b8b7114ea1ffa1b1c2650bb9095e2688107019e018400d801504ae23a440b842b1dea23ac5b8886d018602ac6494257819e16ec1328527003607f417781db9a6a357c0bac2051b31042e0808456820f076c47280611222127c26880cf1046041c085872b0e5a39943b990a3122a218c44a864f0c322bda085c4d110460184488810b04ae21d417a814d02ea454c37f82ab0fce225485188631229095e488839d05ee311444a82ab22a5042e05280ab099a21d2083c9110fe20d0c4298063233e21d4085872b0e5a041c7328ea7014a428c21d8915232e2252085c91110a60abc8a982f71e862452083c063055e127c1bc872b0e5a1d743b9874d1d4e0ff41cd8d71025e0f0c085810705ce0d8c018909483b7018448884d106f2033c1a583cf104610ac0ed825700c60e5c42983cd019209946b043cd89a20eec03089110696006c00a83fd191a1d8c06187e321460e7664f891484af13440308911079e10ac411800f002a0f341dd8379073a46e412b8874873b127c1a587610e9a0e6c1a98b7511fd095e08b83bb06f20ff4052856e83b7208c1dd849f06f21024212839d0e921d74732902f07fa46e485185c1014a21d448a8265063230b40ed8256884b208c02d806310a6014c43a818b12c91026411834b1b4a0d4c47f840900c62dd44294409869636941a988ff001e00546148b7500e90dc6488887d11b60bd41764251894e3d22067c80d019e09441b8868104a213d41a7843f09c213e445e80611182134400785210a3600542128945010e102405588a5192e37742c7442589ea0d3c21f84e109f215b44508ddd114a1026007801500a625121b8c0cf116a0944268834b081222b45ba88451b821e0c7038370881322d46e487831c0e1024422837185aa0dc2204c863193e220c43380ab16190dc65b8886684a3134445e80611182231433d85c31f7a1f94749825114ae22d2128c8bd09a2018446088c50b8619ec7de87e10e9a1f8c3b187b7058222843f28e3706e211ac128814d060602ac0bc425189a2018446088c50b8619ec7de87e10e9a1f8c3b187b705822284433818f1eae094445243718fba100445280ab1eae063c43342c1893e15b41bc8aa084a3466485688a0819f018446084d1019e231412882b906e222841a5800f00360054433818f1c9a2df40c984a5114a028c4228075168e02645a942519182231431c867b0696149c00d88b5093607f412888a106f20b0425e84e31fee22b42e08b7504ca211475491af1106219c1898be484a3126c31c867b06960d3c5c68e85108a22946df84e50f4a1e0c852888308120bc40e185c104ca0942160c67b214a13f417883010f06220c732826503863d1c34c42b986960d3416040cf819e0ae445a42c1895a109c83642b9801e005486d88451dae228403a8063057222942128c2c8573134476b88a106f2436c422818510ce06c67448de4830b053408491aa819f0184460849b019e13fc3c18e072102220c8098f4310cd033e2728f0b114901be25982d30b190186037864709ea061403082c1019e134478a902105e217040d888b510a63bfc847889510ea049c086814d09661d6446941b180de061406784d12042170434086471c7a1a947c7886680df0ae416481850afe01841a5806f2282380c31686ef109e16ac337885b1b92159c3c487b71dd901be15c82c909a206142bf80cf058201840d8849d0a061e0c3c48e6515fe1edc79e806f1c0618b437785ab0cde21e42b38eec80df1bbc7b6806f031a263a15cc57f00c2033c422849d030a134416081b10696450431688ad09c6372433e87830f0e219c732874d1e7a220c15c8d17096622840318cdd0e3f))))) (q (q (q (ReplayFast.packedGroup 6 0x12b486d88390c26041c21d41cd90521ffc0e6872b1cca428c5b8883685372dc448a41cd85e6224a0d3c261065d060612b80d1010e033c03084d1001e007400d8015093606040d384b5022e140c3c1878f0e6607341bf887910c21ffc14bc26105560cba0e6ce0705ea404c0e68804834f126c28187831c0e069c74590131079069e24d85030f1e1ccc77a8391034e0a6c157825105e60cbc13082e084a3003c00e801b002a0f020d3c3910f06399485181a704a20e620d3c7831cca428c1a1800f003a006c00a8297034e0f064308b711139069e15784e3086a1e1c75387830e2e126c275863d05e6043421d8d770ee239c40d3829507023df41e186c2873321c45b8890a86ff003c00e801b002a0bc41798f6f10c1060612b80d1010e033c268837f096a2e1424d85031dea1e3c48e883704c2060453b887e86ff034406784d11dea0dfc14b8a770ff10dfe068849b019e140c3c18e071dea0abc745825706fe0dc61b8887886ff034424d80cf0a061e3c399839906fe1ffa1ccc0d10936033c281878f0e662dc441b837f84c20b7e177833085373bd414b4257810e2e3426880cf01a2095c14d87f91dea29dc14b429b89a2033c04380d105be095c14d8123055e126c2f5839109d60d2c1a1834f0e3a3a145378ef50cf21fcc47583bb09ca44043c187850f0e1d743b98ea70626327405283ff07fa11ac234837f07020fe42c187090cce0dcc0a78151004a14c483f429b819e034414d8257019e034416f8ef506c73f0c43f425781a2033c12b80870572214c15783631bfe24521b1c08704ae0ae416f871d067b033c429882301a20abc268801b002a21d40cf80c301560ad463d42df81a2021c06784d1067a2e3416f411789ee045c7b7831923d10b7e15c889510a63acc275834b069e3a1447283bb021a0bcc31e805310ea2dc453789150cf2428c77b87df0fc21c647d3829511fe0b7c334433d81a2021c06784d1001e007400d80150936095c19e883d0a063bd43c1889d1c0e3a2c5b88860867b17ac1c882e185e60aac31e849b09d60d0c2818ef50f061e1c3c78e070e2e1dcc75387332026193c333832b0a620a5c086843b1aee069c14c8295004a156417082df0c4229a421a84e307821ca214bc83916e2217a12bcb8d010d041e02d8fd081a3018406780d11222021c12889031b921e3c399810712460bdc459882e820f018406780d112221344043825710ba09444818dc90f06381c745810684af094448184b504ae2e3448b418182a6045c7b7818b03020bc405286dc84af24446e487831cca18fc4918b8511360414083cb7110f9041617988f281a3033c03080871dae20bc48b8261095a134412889031bba3794474887d0776139c3824087819e0184268810701a2095c14b80871222236c24c8beb10ba140c3c18e071cca3a2c31f887d16e2248a043c25717d6033c08380d104ae041404342c190ea014c47241058936140c03082970f061e1c7038e650ee6428c160884910be0cf4082846d1d860a9c155863b10790cf67258b7110710b061578e8b11220d8c435429791ae245c487849f17d6216c77a8503123a1e0c7038e8b16e221e212bc0d1020e095c21480cf052e27240308dd909a213ac1a582c111ae243c48088e706f210d46e484e320560d4c6f487830f0e369432d865d0e9a1dc46bc839b02560b2c42d42c181a2041c12b80cf052e01842148dd91b662e9c2b688cb118e37243c487b71e5636cc293851b0bda16fc6da4257819e041c068829700c2376426885270a42095c46589010ada0cf42f482c112150cf626880cf01a2041c14b89c904ae2dc447f887105ea05348a1806884af033c08380d1052e134419e88d30732095c43543999b921e0c73290a306c72dc446f433d81a2033c08382971392018404384e309fe1e0c73290a306c60cf21b8cb7112390d8e6ec843116e2471c48e433d819e041c068829709a2021c4e484ff0f1e1ccc1a5834f08620fb42d5833d05ea224c20c433d90f21ba43ff408781a201840838dd9174e0cf45b884f50d0221d435984d1002a208c04384310156324219ec5270a42243c26889150bd20b062e18dbc852f01842688911122e240c6e487830f1e3994399863f052e248a15fcdc90f0e1d343c2875309c612641bc83bb06a60f5c6ef429796e20f4443e41b188622332068c107019e06c406882bf0582063c03084d111b6248c1bc863f0b861f843f18ea70ec610040528df31fda20bc14b8105113621741548d7085830afc0c7806109a23fb414b833d05ee428c2e187e10fc61d343b187b706c61fe4160884886c7170c157869f110e1f3c408433d91be20dc44e885f04c20bcc3564297831e0a5a15fc06111ae245c48e8639093e13441bc818f1fda20a405682ab1536216c14bc4b106e103460d88107019e018426880d110f2245c48e90a30fca38dc3e6882881a306c4067806109a2034446d892310fa0de431f85c30fc61d8c20080ab105d03460d880cf09a20344435887f2146170c3f087e30e9a1d8c3db82c10ffd03460678527020e14840d885e900c237642688297093e15b415f82af01a2476441b42bf8ada134400d801501860afc42f8bbd0ff10afe2b6819919d231f42e180ab106d0a5e46f90a30fc61f943b18e371be220420d8c0cf00c2436c0d888db10920abc5b891a710d5) (q (ReplayFast.packedGroup 6 0x86c67a45e999f6083c67745dd9262434411091948b9f020c70b85c98b4e1a422d6c2c91fc10e6627383988b1b06b42c1c5db00c2173a275c4eb0d8112ce101820118c10df625b85751c720df44c5415ba04a056a0a1c1431c990d5e3d885f485b30d5c16c84b305b632e2168c2d1222204fa2bfc47d15f1022e04581888adf048c18990268ab71dd47d2453f97ee1f5c3ad42e181c20b82285c537005a0d7a27ec1df07ca38640f083b489f714548bf44d180461af2267c0610ef217a2260c9f713e6124424b89fc86d7136c1b544bd8d0e1a2473f8e9e89670b64666424b84963472252c67b05ee0cac7298e7b0e6112665f885ef17e511b602790d688d70a4c056445984322e22229c21d17a911460d68441087e167c2a5852c88530a4c2ad86e6884b024c20c403b80763b42204c55f0811108638587031b8d0dbe1cb836e883313640b54409888210fc2a09068880f01240648064880300d421f844300fe23f21fcc3f916fe083c5b743f98442081c5cb43ed96a204b458c43d7969e04b458b43d188e243c21e6c55b22ba3a442e443c38e1e1b4c05843c187820f0c1e6821b040a313a1e6cc510402317a1e1c3c1043a080c10c8d3287830f041e18c4d041e31521e1c2250422348a1e0cc571a4e08346ad4191850a06421dfc461227e2af21dec43d09c10e662498eea85d30ba457a437f872e30aa1b8c60321c50dbe0148afa86c714fc39c4133894604ca0e2c06703890d8605589048033006c00c42c7858e0ef21a1c05b18250cf60c58994866f14ec1b0430b97f20182176c15f23090b8625185ac8033006483342b982020efa088c2610eae0cb422f81108537098445c832f098240ec398425788fe1382128c5e7187d073618c85e70182101a0a1c4771bad045e25688f881a31d843f086f0819f18f4086877081873a541428452810f44fc4ac878280c3018404380c3022e21f406889110286033c42e41438622248c6e087831cca3cf47b6889a81a3134403080c301a2245c043811710fa0c4449185c30a4e14842f4819d04de06542568dd911b60d2c007801519be33a41cb80751819045e03080c301a2245c268811712460c0c0bb882e81a3030c03084d1010e050c0e6885d01a224441288e3d1245094624e834b069e0c0c7fe8e070f0644044748e85105e0bb446d41cd8696067448881cd11363bfc4918b75120620bc27184910cf907360ce8911029a0d2c17f811316b22dd4481414381860184128887c81a3021c0cd80c300c213440e68ed7215e102446d40c38536095c0a180d1010e014c15c885311ca3c2c06142b9801e005415c819b215e01d4463884b181e205a061c0d10212021c12b829b02de149c00d8015122a19ec31c83031ffa1be437f87190fce1a842e08267018607f4129825503720c1c44a82ad12310a6e12b80d1010e025c66b8527003607f4662820104ce332a12bc2570286034404384d10536214c08488231ee60b5448a86f920d63bfc3b986191ba2225214dc14d14ae1e0c7038aff2026449c1788f53107a3bfc42f4257810e38f404380d1033601848568dd919d6050c26885270a4217a46768257123a15b446f42578c72170c8d7885a8287034404384d104ae0c1c0a1425784ae00742948275032e0d2c5ba816f058e0674468833705e2116435b889484af065c00e830b01ee3b2c76481df058e1852068c08701a2095c14d811710fe0d2c5ba8871033a21d42718495032e19ec31c84fb21490a6e0438e3d04ae0344043887f053620e4251800f003a006c00a8e0110ea140c3c18e651f5a3cf4178902910c10a6e133808684af0344128c087015f063405741cd810e06065568de481a3021c8f080d1039a060441c41cd81a221e40438061032e45e44358dd9086215b4671418189a2034443a8879022e21fc33d85c31f7a05fe3f281719d26370208bce3d010d03465b88087058a3db403084f701a247a40c6811702fe46f208bc18d14bd0346043818d2205033e5bc80878302095c0688087019e134408b81cd04a205bc05581710dfe1f9c851829b067a0dbc48a429b815605c437f87e72146053417a84eb06960d34256829b03320b8448e885b0ca6128c8cf81090b5a016c07083af221e108448088e7086a139c1dd84cf0cf23f72170c26100a611346ee884a85373d5c02988e704c2436c226884a84a3073408b825701a2021c0678251095a0a6c7f6887904c2142c43f91a1055e3ae441c429b84a2073408b825701a2033c0c7819910f220e413082af23420d8a128c1cd022e060412b80d1019e243c43a82611fda062c42982af23420a6a0e6c1170302034404380cf039a208c75f87fe839b0d2c1a68053104612b440b8f57084206641d789e70ff1045e0c0825701a2021c06784d1022e073402988231bba205a0e6c34b069a02ac0b886f90dfe1dcc3f390a30f7a02b4487891d0c7a0aac25690db10b61a04251919f0d1e016c30c8f330765045e0c0825701a2021c0678061001e007400d8015039a02b44308895095a045c402883d04c20abc8d08250839b060412b80d1010e033c03082ab039a21e44878153095a063c08b885b0946043472f8e6521460dc20e6c061019e021c06882570302073417982ab09a21f3c0d3872d0ee63a9c170829b095a063c08b8a6f16e2217c5e284a313790b861a5834d10ea) (ReplayFast.packedGroup 6 0x1ba2c0c99f00a62612037ce3d0bee3fa439185810eee2f0c4dd91af0c6a365403784328eef244c48a84848b031c8c43a88731486283c18081471b2a1604219472399ae1c8c3b38b1317860c0c3b1476799e22bc46e189e08e4726a452086e71fd2283a373c2ad058a35d22fbd0db0bee109c37384b70e4647c46c48e8f06351c8e3738a1f14860bdc6c4831b0236192c39146e799ae1d9c3738cf1152a2bc43bb86b68dcf2ac43738b0e8eef2a54576826112fd1d9e50f8a3f1486290477889468e472f7c6ca84330e4610ba2fbd0db1696109c3408bdf17c61a4434786190a8e16fc8038e1f0d4e448c17885f719ae057c630876715de02644cb476799e22a545768a6704ba1bf22fbca1f147e2904507825d089e17dc24a8a3a8ec736241838a7a85ff299c17f826f855a09ba3b0cd8f0ebf26944d3835313451d6e195832d04c2252c15789248eb31d6418182f5156d1d6651082f7148d1d3e4c1835312f11d360cd8cd68e8f067c66b473993c226a4394c05313f90cce34985a70bb909be6ba814786663622068c6390b8603441bc826e81a318e4276856d01a20de40a3408b89ee022a378c63d0556199a184c2ab06110e861d0858e8baf15b42eb464f8c7a0aac6bf45f785563d4432745d78b8617dc3d8875d1cca1bc22e8cfc30159142e1958dfd06e50f561ea850a8033004400c45cd8ba217342eb80610a591c2681085cd0ba227c40308e3883af18ac0eb402f805e1e2a242c2cd1ccd10162428404819f128c067470586061d7a381c0c7180d1bee0528f828ddf0c640e446ed8cf6080c17546e981c23a32373cb131482265c25ec2610d6d0e0e1a6834f0565072625e8382824b04940e482a08dbb0c6c7dd8d888d130bec34446c38e66223a360d0e1202e1402206c40d00c11af620f89888d6f0bf453646b3879210b2356c2f71125065615481948b97170c2e583568d43105c7c3468d845e34d2245c353145d0c8e340912d0d221a3c2db91a31c8909466c483231ae907c615487c51aed01c603881f0830f0c640c3811d00c2056a0c3c31904a2030424581868cdb12cc6af46298cda18a4346469f8bce018473f466f85f2044c3ab466385521bb46bb464985f60db2312c1f122f607d2262c7b30be9033637d86db0199130e774842e897f136c347445f85fe39e2184c49b06110efe57f87830a06117c22e8f0c86c3242c483801e82b3097c0ac42b388260182151c423153d0a6e159862d1e360a6a0cac2fb093a0cac1df8ec681b70d840ca8a33031a036a14dc2b30c9618b4337833903b20a8a06dc1951466054c47188e121d6036c0b44195897e065c25f84c314ca0a6c575819515ca2fec574849b15fe3922261c29b17862baa25fc29b15d60c0c0ca8ae513be043c57488e311c20b1473343bf897e373a14dc3bf14660a6c71e8a92884f065c66b43bf86220d8654982ef077d0c262818e6f034d0b5e0c7850c84df13142614195832a28cc1b08a9305ae277c2138aeb1b86395457441958d420b5c4ef842715d6128c31c819504de2b9c76b8069157a018c0c08a930d3e29947d182fb1536159c1b6837904b2423456f419585ae277c15782ad152629940ca830884df01a42138aeb0c720b5c4ef8663157a12b41378a930d3e09843a78a6485af067454982d7032628ca213c42721b6277a213c8e311c2109c85486251dfe28cc5748a6503de413a213ca9305ae1c9c51943bf80d20efc57582d71466327c4ef842715ca3e3c7a18ae915ce0abc52b860184c23c7a213c2d714660efc3a18aea881f062c66b43bf85ae28cc47188e105ee19ec2138adf081e299434f8ae51dea2ba41df818b13be127428187830ce2172c57343bf8cf6103c1df8a64884f19ec16b8a33081e15ec532440f85ae28cc4c68ec715d229444ef43bf85ae3fb451942d786c22b9414d8aeb05fa0b5c57382ef029a044403442d785ae29941b08ae505362bac47188e10ce22ba4207809713be3ae425a8aff0f060efa16bc36115ca0a6c5758e570f06420c574814913be44fc55e82d71b9a18b4713436191c623843568ae706c22ba425790db0c922bac3238f9b00d2180474084268c93436c4ef86ad15ce0d84574869f1f363b5c532841f157a0aa4034864915bd0d863568ae70d662bac1b0908114c91ab635b8ae90d7a1ab44ef46bd8d6e2ba43598aeb06c23be453246b78d6e2bac14dc06905363f0c53246b78d3e299417e8e570e5637dc4ef80690552069a1b0c06905370a6c4ef836115d2103c3568ae686c30a6c4ef82a905f21adc573842706c22b92213c9df1bf62b7c3248abd084e3e6a35bc29b13be0aa4089826120790a6e86d8ae505362d2c5744361a04227c42e0836115bd0a6e17c88e311c20aac14d804d15cd1ace6e189df00d23be4532825b0556211a356c0690d4b0984226440f855e042474586f91d4e103c5728ed7157a35c4034469f80d23afc519825b0d3d1a8671f8ae88d3f1ebc57487db1df2277a344ce6105523d3a261c4c31fed1a1e8588ff48cd3084469a466180961564873465988ea11dc2b2463b9682354a2f9c4b31abe17cc62c46378bf6094a259c4b31a6a086462946218c4218dc1038213196d18de6568201195518866578cbd03fe331a2f4ceab0bd21ddc6af45e9a186080467e440b869a0d3c20580608bbb24c42ee85e90402))) (q (q (ReplayFast.packedGroup 6 0xe7e30285fd1b2e09046cd439b98c209446af821d1b3244bc89d84b285ff09446af8c611846014427c82bd1b2a10cc30285fd0bd6365c6cd82ff0483032c1018d3500460e5c29991610cc21e7c68e86c71602090464442ff9b1e386c89742bd98c209446af821d1b310946132805109f210cc6ca417d82da0a14756816880f701ec03c817c830b15247fc417d8d1a32220bdc2231a09051e09680ec815f085c6af40a784623a8a038c391085501be01a816a80a301bc053806f00a2051c18980af0af6048c0a98189016a01c41328d5f056a0942038ca9512ce365421582650386162c04c8c61014600fc0384147828e01bc028817d02f606144ab89991bde24ca0c2c2651abe096c0bdc2651abe02bc5598a5312ce0c040c28d8902f632220c2c0c919ae063455988b1116a294c4e58f3d0fc23a9c21d82fe82fb103c037417b82fa335a0a3c06f1e8601460378051014f063c66b4051828e01bc05381cd00a22abc58882f71b120c4c588867b155e02b40c28e5080a336540e680a717be10cc1c880c1099a15ec02882bd171e335c1cd839f1b1205ec7ad863507b219ec763869b12ae1b0c3f343d99b1229f44cc82a904c235d46af866b047612fc774439f85ee0f621cdc85310a2121215ec0a7039a10cc1c8838500a20304266857b02a60af41cf8eb307363bdc1ecc2f314f90e7e53d8def16250e6e15e8eb306561cb4753872b0e2e42e4285861917be3bdc53e810d02660a5434a80e104d61e5489c828c857b27f44ff8eb31ded014606084cd0af632241fb8bdd17c222c445a8a5313962acc79e8643060204343f087730e32113c55384970e8a014415e82ff890a2ac215ec10d055a184c48c85690d71061615582a9161e29444fd4147885e3652053c18d19ad01be03780a7030a0bfc3d6818505fe0af41cd814721b6109c17a87610992267c8c08109029a3c443dc87050cf60e7c8d786ff054e096439282eb04d618d43f381f9024a2d24376869d038611e463085c10a0e094c20f9158828f1eb476b90db0ef204243ab8147083e36521cdced721b60e6c3d690db07b2109e132825b1abd0f66492894b1c2625321cdc9a1127a286450b8063184602647d88c6085ff0af436e85810d4d0af615e8184828f2a644b58a8f028e2a8a15ecdfb04df176413281ab1bf6018402641858e8e09bc25b8f3f0cea0612137c74704de061408d82ff23e20e6c15e814d07b21adc382867b073e2bfc12c872504d61cac175832b03f20a9c0e18b490c6a1e4c05280c904a6365461185db00e610aa1eccaf100a62c4a17fc26f143e290c520894705ee3eb40fbc1f70fcd09be137839b029a420415e82ff04b619ba17fca6700a629ea15eca9500a62ac2137c87310ea01320c2c6dd0b02287a0a3c3790309029e17f806f04de0af41338cd7032e029c72a91c9028e16242f0861907b21ddc57f8bc30dd61da45338a5d12ae26ec1cc84a100c60424539813109521a1c37443d99cd618d43bb8bc3235e26ea15ece5510ea21cc5218e83057a051c1808a0e84df1d3417f826f029a335c0cb876716260c0c33d83d90ec509be17f8a431482335c0cb89a91fd2283c180826e85ff01bc41d874d00de109c2e887230aae0bfc22f8a7a85ff014c17f45d1884e26a452085570dce283a1cdc99702ef014c4bf406f8bee01bc3a38177073636bc2e8439b873636bc3d78581863619446c4439b873616042e8c7af0db9160625786810c8e40848928629200d0e6e1cd87af0d4d0e6e43288671b5505de2fb806f0e8e174436d817707361d642c08b151336096c35b45818f7a160412e86b68eb30e6c3b08a01097a28121cdc05305d218e41cd8109055e46a21cdc761097a278a0bbc7790f6204243ab8a99157225ac57f83031e1a1d24375817708ba11a45518e99151e018c400839b01c20d4c6ab8aaa8eaf014c4db46db8eae1b6c3ac8a4713562bcc52246db8f66252c4d68a3514920bdc130867b0eb629ac39785c301321b6c51c80d31d32018c51747b38dba1ecc15782b51ae91ece4d782f7214638bc3ad448b946a122c51e47579342288450c8a250cf624f412f8a211446357c3ab8d9b0b86286c74c8a170ada018c6cb87a183d6308a3abc5c11f7a1f8c3db91908d4f289418d8a07060236222e8c5f700de1d1c35387a102121ecc2e882f5099205343ab825d133517463de8f11055217423dec10904c21ee617a814d0ead1ece2fb806f0f421d1c3538cd70f621ecc4b58cf112c11ece340869120d6151c30c8fc30f661ee412f8d5e8f73230445f81c9047608e46eb8c89090e193405583c915451ece678904f14991ec64be8a968f431d1c3538cd70ec21de47e187a104c2278c0298a008f431e844df87a3829a19ba3d0ccf10dfa26d23bcc9c500a6273a3b0c93700a624b2353d06b0c321d843d08fc30f461a9c056877914891e8e4a5893b0ef30abc179863d0a151a9e66b87a10d021a4483585470c322f7c5f190071bae1a9c31a82f10eb61cb43b98373146a21ec43e87790c991e8683586191446288450c893d0f423a6450d83bb1f86281c6e887c90ea6113c50e84e723e91e865108a2304da445450b478b927e252c2b689488ec31a04348906b0a8e2f7c5f189a50ec224942df87798132387c0af8c608ec3443485691dd0ec11ca639588928e471ca44f0406f8e9a) (ReplayFast.packedGroup 6 0xcc01d802f1a0a00ac644822f00c900ae682804f1b2e012468e85350066366c017805118c200ac0d040499a0a00cc017804900c9013e6828033005e013c032cd3504120144630404f805e00ec68281d91a3a366c1e7822f1912013c630807b005602bc06287a0809f385c019cd9b007600bc6cc804f006634d410581468067077c6cc8d05044631841158d1d045e322429c80330162363a019c0330341013e6cd8d99007600bc1e7806500e234d41088c6103c2365c29780b1009d01c66118d99007600bc1e7822b1a3a02746cb852f009e02c4630802300e232240628079015d02760f0803a80cb308c6828065013a3472058c3e71b2902766cd8d99041634d4013853900e206846444071845e00ea032cd991a0a082c0248d34809f308c0328d8e809308ac01dcd95009200ec6af802f079e0f941f48d8f18c200b402784b303ce365c0e98d1d00e2366c1238c8900f2031c04e915680e300ec027804903a6347401783e918c20f946c7802d1abe0f3c0388c8900f2031c057d15d013b1ac404e4071809200bc1f48d5f078612ca027c049005e0fa489740499b32357c05780b28077357c611804f00e236542a581a9005e0f3c1f283e91b1e318425980290196167c01d8d9b0bfa091c644804900f2027436786cb0b521b443e98d970abe02c41fb8245099d00ee01783e918c2032c1f28d8f00520f3c01d8d9703aa34748b2870b0d9a027403b83de80e3357c6cc80710167087463040719b32013c6af81db1b2a020c01783e700e23d946cd40719b1e14dc611802f079e01c46cb8065987a1f4c80a806480e3164c2f78537005e0f3c0ea8d1d22ca1c2c3c085b2809f00bc027912f00a30fa46ca404b9d9a1f2a01dc5f1048100be028803b005e012c03880b3028f077c68240b39b2a01c40258035014601fc64480851ffe34d427c8bdf17c618240598147085e365c8988ee91b1e08dc0198d1d0ab2108470440718096068c0f38d9703a634742a5803509f22f7c5f18fff014634d403f8463191217ac8ab87110efe36540f38d970a96451c0bd8d8f1b3614cc2cb879707ee01c20d1c04b006a02e67ff85e880972f7c5f1804b017200fc2a58d95028f182423180a2817336546118d05009609642d584f90c1210cc2178391070a02e469a81a31b2e14d40a385c106e220fc64491311b1e0ecc24782371a3a1e5c1b785f5226644020a3cc230346365c0a38547226236743478d8f09b63ba403f80a3007a329c29e87071991051e5ef8be3028e16fa0d1cbdf17c606f40a3ce1f02be335a025c4f90096051a0bdc5fd200d012e2a5803f0352357c5ef8be31ffe2e840518d3500fe118c644804b02f6183c2cc85d50ab505ee01f8fff014601fc0ea86368097308c06485eb0bfa18146cd8d9700960e440bd817d1b1d05ee0148533080e43948b0404b9846386c2158d8f187a0fdc014853300961eac2cb41479c2e17a2017c03b005e051c0ef8d051b3200d47ff8ea28167182c1d58432809f36646af82171a0900be01d8051005e051c61184f91b32013c1c881e11b2e14bc01f8fff014634d403f8c890092074468e85590f2e38242f581a30e1e1c446c786d30efa15cc6ca803f0146055c03b84f9085e0fdc2d180b3012e059a027ce1b1b1e07846cb852f007e3ffc69a85951b2a10cc21585eb0c06013c1fb8d9b0f3215543bd4147807602be2e781da805f366401d80511a0a02bc6cc8d05041634d41188d9b0a72308c27c8147072236547ff803d0082329c6c7817b1b2e00bc032417b9ffe01046c783910462366c305842f07ee164c117822b191234741e6915d06c61c2a0a3cd990a7213e46ca8fff086600f40208ca71b1e00bc02740658bda457a027c5eb0c16180c6cb8d9b072e457a01dc04f00ca363c0a3817b1f4e00ea0bdc0651b1e013c0bd817d9f4e1f2a0bdc0651b1e051c027912f18c215241c88d051846082441f8d351b36167c1178e15037a32242f58d970a6a155458090e50ae1051e0328d8f009e051c1d28d94828f36646308147043a357a0a3c04f00ca363c630817b0f96129c611802303a207748b18101028e34746ba827b194e1b840e08d6c828f111415c81011aea051c6534065809e0e44630806502fa06a401c82351abe08746cc8d950756365c299866d227601ac0e981e3083a17f468e8d7500c2366c706916104f21e646b6870d085108d60be81df00c905f68978c61009e01940bd8d991a0a014427c82091a6a365430483a3085e02e611880b907bd01961a8804f18c2308c0be8d5f225e08746cc866d227617ac1cf859f0a9606a41d885770bf6102c2ad404b8f3a1b148b08065080e366c025824b191105f66118c61005a013c02884f917be2f8c12882bd0a9620fc1cd86090b7e05f42cd859d1c3e1a3c217815d050209ec7748ca7046a35d46b68d1d025a070437080e687370d4417fc1e107610af61288c2318c2013c1c88d990a6e0f5439f87410f3e1b241088d35045634740f08d970ab22c042b88c890bda091c6cd42519846318402783911a0a05ec6cc8d950c12082469a822f1c2a08ac64485411a3a03142688d96809f0bfc128805109f20af41cd83d90cda079c0e98d971a3a103c6308d9508560fdc0278c89078702241ef404f80f2455c02783c2881f167c6af8c61018e365464485fd048615721ecc251225d)) (q (ReplayFast.packedGroup 6 0x99c2f941a384c60f020c8c0a9122e243c77a891c828f10a463c406580ca006c00780a3002a00745f485270a36051c2df840b0be5051e772818b031a041400a801d0036003c5f481d903221a52082c153031e05a2032c06100ca105c16b406580c2054c14d834b00c2429c0328147020a024c2d9853882970bbc0154147a1420182082c03b064e442c01582ef0b5900ee34080611c7a0d2c007801d0036005408290a717d2019401d8ccb00c213cc1a7843f006617ca01dc0610a56179c0a3803a820b068c5b8824b1c7a003c294801d0a56006c28d8015020a052c2e683831ef62fa405182390be504160548061120621f4460810513f2226a0a5c1a316e2092c71e8061001e007400d801502961ffc43388790a021e3c399829713f221820a5c1a316e2092c24d80db0d020184279843f069e13840a5852b0bce00ec7bd80a505e22d1427f424b81520b0448841a38d020184293851b1bf61a442df80610a5214ac1a6851b0d3e1a82054c99100c2149c1a6851b1c0616fc0d183e920c6092c11e80a900ca35920d1c5270a36380c2df8327069e0d2c1f78061082a36bc3168455015201942c482cd0b5a068c18780690ff220dc271849705ee17461778e9a861f1744427885f09c62c1418745d1992a174448e890109c60c3e17b82ef061d068e17781a28ba316ac28187890f6e1c7c2fc45ad80c222b445a88c509c641bc43380e50af6220a29cc02b05de203442288b5114214e46e041a3801e005403a806500c2214c411891511a619240d188950a0f15ec0cf440b8c1217fc205429b831a34ba054c061069e0d340548ba104c6380c1f482c9218e0ce2054c5d1002a007400d800f17d214a4164862d0b5a02a413a82890be502a631680a905923c6c2d6864b05360cd43ec85068ba305a43168eac8a0f006c283458980c213cc5b28529003a1742193c06106960d3c193406580ca097c12e880c83b716240ed8d29041e35a22e8c275059e03dc316828a8b67003c00e852b0a121332280c0db0a0116a62ed840a8b4718046e0429785e60a5a2d0cb9102d9165e3408a80830f00f40c34037856a048c1899027038606d401b81f28b2b122415041d7869644c40eb43ed86060fb47d645938e561cc43ae8e9322a116260ed8201043635222c3ceb70b0e343c1078cf68b0f081c1108d48825b32ec64d812d181116062c082130e011606656821b196515fe1128d688abb157450045778a1a118e856842c81ff3aec89540cb81fe3962064c9c708c603240658c368ad301ac80545378c7a1e1c843853681b7139427180da82ef05dc4a340ff81f203fc2b44571820205b22b4c1411bd9157600289e2871b24ec0298952838b186432f40bf8a76068201dc51b007500e605f81c4806f00e401b828e86b70d6c30e89d4838b0e340e24559835e3cba08ec30d0239155e2f485cf225d15562b686f28a930b34147454198e6317432e8c788a7b20746ba4539a23a39ca29bc7870ee60ab4801861287b30bdc1ec43ab855a0eaa159c443056506161f5818487e310fc1f8452f89ee15fa285c4e50d8113f627e87ca8a13030403090248a0f43341ef821483e312740f844d18af6258a267cea70e323a4c14a84b3a1fe2e6c21d43a382460e8a254c5830c190e7e0918635073d059607e8164894f0abc14e416581420592249c3171edd0cae17982ab0655123e12d86fc88cf04ac32d874481c70c5c1ce402f85ea038a012c025005d0e16249838488c71c0c602445f89de044c31e8e05202510ce12e87da885332640638d6a879b3eec1e6442782460e7a038c5e700e10b5616a86d51c750bae33d82ea8843179487b43a584ba0e92003c153000e005444b400782a6225c12080070026015405344139d7e253a207c4ed0b0d10364e682ad01590fde4b9896a87db19ec76a43cd879a45d452c433f87b225b20bcc14d067e05e21ecc30312790f3618183cc87870f0c4d6415b893e2b8a08ec11d02b50f5621a8466879b0c0450343c3860628121d5c63d1c810ca617c8328874b096c4c043a39cca0c4c34d86351fa50a7617b829c873f0c4c7e9437185ee0dc21cdc1090f710e16273874a86e33bbc8514363a1463b841b942bd831e3e3428442b98ec2249212ac4471511036606c88cc839f073c18d825485670554270425182a60c6a125c34d069e1032120c011213108de8e88168846b01fc7eb41d983b205b20a2c47f0289088e7af8dd68423027c727902283b305ac0a9819e8347018c605414784723dea073c3ed178100ee294834f0d3e00ea058c0b11b2502ce5e8803319a502c6698820b1a0102be0af85a10139029e7c88df2813b1dbc0194079a21a058c371402380f2008a038c6a108ea446a032c9871179014615c87ca809f1094595404988ea104a01dc34d056500ce0af84e0805f04b4073402b806600bc028802f079e00ec015804903be308c0f08d97046e019468e40499b2a3414019802f07d231840249116806700bc01d802b1b3200cc6cb8071009e318203dc22318c101c60538d0500e2077c6114071846e34746ca83cf07ce01961b78d8e806700ac019803a809f08c43344049807608c401540339b3207840538d04805700ec01783cf006600ac0ef8c230092365c0278d1d06de363c028c3e51b29008e01180c5015d013e01d81d10055012601d81e10057) (ReplayFast.packedGroup 6 0x85c5b98b7f04362dda10bc217042608845d8421797aa085c5d1420b87f22e645ea820b16ed0cae02982e885af25341bd899e80df3e2c0378074859f03f4078801e84d703c407e8060849b15e40e542498af21ad20a2c471028900de2af8036848718b42a44209878e03ca0fdc25b04ba25220fbc68106323a1c2808f7b0b7a14ba0b2c0df003d047659d8219176d03962bc856281bb14cc1cb866081ab34f463682091a0d017e72389d4800f017c4d5800714061a0406a8727020a1a441f482d681ab00140038a0300be26ac18889cd01aa3e3c49a8a0104b6126c281878f0e660cc419582a714fe02b206ac05f1356001c501831105de273202fc857000e280c02f83c120d5017e0038a0300be36bc50089cd0d02448c05682ef091e24d202fc0071c7a280a003c00713562f0c57f80ad0f060b3c0fb8dc90f5e001202ec0fd01420762003c11d139a19ec17b800713c60174272846101ca1e0c056875d1cca048c34d84690af60c4c4f686fb193901760028ebf015a1a5c0028135031e04744e682f71e7a1f9c3999153055637e450040078d2e04744e6885710b221540b28005026a063c03281051eae0d8401e809f13b2001c177825b014e090c11c8d23183e07ec02e805f0a12092412680d501ba28dc4778d5c82cb09ac49a811d139a0bdc1aa8dc8823b05941ae8367070a02b4500811d210626aa1c2c3671eda07dc4d5436790ae12121aec857090a059427c831d0ab9047642b811c83ef0b3c0fb89cd22ce05920fbc93514021aec17e81f6859f1a5c00a826b889e27d200ac01504d50a1e8b3806884d7436c0158005089e09c41778ab71552459c51040459f7e3c8431591410d1e1a54022868507ca0d9c82e41738c564504898853e825718e40954135800a05cc09a41af835e06a407b82cf050d05ce4ce8e3f12922f0c3d780ac826b0594002899d133605cc8a58969133a428c3f087730c7224d46f183730a6225a44ce90a30fca38dc49a8e8b1292019407082af09461f8438c8ea70fbe379c17b8fc500d209ac4c084e71382112c1ae8ebf015a0eac0868661026909ae4b4899d21461f9471b89351d16252403280f11dca00f4412809f0aed05ce002818f033225246e1893482570d4c2738435070a1d943a887551dbe1db409589c082cb4784002413986c243aa002c90d0ade04e4576831d000a121458741398ade04e448681971d9627440338210827315bc4868139023b054c0c68165023904e62b782c513f628fc084814d0b0215bc19c82f102e61be43b98ea70e3204e418380ac827316042b7833905e227ec2278b03092e24342428b0f087604cc1d582ad0c7a016c07081b9052a07d4135856702720a2a2c0c2630add15de28480a68adf052c557455b84b60bbc3dc42118142084200ac19700290b7e12d82de81df03d407785088a870bbc35b453985de285a0ffcb990a7208040ff8b768a732e8c1038b7286670ccc04185dc8a5b01941e6451b9dae146a295cc23183a08346024529980a31b4625836f18e5149e1ef85c88a432c2458a91671489146e6ee85be87db05341f6450f8b0233546578217198d00de2d2829a801f003c01b40cb801e032a286c00f1b0502f600780bc823b003c08e4223801e088a108c00f0421029e00780a68a03003c3774323801e0c8a1bec00f06f9131e007855a897b003c2b744b9801e409a0e4c00f039112ce0078e6c890b003c242443f801e1dd2214c00f1f21107e00788aa882b003c4404405801e1012205c00f0ce10fd6007871a84e7003c13943ef801e228a1e0c00f23450e0e0078542809b003c0264361801e131a1a7c00f0a1d0d360078fd88697003c2c24121801e0482193c00f1e950c3e0078e4e81e7003c079430b801e1932168c00f0ba50b1e0078e0c8583003c6f642bb801e375214dc00f0a59007e007801e852f0a9c12c91da84972ea47ac8b4e80f701ec6828c47044a343a03dc24b00f63662125c221043e31d2024c8f9033601242bb41a38c02140a0c8c1ad03524332093c19b0a19033605580cd20c902a60c78105030e01960c790e880c3003c0d690928077003c34a862f095e0fd200ec10d055a12ca00ac00f1cb603dc163815702aa0b42007c00f069618cc085400f80c2003c00a841f0b51005600a800f09f2049c01d80a900c2007449188c5106e2474029826111e2113420b889910bd007600a800f09f2049c0548061003a230431c8053235e229442284171131007600a800f003a13e40548061105e1aec02987e5102e38dc20b8e8b11321fe200ec01500372bfc39590f2802b049c032803b015221f4433887f21460bdc3f3873311661ffa007c12700ca00ec054800f10fa219c438887f0c8a21d2007c1270076003c00e801b002a064448a88c506c22d7c41b4191824e064445691671169064601d80610696068c85381910a26208c17784bc8347019412580db20dd049e032803b01520184279834b001e14a400e801b0a42146c00a8be90346429c14b830b10de10542c7829b032e049a14dc015003a006c0078be904c60da214bc29700c20d3c00a801d0036003c5f481a3069a0fa48639126852f019401d8015003a006c0078be903460d2c03090a7015213cc1a785290a42146c19383ef082a163c4e8812780ea12e415d8657024d068e00785270036146c05181a30b7e)))) (q (q (q (ReplayFast.packedGroup 6 0x19fc1d4400388f611c4001827b0062013c1d9807d083202bc0f08b9905ba2e7203ec04f08e211ec1d9803103c22e8a027c003009e077c2a7802d035211ec23e847103ce074c1d6817b0aca11445cc80cd0802094a027c03103be2e8c5d88205044a02bc5914031800609ec0278203173209240d48401034a08040f381d316a22f3c5e98bbb16862e24018834501ae01f423691568493080c5cc82590199080e26c80af02d5031e0bd8564809f1094016847b08e20ecc1d780c7015e013c0a2821b166d0516302913a818f11c423d83af0766109412c81a9018e2cac1028409046a22da001c145000610640578b99176a08045ed414588f611c4076c1e101d7077c1d94003872205141258b4f17520cdc01887370e7a1c343728b4f01da03ac00180d7173a09dc5cf83d703ce074c5d79155170d051620c80af173205141008bce828b10641c8814516a20cdc01887410d922f44057803f005a0e441028ff10a9605ec5a1840704a6074c58c4145883202bc063c201173102be33f802d89b200b40b580af09ae0fa43484077828a2f545d180e717b217bc003402d850a135c349827904fe0a1405781a9088211ec23883e9005a0ecc1a582890b3e03345cc402d88fa0a1413f8e27015e0fa413c8043079e0e440d4844303ce074c03581df003e01dc0668b9904d607040638ba9176a2e7c5ce8baf0a7600b4308865d0c0e0d7a063c219179e2f6c5a1853b018e1cea0e0c47d08fe0a8459c8b3316522c8c5938b21166a2c6c29d82930cba06fc12f895a819b03345958201164503361068203174502be23d8471075e079c1d6404984c644ba004c263015e167c0d68049058a442c8ed8e3d046e065c0e0854b22760ce418383df002200241638101098e190407082850a3e15e42c682490c1e016c120841d019a09a62a0853d043218ea066c4c1019a036c27f87871d4e07fc4d68a05126e19f44f741ffa16a04c2066c9fd14822bbc57e8997029a026406641c1809244ba072d1ed02d6136404640af84c601242f9402583821b8401240758a7a150410f8cff1a2219746864049858a418403a80490ab213ec34783270a960c1c07f4075809201d4147816304d101d6024868f0d0600fc0518269002e058c1458f0904e901262a3868b00920d048ed8197031a057c58f800d1c2e07fc2da83310bfa17ec16880af08e61204592803f0096131c1d6807501c90b4600684410b0502be19885470d1601241a0800d015e189c16843318092385c1a0818d02be00342a3868b23b607fc19883351f8e00fc2f443358b6a151c241848121f2131a198c47d08f6110487c84b283ff2c7c80385bf070a0cc48ac8ff109e600fc0ff84e086630e142618d9504cf099c70f8bad04022e52133cb9904022eaa024c049066a449a074c65501d21592024c5470092099c2df40498726059c26e84d9165a0cec70b8547107e1a2c2da8fc704720cc402484c3078d0e4e142803d165a385c3458fc707262f7a1eac101184218cc3e081d8878f3304669820719610cc6021803f02d9088623f847b08860cc202cc47508f20162058c0b1078e083c1108cf2878f35041038d0887272e641038b5486fb08441be438d86c201921c2c59d1dba12fa1bec2c102d10db60cd82c504d1002e00b800b01450d8e01a803d027d0b0e6af857f18b10a56161836280df1a3c0378694803b0434197864f0e561cb439887170ee63a9c74982950cce14c400e436785f60cbc39587311cca3a4c8658e6086c712dc1be85750a2e14941c6430385523b6a0ebc6810e121a3a090c68102421a3a06ec1d7228100a601480dc827304e48854037835a00da11ac03f046909360c28fa706ed05e6181817881ab13641f8406f8d0612ca02bc17300d1004e1c28ed721b6064c00989a3063a19ec17b8991145e14e47314013889e0e1486d87d103263b5c00991dd0ebe1042009c38506ce3b5c0c990db0fa213c40318991089e477400986910d1e096c30c836317de309c6b1808d1f62077c06a40139dae1f441b3806306da113c1c289910326436c26f86830726004c1778c22802709040378fb107be004c02b85f3096617fc12643938d0a137c26b91dd00c6436c27886950c320d8c6138ce100de004c6d485050f7e195421f4363891618e41b1438d89660c9c348436d889e0d9c3e88193070a0db4505899114260abc0318ed723ba28341a98d8f184e35ec0f181e91a0e084c6b1436d85f6096c1b6438580360d9e76b81930fa213e41b3893f12de014c4c8897886cf0d9c1bcc44f00d10d9e4c883671dae1f441e383791b861d3a1bcc367132210d476b87d1088a47741e38379032613e46c78385055e0e3415a8d7a870b256c15a88411af50de608484a1055237141c287731d4e0de409b8393072a1bc435e8da8878f3b5c3e8844523ba26441b381930d2e0c7427c894112960d4c1578d7b056a0e3417d831b1b3d0e1627686430e8a37121b3ced70326436c27687d109f20ae449589251cee12bc33a8173125e249c03483790c86044c1ea8dc486cb070c2ca435d8176029a0c9c065020a00f40c787d11c9a11e47f88df282570414049818f1bf2132c3e8896112d6257c24f819321661c9c886892912c625b40958068840b2e641028201041e2ec2102cba3040a2f52104c36504121c821aac25b0d110cc602c801e842f) (ReplayFast.packedGroup 6 0xbc485f894e81db02945ae850712c503ae4b08967093644043c18e6512da202435d8fad127a0bc403e40e79236035a06ec93d19e225aa06bc1530979033e1ec9173067d027670f8e25013903360c987d109f201841fb801305ae0ba2063cd951a16087c63840af96f60a941e64027804e068204dc38d020901f60a98ee506c2059a030c06112721a043fa807d126e026c4998fc1124e4634492815303ee449204dc07d00c224e43fa84f906461d0c15c407d80c224e43fa812080c3018449287f5013602bc04b893700fa0374143407d80fa24a404d8061124a02bc04b82c9126d02be06380af126d031e03e892905a6470a057c09b0936018485d8924813701f44948061124a24cc72a91cd024e045c49b82b9125643741b68417000e24bc2b685d7052e476203ec061124a01f44998013000e09742a1407d85de0c7403084f90e8d018603e893300c20604494407d8fea01f4494830d027101f603e806909c612442b08305126e2954493407d80fa115449b407d85de19ec4c689271df611dc21340618d2e24cc009813500c2249c71f893705560a72030c0611d7e24ca030c1530fea15ec7b480bb125e029405a8b5d170201a43c1841514ae24da02ac055003d013e622894a806f18b42ac8484806300c40308835006e013c4168455050d013e0308835009e00dc018918d012e200c77e828680c3013c01b80310fd20184416918d012e200c07b8e5b056e2f5c09f836300ef019c16040618fd20482027c04f106a00c401b87f7093a10dc1a38061100601dc405912705e2117c0a6882d21da165c034406180c2202c03bc7f7006e00c417a81ba80c3013c77f8834809f1fdc01b8aff0d5e00c201bc0370d02013c40c87fd0062054c1a3834900ee1fdc24e85030f061d741fe83fb014a170418c8e34806f0184405804f103200c43f48437068e20d403b87f7093a01f441682f70cf6103c40180370816209a03ec0770fee018440582af1bfe20d203bc2710ff901863fe806116f21fda030c031093a3db44018437068e0c442078834809f1ff40e687fd106a013c30b87f6809f00c424e8437068e15ec2078802806300c441687e9090900de1a383490b863e541fd40318062202c4108347069200dc40182ab009e20d400982fb104e01843fb88990cf645b40ad88190836203a030c04f106a00dc4018437068e128c207404f806e200c018880b1042436c83587f70946186431e8345086e0d1c319806906e61f1c3e480cf1bce12ec2244037806e3f0c41a4037904200dc77c87f6806f2084018880b0026209c2198ebf0ff900c64108345086e0d1c01888031caa3db441687fd06da13bc413819d239a3bfc08b87f721ba20d440781090c7215b4237403190420d1421b83471caa20b41b68827239a01a424a8031106a42a40ce87fd0fee045c27780cf101e1d2478240319042395441691cd00d212541b688270c7a066c21b834709da00c43fe811300a61dc440a87c71eae0674407876b0fed00c672a882d239a01a424a8437068e2de420787f6805b00b40188bf50a96000c26a847b07d208d4304883f1bb500c620c802d008600c40b1847d03c207442a580030352110423d8037107e1594259847b01463fc41e5842d16d100de1f48b68806300b40e8804303be06a401b8031047a06a401681df0086074401b8031047211f401681d108fe06a402180371732077413c82a109ae1aac027826309b2110c23f84b90799013e23d847d08fe11c45e5820d076d00c626c84d5006100de0e881e108f611f422882310ac900c60488220805b00b413d8030805b013c20c804f006e2e640308bbf05ba00b2030c20f005900de01f81a90456020c11781df044100b60f081dd087a000c70c847d08fe2f045e78bbb17a6077c0e888311632039c1508b89072e0a4c4d9400380c201f4001843d074e0a042a88441050a031c13d858b03c202bc01b8077013600b45d8409b8436026a03ec0610006011c21e87cb03520a1403e406180c20794001804700c210f43e581a904fe01f2063c47b087a11c400184fd015e15f42284061800610f403084410f9606a426b857d0a1902be21e8b99040a0ddc066406180c209e40018047087a1f2c0d4807d89b2110c238816b00320f9c2b4801e80c3018412c8003087a1f2c057807d0136086c59583e717a102be001828b01c211f40308259008e10f43e583510352110c23d847f08e20ddc1f280cd173211442be83b50ad2074c00f82a1018e035c70880af05262eec10c8b2681af2f0410c8b28818f116459040af815a097412f8069129e049c7c991868137000c12c8047087a1f2c2a881a90882110c23e8471178e2efc102807d166e0f9c041801f024a15a42c581d5006e2e2c24c846a80c3000c26b843d08f611c403084fd0d2501860018061072210f45da8b9f173a2ec43088377019a2e6422885530afa2ebc32e85310ae61c5430f406189ae026a016c0030b5610f43e5807d16460f9c5d54003800609e4142827f08f611c4016828901d5013e142803189ae1a4a016c47d08e2000c13f8285009e19cc23d83ad076600c40668b9904f2010c0168443036e0e240e98061038201f4063845080fb01f42298ba280fb08641128bb0809f00c40668b9900060a1401684d708f611c40f383af028a1a4a018c47b08e203b4001802d02c6)) (q (ReplayFast.packedGroup 6 0x1a6c22e850282570834294412798da083469e41259a8e083463941239aca08046a2407986da3b5c86d806103261f440918695224a186401080cf002625ec4c2894d2302053437b8de7073201a40b98079133e0b843dd4123824a00840c980130fa213e44c88122824b064c6fd85d9044609940d54123933e0cac4a640d19e5201a205cc285225e151c05c80d1022f02cc2df40d18d160a141f1816301a102e62dd803d050a02e207ac5fd124210aa06dc2650a46175420f81cf04a502ce04985250b3616d42cf85990b3a16dc059811702461364269815302aa05847e38035007e03d4566824301b6050c09380090249049e0e182b517263932092c52d19b5036e4b284c3014a036c16c8275056a335c09682db19b5036e00380610e72036c0ac40f58b6e045c0918161024a11d426c84d30b363f1c01a8735090e122401f80b3001216742cc859f0b6a147428b80f5047208cc12184c30742050c0f982b504a103d60a98e4d01e9049609184d909a6166c2db8fc7007e045c059859f0c4216dc2ce85990b6a08e426183c908c5048e08b8167007a166c2ce83d1016616dc2cc85b51fe239342614117816616dc2cf85b502be38a470f8b99022e2e0c1038bde822f11ec2cc823500061aca059c5b7001216742cd829f0166166c2db8009022e0a7c091803f09b23f1a091c59f1c3e00b413341178b3e03e2087c481056619da07ccd0b1b2a081c6a240f5833e188205dc265017501fe019850e80ab00d403f805481e713dc0a98257031103b60628c8081d735cc6a882011a5902be05782c281bb086463940d787b60f741dd8a9d06a62a1a068cb5721a62d545ad821316c503362608007000a02b4290853714ad032e03089eb13fe097c2e5401784ea005c1ef40bb8666085205ac5bb001102be0578c7504363182057c21d04323662019c083011e169c019407d88fe02ba02ec2b504e9015e69b8c19072e34e2018c25f04ba0086018806908aa00c4034880912d6008409c8e5901f2032c0ab8155070500c602e8031022d011609c896a806301f402284f900ae00c203ec3c51bee03b2022c7d1006237dc02280d680bb00841e280ed00430174034802100f9017601880cd12ce25ac4b6805d12c202d427287a5129d017601880cd12d6017406880bb0c66040408583e703b102ee27b8153077a16ec1b5843d02a613dc40480bb0699034601880cd09b60f5205dc51f101216ec2bc8265095101f64b5807d1fda017202bc96702560fda018c809006225840688057017604fc03480cb9db203e45ba80cb0b41015e018896101a225ac045805700fa0de2068c96b027203740c7808a806325ac018813901d500c64b58031017604fc246403192d225b4030808b1eae257c2b68031127a2cc420940bb92d225ac4b68809027202ec0688967188a03cc07b814117920cfc0e2895e81e708441be80f502d9034609c80d08177258402b896b12da18e44b38c4509ca126c8db893c816b25ac05a90db12ce126c4b084e5188a24f44b68639236d02d64b5805d019a13444b3896109ca3fb488487850ea61e0c732875d004201a40918967077613944b688091f5a0bc464e80a5017602d47d080f312be0764715809313d1035e076806880af13e406b89690256436c76b83f701da015a06bc4f90bd63afc1fb8df9008a37dc010806881a312c41e98f5712c603444af408b92d2035c4b6808b129e18f403082ad021a1a044b383d500d2138c2aa895f021e07640498dc90d7e1e143c3805b0ea61dcc75386131ba204cc2b38619088e1a4c2d58f7f07d20f6c4b0410f92ce1a041ea806900c20ab408684a301c2427a045c0d712da022c28886811012043c31883f4821f1a04404850d0a2a0fd2045c0d712da1a040878153062e22bc091808b193a091c8718464821f035c4b6868109ea0184404893d033e043c17888bb0bc602542ef89b1078209cc23f842f0d2644e404683c6821f06ec4b340d792ce018434b80d7024a24f419f810e824b3fb4075c02106f1035e31c896712d2253c08682ad1e7a0c0459890ab0fc21f942b584ce80bb018449e80319b8625b2010c96d01da25ac31c8061004246bc49e402180c2125c4b6818f12ce138c0108305129d0086076896b031e259c6e487851bce018424b84e30f06399402e896106b61d744b686391012201c0188123123619ec7d6869905e2327428380d7014a258c0108f830b8e17142758381029e05441728f790c3610e202ec967101204944a7891b00ba035a03ec13f024e253c4048145127a054c7728167007a01f4008835c80fb051449e81531dca25ac404807d069e027c075407d828a24f47728093101201f4178896b00c20ab44b68643019a25a433d815b12be3d5c8b4896112c616c42739058828b25ac03082ad092a25b40b7814912ce0fdc0668f5712d2257c2b691d8827f049c4b58495129e1114404813911da09c45eb821107ee036c09241398316066449e809712cd049e0768df7022f259c24884e3022d0496182896c822f25b44b3906f060a24f4622894e81db045c076818f1b5e24f44b68bc30f5e253a076c117033e054c09289691b5e259c271819f00c2125c4b68305129e03b47b4412592ce138c03084971012075c4b683050816253a08bcdf912ce138c03084971b5e259c404896d0cf641bc49e807d1fda) (ReplayFast.packedGroup 6 0x3c9206bc03305de00cc0a9801304ba035453180d702ce03840f8827113b9035e00980d514c600cc0c5897b13ba0aa42d140d59f86004c06b8a3112f6035452a8adc81ab035400d849b00263f0c06b8a310066140c138878f13ba1ccc0b040d78066035400d8fc300260bd40a6897b05de044206acfc3002600cc06a826112f5035606a80131f86436c4ee8033089a1ebc56e40d580263f0c75f8a30817b0fcc4ed40ab847a091c69282db1ab1029e0bf863e802700cc009803185de335a009c013132200cc0aa803100e30bbc0194031806600c40c7801b0cf60bdc196872b0e623994749812c806300c403890db077e006a038c0330062436c00d82f700e228a424884e30ba101c622a8012807718b42ac803a806300cc2a18009006619ec009819f13461a243d78a08802700cc018815b0026055417783708063002434b803300e2004c0c78ad9006202aa038c03300e22b6412e80a70157150c51740a7806601c456c801b0316276c6e0809d8f1e1ccc35640718066006c17b8071145e062c4bc89db1166024e0b8873080e300cc17782f7003605342a1906f0e0a13943928abf05d600f62dd817480670024038889f00662a2425589c3013a2a4401e801b1b821e0c73281010c66076422b8f3d0082039c5254033801200f400d8033151e0274548849109c60c145258a5500e100ce004803d003637243c38ea700e2054c44f80330f4e186413889c30266292c48d82b5097a03f48eb403380120384038815300662a14780803d00361244271809d1522227c1828159149500ce004844500e20384818803d03b2024c0a98167003637243c287530922138c04e8a9109ee227c1e78305149615ec7b48427123610ac06b850908fa16ac01f803301610276004809d00e2227c0a98167030e05a204ec009113e02740908a8e813b00240538071007a02ac218813b0d02006c0c589c31b821e0c3ae815309ee227c04e8a4b062e038c45780a50b82142c1ff8a850772138422080d50bc60aea04ec009007a006c038818b138637043c38ea70ee6054c27b8dd102661864070869303b2061404e87c104aa2fb2055c1cd00e1029e7a180718012285c01e801b00e20efc54840718012257c50b803d0036227c3408121151e126c8388a4b224602542e08403027500f600480ab152201c401e86430f5e292a01ec009007a285c86d89c3015646bc5484071801201c4542803d142e436c05389c2815700240388a85007a285c86d89c31b5e029e1bd8a8e80e300240538417007a285c86d89c302123e6c54780711ee62a42053c009007a285c4af87d1151a227c09d80a71522097c89285ab0b7a16dc1858dd7108617041ab40a7801200f450b87d1151a257c86d89c3027604240558178807b38fc0048193151a257c44f8105071a0bc4032803d0126063c54780f10e862a4431c8141150a02f415e8df3014e10b424483cb04be16c42e084c4817b029405e917d02750506004889f0281056e77a801a820709741b340b7899a0cf481880b7061d006e467801b15ae040c0908ad48207002454582ef0012040c5158a8b00362b5c0a683291f862972081c0091516006c56b88cf0d0225d4138804d1b5e275c0028ad5094609840ad8a5d05e6040c327415b80361c7456b401b92ea00240ad816515aa2a2c528801b14550596004815b1516428c3f3873304e243cc515415b801219ec54582f713ae056c6818ad482b7275c0ad8a2b02ca295452e416580122a2c33d835482b7002454581090ab5055612d825d12ed04ee0aa8ac521b6274c0ad8ac91c7e04ec513415b8012055456290db13a6056c5138a8712e2014c55d87d10d4a2b1a0adc00902aa2b1486d89d3150e0abc4b888c903260414032838d158e03841788261034e1cb4753813314b61c748d08aca82ab00240b28ac312e2056c5648a8702aa274c15784f9020218cc0ec87c10d261a0437a8aca82cb25c46e4878f0e6600240ad8ac9150e05544e98161855e0b7a0aac15504e2289a077c4cd01de40c20adc00908aa2b0c5438dc90f1e1ccc0aa8a2712e2056c52d88a919f22b2a0adc4551586138c3da83051b5e2b2a0acc91b097905560aa8acb22ce113c561415580122a1c17a84f9119236bc0268ac90936025c218907119b2296a09dc13b158a36bc5658bc30f5e296a09dc009150e3a2c70387831b9211545614131822612741548b6c819b34841cb8d1e81970b040b240b9823a2f7a05ac1a9035a050a03fc13b02d5012634584e080134784004403798922ffc631836f18c9005e10a85dd042e2c7403f400984c6055400b8e17001200661f481230055005e01585f302aa0024024854b035205241628339048a16dc28f81b5016a023c227834107be1e340d8834b070e43dc31a823f03ea016c00c80b90d1e19e40708307002e38f401b819709820bc40c685ab019a3614065815918f208646b540cb819604c453d9187168104c608682ad026229044cb899315f9056628187830f0e3994753869b02b230e432e81ff1409012602482630bd101260aa8e17009105665418097142905460a881da82ab055413181da82ab098c0a8c5cf015d053e6af8cc318c1052619381450c4e1a3a0a2c32705761a420a1d1190b0e0fa407c405d851e01741464141813e02842bb413f8716108209cc4b500e60e1c1a583b2825b))) (q (q (ReplayFast.packedGroup 6 0x974177802f0152252a019c01321b6018403c80db01ae013c019895b00e30aa4127403380263afc009807901b6035c12e8032809f004c41580d705e20bf404d894a8067150c4a540179b920342009c82b0026266c06b804d133e265c177801712b6065479e80610fca03bc71b8e971295005e41580131336035c026899f0cf60bdc4cb801700d2459c6e4894b07461e0a00bc99701ae20ac009899b009a267c17780171306139425282a710ed005e4cb80d71056004c4cd804f009a267c12c85bb0066005c06184770a26109c4a5404f81ae013c17b82f3133e3f0c4ad404f932e035c027806100e2024c196404f80e2013c4ad882b01ae03bc3d1894a809f013c06b85431f86267a038c2ef01ad004e2f58087014a004c340806101ae256c154825d132e0bbc0f8918301c201a403881108027035c12e80a500c217ac043899705de0e6c4a58153115e0c5c07186810b82091c11e80131aaa2e8c6918983201e0b8c0a189891a9a09ec22d8faf0d2502964cb80a50f1e1ccc06b889301ae0bc47b782f51295029689f8dc90181021e053806101a2265c4cf80a700c220ac4cd8087131202dc8b3894a810f021c4a584cd095602945ae8068810f170c06b82fd0f5229e40438783018301a400384610b5e260a053c99f132e266c06b80c1014e2622060c129021a267c06b8103025a0bf4060894a825b04a4081812d021a265c24e899b01ae15ec4a5810922d504b64cd8997133e029409989890252043406b813b025a336c11c83248277043406b831f025a335a099cb810d5d030606b899713361c744cf80a701822622086c0d712b604341798f06821b01844ad8997021a1274227806909c60c1418c899e821b0bc403080d712b6265c4cd810d1295040e4cd899700c237043c18e651c0e04cc0a0895b02060bc409d81cd1e7a267a081c06101ae265c24e8155039a040c4cf415581ae03f44a582f919b5050603089971b821e0c70380d702820e7407e894b05ea336a0a0c06105e215ec09d413380c2265c35780d700c20aa44ad813305e2381c1898061027746044a54133873a03f466d831f19ad04c607b80f10a1203f206dc4f9026a36bc4cd40098012036a022c009008901f6004807c819f0024067402180120082045c009011504b60048506824300241e6411380121032088c00903b10406004880881fb00240cf40d7801225aa06ac009129d02f600489608177002449e40af80120c6a040c0091569011e0048aa8806716ec132803309be020481a8215084615440238c2106e90206019808107ce010413284df02be0da47b2860d054630842a240338b7600ca055c6591c4500ce019808384ca02ba019c0830aa206a401980ab0af20c9a055c265010615440d4803307d60f9c30685d5064d020e01983eb04ca177404185a680670fac1f083e700820f44019847b088610f4055820b035a020c05d801f206601ac87d40ab887a000c70c403387c21384018c009053d007683591250a8e072200dc43f00dd004e8c8913308c1001e00980071e86001c018801310d20132003c031002602f4516801b193e001a00dc0bd006228b40098743006602f406a8ad9094602ac05682ab0c7a0bcc00d8155003902ae05e8033006228b400981530306038c0c7801b015602944bb81cd0276164c45940ab8026194c05e8033006228b40a98183031e0c5c35485c10036124c00380e3014a13d40e68dc1027610c43c180ab0eba0c8434083ff17a23c0a06acdaf002500c605e803100660bd4009868101aa36bc86d8ad9000e09b4157919f02123a2c02d86f90e32035c05683ab0372189412c903c81af3f0c00940d5817a00c400980d51b5e2b6206ac031017a006c04b80d5000e235403b40d58066006c05e803100261a047458e070f0636bc6e48ad9159e025c080857100e318cc3e08c2080630024038816f01aa067c018803281ab00cc038801b05de335c04b80d5009a004a06ac1af11b101c60098dfb02de09ba009c009017a004c56d80710036436c3e889dd1582035406b837b15b90356038801b002602f406a8ada80e301c400980bd15b603f401988dd13222b7404b84c900ee277207ec01312f600cc0098a3104e2277406b8add055e03f43c7873305bd03f600980d714ae2b7206bc013017a264456d40d58026064c51840bd81ae02f406a874300350356019825d022200cc05e80d505e609c407e830913b60c0c6e040fd806601844bc82a9093a18f400e40bd8066035417980bd01ae24fc07e801b061236bc51740fd806602f449f826101aa0bcc06b90db1b5e268c51784a303de193a06ac03305de035407e801b0066254405e8a0901ae327c4d9849d03460abc7c78a6081fb035405e8a09110a02a406b40bd81aa02f44a880bd01fa46344bc81119b5e035a086c25d026103f600d90db006602f403082a9234e00ca05ec0d70066098407e810d022602f400d90db1b5e276c155903c817b00cc08682f9161604ec18480fd01ae0fcc05e8f2920e62b42086c0fd01ae03544d9888521b6006c0908a6101f7025c03bce5b12ca03ec03b40fd8066098406b80d51b5e03f4530814d055222e207ec6a50065035e009897b002600cc06b8a3101aa298c089855a81cf02cc89c40d7802600cc12e80d514c6035c00d90db00ca38fc4ee80e115ba0aa408684a300e2) (ReplayFast.packedGroup 6 0x28d416a8ae0804f009407f812103d200ec6208c4918ce319461a8bff0a6a009a01dc02b043e30440628c7e806f099426182bb07ca1e34218857d070e19641d981cb03d203fa016c023004a01ea011c01d004a47b41428695003a1a0c01291ed04f208b4132822b046208bc2d3868109be06b40ef854b227605140f081dd089e0f3c32c878d005a0f945e68007086204140238037186600f401d8023184900b605580d8803b1a4400e802d005d007601286910b3e08dc117801d035a08b407980fd008a04f4033806d058d0116117822d01e608bc002802500a601145a680c516790116348801d004a167c11b80fd01ee039200ec22d005606b400e8025020a13c4348868f0b3e039411b815d050a138423e827d050608ac023807d043e2cba012c5cf004a013402e80b100c201940ef804f000e386c022405d809a009407c80b3037a077c0278c2d000e386c6d983971b51013602e816302be001401283cf028600c401681e103be0134616800700c6017c1f583e3009236e46d4854d1951017e003814300ca017c022c045005501766738025804a18241f481170a9601740b18b0680bb009430483e9022e151c2a5800b0a320172020c1dd03c208ec057865506ca072a012c26517721a5434886850d0601042c381a903c2077c0e881dd007e09ec142854f0dbe059c193844f00d2009423b84790cb204fc06f823b086212e409c80fc80d30f9c71040418d2a01c403483e7008218cc642407183be161a034c6910d2a2ee42c381a903c207440ee827b050a153c36f8167064e1414012c02b179a001c01d8025041e01a46dd4025994230740128d2a80d330c41cb8dac80cb34fc6d8820f1b2101860f080b0802700ac0308013041a306a030cd9118de083469f405f8d2a01663198e18809b028404f81a903c20134126855107c201641c38327021d0166026855103be07440d483b508f21a54142827b0196016411e80ab0291014e0158c05043e3052027c1e102fa0ec2026c1df05fd004e6358c0318de0ec4009404785e21f5409040459836083c1bf8da6807b301c6478397192d00ee0668c1680670b3401d402f80620232014c25b04be011a010c25b04be020200ac6810029005e23b848723cd004e1cb8006800b00143408017002600a40108061006609c47948069092a00f4022804f009a05dc04b8dc9128225243c3802f0f161dcc00386f1057e24ec04a8942805f008403080f7005e0d62027c03d004201841388029002e004c40f80970ff500f6010806101ee059c0b682ed006700840308033002e052c02240338042018405a8076805f0084030811501ee046c01782cb0c2900be002802100c21a040d481b502320b04202807f02d100860108029802e004c00284f90e8600a43fd80b500a6204a010c005224a1a0434785470252005c0098021055e00bc6ba8281050604441f780b31c2e050c2df402f82520bbc010c005002e004c080804d0115005e6d78005802e004c01780330042264401e8005009e09742a18a55128d013e010802f0cf600f401989571cc21f9c3998017002626443568004807b00bc01080170026115403489910922138c6e483050f1e1ccc01e86ad015900f600b8013005e19ec01082f708aa01a46e487831cca1a6c31a8991007a109c027403d80261154034809d1b91005e01e802f004219ec17b8fad0fca3a4c1778e63002e018201ec02f004219ec17b803d1a06018201ec033005e0084794806904e205dc4a382f71f5a1f9c39982ef0d5a150c1f6803d009f00bc019800522ce2522017c04f132226740108033133211540348dc90f1e1ccc017894d11262954867404f86f2013c030802100260abc019899900be433c426405f809e0184010803313320abc017894d1066017c00382b51236054c0e184bd05de07b412c918280bf00846e487870ee60abc24e805f073e199a02fc0211b921e1c48d8ea70ee60abc24e81531066159c02f813705ce1864007405f886a12742748397072a017c2338f92809f00bc4a6883301dd00be0198999106600bc030804f01f6004a027c033005e0184027895d029a008417a89991066242414a8069220e2672017c16f133204a407e80211d16381c3c18dc9005e01a2027c02113323a5c70387831b920de2019c02109f201e486d813500c200cc17a8e8b1c0e1ca2019d0db00c213e403c8135004200cc027818f019e0194038893a80cb01943d7801280cb00cc86d806109f201e409a8021055e0a74010404f804200cc27c8079026a436c0308df9094e004a019d0db00c20084419894d013638fc03282f1002603842518ebf12ba0bbc331402f8c662f9c2b8810b07d62b32014c01d05e2004c0148315006500a6017874300f207ec017801305e20c5486d80610212467c72586f70df2379c3b9871921b60184157906b0c321a04251807907820c8c7e286a3074a09740348635015a16443328029053100be3a182f100f2004c18a8033005e252405682ef0df900ce83586190e861a0486d8061017603541e083231f8a1a8c05e806908ee121c8c086f70df2379c3b98ea7073216447aa843b000e0d44083402fa1b6018400982af094644942d5906b0c3235fc19786350e5e375c3db9054802700cc4cf8013062a00cc4cf882b0039004e4ad801321b6018406b82a90066267c03c80db1056)) (q (ReplayFast.packedGroup 5 0x51c2a9853101ca09e407b8f8b072215cc3cd87910c3e184462d82191a9d002e00480070006000408e82690d1600ba004c003000217ca003c0130002079c2ab40039c2e00040028013000602d42dd814307d20fac1f18007006a00c40f181e7013e00241c8806b041201cc00f82c1059e047c02484850016096c12f80290042044c652400b9ac6354c6b58ca31682188a004c00300020fa400481231ab1002600080050026000c05a85bb02860fa41f583e3000e074c01881e303ce097c0048013006a01547ef801505650026075825f0012080469d8c831a2a34fc29981bf198219740af80491a8500266698d911b16321c68d815f0a6606fc024853c800f2e645d5820117a1000e00085e9002600d405180e70006436c76b82408007004c01880e70a962c7c00b81e303ce058c01a80a3010a003416080b31fe2002c00080091f8e1104001829b000e00b45ef40098d061a2c193828b04ea003c004401780020ea2009c0010aae004c2e78013000a000406480890a4d004e00085f3002600040db81db0032045a009c0010026005c34886850366076a00bc083002700042ab801b035216e42dd802b0002008c2598025163e002c01f867f1c5a004c00f8085004e00b400383871efe005c0bd90f6805b0e4407a8122804f16d42dc81930011009600d81a9004612cc00280010be603240e380890b4e189200dc1a90035008e28f862700dd006e2da8579003500766b380dd1b2d004e3e5805110ed00060008025223207840ef8025003a05ac0ab84dd23da00043478013004606a40da810e8027004c0f081df004a00748f68027095a377402583b2804f009400e91ed0d1e07840ef80010047001c02c802b024e04941cb852a802706a4012801d02d6054c0b680fd04ca000401181df03c23ca40ee901b004e004c3e18431007206d416040278f9638641f28e0e804700943dd801d850a1a54012801d1b0e137c26d8043035200040ef854b03a20c9c07b80f1004604c407e809108520e3c00f4023803a1a141329139079e113c0d4854b064e07440ee81e103be00ac13c868100020094082851b008e01040038e190256015a00ec2850d1d004e1d88013000d000604780250046031c00e802d0d16008c0128685045608c41178005000207ac0de83e5004e30141a18c47186e31e46368c4b017e31da013c02b043e03b40294001805a007401281ad0d0647b42d3822f046208ac011868b006e00cc86d8105000a16ac070822d0d0207e412c802705220ad40f9807501d2016c12082bb0002106c04c803a8003034c63486d70db20f0c3898ea70452089c0978c4b00020c7c158403b93ca) (ReplayFast.packedGroup 1 0x40a88013000a00040018191000e00242cf81fd0022022405c814f225e00742a581e3005e002c018868b064e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28612 : (runProg 6 (evenMask 217) (s28612,get4 s28612 0) p28612).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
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
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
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
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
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
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1564 := (m.upC 29 1 [25, 13, 61] (by decide))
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
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1744 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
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
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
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
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1960 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2008 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 0 [42, 44, 32] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2219 := (m.upC 42 0 [46, 34] (by decide))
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
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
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
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3898 := (m.poolC true [11] [16, 32] 0 1 (by decide))
  have Z3906 := (m.poolC true [14] [16, 32] 0 1 (by decide))
  have Z3926 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3954 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z3970 := (m.poolC true [62] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4019 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4045 := (m.poolC true [7, 62] [16] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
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
  have Z4573 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4601 := (m.poolC true [35, 47] [16] 0 0 (by decide))
  have Z4602 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4645 := (m.poolC true [37, 62] [16] 0 0 (by decide))
  have Z4646 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4647 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4669 := (m.poolC true [38, 62] [16] 0 0 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4689 := (m.poolC true [41, 62] [16] 0 0 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4725 := (m.poolC true [59, 62] [16] 0 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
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
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [40] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 30] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 30] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6606 := (m.poolC false [30, 39] [40] 1 0 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 54] [40] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  intro h16 h22 h29 h40 h64 h72 h78 h84 h87 h90 h93 h126 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u20 := (R u84 Z989 84)
  have u86 := (R u22 Z1095 22)
  have u23 := (R u87 Z1148 87)
  have u26 := (R u90 Z1307 90)
  have u94 := (R u126 (R u90 (R u78 Z1564 78) 90) 126)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u126 (R u109 (R u78 Z2365 78) 109) 126)
  have u49 := Z2488
  have u113 := Z2489
  have u62 := (R u126 Z3158 126)
  have good : Claims4 f s28612 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4002 u72 72),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u22 Z1097 22),Z5051,(R u22 Z1097 22),(R u22 Z1097 22)⟩,⟨(R Z2021 u40 40),Z6724,(R Z2021 u40 40),(R Z2021 u40 40)⟩,Z2872⟩,⟨⟨(R u65 Z225 65),Z4474,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u90 Z1348 90),Z5704,(R u90 Z1348 90),(R u90 Z1348 90)⟩,⟨(R u107 Z2235 107),(R (R Z7081 u64 64) u128 128),(R u107 Z2235 107),(R u107 Z2235 107)⟩,(R u126 (R u109 Z3134 109) 126)⟩,⟨⟨(R u90 (R u78 Z504 78) 90),Z4680,(R u90 (R u78 Z504 78) 90),(R u90 (R u78 Z504 78) 90)⟩,⟨(R u29 Z1585 29),Z5851,(R u29 Z1585 29),(R u29 Z1585 29)⟩,⟨(R (R (R Z2459 u16 16) u40 40) u64 64),(R (R Z7455 u40 40) u94 94),(R (R (R Z2459 u16 16) u40 40) u64 64),(R (R (R Z2459 u16 16) u40 40) u64 64)⟩,Z3488⟩,⟨⟨Z772,(R Z4879 u72 72),Z772,Z772⟩,⟨(R u43 Z1802 43),Z6336,(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨Z2668,(R (R Z7762 u64 64) u128 128),Z2668,Z2668⟩,Z3756⟩⟩,⟨⟨⟨Z35,(R Z4031 u72 72),Z35,Z35⟩,⟨(R u22 Z1113 22),Z5273,(R u22 Z1113 22),(R u22 Z1113 22)⟩,⟨Z2086,(R (R Z6828 u64 64) u128 128),Z2086,Z2086⟩,(R (R Z2971 u26 26) u62 62)⟩,⟨⟨(R u78 Z291 78),Z4556,(R u78 Z291 78),(R u78 Z291 78)⟩,⟨Z1410,Z5770,Z1410,Z1410⟩,⟨(R u43 Z2251 43),(R (R Z7226 u64 64) u128 128),(R u43 Z2251 43),(R u43 Z2251 43)⟩,Z3237⟩,⟨⟨(R u107 Z556 107),Z4727,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1627,Z6046,Z1627,Z1627⟩,⟨(R u113 Z2513 113),(R (R Z7560 u64 64) u128 128),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3585⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4927,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1869,Z6456,Z1869,Z1869⟩,⟨(R u113 Z2718 113),(R (R (R Z7807 u40 40) u64 64) u128 128),(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3800⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4082,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u87 Z1186 87),Z5304,(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6938,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,(R u43 Z3016 43)⟩,⟨⟨(R u87 Z346 87),Z4580,(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R u84 Z1448 84),Z5795,(R u84 Z1448 84),(R u84 Z1448 84)⟩,⟨(R u45 Z2301 45),(R (R Z7326 u16 16) u40 40),(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3351⟩,⟨⟨Z613,(R Z4776 u72 72),Z613,Z613⟩,⟨(R (R Z1677 u94 94) u128 128),Z6120,(R (R Z1677 u94 94) u128 128),(R (R Z1677 u94 94) u128 128)⟩,⟨(R u113 Z2549 113),(R Z7619 u40 40),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3641⟩,⟨⟨(R Z960 u20 20),Z5001,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u45 Z1904 45),(R Z6534 u94 94),(R u45 Z1904 45),(R u45 Z1904 45)⟩,Z2787,Z3847⟩⟩,⟨⟨⟨Z156,Z4206,Z156,Z156⟩,⟨Z1221,Z5677,Z1221,Z1221⟩,⟨(R u43 Z2216 43),(R (R (R Z7008 u64 64) u94 94) u128 128),(R u43 Z2216 43),(R u43 Z2216 43)⟩,(R Z3074 u64 64)⟩,⟨⟨Z459,Z4626,Z459,Z459⟩,⟨(R u29 Z1473 29),Z5820,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R (R u109 Z2328 109) u110 110),(R (R (R Z7382 u16 16) u64 64) u128 128),(R (R u109 Z2328 109) u110 110),(R (R u109 Z2328 109) u110 110)⟩,Z3412⟩,⟨⟨(R u78 Z702 78),(R Z4860 u72 72),(R u78 Z702 78),(R u78 Z702 78)⟩,⟨Z1755,(R Z6256 u16 16),Z1755,Z1755⟩,⟨(R u113 Z2603 113),(R Z7667 u40 40),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3683⟩,⟨⟨(R u84 Z1028 84),Z5031,(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨Z1976,(R (R (R Z6599 u64 64) u94 94) u128 128),Z1976,Z1976⟩,Z2830,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4010 u72 72),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u22 Z1101 22),Z5249,(R u22 Z1101 22),(R u22 Z1101 22)⟩,⟨Z2038,(R Z6766 u16 16),Z2038,Z2038⟩,Z2882⟩,⟨⟨(R u65 Z232 65),Z4484,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R (R u90 Z1355 90) u94 94),Z5755,(R (R u90 Z1355 90) u94 94),(R (R u90 Z1355 90) u94 94)⟩,⟨(R u107 Z2239 107),(R (R (R Z7144 u64 64) u94 94) u128 128),(R u107 Z2239 107),(R u107 Z2239 107)⟩,(R u109 Z3145 109)⟩,⟨⟨(R u43 Z519 43),Z4691,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1604,Z5857,Z1604,Z1604⟩,⟨(R Z2483 u110 110),(R Z7475 u40 40),(R Z2483 u110 110),(R Z2483 u110 110)⟩,Z3498⟩,⟨⟨Z776,(R Z4886 u72 72),Z776,Z776⟩,⟨(R u107 Z1819 107),(R Z6366 u94 94),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u84 Z2672 84),(R (R (R Z7775 u64 64) u94 94) u128 128),(R u84 Z2672 84),(R u84 Z2672 84)⟩,Z3761⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4036 u72 72),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u22 Z1119 22),Z5279,(R u22 Z1119 22),(R u22 Z1119 22)⟩,⟨Z2096,(R Z6869 u40 40),Z2096,Z2096⟩,(R u126 Z2983 126)⟩,⟨⟨Z305,Z4564,Z305,Z305⟩,⟨Z1419,Z5775,Z1419,Z1419⟩,⟨(R u107 Z2271 107),(R (R (R Z7282 u40 40) u64 64) u128 128),(R u107 Z2271 107),(R u107 Z2271 107)⟩,(R Z3262 u128 128)⟩,⟨⟨Z565,(R Z4741 u72 72),Z565,Z565⟩,⟨(R Z1647 u64 64),Z6062,(R Z1647 u64 64),(R Z1647 u64 64)⟩,⟨(R u113 Z2518 113),(R (R Z7577 u64 64) u128 128),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3613⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4932,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1880,Z6466,Z1880,Z1880⟩,⟨(R u113 Z2726 113),(R (R (R Z7822 u40 40) u64 64) u128 128),(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3820⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4088,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u87 Z1191 87),Z5311,(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨Z2176,Z6951,Z2176,Z2176⟩,(R u107 Z3033 107)⟩,⟨⟨Z359,Z4594,Z359,Z359⟩,⟨(R u90 Z1452 90),Z5799,(R u90 Z1452 90),(R u90 Z1452 90)⟩,⟨(R u45 Z2309 45),(R Z7339 u16 16),(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3359⟩,⟨⟨Z617,(R Z4780 u72 72),Z617,Z617⟩,⟨(R u49 (R u1 Z1697 1) 49),(R Z6148 u40 40),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u113 Z2554 113),(R (R Z7629 u64 64) u128 128),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3652⟩,⟨⟨(R u84 Z970 84),Z5015,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨(R u109 Z1930 109),(R (R Z6568 u64 64) u128 128),(R u109 Z1930 109),(R u109 Z1930 109)⟩,(R Z2810 u23 23),Z3859⟩⟩,⟨⟨⟨Z176,Z4218,Z176,Z176⟩,⟨(R u84 Z1245 84),Z5683,(R u84 Z1245 84),(R u84 Z1245 84)⟩,⟨(R u43 Z2222 43),(R (R Z7015 u64 64) u128 128),(R u43 Z2222 43),(R u43 Z2222 43)⟩,(R Z3078 u64 64)⟩,⟨⟨(R Z483 u26 26),Z4640,(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R u29 Z1489 29),Z5825,(R u29 Z1489 29),(R u29 Z1489 29)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z7389 u16 16),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3420⟩,⟨⟨(R (R (R u78 Z721 78) u94 94) u110 110),(R Z4864 u72 72),(R (R (R u78 Z721 78) u94 94) u110 110),(R (R (R u78 Z721 78) u94 94) u110 110)⟩,⟨Z1772,(R (R Z6270 u16 16) u40 40),Z1772,Z1772⟩,⟨Z2633,(R (R Z7684 u64 64) u128 128),Z2633,Z2633⟩,Z3707⟩,⟨⟨(R u84 Z1032 84),Z5036,(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨Z1985,Z6616,Z1985,Z1985⟩,Z2834,(R Z3895 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4016 u72 72),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u22 Z1105 22),Z5254,(R u22 Z1105 22),(R u22 Z1105 22)⟩,⟨Z2047,Z6785,Z2047,Z2047⟩,(R u49 Z2902 49)⟩,⟨⟨Z244,Z4494,Z244,Z244⟩,⟨Z1360,Z5760,Z1360,Z1360⟩,⟨(R u43 Z2243 43),(R Z7158 u40 40),(R u43 Z2243 43),(R u43 Z2243 43)⟩,(R (R u126 (R (R Z3208 u94 94) u110 110) 126) u128 128)⟩,⟨⟨(R u43 Z530 43),Z4700,(R u43 Z530 43),(R u43 Z530 43)⟩,⟨Z1608,Z5865,Z1608,Z1608⟩,⟨(R u49 Z2496 49),(R (R Z7488 u64 64) u128 128),(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3506⟩,⟨⟨Z809,(R Z4891 u72 72),Z809,Z809⟩,⟨Z1837,Z6420,Z1837,Z1837⟩,⟨Z2681,(R (R Z7782 u40 40) u94 94),Z2681,Z2681⟩,Z3765⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4045 u72 72),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u87 Z1178 87),Z5284,(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨(R Z2100 u72 72),(R (R Z6880 u64 64) u128 128),(R Z2100 u72 72),(R Z2100 u72 72)⟩,(R u126 (R u90 Z2990 90) 126)⟩,⟨⟨(R Z323 u23 23),Z4570,(R Z323 u23 23),(R Z323 u23 23)⟩,⟨(R (R Z1435 u20 20) u26 26),Z5780,(R (R Z1435 u20 20) u26 26),(R (R Z1435 u20 20) u26 26)⟩,⟨(R u107 Z2275 107),(R (R Z7301 u16 16) u40 40),(R u107 Z2275 107),(R u107 Z2275 107)⟩,Z3322⟩,⟨⟨(R Z587 u16 16),(R Z4745 u72 72),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R (R Z1651 u16 16) u64 64),Z6072,(R (R Z1651 u16 16) u64 64),(R (R Z1651 u16 16) u64 64)⟩,⟨(R u49 Z2524 49),(R (R Z7599 u40 40) u94 94),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3618⟩,⟨⟨Z883,Z4992,Z883,Z883⟩,⟨Z1886,Z6478,Z1886,Z1886⟩,⟨(R u22 Z2750 22),(R Z7833 u40 40),(R u22 Z2750 22),(R u22 Z2750 22)⟩,Z3826⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4102,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u87 Z1196 87),Z5666,(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨(R Z2202 u110 110),Z6967,(R Z2202 u110 110),(R Z2202 u110 110)⟩,(R u107 Z3042 107)⟩,⟨⟨(R (R Z378 u16 16) u40 40),Z4603,(R (R Z378 u16 16) u40 40),(R (R Z378 u16 16) u40 40)⟩,⟨(R u84 Z1456 84),Z5804,(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨(R u109 Z2320 109),(R (R Z7362 u16 16) u94 94),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3382⟩,⟨⟨(R u45 (R u29 Z638 29) 45),(R Z4840 u72 72),(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨Z1731,(R Z6198 u94 94),Z1731,Z1731⟩,⟨(R u113 Z2558 113),(R Z7646 u40 40),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3671⟩,⟨⟨(R u84 Z1016 84),Z5020,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1949,(R (R Z6578 u40 40) u94 94),Z1949,Z1949⟩,Z2818,Z3863⟩⟩,⟨⟨⟨(R u84 Z183 84),Z4232,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u90 Z1283 90),Z5692,(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨(R u107 Z2226 107),(R (R (R Z7026 u40 40) u64 64) u128 128),(R u107 Z2226 107),(R u107 Z2226 107)⟩,(R Z3101 u128 128)⟩,⟨⟨(R u90 (R u78 Z491 78) 90),Z4648,(R u90 (R u78 Z491 78) 90),(R u90 (R u78 Z491 78) 90)⟩,⟨Z1572,Z5831,Z1572,Z1572⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z7414 u94 94),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,Z3437⟩,⟨⟨(R Z746 u16 16),(R Z4869 u72 72),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1779,Z6300,Z1779,Z1779⟩,⟨(R Z2651 u20 20),(R Z7734 u94 94),(R Z2651 u20 20),(R Z2651 u20 20)⟩,Z3716⟩,⟨⟨(R u84 Z1038 84),Z5041,(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨(R Z1993 u110 110),(R Z6658 u40 40),(R Z1993 u110 110),(R Z1993 u110 110)⟩,Z2847,Z3954⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4023 u72 72),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u22 Z1109 22),Z5269,(R u22 Z1109 22),(R u22 Z1109 22)⟩,⟨Z2078,Z6810,Z2078,Z2078⟩,Z2946⟩,⟨⟨(R u22 Z263 22),Z4500,(R u22 Z263 22),(R u22 Z263 22)⟩,⟨Z1385,Z5765,Z1385,Z1385⟩,⟨(R u43 Z2247 43),(R (R Z7172 u64 64) u128 128),(R u43 Z2247 43),(R u43 Z2247 43)⟩,(R Z3232 u64 64)⟩,⟨⟨(R u107 Z547 107),Z4717,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u87 Z1618 87),(R Z5994 u94 94),(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u113 Z2508 113),(R Z7503 u94 94),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3575⟩,⟨⟨(R u78 Z816 78),(R Z4897 u72 72),(R u78 Z816 78),(R u78 Z816 78)⟩,⟨(R Z1858 u40 40),(R (R Z6446 u64 64) u128 128),(R Z1858 u40 40),(R Z1858 u40 40)⟩,⟨(R u113 Z2708 113),(R (R (R Z7793 u64 64) u94 94) u128 128),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3793⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4056,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u87 Z1182 87),Z5295,(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨(R u45 (R u43 Z2114 43) 45),(R (R Z6926 u16 16) u40 40),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,(R u43 Z3005 43)⟩,⟨⟨(R u87 Z342 87),Z4574,(R u87 Z342 87),(R u87 Z342 87)⟩,⟨(R u90 Z1443 90),Z5787,(R u90 Z1443 90),(R u90 Z1443 90)⟩,⟨Z2294,(R Z7321 u16 16),Z2294,Z2294⟩,Z3327⟩,⟨⟨(R Z591 u16 16),(R Z4750 u72 72),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R (R Z1673 u94 94) u128 128),Z6094,(R (R Z1673 u94 94) u128 128),(R (R Z1673 u94 94) u128 128)⟩,⟨(R u49 Z2529 49),Z7607,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3633⟩,⟨⟨Z936,Z4996,Z936,Z936⟩,⟨Z1890,(R (R Z6492 u64 64) u128 128),Z1890,Z1890⟩,⟨(R u126 Z2771 126),(R (R (R Z7842 u40 40) u64 64) u128 128),(R u126 Z2771 126),(R u126 Z2771 126)⟩,Z3830⟩⟩,⟨⟨⟨Z139,Z4107,Z139,Z139⟩,⟨Z1201,Z5671,Z1201,Z1201⟩,⟨(R u43 Z2210 43),(R (R Z6981 u64 64) u128 128),(R u43 Z2210 43),(R u43 Z2210 43)⟩,Z3052⟩,⟨⟨Z429,Z4610,Z429,Z429⟩,⟨(R u29 Z1467 29),Z5811,(R u29 Z1467 29),(R u29 Z1467 29)⟩,⟨(R u109 Z2324 109),(R (R Z7371 u16 16) u40 40),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3394⟩,⟨⟨(R u109 Z657 109),(R Z4845 u72 72),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1746,(R Z6244 u16 16),Z1746,Z1746⟩,⟨(R u49 Z2579 49),(R (R Z7654 u40 40) u94 94),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3677⟩,⟨⟨(R u84 Z1022 84),Z5025,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R Z1965 u40 40),(R Z6590 u94 94),(R Z1965 u40 40),(R Z1965 u40 40)⟩,(R u87 Z2822 87),Z3875⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4240,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u90 Z1341 90),Z5698,(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨(R u107 Z2230 107),(R (R Z7036 u64 64) u128 128),(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z3105⟩,⟨⟨(R u78 Z498 78),Z4669,(R u78 Z498 78),(R u78 Z498 78)⟩,⟨Z1578,Z5840,Z1578,Z1578⟩,⟨Z2435,(R Z7425 u94 94),Z2435,Z2435⟩,Z3463⟩,⟨⟨Z750,(R Z4873 u72 72),Z750,Z750⟩,⟨(R u43 Z1789 43),(R Z6316 u94 94),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u84 Z2661 84),(R Z7748 u40 40),(R u84 Z2661 84),(R u84 Z2661 84)⟩,Z3733⟩,⟨⟨Z1042,Z5046,Z1042,Z1042⟩,⟨Z2008,(R (R Z6708 u64 64) u128 128),Z2008,Z2008⟩,(R (R Z2866 u40 40) u64 64),(R Z3976 u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4003 u72 72),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u22 Z1098 22),Z5053,(R u22 Z1098 22),(R u22 Z1098 22)⟩,⟨Z2022,(R Z6725 u40 40),Z2022,Z2022⟩,Z2876⟩,⟨⟨(R u65 Z226 65),Z4476,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u90 Z1349 90),Z5706,(R u90 Z1349 90),(R u90 Z1349 90)⟩,⟨(R u107 Z2236 107),(R Z7101 u40 40),(R u107 Z2236 107),(R u107 Z2236 107)⟩,(R u126 (R u109 Z3137 109) 126)⟩,⟨⟨(R u90 Z505 90),Z4684,(R u90 Z505 90),(R u90 Z505 90)⟩,⟨(R u29 Z1588 29),Z5853,(R u29 Z1588 29),(R u29 Z1588 29)⟩,⟨(R (R (R Z2460 u16 16) u40 40) u64 64),(R Z7457 u94 94),(R (R (R Z2460 u16 16) u40 40) u64 64),(R (R (R Z2460 u16 16) u40 40) u64 64)⟩,Z3489⟩,⟨⟨Z773,(R Z4880 u72 72),Z773,Z773⟩,⟨Z1807,(R (R Z6346 u64 64) u128 128),Z1807,Z1807⟩,⟨(R u84 Z2669 84),(R (R Z7765 u64 64) u128 128),(R u84 Z2669 84),(R u84 Z2669 84)⟩,Z3758⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4032 u72 72),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u22 Z1114 22),Z5274,(R u22 Z1114 22),(R u22 Z1114 22)⟩,⟨Z2087,(R (R (R Z6855 u64 64) u94 94) u128 128),Z2087,Z2087⟩,(R (R Z2972 u26 26) u62 62)⟩,⟨⟨(R (R Z296 u72 72) u86 86),Z4558,(R (R Z296 u72 72) u86 86),(R (R Z296 u72 72) u86 86)⟩,⟨Z1411,Z5771,Z1411,Z1411⟩,⟨(R u43 Z2252 43),(R (R Z7237 u64 64) u128 128),(R u43 Z2252 43),(R u43 Z2252 43)⟩,(R Z3258 u128 128)⟩,⟨⟨(R u107 Z557 107),Z4728,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1630,Z6054,Z1630,Z1630⟩,⟨(R u113 Z2514 113),(R Z7569 u94 94),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3589⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4928,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1870,(R Z6458 u94 94),Z1870,Z1870⟩,⟨(R u113 Z2719 113),(R (R Z7814 u64 64) u128 128),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3810⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4083,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u87 Z1188 87),Z5306,(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6939,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,(R u43 Z3018 43)⟩,⟨⟨(R Z348 u72 72),Z4586,(R Z348 u72 72),(R Z348 u72 72)⟩,⟨Z1449,Z5796,Z1449,Z1449⟩,⟨(R u45 Z2306 45),(R Z7328 u16 16),(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3352⟩,⟨⟨Z614,(R Z4777 u72 72),Z614,Z614⟩,⟨Z1678,(R Z6134 u94 94),Z1678,Z1678⟩,⟨(R u113 Z2550 113),(R Z7621 u40 40),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3644⟩,⟨⟨(R u87 (R u84 Z967 84) 87),Z5012,(R u87 (R u84 Z967 84) 87),(R u87 (R u84 Z967 84) 87)⟩,⟨(R u45 Z1905 45),(R Z6536 u94 94),(R u45 Z1905 45),(R u45 Z1905 45)⟩,Z2795,Z3848⟩⟩,⟨⟨⟨Z159,Z4208,Z159,Z159⟩,⟨(R u87 (R u84 Z1232 84) 87),Z5679,(R u87 (R u84 Z1232 84) 87),(R u87 (R u84 Z1232 84) 87)⟩,⟨(R u43 Z2218 43),Z7009,(R u43 Z2218 43),(R u43 Z2218 43)⟩,(R Z3075 u64 64)⟩,⟨⟨Z463,Z4628,Z463,Z463⟩,⟨(R u29 Z1477 29),Z5822,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2330 45),(R (R Z7383 u16 16) u40 40),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3413⟩,⟨⟨(R u78 Z708 78),(R Z4861 u72 72),(R u78 Z708 78),(R u78 Z708 78)⟩,⟨Z1756,(R (R Z6258 u16 16) u94 94),Z1756,Z1756⟩,⟨(R u113 Z2614 113),(R (R Z7672 u64 64) u128 128),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3684⟩,⟨⟨(R u84 Z1029 84),Z5032,(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨Z1979,(R (R (R Z6600 u64 64) u94 94) u128 128),Z1979,Z1979⟩,(R u87 Z2831 87),Z3884⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4011 u72 72),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u22 Z1102 22),Z5250,(R u22 Z1102 22),(R u22 Z1102 22)⟩,⟨Z2043,(R (R Z6770 u16 16) u94 94),Z2043,Z2043⟩,Z2885⟩,⟨⟨(R u65 Z233 65),Z4488,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R (R u90 Z1356 90) u94 94),Z5756,(R (R u90 Z1356 90) u94 94),(R (R u90 Z1356 90) u94 94)⟩,⟨(R u107 Z2240 107),(R (R Z7151 u64 64) u128 128),(R u107 Z2240 107),(R u107 Z2240 107)⟩,(R u126 Z3189 126)⟩,⟨⟨(R u43 Z521 43),Z4692,(R u43 Z521 43),(R u43 Z521 43)⟩,⟨Z1605,Z5859,Z1605,Z1605⟩,⟨(R (R Z2484 u110 110) u128 128),(R (R (R Z7478 u40 40) u64 64) u128 128),(R (R Z2484 u110 110) u128 128),(R (R Z2484 u110 110) u128 128)⟩,Z3500⟩,⟨⟨(R u78 Z804 78),(R Z4888 u72 72),(R u78 Z804 78),(R u78 Z804 78)⟩,⟨(R u107 Z1827 107),Z6386,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u84 Z2673 84),(R (R Z7776 u40 40) u94 94),(R u84 Z2673 84),(R u84 Z2673 84)⟩,Z3762⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4038 u72 72),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u87 Z1175 87),Z5280,(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨(R Z2097 u72 72),(R Z6870 u40 40),(R Z2097 u72 72),(R Z2097 u72 72)⟩,(R u126 Z2984 126)⟩,⟨⟨Z309,Z4566,Z309,Z309⟩,⟨Z1420,Z5776,Z1420,Z1420⟩,⟨(R u107 Z2272 107),(R Z7294 u16 16),(R u107 Z2272 107),(R u107 Z2272 107)⟩,Z3263⟩,⟨⟨Z567,(R Z4742 u72 72),Z567,Z567⟩,⟨(R (R Z1648 u16 16) u64 64),(R Z6066 u94 94),(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨(R u113 Z2520 113),(R (R Z7587 u64 64) u128 128),(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3614⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4933,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1882,(R Z6470 u40 40),Z1882,Z1882⟩,⟨Z2734,(R (R Z7826 u64 64) u128 128),Z2734,Z2734⟩,Z3821⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4092,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u87 Z1193 87),Z5663,(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z2177,(R (R Z6958 u64 64) u128 128),Z2177,Z2177⟩,(R u107 Z3035 107)⟩,⟨⟨Z365,Z4600,Z365,Z365⟩,⟨(R u90 (R u84 Z1453 84) 90),Z5801,(R u90 (R u84 Z1453 84) 90),(R u90 (R u84 Z1453 84) 90)⟩,⟨(R u45 Z2310 45),(R (R (R Z7342 u16 16) u64 64) u128 128),(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3372⟩,⟨⟨Z618,(R Z4781 u72 72),Z618,Z618⟩,⟨(R u113 (R u65 Z1714 65) 113),Z6156,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2555 113),(R (R Z7631 u64 64) u128 128),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3653⟩,⟨⟨(R u84 Z971 84),Z5016,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨(R u109 Z1931 109),(R Z6570 u94 94),(R u109 Z1931 109),(R u109 Z1931 109)⟩,(R Z2813 u23 23),Z3860⟩⟩,⟨⟨⟨(R u84 Z177 84),Z4220,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨Z1254,Z5686,Z1254,Z1254⟩,⟨(R u43 Z2223 43),(R Z7016 u40 40),(R u43 Z2223 43),(R u43 Z2223 43)⟩,Z3082⟩,⟨⟨(R (R Z484 u14 14) u26 26),Z4645,(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨(R u29 Z1490 29),Z5827,(R u29 Z1490 29),(R u29 Z1490 29)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R (R (R Z7391 u16 16) u64 64) u128 128),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3432⟩,⟨⟨(R (R (R u78 Z722 78) u94 94) u110 110),(R Z4865 u72 72),(R (R (R u78 Z722 78) u94 94) u110 110),(R (R (R u78 Z722 78) u94 94) u110 110)⟩,⟨Z1774,(R Z6280 u16 16),Z1774,Z1774⟩,⟨Z2639,(R (R Z7687 u64 64) u128 128),Z2639,Z2639⟩,Z3708⟩,⟨⟨(R u84 Z1034 84),Z5037,(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨Z1988,(R (R Z6628 u64 64) u128 128),Z1988,Z1988⟩,Z2840,Z3898⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4018 u72 72),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u22 Z1106 22),Z5255,(R u22 Z1106 22),(R u22 Z1106 22)⟩,⟨Z2048,Z6786,Z2048,Z2048⟩,Z2916⟩,⟨⟨Z247,Z4495,Z247,Z247⟩,⟨Z1362,Z5762,Z1362,Z1362⟩,⟨(R u43 Z2244 43),(R (R (R Z7162 u40 40) u64 64) u128 128),(R u43 Z2244 43),(R u43 Z2244 43)⟩,(R u126 (R (R Z3209 u94 94) u110 110) 126)⟩,⟨⟨(R u43 Z531 43),Z4706,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R u87 Z1615 87),Z5867,(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨(R u49 Z2505 49),Z7489,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3528⟩,⟨⟨Z810,(R Z4893 u72 72),Z810,Z810⟩,⟨Z1841,(R Z6426 u40 40),Z1841,Z1841⟩,⟨(R u49 Z2682 49),(R (R Z7783 u40 40) u94 94),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3767⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4046 u72 72),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u87 Z1179 87),Z5286,(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨(R Z2101 u72 72),(R (R Z6882 u64 64) u128 128),(R Z2101 u72 72),(R Z2101 u72 72)⟩,(R u126 (R u90 Z2991 90) 126)⟩,⟨⟨(R Z326 u23 23),Z4571,(R Z326 u23 23),(R Z326 u23 23)⟩,⟨(R u90 Z1440 90),Z5782,(R u90 Z1440 90),(R u90 Z1440 90)⟩,⟨(R u107 Z2276 107),(R Z7303 u16 16),(R u107 Z2276 107),(R u107 Z2276 107)⟩,Z3323⟩,⟨⟨(R Z588 u16 16),(R Z4746 u72 72),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1657,Z6074,Z1657,Z1657⟩,⟨(R u49 Z2525 49),(R Z7601 u94 94),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3619⟩,⟨⟨(R (R Z907 u20 20) u26 26),Z4993,(R (R Z907 u20 20) u26 26),(R (R Z907 u20 20) u26 26)⟩,⟨Z1887,Z6480,Z1887,Z1887⟩,⟨(R Z2755 u62 62),(R (R (R Z7836 u40 40) u64 64) u128 128),(R Z2755 u62 62),(R Z2755 u62 62)⟩,Z3827⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4104,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u87 Z1197 87),Z5667,(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨(R Z2203 u110 110),(R (R Z6970 u64 64) u128 128),(R Z2203 u110 110),(R Z2203 u110 110)⟩,(R u107 Z3044 107)⟩,⟨⟨(R (R Z379 u16 16) u40 40),Z4604,(R (R Z379 u16 16) u40 40),(R (R Z379 u16 16) u40 40)⟩,⟨(R u84 Z1457 84),Z5806,(R u84 Z1457 84),(R u84 Z1457 84)⟩,⟨(R u109 Z2321 109),(R (R (R Z7364 u16 16) u40 40) u94 94),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3388⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R Z4841 u72 72),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1742,Z6204,Z1742,Z1742⟩,⟨Z2575,(R (R Z7651 u64 64) u128 128),Z2575,Z2575⟩,Z3672⟩,⟨⟨(R u84 Z1018 84),Z5022,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1960,(R Z6582 u94 94),Z1960,Z1960⟩,Z2819,Z3864⟩⟩,⟨⟨⟨(R u84 Z187 84),Z4234,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u90 Z1284 90),Z5693,(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨(R u107 Z2227 107),(R (R Z7030 u64 64) u128 128),(R u107 Z2227 107),(R u107 Z2227 107)⟩,Z3102⟩,⟨⟨(R u78 Z492 78),Z4652,(R u78 Z492 78),(R u78 Z492 78)⟩,⟨(R u29 Z1573 29),Z5834,(R u29 Z1573 29),(R u29 Z1573 29)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z7417 u40 40),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3439⟩,⟨⟨(R Z747 u16 16),(R Z4870 u72 72),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1780,Z6302,Z1780,Z1780⟩,⟨(R Z2652 u20 20),(R (R Z7735 u40 40) u94 94),(R Z2652 u20 20),(R Z2652 u20 20)⟩,Z3719⟩,⟨⟨(R u84 Z1039 84),Z5042,(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨(R Z1994 u110 110),(R Z6662 u40 40),(R Z1994 u110 110),(R Z1994 u110 110)⟩,(R (R Z2861 u40 40) u64 64),Z3970⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4026 u72 72),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u22 Z1110 22),Z5270,(R u22 Z1110 22),(R u22 Z1110 22)⟩,⟨Z2080,(R Z6812 u40 40),Z2080,Z2080⟩,Z2949⟩,⟨⟨(R u22 Z266 22),Z4504,(R u22 Z266 22),(R u22 Z266 22)⟩,⟨Z1407,Z5767,Z1407,Z1407⟩,⟨(R u43 Z2248 43),(R Z7175 u16 16),(R u43 Z2248 43),(R u43 Z2248 43)⟩,(R Z3234 u64 64)⟩,⟨⟨(R u107 Z548 107),Z4718,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R Z1621 u93 93),Z6030,(R Z1621 u93 93),(R Z1621 u93 93)⟩,⟨(R u113 Z2509 113),(R (R Z7533 u40 40) u94 94),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3578⟩,⟨⟨(R u78 Z819 78),(R Z4898 u72 72),(R u78 Z819 78),(R u78 Z819 78)⟩,⟨(R Z1859 u40 40),(R (R Z6448 u64 64) u128 128),(R Z1859 u40 40),(R Z1859 u40 40)⟩,⟨(R u113 Z2712 113),(R (R (R Z7795 u64 64) u94 94) u128 128),(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3794⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4074,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u87 Z1183 87),Z5298,(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨(R u45 (R u43 Z2115 43) 45),Z6933,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,(R u43 Z3007 43)⟩,⟨⟨(R u87 Z343 87),Z4575,(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R u84 Z1444 84),Z5789,(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u45 Z2297 45),(R Z7322 u16 16),(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3328⟩,⟨⟨Z592,(R Z4772 u72 72),Z592,Z592⟩,⟨(R (R Z1674 u94 94) u128 128),(R (R Z6098 u64 64) u128 128),(R (R Z1674 u94 94) u128 128),(R (R Z1674 u94 94) u128 128)⟩,⟨(R u49 Z2530 49),(R Z7612 u40 40),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3635⟩,⟨⟨(R (R Z957 u20 20) u23 23),Z4997,(R (R Z957 u20 20) u23 23),(R (R Z957 u20 20) u23 23)⟩,⟨(R u45 Z1892 45),(R Z6498 u94 94),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u126 Z2774 126),(R (R Z7845 u64 64) u128 128),(R u126 Z2774 126),(R u126 Z2774 126)⟩,Z3831⟩⟩,⟨⟨⟨Z141,Z4108,Z141,Z141⟩,⟨(R u22 Z1215 22),Z5673,(R u22 Z1215 22),(R u22 Z1215 22)⟩,⟨(R u43 Z2212 43),(R (R Z6991 u64 64) u128 128),(R u43 Z2212 43),(R u43 Z2212 43)⟩,Z3054⟩,⟨⟨(R u65 Z434 65),Z4612,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u29 Z1468 29),Z5813,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2325 109),(R (R (R Z7376 u16 16) u64 64) u128 128),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3395⟩,⟨⟨(R u109 Z659 109),(R Z4846 u72 72),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1748,(R Z6246 u16 16),Z1748,Z1748⟩,⟨(R u49 Z2588 49),(R Z7656 u94 94),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3679⟩,⟨⟨(R u84 Z1025 84),Z5026,(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨(R Z1966 u40 40),(R Z6594 u94 94),(R Z1966 u40 40),(R Z1966 u40 40)⟩,(R u87 Z2823 87),Z3880⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4242,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u90 Z1342 90),Z5699,(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨(R u107 Z2232 107),(R Z7058 u16 16),(R u107 Z2232 107),(R u107 Z2232 107)⟩,(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨(R u90 Z499 90),Z4672,(R u90 Z499 90),(R u90 Z499 90)⟩,⟨Z1579,Z5842,Z1579,Z1579⟩,⟨(R (R Z2456 u40 40) u64 64),Z7430,(R (R Z2456 u40 40) u64 64),(R (R Z2456 u40 40) u64 64)⟩,Z3464⟩,⟨⟨Z756,(R Z4875 u72 72),Z756,Z756⟩,⟨(R u43 Z1792 43),Z6318,(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u84 Z2663 84),(R (R Z7753 u64 64) u128 128),(R u84 Z2663 84),(R u84 Z2663 84)⟩,Z3735⟩,⟨⟨(R u29 (R u22 Z1050 22) 29),Z5047,(R u29 (R u22 Z1050 22) 29),(R u29 (R u22 Z1050 22) 29)⟩,⟨(R Z2017 u40 40),(R (R Z6712 u64 64) u128 128),(R Z2017 u40 40),(R Z2017 u40 40)⟩,Z2867,(R Z3982 u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z4004 u72 72),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u22 Z1099 22),Z5055,(R u22 Z1099 22),(R u22 Z1099 22)⟩,⟨Z2025,(R (R Z6730 u64 64) u128 128),Z2025,Z2025⟩,Z2878⟩,⟨⟨(R u65 Z227 65),Z4478,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u90 Z1353 90),Z5753,(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨(R u107 Z2237 107),(R (R Z7117 u64 64) u128 128),(R u107 Z2237 107),(R u107 Z2237 107)⟩,(R u126 (R u109 Z3139 109) 126)⟩,⟨⟨Z512,Z4689,Z512,Z512⟩,⟨Z1591,Z5854,Z1591,Z1591⟩,⟨Z2479,(R (R (R Z7460 u64 64) u94 94) u128 128),Z2479,Z2479⟩,Z3493⟩,⟨⟨Z774,(R Z4882 u72 72),Z774,Z774⟩,⟨(R u107 Z1815 107),(R (R Z6348 u64 64) u128 128),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u84 Z2670 84),(R (R Z7767 u64 64) u128 128),(R u84 Z2670 84),(R u84 Z2670 84)⟩,Z3759⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4034 u72 72),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u22 Z1115 22),Z5276,(R u22 Z1115 22),(R u22 Z1115 22)⟩,⟨Z2089,(R (R Z6862 u64 64) u128 128),Z2089,Z2089⟩,(R u126 Z2973 126)⟩,⟨⟨Z300,Z4560,Z300,Z300⟩,⟨Z1412,Z5773,Z1412,Z1412⟩,⟨(R u107 Z2269 107),(R (R Z7256 u64 64) u128 128),(R u107 Z2269 107),(R u107 Z2269 107)⟩,(R Z3260 u128 128)⟩,⟨⟨(R u107 Z558 107),(R Z4734 u72 72),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1636,Z6056,Z1636,Z1636⟩,⟨(R u113 Z2515 113),(R Z7572 u40 40),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3591⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4929,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1876,(R Z6460 u94 94),Z1876,Z1876⟩,⟨(R u113 Z2720 113),(R Z7818 u40 40),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3811⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4084,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u87 Z1189 87),Z5307,(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z2155,Z6942,Z2155,Z2155⟩,(R u107 Z3028 107)⟩,⟨⟨Z354,Z4588,Z354,Z354⟩,⟨(R u90 (R u84 Z1450 84) 90),Z5797,(R u90 (R u84 Z1450 84) 90),(R u90 (R u84 Z1450 84) 90)⟩,⟨(R u45 Z2307 45),(R (R (R Z7331 u16 16) u64 64) u128 128),(R u45 Z2307 45),(R u45 Z2307 45)⟩,Z3353⟩,⟨⟨Z615,(R Z4778 u72 72),Z615,Z615⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z6136 u94 94),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2551 113),(R (R (R Z7622 u40 40) u64 64) u128 128),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3649⟩,⟨⟨(R u87 (R u84 Z968 84) 87),Z5013,(R u87 (R u84 Z968 84) 87),(R u87 (R u84 Z968 84) 87)⟩,⟨(R u109 Z1918 109),Z6540,(R u109 Z1918 109),(R u109 Z1918 109)⟩,Z2801,Z3854⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4214,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u87 (R u84 Z1234 84) 87),Z5681,(R u87 (R u84 Z1234 84) 87),(R u87 (R u84 Z1234 84) 87)⟩,⟨(R u43 Z2219 43),Z7011,(R u43 Z2219 43),(R u43 Z2219 43)⟩,Z3076⟩,⟨⟨Z474,Z4632,Z474,Z474⟩,⟨(R u29 Z1478 29),Z5823,(R u29 Z1478 29),(R u29 Z1478 29)⟩,⟨(R u45 Z2331 45),(R (R Z7385 u16 16) u40 40),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3417⟩,⟨⟨(R (R u78 Z719 78) u110 110),(R Z4862 u72 72),(R (R u78 Z719 78) u110 110),(R (R u78 Z719 78) u110 110)⟩,⟨Z1768,(R (R Z6260 u16 16) u94 94),Z1768,Z1768⟩,⟨Z2626,(R (R (R Z7677 u40 40) u64 64) u128 128),Z2626,Z2626⟩,Z3686⟩,⟨⟨(R u84 Z1030 84),Z5033,(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z1981,(R Z6606 u40 40),Z1981,Z1981⟩,(R u87 Z2832 87),Z3885⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4012 u72 72),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u22 Z1103 22),Z5252,(R u22 Z1103 22),(R u22 Z1103 22)⟩,⟨Z2044,(R Z6776 u16 16),Z2044,Z2044⟩,Z2889⟩,⟨⟨(R u65 Z237 65),Z4492,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R (R u90 Z1358 90) u94 94),Z5757,(R (R u90 Z1358 90) u94 94),(R (R u90 Z1358 90) u94 94)⟩,⟨(R u107 Z2241 107),(R Z7152 u40 40),(R u107 Z2241 107),(R u107 Z2241 107)⟩,(R (R u126 (R Z3205 u110 110) 126) u128 128)⟩,⟨⟨(R u43 Z522 43),Z4694,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R u87 Z1606 87),Z5861,(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R (R Z2485 u110 110) u128 128),(R (R Z7482 u64 64) u128 128),(R (R Z2485 u110 110) u128 128),(R (R Z2485 u110 110) u128 128)⟩,Z3501⟩,⟨⟨(R u78 Z806 78),(R Z4889 u72 72),(R u78 Z806 78),(R u78 Z806 78)⟩,⟨(R u107 Z1828 107),Z6404,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u84 Z2674 84),(R Z7777 u94 94),(R u84 Z2674 84),(R u84 Z2674 84)⟩,Z3763⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4039 u72 72),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u87 Z1176 87),Z5281,(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨(R Z2098 u72 72),(R (R (R Z6873 u40 40) u64 64) u128 128),(R Z2098 u72 72),(R Z2098 u72 72)⟩,(R u126 (R u90 Z2985 90) 126)⟩,⟨⟨Z315,Z4568,Z315,Z315⟩,⟨Z1423,Z5778,Z1423,Z1423⟩,⟨(R u107 Z2273 107),(R Z7295 u16 16),(R u107 Z2273 107),(R u107 Z2273 107)⟩,Z3317⟩,⟨⟨Z579,(R Z4743 u72 72),Z579,Z579⟩,⟨(R (R Z1649 u16 16) u64 64),(R Z6068 u94 94),(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,⟨(R u113 Z2521 113),(R Z7591 u40 40),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3616⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4934,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1884,(R Z6472 u40 40),Z1884,Z1884⟩,⟨Z2737,(R (R Z7829 u64 64) u128 128),Z2737,Z2737⟩,Z3823⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4096,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u87 Z1194 87),Z5664,(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z2178,Z6959,Z2178,Z2178⟩,(R u107 Z3037 107)⟩,⟨⟨(R (R Z375 u16 16) u40 40),Z4601,(R (R Z375 u16 16) u40 40),(R (R Z375 u16 16) u40 40)⟩,⟨(R u90 (R u84 Z1454 84) 90),Z5802,(R u90 (R u84 Z1454 84) 90),(R u90 (R u84 Z1454 84) 90)⟩,⟨(R u45 Z2311 45),(R (R Z7344 u16 16) u94 94),(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z3373⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z4783 u72 72),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z6168 u64 64) u128 128),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2556 113),(R Z7634 u94 94),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3654⟩,⟨⟨(R u87 Z979 87),Z5017,(R u87 Z979 87),(R u87 Z979 87)⟩,⟨Z1939,(R Z6572 u94 94),Z1939,Z1939⟩,Z2815,Z3861⟩⟩,⟨⟨⟨(R u84 Z181 84),Z4224,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u29 Z1267 29),Z5689,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u43 Z2224 43),(R (R Z7021 u64 64) u128 128),(R u43 Z2224 43),(R u43 Z2224 43)⟩,(R Z3099 u128 128)⟩,⟨⟨(R (R Z485 u14 14) u26 26),Z4646,(R (R Z485 u14 14) u26 26),(R (R Z485 u14 14) u26 26)⟩,⟨(R u29 Z1492 29),Z5828,(R u29 Z1492 29),(R u29 Z1492 29)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R (R (R Z7396 u16 16) u64 64) u128 128),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3434⟩,⟨⟨(R (R (R u78 Z723 78) u94 94) u110 110),(R Z4867 u72 72),(R (R (R u78 Z723 78) u94 94) u110 110),(R (R (R u78 Z723 78) u94 94) u110 110)⟩,⟨Z1775,(R (R (R Z6292 u16 16) u64 64) u128 128),Z1775,Z1775⟩,⟨Z2645,(R (R (R Z7704 u64 64) u94 94) u128 128),Z2645,Z2645⟩,Z3710⟩,⟨⟨(R u84 Z1036 84),Z5038,(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨(R Z1990 u110 110),(R Z6630 u40 40),(R Z1990 u110 110),(R Z1990 u110 110)⟩,Z2841,Z3906⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4019 u72 72),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u22 Z1107 22),Z5257,(R u22 Z1107 22),(R u22 Z1107 22)⟩,⟨Z2076,(R (R Z6792 u64 64) u128 128),Z2076,Z2076⟩,(R u113 Z2928 113)⟩,⟨⟨Z251,Z4496,Z251,Z251⟩,⟨Z1383,Z5763,Z1383,Z1383⟩,⟨(R u43 Z2245 43),Z7164,(R u43 Z2245 43),(R u43 Z2245 43)⟩,(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128)⟩,⟨⟨(R u107 Z542 107),Z4708,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u87 Z1616 87),Z5870,(R u87 Z1616 87),(R u87 Z1616 87)⟩,⟨(R u113 Z2506 113),(R Z7495 u40 40),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3553⟩,⟨⟨Z813,(R Z4894 u72 72),Z813,Z813⟩,⟨Z1847,(R Z6428 u40 40),Z1847,Z1847⟩,⟨(R u49 Z2688 49),(R (R (R (R Z7786 u40 40) u64 64) u94 94) u128 128),(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z3773⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4047 u72 72),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u87 Z1180 87),Z5289,(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6893,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,Z2999⟩,⟨⟨(R u87 Z340 87),Z4572,(R u87 Z340 87),(R u87 Z340 87)⟩,⟨(R u90 (R u84 Z1441 84) 90),Z5783,(R u90 (R u84 Z1441 84) 90),(R u90 (R u84 Z1441 84) 90)⟩,⟨(R u107 Z2277 107),(R (R (R Z7306 u16 16) u64 64) u128 128),(R u107 Z2277 107),(R u107 Z2277 107)⟩,Z3325⟩,⟨⟨Z589,(R Z4747 u72 72),Z589,Z589⟩,⟨Z1659,Z6082,Z1659,Z1659⟩,⟨(R u49 Z2526 49),(R (R (R Z7604 u64 64) u94 94) u128 128),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3620⟩,⟨⟨(R u90 (R u84 Z923 84) 90),Z4994,(R u90 (R u84 Z923 84) 90),(R u90 (R u84 Z923 84) 90)⟩,⟨Z1888,Z6486,Z1888,Z1888⟩,⟨(R u126 Z2762 126),(R (R (R Z7839 u40 40) u64 64) u128 128),(R u126 Z2762 126),(R u126 Z2762 126)⟩,Z3828⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4105,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u87 Z1198 87),Z5668,(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨(R Z2204 u110 110),(R Z6973 u94 94),(R Z2204 u110 110),(R Z2204 u110 110)⟩,(R u107 Z3045 107)⟩,⟨⟨Z406,Z4606,Z406,Z406⟩,⟨Z1458,Z5808,Z1458,Z1458⟩,⟨(R u109 Z2322 109),(R (R Z7366 u16 16) u94 94),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3392⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R Z4843 u72 72),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1744,(R Z6234 u16 16),Z1744,Z1744⟩,⟨(R u49 Z2576 49),(R Z7652 u94 94),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3674⟩,⟨⟨(R u84 Z1019 84),Z5023,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1962,(R Z6586 u94 94),Z1962,Z1962⟩,(R u87 Z2820 87),Z3866⟩⟩,⟨⟨⟨(R Z189 u72 72),Z4236,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R Z1306 u93 93),Z5694,(R Z1306 u93 93),(R Z1306 u93 93)⟩,⟨(R u107 Z2228 107),(R (R Z7033 u64 64) u128 128),(R u107 Z2228 107),(R u107 Z2228 107)⟩,(R Z3103 u128 128)⟩,⟨⟨(R u78 Z496 78),Z4656,(R u78 Z496 78),(R u78 Z496 78)⟩,⟨(R u29 Z1575 29),Z5836,(R u29 Z1575 29),(R u29 Z1575 29)⟩,⟨(R u109 (R u107 Z2420 107) 109),Z7419,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3460⟩,⟨⟨(R Z748 u16 16),(R Z4871 u72 72),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1781,Z6304,Z1781,Z1781⟩,⟨Z2659,(R (R (R Z7740 u64 64) u94 94) u128 128),Z2659,Z2659⟩,Z3721⟩,⟨⟨(R u84 Z1040 84),Z5043,(R u84 Z1040 84),(R u84 Z1040 84)⟩,⟨(R Z1995 u110 110),(R (R (R Z6670 u40 40) u64 64) u128 128),(R Z1995 u110 110),(R Z1995 u110 110)⟩,(R (R Z2864 u40 40) u64 64),(R Z3974 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4028 u72 72),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u22 Z1111 22),Z5271,(R u22 Z1111 22),(R u22 Z1111 22)⟩,⟨Z2081,(R (R Z6817 u64 64) u128 128),Z2081,Z2081⟩,Z2960⟩,⟨⟨(R Z269 u14 14),Z4512,(R Z269 u14 14),(R Z269 u14 14)⟩,⟨Z1408,Z5768,Z1408,Z1408⟩,⟨(R u43 Z2249 43),(R Z7206 u94 94),(R u43 Z2249 43),(R u43 Z2249 43)⟩,(R Z3235 u64 64)⟩,⟨⟨(R u107 Z551 107),Z4720,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1625,(R Z6040 u16 16),Z1625,Z1625⟩,⟨(R u113 Z2511 113),(R (R (R Z7538 u64 64) u94 94) u128 128),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3581⟩,⟨⟨Z822,(R Z4900 u72 72),Z822,Z822⟩,⟨(R Z1862 u40 40),Z6450,(R Z1862 u40 40),(R Z1862 u40 40)⟩,⟨(R u113 Z2713 113),(R (R (R Z7796 u64 64) u94 94) u128 128),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3795⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4076,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u87 Z1184 87),Z5300,(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6934,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,(R u43 Z3009 43)⟩,⟨⟨Z344,Z4576,Z344,Z344⟩,⟨Z1446,Z5790,Z1446,Z1446⟩,⟨(R u45 Z2299 45),(R (R Z7323 u16 16) u94 94),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3337⟩,⟨⟨Z602,(R Z4774 u72 72),Z602,Z602⟩,⟨(R (R Z1675 u94 94) u128 128),(R (R Z6100 u64 64) u128 128),(R (R Z1675 u94 94) u128 128),(R (R Z1675 u94 94) u128 128)⟩,⟨(R u49 Z2531 49),(R (R Z7617 u64 64) u128 128),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3637⟩,⟨⟨(R (R Z958 u20 20) u23 23),Z4998,(R (R Z958 u20 20) u23 23),(R (R Z958 u20 20) u23 23)⟩,⟨(R u45 Z1898 45),Z6504,(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨(R u126 Z2777 126),(R (R Z7847 u64 64) u128 128),(R u126 Z2777 126),(R u126 Z2777 126)⟩,Z3833⟩⟩,⟨⟨⟨Z148,Z4112,Z148,Z148⟩,⟨(R u22 Z1216 22),Z5675,(R u22 Z1216 22),(R u22 Z1216 22)⟩,⟨(R u43 Z2213 43),(R (R Z7000 u64 64) u128 128),(R u43 Z2213 43),(R u43 Z2213 43)⟩,Z3067⟩,⟨⟨(R u65 Z440 65),Z4618,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u29 Z1471 29),Z5815,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 Z2326 109),(R (R Z7377 u16 16) u40 40),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3399⟩,⟨⟨(R u78 Z698 78),(R Z4848 u72 72),(R u78 Z698 78),(R u78 Z698 78)⟩,⟨Z1749,(R Z6248 u16 16),Z1749,Z1749⟩,⟨(R u49 Z2591 49),(R Z7657 u94 94),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3680⟩,⟨⟨(R u84 Z1026 84),Z5028,(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨(R Z1967 u40 40),(R (R (R Z6597 u64 64) u94 94) u128 128),(R Z1967 u40 40),(R Z1967 u40 40)⟩,Z2827,Z3881⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4244,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u90 Z1343 90),Z5701,(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨(R u107 Z2233 107),(R Z7063 u16 16),(R u107 Z2233 107),(R u107 Z2233 107)⟩,(R u45 (R u29 Z3124 29) 45)⟩,⟨⟨(R u90 (R u78 Z502 78) 90),Z4674,(R u90 (R u78 Z502 78) 90),(R u90 (R u78 Z502 78) 90)⟩,⟨Z1582,Z5844,Z1582,Z1582⟩,⟨(R (R Z2457 u16 16) u40 40),(R (R Z7433 u64 64) u128 128),(R (R Z2457 u16 16) u40 40),(R (R Z2457 u16 16) u40 40)⟩,Z3465⟩,⟨⟨Z758,(R Z4877 u72 72),Z758,Z758⟩,⟨(R u43 Z1793 43),Z6320,(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨(R u84 Z2664 84),(R Z7754 u40 40),(R u84 Z2664 84),(R u84 Z2664 84)⟩,Z3739⟩,⟨⟨(R (R Z1093 u86 86) u93 93),Z5048,(R (R Z1093 u86 86) u93 93),(R (R Z1093 u86 86) u93 93)⟩,⟨(R Z2018 u40 40),Z6719,(R Z2018 u40 40),(R Z2018 u40 40)⟩,Z2869,(R Z3983 u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z4009 u72 72),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u22 Z1100 22),Z5248,(R u22 Z1100 22),(R u22 Z1100 22)⟩,⟨Z2032,(R (R Z6747 u64 64) u128 128),Z2032,Z2032⟩,Z2879⟩,⟨⟨(R u65 Z231 65),Z4480,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R (R u90 Z1354 90) u94 94),Z5754,(R (R u90 Z1354 90) u94 94),(R (R u90 Z1354 90) u94 94)⟩,⟨(R u107 Z2238 107),(R (R Z7139 u40 40) u94 94),(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R u109 Z3143 109)⟩,⟨⟨(R u43 Z516 43),Z4690,(R u43 Z516 43),(R u43 Z516 43)⟩,⟨(R u87 Z1603 87),Z5856,(R u87 Z1603 87),(R u87 Z1603 87)⟩,⟨(R (R Z2482 u110 110) u128 128),(R (R Z7473 u64 64) u128 128),(R (R Z2482 u110 110) u128 128),(R (R Z2482 u110 110) u128 128)⟩,Z3496⟩,⟨⟨Z775,(R Z4883 u72 72),Z775,Z775⟩,⟨(R u107 Z1818 107),Z6354,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨Z2671,(R (R Z7768 u64 64) u128 128),Z2671,Z2671⟩,Z3760⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4035 u72 72),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u22 Z1118 22),Z5278,(R u22 Z1118 22),(R u22 Z1118 22)⟩,⟨Z2092,(R (R Z6868 u64 64) u128 128),Z2092,Z2092⟩,(R u126 (R u90 Z2979 90) 126)⟩,⟨⟨Z302,Z4562,Z302,Z302⟩,⟨Z1413,Z5774,Z1413,Z1413⟩,⟨(R u107 Z2270 107),(R (R (R Z7264 u64 64) u94 94) u128 128),(R u107 Z2270 107),(R u107 Z2270 107)⟩,(R Z3261 u128 128)⟩,⟨⟨Z559,(R Z4739 u72 72),Z559,Z559⟩,⟨(R Z1646 u16 16),Z6058,(R Z1646 u16 16),(R Z1646 u16 16)⟩,⟨(R u113 Z2516 113),Z7574,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3595⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4931,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1879,Z6464,Z1879,Z1879⟩,⟨(R u113 Z2725 113),(R Z7819 u40 40),(R u113 Z2725 113),(R u113 Z2725 113)⟩,Z3818⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4086,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u87 Z1190 87),Z5309,(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2175,(R (R Z6945 u64 64) u128 128),Z2175,Z2175⟩,(R u107 Z3031 107)⟩,⟨⟨Z356,Z4592,Z356,Z356⟩,⟨(R u90 Z1451 90),Z5798,(R u90 Z1451 90),(R u90 Z1451 90)⟩,⟨(R u45 Z2308 45),(R (R Z7334 u16 16) u94 94),(R u45 Z2308 45),(R u45 Z2308 45)⟩,Z3357⟩,⟨⟨Z616,(R Z4779 u72 72),Z616,Z616⟩,⟨(R u49 (R u1 Z1694 1) 49),Z6140,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u113 Z2553 113),(R (R Z7626 u64 64) u128 128),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3651⟩,⟨⟨(R u87 (R u84 Z969 84) 87),Z5014,(R u87 (R u84 Z969 84) 87),(R u87 (R u84 Z969 84) 87)⟩,⟨(R u109 Z1925 109),Z6554,(R u109 Z1925 109),(R u109 Z1925 109)⟩,Z2804,Z3858⟩⟩,⟨⟨⟨(R u84 Z175 84),Z4216,(R u84 Z175 84),(R u84 Z175 84)⟩,⟨(R u87 Z1236 87),Z5682,(R u87 Z1236 87),(R u87 Z1236 87)⟩,⟨(R u43 Z2221 43),Z7013,(R u43 Z2221 43),(R u43 Z2221 43)⟩,(R Z3077 u64 64)⟩,⟨⟨(R (R Z480 u14 14) u26 26),Z4636,(R (R Z480 u14 14) u26 26),(R (R Z480 u14 14) u26 26)⟩,⟨(R u29 Z1479 29),Z5824,(R u29 Z1479 29),(R u29 Z1479 29)⟩,⟨(R u45 Z2334 45),(R (R (R (R Z7387 u16 16) u40 40) u64 64) u128 128),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3418⟩,⟨⟨(R (R (R u78 Z720 78) u94 94) u110 110),(R Z4863 u72 72),(R (R (R u78 Z720 78) u94 94) u110 110),(R (R (R u78 Z720 78) u94 94) u110 110)⟩,⟨Z1771,(R Z6264 u16 16),Z1771,Z1771⟩,⟨Z2628,(R (R Z7681 u64 64) u128 128),Z2628,Z2628⟩,Z3688⟩,⟨⟨(R u84 Z1031 84),Z5035,(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1982,Z6612,Z1982,Z1982⟩,(R u87 Z2833 87),Z3886⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4015 u72 72),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u22 Z1104 22),Z5253,(R u22 Z1104 22),(R u22 Z1104 22)⟩,⟨Z2046,(R (R (R Z6778 u16 16) u64 64) u128 128),Z2046,Z2046⟩,(R Z2891 u128 128)⟩,⟨⟨(R u65 Z239 65),Z4493,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R (R u90 Z1359 90) u94 94),Z5758,(R (R u90 Z1359 90) u94 94),(R (R u90 Z1359 90) u94 94)⟩,⟨Z2242,(R (R Z7157 u64 64) u128 128),Z2242,Z2242⟩,(R (R u126 (R (R Z3207 u94 94) u110 110) 126) u128 128)⟩,⟨⟨(R u43 Z525 43),Z4696,(R u43 Z525 43),(R u43 Z525 43)⟩,⟨(R u87 Z1607 87),Z5863,(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨(R u49 Z2490 49),(R (R Z7485 u64 64) u128 128),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3505⟩,⟨⟨(R u78 Z807 78),(R Z4890 u72 72),(R u78 Z807 78),(R u78 Z807 78)⟩,⟨(R u107 Z1830 107),(R Z6416 u94 94),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨Z2675,(R (R (R Z7781 u64 64) u94 94) u128 128),Z2675,Z2675⟩,Z3764⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4040 u72 72),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u87 Z1177 87),Z5282,(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨(R Z2099 u72 72),(R (R Z6877 u64 64) u128 128),(R Z2099 u72 72),(R Z2099 u72 72)⟩,(R u90 Z2987 90)⟩,⟨⟨Z318,Z4569,Z318,Z318⟩,⟨Z1432,Z5779,Z1432,Z1432⟩,⟨(R u107 Z2274 107),(R (R Z7298 u16 16) u94 94),(R u107 Z2274 107),(R u107 Z2274 107)⟩,Z3319⟩,⟨⟨(R Z586 u16 16),(R Z4744 u72 72),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R (R Z1650 u16 16) u64 64),Z6070,(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u49 Z2523 49),(R (R Z7596 u64 64) u128 128),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3617⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4936,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1885,Z6474,Z1885,Z1885⟩,⟨Z2746,(R (R Z7831 u64 64) u128 128),Z2746,Z2746⟩,Z3825⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4100,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u87 Z1195 87),Z5665,(R u87 Z1195 87),(R u87 Z1195 87)⟩,⟨Z2201,(R Z6962 u94 94),Z2201,Z2201⟩,(R u107 Z3041 107)⟩,⟨⟨(R (R Z377 u16 16) u40 40),Z4602,(R (R Z377 u16 16) u40 40),(R (R Z377 u16 16) u40 40)⟩,⟨(R u90 Z1455 90),Z5803,(R u90 Z1455 90),(R u90 Z1455 90)⟩,⟨(R u45 Z2312 45),(R Z7345 u16 16),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3375⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R Z4839 u72 72),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z6186,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2557 113),(R (R Z7642 u64 64) u128 128),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3656⟩,⟨⟨(R u87 Z980 87),Z5018,(R u87 Z980 87),(R u87 Z980 87)⟩,⟨Z1943,(R Z6574 u94 94),Z1943,Z1943⟩,(R u87 Z2817 87),Z3862⟩⟩,⟨⟨⟨Z182,Z4228,Z182,Z182⟩,⟨(R Z1278 u26 26),Z5690,(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨(R u43 Z2225 43),(R Z7022 u40 40),(R u43 Z2225 43),(R u43 Z2225 43)⟩,(R Z3100 u128 128)⟩,⟨⟨(R u78 Z486 78),Z4647,(R u78 Z486 78),(R u78 Z486 78)⟩,⟨(R u29 (R u22 Z1521 22) 29),Z5829,(R u29 (R u22 Z1521 22) 29),(R u29 (R u22 Z1521 22) 29)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z7411,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3436⟩,⟨⟨Z724,(R Z4868 u72 72),Z724,Z724⟩,⟨Z1778,Z6298,Z1778,Z1778⟩,⟨(R Z2650 u20 20),(R (R Z7726 u64 64) u128 128),(R Z2650 u20 20),(R Z2650 u20 20)⟩,Z3712⟩,⟨⟨(R u84 Z1037 84),Z5039,(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨(R Z1991 u110 110),(R (R Z6650 u64 64) u128 128),(R Z1991 u110 110),(R Z1991 u110 110)⟩,Z2844,Z3926⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4020 u72 72),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u22 Z1108 22),Z5268,(R u22 Z1108 22),(R u22 Z1108 22)⟩,⟨Z2077,(R (R Z6805 u64 64) u128 128),Z2077,Z2077⟩,Z2942⟩,⟨⟨Z260,Z4498,Z260,Z260⟩,⟨Z1384,Z5764,Z1384,Z1384⟩,⟨(R u43 Z2246 43),(R (R Z7166 u64 64) u128 128),(R u43 Z2246 43),(R u43 Z2246 43)⟩,Z3211⟩,⟨⟨(R u107 Z545 107),Z4712,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1617,Z5982,Z1617,Z1617⟩,⟨(R u113 Z2507 113),Z7501,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3572⟩,⟨⟨(R u78 Z815 78),(R Z4895 u72 72),(R u78 Z815 78),(R u78 Z815 78)⟩,⟨Z1853,Z6434,Z1853,Z1853⟩,⟨(R u49 Z2694 49),(R (R (R Z7790 u64 64) u94 94) u128 128),(R u49 Z2694 49),(R u49 Z2694 49)⟩,Z3774⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4048 u72 72),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u87 Z1181 87),Z5291,(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨(R u45 (R u43 Z2113 43) 45),(R (R Z6900 u64 64) u128 128),(R u45 (R u43 Z2113 43) 45),(R u45 (R u43 Z2113 43) 45)⟩,(R u43 Z3002 43)⟩,⟨⟨Z341,Z4573,Z341,Z341⟩,⟨(R u90 Z1442 90),Z5785,(R u90 Z1442 90),(R u90 Z1442 90)⟩,⟨(R u107 Z2278 107),(R Z7320 u16 16),(R u107 Z2278 107),(R u107 Z2278 107)⟩,Z3326⟩,⟨⟨(R Z590 u16 16),(R Z4748 u72 72),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R Z1672 u94 94),Z6086,(R Z1672 u94 94),(R Z1672 u94 94)⟩,⟨(R u49 Z2528 49),Z7605,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3632⟩,⟨⟨(R u90 (R u84 Z924 84) 90),Z4995,(R u90 (R u84 Z924 84) 90),(R u90 (R u84 Z924 84) 90)⟩,⟨Z1889,(R (R Z6490 u64 64) u128 128),Z1889,Z1889⟩,⟨(R u126 Z2768 126),(R (R (R Z7841 u40 40) u64 64) u128 128),(R u126 Z2768 126),(R u126 Z2768 126)⟩,Z3829⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4106,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u87 Z1199 87),Z5669,(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨(R Z2206 u110 110),Z6978,(R Z2206 u110 110),(R Z2206 u110 110)⟩,Z3047⟩,⟨⟨(R u1 Z414 1),Z4608,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u84 Z1459 84),Z5810,(R u84 Z1459 84),(R u84 Z1459 84)⟩,⟨(R u109 Z2323 109),(R (R (R (R Z7369 u16 16) u64 64) u94 94) u128 128),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3393⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R Z4844 u72 72),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1745,(R Z6236 u16 16),Z1745,Z1745⟩,⟨(R u49 Z2578 49),(R Z7653 u94 94),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3675⟩,⟨⟨(R u84 Z1021 84),Z5024,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R Z1964 u40 40),(R Z6588 u94 94),(R Z1964 u40 40),(R Z1964 u40 40)⟩,Z2821,Z3868⟩⟩,⟨⟨⟨Z194,Z4238,Z194,Z194⟩,⟨(R u90 Z1335 90),Z5697,(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨(R u107 Z2229 107),(R (R Z7035 u64 64) u128 128),(R u107 Z2229 107),(R u107 Z2229 107)⟩,(R Z3104 u128 128)⟩,⟨⟨(R u90 (R u78 Z497 78) 90),Z4664,(R u90 (R u78 Z497 78) 90),(R u90 (R u78 Z497 78) 90)⟩,⟨(R u29 Z1576 29),Z5838,(R u29 Z1576 29),(R u29 Z1576 29)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R (R Z7422 u64 64) u128 128),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3462⟩,⟨⟨(R Z749 u16 16),(R Z4872 u72 72),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1782,(R Z6314 u94 94),Z1782,Z1782⟩,⟨Z2660,Z7741,Z2660,Z2660⟩,Z3722⟩,⟨⟨(R u84 Z1041 84),Z5044,(R u84 Z1041 84),(R u84 Z1041 84)⟩,⟨Z1996,(R (R Z6688 u64 64) u128 128),Z1996,Z1996⟩,(R (R Z2865 u40 40) u64 64),(R Z3975 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R Z4030 u72 72),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u22 Z1112 22),Z5272,(R u22 Z1112 22),(R u22 Z1112 22)⟩,⟨Z2083,(R Z6820 u94 94),Z2083,Z2083⟩,(R (R Z2968 u26 26) u62 62)⟩,⟨⟨(R u78 Z282 78),Z4554,(R u78 Z282 78),(R u78 Z282 78)⟩,⟨Z1409,Z5769,Z1409,Z1409⟩,⟨(R u43 Z2250 43),(R (R Z7214 u64 64) u128 128),(R u43 Z2250 43),(R u43 Z2250 43)⟩,(R Z3236 u64 64)⟩,⟨⟨(R u107 Z554 107),Z4725,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1626,Z6044,Z1626,Z1626⟩,⟨(R u113 Z2512 113),(R (R Z7551 u64 64) u128 128),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3582⟩,⟨⟨(R Z828 u72 72),(R Z4902 u72 72),(R Z828 u72 72),(R Z828 u72 72)⟩,⟨(R Z1863 u40 40),Z6454,(R Z1863 u40 40),(R Z1863 u40 40)⟩,⟨(R u113 Z2714 113),(R (R Z7802 u64 64) u128 128),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3799⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4081,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u87 Z1185 87),Z5303,(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z6937 u94 94),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,(R u43 Z3011 43)⟩,⟨⟨(R u87 Z345 87),Z4578,(R u87 Z345 87),(R u87 Z345 87)⟩,⟨(R u84 Z1447 84),Z5793,(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨(R u45 Z2300 45),(R Z7324 u16 16),(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3339⟩,⟨⟨Z612,(R Z4775 u72 72),Z612,Z612⟩,⟨(R Z1676 u128 128),(R Z6108 u16 16),(R Z1676 u128 128),(R Z1676 u128 128)⟩,⟨(R u49 Z2532 49),(R Z7618 u40 40),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3639⟩,⟨⟨(R (R Z959 u20 20) u23 23),Z4999,(R (R Z959 u20 20) u23 23),(R (R Z959 u20 20) u23 23)⟩,⟨(R u45 Z1899 45),Z6518,(R u45 Z1899 45),(R u45 Z1899 45)⟩,(R Z2783 u86 86),Z3843⟩⟩,⟨⟨⟨Z154,Z4120,Z154,Z154⟩,⟨(R u22 Z1217 22),Z5676,(R u22 Z1217 22),(R u22 Z1217 22)⟩,⟨(R u43 Z2214 43),(R Z7005 u94 94),(R u43 Z2214 43),(R u43 Z2214 43)⟩,(R Z3073 u64 64)⟩,⟨⟨Z455,Z4620,Z455,Z455⟩,⟨(R u29 Z1472 29),Z5817,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u109 Z2327 109),(R Z7380 u16 16),(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3401⟩,⟨⟨(R u78 Z699 78),(R Z4859 u72 72),(R u78 Z699 78),(R u78 Z699 78)⟩,⟨Z1754,(R Z6254 u16 16),Z1754,Z1754⟩,⟨(R u113 Z2602 113),(R (R (R Z7659 u64 64) u94 94) u128 128),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3682⟩,⟨⟨(R u84 Z1027 84),Z5030,(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨(R Z1969 u40 40),(R (R (R Z6598 u64 64) u94 94) u128 128),(R Z1969 u40 40),(R Z1969 u40 40)⟩,(R u87 Z2828 87),Z3882⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4252,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u90 Z1347 90),Z5702,(R u90 Z1347 90),(R u90 Z1347 90)⟩,⟨(R u107 Z2234 107),Z7074,(R u107 Z2234 107),(R u107 Z2234 107)⟩,(R u45 (R u29 Z3125 29) 45)⟩,⟨⟨(R u78 Z503 78),Z4676,(R u78 Z503 78),(R u78 Z503 78)⟩,⟨(R u29 Z1584 29),Z5849,(R u29 Z1584 29),(R u29 Z1584 29)⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z7452 u64 64) u128 128),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3467⟩,⟨⟨Z767,(R Z4878 u72 72),Z767,Z767⟩,⟨(R u43 Z1801 43),Z6334,(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨Z2665,(R (R (R Z7758 u40 40) u64 64) u128 128),Z2665,Z2665⟩,Z3741⟩,⟨⟨(R u22 Z1096 22),Z5050,(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨(R Z2020 u40 40),Z6723,(R Z2020 u40 40),(R Z2020 u40 40)⟩,Z2870,(R Z3984 u72 72)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28612 ok28612)
