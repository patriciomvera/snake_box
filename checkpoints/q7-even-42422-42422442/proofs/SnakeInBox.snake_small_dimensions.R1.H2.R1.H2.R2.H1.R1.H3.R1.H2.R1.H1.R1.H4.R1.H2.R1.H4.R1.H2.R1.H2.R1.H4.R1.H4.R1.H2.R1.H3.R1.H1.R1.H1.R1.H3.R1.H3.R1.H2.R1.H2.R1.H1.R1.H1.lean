import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1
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
private def s23898 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 9150666003643397701648) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 7852154917) (lf 93467883945996) (lf 7852154917) (lf 7852154917)) (lf 2056347) (lf 2089087)) (node (node (lf 15944059559947) (lf 116561118134336) (lf 15944059559947) (lf 15944059559947)) (node (lf 35738221912093) (lf 91270471270436) (lf 35738221912093) (lf 35738221912093)) (lf 16040911047) (lf 3424597)) (node (node (lf 2080612379) (lf 927847081589604380) (lf 2080612379) (lf 2080612379)) (node (lf 57729259970569) (lf 134153036005436) (lf 57729259970569) (lf 57729259970569)) (lf 139104127393965) (lf 11544059948)) (node (node (lf 57727112241161) (lf 1144019870683217984) (lf 57727112241161) (lf 57727112241161)) (lf 16174915729) (lf 8523800679) (lf 138551552819324))) (node (node (node (lf 1089541) (lf 17046683676) (lf 1089541) (lf 1089541)) (node (lf 105015777091735) (lf 9002839847275296391180) (lf 105015777091735) (lf 105015777091735)) (lf 14832804045) (lf 3514795)) (node (node (lf 1171471) (lf 139651667968076) (lf 1171471) (lf 1171471)) (node (lf 8523341855) (lf 6936804524210208047140) (lf 8523341855) (lf 8523341855)) (lf 136904835915945) (lf 3309923)) (node (node (lf 1288046537603203086) (lf 1144027563506122780) (lf 1288046537603203086) (lf 1288046537603203086)) (node (lf 15772278987) (lf 130853829984306) (lf 15772278987) (lf 15772278987)) (lf 140203773452495) (lf 16644595832)) (node (node (lf 1400875) (lf 9371954901322555981888) (lf 1400875) (lf 1400875)) (lf 134704738771093) (lf 13872496543862660726840) (lf 1008918479804039244))) (node (node (node (lf 2617319431) (lf 105564391079976) (lf 2617319431) (lf 2617319431)) (node (lf 136902151184567) (lf 90169885884436) (lf 136902151184567) (lf 136902151184567)) (lf 1876131) (lf 3473695)) (node (node (lf 149534722342924) (lf 136355548954736) (lf 149534722342924) (lf 149534722342924)) (node (lf 175926223028280) (lf 97867675353126) (lf 175926223028280) (lf 175926223028280)) (lf 7315742763) (lf 3424633)) (node (node (lf 15033958544) (lf 918834390145531934) (lf 15033958544) (lf 15033958544)) (node (lf 15906480269) (lf 129755526299716) (lf 15906480269) (lf 15906480269)) (lf 16175177961) (lf 116561319460892)) (node (node (lf 95119232770189) (lf 9298276029010826690656) (lf 95119232770189) (lf 95119232770189)) (lf 1777863) (lf 8523849851) (lf 1144050657881211000))) (node (node (node (lf 110512261177481) (lf 136350985551916) (lf 110512261177481) (lf 110512261177481)) (node (lf 12684976283) (lf 134150351650836) (lf 12684976283) (lf 12684976283)) (lf 16443580645) (lf 3195205)) (node (node (lf 1946329093) (lf 1080956277062172700) (lf 1946329093) (lf 1946329093)) (node (lf 125908377215173) (lf 107764085456946) (lf 125908377215173) (lf 125908377215173)) (lf 62129722466349) (lf 3473791)) (node (node (lf 1026915284114751620) (lf 9298113863140357341214) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 131405532717199) (lf 139104933028083) (lf 1144021518340046878)) (node (node (lf 7449600043) (lf 1114120) (lf 7449600043) (lf 7449600043)) (lf 16711885013) (lf 14020088513050675347516) (lf 139647641436176)))) (node (node (node (node (lf 1335429) (lf 11274616860) (lf 1335429) (lf 1335429)) (node (lf 7852236857) (lf 101164465455116) (lf 7852236857) (lf 7852236857)) (lf 6510321741) (lf 1720444884563640382)) (node (node (lf 42334217707533) (lf 138551351017536) (lf 42334217707533) (lf 42334217707533)) (node (lf 8389107757) (lf 97867541135396) (lf 8389107757) (lf 8389107757)) (lf 9076870068535266164902) (lf 3424599)) (node (node (lf 1302683) (lf 1116998268757737500) (lf 1302683) (lf 1302683)) (node (lf 128106595147973) (lf 1605700) (lf 128106595147973) (lf 128106595147973)) (lf 9298240007368015970476) (lf 1597622)) (node (node (lf 57728185999369) (lf 1117015865104990304) (lf 57728185999369) (lf 57728185999369)) (lf 16175079569) (lf 16712130743) (lf 954870336271843392))) (node (node (node (lf 4630814725) (lf 105563719991326) (lf 4630814725) (lf 4630814725)) (node (lf 7010591510958326464662) (lf 127552744914956) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 1843297) (lf 3408145)) (node (node (lf 5301739535) (lf 136353267253326) (lf 5301739535) (lf 5301739535)) (node (lf 106115691372703) (lf 7010609514903689986084) (lf 106115691372703) (lf 106115691372703)) (lf 136904835899593) (lf 3178861)) (node (node (lf 10551816850382935736334) (lf 1144037459110920220) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 12249124504285601153092) (lf 103366441533496) (lf 12249124504285601153092) (lf 12249124504285601153092)) (lf 1144046262788374734) (lf 17046683683)) (node (node (lf 1053936882281627786) (lf 9298276015816687157320) (lf 1053936882281627786) (lf 1053936882281627786)) (lf 1098999269854716100) (lf 136905775456441) (lf 1144026468625399884))) (node (node (node (lf 13355786375) (lf 131952670539816) (lf 13355786375) (lf 13355786375)) (node (lf 1116998273120780456) (lf 9002749779680795328532) (lf 1116998273120780456) (lf 1116998273120780456)) (lf 1892515) (lf 3227941)) (node (node (lf 9731956877) (lf 139654620758136) (lf 9731956877) (lf 9731956877)) (node (lf 12953575609) (lf 103365502009386) (lf 12953575609) (lf 12953575609)) (lf 15906726091) (lf 3219847)) (node (node (lf 1351843) (lf 7379562407478526738462) (lf 1351843) (lf 1351843)) (node (lf 8707854107422429315212) (lf 134156257230956) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 16846332147) (lf 138551552344092)) (node (node (lf 130303739125901) (lf 76974940848136) (lf 130303739125901) (lf 130303739125901)) (lf 1630359) (lf 17114833147) (lf 92368640737296))) (node (node (node (lf 900812294115631238) (lf 13423263816) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 12819194011) (lf 97866467393556) (lf 12819194011) (lf 12819194011)) (lf 15906676933) (lf 3457353)) (node (node (lf 116558232961156) (lf 918828887084204060) (lf 116558232961156) (lf 116558232961156)) (node (lf 8412670172896167502018) (lf 134152364916786) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 132507057873101) (lf 107212047613968)) (node (node (lf 127005875314855) (lf 9372062969021915398174) (lf 127005875314855) (lf 127005875314855)) (lf 16174932173) (lf 139104933028053) (lf 1008913530458210348)) (node (node (lf 1466419) (lf 78074720927756) (lf 1466419) (lf 1466419)) (lf 761931) (lf 139105067245805) (lf 1116971880478375952)))) (node (node (node (node (lf 1335431) (lf 13422362652) (lf 1335431) (lf 1335431)) (node (lf 4093943829) (lf 129751768203276) (lf 4093943829) (lf 4093943829)) (lf 8389369941) (lf 140204511707326)) (node (node (lf 112709673787531) (lf 131954818023496) (lf 112709673787531) (lf 112709673787531)) (node (lf 16980123837) (lf 127554355527716) (lf 16980123837) (lf 16980123837)) (lf 66528037642313) (lf 3375457)) (node (node (lf 10478020865789331144716) (lf 954875276826345500) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 13490495625) (lf 1933420) (lf 13490495625) (lf 13490495625)) (lf 69826572574799) (lf 13691805772)) (node (node (lf 101716168319113) (lf 8855355995265201438784) (lf 101716168319113) (lf 101716168319113)) (lf 1080987069697327248) (lf 17114783927) (lf 1135014321366990912))) (node (node (node (lf 13221568645) (lf 116558836432926) (lf 13221568645) (lf 13221568645)) (node (lf 9076653869361651826838) (lf 7010429358823966933006) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 23623114840) (lf 3375389)) (node (node (lf 7600770206283894702214) (lf 131955623329876) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 17114325175) (lf 104464611000356) (lf 17114325175) (lf 17114325175)) (lf 136905372803241) (lf 3441009)) (node (node (lf 855771350710796430) (lf 1144050653250650140) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 12249124504285601103884) (lf 104466221613116) (lf 12249124504285601103884) (lf 12249124504285601103884)) (lf 62129856946281) (lf 107212987154460)) (node (node (lf 59926403964965) (lf 9298276018015710412876) (lf 59926403964965) (lf 59926403964965)) (lf 1098999269653250196) (lf 136904835801273) (lf 1144030864524427348))) (node (node (node (lf 11208417415) (lf 12215222316) (lf 11208417415) (lf 11208417415)) (node (lf 136352328261800) (lf 93468420816916) (lf 136352328261800) (lf 136352328261800)) (lf 1990851) (lf 3359023)) (node (node (lf 1187981) (lf 927828389891653660) (lf 1187981) (lf 1187981)) (node (lf 1614019) (lf 1392682) (lf 1614019) (lf 1614019)) (lf 16040943787) (lf 3441021)) (node (node (lf 3020234789) (lf 8265006123018195828766) (lf 3020234789) (lf 3020234789)) (lf 1504262753983479822) (lf 1126035163149394098) (lf 864780749256523806)) (node (node (lf 130304812884109) (lf 91268592222216) (lf 130304812884109) (lf 130304812884109)) (lf 6510288981) (lf 17114816755) (lf 109960827043856))) (node (node (node (lf 10403029131) (lf 15033876576) (lf 10403029131) (lf 10403029131)) (node (lf 1126004373065187498) (lf 8707709960891962720276) (lf 1126004373065187498) (lf 1126004373065187498)) (lf 15369543845) (lf 3490125)) (node (node (lf 2080563207) (lf 112162400469020) (lf 2080563207) (lf 2080563207)) (node (lf 1630279) (lf 129754720993336) (lf 1630279) (lf 1630279)) (lf 139104396091621) (lf 1008913528579162128)) (node (node (lf 8486322021408760414342) (lf 1144014372453990444) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 13893181585) (lf 1135043461982863588) (lf 109964250497096)) (node (node (lf 4094107699) (lf 9002677717688710758412) (lf 4094107699) (lf 4094107699)) (lf 614427) (lf 139104664395965) (lf 918834389206007824)))) (node (node (node (node (lf 1597579) (lf 15033171996) (lf 1597579) (lf 1597579)) (node (lf 105015777091763) (lf 6789203536828359393292) (lf 105015777091763) (lf 105015777091763)) (lf 8389369885) (lf 3252619)) (node (node (lf 918813498284261508) (lf 123158993305676) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 1564735) (lf 1343524) (lf 1564735) (lf 1564735)) (lf 108807751488355205487591464) (lf 3490145)) (node (node (lf 85837127663780156267462668) (lf 1135019264605519900) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1663051) (lf 9002839868166017318962) (lf 1663051) (lf 1663051)) (lf 140203907735787) (lf 14228676692)) (node (node (lf 1044936279962468516) (lf 8855365002464456196160) (lf 1044936279962468516) (lf 1044936279962468516)) (lf 12544308438262711230532) (lf 66528306077753) (lf 1008916280780783688))) (node (node (node (lf 11074183301) (lf 138549069316126) (lf 11074183301) (lf 11074183301)) (node (lf 8120705081) (lf 127552879132686) (lf 8120705081) (lf 8120705081)) (lf 1892581) (lf 3490077)) (node (node (lf 1187857) (lf 131956428636256) (lf 1187857) (lf 1187857)) (node (lf 1441187619047702584) (lf 101166210285606) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 9150666052579048063144) (lf 3539313)) (node (node (lf 15101075601) (lf 819749700784979998) (lf 15101075601) (lf 15101075601)) (node (lf 130305886871693) (lf 130854501072956) (lf 130305886871693) (lf 130305886871693)) (lf 202317723697256) (lf 107215269134364)) (node (node (lf 33538124849165) (lf 9298276019115222040654) (lf 33538124849165) (lf 33538124849165)) (lf 974919) (lf 9187586568371679461560) (lf 1117024662070427760))) (node (node (node (lf 92918464454791) (lf 113261241024556) (lf 92918464454791) (lf 92918464454791)) (node (lf 16845889725) (lf 107762072190996) (lf 16845889725) (lf 16845889725)) (lf 7047258149) (lf 3440961)) (node (node (lf 12013707411) (lf 1134993975837704220) (lf 12013707411) (lf 12013707411)) (node (lf 46734412161093) (lf 129753781469226) (lf 46734412161093) (lf 46734412161093)) (lf 68727060930667) (lf 3359103)) (node (node (lf 774711505958748292) (lf 9371864810638310735902) (lf 774711505958748292) (lf 774711505958748292)) (lf 13893197967) (lf 8389599349) (lf 954870333990141982)) (node (node (lf 1062952877763674252) (lf 104462731952136) (lf 1062952877763674252) (lf 1062952877763674252)) (lf 8120967257) (lf 2056427) (lf 123154966773776))) (node (node (node (lf 13624270987) (lf 17047142526) (lf 13624270987) (lf 13624270987)) (node (lf 1126004372394033306) (lf 104463537258516) (lf 1126004372394033306) (lf 1126004372394033306)) (lf 16040927463) (lf 3457359)) (node (node (lf 12282224791) (lf 138550679928860) (lf 12282224791) (lf 12282224791)) (node (lf 13490512007) (lf 107764756545596) (lf 13490512007) (lf 13490512007)) (lf 139104396091565) (lf 1597468)) (node (node (lf 22542605918217) (lf 918839889314283584) (lf 22542605918217) (lf 22542605918217)) (lf 15101173961) (lf 1135043461982748884) (lf 131954483052656)) (node (node (lf 4094058533) (lf 6789140486433576091660) (lf 4094058533) (lf 4094058533)) (lf 2056413) (lf 1139548161054572732) (lf 9150503874056812068880))))) (node (node (node (node (node (lf 1106053) (lf 9298275985030361579536) (lf 1106053) (lf 1106053)) (node (lf 7852154901) (lf 6789167508031340363788) (lf 7852154901) (lf 7852154901)) (lf 137453719077018) (lf 1720444884832141422)) (node (node (lf 15944059559941) (lf 123158187999296) (lf 15944059559941) (lf 15944059559941)) (node (lf 68723839311917) (lf 93469494558756) (lf 68723839311917) (lf 68723839311917)) (lf 16040911015) (lf 3473749)) (node (node (lf 1946378259) (lf 954868679756480540) (lf 1946378259) (lf 1946378259)) (node (lf 12101532535098123534404) (lf 1540156) (lf 12101532535098123534404) (lf 12101532535098123534404)) (lf 9298240007368016167116) (lf 13087637548)) (node (node (lf 31338833158153) (lf 1008918478931624012) (lf 31338833158153) (lf 31338833158153)) (lf 16175079625) (lf 16712130803) (lf 139651064447102))) (node (node (node (lf 2483101701) (lf 92369580261406) (lf 2483101701) (lf 2483101701)) (node (lf 135802505339063) (lf 101164465455116) (lf 135802505339063) (lf 135802505339063)) (lf 16980353237) (lf 3178765)) (node (node (lf 43431850270727) (lf 116562057658446) (lf 43431850270727) (lf 43431850270727)) (node (lf 12953575607) (lf 8707691955289546227748) (lf 12953575607) (lf 12953575607)) (lf 128108608430249) (lf 3342691)) (node (node (lf 1288063580369010710) (lf 1008922871206674460) (lf 1288063580369010710) (lf 1288063580369010710)) (node (lf 8634004080183119200394) (lf 134152364916786) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 9372026984762366017742) (lf 16912449571)) (node (node (lf 10994736873683535806474) (lf 9150666030031676768320) (lf 10994736873683535806474) (lf 10994736873683535806474)) (lf 134705007206597) (lf 13872496542763149099064) (lf 1080976073842098252))) (node (node (node (lf 9597689991) (lf 112161460944936) (lf 9597689991) (lf 9597689991)) (node (lf 136901614297257) (lf 6567779561946705330196) (lf 136901614297257) (lf 136901614297257)) (lf 1925351) (lf 3490079)) (node (node (lf 149534722342920) (lf 138554572243056) (lf 149534722342920) (lf 149534722342920)) (node (lf 175926223011896) (lf 134151559610406) (lf 175926223011896) (lf 175926223011896)) (lf 7449960491) (lf 3449251)) (node (node (lf 303139) (lf 954863187164561438) (lf 303139) (lf 303139)) (node (lf 130306960629957) (lf 134153572876356) (lf 130306960629957) (lf 130306960629957)) (lf 132507124990184) (lf 123158389325852)) (node (node (lf 130303739125925) (lf 9298276037806919712880) (lf 130303739125925) (lf 130303739125925)) (lf 2023641) (lf 8389615731) (lf 1144052856904466556))) (node (node (node (lf 756683911430455428) (lf 138550008840236) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 16845873323) (lf 1212436) (lf 16845873323) (lf 16845873323)) (lf 15638241477) (lf 3342661)) (node (node (lf 5704491029) (lf 1116985074618007580) (lf 5704491029) (lf 5704491029)) (node (lf 117111478853765) (lf 127555295051826) (lf 117111478853765) (lf 117111478853765)) (lf 68726792233005) (lf 3506559)) (node (node (lf 1368103) (lf 9371900839435329765406) (lf 1368103) (lf 1368103)) (lf 1071970524325265550) (lf 136905641320661) (lf 100066833752104)) (node (node (lf 7449600039) (lf 103363220307976) (lf 7449600039) (lf 7449600039)) (lf 15101272265) (lf 14020088513050675216444) (lf 918813493921284112)))) (node (node (node (node (lf 1597573) (lf 11543085084) (lf 1597573) (lf 1597573)) (node (lf 3825508373) (lf 103363488743436) (lf 3825508373) (lf 3825508373)) (lf 8389402717) (lf 14093884496544902529086)) (node (node (lf 42334217805837) (lf 139650862661696) (lf 42334217805837) (lf 42334217805837)) (node (lf 8389107741) (lf 101166076067876) (lf 8389107741) (lf 8389107741)) (lf 1908841) (lf 3359067)) (node (node (lf 1269907) (lf 1144019866924613660) (lf 1269907) (lf 1269907)) (node (lf 13490512009) (lf 129757942218856) (lf 13490512009) (lf 13490512009)) (lf 9298226494919463764140) (lf 12886237248)) (node (node (lf 92919941079177) (lf 1135030263614505056) (lf 92919941079177) (lf 92919941079177)) (lf 1080987069697327304) (lf 17114783987) (lf 1008913531800387648))) (node (node (node (lf 9463472261) (lf 109961766567966) (lf 9463472261) (lf 9463472261)) (node (lf 9076653869361651925158) (lf 129751768203276) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 193520556802136) (lf 3457297)) (node (node (lf 5301854223) (lf 138552290541646) (lf 5301854223) (lf 5301854223)) (node (lf 140200686117047) (lf 8707709969688055742500) (lf 140200686117047) (lf 140200686117047)) (lf 136904835899561) (lf 3244397)) (node (node (lf 12819095707) (lf 1117024657037197340) (lf 12819095707) (lf 12819095707)) (node (lf 12249052438445024641036) (lf 107764488110136) (lf 12249052438445024641036) (lf 12249052438445024641036)) (lf 1144046262788341966) (lf 17046986878)) (node (node (lf 1417261) (lf 8855446073854818779212) (lf 1417261) (lf 1417261)) (lf 990910679573102740) (lf 136905641238745) (lf 1008922877850550356))) (node (node (node (lf 10134610055) (lf 136350717116456) (lf 10134610055) (lf 10134610055)) (node (lf 136352328261814) (lf 90169885884436) (lf 136352328261814) (lf 136352328261814)) (lf 1990891) (lf 3326245)) (node (node (lf 9731956873) (lf 139654889193596) (lf 9731956873) (lf 9731956873)) (node (lf 12953559225) (lf 107763548586026) (lf 12953559225) (lf 12953559225)) (lf 15906726059) (lf 3375485)) (node (node (lf 1368227) (lf 7527136360068471586846) (lf 1368227) (lf 1368227)) (node (lf 1695823) (lf 134156391448686) (lf 1695823) (lf 1695823)) (lf 16443662515) (lf 139651063988252)) (node (node (lf 103915460010125) (lf 81372987424776) (lf 103915460010125) (lf 103915460010125)) (lf 2023575) (lf 16980599027) (lf 94567664025616))) (node (node (node (lf 900812294115631236) (lf 13691699276) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 16845889707) (lf 6936804515414115024916) (lf 16845889707) (lf 16845889707)) (lf 15906676901) (lf 3375437)) (node (node (lf 116558232961156) (lf 1080958476085461020) (lf 116558232961156) (lf 116558232961156)) (node (lf 8412634141899923931268) (lf 1458226) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 132507057873069) (lf 878307490117713936)) (node (node (lf 819747502366670982) (lf 9150449844055423057960) (lf 819747502366670982) (lf 819747502366670982)) (lf 13893214353) (lf 136905641205973) (lf 1080971124496269356)) (node (node (lf 12282388627) (lf 81373255860236) (lf 12282388627) (lf 12282388627)) (lf 1007709) (lf 139105067245757) (lf 1134986279256293392)))) (node (node (node (node (lf 1597575) (lf 13690830876) (lf 1597575) (lf 1597575)) (node (lf 7852236837) (lf 130851279847436) (lf 7852236837) (lf 7852236837)) (lf 6241820701) (lf 140204243271870)) (node (node (lf 112709673787525) (lf 138551887888456) (lf 112709673787525) (lf 112709673787525)) (node (lf 16980091053) (lf 129753378816036) (lf 16980091053) (lf 16980091053)) (lf 66528037642281) (lf 3408225)) (node (node (lf 10478164980977407000588) (lf 1008918473160097820) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 128107668906181) (lf 134156391448686) (lf 128107668906181) (lf 128107668906181)) (lf 8523751535) (lf 13826023502)) (node (node (lf 128105521160357) (lf 9298077853035035983936) (lf 128105521160357) (lf 128105521160357)) (lf 1080987069563076752) (lf 16577781943) (lf 1144019869408149568))) (node (node (node (lf 10000375941) (lf 123155906297886) (lf 10000375941) (lf 10000375941)) (node (lf 9076653868811560468630) (lf 9002677718788222386190) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 1843421) (lf 3391773)) (node (node (lf 927820697673220230) (lf 136353669906516) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 17114325151) (lf 129753378816036) (lf 17114325151) (lf 17114325151)) (lf 132506789159081) (lf 3457393)) (node (node (lf 12953313425) (lf 1144052852273938460) (lf 12953313425) (lf 12953313425)) (node (lf 15906480331) (lf 107764756545596) (lf 15906480331) (lf 15906480331)) (lf 1657386792662171752) (lf 107213926793244)) (node (node (lf 33538124898317) (lf 9372062994310682837068) (lf 33538124898317) (lf 33538124898317)) (lf 729159) (lf 1121531563521933528) (lf 1144030866671910996))) (node (node (node (lf 13356032135) (lf 105564659515436) (lf 13356032135) (lf 13356032135)) (node (lf 12819341491) (lf 97866467393556) (lf 12819341491) (lf 12819341491)) (lf 1990819) (lf 3350935)) (node (node (lf 1187977) (lf 1008893184392282140) (lf 1187977) (lf 1187977)) (node (lf 1630403) (lf 97867943788586) (lf 1630403) (lf 1630403)) (lf 15772246187) (lf 3473789)) (node (node (lf 88255274378863047984037892) (lf 8855301933377975222302) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 1504262753983447054) (lf 2007157) (lf 878307491057238046)) (node (node (lf 846771849111306380) (lf 97865662087176) (lf 846771849111306380) (lf 846771849111306380)) (lf 5973385289) (lf 17114816747) (lf 112159850332176))) (node (node (node (lf 11476770955) (lf 16107618416) (lf 11476770955) (lf 11476770955)) (node (lf 1126004373065187482) (lf 8781496937186935144468) (lf 1126004373065187482) (lf 1126004373065187482)) (lf 1892455) (lf 3359055)) (node (node (lf 10671546515) (lf 113261912113180) (lf 10671546515) (lf 10671546515)) (node (lf 5302198343) (lf 130854232637496) (lf 5302198343) (lf 5302198343)) (lf 132507057823949) (lf 1080971122617221136)) (node (node (lf 1035927981061849222) (lf 8265060173910305767468) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 16175079631) (lf 1135043461982863572) (lf 112163273752652)) (node (node (lf 3825623077) (lf 81373255860236) (lf 3825623077) (lf 3825623077)) (lf 1007643) (lf 139104127525053) (lf 1008906381753581584)))) (node (node (node (node (lf 1335443) (lf 16107044892) (lf 1335443) (lf 1335443)) (node (lf 101717107957927) (lf 9002812825677532119052) (lf 101717107957927) (lf 101717107957927)) (lf 15101305045) (lf 3293443)) (node (node (lf 918828891648401546) (lf 131955086458956) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 4362592287) (lf 6789203550022498926628) (lf 4362592287) (lf 4362592287)) (lf 108807751488355205353373736) (lf 3514795)) (node (node (lf 10478164998020038557708) (lf 1144026463994478620) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 5302231115) (lf 101167015591986) (lf 5302231115) (lf 5302231115)) (lf 140203907735783) (lf 15033720928)) (node (node (lf 1044928033423917192) (lf 9371873836529263165504) (lf 1044928033423917192) (lf 1044928033423917192)) (lf 12544200349672429617172) (lf 13872496543863466164312) (lf 1117002671837872200))) (node (node (node (lf 13221666949) (lf 139648580960286) (lf 13221666949) (lf 13221666949)) (node (lf 8120639529) (lf 9003083042754686468110) (lf 8120639529) (lf 8120639529)) (lf 1925349) (lf 3522845)) (node (node (lf 9346855575561) (lf 136354475212896) (lf 9346855575561) (lf 9346855575561)) (node (lf 1441187619047702584) (lf 104464745218086) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 8855486620552901755048) (lf 3252619)) (node (node (lf 12886196368) (lf 9150359766565317345310) (lf 12886196368) (lf 12886196368)) (node (lf 15906480325) (lf 134153036005436) (lf 15906480325) (lf 15906480325)) (lf 132507192107241) (lf 109964249595932)) (node (node (lf 59927477723173) (lf 9372081009808703979598) (lf 59927477723173) (lf 59927477723173)) (lf 581655) (lf 1121531562716496056) (lf 1135039060579942512))) (node (node (node (lf 110510650499207) (lf 116559775957036) (lf 110510650499207) (lf 110510650499207)) (node (lf 12685041835) (lf 127553281785876) (lf 12685041835) (lf 12685041835)) (lf 7852630117) (lf 3506497)) (node (node (lf 12013723795) (lf 1144001175226662940) (lf 12013723795) (lf 12013723795)) (node (lf 97926681079912863791333380) (lf 134151828045866) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 68727060930661) (lf 3383707)) (node (node (lf 1026915284316102818) (lf 7822347315643144585246) (lf 1026915284316102818) (lf 1026915284316102818)) (lf 16040714439) (lf 8121131093) (lf 1080971123556745246)) (node (node (lf 1062952877763625100) (lf 107761266884616) (lf 1062952877763625100) (lf 1062952877763625100)) (lf 8120901705) (lf 2072701) (lf 131951059927056))) (node (node (node (lf 13624500363) (lf 109964048269376) (lf 13624500363) (lf 13624500363)) (node (lf 1548349) (lf 130851816718356) (lf 1548349) (lf 1548349)) (lf 16577798375) (lf 3490127)) (node (node (lf 12282159239) (lf 139650191573020) (lf 12282159239) (lf 12282159239)) (node (lf 15503843527) (lf 127555966140476) (lf 15503843527) (lf 15503843527)) (lf 132507057627309) (lf 10940039198)) (node (node (lf 57727112241189) (lf 927847088569040960) (lf 57727112241189) (lf 57727112241189)) (lf 13758963857) (lf 2023543) (lf 136351656992888)) (node (node (lf 4094058517) (lf 9002749775282748817420) (lf 4094058517) (lf 4094058517)) (lf 1810587) (lf 1139548160517701820) (lf 9298077826646756917264))))) (node (node (node (node (node (lf 1138821) (lf 9372062961325334003728) (lf 1138821) (lf 1138821)) (node (lf 4094107685) (lf 93467883945996) (lf 4094107685) (lf 4094107685)) (lf 1810525) (lf 1720444884832141374)) (node (node (lf 24740957921293) (lf 131954281152576) (lf 24740957921293) (lf 24740957921293)) (node (lf 68723839311901) (lf 6789167521225479897124) (lf 68723839311901) (lf 68723839311901)) (lf 16577781927) (lf 3490133)) (node (node (lf 10671579283) (lf 1008911876090232860) (lf 10671579283) (lf 10671579283)) (node (lf 12101532535098123517960) (lf 1556542) (lf 12101532535098123517960) (lf 12101532535098123517960)) (lf 9298240007368016167084) (lf 1490979)) (node (node (lf 57728185999397) (lf 1135019268498227276) (lf 57728185999397) (lf 57728185999397)) (lf 15101141137) (lf 17114800375) (lf 900827140743299136))) (node (node (node (lf 4630585349) (lf 94568603549726) (lf 4630585349) (lf 4630585349)) (node (lf 101717107859607) (lf 103363488743436) (lf 101717107859607) (lf 101717107859607)) (lf 16980353229) (lf 3244301)) (node (node (lf 2080514063) (lf 123159127523406) (lf 2080514063) (lf 2080514063)) (node (lf 12953575583) (lf 9002839860469435924516) (lf 12953575583) (lf 12953575583)) (lf 136905372803301) (lf 3211625)) (node (node (lf 1288063580369010702) (lf 1144030862041055260) (lf 1288063580369010702) (lf 1288063580369010702)) (node (lf 1679437) (lf 8707709980683172020280) (lf 1679437) (lf 1679437)) (lf 1144046262788374758) (lf 16912449603)) (node (node (lf 11611234443) (lf 9298239982621621616704) (lf 11611234443) (lf 11611234443)) (lf 134705007206549) (lf 136905775554793) (lf 1117004870861127756))) (node (node (node (lf 10134560903) (lf 116559507521576) (lf 10134560903) (lf 10134560903)) (node (lf 136902151184553) (lf 6789140490831622602772) (lf 136902151184553) (lf 136902151184553)) (lf 1990887) (lf 3522847)) (node (node (lf 149534722326536) (lf 139654083887216) (lf 149534722326536) (lf 149534722326536)) (node (lf 106115691421881) (lf 97867943788586) (lf 106115691421881) (lf 106115691421881)) (lf 16040960235) (lf 3506553)) (node (node (lf 319523) (lf 1116992773750194206) (lf 319523) (lf 319523)) (node (lf 130305886822541) (lf 130857453863016) (lf 130305886822541) (lf 130305886822541)) (lf 1990771) (lf 131954482479132)) (node (node (lf 103915460059277) (lf 9372063014101892137072) (lf 103915460059277) (lf 103915460059277)) (lf 1777815) (lf 8523833459) (lf 9663905808))) (node (node (node (lf 900799099506311300) (lf 139649520484396) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 12819259563) (lf 6789203541226405904404) (lf 12819259563) (lf 12819259563)) (lf 15638241445) (lf 3408201)) (node (node (lf 10000416900) (lf 1134999473395925020) (lf 10000416900) (lf 10000416900)) (node (lf 125908377247941) (lf 129754318340146) (lf 125908377247941) (lf 125908377247941)) (lf 110016824868412175078228012) (lf 3539327)) (node (node (lf 10847144904496058220550) (lf 9150666011339979096094) (lf 10847144904496058220550) (lf 10847144904496058220550)) (lf 13893214409) (lf 139104664576213) (lf 107214598897704)) (node (node (lf 7449600015) (lf 130851011411976) (lf 7449600015) (lf 7449600015)) (lf 16711950553) (lf 14020088513050138345532) (lf 927820693310242832)))) (node (node (node (node (lf 1138823) (lf 1490972) (lf 1138823) (lf 1138823)) (node (lf 7852204069) (lf 104463000387596) (lf 7852204069) (lf 7852204069)) (lf 6510321693) (lf 140204511772910)) (node (node (lf 80999653353768227677749252) (lf 116561655005256) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 68723570745373) (lf 103365099356196) (lf 68723570745373) (lf 68723570745373)) (lf 66528037642343) (lf 3391835)) (node (node (lf 1269899) (lf 954873077803057180) (lf 1269899) (lf 1269899)) (node (lf 14564270277) (lf 1900648) (lf 14564270277) (lf 14564270277)) (lf 9298240007367613317292) (lf 13087801408)) (node (node (lf 128104447402149) (lf 1144050657008795768) (lf 128104447402149) (lf 128104447402149)) (lf 1008919579920498832) (lf 16577880247) (lf 1080971125838446656))) (node (node (node (lf 10000343173) (lf 112160789856286) (lf 10000343173) (lf 10000343173)) (node (lf 9076653869361651925142) (lf 130851279847436) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 193520556802136) (lf 3490065)) (node (node (lf 113810124972175) (lf 139651802185806) (lf 113810124972175) (lf 113810124972175)) (node (lf 140200686117023) (lf 9002857874867945439268) (lf 140200686117023) (lf 140200686117023)) (lf 128108474212521) (lf 3375473)) (node (node (lf 10671546511) (lf 1144046255204073500) (lf 10671546511) (lf 10671546511)) (node (lf 12249124504285601153036) (lf 127555697705016) (lf 12249124504285601153036) (lf 12249124504285601153036)) (lf 1144045712696983758) (lf 17046683715)) (node (node (lf 33538124898341) (lf 9298167931624653324364) (lf 33538124898341) (lf 33538124898341)) (lf 1098999269854716052) (lf 136905641238713) (lf 1117009268907638868))) (node (node (node (lf 11208351879) (lf 138549740404776) (lf 11208351879) (lf 11208351879)) (node (lf 136351858475176) (lf 93468420816916) (lf 136351858475176) (lf 136351858475176)) (lf 1925315) (lf 3227943)) (node (node (lf 1187983) (lf 100066161573916) (lf 1187983) (lf 1187983)) (node (lf 106115624304824) (lf 129753781469226) (lf 106115624304824) (lf 106115624304824)) (lf 16846282987) (lf 3391869)) (node (node (lf 1400995) (lf 7600923336363444011038) (lf 1400995) (lf 1400995)) (lf 1504262753983479878) (lf 16577880243) (lf 100066498166814)) (node (node (lf 130304812884133) (lf 81372987424776) (lf 130304812884133) (lf 130304812884133)) (lf 135254427353238) (lf 16980599019) (lf 12214992912))) (node (node (node (lf 1006739467) (lf 13825917006) (lf 1006739467) (lf 1006739467)) (node (lf 16845791403) (lf 9002839851673342902292) (lf 16845791403) (lf 16845791403)) (lf 16443547845) (lf 3391821)) (node (node (lf 14228299908) (lf 1144008871808172060) (lf 14228299908) (lf 14228299908)) (node (lf 8412670170696942895236) (lf 103366441533496) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 139104127639725) (lf 900827137522073616)) (node (node (lf 1035927981128999074) (lf 864791195556511788) (lf 1035927981128999074) (lf 1035927981128999074)) (lf 15101190345) (lf 139104664461525) (lf 1135014320024813612)) (node (node (lf 16308953267) (lf 6567707499954620760076) (lf 16308953267) (lf 16308953267)) (lf 761883) (lf 139104664527069) (lf 819742003263946768)))) (node (node (node (node (lf 1204363) (lf 13825064988) (lf 1204363) (lf 1204363)) (node (lf 7852236821) (lf 134149814779916) (lf 7852236821) (lf 7852236821)) (lf 8389369933) (lf 1148555360443678910)) (node (node (lf 112711552868493) (lf 139651399532616) (lf 112711552868493) (lf 112711552868493)) (node (lf 139101174472877) (lf 130852890460196) (lf 139101174472877) (lf 139101174472877)) (lf 62129453998121) (lf 3440993)) (node (node (lf 10478164998020038606868) (lf 1080976068271767580) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 15638012041) (lf 1949806) (lf 15638012041) (lf 15638012041)) (lf 7584211023) (lf 14227767331)) (node (node (lf 128104447385737) (lf 9371864829330008408128) (lf 128104447385737) (lf 128104447385737)) (lf 1744981) (lf 9372063017957968363702) (lf 1144021520621748288))) (node (node (node (lf 11074117765) (lf 131951999451166) (lf 11074117765) (lf 11074117765)) (node (lf 1515577) (lf 1163278) (lf 1515577) (lf 1515577)) (lf 843877) (lf 3440925)) (node (node (lf 927828394321764490) (lf 138552693194836) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 140200551833759) (lf 130852890460196) (lf 140200551833759) (lf 140200551833759)) (lf 136904835670185) (lf 3482023)) (node (node (lf 15100797073) (lf 8855193846986918133790) (lf 15100797073) (lf 15100797073)) (node (lf 13758980237) (lf 127555966140476) (lf 13758980237) (lf 13758980237)) (lf 202317723713644) (lf 12215148572)) (node (node (lf 59927477723179) (lf 9150593980134220103758) (lf 59927477723179) (lf 59927477723179)) (lf 974937) (lf 1121531563521933496) (lf 1135030264486920288))) (node (node (node (lf 1122313) (lf 109962706092076) (lf 1122313) (lf 1122313)) (node (lf 12819341483) (lf 101165002326036) (lf 12819341483) (lf 12819341483)) (lf 8929278100447367282850) (lf 3375425)) (node (node (lf 10134659219) (lf 1080950779503951900) (lf 10134659219) (lf 10134659219)) (node (lf 1663171) (lf 8707691958588081111082) (lf 1663171) (lf 1663171)) (lf 9224444023324234301610) (lf 3506557)) (node (node (lf 95119098552453) (lf 9371810767442782191646) (lf 95119098552453) (lf 95119098552453)) (lf 12322920480632667160590) (lf 8389566579) (lf 900827138461597726)) (node (node (lf 1062952877763674276) (lf 101164197019656) (lf 1062952877763674276) (lf 1062952877763674276)) (lf 8120901717) (lf 2089211) (lf 113259361976336))) (node (node (node (lf 13624254603) (lf 16644489336) (lf 13624254603) (lf 13624254603)) (node (lf 1126004373065121946) (lf 9002857866071852417044) (lf 1126004373065121946) (lf 1126004373065121946)) (lf 7449944167) (lf 3408207)) (node (node (lf 12282159251) (lf 123157516910620) (lf 12282159251) (lf 12282159251)) (node (lf 13893181639) (lf 134152767569976) (lf 13893181639) (lf 13893181639)) (lf 132507057823917) (lf 1144021517400522768)) (node (node (lf 1384489) (lf 8855446056262632734764) (lf 1384489) (lf 1384489)) (lf 15101190289) (lf 1117027414004498644) (lf 116561320263764)) (node (node (lf 3825623061) (lf 90169349013516) (lf 3825623061) (lf 3825623061)) (lf 1558312547454107674) (lf 1139548161054703836) (lf 7527136352371890192400)))) (node (node (node (node (lf 1597587) (lf 16643981340) (lf 1597587) (lf 1597587)) (node (lf 101717107957911) (lf 97865930522636) (lf 101717107957911) (lf 101717107957911)) (lf 15101305037) (lf 3326211)) (node (node (lf 918828891447050372) (lf 136353133035596) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 8523358271) (lf 9002812838871671652388) (lf 8523358271) (lf 8523358271)) (lf 136905372803303) (lf 3539297)) (node (node (lf 1302559) (lf 954876376337989660) (lf 1302559) (lf 1302559)) (node (lf 13893214411) (lf 103366038880306) (lf 13893214411) (lf 13893214411)) (lf 140203907735759) (lf 15033983072)) (node (node (lf 1044936279962468488) (lf 8265096213702441074752) (lf 1044936279962468488) (lf 1044936279962468488)) (lf 12544308438262711230484) (lf 13872496543863466164280) (lf 1144024269602144328))) (node (node (node (lf 13221798021) (lf 94569274638376) (lf 13221798021) (lf 13221798021)) (node (lf 66524816023593) (lf 130851414065166) (lf 66524816023593) (lf 66524816023593)) (lf 1990885) (lf 3359007)) (node (node (lf 1224988445433233416) (lf 138553498501216) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 1441187619047702584) (lf 127554489745446) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 9150666052579047833768) (lf 3375481)) (node (node (lf 15033680016) (lf 9371720695450234617886) (lf 15033680016) (lf 15033680016)) (node (lf 13758931085) (lf 130854635290686) (lf 13758931085) (lf 13758931085)) (lf 16175194349) (lf 112163272884252)) (node (node (lf 59926403915789) (lf 9150666047623862812768) (lf 59926403915789) (lf 59926403915789)) (lf 974871) (lf 1121530463204868280) (lf 1144046259834699888))) (node (node (node (lf 110512261111943) (lf 123156845821996) (lf 110512261111943) (lf 110512261111943)) (node (lf 12685041819) (lf 129752305074196) (lf 12685041819) (lf 12685041819)) (lf 6778560549) (lf 3522881)) (node (node (lf 1220629) (lf 900812289282998300) (lf 1220629) (lf 1220629)) (node (lf 97926681115943859833552900) (lf 101167015591986) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 68727060930637) (lf 3408255)) (node (node (lf 8412490009117514285188) (lf 9150512888952648220702) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 16040714383) (lf 8389566565) (lf 1134996726899245086)) (node (node (lf 4228210727) (lf 127552476479496) (lf 4228210727) (lf 4228210727)) (lf 15101272277) (lf 68726792364093) (lf 136349106503696))) (node (node (node (lf 7453250302387237781643) (lf 112163071557696) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 4362575901) (lf 134150351650836) (lf 4362575901) (lf 4362575901)) (lf 15638257863) (lf 3539279)) (node (node (lf 819742003734659206) (lf 900825483422728220) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 8486430125394151096454) (lf 129754989428796) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 139104127590573) (lf 13087522846)) (node (node (lf 31338833174537) (lf 1008911881861857344) (lf 31338833174537) (lf 31338833174537)) (lf 16175079629) (lf 8523817079) (lf 136352529563768)) (node (node (lf 7852236851) (lf 90169349013516) (lf 7852236851) (lf 7852236851)) (lf 2056395) (lf 9335178535360133824700) (lf 9150512881256066826256))))) (node (node (node (node (node (lf 1204357) (lf 10603446300) (lf 1204357) (lf 1204357)) (node (lf 4094107669) (lf 97865930522636) (lf 4094107669) (lf 4094107669)) (lf 6510321749) (lf 1720444884832075838)) (node (node (lf 42333143965709) (lf 136352327729216) (lf 42333143965709) (lf 42333143965709)) (node (lf 4094009373) (lf 93469494558756) (lf 4094009373) (lf 4094009373)) (lf 15503777959) (lf 3539285)) (node (node (lf 10671579275) (lf 1080969471201902620) (lf 10671579275) (lf 10671579275)) (node (lf 13490512069) (lf 129755526299716) (lf 13490512069) (lf 13490512069)) (lf 8855504637150434525356) (lf 1491011)) (node (node (lf 57727112224777) (lf 1008922876978135124) (lf 57727112224777) (lf 57727112224777)) (lf 16174882961) (lf 16712130791) (lf 918841539252813888))) (node (node (node (lf 2483134469) (lf 12215107614) (lf 2483134469) (lf 2483134469)) (node (lf 135802102669479) (lf 104463000387596) (lf 135802102669479) (lf 135802102669479)) (lf 1135030266232471756) (lf 3375377)) (node (node (lf 43432789811215) (lf 131955220676686) (lf 43432789811215) (lf 43432789811215)) (node (lf 17114341567) (lf 101166076067876) (lf 17114341567) (lf 17114341567)) (lf 132506789388457) (lf 3342697)) (node (node (lf 1288063580368977934) (lf 1117015860944044060) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 59928551661581) (lf 9002857885863061717048) (lf 59928551661581) (lf 59928551661581)) (lf 1080995317913796814) (lf 16913031292)) (node (node (lf 15772000427) (lf 9372081002112122585152) (lf 15772000427) (lf 15772000427)) (lf 134704470204565) (lf 136905775554745) (lf 1135019269370642508))) (node (node (node (lf 11208302727) (lf 123156577386536) (lf 11208302727) (lf 11208302727)) (node (lf 105565532897448) (lf 6936714443421567451156) (lf 105565532897448) (lf 105565532897448)) (lf 1892547) (lf 3178789)) (node (node (lf 79724190736521) (lf 138555109113976) (lf 79724190736521) (lf 79724190736521)) (node (lf 12953575613) (lf 101166478721066) (lf 12953575613) (lf 12953575613)) (lf 16846266603) (lf 3187075)) (node (node (lf 352291) (lf 1144014371514466334) (lf 352291) (lf 352291)) (node (lf 130306960629901) (lf 134155988795496) (lf 130306960629901) (lf 130306960629901)) (lf 16577896691) (lf 136352529055772)) (node (node (lf 130304812884139) (lf 9372081032898448162936) (lf 130304812884139) (lf 130304812884139)) (lf 2023623) (lf 8523833451) (lf 86871082516496))) (node (node (node (lf 900812293645844612) (lf 12886392896) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 12819259547) (lf 9002812830075578630164) (lf 12819259547) (lf 12819259547)) (lf 16443613413) (lf 3424585)) (node (node (lf 14228299922) (lf 1144006672784883740) (lf 14228299922) (lf 14228299922)) (node (lf 117111747289221) (lf 130853829984306) (lf 117111747289221) (lf 117111747289221)) (lf 139104396091627) (lf 13087408144)) (node (node (lf 100616656707719) (lf 9298275992726942973982) (lf 100616656707719) (lf 100616656707719)) (lf 15101190349) (lf 139104933028069) (lf 918841537910636588)) (node (node (lf 1360147563424301070) (lf 8781289767206029213708) (lf 1360147563424301070) (lf 1360147563424301070)) (lf 16711885001) (lf 14020088509751603462204) (lf 1008885487810871312)))) (node (node (node (node (lf 1204359) (lf 12885426204) (lf 1204359) (lf 1204359)) (node (lf 7852204053) (lf 107761535320076) (lf 7852204053) (lf 7852204053)) (lf 6241820749) (lf 140204511772862)) (node (node (lf 81000834017446539126980612) (lf 123158724870216) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12953559213) (lf 104464611000356) (lf 12953559213) (lf 12953559213)) (lf 66528037642341) (lf 3318163)) (node (node (lf 33537051025421) (lf 927853678659469340) (lf 33537051025421) (lf 33537051025421)) (node (lf 15638012101) (lf 134156257230956) (lf 15638012101) (lf 15638012101)) (lf 1957999) (lf 13423370312)) (node (node (lf 128104447402121) (lf 8265060184905422045248) (lf 128104447402121) (lf 128104447402121)) (lf 1080977173958426768) (lf 17114783975) (lf 1116999922857476160))) (node (node (node (lf 11074084997) (lf 113260301500446) (lf 11074084997) (lf 11074084997)) (node (lf 9076626847213796245654) (lf 134149814779916) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 23623114844) (lf 3522833)) (node (node (lf 711647915559436422) (lf 123159530176596) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 12819292319) (lf 103365099356196) (lf 12819292319) (lf 12819292319)) (lf 136905372803273) (lf 3408241)) (node (node (lf 12819095695) (lf 1135043453861691420) (lf 12819095695) (lf 12819095695)) (node (lf 100344827939107644646129676) (lf 134152767569976) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 1974385) (lf 17047249022)) (node (node (lf 24741897609229) (lf 9150666036628746534988) (lf 24741897609229) (lf 24741897609229)) (lf 1098997070629994644) (lf 136905641107641) (lf 1135023667417153620))) (node (node (node (lf 13355835527) (lf 139649252048936) (lf 13355835527) (lf 13355835527)) (node (lf 1116998273120780456) (lf 8707628896098669903892) (lf 1116998273120780456) (lf 1116998273120780456)) (lf 1925283) (lf 3326251)) (node (node (lf 9731940489) (lf 918821190502694940) (lf 9731940489) (lf 9731940489)) (node (lf 565315) (lf 134151828045866) (lf 565315) (lf 565315)) (lf 16040943819) (lf 3416479)) (node (node (lf 1466531) (lf 7822284265248361283614) (lf 1466531) (lf 1466531)) (lf 1504245711217672206) (lf 16846315699) (lf 107214598815774)) (node (node (lf 130303739076749) (lf 90169080578056) (lf 130303739076749) (lf 130303739076749)) (lf 1777753) (lf 2072827) (lf 105562780467216))) (node (node (node (lf 9597722763) (lf 14228570196) (lf 9597722763) (lf 9597722763)) (node (lf 855787295240175770) (lf 101165002326036) (lf 855787295240175770) (lf 855787295240175770)) (lf 16443547813) (lf 3457357)) (node (node (lf 1237015) (lf 105565330604060) (lf 1237015) (lf 1237015)) (node (lf 8412670172895966150788) (lf 127555697705016) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 130307900154029) (lf 918841536031588368)) (node (node (lf 1035920284480454790) (lf 1116992774689718316) (lf 1035920284480454790) (lf 1035920284480454790)) (lf 16174932169) (lf 9298276040563618513108) (lf 107215270101056)) (node (node (lf 1089971177395601554) (lf 6789068428839538032652) (lf 1089971177395601554) (lf 1089971177395601554)) (lf 1007691) (lf 139104664527037) (lf 9150296708473952649232)))) (node (node (node (node (lf 1335435) (lf 14227767324) (lf 1335435) (lf 1335435)) (node (lf 7852040213) (lf 1146892) (lf 7852040213) (lf 7852040213)) (lf 6241755165) (lf 3162371)) (node (node (lf 774698310208405636) (lf 116561923440716) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 138551351550124) (lf 134151425392676) (lf 138551351550124) (lf 138551351550124)) (lf 108807751488355205487820840) (lf 3473761)) (node (node (lf 10478164998020038606860) (lf 1117004865827602460) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 8560262138234951729288) (lf 1998964) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 8523735119) (lf 14227767363)) (node (node (lf 828755251310133384) (lf 8265069192104676802624) (lf 828755251310133384) (lf 828755251310133384)) (lf 64327135043605) (lf 2039929) (lf 918844288233209928))) (node (node (node (lf 13221601413) (lf 136350046027806) (lf 13221601413) (lf 13221601413)) (node (lf 4362543145) (lf 103363622961166) (lf 4362543145) (lf 4362543145)) (lf 106994141370981130044981282) (lf 3473693)) (node (node (lf 927828394321764486) (lf 139652204838996) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 1581121) (lf 134151425392676) (lf 1581121) (lf 1581121)) (lf 9150666052579048063176) (lf 3506545)) (node (node (lf 15101075615) (lf 9150341752166807830558) (lf 15101075615) (lf 15101075615)) (node (lf 130305886871749) (lf 129754989428796) (lf 130305886871749) (lf 130305886871749)) (lf 202317723713640) (lf 13087719452)) (node (node (lf 59926403964941) (lf 9150666037728258162766) (lf 59926403964941) (lf 59926403964941)) (lf 729111) (lf 1121531563521802424) (lf 1144037463741677664))) (node (node (node (lf 40134926016521) (lf 112161729380396) (lf 40134926016521) (lf 40134926016521)) (node (lf 12819341467) (lf 103364025614356) (lf 12819341467) (lf 12819341467)) (lf 7047258181) (lf 3408193)) (node (node (lf 10403094675) (lf 1116979577059786780) (lf 10403094675) (lf 10403094675)) (node (lf 1613893) (lf 103365502009386) (lf 1613893) (lf 1613893)) (lf 1941613) (lf 3539325)) (node (node (lf 125905692598437) (lf 9150503881753393463326) (lf 125905692598437) (lf 125905692598437)) (lf 16040714443) (lf 68727597867093) (lf 918841536971112478)) (node (node (lf 1062944631225090188) (lf 103363220307976) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 6510288969) (lf 2056435) (lf 116557896908816))) (node (node (node (lf 11476787339) (lf 16912924796) (lf 11476787339) (lf 11476787339)) (node (lf 1126003272882405530) (lf 103364025614356) (lf 1126003272882405530) (lf 1126003272882405530)) (lf 7047274535) (lf 3440975)) (node (node (lf 10671546503) (lf 136351656640540) (lf 10671546503) (lf 10671546503)) (node (lf 15503794375) (lf 1507384) (lf 15503794375) (lf 15503794375)) (lf 139104396091597) (lf 1335324)) (node (node (lf 31338833174565) (lf 9372062976718496792620) (lf 31338833174565) (lf 31338833174565)) (lf 16174932113) (lf 1135041812513980628) (lf 123158390030432)) (node (node (lf 7852204083) (lf 6567779557548658819084) (lf 7852204083) (lf 7852204083)) (lf 1810635) (lf 1139548161054703804) (lf 8265060158517142978576)))) (node (node (node (node (lf 7158066364012550996100) (lf 16912449564) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 135802102669491) (lf 8707691942095406694412) (lf 135802102669491) (lf 135802102669491)) (lf 16980386013) (lf 3350935)) (node (node (lf 918828891648401540) (lf 138552156323916) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 69823350956063) (lf 97867541135396) (lf 69823350956063) (lf 69823350956063)) (lf 136904835915977) (lf 3162467)) (node (node (lf 34636696870935) (lf 1008919572671741980) (lf 34636696870935) (lf 34636696870935)) (node (lf 15772262603) (lf 104465550524466) (lf 15772262603) (lf 15772262603)) (lf 140203773485263) (lf 16107724912)) (node (node (lf 1044936279962452104) (lf 9298167925027583557696) (lf 1044936279962452104) (lf 1044936279962452104)) (lf 134704738771141) (lf 13872496543863466033208) (lf 954875284275494988))) (node (node (node (lf 7231862348606289805445) (lf 12215189544) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 106115288719529) (lf 134149948997646) (lf 106115288719529) (lf 106115288719529)) (lf 1876163) (lf 3408159)) (node (node (lf 1224988445433233416) (lf 139653010145376) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 175926223028284) (lf 1359910) (lf 175926223028284) (lf 175926223028284)) (lf 9150666052578913616040) (lf 3408249)) (node (node (lf 15033958558) (lf 864791194616987678) (lf 15033958558) (lf 15033958558)) (node (lf 15906611405) (lf 127556503011396) (lf 15906611405) (lf 15906611405)) (lf 16175194345) (lf 116559171977244)) (node (node (lf 59927477723149) (lf 9298240000213807661152) (lf 59927477723149) (lf 59927477723149)) (lf 1540295949652901910) (lf 2056315) (lf 1135043458626453624))) (node (node (node (lf 110510650499205) (lf 131952938975276) (lf 110510650499205) (lf 110510650499205)) (node (lf 16845873331) (lf 130851816718356) (lf 16845873331) (lf 16845873331)) (lf 15906709733) (lf 3547567)) (node (node (lf 1946329107) (lf 1008898681950502940) (lf 1946329107) (lf 1946329107)) (node (lf 117111747322053) (lf 103366038880306) (lf 117111747322053) (lf 117111747322053)) (lf 68727060930605) (lf 3441023)) (node (node (lf 1026913085091496068) (lf 9150539910550412492830) (lf 1026913085091496068) (lf 1026913085091496068)) (lf 113813078204559) (lf 8389566549) (lf 1135014319085289502)) (node (node (lf 7449436199) (lf 129751499767816) (lf 7449436199) (lf 7449436199)) (lf 14564368585) (lf 14020088513050675347548) (lf 138548129792016))) (node (node (node (lf 1155085) (lf 113262583201856) (lf 1155085) (lf 1155085)) (node (lf 8389140541) (lf 91270471270436) (lf 8389140541) (lf 8389140541)) (lf 15638257831) (lf 3391829)) (node (node (lf 1269787) (lf 918839882200645660) (lf 1269787) (lf 1269787)) (node (lf 1646665) (lf 130854501072956) (lf 1646665) (lf 1646665)) (lf 130307497500845) (lf 13087604776)) (node (node (lf 57728185999399) (lf 1135012671428460608) (lf 57728185999399) (lf 57728185999399)) (lf 15101173905) (lf 8523800691) (lf 138550680248444)) (node (node (lf 3422855189) (lf 91268860657676) (lf 3422855189) (lf 3422855189)) (lf 1663131) (lf 1139544861982818492) (lf 9298086833846011674640))))))
set_option maxRecDepth 524288 in
private def p23898 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x19ca641c24715ed0946429883d046e094457b4c8180ae215263fc57d18fd2e460a68b9098ff144c29b860912733004356469992721a6442e4c7d87e60fac08a4699907a214c11b827b081a0b0c32d869b0d3210ba5dbc3d501c6156c209839c95770abc5db46b38d6a1aca4b6c587093a16ca49ccabb12da316c49c4b8785c20ea24b6c96d0b9e0acc0848273029e2e1c63e85cf178a25ba63ec5cf05662f14127883d047a2bda4b6c5cf02120acc139814f12da2e1e2c88b8718392aee55d893d12e231ee1578c71182303340a04abb90a62aec4124b938ad2304255dcc7b10a2173c084827504e6053c63881eb172601dc41e8141019606a421d815b053a276455d8179151d2e4e03b804d17261a8c223801e98f70abc4284c09981230fa366c57d0b820a745fa422b8b3e08ac3664c79814a305e60b82be98ef2fbc32b4b878baa0ac40848b8718e131d6629859e98e717046274c7181f231be0848130989f0a2c2ac8c4e98db021c0894c6b863a100a634c3d916ae156c5e64c67987e1a6434d865b16d1319613e82bc9877102c2e08c3a97bb038c209855b17b9318e1518bb684571b3c35f422984520f2c1154c618c721a6c36a4b6396c6048a62fc591188531761fc83fb04e5316e1588bb698b30d7405a4c57978e0afa62ac0e317b9314e21a86be98a308e42ad859e97cf15f45f34c4f87b22dae2058b6a989b0b641cc4c4b98021af2624c58b0b1e1152604cc090581197632f865c988f1b8433cc6b50cf131162a98c24988717243074c418ab2167a61fc3d9187b10342164c3b8c0a30e6601842c970f2e1c13a4c3787b612442d04c3585422fca612c29118492f96232815a978304545e08be488570f5c2154c1188460eb231ec6550cb61b6c34d863d0d3230440914c33853e144c15f86550db618f436c8123077a1822618c5130a6d191632f8644985f10042fc4c2d84262a7a615c4dd169130a62c3858308a92f265e48122984f1b3c36685e4984b173c2fc4c2387da10b25e3cbc70db13036606863c9843174c2e88454983f00cc07280150139301e2e885508c87190c60382be983b17541598614983710841d642df85be0ea260cc299057d305e32d8bd1024901ae34d869880d301a4001806a982b107c2fc4bd9894a2f62609c0a5024d30461db842c981f146428d8454981b1b6c3484c0b885a1a4436d8be58c7a1b645f2463f883218fa604c699180f1a6c32d4c0587ce12bc2dd4c038d22300636d86d897ff173c5fec42509ee17ea5fdc28517852fe63488b568c7f0a7c31f4bf7853a0af25fac6050db21b6c32a82bc97e7144c3034bf188162f0c5f386cd076a1b3c349842c97df1b3c366467f8da21a041ce46658cfe1b3c3324bed81c60e72340c6c30d012fae1e8839d17d312645ab4be78b822f0c30286cd0d9e1b7231fc5c117861b34367863f0dba2f965b3812297c717542c28be1854e183a5efc67f0d9e18fa5eec39d0d021b0c31a811497b711e43064b6b8bc610b45b586cc97b3161424e84550ba614643064bd787e6178a5eac5530bc52f4e2b0856708a92f4634d8642979f16242db46338d9e18ca5e6c59f17971a6434d86c497930af431e8bc78db619525e2c5850c1d2f0e2e085e297831b6c3184bbf87c216da0a9c02902a5121e21082df07551216243848507992ede2ea8b778b22183a124c14b0492089c1e68487176d09260a5816d0492161c5bb4ba588fe2e9204fc5ef08ce142a04dc09b000a027a5dec46d0ae1012e057804b07992eee23c85249773106c1d64bb780a605ba5dac07703512ece0a7854b03dd0ce619c834708052ec62f78296975f03645d6c03301c92eae1ef83cc975300ec1d380ea86130c2425d4b77890e0f322dec03b16ed16d62da83c30b792e9e086810b003d2e9602681729747112c29246178c2e00025a8c10b04e51aa6235850485df0b441a282ee868705245a8433786860cdc20145ff886e1aa4363869e8bef17dc1fc85fe97430b441774b9f80a60f325cec4790975072e0a4803503960562351c04d02dd19360a4803d08e2057a30cc6190c99193e327861f886e187c3514b9b8a062e6626384c908052e5e07d8230972b0524237854b02c2001c0f74b93800600140b7844303512e4626581a8971f0b4401e847105d52e36168803d08e20bb25c5c4cb0a0d2e261e282308d77052401e847102b9192635d8648970f01dc286c4d103511426284843b0a192e163138b838db618f205bc4690be902d605a800d016d2e062a5857496ff06740cb8465096d2df603d84028cd31ad433444bf905620d42488836897b12fc21c84bc86270f741e6430986260c241e64b7b89a2149a5bcc5d90bae11525bbc2d1074e11b417744cd899e13342014b758642100c2668362893702a441744998d2610d6367867e820f126c21a849880fb041c03e4b7388260e6c0898b718d021b0c31a4b6f881a044c2158b6d8c662dae367869296d309f411c82b88cf70c6c19546218c4219ea5b3c3bd0c092d962ea86108a57173c2fe45298a56110c2944b638c0a2d86321869b0dc52d7e1e6859308a909c6269840284df09c4200826e820b03cc082813096bb118425b4b5b810e03025acc4ed09fa11525abc3d1080e10b25aac409065501d6038807508052d4e227843b16a300e40b04b4f81b207ba5a6c14302a5) (q (ReplayFast.packedGroup 6 0xa846094d918a92152c1394d838b9216145e2860d05920b1c4bb85bb0bf6159c2b084791b05363e23c8c209b1b0f2c09845d38c1e184c4bb85bb0ba6174423c846108a9362e269807b0351362601a81609b0f15f42cf44ad894612b422a4d8588ce15d26c1c4c508a936062ea82728d8730043614d33814e34cc1a84d7f896a16ea6bec0a7017935ee05381209af313744744d7790b60f4442e46178c2e192a290cb09072e298a28fc5210a3e11526bac46905d535ae306860f0a1e0a646b583529ae704040914d7185fa0f326b7c0e314ed336e0538ce486630e6466d83309adb103c33d8cdb0731314e629859a9ad719f432281249ad315cc2af80e3051629d26b3c631170619cc6b2cd370241358e07189f29ac302940924d5f809e0bf26aec46116ba356e22285709ab311b41744d5787aa32726aac6c51aa701ac2164d518a9215c26a7c06f012d33363198bef199935361f7832c9a97198c3338cb29a93040408a43bf86360efa6a3c2f317f53516054834e8bff17fc2724d438b9235062c2860c9a7f07b42a84d3d895611522bcc2f30af134ee2388ba09a7319e434b4d3787760d3a69ac51106a60d441dd8d3387e20482698cc010ce61704288860307720d4a697c4c50a0d34b602381989a570b5c2a983a89a5312c42da4d278cf21b843044d2588f2149a63acc750739348e01b82ea9a430d3462386029a3f0b5c06e83aa87fb0ff41a44d1d814204c268dc32d1a3319b431b4d17896a12ac1754d158b9e17d267dc5c10afa33ea684c09b09ba3422689c2b31a1534460328d0f801e0392686c5c10cfd342e2ea860e9a13021c5154d078c1e183414c850f024e0d44682c6790c81340e2e784029a0317043014cff877a167a67ec6db062d33ee288860299f30fc41954cf78066025a67acbb70ab631d2679c3ef0c0533c62e08cef8afa180a676c02d00c9199600a80e4860b0c14332839899d701dc2864ce98afa1812673c5170c1132562a98c9486c313341b08322987715f461d4ce585e60d3a671c4670a09338618f84028d1b03ec3464cdf97a2049a634c57d18d1126624c839899bb103421681010d222e0c0904cdb8cda1a0a66cc0a106a1335e1a98c470c0d33561a685330c43188435b4cd381e6007a668c57d199f17043024ccd98fa178a665c4dd0a692fae5f58316999311b41754cc785e60d4a2bcc51506a515ce2bc843d0ae5331618d834e998711645a64cc1899a149a30dc5c90c210fd630d83f4997f2f443718cbd8a26182265dc46305d532e63498435176d2e5e0b38b96996732cc2cd4cb789ba14ca65ac03d08e20582659c3b9060531562e4860c97f70c6c1a64beb878e16e2550c3e10b6a0ea41d684ab0d9d1b6e1e385ba8d9f00ec17546c98666100a363c51106991b0e2e08c348d83118c17446b5805a00c41d546a781f601241e646a185ca0ea234fc55301ba0eba34dc039075d1a3607a801e8d17104c62a4689880e2faa31fc2850c7d19be10a8aa082a711740a941a388322fea0a3c14703450b6e16782da85bb0b3c16e462d8d3618b231cc69b0c71198636486608cdb1ad4337462b8d6a18aa0b2c6c302c9198e36186c0843b1b3c10e46538d9e19b21dfc6db077d194636d86508c3b194c35346178ca6198a21bc6c7086d11de3638616886f1a7c21b43f58d4210da1dfc68b07e9087634683f482cb1a241df40018c3a00020a2c477028a059206dc54b01b608740f742df87be108416f4b8788462e1a5d2c14b17492ed60a68bb48d47052c3514b8188de2e02658c48316f505860a4816082bf05240af42e985a20ba2176c2d105d9056e0a4815a82bb05240ae4159829205620b8c14b02e105ce0a5817282df052c0b7416d829605b20b5c14b02d50c8e16a832285d70b4417542fd85a60bf20d4c14d035107be0a781ee969f053c5a74c71855e31c25e2c5c91789317e1558c5e980f162c6034caf85ee0f32656c12119570fc41a74ca987ce12bc2d94ca79896167a652c02b00c52e1e2b68b8697b7163c5ed4ca38b92323a17ac2f507992a8610782171541328615780f9045919fe2af867e993f040464ec55f1931326e36a86718d3619c233fc4190516178c071867e993310641458c54845715f42e084190516156411585e2992f1afc2cd4be582922f92185c30b00d1325606e83ac9927195415f4c918b9a172c22a46678d86199a605c45517a6160c2d9465f89e2302a31dc65f0c75302e27384548db31b6c36c86048b432f2c2d04b6398160edc1da8b62991f0ad45bb4c8d8126007a128c087022d08f6128823d023a04ec1ba80cd146a02ac42c42e187520b7c170850699170474644c3890275321e3198656990713146244c6d89262c325c9c6730c4d25c620b8c6c847b08f442e496f87c22e4a11ec83d04a208f4429896f12e2319662d8864981316ec23e83cc92ef16142db4971881a040411b827d12de173c4b88bc5053218f415c496f881a0404604468f81c6045211ec23d10b9186e000868f0c3508f611e8c6512ee316c4b74c65881a09444298101107a302614f863d046e3192286c14d0a191a662b68454847b0944429883d047a0a6c60442518d32094441246858d361a12317c65f0c5d094641e8853046e107c12883e5026a04242e78c83055e31c407c8589190b100c1e6835900f2013c05946738db6) (ReplayFast.packedGroup 6 0xb7c43e4e4587660eec2168c0d0245352e1ed84911a95390e2888e3f0c060ed41dc842d1c8334e41a64e3f8dc21b8c33c806b069a0ecc2164a8d94162a340de8afc9c7b12ac2dc4e33899611ac0e185069b0b070401a809c9aab1d14248873a9897070c7164b19847620fa533c3eb0812103448d87778afa312a2d0cc430b162f1414885a10bee355458c843f0b9217ec21185748b43299c21284231aaa2c64005844d003210fc14882b70b4202740768e33035205740d645a194ce108c6aa8b19083e10141488c430af62f1462f84f9059a08d464c85a10eed299e6aa8b19089a0a445e28a671b0938361ec8e0d086138ee35986969c1b383434b4e39884610945d04e3785fe12da6aac14d0522053c13749d188d211b42fb41818302061c0bd89d096332c646aa49cf9c6e2c0a0c0c181139d38de54c81b9142d38d654b81b91429355614882cd19322f1462f824c9633108c58c40eb800a03aa3bec3d91aa91de600c800b01391d9662e85fa8b431d943bc85a10ef938ce1488e3199320b32717c62f0d39031604380c494cf299c6214e2b88de056a714cc2d09711fc604580850fe1320e01a815896330a4462183c30b9218445e28d850bf602dc6414a678786172421180b714cd2a765758af703ee07d40f98b1714c636fc54c40b7884615b405b83a894cf2a7400c8a66953b108c2e48c490ada38c42fa4181830229fa2d0c3d9092616842164a9b958a2b940d88a8881d700540754a67878638ac7178c49002638a2532c0751bda025a521ca6514ce2a741078a4294cf08341058a6694cb2c645328217153538c61e18df5075211a47174bdd87aa2f72717c01b003a3122716c46b02b538ae004800b1891046e20b808b0231044608883ed023538a6072801f05a20eaa713c3d90859389621184f10ada17d2711c3511c430fa42164e1f8c22184c2c78c209c3b10242164e1b80e6026270cc38d06ba150a70bc0390761385601c803d0755384e223844d0a4d3846220800908a603942b883ac9c1f10ec2934e0d8d6614d2705c28d022d3826205842c9c0f053c0a6826e9c0b0fbc1a64df987ba106c6fb854b169e37e2701c54b1c03119c2b84dff87ba106c6fac3a91bea0eb26fecb590bf537ee084813c9bf315c423683aa9bef0eb41d480d91beb00ec0724df387f20fec13a4c4b8b3e312c3014df1992235426f7c48502e5121e1ef8486944f021c5134ded806600dc1d54deb89222d126f4c45f0335073e01a81ce9bcf01bc0594be18baa2f826f2c1730335326664c8dd09bc3112c2ba4c758afa31d264ccde11932378e11f88709bc3103464c8de11b6e08fc2168693086a2edc4374de1848a08fc43a4dd98a0217ea67ac31b06a13266122823f046a0b2c16481371ba2209c43a8cf51bb20404437830510ee0f5464c4cf590ea355c43783d519e9377e27c85fa9bbb021c4504ddb8a2218226ecc41f1b09375e08581ee9b0b310c2e4858b0bf236142fd4cd381ee334a363c31b05e61b1a6eac3751151374e1ea83db1119374611f880c9b9f0ab43074dcd89f217da6e5c44b0a0d192619184028663103c16c83308c4b19243124dc989c617926e3c4f903b506b66e381ad159206e450041ad835a06bc5054dc7951a27d40d98a829b8b06b40d88afc9b87035407e4dc1960228540d98ace9b7f00e46dec46f02c136ee2488c7e9b6f0f646db4db987d610b26dbc3d5115d36d623e847b079936861e883d3111d30b62308da08e0306b456841fd8e0207f46168b1c83fb07f41008aae8e032adc3808b3a839f11ac0e7816098eb101c63a4db385b20e6a653c5590b82329c3024d559aaa167a6abc57d10f132062a58b4e96df00140d44b2383922e42380c1f9164511d60d38454860b156c2ac88b482270f645b740ed90b61c044058853082611d409c813710be1f2c41281011902218c1c1885507a6214418288610ab6038c5db868b0d0e09ec31d81130b9e021c0764c8182021f2c2098851060a355c430430587ca36ac120858906fa154c60285bb10ae215424584b105b20f4c41e8c81060936c61208589180903b65fe885681cf03b400380e69b5f09046cd4dad854a0b326bbcd3906a5342662d8850988b11fc0b947018e02216a381c1ed0aed1c064298d77026e04e440588511a1236b4380857d0f962094080870301c60f54209839d0d0e10d431d86bf0226166c043849110ae0de442a4703883e3112380c82510c20f946d58553048216242dd841f02021f2c38187011b5e0f4c42a8379093e0db42e7829110ae026c5e988590bf6021c2628511145936be345827b1b3536b64288c5f10c93426429880b1aee214409b813910c6209463188651b5a21841ea857d0aae34241bc88550922166c35e8c0119f60d9c42c4dad90c61f2c1f282410b1216ec684848b06ce21640538d310d5a30c26d5c3e5179f09045e74d83883e360a5efc12317be0e726c1c3e51b0534263e588630a5e142468488569b532fbc2f14d7790b611d66bb84751015369e65c8b569b4b00d404b4da188be17da6bbcda11aed368e14882cc9b4321444298d9f848236761488d9b85460b326bbc80b1aee216c23ac85d16ae1a4c21a8bb710c110de23a84369aef216c6bb880b10a6218c5f18d0d10c91aa626586a89b3334141a94d9780e606a26cac2d50805364e11f82cc9827))) (q (ReplayFast.packedGroup 6 0x155c3344f55892220427a9c2bf190f321c08b4b73810e0b645b94db99b7233a27a8c3e9022d3d3e20b808b022d2e165c2812485cb0b941d846218a2a18827a6c07506453c9e26f85e087330b641cc8d468c8737b404c432986523c9c2ef42e385c61ad46f68e15007d048e32181229d53137420c8087022e18dc31d866d0dae3aa27a5c1a904f13d2614d80ab182d3d1e18d8d1906553d1632b82be9e870f647044f4185ca3a3a720c2f31c81188629b862106a53ae614d827f0ab208e415e86590cc633fc75c83ed179133fe1db8cfe9e5f0c0c7974bbd87562ef41d64f3f8536049279ec6b30da534ae16b8d2a9acf029c18d8d67022d3cee62d88f89e730a6c160430389220f6c3318303077230da63cc10118f1346e0438d1b04a13cde28e82b09e2f08ec2ce43999e2e0e62334c40f05b212443344f3584fe3a921ccc3d5081e0e6205dca1713c202ec51a4f338b2632ba158c5910562184a334c3db0cd13cc618d82f3196702ac1a746bf830220f2334c3990d0610d433486bf19651676249859c89a7134c191432f9e4e0cba66dc31b19b53cbe32c82c297730f745dc4f2d87722fea78cc57d188134ae06e8d3c8ccf0f746f68efa8b47324478c43038cc6199c2d18d2b06053cae270832c970b2e140604f2989ba177a793c2d70aa63a3a792c45f096d3c8e1508cd09e4315b41d64f1f8ce60d5278ec4910a6d3c6e2e48dde9d6302ac7584129815604a46828eb09e3317ec2fc856516b13c5e33c86829e2b110422985709e2700d47664d5b8872356a593cb2704222a92788c43f08a215c2787c17305f6120c1b14ee988723ba2786c43f088e12da785cdb5096d2e960cb8ba5033d149622382d3089a0b542924845908a015c3eb4d3b807a34ea784c9d105d13c1e01c815e9e0b00e47694f038b2616345ac405d9a5a01740cf4f01971e3a3a77fc5470ae210e42ca4efd82d605b402884849df70f745dc8cc91a79372e150874e85f30be45d54167887a372a02cc05902ce065a77ac149029a074a256c19f095a3bd277ccaed1def07ec56e4ef5833e065c23f8b5c9de33bc423484030bb2140a65dc30f19753bce06c82729de311a426485029ddf11ac0af4eed8996140a775c45f096e3ba622185029dcf0f0c1e2822c9dcb10ec22585709dc7029c1a74ee19dae380276fc04300c52dde1558b769dbb08ec4234ebd83323af40cf4edb8b22184a76cc54b1d7d3b5e21e844b0a053b5618d85171c7e1822769c46b02c13b460d282749d9f138c14485e09d9b11bc0af4ca78afa329a765c5c90bf53b260a88a989d8f0b2c5974ec5854e2d925e6c559179934b6696819e979b15f45e644eb89d611525c4c3c3171134b669680649d87138c044832c9d830a9c166449985b212642164ebf88de15c25bec5d516fa09d275ec04702e5378621d8de085c30f7c1704ebb87e6049275cc27f057a2f2432b83f317de09fc2ac85e29d6f145475886210a693ad62be8513178f0a745e34eb38a2a3ac43108cca9d63145467a4c7798ee0afa757c003000a02ba756cd05069d3aae1f98bf49d5317946a6c3eb1a993a9e2c982fb06253a962ac8ea389ba17826e2ca931b8a2b32750c2d307992cae586854116212b3e54b8b0f03622b3a50aca15072e27aa57ccaf916020e5c52b4741965e29bc1cb8b2a8e7f1cfc3a0801e8e6b1cdc39a801e8b3b16741da85a28e9f15f42888609188e33d23a6c74d0e9e007a3aec75d0ebe007a74fc5910b1607ba6d9c40f1b6531d61ec8c7484a3105c1284c79853631e2741c2451d0539760c28e5c955b083c5564e9d9b6e22ca6a4c40d1a9118fe080863e85db11b41764d8580e636124bbc3e512ed054e0a181529d37153422584450a4e153c30a4d3d87ba34f25c3c3df170d3a662888e050c0d3a5e21586970d6614e2607c58f0b16308460786109d2b0bcc1a64361880601e41b04c9d993a0fcc33f4e938212173c21284028f770c6c672476d8ed61db43d384e10f753a462ad85590f5d1dae74884dd09c61daa748c7a309be1d9a747c3dd08360ea2746c08b0ddd0cc637487410e7a1cec04483309d17290c53681f31491149629283629d1310042fd4e8788121df2742c3bd02453a0e258819c9d03002c00c80970702027273fc269080539f60f98e7b958e06c45784e798c7604625efc5cf0bf527762098bde830306044ee8a9102f22af273bc3e107552f7e071810117bd39d607c82309ce71ea43ce82d90f6539c67288503098e183269ec41b07550bb61d382ec8bcf128469e45d387ca16142e945e18bc20fac2f34e6f89be14d25b1c10116c530362178c0d0249339e32286e519cd0bbe01b846905dd39b60a7814d04ed2c8e0398b228aa3154422a4bc785822f1c3044e6b88fe05b2734c00d03510656232819502bb00bc0ae418f831e39a2721c4430a0d05c62418170929f0c6c2e08e429293253c16c89489cd311fc02381709ccf01340b54e65808e05ba731c47f02dd189671f8606811b18940464b638b822d8a730c0b9013113be27784549cbf14bc2944aad840e082c5564e5d830e275272dc3e700cd009e0138b4c9cb32e3c1758031033d395e28b86069cab14541a84e53841607d45444e51898a140a727c3e1084615a41d44beb87ce2faa198c3d30661393622f84670b65392e1eb8e089c930f5c2184e4790f6) (q (ReplayFast.packedGroup 6 0x40a62118c24a04f053c0a682788c4302a431042bb842a0aea768ce911da1409603c80b2a04740844b3855f12bd40862ac855b12c13d367a68402a03f06dc5414f5f88723d7a768c7ad0abe1efa593c4cd06ae0c8a536c08713d119be536866f164d168615385a099f7007c5d38ed08d1f104c347424984923bf21a9c51106a633ea80ec5110b82332c3568f2d8ce630047964bcb8afa2f2a80dc2410b1208b27e1c419051a3f0a61dc2a1187540661468f4e97e717045f946258a2e0c6c312501785662f12633c29d18cd30ee1ec8c3a9f073e0c15f4d53876a354a091c29b02020a1409150159d0a19527f7cce108a918561b0861480a7014c0b74fad8b0a344a7a3c5851fdd3ab62898e8495af17e42da85b708f63242557cb37155e06c456b4e45883e13e4659c5cf052617ea649c6310ce632ca599c29f1d0a324a58ec41b0d6a3bea58dc45f0b69184e2c28612908b211444644b9897a118406d854b097236d41ef8574953f06ac2834249844a09220a3c4c1028d1006006800500c50ab62008130843b0ab42d0410f89ba0c6c20c85c10d8e19d43298bef043a0cb408785e494ef19cc5c181011f5929a620b8bb91d1e037416b8f4702210846055829b024a391475641fb83f6082c0ff8b1a83f729bc0f98a6882f305e455f41f994ee07e452581fb153d07e610881f914d129de5578a7703fe2c724f1c9e306022cca809c4610b4a15c2808c00f002a02ca806c005201939e673c8686a01f14447ff4911880e10242068910a01b01dc7774e878afa3a1a805c417083226b2804c3d919b930360808c0ca00f3fd4717ce2f01812f565ea8bb8a00b0acc0848d0b16ca0f2c675813097970f64248842b1796166a801c46502bd40065868599162d0d4e62383529ff72edc07186870c7604420dcc1b91ff536361b08d8c85c70f7c17146d98b820a7c080828502460afc1de86d89fff19cc6008cf29eef03747bb4ffd980219cc28b8f2d9e5a180a546c5771cee15c2033c0470316019a522ca4504062a920dccffd142206e45464ffd837606f45054ffb952627d40df8a8c9ae312146b84ff98b9230527fbc23910e93eae3398b831f553fd6204842e877f10241df4351863602a41a88b2f97262d6a55bca7d165e082c55b4ff381ae03927f0c29d197933ce1a98351077233ca5e3c517178d10c669986911fc210c2305c127024a0eec1de83f107e60d54623860a9fe332ac7118691184518ae0538101024219043158b5a9fdf175430642db86020b6a7f6c1c31da529b65358a6d042629127f5c4230ad230927f4c29902493da6254849f1841308e0938125076e308a699c673170634ca711c6411c4619e41d98352886310bc21883e91ed13f9e205842e9a0b32ac3488d049fcb004400b80ae8d4315ac1f086a097ff0a445ff4d3f8b1a34fa6d9c3d31b65299e1ec8a669c23006c7084fe3893e16ca7eec31f09a91b6e1f086da9f67152c2bb4ee38d222d9e1508b668db715a45e743c187821b6a75dc2a10a263f725b3cb831d762d9a682c0a71f6610c41f683e9076604946828ee29ed30edc7b44ebb814a3aea7f0c3ed085d3da60538f6906a13ece2178cab0d2138860558fb2995b029c1eb842b05e61a44710867319593f7e5d982729b5336a432b46d98db219527eec6911d0b2e0c60086070c120fcc7424fdb88de15da777c1d91dde074a5b3cc0117060a845b38c129fb3161c2dd4fd78d2210ba7eac0b5146d37662e78dd89fa7179c0cf4fd188ca0d0a7e7c4670aed0b966de82e502c10d2616a82d106913f362ef82090bc93f2e2e085e499bf0a8466f4fc98aa62f0a74cc60907723a627dec0ab1f79337e2e08e5719be1b8c1db8fc780d6382266fce570dc602ac66f4fc59a720d3a7e1c4df0bc93f061f08c1a9f7f0a8472b4cab8ce62e0c0538127024a0eec6554db987b236e27dec29b024d3eee11c8f389f7306cc5684fb7892214ca7dac40b1785359628085fc9a6b31ac45643ab8ce62e0c1f983ef1ac90b9e17383aa8fff02ac3ff46a5814e34d2330c6610d4934ce0538d3307760d4a710c641170619e43488e21069d3ece306860f0a1e0a64711812507da0fc42168d3906a13ec6204842d0d222e0c3398fac9f5f2de42014fad86363eae0538d649c4719045c186790d22388a7d4c3ef1d293e9e14381169d2f124474b4c5398a60e727d2c5171a8d3e8e17d83cc82370a1c08d4d278a22349c5fd4ed588123b527b3cf670d213e8624585329f3f14444804bfd8b922ff27cec009003603927cdc37510fd3e6603a809c9f2f17247128c0e9f2b154c6c341658d8e0bcc0b28676875b0eb41d883df171d303e607860e974311a45d04f93847621027c8c15110813e3e5fa8f7b05793e361c0889896bb2f6c7928b5d0be90bb601d82ec9b731af46dc86c49f171a447244f89875633241d64f8785e639247c2c6910ce62fea7c1cd530cb53e0601c81589eff144c40d4db9980201ac6dc4f7d829e052c1194f7b8cae18cc63e4f799c7614da75ac2391d693dde2a98bb89eeb159469f4f7393a22e827b8c2811e9d3dbe15081249edb11a423383a89ed70bcc05586209ed319f432281209ecf19cc7584d199eca3d3c68c8d4c9ecb106414684e31e9e3d8e63085e49ec3316c4334f5f888614127aec6630b353d6e50481b7158d3d661448f269eaf) (ReplayFast.packedGroup 6 0x19ee1688e4f0bb61ccc5ab867b0d221a7439e8d330c5e143c05e80850f6a1d9a399d0ab14ee1e7a33dca7716ae1a4434e8d330c5e143c6be80890f6a1cca1c8c42907210316597842907221c8459790b505a2393c3738fad1ffa1c4c169875d215e1ea43a58b570d261a74329862f0cf639cc1f384af062e0154062475d8e4242d459782d11c9e24443738713085e1a443ae9036a16b1c845978ffd216a1e027fec7131f5a42d43b98783081610bc7fe8690a17f02ac28b82a11c46182a108c1010421253e204894ea1732fec1dc8ed4965f1c8416a90bd0df21c641e88b2f1d2632743934b2f965e42b6214813c965f1c4c21490b9215a2cbc2178691217e1cba7b7c0ab1edd42fe28b82a11d092cbe59786fca17b0b44005801d01ca42ee2108e76a173111c22685d51a820e042934b2f889a111c1c08b2f0b0a149c60e4b2f87021c4c16a8e93165e03346388780965f42e421490ad085e1a4438f8709165e34c285cc783216f033463850b58032004c859c0b318e142c60558a3c8d7f06b435f47b589f2150a3d3c7b30aae1f0a312c7b50f4e18943e14ad986f22282559cab3145606bc56c4a3f814e28fa6a2c31b05e635126bfcd3d1b7e3a3a64bc5e317de325a552c0a9018529161f382451afd12661e8849894872a9452181f7040229123aec5170e251d66168800b003a006400987591c9e1d72856d0b10e86106420990aca163102c858417d82fa2afa858c40d080e42aa857c2d10f66393c3e150ad85a21ed472787aaa1570b44005801d0032004c39f8e4f0e9142a615a8bc4a14f107c6ca50a38b12428a6cac5cf1b293a861f085891d41429662d8d1320fd36560848d949d170a442e782d10016114400e843f0bf2039469e8574954b290c74581f503fe2a92851c3e51d412d8e2c48b62a1430b44005801d01ca34f25b1c0f91d41287e1508b62940727e450181b1143d38be717842c9d130fec74447658b9e1d924cdc5151335347607f8d1ca13f37b46a7509d88460ea284dc291051e142284cc0d1013513ae27a84eaa12f0f942d9509588de3eca195c66d0655424e0358fe6a11738241da8cce84570f6c1154e9b9d3607ba622c197188a067a5bfc17316fd412605685289fc310ac1798d769f1f14447964e058dc219e46a34c658b9e412235ecc370d7a30047f0423d90a208f46324b5d8b922d72353c6a70d6a018a6e5c2f30a2238146774bc782ee2bba513c57d04723e3a11ec863047a422c6e587cb10162f1c429813705462ffc412885701360a845134bc78afa08e45e3837310b1422e1c48dcb9016217c6e588530afa3f84372865d053a2da26e5c85f21160dd409b837f10b2209442b80ab1b95422e2be880b0f96217c2898eb510a604dc41282a102021824816cb61206908f6431902d047930ce13e8c32847b218411e82b70db603b211ec861101608f409d908f2116217a816c0b906ea40b4300885f0a2642462948b14a11f0f94846c5890962090c2dd508ba11631c26ddc29d1b75422e289852f0c0204dc429829d025e2cf68158b3c9f1f09f47c750818b1a07b41164bf9a1023fd25b6c0871fea2db408845ffa0aa2fe22e2c5350b8a171c2ff5089980219cc74cc5111d312f26080827d17912cbe0508c708c57029c31583bb165d181e62b86069b330bcc28880a71b3235ea816c3890f9525c681689709db70ad476d50879c2a36f2842c14b029206626b8c12f01692e7e5cf8d70970b04040528b84a10700247ce8efaa1032db4128427184e209e2208c51706a90e76208839ca0e7161c24e85ba9a23108c727856912de16d45df82d108c600ec7ce85870b063fcc22a8c9120e50b6e0168d10825304a41dd8d6a804b009416d4b85810e2e1283fc013003a03f4750507d87c216ea1cec3d30739363e2c286131b1e183a83dc5b1030141e617a84baa0ef38b471585f69acf105c6b350758a2e0d42839cb990be941a60d59068a0e3199404b506f85be039a836c1ab196941ae2108e16a0d311946c45067805e0562832c00d012d418e0188d74a0c3160c0f7505fa0be022404587c4a0bf1f4c0428812a0bb17bc772850a8cc319840428089122d1fe62ac87ea8cc31fe404587e8820f1984083505b8896142a1cfc3431b7a15dc546839f1c2941660d5809a9ea3029c08080850182189c3148fab0c663d4282bc08514451aee35d83aea0ab0a7c74250538c8a1b943208679014e14446795051a06a2d8461a4cfd87ce33f2827c3e70b12090c6bf46178c2e054a70bc03d1c2d377e14a8ddea09b0f8412083cd046216ec23e84b10d45412e66983cc99af145c66b4ec386363b0a6e4c419051a3722824c42312de15a472785f500760cdc6ba4c9b8b0a342a31bcc9b0bc90cbe31b863b0cda1b5c2f285e107de0cba823c109080541162d985b70bce091a53bc08714ee189c6be50438aca173c5a78272a08300ac032903f801a026233dc417010e19ea7fec5c11ff940f62118402a0770ed42165039884a1404659503781523ffa81ac0a51edd40ce11c82c2a06336d425d502f9c5e10ba6b3c101010e359a816ca770c61382e0428e0a9ac30a6c6b04ed5853a3b52267c4cf064518962048624a0570d742944f0788de3c1a22bc14f029608a216dc45705b5405608485d5056609d2597c31b165e0d3a79cc513202a3ce2249c4930a6d)))) (q (q (ReplayFast.packedGroup 6 0x3a44388837d0b2e3c3438f8491168d047e1688e8f1ba63a4438c82d91ada021c3aa40bd8dbe1c4c08f8125095e0cc4092811f017a173c36f80550e2614b41c086f1052216841d587a10f6e1da427c8ddf0bee108c2a987ab0a2e0e1c1cc879887571c4c02a86df017a047c092852d0de210341ec85a1070204042168691015642fc1d583bf0f511bc61c0878b0f0e0f6418d8e1d0d2219cc0558d37201114b636f81010662049408f80550e2614b437e903910a514b636f8101017a015438985a117fe14b41ec840d085a1a443788fb119560a843d446f18b4242fc37a452d8016006405e8bff0132168400986df023a02c40928713089a111c3d086f10f6e029c043852d0a2e279a198c125023e02f436f811d0e260cc409e46fd8f161e1c37583d91f610cc619884af8e7216843a190bf0e950cc61c0871103563a040458a16824b02f41c486df023a176c05e8e45047a0e0c1be85cf083e047c02a87130032004c05881250e720a4461285fb2142154c26b8330824b391474085db047a0df43ac8125014e27a2092c41f0b2e3a2c375411f817a176c36f87130dfa12bc1be838301fe049439a8e45047a047c37786ed06363dc41798c928eb302147464735817a0e2437e412587060df439e873b024a0e243744125895e03fc005801d0032004c0538cdb0cfa191439a812518b60a7c3a546fd8dbe0474315c2b7027d02f63ab871f089a111c29180bd0dfa1d6436f80550e261e5c28887b70e961e7c1bc83850f5218ac37a479f8dbe047402a85970e260b4400c80131e1a1e742488b3f0f3e02c437a80a714711e7e1bf90a11ce51e5e3cb87b7023a1e0c2cb8f0d1bd61e723cbc57d053e376c3718bd10156182a05ec6fd0eb20154389844d088e1e343c5876f0f2a148c28880bc8f070e1409d40bd8f1a165c05e87851e1a37aa05ec739001600641bc83850f0e026405e86ea8edf316c3b7475f98b621ca37ec75f0eb21b7c389878318b61dbc37e87368f071c4c36f87950dfa1d2a3afc6df217e1c4a060c08501811d6622684470b42148c38f872f0e26144436f811d0032004c85880cd01611bf620680ab0536303236fc7590e3a1bf400c80130e1231c409a80b28cef19dc36f8dca8eb31bf43af87588f033c443b3c0e507611d86168800b003a039478883ae8ebf0064009813321661c223acc6fd0eae1cbc3ac875b00aa1c4c3af86911e8630fc3a4475f98021d7485b874d0f011d7621481408eb7108c6ca47598eae01542cb871300161134228801d0032111c21f80130eb215bc397875d0ebe1d243ad873e8ebf15f461f86911802182628b829d0c111d7638980550eae1d6439784510b2e10fc2b7844d088e1e243c8875b8aae14b428b8b4a8eb301541ec82d51d261d6c3c387390eb21e223adc2d51d261d5c02a875b0eba1cf46d3879e8ebb01542be8ed50e251d6e16a8e9307b21ecc3d4874b0eb332e470e475798b61c223a6c51719e10e4622684470a4e3b1205ec0871459015605e86fd0e4201541f283910e9a1d5c3ca858521491d5e3908be30e5e1d363a683910e191d3637c80550e9a1d5609c86e68e9b002c02a8013017a006409c80b10e26029c3a6809914da1c423a6c71302020154390837d06f21c7c3878d9901de428c384439187221cce3848c5b0e5d0e4602a80bd07221c7c33dc3890c4b0adc09d43918e260a7c02a87210e12428c07783911f7912be16a841f1a050e4632086450cf21b9474c411f85023d4205ec0bd0722047c218c2b702810e4639083e516c61c2208fc72100aa04dc1f28b630edd02f609a80558e3a1c8402a80bd023e42dc7d68782823f1c845978055017a047c38984090a2e084476a8391014210167ff8fd6872331c4099876e842310241da83b91f0a10b208fc11f1f5a1ea208fc713023e1e8c1c38797042204cc3c342119c921a443398c010a2e0a747d48e56823f1c4c09987870a22180414e811f085e1dcc3488c7101423ffa08fc429080a0fac2058d950c4902f65978721017a047c1088713217e384c3d482b10ee508463908b2f017a08441c88e13056221ca1c8c713023e084485f87bc84231c4c204811f1ece10ba08fc01d0016004c00c874d089a111c3ad87130eae047c3a9852705621d844a785110eb22d5c34886732171047e3ad871304820a8c5f18761129e368c3af40bd80aa2cbc3908713017a047c1088f470a2e1d82108c7130e422cbc02a80bd1e8e0e1c1c883d70422387434886731e61084685f87a8823f084421883d71f0e42fc08f4431870e3d1c1c8d0bf0f3908461c38210817b0e1c389850f017a08463ab8f870ea902f61c380bd0f2e0f5c389844d088e047c300852c823f1ea42c285d51c41031672490550d2102f6389844d088e02f45f1852c817b143c7c3840906360e1c05e82110f0902f67c3873a80ab2cbc39087130dce03141c880550152047c2878713017a161468582991fe21d5c3af8cf51a723f9a05ec50f0e2610c43ab875f0ec2170405e411f823e1d7c7a390bf0f85047e257811f1e8e1d8208fc40b1e8e1ea433d8d050f0636c43ce83d7195a047c7d8467b8f2a0a6c68244afa17e17043ab8517017b102418d8e3f1e5a180c348903a80ab0e4437384290e260b44169838d07ce12bc18b80550152176c33d87570eb210241e88731085a021c34e862f0179) (q (ReplayFast.packedGroup 6 0x34406985410d7d139e34584230b9e28c427384f916f928c63458423126f0a445ef468b8eca0a4415b868b01da03446e3468b9b3e04e4518876502660a4462f80e707021a2c49b8553040a0b24523828714ae038c10b883114d70a845544a47902e156c40e493781ce24dc498855b124924de1438a0114ad1a2e56d8c5f0d1608d46ce468b95be24dc5238101050e1a2c15088b31b72361a523c81718d2207249bc0e7100e20c414380e314d631d4523823f02a224da56fcadf12d2256446d8963050e022c7fd4adf90420404143868b116d28c61bb876502720a4415b8d9d048228c46e380ed15be206408088bb115e0a1c5ee4a31854604cc09c8c5f019228c456f8d0f854222fa56fc133027220ca518c83301ce206445788a501c602ac51847659a1e13e414885f715be1d9268dcd1b03e2295268dc1f11df11d96151876495bf3674659824108462e020f8c1f1040e2b7a0f8ca5703e2294a687c29120ee08fc6ce4adf83ea2b7a682c015000e02725b8c0e3176e2dc408d4d0381c6104c73c8bb699f339ec5454ce3805e06546de85b4995b108c65a908721392eee21183b09567294c53081f714a9280607188b693d727ac0db8a5c8753421c1d449f5995a2a6229dc4c50a762eea0decab313ea06f480f49f593ea06c450041fb83f62a2c7298a40999b005400380969973154c6d54cad95a206bc50b4cab962206f450b4c95805a0392649cff308052ade55b8aa7954e08341078a4a954f29bc10b8aa6990f11bc6c44c778362297235ac0851ff5192620d83dd0d6a01941bc836d062234f4200c6651fe61922021c043080202ca629c10904e931361b68528988f14541a84ba3888a2e8a61cc5cf182f10946b24c0f8daa18e4088446188c20c5a606c5d5181d1df626e832c8eef15f41ec877d07d61dda5fac6931fe919c604386390ce233e41284bf3857e195432d8c0100d6422a5e3c29d18ae33425dac419010e137419682509743321c15c4b7d8352362c0868402950b280c0db81bd15092a5e1b0813095132df45448ae903e62a5a544c20d03ee2a225becaf51516080456e4b4d88463c8259fc2450bce16d2597c41919991b3e74786cf17711a3e3478b711b651d661598758963b01dc059418788b2061c5a64afd8872390a4a7c501129d15460a682650aa118de2108c6a868711ac0e68342865b0fc41f9863706592b6e74e8db707a222ea566c3dd1be92b266a780031bcd2b0e0018d0e957b05a41184ab981c62202332c0050cc92ab675f8f00952312141194a759e661152524c3e1149129b616980550e321ed428e83629493118c2b585b2947f3b1c59d446388c611841d44a3b98ee179251cc58507ca25dc23085ba942b0f745de4a119b520b0a505c4190b7e0fe43198bef022a32542f149f183a606b443149ef88d637a24f6cb9f046127a615e8bf51aa6196a4f3c0e71add27762f78ce2907b06640c2883c92e3032c76f494f80622e82488c4c50a4d1ffe3ff8911140206d45054911837e06dc56447ff94222b340d98afc8f873d6c57847bd971e3c1c1d447b78202170482847b58026006405747ab95b6077c56147a187a631323cfcee316ad1e661428101182d19be102825314850d7e1af8402840b19bc1028aad148e083453a46ab87a62772102c66f155a08141048a488c331864355426b84d639fa3cbca15141d1da65048a8b035e2b1a3acc1091b011d5e05287fe8eab102c1ec8c3919e101be037900c8e6b105476146f587ba2c7224cc4250de9117620484988053117401446a983861aa2399c585212d019e01780668e5f151c809471f881a402a376c5d70dd91496292805489a70dd402a407b80f6134a350c4210d411c661bb80548e270d9c02a47118d46110c5da44ad9fa612b2387c3d518a50176001805c8dfb02a475942e588420b9237ac2911bb11bc60548eb68ddf04345be46ed8b1a3dd236fc2391f25199e20d866685bb00e4072402980520b7235dc603188e331a33fc439088a161c250866da0fa15da2cac4170b2a0fc41f78f6304a1165620b8087065a346c33683f30da61792296c087082a18cc5f7825102220fcc06e8bd48a47040470545218bae34fa266ce2b0d7512be12e84cc85cf108417343bf8a422c5a0c2c185077e2a2c0bf8a90830b29fc55c818515790efe0bd8bc68757132c04f439193de27c40fb89ec86a70a745f9433185020afa05ec3d10cfd02c60558f3e80ab02f439380b10e1a015436f80bd0df20cc43848c5b0e5e3a4431f43318dbe1be4058812505a23a3c2a9863f0e65049608e813e81631c4c36f80bd01621d5c38e872719be1cba08fc5c11ec902c609c8451017a10fc02a859701620b442b78d3d01ba154c36f86f90e2604941c886f90dbe040405e80550e26047c1bc83310dda1bcc37a83db092219dc2be8f5c86631cbc38f8727014e0d4c82983bb1af5047e37c86df023e1c4a092c2d11a7a03741be811f82021b9c4b88710816302f4393871300aa1b7c05e811f024a004c08e801907060e14058843f0aae0cc476283791ca228fc3798c2b0ddd0cc619880550dbe047c08e859707c61144223859520fd0cc602a87130dbe047c0928013023a00641c18385016211342238c630a461cbc2ab86e7014e28ec288871e824b0b447478718823f1be405e80550e261c3c1688e8f023e) (ReplayFast.packedGroup 6 0x65e0a58149032d376614e8a131ef60afa6e4c2851b9137362e08285142537262e08a1310e52dce289829d0b82181a509c513053a181a506c2931b9927fe74f87589373157c59741298c1e0a6409449a986ce0de44dc8c39135113fe1e98b7289df13fc277428185020a1411e44a781a2076a1a8c439094e3af20f1ca0d1426078c4ff42b586e622a45b281350a1e1f741be835111390ab676d80f9056a16446e48483055937262c882b51ce930766e48c1c98ab31542768c4896cb0acc5b24dd39a26372615983cb18dd37167448e6c9b5f075478981d894db0b545364d6b9c9a107c2b385f4993b111464e4c2198423502683cc610bc133d67d6813a99d302a472a4c9d8896149a1b2c36510d12cce24a853694770c6c0558d6b0776341a094c0ab025122ce26e8a3a90b70a6c3198f448faf0f4464e433191660cc46d78cc10fae22dc62d886e8faf20c40a38eb9116a04fc4188e4510b60a0463c8b330fae145c1bb88a298cf176c722823c866322cc6d78cc1066222bc0b18c3f0d2219cc63388b710de31c415880a10a1e147467a88a286630cc445b82b306e62d9445181350a1e0df43eb8351112d0cc614e8dc5116a0e2472287d710b60a0404283310caa195c600863319d20fcc1f581169b8b0a145e34cc78152331a2e9c1010542174a660cdc51161310e08485cf083e0acc6218d6d16ca163c1b38cc09b8b36bc459886f18b63ad445b4db783a6069c2564daf828e22026d5cc0106a536a614782cc94ef386c0ea47b789c2218a361c5e508931b0c3654147902e051c09b88310892225c0a387b7071204041c1888d14ee0dcc4514d999ade311208fc101023d35be001903e8f6f051c09b81470892225c3db88311b3204e43eb8b8585422e123dbc147116a20c445881390fae1edc45b8c6310dd29de3eb80a714ee359c66d884504f619f471886451fd1325e2c28e4d1ce1051e40b8449112e051c4578c9709ce1f5c0438d6f10de31c405090069adf112444b88af028e325c27387d71fea1a445c18d991ade20c264bc8af0892225c4588c9710de31c409980a10fae32fe0439006992f22bc0a38cbf1b31051e0a3886e92c70a2c2cac4dd0b29051e4b18147115d258e4378dab115d25865f7863320320fcc6e4495f81163caa4adc5b50b0615da4a1c4190516156464b444988920df440b8449083a250c81c82910b9e17ec15b80ed02721f5c0428287068228924a1c817116236dc2248137056e37144b0895f17c60d9c4b1895b0b8214446d480ed12860a3c6d74dc784820b326e2c86f089222d463181390fae1edc45b4db790de205c2248137106222d40808c6302721f5c6db88b69b7304046dbd03516c23c8a51cc4790b75174e8168cbc897714446d44449864a058c457401187ca174c2c28a39002211240a58009029216ec25d8065032d36a67e18f3d1cdd365620c8fc318c2382a63dc4910c430bcc31042ad8c1e1a8c15647b3881a10ba3d8c7b30f62007a61cc0ab0af10aae1558c9a980b09f414e82bf0caa196c600806b207632f238bc27d20651c560d88b108e070a4c61c464f88ca11bc2dc463d853618f22c0c9cf16461c0210ac207042a361a2bfc36300a9157684986d482c7058c40b44c18a2e3ffa24ec4390e0616d20b1c86f112e058c2148c7b110236a44188cbf116209f463c83810fad058e44b886f1b2a36ac0a3c8b51b520a2c09987d718e2028407c82a30e2a1c5c20685c1189e22cc2c482410462058c24e88b10a263f9c81786910d260214040865118022fbc0f38d011786179426081470afe16042ae864e893b30144468e490d262fbc5e185531a5216d424e86a29b5722d44188a1f1b53316c45b4a1f881a287a6cacd951b32103465f8c710266028421787d70d3a18bc060849910b5369e5c081da997f144c41882a11d0a1a4461e83b7076a32fc6b94c8d812232326d1ce0b07e63f0a19ec33d03b536662d088b69b2b2ffc4584d8d810a3e9a6c0c2a11d59185615985d502120f241e3861518dd35f62ea8d6c9adf040481a4d6d82120acc6898d8d16c935962898b328c7b18f4609c27d057d2f461db8bd11825354e0ed81d31eda3bb269fc07b04d519ae17985c10cd5335e20d83dd1aba118c367466b854202ac66b43298a22170420a84dd06363cb433586cb065126ee2898515137534e61308d3780f6100a3dece150f7a3b341d64ca988823c543674c7587ba3b847b686ce8c2f1074635435f809e100c1af90248053185c0144c69867a34f22a7c1ef0a9e411a62fc03520052ae655c880e95ab2f4c2fb4aa384a607ea0bbc1770309295652a8af5150b080c56e4a038dbe08dc42541af950a2b5450181af15452f7e36f8874960338d45804adf9bda3e6227bc1bd107913c627884f71c9e30a401d8ca91ae92abe7698dbd0bed0276001800d01392aa6069819e95270adc0764a57a0022bda523c5cf04ed063e5818fb9142d060e7358ad1157e077458241779532060c0c78af702ee2afa518ca99030727840c18af68e032c0c3808a988d7f2abc35f8a93036a2a0a35fcaaf03763712273c4e702721afa3d0caed141206fc57844e78b4204cc2734765848a16d2273c4e710f2209c1bb90bf10d91afe2738870881f103c3d044e789ce3672345c4230b9615942fc44e78eca0a44164823f146213e4273826f0436))) (q (q (ReplayFast.packedGroup 6 0xfcc128889c810300046ec89af010e02040884477816200041b9838911521f7400090751139101662d8804810318cc04043f58a2e331a17ec51708090bc61af831f0ada2d7a116c1090baa0acc813875b1f2d02c615b813f000222ec11688c91c360cc405882b702120bc421185cf080609f417e8861052608841578c71028209d4056838100f50bf614e840d00020afc7c186550cae0ed4600863318ae181445483f306d23d3c44e42f1800208b4464829d1176103446382850b822fc44f4887503ee083410782af163e2ac453c81eb05b908b662d8221800221d2091c2d305aa15fa078c1f315d502c6058800101e2103417e883681e3000445d40df8ada14aa058c2b7028202c406f840d0002232460288c081bf00042ea8c8f10e902c600089bd131231c405689b50a2a316c848408f905a0ca441740018002136433d800109b2136c29982f1011e187c2a985690162316c46240b18c7e230a047c00109b2136c29982f10202023c0588c330ad2316c46540b189b6136485080010a660bc42c4841b07ca0adc5dc8e8f044200ec5668df71f3a003c06a822d0532037c6f582351e7202c2070cbb91d1e00ec1f286168163040413e83e5057a19545c180b1115a16cc1b38cba81bf14845dc8e8f007616241f282430aaa16e2047c00109b2136c29982f102020a1420c863d0aa618fc62d83f50e5a1ca414d8c790246037c0708f53057e1e64078806d0cae11dc5f786231d46023a1fac28502060fd22aac4a10aaa345a31ec419050a136c26c80010a660bc4080841b07ca0adc5dc80dd022a18cc32b8acd1bee035460c822c85e30bc441a42218b12106c1f289770e661e0c5248c9b0486088481842f185e2187c2b488388c3f162420d82b70f06292409d837f0d9d185e2d9813b06fe32ea2e1cb7904e21152178c28518b60bc22aacba7181114ce26c84db0836000415b85330aaa15a44b78e4f0f06344409d8acd0076091c1bf80d3001e0bac68b8b8f087237922aac55510ee1b6443c455590ee0adc20d8783193604ec068837f0b0a292473886cf06ea34fc2b182850832155406e8d3d1df62e3c00381d703de0a5c0fc45558202216c08a45338002209a26dc4d90002386c26d82b702761e0c1bf8375112e20c44588c5b116e0a7c44688a305e61b1c693867d077a19146b944db9c3621ba26cc0010c5512961f0856b094a16ca22dc26f1bae09d2208c4211fba13bc84343f585363d12047cf59011d0d3e2998cd50d5e0fbc61342fd820218f2178cb73107509b61f084211f8237d46fb80d50459040e1428b2e8003386c2088ce10002040c0d1c96f214239d2081c86f01f2107c1f285cf1909020e14e85131679000670d841100023382040c6571c7d000604080012142106c1f282b710ee162407c82af18e23df46428313045a09b412f804f1bee15ac5bc8ea7090a02cc6f38231000a090c0af89f08003020420d800107ca0a14041837d07060dcc081858901f20abc5248b9f0d9e08c42a9823517ed040e2e0837307060df414e886b10d2261c43640a3a0220412041c00101020a1420d83e5056e020c07c82af045a068c6fb40839b920002040c08110de423c1c18069108a2782040c8b50002373445840019cf638147d688cb04fa106400088c506fa0e0c4508373112a021c4568a690aa6351433a863317de2f5c128400188323eb439587290e5a106c850810907ca1df445086a106f2225408186550cae020c339863317de282c06e80df01c22ee42a985630bc2178c60484db09b20fcc2df85c308e6045c30b861f010222b400080a319c9040e084872b17e60b0c15f8235053221e407c8e568107428439584190efa22841bc841b0d422fcc394872d07ca195432b86730c662fbc5978a0b022231f408a85e50aa6116c2aa80830102040c26c8bb9159a003c06a83cd115e0bc417e88ad069e11cc05183f49caf22bc4f64e059f5a1f82642c1091909338620884308347154c0d186d70cba38fa5aac0871fea2fe434983f10ca62d52642c5891909333e2428c098d421084601cb791fdd2fce2c38c2916f23382505c3f10632282c20148af98d617645bc8c291f451df6043877d1d51104609a8e6f1c3622bc702827d1cae10341f08c0317e6162407c82af18e20f3402980a1015a0bc41188235053a0af44f4865507de1704339841111552fce14e8bf310ed300e1f08c030b1203e41578c7104862e5c0568c0898070a7443b85c117e2284c2a98873096227a411a85b90af610bc6018cce9caf42dc438422d8b120f84739822c9c0b1d6c73c4c0987c216241e68243209e302417e4bf783461b5c32e8bf6930f145c7028e56915f261c44b88af10de31c405688a30423145c1088ed4930f0c940b190b7130d39fe7b68b9a9cf73eb445b4e7992de39d67ce84f192de15a421181090b9e31942fc85f505262e6427882e09ce708cc12182489cdf3eb485b88788d3732d434d4c6582123192735cb990a09394e06e8110985f0fec6174e4d84aa096c1164e43817204ea3fbc08b0fed38fe14e82be98af315c30443d38fa20f4c6864e35848634a2710c0e314c52cf61578b3d18e129ee53d840306ae14a270dc0e3072a384e0738a62990b32146384deb80a608ba6f4c0c10a223ffc3134053879a12140294ddb810a303c7e149b981c626e26d5cdab0d95) (ReplayFast.packedGroup 6 0x20e041812f0c0208ac75a8080825f020411c8001035e0adc62d812b84962bda047c75f1189020e09a807b210601e404790a107ba106c04185c9016e0e3c36785650a3e183430883c7189204ac0978b748107020c0408eb5035d020e0d7807b00f20f7420d889b0fb6020411c827d053a020a0d7c081047209f403c81af112901ee1bc807b050108ae03c88350572231203dc08104720004040841b011e01e403d837f056e1f6c3e8849104561f845ae8ca304962cb2115c57d0d7901ee15b80b900f604ea0d7c22b118901ee03d80f90172023c85083dd083604242e78c71055e1bb4749902705e211da03dc0b9056e04ec00082b70496020411c808f0bb63a4c81c833520ae08f203cc08104720adc0478c890a460e241be83832142420c29980f906e60f741be841b0706176c08485cf1c8a31c415786ed0806389411e8cad00f20ca403d8323088613240d7821f1abe0f32291c0810472023c15b80010a45155616d86f48a670f7420d8ded01321994333452387ba106c1b98c8906fa176c08485cf1c8a100c1259099047a32b403d87688a37173c6e244db856e280a064c0c91a9d13367c084cc830f008c0c343ab838e0eaa26cc147120512e661f8080895b146c28c851d00aa1152236c58920990fde0cb84ac865f1054197439f8b5a12e21b0c3f7164d0c7e237839e8587119c82e42bd8832148a142c41b07ba076c0ea80730c85045620c88350efa20b203ac0750c85023e08a808f063e20e415c88ca822b04d404784d9063e020411c889f0fbe09f44658417010e15f4081c29d1d562e82047c0810ab2020418f808f022a0d84142829b0d9a20ea047c081047202042ac808f01ba040c14286570585023e084813509b2106c1ee80810b2e38443b0831f011e34f45dc8a150aa6356c23685d70a963ebc11c82bd053209e41b9807a857b0a1415e8081050a106432a8657180218cc5f78cd10bc622841f982510fc113661be808e88ef106c1ee8df7159a14847a0810b01ea0ca21b0c28501020af432a8659170630043318cd119fe35cc41d43298b86164c548431f811e17541be841b056e35b464442b9853e020411c8a2716d22f2406e8659076e2ee43318f948457020420d83dd1e5d045611c8080811f023c08a82b90456020420d83dd113e09f411c8128857308ac15c8285063e020215cc28508321df45b988a0845708ac461808104560f741b38379083622ac465889304720c0c33b422b857208aa18fcbc7118908ae0408379118a08ac44842b986f20a1420c841b07ba020411c85590e2e284432c85c10606225208ac2b7011e02e409d841b0102165c18f8d7c811f045404787df022a023c194836d05710ca608a808f0fb6045404783610fa61f5419487e086c31f7c1bc82b981021f843e8822b847208aa047c13506fe0e141ba808f0a52230c4dd8b14816332d46bf408f811e20d436c88c4811f020404780b1114208e444a8f3505721b42047c08f1075045615b81150276106c0408597063e1f3408485d518e20d84158431f82760acc2ea81090836100c635831f01462b346ad852716c9045662d837f10ee316c4398135050a209c08a886a8573106c1ee83028107021c20b808305711016054895c844302a420240818102088215fc463096d0ad66f6907118d104a604384170586020e32b865b0c66020a058c2850832040414f863f0b82154c5dc80dd1781020e3388d1f022102060008e1b066202c404082bf06fe03e420d812900020ad423b810918e2020c2c885d506be0c4a041c9c30106271a23bc0b101020afc1bf80f9083611dc2c88313021231c42ea835e88ef0a1400080b1057e0ad4040836718e202844648b73136e101628b829d1c7e315c303865507720fbc78f42bf8252000415f896702020ad44e18081016210144018d610c8219e44d442bf850a02040588001057e040463c84051e920d9c3fe440581620dfc04042bf850a0ad4000896516e6136215ac08106fa02c2040c0810252000415a828518b6271a15ac0810162106c00082bf01f20ad423b89b2856b00040588129057e03e4040841b056a11dc4e342b5882e0ad415f80f9010202c420d8001080a1df423b89c4880b0afc07c80810162106c000840508ef164430a8312880b04d440242b5857e02040588001056a232215fc1290002231c00082bf1139045614d8114857f10140588001057e0a6c08a88c0857f000441b4115883222cc15f83f30cae18cc5f781151eee3a8a202c081000211dc2028c7909b11016000840488ef0e24058408184fa0204094800108ee14cc2e084db142626ba299c9671aca270a26dc41700020a742e088b30db22592040c27d016204a4000829d08ee04d415f86550cb6300426d808113620d4c4d744db90060d4c4004081882e02c40408d2b0ce111de09480b10712000444e88c70fba170420b80b1010e38fc32b863317de394c5ea412988ee04a4058828186fe1892094c2b7016211dc64482810162000415b812889b3316c4b441299192230444e88370b921644080813b0252375223bc2810002328c4644281816211dc26c90390501136623b829d01620df400088c11c7e19548448367115111de23b827d000213646b2883689b30adc0588c890002230223bc4770162000409a87dc88ef11dc13e8001118238fc50986570c66)) (q (ReplayFast.packedGroup 6 0x13844c941a3934a138c4c84129800220a40d1888101ce2ae400081ab026a04a43e7863b010a1b5c218888913e6026c19a8e928347068c09a80010f9e02140d58889052e17040d780011112106c0d5837d0d42221426f8d9501fe39ac59b408382ca020c08c46058002021404587f4873b06e40d68f6d1715020e0008829110e020c4408ab9176e1a1c31d8129800204d408880850f9d020e1ce8001110e06ac1ee8cad026a00043e7808507ba107c0d581090b9e02dc094860510fa020c44284e114562e64283408387ba173c05b841f07060dcc04186ce8c0b0df428fc37906ce221443d810310fd0e760008887111210642e0851f0ab2178c14c86d50c721a145db888108360004444841903560a5c09a87cf010a382c08880ff01ba2ee46c88a148233059430f8119117d07f62718a2a825f040405380c10c4e18a47d5863307d2363208cc6050c2a046427288ca823318140fe8101083204bc0a38a010abe046431a863b0d021b5c1ce8ecf15b222520fec08501161f841bf88a0825f181430a83e50356106c09785531d1e37dc65a81fc8c2b181430a86230c4b0a4425c4623883e06ac1ee81390fc20a440428a25056a026a30ac8c90c0a232c2ac812f827218543f0812f11890cbe271832e8c3f22fc30281371075139614884e483fb07f4136c2cb151103d66fb8df501ea406a0b2c16504da2172304cb2905922cc2136c60902ca09b414788710546186630f88be8c130594128c0011105059613682510bb608f40b28609052a12e414a82a3166240e42e7841f07ba04e403a8a25054237743f04609852a173c81c841f09720f7409c8075144a21ac04387cc82cb0ca40b283518202047400080e10f0604ec4408ab910f60dfc347887c82cb176c11e8001023a221c080860506a21f3c5ee8881191222142be841f05260dfc43e816510f60a8465e86e10cf23ac41b8887e82cb21f444283dd110e15f417f83db09222cd423184b71b6a03bc0b28f9a86a30474721425184da0d4430486190c2e218c1f2810102721f2c4288bcf0aa60ed436a863904a2215c1b3837d10b20ef442f461f85422cc230cc6090c2e218c2c688608c2f0a3c581435184da1824432835102721f821a8c0b90c2a0d441b388ad014e02e408e828f1fa9185609c87e106fa0dcc4508d6711591826302811d000222240008c890f0604ec1ba837f110a21ec43e810f10fd181e00088890b1a221a302c0011115180e63083b4877b414c2888d7b0d4a0ef433c86e11a011636150851e81c316242b480e08aff144c28b89988a77039c2e78273208637da03dcb7900f514b61478d9a8a470dac4cb44bf81aa37d2209c58d03da3282136c26d082612fc00088830a46217225fc26d082620cc42e88bb0002220c14a84b9054a173c14a810904ea069c2118ddf117204242e7903d054a09cc38d871d02661f644388c7101f207b425f888f170e0f7c53a44bf98f60d6445244138bb608f420984bf0a470a54272cfeb097112fe000882900021c2c445870d083e39142e7810909e222140738ab90a2629ea209c5db082608f20a2c4e50c320512209c001082620a414a883b083e391465988350a262ce4294853b06da12fc59a4413826e000444588870afa391414988850a26148c44080e71572104c2ad870f14e61244294836d10f5148e14981090b9e0004385870d083e0f744338c7101f204d415786ed06be09d41398313034e37dc2c9869884db09b442e826d0002214c09b882488eb0f6c24889428863157c1dac419178509b6218826d0002220c45f88bd10660a3c638810901f2028409987d9076a22ec25c800111060a8c80d81ed0482162411884190e361c741f0846d090a22e4604877d11310ed645e84190ab22f0c36586d5180218b4678874d0a26229445c836916b62262136c26d054604dc147883910760ed46e38836876b10642ac8bc30d963004678874d0a2620bc1b9883484db0004386888911161c2c41484190b8204d41578c71021203e43e780a10a46221c1f2852d110a144c3be887d083a11d430183b51a1a220413686a1115e154c43f8bc31ffe1b2a23ac0010dba1b844dc867908ea2202296c00106fa21f483a837310fd148e0008889083215645e186cb180233c43a6851310fe0dcc4424431886221c228fc55908ed12e64f3814688ef10645f3447588322fbc5e18553000214b443e8e4706ce0fd443f4431865204dc413435191961f84462859511410ca6000886686470cb480c42f18b262af2172c2dd05c90ae60ab83508503380c0fd427d88d20eba0ffcaeb03fe2a62095c0850fed04a604d842114c9020677e8abe80f317047e14001800201e4315400182560204000857d00f20a7413e828118e202b4452860902521b92140c07910e100061408c5b00010a0603c88bf025712e434e865d0e2e0202000c08100020adc11c812a84fb01e4218422b90d20b6443541038922040a0d8c2931966381c5ac41af81362892097c4df1a0e0af2094c65d182501e6040807900020cc45db86870cba1c5a081c5110a6e1ab43398c011b95020e2e78a2513fa17bc51581b11a72281203dc47504e901e604182b70f0601e4041838500f6020420d83dd1afa3ad4040823904fa228409487e080f3020c1c2807b00f21f6c44d8087082e106c6be88c5010215f411c827d0205) (ReplayFast.packedGroup 6 0x5c436686b58baa2ddc43a417188ea05c402486cd0baa0afe5bb87cc82e311d4024841d06f21ad41ee837d05960a4416386cd0baa2ddc30786110b1e162c15f8a1515860b6c43b828f0162067c0b88181107a212458c86c28d6b11d40248147056e09ec14786b501d91b1e1e18be080930d9c09d80490d9a11d61be837908e90126024837d188511d640d87c51022205423a862080930d9c1be804906f21f3c36388848093012462d868780022032024c049085209ec343453b8a76241a366c4290cf709ec041404986ce0124081c00110410126000837d103e09ec024800106f2206c4088103102901265b9867a808b011402483128d8f1b1c443457f8afe266a363c87b18f621fa361c4df010a2bc450483410a1111262248fca8d7b0ac4638850f19b11a9628888148d3336ac20ac4dd08291a3e35885388d0f020c407468586621362340c0010f89089e21c8680844b089411346818886142a33dc9a3000224aa338c3e10ac616ca32dc4cb0cb519b62588c4a8cb7173c5be4659896209140cc465789122f4a32ac4671635193e27e8c548c8b151c75f463f88fe38a231ecafb15da06244eb4639887210ec734816e8c6b000c8324631835606a22c6c53f0b190b9601a8ccd05c9041e03981c11b49009618081070049163623c858c8c5b056c0ac843b16dd0ff61fc83fc8c57000440d404ba096012a302c0030c0918a636f84db110d189e2688d248c4b158c5df46238cfe16d230fccd3026118660cc84831d7905960b2819e8ba316d46a085850ba219b2175c2ff05d5062e15482cc830f00bc023818b00c5023648a85131235008e011808d030d18560268b1c8c0f38ec70e4227844e0f32302c43902dd180e2348d228b1b0d745bd402b80563b7a29dcf9f1215147e4f18b3489cb107c765444b8a26112a25dc7cf10f6015c420449b89361f1a052c0a501561f9223acf551039112e49685151241105620a8fca8863144c41043d387a608f4270891887a7137c6bc412f825e26fc3db89ac825f04bc4ba84dd12e50e76042808b0ff50d4621e844b0a090cbe5208c7714990c164a4894a856b03947f98ef2835f06ac05883dd08360dfc1c480d1056905960158d2c825f137c27189aa823710846f6411984b62a72041c1af025e046c041811902ca0cbc25c8871026620cc151858904820f8436d88bd0832170418281ab108e0544535864f02b50cbe0d7812f0236020c08c8165052222f420c85c110e204cc419832f028e34342188da10d9636c46008c3511710cbe0998833052222f42e083e1065e0c1684683050d8622e2197c3e1026620cc15181ab108e13340a882a115610c1626f84e31f1a22e20d7c1af0106046c0978871026620cc15182910c310ad60d5839c835f046c09781330106046445d88bd0b1a20ca0d1c43d20b504be0b281ab025e026c04187d9010a046c0d18083025e226408c8165117a1f642e0808509c6105c1968f64825f020c097811d027904be0418833025e05943ec80850236046427288bd035e051c0718c0f086106be0418833025e1a8421083e10e361c7408d81651bf60a945f982b506d206bc07c82411b6227b215ac8bd035622e4735825189be2c420d7c08310e104be0b280830fb2021408d88bb025e3fec0a3412f81061f6445d812f117a04640b2811b035e10943ec85cf17fe37ec6388c6b117202846f488a4835f0a4421285cf17fe37ec1528c6b11722294081888f07be14ec243412f823205940428083023615641da86d50d0a2edc0a38559076a1b5431c86cb0ce6170420c857d022e04441f880dd090e223c23a88b910e20da463888a50142339208dc08304a104561508ce71edd02de08880b70c61020e08c81650106045408d84e5035e18941bc837f083e06ac1ee837d06ce0a4409782b5144a02143ee87d102061f5215ac3dd056904be0d587db114e02140538a25213e28da08dc11502360c141f2836706fe0cbc1a887df025e22aa1a8c1010b82137c7e18d950f9a1b4c3ea858904821acc2888fa10b750cbe1bf837d0fb6230c0948cb910e5046e08d8305835604e404d905f142d046e09c837d060a0de41b3832f025e22ac08d88a8865f1f743ef87d10afa170423a430591861f6c460811b8ab204a208ac11509ca045408d81af835604e482f809b03470a44512411b83460de409b83670235068e0d58139026e0a443e38835010a0df40d741158346051c0738305065e04e408a432f860a06ac1c4809b20be358a182c37906fa0dfc09b8305107220d407185c11bb50c8e0a3857301ce038c15e8a7c860b0f4c3ef42bd8abe0c1446341a3834604dc1b3837d107220d441785c10975045609b8839022a1f1a0d1c13920be04dc41c882d0832138c1978322823720dc4158103105d02de33983f4810704640b28083023602dc1a88328816f046c08081a3191602dc6608001110e2dc443e40b7857a06ac1ee8c8b083e0004442887d09c2022c2e78adf144a0f741c280b7145617bc36742bd8356181404d8a1683470df4000851f110d046e08e81ab00020a5c30382bd191214240d1811b0002039c55c8a70823706ac08e8101052e32242848001034602c45558889065221f47c8808b065e090c08d820b16490af6000837d111222142e08fc31b021b2a094c6030579020e08c81650252020a0d1c1a309be))))) (q (q (q (ReplayFast.packedGroup 6 0x1c8c3ef8cbf099e1232053c32900ce31cc3ee828b18e2028420680a711820bf4454836901af32fc44e40bd81ae18ac44e83691151029e29786290a260a3c8158b3880cf0a94084800100ce0a447f585cf028e039c13a84b901c60a1c3448553042603b438185f714962834719406780ce21dc033828b017a1f5c0a380a710e6185c079886501ae18ac4508369115903ce3eb814705160a94428832901ae21ac07985530aba0ed2079c3e1084203cc00d8df4814f1ecc3498bef0d2219cc2ca80a7054a0424194840d030e1cac450842101e6154c2f183ef0b7e33a469a4187854a0ca41da855310a20a3c703886b01e70f8408484210d4242f46fa80f3115e028a05ec06700f70ca43e64067854a042407c8c7104821624050841308ae08c405e807b0e4e019c1f08ccf018332fc44f4067817a01ec2c482a501f20904118814701ce0f4407186890aa603044618db11c6a2a9c3358067109a015c4e640c1828e0f4420680e316ae1a4c21a839b05ae1a5c359869d0c5e18cc344855301ce02f403d88cb0b120a9407c8241046231c4050832900020304076828f040a030c618818709160c045f5866a80f70a9407c8c7105161f5c0a3846d0482104c07c8ea107c20a9422b81090b1208c46678fe70d262fbc03d88c511360ed45b6869f16a901ee7f386930c6603e42c482a5048208c41f0848508263a8422b8109199e029c5da8857051e01ec2b58e3d00a502f62c482a501f209041188457082631c408483290fbe1f84373828b0b8202f40a383e1199e11b43e987db082b157420a45c581f20aa41f082410b12423414ac295046112366188513091e12342e28cee8183363468e80c08d3f0b5c34f42bd828e2fa415e4329826642dc19442bd881a10a40a38adb057a2fb2341c87710e621e4289867f85162bfa338c28b119519ae44a8d0d112516665148a230b3228ba315c0a9081a0214817462990c2029c463457f8a5e15fa312c1750c51188e2508622857b0e5415e460f9fee219a0d7c011035d031e2c186708057031c01546038b0618922ecc3450c05110e0088ff88823110c208458b9dea36da2a8c4d10aa10fb60d58a9c865b0fb419642718bb209c2278c75b09e114fe1f28d6a8a33004458144f78cfe356a07bce6702d603dc63744cf881a0214717449b90ee029c3e644758e8600043c5446192fa106600088f4880b236c000895487e332ac54c43d592a2000446943d3934e000449943c7800223521dec62b11090d5e00088fa864729745838397161d0a561f0805282e3137c0458d1881af25845fa40a788321ecc349863317de368a008c3f1014e2f8c008813907e100461f88291014e0fc40b88011052a0f7420d82cb058e17545bb80750c1e18441e3858b142a2b0c06b836d06ba0d5c7878c7519ae2ab4201828f04c213da06bc665071e133c20180d71bea32545d484610ae10a561f88323077905c614a80a70baa0fc45bb83d302e20dcc02a801108ea0e241de80e707e2051c1ea829507a605c409b837304f6126c20287dd1ace22a2202c0e308090a561f880a707ca161464d82951e8d101605a85730fde408c2028a3289370fc400883d3051e215a1eac0a7077a17541f88b7707a605c41b980550022165c1ea847587ba106c09c847487ab17545bb813706e6051c1c483d50936327c43b449b816a165c2b980e72042126c0718a3288eb0e0c2aa8ca905960b1c6068439087a118c556819f02da0a3c41e43f1877a029c0008f6087a7029c1e98be307a6029c1de801104f614fc1f886b50202022c23a8d03028d11d676285190baa06ac23a43f1814e0f4c09b83f10baa2ddc4a243f1877a14fc05383d3002209ec5f082a71d8a0f0c28c808b0baa04dc0d5837300aa1bec6068ffb028e106c09c80b1070614cc7b683f08a7f029c1e980110baa2ddc4354475883604e405883830a6614f41f8cb7d03790f4e05381ab00220a5c20f8d7d19110ef602480a6852b0b1429f85ba82e3176c14a823c814f1b3441086cd014e19ac0b840a782e2004414883bd1026029c40d84dd051e0f4a053c171077a029c40883f1100e0044409847506e6205223accdb0cea194c39a828f10150f4e2848b10814f1b3405383bd0b820e0c13d881b082a1b2c7c7836d10290ef623a8170814f05c41c18011122a0e143f18291014e0db448740a7802205c448c83f1119e09ec05383bd1a620fb4365828f07a63f2a1f8c13702e10cae34183f106551a666ac86c10b6905c63668821101e09ec34c8171103635944034171871205c234cc13502e1088606e896f157105c63e2822102e2176c0088293013608f40448a16844320841108171103e09ec4078699103508863e2880f06e6208413d8221102907f604481fc8d770e540008ab88cd704e43e2457b91a2407446d44758522207a0b8c011102502de62d893e8093316c406401186fe0de4024837d06ce015405b82cb026e0a44163801102e21f543e887c70fbe19ac3f0417184f60f9402a801102e210a40414171900e208440a88111036207c28885c1014e34cc35d83bd0d9615ec1f68fc90b6d02de024813b1f5a012409d836706f209ec0b885db08ea203c3e7887b10fe222c81c8c65047a2ae404280b688eb0d9c0008815104208843e24171885209ec041837d101e207c4108b73103501261b3804908ea) (q (ReplayFast.packedGroup 6 0x1fcc0f18087130508ae164805b0b4214942e780b5051e381c06b813d083e0f946128cb30ace16b42b085a709da302c22d81c31dfa06041158c4d00d108ae0c0830b0911016e115813700b508ae02d8139045508ce214805e8457016c11582a318c608d4120823308520ca219ec14701ce35a2194c083160a19c4150831d851620e2119c7c5103a207c40388211e460a843718bd1194d08ae05a883f016a016c06b83e51dfa0b24147833d06fa0e0c034822b08361ef418e8284845702d402d82c901ae0a3c19e8383028e0f941be80690f9a0ca4326823304550cf65f1880d0f9a0cf41b68069046627644eb86710542209a115c22b13b50cf6294868286533bf40bc431d8a820602119c05710d105e64f081791531082619d833c8227312468540f380de02ba02dc209022603cc02d42099032044e1048113008208ca104c1130412010440f8041046a102c40e83d9179a389a104c11301e60104410411381e6044c02d88190227044c104824101e621dc43c8a1f104d082605a824d0546044c079828f04120c66465883905422c12104c209143e31cc41b4113822608ce120880c822703cc40f880702262082104c6711605044e61d881c80bf0a2c041405b81060a2c45e401f80be016c346801f03d608ca006c019001a001400a820881e7316c5f180d7816a0932046c3d90b3e1b14035842d0812023453340b59ba2326411f828f016a108c2e780d707ba428409c813705920c7205ac2c9051e02d4079823f193209141cd8df904de069c0898083051604dc41c411387ba1d8420d828f1c0e04dc2ea8319065218446858d5b0a4e19140898c48873703cc14788bd06cb0a2c58140b5859202d42e78c990846047411f828f01ae0f748508139063b0ca43458cb30362116c27681c3063a09cc0fc810b158632546e18def1b6a066a18ec3dd1766036c00784851b6a19240cd40d781e6378a05ac2c91932047406b831901e608fc041828b063a04e41b98757016a28d218ec28b13150c661478e0714da30341cd84f502ae04e41be82848227106c09c83671eda0a1206bc0f3047e044c06b8082822703cc11f8c990226106c43841138baa03cc64c823f048a0a3c37781131dca356c43883dd0272184468585270c8a0d9c18c41138baa0d9464c40f381e6044c153831c822708fc1ac828f1c0e03cc0208429047e091411a811307360c7611f8245046a0c721cdca6d0735044e43a83b507b2044a1dac8750ab221da1cdcc0d09ea055c253813c822730f434886950d2e2e0c33186b310ea21cc67f811310ed0d963638328863b0c7461e86950cc621dc43a8d57188103ce11f80f306b3010441343299bee2d446fa40f39932108c2e78ddf0b4208fc1228235184a154c079831d87b221d2079cc3d0d221a5407986631b0e21e218cc6431aa50bf63da8524857b079c1478ec0852b3b642a583f683cf14b40f3421d8b120a5210ac28d1e4d08267038cfa840b074c0ed81a70a05079e50f887883cb033429241a1996e38ec7f341899d7610ba07ac3e101e9061e02090ac81e703cc4c6414581ce38840a3411399ba35cc05581e519963c74436836510d503ce6c0887281c720dc636882281bf08242cd40c380ae2a92060ca7703b502f621584951ef1029e4e48a23031228a2042c587195d010602083290eb901ee3ad842316b2037c22a404d809a1a8c731849c80cf34a42588ebd08de0584671800302e63a0a020c067054a01042ea832900f602143ac901510e6373c3088dd31d3e14740078b1c810b0ca402080670f9a021461f86930c660874206828f10a236341f98c4f10ed02161948041054a326c033807b0f9a08742ea88c71182373c30880bd0a3a2184051828f13fd01ee0848067008217541528c9b043a0ca4297807b0f661a4c5f782bd010a1d6405386370182030c06bc28b10ed030e43b8ea510d5030646389631139029e0518e9a810b0a3c24d885080f701ec033cc5b0083010443c80850082019c15280a7052204242e78275018221d461f8693086a2edc0a38423207a362c6ef88728183176c3d986910d261a5434b8c01086a198c359887507b22edc0a3903d1b1606ac28987070e0a33bc24683f3010e2fe410a8112810b01ec020c2a50212029c14885cf04ea019c1948c71014201044648c3f0d221a4c3398435176e051c211903d06321f846c58ddf118a395465f88ad18d62282020c0c1054a042405382910b9e09d463880a100ce10340428c3f0d2610d45db8147084640f46c58ddf00820bf44538c6b197e226a020c2a50212029c14885cf04ea019c63880a10182021461f8693086a2edc0a3903d1b1606ac34b86b30d3a18bc3488c010ca206842ed8513186233bc2498e0d197e079c061848f0b8e01040a240858522173c139808511822ffc06b4085881a0bf445487b30a261a5c65f902f0d66227403f80850a6a0c7443084d7207a369c60b40c1814e04242e78c7100ce0ca43ee8c3f0d221a4c21a8bb7028e40f405084c106b21f52053c0a710f2029c033887718e621d2053c06702120ca463880a1014e1f8433888cb11921f5c61f8c4f0ab2051c348869307e60fbc2df8b2f0ce62fe406e88a10842121c635889519ca22b2053c067014e231c61f86970d661a4460083290fbe31c4050840d05fa22ac07188c306d20302071c3d90e4a) (ReplayFast.packedGroup 6 0x5c00882cd0c463b0409b82fd008a055c0a4841d01ce02040ec83331f5e099c68d4081801a02f400882cd01ce099468d4075809a02f4008800d002e0b343118ec1026e0bf4022815702922de420e83350806099c0738d1a809f256c2dd4045883a004475e84ab008a076c0e9833304d5011620e801106820cd40ea814d04d23eba00fc0bd002e0134006862300220b3409b83e51d820e0c1bc84b5148a0bf48428ebd0b6a160c0ab81550aee11545bc841b034e01d40ec8e7f04ce3fcc68d4017801a02f4008804d008a005c15c801f0706013c0aa80f707ba106c06a876106fa356c7728df106e610047c4404f801a013405e8011008a007c1c180810c32013c2a184fb08660dcc69f401f817a00440228081001a0134259801f014a106c1be83730a8214cc69f81d8814b2e340738573028e157c032c7411676081c53e401f817a0114008806506fa007a032c0bd00220204006857301f901768208d98809f05940e94045809e02f40068011009a3b04052805d02aa03cc1ee80d51ab63bfc0328ac3008a3bec0ce836700a22e7a02ec0fb014a013c006804d1d7a067c02e84f719da19ba052c04f017a00440268d5d014a055c25b847b08fa035c07940a581f6013c6ae80bd026e003400880a5083a03f41ee80c081fb039c33740c19bfe2ee42318f0b001e370a052c04d001a3bac06081db00064104622404f817a04dc00680111d8210a407d837906da35c402f804f014a28d207dc0bd001a004416640f7817a0044079c33d101901960328b7e81ab0f746ff8bb9001e035416d8def0339030677580c081af37fc5dc80d5062502f609e800d051e36b2026c04d109a02f4079842901ae318c02f40f3827a035c020804d108d038e21080f481af013440440bd809a20fa05ac2a7001a36a2057c00d0a590136147804d0546020600682cc809b013400680af07ca2bdc77e808102fa05fc4f08b0d062a01a2057c04d015e003409b8ec10f9a21dc41388751b7221e2026c00d016a04f402680af027a01044c5813d015e02d45f180bc816b02bc09e8041016a2704006804113120ab402f40b5815e04f402080b5117902f6020805e816b04f4057800d00823b741458b28815f00346cd880c809b0aa407c85890462087480d804d18e1028e7a1869118023dfc678408d84763c6203dc00d117e016e0f3883a809f2354467857b11b100ae2768b5918523f8a00bc017001205240a68ef5013213ec0ea401f8a820a12006c235016a02bc120802b00b604e400684e70b42212c0518553017a007c42383d9187e1a543318d87109d007e46f88e70afa0232006c05b0b4200ac05781330546003403d8b04801b02d402d85a10056139c05180af0266090405e82350aa6013c06b8423196600347668f0705c612f4071400d80b60a3c05782a31c0e00ac27385a103ca3c0c2e7800d048204cc0518553016a08d400f80e38f661a4434a866301ee03cc07140f7918223141ec8d8681e716746c088c881af20642a9823501ad007e703863f003e12f206bc81d103620842188776809f051c0a2804e817b40e402d40af80b6035c042cfeb0109028e16480a2809f013c40c40a3851e016c2e7800d1c0e00ac27385a1016a079461285f7084631746f981c301463c0c10d80430482007c25e80d30301007e00f81788147016c6128423010b0514406407b9a1e20ca037c8d712563604498404f903a2084409855b1d0d012e40d8811086202f2021c145101100ae147805b0b9e010c151800d1c0e09042d080b5009e40e4015806f083e04dc7228cb305fa13f4781807b07ba1a2c35386430362012c1e680fb015e02ec3e4407b85460a3c03d406f805604f405a806e8057010c151828f00b640e42e7800d1c0e168405a802b083e04dc7228cb305fa3c0c04283dd0d161a9c0d8804b079a08943468e1502f1021602d828f00860a8c015841f196613f4027824100f7039c2ba81ed04de070c0fc402b80860a8c147805b2072013c70382410b9e02d409e8dfb18e203e413a8273034e152c10f821b0056108c03d8ddf152e0d7c1cf84888057152c5c08575185a13f40c0802b03b5013e02182a300b6173c05a828f185e30942fb827504e6107c21181c3043604f40a3804f00df20240208846809f17dc0738179129e0efa021c05b0b9e02d4147804317fe13e46ef8a0d00de001c5d98c5d054a0a3c05a805b00862ffc27c8a0d00de002c00380031b5e069c28d8e45009e2b542d685af0b4e03f40428543079a0d6c1c6406f9d9a0302027c05b0b9e010c6ef828f17fe13e45068423009e0b2462e404f97662e0400380c08087010c05a883e80970bdc17d838e8087016c2e780b5051e03dc73380f302120a94126827504e63fac073812d0086012c00381ef176610f4222854d0bee070c0e48181061200fa025c0b501ee03cc152824d00b6173c147810904e604b402184991cda09d40378e670132012c02784fd038606042d885a91b6a41e2027c5f71d9a076a025ce6700aa028c58e81ef009e10f42a6815f20f6012a021c06912e2010c1f382f5000e4182079c28f016a03dc0378e6700b6168475780f305fa013c81c80991dde069c126813d1fca107c6128c590b5a169c32b40f780b6173c2d080b5051e08ac08482a5026e03dc082827504e612640f78bb3174617dc0e4880d0082))) (q (q (ReplayFast.packedGroup 6 0x7c55d801f18e204cc020805d001a028c165805b099a1c044e780770136353c67b82e68147176c00f804100ba028c02dc3df00b60292051c2a908ae003426680d5012331c4099800d07e2026c08d80c880df034c18b401f801a007c4058c6300dd01e676c810a80df176c02e90ad00f203d41e78e090d22007c03780a3104101e600f805d18c6016602d8808803f42b402e800d003e04a434886930ce62fbc02c83df0516044442f882510aa01e461c885706d6216202cc00d00ba007c09486930c6642b4048805910ae0a2c094869317de045a02cc00d0bb60a8c11f84570ec210840608059059a09ec0af80dd18360b9c5de8ee5174e175c0f68b7d04f1057e6a48c7d189e24ea094cc3f10c1045e03c81118ab2218203cc5e109ba217a00fd0ad012208fc2ed82a300ba03d41e78ee71c1207ac3498bef12c2007c76c80788217385c3b34079801a32d414682dd18c60ec421088a100f23ed42ac89ae803f08fc15185db01ea3b9c0f583c507860b3411f82a3172e115c2ed800d1c9a318c4fa81e5019e323460f801e81fb317476c83af0d360ad207ac2a3001a03d407dccb501820fe41fd80f7075e199416e8b5301b23d2a07bcee51db236f45b7827881eb0034151823f08ae0354079c0d107e1007e55b801f03f5030665a83a8812301740488c6301810246146809101c70b2c581409198c6024206ac50908420352048c2a3215a102c00682cd01220f0c1e283cf1712393470486930c662fbc07181590c0a056a071c28d13ea01fc067811714620fcc0808fc31269024600684cd00ba176c85680910a12035e1f880cf1462213c639884a8123003426685db00ba1d841518457051a42b421080d507e201fc0678093012228c4346884f21022ef406e81110c761b5c03c884881ab1d841a88f5f1c023db46fb8df508aa2de408584cb04f1030600680bd817a24ec639893c815f176c2a980af05be142404d81fd016b156448b40af8ff21fa2052c40b11c2238c46e84df1d2d022e76c8e010379017602e85c501161624120805d177e154c6318db105460234166827b16d61704410408d87ae2042045c00d18c6022c05e882481171624120805d177e154c00683e1211a38ac63180af1d92213a02ec05d0082206c02e82a900820aac1f085890482003404688ed0a26022c2dc80f5091610840d088e88117003402e80410556023447685c101f20f8415482410b1208c422b8b630ac6022c26e88e907c20424667408d811a154c2ae8f588117102c2a9855d0bbd0176155800d00ba022c05e80b5014902f650f8864816b0aac02e808b02020a8c205828d09be05c42ae82151f96154c07188a081170aac02e8835001a209415584df0116154c10a86d30d6620ec2898534815f0a342ae8fb48117137c14682a3055603d421080af12b205c4045832c815f0a3420a882c814b0a3408082a3055623142e08f651136108407a855302522dac3ed83d706f6224202ec00d100e202c02e881a813317045b5405d89be0a2402e8820811b0f845e7405d8816112200ac40b002a0a247678fb51235005647588ed11d21704794400d80ba003400a84e7015e21da02ec0a5051e0d9202dc81d1e861a5433183d9011a2082006c05b001a367402e88710272005202ec05b00ba05140068feb1b3a21d402d800d1b3a017405a8359013230fa05ac05b001a16846ce887880f7231478b884e80bb016c02e880c80b70a3c00a813300f6005409c88bd00b602f403d8be300bd01ee02d80bd00f602d400a81390e3e2f8c46588c3031220e203dc0bd00b62f8c006801503ce02d409c871f105a01ec41a84dd0b823f9c3498bef063a179205ac0bd016a005409c80c100be02bc4c540c1817a02d400a813900b60514210837b0182232c4618839112636047c540c1801a05140f3807b051620ac2e083d716d6209c2a982a301e902f600a8139103202d400a88071042206c40f8d810816337c348881508560dc440840b597c6016a025c40b0095026675d88728097012c404405b80b602d404c88c7001a0b3402f82bd0546251204cc0af11ed016e00a800d059a0a6409c80b5014a016c45e82a30131016e006828b00be156423b805a814b02bc4064099801a209c15e8876810b161c51c404d8846168a00ac04d002a367c00a8085009902063da8122809b00540068d9d009901d66488dfc80cb38546f681da80bb00346ce404d809a017409b8945026e23343f68015083e168472290391966251c439894109ae144c04385350d5a1abc60086531a9a33ba02ec13d009f20340208870809b00542d090390f9a20344358b8510f101161f0908c802b02bc00a401f9dca0a5200ac877015e005200bc4a11fb1005605e8017001a01341f28623003e0054258837d057239640278d3d0aaa2b0c0b9819c802b007c05e8017009a0034311813707ca004476082fd002a106c30180450aaa14cc550838f032e162c2b58b7908aa05541908c931f110116006860300220b3476083670d4201142948149181213bc5bc845507fe09a426a4015809a003405e8011002e188c03a83e5003e3b0409b82fd002a017434c80e7028e0b3414c855f00ca42540f886091dee29ba02ecebd0956081200ac623208201746b7819702ae05540e08ba716f2026413b8015212a07bc2c185b680eb01d4006804d017a) (ReplayFast.packedGroup 6 0x18c3d681110f4a025c02a836f0f363b4422e411b812e101c20587ae82230c94088811701f603d404b80630002058c3c885570f1d045e04b80630016007400c80130e921d1c2ab873e8223018c04b8451087e15bc58b40fb88ea03d60a280f50e8503de2288063087e025c2b78ed1169103d60a2810a81ab1d2404bc06301f6000404b81450f1d025e07d800101ea035407b811108ea1d4c3ca8c3f0d2236045b3878d0e32025a088c14501f703d406a80f70016007400c80130e961cfc398874301f6042e00a873681f71e7c37487390bfe143c066812281eb03dc07a84d301aa0bf2079cad1162a078458240d581aa003400c844d0522173c07940d581aa429c23a40d581ee002c00e8019002601043a5873f00c601043a383d90e722d5c34a866301a903de07d80f700aa1cdc76d835d18e103ee07d80f70e860074009800b00321cfc2d0873916ae1a7432e873100c63eec3a340fb80aa0dcc031836d0886154c07b800b003a006400987450e8e1cfc39d86690e261cf207bc5a100021dba079c1a9054a314a031c0fb001a006407b844d087e018c283877901e5041e00683f10191018e031836b00a903ee031805506d6018c02a82d101f6176c38680010e7a42ac58482d906e21cea07dc43f01ee113428180fb08ea018c02a82d105aa0b4c09f8371015a01041b187450e761cf43a4850f01a613740d080fd93be0c0458340fb89a6018a07bc71900c503d61b9805480c7018c076c70d00021be204bc6e900021baa033c1bb1531018e031844d001a00640d4843f012e1414033409797c6018c17e844d001a00640d482d5087e019c749850680cf00340058019012e03b2031c44d001a00640d4800b012e03b4006800b088e10fc0b08063048a12c4033904f1a59018e00584470026018c0b7854103021bfa079c1a901db0034064800b087e05840de40e386920da428240dd8ffe076406440d796062b440da8b1081ab15f462840cf84fe2ca2064c80b0192033c4318d0900bd033e06485db047a2172064c80b0002214c00a885081833efc5b0860a817b263c0008912816b088c10f826e815f09d410c8a46814f07146cb40998b2601e61188253045d01de0208082808706cc5268397159500566318015047e026200ac04305460054148800d1c5638b4295862d1be5010e0068043013201e41208235002a173c2738291056e03b421180770bf1010e04c8079002a0a444e78701019e029c073804303f2086c0bc40a788462c8c49b40999b3a005203bc553101604a443086950cc601da048c23f09622aa200ac2a300f20054099831880f706fc588407980f208fc03d4079830e00344058079001a0a4483b800d00f2173c14882a3085237ec13a813d18e21c440c389cf0c6a32940bc880880f7367403cc187002a207a03bc3d91b0e01ea02eca8f1506077453f401580ba003400a8a9280bb318c00a8147028a2d5c3498bef1042157c1448fb4802b0174631801500ee003405e880a80ef0034020880a803f0b9404d4015802a318c02e840b0bb60034151801f008204cc63887c500ee32d4048823f08263afc04c80c100f20f3c5c481070c2a035c70483690f421a4c3298bef014e138c0448d4d1f99029e05a891a8133005411f800d196a0a8c631805d0816176c214827b01f60f3c1ef8ee7171238240f5818d0d26042c5f7842101aa135c70c4091801a32d463882a3099a05640ad8e2d17ca000c21c816f17120b2c2a18ceb00f101de04c801f18e2042409980410546318c02e800d0596104c053809107e23b9c12f8076814f09ec2ed8e01014e032404d89f4814f102c2ed84d71c02035416f86d5011a3f1a00fc2a3002a318c02e840b0bb60034214801f047e029c0578cb5027a0e1c0468e090d221a4c6008bef01ba035c03c83811b0a1e8441080b58b82102c1448fcd1f6a138c05a40dd996a176c13d80fb1dce07ac76c810b0842035427188cf12363c8c48b40d59f9617842ac8930815f0a8c00f823f002a01740068429027a364c07985db07020b0c05780c984b6132c5c88ee70a16199413e40a7802a007c11f82a318c6017420585db001a10a4146813d01aa364c064838101f60f3c70486930c662fbc4b080a711423ed406e80d11eb50376639820f1a92255a060ccb501820fe407e407984de37cc0f5807881af003465a82a31da600140038b9104de37cc03c40d5885204f400a8c6300ba03cc214813d0816135c1c080a70d2630fc4648837023e2272053c28d014d032665a826104c6096c07b8ee7075e19945a981a8814f2fbc4b08fcb1141016605189f4803f318c02e801f00b20a34071401f98c6017402c8015215a0a8c631840b001a0a3400f84cd20ce05645f283cf1dce00d470483810d262fbc4b088a11f96210c31e825b014e02960db8ad0803f0a8c16690ad0546318c02e800d014a035c2ed82c3003e02be4fa8c1f156d029685683810029028e12d8a8881330a24581405b87b2156404c401f84b6132c11486390a15005600f8041001a202c631801f00b608fc0c585db003e10a4099805d01f2016c11f82a9210231c4084800d002a0f0c1ef8ee71c9a07ac12f807713ea022c65a810b08420e4a03bc09b0c6e2b2200ac5db003e0104214813300ba3f9c3498bef0552016c11f8457001a035404880c108420054057839280b7)) (q (ReplayFast.packedGroup 6 0x10e6e0804315f1068619181bf0f2d06661bc85068087010c3cb409b801a03ec273809a809b020c46f400b8016013203ac00b00e900ae005802a8227002c08941978016387a0c5c00b0c3d06260058c20830f002c60141858016170a0c1c00b0c9d05fe0058c2882fb002c59f4179801615420bbc00b181905c600584ea82df002c32f416d8016363a0b2c00b1ed1058e005868c82bf002c2f3415b8016360a0a7c00b174d04c60058c90825b002c5e9412980162f6208cc00b189104160058b7881e3002c5ac40e58016115206cc80d18e621da065c013124d031e00689cf019102664a58001119d00fe063809907c200fa04cc0d90132016414b81cd050100fe00580d908ce031c0048563007e13140428454807f026402c8297039a2a8c30980c70132016414b81cd03f6097412f803f066e42ea01fc05901b2119c04c8297039a071c0e88ee90a061324072803f009700440a0403f802207ec12e827b027e01dc025872f00de032c01f406f820a31c45d9403f801200fc03783c900fb0334098406f80160f34825812d00f9012e2dd83c107961624098812900de032c5d288f500962392072c05901320a5c0e681fb04ba036406383a31de1036604c8059052e073455b40c78132016414b81cd156e07ec2338fb28133039c06c83e10132016414b81cd018e16ec2c48b4f01e1036604c8059052e073406c8ed71dc22a245a78af7151207ac0728625005a067c36f84db12d5036602c8297039a03647008a8904ba097c21086c881b3016414b81cd0022108419981190a422a2406c854f027d04662a580f081eb158c0734099813203d42a58059052e0734078ca9901e22bda07ac0991dae111402c8297039a2a242a6811920de3c9204cc059052e073404c8b4f01ea2a240058059052e002427781c71f9e0e9427b818304b2095c36440f5801602645a7845f00b20a5c0e380091dd22de407a82790212053a0acc011027d03d604c8b4f00b20a5c0e68257151238047e785ab074a39fa04cc00b00b20a5c004801101ea13bc23f809901f204fa07ac059052e073407a8a9915ee083458b40f58016117c28184c900123ba45bc801101ea411c0a7c01100b204fa08dc11b1565052e49482a111a504a60ba816d0309047e08f8a210402286208fc1f3041a286a02cc00b001a0d4407d80c90012016470089dd1f9e0f8426284c7099610441a089f480b303ec08f80591512097412f833880b3047c00680590191047e006835101f632d41a1811f02470efc0a3411f884242ec70083b0806700cc07280d91511046e1078a8482332efc0734117801641cc275411182222b140fa8a4c822327ac0db81f5140d041e3e18ae503ea041a085c00d019206dc08c8ad0820f27ac52740fba136004400680c905222c44097801510e6138426f898481ef2a64105832e81eb0e9421340ed953639f454c40e38022305204bc00b208a002604b80090e15035627c80c8812f000437b4081829a052477a81ad0191006e0ea86bf0191002604082910036020400482c50292052c04b81770ec5025e151800880370024151814901020024162814b03320034064844f088203542588505012d00260a4814b0012006c071865901ab1dfc22984410ae203543bd40e3801a03240a6814902961d8c0a8805c8037006c04040d58ab22c5a00dc011002a1c6a004c00d0192114c227814d0292006c0048441029e141454d809708ae09042b88acf0406039419740978efe09444394081801a03240a681490e01018e21c8e0e80ab00544394019801617dc32a841f07ca2b5a005c00b01da00640858742801703b400580150e11002e00580ed0b42007600680c900270a1c041400b81da0034009806305a2002c00e80550ef210843c04055801a004c02a844d087e020421080e281030034005844d087e142c0b0810680334284009c019010200042288063087e025c2b78447022e1d1c00984b71aaa2d1a009c01306da0152040c01300aa0dcc04080970f220034009844d087e1414389876d01ed020604080630d0a155c3904081802601541b980f501021144031843f012e15bc22687870a06035207ac7130025020619280190026015407a836d010103d621f8097089a140c22880630ade0356006876b16910206031878f0f121e147ab878c803301541b98013812e018c02a80f501f6044400987910f1e1e243c3855708ba1e141b7809701ea004c3c880630f1e1e242ab81110f0e114421f856f089a140c615878c8027000404b874901aa020408880fb00260f6402a8e090d221dcc60081231e6e1ea2009c0d501f602041ec80010236015408f836f085a1a4460081230026045c07d801908ba0ac43ba401985621dc2009c0fb012e002c00e801900261ec43d3845d0f39048e14e8cd0823f035402a851d0a1e020400080fb0eaa1d2a06ac0fb01020f640008111023e143c06a873d0e8a181c66540d58002035208fc001012e1d2409180cd00c6025c07d811b010210fc088844d0a060004228856f0016007400c80130e7e048c3da83d9085a1a4460082d10aae2d0c5a4811f0f460d4c5b287a8823f048c05084dd064e40bc3794081822203ec031809700aa0b44226843f0f5a1efc3d283d1023e140c3dc8e1d09ba1a4434b8b4118021acc16c835319961e6c3e0850f06e22d94040411f81f6) (ReplayFast.packedGroup 6 0x63410c825f04ba08d4017906d002207542f88cfd0193100c25781870642150c1c5404580fa11bc26b805103f2096408881f120da08940088291002a3b647d990bb008a04ba046c219000a096c11a82551dce18c41288de08117135c028823504b207e4088854b03e2094c5c48079011609445c0407983f211bc10c8051046a07c4112802f033a41b42d284b100f203e40468fb3217603ec0ea408d8522056203ec25b00a208d41f64053943a07d44f9405180fa07540298b1104b2285c0db8ad100a217ac2f8821b080501f61658af680ef0d842a1406183f241b40278219005e000c030822480a707e4836804f043200bc001822500c2014a027c5ef009e079414390bb1f9d018619f85ef045608bc08b82271d063f3c022817280a717bc02881f903aa086411d854908de41b413a800504fa014c13c405187f601442f7823b022e0a1c1c080111bf5014e16283ec80a30144130825905961f0a028c10902b1013e2f78ee50481011e13081a2804f047c013403f97061a4432086791c3a0ecc662402d805a2bc457281f514b900b6016803f03ea297c2988a5a807f2bbc2988af2805b2b9c2988ae280530044027400f838e00a4007853d01e5003e129800e804f27dc0fb89fa801f003c0e68a98801f003c0e68060801f003c014807703ce16f401f8459028603540e381d1004e191c325861d005a38042a2804715a22c2458a84c3059e10da023c53d005100b62cb80290a5e002424b847301ea05c2013c153004e283a007c02900ee00fc0e6817b157e05d406a800d001e01f4124400f82ea122c72e800f01aa00240168e65088a356c72d80c8801f00240288047033e003c24280530a8e05c2007c00f00060e84074407d8b5e0e842b9403f8052135c5954029807e00a403bc1cd03fd00fe1298011001a0504046803f00ee036c12e807c80ef00a40e68076811b0044006813e80ef2a645318217162d00a601481c7002200340ac8abb055e31c407990490281018654c8b1704022baa014c03f00120034073824b048e0f8401485ef039207840f68e4f02fe00ec68b85b2805300fc073800d04960f8403080110052042409f406181ce32045a78df708423b5a014c00d007e091c0ba80e7072a092c56181cd002209ec030813f02823eb403b801d011a119c1d383a517360c940d58b0906d600a42258ab4811b09ec7d68077038e07340f5836b1dd205cc4f78e51051602343d5820115a6077c56041eb803a14a42258ab5011b2c841008b4a80c300340088141007e0034123824b09ae004413d8061027e3eb403b808c807f07ac01f428b950e2ad40ef8a8084eb152c54641ff83fe298a138c001102d04a62c28009094a158c0bb84ad02520b142e8421d843a40520e2c0cd1ba5068e138825681e30dac07883810a5103c6099837f070200740d18001008226840e2867b0cfe03c20e2c5110a45068e1c0801d03460dac22541a387020dac84840f186fe068c1c0813301e200740d589330a262c520d5c36b0a51068e1bf836b034600041c0801d0a52112c58a41a38266068c0e2890483470e041458133029201040d183eb07de16fc0e0836b20da0a3c102820b000e09d45dd837b035509d608485ef148e09d41578bb2851f0074020836b121610942fa837b0aa623f40d58bcb09e224220d1c28b02660e040e0906d01a2010400e836b0a760a3c4848e4f0442039c4f98a51036e0dec0d18534851f0f64485853b120233bc37086e30cf201ac21683e906f63a5447e428b8382086c74941ab8356241448088fd0a7639045ab41a38d5a0a2c494891f201e02840d1428b8d6e01ac356867316ae249448e890d0a2210ac1f48e9483571364020899c834731c4230408d91ea023447c8e0908161a4c5f78fcb11f503c60008041133d023e0478601003901562c18587026203c42fe401d877a015400e41998356066208bc1ab0345032608b80c880cb0194064400b80160322104c2090191003600680c8844f06ac113401f8356007a144c1ab0cb505760d5815c825f06ac097428783560d42142c1ab190502c60d580b08503283406441838306032213ec1ab172109ce0d58aae84d706ac682409d83560272134c1ab15f9099e0d58fd084b306ac643425783562df2128c1ab195909360d58ccc848306ac4ee417182e2032211ec1ab1f0108ee0d5831e846306ac697422f83562ec2115c1ab0585027e0d5809e844b06ac71542238356362210fccb3019108760d59004843706ac6c54219835636f210acf1b0191082e0d58ed2840b06ac78241678356059a0cac1ab0329080e0d5850c83fb06ac71641f9835636fa0f9c1ab183d07c60d58b9481e303c406441ed89da03220e6c1cd019105560aa80c882c306ac0b041d183a203220f5c2930191071e0e380c88387070c06441e789f603220f2c1ab0a11078e0d5850a83b7076c06441d783ae03220f0c4fd0191055e0ab80c883bb13d406441d383a603220ecc1ab0a0907560d58296834b069406441c98a0203220e2c013038340e4064402b88360f74008896f0ad2393c34581bf01c617dc01d85cd067635d401582e080eb01d406441bf802227442b68e8e837700442b48e4f13a21b3a04ac0950191007600e881a836b107c2fe4199870606620d8c00d01920a4403f81a9834e273a0d0c1a115f1069e006829120ed)))) (q (q (ReplayFast.packedGroup 6 0x4c2d087e0802718043e28039027a10a4009802e80731f1400080410f9e04dc3ec402f801a00b634087ce802b00b43e68015009500b600886010cf61f9a013c5411c65003e0a382711101001e029800d000e010c0088061002a1fc40068053000e010c0088061002a0a4408382c7059603ec13d8009005a11ac04481770cc2016c47d4007804e003c00689f500860b1c007802700a600bc0068117012238040f28227026600242358161040a41b40828177160a001c70b8122800f001c1fd827903de0054093402f801a0a440d8808b005e11ac01c8b03036601741038a4c8123009c006809105220382048c027001e00340f280f5059627d4044c1fd004a34a2030c12b122602243f3405d83662b1a029c027001e00340308053098a078c148818e80a7003c02182cb144600b400680610086058400382cb013e02740128d290522045c16380910686004400780530b3201740f780150195017608d839103ea286a029c02d001a01840218161000e027c14881170686003c0c6805d03de014a02ec04305960034016802500c20a440f1906d06860b1c0088b8904520ebc12e84271731010e021800c80730b2402e823f0072001c5d9826e813f00340fe802c813b003407d8043804e010a048c61b032e113c0f1406188d600b6013800f13ea0032013c00f001a132c04e809100c2078c235802d0596096c013811f13f100b6016800c80c30a4403082a5059a003c006809f193206a204fd0290123132c006846703c617a41d58061054a04cc09b82cd0122069c02e823f000e37ec7ef40918756024204ec4cb001a02740f1846b001e027c265800d013a078c233846b001e026a04ec061001a0a4415281b11c62108c144406189960534006809d027202c4063866100c207940b38269025a05f40d84061813a02c409c800d018e19841f284cb029a03ac0888061025a06c41229072822304e4008800f001a078c23384691d1e051c580855f020f041c1ce891881d70f94265814d001a11ac33681e3033205fc0dd81a7193216ea063c09d018e107c144800c816304440588e32818f0274265800f001a078c23384691d1e051c3cb809d099600340f1846708d23a3c075827c813b04f4265809d001a2a7c27381e2813b11ac007800d013a027e16589ce813b119c235800d0137028c4e74091801e031a02ec161001900e60068df30072082a021c00f031d00e6045800d1c2e00f401c8043028d003e0e7800e809b1a94410400f9646003438081cf001e07cc165804d04b60eac521404d8596003c0f981cf156e03ec007809b022e41640f9809f08ce131c1c385d9151a0fec02682c704f10136007809b022e41640f9846701f609ac04f8ee5070e176454683fb1f9e0f8409485530596073c0f481ef012216242dd805d009a073c00781511515013626284c7002209ec762809d058a09e40f7823f00990276008827b15ea2b747018bb30962013202ec235002209ec0f9826b00ba2adc0fd8bb3009b0054026405d813a05441638e6300b9049e008867b029504460068011139e003409c9058820f0e7404487ea81630df400680110272416408380b10222273a058c59702720df40069059020e049c00889cf001a0adc00880b10d0a34ec64c81a7047a0684265846b03c502c6058800c824f0df4008808b01ba11ac088812707061b3a093c08b001a0adc3428d3b193208f40214111801a08940588c98820f0044166813906fa003482c843306e634fc0c740c98996032207ac00d01c3038438040f386824162074c467068a09d203dcb0300f6285a071c54100a1038606b81cf031d00fe18d829b015600fc0938c2307763f12057c5cf015d036600881b481ab06f40eb409f813e003a064c6310019030636d80e0811b112c00e408b831e074a03cc001102901de0558517018101861f2801101c617dc4b685cb02dd01460dc81da809f106c0088d3d0cce3bec5c781b900c901161e9805f121500be06e8205035900b623589ce804b07e410c822520da00bc022807d00ee00b47ed80250b2e05d452e804f022e14bc258832500f100960fc822520da011403e8077005a42547ed805103ea01842cb817515ca2b8402781170a5e12c4192802515c5018603b802d212a086401789d2805b01dc03e906d03f242ec0ea80fb00fa41b40fc8e7700c20f840228051046a0864017800504b20894258819d211a07c4016810680f3296c4e5802514b100b611a818d0406150c016887280ef0114028823504b207e42f7808b00ee086c083407781160ffc03e85610be217bc10c8005044a0044237814903e201e4827818d02d201da045c5f10bd617bc022805104b207e4045825d0805022e11a810704c2100a03ec04500a208d412c821903f201f476c85730c8a3b940ea808d04560b9c5f0808b05463b9a045c011011621d2046c235000a18c4083408b90f20364438407d808a014411a825903f217bc03e8107011a0a44307407d8be217ac2f78051046a08640028225002207e423781490a9607c412e82531702094417183c51712100c178818d00ef03940c3832100ee0e2a022c05104320964112801103f211bc0a484d700fa0444045854b03e2097412f818d02d2039402281d501aa17c45c082e301910356022846f09ae01440fc825900fa04442a58149011608940f8816901ca) (q (ReplayFast.packedGroup 6 0x344c04117801a265208ac00d12f1044e006887e822300344a6410b801a25ea083c00d132d0416006887c8203003444440ff801a220a07dc00d10cd03de006888a81eb003448240f1801a203a077c00d0f2503b6006895081d700344a940e9801a20a2073c00d1341032e0c0819b01c102f604d80110d52009205ac59101f20bd2049cdb3081e083c15d406580ca000440e405d86de00ca021c05d07e6010a045c0a1183901ee080840d1c4604841db83bb1aee10b2021c0ab00ba3dbc08a83ef0c820ee4021407586f20392034c38301c9019600688868093173c03d4033801a0394032800101ce0acc024803300d208b4049861b016a0a04287851d18ce154c48f8923073202f2034c033188601a4024841900c901a6651803380ca00040198f3a80cb01940e2801280cb00cc00680b900ca05040068c5b06fa35f420f897e80cb316c032800d11dd019600680410196310c230403398b60714024807500ca039c11c801500650196689800d0b22005403284bb049e2f7c03489d480cb0034159808b00ca02d40ab85910b1e0054074824b1d7903a61598b65079631bc2c6805880eb344c2c8807480af015c070404980820122073cfad00022aec47b40d98aa60362072c0e5001a21ea00fc1bf07ba427400f833b0d9d0396000881081c700340a040e1801a2024000884081bb003405c814081b7003409f40cb801a25fa063c00d11fe010405e4075801a1182033c00d024901965b282b301960162006c06700ea019c006806500e618c421d822280cb031c0324067801a012e025804700ce2c42003c0071ee5035e00380e2819f001c13940c9800e147a02ac00700a902d6003821c815f001c10a4081800e0202053c007015d029600380b48017001c005409d800e082204dc007031d025e00380dc80a3001c0284093800e2ff2045c0071c0d02260038f08810b001c045407d800e17e203dc0070bf501de0038b388037001c00d4075800e003403a820b000a03240704075800e01ec0064065800e035c0064061800e022c1a0801a80b3001c80a404b800e1602023c007160500e6159818a8067001c15b824b019d009600389ce803f001c2fb401180f6001e02c80110522007c012800701a201d2012c0250096073c03284f309d200cc165808900c2039a019c065009613cc012801f039e024c02382c7059602240198baf1fe600e2032c065009701dc00f802504b20e0404e402580ea011c4fa807d004a41b41028084803f011c00f804b001a27d403e8075004a41b41028007010b41ac091401f809600341268bad20b20b2c148808904b2007c06d8085162d022603b8ab703f60d1c074403380662ada03bc04700ee2b4203ec20b00e901de38a8a9880eb011c58880a5142d011e0238059801a0042014c0291619011e00880471646011c03e8077059609ec12d80590112009403a808514fa025c51f4089859601dc12d81fa80b3011c02c825b011207ea030c00900c101de1658047000e132c004809b00b201dc27980e700c3180c1f080608137011c03ec5f30bde309203bc077008e08141658573013501de02380070842098c265825680eb011c003802520d63fb2023c2cb00ea009403b80090522096c12a826103f6039c0238603074a0f842b59073030901de03a807d07e201d41488ee5014d01d603a825b04d901d600882cb00220034148825b00ee01d41338543001a199410140db801a072c834876481ab04fc0788140819713440894029962214c458a4011802230440ac8c710051005e008824300b630b400b405b8486016a063c341000d02c626581d8814706440ae409f8aca15b40724091901e0104441407581222952023c1d5013e01dc03a82cb03f603b413180fb01ce1084023409f80ee01d40ea82cb04b633e406a8baf01ed027603b81d50596028c0ea82cb00ee01d45678cf9041a2a62048c091041e025e0fa8ae8812329840fb8a5280ef01dc50b807503aa0b2c0858b1080ef07540128009050a088c21d843d02fa01dc04280d1003d02160a3855f0ab605144974077804a2c5a03ac1d500cb0b2c02c404784aa096c0234063810e105c27f8db305b20caa00cc0010441005e20f83e50022005c00c856100e9018683980e480bb0a8403b405b8b120f942dd405382321832027c00111e500e66a88278802b00545f18cf4805b00442724015802a0f94016837f0072325c008841b070a03441ba85d5035e013c06e8d4100ca1344200401586ea17540168039002a014c6a0403987ca0dfc00a8553001200b42c280110b92107c0ad853f00562f146a18561026a1e0c76582990462034c1ba807517b6120c04284810072066c0e183cd01de036c13b80ff00b6204c4038a3b1029016e000800f10f61aac4144053993a018c2bb40438cf20d5201ccc5b048d00564bb87330012004400a8193094212ac0c4803909a2131400d403980121ccc00a84a1095606240b689770326110c01683e50022057c2938c0706ce099464b801a802b0054399802d0b0a0f942ea8d41173a2f8c62d843b087a025a00ac585005a1ccc254849f001205940b6818902f212d41f2844306f2325c008801b002a0372016c02d005f0e24009402d9f5a2f8c72140159e26317c3994013805a003400987df005e1f8400a87c5051a2c0a017c5d50d020afc3e74013805a) (ReplayFast.packedGroup 6 0x11a4097803705de3984038841b1cfd00860028007000601a408880210886009c2948077152a084c589402180060014024801b00f6107c0888075000e17a4010804b010a042469b4021806e39840388f4c800b037400380990006029400980c70136010c02d804f00a2020404280cb1962020c0138b4513ca2ad451e80231459000e003803101320144017803b013a11a403180850136001400180c70b9e108c03e81ff04ca01bc06d4003800e00c404c8051005e0084001809b0122001429780d70272032c06d8c7102d605cc0ba847315322c3422c8cc30c96187424b8597023500c600280dc8037001c04e801a805f11a405b402380da008a002c007013a001400d809900a100160268007013a001404782d709ae11a41758063007625bc5dc80650aa60332002c02f06e60df4003801b03ba0bac0018005006e00c405380ba8037014400d803700e503362488d4b0d1d01360268518818f02640288469025d01360268100800f001c023c101008e013613f80bc8053023c2948028800f0114003400b80160132011c00b0045030e0058430817f002c40c40bd801603c205cc00b125101fe235807f038502de19d82ea816b0a3414180f480e701cc73040b38282023a058c37d011d02be052808e815b00bc04740a7817202ca025c0b9023d004e02580128087010c00940a58266004a04ac0950025028e1c08012813f0dac009409b819a004a04cc0d1002502460698012811b04d40094089815a004a043c011017900e60848038810700440c140178022005a03fc011016101ee00881ec80f300440e4406780220782031c2ff05d1017e17f84bc80b70c3c072404f86220392025c37b01c9010e1b880e480830c340724001822a000447840338d0e03ea015c12501d1009603c8112803f013c085401d820603da00cc3570231002e00c801f001604da00cc0670017009462d800b000203da005c02b00b6002c000811306e600741ba80130ba615f400c80648057016c214801f0256020c00f800b020a0db4000801f001604141b980eb0a26048400880e50066019401581c10112048c58440338afa3c741ed84910d62198c06f8c36803f01fc01280f90012012c019841f00820f74753801f17722d3404f81310642411a00fc07f00960db401280f900fe012c0208ea70066107c004801f1d1e027c19085cd208d007e176801e808301fc025837306ea004c019801906da0d9c07283310252018c06a4019801200ac00c8e128067009403f804b00660104021403380660f8c05a404b8002002c089404580220702005c00b008a038a005c04b010e023c03d800b0082017a043c04b011e0d2c2948515162901ee0128c5b008a009400080e7006a42dc096405f800202da025c04b00f6010402f81430255017e03d840d070e0394022842b0d22300433982f30a2e33cc5fd80ab00bd01ee022800101ce01ec022807f8002024203dc03501d9017e1c08001018e0262022c04500b7012c1198100809303941c28012808b0044022804918ce0072024c41f002202bc0474045804a316c00080f7008a012428a80650636015c0728385027d015e2be82f309220f6c33b8d2119aa198c2df80d8808b012418d8417004a015c02d8515070a03946a386750ce6194c356895f16660384022810f0202005e0048016808b009402b804900b60e1407280150a2a351c33986ad1666038420b831b0cea194c4af8429000203bc00b804480b7015c00a83890039015e00a8049004a004c054808700b6007484783830026015c07280bf17261eea02dcc4700930354024805586fe004a024c0490096007401280d506f2039463d862100ca122c24a805b01c10126017804900020df40258117004a0e0c07283f50cfa19e431786e10e9a019484780c301c1012e62d8024809300f4080404380be040201ec01118cd00d628b8042804b000407d400b8a2a02ac03d4007802200f42388e391a76001c2b4814900aa2e3c1ef8307004a2eaa003c03d000e34ec2388e39171e052408d800b014a029c086814f02c60be2005c0110386087a003c00708e22e3c69d814900221934251800a800f2e3c2388d3b02920044005803d1c720f7c01a80070c9a06740b4812715ed00d6008856900aa16e2013c08d0039001e018800708460c44013803119923452013c31120c5009625f83ac80230044024802501e60344012c02500220a2404d40258092004601a802500fe0042012c03500fe10942f6804b004e00942358195013605740518e331a52295c032404b806a01fc21184251a760092013c03500fe009401a807f084a2c2402580270135012e01a807f083e109404d89e1161a38cc18080e5070e038a01aca17009600d40674143823a10a406d414186ee004a09fcc470025040640f8001020104f61ba8012827708dc0704139833e28c40704137826e0496000880681fb03f4585408d811a00040924107820e000448f4137812203a2099c38701c904be0288eed010904461b680e481b3166c26b80d8820b044400088d081d70f1c07540d59026000408240578026015c072400d801a0352048c00d012100660068018816f003405b4045801a011204cc00d013104b600683d4825700342024129801a1aea093c00d0c1d0496006857e824700341824121801a1d4208fc00d0275046e006824a8233))) (q (q (ReplayFast.packedGroup 5 0x92001c0010092011c20f8009005a01ec2e4806700a6143c26b801500ca110c2a980190076003c35883dd0005008605e8023004100a605e80930041009e010803f0179007e06280bc803700f405e4019806e008200bcfa50041003618d8020800f10240104005853e02f2001c0bd047200e2000c0bd01ba001c001800101c200640064001800a040406e800100ca005c01940018006001c06e801302220002002c003003a0084022802912720102001c00701ba0054032801300060404088800480070084016811109ae000a006c1110016007c58a4007800e316c01940078066007400380dd008a004414e80270d72019432e801702760b02003c0210202006c00686ad1802001c020801c800f03740108101003600343578bef002a00bc032400380620092000c0010006001a002c00100060012025c0570001002e0058000808b030c000404186a6000201ecdbb000100ee7db800080730c0c00040378cd20002018c6f1000100be79a80008053332c000402798fe000200fce5f0001006e26e800080331254000401389220002008c5370001003629c8001800202fc008804c8003000421480dc8003000c01480010036003421480db015e3924348867300261eec6a380a10a1e307400e4013801a10a400d802901b60064009801e8037003401480af004e006c059801e8037392434886730c02006c6a34029801a10a406d809b18e1009e00180008047084400e40218006035200dc5170031003605680be80070084032801b016201d41b3800d0005008600d80b106ce011400a8e5f0016040405e827f00ed006e06e8002802701740474011807a023a006cc7b0049000e00880a3011e015404f80130132024404d801b00060084011849501c20554022802700fe003402c80da801b008402a800c804f0404040808f012e032407e827f0a6217740d2811301fe3f8401480ab007203a2011c0111619008602a80130146023c00880910036000c0308139013e032c658809900a201e401184d70042023a011c10109221254064806501c2090c13f80fa8037026405180868023027c051801109ae023c2458055002601e400d8021820214e435686b70ce630040358e4b01fe041c7b583530af204b404580b88023028c04f8011012a025c313805100060ff4009804500463504010402382021194032805f1c6e15645ed819309ee009c5a540118916028c047809f00260154008810109be14e435686b70ce601ac7258107016a0bcc28a834d07d20d3a010c0271629006e23c8910800f0354012801d01520a743a7400581aa1bf4012400380060014034804900ea0104003801b0042) (ReplayFast.packedGroup 2 0x2600280bf1c921a5c35980030056004c019801b003a3b6c2878010800b000c01580010119000e0028003017e009c01240058066316c00180bf0002010c00e8045003d000e000813d008e0024001811d003a002c0128005001a005c02580330cea19f403280c1086a1974014800e8013000c088801d006a)) (q (ReplayFast.packedGroup 1 0x3401080332152019471386910ce61af2004c0030056000400280bf1c921a443398009003a005c012808918e200ca004c0470012019400190170055) (ReplayFast.packedGroup 0 0x47000600040158005017e001c0048043004a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23898 : (runProg 6 (evenMask 217) (s23898,get4 s23898 0) p23898).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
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
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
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
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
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
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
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
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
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
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1539 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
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
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1663 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2198 := (m.upC 41 1 [45, 33, 57] (by decide))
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
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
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
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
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
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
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
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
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
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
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
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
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
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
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
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4073 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4097 := (m.poolC true [11, 41] [16] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4113 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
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
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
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
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [40] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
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
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [18, 24, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 24, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 54, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h12 h16 h23 h24 h26 h27 h64 h76 h78 h87 h88 h90 h93 h104 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := (R u93 Z1466 93)
  have u40 := (R u104 Z2049 104)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u41 := (R (R (R (R Z6489 u24 24) u64 64) u88 88) u128 128)
  have u105 := (R (R (R (R Z6490 u24 24) u64 64) u88 88) u128 128)
  have u47 := (R (R (R (R Z6491 u24 24) u64 64) u88 88) u128 128)
  have u111 := (R (R (R (R Z6492 u24 24) u64 64) u88 88) u128 128)
  have u80 := (R (R (R (R (R Z7342 u16 16) u24 24) u64 64) u88 88) u128 128)
  have good : Claims4 f s23898 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),Z4898,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u26 Z1316 26),(R (R Z6959 u24 24) u88 88),(R u26 Z1316 26),(R u26 Z1316 26)⟩,(R u109 Z2327 109),Z3211⟩,⟨⟨Z249,(R (R Z5015 u12 12) u76 76),Z249,Z249⟩,⟨Z1533,(R (R Z7410 u64 64) u128 128),Z1533,Z1533⟩,(R u113 Z2613 113),Z3710⟩,⟨⟨(R u45 Z622 45),(R Z5150 u78 78),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1853,(R (R Z7658 u24 24) u88 88),Z1853,Z1853⟩,Z2780,(R (R Z4062 u12 12) u76 76)⟩,⟨⟨Z999,(R Z5671 u27 27),Z999,Z999⟩,(R u104 Z2091 104),(R u43 Z3016 43),(R Z4508 u27 27)⟩⟩,⟨⟨⟨Z35,(R (R (R Z4920 u12 12) u76 76) u78 78),Z35,Z35⟩,⟨Z1392,Z6999,Z1392,Z1392⟩,(R u109 Z2360 109),Z3337⟩,⟨⟨Z300,(R (R Z5035 u12 12) u76 76),Z300,Z300⟩,⟨(R u23 Z1592 23),Z7444,(R u23 Z1592 23),(R u23 Z1592 23)⟩,Z2663,Z3773⟩,⟨⟨(R (R Z746 u16 16) u47 47),(R Z5177 u78 78),(R (R Z746 u16 16) u47 47),(R (R Z746 u16 16) u47 47)⟩,⟨(R u109 Z1930 109),(R (R Z7731 u64 64) u128 128),(R u109 Z1930 109),(R u109 Z1930 109)⟩,Z2830,(R (R Z4112 u12 12) u76 76)⟩,⟨⟨Z1042,Z5782,Z1042,Z1042⟩,Z2197,(R Z3077 u64 64),Z4632⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4942 u12 12) u76 76),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1446,(R (R Z7190 u24 24) u88 88),Z1446,Z1446⟩,(R u113 Z2510 113),Z3464⟩,⟨⟨(R (R (R Z377 u16 16) u24 24) u40 40),(R (R Z5051 u12 12) u76 76),(R (R (R Z377 u16 16) u24 24) u40 40),(R (R (R Z377 u16 16) u24 24) u40 40)⟩,⟨(R (R (R Z1650 u16 16) u24 24) u64 64),(R (R Z7521 u64 64) u128 128),(R (R (R Z1650 u16 16) u24 24) u64 64),(R (R (R Z1650 u16 16) u24 24) u64 64)⟩,(R u49 Z2688 49),Z3860⟩,⟨⟨(R u80 (R (R Z829 u76 76) u78 78) 80),(R Z5250 u27 27),(R u80 (R (R Z829 u76 76) u78 78) 80),(R u80 (R (R Z829 u76 76) u78 78) 80)⟩,⟨(R u104 Z1985 104),(R (R Z7829 u64 64) u128 128),(R u104 Z1985 104),(R u104 Z1985 104)⟩,(R u104 Z2878 104),(R Z4168 u78 78)⟩,⟨⟨Z1127,Z5866,Z1127,Z1127⟩,(R u107 Z2228 107),(R u45 Z3108 45),Z4728⟩⟩,⟨⟨⟨Z186,(R (R Z4963 u12 12) u76 76),Z186,Z186⟩,⟨(R u93 Z1500 93),(R (R Z7236 u24 24) u88 88),(R u93 Z1500 93),(R u93 Z1500 93)⟩,(R u113 Z2550 113),Z3633⟩,⟨⟨(R u26 Z476 26),(R Z5084 u78 78),(R u26 Z476 26),(R u26 Z476 26)⟩,⟨Z1771,(R (R Z7636 u24 24) u88 88),Z1771,Z1771⟩,Z2750,Z3884⟩,⟨⟨(R Z934 u90 90),Z5301,(R Z934 u90 90),(R Z934 u90 90)⟩,Z2038,Z2973,Z4252⟩,⟨⟨(R u23 Z1163 23),(R (R (R (R Z6828 u24 24) u64 64) u88 88) u128 128),(R u23 Z1163 23),(R u23 Z1163 23)⟩,(R u107 Z2271 107),(R Z3180 u64 64),(R (R Z4750 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z4905 u12 12) u76 76) u78 78),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u26 Z1320 26),(R (R Z6972 u24 24) u88 88),(R u26 Z1320 26),(R u26 Z1320 26)⟩,(R u45 Z2331 45),(R (R Z3236 u47 47) u64 64)⟩,⟨⟨Z263,(R (R Z5019 u12 12) u76 76),Z263,Z263⟩,⟨(R u26 Z1537 26),(R (R Z7423 u24 24) u88 88),(R u26 Z1537 26),(R u26 Z1537 26)⟩,Z2626,Z3719⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z5154 u78 78),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1866,(R (R (R (R Z7672 u24 24) u64 64) u88 88) u128 128),Z1866,Z1866⟩,Z2784,(R (R (R Z4076 u12 12) u27 27) u76 76)⟩,⟨⟨Z1009,(R Z5699 u27 27),Z1009,Z1009⟩,(R u104 Z2095 104),(R u107 Z3035 107),Z4568⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4927 u12 12) u76 76),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1407,(R (R Z7030 u64 64) u128 128),Z1407,Z1407⟩,Z2435,Z3393⟩,⟨⟨(R u23 Z310 23),(R (R Z5039 u12 12) u76 76),(R u23 Z310 23),(R u23 Z310 23)⟩,⟨Z1604,Z7453,Z1604,Z1604⟩,Z2668,Z3810⟩,⟨⟨(R Z750 u47 47),(R Z5186 u78 78),(R Z750 u47 47),(R Z750 u47 47)⟩,⟨(R Z1964 u40 40),(R (R Z7740 u64 64) u128 128),(R Z1964 u40 40),(R Z1964 u40 40)⟩,(R Z2837 u87 87),(R (R Z4117 u12 12) u76 76)⟩,⟨⟨(R Z1091 u87 87),Z5814,(R Z1091 u87 87),(R Z1091 u87 87)⟩,(R Z2202 u105 105),Z3087,Z4648⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4948 u12 12) u76 76),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1461 u90 90),Z7200,(R Z1461 u90 90),(R Z1461 u90 90)⟩,(R u113 Z2514 113),Z3491⟩,⟨⟨(R u80 Z381 80),(R (R Z5055 u12 12) u76 76),(R u80 Z381 80),(R u80 Z381 80)⟩,⟨(R u80 Z1657 80),(R (R Z7569 u24 24) u88 88),(R u80 Z1657 80),(R u80 Z1657 80)⟩,(R u113 Z2713 113),Z3868⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5268,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1994,(R (R Z7851 u64 64) u128 128),Z1994,Z1994⟩,(R u113 Z2924 113),(R Z4184 u78 78)⟩,⟨⟨Z1131,(R (R Z6730 u64 64) u128 128),Z1131,Z1131⟩,(R u107 Z2239 107),(R u109 Z3134 109),(R (R Z4735 u12 12) u76 76)⟩⟩,⟨⟨⟨(R Z192 u76 76),(R (R (R Z4993 u12 12) u27 27) u76 76),(R Z192 u76 76),(R Z192 u76 76)⟩,⟨(R u93 Z1506 93),(R (R Z7247 u64 64) u128 128),(R u93 Z1506 93),(R u93 Z1506 93)⟩,(R u113 Z2554 113),Z3656⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R Z5094 u78 78),(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨Z1778,(R (R Z7641 u24 24) u88 88),Z1778,Z1778⟩,Z2763,(R Z3980 u78 78)⟩,⟨⟨Z971,Z5311,Z971,Z971⟩,(R u104 Z2078 104),Z2984,Z4352⟩,⟨⟨Z1254,(R (R Z6900 u64 64) u128 128),Z1254,Z1254⟩,(R u45 Z2299 45),Z3189,(R Z4765 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R (R Z4912 u12 12) u76 76) u78 78),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u26 Z1324 26),(R (R Z6978 u24 24) u88 88),(R u26 Z1324 26),(R u26 Z1324 26)⟩,(R u45 Z2335 45),(R (R Z3261 u111 111) u128 128)⟩,⟨⟨Z277,(R (R Z5025 u12 12) u76 76),Z277,Z277⟩,⟨(R u93 Z1549 93),(R (R Z7429 u24 24) u88 88),(R u93 Z1549 93),(R u93 Z1549 93)⟩,Z2645,Z3758⟩,⟨⟨(R Z692 u16 16),(R Z5166 u78 78),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u104 Z1876 104),(R (R (R (R Z7684 u24 24) u64 64) u88 88) u128 128),(R u104 Z1876 104),(R u104 Z1876 104)⟩,Z2795,(R (R Z4092 u12 12) u76 76)⟩,⟨⟨Z1029,Z5764,Z1029,Z1029⟩,(R u104 Z2099 104),(R u107 Z3044 107),Z4584⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4931 u12 12) u76 76),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1411,Z7045,Z1411,Z1411⟩,(R (R (R (R Z2460 u16 16) u40 40) u47 47) u64 64),Z3451⟩,⟨⟨Z348,(R (R Z5043 u12 12) u76 76),Z348,Z348⟩,⟨(R u93 Z1611 93),(R (R Z7467 u64 64) u128 128),(R u93 Z1611 93),(R u93 Z1611 93)⟩,Z2672,Z3828⟩,⟨⟨(R Z776 u111 111),(R Z5191 u78 78),(R Z776 u111 111),(R Z776 u111 111)⟩,⟨(R Z1969 u40 40),(R (R Z7775 u64 64) u128 128),(R Z1969 u40 40),(R Z1969 u40 40)⟩,Z2841,(R Z4124 u78 78)⟩,⟨⟨Z1102,Z5835,Z1102,Z1102⟩,(R Z2206 u105 105),Z3098,Z4690⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R (R Z4954 u12 12) u27 27) u76 76),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R (R Z1465 u76 76) u90 90),(R (R Z7226 u64 64) u128 128),(R (R Z1465 u76 76) u90 90),(R (R Z1465 u76 76) u90 90)⟩,(R u113 Z2518 113),Z3536⟩,⟨⟨(R u104 (R u80 Z394 80) 104),(R Z5066 u78 78),(R u104 (R u80 Z394 80) 104),(R u104 (R u80 Z394 80) 104)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R (R (R Z7577 u24 24) u64 64) u88 88) u128 128),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,(R u113 Z2720 113),Z3876⟩,⟨⟨(R u26 Z894 26),Z5272,(R u26 Z894 26),(R u26 Z894 26)⟩,(R (R Z2020 u40 40) u47 47),(R Z2942 u105 105),Z4214⟩,⟨⟨Z1141,(R (R Z6794 u24 24) u88 88),Z1141,Z1141⟩,(R u43 Z2243 43),(R u109 Z3143 109),(R (R Z4742 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z225 65),(R (R (R Z4997 u12 12) u27 27) u76 76),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u93 Z1514 93),Z7261,(R u93 Z1514 93),(R u93 Z1514 93)⟩,(R u113 Z2558 113),Z3677⟩,⟨⟨(R u43 Z530 43),(R (R Z5130 u27 27) u78 78),(R u43 Z530 43),(R u43 Z530 43)⟩,⟨Z1784,(R (R Z7648 u24 24) u88 88),Z1784,Z1784⟩,Z2771,Z4032⟩,⟨⟨Z986,(R Z5453 u27 27),Z986,Z986⟩,(R u104 Z2082 104),(R Z2994 u90 90),(R Z4480 u27 27)⟩,⟨⟨(R u26 Z1308 26),Z6915,(R u26 Z1308 26),(R u26 Z1308 26)⟩,(R u45 Z2310 45),Z3203,(R Z4841 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R (R Z4916 u12 12) u76 76) u78 78),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1387,Z6982,Z1387,Z1387⟩,(R u45 Z2339 45),Z3322⟩,⟨⟨(R Z295 u78 78),(R (R Z5031 u12 12) u76 76),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1572,(R (R (R (R Z7433 u24 24) u64 64) u88 88) u128 128),Z1572,Z1572⟩,Z2653,Z3762⟩,⟨⟨Z696,(R Z5170 u78 78),Z696,Z696⟩,⟨Z1890,Z7695,Z1890,Z1890⟩,Z2815,(R (R Z4100 u12 12) u76 76)⟩,⟨⟨(R Z1037 u88 88),Z5770,(R Z1037 u88 88),(R Z1037 u88 88)⟩,(R Z2176 u41 41),Z3067,Z4604⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4935 u12 12) u76 76),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u26 Z1426 26),(R (R Z7166 u64 64) u128 128),(R u26 Z1426 26),(R u26 Z1426 26)⟩,(R u113 Z2506 113),Z3456⟩,⟨⟨Z353,(R (R Z5047 u12 12) u76 76),Z353,Z353⟩,⟨(R (R Z1646 u16 16) u24 24),(R (R Z7502 u24 24) u88 88),(R (R Z1646 u16 16) u24 24),(R (R Z1646 u16 16) u24 24)⟩,Z2676,Z3832⟩,⟨⟨(R u80 Z823 80),(R Z5210 u27 27),(R u80 Z823 80),(R u80 Z823 80)⟩,⟨Z1979,(R (R Z7795 u64 64) u128 128),Z1979,Z1979⟩,(R (R (R Z2866 u24 24) u40 40) u64 64),(R Z4152 u78 78)⟩,⟨⟨Z1112,Z5850,Z1112,Z1112⟩,(R u43 Z2222 43),Z3102,Z4712⟩⟩,⟨⟨⟨Z173,(R (R Z4959 u12 12) u76 76),Z173,Z173⟩,⟨(R u93 Z1496 93),(R (R Z7231 u24 24) u88 88),(R u93 Z1496 93),(R u93 Z1496 93)⟩,(R u49 Z2526 49),Z3616⟩,⟨⟨(R u65 Z440 65),(R Z5071 u78 78),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1742,(R (R Z7629 u64 64) u128 128),Z1742,Z1742⟩,Z2736,Z3880⟩,⟨⟨(R Z930 u90 90),Z5291,(R Z930 u90 90),(R Z930 u90 90)⟩,(R u104 Z2026 104),(R u26 Z2959 26),Z4232⟩,⟨⟨(R Z1145 u88 88),(R (R Z6821 u24 24) u88 88),(R Z1145 u88 88),(R Z1145 u88 88)⟩,(R u43 Z2248 43),(R u109 (R u93 Z3151 93) 109),(R (R Z4746 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z233 65),(R (R (R Z5001 u12 12) u27 27) u76 76),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u93 Z1518 93),(R (R Z7271 u64 64) u128 128),(R u93 Z1518 93),(R u93 Z1518 93)⟩,(R u113 Z2602 113),Z3684⟩,⟨⟨(R u107 Z557 107),(R (R Z5136 u27 27) u78 78),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R u107 Z1819 107),(R (R Z7653 u24 24) u88 88),(R u107 Z1819 107),(R u107 Z1819 107)⟩,Z2775,(R (R (R Z4052 u12 12) u76 76) u78 78)⟩,⟨⟨Z992,(R Z5664 u27 27),Z992,Z992⟩,(R u104 Z2086 104),(R Z2998 u90 90),(R Z4500 u27 27)⟩,⟨⟨(R u26 Z1312 26),Z6936,(R u26 Z1312 26),(R u26 Z1312 26)⟩,(R u109 Z2316 109),(R Z3207 u128 128),Z4880⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4901,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u26 Z1317 26),Z6961,(R u26 Z1317 26),(R u26 Z1317 26)⟩,(R (R u109 (R Z2328 u105 105) 109) u111 111),(R (R Z3232 u47 47) u64 64)⟩,⟨⟨Z258,(R (R Z5016 u12 12) u76 76),Z258,Z258⟩,⟨Z1534,(R (R Z7411 u24 24) u88 88),Z1534,Z1534⟩,(R u113 Z2614 113),Z3712⟩,⟨⟨(R u45 Z625 45),(R Z5151 u78 78),(R u45 Z625 45),(R u45 Z625 45)⟩,⟨(R Z1858 u40 40),(R (R (R (R Z7659 u24 24) u64 64) u88 88) u128 128),(R Z1858 u40 40),(R Z1858 u40 40)⟩,Z2781,(R (R Z4064 u12 12) u76 76)⟩,⟨⟨Z1003,(R Z5682 u27 27),Z1003,Z1003⟩,(R u104 Z2092 104),(R u107 Z3028 107),(R Z4512 u27 27)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4921 u12 12) u76 76),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1393,(R (R Z7000 u64 64) u128 128),Z1393,Z1393⟩,(R u109 Z2361 109),Z3372⟩,⟨⟨Z307,(R (R Z5036 u12 12) u76 76),Z307,Z307⟩,⟨(R u93 Z1599 93),Z7449,(R u93 Z1599 93),(R u93 Z1599 93)⟩,Z2664,Z3774⟩,⟨⟨(R (R Z747 u16 16) u47 47),(R Z5178 u78 78),(R (R Z747 u16 16) u47 47),(R (R Z747 u16 16) u47 47)⟩,⟨Z1939,(R (R Z7732 u64 64) u128 128),Z1939,Z1939⟩,Z2834,(R (R Z4113 u12 12) u76 76)⟩,⟨⟨(R Z1067 u29 29),Z5783,(R Z1067 u29 29),(R Z1067 u29 29)⟩,Z2198,(R Z3078 u64 64),Z4636⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4944 u12 12) u76 76),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1448,Z7191,Z1448,Z1448⟩,(R u113 Z2511 113),Z3465⟩,⟨⟨(R (R (R Z378 u16 16) u24 24) u40 40),(R (R Z5052 u12 12) u76 76),(R (R (R Z378 u16 16) u24 24) u40 40),(R (R (R Z378 u16 16) u24 24) u40 40)⟩,⟨(R (R (R Z1651 u16 16) u24 24) u64 64),(R (R Z7566 u64 64) u128 128),(R (R (R Z1651 u16 16) u24 24) u64 64),(R (R (R Z1651 u16 16) u24 24) u64 64)⟩,(R u49 Z2694 49),Z3861⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5252 u27 27),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1986,(R (R Z7832 u64 64) u128 128),Z1986,Z1986⟩,(R (R Z2888 u88 88) u128 128),(R Z4172 u78 78)⟩,⟨⟨Z1128,Z5869,Z1128,Z1128⟩,(R u107 Z2229 107),(R u45 Z3111 45),Z4732⟩⟩,⟨⟨⟨(R Z188 u76 76),(R (R Z4964 u12 12) u76 76),(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R u93 Z1501 93),(R (R (R (R Z7237 u24 24) u64 64) u88 88) u128 128),(R u93 Z1501 93),(R u93 Z1501 93)⟩,(R u113 Z2551 113),Z3641⟩,⟨⟨(R u26 Z478 26),(R Z5085 u78 78),(R u26 Z478 26),(R u26 Z478 26)⟩,⟨Z1772,(R (R Z7638 u24 24) u88 88),Z1772,Z1772⟩,Z2754,Z3885⟩,⟨⟨Z936,Z5302,Z936,Z936⟩,(R Z2048 u111 111),Z2975,(R Z4266 u27 27)⟩,⟨⟨(R u23 Z1166 23),(R (R Z6855 u64 64) u128 128),(R u23 Z1166 23),(R u23 Z1166 23)⟩,(R u107 Z2273 107),(R Z3181 u64 64),(R Z4760 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z4906 u12 12) u76 76) u78 78),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u26 Z1321 26),(R (R Z6973 u24 24) u88 88),(R u26 Z1321 26),(R u26 Z1321 26)⟩,(R u45 Z2332 45),(R Z3237 u47 47)⟩,⟨⟨Z267,(R (R Z5020 u12 12) u76 76),Z267,Z267⟩,⟨(R u26 Z1538 26),(R (R Z7424 u24 24) u88 88),(R u26 Z1538 26),(R u26 Z1538 26)⟩,Z2628,Z3733⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z5156 u78 78),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u104 Z1870 104),(R (R Z7678 u24 24) u88 88),(R u104 Z1870 104),(R u104 Z1870 104)⟩,Z2785,(R (R Z4082 u12 12) u76 76)⟩,⟨⟨Z1018,(R Z5700 u27 27),Z1018,Z1018⟩,(R u104 Z2096 104),(R u107 Z3037 107),Z4572⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4928 u12 12) u76 76),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1408,(R (R Z7033 u64 64) u128 128),Z1408,Z1408⟩,(R (R (R Z2457 u16 16) u40 40) u47 47),Z3395⟩,⟨⟨(R u23 Z320 23),(R (R Z5040 u12 12) u76 76),(R u23 Z320 23),(R u23 Z320 23)⟩,⟨Z1605,Z7457,Z1605,Z1605⟩,Z2669,Z3813⟩,⟨⟨(R u80 Z753 80),(R Z5187 u78 78),(R u80 Z753 80),(R u80 Z753 80)⟩,⟨(R Z1965 u40 40),(R (R Z7753 u64 64) u128 128),(R Z1965 u40 40),(R Z1965 u40 40)⟩,(R Z2838 u87 87),(R (R Z4118 u12 12) u76 76)⟩,⟨⟨Z1095,Z5828,Z1095,Z1095⟩,(R Z2203 u105 105),Z3092,Z4676⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4949 u12 12) u76 76),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R (R Z1462 u76 76) u90 90),(R (R Z7201 u64 64) u128 128),(R (R Z1462 u76 76) u90 90),(R (R Z1462 u76 76) u90 90)⟩,(R u113 Z2515 113),Z3496⟩,⟨⟨(R u80 Z384 80),(R (R Z5056 u12 12) u76 76),(R u80 Z384 80),(R u80 Z384 80)⟩,⟨(R u80 Z1663 80),(R (R Z7571 u24 24) u88 88),(R u80 Z1663 80),(R u80 Z1663 80)⟩,(R u113 Z2714 113),Z3873⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5269,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1996,(R (R Z7852 u64 64) u128 128),Z1996,Z1996⟩,(R u113 Z2928 113),(R Z4188 u78 78)⟩,⟨⟨Z1138,(R (R Z6752 u24 24) u88 88),Z1138,Z1138⟩,(R u107 Z2240 107),(R u109 Z3137 109),(R (R Z4736 u12 12) u76 76)⟩⟩,⟨⟨⟨(R Z193 u76 76),(R (R (R Z4994 u12 12) u27 27) u76 76),(R Z193 u76 76),(R Z193 u76 76)⟩,⟨(R u93 Z1507 93),Z7248,(R u93 Z1507 93),(R u93 Z1507 93)⟩,(R u113 Z2555 113),Z3671⟩,⟨⟨(R (R Z510 u78 78) u90 90),(R Z5098 u78 78),(R (R Z510 u78 78) u90 90),(R (R Z510 u78 78) u90 90)⟩,⟨Z1780,(R (R (R (R Z7642 u24 24) u64 64) u88 88) u128 128),Z1780,Z1780⟩,Z2764,Z4012⟩,⟨⟨(R Z983 u87 87),Z5379,(R Z983 u87 87),(R Z983 u87 87)⟩,(R u104 Z2079 104),Z2986,Z4356⟩,⟨⟨(R u93 Z1292 93),(R (R Z6905 u24 24) u88 88),(R u93 Z1292 93),(R u93 Z1292 93)⟩,(R u45 Z2300 45),Z3191,(R Z4766 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R (R Z4913 u12 12) u76 76) u78 78),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u26 Z1325 26),(R (R Z6979 u24 24) u88 88),(R u26 Z1325 26),(R u26 Z1325 26)⟩,(R u45 Z2336 45),(R (R Z3262 u111 111) u128 128)⟩,⟨⟨Z286,(R (R Z5027 u12 12) u76 76),Z286,Z286⟩,⟨(R u93 Z1554 93),(R (R Z7430 u24 24) u88 88),(R u93 Z1554 93),(R u93 Z1554 93)⟩,Z2646,Z3759⟩,⟨⟨(R Z693 u16 16),(R Z5167 u78 78),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1877,(R (R Z7685 u24 24) u88 88),Z1877,Z1877⟩,(R u23 Z2796 23),(R (R Z4096 u12 12) u76 76)⟩,⟨⟨Z1030,Z5766,Z1030,Z1030⟩,(R u104 Z2101 104),(R u107 Z3045 107),Z4586⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4932 u12 12) u76 76),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1412,Z7051,Z1412,Z1412⟩,(R u104 (R u80 Z2476 80) 104),Z3452⟩,⟨⟨(R Z349 u87 87),(R (R Z5044 u12 12) u76 76),(R Z349 u87 87),(R Z349 u87 87)⟩,⟨(R u93 Z1614 93),(R (R Z7485 u64 64) u128 128),(R u93 Z1614 93),(R u93 Z1614 93)⟩,Z2673,Z3829⟩,⟨⟨(R u80 Z811 80),(R Z5192 u78 78),(R u80 Z811 80),(R u80 Z811 80)⟩,⟨(R u104 Z1972 104),(R (R Z7781 u64 64) u128 128),(R u104 Z1972 104),(R u104 Z1972 104)⟩,(R (R Z2861 u40 40) u64 64),(R Z4132 u78 78)⟩,⟨⟨Z1103,Z5836,Z1103,Z1103⟩,(R u43 Z2212 43),(R Z3099 u128 128),Z4692⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4956 u12 12) u76 76),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u93 Z1493 93),(R (R Z7227 u24 24) u88 88),(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R u113 Z2519 113),Z3613⟩,⟨⟨(R u104 (R u80 Z397 80) 104),(R Z5068 u78 78),(R u104 (R u80 Z397 80) 104),(R u104 (R u80 Z397 80) 104)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z7587 u64 64) u128 128),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,(R u113 Z2726 113),Z3877⟩,⟨⟨Z906,Z5273,Z906,Z906⟩,(R (R Z2021 u40 40) u47 47),Z2946,Z4216⟩,⟨⟨(R Z1142 u88 88),(R (R Z6818 u24 24) u88 88),(R Z1142 u88 88),(R Z1142 u88 88)⟩,(R u43 Z2244 43),(R u109 Z3145 109),(R (R Z4743 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z226 65),(R (R (R Z4998 u12 12) u27 27) u76 76),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u93 Z1515 93),Z7262,(R u93 Z1515 93),(R u93 Z1515 93)⟩,Z2575,Z3680⟩,⟨⟨(R u107 Z551 107),(R (R Z5131 u27 27) u78 78),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u43 Z1789 43),(R (R Z7649 u24 24) u88 88),(R u43 Z1789 43),(R u43 Z1789 43)⟩,Z2772,Z4036⟩,⟨⟨(R Z988 u87 87),Z5483,(R Z988 u87 87),(R Z988 u87 87)⟩,(R u104 Z2083 104),(R Z2995 u90 90),(R Z4484 u27 27)⟩,⟨⟨(R u26 Z1309 26),(R (R Z6916 u64 64) u128 128),(R u26 Z1309 26),(R u26 Z1309 26)⟩,(R u45 Z2311 45),Z3204,(R Z4844 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R (R Z4917 u12 12) u76 76) u78 78),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1388,Z6990,Z1388,Z1388⟩,(R u109 Z2356 109),Z3325⟩,⟨⟨(R Z297 u78 78),(R (R Z5032 u12 12) u76 76),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u23 Z1580 23),Z7434,(R u23 Z1580 23),(R u23 Z1580 23)⟩,Z2654,Z3763⟩,⟨⟨(R Z697 u16 16),(R Z5171 u78 78),(R Z697 u16 16),(R Z697 u16 16)⟩,⟨(R u45 Z1892 45),(R (R Z7696 u64 64) u128 128),(R u45 Z1892 45),(R u45 Z1892 45)⟩,Z2818,(R (R Z4102 u12 12) u76 76)⟩,⟨⟨(R Z1038 u88 88),Z5773,(R Z1038 u88 88),(R Z1038 u88 88)⟩,(R Z2177 u41 41),(R Z3073 u64 64),Z4612⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4936 u12 12) u76 76),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u26 Z1428 26),Z7170,(R u26 Z1428 26),(R u26 Z1428 26)⟩,(R u113 Z2507 113),Z3458⟩,⟨⟨Z354,(R (R Z5048 u12 12) u76 76),Z354,Z354⟩,⟨(R (R Z1647 u24 24) u64 64),(R (R Z7504 u24 24) u88 88),(R (R Z1647 u24 24) u64 64),(R (R Z1647 u24 24) u64 64)⟩,Z2677,Z3854⟩,⟨⟨(R u80 (R (R Z824 u76 76) u78 78) 80),Z5219,(R u80 (R (R Z824 u76 76) u78 78) 80),(R u80 (R (R Z824 u76 76) u78 78) 80)⟩,⟨(R u104 Z1981 104),(R (R Z7796 u64 64) u128 128),(R u104 Z1981 104),(R u104 Z1981 104)⟩,Z2867,(R Z4156 u78 78)⟩,⟨⟨Z1113,Z5852,Z1113,Z1113⟩,(R u43 Z2223 43),(R Z3103 u128 128),Z4716⟩⟩,⟨⟨⟨Z174,(R (R Z4960 u12 12) u76 76),Z174,Z174⟩,⟨(R u93 Z1497 93),(R (R Z7233 u24 24) u88 88),(R u93 Z1497 93),(R u93 Z1497 93)⟩,(R u49 Z2527 49),Z3618⟩,⟨⟨(R u65 Z446 65),(R Z5072 u78 78),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1754,(R (R Z7632 u64 64) u128 128),Z1754,Z1754⟩,Z2745,Z3881⟩,⟨⟨(R Z931 u90 90),Z5292,(R Z931 u90 90),(R Z931 u90 90)⟩,(R u104 Z2028 104),(R u26 Z2962 26),Z4240⟩,⟨⟨(R Z1147 u88 88),(R (R Z6822 u24 24) u88 88),(R Z1147 u88 88),(R Z1147 u88 88)⟩,(R u43 Z2250 43),Z3158,(R (R Z4747 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z239 65),(R (R Z5012 u12 12) u76 76),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1519,(R (R Z7291 u64 64) u128 128),Z1519,Z1519⟩,(R u113 Z2603 113),Z3686⟩,⟨⟨(R u107 Z558 107),(R (R Z5137 u27 27) u78 78),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R u107 Z1827 107),(R (R Z7655 u24 24) u88 88),(R u107 Z1827 107),(R u107 Z1827 107)⟩,Z2776,(R (R Z4054 u12 12) u76 76)⟩,⟨⟨Z993,(R Z5665 u27 27),Z993,Z993⟩,(R u104 Z2088 104),Z2999,(R Z4502 u27 27)⟩,⟨⟨(R u26 Z1313 26),Z6944,(R u26 Z1313 26),(R u26 Z1313 26)⟩,(R u109 Z2317 109),(R Z3208 u128 128),Z4881⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z4902,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u26 Z1318 26),(R (R Z6970 u64 64) u128 128),(R u26 Z1318 26),(R u26 Z1318 26)⟩,Z2329,(R (R Z3234 u47 47) u64 64)⟩,⟨⟨Z261,(R (R Z5017 u12 12) u76 76),Z261,Z261⟩,⟨Z1535,Z7413,Z1535,Z1535⟩,(R u113 Z2616 113),Z3713⟩,⟨⟨(R u109 Z657 109),(R Z5152 u78 78),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R Z1863 u40 40),(R (R (R (R Z7666 u24 24) u64 64) u88 88) u128 128),(R Z1863 u40 40),(R Z1863 u40 40)⟩,Z2782,(R (R (R Z4073 u12 12) u27 27) u76 76)⟩,⟨⟨Z1004,(R Z5685 u27 27),Z1004,Z1004⟩,(R u104 Z2093 104),(R u107 Z3031 107),Z4556⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4922 u12 12) u76 76),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1394,(R (R Z7008 u64 64) u128 128),Z1394,Z1394⟩,(R u109 Z2363 109),Z3375⟩,⟨⟨(R u23 Z308 23),(R (R Z5037 u12 12) u76 76),(R u23 Z308 23),(R u23 Z308 23)⟩,⟨(R u93 Z1601 93),Z7451,(R u93 Z1601 93),(R u93 Z1601 93)⟩,Z2665,Z3794⟩,⟨⟨(R (R Z748 u16 16) u47 47),(R Z5182 u78 78),(R (R Z748 u16 16) u47 47),(R (R Z748 u16 16) u47 47)⟩,⟨Z1943,Z7737,Z1943,Z1943⟩,(R Z2835 u87 87),(R (R Z4115 u12 12) u76 76)⟩,⟨⟨(R u93 Z1076 93),Z5784,(R u93 Z1076 93),(R u93 Z1076 93)⟩,Z2200,Z3080,Z4640⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4946 u12 12) u76 76),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1457,Z7192,Z1457,Z1457⟩,(R u113 Z2512 113),Z3467⟩,⟨⟨(R (R (R Z379 u16 16) u24 24) u40 40),(R (R Z5053 u12 12) u76 76),(R (R (R Z379 u16 16) u24 24) u40 40),(R (R (R Z379 u16 16) u24 24) u40 40)⟩,⟨Z1652,(R (R Z7567 u24 24) u88 88),Z1652,Z1652⟩,(R u113 Z2708 113),Z3863⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5255 u27 27),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1988,(R (R Z7847 u64 64) u128 128),Z1988,Z1988⟩,Z2893,(R Z4176 u78 78)⟩,⟨⟨Z1129,Z5870,Z1129,Z1129⟩,(R u107 Z2230 107),(R u45 Z3117 45),(R (R (R Z4733 u12 12) u76 76) u78 78)⟩⟩,⟨⟨⟨(R Z189 u76 76),(R (R Z4965 u12 12) u76 76),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u93 Z1503 93),Z7238,(R u93 Z1503 93),(R u93 Z1503 93)⟩,(R u113 Z2552 113),Z3653⟩,⟨⟨(R (R (R Z506 u76 76) u78 78) u90 90),(R Z5086 u78 78),(R (R (R Z506 u76 76) u78 78) u90 90),(R (R (R Z506 u76 76) u78 78) u90 90)⟩,⟨Z1774,(R (R Z7639 u24 24) u88 88),Z1774,Z1774⟩,Z2759,Z3886⟩,⟨⟨(R Z960 u27 27),Z5307,(R Z960 u27 27),(R Z960 u27 27)⟩,(R u104 Z2076 104),Z2978,(R Z4268 u27 27)⟩,⟨⟨(R u23 Z1168 23),(R (R Z6882 u64 64) u128 128),(R u23 Z1168 23),(R u23 Z1168 23)⟩,(R u107 Z2274 107),(R Z3182 u64 64),(R Z4761 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R (R (R Z4909 u12 12) u27 27) u76 76) u78 78),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u26 Z1322 26),(R (R Z6974 u24 24) u88 88),(R u26 Z1322 26),(R u26 Z1322 26)⟩,(R u45 Z2333 45),(R (R Z3258 u111 111) u128 128)⟩,⟨⟨Z268,(R (R Z5023 u12 12) u76 76),Z268,Z268⟩,⟨Z1539,(R (R Z7425 u24 24) u88 88),Z1539,Z1539⟩,Z2633,Z3735⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z5159 u78 78),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u104 Z1874 104),(R (R (R (R Z7681 u24 24) u64 64) u88 88) u128 128),(R u104 Z1874 104),(R u104 Z1874 104)⟩,Z2786,(R (R Z4084 u12 12) u76 76)⟩,⟨⟨Z1019,(R Z5706 u27 27),Z1019,Z1019⟩,(R u104 Z2097 104),(R u107 Z3041 107),Z4576⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4929 u12 12) u76 76),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1409,(R (R Z7035 u64 64) u128 128),Z1409,Z1409⟩,(R (R (R Z2458 u16 16) u47 47) u64 64),Z3397⟩,⟨⟨Z335,(R (R Z5041 u12 12) u76 76),Z335,Z335⟩,⟨Z1608,Z7459,Z1608,Z1608⟩,Z2670,Z3826⟩,⟨⟨(R u80 Z755 80),(R Z5189 u78 78),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R Z1967 u40 40),(R (R Z7762 u64 64) u128 128),(R Z1967 u40 40),(R Z1967 u40 40)⟩,(R Z2839 u87 87),(R (R Z4119 u12 12) u76 76)⟩,⟨⟨Z1100,Z5830,Z1100,Z1100⟩,(R Z2204 u105 105),Z3093,Z4684⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4950 u12 12) u76 76),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R Z1463 u76 76) u90 90),(R (R Z7215 u24 24) u88 88),(R (R Z1463 u76 76) u90 90),(R (R Z1463 u76 76) u90 90)⟩,(R u113 Z2516 113),Z3501⟩,⟨⟨(R u104 (R u80 Z388 80) 104),(R (R Z5061 u27 27) u78 78),(R u104 (R u80 Z388 80) 104),(R u104 (R u80 Z388 80) 104)⟩,⟨(R (R Z1673 u88 88) u128 128),(R (R Z7574 u24 24) u88 88),(R (R Z1673 u88 88) u128 128),(R (R Z1673 u88 88) u128 128)⟩,(R u113 Z2718 113),Z3874⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5270,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,(R (R Z2017 u40 40) u47 47),(R u113 Z2934 113),(R Z4206 u27 27)⟩,⟨⟨Z1139,(R (R Z6763 u64 64) u128 128),Z1139,Z1139⟩,(R (R u107 (R Z2241 u105 105) 107) u111 111),(R u109 Z3139 109),(R (R (R Z4739 u12 12) u27 27) u76 76)⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R (R Z4995 u12 12) u27 27) u76 76),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u93 Z1510 93),Z7255,(R u93 Z1510 93),(R u93 Z1510 93)⟩,(R u113 Z2556 113),Z3672⟩,⟨⟨(R (R (R Z511 u76 76) u78 78) u90 90),(R Z5101 u78 78),(R (R (R Z511 u76 76) u78 78) u90 90),(R (R (R Z511 u76 76) u78 78) u90 90)⟩,⟨Z1781,(R (R Z7643 u24 24) u88 88),Z1781,Z1781⟩,Z2769,Z4016⟩,⟨⟨(R Z984 u87 87),(R Z5444 u27 27),(R Z984 u87 87),(R Z984 u87 87)⟩,(R u104 Z2080 104),Z2989,Z4364⟩,⟨⟨(R u93 Z1293 93),Z6906,(R u93 Z1293 93),(R u93 Z1293 93)⟩,(R u45 Z2301 45),Z3201,(R Z4772 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R (R Z4914 u12 12) u76 76) u78 78),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u26 Z1326 26),(R (R Z6980 u24 24) u88 88),(R u26 Z1326 26),(R u26 Z1326 26)⟩,(R u45 Z2337 45),(R Z3263 u111 111)⟩,⟨⟨Z289,(R (R Z5028 u12 12) u76 76),Z289,Z289⟩,⟨Z1560,(R (R Z7431 u24 24) u88 88),Z1560,Z1560⟩,Z2647,Z3760⟩,⟨⟨(R Z694 u16 16),(R Z5168 u78 78),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u104 Z1882 104),(R (R (R (R Z7686 u24 24) u64 64) u88 88) u128 128),(R u104 Z1882 104),(R u104 Z1882 104)⟩,(R u23 Z2797 23),(R (R Z4097 u12 12) u76 76)⟩,⟨⟨Z1031,Z5767,Z1031,Z1031⟩,Z2155,Z3047,Z4588⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4933 u12 12) u76 76),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1413,(R (R (R (R Z7117 u24 24) u64 64) u88 88) u128 128),Z1413,Z1413⟩,(R u49 Z2490 49),Z3454⟩,⟨⟨(R Z350 u87 87),(R (R Z5045 u12 12) u76 76),(R Z350 u87 87),(R Z350 u87 87)⟩,⟨Z1617,(R (R Z7487 u64 64) u128 128),Z1617,Z1617⟩,Z2674,Z3830⟩,⟨⟨(R u80 Z812 80),Z5204,(R u80 Z812 80),(R u80 Z812 80)⟩,⟨(R u104 Z1973 104),(R (R Z7790 u64 64) u128 128),(R u104 Z1973 104),(R u104 Z1973 104)⟩,(R (R (R Z2864 u24 24) u40 40) u64 64),(R (R Z4142 u27 27) u78 78)⟩,⟨⟨Z1104,Z5844,Z1104,Z1104⟩,(R u43 Z2213 43),(R Z3100 u128 128),Z4704⟩⟩,⟨⟨⟨Z141,(R (R Z4957 u12 12) u76 76),Z141,Z141⟩,⟨(R u93 Z1494 93),(R (R Z7228 u24 24) u88 88),(R u93 Z1494 93),(R u93 Z1494 93)⟩,(R u113 Z2521 113),Z3614⟩,⟨⟨(R u65 Z434 65),(R Z5069 u78 78),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z7593,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,Z2731,Z3878⟩,⟨⟨Z921,Z5276,Z921,Z921⟩,(R Z2022 u47 47),(R u26 Z2953 26),Z4220⟩,⟨⟨(R Z1143 u88 88),(R (R Z6819 u24 24) u88 88),(R Z1143 u88 88),(R Z1143 u88 88)⟩,(R u43 Z2245 43),(R u109 (R u93 Z3147 93) 109),(R (R Z4744 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z227 65),(R (R (R Z4999 u12 12) u27 27) u76 76),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u93 Z1516 93),Z7263,(R u93 Z1516 93),(R u93 Z1516 93)⟩,(R u49 Z2576 49),Z3682⟩,⟨⟨(R u107 Z554 107),(R (R Z5133 u27 27) u78 78),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R u107 Z1815 107),(R (R Z7650 u24 24) u88 88),(R u107 Z1815 107),(R u107 Z1815 107)⟩,Z2773,Z4048⟩,⟨⟨Z989,Z5499,Z989,Z989⟩,(R u104 Z2084 104),(R Z2996 u90 90),(R Z4492 u27 27)⟩,⟨⟨(R u26 Z1310 26),(R (R Z6934 u24 24) u88 88),(R u26 Z1310 26),(R u26 Z1310 26)⟩,(R (R u45 (R Z2312 u41 41) 45) u47 47),(R Z3205 u128 128),Z4860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R (R Z4918 u12 12) u76 76) u78 78),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1389,(R (R Z6991 u64 64) u128 128),Z1389,Z1389⟩,(R u109 Z2357 109),Z3327⟩,⟨⟨(R Z298 u78 78),(R (R Z5033 u12 12) u76 76),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u23 Z1581 23),Z7442,(R u23 Z1581 23),(R u23 Z1581 23)⟩,Z2659,Z3764⟩,⟨⟨Z724,(R Z5172 u78 78),Z724,Z724⟩,⟨(R u109 Z1918 109),(R (R Z7704 u64 64) u128 128),(R u109 Z1918 109),(R u109 Z1918 109)⟩,Z2821,(R (R Z4104 u12 12) u76 76)⟩,⟨⟨(R Z1040 u88 88),Z5774,(R Z1040 u88 88),(R Z1040 u88 88)⟩,(R Z2178 u41 41),(R Z3074 u64 64),Z4620⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4937 u12 12) u76 76),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1431,(R (R Z7171 u64 64) u128 128),Z1431,Z1431⟩,(R u113 Z2508 113),Z3460⟩,⟨⟨(R (R Z375 u16 16) u40 40),(R (R Z5049 u12 12) u76 76),(R (R Z375 u16 16) u40 40),(R (R Z375 u16 16) u40 40)⟩,⟨(R (R Z1648 u16 16) u64 64),(R (R Z7507 u24 24) u88 88),(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,Z2679,Z3858⟩,⟨⟨(R u80 (R (R Z825 u76 76) u78 78) 80),Z5221,(R u80 (R (R Z825 u76 76) u78 78) 80),(R u80 (R (R Z825 u76 76) u78 78) 80)⟩,⟨(R u104 Z1982 104),(R (R Z7816 u64 64) u128 128),(R u104 Z1982 104),(R u104 Z1982 104)⟩,(R u104 Z2869 104),(R Z4160 u78 78)⟩,⟨⟨Z1114,Z5863,Z1114,Z1114⟩,(R u43 Z2224 43),(R Z3104 u128 128),Z4720⟩⟩,⟨⟨⟨Z177,(R (R Z4961 u12 12) u76 76),Z177,Z177⟩,⟨(R u93 Z1498 93),(R (R Z7234 u24 24) u88 88),(R u93 Z1498 93),(R u93 Z1498 93)⟩,(R u49 Z2532 49),Z3619⟩,⟨⟨Z459,(R Z5079 u78 78),Z459,Z459⟩,⟨Z1756,(R (R Z7633 u24 24) u88 88),Z1756,Z1756⟩,Z2748,Z3882⟩,⟨⟨Z932,Z5295,Z932,Z932⟩,(R u104 Z2032 104),(R u26 Z2964 26),Z4246⟩,⟨⟨(R u23 Z1159 23),(R (R Z6824 u24 24) u88 88),(R u23 Z1159 23),(R u23 Z1159 23)⟩,(R u107 Z2269 107),Z3178,(R (R Z4748 u12 12) u76 76)⟩⟩,⟨⟨⟨Z244,(R (R Z5013 u12 12) u76 76),Z244,Z244⟩,⟨(R u26 Z1531 26),(R (R Z7292 u64 64) u128 128),(R u26 Z1531 26),(R u26 Z1531 26)⟩,(R u113 Z2604 113),Z3688⟩,⟨⟨(R Z559 u76 76),(R Z5148 u78 78),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨Z1833,(R (R Z7656 u24 24) u88 88),Z1833,Z1833⟩,Z2778,(R (R Z4056 u12 12) u76 76)⟩,⟨⟨Z997,(R Z5667 u27 27),Z997,Z997⟩,(R u104 Z2089 104),(R u43 Z3005 43),(R Z4504 u27 27)⟩,⟨⟨(R u26 Z1314 26),(R (R Z6945 u64 64) u128 128),(R u26 Z1314 26),(R u26 Z1314 26)⟩,(R u109 Z2325 109),Z3209,Z4886⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z4904 u12 12) u76 76) u78 78),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u26 Z1319 26),(R (R Z6971 u24 24) u88 88),(R u26 Z1319 26),(R u26 Z1319 26)⟩,(R u45 Z2330 45),(R (R Z3235 u47 47) u64 64)⟩,⟨⟨Z262,(R (R Z5018 u12 12) u76 76),Z262,Z262⟩,⟨(R u26 Z1536 26),(R (R Z7422 u64 64) u128 128),(R u26 Z1536 26),(R u26 Z1536 26)⟩,(R u113 Z2617 113),Z3715⟩,⟨⟨(R u109 Z659 109),(R Z5153 u78 78),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u104 Z1864 104),(R (R Z7669 u24 24) u88 88),(R u104 Z1864 104),(R u104 Z1864 104)⟩,Z2783,(R (R (R Z4075 u12 12) u27 27) u76 76)⟩,⟨⟨Z1005,(R Z5693 u27 27),Z1005,Z1005⟩,(R u104 Z2094 104),(R u107 Z3033 107),Z4560⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z4925 u12 12) u27 27) u76 76),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1395,(R (R Z7015 u64 64) u128 128),Z1395,Z1395⟩,(R Z2381 u78 78),Z3392⟩,⟨⟨Z309,(R (R Z5038 u12 12) u76 76),Z309,Z309⟩,⟨(R u93 Z1602 93),(R (R Z7452 u64 64) u128 128),(R u93 Z1602 93),(R u93 Z1602 93)⟩,Z2667,Z3800⟩,⟨⟨(R (R Z749 u16 16) u47 47),(R Z5184 u78 78),(R (R Z749 u16 16) u47 47),(R (R Z749 u16 16) u47 47)⟩,⟨Z1962,Z7739,Z1962,Z1962⟩,(R Z2836 u87 87),(R (R Z4116 u12 12) u76 76)⟩,⟨⟨(R u93 Z1077 93),Z5788,(R u93 Z1077 93),(R u93 Z1077 93)⟩,Z2201,Z3082,Z4644⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4947 u12 12) u76 76),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R Z1460 u76 76) u90 90),Z7193,(R (R Z1460 u76 76) u90 90),(R (R Z1460 u76 76) u90 90)⟩,(R u113 Z2513 113),Z3488⟩,⟨⟨Z380,(R (R Z5054 u12 12) u76 76),Z380,Z380⟩,⟨(R u80 Z1654 80),(R (R Z7568 u24 24) u88 88),(R u80 Z1654 80),(R u80 Z1654 80)⟩,(R u113 Z2712 113),Z3866⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z5257 u27 27),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1989,(R (R Z7848 u64 64) u128 128),Z1989,Z1989⟩,(R u113 Z2921 113),(R Z4180 u78 78)⟩,⟨⟨Z1130,Z5872,Z1130,Z1130⟩,(R u107 Z2238 107),(R u45 Z3119 45),(R (R Z4734 u12 12) u76 76)⟩⟩,⟨⟨⟨(R Z191 u76 76),(R (R (R Z4992 u12 12) u27 27) u76 76),(R Z191 u76 76),(R Z191 u76 76)⟩,⟨(R u93 Z1504 93),Z7246,(R u93 Z1504 93),(R u93 Z1504 93)⟩,(R u113 Z2553 113),Z3654⟩,⟨⟨(R (R (R Z508 u76 76) u78 78) u90 90),(R Z5087 u78 78),(R (R (R Z508 u76 76) u78 78) u90 90),(R (R (R Z508 u76 76) u78 78) u90 90)⟩,⟨Z1775,(R (R Z7640 u24 24) u88 88),Z1775,Z1775⟩,Z2762,(R (R Z3976 u12 12) u76 76)⟩,⟨⟨Z970,Z5310,Z970,Z970⟩,(R u104 Z2077 104),Z2983,Z4340⟩,⟨⟨(R (R u23 Z1171 23) u24 24),Z6898,(R (R u23 Z1171 23) u24 24),(R (R u23 Z1171 23) u24 24)⟩,(R u107 Z2276 107),(R Z3184 u64 64),(R Z4763 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z4911 u12 12) u76 76) u78 78),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u26 Z1323 26),(R (R Z6975 u24 24) u88 88),(R u26 Z1323 26),(R u26 Z1323 26)⟩,(R u45 Z2334 45),(R (R Z3260 u111 111) u128 128)⟩,⟨⟨Z270,(R (R Z5024 u12 12) u76 76),Z270,Z270⟩,⟨(R u93 Z1547 93),(R (R Z7426 u24 24) u88 88),(R u93 Z1547 93),(R u93 Z1547 93)⟩,Z2639,Z3756⟩,⟨⟨Z679,(R Z5165 u78 78),Z679,Z679⟩,⟨(R u104 Z1875 104),(R (R Z7683 u24 24) u88 88),(R u104 Z1875 104),(R u104 Z1875 104)⟩,Z2787,(R (R Z4088 u12 12) u76 76)⟩,⟨⟨Z1025,Z5763,Z1025,Z1025⟩,(R u104 Z2098 104),(R u107 Z3042 107),Z4580⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4930 u12 12) u76 76),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1410,(R (R Z7036 u64 64) u128 128),Z1410,Z1410⟩,(R (R (R (R Z2459 u16 16) u40 40) u47 47) u64 64),Z3399⟩,⟨⟨(R Z347 u87 87),(R (R Z5042 u12 12) u76 76),(R Z347 u87 87),(R Z347 u87 87)⟩,⟨(R u93 Z1610 93),(R (R Z7460 u64 64) u128 128),(R u93 Z1610 93),(R u93 Z1610 93)⟩,Z2671,Z3827⟩,⟨⟨(R u80 Z758 80),(R Z5190 u78 78),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨Z1968,(R (R Z7768 u64 64) u128 128),Z1968,Z1968⟩,Z2840,(R (R Z4120 u12 12) u76 76)⟩,⟨⟨Z1101,Z5832,Z1101,Z1101⟩,(R Z2205 u105 105),Z3094,Z4688⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4951 u12 12) u76 76),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1464 u76 76),Z7223,(R Z1464 u76 76),(R Z1464 u76 76)⟩,(R u113 Z2517 113),Z3525⟩,⟨⟨(R u80 Z390 80),(R Z5065 u78 78),(R u80 Z390 80),(R u80 Z390 80)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z7576 u24 24) u88 88),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,(R u113 Z2719 113),Z3875⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5271,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,(R (R Z2018 u40 40) u47 47),(R u113 Z2937 113),(R Z4208 u27 27)⟩,⟨⟨Z1140,(R (R Z6781 u24 24) u88 88),Z1140,Z1140⟩,Z2242,(R u109 (R u93 Z3141 93) 109),(R (R Z4741 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R (R Z4996 u12 12) u27 27) u76 76),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u93 Z1513 93),(R (R Z7256 u64 64) u128 128),(R u93 Z1513 93),(R u93 Z1513 93)⟩,(R u113 Z2557 113),Z3675⟩,⟨⟨Z512,(R (R Z5128 u27 27) u78 78),Z512,Z512⟩,⟨Z1782,(R (R Z7647 u24 24) u88 88),Z1782,Z1782⟩,Z2770,Z4020⟩,⟨⟨(R Z985 u87 87),(R Z5451 u27 27),(R Z985 u87 87),(R Z985 u87 87)⟩,(R u104 Z2081 104),Z2993,(R Z4476 u27 27)⟩,⟨⟨(R Z1304 u90 90),Z6907,(R Z1304 u90 90),(R Z1304 u90 90)⟩,(R u45 Z2309 45),Z3202,Z4781⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R (R Z4915 u12 12) u76 76) u78 78),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u26 Z1327 26),(R (R (R (R Z6981 u24 24) u64 64) u88 88) u128 128),(R u26 Z1327 26),(R u26 Z1327 26)⟩,(R u45 Z2338 45),Z3317⟩,⟨⟨(R Z294 u78 78),(R (R Z5030 u12 12) u76 76),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R (R Z1571 u78 78) u90 90),(R (R Z7432 u24 24) u88 88),(R (R Z1571 u78 78) u90 90),(R (R Z1571 u78 78) u90 90)⟩,Z2650,Z3761⟩,⟨⟨(R Z695 u16 16),(R Z5169 u78 78),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1887,(R (R (R (R Z7687 u24 24) u64 64) u88 88) u128 128),Z1887,Z1887⟩,(R u23 Z2807 23),(R (R Z4099 u12 12) u76 76)⟩,⟨⟨(R Z1036 u88 88),Z5769,(R Z1036 u88 88),(R Z1036 u88 88)⟩,Z2175,Z3052,Z4592⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4934 u12 12) u76 76),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u26 Z1424 26),(R (R Z7144 u64 64) u128 128),(R u26 Z1424 26),(R u26 Z1424 26)⟩,(R u49 Z2505 49),Z3455⟩,⟨⟨(R Z351 u87 87),(R (R Z5046 u12 12) u76 76),(R Z351 u87 87),(R Z351 u87 87)⟩,⟨Z1625,(R (R Z7488 u64 64) u128 128),Z1625,Z1625⟩,Z2675,Z3831⟩,⟨⟨(R u80 Z813 80),Z5205,(R u80 Z813 80),(R u80 Z813 80)⟩,⟨Z1975,(R (R Z7793 u64 64) u128 128),Z1975,Z1975⟩,(R (R (R Z2865 u24 24) u40 40) u64 64),(R (R Z4144 u27 27) u78 78)⟩,⟨⟨Z1105,Z5847,Z1105,Z1105⟩,(R u43 Z2214 43),(R Z3101 u128 128),Z4708⟩⟩,⟨⟨⟨Z160,(R (R Z4958 u12 12) u76 76),Z160,Z160⟩,⟨(R u93 Z1495 93),(R (R Z7229 u24 24) u88 88),(R u93 Z1495 93),(R u93 Z1495 93)⟩,(R u49 Z2525 49),Z3615⟩,⟨⟨(R u65 Z437 65),(R Z5070 u78 78),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1731,(R (R Z7604 u64 64) u128 128),Z1731,Z1731⟩,Z2734,Z3879⟩,⟨⟨Z922,Z5289,Z922,Z922⟩,(R u104 Z2025 104),Z2958,Z4224⟩,⟨⟨(R Z1144 u88 88),(R (R Z6820 u24 24) u88 88),(R Z1144 u88 88),(R Z1144 u88 88)⟩,(R u43 Z2247 43),(R u109 (R u93 Z3150 93) 109),(R (R Z4745 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R (R Z5000 u12 12) u27 27) u76 76),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u93 Z1517 93),(R (R Z7264 u64 64) u128 128),(R u93 Z1517 93),(R u93 Z1517 93)⟩,(R u49 Z2579 49),Z3683⟩,⟨⟨(R u107 Z556 107),(R (R Z5135 u27 27) u78 78),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u107 Z1818 107),(R (R (R (R Z7651 u24 24) u64 64) u88 88) u128 128),(R u107 Z1818 107),(R u107 Z1818 107)⟩,Z2774,(R (R (R Z4050 u12 12) u76 76) u78 78)⟩,⟨⟨Z991,Z5507,Z991,Z991⟩,(R u104 Z2085 104),(R Z2997 u90 90),(R Z4496 u27 27)⟩,⟨⟨(R u26 Z1311 26),Z6935,(R u26 Z1311 26),(R u26 Z1311 26)⟩,(R u109 Z2315 109),(R Z3206 u128 128),Z4878⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R (R (R Z4919 u12 12) u76 76) u78 78),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1390,Z6997,Z1390,Z1390⟩,(R u109 Z2358 109),Z3328⟩,⟨⟨(R Z299 u78 78),(R (R Z5034 u12 12) u76 76),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1582,(R (R Z7443 u64 64) u128 128),Z1582,Z1582⟩,Z2662,Z3765⟩,⟨⟨Z736,(R Z5173 u78 78),Z736,Z736⟩,⟨(R u109 Z1924 109),(R (R Z7711 u64 64) u128 128),(R u109 Z1924 109),(R u109 Z1924 109)⟩,Z2827,(R (R Z4108 u12 12) u76 76)⟩,⟨⟨(R Z1041 u88 88),Z5781,(R Z1041 u88 88),(R Z1041 u88 88)⟩,Z2195,(R Z3075 u64 64),Z4628⟩⟩,⟨⟨⟨Z87,(R (R (R Z4940 u12 12) u27 27) u76 76),Z87,Z87⟩,⟨Z1444,(R (R Z7172 u64 64) u128 128),Z1444,Z1444⟩,(R u113 Z2509 113),Z3462⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R (R Z5050 u12 12) u76 76),(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨(R (R (R Z1649 u16 16) u24 24) u64 64),(R (R (R (R Z7511 u24 24) u64 64) u88 88) u128 128),(R (R (R Z1649 u16 16) u24 24) u64 64),(R (R (R Z1649 u16 16) u24 24) u64 64)⟩,Z2680,Z3859⟩,⟨⟨(R u80 (R (R Z826 u76 76) u78 78) 80),(R Z5248 u27 27),(R u80 (R (R Z826 u76 76) u78 78) 80),(R u80 (R (R Z826 u76 76) u78 78) 80)⟩,⟨(R u104 Z1983 104),(R (R Z7826 u64 64) u128 128),(R u104 Z1983 104),(R u104 Z1983 104)⟩,(R u104 Z2872 104),(R Z4166 u78 78)⟩,⟨⟨Z1115,Z5864,Z1115,Z1115⟩,(R (R u43 (R Z2225 u41 41) 43) u47 47),Z3105,Z4724⟩⟩,⟨⟨⟨Z180,(R (R Z4962 u12 12) u76 76),Z180,Z180⟩,⟨(R u93 Z1499 93),(R (R Z7235 u24 24) u88 88),(R u93 Z1499 93),(R u93 Z1499 93)⟩,(R u113 Z2549 113),Z3620⟩,⟨⟨(R u26 Z465 26),(R Z5083 u78 78),(R u26 Z465 26),(R u26 Z465 26)⟩,⟨Z1768,(R (R Z7634 u24 24) u88 88),Z1768,Z1768⟩,Z2749,Z3883⟩,⟨⟨(R Z933 u90 90),Z5300,(R Z933 u90 90),(R Z933 u90 90)⟩,Z2035,(R u26 Z2965 26),Z4248⟩,⟨⟨(R u23 Z1161 23),(R (R Z6825 u24 24) u88 88),(R u23 Z1161 23),(R u23 Z1161 23)⟩,(R u107 Z2270 107),(R Z3179 u64 64),(R (R Z4749 u12 12) u76 76)⟩⟩,⟨⟨⟨Z247,(R (R Z5014 u12 12) u76 76),Z247,Z247⟩,⟨(R u26 Z1532 26),(R (R Z7399 u24 24) u88 88),(R u26 Z1532 26),(R u26 Z1532 26)⟩,(R u113 Z2605 113),Z3708⟩,⟨⟨Z618,(R Z5149 u78 78),Z618,Z618⟩,⟨Z1837,(R (R Z7657 u24 24) u88 88),Z1837,Z1837⟩,Z2779,(R (R Z4060 u12 12) u76 76)⟩,⟨⟨Z998,(R Z5670 u27 27),Z998,Z998⟩,(R u104 Z2090 104),(R u43 Z3011 43),(R Z4506 u27 27)⟩,⟨⟨(R u26 Z1315 26),(R (R Z6947 u24 24) u88 88),(R u26 Z1315 26),(R u26 Z1315 26)⟩,(R u109 Z2326 109),(R Z3210 u128 128),Z4887⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23898 ok23898)
