import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1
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
private def s40917 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178761) (lf 7674728314962298044424) (lf 57349)) (node (lf 12550627475) (lf 17046986878) (lf 12550627475) (lf 12550627475)) (node (lf 12953542837) (lf 7822257240352062128152) (lf 12953542837) (lf 12953542837)) (node (lf 761939) (lf 6863008545114027376684) (lf 761939) (lf 761939))) (node (node (lf 92919001325703) (lf 3522881) (lf 828755799856988180) (lf 92919001325703)) (node (lf 10846928731713944436742) (lf 116559172304980) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 125908377247941) (lf 12885426204) (lf 125908377247941) (lf 125908377247941)) (node (lf 1990885) (lf 139652204838996) (lf 1990885) (lf 1990885))) (node (node (lf 113810124972175) (lf 3219847) (lf 6494019616045590200356) (lf 113810124972175)) (node (lf 59926672416805) (lf 9371720687753653223440) (lf 59926672416805) (lf 59926672416805)) (node (lf 114912724033677) (lf 756691607138664478) (lf 114912724033677) (lf 114912724033677)) (node (lf 15906726091) (lf 9371864823832450269238) (lf 15906726091) (lf 15906726091))) (node (node (lf 99516071190675) (lf 100066497314844) (lf 8707800059272789360708) (lf 99516071190675)) (node (lf 16443154611) (lf 927825091356753944) (lf 16443154611) (lf 16443154611)) (node (lf 1008921229187940496) (lf 1144001175227432990) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 974963) (lf 1144030862041382996) (lf 974963) (lf 974963)))) (node (node (node (lf 1597579) (lf 3375389) (lf 1044923083876270092) (lf 1597579)) (node (lf 88521357615247) (lf 900819991971561526) (lf 88521357615247) (lf 88521357615247)) (node (lf 34638576148511) (lf 7600977376260437671960) (lf 34638576148511) (lf 34638576148511)) (node (lf 1728715) (lf 105565196386356) (lf 1728715) (lf 1728715))) (node (node (lf 7379454317793297612932) (lf 3359055) (lf 101166076919844) (lf 7379454317793297612932)) (node (lf 57727649128487) (lf 7379382255796850196496) (lf 57727649128487) (lf 57727649128487)) (node (lf 1646665) (lf 837769590141796380) (lf 1646665) (lf 1646665)) (node (lf 7047258149) (lf 8264979113515059462196) (lf 7047258149) (lf 7047258149))) (node (node (lf 44533509398541) (lf 107212047613968) (lf 828759099599880230) (lf 44533509398541)) (node (lf 15906218125) (lf 7600869285471334072336) (lf 15906218125) (lf 15906218125)) (node (lf 100949364644900102929432590) (lf 123155906297886) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 130307497500845) (lf 7527172404258653405242) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 3691192343) (lf 13087522846) (lf 3691192343) (lf 3691192343)) (node (lf 11437512784544503578646) (lf 92369177608216) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 8117540287063797563540) (lf 810740300225347624) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 2056315) (lf 16376389792) (lf 2056315) (lf 2056315)))) (node (node (node (lf 13221568645) (lf 3211559) (lf 855785093665898508) (lf 13221568645)) (node (lf 123708011454617) (lf 927843788759089210) (lf 123708011454617) (lf 123708011454617)) (node (lf 1581121) (lf 10603446300) (lf 1581121) (lf 1581121)) (node (lf 8389369885) (lf 105565599039546) (lf 8389369885) (lf 8389369885))) (node (node (lf 7453250302387237781643) (lf 3391835) (lf 101166882226224) (lf 7453250302387237781643)) (node (lf 97318121808009) (lf 918813493921284112) (lf 97318121808009) (lf 97318121808009)) (node (lf 128107668906181) (lf 1144016568389681180) (lf 128107668906181) (lf 128107668906181)) (node (lf 7449927719) (lf 918833288352202804) (lf 7449927719) (lf 7449927719))) (node (node (lf 114908697043081) (lf 878296495538143256) (lf 936849889374634032) (lf 114908697043081)) (node (lf 105564995944616) (lf 7600896307069098344464) (lf 105564995944616) (lf 105564995944616)) (node (lf 53331750412365) (lf 7527091324072197799966) (lf 53331750412365) (lf 53331750412365)) (node (lf 139654017663182) (lf 954865383906115642) (lf 139654017663182) (lf 139654017663182))) (node (node (lf 1261056275853262868) (lf 927833893154439208) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 9076653869361651826838) (lf 98966247473176) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1777875) (lf 7527172394363048755240) (lf 1777875) (lf 1777875)) (node (lf 1711436586065690716) (lf 720654014831771656) (lf 1711436586065690716) (lf 1711436586065690716)))) (node (node (node (lf 13355786375) (lf 3522869) (lf 828759097989267470) (lf 13355786375)) (node (lf 29140078370853) (lf 1008913531800387648) (lf 29140078370853) (lf 29140078370853)) (node (lf 12953526433) (lf 900812289282998300) (lf 12953526433) (lf 12953526433)) (node (lf 1585320401457348696) (lf 113263120072776) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 112709673787525) (lf 3408241) (lf 130854233047150) (lf 112709673787525)) (node (lf 10994736873683535806474) (lf 9371657637358869921808) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 13893197963) (lf 113258019799068) (lf 13893197963) (lf 13893197963)) (node (lf 7047028777) (lf 8264979114614571089974) (lf 7047028777) (lf 7047028777))) (node (node (lf 12013756563) (lf 954870333587488792) (lf 8560226096787239862322) (lf 12013756563)) (node (lf 133603213631667) (lf 9371864802941729341456) (lf 133603213631667) (lf 133603213631667)) (node (lf 5436416017) (lf 9371810767442782191646) (lf 5436416017) (lf 5436416017)) (node (lf 1990771) (lf 927851482723237960) (lf 1990771) (lf 1990771))) (node (node (lf 119309428072601) (lf 12215148598) (lf 119309428072601) (lf 119309428072601)) (node (lf 1531963) (lf 8264952076524132401176) (lf 1531963) (lf 1531963)) (node (lf 5973385289) (lf 98967589650476) (lf 5973385289) (lf 5973385289)) (node (lf 2080992) (lf 8560027915313891016712) (lf 2080992) (lf 2080992))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3244301) (lf 1098992667415150600) (lf 77978150488493595035746308)) (node (lf 1279038238836817932) (lf 878304193998700596) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 105565599989932) (lf 7379562404179991855128) (lf 105565599989932) (lf 105565599989932)) (node (lf 680011) (lf 8264961094718503436332) (lf 680011) (lf 680011))) (node (node (lf 92918464454789) (lf 3293509) (lf 1098975076034150420) (lf 92918464454789)) (node (lf 100616656707719) (lf 1144037463741677664) (lf 100616656707719) (lf 100616656707719)) (node (lf 8412670172896167502018) (lf 14227767324) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1990887) (lf 6863008549512073887796) (lf 1990887) (lf 1990887))) (node (node (lf 7600770206283894702214) (lf 3441021) (lf 828759099465662500) (lf 7600770206283894702214)) (node (lf 11611234469) (lf 105562780467216) (lf 11611234469) (lf 11611234469)) (node (lf 130305886822541) (lf 7379472335485979164702) (lf 130305886822541) (lf 130305886822541)) (node (lf 16040943787) (lf 8265096208204882935862) (lf 16040943787) (lf 16040943787))) (node (node (lf 117108257235077) (lf 107215269134364) (lf 1099005866386718800) (lf 117108257235077)) (node (lf 12416622741) (lf 1143997876691763224) (lf 12416622741) (lf 12416622741)) (node (lf 1745107) (lf 102265856147496) (lf 1745107) (lf 1745107)) (node (lf 8523800631) (lf 1062926485121818636) (lf 8523800631) (lf 8523800631)))) (node (node (node (lf 1089541) (lf 3490077) (lf 6272631652368769122316) (lf 1089541)) (node (lf 8191210140627843104918) (lf 927841589735833654) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 106115691405495) (lf 9371864807339775852568) (lf 106115691405495) (lf 106115691405495)) (node (lf 1663131) (lf 123157382692916) (lf 1663131) (lf 1663131))) (node (node (lf 2885787659) (lf 3490127) (lf 1062939682751217700) (lf 2885787659)) (node (lf 57727112224777) (lf 8264825971336519286800) (lf 57727112224777) (lf 57727112224777)) (node (lf 57729259970569) (lf 927841584031383580) (lf 57729259970569) (lf 57729259970569)) (node (lf 15906709733) (lf 7527136372163099492404) (lf 15906709733) (lf 15906709733))) (node (node (lf 10035389090457605734408) (lf 837748699420712976) (lf 1062950678270148646) (lf 10035389090457605734408)) (node (lf 35737416605713) (lf 6863008529720864587792) (lf 35737416605713) (lf 35737416605713)) (node (lf 131405666967695) (lf 6862999530218191224862) (lf 131405666967695) (lf 131405666967695)) (node (lf 130307833036972) (lf 900822188377571386) (lf 130307833036972) (lf 130307833036972))) (node (node (lf 10671562903) (lf 878301993499017246) (lf 10671562903) (lf 10671562903)) (node (lf 101717107957927) (lf 7379454317788934766616) (lf 101717107957927) (lf 101717107957927)) (node (lf 729171) (lf 8264961092519480180776) (lf 729171) (lf 729171)) (node (lf 8389615675) (lf 950373882396278832) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 11074183301) (lf 3162411) (lf 134152767766540) (lf 11074183301)) (node (lf 1008911880453079192) (lf 102265521143866) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 175926223028272) (lf 864777994168942620) (lf 175926223028272) (lf 175926223028272)) (node (lf 123160135106764) (lf 116560715481146) (lf 123160135106764) (lf 123160135106764))) (node (node (lf 15944059559941) (lf 3408225) (lf 1044931881311469616) (lf 15944059559941)) (node (lf 128104447385737) (lf 1143993478645252112) (lf 128104447385737) (lf 128104447385737)) (node (lf 8560262142083443769540) (lf 954868679756480540) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 15638257831) (lf 9371873829932193398836) (lf 15638257831) (lf 15638257831))) (node (node (lf 114909770817673) (lf 13087473688) (lf 134152768061488) (lf 114909770817673)) (node (lf 864788446778294416) (lf 9371783738148436525072) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 5436465225) (lf 9371765731446508404766) (lf 5436465225) (lf 5436465225)) (node (lf 7449976881) (lf 7527172407557188288576) (lf 7449976881) (lf 7449976881))) (node (node (lf 88520954929301) (lf 11544059948) (lf 88520954929301) (lf 88520954929301)) (node (lf 101717107974297) (lf 109961363914776) (lf 101717107974297) (lf 101717107974297)) (node (lf 1777815) (lf 900812292772921384) (lf 1777815) (lf 1777815)) (node (lf 14093884496544902398014) (lf 7674512142180183867400) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 11208417415) (lf 3506487) (lf 8781587005880947834894) (lf 11208417415)) (node (lf 88255274378863047984037892) (lf 954873085252239432) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1630403) (lf 1008898681950502940) (lf 1630403) (lf 1630403)) (node (lf 15101304993) (lf 139651399532616) (lf 15101304993) (lf 15101304993))) (node (node (lf 918813498284261508) (lf 3506545) (lf 1044949473497514064) (lf 918813498284261508)) (node (lf 1053944578930204834) (lf 7084306408210998558736) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 59928820162629) (lf 1144030862041055260) (lf 59928820162629) (lf 59928820162629)) (node (lf 128108541542568) (lf 7527136373262611120182) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 46730922074131) (lf 1144021517937393688) (lf 936856486981271620) (lf 46730922074131)) (node (lf 8929043885775664726162) (lf 1008885489690476560) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 114912858316945) (lf 900806795214782494) (lf 114912858316945) (lf 114912858316945)) (node (lf 16443662515) (lf 1008916276016054344) (lf 16443662515) (lf 16443662515))) (node (node (lf 7969822186296669536392) (lf 13087752250) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 11585104751532957843482) (lf 7084369463003828371480) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 794713) (lf 109962706092076) (lf 794713) (lf 794713)) (node (lf 3162371) (lf 8560036922513145774088) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 1335429) (lf 3522833) (lf 7674512144379207122956) (lf 1335429)) (node (lf 10478164980977407000588) (lf 954862087988478004) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 12886376620) (lf 864774699660869656) (lf 12886376620) (lf 12886376620)) (node (lf 1007643) (lf 9371783753541599313964) (lf 1007643) (lf 1007643))) (node (node (lf 110512261111941) (lf 3424585) (lf 8560226080294565445652) (lf 110512261111941)) (node (lf 1035920284480454790) (lf 5829855753602429288464) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 8412670172895966150788) (lf 819754091852234780) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1925315) (lf 7822239241346715402292) (lf 1925315) (lf 1925315))) (node (node (lf 927828394254614662) (lf 3359103) (lf 855785095276511268) (lf 927828394254614662)) (node (lf 130303739125901) (lf 123154966773776) (lf 130303739125901) (lf 130303739125901)) (node (lf 8707800064226900869260) (lf 98966650126366) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1941613) (lf 9371954895824997842998) (lf 1941613) (lf 1941613))) (node (node (lf 954846693886673028) (lf 116559171977244) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 12148056213) (lf 7084261376612771282968) (lf 12148056213) (lf 12148056213)) (node (lf 1744981) (lf 11275305000) (lf 1744981) (lf 1744981)) (node (lf 17114783927) (lf 122607358967856) (lf 17114783927) (lf 17114783927)))) (node (node (node (lf 2483134469) (lf 3440927) (lf 8707601870102859120652) (lf 2483134469)) (node (lf 88521357598865) (lf 107214598537270) (lf 88521357598865) (lf 88521357598865)) (node (lf 140200686117047) (lf 8265096191712208519192) (lf 140200686117047) (lf 140200686117047)) (node (lf 6510321741) (lf 105565330604086) (lf 6510321741) (lf 6510321741))) (node (node (lf 10403029131) (lf 3424597) (lf 1062940782262845478) (lf 10403029131)) (node (lf 101716168335525) (lf 756683904920027152) (lf 101716168335525) (lf 101716168335525)) (node (lf 99135754527527676485877768) (lf 1144014369366392860) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 16443613413) (lf 7527172400960118521908) (lf 16443613413) (lf 16443613413))) (node (node (lf 88520417992841) (lf 864780748316999696) (lf 936849888971980842) (lf 88520417992841)) (node (lf 4362477609) (lf 7600878292670588829712) (lf 4362477609) (lf 4362477609)) (node (lf 131405532684431) (lf 7600869293167915466782) (lf 131405532684431) (lf 131405532684431)) (node (lf 7449960527) (lf 8265060181606887161914) (lf 7449960527) (lf 7449960527))) (node (node (lf 12282159251) (lf 954849988058832926) (lf 12282159251) (lf 12282159251)) (node (lf 135802102669479) (lf 9371702677753190219800) (lf 135802102669479) (lf 135802102669479)) (node (lf 729111) (lf 7379535391378320605224) (lf 729111) (lf 729111)) (node (lf 17114816699) (lf 1062963868517163088) (lf 17114816699) (lf 17114816699)))) (node (node (node (lf 1105927) (lf 3326251) (lf 8707908114877520871436) (lf 1105927)) (node (lf 319523) (lf 900825483422728227) (lf 319523) (lf 319523)) (node (lf 12953575609) (lf 954849988058529820) (lf 12953575609) (lf 12953575609)) (node (lf 778271) (lf 109964048269376) (lf 778271) (lf 778271))) (node (node (lf 42334217805837) (lf 3514795) (lf 101167016443954) (lf 42334217805837)) (node (lf 6789194545579406164104) (lf 6715326490739862650896) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 8560262142083443769480) (lf 954873077803057180) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 15503777959) (lf 1008905280899776564) (lf 15503777959) (lf 15503777959))) (node (node (lf 7674638247921714299016) (lf 878301993096364056) (lf 8707800048277673082928) (lf 7674638247921714299016)) (node (lf 92484965266054652776169490) (lf 7527172381168909221904) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 5436465169) (lf 8264979101420431556638) (lf 5436465169) (lf 5436465169)) (node (lf 7315726385) (lf 918839885421969472) (lf 7315726385) (lf 7315726385))) (node (node (lf 101715631349911) (lf 878304193461829676) (lf 101715631349911) (lf 101715631349911)) (node (lf 106115288703145) (lf 123155503644696) (lf 106115288703145) (lf 106115288703145)) (node (lf 2023647) (lf 7822347321140702724136) (lf 2023647) (lf 2023647)) (node (lf 17114816759) (lf 792721504474628104) (lf 17114816759) (lf 17114816759)))) (node (node (node (lf 22541666230281) (lf 3440955) (lf 101165808386068) (lf 22541666230281)) (node (lf 99517145063557) (lf 954875284275494988) (lf 99517145063557) (lf 99517145063557)) (node (lf 55531042054213) (lf 819749693805658140) (lf 55531042054213) (lf 55531042054213)) (node (lf 8302034753247350751392) (lf 13691224140) (lf 8302034753247350751392) (lf 8302034753247350751392))) (node (node (lf 1171471) (lf 3375481) (lf 1071984265401319528) (lf 1171471)) (node (lf 1417261) (lf 94567664025616) (lf 1417261) (lf 1417261)) (node (lf 100344237589254090412032012) (lf 6641584558137745408030) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1925227) (lf 7822320307239519846454) (lf 1925227) (lf 1925227))) (node (node (lf 29139004497941) (lf 92369915805724) (lf 134154378739792) (lf 29139004497941)) (node (lf 29140480991253) (lf 774702701744455704) (lf 29140480991253) (lf 29140480991253)) (node (lf 123709085556937) (lf 918821193724297246) (lf 123709085556937) (lf 123709085556937)) (node (lf 134706483601589) (lf 954875279510765644) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 2080612379) (lf 13691805772) (lf 2080612379) (lf 2080612379)) (node (lf 12550824107) (lf 7822239225953552613400) (lf 12550824107) (lf 12550824107)) (node (lf 729113) (lf 123156845821996) (lf 729113) (lf 729113)) (node (lf 3252619) (lf 8560081958509419560968) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 1335431) (lf 3424537) (lf 792721504743063564) (lf 1335431)) (node (lf 10551960982613777399830) (lf 107214464319540) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 69823350956091) (lf 7822320290746845429784) (lf 69823350956091) (lf 69823350956091)) (node (lf 1810635) (lf 7822347323339725979692) (lf 1810635) (lf 1810635))) (node (node (lf 110512261243017) (lf 3391821) (lf 1099008061383475220) (lf 110512261243017)) (node (lf 26940786663461) (lf 6641512492847125954576) (lf 26940786663461) (lf 26940786663461)) (node (lf 15503794375) (lf 918833285130780700) (lf 15503794375) (lf 15503794375)) (node (lf 8929278100447367282850) (lf 7084387492795500675124) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 44531361898509) (lf 3473791) (lf 134152767963172) (lf 44531361898509)) (node (lf 130304007577741) (lf 6862999522521609830416) (lf 130304007577741) (lf 130304007577741)) (node (lf 1695823) (lf 109961766567966) (lf 1695823) (lf 1695823)) (node (lf 8389500973) (lf 7600923351756606799930) (lf 8389500973) (lf 8389500973))) (node (node (lf 1237015) (lf 13087244316) (lf 1237015) (lf 1237015)) (node (lf 9002839869819446395028) (lf 7822131139562495524888) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 134704738771141) (lf 7527082322370501181480) (lf 134704738771141) (lf 134704738771141)) (node (lf 25233899624) (lf 114359947386960) (lf 25233899624) (lf 25233899624)))) (node (node (node (lf 4630814725) (lf 3178789) (lf 828759097855049740) (lf 4630814725)) (node (lf 123705863954577) (lf 878307492936286266) (lf 123705863954577) (lf 123705863954577)) (node (lf 140200551866527) (lf 9371954879332323426328) (lf 140200551866527) (lf 140200551866527)) (node (lf 8389369941) (lf 116560447045686) (lf 8389369941) (lf 8389369941))) (node (node (lf 11476787339) (lf 3359063) (lf 1044928582776586282) (lf 11476787339)) (node (lf 101716168335497) (lf 819734300642738192) (lf 101716168335497) (lf 101716168335497)) (node (lf 110514274869385) (lf 927843783054671900) (lf 110514274869385) (lf 110514274869385)) (node (lf 16443547813) (lf 900818889842688052) (lf 16443547813) (lf 16443547813))) (node (node (lf 114909770817679) (lf 1008913528579162128) (lf 1099008062859870250) (lf 114909770817679)) (node (lf 97318390276241) (lf 9371765723749927010320) (lf 97318390276241) (lf 97318390276241)) (node (lf 8781650092566125265038) (lf 9371756724247253647390) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 140203773452495) (lf 8265069188806141919290) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 6715326495144419672198) (lf 11275624488) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 7010591510958326464662) (lf 7379472332187444281368) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 974919) (lf 7379562412976084877352) (lf 974919) (lf 974919)) (node (lf 1711436586065690716) (lf 1062977069569114216) (lf 1711436586065690716) (lf 1711436586065690716)))) (node (node (node (lf 4764852231) (lf 3277107) (lf 101165808336910) (lf 4764852231)) (node (lf 1368227) (lf 918839882200645667) (lf 1368227) (lf 1368227)) (node (lf 1581241) (lf 11274616860) (lf 1581241) (lf 1581241)) (node (lf 1826975) (lf 123158187999296) (lf 1826975) (lf 1826975))) (node (node (lf 95117487743115) (lf 3309923) (lf 107764488863812) (lf 95117487743115)) (node (lf 8560118009301034107016) (lf 7526983229984559317008) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 13893214411) (lf 954875276826345500) (lf 13893214411) (lf 13893214411)) (node (lf 7047258185) (lf 7379535399074901999670) (lf 7047258185) (lf 7047258185))) (node (node (lf 3422724115) (lf 864774695835664408) (lf 1099008063262523440) (lf 3422724115)) (node (lf 100617462112403) (lf 7600977371862391160848) (lf 100617462112403) (lf 100617462112403)) (node (lf 53331750395921) (lf 7527136360068471586846) (lf 53331750395921) (lf 53331750395921)) (node (lf 1657385143260479536) (lf 7600977402648716738632) (lf 1657385143260479536) (lf 1657385143260479536))) (node (node (lf 119307280490633) (lf 107213927448620) (lf 119307280490633) (lf 119307280490633)) (node (lf 864792845495992488) (lf 7379508360984463310872) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 2023575) (lf 954855488301465640) (lf 2023575) (lf 2023575)) (node (lf 17114783935) (lf 6125057697579801018376) (lf 17114783935) (lf 17114783935)))) (node (node (node (lf 79791760605864921497911300) (lf 3408193) (lf 6272631656766815633428) (lf 79791760605864921497911300)) (node (lf 8412490009117514285188) (lf 1144026468625399884) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 125907840344261) (lf 1144008871808172060) (lf 125907840344261) (lf 125907840344261)) (node (lf 942187) (lf 13825441870) (lf 942187) (lf 942187))) (node (node (lf 87420906365067) (lf 3473785) (lf 134156391809134) (lf 87420906365067)) (node (lf 24741897609229) (lf 7379472327789397770256) (lf 24741897609229) (lf 24741897609229)) (node (lf 114912724082829) (lf 7379454321087469649950) (lf 114912724082829) (lf 114912724082829)) (node (lf 8255266859) (lf 7600977392753112088630) (lf 8255266859) (lf 8255266859))) (node (node (lf 29139004465157) (lf 98959536447516) (lf 1071986466035187820) (lf 29139004465157)) (node (lf 101716973740181) (lf 837753097467166744) (lf 101716973740181) (lf 101716973740181)) (node (lf 1008921229322191048) (lf 954849990743326750) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 134706416484532) (lf 9371900865823608832078) (lf 134706416484532) (lf 134706416484532))) (node (node (lf 3959676955) (lf 15033720928) (lf 3959676955) (lf 3959676955)) (node (lf 16845856939) (lf 7084387477402337886232) (lf 16845856939) (lf 16845856939)) (node (lf 15101272265) (lf 7527082324569524437036) (lf 15101272265) (lf 15101272265)) (node (lf 3326211) (lf 1044936277747367944) (lf 3326211) (lf 3326211)))))) (node (node (node (node (node (lf 90117) (lf 3227913) (lf 8560226073697495678984) (lf 90117)) (node (lf 12550627467) (lf 17047249022) (lf 12550627467) (lf 12550627467)) (node (lf 12953542829) (lf 8264979098121896673304) (lf 12953542829) (lf 12953542829)) (node (lf 761931) (lf 7379517379178834346028) (lf 761931) (lf 761931))) (node (node (lf 110511187370119) (lf 3547567) (lf 8707628896098669903892) (lf 110511187370119)) (node (lf 10847144912192706764834) (lf 116561319788628) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 117111747289221) (lf 13422362652) (lf 117111747289221) (lf 117111747289221)) (node (lf 1876163) (lf 15033401440) (lf 1876163) (lf 1876163))) (node (node (lf 113810124955787) (lf 3375485) (lf 828755800930730020) (lf 113810124955787)) (node (lf 59926672416781) (lf 98965710602256) (lf 59926672416781) (lf 59926672416781)) (node (lf 130306960662733) (lf 9371702681051725103134) (lf 130306960662733) (lf 130306960662733)) (node (lf 15906726059) (lf 7822347328837284118582) (lf 15906726059) (lf 15906726059))) (node (node (lf 117108257235091) (lf 107214597963804) (lf 1098992671441682500) (lf 117108257235091)) (node (lf 134702322573477) (lf 954846689523630104) (lf 134702322573477) (lf 134702322573477)) (node (lf 696403) (lf 94569274638376) (lf 696403) (lf 696403)) (node (lf 1040503) (lf 1144037459111149664) (lf 1040503) (lf 1040503)))) (node (node (node (lf 1335443) (lf 3391773) (lf 1062937482385784844) (lf 1335443)) (node (lf 105014166282383) (lf 900819985864613942) (lf 105014166282383) (lf 105014166282383)) (node (lf 69823216705591) (lf 7822338305145354944536) (lf 69823216705591) (lf 69823216705591)) (node (lf 2056403) (lf 109963242962996) (lf 2056403) (lf 2056403))) (node (node (lf 7379454317793767399558) (lf 3408207) (lf 882795697656070180) (lf 7379454317793767399558)) (node (lf 57727112241161) (lf 7526956208386795044880) (lf 57727112241161) (lf 57727112241161)) (node (lf 40136939708425) (lf 864791188308672540) (lf 40136939708425) (lf 40136939708425)) (node (lf 7315693637) (lf 837768495059386420) (lf 7315693637) (lf 7315693637))) (node (node (lf 44533509398537) (lf 13087408144) (lf 8560081975002093977638) (lf 44533509398537)) (node (lf 8707655931444491223180) (lf 8264952072126085890064) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 100949364644899552838074382) (lf 10604216350) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 130307833233612) (lf 7600959380553625829434) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 2080563207) (lf 819741997224189982) (lf 2080563207) (lf 2080563207)) (node (lf 11437512780695877238806) (lf 6641584554839210524696) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 9003002018649834406036) (lf 6863008542915004121128) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 8523849851) (lf 134154579902500) (lf 8523849851) (lf 8523849851)))) (node (node (node (lf 10000375941) (lf 3260711) (lf 936849886958714892) (lf 10000375941)) (node (lf 123708011454609) (lf 954870335869190202) (lf 123708011454609) (lf 123708011454609)) (node (lf 175926223028272) (lf 810734797835190300) (lf 175926223028272) (lf 175926223028272)) (node (lf 15101305045) (lf 109963645616186) (lf 15101305045) (lf 15101305045))) (node (node (lf 1155085) (lf 3490139) (lf 855780696961564720) (lf 1155085)) (node (lf 128104984289445) (lf 927820693310242832) (lf 128104984289445) (lf 128104984289445)) (node (lf 128106595131529) (lf 900825483422728220) (lf 128106595131529) (lf 128106595131529)) (node (lf 16040927463) (lf 9371864822732938641460) (lf 16040927463) (lf 16040927463))) (node (node (lf 97317584773261) (lf 10200834072) (lf 1044936280431722544) (lf 97317584773261)) (node (lf 97318323159184) (lf 7822257235954015617040) (lf 97318323159184) (lf 97318323159184)) (node (lf 5436465229) (lf 7600878300367170224158) (lf 5436465229) (lf 5436465229)) (node (lf 139654017630414) (lf 1008908579434659898) (lf 139654017630414) (lf 139654017630414))) (node (node (lf 10330573011789929414664) (lf 1008898686447255592) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 9076653868811560468630) (lf 100065759117336) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1827033) (lf 7600959370658021179432) (lf 1827033) (lf 1827033)) (node (lf 208915598770268) (lf 7674485120582419595272) (lf 208915598770268) (lf 208915598770268)))) (node (node (node (lf 10134610055) (lf 3359031) (lf 1062950676659535886) (lf 10134610055)) (node (lf 55528894308389) (lf 105564056027200) (lf 55528894308389) (lf 55528894308389)) (node (lf 12953460897) (lf 918826688060915740) (lf 12953460897) (lf 12953460897)) (node (lf 1585320401457348688) (lf 116561655005256) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 112711552868493) (lf 3441009) (lf 16376070304) (lf 112711552868493)) (node (lf 90068884532266470469812234) (lf 92368640737296) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 8634004080183119200394) (lf 1144027563506122780) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 128108608430249) (lf 837769594571014198) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 7748434236364146507923) (lf 1008913529116033048) (lf 936853188446388286) (lf 7748434236364146507923)) (node (lf 133602945163411) (lf 927820696397660176) (lf 133602945163411) (lf 133602945163411)) (node (lf 6510223377) (lf 7527172388865490616350) (lf 6510223377) (lf 6510223377)) (node (lf 13651140118578511626290) (lf 8265096218100487585864) (lf 13651140118578511626290) (lf 13651140118578511626290))) (node (node (lf 6789122479188201341064) (lf 13087719478) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 34638576115755) (lf 810731504132325400) (lf 34638576115755) (lf 34638576115755)) (node (lf 729173) (lf 100067101294636) (lf 729173) (lf 729173)) (node (lf 2080960) (lf 6494001586253917896712) (lf 2080960) (lf 2080960))))) (node (node (node (node (lf 1106053) (lf 3375377) (lf 8707908112678497615880) (lf 1106053)) (node (lf 10478164980977407000588) (lf 864790088797028387) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 12886425780) (lf 7527136356769936703512) (lf 12886425780) (lf 12886425780)) (node (lf 1007699) (lf 9371765739143089799212) (lf 1007699) (lf 1007699))) (node (node (lf 110510650499205) (lf 3342661) (lf 936849887495585812) (lf 110510650499205)) (node (lf 127005875314855) (lf 139648916504700) (lf 127005875314855) (lf 127005875314855)) (node (lf 7822338331541218279556) (lf 15033171996) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1892547) (lf 7379517383576880857140) (lf 1892547) (lf 1892547))) (node (node (lf 927820697673220230) (lf 3473789) (lf 8560081973902582349860) (lf 927820697673220230)) (node (lf 130303739125925) (lf 109960827043856) (lf 130303739125925) (lf 130303739125925)) (node (lf 130306960629901) (lf 7527046288075924013086) (lf 130306960629901) (lf 130306960629901)) (node (lf 16846250155) (lf 954863184882860086) (lf 16846250155) (lf 16846250155))) (node (node (lf 117110136316053) (lf 109962102112284) (lf 1099008065410007120) (lf 117110136316053)) (node (lf 16443187381) (lf 86871619387416) (lf 16443187381) (lf 16443187381)) (node (lf 1728707) (lf 105564391079976) (lf 1728707) (lf 1728707)) (node (lf 17114783987) (lf 1062965519932293132) (lf 17114783987) (lf 17114783987)))) (node (node (node (lf 872488965) (lf 3522845) (lf 6493992581253686394892) (lf 872488965)) (node (lf 8191210140627843104910) (lf 954870335600754742) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 106115691405471) (lf 7822347312344609701912) (lf 106115691405471) (lf 106115691405471)) (node (lf 2056347) (lf 12080611380) (lf 2056347) (lf 2056347))) (node (node (lf 5033271307) (lf 3539279) (lf 134151425753124) (lf 5033271307)) (node (lf 57727649128457) (lf 684626316519211024) (lf 57727649128457) (lf 57727649128457)) (node (lf 99135754527527676485877828) (lf 954863182198259740) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16443580645) (lf 7600923348458071916596) (lf 16443580645) (lf 16443580645))) (node (node (lf 79724190736521) (lf 837759150552727568) (lf 828759099868315690) (lf 79724190736521)) (node (lf 4362477613) (lf 7084369458605781860368) (lf 4362477613) (lf 4362477613)) (node (lf 131405532717255) (lf 7084360459103108497438) (lf 131405532717255) (lf 131405532717255)) (node (lf 1067481769849749676) (lf 9371846811632964010042) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 10268893319) (lf 837759151492251678) (lf 10268893319) (lf 10268893319)) (node (lf 135802102669491) (lf 7600815246673852039192) (lf 135802102669491) (lf 135802102669491)) (node (lf 778329) (lf 819747499480105000) (lf 778329) (lf 778329)) (node (lf 8523833403) (lf 1062965522348212272) (lf 8523833403) (lf 8523833403)))) (node (node (node (lf 13221666949) (lf 3195179) (lf 8560226075896518934540) (lf 13221666949)) (node (lf 1008911880453079184) (lf 107214866972730) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 21475369008) (lf 900806791724777500) (lf 21475369008) (lf 21475369008)) (node (lf 794719) (lf 123157785346106) (lf 794719) (lf 794719))) (node (node (lf 24740957921293) (lf 3440993) (lf 1062946279820984368) (lf 24740957921293)) (node (lf 101716705222793) (lf 6198817656675055681552) (lf 101716705222793) (lf 101716705222793)) (node (lf 7969930299079227113608) (lf 105561438289948) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16040911047) (lf 8265096207105371308084) (lf 16040911047) (lf 16040911047))) (node (node (lf 114910844559497) (lf 810731499300347928) (lf 8560145030894435418160) (lf 114910844559497)) (node (lf 1466419) (lf 7379562399781945344016) (lf 1466419) (lf 1466419)) (node (lf 44535523123217) (lf 7084387480700872769566) (lf 44535523123217) (lf 44535523123217)) (node (lf 7449944145) (lf 7600959383852160712768) (lf 7449944145) (lf 7449944145))) (node (node (lf 84122774184073) (lf 11543273516) (lf 84122774184073) (lf 84122774184073)) (node (lf 106115288719529) (lf 112160387203096) (lf 106115288719529) (lf 106115288719529)) (node (lf 1728711) (lf 9371846801737359360040) (lf 1728711) (lf 1728711)) (node (lf 14093884496544365527102) (lf 1098959682065825800) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 13356032135) (lf 3522871) (lf 1098992667817803790) (lf 13356032135)) (node (lf 88255274414894044026257412) (lf 1008916280780783688) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1663171) (lf 92367298560028) (lf 1663171) (lf 1663171)) (node (lf 15101272273) (lf 113263388508236) (lf 15101272273) (lf 15101272273))) (node (node (lf 918828891648401546) (lf 3539313) (lf 1062963872007028816) (lf 918828891648401546)) (node (lf 1053936882281627786) (lf 8264898028930557345808) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 59928820162573) (lf 123153624596508) (lf 59928820162573) (lf 59928820162573)) (node (lf 1049465172316979368) (lf 864791192335286326) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 29139004465171) (lf 89620801110044) (lf 1062957276547874884) (lf 29139004465171)) (node (lf 8929061900174174208146) (lf 1143993478646038544) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 123709085573321) (lf 9371846796239801221150) (lf 123709085573321) (lf 123709085573321)) (node (lf 16577880243) (lf 1144024264971616328) (lf 16577880243) (lf 16577880243))) (node (node (lf 7969822190145161576584) (lf 12886237248) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 11585104749883086422042) (lf 7379517368183718068248) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 6510288921) (lf 112161729380396) (lf 6510288921) (lf 6510288921)) (node (lf 3187075) (lf 7674611221371986198536) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1597573) (lf 3277077) (lf 738678309214519308) (lf 1597573)) (node (lf 1279072873654419468) (lf 954870335466537012) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 1564735) (lf 9371810764144247308312) (lf 1564735) (lf 1564735)) (node (lf 104576584825608356753915930) (lf 7527172396562072010796) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 92919001391241) (lf 3457353) (lf 8781587009179482718228) (lf 92919001391241)) (node (lf 8486322021408760414342) (lf 6198790635077291409424) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1630279) (lf 837768490630152220) (lf 1630279) (lf 1630279)) (node (lf 1925283) (lf 8264961099116549947444) (lf 1925283) (lf 1925283))) (node (node (lf 1187857) (lf 3383707) (lf 936849888569327652) (lf 1187857)) (node (lf 11879686309) (lf 9664692240) (lf 11879686309) (lf 11879686309)) (node (lf 8707854109071898132620) (lf 100066161770526) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 8389501035) (lf 1144014369366966326) (lf 8389501035) (lf 8389501035))) (node (node (lf 954862087250813074) (lf 116561319460892) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 16443154597) (lf 7379409281792660979736) (lf 16443154597) (lf 16443154597)) (node (lf 12544200349672429731908) (lf 6862999535715749363752) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 16577781943) (lf 12349341779) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 4630618117) (lf 3473695) (lf 6494019602851450667020) (lf 4630618117)) (node (lf 106113677910169) (lf 1144014371850010678) (lf 106113677910169) (lf 106113677910169)) (node (lf 140200686117023) (lf 954846692208443416) (lf 140200686117023) (lf 140200686117023)) (node (lf 8389402717) (lf 109963377180726) (lf 8389402717) (lf 8389402717))) (node (node (lf 11476770955) (lf 3473749) (lf 792727003643379754) (lf 11476770955)) (node (lf 92919941079177) (lf 774698303697944592) (lf 92919941079177) (lf 92919941079177)) (node (lf 99135754527527676485861384) (lf 864793387331960860) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 15906676933) (lf 7600959377255090946100) (lf 15906676933) (lf 15906676933))) (node (node (lf 97316511015049) (lf 878307490117713936) (lf 1044936280029069354) (lf 97316511015049)) (node (lf 3288670225) (lf 7822239221555506102288) (lf 3288670225) (lf 3288670225)) (node (lf 8781650092566125297862) (lf 7822230222052832739358) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 7449927759) (lf 918836586887086138) (lf 7449927759) (lf 7449927759))) (node (node (lf 10671546503) (lf 1008893184392323102) (lf 10671546503) (lf 10671546503)) (node (lf 105015642841255) (lf 94568200896536) (lf 105015642841255) (lf 105015642841255)) (node (lf 680007) (lf 8264979106917989695528) (lf 680007) (lf 680007)) (node (lf 16846315707) (lf 1062965524495695952) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 1006706695) (lf 3162419) (lf 1099008060846604300) (lf 1006706695)) (node (lf 352291) (lf 900825489529700416) (lf 352291) (lf 352291)) (node (lf 106115691323553) (lf 1008893184392282140) (lf 106115691323553) (lf 106115691323553)) (node (lf 1843423) (lf 112163071557696) (lf 1843423) (lf 1843423))) (node (node (lf 80999653353768227677749252) (lf 3539297) (lf 1062947379332612146) (lf 80999653353768227677749252)) (node (lf 8560118009301034123428) (lf 6862900443329807499280) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 8560262142083443753096) (lf 109959484866588) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 1908841) (lf 9371954894725486215220) (lf 1908841) (lf 1908841))) (node (node (lf 7674638256168252850316) (lf 878304192119652376) (lf 1098992670099505200) (lf 7674638256168252850316)) (node (lf 92487031319405306755432466) (lf 7600959357463881646096) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 53331750395977) (lf 837756400431480862) (lf 53331750395977) (lf 53331750395977)) (node (lf 7315529777) (lf 927847084676726848) (lf 7315529777) (lf 7315529777))) (node (node (lf 88520954912905) (lf 918841537910636588) (lf 88520954912905) (lf 88520954912905)) (node (lf 106115288703129) (lf 10201563160) (lf 106115288703129) (lf 106115288703129)) (node (lf 1826967) (lf 927833890537193512) (lf 1826967) (lf 1826967)) (node (lf 17114816751) (lf 101165808287752) (lf 17114816751) (lf 17114816751)))) (node (node (node (lf 40133852274697) (lf 3522875) (lf 1062937482922655764) (lf 40133852274697)) (node (lf 125905424130181) (lf 1008918479804039244) (lf 125905424130181) (lf 125905424130181)) (node (lf 97926681079912863791333380) (lf 900814488306286620) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 876645) (lf 139651667968076) (lf 876645) (lf 876645))) (node (node (lf 43432789811215) (lf 3408249) (lf 134155989155944) (lf 43432789811215)) (node (lf 26941055131685) (lf 6641602564839673528336) (lf 26941055131685) (lf 26941055131685)) (node (lf 100344827939109294114947084) (lf 6715371534432717832222) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7315742795) (lf 8265042165009354391606) (lf 7315742795) (lf 7315742795))) (node (node (lf 46731190542357) (lf 286748) (lf 1062977067757174888) (lf 46731190542357)) (node (lf 169328347856916) (lf 10200776728) (lf 169328347856916) (lf 169328347856916)) (node (lf 114912724066449) (lf 7822347315643144585246) (lf 114912724066449) (lf 114912724066449)) (node (lf 134705544077493) (lf 1008918475039309900) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 3959660571) (lf 13826023502) (lf 3959660571) (lf 3959660571)) (node (lf 12550824091) (lf 8264961083723387158552) (lf 12550824091) (lf 12550824091)) (node (lf 15101272277) (lf 11543740460) (lf 15101272277) (lf 15101272277)) (node (lf 3260675) (lf 8707655911099364409352) (lf 3260675) (lf 3260675))))) (node (node (node (node (lf 1597575) (lf 3473689) (lf 101165808320524) (lf 1597575)) (node (lf 10551960982613777399822) (lf 837769597188259894) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 35738356211743) (lf 8265042148516679974936) (lf 35738356211743) (lf 35738356211743)) (node (lf 2056413) (lf 9371900847131911159852) (lf 2056413) (lf 2056413))) (node (node (lf 6198790635083801870468) (lf 3440973) (lf 747687708834709540) (lf 6198790635083801870468)) (node (lf 22542605918217) (lf 6715299469142098378768) (lf 22542605918217) (lf 22542605918217)) (node (lf 13490512007) (lf 1008905279020367900) (lf 13490512007) (lf 13490512007)) (node (lf 1876069) (lf 7379535397975390371892) (lf 1876069) (lf 1876069))) (node (node (lf 26939175854089) (lf 3506559) (lf 8560226089090658467876) (lf 26939175854089)) (node (lf 11611185293) (lf 7084360451406527102992) (lf 11611185293) (lf 11611185293)) (node (lf 100949364644900102929465414) (lf 112160789856286) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 7315497005) (lf 7822284280641524072506) (lf 7315497005) (lf 7315497005))) (node (node (lf 1677910035) (lf 139648916504604) (lf 1677910035) (lf 1677910035)) (node (lf 1499191) (lf 8264852997332330070040) (lf 1499191) (lf 1499191)) (node (lf 121510330671253) (lf 7600869298665473605672) (lf 121510330671253) (lf 121510330671253)) (node (lf 25233899608) (lf 129757338665068) (lf 25233899608) (lf 25233899608)))) (node (node (node (lf 9463472261) (lf 3227941) (lf 8560081960708442816524) (lf 9463472261)) (node (lf 123708011454623) (lf 900822190994817082) (lf 123708011454623) (lf 123708011454623)) (node (lf 140200551833759) (lf 1143997876692549656) (lf 140200551833759) (lf 140200551833759)) (node (lf 6241820701) (lf 123157516910646) (lf 6241820701) (lf 6241820701))) (node (node (lf 13624270987) (lf 3424599) (lf 1062942981286101034) (lf 13624270987)) (node (lf 128105521160359) (lf 837748699420655632) (lf 128105521160359) (lf 128105521160359)) (node (lf 114912455614601) (lf 954865381221548060) (lf 114912455614601) (lf 114912455614601)) (node (lf 15369543845) (lf 9371846808334429126708) (lf 15369543845) (lf 15369543845))) (node (node (lf 114910844559503) (lf 107212048400400) (lf 828760199782613040) (lf 114910844559503)) (node (lf 106114751766673) (lf 7084387473004291375120) (lf 106114751766673) (lf 106114751766673)) (node (lf 8781650092016033906830) (lf 6863008537417445982238) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1144045712696983758) (lf 927843786141843514) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 1253401) (lf 13087604776) (lf 1253401) (lf 1253401)) (node (lf 9076653869361651925158) (lf 7527046284777389129752) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 581655) (lf 7527136365566029725736) (lf 581655) (lf 581655)) (node (lf 208915598884972) (lf 1071986467847127148) (lf 208915598884972) (lf 208915598884972)))) (node (node (node (lf 9597689991) (lf 3391797) (lf 1044923084010487822) (lf 9597689991)) (node (lf 1400995) (lf 918839882200670272) (lf 1400995) (lf 1400995)) (node (lf 1581233) (lf 819747494782369820) (lf 1581233) (lf 1581233)) (node (lf 1843297) (lf 12885917760) (lf 1843297) (lf 1843297))) (node (node (lf 112709673787531) (lf 3342691) (lf 114361558630480) (lf 112709673787531)) (node (lf 1400875) (lf 7600770206279531741200) (lf 1400875) (lf 1400875)) (node (lf 15772262603) (lf 112158508154908) (lf 15772262603) (lf 15772262603)) (node (lf 860233) (lf 7527109351664846848054) (lf 860233) (lf 860233))) (node (node (lf 10134659219) (lf 878307490654584856) (lf 936849889508851762) (lf 10134659219)) (node (lf 133602945179827) (lf 7822338300747308433424) (lf 133602945179827) (lf 133602945179827)) (node (lf 5436448785) (lf 7600923336363444011038) (lf 5436448785) (lf 5436448785)) (node (lf 1657385143260282928) (lf 918844283468480584) (lf 1657385143260282928) (lf 1657385143260282928))) (node (node (lf 119309428007061) (lf 12080021539) (lf 119309428007061) (lf 119309428007061)) (node (lf 864792845495992472) (lf 7527082313574408159256) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 9076798002143725928598) (lf 9371900844932887904296) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 17114718399) (lf 6493992579054663139336) (lf 17114718399) (lf 17114718399)))) (node (node (node (lf 84122371432583) (lf 3440961) (lf 6493992585651732906004) (lf 84122371432583)) (node (lf 8412526037914533249156) (lf 954876381639639118) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 112713432342661) (lf 12080021532) (lf 112713432342661) (lf 112713432342661)) (node (lf 106994141370981130044981282) (lf 139651802185806) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 113809185431691) (lf 3506553) (lf 6494001601647080685604) (lf 113809185431691)) (node (lf 59926403964965) (lf 7527046280379342618640) (lf 59926403964965) (lf 59926403964965)) (node (lf 112713566560397) (lf 7527028273677414498334) (lf 112713566560397) (lf 112713566560397)) (node (lf 7181262891) (lf 7822338321638029361206) (lf 7181262891) (lf 7181262891))) (node (node (lf 46731190509573) (lf 98966985670684) (lf 134156257788012) (lf 46731190509573)) (node (lf 134702591025331) (lf 864774695634042904) (lf 134702591025331) (lf 134702591025331)) (node (lf 941365585509941392) (lf 9371900839435329765406) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 1103514964915290292) (lf 1144027563506499662) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 10671579283) (lf 15033983072) (lf 10671579283) (lf 10671579283)) (node (lf 105015911211163) (lf 7379535382582227583000) (lf 105015911211163) (lf 105015911211163)) (node (lf 15101272217) (lf 7600869300864496861228) (lf 15101272217) (lf 15101272217)) (node (lf 3350935) (lf 1062950676256882696) (lf 3350935) (lf 3350935)))))) (node (node (node (node (node (lf 90119) (lf 3326217) (lf 8707800026287440527368) (lf 90119)) (node (lf 837756402512576650) (lf 878301994975412276) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 12550840493) (lf 837753101896597528) (lf 12550840493) (lf 12550840493)) (node (lf 1007709) (lf 7527091331768779194412) (lf 1007709) (lf 1007709))) (node (node (lf 110512261111943) (lf 3178821) (lf 828759098391920660) (lf 110512261111943)) (node (lf 10847144904496058220550) (lf 1144030866671910996) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 125907840311429) (lf 13690830876) (lf 125907840311429) (lf 125907840311429)) (node (lf 1876131) (lf 139653010145376) (lf 1876131) (lf 1876131))) (node (node (lf 113810124955783) (lf 3391869) (lf 8707628904894762926116) (lf 113810124955783)) (node (lf 59926403915789) (lf 100065222246416) (lf 59926403915789) (lf 59926403915789)) (node (lf 121510062301325) (lf 94568603549726) (lf 121510062301325) (lf 121510062301325)) (node (lf 16846282987) (lf 927841587118587958) (lf 16846282987) (lf 16846282987))) (node (node (lf 117110136283283) (lf 107214866432028) (lf 8707908145663846449220) (lf 117110136283283)) (node (lf 134702322573461) (lf 1008889885857382424) (lf 134702322573461) (lf 134702322573461)) (node (lf 942163) (lf 98967321215016) (lf 942163) (lf 942163)) (node (lf 974951) (lf 950373879711924232) (lf 974951) (lf 974951)))) (node (node (node (lf 1597587) (lf 3440925) (lf 1071944681640542220) (lf 1597587)) (node (lf 105014032031887) (lf 900827140072210486) (lf 105014032031887) (lf 105014032031887)) (node (lf 69823216705567) (lf 8265060162915189489688) (lf 69823216705567) (lf 69823216705567)) (node (lf 1728667) (lf 112162266251316) (lf 1728667) (lf 1728667))) (node (node (lf 7379454317793767399556) (lf 3440975) (lf 936838893184614436) (lf 7379454317793767399556)) (node (lf 26940786647049) (lf 7600743184681767469072) (lf 26940786647049) (lf 26940786647049)) (node (lf 57729796874309) (lf 900819985864507420) (lf 57729796874309) (lf 57729796874309)) (node (lf 7315693605) (lf 9371783757939645825076) (lf 7315693605) (lf 7315693605))) (node (node (lf 10035389090457605750796) (lf 878300893047848976) (lf 8707655927592038826022) (lf 10035389090457605750796)) (node (lf 1450033) (lf 810727106085814288) (lf 1450033) (lf 1450033)) (node (lf 131405666967751) (lf 139648580960286) (lf 131405666967751) (lf 131405666967751)) (node (lf 130307833233580) (lf 7822320309438543102010) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 3691241495) (lf 819744752982736926) (lf 3691241495) (lf 3691241495)) (node (lf 11437512784544503480342) (lf 6862945483724127797272) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 9002984002601856041108) (lf 7084369471799921393704) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 8389615731) (lf 116010826154026) (lf 8389615731) (lf 8389615731)))) (node (node (node (lf 11074117765) (lf 3326247) (lf 1044936278015803404) (lf 11074117765)) (node (lf 864779649745617040) (lf 1008908582051905594) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 21475369022) (lf 819741997224149020) (lf 21475369022) (lf 21475369022)) (node (lf 15101305037) (lf 112162668904506) (lf 15101305037) (lf 15101305037))) (node (node (lf 15944059559947) (lf 3318163) (lf 882802294725836848) (lf 15944059559947)) (node (lf 101716168319113) (lf 954842291477118992) (lf 101716168319113) (lf 101716168319113)) (node (lf 128107132035209) (lf 918839882200645660) (lf 128107132035209) (lf 128107132035209)) (node (lf 16577798375) (lf 7822347327737772490804) (lf 16577798375) (lf 16577798375))) (node (node (lf 114910844559501) (lf 10939990040) (lf 1062950678941237296) (lf 114910844559501)) (node (lf 105564995944592) (lf 8264979093723850162192) (lf 105564995944592) (lf 105564995944592)) (node (lf 44535523155985) (lf 8264961087021922041886) (lf 44535523155985) (lf 44535523155985)) (node (lf 7449976937) (lf 9371954898024021098554) (lf 7449976937) (lf 7449976937))) (node (node (lf 1261056275853262856) (lf 1008913530189774888) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 106115288719541) (lf 102264782405656) (lf 106115288719541) (lf 106115288719541)) (node (lf 1777863) (lf 7822320299542938452008) (lf 1777863) (lf 1777863)) (node (lf 2089087) (lf 8781289765007005958152) (lf 2089087) (lf 2089087)))) (node (node (node (lf 11208351879) (lf 3408183) (lf 8560226076996030562318) (lf 11208351879)) (node (lf 88253503491431971867082756) (lf 107215269625920) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 565315) (lf 927833887449874460) (lf 565315) (lf 565315)) (node (lf 1585320401457315920) (lf 123158724870216) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 112711552835717) (lf 3457393) (lf 1062953976402378814) (lf 112711552835717)) (node (lf 102815948431499) (lf 6641584550441164013584) (lf 102815948431499) (lf 102815948431499)) (node (lf 1679437) (lf 1008922871206674460) (lf 1679437) (lf 1679437)) (node (lf 128108474212521) (lf 9371783759039157452854) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 1220629) (lf 107212585271320) (lf 1044939579503476798) (lf 1220629)) (node (lf 6863008549520194945170) (lf 9371873810140984098832) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 114912858317001) (lf 7600959365160463040542) (lf 114912858317001) (lf 114912858317001)) (node (lf 16577896691) (lf 954873080487510088) (lf 16577896691) (lf 16577896691))) (node (node (lf 7969714099905612644488) (lf 12482723875) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 67624193450035) (lf 9371756720948718764056) (lf 67624193450035) (lf 67624193450035)) (node (lf 5973385241) (lf 102266124582956) (lf 5973385241) (lf 5973385241)) (node (lf 17047486656) (lf 828753600028393480) (lf 17047486656) (lf 17047486656))))) (node (node (node (node (lf 1138821) (lf 3408145) (lf 720654015100207116) (lf 1138821)) (node (lf 1279072873654468628) (lf 864790095440904244) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 12886425772) (lf 7600923333064909127704) (lf 12886425772) (lf 12886425772)) (node (lf 1007691) (lf 7379535393577343860780) (lf 1007691) (lf 1007691))) (node (node (lf 92919001325701) (lf 3375433) (lf 1062950677062189076) (lf 92919001325701)) (node (lf 819747502366670982) (lf 139651063988348) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 8412634141899923931268) (lf 1015836) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1892515) (lf 7527091336166825705524) (lf 1892515) (lf 1892515))) (node (node (lf 927828394321764490) (lf 3506557) (lf 8707655926492527198244) (lf 927828394321764490)) (node (lf 11611234445) (lf 112159850332176) (lf 11611234445) (lf 11611234445)) (node (lf 8707854109071898132676) (lf 8264916051025648255006) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 15772246187) (lf 9371900852629469298742) (lf 15772246187) (lf 15772246187))) (node (node (lf 117110136283269) (lf 109964249595932) (lf 117110136283269) (lf 117110136283269)) (node (lf 134702591025317) (lf 6641539518842936737816) (lf 134702591025317) (lf 134702591025317)) (node (lf 1990867) (lf 116559507521576) (lf 1990867) (lf 1990867)) (node (lf 16577880247) (lf 122606553661476) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 4630585349) (lf 3359007) (lf 828752500785184780) (lf 4630585349)) (node (lf 8191210140627843072142) (lf 1008906383028650038) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 140200686117051) (lf 927825094444171288) (lf 140200686117051) (lf 140200686117051)) (node (lf 9224371956932425629850) (lf 139650057355316) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 2885804043) (lf 3375445) (lf 792724804620124198) (lf 2885804043)) (node (lf 10920940892388331929608) (lf 9371630615761105649680) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 99135164195684672269221896) (lf 1008906378532012060) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 15638241477) (lf 864790092823658548) (lf 15638241477) (lf 15638241477))) (node (node (lf 88520417992845) (lf 837748700024881168) (lf 8707655929791062081578) (lf 88520417992845)) (node (lf 3288702993) (lf 7379517363785671557136) (lf 3288702993) (lf 3288702993)) (node (lf 113813078204559) (lf 7379508364282998194206) (lf 113813078204559) (lf 113813078204559)) (node (lf 130307430383788) (lf 7600977394952135344186) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 12282175639) (lf 864780749256523806) (lf 12282175639) (lf 12282175639)) (node (lf 135802505339063) (lf 8264898033328603856920) (lf 135802505339063) (lf 135802505339063)) (node (lf 729159) (lf 9371765736944066543656) (lf 729159) (lf 729159)) (node (lf 17114816755) (lf 134154580000816) (lf 17114816755) (lf 17114816755)))) (node (node (node (lf 13221798021) (lf 3244331) (lf 8707800028486463782924) (lf 13221798021)) (node (lf 1008911880453030032) (lf 1144016570873266234) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 12953575609) (lf 918821190502694940) (lf 12953575609) (lf 12953575609)) (node (lf 778319) (lf 12483264570) (lf 778319) (lf 778319))) (node (node (lf 42333143965709) (lf 3473761) (lf 1071953479075741744) (lf 42333143965709)) (node (lf 128105521225897) (lf 86871082516496) (lf 128105521225897) (lf 128105521225897)) (node (lf 8560226109437932765320) (lf 918844280247222300) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16040911015) (lf 954862085371232308) (lf 16040911015) (lf 16040911015))) (node (node (lf 6493974569610265067656) (lf 810737553325326360) (lf 8707718983484380266544) (lf 6493974569610265067656)) (node (lf 32439284441139) (lf 7527136352371890192400) (lf 32439284441139) (lf 32439284441139)) (node (lf 6510223439) (lf 7379535385880762466334) (lf 6510223439) (lf 6510223439)) (node (lf 7449944113) (lf 900825486912454720) (lf 7449944113) (lf 7449944113))) (node (node (lf 101715094462613) (lf 13087637548) (lf 101715094462613) (lf 101715094462613)) (node (lf 106115288719513) (lf 113259898847256) (lf 106115288719513) (lf 106115288719513)) (node (lf 2023635) (lf 7822338313941447966760) (lf 2023635) (lf 2023635)) (node (lf 14093884494345342271550) (lf 738678308946083848) (lf 14093884494345342271550) (lf 14093884494345342271550)))) (node (node (node (lf 7305658333200028598407) (lf 3359035) (lf 1099005861957533710) (lf 7305658333200028598407)) (node (lf 99517413531813) (lf 109964250021960) (lf 99517413531813) (lf 99517413531813)) (node (lf 1613893) (lf 1144006672784883740) (lf 1613893) (lf 1613893)) (node (lf 15101272225) (lf 116561923440716) (lf 15101272225) (lf 15101272225))) (node (node (lf 918828891447050372) (lf 3359091) (lf 134154378543184) (lf 918828891447050372)) (node (lf 8633913990596238000266) (lf 756683910557270032) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 59928551661581) (lf 139646433460252) (lf 59928551661581) (lf 59928551661581)) (node (lf 128108541313192) (lf 7527172402059630149686) (lf 128108541313192) (lf 128108541313192))) (node (node (lf 46731190509587) (lf 107212987154460) (lf 1044949475108126800) (lf 46731190509587)) (node (lf 8929061901273685835922) (lf 711652306021744664) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 114912858284177) (lf 7600977379558972555294) (lf 114912858284177) (lf 114912858284177)) (node (lf 16846315699) (lf 7822347340931912024140) (lf 16846315699) (lf 16846315699))) (node (node (lf 7969822190145161560200) (lf 13087801408) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 12819325099) (lf 7527091320773662916632) (lf 12819325099) (lf 12819325099)) (node (lf 729161) (lf 113261241024556) (lf 729161) (lf 729161)) (node (lf 3219847) (lf 828759097586614280) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1138823) (lf 3375385) (lf 747685508469276684) (lf 1138823)) (node (lf 1302559) (lf 1008905283517022260) (lf 1302559) (lf 1302559)) (node (lf 35738356244535) (lf 7527172385566955733016) (lf 35738356244535) (lf 35738356244535)) (node (lf 1827037) (lf 8265042159511796252716) (lf 1827037) (lf 1827037))) (node (node (lf 110511187435657) (lf 3490121) (lf 1098992668220456980) (lf 110511187435657)) (node (lf 1035927981061849222) (lf 6346364587667236257808) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 5302198343) (lf 864790088797028380) (lf 5302198343) (lf 5302198343)) (node (lf 1990851) (lf 819754096549871668) (lf 1990851) (lf 1990851))) (node (node (lf 9346855575561) (lf 3408255) (lf 1044936279626416164) (lf 9346855575561)) (node (lf 11879686285) (lf 139647641436176) (lf 11879686285) (lf 11879686285)) (node (lf 8707854107422429315212) (lf 102265185058846) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 8389501029) (lf 7379562422871689527354) (lf 8389501029) (lf 8389501029))) (node (node (lf 954862087049461892) (lf 123158389325852) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 16443154581) (lf 7526983234382605828120) (lf 16443154581) (lf 16443154581)) (node (lf 102762089264516544363790356) (lf 7084360464600666636328) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 1144050111280365750) (lf 14161477792) (lf 1144050111280365750) (lf 1144050111280365750)))) (node (node (node (lf 2483200005) (lf 3490079) (lf 828755799320117260) (lf 2483200005)) (node (lf 123705863954585) (lf 1144021519950659638) (lf 123705863954585) (lf 123705863954585)) (node (lf 105015911309471) (lf 9371900836136794882072) (lf 105015911309471) (lf 105015911309471)) (node (lf 6510321693) (lf 112162400469046) (lf 6510321693) (lf 6510321693))) (node (node (lf 13624254603) (lf 3490133) (lf 101166479573034) (lf 13624254603)) (node (lf 101716705222823) (lf 9663905808) (lf 101716705222823) (lf 101716705222823)) (node (lf 114912455614661) (lf 900822184887795740) (lf 114912455614661) (lf 114912455614661)) (node (lf 15906676901) (lf 7822320306140008218676) (lf 15906676901) (lf 15906676901))) (node (node (lf 114908697059465) (lf 900827137522073616) (lf 1062950678538584106) (lf 114908697059465)) (node (lf 4362477585) (lf 8264961079325340647440) (lf 4362477585) (lf 4362477585)) (node (lf 8191291231262545068174) (lf 8264952079822667284510) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 8523735119) (lf 9371864826031473524794) (lf 8523735119) (lf 8523735119))) (node (node (lf 12282224791) (lf 1008893184392585246) (lf 12282224791) (lf 12282224791)) (node (lf 105015642742935) (lf 6715389545532692463640) (lf 105015642742935) (lf 105015642742935)) (node (lf 974931) (lf 837761897989619752) (lf 974931) (lf 974931)) (node (lf 16846250171) (lf 134154580262992) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 2617319431) (lf 3195187) (lf 738678309348737038) (lf 2617319431)) (node (lf 417827) (lf 900825483422752832) (lf 417827) (lf 417827)) (node (lf 12953575585) (lf 86869740339228) (lf 12953575585) (lf 12953575585)) (node (lf 1827023) (lf 113262583201856) (lf 1827023) (lf 1827023))) (node (node (lf 81000834017446539126980612) (lf 3162467) (lf 134152365277234) (lf 81000834017446539126980612)) (node (lf 8560081976655523119240) (lf 7084261372214724771856) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 1663051) (lf 1144024264971190300) (lf 1663051) (lf 1663051)) (node (lf 860263) (lf 1144013269855338548) (lf 860263) (lf 860263))) (node (node (lf 7674638256168252850312) (lf 864774695634100248) (lf 8707908134668730171440) (lf 7674638256168252850312)) (node (lf 92487031319406406267060242) (lf 900799098633388048) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 5436448841) (lf 9371783745845017919518) (lf 5436448841) (lf 5436448841)) (node (lf 7047094321) (lf 954868682440998976) (lf 7047094321) (lf 7047094321))) (node (node (lf 101715631349909) (lf 1008900885470511148) (lf 101715631349909) (lf 101715631349909)) (node (lf 101716973658265) (lf 139648178307096) (lf 101716973658265) (lf 101716973658265)) (node (lf 2023623) (lf 9371873823335123632168) (lf 2023623) (lf 2023623)) (node (lf 17114816703) (lf 936836692550746120) (lf 17114816703) (lf 17114816703)))) (node (node (node (lf 40134926016521) (lf 3350935) (lf 1071944682177413140) (lf 40134926016521)) (node (lf 6641602578041397330052) (lf 112161125793868) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 97926681115943859833552900) (lf 918828887084204060) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 942181) (lf 116562057658446) (lf 942181) (lf 942181))) (node (node (lf 43432789794827) (lf 3424633) (lf 1071986464424575084) (lf 43432789794827)) (node (lf 26941055131661) (lf 6715389541134645952528) (lf 26941055131661) (lf 26941055131661)) (node (lf 114912724082885) (lf 6862945487022662680606) (lf 114912724082885) (lf 114912724082885)) (node (lf 7315742763) (lf 900819989354315830) (lf 7315742763) (lf 7315742763))) (node (node (lf 46730922074117) (lf 1335324) (lf 1071984267011932264) (lf 46730922074117)) (node (lf 169328347742228) (lf 810731499300290584) (lf 169328347742228) (lf 169328347742228)) (node (lf 123709085556881) (lf 927828392979054622) (lf 123709085556881) (lf 123709085556881)) (node (lf 134706416615636) (lf 1144026463994871884) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 2080595987) (lf 14228414548) (lf 2080595987) (lf 2080595987)) (node (lf 16845856947) (lf 819738703387082776) (lf 16845856947) (lf 16845856947)) (node (lf 14564368585) (lf 139649520484396) (lf 14564368585) (lf 14564368585)) (node (lf 3285391) (lf 7674647250169005228040) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1204363) (lf 3490073) (lf 882793497290637324) (lf 1204363)) (node (lf 10551960982613777367054) (lf 878307492667850806) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 69823350956087) (lf 900803496679899160) (lf 69823350956087) (lf 69823350956087)) (node (lf 1810587) (lf 100067638165556) (lf 1810587) (lf 1810587))) (node (node (lf 7379382255801213173892) (lf 3457357) (lf 765702107344224292) (lf 7379382255801213173892)) (node (lf 57727112241189) (lf 6862873421732043227152) (lf 57727112241189) (lf 57727112241189)) (node (lf 13893165191) (lf 98964368424988) (lf 13893165191) (lf 13893165191)) (node (lf 7315726437) (lf 7527109350565335220276) (lf 7315726437) (lf 7315726437))) (node (node (lf 26939175837705) (lf 3539327) (lf 8707908128071660404772) (lf 26939175837705)) (node (lf 15906218149) (lf 7379508356586416799760) (lf 15906218149) (lf 15906218149)) (node (lf 100948774286038799349235726) (lf 113260301500446) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 68726792233005) (lf 8265006138411358617658) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 2080579607) (lf 139651063988252) (lf 2080579607) (lf 2080579607)) (node (lf 34638307680295) (lf 711652312329994264) (lf 34638307680295) (lf 34638307680295)) (node (lf 134704470204565) (lf 7822230227550390878248) (lf 134704470204565) (lf 134704470204565)) (node (lf 206716105719896) (lf 16375873619) (lf 206716105719896) (lf 206716105719896)))) (node (node (node (lf 10000343173) (lf 3326245) (lf 8707655913298387664908) (lf 10000343173)) (node (lf 106113677861009) (lf 900827140340645946) (lf 106113677861009) (lf 106113677861009)) (node (lf 864796144299327646) (lf 756691601501437980) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 8389369933) (lf 12214829110) (lf 8389369933) (lf 8389369933))) (node (node (lf 11476885643) (lf 3490135) (lf 134151828406314) (lf 11476885643)) (node (lf 128104447402121) (lf 864770297587531792) (lf 128104447402121) (lf 128104447402121)) (node (lf 128107132035269) (lf 1008908577555300380) (lf 128107132035269) (lf 128107132035269)) (node (lf 9003074085041038983332) (lf 7600977391653600460852) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 88520417976457) (lf 1144021517400522768) (lf 8707664940288851722288) (lf 88520417976457)) (node (lf 106114751733905) (lf 7379535378184181071888) (lf 106114751733905) (lf 106114751733905)) (node (lf 1712209) (lf 7084369466302363254814) (lf 1712209) (lf 1712209)) (node (lf 139654017663206) (lf 9371873833230728282170) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 1261021641035644936) (lf 819747502097350696) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 9076653869361651925142) (lf 8264916047727113371672) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 974871) (lf 7822284270745919422504) (lf 974871) (lf 974871)) (node (lf 208915598884956) (lf 720652915320127496) (lf 208915598884956) (lf 208915598884956)))) (node (node (node (lf 10134560903) (lf 3424565) (lf 1071944681774759950) (lf 10134560903)) (node (lf 1466531) (lf 918841539252813888) (lf 1466531) (lf 1466531)) (node (lf 1581217) (lf 837761893560287260) (lf 1581217) (lf 1581217)) (node (lf 12986944728738600517712) (lf 139650862661696) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 112711552835723) (lf 3285391) (lf 127555698163816) (lf 112711552835723)) (node (lf 10994520700901422022666) (lf 8264852992934283558928) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 13758980235) (lf 1144026463994478620) (lf 13758980235) (lf 13758980235)) (node (lf 860201) (lf 7600896327959819272246) (lf 860201) (lf 860201))) (node (node (lf 10403094675) (lf 900827138058944536) (lf 1062950679075455026) (lf 10403094675)) (node (lf 102816485367955) (lf 8265060158517142978576) (lf 102816485367955) (lf 102816485367955)) (node (lf 6510223433) (lf 7822284265248361283614) (lf 6510223433) (lf 6510223433)) (node (lf 1657385142991847472) (lf 9371864833728054919240) (lf 1657385142991847472) (lf 1657385142991847472))) (node (node (lf 101715631349897) (lf 12080930868) (lf 101715631349897) (lf 101715631349897)) (node (lf 864792845495894168) (lf 7600869289869380583448) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 1777753) (lf 1008898683830009896) (lf 1777753) (lf 1777753)) (node (lf 9408965512754617893054) (lf 828752500516749320) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 92918464454791) (lf 3473729) (lf 8707601874500905631764) (lf 92918464454791)) (node (lf 8412526040113556504708) (lf 1008922875703066708) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 125908377215173) (lf 12214255644) (lf 125908377215173) (lf 125908377215173)) (node (lf 1892581) (lf 123159530176596) (lf 1892581) (lf 1892581))) (node (node (lf 87420906365063) (lf 3539321) (lf 828753601907441700) (lf 87420906365063)) (node (lf 59926403964941) (lf 8264916043329066860560) (lf 59926403964941) (lf 59926403964941)) (node (lf 130305886871693) (lf 7600815249972386922526) (lf 130305886871693) (lf 130305886871693)) (node (lf 16040960235) (lf 8265060179407863906358) (lf 16040960235) (lf 16040960235))) (node (node (lf 46732801187861) (lf 107214463729692) (lf 7674728344649111994430) (lf 46732801187861)) (node (lf 12148170917) (lf 900803493189877784) (lf 12148170917) (lf 12148170917)) (node (lf 1008921229322190992) (lf 1008893186271871006) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 134705476960436) (lf 1008922873085821012) (lf 134705476960436) (lf 134705476960436))) (node (node (lf 10671579275) (lf 1335420) (lf 10671579275) (lf 10671579275)) (node (lf 138001528610987) (lf 7527109335172172431384) (lf 138001528610987) (lf 138001528610987)) (node (lf 14564270233) (lf 810742499248603180) (lf 14564270233) (lf 14564270233)) (node (lf 3514795) (lf 134152767733768) (lf 3514795) (lf 3514795)))))) (node (node (node (node (node (lf 548871) (lf 3178765) (lf 8781587002582412951560) (lf 548871)) (node (lf 15944730714125) (lf 837768497676632116) (lf 15944730714125) (lf 15944730714125)) (node (lf 12953493677) (lf 9371783742546483036184) (lf 12953493677) (lf 12953493677)) (node (lf 761883) (lf 7600878308063751618604) (lf 761883) (lf 761883))) (node (node (lf 84122371432581) (lf 3195205) (lf 8707655917696434176020) (lf 84122371432581)) (node (lf 88859811120682653817520134) (lf 123158389555296) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 125908377182341) (lf 13825064988) (lf 125908377182341) (lf 125908377182341)) (node (lf 1925351) (lf 17046683772) (lf 1925351) (lf 1925351))) (node (node (lf 711647915559436422) (lf 3416479) (lf 1098971778572959780) (lf 711647915559436422)) (node (lf 11879686315) (lf 102264245534736) (lf 11879686315) (lf 11879686315)) (node (lf 130306155323533) (lf 6862963501421172195358) (lf 130306155323533) (lf 130306155323533)) (node (lf 16040943819) (lf 9371873831031705026614) (lf 16040943819) (lf 16040943819))) (node (node (lf 99516071190661) (lf 105564055535644) (lf 8707908152260916215888) (lf 99516071190661)) (node (lf 12416622757) (lf 83571205439512) (lf 12416622757) (lf 12416622757)) (node (lf 679955) (lf 100066832859176) (lf 679955) (lf 679955)) (node (lf 974903) (lf 1004417075240370184) (lf 974903) (lf 974903)))) (node (node (node (lf 7158066364012550996100) (lf 3473693) (lf 134151157153804) (lf 7158066364012550996100)) (node (lf 8191075032088930599054) (lf 918841538581725238) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 69823216672799) (lf 918817895189413912) (lf 69823216672799) (lf 69823216672799)) (node (lf 2056395) (lf 116560312827956) (lf 2056395) (lf 2056395))) (node (node (lf 1006739467) (lf 3457359) (lf 1044925284241702948) (lf 1006739467)) (node (lf 57727649128485) (lf 7822104113566684741648) (lf 57727649128485) (lf 57727649128485)) (node (lf 44535120437257) (lf 918834384642424860) (lf 44535120437257) (lf 44535120437257)) (node (lf 6778560549) (lf 7379562419573154644020) (lf 6778560549) (lf 6778560549))) (node (node (lf 10035389090457605750792) (lf 878301992559493136) (lf 1044936279760633894) (lf 10035389090457605750792)) (node (lf 3288703017) (lf 9371756716550672252944) (lf 3288703017) (lf 3288703017)) (node (lf 114912858267791) (lf 6715425577628246376478) (lf 114912858267791) (lf 114912858267791)) (node (lf 1067481769849749676) (lf 8265042167208377647162) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 10268893331) (lf 819741998096760862) (lf 10268893331) (lf 10268893331)) (node (lf 105015777091763) (lf 7084306412609045069848) (lf 105015777091763) (lf 105015777091763)) (node (lf 9003002017000365523092) (lf 7379517376979811090472) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 8389615723) (lf 134154579951658) (lf 8389615723) (lf 8389615723)))) (node (node (node (lf 13221601413) (lf 3424553) (lf 1062950676525318156) (lf 13221601413)) (node (lf 1008894837821472912) (lf 1008913531397734458) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 175926223028272) (lf 837756396002066460) (lf 175926223028272) (lf 175926223028272)) (node (lf 14832804045) (lf 113262180548666) (lf 14832804045) (lf 14832804045))) (node (node (lf 42333143932939) (lf 3375457) (lf 936845490254381104) (lf 42333143932939)) (node (lf 128105521160357) (lf 79173158928400) (lf 128105521160357) (lf 128105521160357)) (node (lf 128107668906121) (lf 927847081589604380) (lf 128107668906121) (lf 128107668906121)) (node (lf 15638257863) (lf 927840487606960180) (lf 15638257863) (lf 15638257863))) (node (node (lf 97317584773257) (lf 10201096216) (lf 1071957878195994672) (lf 97317584773257)) (node (lf 105564995911824) (lf 837748703850086416) (lf 105564995911824) (lf 105564995911824)) (node (lf 53331750412361) (lf 819742001921966110) (lf 53331750412361) (lf 53331750412361)) (node (lf 7449976913) (lf 1144016568390221882) (lf 7449976913) (lf 7449976913))) (node (node (lf 1261056275853246472) (lf 11543085091) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 101717107974313) (lf 105563317338136) (lf 101717107974313) (lf 101717107974313)) (node (lf 2023641) (lf 8265042157312772997160) (lf 2023641) (lf 2023641)) (node (lf 14093884496544902529118) (lf 828743704423596040) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 13355835527) (lf 3424567) (lf 8707800029585975410702) (lf 13355835527)) (node (lf 88255274414894044227608610) (lf 1144021520621748288) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 1614019) (lf 954855485616750620) (lf 1614019) (lf 1614019)) (node (lf 15101305041) (lf 13422788680) (lf 15101305041) (lf 15101305041))) (node (node (lf 774698310208405636) (lf 3482023) (lf 936856485370658884) (lf 774698310208405636)) (node (lf 837764100167843978) (lf 6715371526736136437776) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 42336231399437) (lf 116556554731548) (lf 42336231399437) (lf 42336231399437)) (node (lf 128108541542600) (lf 7379562420672666271798) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 15944596496403) (lf 1144003925751349272) (lf 1062953978012991550) (lf 15944596496403)) (node (lf 8929061901273753084066) (lf 954842294161932304) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 123709085573325) (lf 7822320294045380313118) (lf 123709085573325) (lf 123709085573325)) (node (lf 16846332147) (lf 9371900862525073948744) (lf 16846332147) (lf 16846332147))) (node (node (lf 7969822190145161576596) (lf 12483584058) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 11585104751532957909018) (lf 6863008534118911098904) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 6510288969) (lf 105564659515436) (lf 6510288969) (lf 6510288969)) (node (lf 1835200) (lf 7674593206973476683784) (lf 1835200) (lf 1835200))))) (node (node (node (node (lf 1204357) (lf 3457297) (lf 828743704692031500) (lf 1204357)) (node (lf 1279072873654468620) (lf 864790088998453300) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 12483723436) (lf 7822284261949826400280) (lf 12483723436) (lf 12483723436)) (node (lf 614427) (lf 8264979109117012951084) (lf 614427) (lf 614427))) (node (node (lf 110511187370117) (lf 3408201) (lf 134152767832084) (lf 110511187370117)) (node (lf 1035927981128999074) (lf 684626310076760080) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 8412670170696942895236) (lf 17046683676) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1990891) (lf 7600878312461798129716) (lf 1990891) (lf 1990891))) (node (node (lf 927828394321764486) (lf 3539325) (lf 1098975077107892260) (lf 927828394321764486)) (node (lf 15906218155) (lf 116557896908816) (lf 15906218155) (lf 15906218155)) (node (lf 8117504253868195217548) (lf 9371720695450234617886) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 9224444023324234301610) (lf 1008906380411404342) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 810731505810817156) (lf 112163272884252) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 134702591025301) (lf 6862900447727854010392) (lf 134702591025301) (lf 134702591025301)) (node (lf 1728659) (lf 123156577386536) (lf 1728659) (lf 1728659)) (node (lf 17114783975) (lf 122606956314666) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 1409392645) (lf 3408159) (lf 7674584201973245181964) (lf 1409392645)) (node (lf 8191210140077751713934) (lf 1008913531129298998) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 106115691372703) (lf 9371873814539030609944) (lf 106115691372703) (lf 106115691372703)) (node (lf 6510321749) (lf 102266795671606) (lf 6510321749) (lf 6510321749))) (node (node (lf 9597722763) (lf 3391829) (lf 101166211137574) (lf 9597722763)) (node (lf 97318121824421) (lf 711647907975233552) (lf 97318121824421) (lf 97318121824421)) (node (lf 99135754527523827993837576) (lf 100063880069148) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 15638241445) (lf 9371810779537410097204) (lf 15638241445) (lf 15638241445))) (node (node (lf 97316511015053) (lf 878304191582781456) (lf 1098975077510545450) (lf 97316511015053)) (node (lf 35737416572945) (lf 7527091316375616405520) (lf 35737416572945) (lf 35737416572945)) (node (lf 131405532717199) (lf 7527082316872943042590) (lf 131405532717199) (lf 131405532717199)) (node (lf 1957999) (lf 7822338323837052616762) (lf 1957999) (lf 1957999))) (node (node (lf 10671546515) (lf 954849988058570782) (lf 10671546515) (lf 10671546515)) (node (lf 101717107859607) (lf 756688308603781144) (lf 101717107859607) (lf 101717107859607)) (node (lf 974937) (lf 7084387486198430908456) (lf 974937) (lf 974937)) (node (lf 17114816747) (lf 129756533555308) (lf 17114816747) (lf 17114816747)))) (node (node (node (lf 7231862348606289805445) (lf 3309867) (lf 8781587004781436207116) (lf 7231862348606289805445)) (node (lf 303139) (lf 1144021520219095098) (lf 303139) (lf 303139)) (node (lf 1581247) (lf 927828389891653660) (lf 1581247) (lf 1581247)) (node (lf 1040479) (lf 139650460008506) (lf 1040479) (lf 1040479))) (node (node (lf 42334217707533) (lf 3490145) (lf 134152231059504) (lf 42334217707533)) (node (lf 128105521160329) (lf 6641539514444890226704) (lf 128105521160329) (lf 128105521160329)) (node (lf 8560262138234951729288) (lf 927851479636181020) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16577781927) (lf 9371900851529957670964) (lf 16577781927) (lf 16577781927))) (node (node (lf 7674566190327676371080) (lf 878300893584719896) (lf 8560226095687728234544) (lf 7674566190327676371080)) (node (lf 63225610018867) (lf 864770301614358544) (lf 63225610018867) (lf 63225610018867)) (node (lf 53331750412305) (lf 7527109338470707314718) (lf 53331750412305) (lf 53331750412305)) (node (lf 7315726417) (lf 7600977398250670227520) (lf 7315726417) (lf 7315726417))) (node (node (lf 88520954929289) (lf 837764099630121004) (lf 88520954929289) (lf 88520954929289)) (node (lf 101717107875993) (lf 116558433779736) (lf 101717107875993) (lf 101717107875993)) (node (lf 1728663) (lf 918826691282436136) (lf 1728663) (lf 1728663)) (node (lf 115457101795695841518534718) (lf 747685508200841224) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 1122313) (lf 3391803) (lf 1099009160492466190) (lf 1122313)) (node (lf 95119098552453) (lf 1144024269602144328) (lf 95119098552453) (lf 95119098552453)) (node (lf 46734412161093) (lf 11543085084) (lf 46734412161093) (lf 46734412161093)) (node (lf 15101206689) (lf 123158993305676) (lf 15101206689) (lf 15101206689))) (node (node (lf 918828891648401540) (lf 3252619) (lf 1062977066146562152) (lf 918828891648401540)) (node (lf 1053944578863022218) (lf 9371702673355143708688) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 100344827939109294114947140) (lf 92369580261406) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 128108407095464) (lf 7600959378354602573878) (lf 128108407095464) (lf 128108407095464))) (node (node (lf 15944596496389) (lf 92361661374492) (lf 1062963873617641552) (lf 15944596496389)) (node (lf 1482805) (lf 756688302966538264) (lf 1482805) (lf 1482805)) (node (lf 123709085573265) (lf 8265060166213724373022) (lf 123709085573265) (lf 123709085573265)) (node (lf 9224480056519836713138) (lf 927853681746493516) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1269787) (lf 13423370312) (lf 1269787) (lf 1269787)) (node (lf 12819325083) (lf 7600878297068635340824) (lf 12819325083) (lf 12819325083)) (node (lf 5973286937) (lf 116559775957036) (lf 5973286937) (lf 5973286937)) (node (lf 3227907) (lf 7674638242969750470664) (lf 3227907) (lf 3227907))))) (node (node (node (node (lf 1204359) (lf 3408153) (lf 765699906978791436) (lf 1204359)) (node (lf 10551960965571011592206) (lf 1008913530995081268) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 35738356244511) (lf 7600959361861928157208) (lf 35738356244511) (lf 35738356244511)) (node (lf 1810643) (lf 9371864818334892130348) (lf 1810643) (lf 1810643))) (node (node (lf 110512261177481) (lf 3375437) (lf 1099005862360186900) (lf 110512261177481)) (node (lf 1384489) (lf 83572547584016) (lf 1384489) (lf 1384489)) (node (lf 13893181639) (lf 900818886352863260) (lf 13893181639) (lf 13893181639)) (node (lf 1990819) (lf 9371765743541136310324) (lf 1990819) (lf 1990819))) (node (node (lf 26939175854093) (lf 3441023) (lf 1062950678135930916) (lf 26939175854093)) (node (lf 15906250925) (lf 6715425569931664982032) (lf 15906250925) (lf 15906250925)) (node (lf 8707854109071898083468) (lf 105563719991326) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 8389501005) (lf 7527136375461634375738) (lf 8389501005) (lf 8389501005))) (node (node (lf 954862087250813060) (lf 10939760668) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 134702322458773) (lf 7600770210677578252312) (lf 134702322458773) (lf 134702322458773)) (node (lf 12544200349672429731860) (lf 7379508369780556333096) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 206716105719896) (lf 104464342736958) (lf 206716105719896) (lf 206716105719896)))) (node (node (node (lf 4630683653) (lf 3522847) (lf 8707628891700623392780) (lf 4630683653)) (node (lf 106113677910161) (lf 864793393975787578) (lf 106113677910161) (lf 106113677910161)) (node (lf 140200551866551) (lf 1008889887736987672) (lf 140200551866551) (lf 140200551866551)) (node (lf 6241820749) (lf 113261912113206) (lf 6241820749) (lf 6241820749))) (node (node (lf 10403045515) (lf 3539285) (lf 936842191719497770) (lf 10403045515)) (node (lf 97318121824393) (lf 810727101253779472) (lf 97318121824393) (lf 97318121824393)) (node (lf 128106595147973) (lf 918836583665713180) (lf 128106595147973) (lf 128106595147973)) (node (lf 16443547845) (lf 8265042163909842763828) (lf 16443547845) (lf 16443547845))) (node (node (lf 97317584773263) (lf 918841536031588368) (lf 134152768012330) (lf 97317584773263)) (node (lf 106114751766697) (lf 819734305340571664) (lf 106114751766697) (lf 106114751766697)) (node (lf 8781650092566125297806) (lf 810734802667208734) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 140203773485263) (lf 7822347331036307374138) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 12282159239) (lf 1008913529518686238) (lf 12282159239) (lf 12282159239)) (node (lf 135802505322663) (lf 6862963498122637312024) (lf 135802505322663) (lf 135802505322663)) (node (lf 679959) (lf 9371783751342576058408) (lf 679959) (lf 679959)) (node (lf 1144052310303654074) (lf 1062977062656868435) (lf 1144052310303654074) (lf 1144052310303654074)))) (node (node (node (lf 2617368583) (lf 3227955) (lf 792721504877281294) (lf 2617368583)) (node (lf 1351843) (lf 900827140743299136) (lf 1351843) (lf 1351843)) (node (lf 12953526449) (lf 1144001175226662940) (lf 12953526449) (lf 12953526449)) (node (lf 2089183) (lf 116561118134336) (lf 2089183) (lf 2089183))) (node (node (lf 81000834017453136196747268) (lf 3228003) (lf 104465953980478) (lf 81000834017453136196747268)) (node (lf 8560118009301034123400) (lf 7379409277394614468624) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 5302231115) (lf 927853678659469340) (lf 5302231115) (lf 5302231115)) (node (lf 860261) (lf 7084387493895012302902) (lf 860261) (lf 860261))) (node (node (lf 7674638256168252833928) (lf 864780748853870616) (lf 1099005864239235120) (lf 7674638256168252833928)) (node (lf 102816619602099) (lf 9371846788543219826704) (lf 102816619602099) (lf 102816619602099)) (node (lf 6510223437) (lf 7379562407478526738462) (lf 6510223437) (lf 6510223437)) (node (lf 1657385143260479568) (lf 1144019866925105216) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 101715094446217) (lf 1008913530458210348) (lf 101715094446217) (lf 101715094446217)) (node (lf 106115288604825) (lf 7084360455804573614104) (lf 106115288604825) (lf 106115288604825)) (node (lf 1630359) (lf 8265096200508301541416) (lf 1630359) (lf 1630359)) (node (lf 17114783983) (lf 1044923083607834632) (lf 17114783983) (lf 17114783983)))) (node (node (node (lf 40134926082057) (lf 3375425) (lf 134151157219348) (lf 40134926082057)) (node (lf 8412526040113757855906) (lf 112163273277516) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 117111747322053) (lf 954857684640038940) (lf 117111747322053) (lf 117111747322053)) (node (lf 876647) (lf 123159127523406) (lf 876647) (lf 876647))) (node (node (lf 43432789794823) (lf 3449251) (lf 134156257591404) (lf 43432789794823)) (node (lf 59926672416811) (lf 6862963493724590800912) (lf 59926672416811) (lf 59926672416811)) (node (lf 130306155323595) (lf 7084306415907579953182) (lf 130306155323595) (lf 130306155323595)) (node (lf 7449960491) (lf 9371846809433940754486) (lf 7449960491) (lf 7449960491))) (node (node (lf 46732801155093) (lf 1597468) (lf 134155989352552) (lf 46732801155093)) (node (lf 12416622771) (lf 819738698689249304) (lf 12416622771) (lf 12416622771)) (node (lf 123709085524113) (lf 8265096195010743402526) (lf 123709085524113) (lf 123709085524113)) (node (lf 134706416615604) (lf 954876379022393422) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 2080595979) (lf 14228676692) (lf 2080595979) (lf 2080595979)) (node (lf 12550758555) (lf 9371765728147973521432) (lf 12550758555) (lf 12550758555)) (node (lf 14564368537) (lf 6862999537914772619308) (lf 14564368537) (lf 14564368537)) (node (lf 3293443) (lf 936849886690279432) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 1335435) (lf 3522841) (lf 936836692819181580) (lf 1335435)) (node (lf 86441664369572064459407374) (lf 900819985864507427) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 69823350956063) (lf 9371846792941266337816) (lf 69823350956063) (lf 69823350956063)) (node (lf 1827019) (lf 102266661453876) (lf 1827019) (lf 1827019))) (node (node (lf 7379454313395251101828) (lf 3490125) (lf 792723705108496420) (lf 7379454313395251101828)) (node (lf 26940786663433) (lf 7084234350616960499728) (lf 26940786663433) (lf 26940786663433)) (node (lf 8486430125394151096454) (lf 1144013269854748700) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7047258181) (lf 7600896326860307644468) (lf 7047258181) (lf 7047258181))) (node (node (lf 44531361882121) (lf 878285499884830736) (lf 1099008062457217060) (lf 44531361882121)) (node (lf 130303739076749) (lf 7527082309176361648144) (lf 130303739076749) (lf 130303739076749)) (node (lf 100949364644900102929465358) (lf 116558836432926) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 130307900154029) (lf 864793391358541882) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 1677910023) (lf 756694358199435294) (lf 1677910023) (lf 1677910023)) (node (lf 34638307680279) (lf 9371657641756916432920) (lf 34638307680279) (lf 34638307680279)) (node (lf 9003002018649834406084) (lf 8264952085320225423400) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 25233784920) (lf 16376291488) (lf 25233784920) (lf 25233784920)))) (node (node (node (lf 11074084997) (lf 3162407) (lf 7674647252368028483596) (lf 11074084997)) (node (lf 123705863905425) (lf 918841538850160698) (lf 123705863905425) (lf 123705863905425)) (node (lf 1144019871287689398) (lf 774706000279355420) (lf 1144019871287689398) (lf 1144019871287689398)) (node (lf 6241755165) (lf 139650191573046) (lf 6241755165) (lf 6241755165))) (node (node (lf 13624500363) (lf 3359067) (lf 801737501433020464) (lf 13624500363)) (node (lf 101716705222821) (lf 900799095143366672) (lf 101716705222821) (lf 101716705222821)) (node (lf 114912455598217) (lf 102262903357468) (lf 114912455598217) (lf 114912455598217)) (node (lf 7047274535) (lf 8265060178308352278580) (lf 7047274535) (lf 7047274535))) (node (node (lf 97316510998665) (lf 107212584484888) (lf 855785096081817648) (lf 97316510998665)) (node (lf 864788446778294416) (lf 7527109330774125920272) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 44535523156041) (lf 7379517371482252951582) (lf 44535523156041) (lf 44535523156041)) (node (lf 131407344877774) (lf 8265096210403906191418) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 10330573011789929414664) (lf 918826693899681832) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 9076626847213796245654) (lf 9371720692151699734552) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 103367511432038938879508502) (lf 864783495753891880) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 1711436586065690716) (lf 7674476113383164837896) (lf 1711436586065690716) (lf 1711436586065690716)))) (node (node (node (lf 11208302727) (lf 3506485) (lf 134151157170190) (lf 11208302727)) (node (lf 1351717) (lf 954870336271843392) (lf 1351717) (lf 1351717)) (node (lf 12953526449) (lf 864783491727163420) (lf 12953526449) (lf 12953526449)) (node (lf 12986944728738600517712) (lf 112163608428616) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 95117487743109) (lf 3375473) (lf 129754721419372) (lf 95117487743109)) (node (lf 10994736881380184383522) (lf 711647914283483152) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 15772278987) (lf 954876376337989660) (lf 15772278987) (lf 15772278987)) (node (lf 7047028777) (lf 7822257256844736544822) (lf 7047028777) (lf 7047028777))) (node (node (lf 12013707411) (lf 918841536568459288) (lf 134152768077874) (lf 12013707411)) (node (lf 102816619585683) (lf 918813497142902800) (lf 102816619585683) (lf 102816619585683)) (node (lf 53331750363153) (lf 864777998195752990) (lf 53331750363153) (lf 53331750363153)) (node (lf 1657384043480219696) (lf 7822347338732888768584) (lf 1657384043480219696) (lf 1657384043480219696))) (node (node (lf 119307817394313) (lf 13087703092) (lf 119307817394313) (lf 119307817394313)) (node (lf 864792845361676440) (lf 7822230218754297856024) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 6510288981) (lf 1144006672785571880) (lf 6510288981) (lf 6510288981)) (node (lf 17114603713) (lf 7674584199774221926408) (lf 17114603713) (lf 17114603713)))) (node (node (node (lf 110510650499207) (lf 3506497) (lf 6494019607249497178132) (lf 110510650499207)) (node (lf 1368103) (lf 1008922877850550356) (lf 1368103) (lf 1368103)) (node (lf 117111478853765) (lf 12482723868) (lf 117111478853765) (lf 117111478853765)) (node (lf 1925349) (lf 14228095060) (lf 1925349) (lf 1925349))) (node (node (lf 113809185431687) (lf 3187075) (lf 8560036937906308562980) (lf 113809185431687)) (node (lf 26941055082509) (lf 774698309066784784) (lf 26941055082509) (lf 26941055082509)) (node (lf 130306155323589) (lf 8264898036627138740254) (lf 130306155323589) (lf 130306155323589)) (node (lf 16846266603) (lf 918834387863830582) (lf 16846266603) (lf 16846266603))) (node (node (lf 83417800140907063963435012) (lf 100059182293020) (lf 8707908142365311565886) (lf 83417800140907063963435012)) (node (lf 12148170901) (lf 918817891967795224) (lf 12148170901) (lf 12148170901)) (node (lf 1008921229322158224) (lf 9371954882630858309662) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 2023543) (lf 9371954912317672259668) (lf 2023543) (lf 2023543))) (node (node (lf 12550660251) (lf 1597564) (lf 12550660251) (lf 12550660251)) (node (lf 9224227823600260169882) (lf 7600896311467144855576) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1008925627771322520) (lf 9371756731943835041836) (lf 1008925627771322520) (lf 1008925627771322520)) (node (lf 3547567) (lf 7674701293364533772296) (lf 3547567) (lf 3547567)))))))
set_option maxRecDepth 524288 in
private def p40917 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1dec2fb85db0d8e1ba28fcc5f50bb5466635486e88dd711940038fdf107200c48c78297110a13b4239900909421aac3754fff8d3640243b4877691b71aac37448d780d60a4a42ac6fd0e4909ce1018201004d001e00382731fed001e0038ff68fd7244c478427384e60b1c801920923f23fba3f4c7e90011001e3f58007070e3782425c6b50e491fae9048fef04ae0bc43f5867f0d6a401418182f71f7e48447f547eb85e248247f782571096401418187ea90a71c2c316484b85e2095c42587eb9f7e01143f5484b85e248247f7825705ea3fac3819009072648ec175484384ae01241c8827c8fd71fac13e47ff91fe214a3fac7ff103d1fc631385128923119c24847ed80d6176a3f5c3871fed1bc612b8045063609d2139c27320111a76032829086ab0a3c364900284e71ae412b82732431001e0038355201209ce18e827286ab001c1b792091fde095c13b82750d6a0114802869d06a9001e7fb92270de2001c1f0836f04ae402435c827d001e482c7fa87eb1fd60f8c7ff844d08111fae12b86f1000e0f841b786b904fa01147df804d001a48247f782ed0e06401418192068e5723fc41f46f184a63fac18482551fea094c9158fea8d3b0c0c7df400786de001c12b869d0d6a0c7413b469d800e09cc8044355a00a0dbc12b920504ea400402291fb1f7d09ce90486b9200a3fbc3a891992006035e36186e8800f3fdc06b830901ae1fd4163900305623f9c35f92211fea0a5c7f5922524460d3c42587ed10820a140038273200a1a744214273863a035e3fa82c720060ac47f386bf24423fd414b836f24123fbc12b88db001a003c0148045009a09cc0248fbf20023f24232869f20120d547f5921f243a035c1a7884d09ca13b43f8900511ae19ec378872a86ab0564800869f08ca1afc903870305da1cac1f684e51ffe0e74141883f10821fac3f6888510aa11d41aa85910ec21dea903d0011f7e40148fdc51109da37aa46dc2c720060dbc9048fef04ae47ec13e4843a46a1bd442887fb8cf61fec46d47f586de48247f7825705e21fd49148fea8feb0bc41b782570fea481c13e47f586de48ec17882c720060ac47f386bf24423fd414b92091fde095c022827300923efc7e4830302b24014804870305da0fb47ff839d0eee0a0c3b088430fea0d5291dc2f124123fbc12b800d016609f47df86b50606401291cc46900ce14c4365849ea46f0fc47f552358dea0b7a919c769201148c639187018dfe1c04316522f8f8a1f8a911c2f12412488c7f752259fd60bc414b9209244a3fba916c1b7078148869108feb061248ae1b78257245619fc34083f106d60074176522b86de095c13e800d001e0fc41b5868f05d948a617a82f71f7e401402286b504f94886910839b244e0dbc80482570d721da413e800f06d1489e9048fef1fee0b1c80191f9863a47e2910c29724123fbc91082f11fee489615882c71fce400c35f828310821fb44259223a43a0b7c7df86f5063e4012910c36f1fee487e14b92091fde095c15882c71fce400c35f828310821fb4425921d1f7e011413e86b5200a1bd417b82dea43b02a417a82dca4130c4c9048ff6a43724044255219872609da42cc70305d50d460ac83508feb1fd442c4807a426201a90bc467009a1aec246521588ce013435d848ea42723fc424521181660baa907c01505d5145e2e483c08a23145c30c8510a41b1374289520b8ed20daa904c2bf04ae481c1c38276a40f1ae4804520584ae013435d8278a40723bc41d52018d4a00d413551ff8e1a02fc17640d78152035c3f5883f10920a0c16e839b069a0f841b28ff481af201c44280d702fa11d28fec70905d547ee35a91f98ea240128fbc6430be619c2396c3210e531ca433f872ca3eb094c02b8284a30f244c4164b538d5a1b9a087c6290a1d04360868015021d2d465a985610aaa2d425a9d18716a2150c5a951878ab615447ac4b598aaa1b6c8c34b5196b215245a851f380aa1afc14251f185ae0b4435786e6a3df11248f6c8f511ee21ea8f5c6db0dba33e28f4c8f923cf239c44951e58ca617e42bb8670a3c71b6c5c946ef8db634b2376c6ef0cfa1bb28f0c6530b1217cc2ed4fe185420a647f044c18ca6159c26c8534896f130425b85daa3bf1c2439f51dda3ba1d543a99172a3bb450c3a791448f6b1ed43d98698a3b746d411784d383fa009a266c4d30b8a1332382c7070e0a18b28ecc5fd03d1475e2fe81eaa3ab23248e9c907115d474645888f71049473e31a820b0cbe473641191cb920e2322851d0a3057e43128e4d013057e4062454c6570bb61f4431647fd8ffa22a229cc7db0a71471e1ea818b03d1471632a849709b2159429a45398ca615ac24b8538a387125c329856b0a691d0e38482ee8e831d0c3438740a38307148dfc82d122620528dec7c9237720d4468891aa37307cc1f341ed8e1a18b20f1c1ed0b92078a8dbc3f7017a0bb28dac1af03f608ba8d9c737021546c635586e6a35f0cd42ad80cd024946b632881f1234946ae0ff8228a3530d341d051a78be21e6a8d2c41b2339468e0f281e701260f628d0c64b0bbe18bc330519f845207ec0c7519d834a08628cdc6310ab213c28ccd007200a1d247f751978c96158c2f58664a32b17ac32e40b5816202d431651938d2619fc024827ca323057c1b4518f849e09a28c6c04301d1) (q (ReplayFast.packedGroup 6 0x1fae3f58862a59b495447848b9922622e42df527d8f161e3c34c4feb88363fac93e52cb8c224932964c6db21b94b1e3a6879c9103220c44052c59232229e47388a6a58705cc90f52c180e6071295fc17303814a4e328842725254af60669022a5770f4c0f152b98f0e46a295bc5e90c6a198292bc7c924ae198295ac415088946e61a691b8a567196421c91aa8b47062c2d152b18bda4abe36d879c8cbb179c2ae865ca55b04048e252ab8b1a18b2954c0b5004d4a9e2dc84b0a54b1e8c92652a382e2083290cc6af04ed3e160f887a3084a08347c29218a53b196494e52a18cb210bc94f805b04594a7e32c842f24ce22240fd8026a5271e8c949919c8ba317442ec929d885646aa924c6352491015e2c48056a53749240ce88d3043220de4418836a53319142ba867090cf23dc43352978c6a17ac92481c1252b232c40cc8f710314a4e8dd924ca5233fac10c528f920e24143df5245883a49149274fdf9fbe2442946c877088549a6934882ca51714a439f52898f5e1eb434c52878086063c92cc01d01d920d641a9259088d4a1632b87b108721f72941c1010a694a062c486470b4549fe2c485a28b3f11dc2cf527d834a48da93dc6a90e4949e6061820ea4ef16242cf48cf91a2233a93ac1f3041949ce10692719046205a7dfc1f1033a3efc10c51bfa37e0702937c1b3014b126c2ed40a38146002c052526d82e648462c19210a4d71ea43de52638c9e498a934c913118d48663279218a4cf19642179265836a08a2931c661118e244c90cc82d1222486290dc64124354986486925f91a220a4106525d83fa03e4113521f8bca160c90f486b910621aa92dc445119e4966468887ea4af231c92ac9131221494e1ab83bca4a30454105524f8c9e1e2420e87c8a49b193c3c484270f91492e21a81b52355486e20f921aa49317ac33052478f9249164888913248721dc222524183f21ea491fc651034a0d3421083e710de241c4178218a47b125c268523b920e241291bc651082e07e410c5235921222c42cb523391924682915c8b511a224343de52298966489e4578907111d22c647b88b0a44b160c2ef859723aa4682911c64f0f463f0c3e49221920a241c48a521f8b2e070490ec8af120e205a90dc64f0f463f0c4828907105e245490cc2190b7a1f22908c597116223dc412820ca41f1ef433091cba3962412904c1ad03cd481e1ab8410a3f703cc09351f78c221ef2803c8d11069400620982189fff47341064823920e208a7fac8cf11a223ea7f7c41b235a3fae2228fe7905a3f7e48988769f9306b43c883bc9f871e8c3de4fbf841a3e1e4168f859226208246bc65323ed22260fe822884d300e413448498c8e11dc2d0483f8be2071241dc4e12385200605991fc8fff01e441f88ff10011b3e36886cf0bb50ec612c86d111ad00d612c83d90762176c36880348e571a3c349816106d51bde349868700be0a42375c04301d91b0647d867791a220722cdc7ff107113f635b859d0ef913ee09780e681df02f431640eb81d6003407743f58d9a1c24907829487531c0c174400180023fda0edc25d03b50e9e35b8776850702ec296810700c6176a0edc15f070a482a02bc6430b4500d60358290805302e4175400788ca13b423a4001806a0ea41d3802906ae0f84000828307e2115c7f583f503b6401400380571f7d0eae355877680af0c542084007800e3f7c1279235109223fc22b80310756015a1fac0350052000422b835706ab0bc42084035806a0d54804437ba42620e21aac25d06f61da41b442df918a222215dc72b107100d601480071fbe3e147c3801d001e058401a82f107e20fd47f582f905f63efc80280ed050313f4285862c806b001c7ef815f1f9200d4014835d07c20004127828307e2115c7f581db200a48d442688ef107609a414b83d883b7115c18b841080af001c7ef824f04d620e447f8849246a401418b8de0805300041bb84570815000e24d802680033fbc0038fdf00020a647f3829707520974153835480033fbc000800307c20ea412e80071fbe48cc014828d052a0aec3669003200e1a8491b825d000e3f7c12782f30dee0b7c42688ef1076099c134836f006a46447e440298752097400b837706d1000e00083a904ba000c3448295002e0ddc1b2400384ba0ea41bb836680033f9c7f7825d000e3f7c1278f851f0e015c47f883906ee3fd41418269005200040018039006a00c48008fc91f7e119c0af818f032a076c0e681d50b360a04340876d0ed602d42ed80270936019c24684fb0c5a0fcc1028365074e08b2140c15f04ba001c7ef824f23220dac1cd83e107e20a047f5884124360b72141c3771ffd015e7f38fef00ae0ddc3754057909220fc12e80071fbe093c1cd8283050219dc360800500ae401c7e18ff505c23fac38480b907e20bba7fac25d000e3f7c17882ff05e63efc7f580b307e20b9a375c8491fde1bac7fa845908153fd60038fdf1fea0bcc91b4ff587c2001c7ef824f05be48da375c0071fbe212441f8fe71fde093c33b8285000a1bac1f092370ef7093c17982dc8dd7097491983668507001c7ef824f07360ea47f3829905050eae8048fe7000e3f7c41c80310d4a463c14e90031fee0a5c1b78f851f0e1aac1ec83df035a0eac7fa83c306e21e4c3c68fc90dd61dec2ce9000875706b435587690756) (ReplayFast.packedGroup 6 0x21ce441887290c3220c430461391a2184a3fcc8d10ff120a64688828912b234444a47ef91de1fba401c8ef1005221e4808886913b239c44e480f91ce203a2dfc8f70b7d211e47b8846917b23dc47a485d91ee217245dc90711752266483889890b7241c42d476392261d8a445c913117921b6489886c90eb21d4445481391ba204a33dc8ff0cf51fa647f87e88ec723b43b1467b91aa19ea45fc8d90cf5184e4618612917b22fc30948bb9182184a2dfc8bb0b7d1fe645e85be80131fe400447f38fe600223f7c7ef00114c0e3d581f926050a1e35f8251050d1976325865ca757069410cc65104314ea62f5865f8c96197a2cfc5f50c8e167a9d3c1a904511f3632787cca74b1e1c8d351a58ca2469294cc65325314d7e2fe935e91131964444402984b600a234ec2590d39200612d8800a4170974905538b8d9a477a3a1c25b0e8509f612b827c84f7095c13d448988ce1222247c467091d1dbe2c6876ea36f096c8db41638b1e058a13bc25704ed09e612b827884eb095c13a429384b20a4a14ac25905290b9e12d82e68ce3194c338429184b20a42147c259051d0a3612c828c8b4f16242d345a18b1216822d2c5890b49138e23584e28917119c245518d81624632246c467091914d632a8534893f11a424f42ef84b60bba174c25b05d10bb612d82ec85d7096c17545378caa14da299c6550a6514ee32a853a8fbb195c3ee436b84ba0daa1b6c25d06d90da612e836886cb09741b2436784ba0d9a8c8c25d232108b632c822c844f196411351ab8cb246aa114c659045108ae32c822aa5f317e49c54435886a4be28ffc25b23fd46d632c91b4a747069c0f2422f8cb208ba24cc4990bb54e8610b860f0a394e7e24b856d09a146560d085eb0c96071494a9194a73b1364289539ba59a1e6a9ccc03b01354e5e21d8614a72b05dc90f48938dc2224a9c9c655092e176a9c8c1e703d6060c969525d8cb249729c7c435036a0ef29c6c7110a214e2e32986450ae219c29c4c64124e94e1e0f89292a70b243444fc8d1113d48d62c1864124694e0e45a890ca46b1ef40be9234a703489c25552498c964922449c0770be2224c2de881d838a207446888fb0f3d4dfe07c80fd004d4df62f8864125f548463209210a6f706a495946618c9619829bcc7870f354dde3d48864a627067498948938b1217c437093770f3a16ec47c88fb11ce2344449881d095e06f423681650b414dde2f880770dc24dd60e293738d821e729b8c23503cd4dbe32285670a194db611a924aa5d71e0c3d192eaa6d723cc3cb53698792062c97053678ca2067410c53658c7605cc93a521984ae4862416c417252216c4416489191ee22429b1c8d324ea20ae441882aa6c318ec0b981bd24e249d29afc1a9046202540f249118f3a23c4489864f12221f2292dc64b0832496c330485791de215a9aecff50f394d6e3d5864f08461e243e452638c6a1eac0f9842524c616c42d791bca3731eac21191b8a6b3033480f53578bd21eac2129262a507196424b856d25054d563c3879ca6a7038401345958b0616529a8c0cd041d4d3e0b8931fa63e112a9a6c1710c76487a96dc65125b520b6328844910ee21ec48988f7105a23d410c934b8b7a1e729a4c82310f14d1e1a090c8a68b125425852f38c7e4bca9a1c75f268323d447b88e2a67f08fc8f2533d86621122908c17d242123160be820c8fef002446287f6a62f10dc98b533b8c6a07c494dc651253547f612d91fca67306740e050018ca2400299bc4dd0c5940063bf85bd20020ef299ac0c302a14cce03881c4a6632bd40668e04a65f0594106519d8ca2109c8ce532d83c607940d683d8a65717f404a815702aa02bc07680470086132c994c5d703c94c9e411880c9037479c40d5319a63223e245ac8d1116920464418810a64b019c08548a192262282991c07100ea2ee242cc03b01cd071e12d8858837b071c2d881bc903f207c326851f110622aa990c6110c0a083298fc1c1263b206443d45978b06178c0be863b0b2d167e2c4859e90931624424531b9102112a98cc75d11cb239c472531786ae241295fc5e5257d4c560d486590462089c0f581e701f2060496953138f521e0c9815311833a4a42987c17304194a463289290920b0f247e445a38b12168a1ddc3bb12094c3620b819d088a3f9c91b530b888a49ac984d23b10f14c1e3208171254649c40e053058f564c0e21291bd8c9e46f2977c5f125dd4c062f886410b0605cc2cb92ffa5aa1e6a923c64f248d4bf63d18864a5f7160c0b98596830b06340c28026a5f319640da81ff045d4bde36d84b0a5eb07cc95145d58bae17541de52f3819a082a978c4d90c59495e32586330f46495a457c639115d4bbe0e086c10f354bb63c185f125d719043de92e9920a241c96752e782fa4b9631d92108777241c47943b9877217641dd52e39052234448648af8f461e0c2c185e3115d4a9e9538796a37b46f410c52e1835a4b7e2fb81e6a5bb160c2cb524b8cb2492a936c6410be249b296dc83504314996294810c9fbf3f7c22346158c3a185493252d9886e494a96bc09523ad22be2cb88af116a241c46888f3122a24343cb87c70e8a1ee296ad1d311e54b4e043807b004d4b463d4922aa41f1e0c91148658c9617a4319920e87430e841f3886510df241c43748639226218a967c8f30f35))) (q (ReplayFast.packedGroup 6 0x212e381884a9fff05cc31d81f11ffe4922a89d3892a234734924550f917a4e92a86c0b305d5384e2ac855f1c25542e0208490aa1311ac31655078b2611b428755058c5e197aa81c0730db61b02a80c42103f2231c8c393aa855b1b741998071055953fe38682eaa9fb1c3405f82eaa4a717242e3842924a553ee022827ca9f31e0c3cd4091810a024401354f78dc61b9434c42df917e0b7c23954f58dca11e426454f3a96a23ec33b81c4a9e31e8c3c187b90f2e1d143e3547f81e651fc28f54ef8c1e13caa76c0f3042d31d638b8c74907b21d441e54eb8e721cdc34c54e98d661232a73c1fd0206089aa71c6db0bda1e0c26b84950e6a538c28d519d83e24672a72c5ed092a03cc29094e3a9aa2292a3dc7350f464954a3d87cb01e2104c11654e183e20862a6fc49f0bb54f4e0d293d2a9bb240c3dc540581e65012a6dc89f1235536696a8796a9af1ea444554d5917a1e72a69c7f911f5534641094cfa30e2284a43d487042d533635591b129971a243bb487387ce21cc48754c9a956531e8e68660a98b1d9c3bb54c38356027aa60c0af01cd52fe45e879aa97b1ec43ee54bb835a07aaa5cc4970a6552de04081ab03c952d636e879ea967208c91d93dea963191c2d0846d276552be30684f2a95b22f444893b2a8b7516c27754ab83e20832a54c90d119e198aa53c5c70bb20792a52c0470915528e2ec81e6a94312549d753f1a7e24b72a4fc48f0d66144a379c6f311155276934865ea937024c0f154998e221452a4bc09303d55256290811b0eb9524e1b0876ea92317142eb81e8a91f224445e92a6a91b17640f5548b914e2332a44c1a903d5521e2dd851ca90b15049d7548388da133aa40c42103f24eaaa3fc60f042d51f624b857ca8f7495445087a30e6a1f1c2dc85208e4f1bf4393547980be0b4aa3bc1a1257d51d621d8228a8e7229c48c87cc903f0674079881f038148a6237863724521652a38d2ff25b951be03992a6a8db011c246546ba7061ee2a34c51b258a1f1aa33d26f05b151960ce80f3037e518e40c9416a8c3474c96e545f892a03cca2e9416a7834f0496e545d912212c2a2dc60d0f71516631c817725b9515e0da879108760ef2a09c46d02ca1682256d413095951560618514a8a71e4421d87dca8a316e43cd544f89e6227441353d383f24f4aa26c05b0139512e3d194418f0651028e3c0f3238d512604e9447802e063a052c063014951160e094438b7a1e6aa20c7350f8d50fe36984cea87b010401d851089e3183c278543b8086039aa1cd21d037950de26d8698a86b4bfc2cb54338f1a0d6c3b754318c1a1f1aa17c09108fe132a965d18724aa4b2c8ce542d922a50ae91d93c4a85317c497554278f4650963c187c68d83501c3609354a84707fc1175421803a063aa0fd2252801507601d850ea8371aac8d886890ee9489e25992270b254f660d893d8a83302e48fe5417906222948e35415a80e1b049d247fd8ffa2432a09c5bb03895046388875aa81f1eaca06c7830f9114be382852f09c5502e24b8534a813137428754078342071292bc78324ad501624a851ca80701042455401a4de0272953c6db254d4ffe3588724a7fb136c31653fb815e03b28e7c1b7239d4fe607d883aa77b4ef410b53f7833a07c410b53f58c6a19840f888c727e7461c10b4f879f0e085a9f8d1d3119219829f7c46f0b2a13bc44e88b2a7db218c95c53eb9192197a9c0c63708de4e042ca53e98a361d5c9f3c7fd11d14bde24a92f6a7cb06bc01353e38f061e8c3e453e1844e07fc21f53dfa6421ef29eec7170eb54f6e48487bca7b30d640b153d78d6e12329ead2d50b251df626c85328ef31df43408778a59f179431c92dd243e474c2de92cea7a71eac21091bc89471e1c2f285830c724e9447888f31172474c2518592a7a31b6c8b653cf8c1e14729e6c62f0cbe475496e52b78c7e05cc95f846f256d4f2e3fb88bea7931ab424653c78e8a146a9a5c819117a17c49a592bea78b190493553c38be205cc9be93c1a43a06fa916c28924594efe2ea84caa77b03c499a53bb917a4eda9dcc04d0d7609f29dbc6db0f3d4ed644888bd0db64ece25593b18b721e729d7c4d70a354eb641188e6a7531b4c16c53a18c6a4ea29c8c35707714d5e025848ca53f4a7c06a531389b214d295bd21d0b294a8e39a851a89131ab424452a189ba009a94fc7ef10114a5e24b84c8a4df00f402085a0a44b06dc900c0610bb547ce0b285a4a3b701242d251cf8362009a44bc5430e2e13bc28d88a1112d471e32693a0a33f17dc9c84fe1836a4a7a7dfc1b525413e163208f849227192c94b49078ca23efa480c65923b523fe32591ce91ef19648cf48f583f24c4a477c1f926ad23b6317922491cf190495142698d4e09a246ec6411f85236632592b691ab196493743a984b60ea2003c6a3000d0fd612d83f491a30a7c7f0435184aa0d42461c2a323e523061279200910717dc8e3421b8ca2086a332c64b0cc90d4e12a8352850b094414242e184a60b8216ec25305b90b8e12982e288e71194239447588ca11d2133c24f04cd09ae127826a8a3b193428e45938b06164a331c64b0cc51f2632787c8843f194410f42178ca2085a10ec65104391f2e32787ca8f8f193c3e347cf8c9e1f3a291c64d0a45148632685208a37193428d451f8c9a147a132c24f04c9) (q (ReplayFast.packedGroup 6 0x9e27cdcf8d1f360c047c85659826e0432401c8031099595e0fc936685931abc1649655807e09e23f2c4410fc9037606e8026aca710942118d4681a7034c135565180be0a4ab27c6f505c14dd60ce9374ac9b1b34147564b80ca0a3272acd171caa03cc58443518b360d423e0c03d013d1bee02f82908df31be437d93ab0f814f4e3c493d2ac930f1c1de40d3aaea034ab23c6cd05211f9632b86530fc959161e481ea8e3f1c7c34c474381721d0ab21c1f10c6a082ab20c5e90cc954162ef9504ac7f1b3434e426580620992b1ed1b508aa089ab1dd11922ee0a9c8a4528b8dfa1b34945518f8062463ab1cc5fb047e4a622a3c4950a8e1472b1bc5fb0482079a8add08b22260dc48ad5635a22e0dc48ae56338dfa1c8a247c4c30d5a0104247563182ba02dc01355e18bce5782b17c5e70cc958b6604859f181558ae03295e6ac5338dc9ad8e46ac4f06d4217823704594ed62f693b4ac4b1cd4951878928e557962fb8087031207928b6d16f22821d448b64dc78dba1b6c6e350cda1ea43343a890f0931b1b6c4c655c1827a052428750fb8f0657027f1c5e90cca57944664fdb8dba31826cbc6db1b2d3f667ed82a705420aac7ec4fdb9fb60aa414e8fe29fb743ec7ed56238dba360ab10c03d0141099e14e8266ac3f17a42ab95528443088405b810694d71b6c535561d8032006c93e5331a66231c2b0dc6dd18b5586640888d2ac2f08cc11455eb8bd257aab0ac6b904ed584e06880cb165d5276a4e8216ac2302d4a1d560f902e208c10453eba39a083a88fc82327d5441e883911f05ee443a384c70905d158360468081004d43ee15190faac1717a436e935d0cc15446a8892f4ac130b0413a485f86e6497c42f5607803a0652b02c0b5008e039ab01c5e325cd5806080873eabff1ad413b55fd80860652109c63f01a20842104c2090c0e084aafdc7c517ed4ab6956865eabf318c432f55f788664dfaafac6310aae197aaf9c5eb0abe01cc3329295280d57c602485a6abdf012402685a0abdb1a2c348873eabd74d7432f55e98d0a004434b818f0eee49faaf3c2950f1e1b343ee48498bea21240b2954a84ab094412a83a2abcb23943ad4dfd9bfa1c6438b8df89bfb3b0438d8dfcaacb559446455e38c12146aaf0c6330cbd577e41988a710621944aef481b8be21b6c03981c5103612caaefc0f3092a16fc304851cabbb12540799416abb717c40e055d98be2540aae9c63d2ba5575e306851aabab22f495855d38f461c5ca2595d1a51e2452a6dc4d70e6a13cca6d87c6ab9f17cc32195c70ed24644ae4554b8f0e552aae6c6b10eed571693b95c524fd572e32385a6ab931ddc35b85a0ab8f49fc93b815f2b8b012c0c755c38f4657063cd92cd0f8d56fe2bf95bb0af956f68da95bd045e2404314849d0a6956f62eb81b30a6a138401355bb8bea2122023c043008e16829bfd5ab26fe134ead5822d045606cc26955b9811201f4013431f808a0c7aadbc7290e3243daadac0af02154ab632e85570ac615345ec8bdb15324ab45ee55b383fe08aaad8c5c90bae133a7fad3a51fea4922ad7c49d01fe14d2ad6c0970995551e9ad886b2a8d56ae0fd81af04514fc631793f0ab5320f4239486988420694ac081f910d2401c10f55a7885608aaad2c1af2539568e3cd83bb0f8556860ce951caa93165c0be834d2a91567e4649248ab3b14a42be559b8a82566626b851ea86b178ca1a5583a97e20c29f7d5812b0652029f2c1b327c94a8e2aa84d7092a4a8a9e3c55509ae4f1c9f751b9a37221bc48a935aab2f178c2f68c18ab2b06840ce8c44ab271e1c3c18cb0a9a7534c3ce55918bf215dc268558f8db63aeaac6c63b03424b0aac5c1f126cd562638b95878f521efa97fd2ff0b2556060d29580ab0b138c3165583a00e21a2ac0c421257155fe3199540a757184c48651bf834a46fc9d5557d8e2e135c9f45465892a5192abdc639245748ac96e5579822215bc08355778f5e1f72aa4d54906e555d69018808aae71c743df55718f0e1e0c789556f809255b635c827caad755ac68984251c5d55ae21184271a2955a604b84cc986317a4618546580e65192618c5e30be230c2363c6c70d8a176aab3c5552451559644c84f2863f1ad418f827caac71e0c3c38b38aac306840e0555f9e1635e42138f80aabb178caadc63728e155662378594aaaf4e0c7e1539b8f464e6c3e455558f061e1c78655538f363fd432f4bf78f061e1c5fb55518be222f440c879d0b7a0702aa7c00d05d50b7605682dc86230c440e3486b90d62472aa6c5e30c7251c2aa5c1a125dd218643088fcaa9322d442f554788464ae2aa2c5c90451550e966935aaa834ba4935553f8f0e4c02a9ec78727364d6aa9dc1f30c82083a806d00d1f82047482b55398ac6198aa9bc6350bd2531aa55c635295554d631a88d9239a52aaa99c099079e06b48eb550baa161322a98c171038154be3d18425278a48843e453058f0606740f89304aa5b49cc0df552ba3aa165a919c0710379065e41192328327065c0078192aa5301bc16c552782e6244aa92c6c90529548e9e29521a47620ba9e0c00d013949460ce81f10bca05cc31d93c125ba22b445b91871056494410b551fa4761ef2a8ec1711225002643a8008aa3702e40134085810a009aa8cd1a11192474c9be55178e2e13caa8ac7a32469) (ReplayFast.packedGroup 6 0x5d6e1939154aeb30674a7657578f52535ca6e5755aba24f8aba9c5c30c595d463b49728ae9f1ac435985a6ae9b1a043478722a9af1944a6b574b8a8257e2ba4c6b504f946fe21391beae8f03fc0aa574589aa502aba1c6b904f54e6e3c1939aae8319dc99c573f8f064c0ab9ec655092e47e2b9dc6e10c6e11bc89757398512009ab9bc6bb29f55cd64819255254951e6a3c82d8ae67472c93557318f5255ca28bc5c70a2d51e6a3c809ca81f1094a07572f8cfa0a52b96c5e90cc2232c45e8819288951f6080822a899f133ca3e84ccae57125c07d57298d721ddab93c6b12aef58ccabb8722ae4b1c743dd57238e3a43dab90c05f05295c7e36984d0ae3b17c40e2879d00de1b4c16b571ba4de0792b8cc33516255c5e198833515d95c56a06971387761e62b88c8e510f94c0e0ce9302ae1f111494888792e1b1844a8f570b88864c243dd5395aab616f49ca57098c7a5624b83d309088d5c16005800d020d48f62fc856b247920d641a821cae070cc419a8a92905b07e44165701a6861e72b75d6eb21815bfe198832b1b05490e984844a9fbf107c921918724aa3f7ab7ec32908955be620d819d2cc64e9447888fd230e2204b7c56fb883e4a443089246adf3087408d8448a37f06840e091bf102a184492a924cadef433c3379152adeb045410b56f383f2105c96d56f1a19619bc8a856efa95e1efab74d6e921bd52be30294aeaddb0dac1e153958c6e4e52042c5f90ad6125c26484d100820212a06c7170f753f7e20f940d0c224d9a20cc4191fbe5aa2b75c66f22815ba6337916eadcf461c92a821b0c225032b72c5f10f394dd62f89374adc707e47ddc4172d3d3ee626b84952d853eae7d58fb90e9a3eeab70c4690b16176a9eac6310cb94e8e06c80df004d44e62fb8183274544be2f193d486bb0d740b15107a20e44bc18082f3227144be8ac82fb225d058e0d38162adbf17042e781e6a947171ca5156dd835601b2b6dc25d04b20efa994c5c5265159de04a968d2ced5b6626884cb0d5a1242b6bc5fd03ca079c04c83d890df245443783e6adab160c31b88ba932326444c980269303260c4c080269fb71b6c7ed56d3831626a2b22c1ad2c891e663cc85af0f3d48a62aa86db24515b3631b85e32d995b462f183310dba5b3e98c94b4ad9b1b6c23793d5a7aa1e7aa6bc1f929ad5b2e0d68093079e07aaa35c5e328d526a61ea949a934b26944d48026ad9319445948b31166e56243d481f909ae4eaab63c1ab01060792b62c09907aa078a911c4192445502e2b6940aad871e0c3d5873528d15b061958442ad77150c26b87170db65aeab5fc7170db6155426b849527d1488e3c1863724455af62fc856b0ce1556e2f881772ab55aee2f6863d08de52b444d84eead7308b411585c90c3a19c2b5bc63d08de49acb5ad3830b255ace2e28670ad63598423696af8f3e47a425556ad8ade19c42e285c90a6a18a41134ba98dba1b6c5d451dd8f0e582a8b6d1dd22d9570e3c195c2ad5718f4ac4523f83f248fa9a8c63f26a154c60d09530a66717c499955678bc2559ab31c5f1282958f62f894b48d8317c4360452f8c3214ba914c5e124514e062f09380a76f179c9db43d187a2598a350c6ab01ad06be0d7963c84cf1a84133542f8bea50bab0bc5f126a9501e2f894068ec716143b1521b83e2486a927c7a3249d58260d49616ab2f00fcb0454758be2565aa2cc0b905cd494e1e292528edb06d4a3a42698bca5162127c24f04d1001e01980068ed71dac34786890e7e1db43ee48af8c9e22bab4cc1a92d3159862f99660aadf0e5cab756a98f561064a0642db86960fac16d837d06454b0e32092c2ad4f0f340d69636ad4b178cb4856a38e6a575c3e556a182fa2762b4fc83504355a7632e855d119a5a6e472875ead3308cc94e51f98b1247e2b4bc52b0e7d16de8c386510f5248dc0fc85b711155a56316852f817614ba96cc79125b14ba63c192e91f855a4e03084b9093d225e26b863d112d5a46908861124695a3e0ff8226a99308c40d481eb24ba4b4a4ecc62f0bbe53222a3c4d70a8d274e4e989d90e3629dab46c68b0d061ba2abdc5df2af5274e38b871913a5536e2a194daa6df119c235936ead1717cc3219276acf311ac34884690d1615bcb3c568988ce11ac32285750a195a1e23384690d161a0c2fc85770992132c04b86e8ad0b15ccb35568388ce1a5434185f70b4249dc0c58776ad034e0c3dd567f8f6e18b2b3ec1cb0bb559ee04c9676acf31cf4299561f8e7a14ea87fc6db12b93fc639a8a029fd31e1c7ecc6312c3d23467ec8ff111a243fc1528fe8acef119c23485fd099d59d6ad891d68f9310943e496738b7a08621fdc3fb0c5959c6b379135060244aab37c2f305f64512b36c6570b1611a4b33c7912ccd59ae2338469012a17f42655123a072411c17b90349fe33f647f8910b0536448ab34c62f27d65412b33c1ad0bb559960da83c0acc709b419b82d881f703ec2708534a78f125431f85ef08de05cc2ca9381115a22849e3546b8c7251ac96e53dd8ab64f72b30c6430b41597e06580cd1a155976005818eacb70cb4b2d47bb8f7618143e1565b8e321d6a9e6c5e92799550e331926904353e462f8954326a9230e4fe89ff0d310c46059831084a30944461459b8b360d4a7c7c05f01353e367c68f9105e63e3a13cc6af008a)))) (q (q (ReplayFast.packedGroup 6 0x208c10b92f3041603c459280c30aee025c0a754618bc64e54c1d8b86a48f5f9c3ac4dd18f06107c275c7a3248d031e27580c70ef25bec73e8dd124865c5419a875516663e862bb90ec9ba311043bc87e31f423e7c2fe81ad2a6610dc3c894bd0bb64e4c3978493281a490cb8a86dd12061d54c158dd089d7031c67381f10c7e3fbc78595331bb252fc7c084370f2252f439786dd0662112c43c887d10462394107875909d61d723bdc1652dad031eac183e10ef21104a308c7b08220bc438b90f706420c3c18b831d204e42f486790ab018e0cc4132837b0ef55186ac187790c6e178cb4894612df632b438b940d24865c542c3874d2b46240c3aa97f5195151862f196911f3e3e8431b85fd088206b4a9987e3086e1e442ed9393297a124c397982309ae60f429e84bb0a360794451816528c160f62a190ecb04731941989242ab071de42f1983d3046327474a91ad0f0e560ac11c5e33076608c657583d8bfa06b4a998e2b1f3e178cc1d8c6b297e33b421b8791297a4e4c3978ce10a865b42c1dc1f125cd60e622098378cb61f9ac1ac41708893ede7db94d2b00b1c5c2f686db30095c062f69700906b106c0d280f310696016c0295889b8b1b6c6e258338dba1b6c6dc58318836069441a582788de609ac17c49529a551ae0b2946aa6870cc436e9342b05b16e4481982b91424ebac14c63708de1b6c8f7580789ae601ac11c41b3045609e2f186370b25609613682d8b0471e1c2f1879b304323f44408444b03f06acbc65343a6861e7a24cc79309315b3e36e83332d9d60763c884372979476632b81ad0f220f248fc84b923b147be2f691eeb03706b41e781e8b00303c4c0058198f0e568ab7dc41b034a5f2aa5fc41f0f065bec22285b1297e21eac0bc1ad01320f3c8ec5815879e526aab9c63d2ae5542e0fc84172a165f1e2d89290aa17105c0fc93b3888a4a44c09887aa3df164c45991d323ce23cc9d948bf8dba1e62409d1ef0f351cc620b930a8e1b1c3427145b7866a112a2c2c1f9082e49ac48191870b0a16da2c3c7170ad6125c2fc84e506de490cb8a87790da61d548c5950b0d6613222c2c4d51026086a019c5430e2e135c31e865103f21ea493597571206243448485a90b6616d42c2858711425f1c44f88bd0f2e1474399873109de13cc36b80f501ee22fc01987f6b02722f4a215709882e5c22c08c75f301f5fc4470448988de122291bc7970b7a48dac06d6b50f75602e47093dcaa435484a4058098b7a085ac03c5450a39601624a84d70aaa240c486890b1142227c44a88e50a3a13cc9a2875f300703c4061806f30030c940a657ffa48638f2a0ac6db2c2d128e251941495ff1c5c38d8afeaffb19f439f57fb90f6112abfcc77921c55fde2f98056afeb22842dc93aeafe717e424b856b0995000e2348002afe348ec3dd5559865237d29c0c6370db655649c091d30b725fbe47992b0afdb0594b3057eb8be6011cbc857e98f0e2caabf3d7110895542e2b584970bf2542c91e57e5866a2d52bf1d0e921b60f1c376546380e603cc24a9463107d490e921940cafc31d3428d57df914622ac91d88370f7a184410b57dd8db65c52873c4952d611226873848921d156be2d988baa45723cc44c84ee903b15bcad7481381e2470a3f9c5f100e61b6c40e41f78ade235a0fac63d2b461eec2da8909117a1e7c0fa84d72eae1b6c78a41f58db63d2a0bfc1772455016602c81f503ee1fcc409817eae031b6cb8057db8d521b9ab98c3310dba20b2b6ac4d72da91ffe31e973080ab094402a87feafb3111494897d790f21844947407d80fa009abeac78f0fb95f4e19c8150afa3106cbe7d7c908895f3620d8e3aaf9718f4b8757c9aa1e21eaab4c6db0aaa1d7207fc56d2ad101f68e7828900fa03fc24e806ca6831e649a08756af8f135c450888b0b664ebabe2c6850d2e1ddabe1c1570a520532be0c2ef0645532e33e94ca90e721cc93557bf8d061a543bb5097a11242643a89096af7b1a2c34a87952dc159fe34a869108d659fabddc6850d1a1b9abdcc6830d161b9a363c6c70dcd587e34584690d2211acb0f57b78d0a1a3437457b58d0a1a3412c82570dce0b4aa38c5e328e15ece9208f08af63016c08357af87820ee43c6836aaf5b10945fd49118f061eac2128910af570bbc33f86870dd15ea6024827a898b131437657a7812e0b5abd2c0af020d5e8e9f78f12af431b7486e579f8cfe1a043db579d82be0daabcdd145222e0bfc8235799aade5e5e90b968aaf2b1d943bb867d0f295e4e146828f00d21b3a9e4d3c9299a5a2abc8c5f300ae4f5cb30448d897e49bc246578fa2f645243a89176af1b126c8fc578ba3fe18b2bc4d3ef1e215e1ebc3842508423c42bc3cf45084e3b82bc2c2d905a21b248d8578380e21b74360578186661b743af4dc58dba3712b4dd69b1215365e36e8d96a79312f49e4577fae8223eabbec5e325b951ae3d4946aaee71aa4bb99198aef71c5cb745779917a1e7abbbc6b504f55dd635594cb0dd15dce3438722aee3171c2e483bcae7317242e383bf2db65ce2bb7c7670f6d5db633f868f0eed5dae079851cae9b5d34ae65769833a1e0c97757678ece1edc33f94c4aecb016c04d57558f465d52bb1c6db17f55d863c387831b595d7e33f868f0ee945e68a291730e9a45e2baec32d22895c86169972105b1) (q (ReplayFast.packedGroup 6 0x308e1e78e3890bf110442f96391cd9217e61183df25f215d407183391832055c36d877b859e43ca276c1f109da07c4c098fef0c824ecc46b844108265f34c01885f0ae215acc298ef901e60cd4225887710f2461c4118217041a06643bd58538c82195c3c881ad23f212ec9948165297e083242fc1f11fde604c32093b308265f34c0188d70a7a17cc2c4885f0ace149477697fbb0863f9e19a97fa8a4b195c3c881ad297a14942ed485f8b1219047f781f110be614c2d885ed1dde0cd4079844b1fce085ac29cfef066a112c43b887b230e228445e98430f363bbc2de85b9238d612e30687bcb007235c320982d300615c4586582d8ace2c32c01c8d70a7a17cc2c4885f2fff2cb4c238b3090bf195c3c881ad297a176c365849f244a01ac99483c302ca0d2c42f57cd882607c4c098fef0c824eccbe397cd297a1e445f692f9066a2fac225984310f55f3646b853d0c82604c39797ff2f9a16c42d685ed2fbe308497c8c16afbf03ccbef8520af9b14f4c0997cd0ae2308419a844b10ee21ec8c388a1117a510ca3f57ff8ace2f2abe6d813066a112c43b887b230e228445e98430f36305c2de947eaf8f235c29e8aa325f2159c550984715494ece46b853d0c8615d48f2856f26225f1c21b93b2af8f3bb4c238ef8a767235c2b7864323ca15d42f985890cae1e440d694bd0bb657943659791093e0594035820d078620941a5885d06e54c4660a984718412b9e20b8e4c874f16841d3927e818f031c6e844edaf8e4eca063d83d15ce31ec57384ed018e4c442c3545b8e2e18f4a2d57cba5c6083aa68c8e512154c4646b853d1fde07c431e84e526225f2ca68856b0e2e61143dd8b21121a135c414889f09de083423697eca9a353442bd57cbb08a2c5aa68c4370f2252f429291e1033206b47118b030fe62f02988c8d70a7a3fbc0f8863d0ade15dcbe694d12f964c42be6ce8f308e3a2abe5c41311ae15dc2b7853d03e218f43c894bd0e5e53440ce85f12f961e6447888f311f623f48c388230cee220410b820f107e600c22557cb8c7a1c5c36d87bb2b4660b475954d191ae15dc2f997150db6365cb658bd895cf60f4220983715cd490e452851a95cf13b4be5984b2f9a13b4b7d80c711ae2b9c9219715066a1b6c55c857719492b9e06388d70a7a17cc27696fb2ffe15dc2b5985315cd520e07984d729a2083a573d8132df618f438b940d24865c5419a8331120624343698a9b16622b9c450889f09ae02649d784ef0926520abffd7ff30a7490c3a69714afff235cc29856f2ffe615619a8b04b0a7235c29e982b0c7a23cc45187990e2e1b6c77793af0b5a16e4ad1584b89da031c21b8791297a161c46b984b03e2604cc1588790896614c2b7852523c206b419a8a96b0a710dc3c894bd0be618f4a06890d105208340b2805730a3532cc26d76d0e7d612e21b8791297a1cbcc1c844b30965f74641584b91ae14f42bb856b30966134a99984f98b20cbc55a584d89ae503419a890312122a3c45088bd0a3617c4a28584b866a2b0ac1cc879305748eca0657cbaf96533c222581383e206742f89306a99f21eca27c5b1302513b6c1c84410fc6031cc158ed111ae14f464e863f03e2190ca678eb90bda1b6cc248e95086e1e44a5e872f289e2c942b78ec709ae12549f4851b114622944118891041e13b42555849a35a610c41854cf8a7a07c48f2856b164a3b1c066833509ae03cc09294cf101560ae0638e8311ae14f464681f10c7e3fbcc1e982b308a2cdc2bb856f1dea3c14c23c5ed0db6610c24a96b1104a4cbac22c63f301d60f622087e2a76707c49d9582b818e235c21b8791297a60acc1e98450ade2c4ac22c0c711ae60ac31f81f10a7a190c2f98e670bda1b6cc21887b104a112c106833102ca05c493f96b1299646c424a90dd185a0f3c6e958438db617b4bbc583d8e5e07c4a278e66b057190c8f28b130c7e07c4c07c0cd041e52fe41188790b6d51860b281e4818f031c6e8c4410815031ec1c80c68b0f11043f340c78b0e031ca3094bf1fde60ac75a8e911ba23b3c21b8791297a155438b86db0e5e603c3ab582b8ef2031c2c39461297e3fbc871956930560f3c0c9907702e25f7460c582bafba3bc2ab4c6ed1b8a43caa5fd7dd19a151862c380c71efa3d94673982b0bf607c47f78f0b297e3e0421b8791297a1cbca278b672d96376419897e72ad1513e31f80cd066a083cab488e5104d4ade87190f3079e1bb22c3c0c70ef2513c0c985e30b0e41dc95b969102e65b345ec52b798f64e54b668b7c8b0f178c2c394611d722f8c0ce92b6a89f178c0638779289e60f40f896911fde4b940b28e290bf6610cb668e8ab08706b40f383cf30831bb487986db1c4560f63bc944f018e60f2c1fc6db21e560f6b7d90e330760f3cb668ca4b0771bb47ed90f2a89f031c2c38e2b1f43178cc1d4587ad9a334a063c587018e389a553c0cd289e4d42063c0c70b0e60ac0c9877920ee39f4644817124865c5419a87551f422a9ac15cc331d9a339c0ce817103e2608e31f97f5a4e6576aac1c46d0999161e06381932b061de483b85872daf31ec5c2c1731781161e31b85e32d224e54b7d92e9170a2ddc5c484370f2252f438b940d24865c542c3872f2b46240c3aa97f51701560e31b844128c232747688be302e607c40ce95db20e2205440b83df230e) (ReplayFast.packedGroup 6 0x230646b86430c8207c44608aa3066a112c43d9843182a5af495b8c20918314f42b7857726210d4646b853d0be619040638dcd08260d442f8987102ca015c3b988c12aee1c5c1c596e886a3235c29e8dcd082e0d447f781f1018e61acbbd8717308a5fc454d8879078e5c0c225586bb08a2a72c23c4050e510d4646b85770c823fbc0638dcd0826105cc2385f130e20d44460c77f0e2e568a1a8c6430be605942d0921700ae1dccbf588d70a7a0dbcabb986b20364284b74838101a223041a890d0b0e34ce49388f969b9b07c46e6584783e2190446b853d0ade15dc063841730e22ffcc238bfab0e3235c29e986d2ef561be5f7984717d55dee20287292ef561b61c4986b8be60e2c02b58698bd22d9a7cbc1f11f2d619e0b298658c725df2c00c1f1041e085c22580c33001031e063983cb0c71e6431c85ed11e623e48e991e72efa4d140b2806f03c9618631c858324d6240c48694d72a0f22d426a9506a1cf1b6c873585f81c61442c2ec4770bea000c03f84cab0b711dc26658598bda1b6c24a858329a5615e7768e0530a71b6c38c879930930eec3dd58318c7249aa6e0c6dd0db63702276c0e302ad031e27680c71c5560be4328e28aa6b0594a9a56b38f525c1c3de477d8c8a159cb59877cb0430cd4079969eb007473c99bc273266d5f9e2b38670af9b15dc46b40c7818e161aa85c4812d15031e2768c7b018e13b4a858e2503e2190436d879911e623f4411923b1102083c3dd844b01861d4c1928331066a3614581857502ae436c16790e8ae8323c447988a12476554e7b8851aaa1713b4a8592f91c45542e27680c71c494ade19a80f3089621dc43d9187117a308c10b5243883660849bc4f978c8208327b8c60d0c061ef25b3c6330cc120d6319881e89db13b42c3481f8bd2554a276c4ed103e031c41a92f916ce58e432285fb0ce2159c7b8984310f660d42db8b469ee33ca4bf28b551ec203ccb714b67a5f22d9c2f686db1ee2542c3cc8c051e8223ec0bb97409ee34be45b388d70aea610c43d9835168e600c6024b679e524c3460e4835aa163cca40fc4ed103e17ec7b892f92c721914338853d0ace490c3bc92b7106a1b6c7cb841316ce0cd4bbfd71708912d9e2f6865116ce2cdc5b185830f0e0694c174f97906a1b6c7cb971790f65b4645e8798a56f10dc3c894bd0e5e5b4436d92b6ada33d94b6890e3079e3722921d243106a610c43d8f9708265c642244f978db63e5c19a84492e1f106c71e4f978bda194459b8b630f0e106c0d284951f2e534a41ad7e516aa3d8441a8ef4a487162432b84370f2206b4a5e85db0e5e48e4365849f00d60f041e797172e1e1b6cc219242ae1f1bb45aa8f611b9203cc36e905a9ee3207c27680c71ee217ec2c488d70a7a5c3c2bb856b16be3dbc19a80f32efe60c477f577f8cae10dc3c881ad2a6652f42ed8dcf0e5e124c36e93e78eba4f9c290570f8b123d6c36d984311c65c3c77f984919b55c3e29e84370f221494a5e857b0e5e5b2c3ae83311b9d207e27684412efe5f343bc881f07b6438a40fc4ed2efe4be4be68779086e1e44a5e872f103e399c36d84412e1e438c87983df0d860b34bed90cf0ea643dab87c77921d9207ea3a853d0aea159c40f86db2e1e0cd4bf3875cae1f2d9cb878aaa903f51d460e8b551ec23d940ce8177243e180c40f57cda5f2235c29e85750ace5f34c2997d115563074a678c2cb0a73bd459b8bf5300706743f957cd91ae14f421b8791297a1cbc73386db3086238cb8c875caeff13b40638e709ee33dc47d08cdaae1f05dcbbf8798a99f03cc2f6878708360694aef821ca8c70674a31531b917e0cc4430d31b11f9217e0bb92ce8ef74be4a6788d70a7a15d42b3877b066a112c43b887910f6461c450923b117a610c3dd879918463c8c3a2947e8ef72a7459e8b410be24ce436d849502ca5ac2276cdd11eda106c06384ed10be1de43bd886121c65c3c97c983b079e31f2b87d0e3194e5c3cbe657df910222dabe6c3cf30752186b1c8c848ef7217c3bc84ed018e1dec0c9907710c24be45b9819d02ee33443f98ac48ef7110442f877921c60f7c27680c70ef54ece38c8dea8ef710440c9833920ee433c430857501c643b40ab87550ef5218666c817716fd217e2768f6d0836104c063885f2766218497c970f994e2b04a99833518c65b3e22591ed117d21864308ca52ff62ae2430c5f311ae162432b8791035a1494a5e91e10d96127c912806b03d607941e183cf02ca0d2c7ed837310c21e629d9c85f0c8617cc2768f6d0826031ca6793b32d7a4be45e585f126720594b3080570d6e532cbb687770eca55a639f94bca767235c9d98b72a99f205c40c87f5247621ec47e94438f76112c3a88798a76706747b6841b276632943f98ab8a767067429e8f6d08261e44a5e872f190a159c55a83350fe6112c6678877230e2284a3f524391c61d7242fc85f1edb111443d88bd18465c3c3039290984716c4a21485f91ae15dc2b785750a7a13b406384130836329c3c894bd0e5e333466b885f30861254301924290bf333466b9843092a2294484984b0a3513b6063844103e25a94c098fef0c8213b43bc90e30822217c5e78c231b9b1114a679290984717ec7cf90e30cae11042098c2307b255a43c881ad27264be4a5e85db1eda2d6c6e6872f09261544bef85b12d9d))) (q (ReplayFast.packedGroup 6 0xf24904404f809e19d4644477b86621b7422497110ebd19d63bd804f818e03d42fd87e50882162446b8643031619d42b887e32d0659843d884830a0213d431687f90402080c0c5927f26d20e2c0f381ab009e26044c585ed24851fe610188d70316598428085fb0c8649fc2b885670aea4da410a8fef0c821fe41c581e70356013c0848a212f7628a436d80f320b51fe60f788d70ae2159c2ba853d26d25ffa3cfccab2df633623bdc0f5018e3fbc74093171c7119d607a80c70947062c46b86430bf6598493f86b7091a11c61c581e286a70d4c33a826a86a31f14c1e432f898230ba0b4d1872001055610787bb01864e3207ac35108821f8c97c832f28ea0554251877b018e4c345628639033a4be407a8ef91c8503d6967816902ea18e42c1930d033a194429e85671e5a1b6c3f991ef0f3e24a44968b4108e223cc47d88bd092a48ec3fc94170f0a1e0407b80f527961e9c38987b89e5b4be47214ac5a5f23c945a186db2a061584a0d8ede8ef70554251832f179e4be4a3a863925f22f1493594a1120624245509187117a1b6c91b44a382aa1dec97c832f28ea128c986819d0aea4be465d86391df232d2251c32f02aa15d497c94750c8a3cb20aac77b25f20cbca3a80c716e60554a318ac5033a1944b718ab909462afab71c19d0fe65be46524ac599a22b14a818caaa8c7067432292f90f2210dca3194bd0b921cbc338853d0ace320c36d87f30f3e2b0c24a974082ab031c0ce92f90aea4a642e4946302aa18e477c924319493be636d912f0f3e23ec33b883f094e3be20aac19d19a232ac36d841b26f21b0447888fd00de461c440821d089203c41928154a8c74b649f3838b30754f9e1e392d8977319dc41f477b865e4be406387e5042a07c47f7877b27ce4c349368edf1e4a1b6c5dc8b430ac2506ea3197e30ace3cda5dcd2f91e4a15d45dc97e30a923cda9f3c77b27ce1904a508a96975361845d493c4a7cf191419792f928ea1dec2ba8f2d888210340718bcf30c22f125dcd2990b92171c2e285c10aea191426c877d0e72207407d87db0fa618b410283591e5a0ef25d4c0c3121a20a4a9d477b865e031c3bd8ba897574c74225477b8ef607c40ce926d0c822c3c19a844b10ee21e443d91871046206410b820f022a20fa3bdc1f124da3fbc97c92991c72172496c83c7080a1bb42208dc50ef52ea67f7832f0c8a4be40638bab177219c45d48a9b17d6158436d8ef897733fbc97c853d17861e4421b94bd0e5e2a5c19a844b10fa23943ae965b0db610145dc53478196083a5d5cfef065e4be4063857525322eac5d48beb17de1b6c2a48ef9a1da506c8744baba53217142ba84d90efa1ce429a87db178617242e3835725b20f0c1e3869c9753172422092d9078e1bb42028ba90ef75bfc9a3432f865e1dec46b92f90aea067477c477b865e4c342f888d70ace15d429e85f30c8a4be406387e50c8261c40b2805727ce2eac3bd53e79fde07c40ce97ff0fe64adc7774bab87162eaa197c8d70ace15d429e92f9065e4f9c5c08a8f16f203cc19a96e2a7cf2e045be8a8f01e6125419a86db299e4f9c5bb95778e5e6072197c32f018d3eee19a80f31f75528619a8bc527f3105cb5953b38f2e23c447988a12476612c28e4bab8f6216243c892d9086e0d5ca5e81b7077209649c583ff080a18a4b02804f0d061a4423387250a29013e1018273030a120c937804e865f0cbc32087310ef50cbe7f781f111ae14f497c85670c8261bc3c887b1086e52f41ab872f065e06648f083c30d9601ac24f432f9fde07c446b853d25f2159c320986f09ca15d4be388d70ace15d429e864525f22eac197844b10ee21ec8c388a1117a51fc3cc86db182d2eae0f885f30b121f94202960517560f1c80d80cb17652eae95b8baa86a30d44c1e53118656112a40dc7190f750d4640d835119092306668853f19bd206e460835110364c3463f50e7afb2106c63e4f2d87860f1c1484f21808e03a277ccab50fe6320a776c47f24de011c027d5ef009d23065b9835183e20d444608eed24da39b2776c8c117952e9638b8641019a156c10788eb904e20ac44e890f2ddd23a632081f1082e5c24ac48325120624348c388290436083c07880c302a523061a888c103e249b44749845161d23a60f8819d2522104c936930d1fde031c38b88e91c921ec4475857723ca2e9430c861d0a8639d4a5c93f90e6e38e41ab8dcd880a0bac1ff48eb91d615bc5d285551cc52e96c2390ea91d723ac2aa85431ebd23ae71c8791297a1cbc3ab86db1cc523a60ce864111be238447488eb230e208c33b8ba4980314fca504ba5910220fc0379800918307c44609845152d23061a886410e2e206c4608c012d9a178c3dd95a317f6240c4868909121e16f48c38829117a2204c00879f012e1b745d248c1b06a4c24ac4481b818e1c5c202872921be0e2c87b435186a2190c2f988d71fde07c406388c1033a17c4986929130e2104c0b280570ee61dc46e6881b2d7a3bb459f92b71e593bb632185f30be261c40b288d71fde067498681f12522104c06380570ee61dc46e6881b2d7a3bb459792b71df13bb62f980570ee61e44abb838b080a4ecc86f481b8c8617cc2d0846d08ce14f42bd9791002253ac7768b3f10363c82776c57b0a7a52f4c16879110363bb26e6c53d0ade15dc73590e71cbd) (q (ReplayFast.packedGroup 6 0x5faaa50c7171ca5527e72b85f111ae15dc2b78e41278a2424c218f490e2e07d2a31d389283749c499c53b38a924d129c6c6b30e494e062f8878729a54cc63209330a68700ccc1b8e58a6631c743fc9313a5c61efa963c56926254ade13090a0a53700cc72d524380662f1a91bc033190148a607881529c0f108470352098d0e1c92791c55d0a9a3c8a870d0e111f547ee93e85da943f1a1412b8697143d470638191b6a34b1c44236980ca25f2434870c8cf30d13eee36d87989f2f1c4489182fd060644aa797c4830a1d3cb60ce91c1042d05fe31c817e9df715cc23b850e9df32434467865c9ddf1dc4a194e078c664a6a702c6db1de5380e39490de9b8b11b4b5a475991ca1d626d5c5552701368e2f1879a9687178c31c9379077649aa50fc775073120b636d8b7c8f3f1cbc3be477b888e4d24107443d819a406a1aec19d034a2fd215dcce719a611bc66d426784020d72063c09519a500cec1e82670ef6031c5a1803307aa105c1f08441042a10f486b40338576099c3bd81f9006620b450f86dd1b550aee5a1877b082e07e406382bb07aa435c3ed90e1088a4a4443d85b10b7a22f496342bb84ce1dec20b81f900664a440d283311b550a1ea4f850e84cf0e6c3bd841703f2161c063836f08822d0c2fd83c9035a19d4b2281650f3e20b4b7984492182068c43c88231b460a5c04982b705820d1485790a105e2099c15d82869b4711041a3963925ae37047ed8b5b8c7e08323cfc41703f200cc3cf953301265f94222929110f616f4aea4b438ef600cc9868bd29683024c19c81eb05b20b440d595249667180c1074af5811a2b160c381e294471b4c3cc4a1f8836069496d479f866236423bdc79f0ef6161c06381f10066287c4c5844b10f221ec41187f91ce24be4c218e66943f0cac4c5c4051be523a62ba88d68ff318fc068820e8fcb39e40798b128f3f00cc726477b80663232398c5e325c91616341802684ab1dcc07ac4810b4d01663b8876e806700cc2c3404fafe22322019c3510066013c07a81bb018e0dbc12a80590b0a328431c87308b0b18e42fd9645035a19d40b2977d116224249358585196e4be43229639196a19c455d86db0ac2159cc318cb88b0b18e4bbe88b1121249ac03785e30e2e48a465a9533012a31744c58aba84ab00cc02780f50bf6031c12a85850ef6191433885670f3e07e420b8feb1952608455c479f8ef603d42fd86450ce2159c29e92f9018e013c01982550b0a328465c8abb299e32d23bdc0c701ea00cc12a879f018e03d401982550ef607e420b8feb195617ec321818b2cc249fc35b848d03ca0664948477b8066013c65d804f0066031c07a82551942106c29e85fb0c86062cb30927f0d6e12340f183d5196e317438b877a8b0b58e42c2879f91ae1e7a2c2c5770b0a3fac65d96390fc916162bb96390fca1fe431e8efa84ab4da46444033809e19040f880f50bf6031c01986452c7219c42b382550bc64b940b286750e6207c47f78b29256e3b7212ac5fb0c8a19c42b3853d2c723fbc0f8825511d2062c2c248e996663b7c7dd8f028b0b17ec32286710ace14f4b1c92f90c823fbc3988b291dbe3b6476e96610bda1b6c24a80f308da4ecc9da85bd282d09569b496450cea01bc0b28f97104e208c4078879306a2d0c79b833523f500ce3208fef03e203d42fd80c704aa160c2f192e502ca19d401988e9158a2e94b648b290b0a5adc59648e99fde26a450f871711d21eec6d189090dba5de250fc6411fde287a019c0c701ea17ec12a85e303e24b940b286750b0619047f7853d00662b145d28a230ad65b22562cedb165e105c93583352e0d288e5d29829165900ce29e85fb0bc607c497281650cea19047f785770ade00cc50fc7311db500cec148ed9143e288c0198eee84ab3fbc0f880f5018e095456284a31df62e945994ac58c823fbc3fc88d71dbe23a477d47f98aee15bc3f28edf1df63bc4c028f028fcb17ec321818b2f2249fc937847084ab03d42fd80c708824da41e4867502ca3e5c411882b10f2243c12a86710c2e1f8c3f281f10ff239b23f2c7e52c8a1e449128675035a0f24b65837f077e1b3c148425583e209542bb8ac484ab07c412a8ac58ff23cbc5ad841714530cd422347f98c8256245d28b4284ab17ecb6586ed1b8a4372027c0f50376031c1b7804f0ff2016463e9317191d016631c85e30b0619443c3841b034a4de497f954d11e2119401b918710c622e48d2821d04aa01624c5c55b26851fe602785e301ea031c0f88fef25ca05944c587f894434cdc013498b8bf6191433885670a7a58e497c8675080a262c0f381e3033201bc2f18a210e321eec4818909230e523c10b8b2d01e63bba510c5e315ea380c703948f2bb9262e22083d507160d24b7f96f68ff3031c07a804f03e23fbc3fc492988da44ba3fcd8470bf6178c97281650cea24a44c598470bf619d43fc81e3012a1014c2b871721bd1fe64d486390bf61fe404a932909965644496c46d0da644ba494d8470bf6178c97281650cea24a40f1892d13171014075898b2c261c64811498b95ea2e94702492d8bf619d42bb856f135205043768405125a262c6e0871921dd262e38e80d1204524b67018e052d76381a494c5fb02ca19d41ea87f90aee0e2c20280eb204e584c99847f98dda0e2c87984051b821ca4b9196228ceb) (ReplayFast.packedGroup 6 0x621e2f193792d9a22fc6f18de92a66360aa9ecdf30f0654f46f788d7310e4be42b38de91bda1b6ca259605122d621e6f9953d1bde621c6f5871718de1ca46f5988515e154f66f98639115e178c0b296a71bc6622468296992a7a3792c44c783084e4a94baa89170e2e22f46f5879725f21b6c6f4588791ae23a42b78deb2ba637b2c42c0eb2579417639a905cb10706dc1de490782e6241ac40c1f9082e086ab73c41f2dcd61fe45091872f1161f63198662b0f718ccbff583b88b20f6ab56c2392d5914be314852eae670804c1d54938f1a524ab63c5fd2d8d06be0fd81aea9cb152ca7256058bda5352a58c5ed2961538e2a194e2a92b1544a4a46f98dea1be2af4c5892c09577e01195e8a91f1784a4754458be25112a56c54b2bbd51fe2f694aca44f178491353c78a864f1a9c6d38d0a1d1c3e26d870ea79f18ccb998b668f9307e492a91870f561f2239cc6570e7146f60d291bc915703cc455851e8a9f03cc2a793cf0cc6104c46387dd230e2284397947ea79f153c33193cf118d61c6a8f8878ace70c94c3847cda30e49543e587cd0c2259ca922c7a3248961e6357827d809209f207ad56d01ea09f2c3bc46b08ce1452c3ac7a30f7d5a8e3e685b92d4561ce19c82d8a37b1e248de587180de0542c37c077232961ae00d802108d2041c29a53cf9142461c079821d043616ec9e758298bd260a2b95c56d2e55618e1e382d8b0c31cbcc2558578c6649aa224c41b089154262c59508ade70674b794db79e56605c6db46658ac61992c25c6db0ead611e28a851109b215fa040c081303560ee1af8162b05b136429b58298c5e4b72c10c19d2bb560368e587beb00b105c7b65801a76a3b9a94dc41725355ffe3d497e58e321efa728ce511ed94bc632a92f0afc7153c07994879142461c308860d290d5f6624185a0aeff56ec977c16525dd4eee2f48f452776232aa3fd77f0a9e51fabc4c0f32f115406a808b36af8f01bc1e854118e5e5042bc4d47f2eff16ec290475f8e320cb43af577d89b21594a5c473989b21ce4955412780e6049abbdc54f0c62197c463918711425d02955c6990f6a4aaaba0c4d72e4703cca43571f8902144296ac59725aa1e6230bc6350c2e197ab8ad0e90a261b0cbed57118aba4f32b84c6db2d39531e31a94c72c855366a6c92dc95eb0f5457a52a98b9e06ac954552baa564682b83c6e10f3951ce39a9473275d46ee8dd821eadb3175cb6c804b099552362e3948cae071b749aa56f99cae38849a6c19d26995bbe05a80ecadc71554951873509ae125445294690c1616fab64d27f0b4e17d490b56bb80de12c23f5d5810fd64ac2b5bc305219558be2ae962e9e8b15743324ed39e8a5e24769562f918e58bab5ac16524e94f5e2d093d724fd521624a962f118e2284a4256b18efe1f72b09c41708363282aeecfef1db1099e0c082668c030f5430055899f4238a2a81c14d02ae15b4088546183325182a67c1a508360872a5ac5fd03123bb2a50c7910b1e05740af93930e6551ae997927ea683097412c83c2a65305340ab80f10a7a147294dc41b1c5d490e19886dd2efd394620d8bc29b7b1b74198875c94b7327c0bb8ce889db15cc2764a59a61a390a003c007253524a6202889b8e32379a003c007248658e43f3467b96ce185e4648263904652aa003c0331ca61f9c92180070c2e5b3413146178bf618f42bb80950e2e185c994971f0cf5185e2f186168cf74ca449484ca84c7001c2f1826300664d0230bc1652d024b72300c26d1681001e01980071cad098e30096cd04c518063f39243000e00cc13187e30bc617ecb6581ad0c7a1e4430091e50aee025430b861b0c3a59140f2939302ca4b748e988b111e624243cc86d3099a012c0ca815f0cf64f1439986dd1b5d1cce3c88437297a0f0c9c583fe8cf71b7462f4601998636e438b86011d4e165c96a88be8c034c5c33a946b1e29098e3f392430bf65b2c00380331b7a086636e971483eb479c9a24057a706165a003c7e7043200cc32888d70aee15bc02b8c0b1e923d3c36d85ed092a001c77481a50f0e4de4a6988f30c161804a8f400783ea3aa446b85771e9215bc7a784950bda1b6c52c8a5b0a7a17cc2c881ad2d9657946dd8cc52f2252d40f8864102ca23cc47c882310b648ec8f388e504220dd43dd87bd095612c40038263054a1c4c3d288850eba1ccc33d41f591ae15dc7a4856f1e9e12542f686db0a7a062cb5840578fce235c2bb803300ae17b47284057806608643f387e3178e235c2bb81f511364d0438b86db00ae06249e494a080af17cc02b94cd29414d0631e8ee724571c5cc0c489b91ae15bc2bb853d03165984236922b276a226c484945aa45718f47738f4b0e2e135c915937883eb235c2bb853d0be65b2c3c894cf0e2e1b6c0fa8437297a1cbc9a041f591ae15dc38b856f03e95286a5090f2a99f36e438b984929695286ba690eea93f1b743c3935ca6871acc3589276a487086492152378086064210cc0330432396a455c8ab106e085a10cc033268648dc10c81f124da4a642f98e56a6eb5f6c3549208843348dc0f8926d0431238e2028de6843348dc9a18033293e395c91b934300661f8c46b85770a7a190c0f885f1033a528472886db308620c4471821704321d5c3af80f108261cbc19294bd0efe1e749ba88fb00de19dc0a681c102ca))))) (q (q (q (ReplayFast.packedGroup 6 0x25c2226c23d2f9a02542fe844d2cee5b4c1eb98873126100c4138a47145e2a1c50b9241136d209e20189e913c627fc93489a0889b025411e833b227211349d181ab25ae0f341eb96c702ca030cbe684ed10d2321c47f8c8b047a0cec04a84ed2272113406193a32d8e05940d592d707ae0f344348c8711fe5f34413863f0c823dca413c23d012a1134061913927465b1c0b2886903e20844413889d047a025419d84ed2f9a1134061913927465b1c0b281ab25ae0f3464383d710d223fc741823d067602542769139089a030c9d196c702ca06ac96b83d7079a35bc4348c8711fe5f347378e7709ae545a47fc5e919fa07c447f4cfdb1a231f2643c869012a08f419d9139089a4e8c6b785fd2d8e062c06f80d9000606ac96b83cd02ca030cbe684ed0a7a134467e85e9298e321c2a08c8499fb3a0c3698cfd195a07c432082112da2209267ec403319921a604a823d067644e422693a31ade17f406f80d9000606ac96b83d7079a030cbe6858909da21a467e8d211a3a150468d4cfd812a33f46b7c56d2e8d33f667e8d6f1afa086467f4cfd99fa18c431a863319b533f667e8cfb2dba350267ed49f2aca135c6a18cfd2dbb1e1c36e95eaa93f17a46a3949f1a0121a632c80fd2f265b72226c23d012a0cec276814d02ae14f42bb886907a60f5cbba844d26fe17f41eb8403079a03c4c6398c53196634c7418d8f043239bac69d49d31a317a4c678cdb18d6527ea4f95f8b19f1e1c41a58cb9c76527463e58c5833206940f281651c76185c63e5775812a17f423f95e503121694bba95b0a93b07c42f48635293921a604a823d0676055c2bb853d029a03c48eb81e3312606640d681650316100cc6398cb0f0e633cc628869106a32fa434c86918f5633ec6686178bd2185ac66ce4b1c52490474158cb9c7631f4c64c5e927e9631e68987871a42348cabf8d14b18b326c4348cbcaa8707c4aa158c3847a025495d55658e2e559433158c184724792b0cd6190249626ec4d90a0b17f1e0c3c38e96b17b47349c458bba1ae42d41f190d0a6bb17a436d935d0cb962e63ef98b931763b42c5cc7c526ee62e2c5dd3771c5562e671487df1c5916160f581e700b600f4b18427b84ae161413d58b78b1e16240ca58b38a1e145494587dd0fc1528e119926703fa07ec0d4842f045a5a641e697af00ca0964c5998b5004e528c0f183bd011a0dac344869cb16b1a54009836b032a528c1de58b3835208cc217822d24ce07ecb4c83cd2f5e019412c861d2e365a0c7f0571b8bee0624b8d43678ed20d9ac58d2c50a4162be0708156843f07e40d28421043d62b631e80cd223e54eabd4c3972f51094634f825108e6221c42058ab830a5fdac54c59702fa22dc4158208896316c42dd84b0aa97378ca878de31bce3fbc682887b104a232c484844b11b237c4aa581731bde17cc6f996630c821ef4308820f023a2bc411c92990911552eaa58de2aa7b579cb1581b3045d168e2fb85a29ddb17d477652ed8f8a37cc3f1953d17661e8c9768c6eb14f243c3de454f9be2378c2a78d04b14b4c5c12258a392064f12ae4c5f70c8e572494058a1a3964f1229bc5330a6e1274083589fa3fa0054148438d871a5d0ac4ed109222a0a8487e589ba1820a9c86e58998d9e537ac4bc45907bd625638582e8b12706a411991d6ae4722848c39722a52f159494b58918c621564331588f82ba063a9f0c23503524f84bbc455f813248f2093c55f024d62362208006b1171e443ee54318a42147c2dc9430ad5b0404b5682390c32187429a85d7044d08761e692d68437087410d85bb0b7a183c3088523258a1f3abbcc1a9046a08b2b71c6890529563622d90c0a5cf07cc9735473883606947ecc1f125b512266f5958d1bea12243218def1be63f6463788af1bce05cca9e8bb2891356346fa8deb23ca37a42aa86db2ef22ecca398ded0ade1222a39c5ed0aaa1e0c3278fb9092a5b8c6f294730332067420991ab1a095de68f28de90bf6538c338856f1bd956366f98deb0e2e56346f788d70aee37a42f686db2ef224243dd558d9bd65b346f491e50fbe18746378007081234145d9876d2b1a378a7eccdf30bc600cc9118d051bca492c7ec8de2891337a46f588d7091237ba98ad31503f65322c44c4411bd62bc439483450e2e0cd486554ffa49610d432c85890c5a02eca7f83ff06ae1174208570b8e0600a2abfc5e92afd153e2a78df31bc249a42008de48a9f17a4b858df330d2219446587a3117a37d49bc854eb10f08f4b65570bab4231ba934d48124d261a22a7c54f1bc5493e3ef953d1be919ee31a86608a9f31bc5d9867b2d4e37c46f9854f0e634ddc6f2454f976619ecb538df1086237cc2f487311bc219041e68791035a0f0432b89cd13925a643d88d052a562d9c6f788c9119616242fb92e1247622f42ed81e9047a503445f806b15e237ac6c1854f0c8e02346f6827325e119ee5d98df302ca1f7c6f885e926ee3794b4c867b1a091cc62188bb3079a3f246f983571bca31bc0f9924f02ca062c3988deea49f5a9c9bb8df09fb34de4966924e8813379c0198d051bd618f438b84091bde621c479923b24d61ee46f287a326f637d2204cdeb0812378c3c38de70e2e18f40198d051fb237c432187e326f6379420a95a32e1617b419a8de923ca2bc2204cde7006634149b4924b0811) (q (ReplayFast.packedGroup 6 0x15160f880cd0a8a520a4cfc99f10411c1e04981e889c71c1c2714efbaa2e18a430e85732b763bec413815d311e036cc2e8184aa2f18a430e857308f6038428748578352215aa89c6b92f51540e12e8259077139862aa85431cc153fe0f880f31e5953be147964d2fa91aa63548722a89f191c23b850ca7db1e0ca38530787aa4bee04c91d6a5db15f42cf857e816302c4074401f8032007c08552a984ba096c1ff524f9a5a11bc69952098b1a0daa900c4ef0e8a12aa3e0c1ad078207ac0f3805f0f8118263268787034a4de447888a111721824bb551b18e921eea446c88d111e228491d851d0c0649aa438c03315a10f9e3d4834d0f0e0f9c30387bd2a82240c2d893ec87cf1e1c1f383a1289e21c28bdd6ff1bce0c9c1968ae8a20302ec0854fdfa03204547e84df5a536344c20a8d149be3195cb334ded8f22176a6f1c1ab2401271e4e3909e81a70c1435280d293970bf488049c98cfa48224e3d0b305f24062404d75f27fd110e7208d17084238c21f1c3e3073a38ba204c1a725510b3e6f884091766110c6fa82cf18de08d468282411bce08fc7f78de3081a62942084443859e09046f382351a0a107c3c184eb1be510266f882cf0812341411d82391bce2bc42218df50f060cd43f7c44b10f6122645e91a688870b3c2048d050476379c11c8af118de19a46f98335089621e48e9937d1bde50ac6f281ff0f6210e4a7f954a88130b3c2048df51fbe11746f3440998de07c40ce82150be20b3c0dd89cb138e1f7c6f382451be6044c9868fef25864c1c6f28de31bde37843d8981d0f2210dc1ab80590812112cb7f83c727220a2c19282cf0cde27344e484431bd612248b8859f2a161d54373917689131dcc1ca86992b761bf48d8916c888737cc4e689c909ca1c5c394917b22de1dcc2a194eb1bd9102632081f1033a21dc43c887b230e208c91d8819042e0834107883f00a6029c0b781670fde2024a0680d4859f122497c8de90c8a10245d986db1be6110c3ef8de7249e37bc46b88e90be614f4578834500e60cd44498fd12dd643241678d82a49f10245d9848925f237a436d85ef0c721e6447991d325f631ba244cdf3091262246f387df08874bb46fa4409a9de378c2fd924f1bce37cc3f1840900664be494c8d051bd22bc4c21937b066a21ec6f28415088553be2fd924f1bce540c94c94eeaa07493c2048df2a9df4bb46fa852700663412a64c5fb047e5b2aa63c1012c4d530e9e2949fa7066192a36c2c32431231631d88c4a8731544c3f45318a620432a04c23126f54ff6111965883c307840e885daa73f0c4cacb4035806a5e4a994c6a5060a463a960c23b2b4d496e39a98b12895495e32080cd30ea2434414889f29de083a910c8a124aa4ebc2dc87c6a4071914bf351cb8c825f928c8d2212d5539de8e595f8875f1b0c1d7873c9adf05c4a894d438f56108c1a6886f26b534762f4925699fb4ff434c4cd98ace60b2654d6950fb9215e11a85fb10ae5de2293c2350bf606d4329879108761db49cb97791112189433885db0a4e4c922cdd3e70b3521ce035829090af161411448518f5221ca427c7a9069a21ca426c5e924b51fde0d5808323ad1f363fb884e8deb107c3e6928c8cf349bc9eb46738c8649bcbc8459bb1161e44b1f83c285bf119416f426b8ce619e42cd826a89d35d3c2d3927f0a1217d4a3644a789d2129c23943af8cfe1ba21a9c84d2406215c1a94035875e00d21d8c6f505c501a61d8829300d2176a422c015001a027a142c015001a026a002c84510a20a1400282e0990f06d4c45862b045d2d062f792c0938317f400180270106132a4dfc4272c4926f602d95b4937306a40f594c9026a07ec11349b782ee50e4134499f9142461c0f8974091ff15bcb564827812a17f432384772b7615cca5a84cb0306000c06d94088d1b079ca6181e28c03078c24688d689db0e148c84491802e0074085444d88b20cec11e809523ae069c24881ab09da59dc9d1989303c61134a81800d080e0652276c23d012a078c8eb81ad034e11342fe86010d1a2d0210fc44d047a02542fe821f08b2621c8eb81e3034e13b406f8601032913b610f823d012a0cec22684ec8d1b09bc0ca44ed88b2475c0d581a73126078c2fe98870c02540c0068194843f08f404a833b09da11342489677104e06ac0d393a30d1a055c2b681ad0352066410f468d8c5e18c431a8cd8843f17a419d81570a7a197c46588bd043e1a343e1cd472e063402346c1570a7a17a432f88cb117a231c450868d2e061b746a188ff1a811a362f4865f119248ec34687c2843f17a419d814d01e2632446588bd118e228419d814d01e2087c62d8ca9194e1b7447fc4d727624ca210fc8cb117a231c8c3821f2e06100c62e4827847a116496b468d9a021c5c67d4491889a08f404a833b09da17f4342868d0022008c4348491104e0f4c47f819503c923fe04a86e92b61209e04a86e92ce9207e3c3957e889b025419d844d10d208f4be6881f104d21a612b825907ae0b42413c25704b21a3434289c30dd2234240fc44d04ae09643468685012a0cec40f989307ae1ba446889b8903f113412b82590d1a1a1411e8095067613b42fe882707ae0f34374939f11a227044de89bf0a861e1c318881e904f095c12c868d0d0a17f48eb81e305a2175c0b286e909a2234429e899f0c2e) (ReplayFast.packedGroup 6 0x108c3c4886b26b5405619a841d202a4a32862c787066a4ac48f68448a1731344266847b0005026e912926f013542ce24a85490e6a575ca1250a380e61b6c2b092b111f223ec8f386770ec54276c2188a4a1371b6c8784fcf886a07fcc0e87b11f9d415e1ef963f078121ae43581a1235141563c6836107794086388945488e711ccc48501d819a62448e68208a02f0f34a5d4fc18aa23f0280ad25511421cd42a896a29fbb07c49484fcfa832481c1ff4fc1883e086a4cfc7a30f06150c26b944b0e6a267ca344afbaf9a2bea709d3ab2d552bee97c85fb0aee4cac04a845f03d65b640f14af9ad86267ead7891484371cd441980f30435241e38b855b24ad23de2f19818910f010c92c819090eb05cc457484583e221064cf92f2900b0334821404b8096500c0f147ed8a96517a393c6fd2ffa1c9a3e6d46728f11afeaf7956c8d7717bc039945e8aa71b6c68445378cb60b3a280c1710c7e0834938982089f718ec98744ed8fda6262253c113310912967098afb0aa62be2239d1cd26a10ac68ce82b1105d07b60f683fe85c31f341704253834a094a232c76909d9115e1c99614874349c40df43419fda3f9414c8fdc867f1a243c9836b07790b2e01e9448858f4d9493892be858b0cf4bd342c3847a525a0dcc01b004a06e4b7042c188620f0215fc71722cd0ad689382a722410ac641193508097012c24542798bd654c2129c34d03f20e82128c28f2c960a34345800b09a508960108025040a54220acc1f1242105169918fd6827f17d493b927f08fe23da097c23b249502de11b876c815f18ec483403b8c7e1512016c225016e14dc0864009801200b4c624009805a002486c802d058e0bdc86082f105fa02bc86d803b203502be178920505861d3c86e403b828a02ba016c009058e0bf417b84fb05e200b401d901d2392481201dc38729f61bc435d90a2805b00b484f803b202502be28080ea807702bc22b8344805b00ec1c3812f218a5cdc80c4009858e0bf417b84fb05e20024016803b070e04bc80c90b9219104be1c382bf28da1bc4810403ba13e429c22b8340805b631400490dd058e0bf417b901b05e209e416190c080130b1c17e82f709f60bc400484a9094a00ec0168387025e1bc413a803f1f7904be15f82c51fa100b684f90131f9a115c016833e815b17dc93b403b89f60b1c01d8009094a12a417e901305e20bdc84f802d1f8100ee00484a909420b1c17e82f705e23f4c860901b058200fc422402d827e05147ea4009858e0bf417b84fb0076002484f90190de20e1c860400980760b1c15882fd05e200240168275273e09dc0058fbd0cfa0a441289014805b0e1c80d40098d46119412986f107220df41c38159027e04bc0a29059015a3f4c86d907121a200b4029800882b30bc480b4009894e056400442b1858e13ec17e9013056202be0a280ae85630bc480b803b858e13ec01d802d05620ad47e682cb31890ad615882bf05823f4a158c2f7213e3f4416290c080770b1c17b84fb00761afc158803b0d7e221c27d803b0d7e426c15a98c4815f1d3c852403b858e0bdc27d80af00760ac4057803b110e13ec05782c705fa0bc48099055025e3f02057c297015e0b1c17b84fb23ea1a8c178871b08e621d440288410563427c85682b12181210614b884100a601e40898fc188b60d12443c2bf055e42ba420c8411f9e0abc7e64841856e0b0484d40af8d46221c420403b84a20b1c17e82f709f60bc40578fc10582404c82a803b027e53027e0c2f1213e406482b803f319502be1788fcd1fa23ef47e08045015d0946254802d0e360942163c4fb213a0b1c85982bf216962c6024839104e942ce27d909d05e262c4b0a90bc858f13ec84e871105e25dd45998045318e13ec84e90b3058e42d285cc6af29f50b1e16387512171632e09594c0b18f09d4c58c3872169211609f8844867f0b2c19f4845908a039a27dc25f09f6631280bc45b069113ee18082fb2166115c17884fb06830b341a044fb8e2262c418082fb2166115c182901705e21d3c85b8145068902be05784fab18b428417d90b4910f221c38d8472b16342e417d90eea9d30104a74589387e61caac44d889019e034454758899546032c5bf585d819e2c3ac16d82d202e0bcc809582d85fe0bd484e57d5afaa0bc439457e787261ddabeac2f12eea03ac59957a9872655b2bbad77506060bf48595775a1760bd48654b33a032408c17b9016865303cc0f880cb06520494405880d2e46208c599576b847e001aba7c87b112220643b1c4b116810d3e3c3834f0ec55d1e0b992ceae8348142d256ff8472492ab75d42b10f157c631a81f32863032c9f58662906720dc48e8833114e03cc39a9430907b20f4127429ba15a427c14d8fd0809b0134af856dd8ed60daab63c76d0c56514ab56d3e50bb55a3e1e68791078159de19e80930299599e24a854b0a415966747935b1d3d16560b9859499534acc21c87b10bb232a41155385a70a1efab26c82b121e1eeaab9c7f90c2255ca442c64102e25cb2090c171024208244128823103221e40de812308950486090811f08964c740de47e9818a1fa44428474ac4b05947765619a5c62372afcc1ff035208c411455a7835208c4b475597848217ec1e9818b0ce6078aabfc08d03d1559601f81e2aa97586433154838f52160c309890d3061))) (q (ReplayFast.packedGroup 6 0x7cc3d497ff127e4d843df8941123e1c440719876843f27cc45386350bd2153432f88c724aa2634464923b043e4f14546421f914e18d44f9862f0bd2153432f88c9104607cc23386950d0615f42bf820d02ca087cab785f7109a1694c618776843f4ddc31a85e90a9a197c464882303e629dc54192010ff229b410f8f888aff08f4ad796852f721a5434187750c6a17a42a6865f119248ec9e2983f14d915f645389f30c5e153432d858b08d226442be857f2b5e17f46f895d72be23e2420393771506460c50c49918c6a17a432f88c92476208c4c895af13271a54341877508ba43b24c8c1f313224d449bb8a76932324ecb558936909b18d4426878726ee4d74536498f8bfa119c23484c909960264b46498d8f56510249fd24920422322453c9fb0c5e0f844f98013004a008400d9091114e24fc2f8899313221f7c4cc86430be6194c2c5802500422674b3f87832896081448b823b117a19c4ae98797131e15c44c64993a122264c54189f30c5e4244453846724c3004c01296a2932727cc84889930fbe18ba4c9c7a903e6119c4c9966121270594b5449938c821934542944b133e245453886452041229e326824122be264c54181f30c821f7c54287352896267c48b891914e2224445388e52c724be458792df14d124fe2338961127e59840f9816512ca4f143209260a12318bc4f9954921221ea4849893f278a240c92a94410fbe25a2849d0910f52178c31789f32a4a1f7c4ce873521f542460098591004a55240c8862f13e626644b2817321265a1cbdc8a6d0db615249e390910aea29da849c9f3127615443ef907593e61a44345873b151a1cd483a866f21255526aa4863b0c722662aa4d5490d221a543458683118555262c886950d0618bc3ba89f32a921f7c12089f30d221a2c39d899d0e6a43e2aa4c7a90d2a17ec2c1865307c21a440f994c3278a384c0b289032d4e4954a2087df0f6e29e4bde864503520892a5fc50d0a1e52660718724a0431904233846b104648ec10790210f7d50fe0b281732b762a0a9b0c6350bd2197c464923b1046119c23587a9315a54ec4af87bf0186191ca4c5183aa9228c27c4d3771be529ce21996088a7f119c4af895d12c214fc2379182934b186c3ee484da6ee28c2317c62f26ee27fa317c9a50c5e5a1c4fd481389ae29ca31bc23103524b5a317c9a513da27cc23384690c5e213431b8813127217e43f18f89123e4d940b99361104a5544037943e9f1359b44938b431275204e31b85e31f120cd4a5f841912c62a242fe966d102628ba7c4c5f90c6e07cc31d80130d22008434183352f4e52fcb2596d9019a3e243bd841514615b662f18a2710271e1c20a8812ac970cd420c80130d22008434196d91f121f8cb36895ea97f52fc9b24807882a1dea31bc995124215442f1864d00261a4401280210d06006cbd3898f09ae18dcb9b89990e46592cc1894830e2e267448481ef100e462c45e866f26f21db44c057378b221a543418774909b18bcb9b8993109a2652b9bc62f134a27cc009869100421a0cb9b8b0f14fe5e9c5388f8915055e9e233801308d6008432285710a1e143419080e69f1319040f984e5019a1c5c70980e90e463e22b9bc7e7109b119c34a86832cc25a2c1ca87768c5f2694317884d0c6a2364464882324ea059491d89f703e656ec9e2893b26a229da426c5e912421994464923b30ae2662317c9ed134a27cc317884d0a9a198c464923b24d62662426c62f11b221349bb88c910464d9446c88d311024ad451896d98b1611a454689650bfa37c2b54c64127125216415890f24d548062a695051196224446488990c5e179c24a84d708de4804a4249a5934a1f9a87fc33908192696bdc89ed13e6119c00980250fc6269487f96a3acc25a2c1ca818ea1ff5ee434a86830eea5a8cb54895d21fe5b0e2a490f2ad535aa436d8a6d2e8e29a2b54d6a915064d949a5d34b10495aa6ba389f6a1e7462433790f2ad4726344cc89932e2660c29c0c1a12701269634a868322be1dd44d24e138f52193426b8e12934b11a42c585fb1be226945368a25168629a24d2c4690b1617ec6f885490bda1b6c4ff89f70bf6194c00980250042006c3d4863923124dac337877f0f0e00ccb7081a91349592eb548915247618f47e155d7a6ee24eaad7c6472d0555be2c584690bee37c2ab6cda307764f12a92c1732985530611c88e8a9775984ab7968a990f10ec643536b8f7a48ec9b552df8aa217b436d849525bd525e085822ea7d7032c9f5549592ca01cc536546d918e5d2a403c1f903e625b2017c7a90c8254ec9c487bf005e02a406a88072c9d1f2e3d587350f9551a60f89273267105fe2f2817ea8bf1e0c6d14249849200caa2acda311e648ecc1854498cb207fca84542dabda6072a12c013004a5a9c2008194a2bf190cb415119a2be423c1b89118a83719640da96e0a06b03840458156a05b40b481a82fb208d4f8e02394c0a757506c10446bb833a1aea9cfc4030e512d8606880cb16c14cae24a846f112d4c8e31a960b0b7a244a979c5632be14abe2f092aea5bf52549a2528d880e0b3a938d3511cd9496636d86c09f7b045c7de5257a07240b41799034a42350b49f1520783164b7a902c17120e147d632d87e0a39358d484643698d1e0da23b5c76b06d146a6168952505b146769248bb290d7) (q (ReplayFast.packedGroup 6 0x249c98b893c89d717ec2758fef0c8215142a58a272cda486c739454b9fde5dac34a868322be1dd42fd85512f4e5ee42a5966d0fc5152e50c8a2489d717ec2c584691f820cd454694731be228c20dcc21f12ee27cc0dc854b09d64ebc409879485870f340d685f70585204e34886950d161a0c46181f1047a204cbdf89df11b2232441184672a5621943d19321123e2a12409d7bf0c9a2a1c5448a170c821e8cb528a7f1f863e74ad789031026222a3cad3af09d6152c0dc8977043e08544f98021003604244228939142e03cc3ca484591b2231c422893525fa24ea49ac1f111b2231c2f4977b2fc6277ca95886514ee56bc5414845951a24f4bf1886489d7229c200854b12ee211446c88cb117a17a410f89f309d64de4bdf8467140a54ac2a68a2b0c2e247e2fb91f2908b06e44fd479586de5efc22e905e8a9706e410f8977114e152c2008c310f2a211453f8a83110a284a422d30f269a285a3cac96312c254ac4a7454b914e1004453854b085a06e49b085c7278d152e3f081b993e61a4434a868b0d0606e43ba854b04865f3442687df2f721cec7f886830d221c8c87a90cd0676274a2a5c6950d0606e423387752cc205948af821f042a27cc34880210d16006c08487df0e76152c49180f30aa225022a5c6910d161cec4bb821f00360854010810903e227cc009853d0f2a15c404e854b126a24f4420c5ed0db620ce812878329a9152e079854b0b761cd4a4a8fc48a9729bc4b485ed0a9516ee079925b106616eca7647958a7a25dc10f81f113e61e540ce884129da211441b8a77130229e448e94269083193449d8937127a19044cf479583e2247c420895e8373119cb45821f042a27cc34880210d16006c4ae9687021206e449d80f30fbe2594546873b048241720dcc7df141227cc10f895d042a17e432986910d2a1a2c34187950e7606e412092f921f22604391871721ed28264f9821f114e25dc4ae8a090036085401096870212119cb4586910d161f7ca12873b143a24f49288968943b287443a891e943b03cc39a906e94135a1c233968b03e22a0c5878551141228ac3ef9425150a25844199758941307c494987df1509257610f897713e6257412087df13e61a44345873b1fe243e24aec4672d16004c012819114122574534817324a241dc1218934909b1a44341884c94331b6c8794a09af721b6cb6149818e6a29e22a5c54b28c9254e98b956f142e3e8453f45d1ad0e263c12244eba85a229a1d6c0cb0249087e10f84eb075a1744523898512a6119c525974724c2290a275ca191342008400d84eb249628fc21a44eb934207fc010801b09d628d44c04965802600940c889f312ca24ec4cc8a830aa205cc83a498193020eb450481991439293eb3083952d1513ae4c089f313420eb450484eb0bb2172494c96872bda4a147f88a4f14ca2974b5f8a56949f1a5434193ad0eea43e251ac10b258126064c0983c871f59841c7968a9303268450485d90d221a2c21c956889d7066411c8a4f09d61ec4334944889d726044b2895112d22fdc20e84ea9303119c52f8981133a28d4b30878725dd26062f88013004a008400d924525d6260252fc93b14da2a32527c23b143b119c4ad8a65143a26243c392c314be4bbcb304a099342008400d8a0908724acca118a3f8472042a504c9a1075a1964bde85dd0bf217cc5048a3f253a46ac5328a6708264e6a51fc239047624cc4ad8a65143a297c52b898900e606849e14a0993421964bde85f3075a110490043ad934219640d483ad141228642fd936d2f7928662e889fa941326848c183ad934206a42e88659043e291c2fd82352dc21dfca1f8a39075a292c8af8a432a9a368c0b288fd294e2204504861d0fb208a2504c5fb046a06a432c96e10ce21f64bbc85b7026a24ba1d6c21f149e27cc1d68645143228fa1d6c9f3043e293c39a86910d161cec0d486590bf65b8434a8795046a119c33883ad20422614b3086751486282484dc63b02fa4fb21d6c1a90cb217ecb7082350042006c1148227075a042c09a9488a043408451e97b921354096452891721654086c6092f9125e46348109024a87f06a432c85fb2dc21a5434587df149e1e54525915f2d4e290c0b288ae8ba32684c1b821f13d2196c010801b0856174411b810b284617649e34397a4ee0e5c2d053f1af7e063c2d345d18856174432d93c78d221a2cab487e0a75b4a742e493aca75f100445353ad88024d862338013004a063cbdf85a4a61f05cc9f85201a40226765428a8d133a5d1c4b452018d221a543458683118627b492289e2a30710e40ff8021003606a4a0494969b9b10dc3d883570d2200846e650ed87ae0b0a426d68929322132848c551043541a6067904ca04326140668a3e94db40545184a19aba6292a2d7c5410c6216bc2dc865f29164eba4c8c5e718022284a3649419fe241a249fc7350f121f1a453c21f13d12136233846b0aea1914287462fa75a23222bfc1ff2581087e10f89768afb18d4987421f843e229c31a89f30bd2153432f88c92476208c2be93c50c6a07cc4b2930f150515f64f988a70c5e087c31a85e90a9a197c464923b30ae15f431a85e90a9a197c464882303e6259453b92f514321fe42038df28afb18d42f4854d0cbe232441181f30afa2594106943f277629b22bec6470c6a17a432f88c92476) (ReplayFast.packedGroup 6 0x1c8c4f4813b052a14ec39780fe852b06e40788529299e60744f1413b8372119c23584690a6a14cc87591810e5e04c43ab84a9200904e60dc846b0275049605889fb037211ac09289a1027204ee2b6940b2cd603c44a485eb033a4fd44bb41398d161a444fd89ef037202c4234846b02721cf4299856913e24f54464923b0c62280c4ff871730e904e64fd89ef0aba04944d080b1037211ac23481390ad214d44bb80f1293a06740d2894913c655bc4c9413993de02c43418691037211ac2348723052a14cc29d813b02725ee43ca42958e5e27ec4f893d5119a23942ae89ff0e2e612a092c0b1037211ac3488695004a11a4010868b0d06006c08082372c4e113c29d85352b660a541b6856905de27fcb198a3507c502c60dc846b0d2211a434586830eb604944f885810a6602c439e4125824a1f82093c32d0759049649e844313fe1a2c341892313f6158c3ad89ef1276232c46688e513ee1b6c373875f139a25dc4f786db13f627fc319868b124624ec46688e50ac6004c00d81250eae5c243978325066626ec0938949013a22141e889de824f08cc1eb87952d8e0c74b90412593fe03c422789fb124627bc49d88d31022232441185630372119c2358711145614a45188749024a049c06189490a2a1874b044a3193de1b6c878846122e928ae38884670a2228ac061953b13d127de4f781b908d611a429d872f309627fc23481b908d614ec3978535112222f44f7868b0d0627da49ec68b0d0627ec491875b13de24ec46688e51196224445e8563037211ac23480210036041c49e853b0b021cbc4ff8a5713ef1b9c36d875d13ee28c4ad7894893ef1b6c34a868313ee1dd4a47811b20d9295e4fd8923127611a40dc846b00360084083853b0e5e2334472856330951d6e49189fb0ac61d6c52b40b193fe58cc38b80b094af198c31a89768eb727ec3ad89f111922264491856312ee03344f889ff0e2e52bc432475b8886248c3ad832d139a27ec0dc856512ee27fc4c78949110a101c4ef475b93f6248c2b181b908ce590446988cd102223944bb89ff0eb603c409280c3019a27c42b2977d282214423adc1b908d611a429d91c50e5e4f744f8444393f6248c2b1964111a62204513844b13d903fe6de89bb0372119c3ab875b30961b4c22180ff13dd290e0dc846b08d214d408089a10d161a0c34889fb0a661cf4078846713fe52fc4bb861d0c8e27dc2ef969127ea277c0d28dcd13c528fe0dc846908d614cc34586832c6627c451f96870dce2d644f74a3f93e225dc0098021124603a42ad80cd209928d60dc85690e2e27c2518c53d0be206e438b89f10aca51bc4f74a2b93f618cc0dc846708d611a429a80f10e2e1c644f889cd0a1a144407189770c3a191c0618923127a27dc2b1843930fa552c4648a2723a658249be894881631cbc49189fb0ac61a0c34a863314562334472965b139a232491d846708d21f4c3ad8757144e0ccc36989bb1462612c4f7967b016213242fa8775231502c60dc86570aca02c432485f5080e4d82058c9f11246004c235858b0c5a51244bb80b1048e4af2518c9fb0c66561c4f44a2b8cc627ea513c9ed08870cd449140d39bea110a018c03101a5289611b95f692bb1564c56424f8c72257201cc039049d28762ef930e943317c4ab04a138ae640d2504c1ad2d1d212e11e96768b2b17942ca46738be619ca353c38b312d11d6353847486170c2c4254a058eca0eaa49ec46b127927ceb0f81b893a759e40dc452f8c4214ba39cc30f23811c3605f870c8d0f4dbc0dc40298d3a1a1c01447378e6e1ce24cec5ed28dd26060ad94a092cb178ca6c47338f621cca292c4370a4925862f18daa92bf150c7dc495d8bc64bfa07ac64701e9254e2f6970692a3062c8ec49418bc64de249ed86b037124ee2f38f449273190cbf54937872201240c74475807211d23e3c7c7258a599a49ad5232901227631f889d0c1e18349899350913b18fc06684f3154e2274308890b0f7d249e31e8925904648ec8fb9350923f07c49a348a7835257949bf48458f66524a22bc4572e81093e35395a9049d05861c083f302c2482a1a0d8930e090a7e180830320250a6e14d90af053e0d0215ac6472fb10a868ae839d22cd0a7614e8fe522420aac893429d853a0a7c1508ff8853b3fb4151914285330a7414c989c853b0ad487e429985320a748a148138cb218b42e782288ba351642e84795a19a1c1e38387490e9a43ba383d0cb0e8a43222e8c22b03fa0b9a2a5c37121a115160da97ae87c7439486990bb07c642c229fc6352a8513ae95985d9250910ae21581012b65087e11c85752d7103de05380f7253d082e0ca80270356467a064c63b019205ec10541b9837260dc10f424987aa1c1a10fc6910d2a1a2c34188c3043e06e44f6421f843e25dc0dc84eb049227cc453821500663fbc2a2854b0a7e486c4ce454b92a25d1c515453f8d2a1a0c3ba8245303a19bc2e8884d0e5e14fcba38a692d7e29c22a2c21f12ee3fbc32081b909d609240f888a708ce59840b2820d2436209445e8819288a2544a168968849308541248a6089d7087c4bb81b9114e13ac5308a871fde28bc4a9921b151113ae4f9821f12ee06e445382150d2a0084341801b22be1dd4bb5810909d624cc079905f0cde154483544ebaed6457c2758b0f12763e847f789252436)))) (q (q (ReplayFast.packedGroup 6 0x210a279c60f0c224e1427947fb83e62e923d0c433046e51f2341c77324fd02de36d89ee8027004c4ee8993002620443fd80b70d061e843ef89f88f4335bc4a240138ff6004c3d080b70d061904a4292f48f4320443ef8993016e280c34140138f4220443ef89930d0602dc3fd864100261a2c48985e931424ab2489c1f324922324411857d1c4d1a2e5f095251d95004e40887df1c521e843fd80b70d16278c0094777a7762c72009c61b1326004c4088433016e1a0c3d6862b0c4e2a6411b8a250bd208a448989f10b9257343bb86b717b6011c28a47a18f5a186c05b87fb0d0607cc4c98d11178249b42f88e270f4227fc41c47a18f4260ba52ec45d21ad295e0f986412f964f12521cd6f19fe28fe36e89ee946b17ccae243d187a21bb2009c0250026119c9f84a3190322862515d4ad29d9289e005944694074ddc5e849ff82ca518a4f7d71327890356aba80d4932702dc3fd8683102227bc4ff845d0c361f7c3158a730f5a280c4c98a2721261d6a513ca2702fa530a501c7df0f42280a513d7b31aed280e2fb85dd246a39f24ffc0b726ee1a0a345c5630d1527de32e8d3e93df02dc341937713dd27ce376879493e3155c73b96aa93df27bc408468b8c82198c34588c893df1f7c71449ed9ab2384c6ad402fad5600ba4f4c28b0781278e345959e85ab0034a1041cd81260b5416c81cd09d9277eb949796939b06b44e3c4ed078525de36783c28d0702dc3fd86410d061eb43d887a10c3625dc74c87bd121a24244148677116a22f42cb8f1b138e352c4e688651e3927363d887ad0c3620e40b289cd046a51145fc49cd8f6218ac3b687d51dae4e9c9d28bf8938f3a64320981303e227345fc49778f62387c05b87fb0c821eb43d8862b0f42186c4bb89c714e61f7c6a881f10f7a243441488b50b2e3cfc4e6d32f0eb5271e4bb86410f621e843de890d121219dc45e89c702e251124e3c7df180525de3d088648ff725dc3fd49bb8bd243849bc49a18cbe232491d985693271eb43d88431035a0f347e4979d03cd25de05b897726ee322a3fdc7b118fd00163fd800492ef1f7c3418c80929307e470349138c56186c11495ab0b925712483c177211d1ab69f78c54816f323431580b70d5a29cc4bb46ad8d5a1a0c71580b7120e244c72d4035806a0f0a489c1f10f5a1ec43d0861b0fa21f543ef8993035a0f341de979d0eb6580c7be49079abe1f7c6be46ad920e348a355c6ad0d5649da483c0b71c561eb43d8861b120e1f544898791035a0f341de979d0eb617a433d88c9104607c44a44913aa6e1eb43d887a10c3607c4a5588c502ca1d6c7a0923f1e15241e3418e2b016e1eb430d96a11eaa54d43ad40b7920e02dc5e98e2b0f6218d40b89249122623240ce882325ea354a483c90712ed02de3418e5b0d0638ac5e980b7120f1f7c74140b782e21eb43d8862b0c3618d4acf882323a64bd478f843330523d0492488cb103209e4aed81bd1dc606643c8876d016e11845a383bd00e65e744838f2893273d0c6be923f1e1d25de3418e5a9293231473f493d8c6a544249dc563166d248e007809e843b08f40d6821c920f17d41d348d3892a1b7cabe48cd866a2c0a461c7bd121a242433b88bd288920e62f983a690231ec4205475b8bee0e9a39ec1a9046a08a2391d8710b6d1a2e32087a12a3d1a1e9c68728806b0f3c01a46838f6237422c7c58f2411195638b969b2d55170611f949a8b17386439a8e1a8a7f0f240f4452d8b9a173cb2443a9861e0ea2229cc7118f2109c61f444385a60a646c143fd8dfa4ffa1a9c3fd10710b8e15986fa84d709ac1a982e287fb484cb2743fb82625d921f1c14b02820c8a1e8c6ad099501e67d285891f4e0e2c3bc405380a6046c03c43ad808662da1b6c5c12ea50a567cb912305ea44d2143cf972289092e12582ff06060bd4882424b849640c4179903684970bdc180902880c7485ca899276805b114c3f18453026e088c125866f0cd209142fd93fd0fb2018c016428389b20a1a031c6550c420a0a016c1370fb600b49fe87d5020e1f6c09b82230cde14cc3108062820f19542e5852d0c59018e03184e1020d018e03180670cda0a5218ccecd08de3ae214ac6550fb2176a09dc3fd07f504e692b813922120bd4881413985fe0be48954125b05a271a07fc317068902c60dc846708d61a443458683016203fc09289f10ace1a1c322850f02724be44f786e70fbe1b6c4268725144e0c648644139837202c409289f10ace119c23586450a1e11a429984c101fe19542c5801b025a08843e9862c824b27fc38b86830d22139439180b10372004c010868b12ee28fc2b7856b124603a44f786e7019a1b6c82840ff8162274c50181b908d211ac348868b0e7a14cc2b389f112461a543418977120e230a058c1b908d61a44234868b13f602c409289ed01fe1cf44f98a030a6603c4080856d134227bcb73962e81ff27fc05889fb037211ac23480ff13420404941853b0a6a27bc397853d0ad228d42f395e113e2232446588cd113248ec40c88e52d561d5c4f481ff2b4e10e4a2d822f129212a40cc81c481ff04944f680b113f606e42358469027227bc2ae80ff13e215a4521853512ee27a407884170a7d03fe341869113f627fc058812513da04e44f7855d2bc2233447288c92476231c8c381b908d611a427296ab0e2e) (q (ReplayFast.packedGroup 6 0x526a7f8c46908d614cc0dc40ed8c9a5b5200ec01d001e03b23b7cff120f50d8e34b878d004e0d8c3b7505d8d121e4cb7650518de209d401f814c9e7f00440118194842705f42cb91d104250bde17b8f3e83b30764c5b967ca06f005c0058194a06b01241135033865a5632818c00921bd40aea8194c7205306e49bf4f3f9e7e4422810c2753162170280cd7712501272e00490191396432a80cc0092175272e17990a8853f272c14f90a905fe408a4e5d09f2d6e4062125d6d71c4d089e12589ca817b0b9ca2c80bd044d0a5617a9084850f0a54143501f8d7e49da4e5ca87203e0c144e5501fa0560bec81950139c3e108c70e42f7ace20bda802c5632bd50bde88182f7222d3fc678f82f720f90d4e054835326513f9618091c89f8b0c048234fb9a21242141b8913a9f4f007400780e68dd70034b0340b381661baa7d2c1d3007a063a7cec6b929f517362e785cd07793e6607782e69f2f44fc8b3830122213d5601f82749e8b0bec8434f3facde44aa78fd08320fe0c0483c4f1da10a423417b90809e3705c42f893aa9d3301748f04e7788b20b6270cc2d5311e5612703cdf3065a2c926e6c45d08b6432a6dec78726b936ae21686e901ae1e3ca5e4d6f8d5e1ba2504c43114110a3e9c8981d06ae1b341474cff8f2206d453083c09757188cc454a61ad8e58fc11649a58316078a4c8c05b021a042c0fe9609050924763d687650fb922e636d8dc8851f0a3c148879131051f3e0f988508d3b56ac0da822d0a8a0cfc34e45c1847a021c0f14579a2860a9488a4569a3224d6a28cc51919dd151e0be92dc8a3f18ccb558557295114666c48d870a3224d46344519a4d2361a279c5330a6a1cbc07891bb0f9d1156b559843121101de2798455299258e404985fb0a3e14641eb90ed00ee17040cc81ab23520e442a38e3f1d0e34949208e2c8a8f55ac2a38e3d1c6a1c5c31e97548a8f4d6c48a89172476219c95c8e252d5638aa28cc51f09e6532411f96390a8e623468a8d1b1a46146469292232da6347a28fc455299208fc04985fb0a3e0f544d481eb03560e448d44547800e345a28fc4f329921f7cbb5851981a634546898d2307ce3442279c23f012617ec0d4948921da0f542054455867a43fa03bd4c91c5e58e472280771a2a39343ef8e4f254a60ac48a414f8ab61c5c2794077846e113c0a7822b0202391c22a8e4b0a9a31fc11b814f24ce38bc48e8bc508aa392c22789e701624dfc00695ab2742232c40c82791c3e01dc6c495b90a3d01de11b814f24ce38bc48e8bc508aa392c13c8e1f089e08a40cc85191c8a279c058937f001a002c03b8e43257e2984724451f801615a20a7c44f13ce08dc058937f0a32391422a8e4b2a2e31fc72185e70aba147c0a78bc5114e39247269691279a387c0b292ba829f08dc28c8e45089e279c058937f0a8e03c4a8b8e43029e391c24a84551c96157463f862b274215e446388a1175614822bcc4551c961464722844f13ce08dc058937f2a2e390c2ae8c7f2742232c40c851f0c6a002c717986f04f2362470f856988b20cf413891a88a8f147c22a8e4b0a32391422789e7046e02c49bf95171c86157463f863501c2589c116814d1c5e06a419e8bc530de362228fc5191c8a113c4f3823701624dfca8b8e4318fe18a430e80e108aa392c00695ab2b72021c0208d89178a143c03b81352c4e38ba0a7c6290c3a03842b481010a1e01040a7451988aa392c22789e7046e02c49bf95ab0c6214647238101298e08ac1168e2f18fe18a42eb81a9250614d45e28e430a7a4e84c3788cb1b12206419e82791c3e0034005845904e256e48d4451988aa392c2a084d70a3239242ef974b118e232c45088bd19fe2504717451998fe115472582370162279c22788a7178a17ac2a084d726fe003400593a1118e232c450881919fe38bc0d082791c3e061428c82290456176407885470a3e390c39787351dda269472745199142392c2a0851909ca192c30e862b1dda390c2bc849513224a8c7cc88b90e5e5ac47274cff846e113cb13926701e218ac28f8bab8e5e1cd4c458e4e88ab23fc723823708aa39143ef8e4f2ba6393203bc0770aba18d48ca4b5987ae58340f146f38f4e1bcc3df4b3382ca297a48ec44f2c1120de11c8b0690675754812445588aa391c97c8e430fbe210472745ef8bda20ca22ac5670fbe393c726878308aa235c97c877d1c92390c39792af08c34b34a1344559c9a08ec1218d15160e31fc0f88b331c8609045e28073033a044c2b386450c824f0c72485f308c21f7c22a8e4f2526158471785ef042e03c4260849d0baa500400045ef8bde20bc4188837247622f448e94f0966713648e192f92efa1f7c07882410e5e393c7268bc518fe509c0ce81f11236401c10b4aa7848623a2546c6412fe92a263d883fe950f092c886912d05f240f2278c0cd1052227c2789350950b19042ad80cd0e2e13cc9a84a798c6a4d8c8d04a7790c21e72538d13f22ce1d448b24a6f85d653f417482030c5929b68db978a94d35dd459942fda05a0bf4182910294cf0f54abf4a61830a56ea52fc6412965280eb4593572fed27fe5d581c4895b17bc44888190959278e05c810a93bb431c7ea811d203d118623088d6932703cc6ab49138a5215ea02ac02b00a9210e32392f09023191c9ce46a98dfa1aa218ec6b5063a) (ReplayFast.packedGroup 6 0x5134247941c805307cc3d49330801f090cbe685f30c862a9c1db800f072e018a007c45b04865f3432183b7154e17cc3b383e3001a49bc023814d001e190c22c80290806101c83e976d2f8100a637687290052089c6c196230af23fe2007c6430be60f8c9378243008e053400787672f9a0edc3768451039a235c2b787df154e1164227845f0e52110c113945908020fc4034445f889e11643ef8403080e482c034c3b90c8641f4034413b8e1a04ea034c6ed0be61624329976d299660ecbca873b182e01a44688da10bde366a1f1c2432f9a2a9cbc8876708a2190c46b856f0b12194c1f186b12eda117a358c2432f9a2a9cbc883950ecd0f8e12188d70ade1f7c321867f0ece1dcc35886812f9a2a9cbc88451039a14f42c486531c321edc20183e28f9710bc9bf47678be6090c46b856f0fbe190c55397cd140619f433f873b2686090cbe683b713e517be39a95d31b8245d21f1c767250e0fe411343b78c86090c46b8aa70be65f3419e845907c60e5c1db85ef140619fc3558e7702821004203865b0e520ba411382ce8bdf0e5c3b9848d2f090ede52783e2876b0ed41db84ec872f485c1cb43e384865f34321833d08b2114446b856f154e17cc2c4865312be1ee4bc883e30bdd117ea628e1887c7090cbe68aa70be6190c0e68459067a257c3dc979120fa114446b856f0b12194c0a0845f05aa623c3e5840307c61c3442982ee8f97190c83e88d70a7a1f7c14f87679bf237fc6f987cb1bf5117e12188d72f9a2a9c2f9864308b20cf44af87b92f2211442b785890ca6117a2f7c2d908bf485c3b389de88a32a9c12185f32f9a565c4af8451067a1164c438dd288a3090c2f988d70c861f7c4e997cd154e565c4dc845112be41f40e6856f00c617bc22f83cd03ae26fc76a8ec30e2e36b24dfc95f0c8641f460a8d371d823ae476389bf1d2930562f9864300c63054ae9944b1d62610c48b4c159b363af438b900a8bdf090cbe68aa70fbe190c46b856f039a565c83e895f182e30546e08eb10bde3af266bd6052049305612197cd154e1f7c32188d70ade0734acb907d12be305c6cb8cd7182a3b1a66bd5d329c63ae260bd58f1daa3b0c60ac71722e520ce0fa88f88f7357bca3341cd84865f343218aa706de20cc60a81cd1eba257c83e88d70ade14f43dc8dc108b245ca3dcc7a30c7a1f2c3dc8909117a610c45f8dc2906730547ae8783039a1e8c12197cd154e190c1b7895f20fa235c2b7853d0fbe0cf46ea83d7106618f43e587b9121222f4c2191a7182d20ce3d188330be243ec39a8e6a982b090cbe68aa711ae15bc7ae81cd0e2e3d6419e87df19ae1b6c3a287512b8617c460a83d70e82451a419c783184220cc60a4f598e2e370466bc7170f461e64478925528823d642f692eb19ad3d760e68aa704865f343ef8fb70e2e41ec7ae86db08063cd44f78cdc9f6f090cbe6864311ae2a9c3ef836f20fa257c22d856f08b23756bc791792eda532c39d4dada016372c6ea97611b5a340c2f686db092a19340d28fb6a0171b748aa900b054a447283dc7190e2e385a6e9d0ed012606ac16c82d72dc6277a543c7170db645ca4afc6430be653343558a0292731e8cae8924c8f971cd43d1863d0e2e4884a6e4487884a1f2a0e6c24311ae15bc3ef8aa72f9a07347ba8f5b10823dba0e6c2430c865f3455387df11ae15bc4af907f06de41f40e6907b0dda121c19d87410f29121e12197cd0fbe235c2b7895f20fe073429b871b04862a9c1b78dd30c865f3483e87df13a6235c2b7845b0c8616243298487250e2a1c1fc83f70e1a18b2243c9b90c86194cb3089392fee5e442438a872eda532c1fb870d255541ee1218aa71ba6190cbe6907d11ae15bc19e84030a6e1c6c83d97f70ce6420e22c9784a0f7190c2f985890ca641ec007926f08b25e1451a507ba50e063cc478a8702be113c1fc81ed1c31374e46b856f0c8617ccbe685890ca6485caf789df2cc21d9eb45868f0ece38620e6c2432f9a17cc55387df11ae15bc4af907f06de16243298dd321da41b419e85d903124f240e684032f31374e12188d70ade1f7cbe6907b1bbe374ca718dc8a0f7090cbe685f30c862a9c1b780630dda1f7c46b856f12be41fc83e86dd080614dc38d82612239018eaf780632e865b225adc71b2eb5257e1f082432f9a2a9c32187df11ae15bc5ad895f20f52d6e12187df154e5f3446b856f07c214f45ad907a92bf090c8f28aa70fbe235c29e856f20fe07cc841824323ca17cc46b87df13a62a9c29e856f20fe0dbc4dc85ed0db6257c7bd8c3b08a236043cc88f111f2218c8f39581268a3c4c842c06f202d257e36d85ed122242142288c2712be30b24dcc6852f8a280a228c8a708a226e2842cd7112be35d25adc1f316b6420e7b58f5b1ec2420632787ab0c7e2be64c684d715f12d6e0b881f3308620948408b5b1ee942068128e78a0ff3d1c79488411e7541f62f9974d2686280a83dcced19a632fc66d895f19c11a7611b92670c5210bc30a81b511fe06e494c85750b8e4d049bf80e10a1e01040ab833d08be1a72816c909281920f62fd8235035207922e5c64525e1041e03385cb0c5a041c8804475907a11d217ec299053a00fcbbb42f985fa44d481682f9222d007600e95fca0f342f483ad0ab05e6433a0ebc5f703ae19e2837c589008e5bba836c23d07ae))) (q (ReplayFast.packedGroup 6 0x13ce03184f3161e392473687fb1cfd13ce7248e810fbe081c0318e6d09e6293c73e44f3847a18fc1e6821d09e639f433188c91196208c91d88bd11225aac2f48c151ec915a62268afa8a3b0f347e444f38aae15547b1446189ae1c5cb558e13120616cc7d888a10e5a48a428e4207840e322213cce7f14f6347a103c279040e118411d827900c639b4201939f08b2437c38d853688c32f3c1038d1f1cfe10043c444239d021cd473a4207840e2f3a162c5691c71081e13c84610fbe018c736863f0b16081c7a08f0b1f0255c42f88f91034246e49ad84230da61b7436d8ecd122a245c6ec8f65104622f440c886708b20e9413f82c5161e27cc27942078476018c736863f1cd61e8c1038b0f019a1fec76f87830e2e156ca6d95d91e6e3c942b5845921b5081e3d1864f00c639b431f88ff0b763b7c79b87830e2e24fc4cf94db122e081c51845bb80c639b40f9864f0c7e15a44cf8f028b1739fc13c84611cd6392413c80631cda162c3fd8b0e8b1708ec93381ef1cda1e8c99887df11fe1d042c584072d56243441488e71c4d162e73687290e2e162c87a4461979e11842dd8e4911ea347a2ddcf412e7e35e2230ce6b04f332245e785bb08c209e473e457f8e2e156c44e446188c215fc34ec45d249515fe2bf8bce8bdf48ec41195728aff39f42bf84608b771004230457f8bde1004713446188c239fa279cdf31e16585cb8194070da65f1c6ec448983e61fe2230ce491cfa018c7368c3113e1086e0fc87ab084a13ca031c91b0c8a018c50887df25f2086c23085fb2d3219c46bd8d670ace1b6c3c18cd71ae5118648d8a1125f21f7c244857f2aaa339c6748cd125621aec230457f8436246c50892f900c619143ef84890b764a742bf85c901e24a643388b0f0ace35dc34e95550f461e7ca148c188f3f37fc61595d91e051a765ef8c348b77555497c8d7b1ace35e495888f1117a495481294270f3e35ca244c21b1236018c0978d1e8437246c50892f900c619143ef84892c7217ec58786710a7a159c10d8ce719d2334466f86bb0f461e0c07987c684372c3c2dd8dc103e2085434e8a2b2abe086c7bb4a2b83e24e1c0e68f028d3b17b4aaa8f0d1ef2069451545bb961e100c34e81f11cfe16ec73a469d9eba386a244c91b14221f7c34e8b8319ce33a43c186bb284e122448b46bb8e5e1cd43be8cde8d3b246c3ef86bb16821aec48d8a1100c61f7c20081930d3a60ec9028ecc8d772f3c0f8891b14224be403186450fbe2fc494c8671161e14f42b386bb1ece3d940e68f5e8d772c3c10a84010f121b6c35d4bf1a8ea34cc929819d0f123e0476686db0f0605c49b995da968330cc5a08bf09b833d9c7b293871de134ce7b394291ec92f7e78695d91ecd2d069c38c348d3b07c434e929317e2604c7484a7b83e23a049498e389423322448d80630fbe08ec12084011b8239fc12089df979e1e26c098e268d3b3b3c61a41cd8aa216ea031ce4917be3b2c48d864500c658e42fd8241161e1164338844f25f214f42b385371b86101c0dc82410d3a1e248dc81cd1e163d947ac85ed0db624446bc41cda3721e0c0dc864124d654bc481890d1216228492a889511ca26346e98a7b039a3c0a3c4c78303723ad45088ec50db6215c39a94e51a651a767b38f810bda1b6c32093c5121a24244148895117a2d02031cc8912362f7c22e92f900c63064a3a86db13bd018e48d84591d962f7c22e92f90a6e101c0c98fb70f061a749818dc1240a113cad5845912364be45ef864507c21e2475a81b524ce151436d822d111218a403280630ace042a34ec193240a2f7c34e87889f6f3d9c05b8f8093bf30d43c189df18663c26320936a9d9f604c7674ecb9912246c5ef845d13be39fc8e5890324aa3a04a13898d0e5e1df473a4d7798663d94aec8f0a99cb472ca68965a90a33c246728ecb23723dfc1a68f7d0c8207cc53f8a7d0f0e49044288d772a82104c0d4823314e608b42ee84590b093d7619680cb048217ec094d6a7202e05940378209264e04a27acc3cd085e540c0e64e6b8fbe3a026ffc7350f8d37ee3d48dd58c82472c97193469ba7359c6b9873525bd370e6748cd11082337a5efc7df12351aee6bc8f650d763dda48dc9bf1cf91e264df8ecb1d223b3c5ef935b0f12108c48b891b117a401cb2b8d3304764be49588eb49b8331445cc8d7b285235e234ec3e1137e3b2c7678bdf0d3a5cfc6994dad8f2210c4b6e83bc9b3718d4a9c4c1782ca2d624dfc9bf26ee39fa527c8d9118e23248c3923b278a293a60ac6db168349d43ce81650b725aec0f14aa7823a4302527cf0b290235e24f9c1f3268d277e3d587a91f0126fe64489bf1c91107620e8e38937f1fa4c1b48d18dfa0c8a429c56328611fa62018e7f11b2232491d881b1bdd1d9e19c98248b370d5c3d8859a8db34ccc2de960a8d63208c464867a8bdf347c92488c9104607c44738e7e8af3117410681ef24cd12b613980e10a25123e06d935288bf09b49d4445183421e1cb8e4443a68e18448e5442b846e10aa13cce392492232c40c82791c4d0f8e19680cb20710ede193969c833f19040cdc7a90e4501a62db887d101e21ec40c833500e601a45a081bd025212b436c819b033e05bc3f44397865a032c81e41cd846a17ec80b8fbf007a5a9a034c0732e9e112a031c1bb161e01cc2b08fd521d2) (q (ReplayFast.packedGroup 6 0x3c8c2a48f388fd330145ff8bfb26562ff23e3c101258d1f1632496948f3f05f41254789af8604423bdc8b509ce164a20ed4e7020a009a20cc5bd107d0cc632081711185081e11a85fb087618543b696c72ef24cfc31292391be1015602a80630846246c2fd820708320cc4587877b1a3e08d49f080f11d0238e420e8a29202a21f473a880f240646bc736477b8846018c02a891b040e0cc458784191a3e08d49bd877a866310643f187892c7239b473a8d1f1cfe150ca0480771c923634198841f8dba195220cd76b161e0cd4a398e38840f015448d842300c6107c1038b0f066a1e7c20c936d1a3d1e7e2938d1e840f107c103878991fe347a103d4c92c7239b432d82068deb0f2498a42079cfe363473a8d1f06621b742a182070caa392220fd76b161e1e2419a8e81083e3f0437a8e748833392420c8e808f130cd40d685fb0f2259b43bd8437303a4c5c9a0872f0ef2211473f803308964c6c396866f04e221dc6c68e631cda50e42568e748ef716dc72496eb1cfd1bd60f886f5088e5a7c397887901e2208c66c9270876719142c58670830307c420b877a80db08c4b6585c5302a0f3c04981ad24ba2bd40c0937f2e72009c1d980fd00d91d060f988068e6f14a4992472d8db6158498c87988d7b4c449a487f88d5307ccc2245c1902a205c92a8823264251022d9c7ab0c9e2be223dc2392566172494c405580aa2f3a138c5b726922a12090d6eb2569015673f84230242018c48d8055161e050c2db887910f6208c45e8819150a39b413885b31c72585ca0386d300de1f8c58795d903fe191432987b1087251249548e630bf215c426684d108f6175c24d8107120116ee32084428b670154587819f1c9101563f1865300aa1ec471c8fef13ea02c468f823911fe4acc0ff843909d656cc73a85c90b9e175c9bf872f253214b473696951cc61c5c2a18667011643ac35484d080ab044c71c80551c910e9632687870db64ac424a88f3270248ec30587be80ab1e1c0d085f1256a105443b887910f6218c41188bd10320e94a9d92b12e06585c02a883e8a5b19343c386db0a924ac424a88f127022284af144adaefa125ca7a94ea824326fc031922f0241081eb7f8e7c826f1584812889105c504860318207084604dc3f181211cfd118608385da82432c3c19a80630fce1e4421b87b10cae050c0908b991f9e06d40ff924b086a166c336866f0cd2041c3bc85db1f6a3eb42ad855101fe0c54736939d185504860318143161e0cd4c0e8791086e1ec432b85b710f221ec41188bd10322a142d98e6d0c8a09c40da81ff249610d4a24858b0b364d0433681071f9e176c15e85610aa2048475a8ec51b3a53d439b42719cda2c3c0318245135e26c497c8d670ac201a20a1c215048a00ca09bc423040e3a0473f80630fce5bfc68f813713be39b438b981d0e5e050c6c683310dba491a0a1c3c7006639b438b8143080a37ba0a1c32b028504de03187e7109a2f3c01998131c4e27d409b85bb1b19050e17880d10e52411c0a19144826f0d5c2ba8645303a10dc3d893e7078e14b42eb81b1036e0ee4145827909b203ec26092f100fa56e409b812d2a2e09c428997db05b109e69c5873f1512136c37e84ac840f392403182791cae07cc31f8207301e2c3a103c06304f2395c7408e7f00c6081c21d81b50f22195c73e823911fe4e5c8f2876d2d8e08b431292390bb619acb55890f110207cc31f84e5089639d4730832508c1081e2e08207173117069868d1e84f309e472445bb8662112c43d88bd2c7909e613c8e7e8b671b7499985bd2dc90b8e2f8807325ed09e603187e304f20b8c211819f161d0af63108fa901fe0c542894001878e0ef41e08001057a0adc8a7458b887606d43c886570ae219bc3b696c7045a189491c866b0bb5108e0318e5685c739b473e8423109a15d4322879105c64a6497c85c91a3e10ec3b696c726824dfc731862901c21b6cb8a44239cda0b8c97c8d1f11fe398c2a48e7485c708e468f42c58c825ffc984931084f3018c103ce57261a2f3a074c45b2079018e64482c50fd2018c2c58207058a5a6413c4063840e0b14b4c80631cda0f340d684292a06162c2d984010ef221143f086530bf65a9ca1290170dd600f40ca98b7002e0d7c10083b90baa1b3c2dd8b0f01d20334bd8829105c654cc15e8403273e012c35e87b50d320ffc0f691fd29fa199c29d8b510846413a2ddc3cd08520ee42fd901729921bea2d9c207048239f22c5c7df1cf913ce0c385c0858b39240318e6d0b162c3c10384f30b66018c7368b0f040e16ec066855b0e5a17ec3e281a90cb25ef41628a811e1646e476683d3089e215a396d6a71eb2059454181f30c7e1c5c35dc8eb042116ee3e287e08b67156c06681f3035218fc2d987df1f021c5c475821102ca1164b1b45b383e611cc2ad80cd03e608cc31f8f7f1efa29f453f8a730e2e5aac0fd81fd11d6242c10888e502ca2d64bc08dd68b1716cc10384f300c639b42c582c51cfd16ce2798207035208cc0318e6d0b6617ec2b487df11fe43b47b38f8108463de46ed855511a516ce10384f30b16018c73685b30a3e39fa2d9c20704663dfc53e8a7f144a214404383d31589162e0d48233079a10bca63902b2b56540c0dc85c110ae061c6d687e089e739242798d1f00c639b473f87ab0c7e1c5c3df87c91205) (ReplayFast.packedGroup 6 0xcd48a09039228a1d1c08c91472d2a418240ac5890ca6190c23081ff0f6218b421c870d1b5a573c282430f848a13bc1874111888204443f142a1a77252ea088c4410222091415084ef16262c3457d840515e113be21c81ff0f62190c2c48d8d25e21242150c4410222091421c81ff0f62190c2f986530b120c3c5a0846107b6573c277953d05422c4c40a83310e2e2a8a40ac717163d11860ff87b1086a5a54c0e430f848a10e43d881ff2552194c32185890c5a512497884db08c2573c282849108220c341878a3529961cfc942866f2e3e49f2277ca9b162e0cc459b44618f6207fc32185f30ca6162421a8791036a1182088c239022213bc11c881493173fbca878909281a346a40acfef17163fbca87887b262210146824553aa1e154a277c4ef0aa6543c7f78b9c8aa720c48d68d2289df3fbc6e94111847213bc08885531c7a044432d8e3515f61af620282ce8aa71ec44268e3d178617c468981f1033a2a344f08165103a5984add8e3708da38cc36d8549092a5aba088c2390cde20542a9811103e239c435e898a8223154c32985890be6205468f81b7033210dc28087b106ae1e4402c981d022207c440a8bcb0e2e35cc2028bb2822307c43d886430be62a340b28683016253ac6d6820304e6044493780471dda0544192844b10f221ec91d88bd0f32503436d8e5e8aa7194c2c485f3102a347c0db85d7033210dc28087b106ae1e4402c981d1a462e2c3d886430ca6154c0b28a8d03de54246d680fb0309154e3d886430be65984341846729d636b41018273022249bc0238eed02a20c94225887910f648ec45e87bb0f3247ac19c87190aa5205621b8501109a34ca280d86d2a0513be6eb81f1102a13bc6ff8eff17ea140474a44ef8cde13bc5e9866f09de227e0ce81f11c5639c40b8982289df60746ec864103e22f2ca0687171bb6240c4868909121e05948c3889f117a2204b3097f718461e64225846d29965db410b86db0eaa13bc39f80f12e8a2f226edc6411bb5376632081f10be2604c0ce8e25281a240c486890f230e20a433b888127ee083c0e2844b01e2030cb3948159bae37bc40a835d2e1e3f7240ac5f30c86577c9b087b1103a37640b28e1b17a615d40ce9821102a205c8c3882327ee03c42f8931f04120c9499a4e1b85aa190c2f9926f1f4a623c8e7835f0e6537be6f78dff9ca2604c70e4def8c8217cc32195df26c207c46ec81651bb708344128823105622f443c890f28851d463cc87510f753766c0e87b1103a6144bfb4dd78472375c6914c01a13a30026ebc2391ba72e2c1988d109b8756ec411923b02ca4f7a198c33102e2184452f8a8d11e6308a6e0c48d2cc136b632185890ca618b438683ff1b3b0dfc1c097f69b1b194c321858903fe1ec431684db09ba10e495494490be635e49f280272846019c8f0961d1af71dcca8543d99372082c03b83d8995307fc6544d79831a0ad243fc5490a41076e3b481db074d13c6066855b0c7e16dc43c887f104613c4a0982089aef060cb994d73ac9a1fe26b3c10723c112762e5849d04e534ce3d8881d086e15d432185f30b12194c68f81b704f20a3c1c78483300509e61ab981d086e0f1c9c8828b04f1347e1ab84370f224f9c43983c2903b15d4321858909b2172c40e8201091e3cbc1394cfd887606d411c98c12d8e48e41164ce9808e57bc1914ce78b12041c34191fa806b06b401a83bc99af06a411891a2986708842e547cf8c821f3a615c7b503da1a6260cc25f2a5107de11f81f687330e640134c15ad5234525f8c18905692386139802705ca2a223abc75727d22384306928e8137162404d4491892246d25efc8a1300d2f3e3208b991d852be657c8bd2946328c47a14899b12211ccb8688c88c1f0334c4884731192183c44c919a8cc71ed467e45418a82198cacd4b99819a053c5d24b518c3a07bca354b418b124d0c9184663a916198a57dc5ef10f24c4257cc93d1c552b1698492b48a6b14d40dc42a1854244a2542d3b923b511f623e85a49507424cadd4a819d4a4f1476a4a7f8e021c920c3c0fd047e06a492e88ff03724b4c013818710790fb61f683f1077929f6aac8b148bc32a6455085e12a2929ee04491a894cf059433a4721a49e34ba15ecf3b24063cca000c441057a00042ed841309261c8422344b18ac20cd42238fd910f6224425844798a22144c23c943690e7176c3678872949f1eac0f9935b2372245476080ed1d8d28c68dc8ed0945715d4c2f4a2984b2095c16846df9eea377c36f8f6a942335c468086df1ad127d6aab92dc93bf17ecb3681ad0f225b6c21d88568dbf1b7cab3406d835a0f243c896db08761e7c118822d14c204040dc806c9363461cc404721a8ba21ea38fc7210e3d26be11a937a933f061c5334379836a10ec3c8879f06f20f0a2cdc43b0b3516ee411923b0b7524fe2b3939c8b3706d42cd84349237040481445958c764afc90e85948267051c09995b291eb0ddc1e1479f8f2210ecb324505887207fc1ff42a3a15a43241518fd089f313e4282862c8733005c0d394de804716443cf401184ba0044011825703220e62475d7192d222332469cadf2d222b3a461c415160d227607b9486805f105c3d481f3088e21dc43c886d104648ec1f497ff005d219e28c8ddc90a3146468042c783420b1c726480f880a0d12403cf231e4e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x6161ab84370ca616242f98d1f036e06c428089a311ae044cc0e92650f221ec4321828f068e026c1c78467134e5af423f8184934f47ac376905b1fae046c86449a38f62190c2f986530b12480c6bc81b904e6238454481ed83da29ba352c6430ca616242778ca880d3110405387e30066190c329858900d232a43528a8d1a251a963208b99172901a622080a70fc600cc08988d70a7a164427292f909de1a9454689a3134e01a47194a8daa1e3f9a352d7fb17250ec61f080a70762492c3524a599a5e0cc45ca46a58066374a1d8c0a708820f6c20880ff06f70cd486040ff85e2044c1a380ff062a0c4c183829721be406c85090b50d4a03148c7837b076128f63b4875a947702d479049c7aa1e20c48d649778e3a35ca331c357078e0ee4145828904e6198a466c7b31ddd20de0da8d6708691d4e32185f30ca61624ae38a35108a542c10081b10ea520568d3879b0bda3072248c2d50922597408546a98c86194cb3097f70d521204a65976d0e8d1d4e615879312ed1d1e10184dd25551aa632185f30ca61624bfb8839056a1e343b491cf138d16ee5558b37031a2d1a29fc1ad0a7d029e22080a70fc503563208fc3278a355205fc5b72ff621e4a158d4c814f029c11a823f017e035413884df866a348c258d4731c7909c656f8fef166d035605f80a7046a08fc2f98589088237c406a849304e2062c1e49661292211b44a8806f2e32348c7268417088e399c43d8891058909c622080a701aa102a05fc0a704e202fa257c6db0ac252c21bcd2b50b6e60d456842c58db617b42574271a85621e42db942b10f208d411f9835159902fe05f8641014e08d411f82710316598423682c506f22e6425895bb1a9e3fbc76d44b1866a041436d856128fe21ec6fa844686f32b4c7f78b28858b029c138818b2cc2190c2d180bf046a08fc2f985891be20f244a8949100de2c1c68a8e430db612c420983811f9109c605f8dd0820b57746a640bf8c82029c11a844101aa04145cc80bf04e238d47f78d1a84e3062c11a95bb02c70cd4225887910f616ec45e87990db638cc7f784051a1102fe320810517320cd422080a701aa1ec411a915f0c86194c2c4827108961c8c43c887b0c22297c45e816518465fdc3ad97c50f161da40cf94b5303e09cc0b1862d004e02fc544841325b6346a138c7b1014e457c32185f30ca616245f882712b7611dc2cf85710306074c26597c509364cdc0014271820a110405380d5046a067e19a844b10f622f43cc86db1c663fbc68c418584e636b2083cb2f1fde2b62082c0a70882035411a823f160a3fbc56640d58f6208d411f915f0c8617cc3298589314a607421b87911be206b43659341006a0d841d3818903aa0f0403582730c5a1c14b4b40a788821f8c06a8bd3020a0354053864117320cd40cf810717f9044643c844a820f112c43c887b14be22f40b287992b765d8a06ac441014e044c12280d502221aa42db931b10f622f440c950f2da21b6c0c28e71020e3bd4110d5bb02ca5112083c5f31af235ec32186530b121e4421d81b5283647849a0810710e637241bc95ba830b16dc43d96d10db6206445e86a9066a39c42f88c23288a4d3c0b295bb1d71044608280d51c99041e0da8791078e1e7c916828b12024a24110810681ab029c19a810504e2112c43c942b1c8a029c19a844b10f65b4436d85f32a1e21e4a15931b066211040898245020a194c2c480d51af635e41328a3b1b623b6451e83c70f2210ec0da879f245a0a2c2768901251230ca06ac5f30ca616240098e891d36514c3c881b50b3e12649c9984c814f029c06a8239152d03560538bd3014e0354320930b082e2e2a06ac1051789029e05380d504722c4c08280a701aa08e498d8185160e50ac43c844b256a6154a15887908960c9416282390cb61e440da91e115c60b3c58683c704da5aac486890910525b449c486d30db6059416c8b0b0972598206ac105022203520c6d50f10f64ad2088c441048a0414088818d261a0b14a15887908964ad46898325261a4c6c6778d051a360f1c13696ab12125b4436986db05b2025c68c418d831a137c0f8819d25364a4226fc6410be2353c9158d3a831b4c6c32d87911a2a07c40ce9291151a39146c4841302ca1c5c57d83c72fee0b3cb938339281a5ba48a289090eaa5b42053c0a704722a5c0538239162604140538239030a099458586db13de20da0c2c331163250ac43c88cd0895029e0538bd3020a0356726930d1a45029e082818d030a099405380d509be3fbc9868ed889bf35340908d3e81ab1b6cb68887b1bea1112053c265088209142ba84e5014e0352132d5bb072a167a06aca591a31029e36d80a72da221ec484844b0ea61eea053c6430be6224c1b786410cb6610c418887b104a0c3c98882cf1a2a362413681f127ee0f1c889820d041e029c0b780d504c90c3e48493c4831b04440c2c18d030a1b6c4f78bc4831b56ec5418165171e07c46ed418597f660145c94111866234449868e1e820b60f42208111022609140ff86430be6194c2c487b1087218b4a2492a9061e19bc40a84df09c21d1c082800b031a62ac341877124fa53ac94241058ca6190c2c4862d09c2137c2f995bd27ca04140c28ce68e8f17cc32181130ca616240ff87b10c5a20542708f21088211845a0843907b6573c5448411060e) (q (ReplayFast.packedGroup 6 0x60c1ec409f80062c4c053810722be11043f1809f006a000c3218641016e4be4b5e81b716522cbc59881f30e2e384c2d485b52b4506de583841507ce2c0a05bc641014e041c8af84410fc6027c01a8003036e2ca405b8b2c836f06dc59e8b1d082a0f9a0dbc7870bda55045834107820e06dc71e8035031a39320dbcbd3020f029c08380352f9a23a40db81f71c5e38cc22a8e3484e32424b5541f791d20634a878909281a39120dbc1b717ce2fb422a8bea836f1e1c0908bfd06f62fea083c035000616ec01a8003020e2c1446197ce820f2a740908a9a806b0e3c0538035020e235c32185f30ca6162422088e92f9a15bc3f187b10f22607421b8df1139a1b2c24f801509c60fcc3164107814e00d492588d708820e3c47497cd0ade001c3f1981d0e5e041c6b88d69180235d2083c0a7006a492c1c788e92f9a235c2b78441000e1f8cc0e872f020e10dc3d881b90a7a190c2f986530b1219040348dad0a02347c10181b7239e55e49378047029a0c94225887710f221ec450923b117a1eec3de91a70c1a16e428d87171ad901a6053864320fa257c0344107972a2e4c6008b9680d3296438b90ef00d2478a07fc003071900d622080ff006a041c0fb976b1a4507de0018270820f03fc01a80a70882041c0038d470aa62e72083c003166e2b7c4e38aaa81ff000c0538641006600d407f8107071e5f340fb8d3f2fba35020fbc0ff071e07dc05397cd0006190401a81070c860e7c2d1818b0ce611c21cfc787014e00cc32088d70a7a190c83e895f073e358c6b2982b0e2e135c43c88a321de568c22585ad2fc10e7e3c380330bda610c36d88a5121229dc877940d0e9235b424a9552871f029c0018035071b00cc56641078066235c29e86430be61644272963925f2480c4388ad715b61e1c2f698430db64ac4326849510f623cc47c885b23ce12ac23685a102ca062c9b595a3159e182c38c837506e6534c23a839f267903fe05388d7000600cc01a85f301fe041cbe68d130f0e262c5ca8b9306f760acbf74107814e235c00180330be603fc548810710e2067ea87902c81ff00cc32092f9240615d456b8adb152221c42f686db074a14b43c3874914ed00d60538441006a4dec3f14035814e190c3298589088200d465487e2806b235c2f992030aea1f8c277819e8007029c22080ff006a4da4001840a868f1b7445c4035806a0dec00180ff22be110405387e30226027c2054035814e4be401a97fb1ccd0a3e32992f9240613b2001c441014e1f8c07f937b0f62457c01a811311ae14f432185f30ca616241a3838f035a4c5c6bb85250f2237c421b971b268215ec25d84b50936000ca9991d724ee09cc05a9727071a1ccc316841107e20c8c26a828f064a07c422584f110ee5c8c7b7438f8882029c3f180ff26f600d426f437b851e3fbc1c743478be6029c90192f908821f8c07f937b006a235c29e837b1fde0d1cc0e872f2ff616dc7b0987f10ed0d1e01a97fb1de903fe22080a70fc612343c883b1068e03fc01a81130c8617cc2c483352ff613c47998f5b2de65af414781b5087623541168889021512361d8834701fe00d432185f3071e13c40c68f3287630d1c01a86430be613c4613434781fe110405387e30be64be41a383b1076600d41bd930d2ff63ca21d8c0350b6e5fec43d950f1de90e3e01a86430be613c477f4347806a5fec60e40ff81fe00d432185f309e239c207fc03502265c642f980a7240603fc97c844102261f8c3528035089621dc43d9187068e0dec3f293f686f700d4bfd8d68868f610c60e40ff8882029c3f180350c86194c2c480ff19520a3c44f8bd2851f00d432185f309e235c207fc6430be6577c9b08441014e1f8c08992f92406067c07f828f0f2210dc3a986a929960b5451382cb0212127c8f091cf008e0a8e8068fdf02363ef2147c44107b60dea07fc3250882029c08987e30be6480c0cf92f9006a190caef936107c2235c29e844b10ee21ec8c388a1117a206407f84370d52059440a8c23288a16e461691c7173903fe192844107b603fa0cfc7b103fe492c95984390456573c0d989e307fd02fe2d1838b240d00d608980a7088200cc01a819f22be1f8c147809f017e4be4151409f8316598446b86430be6194c2c481a9107a5c6c90384bf07aa027c00c8de300b61f64269428f888200d4205419f806a029c019819f051e0a8e3208b990b6e5bac6a7428f814e00d40cf803325f202fa0cfc035014e11043f1828f0226190c329819f2d7a0a8c0da8791087608b4444978d02150a8e32082a3151a0cd45cc844b2dd63b6a151c335022250ac4938bfc833f044c46b819f036a5b1c21d891304590a3e2f983b325f2067e0cf8a8d0b6e5fec43c942b1db1067e19a844b10f250acbfd8bfa830b1f8c3c88163ad8e1db421d85db03fa1cdc116406986621bba01ac0a70066190408988d70c8617cc3298589088201a401a93690b46062c3b996610fc61a9419a81851732058c24696c5097a0d1cbc982a319f506169b492f902c500d603480a711ae190c2f986530b1211043f1937b030a1e44c0e84370a4a37c401a86cb06821cfa0c2c033066a112c43c8927033e4be468d40ffa18203fc2084069814e00cc08985f30ca6162422083b10fc61a9403483571a3e10dc0db81b10a02268c0c283c702261014b2f80eb2035) (ReplayFast.packedGroup 6 0x5d1c0b489af159905a654b8b8b0bc611ec5e1937911e648eca068bca8193000405380ff019205a40c085fb033608fc1338d39030e3552133d6391ce608fc2fd80a701fe23fc0dc8267121a22d4c32982702ca19d49af8eba84cf60c45408a4d0de9066e2fd8ae1164e2d2411a818794ce530a0b4c0ff088211c421f81690f0e515472741699672352474b8a33047e4f84ad581868193029c00085e301fe05a4064818182c6029a064c0c926f223f44408445162a349420995f882d3029cba3800101fe0e6c0b485fb26da06b45708d392c7208fc22a83c91ce65cec96b8d6a82d300040538aad2dfe115a064cb391a923a5c51995a70103099c0c34001866a000406480a7010212c40b480ff1c5607c4089863b00063934246841703022f4cb4f80c3019a17ec0d680f10fca39c44cf91c50c8a159c14141699c9a5cc46c8408180020324053808101fe12c4715848d262e2f4a040ce87000303240538169066a020400084de814b1584a47400183e2110408981430bf606b427887910336178c97281650066194407f86530cb6387c4f28e450a7e0294322806f1b12605c1948e43059e1b6c2b0866f0001137e040819b1fde38ba052c63b09de138a040c5e303e24b940b284410226050c2fd80330ca203fc0528791262e06b4b369733086e4d04334866f09e2178c97281650c76276c71284e31b0a606cc0b8081011a388c01384dd09bd0ca638c964d02090296220811302863fbc10a863b01fe196c4f080b11c3a2e64b678e351b0e029471b855106521af20b4c0a702d20322278c63b09df249408844e389c6178c972817b0c76160c225849b10ee21e43c2878123a648ec2c987bb0de61a8c16f44e38dc20b6eb8b844a82d3066c0b48e4e833718ecc1893f914ae240c08b89b082d303fc716811302d2101453e41698882044c0a180ff1c5a07c47f78e3f06ae178c1e481ad0896126c0b488768193029cc1e80c90336348c19a82db046a06a4204863b0bc603fc2718e3d0f0e29dc3a086db019a399c97c8e7089c73b8c751878714ee1b6c36e8f29260e36d225ec35b0e3d0f0647a879e85b712345e942c7858e2f4a0cdcd2302265c644d780ff0336166c2468be2812353dc2b880912171066e4d7819b089621ec40c947717a5066e2468bf4819360f405384bd066a03240cd863b05b62e6468d42db89c61e4406481ad01fe18ec0cd8d1107925b6c2fd96cf2cda34540f987a93062530c52b96b31baa240c0b280c308263414436853f120a0f04677835b05160adc38f82da89c70cd4064819b0c76178c2538d3b1bea5aca25ec0a7307a03240cd80ff097a4c5c68844bd866a12f2052c6450bc6129c2fd81130c76194c2b384d909be38cc2af84ad23861b8c372858d0d1e1e2cb8292ab014a09ca26fc6db0ac247bc236850d0e22604225ec5e3094e344a0cdc441135e102c0cd83c913bd066e19a89af0bc6129c0cd8e2e81935d1c5c580c9033718ec0cd40c9ae8e03245e244b5ae8e2f0c5a18bc481935d1c31d80ff066a12d42cd894b1732032225ac3350bc6129c255d7471785032631d85e30936112c391877f0f0a1e0443c86110f4e4a1441191d32476032439785930f761cb438a82de894f1e1c24dc8610f3512360b9863b0bc64c7c2de947088e35d1c5fb9455180d115e5cf97471b0106160538e8702c75d1c5ea40ff800603fc7d0805481ff000c02a859711622424a1a878725aa1b742f180ff06de058c0c288d32c72115ca648d01281a33ea22bcd47281a350222acd032d9635220c2c36f0882102c4d787e282c70dbc001877900aa165c4588909286a16f496a86d302fa18ec07f84410326423c1ef841102c6061419c90970e221eec90f8b9c830b178c469416388820dbc001877900aa05f40c9840b211e0f6c2cb88b71102178cb7f88eb089503fe00180550b6e5f7c2cb40a78006015204fc7350eba237c4509255216501a6bb58b14806b0b2c33940038882029c04f806900061f8c07f8007040e348a001c069014e027c22087e30006001c69187910be6190c2c48653036a33f42ed4003813e029c2208003006a235c03487e30f2217cc2c4865315562d1c9868adf036a058a034c0a7013e00d4220806926d2102a034c0a70066190446b809f0be6190c0c280ff0ade479494c845503e650ac03488f326363eec6b18d6519f2384c1e38f9288ab029c07f85f32532190c8f28185006600d46a797dd1a9903fe0c280a701fd061604f85f30c8616243298441036a06143f18cfd1bd9061604f81b5014e235c2f985890ca611040c242318462229a121c42104851026103852686a710ec67f42fb85f60d4a1f3d8b108ad0b063c882c087b310c428e43b18f6214121d2c3d309e502ce18680b287070e0cba8439f80c633221c7c5f717e10e3630f852e804b0094c5a437b89ca129a129c5611339094631c88f684871ea412941f78ba610220dbc7b11301048635c97e6820f096412841058c82247a05bc2430ad1027e0538441013e02dc0038d23013e00d422080a7016e001cbe688e9020a34ec0908d3e820b041c04f80350882029c05b80072f9a23a43c3810508165b4c8f589ee820b04141bd8d4e824311546a040b7813e00d400180a710e23fbc56f812115a5027e01a80a70c8617cc220810722be06a4b8d809f11d25f3492e93d70316))) (q (ReplayFast.packedGroup 6 0x8ec0de92f9038208ec97c84b10c86235cb5e853d080612340f9886b1dfe4204782448d8be205c47718f3b0b8254c20e0c1711e2611c47ba85f103420334b0781c088e32dacab8943508e106f611d848d24ce07bc0de84ab001e2c4a0dec23b091a499c0f781bd0957580c03141bd9d0e08ec246842f2b5618540dd8a3502e217c4a7c88f311f6216c33b8375037a48cc12f806f00e6116c8418dc8891b1234258800f080612ac59b91b9168d12c60dd806303261de4c1d89068957100c3c190a31e5221ac77a448d82e23c4c7b58a190fea23f4a0a4471801e018a13ccb011c16003c3c3827888ab009421fc43f08a9115e3c68361271d11560008eaf06623d5a21fc0012852396a1f4c6db12c9009601282ce878317dc0d6875b24fe1e343b483bc81ab527c06a414f8ab6053c35d438d8bda1b6c7844279a86a018a012c279004a1f82133c5f72d061612012c267004a0e321cdc0011c4100963f180251a465a9c0b28c14804b09041e681ad085e3d648af8024871b2f041338249171608ec93381b5085e18740fe81fb045a0e345e9864104763f0c481890d24aa22d42cb80630be64d8446b8a352bbe5db41778bc5131a116c5e68567083a5af483e8ce8871b08ec933861d036a10bc11681fb187625a44b38c07278a243448488b5117a165c03185f3146a482c45f845b17620f2c2a283bd00ca28143dc8fe084cf0e34201936d04cd0e36124812f171509e613c838d1c763a1471491b91c950e361c6827917a25a64690438d84f20d460008e5884f309e41a8838d07363494ab582e11a8e34dc8dc82e11aa50e6e1cd81a90bf6194cbde83c11c7a19041708fc30826242445e88bf1b0e27841eb885687830f0480982e11c550f063c181a9048246e4a1a80630c86235cb8d853d1c9a46e40d4864105c23f0c20989032ef256ac4f3947b083a391a1cdce3f1c5a06a42fd82410ca61e1ca1a97bd00c63a1c0d486432e361e1c320839b1c9e07cc3d493c52a82213c48185ab0b52104c44597792b5639cc50084d7083a39ea1cdc6410f0e4be472795410bda39a21c6c27917aa2f0c5e091b917890d460008351071a34f46a58d61237234aa1c6c43f00021cf40f78e5d1c6239046a18e2086a300045fc8bd717d246e460942e18c82483a163c0011cb90a0e38b8c0a84f3100c3f142678002345a124c001178d07963c989e88347473cb9e419b8da65b920c3c1b508761e441e04185aaa220920c0c3311d0505a65188f0e82c703ac32395e881ff1aac37440e18ab62012064c7a3239502ae43b887910f6228491d88bd1ee2148c2d69450800300042c340a78c7607c4064409f8c7618fc73640819d364bec6c940778a921b6c04f4069892a16fc81240038bc627d2000c3510156020405585fb0006029c07f80692c7208fc7438001040e532469b86752c8a059403780951421000603480ab0002000c05385e31c9a01dc71e8d91082a02beb8191ed267902ae0538003000202ac57380af17a502ae0c280ab00d2000400180a71a4608e49cb98c117a6393473393650db64d2a055c0010006029c1638e3c800302ac000808188825dac034400181fe000c055800126da360498b8d36800302ac001800101fe110404089af1a4502065b58d8115163b5404093e0815702ac0f88003014e18ec5e980c982e649cc2f18173267102aec1e8003000203fc05580c92dfe348a064cb250b362b7a055d83d000600045898bd31c7a000c6918787014e51dc3fa88fd2dca1b4c0d0859508da1ec40018239087207fc23d84eb256656cc1c685c90bae204c33384c9282a399a034c00100062c4a017c5fb013215c4a4884ca8007029c2f1800303e24b940b28fef000203fc220802f2ed601a45828b03160e06b41e49731082e60c43e78ae3120624241a59817230e22f45859001255d01a60018441005e5dac053800100d200cc7f7821501fe2c14c528b02805f029c00080030bc607c4972816d02f61944ba3863b0b0603244a18947178a00bc3d484173062520c52b832b120602ac8c3886d29c20fa40d186f905c1032622080030286029c000806903e200ccba380c90f2210dc337866901c20d5c058894526362e841e3922d27ce10142ea819917661c643dd8903121a461c41482170ff203c45e584c104f1038607f8bc081933fbc2554069888201a40b14003814e000431d85e301fe000c0648169030203842fd8409035a061cb1c823f033660c4a61890d02ca22d433a81e50b260254390419b835a34a46a783c92d9a4b5c6a64187814e00040648169030203842048acc81c3029c00080c902d20604ba3818717161e44ba3863b0bc6194c0da843b11fe08e49a081b90eda5b1c9cb822d26fe1894314872f318233f407885db0cd603843f498311206243448488a1116a22f45e49827255e30842dc887e81c3038428791a50a25061eba38a96830303fc25a81812c7208fc0c3819b0f0e515468a41878bf6061c0d484411c5e530c4f781650dba1b6c9af8cd70492369a0c3d6390f0e0944a2a87171c890606582878728aa2c1a0b4c0c9014e5d1c00080ff02d206044d79317159e58e4a648d2f043233c20c0c1812dfe2e2a0c0ca990b362a420b4d74701fe05a44d781812c7208fc0c3819b9a82349ca06890d121222d445e9865117e05944d48cf2830f094438b8d1a8303) (q (ReplayFast.packedGroup 6 0x90446b853d25f217ec90187a32396240c92a81af0476510456d423b8f46472c48588e519ca1d7c39a86db1ac906be12088d70a7a1e8c8e58903035251ec8af8f592d3249542fd92032c5102160d780630c76064c1788779047611c439484f117c625344a78b8d17b637f43d187830bc60b8406896cd26d6536c209905317b21b4c36e8bdd2b5603acb958085174513c6178872902fa426426fc7190e36309a248d383304d11c6031823b0c764be42388be317b21e8c3c185e30db64daa238c06304764be43bc819305e205f4207845b21120cb424892990b92177494e847089231784555423b84762e34b528b9c88e354545ce41af801e06bc1968a96835f003c0d782f1311203ac22c845b20710dee22d829e835f0bc42f98b8b04764be490181af29965db4a6693ff0e76116c3ca427983e24b2c13c88210c0a4d1a1aad61902090b1e38c871b1ea10ac61aa8024830307cc0c042138002032c0688b4c8097009402582131d09036e06d919f034e06ac2474213858e12441098ed508e20ca4593421386f61de4031824103e205f426f821305622dacb1c8f7489bf0bc408980cb20ee409c7d395fc86f709042fd81f1001e235c29e837b1daa2c9c0828bcf1baa2084901860d2e463b221bdc643001e09042fd81f105e2137c1bd8b6b0c821c6440d890d121220a445e8211117e059457782bd0eb65fdc1eb868f0d7e4ffcb1a437b91ae14f41788329024e3dec2b38f750e521c6c1bd412783e203cc093880b101a5c8c4118603268d137e12088d70a7a003c2fd80cb16c22dac97c920310362d5c5b2890d121217b436d8895117a4de49a29085167112465f282c71876124415880628923003c1948aac8097012c01244558b0a08b2158c0571035012e025816985e2103a025c2c717aa5a646924025859e05a4012804b056211547148e2b080612447c28e1e892306740f8817300c6003c2488b1911ba240c486918724aa20a49fb94ed284e4d440788e9f0e5e336474e4455804a012c15881712ed10ac67168025009605a4742981305624d3403142b1801e2dac158843f88b20d4622e958c856307c42f88f1b022e04747964169887e012e16782b1004a012c0b4958900c505a6158804b004a11542788351079a05a21a8c4f11d0a1e0c0b485f706a208f4226988725c2059426f87c91f0a23c47b489531bb9137e7a184b51e4d0d460f884df084a0d4226fcb451e8619043d187bd09be2434323882926a23cc20b4d7871da60b840b444f19872300c21282e1186d115620182b0857b17dc15e435185c23a0a15eca3d24fd0ac6025835084f3109c8de41cd8b1228ea025c0250fc609e42788025039a14dc02596a702ca018c31d81f1041a20843e482b10806580c75142b1ad4e0594279404b80c609042fd82b1057a100c84d8b251d2a3a8cb1c80b7084e293c76083191d7215bc2aa844f08b2012c8be40038f461e0c00185e302ca4dac8368d96857b0af403142b180c607c415e84032c060ac215ec1f108aa4e1c3c1952f08063a220e6c025001e07346f98b130bf6090432181f10806393421287c90f06424447888211cf24d4490196bd25623d6a158ce9503e2109c9e982b121220af20e6c1cd004914763c1838c839b0734b5381650c8207c4b0c820c839b003c0e693871609073612088d703e24e1c0e68ba51c6a159c71b44f18fc613c45d9450182fa13ce31d800289e32f4c2488403178909e613c8e2c88e358e400780b71d86018cb668eba84f31f8c5ea85fb09e213cc2388df304f22c04b1c98871c2e08646c1447180c605f412085fb08e2405c03784030a0258e405b98870dbe1416a618f2b2d9a3cd2280cb6b29862d22238c06308e21404b1c806302fa61942f191d3116223cc4849379281a3c02280d563286913ce0078b1489e300940f884ab004a14dc28084f1080613cc3208b991e02490479a44f189e21406b53816508063a1c0f88641041a20ac487926b1c9d13c612092f90bf6480c46b853d080613c4279d7a31e8d13c627984f11e0e490479e44f39dee490479544f1892a03cc32081f10bda1b6c3048ee50f52628c9b59187301113be36d94b089c72e6478b43ef87de0fcc1de44df8c820b8420988dd078224340b2925e896b17b497544918f92628a246cbe92ed62caa22ad61911890f0e3228317062a24fa0c0c5430b6504be26c944e804b009422a812f030238a20e0c00b04de29ea0ded6a91c9506060128455030204be09781bd1a6e34e432084b50f061e8c32085f10be6003c56781c1173234bc23b95bb02ca297c9b589150da6512c94b8d308383003c56785f30c8234b45cc81371a5e34c422e9202837b04bc1988d22825f06f471581bd037619040e08537092204bc246806302e6000c1e1449189225d1c031449184764be4007849109bd06be00786432fee28d416a8a27021606ba26fcbcf164d0f0ea618ea4838308ec0e0926703de0f0c9368062878708ec933862503de10bcad58615025e06d40de81bb146a482c2f986410ca638b446e890d105208340b288390f1a0ef41e183cb10e507060de81c1092214da25ac06302e6000a248c40320260b820e0ce971d7662fc9808063001e576459341bd847606ec1988df3037a070493381ef0956123611d842f0c2a5af48f281b5111208b4329810b09225e343c688388383) (ReplayFast.packedGroup 6 0x3134b558c468edf1e4400086df0b36061c0da843b04fe2dcc1568769800211042d9844a855b000443c923b055a503465b42ad90f6211c43c923b0ec60004b558ac130620ab47368c6323c25fdc1e383810ba91d8e1c4837f0779181e38c832b2d824b6c30397d68ebf0004195833515651d76000984e8e8308fcb2246558e822ada2aac6db0aaa1952084c4dd02111d6e2f898188e8309a4587473d868a432a39ac7350aa2596a39dc00119091cde6608cb5108232e2396c589080a1ec4ae395c504022a24b4a8307061a0542391c55b0e3641a2390cf5b2aba3d92386c6db00e615843b1419b892616e40cd84d08dbf08d436f470b82ca14fa37ac00118811bce24995908923301c60f8bbf186a12443ff445788ae0eaa377c5890ca65fdc1d38eed2b765db43d982732b091a7e96781750c7217c422586b9093621e443d87850f02474c91d88bd0b261af4b9287990d3e12a4374c7a705bd1b96662982719851b8e55e9747153d1b8631c936a8dbf17ec41e838929111b2e0008c8c8d7f00040a18b6c8d7b18e43de46bb80022dca35cc5f1033a27fa357ccd128be3352355c6390d53178c9744535a50e1692125c12b1379008e125802302ee2dca234c46908d614d2111c015278104b6096806504465e92352c6cd313d19ae23b8b52808b01147d3818f01e9170636185c08c3f2c2430dc0011569183630d87f085bb002c16e460b971201cc66a41df83be073c2ed42efa42e204490a413b8e1a04ec17746098c8e1aaa06bc6af01ad181632c96ac845f4f941174601807e3e3a2f0d1cf077d174e28c8c6a85bb19f4148405380a6200c16e45c18a52477a2ddcc8118fe105463e45b399020cd455a459598fe4c345b9458d831619ca2c3c6db189515a666e846f19a90bbe07782ee8abf07e470945539ab21c5c6af44df89be14dc38d8cda89bf1c6463a447185e2137c23842ed9e6610946b842e7aebe5dbc176865314da02e433381528323003c20082f1072206441d297790ba24fec1134191ab560bc40c88887001a0b9c1134543819603445af452585e203ac39485248a5f0e4c1c896c880d3193c5ce8c1d185a57ec1ae80688a4f2e7460281f1281e1eac212886e803f17ec00f920303711406280968a803f17ec42b97792406007a28ed6610a0313fc46b44f38d021a3c39244f18e161eda26fc4010ba112d63c187a326d512c685e90cf05ea409a255c0010c7e19047a84487800e357a238c76f1e3e0bcc7a242118c76619445b88b1105624248fb821087d3530c70840ed8f5603b448a8486871b3e9c91b428f851e0efa0a7c6410e2e03340a7437ba8fe2422180c0010ff6356213cc5fb04f10ac6b3085f30c86180213cc1a926e108ee0008d5f14ae352a0d7c00115aa03346ac41278d860b5a074d3430e490096288850f0c5229fa001c003004a03a4178841108b2117403181730376064c83840e9804a03a471482f1024e1042074c2b108b20ac422e802505e2103c11d924b00060ac40748279060103a60d78063037603a21aad34314fd0c66068904684830c0c80d423b804a000c158823b02e2090418083310be23c3c8df8d7c860335fcc098f8284f350a47414241804a0bc420782b1000605c40dd845d08b25694ac69071126e063c850804305fe406a11dc4b1035f0bc4093c40f08b20a842c4845d11ae14f432982f12b1a4284179830105fe42d4b74901b07f20fdc140872881d3064c3bc8906813f3d5413a804903c50216b0a8a8504e901de11b924a80975db4175401d834e467a001c7e100960094158801d00ee0bc404281af024e018c04f80e9016e1ca46fe80031d823ae406883190aaa538c763856f209a52948c040e985e203ac6fe872901d20bc40758779163e034482941af810a09042fd963925f2480c0d78eb910823b1a0d7c7a32396240c486925510520414a208b20810b02147d08062810b0214093c24105e2003c15080eb0e520dea042c2410bf6480c97c9639010a049c094cb6310822d52093c2410bf61914338853d2406032c13c832d024e04a4782408584824be4b1c81f10c821e8c38c91cb127224344148105010a4cbcb5340858f46147459640779782021403b806303261de42784077810a0bc4321800f01d61ca426f80e900ee2a8c555845d2d7a574c552408583e212ac2f9800f08ba191433892f9240614f403b812706aa30b203bcaab096a2a8200ec085035e01dc00e82f10e5237f4031877908e234bc06896cd20a634b405b80ea803b01dc0d7823b05e21ca4031817d0ef211c46b880d10e36426400e9052847714040314077835e09042fd82f10c8a58e497c92030ce214f41c680770f46472c481823b24aa06e412081a92d323d64a3d9658871b090497c80630c7605f428083e9071a35a21f4c17d048217ec90181b925f218ecb4c8f5909e60e363c183e8835f0904178800f035e03ac394847111ae0e34292cadf1ae2148e38d80e8871b1e8c38c91cb120649540748783071a510456b856b15b503a6065832d01d111c61789699081d06be120800f0bf60bc497c920308e206bc03bce071d7201dc76341af88e209042fd920325f2235c29e800f035e08ee11d8ace88e309042fd920325f211c42918d69108235d2291c2410bf6480c97c915f2d323d6427988411e0a46e479d44f39dea46e47944471801e)))) (q (q (ReplayFast.packedGroup 6 0x66e0008c4d281a08644848c3d117a53243cc8b6d0da6161c91e85f90aee13340cd8c4f08da225a0abc157080a0004642800118de0cac225887924765c920abc15700020a243c9961308890a260008c470ee62b146224157815200042ca86f4815317ec3a04031805e044c22087e3000208e414496390aea11ec97c840d0816038c1b780ab02ae0c5c1898339060e0f747ed86ed22e644548999045015200c2144c6cb08821f8c0178289005e23fc0dc823908821f8c329840b0822004cb7f843903fe4accad592a90b9e06cc65493a30cce055c183876b07610a2611c8001088202ac1448405087213acad984df0e5250641d8837721bd0a2611c800118fa1e1c6428c7f28aa31fc64496ab2f9a2424c218c82815723fc0dc82392dfe061c0da843b2d8e103412c86cd14c20a249c595ab0e7e0ce413693a311a100be36584410fc61cf401780ab0002050c55a84e500020cd4184844b10ee21e443d923b117a00dc3dd87990da61b6c3a2849b247a188c303449b800232943dc8586806f112c43d88bd10f248ec8e980010c72178cc3286bd1b46164c3dd84a70f321e9c3d28785006e1a8c4bf86db05bd0c263c88441081606b4c0e872f0bf60cd42728001089621dc43c887b1142474c91d88bd06123dc43dd87990da61b6c3a7849b0c0e4784249851b199e188e2b8985a8c0f3144a1c8cde89371b4c0008361a47a320a184c0010c72178cc3286bd1b46164c98d87bb0f3205943d387a50f0a00dc35186db303625bc16f40ab8d9611043f1873d005e102c21c801303fe4aa43229449135e000432980ab156e2a3c98d85f11562217c58785890c5a172c26e8091157216cc25340918b1207fc32286530f22492cc0e8435036a19b48f0870524721ccc1af8361012102ae36584410fc61cf4017840b082226bc2728001066a02ac1ed844b10f622f40ba822117064c6cae7879916de0ec43698309060e0b62110c819112222f400085f10e1a126ca8782211949126e9bc8caa82eb0cd400085e302ea129c5bb40ab88821f8c19a8439002607fc9548645289226bc00087910b16492cc0e8435036a19b439780f120ae05dc24d8b830b12112c2e580ab1701126ec0e8441086a26bc21c8791036a415c078858b002607fc95486452892194c2db887b112220643868d67088f607439780010ef2334442280ab095a337a0bbd81d0e5e0cd427280010b221de44228175089621ec05588bd17021e64256882c82eb178c31c8335000216dc967849b10f205dc0ba85bd0f0a1e048e9923b12f21fcc2c986bd0f761a8c374402f8e7a1b2c22087e30002188c3e784050ebe050c98b841b005e2ae220dc0010f0e112c43d88bd2562368c223841b0fc9111e000844704ca31cc3038c4a888f000463b860718a100be98b85fb080a0004638871926361eec62d890d1212242c48783d5112a22d445e88e51102111c20987f10bf618e42f198650b26059423681e9005e176465294bd0ac261820a1c0010882050c35f87b7155d181e0d286068f9f188c39e86cb08821f8c3e78379800231fc1bc887910f648ecc1887e88fe31b3c65585610db6062ca5847e9b08600043678feb0fcb31441328c4a8f9f000422087cf155e2aec20b973102862ac40d688830b662c3c31c96b28f9f1e4400083350f6e1afc2fd81ad0a7e05940c587630826111c43c91d330ca32223dbc335000211040dd82450286112c97c887b18961eb644888190e19188e39e86cb08821f8c36f8623080a166c3af87b700022ddc5b887870e32112c12887ac8f6f10143af800108961ebe43c887b247622f49d287bb0e3231c23d6c87b170622f413292b116f91b3e65282651955188e220873d0c3e1b7c0008b73066a112c43d8819112221e491d86cb0c1b1c340008485306231fa242cc8904ca320a06ec2590b163fc406e435ba8660d6c1c583bc81bb06d42c586450ca65b1ca298c870cda188c313862b0f5a1ebc03286cf27b21c7c34c860d0a1a121406e473d8d961cf40cfc44108161f8c000819f0f6e1f243d58aaf0f722ae23e4c001189a329c3dcc41b1ed91ede000981d0e5e2ad40008c85066a60acc0547b3800211040a18c4d0f5760e42db419f8882102c3f18001135e1eac3d98ac11572067c54747b380020cd4225887910f622f4c158ca7274a2dfa3d5c441081607fc3f189af0026104400086532496607421a866f0cd25a542c487b30f562a3c55b9395161d1eae19a87aa8f6700047368b7f10be32623d5c7170ab63ecc18b8fa88f3f0ddc1d8476f8bf6591239ec6cb08821f8c000873d0ede112420284df0ebe0446bf88110889300043c98379188e2aec650833508911e4e000887710f2461c91d87730f263284b7d8cb68f270004a4096ab194d1dbe39e80010dbe1dbc20284df0e5203ac3af8441068a5bc47f9903d023e187a3b7c0010ed22ddc5bf8b79158a5aaa3b4c0010ed21dbc2db8aba8edf000495a85b715711da600088790ed260ac65b476990f248ec43d80012d56543c653473d800211043c8876f0e7a1afc2fd81ad0a7e05940c58763082616cc223887923a648ec98b80010ed2619465d476980025aac64246bf88821afa39ec76f000211040dd82450ed2101426f87290ebe1cf23c6c75d00022abc6268c47187a107e2ad841e8ed306ec00084410ed221e491d81430ee7) (q (ReplayFast.packedGroup 6 0x7a4a488199070e27bc3cc8f171a9623c4479826503e2461c4118f15042e083c2b0811722810e1e36986dd0db60b642688db881cb00bc06487e301aa19b41bb840501ca2cec37194c30e160e1a072c02f01921f8cba380d50cde19b43348377080a19045cc844501ca256c4ab8bf9048a302c4f78387030e10ec0da86d30f22037436683bd097a45b2072c4450c822e6420286df0a7e0392222c165072a08448a4811d1ff903962f18387146e28e478b8d4b1dae07c43c3825125ca093c388816508da07a428685110c4e03940fb438793de117c29643778ca6379c20687b102da058c1f1861e861307fc1d8826ba9fa18b20b6cde70e320154ba3825106122a7c98b8b2a81ab032401780d507160e1c1c497f702da0e7c31c826b068a1014659926b121222f46d187990f0e1b7465183c718bd09ae31c826b080a32cc9358909117a368c3cc87870da61b74651986318bd09ae55e84451bcd05b61c583892fee0154ba3851d07160e24bfb80550bc60e1c1bb836f068a0bc42028315060e181c2fd86df2c8a0f542968b3b1a9607c497290ab21aa409c85e817b02da0314135451d87160e24bfb80550a3a379c20286070bf659141ea85bf0a5a2cea303cbf9278a27bc48486dd117a2e9c6d183c70f0e2fa22dfc38b0bf659141ea852d1b5e0ccc867452da78a27bc48486dd117a25046d2451dafee015438c8251088a2a7c3b78b2a888b0cb486740d5819200bc06a8c8087d343047e998bb023a0c3480d43099bce1c6419691451012452206ac02f01920354184974700aa0fa418b8313062a0c1c58488d70a7a5ba47e990a1203642d403882fa86130c245e340d5805e032406a974700aa0fa420284450c822cec7e98b9900e63c5c97c8f14888b00bc0648b0921823f4c08e8a5687d3379c280838d8e32437a06ac02f01aa10141848bf913de1b4c36e9825174d0c260f1839521c503566f380d500aa235c4d2852d153d03566f387190c82178c3dd890d121222d445e98650b261e640b2846d0da61b6c0f18a9f181214b426640c9889e1004203845d08b611643ef80c913a6003c03185830bc603541c68997197e33b41848b8707d231549bf84450a37137c70143e98f06193c0ce8911281e1b4c36d891719a61bcc2df438d880e100406a8537001e018c4e9838d15160fa461d8173014e146c6c043e9ac7202dc0f18f7507d23daa1c6c00f00c618ec3c1838d02e651c228dc40708024dfc22287290322174478e438d880e10041c68c052c7202dc0f18f331e520fa60b28960871b2f4c184c5372c721b7c05481e30e520e44b298f9681ab003c03186390d56035463c8cc10e325ffc48488bd0f321b6c86f86af25f21ca206ac00f00c61aac4e9851b061205cc053952501aa08441f48a4d26fe03442228f34861318e42f18c07177e5ffc4f7890d0da61b6c45a8c1f0b2615dcac140c98fbe116422d845d080e032429b830920662daa184c40708ba116c22c87df019214dc1849033158d0c26203853706120e342f986430d3e2c4a1c6c40700c605cc58981bb0196406c1c690708613101c29b8309134a40cc55543098802018c2f18309168e2aac36f81e315be0e4448886d30dba39dc5764309880e0c22064c407080203240dd86070a3a2b2463c8719065a45147f6872925f2182a28ecab5080e1aac03185010a6e1c64bae45018e5214741ca85008c0f181cba380630be6190c34f8b4916021ea438c91cb1212610c5ab92f916c21ca407590468d3f56347e9811d0236406c9f190588c0f1e0c32085f10a6e1c64ad140c9880e03242ca85fb202e078cac9816503165534031459596e22a3c38c832d228a1ca44e492f92fb620b48a140c9880e1004064851b177e40cc556451b8bf6405c0f181650316018ca61954d0f0e3b92064c4070a36190435480630c86165454a80c91206242492a984328962a84b5e8aa48b2b235c29b852d8e320cb406591452072141c394451b83c605940c588af00c5126e0178e5a888b15d4c574309a06614da180c56100e63fda134cc0b17322a7a0abcd4b06022b52088c349207900c672986411732187a017c6cb005e055cb1c800104d200c4184803104d20004be88c7c806300bc0ab963900022dcc36584410fc600bc01881570222102c21b981d00261104205884d2c72000463d897510be1114644426982ae00bc22086cb0fc600c4088841101c6004c205884d0aea58e4000896b18862db42f8849b188a4de447991d3247609a43dd8c510e2220742888c4f08ee129c62591b10a59126e36584410fc600bc01881570222102c21b981d0002310cb1c8b6d12d6004c426885f090b3144222c81d30a21d4a0cdd4cb0e7d0446b1c86f503360444202800106c2106c63e436180020cac6374111880a0004c0e836116e20cac38c811086c31cbc202800112e631bc19587190d3e112c242887d05131b6c3ac419bac7200042ca415788821b2c01780310002055c3e4819b2ed60a24184c7b916ed0a2638b863d00025654873419b8e2e18f40008c45281a1e1c12889092b46314445e85ed0be2190c3cc849b267e2db20abc4410d961f8c017803102ae102c000981d0e5e066c003976b0cde19b4334873b16e61104bb5840b303a10dc2208411081600043298c7b281a217c4848c89117a1cb43cc976d29961b4c36d83610e7d) (ReplayFast.packedGroup 6 0x46c4988273004e18b426e80bb09c22d3438b8e5520c5046e32996e900a626b413980270c5a13742a9405383e23f4c106901b022a3e1a015c1e30bf607ac0ad81ab035a173c0b283e105e2194c08d893312622cac3c3954d00aa190c46b818903ee09cc013862d05ca137405d84e1169a2d042bd8717043212848a28ffb208e44d4831802b00a5046e0f185fb03d6056c0d585cf033205943208653029e0e3402a864322be062408d89ad1442356208dc1f11fa60834860882102364fca1c6c5912ff10e260d581a703471d1c013417f8152196c22e84590fbe000c0bf800f00c61de40d1824f8326090e0ed86ab1712296c84741db993a241c5c341a3801e018c2fd9639016e405c0f181652b26553466d96cd0e4105fe05487df08b2116c22e844f0cb6000c0d1824319da2b240bf8403049e31e20bfc65b00062e246768c9f081e33043d4817f00c617cc32183e903b6438a121c65b0006068c646865b00062dcc2f8824329f10e1e2ca8b86848723ccae1958d247646c20d1c65b000617eca44901703d606640d18403070e090c6768c79049e2b221c3cc55155e30fc127c719065a45248a2976d27fd090e32d80030bf6522480b81eb0332068c2018243158e2ae455997351035090e52e903308a5068eac981a319da330464f8c57048632c20d1c1a3188e32842138a5c8347068c62195471889068e2128a5c81cb30440538d5e81ab5cac0d140c98c9a6162054c0a90192126a054c0c9005e1f8c06a80e507160e24bfb824f07160e24bfb805502260be4054823f04725d1c3038b91080a379c38c82510f76123448483c7117a22fc5d340a9afee01540038387015214b420295b71bcd0e1eb1c852d080a11ec6f38b910e320c66b40937c85f3549422240e5819200bc0728c8084d7190c2c48653000e5f344748c4919863314654984304e232ca127c02f019203543f1839f0c72061465180ab1892001c3378386830b1e1c128824f0e221c5c38c846d198a28ac6f340e5871a01546ce86430be6162406a80c90fc600bc3298319047e08e407281850a5e133422f87b1080a41bc6f3872905f20fdc135445f8be219042068d4b1e2e07c438b87bb2b46240c4848787230e22f476b90010f32175c369959108bd13365c88c0b17f207c44bb88e2830b039432185f30b12190432982651af235ec4268bc70be206142028de70e3213340b297f70ee21eecad189090f0e22f43cc86db3066294c77384370cc513362f8864128d2355c36d9551104a242499091ca830b099432185f3081a3c544498daf067209b4bc282d905a25a2c364866a81cb367432083e10f5207ccc51840d230e061407285f10b7e0594bfb87bd099a24244f788bd0da61e6cac8923d0a7e16d42eb900113d916fea3193891ab220ac48796aa830b0f84206826501ca1334bfb816507224e2422f8184899b0e4c266453fb146461c29f8b91022e34f229fc1f307c2044ca40848d01a64d9a18cc38d00aa190c2f9858901aa03243f1802f0ca6001c474853f0b7e1ec42028ca920de379c2808d590aa60c622dfc0d511d25f34064802f1e2a5f7478b453f81aa0e3402a864311d214bcbe680c9005e0f8420684cd93de117e369987330650e362f1864101aa03243f1802f071a19bc11f974701ca2fe42028de70e321eec4868909116a22f42c9879908da1b4c36d84cd181103961f089ef081a1b4c36e80e4871b001c22f838d2c724a6429685c908f64b645c8953f1a790e3622f8007015214b42028de70e520e32296cd4b17f202ac98087871dad144678b96cd1e2902a636f80a91a7a154c128445f87c25494a6189ef081a059436986dd03c603963b38ba681ab03243f1802f01aa19bc072838b07125fdc22f839f0c720e1e1c3926b0f7624a465943878bc60e1a22fc38b07125fdc02a9747088a117c3038245080a166c6f38be90e32094222fc6df0792117c59d8b2b080a226c128445f8c822e6422f84051bce1c6419482511a79117e2f186411a963b5c78b81f10f0e09449bc824f0e2223cc236882324f21442222c3e10c0e0f241ea852c81cb032401780e519010e1e4868909116a22f42c9879908da1b4c36d84cd1985045ea87830e81cb190406a86690cda19bc06487e3005e039408b80551b3a0e1c1229457088a203c59d8b9908bd111632087a9097a111454f44bd8c822e649e289ef12121b6c28e950f097914766058265181112f677382651dd10e1e08b80550dbe457c0c581e9292214fc0d581a7070e12f44078b3a897b19045cc880f081a0c5c18a8a371e2e35e49508512870f27bc36986db09a20dde77389351aad045eba38345080a0ddc59d81170dc50dde18a8317080a178c3208b9906ee2fe460593c51b8a14421bbc64117320c5418b84050bc61b7c08b8f171a960f0c288851303e23c6423684d50aa2164cb9188ac822f530c9e289ef02ca242436986db292214fc45e84d11b461e1c77340e58c820354334866d0cde03243f1802f06ee101407280551b3a045c59d87a9070e2a7c1229457088b2caca8793da870f168c0c5839329220e1c4f741178c822e6408b845f088a0e4c4f786d30dba0b64c1982651b751116bfb81650889117e5fc8f170602099478a44458c822e643d49389104a20ac48787bf0e2245b43699551308658b208bc64117321b7c2d1818b0726))) (q (ReplayFast.packedGroup 6 0x23cc412890914be083c3de817902d62272029c4e51416283c5eb8eab0be20674a34816502ce05bcbfb96612b76532c236866b1d4e1b6c2a4849528fe412c07b94168077190c2c48653000e23a4be68ca91aae5f746ac402d8816196c0019639135e08fc243976b1a563564a06890d121222d445e85970f32015436d97cd1aad00ae054817f0cb6000c2058013005e194c015803b07b60f7c3c8981d005a3ab45328a6318222d3c0b880530cde19a412281ff036a10d405d858923c211843169239092e137404840bb8ef201540c990953152047c7e54053a49603946af80550be6014a016c15b0f22004c329802d0cd2091402881ff106d00b6320981d0e5e492c02885f3005a0cc45c88b9918164be49018c09181a610c07988a52ccd00b63208bd71a562e642f88ea9005a480ca7f8eaa80a30154ba396a517ad00ee01580a902fe196c001840b002600bc32985fb135e01447568b4f1abe07c4b0180550b12190c029866f03a20754bfb9661057a20e4a65878b03c202ec0e68f512e9a156c066803b207e40447a983712e7a0bbc81740bbacc216245318a65071e56ec335849d1e9a3d4c24f85610db603cc033906480a7190c0f880531ea200ec9a88f53104a5af4c218f4c80a7235c29e81f12406014c7a98831114a53b4bc481a50e5e6074775405182fe00bc58480a902fe196c001840b0056004c017865301c219bc33481d103aa0474b5280550b1220e43c581e12d4a015441c878b0ec25fdca6597c5057a59848af85890c8226bc2fd8653173201446ac81ab2e9a07c406294b52e7a12dcc0f8f4f04e61bbc2a880f30c5a1ccc26a80bb1dd2419c83281a50e8a22aa062c95f1e92485c2b086db22360dc48b04051ad4a0154b3085890c820e3cadd866b093a127c08d805100ce208c91d8a5f0f761ef40bc816b0e2a1c4c308820f018a045452a8a511e964f2c2a886d51326419208ac5610db6400c08a9064823b0754320865317323aa408e85892cc220e4add846d0f163a9c0f085610db617b424996ae823b26bc69581f10c821de402a811d034648f449697f283471de44d78d2b1d561544079810d20d5047675385610db640243cc918911e61bb4166882322a6047410740e18152196c001802f02fe102c4d780e12d4a01543208b990346394a0d5c1f10c822e6452f820d105e23cc41287991846610c36994ed1e9248f47a741a3a272457c32185fb0ca64be4901811b14be059499697f72cc252dcbe2976d299612040d1411b905e23cc3cc8c230db6355c7a581f129d9038632085fb1a562e640f88ea90c8a4be490186711d4e3aac29e80f3092a610c412941728c20832039c0550f3223c4479948724761af2015c0a902fe196c001840b002600bc329802b02363ab46088b4f02e201cc337866d0cd209141808f4d0356038442486230b3e115c77541ab8ef2064c8474073969e194c7e997f900e617cc3218f4d25f2073421e8f508237046c0adcb1b06622a7a08dc013023619bc12281ff0c822e640ad83312d4a302c02a85890b9630342a89171299606ac0b296612b7619ac9e88c08835745c47fb908b14be1674479916902461e642548c0882b719045cc8ea917ae5d1c180805504be3a9c6e188f2823719045cc8fd3005a0cc460590e325f23024a6692c8805b3aa45eb92f900e63a9a015c0a902fe196c001840b002600bc32985fb135e00ac7568a6514c62d3c6af81f12c060154321802d0cde03841c7811b02b65db4a6581652cc207a4240838881c32d3c0e680e11ea1056e32181f100a62094452820d0412180c061811b02b63f1c08f908a82b70e3c5318a650306167428784dd09b227047a98f4d0aa2501208dc5890bf6194cbfb859f2a1607247a686c70ac24f42029c8bd3086048c7a6402d8b12078c0f5913902ca06240cc81ab03ee09cc01380530c5a1374255402b805e02a40bf865b0006102c4d785fb0822004c329802b0cde19a408d8317062600b458d893312622b54b5281f100aa056c0b297f72cc20af40f491c92eda532c35b81ab034e1c5c0d18b4c82b7190452f820d11e620ac3cc890f0db650345a58123169900b6208840b062a056c8af83130c82196c00189af0bf6194c5cc82e502ca5fdcb3082bd03d25f14bb694cb0d6e06ac0d381a31d52456c2b085511e923d3ca5a88e1005a14e2172c64117320c1c18a8313062e0bec6ac83c314be356c4798551117e444c172916e85f719045cc81f1041a2094415885d117a610c487825f117e0dd43cc87bb0e9e0b9682182fb2261097e75481231d4d056e3bc8ffd22e2047c824411b935e17ec329811b163624cc4988ad52d4a07c402a815b02ca5fdcb3081e92eda532c35b81ab034e068c5a6974d281a45b448486d32da1056e3208a5f041a23cc4128799117e21743698ae906ea097c16c411b8236457c32089af0bf6194c5cc815b02ca5fdcb3082bd03d25f14bb694cb0d6e06640d581a703465d348b686d3299a1e64a5a88f111c2461c20994e11ab1068e24181a282b719045cc815b104a24249ef415b90ba22f4c2182e502463aa445f83750f32056c6dd42e59d4e22fc1ba87991b72056e12f93a88247288c311411b8ef245247fe812322e100ae320865b000626bc2fd865303c607ac0b281990b9e06ac0ad802b062e0c541c680550c86235c8af81890a7a) (q (ReplayFast.packedGroup 6 0x4765e993051a4504560078011080e14dc031863b080223fc9bf819102fe00fc0b98470810f024c04380950dda122c1a38115023a29d442b82ec823b1c6c5ad918508de372208ad17f22961c6c1938dce821f101c015844f08ba11643ef801f080201a4394800f00c618ec22d87a30bc612d435e86d312064954383942680d3003c031858313a615d4b1c929925f20044077810f00d2348c9828e4c80d317742e2852700d20d2cbb8410f8bba18ec43a84b505c21b6cbd691e281df4a642e485750c8a23fc10f937f0452092c020810e819f1df466740bd8bf6190c0c586830561007e3ef845908ba00ac32d801f017a000c067840301de04540318779049d04563298589006a17cc32188d724de5af425f968b2cc25db4bb38e1881df4be416580ed00c61de412140eda5f219142f982b52fee598441c9203013a532cb4987651d31033e3ef865b017a000c00f845908b61174015851b070e4be405182cb019e018c3bc81db120e1aac64f40cf8be60ad415097f7299a51e205ec7df08b2116c0158407017a07dc20380bd0e52116422e80cf080e02f4075872908b2116c07685370a860f8c8238aff16bd03b620380bd01d61ca422c845b0d56018c321852f03d102f62038401003e1f7c22c845b08ba00ac97c8223017a018c42c80ed03c203bc6608cd50f520452077c1e12e8e14dc1f18aac81db4be4355853701da0e1c5638cd3065a158409b91410ace3382076c22310b20f8c58940bd8146194c2c485f31af635e404e805d0d8e51e41c983912fed007e3ef845908b61174227802b0cb6007c05e80030a36100c07680ef2c1209e40d497792b56187401e81952d7a26e413340ef81de327c66e8ced18ae330410c9241281a31b465889092a6622f47dd8cd481df03bc62a8cdb158e32fca07855b0f06109448b9163117a15ac9588cd281df03bc32196bd12be41f408e8cb51896333421282be823b610c36d891722e6450c3a4942681db06e408e80ed04f23cfc42b40ed80c6160c0768ce319ba33b462b8cc10c7a157a08ec5fb0c86235c937857b097e12ec04c87f7023903b603180ef19c2315466d8cbf03f203b208ec6532d165984a6581d90396060cbca82912f5d033e26f90de817b007c3ef845908b61174227802b0802101c39480eb019e069cacb806303ee04740d480bd050e1aac6f941f781d60784075872903d20e4c164978e834f5af42b585370c320a1ca5c87432385047607587292b2e500c03186ab0a6e069c15d84df22d5033e22c844f03720474067960910ae5de40fe80190215047600f840701d61ca43ef845908b600ac08e916d059207a40f0c1e10a6d047600f840701d61ca420087df08b2116c01586530cce15ec04c8537023a078667683e316d5047614381e10e3259547d7867f2f3e29b2067c01f080e03ac394840108b2116c227802b019e45b416481e90a6e069c7cb8cbf084a3152067c01f080e03ac394840108b2116c22786670a6e04740d384df19b62b1c0679046834f0f8c2a18525168e1094820411d880e03ac39481e10a5e03be3558062803f17ec3ef845908ba113c015806f0cb6191497c9203003e19c429e80ef000604740d3840303ee2b2462b8cc119aa338c07985ed0db61254446934483ef1cdc0fb8c4b157e333c21280f3273616b492d41f78bda210436d8911189d069e2fd86710a7a04740d38c7930a633520d3c7830a6e1c640d38ac3199e0cb4b8041a79082512c55f891911ca1cd208ecced19a6210467040ef8bf611743228671240606e422d84590fbe4be401586530802101c08e80630b1249bc2d192070316140434683930ee201740d396612f6a009c27a853705ee13c407741e98a6e078638c979a823b101c2fd845d08b21f7c227920325f2078429b9033023907860f087190a6d07862fd801f0d56078433a81ad02ca1d8c3bf954c83c314dc1288cb11a920ca459c41d59aae5b346ae41d18f52160c31c86bd2eae541c48641cd8ab615847a441c9a8ea30446048bf917d2303c3d486db0f0e1b820d5c8872045068e6b98c0a8303086467b40118d0a1a5c3ba801082ff309c6028c3b030230b20bcc491185101a6afd8b9d180a01a41ae84d9043505be5cc8c0a82d7549402a41678c822e645fc8be90a3a056e3d487870db617b49b54129904220aca4398a682471ea42b085ed0db607c432080550f7a295c9b58903121216f48c396f5291d047e0f98dfa823b04a45b5411b981e09445f441158db603deb8986bc81cb3f4486482a9213d03161418c1081533f4c553901a805f16241aa402d96f617c46658653005a1624321826b157a00bc66192f92d7a33146548cc70c7a1c5ca068c4901e6568c48185b917bd00be46b853d0be61b6cc218799121223e4a0691e7198a0b8c9018cc6805b332c5bd8c9510be108a015c02b005e05fc640402b82fe00bc72d802f015205fc32d8003005600b42058411002601442f986432bbe00ec3378239018a2e44070c3311a55031632081f1018a03841988c0b043250345d38903121a242419c9187105222f41078c23277903860f8864117ae3aa438b87bb120624344849187105222f49fb820f2c7a03c406197d31b2903162f993610c82044c17884e5103a038c029833112aa256460680bb1812048cadd8b3311e502ee0f886410db615243cc984311e2) (ReplayFast.packedGroup 6 0x1f8c06689af262e10142fd802b1bce1c640b680eb0e5204ac088839f022a190c0c586831b8104462fd80550c8649bc0c597910f7612844868829022104ae0758de70e3201bc2f187bb121a242441488b5117a04b40888ca302fe1b92088c7291bce084c095809922f604420b6c0cd080a00446f387190fc626bc015816d032a2af41cf818b04ca5984661846d0f761b6c2b0837a832b1c64008802b00de01543dd818b04ca5984486890908da20a444a88bd025617b436d8191a7620b120b6cde70e324c5c03785e30f76242445e812d02da330c651817f81325c0c62f416d80de4c5c6f387190f762424096890d105216444d7812b01324be41a481dd02d904b645e948f255e1584bf4412b969604146ab40cd80560334000812b025a06540bf8cb719761c5cb6687bb196a242404c88bd117e31720bfc15b02fe02640c84195835208d432180be83231d740008e6d161e107c633417f8b1a00047368b0f19a20cd42aa415b846a00042fd85e33062243448488b5117a61949bc88bf02ca09e433a83d518b504b60d48235000200443f185fb005601bc32283b324064be4338853d017e05e42f1812d194232e40ad8cb482f300046688cab19be17b40adc6db10664d52096c0010bc660c448488bd291e4de4652412b819a000400887e3005604b40958087188e1e34626833501321554034412b8066073c0e984490f2204ac0bc81378ca6598433984b923f104ae000863902564c6c65b8c5d2d9a04da096c0cd0002004420687e3005601bc322815b1b3a168c0c5915f04ca59841c5846d02fe021c03485870bda158425991e711f24de462281ad025a4da20bfc64502b6168c1c5826522be36740668011081a1f8c0158033039e04b41bc415b82b603340bcc0011911056e0668001188203340088639000204ac63f4137813232d2095c001082e16ccb5940cd8022320400887e3019a08d4095811d0946015208ec11d1e2e1c5c20482511dad04ae0d4823500221f8c2fd802b00de19141d9920325f219c429e812b017e0152095c5e3023a3c5476b8f190db61e1c9a291e9255d0476a61816505f209e2066c0110fc600ac08e812b00aa062cb30867312a2033409b412b8fc604ac33781370256073c0ee85e30b061904037815b0132023c06687912db605e40538b4d278a295c38b890d0ef65d5a0bcc98f03e2178c32080cf174a1ea49e28dbb1206243436e9187116a4dac2c985bd200211b410b94ed06b22704078883b1e9d056e2f185830c8214449e28a571206243448494d7116a164c2738b4d1e920734a47412b825604de0d7823a8257178c2fd81f125ca059433a80cd826e033c9e28903230e295c09b9481019a3ba208ec641002210343f185fb0056194c08e866f03ba073c0e9817900aa16246ce915f04ca35ecb3086c708da04b40ad812b026d056e69e806902b6352a095c17f0ac204ac78a412d8c8a168c3b885890cde17ec32987911be22414b6d83bf0da21f6c276871f19b204b4408417f82fe4f4478a417fa78a24d4c00890882f3047433786450022345c72085e31751055632086db291e489c412890908da055209bc0a7010e24d4595411d8c8a17ec008802b00de480c97c86710a7a047402a85a326d2062c1c5966103ce11b40cc81370bda1b6c9da8909278a029c6a587ed1e3104762fd86450ce214f497c920300221f8c015806f023a0f240d686750f220dfc1ca8f9f051d047608e948f026f0ddc78a412b926a3b9a08ec83112121af49e28611014e352c78c8ed7034a53b205ec23f2c72025432181d7017904566628de70e462af2087c2c70426408a077d3090ee5033e000864109c5031e28683210a1d02de6ae800118a1029e59d80011575021e56a8001155d01a66ab80011895007e5a58001157d00463ef845908b600ac32d801f001e018c00880030ef201a46768087012658e4636821919b9021e64f8b890326241a034c7790f0601a40438c9d19b6556cb6680c7170d021e2f187a30c7212d435e86db12064954a1394410e9a1d2c8a9856f0aee333a034c7792c72064c35581da8023007c00780630fbe274c22e844f005610042038069002233b46608c790c72178cbff8719121a242445a88bd0b26021c2b48097016e31b4b1e8b88810f178c4cd806f0c8a15d494c92f901de171466a8c57291e07442a4812b0982338a008c069080e100400f800f00c61f7c4e9845908b61174227802b00221ca404385371eea034438d80a7187605cc0d59072814f024c04a8ddf0dda0d1c5ad40878bc618ec2c1800f0a6e1c643dd890d121222d445e8593010e4df42368c07185205e40f98e13012e17e42bb91e5185e186424b8533075e1322043c5e30126025428281652d4e021c6e597031ded021e23792af0f0e3c02008c5e300de58e494c92f90022171407780871e8e30ec6c081f302e606741d084fa810f58e42ba86450bc601bc04387190f76243448488b526fa301c60f8b9f291e07442a4812b065d021e5df95251c2101a60348c8d003e003c03187df0802101c03485e308b6117401587a30c7212d435e86d30db6240c29b92550e32509ca20872f0e9a1d2c04387291f5645648a8839302820b9c1134087a5f2033a034c4070802007c00780630fbe274c22c845b08ba113c01580690e52043c29b8087022a047460280a71aa5))))) (q (q (q (ReplayFast.packedGroup 6 0x1e0038001191a001c012819d005601bc41f87f511fa205c91d87510d7100960038001003e2dca003c083042a007c008802b00de07c406680250822102c17880570be25be40ce8035000e051c0a48053095654b40b286732fee598404b84c32e9a1a9c8b640538056004400f821503e20334012840b08220bc402b85f12df2067401a8007027a052408986430be6577c9b08013103a396cb7c86413026014a01ac06f048a235c01884ab006a54b425f97ec80af07c4608864100a217cc321926f00ae02646058219281a2e9c486809710524cbc9eb40999822014402b811317ae255c4aa895912b6004c272881d181a02ec60480972b762e9c0b288bf14be23ca02bcc11042a091454f857f181600c697c82cb01d90096066801f00621ec402b8025002200ac0ce84051bce01bc04c8e5b01a71c64bf840998be2205c0e240258022001c2028de703e219446088719034600442028de718221c644ab802b029204c4234866900de194c27280252fe2207428e888f181a17b436d93b2804b13946f38c110e3219044aa813d029201bc02a87bb0b06178c481890d12124b9445a88bd02f6164c23695c10c42135426c80251116303434d87a50f4e026416f86d50f0a1e5a04cc549291d015e0088031080a379c06687b103e2085400f802b00de194c1228099033a015c02a85f30c861404af4810f017b190c2f9926f0b12194c97c8d7b013a017403086c723c21f5c1a2879481332a7c1948c10806303340f88011003e00ac037840d006200cc2f8819d00ae015404c84ab2a5a05943398097017a53cc6df40bd817a3c5c6d78717309258f205ed3c5121222f4b1e8d8a81330044015806f006607c40ce805700aa36741328e5b00de07c40ce805700aa35ec00386690cda49bc2c48149026211a409e81470ca602643c8922501420f1cbda805908261f6cac58cd9105e0ed4bf885e10e22483202cc3c70f220ee41de828b239e4a2426e80590e3e144a04cc0991e2a496476b4099842a628c8c380d32b1500ce0088bc6806303340f88011042a007c015806f048a00cc0ce805700aa023c0188e5a811f190c2f9926f0b124be46bd8223013a005c02e8061040a22a48f084db2c3900ce3298a9f18222fe42bf893518162fa432292f90f22302401981228107004464040578bca13ec0b983a0806716242f9941e803f007c0008c8d006602f4008840b0fc626bc00f80010056015c626940d0432242461e88bd013201ce2c3879880af0044bb5819e806758e405e801108161f8c4d7801f000200ac0198087066a015c2c382da80af000404c931b187900ceb1c8645017a00443f180130816104400f85fb0056194c019866f03ba074c02b807309b20f0c0638467008204743bc914880e758e4019810d0ef2187c01981dd000201cc04c931b22e215446324073800245c42b08551199d015e00085b2803f007cb1c802b012602f4008840b00ae332c62f82191989015e11f96390126196c00189af090e5dac0c08d58803f02f4008802b0822102c0398e5b00de007c55e8cc5281a08642ad890d1212317c44a88bd0132330c2f692a6803f1f8c4d7805700aa190c00f81cf03a620e43c58136803f1f8c4d7805700aa190c2fd926f01065af49eb907d12be075c0b2808f169a2a1c00f408f829e4b247a44057811e2d3458d80572819020e0dc85fb0ca61624321926f11ae15ec25d8083097e37c4b4596612f8a060c23281d90fb22382047c5e3011e34ac0d7817d0421023e2bf81591d5101ce0088e5b0022320432280bd00221f8c009840b082217ec015865300e6074c047893316365a94587926f023a0432047c02b03a619bc32280110fc626bc32981150132023c041898f2b761de402a96a5141a3654139833301e60f0c7d685ca81e734ac755855101e63ed483581090c59045601581d30cde190432280110fc626bc2fd8653022a1364063846708da010408e80552d4a3a9c36d856123dd04762c495c925e21a5c3c58de304e50456037810d00aa5a947558d2b1d4e15440f88154821b074c32985892b925984344878b2d26077a039c61f135e345c32285fb00de26bc90192f90ce214f4039926f0b1206e4320865303e204345298f4b01e604a410681652b921a04344868f0f161d1c6f18398821b17ec4d7920325f21b6c0868e5520be533482d407380aa178c0398d2b1ab6355c2cb86db03ea22ca039c0550bc605647558ea701e61b6c03940bd822a02f43654115817a04460088e5a819b00443f140bd802200ac03787e3019a024c04a9639017a5dac0888001016e23fc10394090b76045473688c102f10456000815b2486317205bc069016e5b346264111aed602f4b1c8095022250242118639023a144496886e4822307546ac40cd80221f8c01580cd080a4c5c4d7811100021d7c095811501d61ca426f812d01320d2481e816d0c86168c1c5914482db39b4c2e8c76825b163409641158056033420280110fc64c5c4d7811102561d7c0008115094205b208ac02b019a101400887e3262e26bc088812b0ebe0004037812d03165984236811502db106c36741158ebe17b436d81150e321eec4868909112a22f40c8412d800202dc5878cab218a3342095c75f000201bc2f181150e321eec48488bd26f222fc55c8c5b0132029465241158002129c63841118022) (q (ReplayFast.packedGroup 6 0xd8409994190f3e451201ac033080a03343d88031004a000400380110056194c4b5896d187e00dc6228791086e0d5c01c803518a216242f9864324de489413981ed07fd00d60008c4d006a0eecb924039819a00cc0128001000e00dc62284370f22101461f871912da25ac016801f005601bc3298645007231442c485f324de23341328d7b244a198c05040398be218e4ad187bb0b7a2ee44864037806610140128001000e30fc38c832b005a106c626863d0eb500ce01685f1004a00c40668001002200ac037840d006623fc055803b00a200dc6508cbb196e1c5c1284037807200da028c8ff037208e4015865300b100de000806f195600dc20a8097015e319a01cc7a9000200e4a2a80f7012e1e1cb0d403b91fe08e400094c125f200dc01c8ca1197232d40d08787019100e600087a928aa03dc3c386db194900de000817919be152466840358002164405b88bf012e30f2018c025000200ac037802d00622b1c19a85b710f61fbc40c84188063033401a8011006e102c21b981d0f2200940168001000e007c015806f007206d49258435268219bc33680f120ae067ca0d803100762adc4db8b0e807716dc0bb887b0f5a111a01cc08702861eca01bc0250002323401a8025019a0004003801f002200dc202859b187e021c0a196fd3072313201bc0370c36009201bc0cd006a004400f8007004a00b401b818704fe1e4421d81b50b6e21e443d82ad2476224440c860c806f000404385b7028603ba01ac02d019a00940008007003e0044015806f007200d401b840b002610e40ff92a90076248455c93a511e6474c91d8655281a00c4560403b806e00ac0378025005a00d400f85b7033e1eac43d8175044100de015806f004a00b401a8001006e10143af803b15725f24225403b80021ebc2db403580022b1c01a8cae806f0044012802d000200dc053818d157100de012802d000200ac03783350b6e1da443d84e51122206401b94070e1a1b3a01cc001010e311401ac5b7263a501a019c0250002001c620402d803e1aec012c111000e007c008802b00de194c3f18025130e26245bd8c4900663254205802d0cd208e44db96630846328c2c4803108c100ce0038011004a31243f18033047202ac651818504d6108a019c00700220094624801f0fc600ac3298abd0066101421c81ff0b36379c6518719065a094421185f30c863674017880f229a44f48a2839d07ba0ae48924033800e00440128c49003e2dec3f1802b0ca632cc01985f30c863674937803504ca3314b5589092a1e023c6514035957a2dec661809d2bb2017c0c38ca28067004420682f1004a32cc3d48abd003e2dec2f8800718921f8c015839f0c721ef44868909112a22d445e859304a658f49d28c5f194609b41e381870b66515c15b8381221e00e42ad96f6804b00443f18007003e00ac0128013081600cc01a823911fe5bfc21c81ff03720f6c954937f0076022404587790dda60cc8bb403581c22e4411c847b2dfe031401d811a806719043f1803300a217cc32193612bbe0384018833116362e6475440338fc619044ad895717222a7c028816f006317cc2c481ff0872004c329864524de00c42e5862d09ba08bc02d83fb13c60244ae783b0804b00443f180070ca600cc01a802500a610146f38719063201542c4864300ae08e465440578022345a029c025006a00cc00887e3000e00ac329840d00a608e447f81b900ae015402cc5890be6190c93797cd11ae14bc33c814102960e54b458a0329d219fc342832326fe1f5409d4057802200cc3f1801f000e015c01240538aa6352c6ac83192d5601544868909105222f49c481650ce6025cb1e8cf6806b00cc32080110fc6001c015806f109a00d402984050f6211ec6f389ad0e320c6402a8265103a01a46ad86db092a152436087572aee34f2029c035006600443f18007003e014ca60805500af549429640538066004420680e3006a17c42ba884d0c8a1f8c003802b00de26b46a5952500aa17cc6ce926f04ca35ec47480690262224c36d811719ee34f402c87db2856336444793b31ab500d601980110fc6001c00f8b91015611eca608052806700443f18007003e194c01984050f62379c38c80350e52084c0758f8b00ae0c6402a86431b3a0c2456a8245257a356201ac011006610146f387190fc6007c0158645006a0c6402a85f324de0994a26809d00ba01848f087d92846091428080bc806b19140088033080a379c38c87e30f62001c00f865317222a7c0ff859b065a032c01a8719023500ce00887e3000e007c01586530066015cba380550be6190c6ce81570106023e3c8818728ae0ae404d40838022020c59d8b2b169a543c1384083802212f406740578c8209a2019c011081a1f8c003801f0056191401980572e8e01542f9926f04ca35eca26809d0032006c02e806123c21f643e887d70f1e1e2cb0e84d30e3e136c387866f061a144a02bc7e31a960914047816a8067191400887e30056256c4ab8b91153e015c3c88187036a162c21d803280af00440b3805397d21e1c5fc81f30f5219143208055039249ac2c185e30bf215c4486936b116a1b4c52b8593018611b4287929709aa30343268612806b203c2f995e9005e40f2019c05f0ec603743e986cd06b61c7ca1e8291013a24042fc84ad2b6a11e2012c01f0065) (ReplayFast.packedGroup 6 0x4dfc02ec16504ba287a02dc0510bd21ea40148031047a00ac3208401000e016c02e806303165b4cc61885123d6021c9aa88f324765f92043cd3f0e320c9cb84405d8bd255ec3de8165121a2424c6188cf117a4de44fb405b8052020c0184051805200c411e83a5000e014421981a9045a04040dc89f926fd0146014803101060172018c02b0c8200a41e984010062014422e805b086629cc0d4822d03de021c044892f12562ca42c287870bfa4d7459e40898c824facc34408794e618a430e8433035208b444483d3080e10041ec8a092d8e0d4c1c0837d28b2019422d8af5220e46cc073928b0d0d016e8198ad280a30f4c20080071aa22d145238a45086629cc11981a9045a1c64196862b0b0a171c2fe87bb0fba3c9c485872f051100c6018802b00520f4c003805b010e0144031920703523482028cb4300a1021e3d481f30466375456e405b8f5207cc320802907b20d2c1c0837d08ba116c3de890310da41d41f54051800e38ea015c1f1042a19040148401000e016c11e802b010e236446488cb104648ec45e94ab041e0594c6189a900a214642f487192e060c9cb848ed880a30f641a5845b00a21eea043c029047a0f4c20080070e32021c770825100c6062cb6998c31b66371c376832708b6450a043c083005100ae32087a90056021a02ec02908b608f41e984070802001c38c808900c6062c2fb96d3240e2694c6183e70a321bb402e8dc705320c9c14989c922a9022638c823d0b22530c0b298c31352371c28c86ed064e45544049156810f00a402d800701061904bff8903230e520471d4083847a0f4c203840107b228241c0837f06fa116c4d481e30dee0ba483c405b80b62364039c0d31191016e200800700b60ca45a2405b8052001c02d83d907020df422e845b14ae433c17f90aa80b71ea402d8b352a42472a02dc7a903e23752014c02900b6101c637405b80523234014840100b631fa034c40118fd016e014805a80c327248cc405f8c7a384a02dc7a9009a18cc015404d800e322a014c029009a101c02bc4011bca101c7c4404da51a00a6026802917a5015608087c70bae08b2026c0290802001c5e88bc500631ea4320802b8e326034c344029805600a4019845d00aa113c22d84590802101c31a92491192208c03088cb103222f432b805b00c6099401887090ba26254c45803a8063100420380610c8e017c01881ef03e600bcaa28d528063191c132820d041e05940618031024a1c9412b8393009a015c348937f00750186394805f0ba2354c2448d7080bf5dd410781f31c99016ea3b857d03de07cc6a9876d1dc5015622e80330cae3ffc0318589033a07c42f58635080e100422d924927ea2324078882329561fe410781650186054c738864700aa47fcc4a8f9880ab191c0619775024a13fc02a4059a90238f202bc39307220df480c403b9a8e50546b4402d88422972014c02b0052101c20098692e8e2324031923b005a113c22e845b00ae00ec2e880090f75015ec3488cb1032232441185eb0c8207c40ce93f5041e03c4061814d00de0712028c0c30e220c0c14f837d217d00eec3488c90bde353c13293bb1a9900b6c3488c92476208c32087a92a761efc181843e805301440148051005a00ec02b40558726169a01dc1f324da018c13287a9000e1c648e58903121a24244368829117a4e240b2803b1cca505471d403b8062116422e844f04ca101c003803b05fe0bd419383eb1cca363c1a586db2ee20ee4940828b07261b9c853403b800e116422d805508ba113c865803b13921c9453592890dfa622a02bc6412a7620ac48797fe80ab096412b97bb2f6a014e14c89c2809f117486f402b880e1004003802b009e37cc0298bbd176e2a542f4895c80a7001c0299249119248ec2bf96ab15ed014e57e87fb1c1d013e027802b0c7e10040038053186e2aac60285e90ab2447c244405380a6001c0148c0280a761a42f788c880a3001c2008e4a809f001c02885f1005610040278b69168e57d48e6848880a3101c01584e50e5203ac291404f880e00ac272872901a203ac38e845d204500de2fa847c806b001c5e840318c8e0952016c0071cdd00ae203802b005a37cc2038401000e00c45de9377176d00c62038401000e00c457e937715ed00c62038031232e232cba3806304ca1eb46f44031880e10040038e0f2e8e018c1328e150f5a0c3a016c45d005610040038035006200b455540318802001c01b8031186d00de32080370073366c46488232476110a01bc0070802047c6014035806a00e438c8037006a001c588403b9b9a4dd486440398802001c5b48b47249207cc46488230afa018c13293bb16a900de0279248806b0cb422c958c8067001c7414031a5e63012016caa9005a2a72015c4070802001c07587290056116c6f58719072e2cfc5ae802da25e61ea015cdf31ee62d7c9798f32804b1e1ca1a401fa81a1ff4acc4011835a0f3c0f34007804a1b2c012802d006203340008007003e004401580330816004c01a823911fe5bfc21c81ff2b6606e41ed95ab255203e409a937f2b72235c04586ed1fb61de48bb4035800200d4626940d0432242461e88bd012e01ca01ac00112da25ac009806f2cc63114c0e8437090a000442f8c428067009401880cd000200ac0198405006a08e447f847b087213acad9872709be))) (q (ReplayFast.packedGroup 6 0x26ec5f3409188da4ed2034cbc500bf4ddc5e94047aa56018a019c17d14f1007ec1b91f5003e01a40198237019a03849594033805201a48fa8433003e08dcad586592492232c45e803303fe13ac959842b2b661cbc2e481990b9e03c402380f9274a3a340488e8e808f549c0314033805201a48fa801f00661e8431492832492232c45e80471d2a505475c4047a492232ca8793771d1100ce0198069005208dc8fa84332b560d9400f9249119217ac023805f307618d43258ea31d8207cc26b90d121ae3e4c1f288ba80bf17ac0238ff51d123a340f9805e806747d4014801f00d260ec11b843300aa00cc2a680cb0ae6436a065cff500ef4eec7454033a492232c45e88c910463a3c74f81a1006650543c3977f1d6501a601491f5003e10cc11b80130cb606d43c8876d272e5b1c03b9627298e4d040f7872f01da03c40dc924900d2232441180cb127a239c79d80911e65032e92488c91046231c45085eb008e024474e8ec10a9a00cc9c496250195011e0238ec68197024429084951d61011e74f89f11d79007e06e802923ea10cc11b95ab0026196431a865b01ee011c0ff84eb256610acad992a90e5e17242e785d7037203bc0788a250f8a007c065847f011656c426586c30b821cfc1b483b081971e1c41a935d1839007e5fa8bef003e2fb2023c0dd01a600a48fa8433046e03cc2c480cb0f42040430e862903fa08b42e485d70bb24d84aef86050a76011c937845b2f85032e06e80f70c6a03bc0658fe90211017e02f85a913e104265fa851f17cd03de06e80d3005247d421982372b56196402a80f703fe13ac95985c90b9e03cc07cc6470e0a066cae240f7846e47d421980550372037406980292b5603cc07b859f2b7611dc2fa85732f8a063c01e84cb1df6175c11440f781ba18d407b863501f236f45fd40f98c6a36f440f8c1c81ef2fd45f38beb1df249aa079c06303261de4c1d817d211d0376069802923ea10cc11b80130cb218d432d81b50f221db49cb96c700ee589ca63862501da03bc06e80cb01e617d409f8499309903ce078872f0c6a48e42ed85dd0cbe231c46488a1247656645ff96ab1859032e5fe80cb184d037603180dd23aa5412077c5570a9a3082076d4c7037206d49a080692c4e03f4314862500ee08dcad58659091e545c91c85db0bfe120c28a98b30dfa4174b0040d19196206406840e780520e6a070c1992a39037631a865b00c630c42a340d380522f02068d5311c61033e49e8e40819b492446588190bd654c449e88851dc5032e2f489a08047164401140c980520d0202dc23700b503160148168817f00a400140bd8566180205dc029075502de014840e815f00a420840ab8052102a053c0290759027601486f08137082c0c740998052414204bc029204102463188540811f1a541b14089852e0bf2043c5630aba2cf2041c1a908aa4e9a029c25900a501b622d812480a3177c0284069846e1f2a028c17300a1016e21783c9074a40aa028d8bd16cd00a60148039800e1f82019c9bf03e615f2014c0290057001c3f34029880e00a40158df318de00cc2038401000e00e432084070802014446c9377119227444e78d071c02208c2198a73046606a444495ab23ba07bc6c18c17041901461e98407080210c41ec8791035a540c3b1835926ee27440288d068073275470789d71a1a01a4219823303522224ad58b592c4627ba019c407080200cc11e805b00da17a401c88d91352232cb1188bd26aa4ddc700406d847a101c1e98401000e383c704842100d2630c4d486ed2c46113c8b2406982ca062ca61806280b708f41e9840708620f643c881ad0ec608741c0837d1352116c6c186ed2c7500ce203840100661cc42038401000e383c49a8e088067101c1e9840108621e440d68763251a2364465937715ee11749b4867503c6018c2fe806f014a3832015c03300563232028c1ad086208cc4448b5900d100ce0198635005600a42008051074a08f402d806d149629247718a251aa600e48ee89a91b6901b60148051005601b41d2823d089e348c0d4822d020206e44fe8a2480db016c019802b00bb17a433d88c700b3461c02c405b8052014411e80330bd218d401583d30862087403683d90f2206b43b1837d1352078c22d805d03e2016a02ec6ed1ad247ac680855d064e453cb84910b02820c1481d405b8dda18d433d989b119222e441190c9214e0bfc1074051806600ac014840100ba01440418a73046606a430e81ef017e018c02d8b470196158cb34405b8056016c019405180a217a497995010cf50176019802b00520f4c203840108620f643c88a09035a1d8c1be805d010629cc11988892d8e4e5c116862903c6216422d870900ca042c11391b30a521a1a041cadf25e6354a034c23306a50176019802b0802014402dd2f3162501460f8863510a62d1a019c02b006500e60b2818b2956065c03140318c8200e2015c02b00d24ddc026402b805600a41e98401000e00c41d2823d00a2016c0418433035208b431b92070202018c0dc880726fe01749e64083800e1004015803100520e9411e805100b6190438c80831a761e1c043806303165b4cc618cf523d60edc6a640878f764d744868d4d116a619cc61405b9aa2291c52295f680a300a4018823d074a0f4c3d4805100b610cc0d4822d240e040403181b92af6) (q (ReplayFast.packedGroup 6 0xf02043c5f70c8e062cadd85a1167a021c04840598bd219ec4658891117a232441180470bee00a402c80d126f252ac76c81650aba13ba068c0470bee162432d806e819b020401d803115a6354c01880471356209c6a685f70c6a197436d855d1192232c45e8891166652c2040c047007617a431a805f24c619ec9e788c71192461c41194810102191c5b58b3708620f3401496b5078102062f4867b118e461ca4088cb112222f44648823008e17dc9e785890c6a196c014805900de3bd436d855d24ea01de0b294b080df033c3f0405f80624ddc69140598b3e5f14413403b8076393402c81f10076236446588bd23ea011c02f888500522c64066807700de505404040cd83e2004c46c88c7230e4fdc078933b0826622c06693bb010103362cf91c530a101be46c88c7230e4fdc078819d1196206446488230bd2011c018865b2b7615cc0b29643037e4c8c061806f0a320cf40a8405f80762f1202cc03100762e3c6a98031110a00a4694403b8bd200ec33d88c726ee017c49e80591c5600ec02f937716260f1499d8413033a17a433d88cb1032011c06885f52b7611dc2cf857302ca0332068d3bb1ccd00ee8fa804700624ddc5ce806715be236446588bd01a2351c424803a81a300c40238431078a03442fa95bb08ee167c2b98165070a4c8c2ea95ad1a01034601893bb1ad1033e32b81ad14121e44c438872819b06fc1c2806f277d020674d8bfb1e5201a63179248802f005c491404780c601a4b50804680d300a4715806900c6020401480cd0bbe18d433088c9104604142018de080d300a403440cd805238ac9bb80c78052387a047c0291a210206031952b01a6011c03196a100c623b4040816520da00a404780632342232c45e85df1c3a5c0c6c2408f80c600a4047821d019a05f406340cd80c6276402340c7847a1de40b2906d3081023e03180472d4202060148063170a23b2023c029008e01a60188d1080cf00c45ce893d1a6d00ce31a8898806360dc00fc03323ea00c400f96990c6a01a4040808f00c6019c4958a1b1492158cc674067846606a4539861d2e365a0c2fb8433045a07f40fd86252d32196432d8267083a009c1eb899100ce176c3bf878f01fe031c41a95eb0dba36d2063c53d09a2201a047c17d004a4f342b18b28810300cc00f9699010200a450340818066007c11981a923ea10cc1168a730c3a00c4b4c863500523a2475198690f0e47744658d93117a0f5c1338081255e018a034c033003e08cc0d491f5086608b4b4c8635020206e40478787005201a4012806304622924520854d106901a6b4c8a07046606a4116810103725a6403482311d3e018c2a693cd02ca4d749af8e9a811f007c11981a923ea10cc1168101037200cc018969914363b7403482310a9a3a24031817d279900ce22c801f046606a48fa8433045a29cc30e8635005262e401980630bee099cbe2953716a1014631b86ed00a2016c14c4069846606a411683a51235019677289bb1e8d016e01f827a80a306a492e863703d6078c37685f7053a3cfc146800b8016005c04d4041846606a4217822d24ce5a6402d872b2c0100c600f8233035210bc11686152b560f34a8192672d3200a42a2806500624b84b8d80b12c6100c631a801f0052018c8d088c91046528c0b28578803f0004018804100a2492400f85eb01a1007e32d801f00620934925804100a20004067405180620922020c0e7006301a401885eb2492232c40c9531011e38f4018888500d100c6063802900d2492404788cb103222f400f865b00623a5402881a12c2e51dca0387870da6018c037977f0bea133c760846d0c1d00c603492491192474c9be8063018e00a4047983b1196206400f865b0ac6387450c8165019a01a401491f50026010492480c71192474c9be8063006207fc07684030afe37e2066d5bf08ba436a063c02900d2492404788cb117a007c9d28b16811f1a74020c0690c6a49244648823008205c42bc80cc80ef3a2474a8a8300ed0146af98eb8808300a403492490082007c0288a1d00c603bc047845d08b600a400f806923ea01442b186350866492402080e102ca2874031983b1196206436c865b018e06cc92488cb103222f400995e71c5615fc74684511b31031e0098229045a187406387dd2b3a436a047c635005201a407081651192208c22d808e81c3232c40c88c9104608340f98a191d11031e2e3878b074d023e323802923ea10cc009845d011e17242ec9361074e0ad4aef87dd0d121a3c9f284d302061cfa047c45d2b76191c2b18589005247d42198013003e196431a865b045208b40f78629041e030c047976d2996533407087d724721cfc2ed85290b32031a070c795123a5732047d5bb0c8e4a042d385c709061f74a2689dd0a524bb2020d1f5005201a400f805101c203bc31a92491192208c0098791036a10cc22e845908b6185493383532b5608b44449457245a07bc0f2836b021605841068681011e5cf40b2826f0dce169c0208e7681df4924464923b104603bc6f993c51bed03be31a803113e63a8a028c0511649038603195191c5503769dc82d880a34924464923b16325aac0288b1f00c62a0c3bb40d380522c0a034c06901a6038406e40ed8b12210a070c40301c200c45e940e19be626ec5da40dd81a6007c55589bb1535034e34e80688197) (ReplayFast.packedGroup 6 0x310c6488c930c661e1c4a48b75089a4d7464b405f811a32bc650805f194902363c38109103e31543f58cd280eb1594097401780e2435a001c029011a000c201801700ea3232046c0171919017602e8c8c805b32740238ed0802f001c014845d01a2100c00b8459007638a401d802d06622f42016d6a500c64b840b281bc804b1624ab785f7004e37c404681892921005e3f080d100ba100c00b80f7004a00b401280f706625a94031857f13de309436d8a83183500b67498be10d160684aec857f0f0e3adcbbf8ebe804b02945544005852e1164178800501de00940168e92804b0cc40874017889e100c068805d002e0cdc22c80a92c1208cc0d4861d25f608b4bda826700c60094c5c8ea0804b05f401294c31dc102a620180d100ba005c069845d052e0bc407985f7000a02a40738e928153164432080a91dc215fc07c40a9866e116414b82f10afe2974871836721a20e74857810321420c6c15980a8820711d42a590d909fa41c2002c6411aa226d44d98d351a8a07cc3d4926b069a1e1c00240f9a4d65aa477e890d121205945418895117a12bc77940f380c65a947498d3501cf24d475040e181aa043464889491925034620180dd1915005e22e8016814b2c8c1988b68814700fc14c40918bee162403340718206392a00bc0710806005c0038029012200ec5d681051bb902460038071080603ca038c0070fc211643ef807108060292038c09108b20d4c3c88657002e2dcc55a80711fa60a14bd890592f42028c7ca84c7098a489486d93990232406a048c0070122005c2018029019a367c5d68da901f231a2066c03b023d0246201801701221164052c03b01a25632048c0e7156a038463e407580763a0a00bc0170122100c22c8029000e03cc01d8d9f1b663774b5496a502ca029200bc0070122116400b83530fc1005e0488403002e01d401d8e4b1d0610c420992111d0901d66468413086201d46458431188218cc4778c8e80eb330465e8d1d197d005e2018075002e00ec05f40a5a5c2018a00bc40300ea033404884590f22282401d811d0f8217dc031801702ca530c7414017835a078c37d801700520cfa03ac7e1012211643c8811d0f8217742fb806319162ad4641866500ea0294465411d94121fdc2fe96471756019a066c40318fe00ec7254091800e0334201811d10a2048c01d8459010610cc05f40839386271404180290bee0244031412398d2047e6358c5b103e317208ec0cd0806116408e803b023e3c3c6a28ee10246104c21992111e21048e5168a2f1dc2020c2ee85f700c64b9c0148e9280a75edc029411f880604740668459089e1e1c01d8e4b023e06a4b04822d0246018cab68e82824718740d489f904cd047e01d8d20823b31f46468ab501c3322c31980e0819b100c10a80cd000e046e433803b0ba503360038459019a0c94ac640cd8806033401d80d1007608547258103089e430a066c459019a430208ac6091b55044e81b81e2821f300c61b8b9b24822fca086c0d5021a043c40f86ac822326544c28983103e2662087d377195d043665089bb197d042e08b8e0513dd042665e8ca1196a32fc3c3863326b904161988d9e820738ec2108d2081ff438445f40038fbe000a07cc1a102e206ecaed881710b603dc1a6837281ef03bc7a140f398ba31ac9bb8c68800b27bcaa089030daa1b5c2d585b10b52218c436834f07460fac37c800481df300c1988ea081cf32bc5639783170d03968cb92950db103863c386dd2009037663f9377191903566298ceb195a32f49208c9a81a72d145b48b2315ba490459a40c781ca031c7e682ab214d03461998b10819b0ccc55a40cb95d62a4c57295a11595000e32d80028103020403140c781ca0a9c1528fd681030244023808118b502466cf8da9004a31a2043c54d0ac62b0a040cd8f1376364203bc65b0bee16243f08067835a195c3c8887314110176201803a806f1bb46d5867d1b56236c01b4059a9fa47f429d403b80ee07cc02c803b006218d4040805d1ae2351c3c385e92bea232c45e87c300ce0f5c01484730f3a4d7456f86d31ad208f419e8093089a0374b3a406780b2017403b802900cd0176040807700b20172040c03100b2348c32d80470b12016403b80810bee01bc0f9803b1ce211cc5894081805201645e9819d2a3a38aa03bce4d00b34ddc0188d1526ee00ec02c9869119248eca0689bb1db5016602c98691192208c1e680472956059422e92e080b300ec01481f100b22364c1588c880cb15b424b942f01a9016674e806917f900ee03b8e4d00ee01640f880290076011c70f806900ca032c2fb88d9137623244658a5f117a22440b285632b7613bc76c40658052019403b8059008e191c2188bc5079a54d41e0406580ee393403b808125fa0192040c05903e201dc01d808100d2011c97e8c0711b2158c2fb88c91196297c45e889102ca13bc45f8db68103031c03bc047010e17dc9bb8059005200ec31a8e2b010201dcadd816524ea208c4648d9a80ef044c46c93ef11963bd449d88bd11221b6c03b8616810300a40408087008e191c31a83cd08620f040b2953724e9021e014937715f102069bb805924c63a1a02fc5e7279d0166018805f1a2900ee0408e4d0bd2033433d88cb117a232441180810076011c3238059010e4de497e94ab16522d240b283cd0862)))) (q (q (ReplayFast.packedGroup 6 0x142c37e80e880670fc435283b8804300a4010800318de016400180170042010401d8053079647d4218801331161e4432b865b048e116c01985c90bea5dc428b81e507de02f402e80eb094a16044ee40338006016400b8021008200ec02983cb23ea10c4009988b0f22195c019805500b607941de805f87de017202cc003002e0084020803b23ea10c402983cb0026622c3c886570cb6091c22d80590b9217d4bb881e507de017407584a50b024d6402d405d8b12191c97880c90e7d0166020865b048e058c019805b0c8e01642cf94cb2eda0ff403a873e80b301643e6405b9a1637e4c098bba80b3196c3618b530dce533430485a5094a160416589dc80a7008400b865b048e18cc0018d8300b2010402980851eaa48642fa96230289016655980e516e1014e010800323ea005c01d804108b210c4009988b0cb6091c0018d8308b6626c35080370dda167c0b288d9203a23241318d0a80832a544428af2804300a4010402f919248ecc3d8c7e804347d43c88431002e196c1238003005e00841e580412772014c2e497710a2e0e0c15780b707da0d7c02d40538006014c05b404180420f2c00987910cae162402080518b920136001804d016d010600980358006010405b402188b20082012c6472685008621880130cae000c01a80210bea1bb4012845b313500860018021016d00be8fa87910862005c32d8247000600ec01783cb00a24ee402c85c92ee2145c1af8383055e0fb402dc9372b965f5202cc65b048e00ec029c003079610c4009988b0f22116c02a905507da014cb94859f2fa901569dc85d7036224dc2d285a129965db4bd483830c3a1cfc006970500b20ffa029c7910cae162416084ed07da0fbc07697d480a300bc1e5803b23ea004c3c88657002e196c123858900821724026c45b07da0fbc4e597d505020492020c6570006058c22d801a805f11648fa8431000600bc01ac08504ea09dc16e8516805f005c01d91f50862004cc4586570cb6091c00180210bba145c5b386a511920024bf840218006058c1a1801b80060a7c092939f07ee191c01740058006001497e8d0e802f162432d85f700de006c2fb800323ea195c014801302c631bc00b80210121005e01d8d770862622c50485890bee37c403583cd2a061e4432b81ad09da48e4295801700cd006e2fb85890cb601bc00d85f7035a1624319803523ea1e449c980870bd201cc32f4035800647d405b8a090b1217dc6f8806b0cae06b43c884ed086200a4009988b2c8e14ac91c800302c60f34a818d77002d00963198ab118c21c641969708803701dc00d802188ba54ca00dc03b08520f340d680770bee621ca818d77000600a42c491f50cae004c3c88df1141260740b184ed245a14c42958017804a080c1f680c0800b07c46f080691765000e01c8003000e3a0c02e8003880600a40018459000a10c422e801728ae56aca6396dc802f00a40208007002e006c0268e290052001c20180ef00060cec22c803502e219049e285f1121a24244f795410cee217436985bd038630641ba401b802e00a40028041080600ec63d8029002610c4c45872f08b2540c3c8840300064ddc4c28064802f00a40208403000e005c02680ef003628fc6cf401b8036604c521401b947e2eb200bc40300760292002c041080600a400380030676116400b8005046e10ccad581c1031e008401d801b142a285c9bf401bab560d9400d937f08d606e44b18a472506042a010c003004225f44bd8a24804310cc00182372b560d9422c8111144a006e12b97c52231001622784030052001c00d800501a9006e2018029000e00ec08684030052023200bc0410052004c201800700060cec22c8017046e10cc0838055003627ec0298a250042017c038803f053900865d68da91b66045c634401b8866000c11b81070052004c201833b08b200ec066805100be01c414e8021007e028400d937e804356ac03f808b00b600849bf407181ae35bc36287dc80bf100c001833b08b20a64b469773144a003406f97ab064501562198003046e010420180070676116402a81b900e2014c5128a130dda017c5d68db3021631a2029c25700a501c62198003046e01540dc84030676116401d8051144a284c37680cd00bf028c14e405184ae5edc14c8970802f11742278403000e0104014845900a200ec00b405196e604340708c42808300a400986570806001c001845900a210c41ec8a092a06622c2c786cd019e01042fb805f01be038c06c8649044a03243668003047a00a422c873f00e241b40af807c80e31b34b2386fb0225017e014800300a2100c1ec858f019e17dc00984313116282436680410f22000c11e80290676116402f906d012648b442586eb0f11017e366963f0df60532028c003089a08f4014833b08b2014483680932f6a02b418d80d92352006c0054051889e000c11e80290026100c003833b08b253bc02f81a9111256ac116810100a1017e014801329de000c22686ed0806001c19d84590236022402f807114e1017e0148403000e00ec02f808c80a306e407e8051019a020a056c003089a08f4014801306761164049884b291a113c3ee962b024e47c2054c647015901962f493770c6661a45bc972d1196217c0b288bd00c64edc3cd8cb500ca56ec65c85af196d02969bb80ff18b90236001803b193a) (q (ReplayFast.packedGroup 6 0xe3c32380db04e6089c316801d09ba008c0a6401d816202e400e803480833164012c45b08b2009201dc003053e005a012c44f052e000c04b802505320034017c003016e00a400380170fc200bcc0e80910d4a1de4883402f8f6253ba012c23d052e000c04b8041000e02dc3f086ed1b5617f496b8573012a175c1e84023803a4b4a00dd0710a964282008c02b001b000c00b845b0036003493d870300220c7409c40118006003493d870309e602ec00d845d08b600f40018017005204e49dc803b00ae018c89b802300a90036006801b08ba116c00184f3002e00a4ae684b0801b0ea400387e100061c0c39286b327fe0c2c00d844f08ba116c4e484f3007a00a41f8800d303a009488c80112e165c84b28814d0546031c5724025807a000c3818725089e001c3f0800d297a171c01280290dd6071a006c3f107f2001c00187030e4a1acc9ff87390616006c227845d08b613cc01e8029283208ac006977107ea0a6416980110086191c2cf80a906da289c27b962102a60a8c0658044802300a402b804c801b00bc22e8739089e000c1f883f90e061c94359830b08b600f40128043009a4e2c35283f523fa4bc494b80110baa003428180fb28f10136014800705320b4c1dc80808087000c014804c805f113c00183f10616116c01480070b1217341fa829905a6020200dc31100520c7c01e850708ba116c001801b24f643040018017005e0bcc85b8755226500be8528755214d006e1a88003016e00a418f845d08b6000c00b805900ba006c03c82f31f45006e05886ff007a142c2848507000600a4000801b016a0fcc100802f0086026cb08402f80520c7c01e850b09d244640148007005e38a202ec0031f1a005a02dc047017d016600184f30052573202bc6472b9a169a02ac295201d014e12090c0807b00f4025c45d08b2438a01ec04100065ea400680291f3a00f400b845b08b2012c14340418082013e01e8459000600a46fe804e80831164020405188b6117400189cb002d010622d8021007a000c00b82f700821174850404187e201040598051228a0c1481c405185fe3f12020cfe51f7100f60018728807700a418e95652e91000601d800112e900ee4f5845d08b6000c00b825b04ae272c349868500061c9201ac0b104b6546a00cc39b18f5002e00c807b0016078a019c3d7012628a400ac23d00060f5c19e906d0126002c01991a92e5e09f2005c0b1002a002a019c2d730f20b42016c45b003f000c00b845d053d006e26d87010a19005e637801718de006c29b80010a9e379a00dcc6f0002379c00282ce802f00c41674013861a5432002c00500760102002c4590036005c2008013000a011c0318051043a41b466981652e21006e8fa879108ba004c00b8003000a37cc3d8981d0802195c214865b0586006c2e4977103ca0fb402f8052802f000c00291f51be61004009865b08ba005c10e8091008e00b46358261013e007a00bd1f508b6117400180051be660742008017007900be0238c7a803f1bb47ed911480270014001865b23ea10046f9801300660f2c028845b07961a7412387b1303a000c2008429006a00bc00f8a690d6a2152028c04700c6064c3bc81da806b0f2c3c886570b12014401a4033a3ea1a7432d8013048e0014200803d08b2000c6f9981d08020d0c00bc429000600cc02a95ff002d01564e58061313500f601e8c6a8027116c009404d8dd647f2009c00523ea1e44c0e804d000637cc0098a09079a06b402c82b3191a011c2fb845d202d013639780031be61c4439483fd0dfa1c9435980a9008e2b1c2b1832d1fc5004e1e6800308020d0c009404595662adc95b8ab080830014646403d8062368468095a1175d00160028047000631bc002806300e64682009d81d00261e4432b800314121a940d6800308ba027c0268125014e5b7a017c04501d5007e9dc83f707f20fc401e97710b4a0b548c982ea802f02745344005800a005c00f80dc802f1a74002c003000a015c0028401007600bcc344005800600146378459002e008600180b6802f008402080170006196c214801b0b86171c2e4977123ea004cc0e80550e5211741f6903080b311741f689ca80ab10a40f2805e8037117400d4041800a02942148021000601042ee851716ce232491d91f5303a58fc3528055064a118cac6405580aa000c22e80991395015638887ba808347d422d981d0cae000c042845d0081001600b8003000a467446488231bc201540b88bb280ab4c84432400588ba001201ed76d07065ea4aa783fe800b00141e5803b0852196c3f086570f22004cc0e803d0b925dc40f283ed07de017400180538e5240c201ec03b000a008400b865b0037000c21483cb2a06015419e87e1303a006c9dc80370c8e00f47ce8534807b29a41f8941907720acc0a64037a772407a00dc7e1303a195c001801b1002272a002c45908ba000c02980050bea1bb4b1190dc800b00ec00b800300a600146c1802108b6000c042981d313600dc3768115036e063c943803d029a58fc14d405388ba014a02ac7290c8e4d8427989c92b9a4d0cae395c50d321ed4100870307fd014e22c803b08520084319800323ea195cc0e80530bba145c5b386a52c7e2324004882324761efc308820f018601b47aa845b0299014e00180850076116c020c4290006006c01989cb273e) (ReplayFast.packedGroup 4 0xdc02840018002003a008c01108b2004422e80290046005400cc05321bd00560178120800f000c0554005800e00140148e28800b00a40198e21005231ec018808f03e218d40238021034a00140018029003e00640058be3307661a4c6488c901e2208c2f794ab041e2f6c0b280c30029006601e8003003200c404780390cae1ec40238025006a00de22c800c806b191c0018029000e00b400e80170bea611a012c1f10c6a030c012820f0bba1ac200fcff500410056001802908ba116c0a6800d003e00fc00a4021800a00a470e401980420062018c031005231ea019c441003300a400c401785e200da001c003002d00be17884f2804f0bc4a1d402585e2058a011c2f11f39007617893b8802b0bc407a401185e202ba007c0b10135002e0018017018a001c007833d0052024c4348015089e003c1eb823d0052002c0068011009e024ca46833d10d241b40018017035a0b0c1f686eb0045004611e800f07ae024ca46833d10d241b4001801706de002c00e81ad29920b0c3758011007a02dc1f684290047008c0ae815f15121f82011c0b1004e123c81a401d801e0dbc19e8032801f1164011801d001e1f82011c01d00b6010200ec03d08b6000c05b823d2c72195c0128003002e10b43d88029012e0034000800b005e282404080b10b12))) (q (ReplayFast.packedGroup 2 0x29c003801b004e00040058201032600542e1800721be00241fc801680370b5405486ea802f13e48b640058056116422e845b0006001400f80170035007e00890e28027004c0154017800e0fc40074013806e116c001804b0176004434780170026003a00bc003002200b200ac647002d001e0628006801f) (q (ReplayFast.packedGroup 1 0x4c00383f707f200240538f9b002d0026006803a80030014015845b00061164006845d00320124015845b00060044014801d08b2003401e845d0026) (ReplayFast.packedGroup 0 0x5005600040078459001a00f422e845b0006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40917 : (runProg 6 (evenMask 217) (s40917,get4 s40917 0) p40917).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1.H1 := by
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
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
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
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
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1664 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1666 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1667 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1776 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1777 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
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
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2034 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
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
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2199 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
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
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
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
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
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
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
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
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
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
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4005 := (m.poolC true [7, 28] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4069 := (m.poolC true [11, 25] [16] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4125 := (m.poolC true [13, 19] [16] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4133 := (m.poolC true [13, 22] [16] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4137 := (m.poolC true [13, 25] [16] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4141 := (m.poolC true [13, 26] [16] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4205 := (m.poolC true [14, 26] [16] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4229 := (m.poolC true [14, 41] [16] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4233 := (m.poolC true [14, 47] [16] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4377 := (m.poolC true [22, 28] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4429 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4477 := (m.poolC true [26, 35] [16] 0 0 (by decide))
  have Z4478 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4479 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4557 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4559 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6085 := (m.poolC false [5, 53] [40] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6253 := (m.poolC false [15, 27] [40] 0 0 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6261 := (m.poolC false [15, 30] [40] 0 0 (by decide))
  have Z6269 := (m.poolC false [15, 39] [40] 0 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6285 := (m.poolC false [15, 57] [40] 0 0 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6657 := (m.poolC false [39, 53] [40] 0 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 57] [40] 1 0 (by decide))
  have Z6673 := (m.poolC false [51, 53] [40] 0 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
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
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  intro h16 h23 h28 h30 h56 h58 h60 h64 h78 h87 h94 h120 h124 h126 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s40917 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3351,Z6863,(R u1 Z3 1)⟩,⟨(R u109 Z663 109),(R (R Z4418 u23 23) u87 87),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R u94 Z1546 94),Z5006,(R u94 Z1546 94),(R u94 Z1546 94)⟩,⟨(R u45 Z2298 45),Z5443,(R u45 Z2298 45),(R u45 Z2298 45)⟩⟩,⟨⟨Z175,Z3619,(R Z7217 u28 28),Z175⟩,⟨(R Z957 u23 23),(R Z4686 u126 126),(R Z957 u23 23),(R Z957 u23 23)⟩,⟨Z1774,(R (R (R Z5105 u23 23) u78 78) u87 87),Z1774,Z1774⟩,⟨(R u113 Z2508 113),(R (R Z5576 u23 23) u87 87),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z335,Z3868,Z7411,Z335⟩,⟨Z1108,Z4812,Z1108,Z1108⟩,⟨Z1982,(R Z5206 u126 126),Z1982,Z1982⟩,⟨(R u113 Z2713 113),Z5686,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z488,(R Z4142 u78 78),Z7819,Z488⟩,⟨(R u94 Z1340 94),(R Z4914 u78 78),(R u94 Z1340 94),(R u94 Z1340 94)⟩,⟨(R Z2101 u120 120),(R Z5312 u126 126),(R Z2101 u120 120),(R Z2101 u120 120)⟩,⟨(R u60 (R u43 Z3002 43) 60),(R Z5862 u126 126),(R u60 (R u43 Z3002 43) 60),(R u60 (R u43 Z3002 43) 60)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3451,(R Z6927 u16 16),(R u65 Z30 65)⟩,⟨Z752,Z4478,Z752,Z752⟩,⟨Z1584,Z5029,Z1584,Z1584⟩,⟨(R u109 Z2322 109),(R (R Z5511 u23 23) u87 87),(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z191,Z3680,(R (R Z7297 u16 16) u28 28),Z191⟩,⟨Z996,Z4742,Z996,Z996⟩,⟨Z1837,(R Z5127 u78 78),Z1837,Z1837⟩,⟨(R u49 Z2526 49),Z5603,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z369,(R Z3980 u78 78),(R Z7502 u28 28),Z369⟩,⟨(R u94 Z1141 94),Z4831,(R u94 Z1141 94),(R u94 Z1141 94)⟩,⟨Z2021,(R (R Z5230 u23 23) u87 87),Z2021,Z2021⟩,⟨Z2779,Z5717,Z2779,Z2779⟩⟩,⟨⟨(R u43 Z522 43),(R (R Z4200 u23 23) u87 87),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R Z1383 u28 28),(R (R Z4938 u23 23) u87 87),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨Z2203,(R Z5350 u126 126),Z2203,Z2203⟩,⟨Z3105,(R (R Z6288 u16 16) u58 58),Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3500,(R Z6993 u28 28),(R u65 Z65 65)⟩,⟨Z822,Z4526,Z822,Z822⟩,⟨Z1625,(R (R (R Z5059 u23 23) u78 78) u87 87),Z1625,Z1625⟩,⟨(R u45 Z2339 45),(R (R Z5532 u23 23) u87 87),(R u45 Z2339 45),(R u45 Z2339 45)⟩⟩,⟨⟨Z244,Z3735,(R (R Z7333 u16 16) u28 28),Z244⟩,⟨Z1027,(R Z4760 u78 78),Z1027,Z1027⟩,⟨Z1877,(R Z5147 u78 78),Z1877,Z1877⟩,⟨(R u49 Z2588 49),(R Z5630 u126 126),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z392,Z4064,(R Z7646 u28 28),Z392⟩,⟨(R (R Z1249 u87 87) u120 120),Z4852,(R (R Z1249 u87 87) u120 120),(R (R Z1249 u87 87) u120 120)⟩,⟨Z2051,Z5250,Z2051,Z2051⟩,⟨(R (R Z2837 u87 87) u120 120),(R Z5741 u126 126),(R (R Z2837 u87 87) u120 120),(R (R Z2837 u87 87) u120 120)⟩⟩,⟨⟨(R (R Z588 u16 16) u28 28),Z4286,(R (R Z588 u16 16) u28 28),(R (R Z588 u16 16) u28 28)⟩,⟨Z1411,(R (R Z4966 u23 23) u87 87),Z1411,Z1411⟩,⟨(R u107 Z2226 107),Z5382,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R (R Z3183 u30 30) u58 58),(R Z6732 u16 16),(R (R Z3183 u30 30) u58 58),(R (R Z3183 u30 30) u58 58)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3570,(R Z7108 u28 28),(R u65 Z118 65)⟩,⟨Z894,Z4572,Z894,Z894⟩,⟨(R u128 Z1670 128),(R Z5079 u78 78),(R u128 Z1670 128),(R u128 Z1670 128)⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z5552 u23 23) u87 87),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨Z286,Z3827,(R (R Z7359 u16 16) u28 28),Z286⟩,⟨(R Z1065 u23 23),Z4783,(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨(R u109 Z1931 109),(R (R Z5176 u78 78) u126 126),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u60 Z2648 60),Z5658,(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨(R u65 Z449 65),Z4100,Z7718,(R u65 Z449 65)⟩,⟨Z1293,Z4882,Z1293,Z1293⟩,⟨(R u56 Z2068 56),Z5276,(R u56 Z2068 56),(R u56 Z2068 56)⟩,⟨Z2893,(R Z5800 u126 126),Z2893,Z2893⟩⟩,⟨⟨Z610,(R (R Z4374 u23 23) u87 87),Z610,Z610⟩,⟨Z1466,Z4986,Z1466,Z1466⟩,⟨(R u43 Z2244 43),(R (R Z5418 u23 23) u87 87),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u128 (R (R (R Z3311 u120 120) u124 124) u126 126) 128),Z6788,(R u128 (R (R (R Z3311 u120 120) u124 124) u126 126) 128),(R u128 (R (R (R Z3311 u120 120) u124 124) u126 126) 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3375,(R Z6872 u58 58),(R u1 Z18 1)⟩,⟨(R (R Z692 u16 16) u30 30),Z4428,(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨(R (R u94 Z1567 94) u126 126),Z5012,(R (R u94 Z1567 94) u126 126),(R (R u94 Z1567 94) u126 126)⟩,⟨(R u45 Z2306 45),Z5449,(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨Z179,Z3639,(R Z7236 u58 58),Z179⟩,⟨Z970,Z4708,Z970,Z970⟩,⟨Z1778,(R (R (R Z5109 u23 23) u78 78) u87 87),Z1778,Z1778⟩,⟨(R u113 Z2512 113),Z5587,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z348,Z3876,(R Z7424 u28 28),Z348⟩,⟨(R u94 Z1126 94),(R (R Z4816 u23 23) u87 87),(R u94 Z1126 94),(R u94 Z1126 94)⟩,⟨Z1988,Z5213,Z1988,Z1988⟩,⟨(R u113 Z2720 113),Z5693,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z500,(R Z4152 u78 78),(R Z7835 u58 58),Z500⟩,⟨(R u94 Z1345 94),(R Z4920 u78 78),(R u94 Z1345 94),(R u94 Z1345 94)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R Z5329 u23 23) u87 87),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u43 Z3018 43),Z6085,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩⟩,⟨⟨⟨Z35,Z3456,Z6933,Z35⟩,⟨Z773,Z4486,Z773,Z773⟩,⟨Z1599,Z5035,Z1599,Z1599⟩,⟨(R u109 Z2326 109),(R (R Z5516 u23 23) u87 87),(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨(R u1 Z200 1),Z3686,(R Z7303 u16 16),(R u1 Z200 1)⟩,⟨Z1005,Z4746,Z1005,Z1005⟩,⟨Z1853,(R Z5131 u78 78),Z1853,Z1853⟩,⟨(R u113 Z2549 113),Z5609,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R Z379 u16 16),Z4005,(R Z7527 u28 28),(R Z379 u16 16)⟩,⟨Z1215,Z4838,Z1215,Z1215⟩,⟨Z2032,Z5236,Z2032,Z2032⟩,⟨(R (R Z2784 u120 120) u126 126),(R Z5723 u126 126),(R (R Z2784 u120 120) u126 126),(R (R Z2784 u120 120) u126 126)⟩⟩,⟨⟨(R u107 Z545 107),Z4208,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1388,Z4943,Z1388,Z1388⟩,⟨(R u43 Z2210 43),Z5358,(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨(R u45 Z3115 45),Z6470,(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3517,(R (R Z6999 u28 28) u58 58),(R u65 Z69 65)⟩,⟨(R Z826 u78 78),(R Z4546 u126 126),(R Z826 u78 78),(R Z826 u78 78)⟩,⟨(R (R (R Z1650 u16 16) u28 28) u64 64),(R Z5063 u78 78),(R (R (R Z1650 u16 16) u28 28) u64 64),(R (R (R Z1650 u16 16) u28 28) u64 64)⟩,⟨(R (R Z2381 u78 78) u126 126),(R (R Z5536 u23 23) u87 87),(R (R Z2381 u78 78) u126 126),(R (R Z2381 u78 78) u126 126)⟩⟩,⟨⟨Z258,Z3759,(R Z7338 u16 16),Z258⟩,⟨Z1031,(R Z4767 u78 78),Z1031,Z1031⟩,⟨Z1884,(R Z5151 u78 78),Z1884,Z1884⟩,⟨(R u113 Z2605 113),Z5637,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z397,(R (R Z4068 u23 23) u87 87),(R (R Z7650 u28 28) u58 58),Z397⟩,⟨(R Z1253 u120 120),Z4858,(R Z1253 u120 120),(R Z1253 u120 120)⟩,⟨(R u56 Z2055 56),Z5257,(R u56 Z2055 56),(R u56 Z2055 56)⟩,⟨(R u56 Z2844 56),Z5753,(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨Z592,(R (R Z4314 u23 23) u87 87),Z592,Z592⟩,⟨Z1442,(R (R Z4970 u23 23) u87 87),Z1442,Z1442⟩,⟨(R u107 Z2230 107),(R Z5388 u126 126),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R Z3234 u64 64),Z6758,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3578,Z7160,(R u65 Z128 65)⟩,⟨Z906,Z4600,Z906,Z906⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5083 u78 78),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u128 Z2477 128),(R (R Z5558 u23 23) u87 87),(R u128 Z2477 128),(R u128 Z2477 128)⟩⟩,⟨⟨(R Z295 u78 78),Z3831,(R Z7383 u16 16),(R Z295 u78 78)⟩,⟨(R Z1090 u87 87),Z4789,(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨Z1955,(R Z5182 u78 78),Z1955,Z1955⟩,⟨(R (R Z2676 u120 120) u124 124),Z5664,(R (R Z2676 u120 120) u124 124),(R (R Z2676 u120 120) u124 124)⟩⟩,⟨⟨Z463,Z4120,(R Z7748 u28 28),Z463⟩,⟨Z1304,(R Z4896 u126 126),Z1304,Z1304⟩,⟨Z2079,(R Z5283 u126 126),Z2079,Z2079⟩,⟨(R u113 Z2928 113),(R Z5809 u126 126),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z615,(R (R Z4380 u23 23) u87 87),Z615,Z615⟩,⟨(R Z1490 u30 30),Z4992,(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨(R u60 (R u43 Z2248 43) 60),(R (R Z5422 u23 23) u87 87),(R u60 (R u43 Z2248 43) 60),(R u60 (R u43 Z2248 43) 60)⟩,⟨Z3317,Z6801,Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3399,Z6911,(R u65 Z22 65)⟩,⟨(R Z696 u30 30),Z4446,(R Z696 u30 30),(R Z696 u30 30)⟩,⟨(R (R u94 (R Z1571 u78 78) 94) u126 126),(R Z5019 u126 126),(R (R u94 (R Z1571 u78 78) 94) u126 126),(R (R u94 (R Z1571 u78 78) 94) u126 126)⟩,⟨(R u45 Z2311 45),Z5463,(R u45 Z2311 45),(R u45 Z2311 45)⟩⟩,⟨⟨Z183,Z3654,Z7278,Z183⟩,⟨(R Z985 u87 87),Z4734,(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1782,(R Z5115 u78 78),Z1782,Z1782⟩,⟨(R u113 Z2516 113),Z5592,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R Z352 u87 87),Z3880,(R Z7445 u28 28),(R Z352 u87 87)⟩,⟨Z1131,(R (R Z4821 u23 23) u87 87),Z1131,Z1131⟩,⟨Z1992,(R (R Z5222 u23 23) u87 87),Z1992,Z1992⟩,⟨Z2734,Z5701,Z2734,Z2734⟩⟩,⟨⟨(R Z507 u78 78),(R Z4166 u78 78),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u94 Z1350 94),Z4927,(R u94 Z1350 94),(R u94 Z1350 94)⟩,⟨Z2155,(R (R (R Z5338 u23 23) u87 87) u126 126),Z2155,Z2155⟩,⟨(R u107 Z3044 107),(R Z6248 u16 16),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3463,Z6942,(R u1 Z41 1)⟩,⟨Z808,(R Z4508 u126 126),Z808,Z808⟩,⟨Z1605,Z5042,Z1605,Z1605⟩,⟨(R u45 Z2331 45),(R (R Z5522 u23 23) u87 87),(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨(R u65 Z225 65),Z3710,(R Z7316 u16 16),(R u65 Z225 65)⟩,⟨Z1017,(R Z4752 u78 78),Z1017,Z1017⟩,⟨Z1862,(R Z5137 u78 78),Z1862,Z1862⟩,⟨(R u113 Z2553 113),Z5617,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z384,Z4010,(R Z7591 u28 28),Z384⟩,⟨(R u56 Z1219 56),Z4842,(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨Z2041,Z5240,Z2041,Z2041⟩,⟨(R u56 Z2790 56),Z5727,(R u56 Z2790 56),(R u56 Z2790 56)⟩⟩,⟨⟨(R u107 Z554 107),Z4231,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1395,Z4951,Z1395,Z1395⟩,⟨(R u43 Z2214 43),Z5364,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u109 Z3147 109),Z6657,(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩⟩,⟨⟨⟨Z88,Z3525,Z7027,Z88⟩,⟨(R u49 (R u1 Z846 1) 49),Z4553,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u128 Z1658 128),(R Z5067 u78 78),(R u128 Z1658 128),(R u128 Z1658 128)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R (R Z5542 u23 23) u87 87),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨Z267,Z3763,(R (R Z7343 u16 16) u28 28),Z267⟩,⟨Z1036,Z4772,Z1036,Z1036⟩,⟨Z1888,(R Z5159 u78 78),Z1888,Z1888⟩,⟨(R u113 Z2617 113),(R Z5645 u126 126),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z402,Z4076,Z7674,Z402⟩,⟨Z1275,Z4868,Z1275,Z1275⟩,⟨(R u56 Z2059 56),Z5263,(R u56 Z2059 56),(R u56 Z2059 56)⟩,⟨(R u56 Z2853 56),(R Z5766 u126 126),(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨Z597,Z4328,Z597,Z597⟩,⟨Z1450,(R (R Z4974 u23 23) u87 87),Z1450,Z1450⟩,⟨(R u107 Z2236 107),Z5397,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u128 Z3238 128),(R Z6767 u16 16),(R u128 Z3238 128),(R u128 Z3238 128)⟩⟩⟩,⟨⟨⟨Z158,Z3593,(R (R Z7178 u16 16) u28 28),Z158⟩,⟨Z923,Z4628,Z923,Z923⟩,⟨Z1745,(R Z5090 u78 78),Z1745,Z1745⟩,⟨Z2483,(R (R (R Z5564 u23 23) u87 87) u126 126),Z2483,Z2483⟩⟩,⟨⟨Z300,Z3858,(R Z7389 u16 16),Z300⟩,⟨Z1095,(R (R Z4799 u23 23) u87 87),Z1095,Z1095⟩,⟨Z1965,Z5195,Z1965,Z1965⟩,⟨Z2681,Z5674,Z2681,Z2681⟩⟩,⟨⟨Z471,(R Z4126 u78 78),(R (R Z7757 u28 28) u58 58),Z471⟩,⟨Z1315,(R Z4906 u78 78),Z1315,Z1315⟩,⟨Z2086,(R Z5290 u126 126),Z2086,Z2086⟩,⟨Z2982,(R Z5826 u126 126),Z2982,Z2982⟩⟩,⟨⟨(R u45 Z622 45),(R (R Z4392 u23 23) u87 87),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R u94 Z1497 94),Z4996,(R u94 Z1497 94),(R u94 Z1497 94)⟩,⟨(R u60 (R u43 Z2252 43) 60),(R (R Z5426 u23 23) u87 87),(R u60 (R u43 Z2252 43) 60),(R u60 (R u43 Z2252 43) 60)⟩,⟨Z3322,Z6824,Z3322,Z3322⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3434,(R Z6920 u16 16),(R u65 Z26 65)⟩,⟨(R Z747 u16 16),(R Z4464 u126 126),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1576,Z5023,Z1576,Z1576⟩,⟨(R u109 Z2315 109),Z5488,(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨Z187,Z3672,(R Z7288 u58 58),Z187⟩,⟨Z990,Z4738,Z990,Z990⟩,⟨(R u107 Z1818 107),(R Z5119 u78 78),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2521 113),Z5598,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z357,Z3884,(R (R Z7451 u28 28) u58 58),Z357⟩,⟨Z1137,Z4827,Z1137,Z1137⟩,⟨Z1996,(R (R Z5226 u23 23) u87 87),Z1996,Z1996⟩,⟨(R u56 Z2749 56),Z5710,(R u56 Z2749 56),(R u56 Z2749 56)⟩⟩,⟨⟨Z512,(R (R Z4184 u78 78) u126 126),Z512,Z512⟩,⟨Z1357,Z4931,Z1357,Z1357⟩,⟨Z2195,Z5344,Z2195,Z2195⟩,⟨(R (R u60 (R (R Z3074 u28 28) u58 58) 60) u64 64),(R Z6269 u16 16),(R (R u60 (R (R Z3074 u28 28) u58 58) 60) u64 64),(R (R u60 (R (R Z3074 u28 28) u58 58) 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3488,(R Z6972 u28 28),(R u1 Z45 1)⟩,⟨Z812,Z4516,Z812,Z812⟩,⟨Z1614,Z5050,Z1614,Z1614⟩,⟨(R u45 Z2335 45),(R (R Z5526 u23 23) u87 87),(R u45 Z2335 45),(R u45 Z2335 45)⟩⟩,⟨⟨(R u65 Z232 65),Z3716,(R Z7327 u16 16),(R u65 Z232 65)⟩,⟨Z1023,(R Z4756 u78 78),Z1023,Z1023⟩,⟨Z1867,(R Z5141 u78 78),Z1867,Z1867⟩,⟨(R u113 Z2557 113),(R Z5623 u126 126),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z388,Z4032,(R Z7628 u58 58),Z388⟩,⟨Z1239,Z4848,Z1239,Z1239⟩,⟨Z2047,Z5246,Z2047,Z2047⟩,⟨Z2830,Z5733,Z2830,Z2830⟩⟩,⟨⟨Z559,(R (R Z4258 u23 23) u87 87),Z559,Z559⟩,⟨Z1407,Z4957,Z1407,Z1407⟩,⟨(R u43 Z2222 43),Z5373,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R (R Z3179 u58 58) u64 64),Z6674,(R (R Z3179 u58 58) u64 64),(R (R Z3179 u58 58) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3559,(R (R Z7058 u16 16) u28 28),(R u1 Z101 1)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4557,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u128 (R u94 Z1664 94) 128),(R (R (R Z5074 u23 23) u78 78) u87 87),(R u128 (R u94 Z1664 94) 128),(R u128 (R u94 Z1664 94) 128)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R (R Z5546 u23 23) u87 87),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩⟩,⟨⟨Z276,Z3773,(R (R Z7355 u16 16) u28 28),Z276⟩,⟨Z1041,Z4776,Z1041,Z1041⟩,⟨(R u109 Z1918 109),(R Z5166 u78 78),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u56 Z2640 56),Z5654,(R u56 Z2640 56),(R u56 Z2640 56)⟩⟩,⟨⟨(R u1 Z414 1),Z4083,(R Z7683 u58 58),(R u1 Z414 1)⟩,⟨Z1283,Z4876,Z1283,Z1283⟩,⟨Z2064,Z5269,Z2064,Z2064⟩,⟨(R (R u56 Z2862 56) u64 64),Z5789,(R (R u56 Z2862 56) u64 64),(R (R u56 Z2862 56) u64 64)⟩⟩,⟨⟨Z606,(R Z4364 u126 126),Z606,Z606⟩,⟨(R Z1461 u124 124),Z4982,(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨(R u107 Z2240 107),(R Z5406 u126 126),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u128 Z3244 128),Z6779,(R u128 Z3244 128),(R u128 Z3244 128)⟩⟩⟩,⟨⟨⟨Z164,Z3615,Z7189,Z164⟩,⟨Z932,Z4648,Z932,Z932⟩,⟨Z1769,(R Z5101 u78 78),Z1769,Z1769⟩,⟨(R u49 Z2499 49),(R (R (R Z5570 u23 23) u87 87) u126 126),(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z328,Z3862,(R (R Z7395 u16 16) u58 58),Z328⟩,⟨Z1101,Z4804,Z1101,Z1101⟩,⟨Z1973,Z5199,Z1973,Z1973⟩,⟨(R u49 Z2699 49),Z5680,(R u49 Z2699 49),(R u49 Z2699 49)⟩⟩,⟨⟨Z476,(R Z4137 u78 78),(R Z7763 u28 28),Z476⟩,⟨Z1336,(R Z4910 u78 78),Z1336,Z1336⟩,⟨(R Z2096 u120 120),(R Z5301 u126 126),(R Z2096 u120 120),(R Z2096 u120 120)⟩,⟨(R (R Z2995 u124 124) u126 126),Z5842,(R (R Z2995 u124 124) u126 126),(R (R Z2995 u124 124) u126 126)⟩⟩,⟨⟨(R u45 Z634 45),(R (R Z4402 u23 23) u87 87),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R u94 Z1501 94),Z5002,(R u94 Z1501 94),(R u94 Z1501 94)⟩,⟨(R u107 Z2273 107),Z5435,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3327,(R Z6843 u28 28),Z3327,Z3327⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3353,Z6869,(R u1 Z4 1)⟩,⟨(R u109 Z664 109),(R (R Z4420 u23 23) u87 87),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R u94 Z1547 94),Z5007,(R u94 Z1547 94),(R u94 Z1547 94)⟩,⟨(R u45 Z2299 45),Z5445,(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨Z176,Z3620,Z7223,Z176⟩,⟨(R Z958 u23 23),(R Z4688 u126 126),(R Z958 u23 23),(R Z958 u23 23)⟩,⟨Z1775,(R (R (R Z5106 u23 23) u78 78) u87 87),Z1775,Z1775⟩,⟨(R u113 Z2509 113),(R (R (R Z5579 u23 23) u87 87) u126 126),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z341,Z3873,(R Z7413 u28 28),Z341⟩,⟨Z1111,(R (R Z4813 u23 23) u87 87),Z1111,Z1111⟩,⟨Z1983,Z5207,Z1983,Z1983⟩,⟨(R u113 Z2714 113),Z5687,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z489,(R Z4144 u78 78),(R Z7821 u58 58),Z489⟩,⟨Z1342,(R Z4915 u78 78),Z1342,Z1342⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R Z5313 u23 23) u87 87),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u60 (R u43 Z3005 43) 60),(R Z5868 u126 126),(R u60 (R u43 Z3005 43) 60),(R u60 (R u43 Z3005 43) 60)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3452,(R Z6928 u16 16),(R u65 Z31 65)⟩,⟨Z758,Z4479,Z758,Z758⟩,⟨Z1585,Z5030,Z1585,Z1585⟩,⟨(R u109 Z2323 109),(R (R Z5512 u23 23) u87 87),(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨Z192,Z3682,(R Z7300 u16 16),Z192⟩,⟨Z999,Z4743,Z999,Z999⟩,⟨Z1841,(R Z5128 u78 78),Z1841,Z1841⟩,⟨(R u49 Z2528 49),(R Z5606 u126 126),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z372,(R (R Z3996 u23 23) u87 87),Z7507,Z372⟩,⟨Z1144,Z4833,Z1144,Z1144⟩,⟨Z2022,(R (R (R Z5233 u23 23) u87 87) u126 126),Z2022,Z2022⟩,⟨(R (R Z2781 u120 120) u126 126),Z5718,(R (R Z2781 u120 120) u126 126),(R (R Z2781 u120 120) u126 126)⟩⟩,⟨⟨(R u43 Z530 43),Z4205,(R u43 Z530 43),(R u43 Z530 43)⟩,⟨(R Z1384 u28 28),Z4939,(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨Z2204,Z5352,Z2204,Z2204⟩,⟨(R u45 Z3108 45),(R Z6342 u58 58),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3503,(R Z6995 u28 28),(R u65 Z66 65)⟩,⟨Z823,Z4532,Z823,Z823⟩,⟨(R (R (R Z1647 u28 28) u30 30) u64 64),(R Z5060 u78 78),(R (R (R Z1647 u28 28) u30 30) u64 64),(R (R (R Z1647 u28 28) u30 30) u64 64)⟩,⟨(R u109 Z2356 109),(R (R Z5533 u23 23) u87 87),(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨Z247,Z3739,(R Z7335 u16 16),Z247⟩,⟨Z1028,(R Z4761 u78 78),Z1028,Z1028⟩,⟨Z1879,(R Z5148 u78 78),Z1879,Z1879⟩,⟨(R u113 Z2602 113),Z5631,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z393,(R (R Z4065 u23 23) u87 87),(R Z7647 u28 28),Z393⟩,⟨(R (R Z1250 u87 87) u120 120),Z4853,(R (R Z1250 u87 87) u120 120),(R (R Z1250 u87 87) u120 120)⟩,⟨(R u56 Z2052 56),Z5251,(R u56 Z2052 56),(R u56 Z2052 56)⟩,⟨(R (R Z2838 u87 87) u120 120),(R Z5745 u126 126),(R (R Z2838 u87 87) u120 120),(R (R Z2838 u87 87) u120 120)⟩⟩,⟨⟨(R Z589 u28 28),Z4294,(R Z589 u28 28),(R Z589 u28 28)⟩,⟨Z1412,(R (R Z4967 u23 23) u87 87),Z1412,Z1412⟩,⟨(R u107 Z2227 107),Z5383,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R (R (R Z3184 u30 30) u58 58) u64 64),Z6742,(R (R (R Z3184 u30 30) u58 58) u64 64),(R (R (R Z3184 u30 30) u58 58) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3572,(R Z7133 u28 28),(R u65 Z125 65)⟩,⟨Z898,(R Z4582 u126 126),Z898,Z898⟩,⟨(R u128 Z1671 128),(R Z5080 u78 78),(R u128 Z1671 128),(R u128 Z1671 128)⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z5553 u23 23) u87 87),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨Z289,Z3828,(R (R (R Z7360 u16 16) u28 28) u58 58),Z289⟩,⟨Z1067,(R (R Z4785 u23 23) u87 87),Z1067,Z1067⟩,⟨Z1939,(R Z5177 u78 78),Z1939,Z1939⟩,⟨Z2664,(R Z5661 u126 126),Z2664,Z2664⟩⟩,⟨⟨Z455,Z4104,(R Z7742 u28 28),Z455⟩,⟨Z1296,(R Z4887 u126 126),Z1296,Z1296⟩,⟨(R u56 Z2069 56),Z5277,(R u56 Z2069 56),(R u56 Z2069 56)⟩,⟨(R Z2916 u58 58),Z5802,(R Z2916 u58 58),(R Z2916 u58 58)⟩⟩,⟨⟨Z612,(R (R Z4376 u23 23) u87 87),Z612,Z612⟩,⟨Z1477,(R Z4989 u126 126),Z1477,Z1477⟩,⟨(R u60 (R u43 Z2245 43) 60),(R (R Z5419 u23 23) u87 87),(R u60 (R u43 Z2245 43) 60),(R u60 (R u43 Z2245 43) 60)⟩,⟨(R u128 (R (R (R Z3312 u120 120) u124 124) u126 126) 128),Z6794,(R u128 (R (R (R Z3312 u120 120) u124 124) u126 126) 128),(R u128 (R (R (R Z3312 u120 120) u124 124) u126 126) 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3392,Z6874,(R u65 Z19 65)⟩,⟨(R Z693 u16 16),Z4429,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R (R u94 (R Z1568 u78 78) 94) u126 126),Z5013,(R (R u94 (R Z1568 u78 78) 94) u126 126),(R (R u94 (R Z1568 u78 78) 94) u126 126)⟩,⟨(R u45 Z2307 45),Z5453,(R u45 Z2307 45),(R u45 Z2307 45)⟩⟩,⟨⟨Z180,Z3641,(R Z7251 u28 28),Z180⟩,⟨Z971,(R Z4730 u126 126),Z971,Z971⟩,⟨Z1779,(R (R (R Z5110 u23 23) u78 78) u87 87),Z1779,Z1779⟩,⟨(R u113 Z2513 113),Z5589,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R Z349 u87 87),Z3877,Z7429,(R Z349 u87 87)⟩,⟨Z1128,(R (R Z4817 u23 23) u87 87),Z1128,Z1128⟩,⟨Z1989,Z5214,Z1989,Z1989⟩,⟨(R u113 Z2725 113),(R Z5696 u126 126),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z501,(R Z4154 u78 78),(R Z7838 u58 58),Z501⟩,⟨(R u94 Z1346 94),(R (R Z4923 u23 23) u87 87),(R u94 Z1346 94),(R u94 Z1346 94)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R Z5330 u23 23) u87 87),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u107 Z3037 107),Z6086,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3458,Z6934,(R u1 Z36 1)⟩,⟨Z774,Z4492,Z774,Z774⟩,⟨Z1601,Z5036,Z1601,Z1601⟩,⟨(R u109 Z2327 109),(R (R (R Z5519 u23 23) u87 87) u126 126),(R u109 Z2327 109),(R u109 Z2327 109)⟩⟩,⟨⟨(R u1 Z201 1),Z3688,(R (R Z7305 u16 16) u58 58),(R u1 Z201 1)⟩,⟨Z1008,(R Z4749 u126 126),Z1008,Z1008⟩,⟨Z1858,(R Z5132 u78 78),Z1858,Z1858⟩,⟨(R u113 Z2550 113),Z5610,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z380,Z4006,(R Z7568 u28 28),Z380⟩,⟨(R u56 Z1216 56),Z4839,(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨Z2034,Z5237,Z2034,Z2034⟩,⟨(R Z2785 u126 126),Z5724,(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨(R u107 Z547 107),Z4210,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1390,Z4945,Z1390,Z1390⟩,⟨(R u43 Z2211 43),(R Z5361 u126 126),(R u43 Z2211 43),(R u43 Z2211 43)⟩,⟨(R u45 Z3121 45),Z6478,(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3519,Z7022,(R u65 Z70 65)⟩,⟨(R Z827 u78 78),(R Z4548 u126 126),(R Z827 u78 78),(R Z827 u78 78)⟩,⟨(R (R (R (R Z1651 u16 16) u28 28) u30 30) u64 64),(R Z5064 u78 78),(R (R (R (R Z1651 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1651 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R (R Z5537 u23 23) u87 87),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩⟩,⟨⟨Z261,Z3760,(R Z7339 u16 16),Z261⟩,⟨Z1032,Z4768,Z1032,Z1032⟩,⟨Z1885,(R (R Z5155 u78 78) u126 126),Z1885,Z1885⟩,⟨(R u113 Z2613 113),Z5638,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z398,Z4069,Z7662,Z398⟩,⟨Z1254,Z4859,Z1254,Z1254⟩,⟨Z2056,Z5258,Z2056,Z2056⟩,⟨(R u56 Z2846 56),Z5754,(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨Z593,(R (R Z4315 u23 23) u87 87),Z593,Z593⟩,⟨Z1444,(R (R Z4971 u23 23) u87 87),Z1444,Z1444⟩,⟨(R u107 Z2232 107),Z5389,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R Z3235 u64 64),(R Z6762 u58 58),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3579,(R Z7161 u58 58),(R u65 Z130 65)⟩,⟨Z908,Z4604,Z908,Z908⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z5086 u78 78) u126 126),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u128 Z2478 128),(R (R Z5559 u23 23) u87 87),(R u128 Z2478 128),(R u128 Z2478 128)⟩⟩,⟨⟨(R Z297 u78 78),Z3832,(R Z7384 u16 16),(R Z297 u78 78)⟩,⟨(R Z1091 u87 87),Z4794,(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1959,(R (R Z5185 u78 78) u126 126),Z1959,Z1959⟩,⟨(R Z2677 u120 120),(R Z5670 u126 126),(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨Z465,(R Z4122 u78 78),(R Z7750 u28 28),Z465⟩,⟨Z1305,(R Z4903 u126 126),Z1305,Z1305⟩,⟨Z2080,Z5284,Z2080,Z2080⟩,⟨(R u113 Z2934 113),(R Z5816 u126 126),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z616,(R (R Z4382 u23 23) u87 87),Z616,Z616⟩,⟨(R Z1491 u30 30),Z4993,(R Z1491 u30 30),(R Z1491 u30 30)⟩,⟨(R u43 Z2249 43),(R (R Z5423 u23 23) u87 87),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z3318,Z6812,Z3318,Z3318⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3417,(R Z6917 u16 16),(R u65 Z23 65)⟩,⟨(R (R Z697 u16 16) u30 30),Z4448,(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨Z1572,Z5020,Z1572,Z1572⟩,⟨(R u45 Z2312 45),Z5473,(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨Z184,Z3656,Z7280,Z184⟩,⟨Z986,Z4735,Z986,Z986⟩,⟨Z1784,(R Z5116 u78 78),Z1784,Z1784⟩,⟨(R u113 Z2517 113),Z5593,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z353,Z3881,(R Z7447 u28 28),Z353⟩,⟨(R u94 Z1132 94),(R (R (R Z4824 u23 23) u87 87) u126 126),(R u94 Z1132 94),(R u94 Z1132 94)⟩,⟨Z1993,(R (R Z5223 u23 23) u87 87),Z1993,Z1993⟩,⟨(R u56 Z2736 56),(R Z5707 u126 126),(R u56 Z2736 56),(R u56 Z2736 56)⟩⟩,⟨⟨(R Z508 u78 78),(R Z4168 u78 78),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R u94 Z1351 94),Z4928,(R u94 Z1351 94),(R u94 Z1351 94)⟩,⟨(R Z2176 u58 58),Z5341,(R Z2176 u58 58),(R Z2176 u58 58)⟩,⟨(R u107 Z3045 107),(R (R Z6253 u16 16) u28 28),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3464,Z6959,(R u1 Z42 1)⟩,⟨Z809,Z4510,Z809,Z809⟩,⟨Z1608,(R Z5045 u126 126),Z1608,Z1608⟩,⟨(R u45 Z2332 45),(R (R Z5523 u23 23) u87 87),(R u45 Z2332 45),(R u45 Z2332 45)⟩⟩,⟨⟨(R u65 Z226 65),Z3712,(R Z7320 u16 16),(R u65 Z226 65)⟩,⟨Z1018,(R Z4753 u78 78),Z1018,Z1018⟩,⟨Z1863,(R Z5138 u78 78),Z1863,Z1863⟩,⟨(R u113 Z2554 113),Z5618,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z385,Z4012,(R Z7592 u28 28),Z385⟩,⟨(R u56 Z1220 56),Z4843,(R u56 Z1220 56),(R u56 Z1220 56)⟩,⟨Z2043,Z5241,Z2043,Z2043⟩,⟨(R u56 Z2793 56),(R Z5730 u126 126),(R u56 Z2793 56),(R u56 Z2793 56)⟩⟩,⟨⟨(R u107 Z556 107),Z4233,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1397,(R (R Z4952 u23 23) u87 87),Z1397,Z1397⟩,⟨(R u43 Z2216 43),Z5368,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R u109 Z3150 109),Z6658,(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3553,(R Z7032 u58 58),(R u1 Z89 1)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4554,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1659,(R Z5068 u78 78),Z1659,Z1659⟩,⟨(R u109 (R u107 Z2409 107) 109),(R (R Z5543 u23 23) u87 87),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩⟩,⟨⟨Z268,Z3764,(R Z7349 u16 16),Z268⟩,⟨Z1037,Z4773,Z1037,Z1037⟩,⟨Z1889,(R (R Z5163 u78 78) u126 126),Z1889,Z1889⟩,⟨Z2628,Z5646,Z2628,Z2628⟩⟩,⟨⟨Z403,Z4080,(R Z7676 u58 58),Z403⟩,⟨Z1279,Z4869,Z1279,Z1279⟩,⟨Z2060,(R Z5266 u126 126),Z2060,Z2060⟩,⟨(R u56 Z2856 56),(R Z5772 u126 126),(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩,⟨⟨Z602,Z4340,Z602,Z602⟩,⟨Z1451,(R (R (R Z4977 u23 23) u87 87) u126 126),Z1451,Z1451⟩,⟨(R u107 Z2237 107),(R Z5401 u126 126),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u128 Z3239 128),(R (R Z6769 u16 16) u28 28),(R u128 Z3239 128),(R u128 Z3239 128)⟩⟩⟩,⟨⟨⟨Z159,Z3596,(R Z7184 u16 16),Z159⟩,⟨Z925,Z4632,Z925,Z925⟩,⟨Z1754,(R Z5093 u78 78),Z1754,Z1754⟩,⟨(R u49 Z2491 49),(R (R Z5565 u23 23) u87 87),(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z309,Z3859,(R (R Z7390 u16 16) u58 58),Z309⟩,⟨Z1096,Z4800,Z1096,Z1096⟩,⟨Z1967,Z5196,Z1967,Z1967⟩,⟨(R u49 Z2687 49),Z5675,(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨Z472,(R (R (R Z4133 u23 23) u78 78) u87 87),(R Z7759 u28 28),Z472⟩,⟨(R (R (R Z1330 u28 28) u30 30) u58 58),(R (R (R Z4907 u23 23) u78 78) u87 87),(R (R (R Z1330 u28 28) u30 30) u58 58),(R (R (R Z1330 u28 28) u30 30) u58 58)⟩,⟨Z2088,Z5292,Z2088,Z2088⟩,⟨Z2992,(R Z5830 u126 126),Z2992,Z2992⟩⟩,⟨⟨(R u45 Z628 45),(R (R Z4396 u23 23) u87 87),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨(R u94 Z1498 94),Z4997,(R u94 Z1498 94),(R u94 Z1498 94)⟩,⟨(R u107 Z2269 107),(R (R (R Z5429 u23 23) u87 87) u126 126),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3323,Z6825,Z3323,Z3323⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3436,(R (R Z6922 u16 16) u28 28),(R u65 Z27 65)⟩,⟨(R Z748 u16 16),Z4470,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1578,Z5024,Z1578,Z1578⟩,⟨(R u109 Z2316 109),Z5498,(R u109 Z2316 109),(R u109 Z2316 109)⟩⟩,⟨⟨Z188,Z3674,(R Z7293 u16 16),Z188⟩,⟨Z992,Z4739,Z992,Z992⟩,⟨(R u107 Z1819 107),(R Z5122 u78 78),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2522,Z5599,Z2522,Z2522⟩⟩,⟨⟨Z359,Z3885,Z7474,Z359⟩,⟨(R u94 Z1138 94),Z4828,(R u94 Z1138 94),(R u94 Z1138 94)⟩,⟨Z2017,(R (R Z5227 u23 23) u87 87),Z2017,Z2017⟩,⟨(R u56 Z2750 56),Z5711,(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨(R u43 Z516 43),(R Z4186 u78 78),(R u43 Z516 43),(R u43 Z516 43)⟩,⟨Z1360,Z4932,Z1360,Z1360⟩,⟨Z2199,Z5345,Z2199,Z2199⟩,⟨(R (R u60 (R (R Z3075 u28 28) u58 58) 60) u64 64),(R Z6280 u16 16),(R (R u60 (R (R Z3075 u28 28) u58 58) 60) u64 64),(R (R u60 (R (R Z3075 u28 28) u58 58) 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3491,Z6977,(R u65 Z62 65)⟩,⟨Z813,Z4518,Z813,Z813⟩,⟨Z1617,(R Z5056 u126 126),Z1617,Z1617⟩,⟨(R u45 Z2336 45),(R (R Z5527 u23 23) u87 87),(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨(R u65 Z233 65),Z3719,(R Z7328 u16 16),(R u65 Z233 65)⟩,⟨Z1024,(R Z4757 u78 78),Z1024,Z1024⟩,⟨Z1870,(R Z5142 u78 78),Z1870,Z1870⟩,⟨(R u113 Z2558 113),Z5624,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z389,(R Z4044 u126 126),(R Z7633 u28 28),Z389⟩,⟨Z1241,Z4849,Z1241,Z1241⟩,⟨Z2048,Z5247,Z2048,Z2048⟩,⟨(R Z2834 u120 120),(R Z5736 u126 126),(R Z2834 u120 120),(R Z2834 u120 120)⟩⟩,⟨⟨Z565,(R (R Z4260 u23 23) u87 87),Z565,Z565⟩,⟨Z1408,Z4958,Z1408,Z1408⟩,⟨(R u43 Z2223 43),Z5374,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R (R (R Z3180 u30 30) u58 58) u64 64),Z6690,(R (R (R Z3180 u30 30) u58 58) u64 64),(R (R (R Z3180 u30 30) u58 58) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3564,(R Z7063 u16 16),(R u65 Z115 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4559,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u128 (R u94 Z1666 94) 128),(R Z5076 u78 78),(R u128 (R u94 Z1666 94) 128),(R u128 (R u94 Z1666 94) 128)⟩,⟨Z2435,(R (R (R Z5549 u23 23) u87 87) u126 126),Z2435,Z2435⟩⟩,⟨⟨Z277,Z3774,(R (R Z7356 u16 16) u28 28),Z277⟩,⟨Z1042,Z4777,Z1042,Z1042⟩,⟨(R u109 Z1924 109),(R (R Z5170 u78 78) u126 126),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u60 (R u56 Z2645 56) 60),Z5655,(R u60 (R u56 Z2645 56) 60),(R u60 (R u56 Z2645 56) 60)⟩⟩,⟨⟨(R u65 Z434 65),Z4084,(R Z7691 u28 28),(R u65 Z434 65)⟩,⟨Z1284,Z4877,Z1284,Z1284⟩,⟨(R u56 Z2065 56),Z5270,(R u56 Z2065 56),(R u56 Z2065 56)⟩,⟨(R (R u56 Z2864 56) u64 64),(R Z5794 u126 126),(R (R u56 Z2864 56) u64 64),(R (R u56 Z2864 56) u64 64)⟩⟩,⟨⟨Z607,(R (R Z4369 u23 23) u87 87),Z607,Z607⟩,⟨(R Z1462 u124 124),Z4983,(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u107 Z2241 107),Z5407,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u128 Z3246 128),Z6781,(R u128 Z3246 128),(R u128 Z3246 128)⟩⟩⟩,⟨⟨⟨Z172,Z3616,Z7190,Z172⟩,⟨Z933,Z4650,Z933,Z933⟩,⟨Z1770,(R (R (R Z5102 u23 23) u78 78) u87 87),Z1770,Z1770⟩,⟨(R u49 Z2505 49),(R (R Z5571 u23 23) u87 87),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z330,Z3863,Z7399,Z330⟩,⟨Z1102,Z4805,Z1102,Z1102⟩,⟨Z1976,Z5200,Z1976,Z1976⟩,⟨(R u49 Z2700 49),Z5681,(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨Z477,(R Z4138 u78 78),(R (R Z7764 u28 28) u58 58),Z477⟩,⟨Z1337,(R Z4911 u78 78),Z1337,Z1337⟩,⟨(R Z2098 u120 120),Z5302,(R Z2098 u120 120),(R Z2098 u120 120)⟩,⟨(R Z2996 u124 124),(R Z5852 u126 126),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R u109 Z657 109),(R (R Z4404 u23 23) u87 87),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1506,Z5003,Z1506,Z1506⟩,⟨(R u107 Z2275 107),Z5436,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z3328,(R Z6844 u28 28),Z3328,Z3328⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3359,Z6870,(R u1 Z8 1)⟩,⟨(R Z665 u78 78),Z4424,(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R u94 Z1550 94),(R Z5010 u126 126),(R u94 Z1550 94),(R u94 Z1550 94)⟩,⟨(R u45 Z2300 45),Z5446,(R u45 Z2300 45),(R u45 Z2300 45)⟩⟩,⟨⟨Z177,Z3632,(R Z7228 u28 28),Z177⟩,⟨(R Z959 u23 23),Z4692,(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1776,(R (R (R Z5107 u23 23) u78 78) u87 87),Z1776,Z1776⟩,⟨(R u113 Z2510 113),(R (R Z5580 u23 23) u87 87),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z344,Z3874,Z7419,Z344⟩,⟨Z1114,(R (R Z4814 u23 23) u87 87),Z1114,Z1114⟩,⟨Z1984,(R (R Z5208 u23 23) u87 87),Z1984,Z1984⟩,⟨(R u113 Z2718 113),(R Z5691 u126 126),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z495,(R Z4148 u78 78),Z7823,Z495⟩,⟨Z1343,(R Z4916 u78 78),Z1343,Z1343⟩,⟨(R u45 (R u43 Z2114 43) 45),(R (R Z5327 u23 23) u87 87),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨(R u60 (R u43 Z3007 43) 60),Z6006,(R u60 (R u43 Z3007 43) 60),(R u60 (R u43 Z3007 43) 60)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3454,(R Z6929 u16 16),(R u65 Z32 65)⟩,⟨Z764,Z4480,Z764,Z764⟩,⟨Z1588,Z5031,Z1588,Z1588⟩,⟨(R u109 Z2324 109),(R (R Z5513 u23 23) u87 87),(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z193,Z3683,(R Z7301 u16 16),Z193⟩,⟨Z1001,Z4744,Z1001,Z1001⟩,⟨Z1849,(R Z5129 u78 78),Z1849,Z1849⟩,⟨(R u49 Z2529 49),Z5607,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R Z377 u16 16),Z4000,Z7508,(R Z377 u16 16)⟩,⟨Z1201,(R Z4836 u126 126),Z1201,Z1201⟩,⟨Z2028,(R (R Z5234 u23 23) u87 87),Z2028,Z2028⟩,⟨(R (R Z2782 u120 120) u126 126),Z5719,(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩⟩,⟨⟨(R u43 Z531 43),Z4206,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R Z1385 u28 28),Z4941,(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨Z2205,Z5353,Z2205,Z2205⟩,⟨(R u45 Z3111 45),(R Z6410 u28 28),(R u45 Z3111 45),(R u45 Z3111 45)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3506,(R Z6996 u28 28),(R u65 Z67 65)⟩,⟨(R Z824 u78 78),Z4534,(R Z824 u78 78),(R Z824 u78 78)⟩,⟨(R (R (R (R Z1648 u16 16) u28 28) u30 30) u64 64),(R Z5061 u78 78),(R (R (R (R Z1648 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1648 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u109 Z2357 109),(R (R Z5534 u23 23) u87 87),(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z249,Z3756,(R Z7336 u16 16),Z249⟩,⟨Z1029,(R Z4762 u78 78),Z1029,Z1029⟩,⟨Z1882,(R Z5149 u78 78),Z1882,Z1882⟩,⟨(R u113 Z2603 113),Z5632,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z395,(R (R Z4066 u23 23) u87 87),(R Z7648 u28 28),Z395⟩,⟨(R (R Z1251 u87 87) u120 120),Z4854,(R (R Z1251 u87 87) u120 120),(R (R Z1251 u87 87) u120 120)⟩,⟨Z2053,Z5253,Z2053,Z2053⟩,⟨(R u56 Z2841 56),Z5746,(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨(R (R Z590 u16 16) u28 28),Z4296,(R (R Z590 u16 16) u28 28),(R (R Z590 u16 16) u28 28)⟩,⟨Z1440,(R (R Z4968 u23 23) u87 87),Z1440,Z1440⟩,⟨(R u107 Z2228 107),Z5384,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3211,Z6745,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3574,Z7158,(R u65 Z126 65)⟩,⟨Z904,(R Z4584 u126 126),Z904,Z904⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5081 u78 78),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R Z5554 u23 23) u87 87),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩⟩,⟨⟨Z292,Z3829,(R Z7373 u16 16),Z292⟩,⟨Z1076,Z4786,Z1076,Z1076⟩,⟨Z1943,(R Z5178 u78 78),Z1943,Z1943⟩,⟨Z2670,Z5662,Z2670,Z2670⟩⟩,⟨⟨Z459,(R Z4116 u126 126),(R Z7743 u28 28),Z459⟩,⟨Z1301,Z4888,Z1301,Z1301⟩,⟨Z2076,Z5278,Z2076,Z2076⟩,⟨(R u113 Z2921 113),(R Z5805 u126 126),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z613,(R (R Z4377 u23 23) u87 87),Z613,Z613⟩,⟨Z1479,Z4990,Z1479,Z1479⟩,⟨(R u43 Z2246 43),(R (R Z5420 u23 23) u87 87),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u128 (R (R Z3315 u120 120) u124 124) 128),(R Z6796 u28 28),(R u128 (R (R Z3315 u120 120) u124 124) 128),(R u128 (R (R Z3315 u120 120) u124 124) 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3393,(R Z6885 u16 16),(R u65 Z20 65)⟩,⟨(R (R Z694 u16 16) u30 30),Z4430,(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨(R (R u94 (R Z1569 u78 78) 94) u126 126),Z5014,(R (R u94 (R Z1569 u78 78) 94) u126 126),(R (R u94 (R Z1569 u78 78) 94) u126 126)⟩,⟨(R u45 Z2309 45),Z5455,(R u45 Z2309 45),(R u45 Z2309 45)⟩⟩,⟨⟨Z181,Z3652,(R Z7253 u28 28),Z181⟩,⟨(R Z983 u87 87),(R Z4732 u126 126),(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z1780,(R (R (R (R Z5113 u23 23) u78 78) u87 87) u126 126),Z1780,Z1780⟩,⟨(R u113 Z2514 113),Z5590,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R Z350 u87 87),Z3878,Z7430,(R Z350 u87 87)⟩,⟨(R u94 Z1129 94),(R (R Z4818 u23 23) u87 87),(R u94 Z1129 94),(R u94 Z1129 94)⟩,⟨Z1990,Z5217,Z1990,Z1990⟩,⟨(R u113 Z2726 113),Z5697,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z505,(R Z4156 u78 78),Z505,Z505⟩,⟨Z1348,Z4924,Z1348,Z1348⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R Z5334 u23 23) u87 87),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u107 Z3041 107),(R Z6236 u16 16),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3460,(R Z6936 u28 28),(R u1 Z39 1)⟩,⟨Z775,Z4494,Z775,Z775⟩,⟨Z1602,(R Z5040 u126 126),Z1602,Z1602⟩,⟨(R u109 Z2328 109),(R (R Z5520 u23 23) u87 87),(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨(R u1 Z206 1),Z3707,(R Z7308 u16 16),(R u1 Z206 1)⟩,⟨(R Z1014 u28 28),Z4750,(R Z1014 u28 28),(R Z1014 u28 28)⟩,⟨Z1859,(R Z5133 u78 78),Z1859,Z1859⟩,⟨(R u113 Z2551 113),(R Z5615 u126 126),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z381,Z4007,Z7574,Z381⟩,⟨(R u56 Z1217 56),Z4840,(R u56 Z1217 56),(R u56 Z1217 56)⟩,⟨Z2035,Z5238,Z2035,Z2035⟩,⟨(R (R Z2786 u120 120) u126 126),Z5725,(R (R Z2786 u120 120) u126 126),(R (R Z2786 u120 120) u126 126)⟩⟩,⟨⟨(R u107 Z548 107),Z4214,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1393,Z4947,Z1393,Z1393⟩,⟨(R u43 Z2212 43),Z5362,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u109 Z3143 109),(R Z6486 u58 58),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3521,Z7023,(R u65 Z71 65)⟩,⟨(R Z829 u78 78),Z4550,(R Z829 u78 78),(R Z829 u78 78)⟩,⟨(R u94 Z1652 94),(R Z5065 u78 78),(R u94 Z1652 94),(R u94 Z1652 94)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R (R (R Z5540 u23 23) u87 87) u126 126),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩⟩,⟨⟨Z262,Z3761,(R Z7340 u16 16),Z262⟩,⟨Z1033,(R (R Z4770 u23 23) u87 87),Z1033,Z1033⟩,⟨Z1886,(R Z5157 u78 78),Z1886,Z1886⟩,⟨(R u113 Z2614 113),(R Z5641 u126 126),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z400,Z4070,Z7663,Z400⟩,⟨Z1255,Z4860,Z1255,Z1255⟩,⟨(R u56 Z2057 56),Z5259,(R u56 Z2057 56),(R u56 Z2057 56)⟩,⟨(R u56 Z2847 56),(R Z5759 u126 126),(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨Z594,(R (R Z4316 u23 23) u87 87),Z594,Z594⟩,⟨Z1445,(R (R Z4972 u23 23) u87 87),Z1445,Z1445⟩,⟨(R u107 Z2233 107),Z5391,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R Z3236 u64 64),(R Z6764 u16 16),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩⟩,⟨⟨⟨Z139,Z3589,(R Z7165 u58 58),Z139⟩,⟨Z920,(R Z4616 u126 126),Z920,Z920⟩,⟨Z1731,(R Z5087 u78 78),Z1731,Z1731⟩,⟨(R u128 Z2480 128),(R (R Z5560 u23 23) u87 87),(R u128 Z2480 128),(R u128 Z2480 128)⟩⟩,⟨⟨(R Z298 u78 78),Z3833,(R (R Z7386 u16 16) u58 58),(R Z298 u78 78)⟩,⟨Z1093,(R Z4797 u126 126),Z1093,Z1093⟩,⟨Z1962,(R (R Z5192 u78 78) u126 126),Z1962,Z1962⟩,⟨(R (R Z2679 u120 120) u124 124),Z5672,(R (R Z2679 u120 120) u124 124),(R (R Z2679 u120 120) u124 124)⟩⟩,⟨⟨Z466,(R Z4124 u78 78),(R Z7754 u28 28),Z466⟩,⟨Z1306,(R Z4904 u78 78),Z1306,Z1306⟩,⟨Z2082,Z5285,Z2082,Z2082⟩,⟨(R u113 Z2937 113),Z5817,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z617,(R (R Z4384 u23 23) u87 87),Z617,Z617⟩,⟨(R u94 Z1494 94),Z4994,(R u94 Z1494 94),(R u94 Z1494 94)⟩,⟨(R u60 (R u43 Z2250 43) 60),(R (R Z5424 u23 23) u87 87),(R u60 (R u43 Z2250 43) 60),(R u60 (R u43 Z2250 43) 60)⟩,⟨Z3320,(R Z6819 u28 28),Z3320,Z3320⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3432,(R Z6918 u16 16),(R u65 Z24 65)⟩,⟨Z724,Z4450,Z724,Z724⟩,⟨Z1573,Z5021,Z1573,Z1573⟩,⟨(R u109 Z2313 109),Z5476,(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨Z185,Z3658,(R Z7281 u58 58),Z185⟩,⟨(R Z988 u87 87),Z4736,(R Z988 u87 87),(R Z988 u87 87)⟩,⟨(R u43 Z1789 43),(R Z5117 u78 78),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2518 113),(R Z5596 u126 126),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z354,Z3882,(R Z7448 u28 28),Z354⟩,⟨(R u94 Z1135 94),(R (R Z4825 u23 23) u87 87),(R u94 Z1135 94),(R u94 Z1135 94)⟩,⟨Z1994,(R (R Z5224 u23 23) u87 87),Z1994,Z1994⟩,⟨(R u56 Z2745 56),Z5708,(R u56 Z2745 56),(R u56 Z2745 56)⟩⟩,⟨⟨(R Z510 u78 78),(R Z4172 u78 78),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u94 Z1352 94),Z4929,(R u94 Z1352 94),(R u94 Z1352 94)⟩,⟨Z2177,Z5342,Z2177,Z2177⟩,⟨(R Z3047 u124 124),(R (R Z6254 u16 16) u28 28),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3465,(R Z6961 u28 28),(R u1 Z43 1)⟩,⟨Z810,Z4512,Z810,Z810⟩,⟨Z1610,Z5046,Z1610,Z1610⟩,⟨(R u45 Z2333 45),(R (R Z5524 u23 23) u87 87),(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨(R u65 Z227 65),Z3713,(R (R Z7322 u16 16) u28 28),(R u65 Z227 65)⟩,⟨Z1020,(R (R (R Z4754 u23 23) u78 78) u87 87),Z1020,Z1020⟩,⟨Z1864,(R Z5139 u78 78),Z1864,Z1864⟩,⟨(R u113 Z2555 113),Z5619,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z386,Z4016,(R Z7593 u28 28),Z386⟩,⟨(R u56 Z1221 56),Z4844,(R u56 Z1221 56),(R u56 Z1221 56)⟩,⟨Z2044,Z5242,Z2044,Z2044⟩,⟨(R u56 Z2795 56),Z5731,(R u56 Z2795 56),(R u56 Z2795 56)⟩⟩,⟨⟨(R u107 Z557 107),Z4235,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1403,Z4954,Z1403,Z1403⟩,⟨(R u43 Z2217 43),(R Z5371 u126 126),(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨(R u109 Z3151 109),(R Z6666 u58 58),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3555,(R Z7053 u16 16),(R u1 Z91 1)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4555,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u128 Z1661 128),(R (R Z5071 u78 78) u126 126),(R u128 Z1661 128),(R u128 Z1661 128)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R (R Z5544 u23 23) u87 87),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩⟩,⟨⟨Z270,Z3765,(R (R Z7351 u16 16) u58 58),Z270⟩,⟨Z1038,Z4774,Z1038,Z1038⟩,⟨Z1890,(R Z5164 u78 78),Z1890,Z1890⟩,⟨(R u60 (R u56 Z2633 56) 60),(R Z5652 u126 126),(R u60 (R u56 Z2633 56) 60),(R u60 (R u56 Z2633 56) 60)⟩⟩,⟨⟨Z404,Z4081,Z7678,Z404⟩,⟨Z1280,(R Z4874 u126 126),Z1280,Z1280⟩,⟨(R u56 Z2061 56),Z5267,(R u56 Z2061 56),(R u56 Z2061 56)⟩,⟨(R u56 Z2859 56),(R Z5777 u126 126),(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨Z603,Z4350,Z603,Z603⟩,⟨Z1453,(R (R Z4978 u23 23) u87 87),Z1453,Z1453⟩,⟨(R u107 Z2238 107),Z5402,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u128 Z3241 128),(R Z6773 u16 16),(R u128 Z3241 128),(R u128 Z3241 128)⟩⟩⟩,⟨⟨⟨Z160,Z3613,(R Z7185 u16 16),Z160⟩,⟨Z930,(R Z4642 u126 126),Z930,Z930⟩,⟨Z1756,(R Z5094 u78 78),Z1756,Z1756⟩,⟨(R u49 Z2492 49),(R (R Z5566 u23 23) u87 87),(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z315,Z3860,(R Z7392 u16 16),Z315⟩,⟨Z1098,Z4801,Z1098,Z1098⟩,⟨Z1970,Z5197,Z1970,Z1970⟩,⟨(R u49 Z2688 49),(R Z5678 u126 126),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z474,(R (R (R Z4134 u23 23) u78 78) u87 87),(R Z7760 u28 28),Z474⟩,⟨(R (R (R Z1333 u28 28) u30 30) u58 58),(R Z4908 u78 78),(R (R (R Z1333 u28 28) u30 30) u58 58),(R (R (R Z1333 u28 28) u30 30) u58 58)⟩,⟨Z2090,(R Z5296 u126 126),Z2090,Z2090⟩,⟨(R (R Z2993 u124 124) u126 126),(R Z5837 u126 126),(R (R Z2993 u124 124) u126 126),(R (R Z2993 u124 124) u126 126)⟩⟩,⟨⟨(R u45 Z631 45),(R (R Z4398 u23 23) u87 87),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨(R u94 Z1499 94),(R Z5000 u126 126),(R u94 Z1499 94),(R u94 Z1499 94)⟩,⟨(R u107 Z2270 107),(R (R Z5430 u23 23) u87 87),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3324,Z6833,Z3324,Z3324⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3437,(R Z6925 u16 16),(R u65 Z28 65)⟩,⟨(R Z749 u16 16),Z4476,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1579,(R Z5027 u126 126),Z1579,Z1579⟩,⟨(R u109 Z2317 109),(R (R Z5509 u23 23) u87 87),(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨Z189,Z3675,(R Z7294 u16 16),Z189⟩,⟨Z993,Z4740,Z993,Z993⟩,⟨(R u107 Z1828 107),(R (R Z5125 u78 78) u126 126),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2523 49),Z5600,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z365,Z3886,Z7479,Z365⟩,⟨(R u94 Z1139 94),Z4829,(R u94 Z1139 94),(R u94 Z1139 94)⟩,⟨Z2018,(R (R Z5228 u23 23) u87 87),Z2018,Z2018⟩,⟨Z2754,Z5712,Z2754,Z2754⟩⟩,⟨⟨(R u43 Z519 43),(R Z4188 u78 78),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1371,(R Z4935 u126 126),Z1371,Z1371⟩,⟨Z2201,Z5346,Z2201,Z2201⟩,⟨(R (R u60 (R Z3077 u28 28) 60) u64 64),(R (R Z6285 u16 16) u58 58),(R (R u60 (R Z3077 u28 28) 60) u64 64),(R (R u60 (R Z3077 u28 28) 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3496,Z6978,(R u65 Z63 65)⟩,⟨Z820,Z4520,Z820,Z820⟩,⟨(R Z1619 u87 87),(R Z5057 u78 78),(R Z1619 u87 87),(R Z1619 u87 87)⟩,⟨(R u45 Z2337 45),(R (R (R Z5530 u23 23) u87 87) u126 126),(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨(R u65 Z237 65),Z3722,(R (R Z7330 u16 16) u58 58),(R u65 Z237 65)⟩,⟨Z1025,(R Z4758 u78 78),Z1025,Z1025⟩,⟨Z1875,(R Z5143 u78 78),Z1875,Z1875⟩,⟨Z2574,Z5625,Z2574,Z2574⟩⟩,⟨⟨Z390,Z4048,Z7639,Z390⟩,⟨Z1244,Z4850,Z1244,Z1244⟩,⟨Z2049,Z5248,Z2049,Z2049⟩,⟨(R (R Z2835 u87 87) u120 120),Z5737,(R (R Z2835 u87 87) u120 120),(R (R Z2835 u87 87) u120 120)⟩⟩,⟨⟨(R (R Z586 u16 16) u28 28),Z4266,(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,⟨Z1409,Z4961,Z1409,Z1409⟩,⟨(R u43 Z2224 43),Z5376,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R (R (R Z3181 u30 30) u58 58) u64 64),(R Z6715 u16 16),(R (R (R Z3181 u30 30) u58 58) u64 64),(R (R (R Z3181 u30 30) u58 58) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3566,(R Z7065 u16 16),(R u65 Z116 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4560,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u128 (R u94 Z1667 94) 128),(R Z5077 u78 78),(R u128 (R u94 Z1667 94) 128),(R u128 (R u94 Z1667 94) 128)⟩,⟨(R Z2456 u64 64),(R (R Z5550 u23 23) u87 87),(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨Z283,Z3823,(R (R Z7357 u16 16) u28 28),Z283⟩,⟨(R Z1063 u23 23),Z4779,(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨(R u109 Z1925 109),(R Z5171 u78 78),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u60 (R u56 Z2646 56) 60),Z5656,(R u60 (R u56 Z2646 56) 60),(R u60 (R u56 Z2646 56) 60)⟩⟩,⟨⟨(R u65 Z437 65),Z4088,(R Z7693 u28 28),(R u65 Z437 65)⟩,⟨Z1286,Z4878,Z1286,Z1286⟩,⟨(R u56 Z2066 56),Z5271,(R u56 Z2066 56),(R u56 Z2066 56)⟩,⟨(R (R u56 Z2865 56) u64 64),Z5795,(R (R u56 Z2865 56) u64 64),(R (R u56 Z2865 56) u64 64)⟩⟩,⟨⟨Z608,(R (R Z4370 u23 23) u87 87),Z608,Z608⟩,⟨(R Z1464 u124 124),Z4984,(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨Z2242,(R Z5410 u126 126),Z2242,Z2242⟩,⟨Z3263,(R Z6783 u28 28),Z3263,Z3263⟩⟩⟩,⟨⟨⟨Z173,Z3617,Z7198,Z173⟩,⟨Z934,Z4674,Z934,Z934⟩,⟨Z1771,(R (R (R Z5103 u23 23) u78 78) u87 87),Z1771,Z1771⟩,⟨(R u113 Z2506 113),(R (R Z5572 u23 23) u87 87),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z331,Z3864,(R Z7401 u28 28),Z331⟩,⟨Z1105,Z4808,Z1105,Z1105⟩,⟨Z1979,Z5201,Z1979,Z1979⟩,⟨(R u113 Z2708 113),Z5682,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z478,(R Z4140 u78 78),Z7797,Z478⟩,⟨(R u94 Z1338 94),(R Z4912 u78 78),(R u94 Z1338 94),(R u94 Z1338 94)⟩,⟨(R Z2099 u120 120),(R Z5305 u126 126),(R Z2099 u120 120),(R Z2099 u120 120)⟩,⟨(R (R Z2998 u124 124) u126 126),(R Z5855 u126 126),(R (R Z2998 u124 124) u126 126),(R (R Z2998 u124 124) u126 126)⟩⟩,⟨⟨(R u109 Z659 109),(R (R (R Z4414 u23 23) u87 87) u126 126),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1507,Z5004,Z1507,Z1507⟩,⟨(R u107 Z2277 107),(R Z5441 u126 126),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z3337,(R (R Z6846 u28 28) u58 58),Z3337,Z3337⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3372,Z6871,(R u1 Z11 1)⟩,⟨Z676,Z4426,Z676,Z676⟩,⟨(R u94 Z1556 94),Z5011,(R u94 Z1556 94),(R u94 Z1556 94)⟩,⟨(R u45 Z2301 45),Z5447,(R u45 Z2301 45),(R u45 Z2301 45)⟩⟩,⟨⟨Z178,Z3633,Z7234,Z178⟩,⟨Z960,(R Z4704 u126 126),Z960,Z960⟩,⟨Z1777,(R (R (R Z5108 u23 23) u78 78) u87 87),Z1777,Z1777⟩,⟨(R u113 Z2511 113),(R (R (R Z5586 u23 23) u87 87) u126 126),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R Z347 u87 87),Z3875,(R Z7421 u58 58),(R Z347 u87 87)⟩,⟨(R u94 Z1123 94),(R (R Z4815 u23 23) u87 87),(R u94 Z1123 94),(R u94 Z1123 94)⟩,⟨Z1985,Z5211,Z1985,Z1985⟩,⟨(R u113 Z2719 113),Z5692,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z499,(R Z4150 u78 78),Z7833,Z499⟩,⟨(R u94 Z1344 94),(R (R Z4919 u78 78) u126 126),(R u94 Z1344 94),(R u94 Z1344 94)⟩,⟨(R u45 (R u43 Z2115 43) 45),(R (R Z5328 u23 23) u87 87),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨(R u60 (R u43 Z3009 43) 60),Z6008,(R u60 (R u43 Z3009 43) 60),(R u60 (R u43 Z3009 43) 60)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3455,(R (R Z6930 u16 16) u58 58),(R u65 Z34 65)⟩,⟨Z772,Z4484,Z772,Z772⟩,⟨Z1591,(R Z5034 u126 126),Z1591,Z1591⟩,⟨(R u109 Z2325 109),(R (R Z5515 u23 23) u87 87),(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨(R u1 Z195 1),Z3684,(R Z7302 u16 16),(R u1 Z195 1)⟩,⟨Z1002,Z4745,Z1002,Z1002⟩,⟨Z1850,(R Z5130 u78 78),Z1850,Z1850⟩,⟨(R u49 Z2532 49),Z5608,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R Z378 u16 16),Z4004,(R Z7526 u28 28),(R Z378 u16 16)⟩,⟨(R u56 Z1214 56),Z4837,(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨Z2029,Z5235,Z2029,Z2029⟩,⟨(R Z2783 u120 120),Z5720,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R u107 Z542 107),Z4207,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1387,Z4942,Z1387,Z1387⟩,⟨Z2206,Z5354,Z2206,Z2206⟩,⟨(R u45 Z3113 45),(R Z6442 u58 58),(R u45 Z3113 45),(R u45 Z3113 45)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3510,(R Z6997 u28 28),(R u65 Z68 65)⟩,⟨(R Z825 u78 78),Z4536,(R Z825 u78 78),(R Z825 u78 78)⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),(R Z5062 u78 78),(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨(R u109 Z2360 109),(R (R Z5535 u23 23) u87 87),(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨Z256,Z3758,(R Z7337 u16 16),Z256⟩,⟨Z1030,(R (R Z4766 u78 78) u126 126),Z1030,Z1030⟩,⟨Z1883,(R Z5150 u78 78),Z1883,Z1883⟩,⟨(R u113 Z2604 113),(R Z5636 u126 126),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z396,(R (R Z4067 u23 23) u87 87),(R Z7649 u28 28),Z396⟩,⟨(R (R Z1252 u87 87) u120 120),(R Z4857 u126 126),(R (R Z1252 u87 87) u120 120),(R (R Z1252 u87 87) u120 120)⟩,⟨Z2054,(R Z5256 u126 126),Z2054,Z2054⟩,⟨(R u56 Z2843 56),(R Z5752 u126 126),(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨(R (R Z591 u16 16) u28 28),(R (R Z4313 u23 23) u87 87),(R (R Z591 u16 16) u28 28),(R (R Z591 u16 16) u28 28)⟩,⟨Z1441,(R (R Z4969 u23 23) u87 87),Z1441,Z1441⟩,⟨(R u107 Z2229 107),Z5385,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R Z3232 u64 64),(R Z6754 u28 28),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3575,Z7159,(R u65 Z127 65)⟩,⟨Z905,Z4588,Z905,Z905⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5082 u78 78),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u128 Z2475 128),(R (R (R Z5557 u23 23) u87 87) u126 126),(R u128 Z2475 128),(R u128 Z2475 128)⟩⟩,⟨⟨(R Z294 u78 78),Z3830,(R Z7377 u16 16),(R Z294 u78 78)⟩,⟨(R Z1089 u87 87),Z4787,(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨Z1950,(R (R Z5181 u78 78) u126 126),Z1950,Z1950⟩,⟨(R (R Z2675 u120 120) u124 124),Z5663,(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨Z460,Z4118,(R Z7744 u28 28),Z460⟩,⟨Z1302,(R Z4892 u126 126),Z1302,Z1302⟩,⟨Z2077,Z5279,Z2077,Z2077⟩,⟨(R u113 Z2924 113),Z5806,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z614,(R (R Z4378 u23 23) u87 87),Z614,Z614⟩,⟨(R Z1489 u30 30),Z4991,(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u43 Z2247 43),(R (R Z5421 u23 23) u87 87),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u128 (R (R (R Z3316 u120 120) u124 124) u126 126) 128),Z6800,(R u128 (R (R (R Z3316 u120 120) u124 124) u126 126) 128),(R u128 (R (R (R Z3316 u120 120) u124 124) u126 126) 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3395,(R Z6907 u28 28),(R u65 Z21 65)⟩,⟨(R (R Z695 u16 16) u30 30),Z4431,(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨(R (R u94 (R Z1570 u78 78) 94) u126 126),Z5015,(R (R u94 (R Z1570 u78 78) 94) u126 126),(R (R u94 (R Z1570 u78 78) 94) u126 126)⟩,⟨(R u45 Z2310 45),Z5459,(R u45 Z2310 45),(R u45 Z2310 45)⟩⟩,⟨⟨Z182,Z3653,(R (R Z7255 u28 28) u58 58),Z182⟩,⟨(R Z984 u87 87),(R Z4733 u78 78),(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z1781,(R (R (R Z5114 u23 23) u78 78) u87 87),Z1781,Z1781⟩,⟨(R u113 Z2515 113),Z5591,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R Z351 u87 87),Z3879,(R Z7432 u58 58),(R Z351 u87 87)⟩,⟨(R u94 Z1130 94),(R (R Z4820 u23 23) u87 87),(R u94 Z1130 94),(R u94 Z1130 94)⟩,⟨Z1991,Z5221,Z1991,Z1991⟩,⟨Z2731,(R Z5700 u126 126),Z2731,Z2731⟩⟩,⟨⟨(R Z506 u78 78),(R Z4160 u78 78),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1349,Z4926,Z1349,Z1349⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R Z5335 u23 23) u87 87),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u107 Z3042 107),(R Z6244 u16 16),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3462,Z6940,(R u1 Z40 1)⟩,⟨Z776,Z4496,Z776,Z776⟩,⟨Z1604,Z5041,Z1604,Z1604⟩,⟨(R u45 Z2330 45),(R (R Z5521 u23 23) u87 87),(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨(R u65 Z221 65),Z3708,(R (R Z7310 u16 16) u28 28),(R u65 Z221 65)⟩,⟨Z1016,(R Z4751 u78 78),Z1016,Z1016⟩,⟨Z1861,(R (R Z5136 u78 78) u126 126),Z1861,Z1861⟩,⟨(R u113 Z2552 113),Z5616,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z382,Z4008,(R Z7576 u58 58),Z382⟩,⟨Z1218,Z4841,Z1218,Z1218⟩,⟨Z2038,Z5239,Z2038,Z2038⟩,⟨Z2787,Z5726,Z2787,Z2787⟩⟩,⟨⟨(R u107 Z551 107),Z4229,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1394,(R Z4950 u126 126),Z1394,Z1394⟩,⟨(R u43 Z2213 43),Z5363,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u109 Z3145 109),(R Z6554 u28 28),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩⟩,⟨⟨⟨Z87,Z3524,Z7024,Z87⟩,⟨(R u49 (R u1 Z840 1) 49),Z4552,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u128 (R u94 Z1655 94) 128),(R Z5066 u78 78),(R u128 (R u94 Z1655 94) 128),(R u128 (R u94 Z1655 94) 128)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R (R Z5541 u23 23) u87 87),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩⟩,⟨⟨Z263,Z3762,(R (R Z7341 u16 16) u58 58),Z263⟩,⟨Z1035,Z4771,Z1035,Z1035⟩,⟨Z1887,(R Z5158 u78 78),Z1887,Z1887⟩,⟨(R u113 Z2616 113),Z5642,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z401,Z4072,Z7673,Z401⟩,⟨Z1258,(R Z4866 u126 126),Z1258,Z1258⟩,⟨Z2058,Z5260,Z2058,Z2058⟩,⟨(R u56 Z2852 56),Z5761,(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨Z596,Z4326,Z596,Z596⟩,⟨Z1447,(R (R Z4973 u23 23) u87 87),Z1447,Z1447⟩,⟨(R u107 Z2234 107),(R Z5395 u126 126),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3237,(R Z6765 u16 16),Z3237,Z3237⟩⟩⟩,⟨⟨⟨Z141,Z3591,(R Z7170 u58 58),Z141⟩,⟨Z921,Z4620,Z921,Z921⟩,⟨Z1742,(R (R (R Z5088 u23 23) u78 78) u87 87),Z1742,Z1742⟩,⟨(R u128 Z2481 128),(R (R Z5561 u23 23) u87 87),(R u128 Z2481 128),(R u128 Z2481 128)⟩⟩,⟨⟨(R Z299 u78 78),Z3854,(R Z7388 u16 16),(R Z299 u78 78)⟩,⟨(R Z1094 u87 87),Z4798,(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z1964,(R (R Z5194 u23 23) u87 87),Z1964,Z1964⟩,⟨(R (R Z2680 u120 120) u124 124),Z5673,(R (R Z2680 u120 120) u124 124),(R (R Z2680 u120 120) u124 124)⟩⟩,⟨⟨Z470,(R Z4125 u78 78),(R Z7755 u28 28),Z470⟩,⟨Z1307,(R Z4905 u78 78),Z1307,Z1307⟩,⟨Z2084,Z5287,Z2084,Z2084⟩,⟨Z2942,(R Z5821 u126 126),Z2942,Z2942⟩⟩,⟨⟨Z618,(R (R Z4388 u23 23) u87 87),Z618,Z618⟩,⟨(R u94 Z1495 94),Z4995,(R u94 Z1495 94),(R u94 Z1495 94)⟩,⟨(R u43 Z2251 43),(R (R Z5425 u23 23) u87 87),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z3321,Z6823,Z3321,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3433,(R Z6919 u16 16),(R u65 Z25 65)⟩,⟨(R Z746 u16 16),Z4452,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1575,Z5022,Z1575,Z1575⟩,⟨(R u109 Z2314 109),Z5487,(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨Z186,Z3671,(R Z7285 u58 58),Z186⟩,⟨Z989,(R (R Z4737 u23 23) u87 87),Z989,Z989⟩,⟨(R u107 Z1815 107),(R Z5118 u78 78),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2519 113),Z5597,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z356,Z3883,(R Z7449 u28 28),Z356⟩,⟨(R u94 Z1136 94),Z4826,(R u94 Z1136 94),(R u94 Z1136 94)⟩,⟨Z1995,(R (R Z5225 u23 23) u87 87),Z1995,Z1995⟩,⟨(R u56 Z2748 56),Z5709,(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩,⟨⟨(R Z511 u78 78),(R (R Z4182 u78 78) u126 126),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1353,Z4930,Z1353,Z1353⟩,⟨(R Z2178 u58 58),Z5343,(R Z2178 u58 58),(R Z2178 u58 58)⟩,⟨(R (R u60 (R Z3073 u58 58) 60) u64 64),(R Z6261 u16 16),(R (R u60 (R Z3073 u58 58) 60) u64 64),(R (R u60 (R Z3073 u58 58) 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3467,Z6967,(R u1 Z44 1)⟩,⟨Z811,Z4514,Z811,Z811⟩,⟨Z1611,(R Z5049 u126 126),Z1611,Z1611⟩,⟨(R u45 Z2334 45),(R (R Z5525 u23 23) u87 87),(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨(R u65 Z231 65),Z3715,(R Z7326 u16 16),(R u65 Z231 65)⟩,⟨Z1021,(R Z4755 u78 78),Z1021,Z1021⟩,⟨Z1866,(R Z5140 u78 78),Z1866,Z1866⟩,⟨(R u113 Z2556 113),Z5620,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z387,Z4020,(R (R Z7595 u28 28) u58 58),Z387⟩,⟨Z1238,(R Z4847 u126 126),Z1238,Z1238⟩,⟨Z2046,(R Z5245 u126 126),Z2046,Z2046⟩,⟨Z2827,Z5732,Z2827,Z2827⟩⟩,⟨⟨(R u107 Z558 107),Z4236,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1404,Z4955,Z1404,Z1404⟩,⟨(R u43 Z2218 43),Z5372,(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R Z3153 u126 126),Z6673,(R Z3153 u126 126),(R Z3153 u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3557,(R Z7056 u16 16),(R u1 Z100 1)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4556,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u94 Z1662 94),(R Z5072 u78 78),(R u94 Z1662 94),(R u94 Z1662 94)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R (R Z5545 u23 23) u87 87),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩⟩,⟨⟨Z272,Z3769,(R (R Z7354 u16 16) u28 28),Z272⟩,⟨Z1040,Z4775,Z1040,Z1040⟩,⟨(R u45 Z1892 45),(R Z5165 u78 78),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u60 (R u56 Z2639 56) 60),Z5653,(R u60 (R u56 Z2639 56) 60),(R u60 (R u56 Z2639 56) 60)⟩⟩,⟨⟨Z405,Z4082,(R Z7680 u58 58),Z405⟩,⟨Z1281,Z4875,Z1281,Z1281⟩,⟨(R u56 Z2063 56),Z5268,(R u56 Z2063 56),(R u56 Z2063 56)⟩,⟨(R (R u56 Z2861 56) u64 64),(R Z5788 u126 126),(R (R u56 Z2861 56) u64 64),(R (R u56 Z2861 56) u64 64)⟩⟩,⟨⟨Z605,Z4352,Z605,Z605⟩,⟨Z1456,Z4981,Z1456,Z1456⟩,⟨(R u107 Z2239 107),Z5403,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u128 Z3242 128),(R Z6774 u16 16),(R u128 Z3242 128),(R u128 Z3242 128)⟩⟩⟩,⟨⟨⟨Z161,Z3614,(R (R Z7186 u16 16) u58 58),Z161⟩,⟨Z931,(R Z4644 u126 126),Z931,Z931⟩,⟨Z1768,(R Z5096 u78 78),Z1768,Z1768⟩,⟨(R u49 Z2495 49),(R (R Z5567 u23 23) u87 87),(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z318,Z3861,(R (R Z7393 u16 16) u58 58),Z318⟩,⟨Z1099,Z4802,Z1099,Z1099⟩,⟨Z1972,Z5198,Z1972,Z1972⟩,⟨(R u49 Z2694 49),Z5679,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z475,(R (R (R Z4136 u23 23) u78 78) u87 87),(R (R Z7761 u28 28) u58 58),Z475⟩,⟨(R u94 Z1334 94),(R Z4909 u78 78),(R u94 Z1334 94),(R u94 Z1334 94)⟩,⟨Z2093,Z5298,Z2093,Z2093⟩,⟨(R (R Z2994 u124 124) u126 126),(R Z5841 u126 126),(R (R Z2994 u124 124) u126 126),(R (R Z2994 u124 124) u126 126)⟩⟩,⟨⟨(R u45 Z633 45),(R (R Z4400 u23 23) u87 87),(R u45 Z633 45),(R u45 Z633 45)⟩,⟨(R u94 Z1500 94),Z5001,(R u94 Z1500 94),(R u94 Z1500 94)⟩,⟨(R u107 Z2272 107),Z5432,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z3325,(R Z6842 u28 28),Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3439,(R Z6926 u16 16),(R u65 Z29 65)⟩,⟨Z750,Z4477,Z750,Z750⟩,⟨Z1582,Z5028,Z1582,Z1582⟩,⟨(R u109 Z2319 109),(R (R Z5510 u23 23) u87 87),(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨Z190,Z3677,(R Z7295 u16 16),Z190⟩,⟨Z995,Z4741,Z995,Z995⟩,⟨Z1833,(R Z5126 u78 78),Z1833,Z1833⟩,⟨(R u49 Z2525 49),Z5601,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z366,Z3976,(R Z7484 u58 58),Z366⟩,⟨Z1140,Z4830,Z1140,Z1140⟩,⟨Z2020,(R (R Z5229 u23 23) u87 87),Z2020,Z2020⟩,⟨Z2770,(R Z5715 u126 126),Z2770,Z2770⟩⟩,⟨⟨(R u43 Z521 43),Z4190,(R u43 Z521 43),(R u43 Z521 43)⟩,⟨Z1372,Z4936,Z1372,Z1372⟩,⟨Z2202,Z5347,Z2202,Z2202⟩,⟨(R (R u60 (R (R Z3078 u28 28) u58 58) 60) u64 64),(R (R Z6286 u16 16) u58 58),(R (R u60 (R (R Z3078 u28 28) u58 58) 60) u64 64),(R (R u60 (R (R Z3078 u28 28) u58 58) 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3498,Z6986,(R u65 Z64 65)⟩,⟨Z821,Z4524,Z821,Z821⟩,⟨(R Z1620 u87 87),(R Z5058 u78 78),(R Z1620 u87 87),(R Z1620 u87 87)⟩,⟨(R u45 Z2338 45),(R (R Z5531 u23 23) u87 87),(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨(R u65 Z239 65),Z3733,(R Z7332 u16 16),(R u65 Z239 65)⟩,⟨Z1026,(R Z4759 u78 78),Z1026,Z1026⟩,⟨Z1876,(R (R Z5146 u78 78) u126 126),Z1876,Z1876⟩,⟨(R u49 Z2579 49),Z5627,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z391,(R Z4052 u78 78),(R Z7644 u28 28),Z391⟩,⟨(R Z1248 u87 87),Z4851,(R Z1248 u87 87),(R Z1248 u87 87)⟩,⟨Z2050,Z5249,Z2050,Z2050⟩,⟨(R (R Z2836 u87 87) u120 120),Z5738,(R (R Z2836 u87 87) u120 120),(R (R Z2836 u87 87) u120 120)⟩⟩,⟨⟨(R Z587 u16 16),Z4282,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1410,Z4965,Z1410,Z1410⟩,⟨(R u43 Z2225 43),(R Z5380 u126 126),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R (R Z3182 u30 30) u64 64),Z6725,(R (R Z3182 u30 30) u64 64),(R (R Z3182 u30 30) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3569,(R (R Z7066 u16 16) u58 58),(R u65 Z117 65)⟩,⟨Z883,Z4568,Z883,Z883⟩,⟨(R u128 Z1669 128),(R Z5078 u78 78),(R u128 Z1669 128),(R u128 Z1669 128)⟩,⟨(R Z2457 u16 16),(R (R Z5551 u23 23) u87 87),(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨Z285,Z3826,(R (R Z7358 u16 16) u28 28),Z285⟩,⟨(R Z1064 u23 23),(R Z4782 u126 126),(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨(R u109 Z1930 109),(R Z5172 u78 78),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u56 Z2647 56),Z5657,(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨(R u65 Z440 65),Z4092,(R (R Z7695 u28 28) u58 58),(R u65 Z440 65)⟩,⟨Z1292,(R Z4881 u126 126),Z1292,Z1292⟩,⟨Z2067,(R Z5275 u126 126),Z2067,Z2067⟩,⟨(R (R u56 Z2866 56) u64 64),Z5796,(R (R u56 Z2866 56) u64 64),(R (R u56 Z2866 56) u64 64)⟩⟩,⟨⟨Z609,(R (R Z4372 u23 23) u87 87),Z609,Z609⟩,⟨(R Z1465 u124 124),Z4985,(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨(R u43 Z2243 43),(R Z5417 u126 126),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u128 Z3300 128),Z6787,(R u128 Z3300 128),(R u128 Z3300 128)⟩⟩⟩,⟨⟨⟨Z174,Z3618,Z7215,Z174⟩,⟨Z936,Z4676,Z936,Z936⟩,⟨Z1772,(R (R (R Z5104 u23 23) u78 78) u87 87),Z1772,Z1772⟩,⟨(R u113 Z2507 113),(R (R (R Z5575 u23 23) u87 87) u126 126),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z333,Z3866,Z7406,Z333⟩,⟨Z1107,(R Z4811 u126 126),Z1107,Z1107⟩,⟨Z1981,Z5203,Z1981,Z1981⟩,⟨(R u113 Z2712 113),(R Z5685 u126 126),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z480,(R Z4141 u78 78),Z7808,Z480⟩,⟨(R u94 Z1339 94),(R Z4913 u78 78),(R u94 Z1339 94),(R u94 Z1339 94)⟩,⟨(R Z2100 u120 120),Z5306,(R Z2100 u120 120),(R Z2100 u120 120)⟩,⟨Z2999,Z5856,Z2999,Z2999⟩⟩,⟨⟨(R u109 Z660 109),(R (R (R Z4416 u23 23) u87 87) u126 126),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1518,Z5005,Z1518,Z1518⟩,⟨(R Z2294 u124 124),Z5442,(R Z2294 u124 124),(R Z2294 u124 124)⟩,⟨Z3339,Z6857,Z3339,Z3339⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40917 ok40917)
