import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s17776 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 9371810780636921724982) (lf 57349) (lf 57349)) (node (lf 130854635749518) (lf 1044939574134571070) (lf 130854635749518) (lf 130854635749518)) (lf 15638241477) (lf 3359067)) (node (node (lf 1155085) (lf 1071931485487497224) (lf 1155085) (lf 1155085)) (lf 516139) (lf 69826438324303) (lf 13087604776)) (node (node (lf 46732801155093) (lf 90170691289124) (lf 46732801155093) (lf 46732801155093)) (lf 12101532530700077023300) (lf 2105589) (lf 10603446296)) (node (node (lf 127005875314855) (lf 90163711967268) (lf 127005875314855) (lf 127005875314855)) (lf 974931) (lf 3293455) (lf 113261912113206))) (node (node (node (lf 1089541) (lf 639585917098639368) (lf 1089541) (lf 1089541)) (node (lf 100067639189650) (lf 8781713156148537688168) (lf 100067639189650) (lf 100067639189650)) (lf 16040911015) (lf 3195245)) (node (node (lf 918828891648401540) (lf 855760899175481356) (lf 918828891648401540) (lf 918828891648401540)) (lf 4228309023) (lf 1974385) (lf 107213927727134)) (node (node (lf 10671579283) (lf 93469226434602) (lf 10671579283) (lf 10671579283)) (lf 130305886871693) (lf 141304224719085) (lf 11544018974)) (node (node (lf 26940786647049) (lf 882795692287361060) (lf 26940786647049) (lf 26940786647049)) (lf 2056413) (lf 3227941) (lf 688200))) (node (node (node (lf 13221798021) (lf 140748226887688) (lf 13221798021) (lf 13221798021)) (lf 99517816152213) (lf 7449960491) (lf 3449251)) (node (node (lf 13892837519) (lf 738668409583337486) (lf 13892837519) (lf 13892837519)) (lf 4362592313) (lf 141303419363565) (lf 9663873040)) (node (node (lf 104464276209806) (lf 97867272945714) (lf 104464276209806) (lf 104464276209806)) (lf 100949364644900102929465358) (lf 140754603163886) (lf 11274879016)) (node (node (lf 127554691580068) (lf 97861903990832) (lf 127554691580068) (lf 127554691580068)) (lf 1040479) (lf 3244337) (lf 16107044948))) (node (node (node (lf 92918464454789) (lf 882780298319101960) (lf 92918464454789) (lf 92918464454789)) (lf 93696104730989123407757334) (lf 139104127639725) (lf 878288798419763216)) (node (node (lf 79724190736521) (lf 1098966279941685268) (lf 79724190736521) (lf 79724190736521)) (lf 1663171) (lf 13724936101522781798452) (lf 7084306408210998558736)) (node (node (lf 99517145063557) (lf 107762877595716) (lf 99517145063557) (lf 99517145063557)) (lf 53331750395977) (lf 3187075) (lf 16107536496)) (node (node (lf 129753983303820) (lf 134148203872304) (lf 129753983303820) (lf 129753983303820)) (lf 1925351) (lf 3227973) (lf 1135001675372658728)))) (node (node (node (node (lf 77978150488493595035746308) (lf 112156629106760) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 62126769446929) (lf 1153049060707205182) (lf 62126769446929) (lf 62126769446929)) (lf 15906676901) (lf 3375457)) (node (node (lf 1207006482650996746) (lf 639588116121894924) (lf 1207006482650996746) (lf 1207006482650996746)) (lf 11585104751532353863706) (lf 16175194347) (lf 13087703092)) (node (node (lf 98966046916740) (lf 1044925284241702948) (lf 98966046916740) (lf 98966046916740)) (lf 1663051) (lf 8523849851) (lf 12214255640)) (node (node (lf 1384489) (lf 1044925280483147812) (lf 1384489) (lf 1384489)) (lf 581655) (lf 3375385) (lf 138550679928886))) (node (node (node (lf 4630618117) (lf 666607515399782408) (lf 4630618117) (lf 4630618117)) (lf 1482805) (lf 13282160193960349040680) (lf 3162479)) (node (node (lf 9961593089371192508422) (lf 140746883989516) (lf 9961593089371192508422) (lf 9961593089371192508422)) (lf 12953575607) (lf 62129856913489) (lf 107212987695134)) (node (node (lf 10551960965571011592206) (lf 97867272699952) (lf 10551960965571011592206) (lf 10551960965571011592206)) (lf 130306960629901) (lf 1153060609606910172) (lf 10603790366)) (node (node (lf 57727112224777) (lf 1044926379994775590) (lf 57727112224777) (lf 57727112224777)) (lf 2056347) (lf 3162407) (lf 17046683720))) (node (node (node (lf 4764852231) (lf 738665111048454152) (lf 4764852231) (lf 4764852231)) (lf 134152566751396) (lf 15906726059) (lf 3391869)) (node (node (lf 26939175854093) (lf 78070694674446) (lf 26939175854093) (lf 26939175854093)) (lf 1441187619047669808) (lf 1153054011731837160) (lf 98965710602256)) (node (node (lf 12886220958) (lf 1098976176351641650) (lf 12886220958) (lf 12886220958)) (lf 130855776895118) (lf 140204511707326) (lf 11275075624)) (node (node (lf 1400875) (lf 127550328602672) (lf 1400875) (lf 1400875)) (lf 193520556818524) (lf 3506487) (lf 16912449632))) (node (node (node (lf 92368641532038) (lf 140746615554056) (lf 92368641532038) (lf 92368641532038)) (lf 12752183474) (lf 139104396091565) (lf 1597464)) (node (node (lf 720655664502898824) (lf 9002749779680795328532) (lf 720655664502898824) (lf 720655664502898824)) (lf 97926681115943859833552900) (lf 16980549875) (lf 918828891647868944)) (node (node (lf 1026919682631073957) (lf 130852622024784) (lf 1026919682631073957) (lf 1026919682631073957)) (lf 53331750395921) (lf 3285391) (lf 105565196386356)) (node (node (lf 16040419495) (lf 140753058463792) (lf 16040419495) (lf 16040419495)) (lf 1089999768121016514) (lf 3391821) (lf 9297969753449839362088)))) (node (node (node (node (lf 1597573) (lf 74772361379848) (lf 1597573) (lf 1597573)) (node (lf 1369155863667154960) (lf 140750642348100) (lf 1369155863667154960) (lf 1369155863667154960)) (lf 1892455) (lf 3490145)) (node (node (lf 112709673787531) (lf 1152999579327774732) (lf 112709673787531) (lf 112709673787531)) (lf 8389140533) (lf 140203907735759) (lf 13826023502)) (node (node (lf 3691241495) (lf 91270202982438) (lf 3691241495) (lf 3691241495)) (lf 1679437) (lf 16980599027) (lf 13825064984)) (node (node (lf 57727112241189) (lf 7010564478907416199204) (lf 57727112241189) (lf 57727112241189)) (lf 761931) (lf 3359007) (lf 113262583201856))) (node (node (node (lf 10000343173) (lf 87970057420808) (lf 10000343173) (lf 10000343173)) (lf 7852171315) (lf 16175145189) (lf 3457393)) (node (node (lf 9731956871) (lf 1071933684510752780) (lf 9731956871) (lf 9731956871)) (lf 17114341567) (lf 62129722695729) (lf 878307492667850806)) (node (node (lf 86441664369572064459407374) (lf 10738073648) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (lf 1062970472097464460) (lf 14093884496544902529118) (lf 10603986974)) (node (node (lf 57728185999369) (lf 140748628885542) (lf 57728185999369) (lf 57728185999369)) (lf 8389402717) (lf 3326247) (lf 138552156323916))) (node (node (node (lf 11208351879) (lf 747672310303211528) (lf 11208351879) (lf 11208351879)) (lf 1499191) (lf 110016824881924623630630988) (lf 3383707)) (node (node (lf 44533509398543) (lf 78070694739982) (lf 44533509398543) (lf 44533509398543)) (lf 140750441922720) (lf 140753663525096) (lf 112159850332176)) (node (node (lf 352291) (lf 129753110380600) (lf 352291) (lf 352291)) (lf 53331750412365) (lf 17249067249) (lf 12081004596)) (node (node (lf 15772000427) (lf 104458973855792) (lf 15772000427) (lf 15772000427)) (lf 827427) (lf 3178813) (lf 139654889193596))) (node (node (node (lf 2885787659) (lf 140746615619592) (lf 2885787659) (lf 2885787659)) (lf 31339772813337) (lf 130307497500845) (lf 107215269134360)) (node (node (lf 87970662154376) (lf 7010564470111323176980) (lf 87970662154376) (lf 87970662154376)) (lf 1026932878448541828) (lf 16980549813) (lf 7527082309176361648144)) (node (node (lf 1368103) (lf 1071984265401319528) (lf 1368103) (lf 1368103)) (lf 62127843385361) (lf 3293449) (lf 12080283700)) (node (node (lf 12819161231) (lf 1098976173398360114) (lf 12819161231) (lf 12819161231)) (lf 7047258149) (lf 3457359) (lf 1080969475228827712)))) (node (node (node (node (lf 1204363) (lf 630578717843881992) (lf 1204363) (lf 1204363)) (node (lf 100617462112403) (lf 1071986461069115472) (lf 100617462112403) (lf 100617462112403)) (lf 7986798631) (lf 3178857)) (node (node (lf 112711552835717) (lf 1044923083876270092) (lf 112711552835717) (lf 112711552835717)) (lf 4362592287) (lf 16040943823) (lf 1597536)) (node (node (lf 1261038683667218440) (lf 93469226172458) (lf 1261038683667218440) (lf 1261038683667218440)) (lf 100344827939109294114947140) (lf 2072701) (lf 16912449560)) (node (node (lf 31338833174537) (lf 1044925280483213348) (lf 31338833174537) (lf 31338833174537)) (lf 614427) (lf 3490079) (lf 138551351017536))) (node (node (node (lf 11074117765) (lf 882793497022201864) (lf 11074117765) (lf 11074117765)) (lf 3557072917) (lf 1080992019110461608) (lf 3195253)) (node (node (lf 10671480971) (lf 87970460073998) (lf 10671480971) (lf 10671480971)) (lf 140200551833759) (lf 13577312605488510795824) (lf 138551552344136)) (node (node (lf 87971601793166) (lf 17181179952) (lf 87971601793166) (lf 87971601793166)) (lf 61028331806735) (lf 115457101795695841518534718) (lf 11544100904)) (node (node (lf 128104447402149) (lf 882798990822244394) (lf 128104447402149) (lf 128104447402149)) (lf 16980353229) (lf 3244331) (lf 131955220676686))) (node (node (node (lf 40134926016521) (lf 765686708812726280) (lf 40134926016521) (lf 40134926016521)) (lf 31339772698647) (lf 13429788193594314358860) (lf 3506559)) (node (node (lf 44533509398537) (lf 140747018469390) (lf 44533509398537) (lf 44533509398537)) (lf 1597507) (lf 16846315699) (lf 131951059927056)) (node (node (lf 10773348921001831055364) (lf 104464342712382) (lf 10773348921001831055364) (lf 10773348921001831055364)) (lf 44535523123217) (lf 17249050817) (lf 13691617356)) (node (node (lf 130303739125901) (lf 1062957271447273520) (lf 130303739125901) (lf 130303739125901)) (lf 106994141370981130044981282) (lf 3375425) (lf 9371810767442782191646))) (node (node (node (lf 9597722763) (lf 1153025967338799112) (lf 9597722763) (lf 9597722763)) (lf 31339638497305) (lf 8855504637150434525356) (lf 131954482479128)) (node (node (lf 97866870849683) (lf 1153025968144105492) (lf 97866870849683) (lf 97866870849683)) (lf 57729796874309) (lf 8523800691) (lf 1080943082922901520)) (node (node (lf 12282306727) (lf 747687701855387684) (lf 12282306727) (lf 12282306727)) (lf 64327135043605) (lf 3260685) (lf 139650057355316)) (node (node (lf 104465014505614) (lf 17180524600) (lf 104465014505614) (lf 104465014505614)) (lf 7852564517) (lf 3473749) (lf 9371810779537410097204))))) (node (node (node (node (node (lf 90117) (lf 918839883542921280) (lf 90117) (lf 90117)) (node (lf 35737416572945) (lf 140750239694910) (lf 35737416572945) (lf 35737416572945)) (lf 15638241445) (lf 3391835)) (node (node (lf 1206973497100812292) (lf 1098953083654373384) (lf 1206973497100812292) (lf 1206973497100812292)) (lf 417835) (lf 13503521126143666995278) (lf 1409059)) (node (node (lf 10182981059645083369476) (lf 801730904363253796) (lf 10182981059645083369476) (lf 10182981059645083369476)) (lf 12101424440460528091144) (lf 2007273) (lf 11274616856)) (node (node (lf 12282290311) (lf 855774093315014692) (lf 12282290311) (lf 12282290311)) (lf 679959) (lf 3375377) (lf 12214501430))) (node (node (node (lf 2483101701) (lf 7010402333927667777544) (lf 2483101701) (lf 2483101701)) (node (lf 133053122248883) (lf 1153052362060709992) (lf 133053122248883) (lf 133053122248883)) (lf 130857454854310) (lf 3244397)) (node (node (lf 1171471) (lf 882782497342357516) (lf 1171471) (lf 1171471)) (lf 8523341879) (lf 62129856946281) (lf 878301993499017246)) (node (node (lf 10671579275) (lf 1044928582776586282) (lf 10671579275) (lf 10671579275)) (lf 130306960629957) (lf 9445872513900345131228) (lf 98966650126366)) (node (node (lf 57727649128485) (lf 1071946878650286116) (lf 57727649128485) (lf 57727649128485)) (lf 1810587) (lf 3260709) (lf 786504))) (node (node (node (lf 1105927) (lf 6125057697579801018376) (lf 1105927) (lf 1105927)) (lf 134702322573477) (lf 16040960235) (lf 3187075)) (node (node (lf 7600770206283894702214) (lf 78069084061710) (lf 7600770206283894702214) (lf 7600770206283894702214)) (lf 4362592305) (lf 141303419363561) (lf 86871082516496)) (node (node (lf 106113677910161) (lf 1044932980823097394) (lf 106113677910161) (lf 106113677910161)) (lf 100949364644900102929432590) (lf 140754603163838) (lf 112161460944936)) (node (node (lf 1044928033423917192) (lf 104457765847088) (lf 1044928033423917192) (lf 1044928033423917192)) (lf 778271) (lf 3227955) (lf 16912449620))) (node (node (node (lf 756683911430455428) (lf 74772159791112) (lf 756683911430455428) (lf 756683911430455428)) (lf 93696104730988573316399126) (lf 130307900154029) (lf 810727101253836816)) (node (node (lf 88520417992845) (lf 738671706507608084) (lf 88520417992845) (lf 88520417992845)) (lf 46734412161093) (lf 13724904574675183108148) (lf 810742500590780432)) (node (node (lf 125906229469349) (lf 140750643003460) (lf 125906229469349) (lf 125906229469349)) (lf 62127843418185) (lf 3219847) (lf 16912842876)) (node (node (lf 129753983254668) (lf 17180524592) (lf 129753983254668) (lf 129753983254668)) (lf 1990887) (lf 3342663) (lf 7084360464600666636328)))) (node (node (node (node (lf 1106053) (lf 1080976068271767624) (lf 1106053) (lf 1106053)) (node (lf 1369129474381381648) (lf 1153051259730493502) (lf 1369129474381381648) (lf 1369129474381381648)) (lf 16443547845) (lf 3408225)) (node (node (lf 1207006482449645572) (lf 639588116658765836) (lf 1207006482449645572) (lf 1207006482449645572)) (lf 532533) (lf 140203907735783) (lf 13087719478)) (node (node (lf 12080816260) (lf 1098968479770247204) (lf 12080816260) (lf 12080816260)) (lf 5302231115) (lf 1024123) (lf 12885426200)) (node (node (lf 26940786663461) (lf 1071946878650023972) (lf 26940786663461) (lf 26940786663461)) (lf 974871) (lf 3408153) (lf 139650191573046))) (node (node (node (lf 2483200005) (lf 666607517010395144) (lf 2483200005) (lf 2483200005)) (lf 3825639475) (lf 16175145191) (lf 3211631)) (node (node (lf 9961593097067841052682) (lf 76971183112204) (lf 9961593097067841052682) (lf 9961593097067841052682)) (lf 106115691372703) (lf 62129856913457) (lf 1135014319085289502)) (node (node (lf 10551960982613777399830) (lf 10737877040) (lf 10551960982613777399830) (lf 10551960982613777399830)) (lf 1062970472097464516) (lf 1139548161054703836) (lf 112160789856286)) (node (node (lf 31339370061833) (lf 140748628820006) (lf 31339370061833) (lf 31339370061833)) (lf 137453719077018) (lf 3211559) (lf 113263388508236))) (node (node (node (lf 4765048839) (lf 8560027915313891016712) (lf 4765048839) (lf 4765048839)) (lf 134152566751380) (lf 16040943787) (lf 3416479)) (node (node (lf 44531361898509) (lf 140747018207246) (lf 44531361898509) (lf 44531361898509)) (lf 141300197744801) (lf 132507124990184) (lf 100065222246416)) (node (node (lf 12886220944) (lf 104464342564920) (lf 12886220944) (lf 12886220944)) (lf 15973605518) (lf 17249067261) (lf 131952670539816)) (node (node (lf 7181000715) (lf 130849266139184) (lf 7181000715) (lf 7181000715)) (lf 193520556818512) (lf 3522871) (lf 17046683744))) (node (node (node (lf 92368641532036) (lf 801715505831755784) (lf 92368641532036) (lf 92368641532036)) (lf 12282380454) (lf 132507057627309) (lf 107212987154456)) (node (node (lf 79724123619464) (lf 81369229557780) (lf 79724123619464) (lf 79724123619464)) (lf 125358017388738) (lf 16443662517) (lf 1080958478233501712)) (node (node (lf 1026915284316102788) (lf 134151156957264) (lf 1026915284316102788) (lf 1026915284316102788)) (lf 62127843418129) (lf 3350935) (lf 12080185396)) (node (node (lf 12819193999) (lf 1071986461069115440) (lf 12819193999) (lf 12819193999)) (lf 7315726437) (lf 3457357) (lf 864790096044884020)))) (node (node (node (node (lf 1138823) (lf 74773166686216) (lf 1138823) (lf 1138823)) (node (lf 1466419) (lf 1062977062656868432) (lf 1466419) (lf 1466419)) (lf 7449944167) (lf 3514795)) (node (node (lf 95117487743109) (lf 87970325856268) (lf 95117487743109) (lf 95117487743109)) (lf 173731159212084) (lf 17114734831) (lf 1597524)) (node (node (lf 31337759285257) (lf 91270203179046) (lf 31337759285257) (lf 31337759285257)) (lf 59928820162629) (lf 16980599019) (lf 688152)) (node (node (lf 31339370061863) (lf 9002812838871671652388) (lf 31339370061863) (lf 31339370061863)) (lf 1007709) (lf 3408159) (lf 12885590080))) (node (node (node (lf 11074084997) (lf 801728703729385480) (lf 11074084997) (lf 11074084997)) (lf 3825639461) (lf 132506789388457) (lf 3482023)) (node (node (lf 10671497359) (lf 140746884251660) (lf 10671497359) (lf 10671497359)) (lf 140200686117023) (lf 62129722499121) (lf 107214598307894)) (node (node (lf 88521357615247) (lf 127554087092272) (lf 88521357615247) (lf 88521357615247)) (lf 1062970472097415308) (lf 14093884496544902398014) (lf 131951999451166)) (node (node (lf 89462576903014139050622984) (lf 8707718977986822127654) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 6241820749) (lf 3424553) (lf 139651667968076))) (node (node (node (lf 1122313) (lf 8560036922513145774088) (lf 1122313) (lf 1122313)) (lf 34638441930803) (lf 13429788193594314408036) (lf 3408255)) (node (node (lf 26939175837705) (lf 1153025967741452302) (lf 26939175837705) (lf 26939175837705)) (lf 140750441922720) (lf 7852679219) (lf 113259361976336)) (node (node (lf 417827) (lf 134151156957240) (lf 417827) (lf 417827)) (lf 62127843434573) (lf 17249067201) (lf 12215222326)) (node (node (lf 128654404575370) (lf 140750239547440) (lf 128654404575370) (lf 128654404575370)) (lf 876647) (lf 3244349) (lf 7084360459103108497438))) (node (node (node (lf 5033271307) (lf 7231979435594699227144) (lf 5033271307) (lf 5033271307)) (lf 35737953558569) (lf 139104127393965) (lf 13086818328)) (node (node (lf 1204243) (lf 81369229623316) (lf 1204243) (lf 1204243)) (lf 5302198343) (lf 16443547829) (lf 8855247882485865283600)) (node (node (lf 10846928731713944436742) (lf 140753058922600) (lf 10846928731713944436742) (lf 10846928731713944436742)) (lf 62128917192721) (lf 3178765) (lf 12080382004)) (node (node (lf 16040583335) (lf 9002866889763781591090) (lf 16040583335) (lf 16040583335)) (lf 7852630117) (lf 3539279) (lf 1135039059036438640)))) (node (node (node (node (lf 1597579) (lf 7010393326728413020168) (lf 1597579) (lf 1597579)) (node (lf 133602945179827) (lf 140753326932048) (lf 133602945179827) (lf 133602945179827)) (lf 6912794663) (lf 3211625)) (node (node (lf 774698310208405636) (lf 738667310071709708) (lf 774698310208405636) (lf 774698310208405636)) (lf 8523358271) (lf 17114718439) (lf 16107724912)) (node (node (lf 1261038683667202056) (lf 801734202898137130) (lf 1261038683667202056) (lf 1261038683667202056)) (lf 100344827939109294114947084) (lf 8389566573) (lf 17046683672)) (node (node (lf 57728185999399) (lf 1098968476816965668) (lf 57728185999399) (lf 57728185999399)) (lf 1007643) (lf 3522847) (lf 139650862661696))) (node (node (node (lf 13221601413) (lf 87970057682952) (lf 13221601413) (lf 13221601413)) (lf 7852171301) (lf 1925227) (lf 3228021)) (node (node (lf 13892706443) (lf 801728704132038670) (lf 13892706443) (lf 13892706443)) (lf 17114325151) (lf 13577312605488242360368) (lf 927853686511222860)) (node (node (lf 104464343359642) (lf 97867272749106) (lf 104464343359642) (lf 104464343359642)) (lf 61028197556239) (lf 141304358985967) (lf 98967321215016)) (node (node (lf 128104447402121) (lf 8560172049193664806954) (lf 128104447402121) (lf 128104447402121)) (lf 16913244364) (lf 3326251) (lf 138552290541646))) (node (node (node (lf 40134926082057) (lf 8560054936911655288840) (lf 40134926082057) (lf 40134926082057)) (lf 65424767508519) (lf 139104396091627) (lf 3539327)) (node (node (lf 10035389073414974177288) (lf 738678309751390228) (lf 10035389073414974177288) (lf 10035389073414974177288)) (lf 565315) (lf 137455330025650) (lf 138548129792016)) (node (node (lf 10773348927598900822020) (lf 1044939577892864062) (lf 10773348927598900822020) (lf 10773348927598900822020)) (lf 62128917192783) (lf 141304224686273) (lf 13825835086)) (node (node (lf 130303739076749) (lf 127550328799280) (lf 130303739076749) (lf 130303739076749)) (lf 1925349) (lf 3506497) (lf 864785697729937448))) (node (node (node (lf 10403029131) (lf 882780299124572168) (lf 10403029131) (lf 10403029131)) (lf 35737953443865) (lf 9298226494919463764140) (lf 138551552344088)) (node (node (lf 1220629) (lf 140747421122580) (lf 1220629) (lf 1220629)) (lf 44535120437257) (lf 8523800679) (lf 918813495263854608)) (node (node (lf 11342766215) (lf 747687703466000420) (lf 11342766215) (lf 11342766215)) (lf 12544308438262509879364) (lf 3293453) (lf 105565330604086)) (node (node (lf 130854635782310) (lf 882809985938522174) (lf 130854635782310) (lf 130854635782310)) (lf 6778560549) (lf 3490133) (lf 927840484922605620))))) (node (node (node (node (node (lf 90119) (lf 9371873836529263165504) (lf 90119) (lf 90119)) (node (lf 62126769446953) (lf 8707908142365311565886) (lf 62126769446953) (lf 62126769446953)) (lf 16443613413) (lf 3539291)) (node (node (lf 9887797105876965343236) (lf 140746615816200) (lf 9887797105876965343236) (lf 9887797105876965343236)) (lf 352283) (lf 13503584176538450182222) (lf 1409091)) (node (node (lf 10000416900) (lf 90170691354660) (lf 10000416900) (lf 10000416900)) (lf 12101532530700077023240) (lf 2105577) (lf 1409048)) (node (node (lf 15503646887) (lf 882795691481890852) (lf 15503646887) (lf 15503646887)) (lf 778263) (lf 3522833) (lf 12214599734))) (node (node (node (lf 1409392645) (lf 639585919246123016) (lf 1409392645) (lf 1409392645)) (lf 133052988022930) (lf 1908841) (lf 3260781)) (node (node (lf 43432789811215) (lf 76971183046668) (lf 43432789811215) (lf 43432789811215)) (lf 8523341855) (lf 62129856946257) (lf 878307491057238046)) (node (node (lf 86871821664394) (lf 1062942981286101034) (lf 86871821664394) (lf 86871821664394)) (lf 121509793800333) (lf 1153060609606975724) (lf 100066161770526)) (node (node (lf 31338833158153) (lf 91263223595046) (lf 31338833158153) (lf 31338833158153)) (lf 2056395) (lf 3309861) (lf 16107044936))) (node (node (node (lf 2617319431) (lf 738665108900970504) (lf 2617319431) (lf 2617319431)) (lf 134702322573461) (lf 16846266603) (lf 3219847)) (node (node (lf 1187857) (lf 855761998687109134) (lf 1187857) (lf 1187857)) (lf 35738356228145) (lf 141303419347177) (lf 92368640737296)) (node (node (lf 105563922088080) (lf 1062947379332612146) (lf 105563922088080) (lf 105563922088080)) (lf 15973605578) (lf 1153061709118554302) (lf 113260972589096)) (node (node (lf 127554691580040) (lf 107756703383600) (lf 127554691580040) (lf 127554691580040)) (lf 1585320401457348688) (lf 3359031) (lf 17046683732))) (node (node (node (lf 79174032212100) (lf 1044909887320358920) (lf 79174032212100) (lf 79174032212100)) (lf 105015642841255) (lf 132507057823917) (lf 107212048171024)) (node (node (lf 88520417992841) (lf 7010501419716539875348) (lf 88520417992841) (lf 88520417992841)) (lf 55531042054213) (lf 112434676543674628493180980) (lf 819749699845537808)) (node (node (lf 99517413499013) (lf 127554087092304) (lf 99517413499013) (lf 99517413499013)) (lf 44535388905489) (lf 3227907) (lf 17047060606)) (node (node (lf 12819194023) (lf 1062977062656868400) (lf 12819194023) (lf 12819194023)) (lf 1990891) (lf 3424585) (lf 810740297540993064)))) (node (node (node (node (lf 1138821) (lf 131948912312392) (lf 1138821) (lf 1138821)) (node (lf 1369155863667154984) (lf 1153055657777070142) (lf 1369155863667154984) (lf 1369155863667154984)) (lf 16443547813) (lf 3440993)) (node (node (lf 1207006482650996740) (lf 7010402336126691033100) (lf 1207006482650996740) (lf 1207006482650996740)) (lf 1024065) (lf 132507192058063) (lf 13087801408)) (node (node (lf 2080579607) (lf 140748495519780) (lf 2080579607) (lf 2080579607)) (lf 5167996939) (lf 1040507) (lf 589848)) (node (node (lf 31338833174565) (lf 140748494602276) (lf 31338833174565) (lf 31338833174565)) (lf 12618104422855913029654) (lf 3424537) (lf 12885491776))) (node (node (node (lf 4630814725) (lf 738678308946083848) (lf 4630814725) (lf 4630814725)) (lf 3557187621) (lf 132506789404841) (lf 3285391)) (node (node (lf 9961593097067773902854) (lf 1098955282677432332) (lf 9961593097067773902854) (lf 9961593097067773902854)) (lf 140200686117047) (lf 62129856716849) (lf 878307491728326696)) (node (node (lf 10551960982613777399822) (lf 104464342564912) (lf 10551960982613777399822) (lf 10551960982613777399822)) (lf 990904631520952460) (lf 1153060609204256988) (lf 113260301500446)) (node (node (lf 57728186064937) (lf 855775192826708006) (lf 57728186064937) (lf 57728186064937)) (lf 6510321749) (lf 3227943) (lf 13690896460))) (node (node (node (lf 9597689991) (lf 1153011673687425032) (lf 9597689991) (lf 9597689991)) (lf 1098977826827436180) (lf 1941613) (lf 3506557)) (node (node (lf 26939175854089) (lf 801718804366639118) (lf 26939175854089) (lf 26939175854089)) (lf 12953567392) (lf 140753663541484) (lf 105562780467216)) (node (node (lf 303139) (lf 10738073656) (lf 303139) (lf 303139)) (lf 130855776895118) (lf 141304359002353) (lf 138549740404776)) (node (node (lf 1342130965958639626) (lf 134148203675696) (lf 1342130965958639626) (lf 1342130965958639626)) (lf 843877) (lf 3178809) (lf 138554572243056))) (node (node (node (lf 1138699) (lf 74772159856648) (lf 1138699) (lf 1138699)) (lf 12752183462) (lf 139104127590605) (lf 107213658325016)) (node (node (lf 87970662170764) (lf 140747420860436) (lf 87970662170764) (lf 87970662170764)) (lf 112163408068740) (lf 139104664576181) (lf 1144008873016803344)) (node (node (lf 1026919682362613892) (lf 17181179984) (lf 1026919682362613892) (lf 1026919682362613892)) (lf 62128917192777) (lf 3449251) (lf 112162266251316)) (node (node (lf 16040583339) (lf 140753461166128) (lf 16040583339) (lf 16040583339)) (lf 7852597349) (lf 3359055) (lf 1080962878159061044)))) (node (node (node (node (lf 1204359) (lf 5239505895649074839560) (lf 1204359) (lf 1204359)) (node (lf 3691421747) (lf 1071984262045827152) (lf 3691421747) (lf 3691421747)) (lf 7047274535) (lf 3539297)) (node (node (lf 112709673787525) (lf 801728703997820940) (lf 112709673787525) (lf 112709673787525)) (lf 1564735) (lf 16175194319) (lf 786467)) (node (node (lf 1261021641035644936) (lf 1044926383753330726) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 44535388872717) (lf 17114816755) (lf 786456)) (node (node (lf 26940786663433) (lf 855774093315080228) (lf 26940786663433) (lf 26940786663433)) (lf 761883) (lf 3440927) (lf 12885688384))) (node (node (node (lf 13221568645) (lf 87970057486344) (lf 13221568645) (lf 13221568645)) (lf 3825639445) (lf 15638241449) (lf 3506545)) (node (node (lf 113810124972175) (lf 666610815545278478) (lf 113810124972175) (lf 113810124972175)) (lf 12819292319) (lf 62129454063665) (lf 112163272884296)) (node (node (lf 105014166282395) (lf 129753110380592) (lf 105014166282395) (lf 105014166282395)) (lf 1695823) (lf 14093884496544365527102) (lf 138549069316126)) (node (node (lf 89464347790445215167578120) (lf 9002866883166711824422) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 8389369941) (lf 3162411) (lf 13825114190))) (node (node (node (lf 22541666230281) (lf 1153012773199069192) (lf 22541666230281) (lf 22541666230281)) (lf 31339772796967) (lf 13429734148749317144652) (lf 3441023)) (node (node (lf 44531361882121) (lf 882783597659455502) (lf 44531361882121) (lf 44531361882121)) (lf 140750441922720) (lf 16846332147) (lf 9664364560)) (node (node (lf 10773132748219717271556) (lf 17181179960) (lf 10773132748219717271556) (lf 10773132748219717271556)) (lf 53331750412361) (lf 141304358904001) (lf 12886310976)) (node (node (lf 95119232770189) (lf 107757508788272) (lf 95119232770189) (lf 95119232770189)) (lf 942183) (lf 3277117) (lf 7084369466302363254814))) (node (node (node (lf 2885804043) (lf 855758701360300040) (lf 2885804043) (lf 2885804043)) (lf 35737953558553) (lf 9298240007368016167116) (lf 112163272884248)) (node (node (lf 10403094675) (lf 1098959680723943444) (lf 10403094675) (lf 10403094675)) (lf 4899528711) (lf 139104664461493) (lf 918813493921644560)) (node (node (lf 10847144912192706764834) (lf 1071986464424575084) (lf 10847144912192706764834) (lf 10847144912192706764834)) (lf 696403) (lf 3195149) (lf 131953475846196)) (node (node (lf 16040386703) (lf 1044939574134423608) (lf 16040386703) (lf 16040386703)) (lf 7315693605) (lf 3375445) (lf 864790090139303988)))) (node (node (node (node (lf 1597587) (lf 630578719991365640) (lf 1597587) (lf 1597587)) (node (lf 133602810945683) (lf 140753461166160) (lf 133602810945683) (lf 133602810945683)) (lf 16040927463) (lf 3228009)) (node (node (lf 918813498284261508) (lf 7010510422517748121612) (lf 918813498284261508) (lf 918813498284261508)) (lf 35738356211743) (lf 17114718415) (lf 16913031292)) (node (node (lf 1269787) (lf 93469226237994) (lf 1269787) (lf 1269787)) (lf 130305886871749) (lf 8389501021) (lf 100067101294616)) (node (node (lf 57727112241161) (lf 140748494667812) (lf 57727112241161) (lf 57727112241161)) (lf 104576584825608356753915930) (lf 3178789) (lf 13690830920))) (node (node (node (lf 11074183301) (lf 1044923083607834632) (lf 11074183301) (lf 11074183301)) (lf 7852171285) (lf 7449976939) (lf 3277173)) (node (node (lf 10671480967) (lf 87970460139534) (lf 10671480967) (lf 10671480967)) (lf 1144019871287656606) (lf 13577312604388730732592) (lf 131954482479188)) (node (node (lf 855771900802187406) (lf 855781796473192498) (lf 855771900802187406) (lf 855771900802187406)) (lf 100949364644900102929465414) (lf 141304358887615) (lf 100066832859176)) (node (node (lf 128104447385737) (lf 1044928579018293290) (lf 128104447385737) (lf 128104447385737)) (lf 794719) (lf 3178801) (lf 139651802185806))) (node (node (node (lf 79791760605864921497911300) (lf 74770549178376) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 34638307680295) (lf 132507057873069) (lf 13086515224)) (node (node (lf 10035389090457605750792) (lf 855771900063236116) (lf 10035389090457605750792) (lf 10035389090457605750792)) (lf 581699) (lf 2007157) (lf 139647641436176)) (node (node (lf 99517413531813) (lf 1098982773421408318) (lf 99517413531813) (lf 99517413531813)) (lf 53331750412305) (lf 17248952513) (lf 1409108)) (node (node (lf 95119165653132) (lf 129749620490288) (lf 95119165653132) (lf 95119165653132)) (lf 1990885) (lf 3522881) (lf 94569274966056))) (node (node (node (lf 11476770955) (lf 1044909887320621064) (lf 11476770955) (lf 11476770955)) (lf 11511056563710617616424) (lf 1957999) (lf 139651063988248)) (node (node (lf 46730922074131) (lf 1153052356423565332) (lf 46730922074131) (lf 46730922074131)) (lf 57729259970569) (lf 8523800631) (lf 8855355968876922372112)) (node (node (lf 15503532199) (lf 8560036937906308562980) (lf 15503532199) (lf 15503532199)) (lf 12544200348022960848916) (lf 3162383) (lf 12214403126)) (node (node (lf 130853293572238) (lf 8560172060188781084734) (lf 130853293572238) (lf 130853293572238)) (lf 15906709733) (lf 3424599) (lf 1080962874132299828))))) (node (node (node (node (node (lf 155659) (lf 105559559405632) (lf 155659) (lf 155659)) (node (lf 62125695639569) (lf 9003056047545201262654) (lf 62125695639569) (lf 62125695639569)) (lf 15906676933) (lf 3318163)) (node (node (lf 9887797105876965343236) (lf 720654015100207116) (lf 9887797105876965343236) (lf 9887797105876965343236)) (lf 1007659) (lf 140203907735787) (lf 1597612)) (node (node (lf 12080816274) (lf 90170691551268) (lf 12080816274) (lf 12080816274)) (lf 12101532530700077006856) (lf 17181868264) (lf 12080021528)) (node (node (lf 1035927981128999046) (lf 90165322580004) (lf 1035927981128999046) (lf 1035927981128999046)) (lf 974919) (lf 3277077) (lf 131953610063926))) (node (node (node (lf 2483134469) (lf 720657313366704136) (lf 2483134469) (lf 2483134469)) (lf 133053122240658) (lf 62129453998121) (lf 3342701)) (node (node (lf 9961376916589078724614) (lf 1071933684510490636) (lf 9961376916589078724614) (lf 9961376916589078724614)) (lf 69823216672799) (lf 62129856946225) (lf 918841536971112478)) (node (node (lf 1302559) (lf 1071950180540858410) (lf 1302559) (lf 1302559)) (lf 130305886822541) (lf 1153060609606975708) (lf 105563719991326)) (node (node (lf 57728185999397) (lf 91264834207782) (lf 57728185999397) (lf 57728185999397)) (lf 1663131) (lf 3326245) (lf 16912449608))) (node (node (node (lf 2617368583) (lf 738665109437841416) (lf 2617368583) (lf 2617368583)) (lf 99517749035156) (lf 15906726091) (lf 3375485)) (node (node (lf 9346855575561) (lf 882783596853985294) (lf 9346855575561) (lf 9346855575561)) (lf 4362543153) (lf 1153054011731837160) (lf 11543904272)) (node (node (lf 10805821584) (lf 1071954578587369522) (lf 10805821584) (lf 10805821584)) (lf 13893189774) (lf 140754603065534) (lf 11274977320)) (node (node (lf 127554691563656) (lf 5369167920) (lf 127554691563656) (lf 127554691563656)) (lf 1585320401457348688) (lf 3424567) (lf 16107044960))) (node (node (node (lf 92368171745412) (lf 1071931485487235080) (lf 92368171745412) (lf 92368171745412)) (lf 104465887019174) (lf 139104396091597) (lf 1135014318145765392)) (node (node (lf 88520417976457) (lf 738671708118220820) (lf 88520417976457) (lf 88520417976457)) (lf 97926681079912863791333380) (lf 13724936101521842143284) (lf 864785696119324688)) (node (node (lf 125906229502117) (lf 129753110380624) (lf 125906229502117) (lf 125906229502117)) (lf 62128917192781) (lf 3252619) (lf 100067638165556)) (node (node (lf 11476983951) (lf 1071984262045827120) (lf 11476983951) (lf 11476983951)) (lf 1990851) (lf 3457353) (lf 8855247895680004816936)))) (node (node (node (node (lf 1204357) (lf 1080976068271931468) (lf 1204357) (lf 1204357)) (node (lf 1369155862660448272) (lf 1071964470836330564) (lf 1369155862660448272) (lf 1369155862660448272)) (lf 15369543845) (lf 3473761)) (node (node (lf 95117487743115) (lf 639588118269378572) (lf 95117487743115) (lf 95117487743115)) (lf 1024053) (lf 16175194343) (lf 1597512)) (node (node (lf 3691192343) (lf 91270202916902) (lf 3691192343) (lf 3691192343)) (lf 13893214411) (lf 17114833147) (lf 13690830872)) (node (node (lf 22542605918217) (lf 801730897383931940) (lf 22542605918217) (lf 22542605918217)) (lf 761939) (lf 3490073) (lf 112163071557696))) (node (node (node (lf 9463472261) (lf 765699906710355976) (lf 9463472261) (lf 9463472261)) (lf 3557187605) (lf 15638257833) (lf 3375473)) (node (node (lf 9731956875) (lf 1153025967607234572) (lf 9731956875) (lf 9731956875)) (lf 12953575583) (lf 62129722695761) (lf 107215270019136)) (node (node (lf 10551960982613777367054) (lf 107762877497392) (lf 10551960982613777367054) (lf 10551960982613777367054)) (lf 1062962225558880396) (lf 2089087) (lf 10603888670)) (node (node (lf 57727649128457) (lf 1044926379994841126) (lf 57727649128457) (lf 57727649128457)) (lf 6510321741) (lf 3309863) (lf 13690994764))) (node (node (node (lf 11208302727) (lf 747672308155727880) (lf 11208302727) (lf 11208302727)) (lf 134152566636692) (lf 68727060930637) (lf 3359103)) (node (node (lf 44531361898505) (lf 855761998687174670) (lf 44531361898505) (lf 44531361898505)) (lf 17181450430) (lf 140753663541480) (lf 9664266256)) (node (node (lf 319523) (lf 127554087092280) (lf 319523) (lf 319523)) (lf 44535523156041) (lf 141304359002305) (lf 139649252048936)) (node (node (lf 11611234443) (lf 17180327984) (lf 11611234443) (lf 11611234443)) (lf 876645) (lf 3359035) (lf 139654083887216))) (node (node (node (lf 1006739467) (lf 1044909887320424456) (lf 1006739467) (lf 1006739467)) (lf 104465887019174) (lf 139104127590573) (lf 107214597963800)) (node (node (lf 87970662170760) (lf 801722101290909716) (lf 87970662170760) (lf 87970662170760)) (lf 125357547602052) (lf 16980549861) (lf 7084360451406527102992)) (node (node (lf 1026919682631049348) (lf 1062977066146562152) (lf 1026919682631049348) (lf 1026919682631049348)) (lf 53331750363153) (lf 3383707) (lf 113261777895476)) (node (node (lf 16040419471) (lf 855781789896474674) (lf 16040419471) (lf 16040419471)) (lf 7047258181) (lf 3408207) (lf 1080963977670688822)))) (node (node (node (node (lf 1597575) (lf 720652915320127496) (lf 1597575) (lf 1597575)) (node (lf 92487031301390908245950482) (lf 140753058463824) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (lf 7449927719) (lf 3162467)) (node (node (lf 112711552868493) (lf 87970326118412) (lf 112711552868493) (lf 112711552868493)) (lf 4362592311) (lf 17114718443) (lf 786499)) (node (node (lf 1261038683667218452) (lf 140748629737510) (lf 1261038683667218452) (lf 1261038683667218452)) (lf 59928551661581) (lf 17114816747) (lf 16107044888)) (node (node (lf 57727649128487) (lf 90165322645540) (lf 57727649128487) (lf 57727649128487)) (lf 1007691) (lf 3473695) (lf 131954281152576))) (node (node (node (lf 10000375941) (lf 855771899257929736) (lf 10000375941) (lf 10000375941)) (lf 7852204085) (lf 16175145129) (lf 3178869)) (node (node (lf 13892722831) (lf 765699907113009166) (lf 13892722831) (lf 13892722831)) (lf 17114325175) (lf 13577312605488510992464) (lf 113262784528456)) (node (node (lf 105014166282383) (lf 130852622024752) (lf 105014166282383) (lf 105014166282383)) (lf 44535523139655) (lf 14093884494345342271550) (lf 139648580960286)) (node (node (lf 92919941079177) (lf 140748629082150) (lf 92919941079177) (lf 92919941079177)) (lf 8389369933) (lf 3195179) (lf 13825212494))) (node (node (node (lf 40133852274697) (lf 7231889363602151653384) (lf 40133852274697) (lf 40133852274697)) (lf 34638441930791) (lf 13429788191944845590604) (lf 3473791)) (node (node (lf 44533509398541) (lf 1098956382189256718) (lf 44533509398541) (lf 44533509398541)) (lf 17181450400) (lf 16443662515) (lf 9664462864)) (node (node (lf 10773348927599102173218) (lf 882809991307231294) (lf 10773348927599102173218) (lf 10773348927599102173218)) (lf 62127843434569) (lf 17249050865) (lf 1409096)) (node (node (lf 130303739125925) (lf 1044942872669356080) (lf 130303739125925) (lf 130303739125925)) (lf 942187) (lf 3350935) (lf 9371765731446508404766))) (node (node (node (lf 5033517067) (lf 8560145008904202862600) (lf 5033517067) (lf 5033517067)) (lf 31339772715033) (lf 9298240007368016167084) (lf 13086916632)) (node (node (lf 12013707411) (lf 140747420925972) (lf 12013707411) (lf 12013707411)) (lf 98531217785703672605851654) (lf 1135041812513980596) (lf 79171280240656)) (node (node (lf 10847144904496058220550) (lf 747687701318516772) (lf 10847144904496058220550) (lf 10847144904496058220550)) (lf 64327672045589) (lf 3244301) (lf 138550545711156)) (node (node (lf 16040583311) (lf 1062953972912341048) (lf 16040583311) (lf 16040583311)) (lf 7852564549) (lf 3391829) (lf 9298023803242437673012)))) (node (node (node (node (lf 873778601320824964) (lf 720654014831771656) (lf 873778601320824964) (lf 873778601320824964)) (node (lf 133602945163411) (lf 140753863868496) (lf 133602945163411) (lf 133602945163411)) (lf 15638257831) (lf 3178861)) (node (node (lf 918828891648401546) (lf 76969572433932) (lf 918828891648401546) (lf 918828891648401546)) (lf 69823350956087) (lf 9372026984762366017742) (lf 17047249022)) (node (node (lf 253979) (lf 855777398426681386) (lf 253979) (lf 253979)) (lf 112713566560397) (lf 14020088513050675347548) (lf 92369580261406)) (node (node (lf 31339370061861) (lf 9002866882067200196644) (lf 31339370061861) (lf 31339370061861)) (lf 1810635) (lf 3195173) (lf 13825065032))) (node (node (node (lf 13221666949) (lf 1098966279136378888) (lf 13221666949) (lf 13221666949)) (lf 64324987297813) (lf 7315742763) (lf 3252619)) (node (node (lf 13892706439) (lf 87970460336142) (lf 13892706439) (lf 13892706439)) (lf 1581121) (lf 132507192107241) (lf 131954482479200)) (node (node (lf 104464343359630) (lf 882803394237464626) (lf 104464343359630) (lf 104464343359630)) (lf 100948774286038799349235726) (lf 140204578824383) (lf 105564391079976)) (node (node (lf 92919873962120) (lf 140748897517610) (lf 92919873962120) (lf 92919873962120)) (lf 778319) (lf 3211569) (lf 786516))) (node (node (node (lf 92918464454791) (lf 855758700152225800) (lf 92918464454791) (lf 92918464454791)) (lf 93696104730989123407855638) (lf 139104127639757) (lf 13087408144)) (node (node (lf 10035389090457605734408) (lf 1044923084413141012) (lf 10035389090457605734408) (lf 10035389090457605734408)) (lf 1614019) (lf 68727329169461) (lf 6715371526736136437776)) (node (node (lf 95119098552453) (lf 140750240350270) (lf 95119098552453) (lf 95119098552453)) (lf 62127843434513) (lf 1157564759124345024) (lf 1409120)) (node (node (lf 129753983303844) (lf 130849266335792) (lf 129753983303844) (lf 129753983303844)) (lf 1876163) (lf 3547567) (lf 1080958479844114472))) (node (node (node (lf 11476787339) (lf 1062924286098538504) (lf 11476787339) (lf 11476787339)) (lf 516147) (lf 69826572574799) (lf 13087522846)) (node (node (lf 46730922074117) (lf 765702107344224292) (lf 46730922074117) (lf 46730922074117)) (lf 57729796874249) (lf 17248985321) (lf 1080943082923098128)) (node (node (lf 100616656707719) (lf 1153012775078117412) (lf 100616656707719) (lf 100616656707719)) (lf 12544308438262509879316) (lf 3244303) (lf 112162400469046)) (node (node (lf 130854635782286) (lf 1153029269497610302) (lf 130854635782286) (lf 130854635782286)) (lf 16443580645) (lf 3490135) (lf 7600923349557583544374))))))
set_option maxRecDepth 524288 in
private def p17776 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x21b4431825310d6090c44181e70c46139c43f84b10a361fc43f986258ab20b3a311c81d007a06e443e856910c6209407580c90dd617860f484ab110117562b785610b5215a4436803d0312218c2ea807d00fe2074075882501921b9c2148851037205e40f484cf0dca155415186ec8bab15bc2b085a90baa15a40e945d590da00f40c484490896220426581b910a2053c12b841702e915be2de856f007a0624431807d00fe207441285838192082a2b7c4590b7a00f429681610ad20624431820d041628ac06281ef01362094064881c88b315a422c452d8ad2160c201816f0072174c0f781eb10ea15bc51584490a59174e40e8a6910c6209407580c90dc515be01e858303722144436818910c60b142b745838ad221b401e8a6910c621f40e281e503d221d444082c509561fac3f6855d099d15e616588848ad3218c43682c703ae00f40c4856903de079c0f58a2b10a221d42b7c20d14c610a22b4c86310da0b1c0ea881d007a05740eb818914d2209407580c90cc6082c2de85610b5205a442881b903d228ac26586f282d310a4023887502d205da296c00d03a5149631f85d284bb053c0ba817704ba011c43a81eb104905a620b816889cf01f422cc44903a510a60a7825702ea05cc20b8047110207bc41243d1882612ac21443238a3211dc44284a1098213144408a4510f90c760f2885085e30de443d828785be0c9c178428586460c741d5416983da220206dc3a5066100f601e886c80ef14941d0852c807b1b7c4418077103a0a1401e83cf07a20fdc43d8a4b081e075c42c8071039a16d42b0857301b6010640e807110c600940418281018a032443a8287110900f64318a690dbe220c0b4803d1056010443d837908b221f4282888489c3107c21c4459835a1f940b287dc82d30a1420486e902da075c42c8a5300ee207414286e903ae21640388151110a218c4158025050221d40b481cd0b6a15842b98083018a0324143c83b104a04dc165814482d301dc40e882b004a01c436f888302d2221428c8285081229a41eb843b0882220426084750622022c2bb85670c7629742714169850a102403b881d10c60b1c36f888314d205a414386e902da075c1208859105605440388025052617442e985d50ac2159c2b485b50c7615e40e6808b07ae0c44272837910f60c5e16f82f0850f218c16386df110629a4020803d10f620ac1bc845882d30a1420486df10d60a1c3748169007a092a143c28503ae0cca142c28700820b7c43182c70dbe220c43f851b050a1b8418b831105e1116614984e70ba50c5e43182c70dbe220c43f851b07e629a414985d30baa159c2b4863b0c4a115c1eb84e0850f218c16386df110621fc28d82850dc20fcc03b881d10f60c5c14385690c4a116425084b1145621f41bbc41d08710a1e43d8077103a21fc36f888307e6218c163851b050a1b845348287105600f40b6824110d6134c31e84e085d318b431e4287862e00a416d851b07e60de414982e90bc2174a142c0771496295203bc863058e1b7c44180390dd207540ed885910fe146c370816d00ee036e529882a80ef218c16380390dd2076c36f888310fe146c37083f303aa216421f81510102204c408862306f20ddc43d82df05e20c4422b861f0c4215842b185b50b7e07341408285050e01dc03a8875073a2094300856f0b06036c10881f71455188e43182c700721ba40ed86df110621fc28d83f303aa216421f8a690c72064c42887db08a6188c273c5670c76139a3edca2b050207cc43a46398dbe220c43f851b07e610fc0a8803914d2218c27386370c7218ec2b085630ace16d42df8623039a082c22b806d018a0c4404e46f188a6083453886208dc321fc53488630806059c43e84b1035a1f9c3f186e10fd11ba643182c70dbe220c0b58403081221f443f84b1035a146c3ef87db0fc21b862ad84d08dbf29bc37481d5103a075c43f840d14d2218c36f840f02da21ec197800f062e2934435827f10ea07ac41280eb01921bc236fc81d10c6090c436886b058e09fc43a81eb03ca209407588510192064c12a86df05521b822bac57514e319142df46e994de1034525816902d6090c006803910d6207443d886304fe074c43a844903d621fc19786e894df2164206828310d6090c526800f02d929b6440862783ee20922b5c56b0c4d29ae32185a8881f0104207816c8dd30c5c3744a6994c221ac115886c94cf159c2d64a6194c220ac07b8229149a220c11b886c94cb0834531c5a90c8616f230ec20d0b82159c30e842894c308d44364a5f8c8a16da52ec37910f6296e16f8041081e0bba52cc14f02e9295640e8a5510f5295e32185b494ab21fc19783170eb10cce1418858865f0ccc1cf832e8af7181c2bd4a5384822946141886a949f15dc2f0c63f0bc1293626b822494970104207816a949318fc2d04a478442088c00783dd02dd291620984288dd3207441280eb01921ba2521c151008e05da520c6510b21179e31985e6947f11b40a08123003d28f63058a3b8c9617da1c2c38b070a14ca51cc30f065528de26c8224946b04642c886510b1128ce1e1811f0a1a04b4518c53308df1664309865888db04840a0445f88be11b41f4446188c211bc1f44a2f877a0eb41e44a2d822204aa515c88110fe129c4314a29877a0dcc1e54a27829a0562512c0370139) (ReplayFast.packedGroup 6 0x218c0cf886c807b094c42c84e710c600f4020886d058e010c0ae81b910fa094c42c8189013620740ed887f087e12c41f586f10a36220c199886b04ca02b626b82228137218c01e804110da0b1c0dc887d04a621640c48071015a16d42b085bd041a12ac04d40ad8082094c42c8151039a110404dc1f31101010e01e8041037221f402184131102026c0568874808700f402081b910fa21b40c48863058e010c22c824311060fb404d8875015a2204255861c815b07cc020409b84a60a0442c404384a62164528886310da0b1c129885909ce29a404d404184a62164528803d031221b4428804110ea095c5348863058a094c42c815102de05d412a85a8808321b443182c7008605bc129885110b200f40c48a690136090c441804110fe10fc28d845704b5026e0e587ea808300f40e284030082107422184bf008611dc05684790772026c2ac8526815b0e9429f849f03ee0d1a04dc043007a071402084bf0806110c23c8477077229a4129841d02de214442c81890fd61abc1f481f704361364412852700ea011c521853d0b5a0af424f8567024e0cd42bf80ac8083010c0b7803d10da0bc4129885110b20624534886311021104061825b0ac215cc2de820b018a0c743f58161048220ac04d804084b705442d485b502ee096600281cc83970aa452340c3858e218a021c16f10da094c428885902a200f40c4886303962204220825902ea05dc521825b000a010c0e685b50b6e15842b185bd0c560b1c412825310b22204220803d02ba0a54178818914d2218c10580c5110a20ec09b82cb01861f4c19a8a33090909661298859110211040a8803d0312218c2d485ab0ac2158c2de85b7039a01c440e81db14560886163820c839700f40ae816f10da094c428885902a206245348863039609440ba85ab0ac616dc0fb882500ea073421f887f03b6207407582c701920aa437741cb84a6216413e822103960962110c03d02ba094c42c815104fa088407b882b10da062443181cd087e21fc0ed881d004a0b1c1f9820b0aea020a1f9c8630192189a13ec03d02de094c4288859031216dc2b185ab1486189a0b7c86d10c60b1c0b7425984a621640a883f282df21b4428827d04ae21d412c803d02de057420b88810832106c5348813102220ec442853d05961fe429b84118caa0c8e2b685fd071909f642884171102094c42c8323007a214420b888107a6094c42c8151031207342db85630b5605cc023882503ee21d4129885902a200f40c483d3039a16d42b085cd10da29a443182c504f90f5e22681e082df214420b888107a600f4436825310b205440c48a6910c605bc01c8161103a174c03881f7039a21d42da82c504ae09520b7c851082e22041e9825310b205440b781cd06470a0403a862710e905be431886d058e05bc01e818914d216d412ac5610b9a09f20b7c03d038a100c0b78851082e220420883d310da094c42c815114d2218c12a825710d6090c44182c70646007410e83e9088621fc28d83d7039a16d422bc5610ba20a4a1ebc8751102094c1eb88588647094c43683cd07a6214420b888104ae21d442c8151064615842da83f3839a0f5e03a8626864721b401e81c5080605bc428825510d6090c44182510ba218642b742f187ae0f54199886b07e60034428803d0312218c43681c5080605bc12082431056220c16385690b6a15842de86190c3e18dc10580c50af20f5c1e68417110214b441280c9103a028418882f110fe146c22b42f1807a0624534844305e20c8c272456f90c60b1c01e818914d20a4c28d822710fe0f94191452d84a614b442c43d7866621ac00683f3007a0714201816f04a606242b485b50ac215cc120882b07ae21442b788588af300341f9803d038a100c0b785690b6a15842b9833310d6090441583d704a6214442c818907a615be521882500f201022b4c3d700da094c428885902a200f40c481cd05020f4c2208875148629b21ebc33310d60fcc036800d04a621640a8803d031229a42d485ab0ac2158c2b986190c6e16dc0e683cf07ae10ec21f887f081205bc12082431056220c191804105e213921f9c3f308b321ac199c25306650fce036825310a221640a8803d031211641f9887f03c210fc03c81cd104a16e45338a4287e7116401e815d00da0064129885110b205440c481db103a15a41f981748ad300f4129885902a2062443185a90b5615842b185bd0b6e0734140844110ea22040fb886d104a0b1c2c1445980da094c428885902a200f40c4886307a6105c0e688810b6a158443685bd058e082c22c887f03b6207406488250a5b07dc273c28110e9116601e818904a621640a8806d07a6073442885b70ac616ac0ae8019089a078403c8825008e05cc1f9c25104410c762bc883a84a7218c43682c704a621d418e825310ea14b42b4886d007a0624431845904aa21ac121888309ce074c0f6843b089221fc51583f30a361bc2273c86d029e00f40c4886300fa01fc40e88250192082c531816888b3094c43a856910c6116403e807f103a03ac41280c90dce0aa43724459829e094c43a886d007a062443181ed03d620940b485a90ac216f410684591455094e436803d031215bc2b085a904a610a442842538baa094c2b4803d09ce00f40dc887d0bc2218a273c1790fdd094e01e81b910fa175414a852d0ad2)) (q (ReplayFast.packedGroup 6 0x1abe15c854888b3143c22c4621823e18822e6c4dd0b99198e01d82ee8b6f00c42db4605856a1812328c45f0a55193e10d84da8ba30e5c298431d94820ccc18e85d08c970adc2a1464580620192321c2f3067d190605b83488bf312541a4437b947a0dea2f4c3cd07910c66171837d063217a42fc463f8a1214ca319c44f097118b615d85b88c530bcc1a146218a1a0a842d4461787320cfa309c3f1144d181e1e38a3d06fd18160bc826c8c072904300c6090399159e185833c84cf05e413342f580de0bd40048576878b09dc1e244e5833e253a22dc1a712550f2e26e844d0a3d0b9e215845a84bb0ef427241d98aa2076210bc3ad04b905ce1de856681870fec061412d878604b20a7c14f02e507361de83ca82a7054c10b4177829e05da0a8c15103990b6e16d82e682af05340ab415b829a056a19fc3bf067d0dfe1ba837e86f70dd41bd4533878214ca098c3c3026104a61e18128825f0f0c0974535878214d2298c3c10a6114e61e0853886870efc1a1433d877e0cf21a0c3bf068105560a68154871b184c1c640098c7e00222cfc6450b3d17ae32286208bd318cc2f545b38c8216ca2b2c64b0ac9178e32585e88baf19442f145cf8ca2173a17bc5d705ed160630385808ae3181c2b845878c5a161a1ecc64307b117fe32186288afb190c2be43d98c2e0f621cec6050739178e300839c8acb180c1ce438d8bfe0e3217bc5e305ed00262b280088b5b143408f85ac8aeb0ef42ba4649822204ae1e1812a878f0ef41e3425582a20952175c2df05d50bbe16f82ee85db0b7c176407b80f6289231ec09b10d516e628785b88b170ab42c5448b8a2e145424581d90852141a31dc2b502810f1608783bd023213a41e24639861e0cc231bc02f00c518c621383048c57100c21c43c9877a0f22313c3c3021a04aa311c3550bb905660ac82c88a27144c28883e88bcb19042f245d38aae174c283461d89d2046a308c54d0a1e0c922a2c50f057615122fec6510782193c29945c38c7e170a2fdc6510c9e17b22fbc5570be3143c20c45ed8a1a0f0415184fd0a65178627885068bbf0ae42a14095812a007a1bec37506f905861e181608bbb0bcc182427384e60814164430185c60c0229bc3c30a6d175608681168ba712fc03b45d187860a9c51645cd86ea03ec1bf45cb8c2617ea2c2c5df0b09171e32885ec8a8b153424985448b8b18cc31845b98a96150a2dbc033049d16d628685ad854a16a61e085a88b57156c1674579877a0ec4284857884b7043412d45a9946204aa2c5c54f0b1505860958161059116862ad82d68b370dd4171837a8b3319442e2459180f2007a1e7c3cf05910c761cd831c8b1f177c2ee458d8c6617c22c5c50f0a85160e02b81188af314cc1e683c88aeb0db41e2456f80ae010222dc43108b60fa22b6c389022915a614a82cc8a47015c08a445b88b6144c291456786de0f1a2b1c0b3029515861d183a90a5514de1e4810d0c2a04ac296c5df0b35149e32085c68a4b045c274c60d09cf19042c644e58bb2176c32886130b2218440958395079105660ac864e87db0fb42c844878a2e14541f4448592960b1c49644798c261842162c10d058911de15d806b8926151a034c069001601aa22cc2bb0a85076621881d888af125c24d83e8885313ac27983e88833124c2a044138aa213a4277850f0a820fe6243848b07d10fce138825e84b30f0412c43ed8ca2182212cc3c90c1219442c8864f04b1096e1ba825a87a7177c2e543cf8c22184c2ed43cd8c120cce328864e864b0ee4233852886430f0427e829f0a650c761e084fd054e14ca178c64b0c910b161e18299023e04aa12ec37506fe28f4517425b86fe045c2fb864b0b150966095838b0a65076621583e90a2e121c2a0417589d213bc1f441698c2616620b0c59102b319442ec40c3805a0562050c1d107d1027e309858e8083010443a809b04fe21aa020c09f007a0104424409f813621ac01e8849029a028442881e503e607c442c8881104a09542dc863f0b42027a050c09b10d600f4424822d0142216401e884902c205bc2ce88250c8607dc06140a1813621ac0f68881082e09742d486430b3a026c435803d1092027e1168160813700f4424814d10da218c0cf809f0b3a190c2d480a110a205d443a809b10b207ac0b48824813705d443a80a110a2298404f859d0c8621b401e884910c6067c04d816f14d905d60508851013e167432185b50b5221b401e884910c6067c0a68257085205d40b9885907a60962050c0a110ea027c2ce86430b6a00f4424814d03ca07cc0f8825b10b102864368863058a298401e8849033e0534140885903ce07a441281d9103a01f443f8a2b07ea0834050815683b321b401e884910c6067c178407d889201f40ec81d285e3032404f82cb84160286538859e813f21b401e884910c6067c1198160801b027c00680a084fb14942d0425b9102209412ac44104b5058601e8849029a05820b7c047029a05bc0bb83cd07a6055c12a825a82df05342d485ab0c8619142ce85b702ae0f3c12d416182ae05840aa83f5110605bc43f424581ee0914526425b80ea073212aca570b39094e535859c83970c8419483aa838b0c941d5416f880a00f44248021005a009c43d8287103905860a683f90476055a061c8810137105c220825a808701bc06480828083) (ReplayFast.packedGroup 6 0xdf61d9837c88170a5c14d87d6841f065c10742db834e0b6a17bc3ad0c0d0b7616e82f6829b102c17740c3829a030a1bfc101075a0dfc2fa8a410c4d0e5e23f83970a6912162ba836d0c1e171425e433d8a1a0cf2160c48505820b0c4954ab7856216e255ac559142b13c403b4a138aba0b5a3eec4fd14e91aee17080b7068d067650989db094e28520ccc19d03310e2e1528533071604aa35bc2a50fb91ad608586b506a20d8435b46b58d760d5435a410b85be0b840854ab382021a4a245c48b02552ac60ae81c6955f15442a0463386d618ca377c42f0ddd2ab61e685ec87370e4c1cd85369557157416742878076101c1434aa9891e12241f44aa7809e018a12ec25d0591298601c8a609537009c54d4aa5823e189a0b5c403037a00cc0b54a9783762a5a551c05d0ae21692550c78305461f1254fc30b0a120cf254ec02700de2a6e412815a9533013c02681fc85eb073c17a47d985421f6254bc41f152b013c0c346638cc60842310c4fd0c412a4e255820c94df05e40bd8a6f07ce007a548c17d038120964128082950b0eb412c4045808a2a12547c25714b101d603a8150951b11040a84a8b818a0272544c04715092a1e027801e950b105c0bb4a8388c60fa2540c047082a05da527c3af04b12176278852a85b7068c0d4885c810b00a416d8a4f010929560138a26841f011c20a820f14c605da070c02f01c2295253fc44308e91236246834494fb11f41a64a7b86aa0f1a53cc389078e0fb40954a778556050c09f433d86b611fc3f28531070e0f1c376833c8fcb1f9432c4a7586da1662429c03508020c5a0ccc853133225f40cc884a90a729d40c681a510a529d6437818f135d213e2e2860e9087101c2058076833b06740d18197035e210a0cec19d03520644427419d833a2112539c00f013929c61278a6f81ee089a536c00b002a0412530c40902d506760ce8976821300dc084439187220f1a52fc3af078d29761d78367078d295603c809c863b0c741e44a5387620f1a1cbc397067929460a08a4b874e0d1a057c0af0162007a524c06100be007a523c35b0b3125260a18948948b24a4141891886570e941954649836a1922129c3f1144e094c0bb457989fa15e2521c121027503e609080f8947b0ee42398528947304841d54a33805e0272518c351145b0c2c1a048f1845a23c2515c10f021a1c924a4c2af016604fa441c2b10a8d0b4e15882d28a2f145c2a44825949215da12dc3ad04b51fbe23481de8e3b0e4c1e44293875a0dfa13ec27d05251a1e343871c8fd713f42ccc599078d1a1e11886868fc3043c08b471d8e3a25223a8c4e907910df6171837c8e3b08b448546878476240a1e9c3d30cb5198e52f85be8bfb221c40f80d31171174e1b983c68b6b119c51c45998bfa1822245c3ed0d05046e02a811a82170ee4233832a820f042c007810688271bac38e439d8a86122c2a3433789fa16d2191c07f003d0c1e15985b884bf03041a6408b81161d54183876104be0c8c39082ab0b550c8e12f858b0eca1c143ae875f0a1a156c3ab83bd075a0dd408f86df0b2629042b2860906121a0c1b087590772119c3f0832b066210c4331425f8ebe1d743828753021e0eb434384130eca13f419187ef05460cdc12f8750866f156c27880770a0e119c21b87590e720da4412432389fa043c1de83ad06ea047c15086eb0b2a29040b4852d0c121964341850d06460e7429c8337061211f41a2875a8827156c28784130ba615021fcc2a90b550c7618e860884bf04041388215022e097c2cc8588860f022c3aa87050ec21d743af830707f21d943af8a2f0c1229042ae87eb0e4221b615582ce8fd71b7c38243f98ec20ab42aa854709221d6c34385430a2a0fe43b1875d03b21d5c283835509e61fac34143078ec61d7c3ae8753060e1d9440ec4fd054615e2183c5550ea60c1c23b8720860f142c1de83ad06ea047c37585931482159430483090d061d5c1aa83070eb51a162ae87f281bb18542c280dc8d070eb41e3430789220d120dac3ed145d022e3af87550e0a1d743ab86830d0a0eb4517836d0c12182c3068615148228ec2d985e509ce161440e88130eca1b7c3f7872100ae0aac136817102f21ce42138207036a0c1c2b680df004e0b8c1bf80fd0115204e2a98812903b28bc30483330ea621b40628147103a21fe2a982b3059d21f6158849d0a8d21ee52086ea90db1d4c52086eb0fdd0bd60c1801e8117015c213820701160c1406e82f501bd21ae243854090a30a84424c11f0c1229043244259823e0a94286825882c7058c0e0482b8562150a045c20700aa037406f806f01150e6605283990681209602a83c50ea520762f6876490270ab41674811855a121c2a146df823e1b7a3f9c2a9059d1fc615087528fdf1b1c0a187208fdb06844e747eb8c161d4426fca3b09bd1fa62038316870714b41c181288c43044431045d78a16175a208c4fd08211f9e23c83c88fcb11e41e347e38616175a3f0c46709a11f7e1d383308fbb029409647db85e6159a379c4370a0d02f605c80bd003d17e618785f88de3152c28785408c7f13f431f46ef886a0fa2376c58d0c1d1bae150811f0c910e661cc81288dd3126c24b81748dcf013c0e046e5857204ea371c3a50a551b8623e85308dbf0a94313456d860e0c141bc856c89bf0ed408084df06fd))) (q (q (ReplayFast.packedGroup 6 0x23e416c828d0c5a19ea16cc28d11f20b6433d42e5875a2d2216cc8f90d220b7c16c865d0cfa19dc286829b075a1ae434187eb0b32182433784fb09f20ccc50685350cf212043398557056a27fc17182e50cea0f64233861f08a2282a35cc69106b619e435ac69106aa1ad435c48f9968223e43484411821e10442f64a0d8a1a11fc29a48f996860a3433f869d16921a7c14d88f9168a196247cc011003a0b7c082850d0036005c29a85ed08fe1f5c34d82b50aae27fc47c8ab306f21a242788a0c96832d0433f8b4396862d26008801d0036005c55c4b43858a29043048b42968f0ae42dc4b4588f22d0e517869896830a345a044778aa211da5a0c62d0d392cfe1558268933706f44cd42d18aa60acc1684b3d803a0f9c113801109e204141254acb855e0b52414c143164116060a18afa881b016c414408788ca2b2a000c57b0b02021c00080a6848710341214b3b955a28a240bc0c9102d05be0c5816e96730a542bc4b37833e26aa59ac7650ebe2c843a985ed0cb211e4517875c966711fc2b343d385460f4a598c43709a10f4e27e83d30bd917e606085f8965f06344e4451189da14421e9c3d307e7043c10a83f2965b2534119890695f3154457c4b2b851a1d8a2dac3b90b690b560a182d4965301e451249af855a09b24d2c9af03462692209c2c5082528d651a86de825f043c0974b2782861b92592c0bd147d283e44082fd141d2c8e37283a90d5d2c8605984bc963f143429a45118a22193a50fc143059902fe05f8a1e827b0ea409e409d88fa0d2a009c013013926e64f182c713f11ba637486f089bf047c29b444189be182a0a8c4170882054242cc9b905fa216223ac3fd08e9131e0ec84c6963b0aec0608549074a0d32573c0bd03d6290a30ec61d0791224e44980c7106129de05a8a7690fb21f411e8ae6931f08ec4c74633846208aa317c47f06be1424319862f0acf171c1998567070e14c258dc2a90c492bee2ac82d6955f11a450ac55714292a3e0ae86ef038129e605184bc83b3076428a8aae923f07dc26745bb839a0e2c30445b18276158c0a04075887e01d22c3c27f0506247a1fbc46b065d05ae0eb816a847f032c4494103847e0fdc0ad83790b46161c08141778b6216ec0a8c177000a0542537c54914ab0ea40a047e184ea1f824f8c29b0a6927a6090813889cb03040a584bc831f063c0d089aa824b03d4092445b875a0ebc3d643d588b613920a9c3d502a5266e019816d880605b24c9c99313d212a44f14993895a12ac50b438987120c121a0c193151d08ae1158993046627c2115c22b045a266a041c5c706660d02012c025010523d60d18a5491c7013c0db80668c6b26044cc819712f113964808905035a242222dc45b0346139222dc45b1265180627e82608ba318d423c81cc86870efc1d787e286830d0c1a083870ba10e461ae83910c0121f647a823b11c51ade287854b093a1502301c55310f90e462e38a41072104b61ae812d0c122bea27bc60315490b9e2ab82e6873b03dc537433f8aa20e72052c2a5023e02941ae86b714f20cfa121c24309ae13da370c3870dc20d321c5c11f06662904286838a8c2f044430b4afb86ba0732577c36f0399149629281cc95db124c5574a318a6a11f458c4485884e12122d4c88f01a623222c4c49d16310e6e2c484e7148218341cd412f80aa04ba1cdc3c9072a189a18ec10d054e13f418e839b072a16a230bc4fd0b510f1602d83c4825f09dc08c412d8b8e2904052812f025a0e2430b449b8a1e2bec576849b15dd1ff60518a308ff71fec1ad87fc963302dc1cc4b1788e614aa2cbc2030e710e661878348817f146c50d40bb817602fa1c8c0a507320e241a1433f8b2e29042c6860907220cfa12dc10104b52c562878afa84c7084c1314b1388fe1e4256fc473012e2b7a588cb0912a92c3e1fa8156829b00fc0a64b0d85161dd2585c36d03992c2616389388fcf1f9c2ed484f8772025c23986388977213c25d4b0782ca0772022c1950089179e2f3860e960b01440c34b03854214de1d88536960318843c44161853a04440b047db869e1f6a57fc179056e09b257ec3b10791299e2498afa921b127457d4841927221040d0890c8be713d427683e88aef299c2bb45ef81f6093a1c1c5ef0be60e0c2b242dd82ee0b742d84afb856e152257cc2b700d52bde0bc81be95eb12542654af38aca164a0bfc15d02fd2bc61858aba95df14ac3278460957f05e455f4aed89ea13b422b4aeb80b60462574c03915a92b9e11c899a95cb015c4204ae382ba093a538ca7104912b8607b822482ff017c0bf81be816302c40bd81fc95a705740ee454f8a9e2b4a56fc15d03c52b76204816c95b7112423a41f982f207e256cc3dd07ca11d22ebc3c30bad2b5e1a88a5e95ab10340b64ad38a1e14a2568c4950c812b3e08c82ff129902fe05f801e8dcf1b9c0e34acd82ca078a565c45d07d11b9e37380648aab1554158806a95930aa416642f584020bd40ff4ac7855a1554035437b86c20b8c1bd83c694ff101428bca7f0a2e11d237cc3610df12b161d783c89587081439c4ac192960a0448e442d885a10cc2434abf82ba06fa55ec08f0126007a205c29908152aee1ba83b30ac92ae6349801e8faf1a2c00f45d7823e175a351c24f048e135c11346078d46007a2fac29b052e1e2a25ec2b5027d) (ReplayFast.packedGroup 6 0x1c4c1f9872f0556157416a87a10daa2bbc02b860d0bca17e430287b50e8e01a43118869035a21c21f9c3f3158e1f121f9c11f054a14da1d2c09f0f861e0c1d282b38d2615741f982b30d690fce3c187c5154215e21d2c713013e1f0c0b9872e813f1c4c1fc83a5060e1f143c18aa109fa043c2ad86d508ce2ad43b8827107e6172404f85830f410e961fc872f0f06188455b87c4865b0e841d2832c8ff7025c1dc8473109e10d43fd83a510b90b9e1dc810b0a2213c4173454f877211cc2a7487d831a18d2422c09915990d361a6809a9057026458342e78aae0b9c283408386b6020a04ac46303a20782048c0b301d6024404a481f855e2aaa1c9c29f04ea0e4a308c31d0c221f123f3c32104ea056408786550cb2139c23c811901b207321c9c15905920e4c3f340a58752029235ac33f0d690566190827502b120261528a0c8c0f016c30347f78aae05b63448768807300e40b647ef86c207320bac17500ed1fb622d83c88b43125405a834a8ab71fb440487ef08d20784049855b00ee16843fb80e3099a1fac40f8ad5091217ca40fc7ed0ab611a459847eb85c21faa408c7e503f51fb62ad82bf01160b5a0c6c8110fda2a5c0c689cf031626c20c6c18d166d20464ce898d0356064c4268a9712fd202e3f6899d131a06ac42647ed8fda21c40cf88688fdb06943f6434585c20d1404d48098b4220242cdc2bf01150ece1d9859a9013156c23482cf03da13323fbc4d1083a13323f5c34701351f9624a809b15511f5e1df8af0891b0e9424685128d7f1afc00f426f843e09ba35fc21f09b51af605e813e8d77036406685a887db0dcc1f640dd86e6037451443f787ee09b200cc01914e508de35d823b046e241235dc9530466242a30fc3b9162d161e30f85870502246a35cc6ab0e991ad600a85428d6711cc19746b18d6206940d589888d6327240d089988d571c7c355873c8d5b154c00a882a8d571d240b987028d5302d407645298a1e152c29446a7853e1faa352c47915f91a8625284ad1269056e083815b04911a4634880d101b2207a348c831019e22e22a3c9311076034c44b453b87e206a4513443587720cc2206c51508ae151a158c27d15c208aa149c28f0e0d096e1aa83c4802b005434884fb0ed10056147801482e7047c58140158d420ac428787190d3a1a443cc853b0aa6151c13681070f861e9c3e48421020220441348a37002a003c0b984dd0a0e10d43a6806704f210320b9c3ad0202143c1d482931476182c12d8735164e05cc36d425b84b609e457f874c8d43143c38c853b0a2a088c3c48271042a041c3e1810111dd0ac6287869105621e6229dc6910a1e1fdc35084810a760b3a350c50f0d220ac43fb46918a1e1a361458689851a1dda33ec0b30281085e11b8235042d19ee3a6828d0e7d19e63a98765054e1c8233bc197150115de0cb8577150104de09b81488ceb06b45494673851a1f32319c36f06e6202a1b5c63306d60d9c37b46338dea0dcc404422b8c6608aa13ec87d046a08cc11b88e882b703dc082410384fa056a015c02b020519c601988e28cdf1aec04d466d83b62982335c00b0dcd0c661d983188ba724e44aa8193122d0586104816105920e542ed84790ba5199e2308665830a09b2330c3f5144d18d633286610c6a064c0cd89888ccb19944d2819f034e26a2332c97912ee06b44be466183160644597465d841a298c52c463d893a2c722eec1ad034e21122d5c053084a17722b3c7db0b8e16aa1e3c3af0ace18241e34627875e2a7a1f6c3ed14a5181e21385dc87ef2c8c0fa813e86f70aec4af4337812e0fda172c2b914dd0b6615c8a550bbd026e16c868d09f6026a052c1f50281026e04d82e50c0e029434883370d320d7434f81cd0c120e2c1bd869d0ab221b459e437b8d561a9c350833d88e62ad204dc6990d3e0ec412c867f0cd21a641d88691066e1a7c1ae8011003a006c00b848b0fae1a64348833706ba181c0628011002e0aac13480650d1e015c04d40a58d321a4419b835d075e0b6419e8671078e1824199869f014a1a940628011002e17b435882b504d2181410980630d5a015431e433d8d321a4434f83af06160cf434d8691066e1a641ae80c50022005c2ae837b0de6018c313866d0ce60164442437b866e031434886990aba004400b84dd00ca0dec313c35d110a015c347437b875e19dc1bd86728c3f161c49e42e58d321a7c3348691066e0b64172868d003a0f9c112868906ba0294008801d0036005c559867f0c3e043c59f87d68c3f0f1c30684e70a461a3a19bc3370d3e13ec303c2d90d190cde16c83370d1916ae3048ad6866f16ac19b865f0c0e287c33f46078022007400d8017055e0aa430345ab8c3e0cdc286869109fa0a8c3138661055e0b94523869b0af216ac3334627854613f4286869105ca291c34d855d159619fa30fc3370cca252435443378cd2047c086861f066e1acc152811f0a6e189c520852d0c12196c3488a0d145e073435a86bc8c3f19a436f852d0cb61a4417287f3054a157412c8a0d0d7d14e615782cc89f7154c15882ce89f3154c441422b8456263c11b822a89171f942f644818aa6151a172c2e50d310b4e2a982d288a311fc15184fd0a710b6616c869887b30a6c50642d9851a23e416c866b023e0a6433d86b90b7619dc33e848b0b72044415b866e85b3)) (q (ReplayFast.packedGroup 6 0x1b023dac7c90c2f0a3c3b9418f8f6a204441681af1211062e0c58817031e185a0c5c817109a062c42a481790d2063c4c648158f661f3c22787d090271f4439a8719063a1e22408c7b50346068441e40a183c607840b380a0897712ec1e447e7840e29f43f34809840e1f9a2c8c08702ce05943f283e90256074440881e103061642400c1d108510f2e12783cb03bd19461dc86508ff7051c50947ed94060a044df47e78aea0db421384ba8d7f128c4ef4217842e23da06ec055040e03722f0c21b04d1092e127824b02ca086405e812a884707a40f382e4864b0314211419586a62cca022c1950089042e085832486d70a7c3f342f5818a0daa12fc5590bc102360db808c8123097c048412b85c20bd2085c10b02550006037800087cf0f9c35f40bd8182026c05e47df82ca093c01b81dc8bd317a42f6431f88d6025c18f46d390fa2a5440546a58aba1bca29fc6a50c99106606086d2874b0964399406b8aa21f7c21b841909e601ac29f83a48fc7016c1b684270ad9193e275864e8fbf1544379456586ea0ed42b247d9835a064c48a47d78e521bac3be474188461d043eac0590e191f16302873a884701543a043a5874a108a3d6c0c901ae2362205c40b0f591e0e3c187968a770ed429d426b950e09aa349c11f0d2510461e084108f7f0a3c36447b5906224cc0d489008f5b1eb43ec88008f5b0a943d646bd94861af21efc3df0dbd1eb615187d48e2311fc38847938c0a1d2a29dc3b70f5911ee06880d71029035606a88888047008c0d482ff154614ea22fc2af028d0f161d783c4881310240ed847a801b118422f800c88ab039c51943138626115237ec3a101b50c7e1d187de838b0c7c0e2436b86e20daa111ca7104451be638d80570f511bd610d826a811b00cc55340898112000c0464423884621aa0a8ca5702a1011653280448c67008c412853a862b0c54315c3690c650176002805c810b01bc065808487df10740de862a862b1bd41b386f8810b0be418a83ef01091bd637e836d0de90b8e36782e30da91d06362870300ae1d023c1cb130f3517d62fa879b05461dea397c71507a61dca37dc3630df51c4e310871a8d671f2c35987308dcb0a64152879a8d6b2c6c3c246b38c421e12354c11f15e51a4e28687d70ca6202230bc19512fd16c604b80ec854f0a9c30b42b388fe0aca090c1210b61020e23f8082878f0d441e343458aa20d1233ec0970d6514ee011853a8c870ad433e463187e223d2263c0690f250d161a284c68bfb17f444980cd102d184600a8a6688df0aec20643df88de20221dfc631077d0d36185861084bf0f7c1f3825e85c30b841a6440d881a150a318c3810a6518461a7864282c71f940f981628c0f08144e945fb88521bca0acc29f02b115be1b8856e8b9b01542e4c27b02310f161b083c4815f026c05743bf877e1f8a2ccc59904910c061b0830084bf1f94170825f0135119e2338a148b6b0ad4134826d0432060c59245998b9a091a1ccc0c10731160e15a85b0830306040e0454591f623f425688ec8a6f11c454144bd857209b224dc2bb0401123615d81fe8073077c01c81e0890300545764457893a026c22b44338bbe0ea437243f785760fda1fcc0b507310fce27984eb08ae152410083a582fa121a1c9c3570c0d0cc6232843309a10b561d3834885670d4c51640139152224406888b28017002c00941618962259208dc279023501a63df80690f5a0ebc0b087c305660c1c3e2850d16361e0c55084fd0b32160419842b382c21f0c3df80690f5a0ebc39787ed04b218243e28a4105a905863df80690f5a0e4c0b0878305661f0452e887f0c1217ec3e2416187261c4c3df80a50f8a0e942ae8160874b0aac3df80690f5a1f041b3844f14ba189c30787b50b8a29dc36a860501821d1c0a08207074e29f425c43938f7e1c4c03487ad075e1cbc12c81730f8a204c3c1433186d21b5216ac3070b161cbc3758782855b07e41338abf039e08645244261818212f20b0c3f310da1cba095c5b51086123204fc2a904d101a618887bf0f5a0ab43c180690f821c4c087809f0e5e047c150812b148218241308793051a09d41458161039a1f0c16a86d484c31c4c04f82ad0f061cbc1308173156e1f0a04fc2ad0f0601a43e083310f260a5c14682750f86027c30a858f059209cc3ae820905161d1c36a8adf0ee10cc643f8260855b0ab43c982610d260a343e1828b07721dc424d875c85ab1fec3ae42ad90260982052c2ad0aa612042ef80a5135d098638982d50f8a143403487c104c20e4c36a83731452182430686150c1e0ad419985e50b0a17143028747040e015406e80df014602040a083a3074e0e943da847f0972113419843a58dc218c43d0439384c21f1428680690f820e4c3c9829b074a14d432c8479013d0e9623e847f16321ed21c9c82905a9098616a87c50a1a01a43e08783154213f42f682610cb21e4c23c8a290daa050c2c087c3076216643ae835b012e1aa43da42d585aa1f12173c38b0c1228a216ac72f00d21f041c58609013f2c2c3d0406980d21e4c14687c3013e0b9c1458770813f1e0c38980690f260a343e1809f0e5e09842a287c484c30a343e1810f04ea0a5c286832109fa0f4c1c987e70caa1dc436a875d09ce149c56f811904c206543a3409f80d21e4c14686110f8501a604f87c3074a) (q (ReplayFast.packedGroup 6 0xec412c811a825f0c1418780b70dc1046e086837514820ec43a787cf0bae047c184812901461ea41c983470f7904561d881150e6e17a439241158762096407ec78b0542037a057c7b509f603f403440a98e02096438d4049816e02ba004c00f059a0a5416b855300d2046c564811506ea03143e587c70d2a1a5c38a87c90e621e143d783c10a1a28ac208811f0c7e1a4c329865914762aec0b4830d026201243d180a906fa00242bf4115815a045406f411b801e0b3414a82d70aa6025c08d8ac90f961c543e487310f0a28ac08f863f0cb205a409880a301d9046e166829505ae154c05680df059a0a5456481158af202f207fc2590e5903f60568293075a21ac22083c881bf1c6c26f873681bb1bac38040bd8e12137c39240a5814a0c5437b86fb0dfd003e0078559059e0abc0a38afb001d029631582f5101a0d94407409f82f2099c10d8a8e801303fc07e800881371574352843702ba13ac0b181c1099207c40be845d05c217ea02acb391555003e00786db00aa1f24052809f0aa615743e887cd05ce026a056c0690e6a2a143e840a5801e1f2436d8789014a0b5c22f82ce814b154c2ae87d116761f3204fc2d710da051a04dc6050e690236356881680f70f0c3548aa4801f015403d800f02ba10dc55581c103e6157421b84ce801f01ec02a809b0aba10dc379808d055609a45268243001e1b9a046c05500f61574379809b011a02b404f87cb0ee61e1410a82a30e2a09c415789ee813f0ec402a807b0aba1bcc26e8437011a2134284853f0a3e1134268409b8ff601ea046c55500f7015403d8605011a01ec157805501360574167809f0f0a1b5c3e5871509fa0a8c2f6810f0ca6195451d84e70a4e029427f81c100d205c41da82630b3102963c2810f049e03ec29187a2813f01ec02a82af01360234167815d0762027c57e860b0c1a0bc42f284e7014a1a2c3c3878b06e6142405e870902ba093c07d877d00ae148c1c484250cd6191455840a58762027c57e860d09ce182c178860906660574448810f0a1617b434f80a5017b137427f851f038211340be880103bd029612780fb0df2045204fc6cb0bd21b7204dc08d01361e1439787ca813702341d88810811b21fc03d4083849e03dc124407b80aa01ec0bc82a904d901ee27d807b0d660ec40418373054e1cdc245872481070e943e7407b8dae05cc365405580aa1d3404182a915560154041808d014a1d3c3a482ab0e961b141b98a530c160bc427486650a1209b43a5874907621a042f085b500f61d0c313844f0e8a147c06084dd02821f7c0f482d4811b051c16940838106207c02a86b8810701543a680550d8a1cf43a5874906e6294c304833309f617b43a7407b8a6e211202ac08d05522aac04682a905a6051c332826d02e2020c34e86db0e321f243e682071452037430680a30b66139c0a080550eee178403d844d0a6e116c24287a680ab015413c811b047206ca041c08d05520b4c0a3826d0676037c04186990dae1f1c2da8207013603040f387b7105618bc3d7409b8d3216d43e386d70bc209b43328141074e01ec29b87af0c5e1edc1a4849903d210a43ef4083811a0b4c0a3809f01be086419d850d055209b41d8808315fa182c178809b03ce02f43ef8165048a0f2a04dc3b10bc219940a083a7013616d403d844d0a6e147c31584dd0b6e010419287d48137026c34d87e70d1d01ee03d85b481070aa432f86c10db216d457e8609025e05040518083083104be57e860d09ce179430582f10cbe0ec4154866500d201ec226851f0fc61b3a03dc16503c6077c422807b03a210a412740df8c2e02341698147013e0aa413681830f7e037c051828f025e1c1a06fc3b1028211b41d48123044a29341f38069145e18542c2828f105a1c1c3ba805506e6037c0408395089a12143b5439583c600cc01e433b811a0aa427d82d3028e1c6c55587d10f962bf430785c50c2a161430582a90dba01541de869f0f9e210c1b980dd01be028c040826d028211b40c1811d074e2c94285828f0ef2059403481dd03c615940f4844d09720d2419d87bc825f03743ba408d89f60b4c0a382af011a1e1436b87cb0e2a09dc097820715561f1a097c7850546270a046c2d3028e0abc55582d3028e0abc27d812f0f161e24365878710ba1c241b98a2900aa037430a860f014616142e280df01020e54046847d03d20f5c25c408d8d961e1c38480dd014601541b983b110ba0d2c3c0847f0976272c43381a7011a262a1cac3b1040211f4404877c825f0e5436d812f0e310e5640e86dd0fa20ec43a842a787da143412c839507620a9c3c443ed8fa21e2c1f687ce825f04bc3e642d395920b4c44482cc85a71c4c16987850f121e2c1d882590a721c92389c7130e2a09dc50986d711061f1a389c2d314261c4c4488277055e24ac4a582a31085224636087190e361c5c1b988558762122a389c71304ee24ac421831d10a91c4e389870091130abc35c4883840e24aa43ec19b121d0fb61f686ea90e3115c2a443d387a60ec412c884c90d71de412c872290d30ebc3d844e9851e1cea097c12f09d228a21e9c7370e460f4c392485d8d96081c3c348558d86081c399484d851e1de2421c6dd040e1f3a416c6c9040e1dd240bc7d10f121ddc1e9871890230a3c3b385e90ef11d4638d8751025d05ce36d86c302e6) (ReplayFast.packedGroup 6 0x59403d41d583aa01ea04cc09900f5075e0eb807a83a3074403d41cf839e01ea0aec15d00f50abe22e807a855b11ac03d41e383c601ea155c47100f50aa6232807a82cf059c03d41dd83ba01ea047c08f00f5024e049807a854f187c03d42a388e601ea149c333077d025e04b807a8023004403d415180121e5a050ca6b02a1004600880a08177004405d42898022194213cc0110b2101ae008806a84d70044135427780221af2006c011001909c600885fa84cf0044237426380222c9212fc0110a6d091600885b4848700441f9422580220ab20bac01102e9085e008840c842b004433340878022021a109c0110be507e60088ae683b300440ec41e180222a3a0efc0110859074e0088abc8393004437741b380220cfa0cec0110dd105ce008851282e3004421441698022121a0b1c011147d051e0088460828700441f4401f8022007a098c401020904b64e6823b130104a603b812388d201ea08dc1df00f5045602980ea820b0e84195405780220c8a00ec54d09a10046337801080372abc03d4011802219a200bc2f910ed004600482df0022007400d80170cbe041455c814b00ca1a3c02b8ae5107214041bc883e820b004400b80650012052c3478011003a015c08288268013002403d410d83c201ea085c2bd0abe102c4af408b81f61872025c04b08360b7203dc10b00f61d5404582990e41022e03d875502160434045875f00f61d54085829505361d94059864305ca0e8c091847d0926125c3b081d3023607e42e88ac3097211342948b2a80f7022c03d8721028615a4085407b821601ec3f8410b821604a43af81150e0a04b43b184df05a21c82096c10b02521d7c03d8753060e1c8408f86490eb904a6085875f00f61d4c3b281290e420c743824129822a2cd404541158b36042e3af8755022a04a408d8761051a1d8c2ab810b0eb20d843ab41298eb60d543ab411b86da1d5a08ac7550e0a07343048a4102361d9408a8753058a1c845a38b2a822b1d5412884130229046e2dd8721039a18242e78333163e022c059847d0bda1d4c15a8643023a14341348213051207240ff408b81161d9408d87210ebe09641d6875c8117022c301849d0eaa1bc4595411b8116046c31e87648237046c3aa807b0251046e08d81298ea62ab43af86c715de1d5a08dc2bf09ca022e3ad86c70ebe046c3aa807b01161c841c8812d08fa13e433c408b82361d54157808b0599046e3ad86c70ebe0d7408d87650252182419985ed0d8e1d7c3ad835d025218542c7811b0eca03fc39087530536181439c8597059209ec382412f86660f62094c6830eb9046e3ad86c70ebe03fc08ac7210c5a2caa086c2970ea50406140891881ff0a6409640a9815202b207ecb0d0f2d037e4c989ed144612d450e40dd8e760a2c39f40bd815e276c4f284a513cd02be05784af095227aa057c6bf13b902b60ce84ad09662882054c4ab096a286204dc09b01920344455409b91a2035c445408d96321eea03dc009057e022c56440558a120f1a007c92b035e20d2004c0090d0a003c4a480550f0a01ec004873102222aac38a87a30aaa026c3e5874904ee02a202ac00f129200242ae87f309f6002400780550ab6204a02ac0090aba1fcc0048aab052a02f427d805501bd01ee03d877300f6003c056800880f7003c004855b011a01ec3bb409f86aa1daa046c09f001e00242ad828f09f61f440468829001e00242ad87190e6a047c152855d0de613741bf8068811b003c004855b051e023204fc09f0ee60024007809f015b156c14787c88153016c51a409f801e00242ae855b0d5a027c03d874d0eee1f4439a8719021a09e436f859509ce2bac3d3407b8012157404f86ad0fe601ea04fcacb001d01ee1e982928013002403d800f013e1564278833d04be160416787af084a1cc403487150f8e0a5455285930b2a28ec2f284e70f460ecc1b1837d0ada03ec02d8ae30e91027e004807b0ab201a43b987150202041c47b82710d6901ee0048b1b015201ec004800f013e0cf42c0872b0e4a0ebc2f4409f815201ec004833d04b218841d7877e80f700240078581015201ec04f40a98012003c05680a90b021cda056c009015a02a438d8625052a2a945208609158a0cf43d940ad80f6002405682950e0e2a945208609158a1de42a7876c815b16e43bc40a9956e002204fc7670e460c74383407b845200242ac8069020e003c16b8143075a0f2410b860902022904054858b01ba1c22004c00f12920024007809f0f5e1f1c38a87c90e620edc08684fb0f96142415283df0b5a1b7c3db83810a5a01ec32d83090a6a11f4320409f801213ec04f87350fa2293c3d8409f801e0ec40548afd0c16183417885e509ce0a3c435809f0e661cdc33f872b0a1617a4313844f0e4a03fc28f82a9016e0ab438f87290fc601a204fc3b101520a3c4358afd0c12027c1c582a9021a2bf430684e70bca182c178860914820ec4007869f102a1f3c285811f0a3e04a405182ad0e9e01a43f187a8813f03f4152831d0179002600780090f8e1c543e487310a1613ec3e586df054a0f7c29687b70cb628c2004c0af001e025c00484fb012a02b4007811b022a2afc15480e50fd6027a08dc3b101522bf430685e50c120ccc007806902361cdc399871f0a1a1ca402d839306da109c09780fe82372bf430685e50c12))))) (q (q (q (ReplayFast.packedGroup 6 0x78a09dc00902760a2c1a34337866e0d1e004878c833b006c01c412f8f3e1e940ce8609025e1ea41468b470f4d06763d1832b03390c9614687a6833b1a0c3d0414b8012052a06ec00906aa0d1c39e819d0e9e0a343a683250c120e2c38f82b50b06037427885e1042a1582192c3250e910d1e0ce874f0e9217b432c8479064b28bc3a3419d833a0adc1ba871f06aa1d24381835d0e960a6414584f701220d9c1a383250e8506761ba871f06aa1c0c1ae874b0e921cf414e86b909ee143c0ce86b7054e029a1bac62d068d0976088827504b90d762fb874d15f211dc355435580121cfa1a3c0090cf50d0e017803303c50cfe004879882eb002401c8557061d000e1f883d10c32186c52b859f151a000c3094039867e00e4264848f091205d419e403980120cfc21b842b007207440ba830e867f0024091830e867b0024187433b83d2046a19bc28b0036050219ac0090f1d0cc61b3836d0f390cae12587a50f720d543e3432380120c8a192c50f054e13b427a8870845f0c94472822f13210c9611c88f0846b08e411a899685ef0bdc26342c58546046a0efc1df0a9101960178064857f0ffc14841b58dae1b0436a82bf0d8606d416242bf857e052c21986cb052e0afc0a5837a86470a2c09d42db856a09da05ec0bd05b50a1614287e8851f1bb43f7417787d610fc0d6841502ee15ac147845280eb198c03a41a9804e06a2000c1490002052a0b9c173054d0c860b8821b0491005e00b887513f60bf45004017802e21cc17f89fc802f0bec00b42db90de0b6c423411783de045a118c11f0e4d08b6116899f04622642116c23b045a27ca05dc0bb0695091e1238140863f09240a043158896110c08d431180121b32110c1ad04410c3e09d828b051e1e62115c29f010603dc1158140861b0c343ce836f0da10c361b483610d9d0c26388871a860f06c42ee429f849e09f40a0416d93ee28140cd89b280d301a43fa4141801204ee048876882030a7c16485d90bb60ccc23c871d0641027e13a83ce81231dcc048809f0c12290439182c50e0d027e517877081230afc048809f0fee1dd2048c6890ee6027c3ba80910ece1dc45178609066617b42f88778813f1dcc048876702020734304833302760aec04f413b8bda1de2080c36d0ed5027e2dc868881230afc048809f0295024604f86c901221dd415a813f014603043b7835f02021de414d8a0d08fe195c2c686290ed5040615a813b075204fc0488775013e1b2410486af03de0404496409f813e1de4286829b01221dd43b980b30282182419983d90a6a02743b7414196161daa04fc141057e152c0b64091812218443bc40918ee60c243b7809f0a1a0a6c184876f061a1b2438382b5057e0734304860d0666139c29a83850a6611f41c080b30c8604843028201023a1cec0c18343060e02443b6430d8e0e0d740e686090c1a0ccc273829b0a1a0e142e687c48613168415f84e4860f014c2e442b184520ac20c0c42f03010a4626b814284f30624369426f851a1b6a11fc0870021057e12785b702b5035e04c815e819f03143a040cb83da132a04dc09b113e230c06589c6815702ac067888701ae22e2067c0d1047d02563488931117e033441d403d812a00f414880cf1041057e0af81e281ab025402080cf04f2208204ac09501a9015e137805685ab255c46e837912b90b46151832e80a301e4028801e852309e435d803c84f31aec23d427389e2093a0d7c1af035a069c4c141af932a068c4e1416982d2152206cc19f10c901563cd87990f1e1e5402a8790819f03440658818812b033c04a40d58b52036406a41a9904a289a0a0c0150bbd02f635880bd0352260206dc1ff04ca07f205ec1af0d6102ae4988897019222fa053c36706b61eaa04ac6bb0b52031c452408d8f920a343ca4001811a0504004800108fa0fe414687828003050407e800900021e54053836d0f190006059808d028202f418880950a12025c055829b0a6a196c2c78001053602340a080fd01b61e1414882730ee605743a440db81660ad4528824a8157023404a850915fa182419989f0814f02f40a080b30622025c000c0c5024e287446c88b313c603ac00083ef0b5e02ac50b4095817a050407e808d016603140938311012e036c04a80a681b708143a7815d05221de2055c6710cee26da046c0db02821f4407e80ab08fa11fc04640ab812e02cc05e80db028200243cc80fd018a049c1888095014e08143a6815d0d1a1e62053c8a913da232c044806f0ae615f405580a7066a011c24f84211355036e1dc80bd0546025c06d82dc817b002405e424b84961edc1ab87a284970db41ad879e817b05042af8a5b05a902b627881050a5502a605e80a9096202b20a0ca5b05a1045e0f6814081fb00243cb87cf0f8e0a6c07e850d060e09e42f483c90f0e1824306833309ce0e1429a867308fa1c5c278879304f6045c07d82b504950c1e1d28279875a1f0203dc27900f5092e125807a85eb0c7c03d42e78b6201ea170cad300f5097e12f807a807300e403d42df866201ea112c22500f50b7651e807a812b025403d42d7909e01ea16ac67d00f50b4e571807a842b085403d4087810e01ea168c33700f507860f0807a859f2b7c03d417f82fe01ea095c12b00f5074e0e9807a828f051c03d42cd88c601ea0edc1db00f5057e0af807a82cb) (ReplayFast.packedGroup 6 0x32058c1d7019502960ae833c80cb0ecc17b4041897e076201bc1670552046a00cc2bd03ca1bd2005c03903ba0064006811b055a002c046814b006e010454882708083037431b818e806f06d40328437025e033c1b780408033006408d81dd050e04bc01b80d901ce090a024c27b10f100de08d84bf085610dc1fe8039001a05c40ec8143064200dc11e8186806f07f40fd80b30579006600681dd0236025c04784750032115406c4019823600340ee809708ea03f449c896d096a25ca006c315006e07f400683e107ca046c04380fd03ba097c06d84470c8200640738a97152a06240538002803300dc00680ef062a00642468148806f046c00c8445062a07740708037038607c42a4403787c207740068093009202dc071811b07ca021c07e825f006e046c18683068033003418a81dd0032029405881d2814b089c07e83e107b610e418a83e507c2046c06f814705ad00de053896c8033046c0ee83e107ca051c157800d01fa006406d8447062a02941d18329006e042415e834703fe02dc05e410981fa02cc16b83490a8a029c0208a1d13f2044c18440a581b6046c2228447014a28e415e40a582360abc1f083e5028e003406d831503fe02dc059834701fa029405ec2d7014e280a01bc0e101ce07fc09c82bc80330f841f2811b03ba006407a84450396051c22383bb075500661f283150236111406d81dd006e003402481fd0032074c54c817b01ba150408480bd09fe29c200cc11b07ca0f840a38018844f0abc08d40a5812e077200cc11b055e077401b80db001a0c5402481fd07c20b5c0e9817b04f20372001c93112d225944908003120d003608d82cd0236077415783e507c2003406d8445062a006412482d70a92089c05280e1165207c40e184ff049a0c1a052c11b03ba0abc1f283e1001a092416b8445062a152415d8145001606d406d81fd014a061c04a8907126225a44908189152e000c4b2424982360abc052814b12d9036e08d80db062a2a640ee80e103fa05e4017806681c30b3407040db95ee0c4418a81dd02360d4c1248083049e036c01b83e507c201e4024825f14490d4e183811a8623036406e84ff10150c1e1f283e1028e0cf206cc1c701ba02f605e83070d620364425430d89fe020a109c96712d2129c49841c1858e2532094c213025106ce0e081b2802f005c097430393aa0bf44ed40a7814e1ebc1a987b6818f217c45080c711890a260f18405051102ae07680ab03690c060f581dc84a7152416b40e981d217f40da4191882a064412942e385fa04ba144c1e315b60772137c3cf039906d6137831106460b8c09781b506221b5c36a83ad06aa1b74286829b09e2119c07e836d0aea29d43538609070e1b2c2e38333072e144420c82b50c7619941d4828885c706d418886d10dae1b5436e850d053628bc304860b0c1a0ccc51d85e509ce0e142998387025e0c34171837d06020c0c360814b02262b3a1aac1b50dba1b5c3618a850da906d613783110a9606d20a8c1ef03b9047e23b80fd82a203f42dc82950f8e03f415d82b70e661e1c08f86490f81054633981508013132c0f7810c800300240004231801208c202ac00900a90236004808c8217002408543478012102a09bc009026d0cde00485f486630024372412180120482195c0090b0505260048148828b00240a243258012200a187c00910090c1600487fe85ef002440342f380121e52178c0090ef50b66004870a85af00242af42cf80121c9a164c0090fa50af600482bc857300243fc427b93fe0bec50141c38332070c06e426f801209bc366423d94da0a7a11cc239121608f446d4239847608e4470419d8aae0672131c0090f35090e4b9896d05f2258a111c85114b9085e1b8812e836718d406e405b8366092c02d41838bce188a02dc62d025e054431e832b0306002431e827305760cfc285808d061e0ec452986090c16171c51d82f1042e016c21284270e7e05740e081c702f6088c2db808304c5088e26e82430a3e028c251862880b70024529860d0bca18f413982f305760c14029805b0e7e05740e384ff0445016e004805b0e15088e529860f0b8a29c4127851501f6152423e84b70a360bda10bc543042e131c28a84f302ce088c2cc418380120fdc2b18009057612f40c18151025e2bfc06e8427084618b416c81630a021414385805b04f616dc187427b90ee0a0442d427380121e42125c28d049618b43e4424b825e0aec23b862d0c7a1f343dd8b0b0c1a1794273827b01ba18143c48297049602cc38c83230fc2057412185ee84971f3412582730db509ee1c9871884e708244e8412f868e04bc19241b389020ae40d9409f813e07320bfc15d04e504ee14c84f6825f04bc3d4854b02761164394413b825e1ea43d187a10a96143c0938a2f0c12290432587d6825f1e8c004813b068e1c3410a879f02fe1824199838b0bda1ca43be812f09c905fe1a3813b042a1e7c0bf81cd14520cc416b86ce842b0d6c1ec83cd039904ee3d2813b068d05fe192834682b319942f0823e82770cdc192412f868e1e8c09d850d051a1e9c00d817f0f4a04bc3be85e902b20ebc102879d059e0372097c34700361e943d1829b025e144416b879d14ba182430a83330b1e2c7c16484a7056a08544fb417f89e20d1c13a827b0efa0374288815d02fe060404181d3028e)) (q (ReplayFast.packedGroup 6 0x1ee0c4800f001a018c008804f083e2a5c03482650202247416381f3124e07c445b80c9133608a412880330806050c21d807b0cda249449084a701a20ce4108808f0b8216f413585c30bfe03cc0a9848280f7003c006818900c601a40f880aa80d301a42c340119336107c54b81d502d607942f0801080d3266c20f8a970806086c10c826500f610e2031c04f012a079c0f88ac1035620bc1408836809f018c04a800f083e06240f3804f1609018e006800f083e062454b899b009e07540b581e5002224b410d80e8809f2464522828104ca24b2006c00f083e06240348901125606944188a97009e020c08d81dd001a0ff4017814301f6018c04740fb803e087c522408380d2003c480892b034a20c44988a9703ce07a449b80ab00fa020c35080fc80d3003c20f806902360ff40c480fb012a00340a18a97021e040415f821b046e0502087c91d033e23fa07dc00f00d2046c1fe8189083e07c45828587001a0afc0a182370bc20502034c1e70156062400781e7083e01a454a809480d301a40f38095010707a40f2807d03ce00bc041812a80d303f410380688107003c26684ff045501a60f2809304ee07a400781e701fa081407d83dd07fe1004087812b03d2079413482b1010603dc19e82c9162a01a415c82a505a9043e0078189083e2a544208505001d03ee0c484e1001d025604a80ee81d309fc07440d381a603f203ac19d01f9003e0c483d5021e003c499892b0362046441840258066019a007c18900ea0f5400781ad035620f40198add0cda22640eb8923021e03ec01288df04820402012c071004a0a042b9895b14ae07cc5468970801f06241ea810f129e003c08cc033009e019a087c10f0fb2253c0cb8910821f24cc43e892a81f70f540c4804f0066018a03ac0fb021e06b40cb84b11222046405481f503e607a445e82c100ea247208cc3d50312043c0d6800f0066065c488804f00c5043e4a78193122a02a40f981e912b60a0449140fb92a206b44b740a9815203ea080c58703e20a0c06440fb899603f2064c1e503e6251c49d80dd12520b1c48d88bb033e240c064866d1282251406884ad00e903a60f380e9128603ec0f2893c81d303a449481e903ca251c49e82c3020103a607480dc820322ec49481010193225406480ec820324a40ea807d120625144a083f5094e10f40688211012e16fc42985eb062624fa074c929106603a40d081d5120503ee13f892901f605e406e81ad127503ee13f8929052a161c0f48947095603f40f3813f068e03ec2fb805a81f70a3417883370542152409e82ce818303140608a4a819f025c16840cd898a266c0f140cb848a0ad40498158814f125407e409f812e051a048c2ad01f9012e07e817f04ea043c14b828b019a0464048804b06ce149404f80fb0195012e14b828b0122033c04b83bd04ea043c39580a7040a18b43d984fd0bda17a410a86550cb20e3c2938479071a1804585804a814f09d4080809f0f6618f4053411981fa09d4087818f0232139c306811c819f033c0b1418f82fe014c0c3c0eb01e20606059814882ff03f41b98209052e027a062c0c10c75018e0628062829703140a54145818a0512078c0f1036903b607681b481df03bc0da4097812e06d2071c0e30369018603081b4816f02dc0da40b3816606d202fc05f036902d605a81b4811f023c0da4093812606d2073c0e70369039607281b4801706740054163853a097200ec123003901ae0358480828f0a8c21a4115822a2212069c19d00b50336146805a818f031c0a380cd01a622320a3c81b0192208a01ec03d01d703ac0da4139846a04e411988e6827308d44794135806a0bb2099c85905f20bfc42b4121937a26ec17d885a823f04bc08f81210606218a090c2f905fe218208fc12f13b6219417d89d6822b285c17e8a10822704cc09a8162822309cc1ad82f281ff0cd41b482f281c30dbc1b287ae819f0e6c16385d501f6067407e80cb840a05fc06e405b8196016c3e880e108ee1cd202dc7c9067e033c3c4871900b606d4286836a80b7033c07087350f12016c05982e710d217a2070c0cf01c22c043e840e18f92032c0678789067e0a74088805b0902154438c806b16120e6c06e8aeb025d033e067873501962be408987d0819f016c19f82b50581032e065833f00b60b5c58840cb81961cd4125833e8197032c3dd80cf036a0cfc07f87c8819f1f240708735022a1e2443d80ce822b032c3dd87cd0f92038439a835b056e016c19f829912b1038602d80e116421e22070c33f052e032c3dd87cd0f920d6c02d82bb12b1032e3e680e1036a04543e4805b067e18f439a80cb0f120adc1604115822a1e243e887cd0f9217b432c8479023b2c2c09741158fa2016c130873502271f2454287c281c303843e4410982f2057405e81e103020c82070c7cd06e60cfc104805b1261036e3048333163d033e3048a2f0f85032e2c482230f61016e02d8789067e0a5c38c810f04ea1f240a4814b051602cc0a080cb0fa213f428685330bd219541d784e70f62046404b8114819709d415d863d023e04843dd835b04de0734102860d01ba139c0ae87e101f61a8a02dc33f0f9205240a5805b0fa2143414d832b056a02cc19e822501ba032c3e682d70c0d032e1d3811d05ea2b443d887bb075e2b5c149860880b7016c0a440bd83a2) (q (ReplayFast.packedGroup 6 0x4e63f280fc826717e407e412b894229fa043c08701f904961a280fc8037006c07e4121923e03f208ec4a10a2d046e2508ad882330abc07e41178aae03f2089c55101f9044626180fc821f130407e410b897e03f2083c49301f9040e24880fc8203122407e40fb886e03f206fc48f01f9035e21580fc818f133407e40a5886203f204bc4c501f9021625082d680f3098c42a82f080af09cc131845105e1014613982f30306294a007c0a503c5000e15680848003014401a8057012e0cb406382a300b60ab407e800f067a0a3400080df0172152415d800280af014404b81dd006a0cb406382ad0546003c05c825303ca06ca028c097001e014406181dc80a3031c151805b14b60cf414684c7076a057406e8097065a0aac0468001093a115c139864f05e20b6412d812e800305940ae80970002061c06b80ec801f025c07d818700c203ec04b800f030e06ec02f80c703ba10bc16681c9055a0ff4151805701da0524089811700f20cb4028829101f1015e0a880e5016607ac0b48057021503ee06e800f018e0ab41fe82a301e202cc21c8377083e126c10082d7056a0632007c0c7054603ec04b80c703ae040415683fd06ee003c0c34101812e06f40c340fb82ca0cf207cc15b053d03d6000804681bf0bcc1b6812e818f025c042c0fb065d01c64698a09115e280c04289fe80a3072428184da80770514010403594b6014401f8071006a00ec0cc40bd899e03f201fc07100a2296c01a803f0076062c27f829e8173133c06f405180a2296c06e81bf00f300d4038c10105dd01a603e81eb0129014652d803b00d2014201dc03b006a07740f3809480a302e4081810114b602f406e817d02f6050c08780f900a2073c00f80c701ea071418b40518202050c04181ff00f2014454580e30b0e0a4410e8071028103e652d80bd02fa078c0ee81cf018e049414240c7853e0a4411782468173040c52d80dd017201a60f280688173040452d80bd02fa050c05c810709ae03e401d8035018d03e60bd801f029a03e2083ca5b0222041a063c1dd03ce031c07540b98172073c0ff41118202296c14f803f073a0c5c0e78082821f296c26c84d5020f08b418f410382020a5406e817902fa05a419b4101880e100405440fb94b6078a079c1e90385000e0a4800281bf037c07e40f182920032074c28d05b100f60ea803c81c3052c00640d7809a019a06ac37306be1eda068c2f9025d033e0978133024103264f184c513ba067427f805b0a36278205dc9c104fe274204ac0d501d500f60f7803c81270d640494077833a03f403b809509de04bc05d814b013e011a05dc2a3019e035c177409f86e202660a58002812b05041518095013e052c0108373017501de08382a301920b7403b86fd020a13bc04c82ee8193050407e83b9054603241688639081e04e4145811081930a8c0648ae9081e041415340c982820a8c162827d09fe02a4061c1e9036502ee14582f28157057405e82d309d605c40e48a9081430c3c2f68304812b0e7c371409386de1eda047c495017501c611c80f70d0d011e0978021008e03f41b8836d06ae0d8c3db87af012e013e05b80ec808f011c156800d09a210dc06e40478042038400680dd05be10dc121831701260322022c335069e09ca016c0b501dd00864b68003801a24c40018045004200b4162804f12d20b5c29e8046809f0114483807112c20084061859d14ae013c490402d8382023c022890700e2258401080c30b3a295c490802d12d2013e05082550502244c45f81f112b100b6022802103ba241c0748003023601c418a8095151600bc027802d08e90256022802103ba241c4908079117e0a040b7895903e6244a016c045120e01c44b083fb005a14642908103047625aa047c045120e01c44b082cb0185000e0228021001a046c047896d0982000a047c0450042046c262896c8107046c19381dc80e30084022806982360a1c0ee40478042011c490404f92ca20ec1718960808b0084490804500d2076c02780aa80d324c4034815d004224844b38071036e06f44898965010625340bb814080e300844908045012a013e0fb804785022562022c93100d205744b4804703b6013c0548141037a06e44a68a6912260b1c0224047926201a40108921112e034403881bd151a25944a68a57058e16f433a40218042018c05580d100d207bc02340638042241c44b800d126202ac180815103ce256403189691226167420b8a6b06822532031c02701d20552023c1d7037a02a2010c931001a01f44b381d5120e018c01086610b3e16fc02381ef009e023a031c93100fa0754034800d008e07bc0f381eb03f225a402780a91226256420b80fd00c619740ef8251068d011e02381d5165903a6119894c808f22fc0068931012a01a40ea807d120e259c587859d0b3e29ac2df80e91226011c544814f12d2253412b81ed12b103a60dd894d12ca020c11040d18a8e03c2064c0f100c20c5a047c00d00c60832041c4b302c101ee26880fc80d3003406e406382360034483896705860a2c14683f512b22c3c2d3856b08a610f40f68968809f084c3508937096625d2007ca9900cd0036006800f0a0a174a006c00f001a018c4cd8189152e013c008806903e20994080891d058e01ec28880ab00d22a5c15b803305b619b4492805b0a3a098c16782590119) (ReplayFast.packedGroup 6 0x1e44ea83f1119201f40eb807f13c208ec54d8007004500c629080768047013401588eb0062007c07b83010175004602080d1007e075c03e802300f2228c4c2801107e200f454e88c701ca24ba01ec2331389008e01f807d03ae010401e80110006229c4c588670c660014011403f808200fc02e80d113b2296c038842501e5017602080d1007e01e44ec405780ba06a2004c0570011012e0258008800300041754079800204d203bc0090002053203ac215001101c6057800880d700043d74069832a0022033c2b3001101961c9800880b30024000812a80ab0024000811c80a7000408d800880a312ac004404f840a0022024c44f0011011e000870e808b0d8c0044041896a002201fc4af001100f6254800880730d9c004403780021eaa019c427001100be1b68008805b000419a402580021eca00ec0010e550066000877e8027004c008c21700130064000801101fe002200dc5ed05e1006600480138296026402340098012004614680d2801703b4040801880130bcc00982f105b2002416780f1063a0374035826280130004179800b01020cd4004812f003209cc05a801113d200bc04740198fde18342f2860b0bc618242e38361075e0c2c00b87db0636028c23e844d01de16ac054400b8012013c00482f30016008200bc28f0699004e00982cf00ea016c17982d901e2137c06e806b0661004e000833500120bcc09787ef0c12171c009826104e5004e000833514f20d32008c0090059002e00080168013004c0008011028200241f183e5001604a401a805b08fa041c0538052802700240088111006a002a008c0110025005e19a835104e5004e06c801114b6004c03d81d703b6033c07582810242005a009ca5b0022004c00c80a908fa00f40678281022e016c046828d07620f2406d82628033296c00881d703b6033c0758281026e005a009c1130002296c008812f003a045405e805b02060112004c0110282004c0048139006e059c07940098012004400980a90002048c08c80eb08120362004c0010026028c05b80b301c60024091805b0a1604bc1468335059e08c413983b707860c2c1c1834c8027035c052808702721414063400b830200440a084eb07ca002c06581488017000407580410036016c09783370a0a012400980690812002a009c001018e02fc0538044802305040738013004a0044087803e8023039c07280410026009400880a9003206140fe81d70365006607380e50082004c0128011015200640ee81fd153200cc0bc80668033075c224817102bd004604b8111019a035c0f1810d06860044122813d00320802012c02501ae029407d8051018e046401c8171028616dc190806703ae2a62028c10b007f00fc0864025807202f4283810101be05c2009c00101ce010403a801300720144170802508fa029c02d8053851a0152028c12f0002004c073807500b6010419b80e500a203ec06e828d011a0b6417883c506690116146804480a3000405e81ed026a01c2009c0e501ce004c087805301ca004c087844d00ea075c0e7833d0002010403a805b0a16014426e812f0a76147c323864d066611e42e5834b051a028453d80650649014614f822b0b6e29b400f4013802601d402d850501ce0104086833703a2078c03a80a90162037c0f4833d02e2057406e816d0a36281c0cd89b48027039c02080e500a20cdc282810d03c602a405881e90025014e0ee81fd036e0092028c10f012e01d4029805b00a20cf4146808d01560b641d8808a80a3039c02080dd004a075c0d9833703ca0142012c1dd15320092028c1af13e901060898107024a010405e403f83d207b41364013935a233c4e189f50136083a001c07d01290006009800301c20002009c013006a296c02880c30105000e02c80028027004c01f8059065e0244042863d013d004e02c801314b60cbc155826701e9004e02880b900b2054402c80010006004c05680fc80b301dc02c809100a200040978147012501de000805100b2024404c807a80b3000402c8099007e016404280c90002127406a405981fa01dc02880010412016450b84b1143601f43f64077807e0324082807700b60004074820905e6016415d82b500f1041629e808481d300fc074808501f903a6064853d01f90326064839900020144054809101c304bc1b8803a8193014405480910172027e00080d501310166000837305e50146028803f00b6016409780c901d10146000805100b2027c097405181c2014c02c8425000203f4104812f007e00041b8805b0a1601dc04680510c0a0ec431e82f1066e1f7413140fd807e00044f183730119038606e80e1000103262b78000815b1eb4000409583de025202cc425007e000405680fb025e037402c80fd019101660008059007e016c10181330126014207ec36f011902b60008145001a03ec06e407780020514023403f85460ee401f80a900ee14ac0828a5b067606ca03bc4f100ed00fe03b803f083a13c415183b90a5604c40b9403f854601dc1dc803f0159000e00180fc8193032407e40cb819603f2047c08f01f9012e250804a819b033407e4041808203f2005c00b01f905362508288828f2bd407e4129825203f2004c00901f902c605880fc806f00dc07e4039807203f20a0c17501f904f611f80fc8247048c07e401d803a03f2035c06b01f9)))) (q (q (ReplayFast.packedGroup 4 0x11c00c802500d6004402d8007168e000a00cc00700d602cc03a804b006e006452580c4800f01ac023801d0276001c0974011851a00b2003c045005e01aa002c63d04c5000e02580188003000c01183f1000a068c000800700fa075c00880311165000e011801f0466000a00fc01f004608ec001401f80460fc400281a30002001c03e88ac800f01bc0d4400380fa0004002802303460fc40088a9d02ae16742cf8a6b0b7e19dc001800703da07a444e40078586082a001c3f1153a01444584001800a008c0d183f100a20044003801f0c62009c2d285710002015c00188808003001402880110002000c5074001880e000200fc07d0022000c4584007800a008c03e81d7002201e4014805f025e018401a81a307e2113444788d911aa18c40d480310b461694036800700e6235c174857b003e00ac11d8089116a0c6407b84e309a62332014c0050046068c06e4023805201e4002805100fa075c00889a3113626840f4897b007a008c460403d8022075c014803581ca018a014c00500a2075c00880031345008e0148577008500160eb8011130e01f40028011114900162128005023e000c01a4005804e0044011800500de064446481e7134d008e0eb807d004600c41f881a9034e273a011c3f103ae008c0378a9d0352069c09640238022) (ReplayFast.packedGroup 3 0x3e00180a3016a005c13940098c7a09ca002c019001200140078053000e098c15d833d00b201540b38a70801f000c02d804904e60c2c1798039075e0b64529860b0c1a178c2f2831b010204bc032800f01b9006600480070c5a098a008c00305e6171c3048ac4800b0024003800480130bcc16782f100060a844248ac4800f000c00382f3029200e452f86090012143403480c104e50026001800702960524179803914be182419985c7002214bc17884fd0a1a14c404e80088023000c05180b500ce09ca003c003000e0b3c52782f2800f000c179803914be1824199850d000e01a4139400784c2006a001c02d0026)) (q (ReplayFast.packedGroup 2 0x114027803313b500261468004800f0114010400580060bcc0048005000e098c15b800b059e2c8c31e813f002211f43fe82728017049c1798009000e098c002800b04e6243400a810901ba0024006400b800600e401d812f002e028c005400985e6000c0978005000e098c0a4814b001e0b9423e85670011) (q (ReplayFast.packedGroup 1 0xc097800d0016037402280070012016c0e380e700c207740f180f90002148450b400d800604bc022850513720012003c003000e04ba005c003000a) (ReplayFast.packedGroup 0 0x13025e003400580dd0002057419180048003))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17776 : (runProg 6 (evenMask 217) (s17776,get4 s17776 0) p17776).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1.H3 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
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
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1062 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1308 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1320 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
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
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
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
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z1997 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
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
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2174 := (m.upC 41 0 [45, 57, 9] (by decide))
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
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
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
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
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
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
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
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3898 := (m.poolC true [11] [16, 32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3997 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4129 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 15, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 39] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [15, 24, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [15, 24, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [18, 30, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [18, 30, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [30, 51, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  intro h14 h16 h22 h29 h30 h64 h78 h81 h87 h88 h92 h93 h104 h108 h124
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u23 := (R u87 Z1148 87)
  have u94 := (R u30 Z1519 30)
  have u43 := Z2208
  have u107 := Z2209
  have u105 := (R u108 (R u107 Z2226 107) 108)
  have u111 := (R u108 (R u107 Z2227 107) 108)
  have u99 := (R u108 (R u107 Z2228 107) 108)
  have u123 := (R u108 (R u107 Z2229 107) 108)
  have u75 := (R u108 (R u107 Z2230 107) 108)
  have u44 := (R u108 Z2242 108)
  have u106 := (R u124 (R u108 (R u107 Z2271 107) 108) 124)
  have u112 := (R u124 (R u108 (R u107 Z2274 107) 108) 124)
  have u100 := (R u124 (R u108 (R u107 Z2276 107) 108) 124)
  have u76 := (R u124 (R u108 (R u107 Z2278 107) 108) 124)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s17776 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z5671,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R u87 Z1199 87) u88 88),(R Z7803 u104 104),(R (R u87 Z1199 87) u88 88),(R (R u87 Z1199 87) u88 88)⟩,(R u113 Z2551 113),Z3733⟩,⟨⟨Z247,(R Z6871 u104 104),Z247,Z247⟩,(R u30 (R u29 Z1468 29) 30),Z2801,(R (R Z4128 u14 14) u78 78)⟩,⟨⟨Z475,(R (R Z7295 u16 16) u88 88),Z475,Z475⟩,(R Z1858 u44 44),(R u124 (R u108 Z3090 108) 124),(R (R (R Z4904 u14 14) u76 76) u78 78)⟩,⟨⟨Z971,(R (R Z7424 u88 88) u92 92),Z971,Z971⟩,(R u43 Z2217 43),Z3388,(R (R Z5131 u14 14) u78 78)⟩⟩,⟨⟨⟨Z35,(R Z6736 u88 88),Z35,Z35⟩,⟨(R (R Z1301 u81 81) u93 93),Z7843,(R (R Z1301 u81 81) u93 93),(R (R Z1301 u81 81) u93 93)⟩,(R u113 Z2614 113),Z3811⟩,⟨⟨(R Z299 u78 78),(R Z6974 u88 88),(R Z299 u78 78),(R Z299 u78 78)⟩,(R u29 Z1584 29),Z2840,(R Z4196 u22 22)⟩,⟨⟨(R u109 Z657 109),(R (R Z7326 u16 16) u104 104),(R u109 Z657 109),(R u109 Z657 109)⟩,Z1979,Z3195,(R (R (R Z5058 u14 14) u22 22) u78 78)⟩,⟨⟨Z1001,(R Z7468 u104 104),Z1001,Z1001⟩,(R u109 Z2316 109),Z3491,(R (R (R (R Z5159 u14 14) u78 78) u100 100) u106 106)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z6778 u16 16) u64 64),(R u65 Z71 65),(R u65 Z71 65)⟩,Z1341,(R u49 Z2694 49),Z3861⟩,⟨⟨(R u87 Z346 87),(R Z7076 u104 104),(R u87 Z346 87),(R u87 Z346 87)⟩,(R u30 Z1626 30),Z2868,(R (R (R Z4733 u14 14) u76 76) u78 78)⟩,⟨⟨(R (R Z776 u75 75) u111 111),(R (R Z7347 u16 16) u104 104),(R (R Z776 u75 75) u111 111),(R (R Z776 u75 75) u111 111)⟩,Z2020,(R (R Z3258 u111 111) u123 123),(R (R (R Z5079 u14 14) u78 78) u100 100)⟩,⟨⟨(R (R Z1037 u88 88) u92 92),(R (R Z7637 u88 88) u104 104),(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,(R u45 (R u43 Z2394 43) 45),Z3547,(R (R (R Z5179 u14 14) u78 78) u106 106)⟩⟩,⟨⟨⟨Z179,(R Z6822 u88 88),Z179,Z179⟩,Z1385,Z2769,Z3984⟩,⟨⟨Z380,(R Z7186 u16 16),Z380,Z380⟩,(R u113 (R u65 Z1723 65) 113),(R Z2968 u60 60),Z4789⟩,⟨⟨Z923,(R (R Z7377 u16 16) u104 104),Z923,Z923⟩,Z2060,Z3318,(R (R (R Z5098 u14 14) u22 22) u78 78)⟩,⟨⟨(R (R Z1145 u88 88) u94 94),(R (R Z7676 u88 88) u104 104),(R (R Z1145 u88 88) u94 94),(R (R Z1145 u88 88) u94 94)⟩,(R u113 Z2511 113),Z3635,(R Z5325 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5791 u100 100) u112 112),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1221,(R Z7811 u64 64),Z1221,Z1221⟩,(R u113 Z2555 113),Z3758⟩,⟨⟨(R (R Z271 u14 14) u22 22),(R Z6889 u88 88),(R (R Z271 u14 14) u22 22),(R (R Z271 u14 14) u22 22)⟩,(R u29 Z1492 29),(R u87 Z2817 87),(R (R Z4140 u14 14) u78 78)⟩,⟨⟨(R (R Z510 u78 78) u106 106),(R Z7302 u16 16),(R (R Z510 u78 78) u106 106),(R (R Z510 u78 78) u106 106)⟩,Z1890,(R u45 Z3108 45),(R (R (R Z4909 u14 14) u76 76) u78 78)⟩,⟨⟨Z989,(R Z7429 u88 88),Z989,Z989⟩,(R u43 Z2223 43),Z3432,(R (R Z5136 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z6754 u92 92),(R u1 Z42 1),(R u1 Z42 1)⟩,Z1307,(R Z2650 u60 60),Z3818⟩,⟨⟨(R Z323 u23 23),(R (R Z6981 u64 64) u88 88),(R Z323 u23 23),(R Z323 u23 23)⟩,(R u87 Z1603 87),Z2846,(R Z4236 u112 112)⟩,⟨⟨(R Z746 u16 16),(R (R Z7332 u16 16) u88 88),(R Z746 u16 16),(R Z746 u16 16)⟩,Z1989,(R Z3208 u94 94),(R (R (R Z5064 u14 14) u78 78) u100 100)⟩,⟨⟨Z1005,(R Z7507 u88 88),Z1005,Z1005⟩,(R u109 Z2327 109),Z3498,(R (R (R Z5164 u14 14) u78 78) u100 100)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z6787 u104 104),(R u1 Z101 1),(R u1 Z101 1)⟩,(R (R Z1355 u92 92) u94 94),(R u113 Z2714 113),Z3874⟩,⟨⟨Z356,(R (R Z7112 u88 88) u104 104),Z356,Z356⟩,(R (R Z1650 u16 16) u64 64),(R Z2888 u88 88),(R (R Z4755 u14 14) u78 78)⟩,⟨⟨(R (R (R Z826 u76 76) u78 78) u112 112),(R Z7351 u16 16),(R (R (R Z826 u76 76) u78 78) u112 112),(R (R (R Z826 u76 76) u78 78) u112 112)⟩,(R (R Z2046 u104 104) u111 111),(R (R Z3263 u111 111) u123 123),(R (R (R Z5083 u14 14) u78 78) u112 112)⟩,⟨⟨Z1042,(R (R Z7647 u88 88) u92 92),Z1042,Z1042⟩,(R (R (R Z2458 u16 16) u44 44) u64 64),Z3578,(R (R (R Z5185 u14 14) u78 78) u112 112)⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),(R (R Z6828 u64 64) u88 88),(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,(R (R (R Z1409 u75 75) u92 92) u123 123),Z2775,(R (R (R Z4052 u14 14) u76 76) u78 78)⟩,⟨⟨(R Z400 u88 88),Z7200,(R Z400 u88 88),(R Z400 u88 88)⟩,Z1756,(R u124 Z2973 124),(R Z4805 u22 22)⟩,⟨⟨(R Z931 u81 81),(R (R Z7385 u16 16) u104 104),(R Z931 u81 81),(R Z931 u81 81)⟩,Z2064,Z3324,(R (R Z5117 u14 14) u78 78)⟩,⟨⟨(R u87 Z1187 87),(R (R Z7681 u64 64) u88 88),(R u87 Z1187 87),(R u87 Z1187 87)⟩,(R u113 (R Z2521 u81 81) 113),Z3672,Z5350⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z6005 u104 104),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z1225 u22 22) u23 23),(R (R Z7822 u64 64) u104 104),(R (R Z1225 u22 22) u23 23),(R (R Z1225 u22 22) u23 23)⟩,Z2575,Z3762⟩,⟨⟨Z277,(R Z6900 u64 64),Z277,Z277⟩,(R u30 Z1532 30),Z2821,(R (R Z4164 u14 14) u78 78)⟩,⟨⟨(R u43 Z531 43),(R (R Z7310 u16 16) u92 92),(R u43 Z531 43),(R u43 Z531 43)⟩,Z1943,(R u109 Z3137 109),(R (R (R Z4914 u14 14) u76 76) u78 78)⟩,⟨⟨Z993,Z7436,Z993,Z993⟩,(R u45 Z2299 45),Z3460,(R (R Z5150 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z6767 u16 16) u88 88),(R u65 Z63 65),(R u65 Z63 65)⟩,(R u30 Z1314 30),(R u124 Z2665 124),Z3829⟩,⟨⟨(R u87 Z332 87),(R Z7024 u104 104),(R u87 Z332 87),(R u87 Z332 87)⟩,(R u87 Z1607 87),Z2853,Z4476⟩,⟨⟨Z750,(R (R (R Z7337 u16 16) u88 88) u104 104),Z750,Z750⟩,(R Z1993 u104 104),(R Z3232 u64 64),(R (R (R Z5068 u14 14) u78 78) u112 112)⟩,⟨⟨Z1009,(R (R Z7530 u64 64) u92 92),Z1009,Z1009⟩,(R u45 Z2332 45),Z3506,(R (R Z5170 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z6800 u104 104),(R u65 Z126 65),(R u65 Z126 65)⟩,Z1360,Z2755,Z3881⟩,⟨⟨Z363,(R (R Z7131 u92 92) u104 104),Z363,Z363⟩,(R (R Z1674 u92 92) u94 94),(R (R Z2892 u88 88) u104 104),(R (R Z4760 u14 14) u78 78)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z7358 u16 16) u92 92),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,Z2051,(R u124 Z3295 124),(R (R (R Z5089 u14 14) u22 22) u78 78)⟩,⟨⟨(R u87 Z1072 87),(R (R Z7661 u88 88) u104 104),(R u87 Z1072 87),(R u87 Z1072 87)⟩,(R u49 Z2494 49),Z3598,(R (R Z5192 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R Z6847 u64 64) u92 92),(R u1 Z200 1),(R u1 Z200 1)⟩,Z1416,Z2779,(R Z4084 u76 76)⟩,⟨⟨(R (R Z405 u88 88) u104 104),Z7240,(R (R Z405 u88 88) u104 104),(R (R Z405 u88 88) u104 104)⟩,(R Z1782 u106 106),(R u124 Z2985 124),Z4830⟩,⟨⟨Z936,(R Z7389 u16 16),Z936,Z936⟩,Z2068,Z3357,(R (R (R Z5121 u14 14) u78 78) u106 106)⟩,⟨⟨(R u87 Z1191 87),(R Z7695 u92 92),(R u87 Z1191 87),(R u87 Z1191 87)⟩,(R u49 Z2526 49),Z3684,(R Z5469 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z6719 u88 88),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1283,(R Z7837 u104 104),Z1283,Z1283⟩,(R u49 Z2590 49),Z3793⟩,⟨⟨Z292,(R Z6927 u16 16),Z292,Z292⟩,(R u29 Z1575 29),(R u87 Z2829 87),(R (R (R Z4172 u14 14) u78 78) u112 112)⟩,⟨⟨(R (R Z590 u16 16) u44 44),(R (R Z7320 u16 16) u88 88),(R (R Z590 u16 16) u44 44),(R (R Z590 u16 16) u44 44)⟩,Z1964,Z3158,(R (R (R Z4919 u14 14) u76 76) u78 78)⟩,⟨⟨Z997,(R Z7448 u92 92),Z997,Z997⟩,(R u45 Z2310 45),Z3465,(R (R Z5155 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z6772 u16 16),(R u65 Z67 65),(R u65 Z67 65)⟩,(R u30 Z1324 30),(R Z2677 u100 100),Z3843⟩,⟨⟨(R u87 Z340 87),(R (R Z7056 u16 16) u88 88),(R u87 Z340 87),(R u87 Z340 87)⟩,Z1617,(R Z2864 u64 64),(R Z4616 u100 100)⟩,⟨⟨(R (R Z772 u75 75) u111 111),(R (R (R Z7342 u16 16) u64 64) u88 88),(R (R Z772 u75 75) u111 111),(R (R Z772 u75 75) u111 111)⟩,Z2006,Z3237,(R (R (R Z5073 u14 14) u22 22) u78 78)⟩,⟨⟨Z1019,(R Z7612 u104 104),Z1019,Z1019⟩,(R u109 Z2363 109),Z3521,(R (R Z5174 u14 14) u78 78)⟩⟩,⟨⟨⟨Z160,(R Z6812 u104 104),Z160,Z160⟩,Z1368,(R Z2760 u22 22),Z3885⟩,⟨⟨Z372,(R (R Z7162 u64 64) u104 104),Z372,Z372⟩,Z1678,(R u113 Z2937 113),(R (R Z4764 u14 14) u78 78)⟩,⟨⟨(R Z906 u22 22),(R (R Z7371 u16 16) u104 104),(R Z906 u22 22),(R Z906 u22 22)⟩,Z2056,(R u124 Z3303 124),(R (R (R Z5094 u14 14) u22 22) u78 78)⟩,⟨⟨Z1131,(R Z7669 u88 88),Z1131,Z1131⟩,(R u49 Z2505 49),Z3614,Z5276⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z6862 u64 64),(R u65 Z221 65),(R u65 Z221 65)⟩,Z1427,Z2783,(R Z4108 u76 76)⟩,⟨⟨(R (R Z455 u75 75) u105 105),(R Z7271 u64 64),(R (R Z455 u75 75) u105 105),(R (R Z455 u75 75) u105 105)⟩,Z1849,(R u43 Z3011 43),(R Z4872 u100 100)⟩,⟨⟨(R u87 Z967 87),(R Z7401 u92 92),(R u87 Z967 87),(R u87 Z967 87)⟩,Z2175,Z3376,(R (R Z5126 u14 14) u78 78)⟩,⟨⟨(R (R u87 Z1195 87) u88 88),(R (R (R Z7758 u64 64) u92 92) u104 104),(R (R u87 Z1195 87) u88 88),(R (R u87 Z1195 87) u88 88)⟩,(R u49 Z2531 49),Z3712,Z5616⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z5763 u112 112),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1218,(R (R Z7807 u64 64) u104 104),Z1218,Z1218⟩,(R u113 Z2552 113),Z3735⟩,⟨⟨(R (R Z268 u14 14) u22 22),(R Z6872 u104 104),(R (R Z268 u14 14) u22 22),(R (R Z268 u14 14) u22 22)⟩,(R u30 (R u29 Z1471 29) 30),(R Z2810 u23 23),(R (R (R Z4129 u14 14) u22 22) u78 78)⟩,⟨⟨(R Z484 u14 14),(R Z7296 u16 16),(R Z484 u14 14),(R Z484 u14 14)⟩,(R Z1859 u44 44),(R u124 (R u108 Z3092 108) 124),(R (R (R Z4905 u14 14) u76 76) u78 78)⟩,⟨⟨(R u87 Z979 87),(R Z7426 u88 88),(R u87 Z979 87),(R u87 Z979 87)⟩,(R u43 Z2218 43),Z3392,(R (R (R Z5132 u14 14) u78 78) u106 106)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z6740,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z1302 u81 81) u93 93),(R Z7847 u64 64),(R (R Z1302 u81 81) u93 93),(R (R Z1302 u81 81) u93 93)⟩,(R (R Z2626 u99 99) u123 123),Z3813⟩,⟨⟨Z300,(R Z6975 u88 88),Z300,Z300⟩,(R u29 Z1585 29),Z2841,Z4208⟩,⟨⟨(R u109 Z659 109),(R Z7327 u16 16),(R u109 Z659 109),(R u109 Z659 109)⟩,Z1986,Z3205,(R (R Z5060 u14 14) u78 78)⟩,⟨⟨Z1002,(R Z7476 u104 104),Z1002,Z1002⟩,(R u109 Z2317 109),Z3493,(R (R (R (R Z5160 u14 14) u78 78) u100 100) u112 112)⟩⟩,⟨⟨⟨Z88,Z6779,Z88,Z88⟩,Z1342,(R u113 Z2708 113),Z3866⟩,⟨⟨Z348,(R (R Z7108 u88 88) u92 92),Z348,Z348⟩,(R u30 Z1627 30),Z2871,(R (R Z4751 u14 14) u78 78)⟩,⟨⟨Z811,(R Z7348 u16 16),Z811,Z811⟩,Z2021,(R (R Z3260 u111 111) u123 123),(R (R Z5080 u14 14) u78 78)⟩,⟨⟨(R Z1038 u88 88),(R (R Z7644 u88 88) u92 92),(R Z1038 u88 88),(R Z1038 u88 88)⟩,(R u45 (R u43 Z2395 43) 45),Z3557,(R (R (R Z5181 u14 14) u78 78) u106 106)⟩⟩,⟨⟨⟨(R Z188 u76 76),(R (R Z6823 u88 88) u104 104),(R Z188 u76 76),(R Z188 u76 76)⟩,Z1386,Z2770,Z3997⟩,⟨⟨Z381,(R Z7192 u92 92),Z381,Z381⟩,Z1742,(R Z2970 u60 60),(R Z4800 u22 22)⟩,⟨⟨Z924,(R (R Z7382 u16 16) u64 64),Z924,Z924⟩,Z2061,Z3320,(R (R (R Z5100 u14 14) u22 22) u78 78)⟩,⟨⟨(R (R Z1147 u88 88) u94 94),(R (R (R Z7677 u64 64) u88 88) u104 104),(R (R Z1147 u88 88) u94 94),(R (R Z1147 u88 88) u94 94)⟩,(R u113 Z2512 113),Z3651,Z5342⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z5792 u100 100),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z1222 u22 22) u23 23),(R Z7814 u64 64),(R (R Z1222 u22 22) u23 23),(R (R Z1222 u22 22) u23 23)⟩,(R u113 Z2556 113),Z3759⟩,⟨⟨(R (R Z272 u14 14) u22 22),(R Z6891 u92 92),(R (R Z272 u14 14) u22 22),(R (R Z272 u14 14) u22 22)⟩,(R u30 (R u29 Z1520 29) 30),Z2818,(R (R Z4144 u14 14) u78 78)⟩,⟨⟨(R (R (R Z511 u76 76) u78 78) u106 106),(R Z7305 u16 16),(R (R (R Z511 u76 76) u78 78) u106 106),(R (R (R Z511 u76 76) u78 78) u106 106)⟩,(R u45 Z1892 45),(R u45 (R u29 Z3115 29) 45),(R (R (R Z4911 u14 14) u76 76) u78 78)⟩,⟨⟨Z990,(R Z7431 u88 88),Z990,Z990⟩,(R u43 Z2224 43),Z3433,(R (R Z5137 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z6758 u104 104),(R u1 Z43 1),(R u1 Z43 1)⟩,(R u30 Z1308 30),(R u124 Z2659 124),Z3820⟩,⟨⟨(R Z324 u23 23),(R (R Z6995 u92 92) u104 104),(R Z324 u23 23),(R Z324 u23 23)⟩,Z1604,Z2847,Z4248⟩,⟨⟨(R Z747 u16 16),(R (R (R Z7333 u16 16) u88 88) u92 92),(R Z747 u16 16),(R Z747 u16 16)⟩,(R Z1990 u104 104),(R Z3209 u94 94),(R (R Z5065 u14 14) u78 78)⟩,⟨⟨Z1006,(R (R Z7511 u64 64) u88 88),Z1006,Z1006⟩,(R (R u109 (R Z2328 u105 105) 109) u111 111),Z3500,(R (R Z5165 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z6788,(R u1 Z104 1),(R u1 Z104 1)⟩,(R (R Z1356 u92 92) u94 94),(R u113 Z2720 113),Z3875⟩,⟨⟨Z357,(R (R Z7117 u64 64) u88 88),Z357,Z357⟩,Z1661,(R (R Z2889 u88 88) u104 104),(R (R Z4756 u14 14) u78 78)⟩,⟨⟨(R (R (R Z829 u76 76) u78 78) u112 112),(R (R Z7354 u16 16) u92 92),(R (R (R Z829 u76 76) u78 78) u112 112),(R (R (R Z829 u76 76) u78 78) u112 112)⟩,(R (R (R Z2047 u99 99) u104 104) u111 111),(R u124 Z3291 124),(R (R Z5084 u14 14) u78 78)⟩,⟨⟨(R u29 Z1062 29),(R (R Z7649 u88 88) u92 92),(R u29 Z1062 29),(R u29 Z1062 29)⟩,(R (R (R Z2460 u16 16) u44 44) u64 64),Z3579,(R (R (R Z5186 u14 14) u78 78) u112 112)⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u100 100),(R Z6833 u104 104),(R (R Z193 u76 76) u100 100),(R (R Z193 u76 76) u100 100)⟩,(R (R (R Z1410 u75 75) u92 92) u123 123),Z2776,(R Z4056 u76 76)⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R (R Z7232 u88 88) u104 104),(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,(R (R Z1778 u100 100) u106 106),(R u124 Z2976 124),(R Z4809 u22 22)⟩,⟨⟨(R Z932 u81 81),(R (R Z7386 u16 16) u104 104),(R Z932 u81 81),(R Z932 u81 81)⟩,Z2065,Z3328,(R (R (R Z5118 u14 14) u78 78) u100 100)⟩,⟨⟨(R u87 Z1188 87),(R Z7682 u88 88),(R u87 Z1188 87),(R u87 Z1188 87)⟩,(R u49 Z2523 49),Z3675,(R Z5433 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z6007 u104 104),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1254,(R Z7833 u104 104),Z1254,Z1254⟩,(R u49 Z2576 49),Z3763⟩,⟨⟨Z285,(R (R Z6920 u16 16) u88 88),Z285,Z285⟩,(R u30 (R (R Z1545 u14 14) u22 22) 30),(R u87 Z2822 87),(R (R (R Z4168 u14 14) u78 78) u106 106)⟩,⟨⟨Z579,(R (R Z7314 u16 16) u104 104),Z579,Z579⟩,Z1955,(R u109 Z3139 109),(R (R (R (R Z4915 u14 14) u76 76) u78 78) u106 106)⟩,⟨⟨Z994,Z7442,Z994,Z994⟩,(R u45 Z2300 45),Z3462,(R (R (R Z5151 u14 14) u78 78) u106 106)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z6768 u16 16),(R u65 Z64 65),(R u65 Z64 65)⟩,(R u30 Z1318 30),Z2667,Z3830⟩,⟨⟨(R u87 Z334 87),(R (R Z7026 u64 64) u104 104),(R u87 Z334 87),(R u87 Z334 87)⟩,Z1608,Z2856,(R Z4496 u112 112)⟩,⟨⟨Z752,(R (R Z7338 u16 16) u88 88),Z752,Z752⟩,(R Z1995 u104 104),(R Z3234 u64 64),(R (R Z5069 u14 14) u78 78)⟩,⟨⟨Z1010,Z7542,Z1010,Z1010⟩,(R u45 Z2334 45),Z3510,(R (R Z5171 u14 14) u78 78)⟩⟩,⟨⟨⟨Z141,Z6801,Z141,Z141⟩,Z1361,(R Z2756 u22 22),Z3882⟩,⟨⟨Z365,(R Z7151 u64 64),Z365,Z365⟩,(R (R Z1675 u88 88) u94 94),(R u49 Z2902 49),(R (R Z4761 u14 14) u78 78)⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z7360 u16 16) u92 92),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,Z2052,(R u124 Z3297 124),(R (R (R Z5090 u14 14) u22 22) u78 78)⟩,⟨⟨(R (R Z1093 u81 81) u93 93),(R (R Z7666 u64 64) u88 88),(R (R Z1093 u81 81) u93 93),(R (R Z1093 u81 81) u93 93)⟩,(R u49 Z2495 49),Z3601,Z5237⟩⟩,⟨⟨⟨(R u1 Z201 1),Z6856,(R u1 Z201 1),(R u1 Z201 1)⟩,Z1418,Z2780,(R (R Z4088 u76 76) u100 100)⟩,⟨⟨Z406,(R (R Z7251 u92 92) u104 104),Z406,Z406⟩,(R u43 Z1789 43),(R u124 Z2987 124),Z4834⟩,⟨⟨(R Z957 u23 23),(R (R Z7391 u16 16) u64 64),(R Z957 u23 23),(R Z957 u23 23)⟩,Z2069,Z3372,(R (R (R Z5122 u14 14) u78 78) u112 112)⟩,⟨⟨(R u87 Z1192 87),Z7710,(R u87 Z1192 87),(R u87 Z1192 87)⟩,(R u49 Z2527 49),Z3688,(R Z5504 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z6723,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1284,(R (R Z7839 u64 64) u104 104),Z1284,Z1284⟩,(R u49 Z2591 49),Z3794⟩,⟨⟨(R Z294 u78 78),(R Z6940 u104 104),(R Z294 u78 78),(R Z294 u78 78)⟩,(R u29 Z1576 29),(R u87 Z2831 87),(R (R Z4176 u14 14) u78 78)⟩,⟨⟨(R (R Z591 u16 16) u44 44),(R Z7321 u16 16),(R (R Z591 u16 16) u44 44),(R (R Z591 u16 16) u44 44)⟩,Z1967,(R u30 Z3176 30),(R (R (R Z4920 u14 14) u76 76) u78 78)⟩,⟨⟨Z998,(R Z7451 u92 92),Z998,Z998⟩,(R u45 Z2311 45),Z3467,(R (R Z5156 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z6773 u16 16) u104 104),(R u65 Z68 65),(R u65 Z68 65)⟩,(R u30 Z1325 30),Z2681,Z3845⟩,⟨⟨(R u87 Z342 87),(R Z7057 u16 16),(R u87 Z342 87),(R u87 Z342 87)⟩,(R u87 Z1618 87),(R Z2865 u64 64),Z4624⟩,⟨⟨(R (R Z773 u75 75) u111 111),(R (R Z7343 u16 16) u92 92),(R (R Z773 u75 75) u111 111),(R (R Z773 u75 75) u111 111)⟩,Z2012,Z3239,(R (R Z5075 u14 14) u78 78)⟩,⟨⟨Z1025,Z7613,Z1025,Z1025⟩,(R (R (R Z2381 u78 78) u106 106) u112 112),Z3525,(R (R Z5176 u14 14) u78 78)⟩⟩,⟨⟨⟨Z161,Z6813,Z161,Z161⟩,Z1369,Z2762,Z3886⟩,⟨⟨(R Z375 u16 16),(R Z7173 u16 16),(R Z375 u16 16),(R Z375 u16 16)⟩,(R u49 (R u1 Z1688 1) 49),(R (R Z2942 u105 105) u123 123),(R (R Z4766 u14 14) u78 78)⟩,⟨⟨(R Z908 u22 22),(R Z7372 u16 16),(R Z908 u22 22),(R Z908 u22 22)⟩,Z2057,Z3305,(R (R (R Z5095 u14 14) u22 22) u78 78)⟩,⟨⟨Z1140,(R (R Z7673 u88 88) u104 104),Z1140,Z1140⟩,(R u113 Z2507 113),Z3618,(R Z5317 u22 22)⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z6863 u104 104),(R u65 Z225 65),(R u65 Z225 65)⟩,Z1430,Z2785,(R Z4116 u76 76)⟩,⟨⟨Z459,(R (R Z7282 u64 64) u104 104),Z459,Z459⟩,Z1850,(R u43 Z3016 43),(R Z4878 u112 112)⟩,⟨⟨(R u87 Z968 87),(R Z7405 u104 104),(R u87 Z968 87),(R u87 Z968 87)⟩,(R Z2176 u44 44),Z3378,(R (R Z5128 u14 14) u78 78)⟩,⟨⟨(R (R u87 Z1196 87) u88 88),(R Z7797 u104 104),(R (R u87 Z1196 87) u88 88),(R (R u87 Z1196 87) u88 88)⟩,(R u49 Z2532 49),Z3713,(R Z5632 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z5773,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1219,Z7808,Z1219,Z1219⟩,(R u113 Z2553 113),Z3741⟩,⟨⟨(R Z269 u14 14),(R (R Z6873 u64 64) u104 104),(R Z269 u14 14),(R Z269 u14 14)⟩,(R u30 (R u29 Z1474 29) 30),(R Z2813 u23 23),(R (R (R Z4131 u14 14) u22 22) u78 78)⟩,⟨⟨(R (R (R Z507 u76 76) u78 78) u106 106),(R (R Z7297 u16 16) u92 92),(R (R (R Z507 u76 76) u78 78) u106 106),(R (R (R Z507 u76 76) u78 78) u106 106)⟩,(R Z1862 u44 44),(R u124 (R u108 Z3095 108) 124),(R (R (R (R Z4906 u14 14) u22 22) u76 76) u78 78)⟩,⟨⟨(R u87 Z980 87),(R Z7427 u88 88),(R u87 Z980 87),(R u87 Z980 87)⟩,(R u43 Z2221 43),Z3399,(R (R (R Z5133 u14 14) u78 78) u112 112)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z6742 u104 104),(R u1 Z40 1),(R u1 Z40 1)⟩,(R (R Z1305 u81 81) u93 93),Z2628,Z3814⟩,⟨⟨Z309,(R (R Z6976 u88 88) u104 104),Z309,Z309⟩,(R u29 Z1588 29),Z2843,Z4216⟩,⟨⟨(R (R Z665 u78 78) u93 93),(R Z7328 u16 16),(R (R Z665 u78 78) u93 93),(R (R Z665 u78 78) u93 93)⟩,Z1987,(R Z3206 u94 94),(R (R Z5061 u14 14) u78 78)⟩,⟨⟨Z1003,(R (R Z7502 u88 88) u92 92),Z1003,Z1003⟩,(R u109 Z2325 109),Z3495,(R (R (R Z5161 u14 14) u78 78) u100 100)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z6781 u88 88),(R u1 Z91 1),(R u1 Z91 1)⟩,Z1343,(R u113 Z2712 113),Z3868⟩,⟨⟨Z353,(R Z7110 u88 88),Z353,Z353⟩,Z1630,Z2877,(R (R Z4752 u14 14) u78 78)⟩,⟨⟨(R (R Z824 u76 76) u78 78),(R Z7349 u16 16),(R (R Z824 u76 76) u78 78),(R (R Z824 u76 76) u78 78)⟩,(R (R (R Z2043 u99 99) u104 104) u111 111),(R Z3261 u111 111),(R (R Z5081 u14 14) u78 78)⟩,⟨⟨(R (R Z1040 u88 88) u92 92),(R (R Z7645 u88 88) u92 92),(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,(R (R Z2456 u44 44) u64 64),Z3572,(R (R (R Z5182 u14 14) u78 78) u106 106)⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),(R Z6824 u88 88),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,Z1397,Z2773,(R Z4032 u112 112)⟩,⟨⟨Z384,Z7194,Z384,Z384⟩,Z1745,Z2971,(R Z4801 u22 22)⟩,⟨⟨Z926,(R (R Z7383 u16 16) u104 104),Z926,Z926⟩,Z2062,Z3321,(R (R (R Z5101 u14 14) u22 22) u78 78)⟩,⟨⟨(R u87 Z1185 87),(R Z7678 u88 88),(R u87 Z1185 87),(R u87 Z1185 87)⟩,(R u113 Z2515 113),Z3654,(R Z5346 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5807 u100 100) u112 112),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z1223 u22 22) u23 23),(R Z7817 u64 64),(R (R Z1223 u22 22) u23 23),(R (R Z1223 u22 22) u23 23)⟩,(R u113 Z2557 113),Z3760⟩,⟨⟨(R (R Z273 u14 14) u22 22),Z6893,(R (R Z273 u14 14) u22 22),(R (R Z273 u14 14) u22 22)⟩,(R u30 (R u29 Z1523 29) 30),Z2819,(R (R Z4152 u14 14) u78 78)⟩,⟨⟨(R u43 Z519 43),(R (R Z7306 u16 16) u64 64),(R u43 Z519 43),(R u43 Z519 43)⟩,(R u45 Z1899 45),(R u45 (R u29 Z3121 29) 45),(R (R (R (R Z4912 u14 14) u76 76) u78 78) u100 100)⟩,⟨⟨Z991,(R (R Z7433 u64 64) u88 88),Z991,Z991⟩,(R (R u43 Z2225 43) u44 44),Z3434,(R (R (R Z5148 u14 14) u78 78) u100 100)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z6764 u16 16),(R u1 Z45 1),(R u1 Z45 1)⟩,(R u30 Z1312 30),Z2661,Z3823⟩,⟨⟨(R Z326 u23 23),(R Z6999 u92 92),(R Z326 u23 23),(R Z326 u23 23)⟩,Z1605,Z2850,Z4276⟩,⟨⟨(R Z748 u16 16),(R (R Z7335 u16 16) u88 88),(R Z748 u16 16),(R Z748 u16 16)⟩,(R Z1991 u104 104),(R Z3210 u94 94),(R (R Z5066 u14 14) u78 78)⟩,⟨⟨Z1007,(R Z7523 u92 92),Z1007,Z1007⟩,(R u45 Z2330 45),Z3501,(R (R (R Z5166 u14 14) u78 78) u106 106)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z6792 u64 64),(R u65 Z115 65),(R u65 Z115 65)⟩,(R Z1358 u94 94),Z2734,Z3878⟩,⟨⟨Z359,(R Z7122 u104 104),Z359,Z359⟩,(R (R (R Z1672 u88 88) u92 92) u94 94),(R (R Z2890 u88 88) u104 104),(R (R Z4758 u14 14) u78 78)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R (R Z7356 u16 16) u92 92) u104 104),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,(R (R Z2048 u99 99) u111 111),Z3292,(R (R Z5086 u14 14) u78 78)⟩,⟨⟨(R (R Z1065 u22 22) u23 23),(R (R Z7650 u88 88) u92 92),(R (R Z1065 u22 22) u23 23),(R (R Z1065 u22 22) u23 23)⟩,(R u49 Z2490 49),Z3581,(R (R Z5188 u14 14) u78 78)⟩⟩,⟨⟨⟨Z194,(R (R Z6842 u92 92) u104 104),Z194,Z194⟩,(R (R (R Z1411 u75 75) u92 92) u123 123),Z2777,(R Z4060 u76 76)⟩,⟨⟨(R (R Z403 u88 88) u104 104),(R (R Z7237 u64 64) u88 88),(R (R Z403 u88 88) u104 104),(R (R Z403 u88 88) u104 104)⟩,(R (R Z1779 u100 100) u106 106),Z2979,(R Z4812 u22 22)⟩,⟨⟨(R Z933 u81 81),(R (R (R Z7387 u16 16) u64 64) u104 104),(R Z933 u81 81),(R Z933 u81 81)⟩,Z2066,Z3333,(R (R Z5119 u14 14) u78 78)⟩,⟨⟨(R u87 Z1189 87),(R (R Z7686 u64 64) u88 88),(R u87 Z1189 87),(R u87 Z1189 87)⟩,(R u49 Z2524 49),Z3680,(R Z5439 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z6713,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u29 Z1255 29),(R Z7834 u104 104),(R u29 Z1255 29),(R u29 Z1255 29)⟩,(R u49 Z2579 49),Z3764⟩,⟨⟨Z286,(R Z6921 u16 16),Z286,Z286⟩,Z1572,(R u87 Z2823 87),(R (R (R Z4169 u14 14) u78 78) u112 112)⟩,⟨⟨(R (R Z587 u16 16) u44 44),(R Z7315 u16 16),(R (R Z587 u16 16) u44 44),(R (R Z587 u16 16) u44 44)⟩,Z1956,(R u109 Z3143 109),(R (R (R (R Z4916 u14 14) u76 76) u78 78) u112 112)⟩,⟨⟨Z995,(R Z7445 u92 92),Z995,Z995⟩,(R u45 Z2301 45),Z3463,(R (R (R Z5152 u14 14) u78 78) u112 112)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z6769 u16 16) u92 92),(R u65 Z65 65),(R u65 Z65 65)⟩,(R u30 Z1319 30),(R u124 Z2669 124),Z3831⟩,⟨⟨Z335,(R Z7047 u104 104),Z335,Z335⟩,(R u87 Z1615 87),Z2859,(R Z4592 u100 100)⟩,⟨⟨Z753,(R (R Z7339 u16 16) u88 88),Z753,Z753⟩,Z1996,(R Z3235 u64 64),(R (R Z5071 u14 14) u78 78)⟩,⟨⟨Z1012,Z7544,Z1012,Z1012⟩,(R u45 Z2335 45),Z3517,(R (R (R Z5172 u14 14) u78 78) u106 106)⟩⟩,⟨⟨⟨Z158,(R Z6805 u64 64),Z158,Z158⟩,Z1362,(R Z2757 u22 22),Z3883⟩,⟨⟨Z366,(R Z7152 u104 104),Z366,Z366⟩,(R (R Z1676 u88 88) u92 92),(R u113 Z2924 113),(R (R (R Z4762 u14 14) u78 78) u106 106)⟩,⟨⟨(R Z904 u22 22),(R (R (R Z7361 u16 16) u64 64) u92 92),(R Z904 u22 22),(R Z904 u22 22)⟩,Z2054,Z3299,(R (R (R Z5092 u14 14) u22 22) u78 78)⟩,⟨⟨Z1127,(R (R Z7667 u88 88) u104 104),Z1127,Z1127⟩,(R u49 Z2496 49),Z3602,Z5248⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z6857 u104 104),(R u1 Z206 1),(R u1 Z206 1)⟩,Z1419,Z2781,(R Z4092 u76 76)⟩,⟨⟨(R u65 Z437 65),(R Z7255 u92 92),(R u65 Z437 65),(R u65 Z437 65)⟩,(R u43 Z1793 43),Z2990,(R Z4868 u100 100)⟩,⟨⟨(R Z958 u23 23),(R Z7392 u16 16),(R Z958 u23 23),(R Z958 u23 23)⟩,(R u45 (R u43 Z2103 43) 45),Z3373,(R (R Z5123 u14 14) u78 78)⟩,⟨⟨(R u87 Z1193 87),(R Z7743 u92 92),(R u87 Z1193 87),(R u87 Z1193 87)⟩,(R u49 Z2529 49),Z3707,(R Z5611 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z6725 u104 104),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1290,(R (R Z7841 u64 64) u104 104),Z1290,Z1290⟩,(R u113 Z2602 113),Z3795⟩,⟨⟨(R Z295 u78 78),Z6951,(R Z295 u78 78),(R Z295 u78 78)⟩,Z1578,(R u87 Z2833 87),(R (R Z4184 u14 14) u78 78)⟩,⟨⟨Z618,(R (R Z7322 u16 16) u92 92),Z618,Z618⟩,Z1975,(R u30 Z3178 30),(R (R Z4954 u22 22) u76 76)⟩,⟨⟨Z999,(R (R Z7452 u64 64) u92 92),Z999,Z999⟩,(R u45 Z2312 45),Z3488,(R (R (R Z5157 u14 14) u78 78) u100 100)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z6774 u16 16),(R u65 Z69 65),(R u65 Z69 65)⟩,(R u30 Z1326 30),(R u49 Z2682 49),Z3847⟩,⟨⟨(R u87 Z343 87),(R (R Z7058 u16 16) u92 92),(R u87 Z343 87),(R u87 Z343 87)⟩,(R Z1621 u93 93),(R Z2866 u64 64),(R Z4680 u106 106)⟩,⟨⟨(R Z774 u111 111),(R Z7345 u16 16),(R Z774 u111 111),(R Z774 u111 111)⟩,Z2017,Z3246,(R (R Z5076 u14 14) u78 78)⟩,⟨⟨Z1031,(R Z7618 u104 104),Z1031,Z1031⟩,(R u45 (R u43 Z2383 43) 45),Z3545,(R (R Z5177 u14 14) u78 78)⟩⟩,⟨⟨⟨Z164,(R (R Z6819 u88 88) u92 92),Z164,Z164⟩,Z1371,Z2764,(R Z3898 u76 76)⟩,⟨⟨(R Z378 u16 16),(R Z7180 u16 16),(R Z378 u16 16),(R Z378 u16 16)⟩,(R u49 (R u1 Z1694 1) 49),Z2946,(R (R Z4767 u14 14) u78 78)⟩,⟨⟨Z920,(R Z7375 u16 16),Z920,Z920⟩,Z2058,(R u124 Z3308 124),(R (R (R (R Z5096 u14 14) u22 22) u78 78) u106 106)⟩,⟨⟨(R (R Z1142 u88 88) u94 94),(R (R Z7674 u88 88) u104 104),(R (R Z1142 u88 88) u94 94),(R (R Z1142 u88 88) u94 94)⟩,(R u113 Z2508 113),Z3619,(R (R Z5321 u22 22) u106 106)⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z6869 u104 104),(R u65 Z226 65),(R u65 Z226 65)⟩,(R Z1435 u60 60),Z2787,(R Z4120 u76 76)⟩,⟨⟨Z463,(R Z7291 u64 64),Z463,Z463⟩,Z1853,(R u43 Z3018 43),Z4879⟩,⟨⟨(R u87 Z969 87),Z7406,(R u87 Z969 87),(R u87 Z969 87)⟩,(R Z2177 u44 44),Z3382,(R (R (R Z5129 u14 14) u78 78) u100 100)⟩,⟨⟨(R (R u87 Z1197 87) u88 88),Z7798,(R (R u87 Z1197 87) u88 88),(R (R u87 Z1197 87) u88 88)⟩,(R u113 Z2549 113),Z3719,(R Z5639 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z5774 u106 106) u112 112),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1220,Z7810,Z1220,Z1220⟩,(R u113 Z2554 113),Z3756⟩,⟨⟨(R Z270 u22 22),(R Z6885 u16 16),(R Z270 u22 22),(R Z270 u22 22)⟩,(R u30 (R u29 Z1475 29) 30),Z2815,(R (R (R Z4132 u14 14) u22 22) u78 78)⟩,⟨⟨(R (R (R Z508 u76 76) u78 78) u106 106),(R (R Z7301 u16 16) u104 104),(R (R (R Z508 u76 76) u78 78) u106 106),(R (R (R Z508 u76 76) u78 78) u106 106)⟩,(R Z1863 u44 44),(R u124 (R (R Z3100 u92 92) u123 123) 124),(R (R (R Z4908 u14 14) u76 76) u78 78)⟩,⟨⟨(R Z986 u81 81),(R (R Z7428 u88 88) u104 104),(R Z986 u81 81),(R Z986 u81 81)⟩,(R u43 Z2222 43),Z3417,(R (R Z5134 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z6748 u16 16),(R u1 Z41 1),(R u1 Z41 1)⟩,(R (R Z1306 u81 81) u93 93),Z2647,Z3817⟩,⟨⟨(R Z321 u23 23),(R Z6979 u88 88),(R Z321 u23 23),(R Z321 u23 23)⟩,Z1591,Z2844,Z4224⟩,⟨⟨Z724,(R Z7329 u16 16),Z724,Z724⟩,Z1988,(R Z3207 u94 94),(R (R Z5063 u14 14) u78 78)⟩,⟨⟨Z1004,(R (R Z7506 u88 88) u104 104),Z1004,Z1004⟩,(R u109 Z2326 109),Z3496,(R (R (R Z5163 u14 14) u78 78) u100 100)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z6783 u92 92),(R u1 Z100 1),(R u1 Z100 1)⟩,(R (R Z1354 u92 92) u94 94),(R u113 Z2713 113),Z3873⟩,⟨⟨Z354,(R Z7111 u88 88),Z354,Z354⟩,(R u30 Z1636 30),(R Z2887 u104 104),(R (R (R Z4753 u14 14) u22 22) u78 78)⟩,⟨⟨(R (R (R Z825 u76 76) u78 78) u112 112),(R Z7350 u16 16),(R (R (R Z825 u76 76) u78 78) u112 112),(R (R (R Z825 u76 76) u78 78) u112 112)⟩,(R (R (R Z2044 u99 99) u104 104) u111 111),(R (R Z3262 u111 111) u123 123),(R (R (R Z5082 u14 14) u78 78) u106 106)⟩,⟨⟨(R (R Z1041 u88 88) u92 92),(R (R (R Z7646 u88 88) u92 92) u104 104),(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,(R (R Z2457 u16 16) u44 44),Z3575,(R (R (R Z5183 u14 14) u78 78) u112 112)⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),(R Z6826 u88 88),(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,(R (R Z1407 u75 75) u92 92),Z2774,Z4044⟩,⟨⟨Z390,(R Z7196 u104 104),Z390,Z390⟩,Z1754,(R Z2972 u60 60),(R Z4803 u22 22)⟩,⟨⟨Z927,(R (R Z7384 u16 16) u104 104),Z927,Z927⟩,Z2063,Z3322,(R (R Z5115 u14 14) u78 78)⟩,⟨⟨(R u87 Z1186 87),(R Z7679 u88 88),(R u87 Z1186 87),(R u87 Z1186 87)⟩,(R u113 Z2518 113),Z3656,Z5348⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5828 u112 112),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z1224 u22 22) u23 23),(R Z7820 u104 104),(R (R Z1224 u22 22) u23 23),(R (R Z1224 u22 22) u23 23)⟩,(R u113 Z2558 113),Z3761⟩,⟨⟨Z276,(R Z6895 u104 104),Z276,Z276⟩,(R u30 (R u29 Z1526 29) 30),(R u87 Z2820 87),(R (R (R Z4156 u14 14) u78 78) u100 100)⟩,⟨⟨(R u43 Z522 43),(R (R Z7308 u16 16) u88 88),(R u43 Z522 43),(R u43 Z522 43)⟩,(R u109 Z1918 109),(R u109 Z3134 109),(R (R (R Z4913 u14 14) u76 76) u78 78)⟩,⟨⟨Z992,(R Z7434 u92 92),Z992,Z992⟩,(R u45 Z2298 45),Z3437,(R (R Z5149 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z6766 u16 16),(R u65 Z62 65),(R u65 Z62 65)⟩,(R u30 Z1313 30),(R u124 Z2663 124),Z3826⟩,⟨⟨(R u87 Z329 87),(R Z7015 u64 64),(R u87 Z329 87),(R u87 Z329 87)⟩,(R u87 Z1606 87),Z2852,(R Z4332 u22 22)⟩,⟨⟨(R Z749 u16 16),(R (R Z7336 u16 16) u88 88),(R Z749 u16 16),(R Z749 u16 16)⟩,(R Z1992 u104 104),Z3211,(R (R (R Z5067 u14 14) u78 78) u106 106)⟩,⟨⟨Z1008,(R Z7526 u92 92),Z1008,Z1008⟩,(R u45 Z2331 45),Z3505,(R (R (R Z5167 u14 14) u78 78) u112 112)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z6794 u88 88),(R u65 Z117 65),(R u65 Z117 65)⟩,(R (R Z1359 u92 92) u94 94),Z2748,Z3880⟩,⟨⟨Z360,(R Z7129 u92 92),Z360,Z360⟩,(R (R (R Z1673 u88 88) u92 92) u94 94),(R (R Z2891 u88 88) u104 104),(R (R (R Z4759 u14 14) u78 78) u100 100)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z7357 u16 16) u92 92),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,Z2050,Z3294,(R (R Z5087 u14 14) u78 78)⟩,⟨⟨(R u87 Z1071 87),(R (R (R Z7651 u64 64) u88 88) u92 92),(R u87 Z1071 87),(R u87 Z1071 87)⟩,(R u49 Z2491 49),Z3589,(R (R Z5189 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z6843 u92 92),(R u1 Z195 1),(R u1 Z195 1)⟩,(R (R Z1412 u75 75) u123 123),Z2778,(R Z4076 u76 76)⟩,⟨⟨(R (R Z404 u88 88) u104 104),(R Z7238 u92 92),(R (R Z404 u88 88) u104 104),(R (R Z404 u88 88) u104 104)⟩,(R (R Z1781 u100 100) u106 106),(R u124 Z2983 124),Z4828⟩,⟨⟨(R Z934 u81 81),(R Z7388 u16 16),(R Z934 u81 81),(R Z934 u81 81)⟩,Z2067,Z3341,(R (R Z5120 u14 14) u78 78)⟩,⟨⟨(R u87 Z1190 87),(R Z7689 u92 92),(R u87 Z1190 87),(R u87 Z1190 87)⟩,(R u49 Z2525 49),Z3682,(R Z5450 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z6715 u16 16),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1278,(R (R Z7836 u64 64) u104 104),Z1278,Z1278⟩,(R u49 Z2588 49),Z3765⟩,⟨⟨Z289,(R (R Z6926 u16 16) u104 104),Z289,Z289⟩,(R u29 Z1573 29),(R u87 Z2828 87),(R (R (R Z4171 u14 14) u78 78) u112 112)⟩,⟨⟨(R (R Z588 u16 16) u44 44),(R (R Z7319 u16 16) u64 64),(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,Z1962,(R u109 Z3145 109),(R (R (R Z4917 u14 14) u76 76) u78 78)⟩,⟨⟨Z996,(R (R Z7447 u92 92) u104 104),Z996,Z996⟩,(R u45 Z2309 45),Z3464,(R (R Z5153 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z6771 u16 16),(R u65 Z66 65),(R u65 Z66 65)⟩,(R u30 Z1320 30),(R u124 Z2672 124),Z3842⟩,⟨⟨(R u87 Z336 87),(R Z7055 u16 16),(R u87 Z336 87),(R u87 Z336 87)⟩,(R u87 Z1616 87),(R Z2861 u64 64),(R Z4596 u100 100)⟩,⟨⟨Z758,(R (R Z7340 u16 16) u88 88),Z758,Z758⟩,Z1997,(R Z3236 u64 64),(R (R Z5072 u14 14) u78 78)⟩,⟨⟨Z1018,(R (R Z7556 u64 64) u104 104),Z1018,Z1018⟩,(R u45 Z2337 45),Z3519,(R (R (R Z5173 u14 14) u78 78) u112 112)⟩⟩,⟨⟨⟨Z159,Z6811,Z159,Z159⟩,Z1365,(R Z2759 u22 22),Z3884⟩,⟨⟨Z369,(R Z7161 u104 104),Z369,Z369⟩,(R (R (R Z1677 u88 88) u92 92) u94 94),(R u113 Z2928 113),(R (R (R Z4763 u14 14) u78 78) u112 112)⟩,⟨⟨(R Z905 u22 22),(R Z7370 u16 16),(R Z905 u22 22),(R Z905 u22 22)⟩,Z2055,(R u124 Z3301 124),(R (R (R (R Z5093 u14 14) u22 22) u78 78) u100 100)⟩,⟨⟨Z1128,(R Z7668 u88 88),Z1128,Z1128⟩,(R u49 Z2499 49),Z3613,Z5257⟩⟩,⟨⟨⟨(R u1 Z213 1),Z6858,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1421,Z2782,(R (R Z4100 u76 76) u106 106)⟩,⟨⟨(R u65 Z440 65),(R (R Z7256 u64 64) u92 92),(R u65 Z440 65),(R u65 Z440 65)⟩,Z1807,(R Z2997 u106 106),(R (R Z4871 u100 100) u112 112)⟩,⟨⟨(R Z959 u23 23),(R Z7399 u88 88),(R Z959 u23 23),(R Z959 u23 23)⟩,Z2174,Z3375,(R (R Z5125 u14 14) u78 78)⟩,⟨⟨(R u87 Z1194 87),(R Z7744 u92 92),(R u87 Z1194 87),(R u87 Z1194 87)⟩,(R u49 Z2530 49),Z3708,Z5615⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u81 81),(R Z6732 u16 16),(R (R u65 Z34 65) u81 81),(R (R u65 Z34 65) u81 81)⟩,⟨Z1296,(R (R Z7842 u64 64) u104 104),Z1296,Z1296⟩,(R u113 Z2605 113),Z3810⟩,⟨⟨(R Z297 u78 78),(R (R Z6972 u88 88) u92 92),(R Z297 u78 78),(R Z297 u78 78)⟩,Z1579,Z2834,(R (R Z4188 u14 14) u78 78)⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z7324 u16 16),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,Z1976,(R Z3179 u64 64),(R (R Z5057 u14 14) u78 78)⟩,⟨⟨Z1000,Z7466,Z1000,Z1000⟩,(R u109 Z2315 109),Z3489,(R (R (R Z5158 u14 14) u78 78) u100 100)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z6777 u16 16),(R u65 Z70 65),(R u65 Z70 65)⟩,Z1327,(R u49 Z2688 49),Z3854⟩,⟨⟨(R u87 Z345 87),(R (R Z7062 u16 16) u104 104),(R u87 Z345 87),(R u87 Z345 87)⟩,Z1625,Z2867,(R Z4696 u112 112)⟩,⟨⟨(R (R Z775 u75 75) u111 111),(R Z7346 u16 16),(R (R Z775 u75 75) u111 111),(R (R Z775 u75 75) u111 111)⟩,Z2018,Z3252,(R (R Z5078 u14 14) u78 78)⟩,⟨⟨(R (R Z1036 u88 88) u92 92),(R (R Z7622 u64 64) u104 104),(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,(R u45 (R u43 Z2393 43) 45),Z3546,(R (R (R (R Z5178 u14 14) u78 78) u106 106) u112 112)⟩⟩,⟨⟨⟨Z173,(R Z6821 u88 88),Z173,Z173⟩,Z1383,Z2768,(R (R Z3980 u14 14) u78 78)⟩,⟨⟨(R Z379 u16 16),(R Z7183 u16 16),(R Z379 u16 16),(R Z379 u16 16)⟩,(R u113 (R u65 Z1714 65) 113),Z2965,Z4787⟩,⟨⟨Z921,(R (R Z7376 u16 16) u64 64),Z921,Z921⟩,Z2059,(R Z3314 u112 112),(R (R (R (R Z5097 u14 14) u22 22) u78 78) u112 112)⟩,⟨⟨(R (R Z1143 u88 88) u94 94),(R (R Z7675 u88 88) u104 104),(R (R Z1143 u88 88) u94 94),(R (R Z1143 u88 88) u94 94)⟩,(R u113 Z2509 113),Z3620,(R Z5323 u22 22)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z6870 u104 104),(R u65 Z232 65),(R u65 Z232 65)⟩,(R u30 (R u29 Z1467 29) 30),Z2795,(R (R Z4124 u14 14) u78 78)⟩,⟨⟨Z474,(R Z7294 u16 16),Z474,Z474⟩,Z1856,(R u124 Z3089 124),(R Z4894 u112 112)⟩,⟨⟨Z970,(R Z7410 u64 64),Z970,Z970⟩,(R Z2178 u44 44),Z3385,(R (R Z5130 u14 14) u78 78)⟩,⟨⟨(R (R u87 Z1198 87) u88 88),(R Z7802 u64 64),(R (R u87 Z1198 87) u88 88),(R (R u87 Z1198 87) u88 88)⟩,(R u113 Z2550 113),Z3722,Z5665⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17776 ok17776)
