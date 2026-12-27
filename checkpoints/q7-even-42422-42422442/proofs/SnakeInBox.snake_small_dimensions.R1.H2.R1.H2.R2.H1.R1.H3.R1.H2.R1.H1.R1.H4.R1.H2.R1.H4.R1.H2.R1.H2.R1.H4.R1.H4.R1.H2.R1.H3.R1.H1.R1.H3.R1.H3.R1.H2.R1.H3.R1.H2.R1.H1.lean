import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1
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
private def s29230 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3490079) (lf 57349) (lf 57349)) (node (lf 3959676955) (lf 9371783738148436525072) (lf 3959676955) (lf 3959676955)) (node (lf 483381) (lf 116007604043784) (lf 483381) (lf 483381)) (node (lf 1663131) (lf 1153051256375050252) (lf 1663131) (lf 1663131))) (node (node (lf 40133852274697) (lf 3424597) (lf 40133852274697) (lf 40133852274697)) (node (lf 15503646887) (lf 837756396002181150) (lf 15503646887) (lf 15503646887)) (node (lf 8486430125394151096454) (lf 950373881590972452) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7315693605) (lf 801737501433020464) (lf 7315693605) (lf 7315693605))) (node (node (lf 113810124972175) (lf 878301993096364056) (lf 113810124972175) (lf 113810124972175)) (node (lf 130853696225422) (lf 864791188308672556) (lf 130853696225422) (lf 130853696225422)) (node (lf 130306960629901) (lf 8559919828922833928200) (lf 130306960629901) (lf 130306960629901)) (node (lf 69826438291535) (lf 8707800041680603316260) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 5704425477) (lf 954868679756480547) (lf 5704425477) (lf 5704425477)) (node (lf 1098979476296319140) (lf 139650191573046) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 9002984002601856041108) (lf 9002677717688710758412) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1153058959936815324) (lf 1153049060304551992) (lf 1153058959936815324) (lf 1153058959936815324)))) (node (node (node (lf 1597575) (lf 3260715) (lf 1597575) (lf 1597575)) (node (lf 8191075032088930599054) (lf 711652306961285144) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 1581121) (lf 1004399483322499084) (lf 1581121) (lf 1581121)) (node (lf 794719) (lf 936836693356052500) (lf 794719) (lf 794719))) (node (node (lf 7379382255801213173892) (lf 3228003) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 31338833158153) (lf 105563719991326) (lf 31338833158153) (lf 31338833158153)) (node (lf 128106595147973) (lf 950360687853895722) (lf 128106595147973) (lf 128106595147973)) (node (lf 7047274567) (lf 1098979474886524984) (lf 7047274567) (lf 7047274567))) (node (node (lf 44533509398543) (lf 13087522846) (lf 44533509398543) (lf 44533509398543)) (node (lf 92487031319406406334308386) (lf 954873077803057196) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 8781650092566125297862) (lf 140748226887688) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 2007157) (lf 828753595062485030) (lf 2007157) (lf 2007157))) (node (node (lf 1677910035) (lf 1144026468625399884) (lf 1677910035) (lf 1677910035)) (node (lf 828762948696850582) (lf 139650460008506) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 1728663) (lf 6567779557548658819084) (lf 1728663) (lf 1728663)) (lf 17249067233))) (node (node (node (lf 4630814725) (lf 3195197) (lf 4630814725) (lf 4630814725)) (node (lf 1008894837821472912) (lf 954846689523761176) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 581699) (lf 950352989795991572) (lf 581699) (lf 581699)) (node (lf 9445746397716005191888) (lf 8707655917696434176020) (lf 9445746397716005191888) (lf 9445746397716005191888))) (node (node (lf 13624270987) (lf 3375481) (lf 13624270987) (lf 13624270987)) (node (lf 26941055131685) (lf 1144013269854748712) (lf 26941055131685) (lf 26941055131685)) (node (lf 5302231115) (lf 1004410480854859824) (lf 5302231115) (lf 5302231115)) (node (lf 7047028777) (lf 6567806592340562624548) (lf 7047028777) (lf 7047028777))) (node (node (lf 97317584773263) (lf 360483) (lf 97317584773263) (lf 97317584773263)) (node (lf 8929061900174174208146) (lf 100067638165556) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 114912858317001) (lf 1153014972222357512) (lf 114912858317001) (lf 114912858317001)) (node (lf 16577880247) (lf 828755794085740586) (lf 16577880247) (lf 16577880247))) (node (node (lf 1253401) (lf 7822104113566684741648) (lf 1253401) (lf 1253401)) (node (lf 31339638497305) (lf 139650862661696) (lf 31339638497305) (lf 31339638497305)) (node (lf 729161) (lf 7231889365801174908940) (lf 729161) (lf 729161)) (lf 3211529))) (node (node (node (lf 2617368583) (lf 3375433) (lf 2617368583) (lf 2617368583)) (node (lf 88255274414894044227608610) (lf 7822320290746845429784) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 125908377182341) (lf 122607358967856) (lf 125908377182341) (lf 125908377182341)) (node (lf 1925351) (lf 140748495519780) (lf 1925351) (lf 1925351))) (node (node (lf 918813498284261508) (lf 878285499884830736) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 7315234853) (lf 13422362664) (lf 7315234853) (lf 7315234853)) (node (lf 100344827885064449117683724) (lf 1071972722139840568) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 16846266603) (lf 8560090981101837107236) (lf 16846266603) (lf 16846266603))) (node (node (lf 7674638256168252850312) (lf 878304194132918326) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 64325255864357) (lf 7084387493895012302902) (lf 64325255864357) (lf 64325255864357)) (node (lf 679955) (lf 8560226073697495678984) (lf 679955) (lf 679955)) (node (lf 2089211) (lf 1062946276330946608) (lf 2089211) (lf 2089211))) (node (node (lf 101715631349897) (lf 837748699420786704) (lf 101715631349897) (lf 101715631349897)) (node (lf 1531963) (lf 123159530176596) (lf 1531963) (lf 1531963)) (node (lf 1007691) (lf 1153019370537369612) (lf 1007691) (lf 1007691)) (lf 3293461)))) (node (node (node (node (lf 90119) (lf 3227941) (lf 90119) (lf 90119)) (node (lf 12550627475) (lf 7822284257551779889168) (lf 12550627475) (lf 12550627475)) (node (lf 434221) (lf 1044957718224109576) (lf 434221) (lf 434221)) (node (lf 6510321749) (lf 87970460188686) (lf 6510321749) (lf 6510321749))) (node (node (lf 79791760605864921497911300) (lf 3424599) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 31338833174565) (lf 1144001175226777630) (lf 31338833174565) (lf 31338833174565)) (node (lf 40136939708425) (lf 1062972118612672548) (lf 40136939708425) (lf 40136939708425)) (node (lf 15906709733) (lf 1044931881311469616) (lf 15906709733) (lf 15906709733))) (node (node (lf 13892706443) (lf 927848735823216664) (lf 13892706443) (lf 13892706443)) (node (lf 26941055115281) (lf 954863182198259756) (lf 26941055115281) (lf 26941055115281)) (node (lf 8707854109071898132620) (lf 6493893499862860808200) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 140203773452495) (lf 1153049058962374692) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 117108257235091) (lf 1008913531800387648) (lf 117108257235091) (lf 117108257235091)) (node (lf 1499191) (lf 7822284280641524072506) (lf 1499191) (lf 1499191)) (node (lf 729111) (lf 765699906978791436) (lf 729111) (lf 729111)) (node (lf 137455329968348) (lf 1153051260133146692) (lf 137455329968348) (lf 137455329968348)))) (node (node (node (lf 1335443) (lf 3162419) (lf 1335443) (lf 1335443)) (node (lf 999886538786652302) (lf 810731499300388888) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 4362543153) (lf 950340894765252622) (lf 4362543153) (lf 4362543153)) (node (lf 1843423) (lf 6567779561946705330196) (lf 1843423) (lf 1843423))) (node (node (lf 900803498022609028) (lf 3178857) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 57728186064937) (lf 9371873817837565493278) (lf 57728186064937) (lf 57728186064937)) (node (lf 114912455598217) (lf 950373881993625642) (lf 114912455598217) (lf 114912455598217)) (node (lf 6912794663) (lf 1062957274937262148) (lf 6912794663) (lf 6912794663))) (node (node (lf 44533509398537) (lf 116561319460904) (lf 44533509398537) (lf 44533509398537)) (node (lf 102816619602099) (lf 1144026463994478636) (lf 102816619602099) (lf 102816619602099)) (node (lf 8781650092016033906830) (lf 7674584199774221926408) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 13724904574675183108148) (lf 8560226090190170095654) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 2080563219) (lf 1008922877850550356) (lf 2080563219) (lf 2080563219)) (node (lf 1107986675685179542) (lf 7600977398250670227520) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 2023623) (lf 8560027917512914272268) (lf 2023623) (lf 2023623)) (lf 141304291655872))) (node (node (node (lf 13221568645) (lf 3440961) (lf 13221568645) (lf 13221568645)) (node (lf 1008911880453030032) (lf 7084360455804573614104) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 1663171) (lf 116008409350164) (lf 1663171) (lf 1663171)) (node (lf 9445746397715736690848) (lf 1153029266679037972) (lf 9445746397715736690848) (lf 9445746397715736690848))) (node (node (lf 1155085) (lf 3473785) (lf 1155085) (lf 1155085)) (node (lf 24741897609229) (lf 12214255656) (lf 24741897609229) (lf 24741897609229)) (node (lf 15772262603) (lf 1062965522348212272) (lf 15772262603) (lf 15772262603)) (node (lf 128108541542600) (lf 8560054952304818077732) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 114908697043081) (lf 139646432804899) (lf 114908697043081) (lf 114908697043081)) (node (lf 31339638579237) (lf 7379562419573154644020) (lf 31339638579237) (lf 31339638579237)) (node (lf 114912858284177) (lf 7674638242969750470664) (lf 114912858284177) (lf 114912858284177)) (node (lf 1144050111280365750) (lf 1153029268155433002) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 10330573011789929414664) (lf 86871082516496) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 4362543129) (lf 116561655005256) (lf 4362543129) (lf 4362543129)) (node (lf 14564368585) (lf 9002776796880513089548) (lf 14564368585) (lf 14564368585)) (lf 3391755))) (node (node (node (lf 11208302727) (lf 3244363) (lf 11208302727) (lf 11208302727)) (node (lf 125906229436549) (lf 113259898847256) (lf 125906229436549) (lf 125906229436549)) (node (lf 8412670172895966150788) (lf 127557510103144) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1990891) (lf 1044926383753330726) (lf 1990891) (lf 1990891))) (node (node (lf 1171471) (lf 864780748316999696) (lf 1171471) (lf 1171471)) (node (lf 11879669903) (lf 15033172008) (lf 11879669903) (lf 11879669903)) (node (lf 114912724082885) (lf 140752455336016) (lf 114912724082885) (lf 114912724082885)) (node (lf 16040943819) (lf 828752495550857252) (lf 16040943819) (lf 16040943819))) (node (node (lf 10403094675) (lf 1008913531129298998) (lf 10403094675) (lf 10403094675)) (node (lf 64324987297813) (lf 7379562420672666271798) (lf 64324987297813) (lf 64324987297813)) (node (lf 1728659) (lf 1153035862943596552) (lf 1728659) (lf 1728659)) (node (lf 17114816755) (lf 8707746005082144538672) (lf 17114816755) (lf 17114816755))) (node (node (lf 6789122479188201341064) (lf 9664036880) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 3959840811) (lf 950340894362599432) (lf 3959840811) (lf 3959840811)) (node (lf 1827037) (lf 8707691942095406694412) (lf 1827037) (lf 1827037)) (lf 3473689)))) (node (node (node (node (lf 1106053) (lf 3211559) (lf 1106053) (lf 1106053)) (node (lf 1279072873453092876) (lf 109960827043856) (lf 1279072873453092876) (lf 1279072873453092876)) (node (lf 69823350956091) (lf 1004380791624548364) (lf 69823350956091) (lf 69823350956091)) (node (lf 761941) (lf 1153018271159943182) (lf 761941) (lf 761941))) (node (node (lf 84122371432583) (lf 3318163) (lf 84122371432583) (lf 84122371432583)) (node (lf 26940786663433) (lf 7084369466302363254814) (lf 26940786663433) (lf 26940786663433)) (node (lf 57729259970569) (lf 1004399485067329574) (lf 57729259970569) (lf 57729259970569)) (node (lf 16443613413) (lf 936846589766008882) (lf 16443613413) (lf 16443613413))) (node (node (lf 13892837519) (lf 10939990040) (lf 13892837519) (lf 13892837519)) (node (lf 1369129474381414440) (lf 864793387331960876) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 44535523106831) (lf 1153002877594271752) (lf 44535523106831) (lf 44535523106831)) (node (lf 1144045712696983758) (lf 8560054953404329705510) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 117110136316053) (lf 13087801408) (lf 117110136316053) (lf 117110136316053)) (node (lf 34638307680295) (lf 109963645616186) (lf 34638307680295) (lf 34638307680295)) (node (lf 103367511432038938879508502) (lf 87970325970956) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 14093884496544902398014) (lf 1153051260938453072) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 1409359877) (lf 3309875) (lf 1409359877) (lf 1409359877)) (node (lf 106113677910161) (lf 954846689523728408) (lf 106113677910161) (lf 106113677910161)) (node (lf 141300197695649) (lf 950352989393338382) (lf 141300197695649) (lf 141300197695649)) (node (lf 1843297) (lf 6494001592850987663380) (lf 1843297) (lf 1843297))) (node (node (lf 2885804043) (lf 3244397) (lf 2885804043) (lf 2885804043)) (node (lf 10994520700901422022666) (lf 9371954882630858309662) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 128107132035209) (lf 1062965521945559082) (lf 128107132035209) (lf 128107132035209)) (node (lf 15638257831) (lf 140753058922600) (lf 15638257831) (lf 15638257831))) (node (node (lf 10035389090457605734408) (lf 100066497314860) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 133603213615283) (lf 14227767340) (lf 133603213615283) (lf 133603213615283)) (node (lf 44535523155985) (lf 6494001586253917896712) (lf 44535523155985) (lf 44535523155985)) (node (lf 16443547829) (lf 7231916403891613597738) (lf 16443547829) (lf 16443547829))) (node (node (lf 10671562903) (lf 15033172003) (lf 10671562903) (lf 10671562903)) (node (lf 3825655861) (lf 9371864829330008408128) (lf 3825655861) (lf 3825655861)) (node (lf 1777753) (lf 6494001588452941152268) (lf 1777753) (lf 1777753)) (lf 3227907))) (node (node (node (lf 11074183301) (lf 3178821) (lf 11074183301) (lf 11074183301)) (node (lf 417827) (lf 7084369463003828371480) (lf 417827) (lf 417827)) (node (lf 97926681115941660810297348) (lf 1071972719723921428) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 942183) (lf 792723705108496420) (lf 942183) (lf 942183))) (node (node (lf 5167521805) (lf 3219847) (lf 5167521805) (lf 5167521805)) (node (lf 59926403964941) (lf 12482723880) (lf 59926403964941) (lf 59926403964941)) (node (lf 1679437) (lf 140752455073840) (lf 1679437) (lf 1679437)) (node (lf 1925227) (lf 792723698531827748) (lf 1925227) (lf 1925227))) (node (node (lf 97317584773257) (lf 837768497676632116) (lf 97317584773257) (lf 97317584773257)) (node (lf 7852171315) (lf 109963242962996) (lf 7852171315) (lf 7852171315)) (node (lf 123709085556881) (lf 7674647250169005228040) (lf 123709085556881) (lf 123709085556881)) (node (lf 1693418338862825528) (lf 1153051258388316202) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 101715631349911) (lf 864770297587630096) (lf 101715631349911) (lf 101715631349911)) (node (lf 101717107974297) (lf 116561923440716) (lf 101717107974297) (lf 101717107974297)) (node (lf 14564270233) (lf 792710504392294412) (lf 14564270233) (lf 14564270233)) (lf 3375377))) (node (node (node (lf 13355835527) (lf 3440973) (lf 13355835527) (lf 13355835527)) (node (lf 1026919682161262724) (lf 139648178307096) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 5302181895) (lf 1004393987374891044) (lf 5302181895) (lf 5302181895)) (node (lf 1990819) (lf 828755800662409258) (lf 1990819) (lf 1990819))) (node (node (lf 43432789794827) (lf 954870333050617872) (lf 43432789794827) (lf 43432789794827)) (node (lf 16040468623) (lf 837768490630152236) (lf 16040468623) (lf 16040468623)) (node (lf 112713566560397) (lf 5239505895649074839560) (lf 112713566560397) (lf 112713566560397)) (node (lf 9224444023324234301610) (lf 1153022670682914852) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 7748434236364146507923) (lf 13087719478) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 99517816152213) (lf 9371810780636921724982) (lf 99517816152213) (lf 99517816152213)) (node (lf 102762089264516544363790356) (lf 7674485122781442850828) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16846250171) (lf 9003056039848619868208) (lf 16846250171) (lf 16846250171))) (node (node (lf 7969822190145161576584) (lf 6863008529720864587792) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 138001260109995) (lf 950350789967396872) (lf 138001260109995) (lf 138001260109995)) (node (lf 1810587) (lf 8707745985290935238668) (lf 1810587) (lf 1810587)) (lf 3391773)))) (node (node (node (node (lf 1597573) (lf 3326247) (lf 1597573) (lf 1597573)) (node (lf 10551960982613777399822) (lf 116557896908816) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 34638576148511) (lf 1004392886252634124) (lf 34638576148511) (lf 34638576148511)) (node (lf 1843421) (lf 765699907515662356) (lf 1843421) (lf 1843421))) (node (node (lf 110510650499205) (lf 3490145) (lf 110510650499205) (lf 110510650499205)) (node (lf 57727112241161) (lf 7084387480700872769566) (lf 57727112241161) (lf 57727112241161)) (node (lf 99135754527523827993837576) (lf 140752454991910) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 16443547813) (lf 936849888300892216) (lf 16443547813) (lf 16443547813))) (node (node (lf 26939175854093) (lf 878301993499017246) (lf 26939175854093) (lf 26939175854093)) (node (lf 12886352016) (lf 12482723884) (lf 12886352016) (lf 12886352016)) (node (lf 100948774286038799349235726) (lf 828750301493657608) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16443662515) (lf 6789203551122010554406) (lf 16443662515) (lf 16443662515))) (node (node (lf 954862087250813074) (lf 1144024269602144328) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 93696104730989123407757334) (lf 116560715481146) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 2023641) (lf 1098966279404814348) (lf 2023641) (lf 2023641)) (lf 1153061709118619870))) (node (node (node (lf 2483134469) (lf 3178809) (lf 2483134469) (lf 2483134469)) (node (lf 123705863905425) (lf 810731499300421656) (lf 123705863905425) (lf 123705863905425)) (node (lf 140750441873568) (lf 140752454795278) (lf 140750441873568) (lf 140750441873568)) (node (lf 1585320401457348688) (lf 8707628896098669903892) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 11476770955) (lf 3195253) (lf 11476770955) (lf 11476770955)) (node (lf 10994736881380117200906) (lf 837768490630152232) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 8560262138234951729288) (lf 140752455024682) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 15503777959) (lf 6789149506826970382372) (lf 15503777959) (lf 15503777959))) (node (node (lf 114908697059469) (lf 109964249595948) (lf 114908697059469) (lf 114908697059469)) (node (lf 133602945163411) (lf 17046683692) (lf 133602945163411) (lf 133602945163411)) (node (lf 53331750395977) (lf 8560036922513145774088) (lf 53331750395977) (lf 53331750395977)) (node (lf 1040503) (lf 9002803834970951778346) (lf 1040503) (lf 1040503))) (node (node (lf 12282159251) (lf 17046683683) (lf 12282159251) (lf 12282159251)) (node (lf 3825655849) (lf 8265096213702441074752) (lf 3825655849) (lf 3825655849)) (node (lf 5973385241) (lf 6494019602851450667020) (lf 5973385241) (lf 5973385241)) (lf 3293443))) (node (node (node (lf 1105927) (lf 3293509) (lf 1105927) (lf 1105927)) (node (lf 1466531) (lf 102264782405656) (lf 1466531) (lf 1466531)) (node (lf 112713432342661) (lf 122606553661476) (lf 112713432342661) (lf 112713432342661)) (node (lf 1925349) (lf 936838893184614436) (lf 1925349) (lf 1925349))) (node (node (lf 112709673787531) (lf 3408255) (lf 112709673787531) (lf 112709673787531)) (node (lf 3288702989) (lf 1008911876090232872) (lf 3288702989) (lf 3288702989)) (node (lf 59928820162573) (lf 1004410481391730744) (lf 59928820162573) (lf 59928820162573)) (node (lf 7449960523) (lf 8707655926492527198244) (lf 7449960523) (lf 7449960523))) (node (node (lf 6493974569610265067656) (lf 1008913530995081268) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 3825639461) (lf 116560312827956) (lf 3825639461) (lf 3825639461)) (node (lf 1008921229322190992) (lf 8560117987306438590472) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 2056315) (lf 8560118009296671146032) (lf 2056315) (lf 2056315))) (node (node (lf 119307817394325) (lf 9664004112) (lf 119307817394325) (lf 119307817394325)) (node (lf 864792845495992472) (lf 116562057658446) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 761883) (lf 8707655913298387664908) (lf 761883) (lf 761883)) (lf 3522833))) (node (node (node (lf 1122313) (lf 3440975) (lf 1122313) (lf 1122313)) (node (lf 10847144904496058220550) (lf 10603528222) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 13490512007) (lf 1004399484933111844) (lf 13490512007) (lf 13490512007)) (node (lf 7852597349) (lf 1044928582776586282) (lf 7852597349) (lf 7852597349))) (node (node (lf 87420906365063) (lf 878288798956634136) (lf 87420906365063) (lf 87420906365063)) (node (lf 16040386703) (lf 1008905279020367916) (lf 16040386703) (lf 16040386703)) (node (lf 130306155323533) (lf 6272523563778688778248) (lf 130306155323533) (lf 130306155323533)) (node (lf 15906726093) (lf 7674728330355460833316) (lf 15906726093) (lf 15906726093))) (node (node (lf 1677893637) (lf 12483584058) (lf 1677893637) (lf 1677893637)) (node (lf 134702591025317) (lf 9371873831031705026614) (lf 134702591025317) (lf 134702591025317)) (node (lf 134704470204565) (lf 6272559594774731063308) (lf 134704470204565) (lf 134704470204565)) (node (lf 17248985325) (lf 1044932977064656946) (lf 17248985325) (lf 17248985325))) (node (node (lf 221203) (lf 9371765723749927010320) (lf 221203) (lf 221203)) (node (lf 137451504222362) (lf 1004399483054063624) (lf 137451504222362) (lf 137451504222362)) (node (lf 1728715) (lf 9002947933666353479692) (lf 1728715) (lf 1728715)) (lf 3359007))))) (node (node (node (node (node (lf 90117) (lf 3522847) (lf 90117) (lf 90117)) (node (lf 10671579283) (lf 7379562399781945344016) (lf 10671579283) (lf 10671579283)) (node (lf 483373) (lf 122604673810440) (lf 483373) (lf 483373)) (node (lf 2056347) (lf 1153055654421626892) (lf 2056347) (lf 2056347))) (node (node (lf 40134926016521) (lf 3473749) (lf 40134926016521) (lf 40134926016521)) (node (lf 127005875298439) (lf 918821190502809630) (lf 127005875298439) (lf 127005875298439)) (node (lf 1646665) (lf 1004417077119418404) (lf 1646665) (lf 1646665)) (node (lf 7852564549) (lf 828759099197292592) (lf 7852564549) (lf 7852564549))) (node (node (lf 13892722831) (lf 878307490654584856) (lf 13892722831) (lf 13892722831)) (node (lf 130853293572238) (lf 900819985864507436) (lf 130853293572238) (lf 130853293572238)) (node (lf 8707854109071898132676) (lf 8707493781512778776584) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 140203773485263) (lf 1153035864822644772) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 5704687637) (lf 954868685058244672) (lf 5704687637) (lf 5704687637)) (node (lf 1098979476296319124) (lf 7379562422871689527354) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 9003002017000365523092) (lf 1153002877862707212) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 140754267570412) (lf 1044942872669356094) (lf 140754267570412) (lf 140754267570412)))) (node (node (node (lf 1204363) (lf 3326251) (lf 1204363) (lf 1204363)) (node (lf 999887088878043286) (lf 6862900447727854010392) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 4362592313) (lf 1004403881369075724) (lf 4362592313) (lf 4362592313)) (node (lf 778319) (lf 1062937482922655764) (lf 778319) (lf 778319))) (node (node (lf 900799099506311300) (lf 3260771) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 57728185999397) (lf 9371810767442782191646) (lf 57728185999397) (lf 57728185999397)) (node (lf 110514274869385) (lf 1004403883382341674) (lf 110514274869385) (lf 110514274869385)) (node (lf 7047274535) (lf 114359947362366) (lf 7047274535) (lf 7047274535))) (node (node (lf 26939175837705) (lf 1144021518340046878) (lf 26939175837705) (lf 26939175837705)) (node (lf 92487031301390908245950482) (lf 13422362668) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 8191291231262545068174) (lf 6125057697579801018376) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 7852679253) (lf 8560118003799113007142) (lf 7852679253) (lf 7852679253))) (node (node (lf 2080579607) (lf 954876383787122766) (lf 2080579607) (lf 2080579607)) (node (lf 1107986675685277862) (lf 7527172407557188288576) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 1827015) (lf 6789140486433576091660) (lf 1827015) (lf 1827015)) (lf 17249067201))) (node (node (node (lf 9463472261) (lf 3244349) (lf 9463472261) (lf 9463472261)) (node (lf 1008911880453079192) (lf 1008889885857513496) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 614467) (lf 1004399483859370004) (lf 614467) (lf 614467)) (node (lf 8302034753247350751392) (lf 9002812830075578630164) (lf 8302034753247350751392) (lf 8302034753247350751392))) (node (node (lf 11476885643) (lf 3408249) (lf 11476885643) (lf 11476885643)) (node (lf 3288703019) (lf 837769590141796392) (lf 3288703019) (lf 3288703019)) (node (lf 5302214667) (lf 950373882396278832) (lf 5302214667) (lf 5302214667)) (node (lf 13282128667113555558440) (lf 6789167521225479897124) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 114909770817679) (lf 1335340) (lf 114909770817679) (lf 114909770817679)) (node (lf 8929061901273685835922) (lf 7084387492795500675124) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 123709085573325) (lf 6789194527430081380360) (lf 123709085573325) (lf 123709085573325)) (node (lf 17114783975) (lf 8707691958588081111082) (lf 17114783975) (lf 17114783975))) (node (node (lf 31337759301641) (lf 8264825971336519286800) (lf 31337759301641) (lf 31337759301641)) (node (lf 3825639465) (lf 7822338331533634011208) (lf 3825639465) (lf 3825639465)) (node (lf 5973286937) (lf 7674611223571009454092) (lf 5973286937) (lf 5973286937)) (lf 3227913))) (node (node (node (lf 4764852231) (lf 3408201) (lf 4764852231) (lf 4764852231)) (node (lf 88255274378863047984037892) (lf 8265042148516679974936) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 7822338331541218279556) (lf 122607895838776) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1990887) (lf 792724804620124198) (lf 1990887) (lf 1990887))) (node (node (lf 112159850864778) (lf 107212047745040) (lf 112159850864778) (lf 112159850864778)) (node (lf 59926403915789) (lf 13690830888) (lf 59926403915789) (lf 59926403915789)) (node (lf 100344827939109294114947084) (lf 140751649833016) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 15906726091) (lf 8707664933691781955620) (lf 15906726091) (lf 15906726091))) (node (node (lf 1204243) (lf 878307492667850806) (lf 1204243) (lf 1204243)) (node (lf 3557072917) (lf 7600896327959819272246) (lf 3557072917) (lf 3557072917)) (node (lf 1745107) (lf 8707800026287440527368) (lf 1745107) (lf 1745107)) (node (lf 2056435) (lf 140749300023344) (lf 2056435) (lf 2056435))) (node (node (lf 119307817394313) (lf 900799095143497744) (lf 119307817394313) (lf 119307817394313)) (node (lf 4228341811) (lf 9371954912317672259668) (lf 4228341811) (lf 4228341811)) (node (lf 614427) (lf 828739301411323916) (lf 614427) (lf 614427)) (lf 3375385)))) (node (node (node (node (lf 155655) (lf 3260709) (lf 155655) (lf 155655)) (node (lf 12550627467) (lf 105562780467216) (lf 12550627467) (lf 12550627467)) (node (lf 1423172670513905708) (lf 1062965519663857672) (lf 1423172670513905708) (lf 1423172670513905708)) (node (lf 6510321741) (lf 140748226936846) (lf 6510321741) (lf 6510321741))) (node (node (lf 79791760605869319544422404) (lf 3490135) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 22542605918217) (lf 7822230222052832739358) (lf 22542605918217) (lf 22542605918217)) (node (lf 57729796874311) (lf 140752454975524) (lf 57729796874311) (lf 57729796874311)) (node (lf 16443580645) (lf 1062946279820984368) (lf 16443580645) (lf 16443580645))) (node (node (lf 10671480967) (lf 954870333587488792) (lf 10671480967) (lf 10671480967)) (node (lf 35737416605713) (lf 1008906378532012076) (lf 35737416605713) (lf 35737416605713)) (node (lf 8707854107422429315212) (lf 7674485120582419595272) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 17114718439) (lf 1153051257985663012) (lf 17114718439) (lf 17114718439))) (node (node (lf 117110136283283) (lf 12885426211) (lf 117110136283283) (lf 117110136283283)) (node (lf 34638441930803) (lf 8265006138411358617658) (lf 34638441930803) (lf 34638441930803)) (node (lf 974919) (lf 792721504743063564) (lf 974919) (lf 974919)) (node (lf 140753864851676) (lf 8707908152260916215888) (lf 140753864851676) (lf 140753864851676)))) (node (node (node (lf 1597587) (lf 3195187) (lf 1597587) (lf 1597587)) (node (lf 88521357598865) (lf 819738698689347608) (lf 88521357598865) (lf 88521357598865)) (node (lf 1441187619047669808) (lf 122606285078542) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1827023) (lf 6789140490831622602772) (lf 1827023) (lf 1827023))) (node (node (lf 1006739467) (lf 3211625) (lf 1006739467) (lf 1006739467)) (node (lf 57727649128457) (lf 116558836432926) (lf 57727649128457) (lf 57727649128457)) (node (lf 128107668906181) (lf 1004417077522071594) (lf 128107668906181) (lf 128107668906181)) (node (lf 16040927463) (lf 1044949473497514064) (lf 16040927463) (lf 16040927463))) (node (node (lf 10035389073414974177288) (lf 1597480) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 100617462112403) (lf 13825065004) (lf 100617462112403) (lf 100617462112403)) (node (lf 1712209) (lf 8560027915313891016712) (lf 1712209) (lf 1712209)) (node (lf 16443662549) (lf 1153035864956862502) (lf 16443662549) (lf 16443662549))) (node (node (lf 2080563207) (lf 14228414548) (lf 2080563207) (lf 2080563207)) (node (lf 1107986125593821334) (lf 7822338327135587500096) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1630359) (lf 8707601870102859120652) (lf 1630359) (lf 1630359)) (lf 3162371))) (node (node (node (lf 10000375941) (lf 3506497) (lf 10000375941) (lf 10000375941)) (node (lf 303139) (lf 7822230218754297856024) (lf 303139) (lf 303139)) (node (lf 1613893) (lf 950367283447365652) (lf 1613893) (lf 1613893)) (node (lf 843877) (lf 1153049057888632852) (lf 843877) (lf 843877))) (node (node (lf 1140957195) (lf 3506553) (lf 1140957195) (lf 1140957195)) (node (lf 59926403964965) (lf 1144014369366392872) (lf 59926403964965) (lf 59926403964965)) (node (lf 13758980235) (lf 1062972119417978928) (lf 13758980235) (lf 13758980235)) (node (lf 128108541542600) (lf 8707628904894762926116) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 97317584773261) (lf 139648916504620) (lf 97317584773261) (lf 97317584773261)) (node (lf 31339638579221) (lf 7527136372163099492404) (lf 31339638579221) (lf 31339638579221)) (node (lf 123709085573265) (lf 8560081958509419560968) (lf 123709085573265) (lf 123709085573265)) (node (lf 7986815033) (lf 1153035865225297962) (lf 7986815033) (lf 7986815033))) (node (node (lf 10330573028832560988180) (lf 810727101253877776) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 3825541145) (lf 123158724870216) (lf 3825541145) (lf 3825541145)) (node (lf 14564368537) (lf 1153014972490792972) (lf 14564368537) (lf 14564368537)) (lf 3244301))) (node (node (node (lf 13355786375) (lf 3342667) (lf 13355786375) (lf 13355786375)) (node (lf 98967120789636) (lf 8265096191712208519192) (lf 98967120789636) (lf 98967120789636)) (node (lf 1630279) (lf 127558315409512) (lf 1630279) (lf 1630279)) (node (lf 1925315) (lf 140748629737510) (lf 1925315) (lf 1925315))) (node (node (lf 17043571204107) (lf 878307490117713936) (lf 17043571204107) (lf 17043571204107)) (node (lf 16040468651) (lf 1144037459110920232) (lf 16040468651) (lf 16040468651)) (node (lf 130306155323595) (lf 140753059340392) (lf 130306155323595) (lf 130306155323595)) (node (lf 16040943787) (lf 8560118002699601379364) (lf 16040943787) (lf 16040943787))) (node (node (lf 12013707411) (lf 12214255651) (lf 12013707411) (lf 12013707411)) (node (lf 101716973740197) (lf 7527136373262611120182) (lf 101716973740197) (lf 101716973740197)) (node (lf 1744981) (lf 1153049057083326472) (lf 1744981) (lf 1744981)) (node (lf 17114816747) (lf 8560226095687728234544) (lf 17114816747) (lf 17114816747))) (node (node (lf 7969714099905612644488) (lf 1143993478645383184) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 34638576115755) (lf 116009215262728) (lf 34638576115755) (lf 34638576115755)) (node (lf 1810643) (lf 1153022669072302092) (lf 1810643) (lf 1810643)) (lf 3490073)))) (node (node (node (node (lf 1138821) (lf 3227943) (lf 1138821) (lf 1138821)) (node (lf 1302559) (lf 8265060158517142978576) (lf 1302559) (lf 1302559)) (node (lf 35738356211743) (lf 116009215295500) (lf 35738356211743) (lf 35738356211743)) (node (lf 761933) (lf 8707800029585975410702) (lf 761933) (lf 761933))) (node (node (lf 110510650499207) (lf 3375457) (lf 110510650499207) (lf 110510650499207)) (node (lf 57727649128487) (lf 7600878300367170224158) (lf 57727649128487) (lf 57727649128487)) (node (lf 57729796874249) (lf 1004403883113906214) (lf 57729796874249) (lf 57729796874249)) (node (lf 15906676933) (lf 1098976176351641650) (lf 15906676933) (lf 15906676933))) (node (node (lf 7600770206283894702214) (lf 10201096216) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 1369121227708629008) (lf 918836583665713196) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 61028331806735) (lf 738678308946083848) (lf 61028331806735) (lf 61028331806735)) (node (lf 1990771) (lf 6789194543922755797030) (lf 1990771) (lf 1990771))) (node (node (lf 117110136283269) (lf 1144021520621748288) (lf 117110136283269) (lf 117110136283269)) (node (lf 93696104730989123407855654) (lf 112162668904506) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1777875) (lf 882793497290637324) (lf 1777875) (lf 1777875)) (lf 14093884494345342271550))) (node (node (node (lf 2483101701) (lf 3359031) (lf 2483101701) (lf 2483101701)) (node (lf 123705863954577) (lf 1008889885857480728) (lf 123705863954577) (lf 123705863954577)) (node (lf 141300197630113) (lf 1004396184921784334) (lf 141300197630113) (lf 141300197630113)) (node (lf 12986944728738600517712) (lf 6567788569145960087572) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 80396297311661228071944203) (lf 3285391) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 10994736881380184383522) (lf 139648580960286) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 8560262142083443769540) (lf 1071972721200316458) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16040911047) (lf 1099008062188847212) (lf 16040911047) (lf 16040911047))) (node (node (lf 79724190736521) (lf 107214597963820) (lf 79724190736521) (lf 79724190736521)) (node (lf 133602810945683) (lf 1144030862041055276) (lf 133602810945683) (lf 133602810945683)) (node (lf 53331750412361) (lf 6567788562548890320904) (lf 53331750412361) (lf 53331750412361)) (node (lf 16443416757) (lf 7674638261661448142890) (lf 16443416757) (lf 16443416757))) (node (node (lf 10268893319) (lf 15033720928) (lf 10268893319) (lf 10268893319)) (node (lf 35737953558553) (lf 8265069192104676802624) (lf 35737953558553) (lf 35737953558553)) (node (lf 6510288981) (lf 8560036924712169029644) (lf 6510288981) (lf 6510288981)) (lf 3252619))) (node (node (node (lf 13221666949) (lf 3195205) (lf 13221666949) (lf 13221666949)) (node (lf 1351843) (lf 7822239225953552613400) (lf 1351843) (lf 1351843)) (node (lf 97926681115943859833552900) (lf 1098994317488193556) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 942187) (lf 801730904363253796) (lf 942187) (lf 942187))) (node (node (lf 42334217707533) (lf 3416479) (lf 42334217707533) (lf 42334217707533)) (node (lf 3288703013) (lf 1144016568389681192) (lf 3288703013) (lf 3288703013)) (node (lf 42336231399437) (lf 950360688390766642) (lf 42336231399437) (lf 42336231399437)) (node (lf 7449976939) (lf 7231916400593078714404) (lf 7449976939) (lf 7449976939))) (node (node (lf 114909770817673) (lf 878307492533633076) (lf 114909770817673) (lf 114909770817673)) (node (lf 29140480991253) (lf 112162266251316) (lf 29140480991253) (lf 29140480991253)) (node (lf 123709085524113) (lf 8560090965708674318344) (lf 123709085524113) (lf 123709085524113)) (node (lf 1693418338862694456) (lf 1153055656434892842) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 101715094462601) (lf 927820693310341136) (lf 101715094462601) (lf 101715094462601)) (node (lf 106115288719513) (lf 123158993305676) (lf 106115288719513) (lf 106115288719513)) (node (lf 761939) (lf 7231916387398939181068) (lf 761939) (lf 761939)) (lf 3408145))) (node (node (node (lf 11208417415) (lf 3457357) (lf 11208417415) (lf 11208417415)) (node (lf 1368103) (lf 837756396002148382) (lf 1368103) (lf 1368103)) (node (lf 98531217785703672605851654) (lf 950352990869733412) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 8929278100447367282850) (lf 93469226287146) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 9961593089371192508422) (lf 1008913528579162128) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 11476983951) (lf 864790088797028396) (lf 11476983951) (lf 11476983951)) (node (lf 130305886871693) (lf 720652915320127496) (lf 130305886871693) (lf 130305886871693)) (node (lf 1941613) (lf 1044925280483262500) (lf 1941613) (lf 1941613))) (node (node (lf 1220629) (lf 1144021519950659638) (lf 1220629) (lf 1220629)) (node (lf 134702322573477) (lf 109963377180726) (lf 134702322573477) (lf 134702322573477)) (node (lf 102762974726248130400632852) (lf 1152999579327774732) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 17249034485) (lf 1153049059767681072) (lf 17249034485) (lf 17249034485))) (node (node (lf 7969822190145161560200) (lf 7084369458605781860368) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 102816283967642) (lf 1004393985495842824) (lf 102816283967642) (lf 102816283967642)) (node (lf 1827019) (lf 1153029266142167052) (lf 1827019) (lf 1827019)) (lf 3440925)))) (node (node (node (node (lf 1138823) (lf 3162411) (lf 1138823) (lf 1138823)) (node (lf 10551960982613777367054) (lf 123154966773776) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 69823216705591) (lf 950352989259120652) (lf 69823216705591) (lf 69823216705591)) (node (lf 14832804045) (lf 792721505279934484) (lf 14832804045) (lf 14832804045))) (node (node (lf 110511187370117) (lf 3514795) (lf 110511187370117) (lf 110511187370117)) (node (lf 31339370061861) (lf 102265185058846) (lf 31339370061861) (lf 31339370061861)) (node (lf 99135754527527676485877768) (lf 950356289807319082) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 15369543845) (lf 1044936279357980728) (lf 15369543845) (lf 15369543845))) (node (node (lf 44531361898509) (lf 878307491057238046) (lf 44531361898509) (lf 44531361898509)) (node (lf 1466419) (lf 1144016568389681196) (lf 1466419) (lf 1466419)) (node (lf 100949364644900102929465358) (lf 936836692550746120) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16577880243) (lf 801731997298212902) (lf 16577880243) (lf 16577880243))) (node (node (lf 954862087049461892) (lf 954875284275494988) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 101717107957927) (lf 9371900854828492554298) (lf 101717107957927) (lf 101717107957927)) (node (lf 1777815) (lf 140748226920460) (lf 1777815) (lf 1777815)) (lf 1153061709118554334))) (node (node (node (lf 4630618117) (lf 3277113) (lf 4630618117) (lf 4630618117)) (node (lf 123708011454617) (lf 819738698689380376) (lf 123708011454617) (lf 123708011454617)) (node (lf 140750441808032) (lf 116009215361044) (lf 140750441808032) (lf 140750441808032)) (node (lf 1585320401457315920) (lf 1153014973027663892) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 13624254603) (lf 3277173) (lf 13624254603) (lf 13624254603)) (node (lf 12550758539) (lf 864790088797028392) (lf 12550758539) (lf 12550758539)) (node (lf 8560262142083443769480) (lf 1004403883784994864) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 9076870068535266164902) (lf 8560036937906308562980) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 88520417992841) (lf 112163272884268) (lf 88520417992841) (lf 88520417992841)) (node (lf 6863008549520194945170) (lf 6863008549512073887796) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 44535388905489) (lf 1153012773199069192) (lf 44535388905489) (lf 44535388905489)) (node (lf 974903) (lf 1153018273038991402) (lf 974903) (lf 974903))) (node (node (lf 10671546503) (lf 17046683715) (lf 10671546503) (lf 10671546503)) (node (lf 3825655833) (lf 116561118134336) (lf 3825655833) (lf 3825655833)) (node (lf 6510288969) (lf 6567806579146423091212) (lf 6510288969) (lf 6510288969)) (lf 3318163))) (node (node (node (lf 1006706695) (lf 3342661) (lf 1006706695) (lf 1006706695)) (node (lf 1351717) (lf 7527136356769936703512) (lf 1351717) (lf 1351717)) (node (lf 125908377215173) (lf 122606687879206) (lf 125908377215173) (lf 125908377215173)) (node (lf 1990885) (lf 1044925284241702948) (lf 1990885) (lf 1990885))) (node (node (lf 112709673787525) (lf 3441023) (lf 112709673787525) (lf 112709673787525)) (node (lf 7315267629) (lf 12885426216) (lf 7315267629) (lf 7315267629)) (node (lf 59928551661581) (lf 1004417078461595704) (lf 59928551661581) (lf 59928551661581)) (node (lf 7449960491) (lf 1153018272636338212) (lf 7449960491) (lf 7449960491))) (node (node (lf 7674566190327676371080) (lf 13087703092) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 3825639445) (lf 9371900851529957670964) (lf 3825639445) (lf 3825639445)) (node (lf 1008921229322158224) (lf 1153022668803866632) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 8523833459) (lf 8707691961886615994416) (lf 8523833459) (lf 8523833459))) (node (node (lf 101715094446217) (lf 1143993478645350416) (lf 101715094446217) (lf 101715094446217)) (node (lf 101717040857240) (lf 123159127523406) (lf 101717040857240) (lf 101717040857240)) (node (lf 680011) (lf 9002803818478277361676) (lf 680011) (lf 680011)) (lf 3358995))) (node (node (node (lf 13745036271623) (lf 3457359) (lf 13745036271623) (lf 13745036271623)) (node (lf 88859811120682653817520134) (lf 1144001175226744862) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 15503843527) (lf 1004403882979688484) (lf 15503843527) (lf 15503843527)) (node (lf 7047258181) (lf 1062942981286101034) (lf 7047258181) (lf 7047258181))) (node (node (lf 9731956871) (lf 107212584583192) (lf 9731956871) (lf 9731956871)) (node (lf 96768433111182) (lf 12080021548) (lf 96768433111182) (lf 96768433111182)) (node (lf 130306960629957) (lf 6493884492663606050824) (lf 130306960629957) (lf 130306960629957)) (node (lf 15906676941) (lf 8560172045895129923620) (lf 15906676941) (lf 15906676941))) (node (node (lf 3556974613) (lf 13087752250) (lf 3556974613) (lf 3556974613)) (node (lf 134702591025301) (lf 116560447045686) (lf 134702591025301) (lf 134702591025301)) (node (lf 9003002018649834406084) (lf 6493920523659648335884) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 17248985309) (lf 8560226096787239862322) (lf 17248985309) (lf 17248985309))) (node (node (lf 221195) (lf 7084387473004291375120) (lf 221195) (lf 221195)) (node (lf 1126002723126591642) (lf 950357387037261832) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 2056403) (lf 1153035863212032012) (lf 2056403) (lf 2056403)) (lf 3408159))))) (node (node (node (node (node (lf 155653) (lf 3178789) (lf 155653) (lf 155653)) (node (lf 10671579275) (lf 7527136352371890192400) (lf 10671579275) (lf 10671579275)) (node (lf 532533) (lf 950373879711924232) (lf 532533) (lf 532533)) (node (lf 9224371956932425629850) (lf 792721504877281294) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 40134926082057) (lf 3539285) (lf 40134926082057) (lf 40134926082057)) (node (lf 1035927981061849222) (lf 954849988058644510) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 44535120453701) (lf 1044957720103157796) (lf 44535120453701) (lf 44535120453701)) (node (lf 7852564517) (lf 882802294725836848) (lf 7852564517) (lf 7852564517))) (node (node (lf 10671480971) (lf 900827138058944536) (lf 10671480971) (lf 10671480971)) (node (lf 1450033) (lf 918834384642424876) (lf 1450033) (lf 1450033)) (node (lf 8117504253868195217548) (lf 1152998479547695112) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 17114718443) (lf 8707908128071660404772) (lf 17114718443) (lf 17114718443))) (node (node (lf 83418980840614172431630340) (lf 954868679756505152) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1098977826827436180) (lf 7527136375461634375738) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 729159) (lf 738678309214519308) (lf 729159) (lf 729159)) (node (lf 140754267570396) (lf 8707800059272789360708) (lf 140754267570396) (lf 140754267570396)))) (node (node (node (lf 1335435) (lf 3178801) (lf 1335435) (lf 1335435)) (node (lf 999887088878043278) (lf 7822131139562495524888) (lf 999887088878043278) (lf 999887088878043278)) (node (lf 4362592305) (lf 1062965519932293132) (lf 4362592305) (lf 4362592305)) (node (lf 1040479) (lf 1098966279941685268) (lf 1040479) (lf 1040479))) (node (node (lf 900803497552822404) (lf 3309923) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 57727112224777) (lf 109961766567966) (lf 57727112224777) (lf 57727112224777)) (node (lf 128107132035271) (lf 116009885745194) (lf 128107132035271) (lf 128107132035271)) (node (lf 7449927751) (lf 129753110380606) (lf 7449927751) (lf 7449927751))) (node (node (lf 44531361882121) (lf 107214463729704) (lf 44531361882121) (lf 44531361882121)) (node (lf 92487031319405306755432466) (lf 954875276826345516) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 8781650092566125297806) (lf 6493992579054663139336) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 7852564565) (lf 1153022670817132582) (lf 7852564565) (lf 7852564565))) (node (node (lf 1677910023) (lf 1008919579315667022) (lf 1677910023) (lf 1677910023)) (node (lf 1107986675685277846) (lf 7600959383852160712768) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 2023647) (lf 738667308863750156) (lf 2023647) (lf 2023647)) (lf 141304358772929))) (node (node (node (lf 10000343173) (lf 3350935) (lf 10000343173) (lf 10000343173)) (node (lf 1008911880453079184) (lf 10200907800) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 1614019) (lf 950357387842568212) (lf 1614019) (lf 1614019)) (node (lf 9445746397716005191840) (lf 9002839851673342902292) (lf 9445746397716005191840) (lf 9445746397716005191840))) (node (node (lf 13624500363) (lf 3424633) (lf 13624500363) (lf 13624500363)) (node (lf 26941055131661) (lf 864791188308672552) (lf 26941055131661) (lf 26941055131661)) (node (lf 99740291179273090748661770) (lf 1004417077924724784) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 128108541542600) (lf 765702100767555620) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 88520417976457) (lf 548908) (lf 88520417976457) (lf 88520417976457)) (node (lf 1482805) (lf 7822257255745224917044) (lf 1482805) (lf 1482805)) (node (lf 114912858316945) (lf 792708305369038856) (lf 114912858316945) (lf 114912858316945)) (node (lf 17114783927) (lf 1044928579018145834) (lf 17114783927) (lf 17114783927))) (node (node (lf 31337759285257) (lf 83572547584016) (lf 31337759285257) (lf 31337759285257)) (node (lf 3825639449) (lf 112163608428616) (lf 3825639449) (lf 3825639449)) (node (lf 729113) (lf 8560054939110678544396) (lf 729113) (lf 729113)) (lf 3293449))) (node (node (node (lf 9597689991) (lf 3424585) (lf 9597689991) (lf 9597689991)) (node (lf 88255274414891845003001860) (lf 109961363914776) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 8412634141899923931268) (lf 14161281086) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1892547) (lf 828753601639153702) (lf 1892547) (lf 1892547))) (node (node (lf 112159649513604) (lf 878300893047848976) (lf 112159649513604) (lf 112159649513604)) (node (lf 7315234829) (lf 13825065000) (lf 7315234829) (lf 7315234829)) (node (lf 100344827939107644646129676) (lf 140752455139384) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 15906726059) (lf 9002812838871671652388) (lf 15906726059) (lf 15906726059))) (node (node (lf 3422724115) (lf 918841538581725238) (lf 3422724115) (lf 3422724115)) (node (lf 7852171301) (lf 102266795671606) (lf 7852171301) (lf 7852171301)) (node (lf 1728707) (lf 8781587002582412951560) (lf 1728707) (lf 1728707)) (node (lf 2056427) (lf 7674728336952530599984) (lf 2056427) (lf 2056427))) (node (node (lf 119309428072601) (lf 954842291477250064) (lf 119309428072601) (lf 119309428072601)) (node (lf 4228341803) (lf 139652204838996) (lf 4228341803) (lf 4228341803)) (node (lf 1007643) (lf 7231952416195958210572) (lf 1007643) (lf 1007643)) (lf 3408153)))) (node (node (node (node (lf 548883) (lf 3309861) (lf 548883) (lf 548883)) (node (lf 837756402512576650) (lf 9371810759746200797200) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 35738356244535) (lf 1071972718918615048) (lf 35738356244535) (lf 35738356244535)) (node (lf 794717) (lf 1153012773601722382) (lf 794717) (lf 794717))) (node (node (lf 79791760605869320014209030) (lf 3359067) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 57727112241189) (lf 98966650126366) (lf 57727112241189) (lf 57727112241189)) (node (lf 57729796874309) (lf 950352991003951142) (lf 57729796874309) (lf 57729796874309)) (node (lf 15638241477) (lf 1098975076840013872) (lf 15638241477) (lf 15638241477))) (node (node (lf 113810124955783) (lf 1008913529116033048) (lf 113810124955783) (lf 113810124955783)) (node (lf 35737416572945) (lf 12214255660) (lf 35737416572945) (lf 35737416572945)) (node (lf 8707854109071898083468) (lf 1152999579059339272) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16040911055) (lf 6567806593440074252326) (lf 16040911055) (lf 16040911055))) (node (node (lf 99516071190661) (lf 12886237248) (lf 99516071190661) (lf 99516071190661)) (node (lf 31339772796967) (lf 105565599039546) (lf 31339772796967) (lf 31339772796967)) (node (lf 581655) (lf 801728703997820940) (lf 581655) (lf 581655)) (node (lf 2089087) (lf 1153049061915164752) (lf 2089087) (lf 2089087)))) (node (node (node (lf 7158066364012550996100) (lf 3227955) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 106113677910169) (lf 837753097467265048) (lf 106113677910169) (lf 106113677910169)) (node (lf 106115288670369) (lf 1004392886386851854) (lf 106115288670369) (lf 106115288670369)) (node (lf 2089183) (lf 8560027921910960783380) (lf 2089183) (lf 2089183))) (node (node (lf 2885787659) (lf 3309929) (lf 2885787659) (lf 2885787659)) (node (lf 57728185999369) (lf 9371900839435329765406) (lf 57728185999369) (lf 57728185999369)) (node (lf 128106595131529) (lf 1044951123436044330) (lf 128106595131529) (lf 128106595131529)) (node (lf 16577798375) (lf 1062963872007028816) (lf 16577798375) (lf 16577798375))) (node (node (lf 10035389090457605750796) (lf 98966985670700) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 133602945179827) (lf 1144027563506122796) (lf 133602945179827) (lf 133602945179827)) (node (lf 44535523156041) (lf 8707601867903835865096) (lf 44535523156041) (lf 44535523156041)) (node (lf 16443662517) (lf 1153049059096592422) (lf 16443662517) (lf 16443662517))) (node (node (lf 3691241495) (lf 14228676692) (lf 3691241495) (lf 3691241495)) (node (lf 1515577) (lf 8265060184905422045248) (lf 1515577) (lf 1515577)) (node (lf 2023575) (lf 1153011673955860492) (lf 2023575) (lf 2023575)) (lf 3187075))) (node (node (node (lf 11074117765) (lf 3522881) (lf 11074117765) (lf 11074117765)) (node (lf 319523) (lf 98966247473176) (lf 319523) (lf 319523)) (node (lf 46734412161093) (lf 1044951121959649300) (lf 46734412161093) (lf 46734412161093)) (node (lf 876645) (lf 747687708834709540) (lf 876645) (lf 876645))) (node (node (lf 1140957189) (lf 3539321) (lf 1140957189) (lf 1140957189)) (node (lf 3020251149) (lf 864793387331960872) (lf 3020251149) (lf 3020251149)) (node (lf 13893197963) (lf 1099000916437008432) (lf 13893197963) (lf 13893197963)) (node (lf 15638249672) (lf 1153014974101405732) (lf 15638249672) (lf 15638249672))) (node (node (lf 114909770817677) (lf 139651063988268) (lf 114909770817677) (lf 114909770817677)) (node (lf 3557187621) (lf 7822284277342989189172) (lf 3557187621) (lf 3557187621)) (node (lf 123709085556937) (lf 8707655911099364409352) (lf 123709085556937) (lf 123709085556937)) (node (lf 7852597305) (lf 8707908131370195288106) (lf 7852597305) (lf 7852597305))) (node (node (lf 10330573028832560988168) (lf 819734300642836496) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 94298575369917379513745432) (lf 139651399532616) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 15101272265) (lf 6567833600744187363340) (lf 15101272265) (lf 15101272265)) (lf 3293453))) (node (node (node (lf 10134610055) (lf 3375437) (lf 10134610055) (lf 10134610055)) (node (lf 125356406513826) (lf 116558433779736) (lf 125356406513826) (lf 125356406513826)) (node (lf 5302198343) (lf 129756533358700) (lf 5302198343) (lf 5302198343)) (node (lf 1925283) (lf 792727003643379754) (lf 1925283) (lf 1925283))) (node (node (lf 17043571204103) (lf 900827137522073616) (lf 17043571204103) (lf 17043571204103)) (node (lf 11879637135) (lf 17046683688) (lf 11879637135) (lf 11879637135)) (node (lf 114912724082829) (lf 140753059438696) (lf 114912724082829) (lf 114912724082829)) (node (lf 16846250155) (lf 8707691955289546227748) (lf 16846250155) (lf 16846250155))) (node (node (lf 12013723795) (lf 12215148598) (lf 12013723795) (lf 12013723795)) (node (lf 101716973740181) (lf 7822284278442500816950) (lf 101716973740181) (lf 101716973740181)) (node (lf 64327135043605) (lf 720654015100207116) (lf 64327135043605) (lf 64327135043605)) (node (lf 17114816699) (lf 8707800048277673082928) (lf 17114816699) (lf 17114816699))) (node (node (lf 7969822190145161576596) (lf 7084360451406527102992) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 94905178124557991190806554) (lf 122606285029384) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1810635) (lf 1062926485121646604) (lf 1810635) (lf 1810635)) (lf 3522841)))) (node (node (node (node (lf 1204357) (lf 3260711) (lf 1204357) (lf 1204357)) (node (lf 10551960965571011592206) (lf 112159850332176) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 69823350956087) (lf 122606285062156) (lf 69823350956087) (lf 69823350956087)) (node (lf 15101305045) (lf 738678309751390228) (lf 15101305045) (lf 15101305045))) (node (node (lf 110511187370119) (lf 3408225) (lf 110511187370119) (lf 110511187370119)) (node (lf 31338833174537) (lf 100066161770526) (lf 31338833174537) (lf 31338833174537)) (node (lf 99135754527527676485877828) (lf 1044957720237375526) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 15906676901) (lf 140749435043890) (lf 15906676901) (lf 15906676901))) (node (node (lf 1187857) (lf 13087473688) (lf 1187857) (lf 1187857)) (node (lf 1369129474381414416) (lf 954865381221548076) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 61028197556295) (lf 765699906710355976) (lf 61028197556295) (lf 61028197556295)) (node (lf 7852679219) (lf 8560081975002093977638) (lf 7852679219) (lf 7852679219))) (node (node (lf 810731505810817156) (lf 954873085252239432) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 93696104730989123407855638) (lf 113262180548666) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1827033) (lf 936836692819181580) (lf 1827033) (lf 1827033)) (lf 141304358985967))) (node (node (node (lf 4630585349) (lf 3424567) (lf 4630585349) (lf 4630585349)) (node (lf 123708011454623) (lf 10200875032) (lf 123708011454623) (lf 123708011454623)) (node (lf 106115221553312) (lf 1004403881503293454) (lf 106115221553312) (lf 106115221553312)) (node (lf 12986944728738600517712) (lf 1153012774004375572) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 9597722763) (lf 3482023) (lf 9597722763) (lf 9597722763)) (node (lf 10994736873683535806474) (lf 105557411594280) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 7969930299079227113608) (lf 1098994318964588586) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16040911015) (lf 140753327358060) (lf 16040911015) (lf 16040911015))) (node (node (lf 88520417992845) (lf 102265520603180) (lf 88520417992845) (lf 88520417992845)) (node (lf 102816619585683) (lf 15033172012) (lf 102816619585683) (lf 102816619585683)) (node (lf 44535523123217) (lf 6789149491433807593480) (lf 44535523123217) (lf 44535523123217)) (node (lf 1103514964915290292) (lf 8560081977201117233194) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 12282175639) (lf 15033983072) (lf 12282175639) (lf 12282175639)) (node (lf 4362543159) (lf 113262583201856) (lf 4362543159) (lf 4362543159)) (node (lf 5973385289) (lf 8707610877302113878028) (lf 5973385289) (lf 5973385289)) (lf 3260675))) (node (node (node (lf 13221798021) (lf 3227973) (lf 13221798021) (lf 13221798021)) (node (lf 1368227) (lf 100065759117336) (lf 1368227) (lf 1368227)) (node (lf 117111747322053) (lf 140751649538068) (lf 117111747322053) (lf 117111747322053)) (node (lf 106994141370981130044981282) (lf 828752502127525924) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 5167751181) (lf 3359103) (lf 5167751181) (lf 5167751181)) (node (lf 26941055082509) (lf 918839882200645672) (lf 26941055082509) (lf 26941055082509)) (node (lf 59928820162629) (lf 1071972721737187378) (lf 59928820162629) (lf 59928820162629)) (node (lf 8255283307) (lf 7674638258362913259556) (lf 8255283307) (lf 8255283307))) (node (node (lf 114910844559497) (lf 918841538447507508) (lf 114910844559497) (lf 114910844559497)) (node (lf 64324987412517) (lf 7822347327737772490804) (lf 64324987412517) (lf 64324987412517)) (node (lf 1008921229322191048) (lf 828737102388068360) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 1693418338057388088) (lf 1153019372953288752) (lf 1693418338057388088) (lf 1693418338057388088))) (node (node (lf 88520954912905) (lf 954842291477217296) (lf 88520954912905) (lf 88520954912905)) (node (lf 106115288703129) (lf 139651667968076) (lf 106115288703129) (lf 106115288703129)) (node (lf 761931) (lf 7674638245168773726220) (lf 761931) (lf 761931)) (lf 3440913))) (node (node (node (lf 13356032135) (lf 3539277) (lf 13356032135) (lf 13356032135)) (node (lf 10846928731713944436742) (lf 864777994169024542) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 13893181639) (lf 1004396186398179364) (lf 13893181639) (lf 13893181639)) (node (lf 1876069) (lf 882798996190953514) (lf 1876069) (lf 1876069))) (node (node (lf 87420906365067) (lf 10939924496) (lf 87420906365067) (lf 87420906365067)) (node (lf 16040419495) (lf 927840484519739436) (lf 16040419495) (lf 16040419495)) (node (lf 130306155323589) (lf 6051162634893771505672) (lf 130306155323589) (lf 130306155323589)) (node (lf 1639370194860933164) (lf 1062939679261179940) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 1677893651) (lf 878307492936286266) (lf 1677893651) (lf 1677893651)) (node (lf 134702322573461) (lf 112162400469046) (lf 134702322573461) (lf 134702322573461)) (node (lf 134704738771093) (lf 720657313635139596) (lf 134704738771093) (lf 134704738771093)) (node (lf 17249034477) (lf 9003074054247129382960) (lf 17249034477) (lf 17249034477))) (node (node (lf 1269787) (lf 8264961079325340647440) (lf 1269787) (lf 1269787)) (node (lf 137451504287914) (lf 950352988990685192) (lf 137451504287914) (lf 137451504287914)) (node (lf 2056415) (lf 8560226075896518934540) (lf 2056415) (lf 2056415)) (lf 3473693)))) (node (node (node (node (lf 1204359) (lf 3195179) (lf 1204359) (lf 1204359)) (node (lf 88521357615247) (lf 9371954874934276915216) (lf 88521357615247) (lf 88521357615247)) (node (lf 69823216705567) (lf 1004396184787566604) (lf 69823216705567) (lf 69823216705567)) (node (lf 1810645) (lf 801728704534691860) (lf 1810645) (lf 1810645))) (node (node (lf 110511187435657) (lf 3539297) (lf 110511187435657) (lf 110511187435657)) (node (lf 26940786647049) (lf 9371783745845017919518) (lf 26940786647049) (lf 26940786647049)) (node (lf 99135754527527676485861384) (lf 1004399485335765034) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1892455) (lf 1062950677867495480) (lf 1892455) (lf 1892455))) (node (node (lf 26939175854089) (lf 954870333990141982) (lf 26939175854089) (lf 26939175854089)) (node (lf 32439284441139) (lf 12885426220) (lf 32439284441139) (lf 32439284441139)) (node (lf 100949364644900102929432590) (lf 1044923083607834632) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16846315699) (lf 7674647266661679644710) (lf 16846315699) (lf 16846315699))) (node (node (lf 954862087250813060) (lf 1008918479804039244) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 101717107957911) (lf 123157785346106) (lf 101717107957911) (lf 101717107957911)) (node (lf 1728711) (lf 6272631652368769122316) (lf 1728711) (lf 1728711)) (lf 1153061708850118878))) (node (node (node (lf 2483200005) (lf 3391803) (lf 2483200005) (lf 2483200005)) (node (lf 123708011454609) (lf 837753097467297816) (lf 123708011454609) (lf 123708011454609)) (node (lf 1597507) (lf 950349691261059092) (lf 1597507) (lf 1597507)) (node (lf 141302345441441) (lf 6789194534027151147028) (lf 141302345441441) (lf 141302345441441))) (node (node (lf 10403045515) (lf 3309941) (lf 10403045515) (lf 10403045515)) (node (lf 15772115115) (lf 900818886352863272) (lf 15772115115) (lf 15772115115)) (node (lf 8560262142083443753096) (lf 122607358165040) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 1908841) (lf 1153012775078117412) (lf 1908841) (lf 1908841))) (node (node (lf 97316511015049) (lf 116561319460908) (lf 97316511015049) (lf 97316511015049)) (node (lf 8929061901273753084066) (lf 7084369478396991160372) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 53331750395921) (lf 6494019600652427411464) (lf 53331750395921) (lf 53331750395921)) (node (lf 8523800631) (lf 8560090984400371990570) (lf 8523800631) (lf 8523800631))) (node (node (lf 12282224791) (lf 17047249022) (lf 12282224791) (lf 12282224791)) (node (lf 35737953542169) (lf 9371900858127027437632) (lf 35737953542169) (lf 35737953542169)) (node (lf 794713) (lf 6789167508031340363788) (lf 794713) (lf 794713)) (lf 3326211))) (node (node (node (lf 2617319431) (lf 3211591) (lf 2617319431) (lf 2617319431)) (node (lf 29140078370853) (lf 7822284261949826400280) (lf 29140078370853) (lf 29140078370853)) (node (lf 117111478853765) (lf 116009886548010) (lf 117111478853765) (lf 117111478853765)) (node (lf 1876163) (lf 1062939682751217700) (lf 1876163) (lf 1876163))) (node (node (lf 79174300680324) (lf 3506559) (lf 79174300680324) (lf 79174300680324)) (node (lf 59926672416781) (lf 1144019866924613672) (lf 59926672416781) (lf 59926672416781)) (node (lf 100344827939109294114947140) (lf 1044957721445335096) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7181262891) (lf 801730897786585124) (lf 7181262891) (lf 7181262891))) (node (node (lf 7674638247921714299016) (lf 1144021519816441908) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 7852204085) (lf 123157382692916) (lf 7852204085) (lf 7852204085)) (node (lf 1008921229187940496) (lf 936823494652968968) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 8523833451) (lf 1153022671488221232) (lf 8523833451) (lf 8523833451))) (node (node (lf 119307280490633) (lf 810727101253910544) (lf 119307280490633) (lf 119307280490633)) (node (lf 105565532897432) (lf 9371954909019137376334) (lf 105565532897432) (lf 105565532897432)) (node (lf 1007699) (lf 1153018271025725452) (lf 1007699) (lf 1007699)) (lf 3391763))) (node (node (node (lf 13745036271621) (lf 3375445) (lf 13745036271621) (lf 13745036271621)) (node (lf 10847144912192639614982) (lf 810734797835304990) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 13893165191) (lf 122606552858660) (lf 13893165191) (lf 13893165191)) (node (lf 7047258149) (lf 1098971778305130538) (lf 7047258149) (lf 7047258149))) (node (node (lf 113809185431687) (lf 107212584615960) (lf 113809185431687) (lf 113809185431687)) (node (lf 130853696258214) (lf 1144013269854748716) (lf 130853696258214) (lf 130853696258214)) (node (lf 121509793800333) (lf 630578718783406088) (lf 121509793800333) (lf 121509793800333)) (node (lf 130307833233612) (lf 8707745998485074772004) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 5704458261) (lf 900827140743299136) (lf 5704458261) (lf 5704458261)) (node (lf 134702322458773) (lf 123157516910646) (lf 134702322458773) (lf 134702322458773)) (node (lf 8117540287063797563540) (lf 7674512144379207122956) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 17248919773) (lf 936849882932035640) (lf 17248919773) (lf 17248919773))) (node (node (lf 483355) (lf 7527109330774125920272) (lf 483355) (lf 483355)) (node (lf 4362559533) (lf 950360685572194312) (lf 4362559533) (lf 4362559533)) (node (lf 1728667) (lf 1153049057351761932) (lf 1728667) (lf 1728667)) (lf 3440927))))) (node (node (node (node (node (lf 548869) (lf 3195173) (lf 548869) (lf 548869)) (node (lf 12550660251) (lf 7600923328666862616592) (lf 12550660251) (lf 12550660251)) (node (lf 532525) (lf 1004417075240370184) (lf 532525) (lf 532525)) (node (lf 1810525) (lf 828750301896310798) (lf 1810525) (lf 1810525))) (node (node (lf 79791760533807327459983364) (lf 3359063) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 26940786663461) (lf 10603560990) (lf 26940786663461) (lf 26940786663461)) (node (lf 57729259987013) (lf 1062965521542905892) (lf 57729259987013) (lf 57729259987013)) (node (lf 6778560549) (lf 936845490254381104) (lf 6778560549) (lf 6778560549))) (node (node (lf 113810124955787) (lf 918841536568459288) (lf 113810124955787) (lf 113810124955787)) (node (lf 35737416605737) (lf 927841584031383596) (lf 35737416605737) (lf 35737416605737)) (node (lf 8707800064226900869260) (lf 720654014831771656) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16040943823) (lf 9003056033251550101540) (lf 16040943823) (lf 16040943823))) (node (node (lf 99516071190675) (lf 954870336271843392) (lf 99516071190675) (lf 99516071190675)) (node (lf 1098979476296204436) (lf 7600923351756606799930) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 974937) (lf 747685508469276684) (lf 974937) (lf 974937)) (node (lf 140754267504860) (lf 1153035866970128452) (lf 140754267504860) (lf 140754267504860)))) (node (node (node (lf 1597579) (lf 3211569) (lf 1597579) (lf 1597579)) (node (lf 999887088878010510) (lf 86871619387416) (lf 999887088878010510) (lf 999887088878010510)) (node (lf 35738356228145) (lf 140752454778892) (lf 35738356228145) (lf 35738356228145)) (node (lf 778271) (lf 140748226986004) (lf 778271) (lf 778271))) (node (node (lf 900803498022609030) (lf 3342691) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 31339370061833) (lf 112160789856286) (lf 31339370061833) (lf 31339370061833)) (node (lf 128106595147913) (lf 950367284923760682) (lf 128106595147913) (lf 128106595147913)) (node (lf 7449927719) (lf 17181179966) (lf 7449927719) (lf 7449927719))) (node (node (lf 44533509398541) (lf 100066497314856) (lf 44533509398541) (lf 44533509398541)) (node (lf 92487031319406406267060242) (lf 13690830892) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 8781650092566125265038) (lf 7231862342004387381256) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 7852433461) (lf 1153029267886997542) (lf 7852433461) (lf 7852433461))) (node (node (lf 3691192343) (lf 13826023502) (lf 3691192343) (lf 3691192343)) (node (lf 9076626847213796245654) (lf 109964048269376) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1826967) (lf 7674584201973245181964) (lf 1826967) (lf 1826967)) (lf 17248821441))) (node (node (node (lf 11074084997) (lf 3375425) (lf 11074084997) (lf 11074084997)) (node (lf 8265006124671624741008) (lf 1143997876691894296) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 1630403) (lf 950360686377500692) (lf 1630403) (lf 1630403)) (node (lf 9445746397716005126304) (lf 1153022669609173012) (lf 9445746397716005126304) (lf 9445746397716005126304))) (node (node (lf 7453250302387237781643) (lf 3449251) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 3020251173) (lf 927841584031383592) (lf 3020251173) (lf 3020251173)) (node (lf 13893214411) (lf 1044957720908464176) (lf 13893214411) (lf 13893214411)) (node (lf 15638249700) (lf 7674611236765148987428) (lf 15638249700) (lf 15638249700))) (node (node (lf 97316510998665) (lf 1597484) (lf 97316510998665) (lf 97316510998665)) (node (lf 3825639475) (lf 102266661453876) (lf 3825639475) (lf 3825639475)) (node (lf 123709085573321) (lf 7231916385199915925512) (lf 123709085573321) (lf 123709085573321)) (node (lf 16577781943) (lf 1062942977796063274) (lf 16577781943) (lf 16577781943))) (node (node (lf 10330428896601853558792) (lf 711647908646338576) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 4362543145) (lf 113263120072776) (lf 4362543145) (lf 4362543145)) (node (lf 15101272277) (lf 8707628891700623392780) (lf 15101272277) (lf 15101272277)) (lf 3326217))) (node (node (node (lf 10134560903) (lf 3457353) (lf 10134560903) (lf 10134560903)) (node (lf 88255274414894044026257412) (lf 112160387203096) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 8412670170696942895236) (lf 14966587454) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1892515) (lf 936839992696242214) (lf 1892515) (lf 1892515))) (node (node (lf 112159850864772) (lf 878301992559493136) (lf 112159850864772) (lf 112159850864772)) (node (lf 11879669927) (lf 14227767336) (lf 11879669927) (lf 11879669927)) (node (lf 100344827939109294114897932) (lf 17181696062) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16846282987) (lf 1153019372147982372) (lf 16846282987) (lf 16846282987))) (node (node (lf 82814444134824463330082835) (lf 954870335600754742) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 7852171285) (lf 9371783759039157452854) (lf 7852171285) (lf 7852171285)) (node (lf 1990867) (lf 9002947931467330224136) (lf 1990867) (lf 1990867)) (node (lf 2056379) (lf 8560172052492199690288) (lf 2056379) (lf 2056379))) (node (node (lf 119309428007049) (lf 1008885487811002384) (lf 119309428007049) (lf 119309428007049)) (node (lf 8254906427) (lf 139653010145376) (lf 8254906427) (lf 8254906427)) (node (lf 104576584825608356753915930) (lf 7674674273965792755724) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3424537)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3162407) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 172045) (lf 7822320286348798918672) (lf 172045) (lf 172045)) (node (lf 35738356244511) (lf 140752454746120) (lf 35738356244511) (lf 35738356244511)) (node (lf 6241820749) (lf 7674638246268285353998) (lf 6241820749) (lf 6241820749))) (node (node (lf 79791760605869320014209028) (lf 3391835) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 31339370061863) (lf 6863008537417445982238) (lf 31339370061863) (lf 31339370061863)) (node (lf 44535120437257) (lf 1004396186532397094) (lf 44535120437257) (lf 44535120437257)) (node (lf 15638241445) (lf 828760198708920370) (lf 15638241445) (lf 15638241445))) (node (node (lf 13892706439) (lf 10200834072) (lf 13892706439) (lf 13892706439)) (node (lf 11215908654132547092496) (lf 1144014369366392876) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 61028331806791) (lf 7674512142180183867400) (lf 61028331806791) (lf 61028331806791)) (node (lf 17114718415) (lf 765703200279183398) (lf 17114718415) (lf 17114718415))) (node (node (lf 117108257235077) (lf 12885450816) (lf 117108257235077) (lf 117108257235077)) (node (lf 34638441930791) (lf 9371810782835944980538) (lf 34638441930791) (lf 34638441930791)) (node (lf 974871) (lf 828750301762093068) (lf 974871) (lf 974871)) (node (lf 14093884496544902529118) (lf 8781713142954398154832) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 1089541) (lf 3277107) (lf 1089541) (lf 1089541)) (node (lf 123705863954585) (lf 864774695634141208) (lf 123705863954585) (lf 123705863954585)) (node (lf 141300197695665) (lf 1004393985898496014) (lf 141300197695665) (lf 141300197695665)) (node (lf 1826975) (lf 9002749779680795328532) (lf 1826975) (lf 1826975))) (node (node (lf 5033271307) (lf 3178861) (lf 5033271307) (lf 5033271307)) (node (lf 1400875) (lf 123155906297886) (lf 1400875) (lf 1400875)) (node (lf 128107668971721) (lf 1044957720505810986) (lf 128107668971721) (lf 128107668971721)) (node (lf 15638257863) (lf 1062977066146562152) (lf 15638257863) (lf 15638257863))) (node (node (lf 10035389090457605750792) (lf 107214463729708) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 102816485367955) (lf 1008922871206674476) (lf 102816485367955) (lf 102816485367955)) (node (lf 53331750412365) (lf 1153011673687425032) (lf 53331750412365) (lf 53331750412365)) (node (lf 16443547861) (lf 6789194546121779052586) (lf 16443547861) (lf 16443547861))) (node (node (lf 10268893331) (lf 1144030866671910996) (lf 10268893331) (lf 10268893331)) (node (lf 31339772813337) (lf 112163071557696) (lf 31339772813337) (lf 31339772813337)) (node (lf 9076798002143725928598) (lf 6272640659568023879692) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 3195139))) (node (node (node (lf 13221601413) (lf 3547567) (lf 13221601413) (lf 13221601413)) (node (lf 352291) (lf 6863008534118911098904) (lf 352291) (lf 352291)) (node (lf 97926681079912863791333380) (lf 1062965520469164052) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 876647) (lf 765702107344224292) (lf 876647) (lf 876647))) (node (node (lf 3020038157) (lf 3187075) (lf 3020038157) (lf 3020038157)) (node (lf 7315234859) (lf 1008908577555300392) (lf 7315234859) (lf 7315234859)) (node (lf 8634004080183119200394) (lf 140751649767472) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 15638233288) (lf 6789194542823244169252) (lf 15638233288) (lf 15638233288))) (node (node (lf 114910844559501) (lf 878301994975412276) (lf 114910844559501) (lf 114910844559501)) (node (lf 3557187605) (lf 105565196386356) (lf 3557187605) (lf 3557187605)) (node (lf 114912724066449) (lf 1153018270757289992) (lf 114912724066449) (lf 114912724066449)) (node (lf 1693418338862825560) (lf 9003074050948594499626) (lf 1693418338862825560) (lf 1693418338862825560))) (node (node (lf 10330573028832560971784) (lf 837748699420753936) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 106115288719541) (lf 113263388508236) (lf 106115288719541) (lf 106115288719541)) (node (lf 15101272217) (lf 6789194529629104635916) (lf 15101272217) (lf 15101272217)) (lf 3211535))) (node (node (node (lf 11208351879) (lf 3391821) (lf 11208351879) (lf 11208351879)) (node (lf 125355399856260) (lf 123155503644696) (lf 125355399856260) (lf 125355399856260)) (node (lf 6912811079) (lf 17181696160) (lf 6912811079) (lf 6912811079)) (node (lf 1990851) (lf 801734202898137130) (lf 1990851) (lf 1990851))) (node (node (lf 43432789811215) (lf 918841536031588368) (lf 43432789811215) (lf 43432789811215)) (node (lf 16040468647) (lf 819754091852234796) (lf 16040468647) (lf 16040468647)) (node (lf 130305886871749) (lf 140753864646772) (lf 130305886871749) (lf 130305886871749)) (node (lf 15772246187) (lf 9002839860469435924516) (lf 15772246187) (lf 15772246187))) (node (node (lf 12013756563) (lf 12214362166) (lf 12013756563) (lf 12013756563)) (node (lf 134702591025331) (lf 105565330604086) (lf 134702591025331) (lf 134702591025331)) (node (lf 102762974726248130400632900) (lf 6493893502061884063756) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16846315707) (lf 8707908134668730171440) (lf 16846315707) (lf 16846315707))) (node (node (lf 7969822186296669536392) (lf 98965710602256) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 102816351084699) (lf 1004392885984198664) (lf 102816351084699) (lf 102816351084699)) (node (lf 2056413) (lf 140746884104204) (lf 2056413) (lf 2056413)) (lf 3375389)))) (node (node (node (node (lf 1335429) (lf 3309863) (lf 1335429) (lf 1335429)) (node (lf 10551960982613777399830) (lf 113259361976336) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 69823350956063) (lf 950349690724188172) (lf 69823350956063) (lf 69823350956063)) (node (lf 15101305037) (lf 747685509006147604) (lf 15101305037) (lf 15101305037))) (node (node (lf 84122371432581) (lf 3440993) (lf 84122371432581) (lf 84122371432581)) (node (lf 57728185999399) (lf 9371765731446508404766) (lf 57728185999399) (lf 57728185999399)) (node (lf 99135164195684672269221896) (lf 1071972720931880998) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16443547845) (lf 101165807681592) (lf 16443547845) (lf 16443547845))) (node (node (lf 9346855575561) (lf 1144021517937393688) (lf 9346855575561) (lf 9346855575561)) (node (lf 12953460881) (lf 1008908577555300396) (lf 12953460881) (lf 12953460881)) (node (lf 100949364644900102929465414) (lf 792721504474628104) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16577896691) (lf 1153018272770555942) (lf 16577896691) (lf 16577896691))) (node (node (lf 954846693886673028) (lf 13423370312) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 93696104703966975552176150) (lf 9371873833230728282170) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1777863) (lf 1062937482385784844) (lf 1777863) (lf 1777863)) (lf 9445881521099734106334))) (node (node (node (lf 1409392645) (lf 3506487) (lf 1409392645) (lf 1409392645)) (node (lf 106113677861009) (lf 1143997876691861528) (lf 106113677861009) (lf 106113677861009)) (node (lf 140750441873584) (lf 1062972117136277518) (lf 140750441873584) (lf 140750441873584)) (node (lf 1585320401457348696) (lf 6494019607249497178132) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 10403029131) (lf 3178869) (lf 10403029131) (lf 10403029131)) (node (lf 90068884532266470469812234) (lf 360488) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 8560226109437932765320) (lf 140751649718314) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16577781927) (lf 6494001601647080685604) (lf 16577781927) (lf 16577781927))) (node (node (lf 97316511015053) (lf 107214866432044) (lf 97316511015053) (lf 97316511015053)) (node (lf 133603213631667) (lf 1144037459110920236) (lf 133603213631667) (lf 133603213631667)) (node (lf 53331750412305) (lf 7674593206973476683784) (lf 53331750412305) (lf 53331750412305)) (node (lf 2023543) (lf 8707655929791062081578) (lf 2023543) (lf 2023543))) (node (node (lf 10671546515) (lf 1144037463741677664) (lf 10671546515) (lf 10671546515)) (node (lf 31339772715033) (lf 9371873836529263165504) (lf 31339772715033) (lf 31339772715033)) (node (lf 729173) (lf 1153012773467504652) (lf 729173) (lf 729173)) (lf 3285391))) (node (node (node (lf 7231862348606289805445) (lf 3260741) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1400995) (lf 9371765728147973521432) (lf 1400995) (lf 1400995)) (node (lf 125907840344261) (lf 140752454844436) (lf 125907840344261) (lf 125907840344261)) (node (lf 1892581) (lf 90170691403812) (lf 1892581) (lf 1892581))) (node (node (lf 81000834017446539126980612) (lf 3383707) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 59926672416805) (lf 954868679756480552) (lf 59926672416805) (lf 59926672416805)) (node (lf 44535388872717) (lf 122607895035960) (lf 44535388872717) (lf 44535388872717)) (node (lf 7315742763) (lf 8560081973902582349860) (lf 7315742763) (lf 7315742763))) (node (node (lf 114910844690577) (lf 954870335466537012) (lf 114910844690577) (lf 114910844690577)) (node (lf 64324987412501) (lf 113261777895476) (lf 64324987412501) (lf 64324987412501)) (node (lf 8265082710607389065360) (lf 7674674271766769500168) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 1693417238545760312) (lf 828759092620623920) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 101715631349909) (lf 1008885487810969616) (lf 101715631349909) (lf 101715631349909)) (node (lf 105565532897460) (lf 8265096221399022469198) (lf 105565532897460) (lf 105565532897460)) (node (lf 1007709) (lf 8560081960708442816524) (lf 1007709) (lf 1007709)) (lf 3457297))) (node (node (node (lf 7305658333200028598407) (lf 3359055) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 10847144912192706764834) (lf 1008893184392364062) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 15503794375) (lf 950356289404665892) (lf 15503794375) (lf 15503794375)) (node (lf 7315726437) (lf 936842191719497770) (lf 7315726437) (lf 7315726437))) (node (node (lf 9731956875) (lf 13087408144) (lf 9731956875) (lf 9731956875)) (node (lf 16040419471) (lf 954862082686615596) (lf 16040419471) (lf 16040419471)) (node (lf 114912724033677) (lf 6124949611188743929864) (lf 114912724033677) (lf 114912724033677)) (node (lf 13429720636300764741676) (lf 140748494716964) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 5704425491) (lf 1008913531397734458) (lf 5704425491) (lf 5704425491)) (node (lf 101716973625493) (lf 113261912113206) (lf 101716973625493) (lf 101716973625493)) (node (lf 121510330671253) (lf 6051198665889813790732) (lf 121510330671253) (lf 121510330671253)) (node (lf 16846332141) (lf 1153051258790969392) (lf 16846332141) (lf 16846332141))) (node (node (lf 253979) (lf 100065222246416) (lf 253979) (lf 253979)) (node (lf 137451504287898) (lf 1004396184519131144) (lf 137451504287898) (lf 137451504287898)) (node (lf 1826971) (lf 8707800028486463782924) (lf 1826971) (lf 1826971)) (lf 3522845)))) (node (node (node (node (lf 1335431) (lf 3244331) (lf 1335431) (lf 1335431)) (node (lf 87421577519247) (lf 139647641436176) (lf 87421577519247) (lf 87421577519247)) (node (lf 69823216672799) (lf 950356287794053132) (lf 69823216672799) (lf 69823216672799)) (node (lf 1810637) (lf 828750302298963988) (lf 1810637) (lf 1810637))) (node (node (lf 684626317392527492) (lf 3162467) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 57727649128485) (lf 7822284265248361283614) (lf 57727649128485) (lf 57727649128485)) (node (lf 114912455614661) (lf 950357389318963242) (lf 114912455614661) (lf 114912455614661)) (node (lf 7449944167) (lf 1071957877122252856) (lf 7449944167) (lf 7449944167))) (node (node (lf 44531361898505) (lf 1008913529518686238) (lf 44531361898505) (lf 44531361898505)) (node (lf 92484965266054652776169490) (lf 1144019866924613676) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 131405532717199) (lf 1062937482117349384) (lf 131405532717199) (lf 131405532717199)) (node (lf 9224480056519836713138) (lf 8560090982201348735014) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1237015) (lf 13691805772) (lf 1237015) (lf 1237015)) (node (lf 135802102669491) (lf 9371954898024021098554) (lf 135802102669491) (lf 135802102669491)) (node (lf 2023635) (lf 6493992581253686394892) (lf 2023635) (lf 2023635)) (lf 1148555360443678942))) (node (node (node (lf 4630683653) (lf 3178813) (lf 4630683653) (lf 4630683653)) (node (lf 864779649745617040) (lf 900803493190008856) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 565315) (lf 950350790772703252) (lf 565315) (lf 565315)) (node (lf 141302345375905) (lf 8560081965106489327636) (lf 141302345375905) (lf 141302345375905))) (node (node (lf 11476787339) (lf 3252619) (lf 11476787339) (lf 11476787339)) (node (lf 1053944578863022218) (lf 12080021544) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 1663051) (lf 950367285326413872) (lf 1663051) (lf 1663051)) (node (lf 7047258153) (lf 6494019616045590200356) (lf 7047258153) (lf 7047258153))) (node (node (lf 114908697059465) (lf 123158389325868) (lf 114908697059465) (lf 114908697059465)) (node (lf 8929043885775664726162) (lf 7822239241346715402292) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 53331750363153) (lf 7674611221371986198536) (lf 53331750363153) (lf 53331750363153)) (node (lf 17114783987) (lf 8707664936990316838954) (lf 17114783987) (lf 17114783987))) (node (node (lf 12282159239) (lf 684626310882066448) (lf 12282159239) (lf 12282159239)) (node (lf 4362543157) (lf 123158187999296) (lf 4362543157) (lf 4362543157)) (node (lf 6510288921) (lf 765688906628022284) (lf 6510288921) (lf 6510288921)) (lf 3547567))) (node (node (node (lf 4764803079) (lf 3342663) (lf 4764803079) (lf 4764803079)) (node (lf 88253503491431971867082756) (lf 105563317338136) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 117111747289221) (lf 122606956314666) (lf 117111747289221) (lf 117111747289221)) (node (lf 1876131) (lf 1098968479770247204) (lf 1876131) (lf 1876131))) (node (node (lf 918813498284261508) (lf 139651063988259) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 3020201997) (lf 954873077803057192) (lf 3020201997) (lf 3020201997)) (node (lf 100344237589254090412032012) (lf 1062965522885083192) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16040960235) (lf 7674647265562168016932) (lf 16040960235) (lf 16040960235))) (node (node (lf 7674638256168252850316) (lf 837769597188259894) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 31339638464533) (lf 139650057355316) (lf 31339638464533) (lf 31339638464533)) (node (lf 696403) (lf 7674728314962298044424) (lf 696403) (lf 696403)) (node (lf 8523833403) (lf 1044931877553029168) (lf 8523833403) (lf 8523833403))) (node (node (lf 119309428007061) (lf 819734300642869264) (lf 119309428007061) (lf 119309428007061)) (node (lf 105565532881048) (lf 139651802185806) (lf 105565532881048) (lf 105565532881048)) (node (lf 679963) (lf 8707664920497642422284) (lf 679963) (lf 679963)) (lf 3277077))) (node (node (node (lf 22541666230281) (lf 3391829) (lf 22541666230281) (lf 22541666230281)) (node (lf 12282290311) (lf 819741997224263710) (lf 12282290311) (lf 12282290311)) (node (lf 15503777927) (lf 1004410480049553444) (lf 15503777927) (lf 15503777927)) (node (lf 7315693637) (lf 140748898172970) (lf 7315693637) (lf 7315693637))) (node (node (lf 10671497359) (lf 878300893584719896) (lf 10671497359) (lf 10671497359)) (node (lf 130853696258190) (lf 837769590141796396) (lf 130853696258190) (lf 130853696258190)) (node (lf 130305886822541) (lf 7674476113383164837896) (lf 130305886822541) (lf 130305886822541)) (node (lf 1957999) (lf 8560226089090658467876) (lf 1957999) (lf 1957999))) (node (node (lf 46732801155093) (lf 918841539252813888) (lf 46732801155093) (lf 46732801155093)) (node (lf 828761849185206420) (lf 9371954895824997842998) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 9003002018649834406036) (lf 8707529812508821061644) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16443613405) (lf 140749836894264) (lf 16443613405) (lf 16443613405))) (node (node (lf 2080595987) (lf 102264245534736) (lf 2080595987) (lf 2080595987)) (node (lf 532539) (lf 1004403881100640264) (lf 532539) (lf 532539)) (node (lf 2056395) (lf 9003074034455920082956) (lf 2056395) (lf 2056395)) (lf 3473695))))))
set_option maxRecDepth 524288 in
private def p29230 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xb8467f8d3f1ac6401e05c86e5057d0cce45b8d2906de359c342836d1a1e00f41a2807504b2092c1338805119e203c40d8333200e41541a183890736357469b90771a7e02e415f86eb20ff0ba46b28d0b0d4e41e6030827ca0ef0f9415982b10c9e002413e50558046005468d903f82960372806c02b002a008c45b8d2904961a1401e8267101222fc4588c05180e15ac2b68d5f20aa34fc80686931ac6346c36b814b207e1bda82ac2bf20021964376846909fa1812806c56d1abe15ac0158015116e34a4342846920aa13446b186d70ded401e1b6900c866701d41a2836d1a1e0dbc6b3832d116e34a41258685007a099c40588b3117605b46b4842f07ba0ccc38e87130cde196c12c8c05180e1ca42b5856d1abe401c027846708d2174427e84bb01761b2e23c802c82db198c32d86c680eb096445b8d29049630146038d4902da0a1c14f8d371ac20e6c358828500360074039807506760d0c1a2836d06de196c334871b1a1e359c83b803d0d0a099c40686cb1122120c25088591abe114621f856d08a101d66a488b71a5205b41438d370736096414f8d610d620a140398075003a092c6028c0720fe0cfc1a2836d06de343c6b3803d0d0a0b4c83c8266a0ff196c38d83310b5e0f6c2e886ca82db352445b8d291aba0b4c0b6507d9ac241ce3449040a077342c058903a9f2b1b6c7ca416d82da41a62128807207a0c4281dc8b71a5240ec839416d916e34a412582d320f6359c1b7816d1ac61a0413082631fe600bc020816b20d2357a0b6c2590e3205b41b788b71a52092c6028c070d2222f412f82631fe61a1c33e8f931abe35841cf844500a615e42508466917b1a4445b8d29005e010401e80391abe343c67f84450af222f283dc24b0d0a0d941305079901222fc42183e11aba10942055077916e34a416082bf1a7d41d640488bf1086102a839c24b05820ac20b6c36f073a05b419f50718d1a0f5c1ef839d073e077c837c4a10b5e1abc365506d8b9216ba835c6890d8d41a62bc819aa0cf22dc1a68d28a0cb01d41425063868a095445b8d291fe60d341b28d511ace0e6c38c8f92a0c3082c104802ca0bf002415a505d8db635923d5c7ab001d416e1f0840aa0b308241fb47af8f5e003a82bc7191acd22e6126838f04ee09d435380611aca0bdc68548ab9172234445550558ad615b46af9053888a22f627f846889f717242bf44ef89f613bc30247ed919e20a23dfc7bf0fd91eee3dd88bc915f094c34a826e8deb1b4c34f86f50caa22bc467889ea0a340d41ef478b96a21b0455f47838f0617bc3c5504f80e216ba826c44508d1412e03a85aea093187c2845047887e114c3948857208b22cc45d50439a6e410635886c6a07f134406f503d91a2209a81dc3e51ab940e6467880ea06f094c02a869b04e1204e129869904d91ece3d98812a06b075c68d50338dae0aca370c6e10dc61812818c80f119e2092141c673005a0a0c339802d0e8e06fc1d4502f91a22072814c2e71a7d40560b2831e8f6f1edc417500984a640a245bd0151a1e402445b8d67205b1a64815c25304dd40a6026826ea04f20a44678838a0471de46b45013888a015434d8464916f22dc6ab902320251f8612682768f771eec3f047ad8f5a40964078276a0474054687868f04a6402413750218dfa407e33086c6a03b233c40d501b8dca1bf280cc811202f2344415501580a222dc6ab825320220df46b3826f0d1e404e3a68d60a0230144135c25304d5403e0a58d1a8a1b166c1d445078a1a17b428347cd91221f3242ac8bf10a9402e38c8340916f402c45b500d99fe083c687500b80a2343c804c04d200f083c67f48b7a00a357c129826b04de0d141bb836b06f219d46878d511ace05942b682510e2a1ca445b87ad10520c941f18d5ca00b094c02a869b04dd400e45f8808a0031bbc06282be9fff1ecc45086549ffb18542e386429ff7235c3fc4ff98d261e027fbc5910ffa231c4444ff58e320dcc39a4ff39a520d8c6874fef9fe63fbc50a852d142d3fce5088bc50a622f1a7f8c3c7076a0f245154a5187720f2c5284fef8a7614d45e74fed80ba1a8c13c4feb818a1812424c7390eaa10ac46288c710911b3e3678aa49fd322d44334fe78c5217342a986428d9f1b0453c46cd8d9e195c3664fe58c52158c2e385ae9fc70a4c1438d2a9fc318a42a184c70a4533063158fc0895702e406e44a1895612842d74cbf998232fc2d74fdf8ee21dbc3394fdd9f5608a4374c205005912f6351827a896f12f42cb84b68dcf1ba437386049fb717440f74fd98ba207c27ebc8951fab234c43f4fd38c2215c41088fd191023f3e46387f29f9b183410886351f971fc446988949f93130426f4fc7899a14a27e2c62b08ea131c2a085229f8718a42a38fc188ea149a7dfc4751f7b18a42a385229f771db43cd4fb98c52153430b86409f6f1d9c3c44fb58c5a1d143b6879f1f670bdc1fc4fb19a62350c14b8d4a9f5f07347d6c7f911ae1f8a46ec62704021d7c10c83f58f2207ce400889b11b907a60f9859b03d10fce1fa860307e53eae0db820304513ea634586c49f4f1be47d2c6fb0ce53e8e1ff8407162d3e8631381f71f353e7e10382229f3b17141dd87529f37104c7cb4f998c4216cc30486369f2f06b410b46338b7e18ca05dc0b7017618127cac24f07ca0aca7c9c16b067d) (ReplayFast.packedGroup 6 0x1666ae82f91a6e0d842ba8805119e206c40780591aae22dc69480e71a920a6c125838f117209dc13a8d3f0c9e417a17cc2f91ab90d860738d49116e0b4c69442f980b2355c0738d49084e15dc1b088b71a520a6c12c824b05f234fc1798d0b0dee33fc8038d630d020b5c18886d304c11bde02c8d57116e34a40738d4905361bda17cc0e71a9222dc69482c10aea2014467881b0f5a0be481d47ad9a9222dc69482c11f2a359237bc2d5023215d418786d3a07a201a2bbc8b71a52039c6a482d30aea01646ab8d5d084e0f841ac90748aeb01646ab88b71a52039c6a4829b06b20e72234c0c30c09039e2348575210233fc45b8d29180a301c17082c71ac634fc1f783f10fbe403c2ba908119fe01646ab88b71a52092c05c80e106b200bc0278d5f0d0e0b9c03a8d37101e0a242bb40e381c6004c073458185ce0ccc69f45758ad6357402c8d570aea108c58083b9156915d62348d5d00b2355c194857508462bca2bac0591aae22dc1ac8d2888d311a42b5cd1b086635a2234cd5d00b2355c12c8469116e41546944469884622dc6948ab516220a241f290291a6d0e7e12588391076233c459880f101609dc13a864b000209921b0c0591aae22dc694835f06c2343c6b3826384b2098a1cec8b71a52092c130907b04be1a046b388bd1ac5098e0b583752015058e30a857e80eb22dc69482e71a6e357414488b880b301d48428469073634dc6ae8163066e0e7c1ce8329071201d445b8d290496301460380591a1e3fcc01e85751a7e0fbc1f8856b04c642041708cff1ac61f7c37282eb05d2359468586a70dfa0184344827d1ac2203c1468577919e201413242638aea34fc45b8d290496098c40288cf101e0bac83f456b916e34a46028c070d0a19f42b54263916e34a4687803d1fe6092c6028c0704c515d645b8d291a1e00f47f9824b180a301c16386d3119e2014131c26704c61a142b5cd610ad6359a02cc05902c622dc6948c05180e15d46af85771a7e0b1c6038c0500ea058c02c85751abe15dc69f8469073634dc6ae8329071222dc694824b0da6233c402858104c641c46b04581916e34a401c8cff09fe16022bbc69307de0fc437284ef0df915d602c8469073634dc6ae8163066e0ca41c488b71a52092c2258687008215dc69f82c70aea201446786d3901e206c83b4575916e34a4125826704c60d946b08d670d1215d2199c8b71a520b1c12583328aef11a40b1832900ea0ba418c900f168a056a02cc469073634dc6ae8163066a0e7c1ce8329071201d412c88b71a52092c6b1868105c222ec4028809119e22fc407881b11621eb483b8cff1a7e0fc402c8d5f09b60bac6b286d30ded01661c484450aee0aec02c45778af215dc3c450258c9e09f202cc8b71a52092c029802d00b2420c13e868d0d46358245dc8b71a5211a40b18335065222ec01c87ad19fd22ee45b8d2905c21a042348163066e0ca41258c05180e099c13183651ac2359c34590710aeb1cd436386cd0aea1abc25a47ad809640d40ca4581809616022b5c68b20dd11a645b8d29204a358c17088b71a5211a467f80390f5a422c6b3868504b2092c82b8267101622cc45d820f20c6343c2b5836d1f261c4c3944469a04a1eb48458259116e34a4847802f008200f46af8d0f088a0db47c9865b0e3a1e2430f861d08d1424630280bb2121423e3d69057211d424627880e4a11f22dc69487ad2116359c342816307c201d41258267101222fc421840b0842346c846c14b0631422680e8804a04b22dc69487ad2116359c342816307c201d41259089204a082c1f78d3f1aba415c163908d04ce2014467881b06673e5419982b0a11b22dc694802f008200e46af8cff09fe0392845c25906de1c6419f50898ece058a812cc05180e409426884ef0fbe357c67f9081116e34a40208687087e1eb4125905720c6099c2b5880d08a621664488858a10322dc16f8d28a0c7083c6878d1b06da075c0cc505784b222dc694834506ca415c19f5025a04a1b943d6807504b222dc694824b05ce0bac1748d371aca342c35380610dfa196c33a86930d120cfc6af8d61068a0104146826504f240fe81c8804a0431a248104263916e34a433e824b04c540961fc81628b03403c073426384ce098c8318580a01b03943efc4f30a0218123d6c16b1a1e00540118075041e346c81f8cfe8b030a3469b4333816235941788d0a82c701d48428075116e34a419982590b020cf438c8d67067605ac68783692102092c342803d04ce202c45987df02de058c1ec820f038233fc80681848b030e6c69b839f073a0e24840833300ea096445b8d29180a301c2c08d670e32402c0b58d0f1fe600f43d690251ac242148375025916e34a4125867d0d460a348128266a0df0f7c39a861d20dd16061cf839d21020ccc844908b1ac222dc69483650b022bca5a2c1d707bd160645b8d2906ca1c846028c0707fe346c36683df094217440eb8d5f0b02343c2b68b4495732aec1ff8ab8a11722dc694839b1a6e0e2484086a3051a41ec812c805119e4092844d08500e9421e0258194a10b10bc6b45025916e34a41259024a0df172c837857c8f5b22dc694824b0cea1a2c1338d61100a1a8c14687aca10722dc694824b180a301c23384a11ac21a8c1468276a10322dc694825920a90cce12c88b71a520ccc82ac2df058e)) (q (ReplayFast.packedGroup 6 0x3443f38fcf042142c68458752a15f1c843c250ad86520fcc17a83a0a15718bc0de8207045142a62d585a90749429e30e8788a14b034410850a3898e1812850c189005912f62de8f990e4e12f284fc7f911aa085c2f28790a13b072c0588752a1370fcc1d1c2e707430e842d683a2a07f18440be81a30d7140f681f874e87eb0fd410b481d903a40f418750998e8a41c284bc1b5212b172c0f650718c5a1e8c83850938bde17c41fb48018c5e200241dc5f10bd220ea847c09d1fb1422e7ea88c2a113025c048802ca10b1c9c3a9483d91a620f2841c8d710654206382907e910f235c4438590a0ff1cfc3a18672a0fb1e143c386df0d221bf283dc5e5101d41e62e5857ea0ef1c843a95075869a3952426c84f109921ee45a887aa0e31d843cc506f81020732834c7330c3a1e12833d005070d41960be81caa0bb18a482e50638b7a183431b482b8c421cec3af841b0f2220ac31b4fb39f66342a82ec7a720b9417e3d0905d8c32191282bc1910afd41467ef9050a0ab159c302505187ee0fe419b8808a08702ec016503f8b16126a81dc317086d40d604081c8a0671a3c13650298b7614fc31a50258c1a1eb2811c0ff0491403e2f886030f11058e2b181629ffb1eb40d1889d042e200e42788029fe7185c2a886429f5b180c3c24835918e20d27cac60d0b7e1eb40e58e97912e359646387e69ac718646b0c7670f09357e423884b11ae226c3fc8899042e176431b4d5d8c5e3e7a6abc62f0665354631682230c061e62440c8810ff135263b587690ce534fe02581951a6f008c0724d0f8ace1da438f4d0b8c5a1db43cf4c0788d616ba602c5630afd2d1622a857a9623151426385049603158c2bd4af391362262004c6df00112ad62b587e481533eb40e540a7814e004405448bd8c5a1e6245dc6190f0922e6382870b0ce522ce040849691630bd41f948a786520fca450c32907ed193e312864e9103235c449487f8c5e20ee0de82228c9f18dc44988d70ff22354327482f840a03d411043bd877a20ba35cc5b90abe1ae2417c55f0b72068c0bf81cb0fc61f9446b88d30ff221fc10b85d90ae520ae449882991ae2352411c3290749208608b82109037189439e84150f212066103862f1f3e0fdc0db81bd067d20560c186f6901f189439e841f0f21202e1408809857a19ca400c1bd1f3d1fc614083aa8f5b16fc31b479790fe234c4314713918e220237bc6110abe16cc2b986d39fae3e6235cc57303961ade43f88d30fc9193e10b858f0f21160635587968aef06d40f64575913620022b5c8d30fe112f63a984279132226c465439d836a1d141d2436188260ed474b43558ff2235c3f7433383623e7a193c6291ff90c7e236849685f3081411142b98c3611542be427d879217140e642778d721adc2d742758eda1d143cc4075a1161c640158672801b095435c9064800f22dc69480071a920b4c006405980960392006c0071a92357445b8d2900ea00346b0829f20d20e72006c075116e34a4125800d00b219d434682670082357a02cc07500b2410a006c0751aba001c6a48425001a41d2058c8cb11361faa02cc0071a9222dc694828700b235446ae8391001a092c1ce8805119e203c414827500160c7a03ac05920ce3542006cd5d00b20f8c6a840098d121bf2003cd5d00b235441f180591aa2001c6b38715116e34a43428355049609dc69f80091a6e0bbc17680751aca342c05882b9103e22fc404882d11420c94002800d04ce1954165869f20fa358a004c2771a7e01646a880071ace1c5445b8d2906aa35741258391064220bc4598815104209f468582f11aca1b6c353800884fb02c40309025057109de02c8d51000e359c38a88b71a520d546ae824b05d20b9c1758d0b1a6e35941c880610d4e0c8480c827c800f22dc6948277000e1a048118d6284ef357402c8d51116e34a4125864f00ea34dc1c882771aca0bac1788d3f1a160fac030827d1022234440e833284ef01646a88d5d07c622dc694824b00ea34dc32780591aa235741c886db1a7e0ba4685806104fa2044468882b0ca60d34190407585ce0bbc82e8d3e800f357402c8d51000e1a7403a83911a6e0bbc6b2869f04ed01d634e80751aca0bbc69b86a304ef3584073c68b0d8d01d63288d5d00b2354445b8d2904961a9c69b82e705da34fc68583eb01620ae440f88bf105a0c9c190856b02ca0d141a48d0f20a2355a003cd5d00b2354445b8d29049609dc6b18007114e211440c882300ea34fc17482e71a1634dc030839104f9001e13b8d631aba01646a888b71a52001c4688807103a20ac03a8d3f07c622dc69482e100b235446ae82e71a6e0e4445b8d29069a092c18f800504cd01d612583eb059640ca003c811000e358434582771ac6357402c8d51116e34a412586c70d6234dc1c8827d0002018468582e91a7e0b2c0734007902209dc6b188b71a52092c03a8d5705f2001c020803d0caa357c68787130d2e0dec2bc873480eb357402c8d51116e34a4125834900ea0a8c69f83eb059640cc844826085f3357402c8d51116e34a4125834d01ce0b1c69f82e905ce342c69b806107220a3425e903f04c909de45e88b71a52039c16f8cff201e15ac18c40e780b2354445b8d29069a35741f1824b04ce2014467880f10360acc2c08d3f1a6e0ba41c890791a15002613e80090571) (ReplayFast.packedGroup 6 0x22fc41650c78ebe189420d873d0f21427e306864f8ebe07f420e864f0b12161c1fa507781a236527e1c08321a13f061dc8d458e761d524a5c5cb129515c631785708ff3036c016457182223f0222dc55f0ae10c3631786190b9e08bc32242758ff20c3458e9077156e09d43d08d4516710d862bd8b3708b61bf213ad077061a084c30c8b1d0ff2427c3b3836104ea171c2cc8ab7078e18a43cc90af1f8509d631486450c8208fc0ab85530d9a2adc1e38b39164609d436083dd1eb10d8655b83c70c523e7c59c8a4504ea1e641ee8b0d0b32104c1b0864102a6154c6aa80851645427e55b8d459a8a29127e1ca47207e2cca7aec17b0c221c9c35c4b2b82fa1ae2424c08302611fe683b8f5d0f421fe459c48478b1e1d523fcd077061a2c7430c8627156e105c8638f9f0ff216242c3909f11ae211c86a47f9956e07dc7cf84170c4e0f1c39c884921aa1b0442389e91646235c3fc88d504321e4c07480ef0dfe3f0c59550c7956e08e486486cd218e170459150c783ee1ce420283c70c4e2c8c57d86c10eaa3a6c46083d111ae431c58650578dbe41fa7aed0770b9e18a430c864504720c6455b8b1d1f3e0c340fb90cf21ae1d9c1e390d30b6e3ee482b82751eba0f5c3c287331661435e2c48627156e105c10b87f911ae211c7cf90d5878e10aa867d0770b9e18a430c86450472433c18c8ab7163a3e7c3b383c721a63ee47ae905704ea0f5c3c287870e621bf436f8fbaa0af038c82b8ddca1a72adc1e38f9f0d9a2c8c4f486c101063d640f08d4aa1a32c2c0978865118e1f52867c30d163a41dc55b84171f3e0c648678fb901c63e7c6ee89e901a22c9a867cab7078e2124866c6c11645432e236849aa14b184c85250c984723f9a863c7f91f3543161298380a17f113424a50bd80a2065a137c38104de0e0a83bd0771669351620b8739078e189c0d185c51a8a427a3dcc00f11221ee285dc60d03ee3ff63138ffc92971ccc4a55077861a2c740fb862704261d9c55b85bd078e418c4498899112e235c44d88c70ff2232c3f390770f5218b485d87450f3e42f412190bf0652424c1f9870b05ea0bac1d5819f042e431452281cd05320aac73150c5956e0f1c3ab87210f1210948358e88a1871a2433950bf956e0f1c57d90bf148943060d181caa17b42ec57a90bca0f3158c30e9078a17f068c0bd81caa0ef2c741868213156e42fc121862720c6226444d88cb078e16f485d90c120ee42f2860d0bb0be23ed485e50bf861a189c831889311ae1fe47d08c6f217e3a9c20b8b38a17f09d458650bd880a2bea85dc62720c6224c46b87f91f422c3283bc1b50ece0f4419487850e421d4c39b83a4a0cb01fc0e6505793d603445944fb193be03445824f978c4e107c7cb4f578abe05cc2b9426f80a209ba71ec1e903d606d41eb43938b5607aa186c393061a2a1a3ecc84f0fb121de46b8876861b2c7455b83c7163a081c55b83331f6208cc7ab90ab1f6a0f7c08589e9061a0c6455b8a4515f601fc0bd8d431c7a011404f4fb58ece22827abcab707ba27a41868fb50f420c647ab8b0d082a2ce27dac9e907ba0c6455b830d1eb93ec61038629156e200411283dd01fe0c647418f9f861a27a2790c07f010628fa718c0bb039f010c06e41c7839e16240e343338c5208bc1994b458abe16dc0c187270c2215ca59bc56316892c7e068853102590ae62b182b896171b042e0808308da14d424d44bd809e03721c9c393097a2a1a57ac329073912f625e8b349067116c2bd44bd963a1d9c10383f71f6a0fe4310831b156e16f483183c71126226444b88d71136231c41988cb0fce12f45868a450e7642ec3aa44bd8c42418c44e884f0fb2226444d88cb078e16f412c82070c5a06c41998229045603a405f82f30216044417b82e91a161cdc3aa894713d212f459544fb8ac6187439984fa93cf06f44f2c2070c5e3e7c811822893bb16e4832494b8ac6187482b48e3808e0e1a425cf15055a3ec22bfc61f0f0d0e4e3b38ab707262c7c59b8a89040e0fdc1fc857f0652101457e457f8b7a1884831889311ae20cc44c889b11960c6c1e3889d109e1f6444b88c70fce081c317894b129a2c3c39d875521760aec52381b1066608a411580e905e6042c08882e913d62cb425ec30d0afe14dc197812f025a00b414c820f031a38c21c9cb1d150e2adc39c86250ece081c1fb83f904b20c6c1c990ab10020cd41949023017e0f1c11584bd0afe101457c457f861a03a41e385bd20c6226444e889b109e232c3ec8755080a0bcc08882e910962bd225ec9e711c627742de9063021612f444c802d13ca226c0c785630c3a172c46590770afd0e4e1c984151619212e29b812f025a0a641078f1303ae38c21c9cab7078e1ce4312839307ba212c5858a430b8a069c1ca88331a8b235c42388c10fc610ac3aa82ab0399212e1e385bd20c6226444d884b119610ac3aa82ab05260a7c6aa8f211dd201a414280470cae09ba1c9c2070c5e0f1c39c862503620ccc114822b217a279c585830d0856211c46b883307260e542c4884905d20a647ab81e11a8942f61e385bd20c6224c44c88d7113620cc42588cb08561d5418682930726277a85dc1a7072e0a640e650b98c3e1e221cec3d1073942de31487a104e93ed61038fb5215542d620e83f58c4a0fd284ec5c5213942ce0e48fcf8c26))) (q (q (ReplayFast.packedGroup 6 0x1b7c37e516988961c8458051678ad608428b2c5a90a5145160689144a2c7069c1dd89dca2c317fc3c4515f81de226a8aed0b10ae5456e20e90d6a2b3013c2324fe588fe3f928abc1a301de07248aacd6510f1454e2d68222a2a311b4077915110f140a68148572a2a3213c24d51278b861c842c1844b093a449c24b514f8bfe142a8a6c7450f3d43e610090f8a29721ec3ff486590ca18127abc7211ead45261e281cb228f163c3a944bd8a0602d425e48e3808a238a8a2c6130ad6211410885e309bd450e02580dca2832d1439390b0a27f44ec89ecfa70f1144ee3a0832d0e3d44e62f0878ea26f17943c8513585760fe2899cffb105241ee83d8f96a2631e843b09062a25f0f14393817f2139234e2e388d287e30fc4302512d840e08a2895c045014143fe0118194919f06e487f48798ffa21e446740b1a23a02c47ce512988d63f82893c58d0e9a0732892c75f22471ce43c84b1d8e422c7228fc6e70a3e133a6a2c3bb1a8944863b087a8a23f132c282511d834e0eec0e644638092118a88dc8dd01414466264860491a306fc46851178206058288ac1a303ee0852889cfd70add4446306863703ee224c7fd821486ab0d5410a510f9faa225431b510d90de220a885c45b1faa442644a86348f2f183c226879708b5441e0db802ca20b18042945103818e00b2880c419042d43fe1958170a1fb1a5c232508ba11615ba87dc4c70a4143e63af841907e943de2f18518a1eb18d47eb8572a1db160c80983869f2b184c0be89dd089a3e52873c7b910bd418e3a288bca08f172460250298d6e072280ac6eb057d3fb63b088bc9fc7130428b4fdd8c1a43b27e9c32907413f3602984649f8703fc8554f9f898e148a7cac6b708b5357e3d787c094a311d425948c9876e232246ec045009215f246bc06b0b5d234e30a864091a306e401648cf8c46439a433c5cb10cd0d862b18360918f14d47e148c58c423e5245fc6211abd22d63419046914b18bc7ee48a38abe3f4a44fc6211f990ef631383bc905716f4415407584b201d244dc41d11b922461838f9e911f1884814488d8f4610ea445c62120c522261e38a5090e70a447f1425184a2405231dc2991fd90866313821888a7188431d432384a20c8a190c25106410c96128832484f3093413c42b5849e0ad2158c24f05610ade12782b68567093c159444f887e113a130c43f08a5092e125826084cf092c13345198c4614622b9c55f0ae515be2af856e8c73188431c47918c4a1e4210ac6270429086e313821a8f1f18943c7451d8c46147228bc6230a2d146e311851a84cb092c132425f8496097a3eec89b0fb91ec645f87b08f8722fc3e147af91a21eba429c8d110a521064688840900f2344403486f916a21ca3ebc8b50fad1646463859090d7231c462485d91a621723dec8d30f7902ce46980b2908b234c43745e791ae179a0b3c8d702cd1f6e42287da8f9321143e4485b908a216a3e2c8910f8921a646788688f57233c3d5465591461952434c89f0ca9217e45286548bcf22342f3485d911e179a2c8c8890b211f764458590898b21a426247db90d61312239c85d08e51f2642f847282cf1f6c0b347bd8fba059a059c7c90165003e3de800e8f6b1ed400747b18f62003a879c739216b1d7c10090b4a1e31a8c13dc24d04f543be0d682178c4e085a876c5bf0c6b188431a4b378b92186c59b50eb8362088a3c9c6250f253e7639d8f9c9f37189c7cd48338c3a20ca2c0c62d0b013fce3148ff2a1a3174486842f98c5e0be282fc62d20bd3fd634c8ff4a01709648054fbb8c5a3eea7e3c62b1f8d09c6129827088cf1114233471f8ace1c7a0b8c56902e109b6129826c850b095414246478c52191a322c6290c89190e31486428c8318a432045838ac6160a2bec5630af9133e22484ce88c711142314465888a1192291c62b0a45192631486488903111c24042bf84ae0afa292c62b0a49148631585208a4f18ac29345298c5614a23cfc62d0f3d1e6e316879a9a5322dc694434184b20d021a1c25906850cfe12c833e8677096419d433d84b20cf27c9c2591f25089e3178226844318bc11042238c5e088a112c62f04491e76316879c8fcf17343f34d0f8e7e343a803c257200d400612b90009f7317347dc4fab8c5e3eaa114c62f045143a623b85aea1cf08542f18518a04b11d42a484ba9193069c319c5bf0c42073474b86329133131c28448338ac61cbc41945818e86160224cc6c10931219e0f681f103124222417c62f105d1fae22584b48fcf18a430b854d0c851e66316876d0f311e5e3cb84948f5b18843d68899112e226c46388cb0fce211a2bdc621204912662b180850b8a0f2c464858f0b1607343f487eb116a226c43388cb09321d5c22587210af503d607a80f9005943961949092908f17141e580850d82211a871c4b7096a1a2c35786c68c6f188431b50e187721cec3a948c98ac617141e586c121be1d542c688c9119622d444d88670fd612640e3844b02e615f286fc5c50796021436090dd839a02c43aa50db845e200286cc32906fd435e31381a3042d4356522817d166140ce1299032963b05cc60248658eca1d8c3394275963a09d41ff8b18909f231c43247f7909e1fda7d6c5f11f59434e04289e2908f211c0e650d1836208ac04e81eaa19f1d5446088d591ae189446a8790905b) (ReplayFast.packedGroup 6 0x47d645e9081a1021e6a8f9c5bf0c6d47c61189152a21311343048fc9108a44228f7c20707ed47b610382248f9f166c2d584b88a23225c7ee44279f3a109c2bd4485834602ba079c1a70e7618242af85bf0c4205f48b181f70fc61f946b28ffb110e15ac7ea8897042a084422d91010a22018c055803b0236121426b80f3089e214c3e740fd88fa03f429151b1a3da0d3c8d851ed9c3a0d8c72951eb85ee08a28f4c203036e088a887c609221d479e0d188a89f4b1b7c7d251c9819a4722456c7c5115947960d388c4a3c7130428d51418b6e45028f0c40900bd477e3b383f6a3bb17fc3cd51db8c3246be83887610e7e1e148d78786a20f06ec88351d981fe08928e7c617239d475e2a586469aa31e946a8515381fe089a6a8d1530c8a16642cd8d508fbb1f743aa51d58b9a154c25d51538be217bc8a988bca3a717342a98648965718440d38b2aa3a307dc86b51cf8aa2191a858d0b10add46c61a68e14815306b405490ee973f46c45cf51cda39a0b4c16382df1b7147368e68d9f059a3afa8e6c2c305b236728e2cddb059a3ce28e1c05123831a6413851b188322ac2257c5bd095d29ae0d180a921ad12be2db85c514d5129625784a50b5d1abe35786ad0b5d298e2de85c50b82298a8abc6990e69434e34591c09c0b0b1c1698f3a9adb35b4702485f90be18d26b6c3511ad942d634a8270a15f069c0e54e059c0a3a4a84dc5b70e4e183c8ae507d889a116a817c753084e18d252bc7390e76295a7ebc5c510d635943aa858f039538161a68e5e9adb0d947294d078bb2175c1fa4b278b9a191253fd02f104d25166b68d07024638124a0c5bd113d017e02f8b30915305ec46243af82f60eba02fca4504ea22a402f48d58e7223260d190b4915316e40be8235047a18444f48a8703ee068c41087210c321e9c6b08b1911522cbc3fd87fd0ad6359410881c901a202045938fb9164522a659c909914fd017e02f8a4490bf2354449464f8c9e28f23e0cfd716891ef61e5819d80fe071a0ccc19d002a0662380c07f21a51ae629e80d1113d02be0be88c480bf02bc312817d119218442af82751282251459a86b9161a1ce47cc8893112a225c414856b1faa359422d8573168a1a0c57d8701046246fc4f48b1903fa1d7c1088791019a0f8c02f81a1034a2adc3d691c88e0323240578b350d722c347cc88951faa2d140be86110ae6116c34188971aca15ac44987390abe0904543811503461f041e588c48db304447e246b982fa13160d383bb118902be05788c904ea05f43088b35167242643b08b0d034e0eec8b186b90fca3594390856b1faa225c22d86350f0a187c593853d09ae27a4108823103ee2a1a057c8c90c22157c13a84310f46291486a8941128a2cd459c86211f321ce44498895112e20a42b58fd51aca2d1422d857322c62bec34187210e462c3485e8b1903fa427c3af85e704222a1c3c8878f015e1b6426983e3007608c44f4805f034206943d887b9098a1c0442f405f819a221c0e487bd00be12248e4486990d2121c45486c2a0f71d848d88d60a0531d8483e90710f0a1e1c37c869120fd2c0e1e7909a9043068c0fb85b902fa1844814857310fa22147fd87f71042085253fc7a70c3208d45818a7f15121d848e74b0382fa1e9c30c8611047a068c8e28b030ece1d8458791c320f61f8a581c1a30b7205f43d386190c22473c8ab8b03010242bc8145157834607dc2e6864122ae151c10891cd160d473e2dc817d0c220eec39d90af22b947162dc89df238a27ac39d915d0ec242ba8e6c0ef06a9455e7d886171f721904581852b0a860204583846d22ad472e0bd83c51189202e398880a9e433c8455b51c981a2032c82dc44f10b6003a420c04d01b91f0631082752132072444380350912017c04487c11082214c227905b0c42472c8e68a8103fa1d7c8e451cd8c9e102a8e5c62115122c6c0fb90bb07ce472610884d30bcd471e1dc8ab6a38b0eec4ef51c3a2c62c3a8e0c6890f0546fe1e790ab06520e8417983f2875f0ebc0e55065879641928ded133112546ee2248604a203182431a41f383e61e4a83ec76120fa1e6a83dc8291ff641ec58d82012201208e2cd8599104546e641b88350aea46de46d907aa36b081c7da50bd86523ed41c1838102d242f28d9c7390ea546c63c3869120e2415c3cd51af8d221cd28d6c6df0ce546ae03f83cb0c65426e194909b086d216642f8859089d46a63b683f6a2df03bc8b7851aa34f178c27151a5857a0fe28d1c0ef025546860778214a2b70f2c55b4b2f8402456a521c011050923264648a410b7e2cba464c5b90b66290a384c07f11911c0e38487030ce5467e34984649f2f07dc7cb519d890216ba87cc1ad21f144363078fc9221a15ba8cac3ad23291f763ee88caa2e745cc10a519b8ada1272401c80311993f2e7e58636a33302d406e519787621d4a8cac07903e1464e0da81f0a3231d843c4518f88ea14828c6c5e109c5462e26085e6a31316b40f65187809e1a5c2334fe388da3f8a8c2c6090b6614e4226910aa21f443c2b9518388ce1a4c2845181845245fe082810b005945f63a68e9ca2f71b047e0503d81061b0481e51798d822ada440c8810c69413619b871e8d371a6c82651779d56399c1468e58a2eb16b40f851738b1a14628b8c419040243ba8b7c5e3042945b623a8558a2d7)) (q (ReplayFast.packedGroup 6 0x1d843cd8003063a41a43bf82eb1b5e0c6c3b087a30f360c74834877f05d60fcc58c470380061e8c3b0831d20d20c6c838873f0f3642643c387830c32187c849873112c2038c4938db513c2355449a893716262c5c381853d0ab237ea6dac7a3063a1d8483489270efe1e1c838879b00061e0c18d90930e62378c6d7c2ef12bd249e3d187610f0e187c84c90710f360c7483480030f06186418d90930e6225840718de3124e36bc1f189fc9b5f1e8c3b087870c3e4264838879b063a41a400187830c320c6c849873112c2038c6f1883f1b6a0b3c6d749619bc61c843a1873f0b52166441f895f16321b1c5c98b9912f625e45ce85b701aa1c0c5ca852f221244345c8844b097212cc0aa81530875257e1f483e31e1d20fe3a182850e0a3d82001c7a30ec20c7418d90710f364264001883f0f0e1e0c84987310e0a0e441f1895f12c241fa41fc7a30ec21e6c36f800307220c7418d90710e861cfc84c8ed1107e10dc1c082eb0e620fcc37e83e312be25847d2483f80060e4484c800516ca0f8c0014005863a0f541d687a30ec241a418d909907ee0fcc849820704ae1e1483d89190e42259c81f8900800741c43a187a30ec21e6c002883f0dbe000c7398ed120d63d7c1698ef29ce7001441f80030f461d843cd86df20e21d0c1758e7324363ba2739d0d30d2a39ca001c7a30ec21e6c18e9069068a10843bf82eb1dc6434c34a869300063d12771d0710f461d843cd86df06360fcc3a1873f0dfa3b8c835923c9dc724d449b8fa4907f001418e87a30ec21e1c30e8ee30efe0c5c41f4ee3a0e21e8c3b0879b06361e1c849831d0f061cc46f187431dc63ba6919902b1ce53b8e49390710e861e8c02692331ce73d141638ef29bc7095c37591af057d20fe3d187610f0e187c071831d0f061cc418d90930c3a001483887430f361dfc6f782eb1aaa0fa43638f448eff108421d843707aa017a002c31d06361e8c3b0879b213200143bf87870f06187c84982eb107e038c49380e31bde3ec41c68d5507d23d041bc8ab7051a3b126aac9e101a22c4a493c9271e8e0b346f64927859e0b946df483f8f461d843cd80050efe0bac18e87830e6242646aa883f124e3bd41678ec4924f0de4815804d124e0e3414b8ac89aab2adc14b8299051a3bdc1bc902b008e35523bfc77f0ec21e8c3cd80050dbe41c47688ab7052e0a34774842d1cad1dfe3b087a30f36001436f82eb20e21dfc7688ef6924f3d041668de28eff001418d83f30efe0b1c739477f851a096c3d187610f361b7c18e831b20e2167c84c862d085a0dfc1c087310e661dfc90d9221032e08b4493907f004e11241068604924f09cc493838d1dc53d8e0ea809e9ec3007c010907e907f0b7c1638dbf029639ca002d071063a1e8c21b84210ec210ec1ea883f0f361b7c0028ed18d2a486c81540058f46001455b8f6305a63bda41fc7870f0618741bc805f0c9b193416982db1de9193676882e11ec1001614682931da1000e7798f830d0e0fa42058005108620fc801901d04ce000c15b40058ca619341f4840b1086400c4168267000a0c928d7c02720fd43d62d990f4863b0c7420091aea47b0f8c1f48f44a47704c4918c7d9113946be9188afa863b0c6c18e909324622c62498c22d044524b63d1876105d61e6a3c0c0d102610c7683885990f461d843cd91af0f0e1b7c18e8257242a11142be82eb20e21e8c21d843703ae1e0218ec31b07e641c43d187610f361e1c36f8599235e3cfc910859f0b5a18b418e92150f02009c2248605041a08b421d82f1044d0c76918892d06360fcc918909912620c7449a52398876473411880bb041a403291bc5430c8148d611d905c93fb035406789fca467434c363523188060c6c4468409168d48be6c482c71b0948b6026826aa44f10ec21b823707b5485683885990f461d843cd91af0f0e3cfc82b488da0e216643d187610f360fcc84982570dd646bc83d8781088a0bac2be888d03ae10da7fcd0710b3e16643b087a30c5a038c30f9229235d220644082148f0316643b0861d1e7e1e027bfc0bb22853cfe30e872f1ff22c023c0c781004e4852771cf7f07223c923c0c61d0ec241fc39792270f010b4614c8eb685973cfc16882cb0592377a168cee305a2368279fcf3f1d820b8c6dd522b850e2ada90ac5992436488483f8021242948a605d91ff01b9489e2cc88bd16021a4c9105225925e033c47252238fbe03748a9820ca44300a4015907ea43f1a54136521d8096066a90dc017003241fa90cc6150b8e191290bc6ad0e91295e3c68a5694cf271429e8a66a42b065401684450af9484e30586349d2f16fc29f808108a63a5c88e521185a636b2907c0510b05483602880550af9341e0d6873b0b7a107c68391bda37a18da58ec86b1aca2c72903c25904ae0fcc4a8487b8ffe21ec3fe862701de11b42c885db0a31459e8b387faa05317140e54b1d8b8a3e7458e81ca917b2c049038c048e3b10c4814471b867a1c7438d88bca417081c1205209980a2c040b5920780a60652902c5ef0be20fe20f9c41f03e63e5a7d5c0d10a7604aa266cfab099a08a4452860108fa148a266c5ab0376148c266802ca407180411442b98b920ae2900c6610d8947fe025804f0af903d68f480f50dd347a4113822503761ba28fed07f0f3947ee07b91f981f600b28fbc04d2169) (ReplayFast.packedGroup 6 0x1a5437e4005809a0392001d0710e7e1e8c03a8783003e001432e87610f0e187439a87210c3e000c3cd909905960eb41ea833c859710dc00c802b004e1974072902b05d648141a182cb128d01d603a861f0ce901d603a8675803e0014335865d0df90dd64b8891507760cf203ac7610f461e14316801f000a1124838859f0c0a1974001879b00ea378c1f782eb111a10dc83483790efe3d541698ee6867b26b44b88b2b122901d600f80050032197481587610f4618b400f8005089241c42cf86050f0a0064335802b004e19743a185ad21320cf41ba843900ea0fcc911437581ba08c40a5820d086e01d41f9433d8ec21e8c316801f000a1124838859f0c0a07d43c28721088a19ac015865d00061d0c39f85ad0b321e6c84c85050a560cf46d091cd00ea0cfc1a18305087241a41ba820702ae19d47dc8543246a1c7441f8929123a23c44ca8703134520fe2e2861102fa15cc44287bf0fee458c10880cf11cd1c7647d88f912122414470870381de231a33ac207241607bc03c86750b7a26b447b9101019e48ea33ac6ff12d2247c47981ad019e04c43e88ffb10ee45bc38789a4867b007c4a38004804b04d417d401f803e250c12b825907e619b41298029002e009432f800320e2167c2d687a30ec218b46d0833d0f0e1bf491c814b24450cf600b80250c3e039200fd0710e861e8c919801e81e7005c01280dc803f095c1298017004a0964001801f01ba368200fc00304ae09641f98253156e007c3818934803f03cc12b801704aa096400f828d124e0a8c7868f1b013e3c641f283d503b6354c90340f384ae09641f982531dc23de479e82c707ca24d2002d0710e861e8c3b0879b2132001419e843b086e370c7689233107e34cc387871d0c32298c07986750aaa2b8c398922707b63fbc0f08f6b1e523bfc43982d3156d2b8e3d18761107e34cc3cd833d086e10ec38e86190e1e41c43a18dc32466298c33a855501e63b44002909915c63fbc0718f6b1e523bfc719922a95c710ec913877f1ce638cc0a280b901ca012c5718f151dae3d9c7b88e3f1a963dac2b6828b091e2b7a571c2d31a563aec77d8e2d1e0e0a442b68ae68ceb16a42cc867494c71a4c34b878281e71e8c19e843708761c7430c87610f361c3c41f8d3320e21d0c91985a90b3203cc33ac4b90966054c2ac40f38f460cf421b843b0e3a18643b0879b0e1e20fc69986751b86426469182370462298c367892d15c62f245328b7301e62f2a571c6c115d22b945738ae301aa34c629c91089a471e8c3b0883f1a661e6c19e843708761c7430c86070be241c46e18ed1000a16b4691824104520bdc49680e31b69348e1ea81e105a22afc57387271b750b46168829f05260aac69142d185a20a941468d309dbb3b7476f42d185a2349276fcedb05be377276ec2d305b236b2768c73f1d821e0c36f8ed09d831a641bc87349ce739cc16182d31d9139ce76b82c71e6938ce7198dd705a636a2719c2df05b23b5a6e1c7610f46187483492149b7727645748ae715c614f40c190f49aa70d8c719433d8f461d8441f8d33062e0cf2699c61f0df61e1a496d0cd156d249e49382a5051a34ca493cf1f0516354a38dc04501490cf6002883f0e361e8c3b090710b32434c00185a90f360cf449387310f0a1e0c30c892c924f1e8c3b090710b323cfc86980030b521e6c8ed8dbb0d2e1a644934dbb8f461d8483885991e7e476c86980030b521e6c3c1892d8d2a1a4c493c70f0ab22adc2598fef1e3a3dec1468ede867b24b4002883f0e3641c439f9099124e4854902833c924f1e8c3b090710b32434c39f85a90f36426439887850f06186490286950686249c00e8015070e2adc21683d50e1e027c2ac84bb1fde45da38dc83f20e21d0c39f87a30ec21e6c38d8fa51b860c5c0714da19b420b1c16f8dba9b433b041668da09b871e8c38d8695125a36d66da8ecd05be372a6dac2cd058e36b26d7c2cd058e369a4bccdc305be3b1a493c16b06851c6e00187a30ec21e6c84c87870f061cc434c892705d6481438d82ca924f0c5c7fc483fa0e21e8c3b090808e0b1c1416682df1d951c166e382c71b551c0e76e83e51d8100163d187610f361c14838907f0f461d843cd82ef0f461d8483885991e7e434c00187430e7e16a43cd9099087610dc17a82850022006c00e80690e1e1c7430c861f240a03941a1800504d60de418ec6950f0500168e6877f156e489c2ac84bb1fde3b7c00382a51ef5000e83887430f461d843cd90990e061b7c4938ed100060bd4142883f0022006c37d82ef01ca4732001d0710f461d843cd87030dbe3b4418e90690636000c175843707aa25e4001831d0f461d843cd831b05d610dc1ea83ad04ae41a4849800520f61e143908915165626b24bcc2bf1bc6004c011873107c3065c1c240038f461d843cd90710e861c0c83586df1da20f844938003063a0c6c1f98daf12f20f8456849798e1e1b7c3a1873f0b5216643b087a30d822e444bd897920fe3e9439886930f0a12e425986190ab2052418b91cc9b5f3aec1638f1092bf04dc0a7852287c31e8c3b0879b0e061b7c00190710e8642641f08daf1ec2378c142895e9b5f0f843d187610f361c0c36f8003063a41a418d90710e8642643988695070a0e041ea8961050a257c15f89e18026008c0cb4961802200740cb49278f46)))) (q (q (q (ReplayFast.packedGroup 6 0x2ee454f8d0716d927c613a813f18ae40ac0268051008e29fc63082d9182927361bc8c7e928717cc2f484b1095a141209fc943027e2a724a1cee1027f2a3c09f89430c5a2f024a1c13f151e18bc550813f151e10744a188a11719250e20f8b6e827f300c18b89cd027e27e466e8a01083a107c5b189f1152210b42198c37128528064fc8cdd185504fe4e68a1d180604fc4fcc2e718be10cc65c413f862e18b466e8ab1152627e429b8a91085a04fc2198b7e827f18b41748cab1946323c1c78acb052a0a5c5fb813f195d27e6500841913f12a4654882e918bd2a4e315862d15262e5a558c62d0c5e2aca4e6c62d0c5e27345598b79139a17dc2fa83f905ce0ba445083170c5a2ac42198a91158e27e2558c5f70bea0fe417382e911420c5c5588b7f973e250a5bcc9cd0bee17d41fc82e7114218ac3168c1116f12b1e2178bdc939b17dc2fa83f905ce0ba445083170c5630ac20f8b7f128610cc4e68ac718c6316c14a8289052e2fb462c8ef718d5273654889f6928718ac61c8c9919ca30b44a189cc985b0a54144829719b130ae3178a9518232dfc5cf8bdd8866318c1c78c5a973f33941c78c9896ff10bc558c42d18dd287618b8c030bee17d4314862f173e22841fc82e905ce28745578629083e2df250ec62b0c5a18a43178ab1143a2f745bf80ef185e0e3c61a842d18552e7e18b862b0c5a18a43178c11156228745cf8bdd16fe03bc66e82ed05ce30ca608c6290c5e2abc314841d1739300e2fb85f5055e0fe41f2862d174217dc2fa82af07f2304418b83e5185a2c6461b8c0313fe18ac0778b94986f107c1768cdd16c930b63178a9a98232a3c2fb85f5055e0fe41f28b8c98070b1c16782cd185a30dc7878c10952f0dc41fb4a8f9dce2a3c6018a969e5317dc2fa8f1f84b2095c1fd463b98c20b4c62c424d849a18ea78ec14706313c6e14e8bec97ff2ffc6304c93a0d61e22604cc0919253c362fb85f507ed3b8e55b87a91dbf33441698c8a951f3b8c54785f70bea17a43c2836f07ed38fe64c8cd1050e0a441498cd99916303c77b8cec99af095c15f866b0059319e482878698af1a5434c8cd8980710846338c56951f315c2108c03152e2a3c211908d18c52a3e54b8a8f18ad319e0a589949807335c62b84211e1a319c76f81e118063c6c63e829d197a052c71f4f1b8bea17a478cc04d06f23c4681586950f113c3e02688ae9e1b108431686291e1a1ea46374f0d884210341e8842518ae18b4314862f048e052c3d48cd099af101c55b4a97952e335a663ccc719793c1e3479008951f2a3c0a58c66951f10845474c2799720b246134c858e2a0c9260ccc8518420b4c60c4c8585be0b6463c4c579dc6321477384210c5218bc1218c2703ae083c62b4d318b8234c277bc68f19cd29fe31485a70c5e165453f4ce7808e40aa66bccbd0852335a642cee3190a339a77ac6610df93b9e6378ee38842241271fc421063132ee3428ee2990b108c6724c099976302414e8c8499770a7c7734aa995520bea63dc6b505092ffe62c8287053e316c7798c6a97f3322c143829f19323bcc676413f8c5618a4258813f0ab52fbe5ff8bef18f20a845fc4bef854e0a6c5f74bff997631ec14e8bfe99b71cb43394cd98bea17a43c44cc799ae0a6c63e4cc583ae090a649cc7917f20a946634c918d620a1263fc5f50c5a18a42f48c238f521e125c7cb8f18460a6c66284d71841308e61184d719b52e3e60c84d719052a8e2d185a50b4e165463f8cbf05363362548c0ef18551036316862f081a2a4471f8b8f15452a46206862d0c5e2a445b8841d16c131c66388cbb18f20a246484c719dea31c414d8c929deb0a3c1438c7a9de71ac403482849dd3068c86e4ee785562fba771c03904cd33762d285a719b92fce5f98c9117f20a2c63c4bf397e60a1c1488bee97e72fcc14e8c709dc3339c2198c669dbf18a43178242914317dc2fa88a09da301140514c959da23b7c638829f19293b7e149828719093b4663c8cc7051a32425b3c73d21f12a764828ce6952f10942118cba951f2654633440d8c5e103420b841508222a3a206c62d0c5e10345b3840f152d1036316862f081a104c54e4e3f883e106c54c4da180ba36825c7c419171d0fae1f5838b064138b61c787e09bc7017413d49058c5a18a43d440b58c5618bc05a890495531ad438842b58db60ad2482c13312091a7e34f86c2952718ac316862f1bc62aa420d8a929bc718ac316841d08322de25b1c62b0c5a2e5c20f8b629b871aac315862d0dbe1c426ddc3d103e1368635382789aa71b6c1874d2380de0ea266ec3cf07512b960fb860d04212b8e29b8ae494ff07bc121489b8e72226a4d2c5bd08a5268e2d99100932b18a43178244928703bc563490580ca044a187c905061d24d61bc8788925300e412f491d923a337465d829f18f5249e2e78644923b247466382a318f1247614d82a9190924261dc8b0c920b29fc15a485b80c21a8c189903104f11f1e42d87c691e305ec1e088c4918f173c11c8ff2911b11b4299851890cb08c48ec483f822242aa3cdc317046e10d23bfc77f178a14cc5e7477f8a5e14e45e3471d8c3e2192233c4ad0d1a012423347038a62468a37ac5731fa2429233bc5bb0a6618d233ac169017a00b219ec6770de90b2e2e58097031e07aa03ac0490d1a12b4232401f8dca) (ReplayFast.packedGroup 6 0x28c404189c08f2720a43c9469b80aa1a6a7e8c0a71a413f1e39c875f083a433a7d8c659203d3ea68dc841f07293e963a988c11ff620a489b90d69f07152488b4f7b82d60d027bcc5c702c643f42f44f7189522374232451788f2145a273c6e5057d0a0e12c83350505138627085d509cd32ae3998caa9ec705ac1fb4a39879628e27b0c7390346437a7afc5990b360e927aac1a321393d1e07785189e8b1cec39c8aca9e8316dc2e28a6c9aa31cec6a84f3d8d324022794c1a323413c6e34886930b053c4661990889e1b14bc90940a9883e02a2354c0b901c1023e1ca8399064a1aa40474ee98ffa46da766cf3b05a63b32773c7610f0d3b8631584750a2d3056360860f089a3052769c0bf0601303e6078527021e00b271fc5bd0c161c9c6634dc386c63982286c5990a19318e6318f4c9b7710748924daf861204c26aac52f1769354639c8b809a8b2d04672c5bd0c6e225c4358d65229133764b689710059336625c916d096d33461e189d8999b1cec8cb4ccb80d2028a663c539089a444c31a4cbd8a4a14a423a855c8dcf18143738cbc997f18b43b68feb07f132f638784ce95c327640408ae099730f2c1e28abe995732ac6024caf87764302655c5c921d9328e360849c993314e45084c8f8e42411a1b0c7890b920d82644c8dd03d531fe448830b156d203e7fd882918fd02a60d381cb01521f8c2f28829101d175e2eb918c98ff105c89185e521ad31f62e28ee89807300c63cc3b116dd31d63d08fec98e33b641638f3696e31cec39c8b7098c73d0c3a68f4e98c3111c2b285ae98bf18b42b1861d0ec202ea60ac5b71829316e177879e985f03ec13f8c2e98b30b9c1d44c57865e05c2621cddb0ada35ea0b8c1af02e130e676982e11ed130de2cc9188986b06cc03b4c3384b209541d343938b2e0e4a617c47900ed30b62db90849857157c307885c8cab1c943918325011f1edc32a408d811a00040474751836a36ea2c3c7510b0e1d5a60ad08b0ead30461c3837f0e320d0a607c1091f8d30260d9809503d5300e2e0860f089a1c9c8584bff8b9a151c3214bf9837a089a336c1030e1e149a17ec66704aa095c336871105f9216e149885a97ef18348de4bef93fa35521d7c1a7075d1e5e2e290648163171405845b58b6a1e5a5f6c0451ec51f6e2e28d448ac3171488e41678ac2059a221c4430fb51f2622087c888e711042394bdd8d5641aa5dcc617246d24c60d88930800b02e40024b9f808e09aa411c3cf10452e3e2d986092215147e0d8851e8bd3171c2f44b7f8b9e48d25bcc2351aa12d8e1be91c2906717244194add8ebe10448914ad98ece41a2563c3311a1d147e1168d5c8a2f158c83644a38a6611b428b40c18c0a030428f406b80d6128c2404ab1840e18bc3b3861f0c092a8e260888c953b1e9c90c4a93862e10d2547c6650cba1b1a53fc3d5086929d62e386151601273622484470a96040c29149958a9e2732439c2d1132a21cc75d829d1a71287622284470ba212e24bccdaf12f11e4620e87910b1e085a500c25b05c21c124fcc7670f0d250e3a2894293e31d9c30249cd888a111c04e85d1096926561688d4b1dae0a2c78a4943836a16ba48ec1bd07511c6e4d08999089a26ba2f9c3c9205117a630a857c8b4b173c82f4153808e3c4203ac07502a62ada196c5d70bca3ff20a9c13f1832103405a89f1200e228403a862d0c5e2b2453c841f15d902d605a82c305a631d205acc79058e327203ac247027e01d46388bf3079e02d42188bfe816b04fc71f8075816a04fc03a824717de10c40a940b5827e01d405a415398b23c6c63040b59916303c14e8cd080eb091c03a83cf027e2ffc2188bf919a101d603480b504aa091c09f85a50c5a169c317891d1de61ac445083a5086a0cb44ca907302a601d455185e909622e3c5898b291506107466345e99f520e1c0ea871a82a717cc2f4850b0a12250c0248153014526562f985e90086051405184b1095a037407180271f4e140a05ac247027e30642068995079e2fbc48e80b51b86228480382fe932b04fc2068c19139a2654123813f008601a4779809f07aa24724e6c13f081a306412385a30b2a2734021814900d23bcc142891d0cae19841ea80a5096613fc37e49cd827e26568398c08881b103416982e11995103663c82db1911091e09f8275139a3064549840d1e52091c4ca8a010c7605145f98c091e1a1ac416182d305b60cc41428c751912008415e90c2932b2a3c5498ac50c522b643178a750c5a341c56e4247827e2a3c13a89cd183231e41638c9d01720b846658a93081a3ca42fb85f507ee27c41978a1d048e265453f908917de0db44fc49958c5a18bc54e8adc848f04fc13a89cd152610342fa85f707ee306463c82c7193a02e44ca8246953b29d420f8ac493f3310c54785a30b4a169c2f4859506de301466689f90ada32fc548c04f0d26414a123c13f04ea27341238c190b4e1654548836d039e07aa548c1cf15212a4e09f8275139a306454e8c79058e0b8464e8a9319952a7609f8275139a306454e82c305b631d45498c88953b0b4c13a4a939142401a548c5a70b2a26540f842478c5218bc123863a881b10344f84a7f8c5218bc121863a943b18b431789931236107c4b14a01939a09d409f89950c7527c663e82d3197927364e689f093f318b4314862f177a)) (q (ReplayFast.packedGroup 6 0x11548714063a2de2ebc24a8465093245bc5b580630b4a2dc42378c03177511be031849922de2dac2d2849508ca2eec5e08b6f131e262c20f846f15b52dae24a8465093245bc03186190b9e190c295854b16d60d145dd8adb21ea30525b5cbbb169e2b6c5da845d0d8211b40b985b4892b45bc5b5861909292b162d081b32085018e031902488cb12648b78465081209d2455d16f178111ee23d85ae892b3f9c5d3446592962d3a031c4650c622dac031849922de12544558bab0f831f047cc48aba2de1264318806316d6119424a8e3f177512562de8b4b169a14e43059185089a18d40b9889710d6213c55d86c1092a22ac24e44658c622dac03185bd093245bc30e91690c1a18dc44b886b0b96120c2de8b3d0b0e1c845808c05206e014c232865b1f2635b22c3c587199a2b128b4d16f093218c45b58f110c3a172c0da85630c5a1d142d7846b11862ebc2de85390c1618d444b8757909e172c3ab91950935439e35786c696d72dac812d16f177d2dae8b7849916d602745d34b6b96d645bc5d74c2d969e30b45dd4b6b80c6182c2de849922de2e9c2e88e3d02e62daa651cb4f08022e325b5c637112a15ac57280d504e911be1dc846e80c745bc0318bbe8dab16648ba406380c617043068637112e21ac36a914715ab45bc56d46d58c1a018c2e08637112e213c43584830932252c8b786d516da2dac8c2844d0a7205cc56286c1093a2b54455c0790b1645a40f446d58c1a018c2e08637112e213c24c894b22de1b5403c8baf0a7217045dd8adb089a328a36ac49907a245bc5d7849903d205cc4a5916f230a2eea031d16f2466018c5df40f1a0c222aa031c499013a17443a8894b22de2ebc5b78bbb15b607dc30685bd0c6e224c7fd81ad042a189c2af873b110e018c235898b131e225c43588951faa21147e090e10d7a1a8435f8723097612e4812852b08962ed422d84c101e206040bb85e709ba1b54873508b835e061c0f548f1a1161d5224cd22322de23c424c91cf0f42187c7f38ba703462f0439c90df15b53d760be857294b7068c52d4b8b88062e2a52dc3c51eb912668b78a5f244218647f3916f20be296c8b792210c323f9c24c8ba70346171456d8bbb07963e5224cd235244245bc2e3861909322b6a91ad2210c323f9c919d16f174d489e1dd8b1d1dd1488e8b78a5ea44345bc4788a5ea4371bcc85fc7a90f0d3d8605d80e49e23120c3d48f1091e345bc4788bbf0c1a1eb456d4bb189a630aa478c1a322de23c456d8bbf17760f2c05748f1834645bc56d8bbf174e0f2c46288f102e613ec5a74ba38ec245345d3870f16d314cc5da4ad596d242fc5b64a5b97622e8c56a8f6114b5485690a8a2f0786292290ac3c507962aea909c8891f5e28ba75ace7f059e3ad2531ca6322b1482e028819aa40f11fc03b51db85c63a2a1dec727077943f62be90fd1809433e39c90cea3b30ffc5b250f9881e43e260ac727182928a61df83c7079228a28e1cd211cc20a2c7354c57830e315a8dbc5d1031e015a8d7c5990749468e12c82550755465e3998162a0bf417c2cc8c74a31b1cac826493f880e24fa8c4c3bf0b7a104c88e83510ae919b623a866c985f024c0df8c2ea307096412b83f2a2f71cac8895177880e2c52823c61d208d429e39990a699571874655516f880e09d28b6c839079945a61d68754a2bb21ac666512381fa41825a4c6930d222c0259ecb491576451c59e507d8096065a7e3c40304e93e7e2a28f9e9f5f0eec5624f118d9a3ac4461c6c115b51f765c885331729161e1e185868cab0f440da81e9186e3c42307c1a31f5e0852237c60f0b6e157c0d6873b0c4e1b0460a91471f8e1f7446088c308de420c4148fd5072a448c83e875d0ca945262e8854f0975451e2e0917a98af082462b5137a306141289ac551064d44962f68fbe915744d401646c38e5222ac361511781b2056a80cc2bd07e509e6192901904f131fe32e802c9123131c2a285088aef224463f89d888bb0f442bb405788ba23748ff920d00ad3f8e2968fe2a22722e48a6480f8b7a105c39c81a3101e0cb4449911307e9161e3608586906f0f2453545758e7606b42ba46f189920af43784575872a20dc5798575222d44767ce88c111963fec57991179f36444e2ec8636a05f16f4817510d8b12451a885c70f2299442639d83b5082606b41cc87550856216c10d510186ca396a87cc41316c943d65a783c315b519560b28654a1db2dbc1dc8adaa1d32dbc1d88b4e8a2f06cc28b50dda1021812708cddd1a9e045c70850d38e8e43a2866c62b08ea159c3a085ae8fd714ac3f550b191ba07ba846c7451a15336e3988cdaa1170d743a750858b9a151c32050818eda32fc1fc84cf8dde133a83dc5311f9141c6298851882c7171c0b1506d8b9a11d42a384b48d97111c36548758fb221d2834c76707f20af437e48b38a7622ca832c5c723fe3de23abc86b109e1d5c8b484949f4b0f242e28739082e3e92607c475181d414e67f8d050c7e33ca818c7450f393e7639d83b50ea509f61e4886b1aca20d43ed8f9d0be609f41ca83990e2a059419290190499405e4089017064940a6398872d1171407e3978c049ddf0d8c7774ffd84ee0a12630c6650cde1d246304ff98d5e1b127f9c65f0cce1b1a7f7c5b722b93fb62f084de9fd706d41d44a3187520e843a083409383) (ReplayFast.packedGroup 6 0x3ece2e1906e9f531744365802d012a12d27cdc11501023f42493c23b124d03ee43b8ffb03ee03ea07cc1b3045603e41104f95813a174430d84550572153c8db84b503121b2c06c911e8f771cf47d4418582ca15b438a81850f761ca278bc28b053a3c5a7a3ccd90ab93c465bf8b5c8b1305a41064355892a16240fb835515c93b4e3068ae50ad6225431c488183ee16f430688809d9f16f48884e83978e30ce918812c981330246194de3840e1e647dd85ad23d51f1e81c87ed1bc61944191408d8cf6124404687c7089d39160f881ed00ca011433a4c7f84a631fc1384e3f808e38b634782709a6315a42b1819a81a7034c6984e2b836208b41134c898b96063c6444c2d836247c2429c67b049a113c4298810982b30b460a4e0f840e36ae3b6862d21b9367e76982be8937081c3b68fb28387170c2c681c30935015e2e480569ae30a3c71646ed8dda0afa45fc537117d146e43b88290a3535b62e283c90ea535261e784389a470de48e04c6b8156035a634cecf1dd60a4c75c4c339ca239541548e5a985b0b4c17082df1bb1305660a82db05ca367a60aced905b236aa604cc09053e0a6c74d4c099d120a8c7414c0784ee4672601c7610c321e843c243998e7a0e62528c54114a12f1e305853d0c712ede0b481948a3b1084031451b8a3a146c2c5913895bb0f4c847427d912620a456e88970e72069c20a827c975706c41178226974b39141b28e2a9747068c8e54b978c1a18da5b8cd492225114e229841d081e2eda229cb87082e2e5a10dc21b1126114a0b8c20902e11b562d986d496d71d048264b1d87762c7237ac6110de92da62b192288b83170481e487b8a6a21ea56fc5b91f2920668c18818917f14fc5e34791a2ca1e722ecc20110523fec3af87908bab1c2c3b39029066244f22c2c1ad117d114e077853715be114c2ec85d50b0a08648a58f46967b1c3c6854adf8a6e18e410d889295a7001c23e911a93ab27540408ade85070cdc1414acb9ae2048c7074a098ad2159c19f49958b3a148a467c70f03fd031e15d80c687eb2da45d343b780fe0eda196c5bf0346107c39e91bd065a17641fa48bf8e7a0fd21dbc3b70399086e43b8ffb01de086c10c858d21ed19b63a291a3222515262a4866c906b17443e781ee88bb16f422e4061a31201823c9c1b303dd1d5e074888c8d8744fc39686730e6244fa351c5652375189e3c988928ba7280c29b8ba48a0f142c28384c70ab515d629f8533140d05c619a8170891709fc7e943079296282213cc0951fb507fe0818545098e1492030c5bd223a0ed420985750e2a06b445f842b0e76189c03086371f32114c2ec85d31f361ff443588350b221d541cc848b0cf21a8414986c280c30ed4209842b0e7606b444988971ff6420c43591711f36086c88483990eaa07fc03083070d4609e2284c5070a1215e48b04751834617ca36ac6090add19561858b0c8b4b14dc5bb45878c56428a22fc45f0af915ce565917115a511962638541231d11761e290c083bb020c360849a827319cc7ef905481f7130407791728123115c28140638932018c463916f01222efa04bc6ff08dd0246048845d090645bc36688c3012e0f5c2e084830c1a18dc74d889710d62cf41ae8586812f45bc22e88c309061b3404885c100c6187c24c88c7036a025c295860d0c6a3c446358c69112e1d1407d8bbb0f822d3a07dc5c10b96301c3ab4097893245bc22e88c309061b3403188c71e222e8c75540918932018c463916f177e024422e916f0c1a170431b889710d62dbc8a38ada8123126403188c722de2efc24c80fb012e01e41e881b5129611742e0848300c6187c463916f0c1a18dc44b884f1e221d1457a8c330272024429585450b822b6c5da86c12195024604b9137089218042658090827304e40acc275080625d2048c09121120774467413987a2032406c849502e61954195837f205a0e0a07dc49907a206d422e806322de1d4436a81e90b2e30cc0c3818d0ae603ec09c845d0932018c463916f131206d436a8c3323f6056462c8465005a132c06386031e22163e62d83a88273231c4c4813881f7231c4c483d103d206340c381b50daa30cc4a584830c3e03ec0ad9137099647e207dc8c713120f440f4818d030e06d436a8c330ea2165c07d457389320f440f4818d030e05cc3a885950b261b540da8063129611742e084830c3e231c8b782130c1a125431b80c9112a3f542c78bbb0ae61c8430f8f110ec22bd43c486fb09d609d48158605059a0b7c10680c31c9d163e619815b226e11242658d23005903ee06c802d01f6119224ac60d1f962b92237c761229904e606c8139005a119613f8c3488bb125423780632466153c24c846508b9125624c8063118e45bc5df8499246602742e881b503d605cc84783ad08de018c2a7846522de16f40fb860d0c6e224c44a88971ff615ac4358ae50192056c07482150b1e30b2237c0630932231c8b78bbf03ee1264919809d0ba21d44031854f22de16f43068637112622547fd856b08de05cc57280c902b603a410a81ad16dd11be04e85d12116153c4ca8c0903d60e4c0cf84bb096a08547f9845901d2445c016445d8ba202741eb8e3d211e16ac0d784b508b2066a048c75108ba025c0488187005a132c06c913688cb018c8b784650a9e2e9a232c4990b96018c919809d166e))) (q (q (ReplayFast.packedGroup 6 0x41c4551812b089611ac5b980790b9212d24d2c72102122954424cb370c362122440c5c72146146e3928b6e83bb077428d888116ca081c74c90ae91032204459c3ff16dd22062e38725846a417231ac10914aa11ac23a8b730b8622ca18fc7f510de1fcc427810914aa16ac5ba8b3716e6170c0408535063d16ae30980d120f5146e0ee863516de1c843928b7b0a361e8431f863d1702354431283ff16ca44b40848a55079216e40be86110abe067c2d585f30fc61f943df88871faa233422d87550896121c35e84b316e51c966b191d88c6b1c8411a861920ba1e9c2cd87850c0608820eec9f716fa1c940ee8b7b11022d940848a5502fa18342df8635112e3594896819f0392250603f8ac89103042452a817d0b7e07f4884889e8e4b2df44fb81dd0212295430685bf0c6a225c6b2884f0e421c945b2861d0f5e2dd459b884996e602048938173038e07243a681c28f5f042452a860d0b7e18d444a856b08022d040fe88971aca21ac852817309f62dcc4238ac88e4b27dc0848a5516fa0774306912d033e46ac56446bf96ea2cdc5b945338c3a181228dc3ff23da2d9228ac1b1225907760ee853f16e511ce8458b648213428c0828b7d16fe2dba082c10516de042458691190f35043e21a8b6e821327dc0848b730a7e043c306888f113a1f645868ac906ab0c24424410fa21227da084c5bd021e3f54422856b0c1a04248658b810ba2077431a8893112e3fec4358e2b152a427c5b283550a2a146c0f7819f036606bc44091a101da03ac5bb8fc516ea034485290cb1aa2120c5c0896d12de25c44b5876701e200bc2398b7b0c3a46da239c8290c4a157c0bb88870f5e11cc35086a50e9e1e3c2b68fec8a3716f430681dd0c6a22743ec807915922c340678dae8a2b04240b9910912810d568658d510ba204241d683d5223a1d4c5a091a10e422d145bb8b7b1f8a187488d425d889605cc8a2410f8c1a225408789f7111e2dcc31c81dd8a7a16947e28b74821f08dc44a860d0c6e18e42dd852b16e6027418b8160821307dc0fe8a950a3e2d92082cb6f21962e040848b65020a427c54a410596ca432c5c0875f03fa14cc4fb80e90c1a18944b68971036208b4088810b020a24c48f48b770b4a00b42f88c8916f616f46a889a50abe224c44a88970bce146c2b58fd510d614545a28887168244740c68c11008e07a2084cb6f0a6627dc28f8a9503ee16f40748ecf0c1a18dc44a856b112e21ac88e884f0b1a2b2412e810916e614fc0ee410987862d0462b860d0b7a432c31b889d0fb2225c43580e91d9e067c6a8896d12e2120c2e881090e9e1d9c08781ef012a026c078410f8e423b3c0d581a90b7a05cc0c883550e4a2dea084c0e90d7a0ab4154812f0a5614f42d28b7508ea043c0848a510976012466e425d959214cc4fb851f152a07dc2de90cb01d23b3c3068637112a15ac44b886b223a06ac0d4819f1aa21d5488686bd0d7e1b043908b730ba20d540b981ef012a026c4b8896d20c22b243b380f107f2315c17982e9161a09ac5a0825d18d10d565b9860d0c6e22547ea856b03ee25bc4b590a506aa2dd48e48b3708b62dea88ed0cb1aa20eb41ea8755221a2d0456487210e4e1b045bd8b730b96187459b911b980a2dd488bc173214914ce30690cb0a6616f46a891170c6a2dcc44b886b0f360eb486e87548a67445c5b9853302062dda88bc23701d2432c5c08b0d222e2d9428f8a951d9e067c847911987aa10245a05117a13e03fc54a4c33986618e2884c0cf161943d607d87eea1cf1d843cf50dd8d822b22865c003215f2dbc851c4071619422e07f91eca0df0c5c21d50578b5212d282ac6010be2153c22c80db0a09413634790e6894f16bc25381f0a087096412a83a0a07b081c3b683f88c1f07dc077860ea047186c22a85029ef304443cf85ff0c0614a42d582289e3703448d3889e9ddf1c9c1e28fee9c870ca47e98e4307e511a680086e508d20afa3b2c7330c3a1e9c4698a750f061e1434984f50eca1bf2540c40115013b9608b81c89d3f156459b855a9d3b01a476845778aee09d456dcadb0612282a562cd8b022e345a4a1c62d12850b267288e6d0592362a3cac1af15891b9e31687950dcd355e071861f01752e965d283671ddd0ade1158d56845f08bc15b41d183ca07442d74e99846a08921d1c42f0745390e17384349c4b06f41168931086a089c72282ed0b320ea263acc030c321e843b387870d2231d482b8fba9c0f44643394a61836602547ec41cb834e0eec0e54a0f91ba43f24eac61511ba3de24e9c1bd1383088c811822890b310fc42c4525886a270472a82e1058e0b7c74e8e711b1e0ba470382e705d60c5c7328e9f01c612ac27c84f300863a642928d19023e144c14589d29383275470f820f1b1e01344e049d580a2270681586951d3a0b3c1728e711b1e0c5c25546d79e36160c60284ff0b924562324c6491c3e0d74712464986b60d9c75040858c922754042807f141d19264e08a60856f173c32440738dae0ada006c00d050a01cc2d74e298036004c0514e179c52386c70a82871c2d38a6714820f1b0938a61078d8b050e361a6cecd9d06c60d941a68e429b3b36741a783671dc9367671483511c5d1c1638282e5059e3672816c013205519f633e82648f8f0e343e34fd1851209927e5c3b3215d154e2a985cd0c81) (ReplayFast.packedGroup 6 0x71c0c98a9504c206844fb810914aa01ec4108b7b014207e43fe87ff109e35943eb825c84c304242e28a5484bb042452a81a3039205cc10785e9057204ac2258b7301d203bc24b912916ed07e605089f70212295403d882116f618542e381f70346468410a8b7701d2150c7e28ad31fc1071e4fb810914aa01ec0c98a9510422dec0fb81a301422dd406881c716e6170c04090b30c2a171c0b989d520ca414a0e3c193152a27dc5ba810914aa01ec4108b7b014218542e381a103862ddc2a387a70c81070e06880fb0fa21c0a0d0c10914aa25044fb41938142043e11a81079aba166c39240cb8326015a050c07b021229544fb896f12d62df430685bf1fba22547ea8f5d16f602845ba8107021e2d040bd840116ca081c0658b73166e0ae439587671f260fda065cfdd113a1f6444b8d65109e16fc04081c9038e067c2c681a1034a070c89684970cf603a406581f8821f01ec0848a5516fa18342df8fdd112a3f547ae8b7b01422dd430d8897109e27dc12e8b37021e2dcc0b980810b06112c86e849c84bb01ec0848a5516fa18342df8fdd112a3f547ae873316f5043e03d810914aa2df430685bf1fba22547ea8f5d16f602845ba88971aca27dc59b8b73010207ec0e340cb819a032c3d5885104c1041e0508b75021229545be8fdd113a1f6444b8d6511263fec2df89f7152a09040d181f721ae468410a8b7701d23f145b980811f6607241d6820f0846043c09840a1821229545be8fdd112e35944fb80a103461e5c56440a180f6042452a8b7d0c1a16fc7ee88951faa3d745bd810701421ccc6a240a1814201ec0848a5516fa18342df8fdd112a3f547ae8b7b02e605ec27d8b4083f70f2c56440a1952a13440848a5513ee2dcc2ae8081014207ec021800683f7042452a89f716e60204268855d01a2029c67f40a193ee13442ae810914aa2df47ee889d0fb22dcc0408fab014203a403d860d0b7e22547ea8f5d16f625b44b891070f5e44b45b240a193ee042452a8b730102006c00980a1000d041e4fb80d109a22df403d810914aa041c5b9855d010237e46b381dd8086028400d80de820f01ec0848a550c1a16fc7ee88951faa3d745bd89f70b921874602825d160101ee0848a5513ee1c8403d8a95034607dc08381fb01022dcc0ee8b7d0c1a3f7444988951ff615ac10a811700fa08445bd8173208d07764fb810914aa07ec0408b7300f2041c03d8a950e420c7c5ba87e703ba3ee218fc1f702122954068831f16f605f42dc88a300fa112c3f7906d01f62dda18fc0d10c2607dc0848a55034629d40b1844b02e6451485287fb0fea0c7c10a886f16ee03a426f84bf1f7d07ee083807b152a07dc0848a5503461c844fb81fb16f611f45ba861301a2130c53a8163089605cc8a290a50ff6218c3f287f5063e08540e4886f16ee03a42e184df0c6a2dcc25f8fbc898727dc23e8b750c26041c03d8a9503ee042452a81a316fa09047ee8633112622741d68ffb0fb2435c3c08423021f0c14087447d93ee01ec54a810703f62dec0848a5503461c8459b8b730b8611f40e4817302c626945be884f0a2111f64fb807b152a041c0fd8b7b0e422cdc0fb810914aa068c3f18d651ff6225c8d082151fba2ddc0748b7d1fc2150c0b1847d2256001a0fdc1f7021229540d1861102fa16e40e487e30fca35947fd856b1faa225c8d0807d214a116c7ee8b7701922dd42258b7d098e185c2a18504820f01ec54a81f7021229540d1872113ee041c0fd8b7b02fa16e40e487e30fca3fec2b58215023601f20fdc9f70e4201ec29581090d7e2df42e386150c8619040eec7a7047d041e0fb810914aa068c0408125023e2dcc10a87fb0ad601f45bd86bf166e2df45ba911702c501f6308817d042101ee4fb810914aa250403d852b03ba27dc03e8b6f020e2df430c8235021b1e9c32341078222169203ed1d9084201ec0848a5510922dec0be81dd13ee01f45be82490a7a16945ba8107021a131c558856918762fac0228cdc80fb1d9c103852b021229542dc817d0c2218bc390896d12e2186439383c91682071c6b18fb70fca1efc3d08fd5119a354422d875508961af42468b730b9a12cc2ce847508ee0fe41fb8605018a0cc47d384ce80f707744248b7b03f62df403d807d16de03a40848a5502fa27dc1e481c70fd21f5c32a812e80fb1c8411a86190e4a1e9c2cd87850c06088a03dc1fb16fa27dc0848a5501022dcc2e6851b13ee042452a808116e601ec03c81fb16fa21245bd85b902fa18440ee80e912de25ac03e85190fa21f4c3ea88771faa359422d888108961a0c2c681a120da47245bb90f7042101f60848a5501022dcc03d807d00f216e40be861112de25ac3f787f310ee3594389888108b616340d084c28a330774074889e8987112c341906d16ee146426084c320b5227e4fb910913ee19540964881821229540be85f283f7042452a884916f616e40be81dd01d227dc4b7896b13462e3c44e86830fb2220488481f98256227c03e808100f607e40fd905a9103042452a89f710922dec4d1889d0fb22254422817d0b7218440ee80e901a23c6c09682db161921260ee80e91102044442446bf8a7e14f435f4849821229545be85bf0e4227dc5bb85a51d3e3f7444b884f1aca36bc4248b749b5f042452a8fdd113a1f6444a8845112621dc06884c10b56)) (q (ReplayFast.packedGroup 6 0x83c6f94725823233ca2e1c1fd0b861134068817d11451ad60c89094863b0de418e902a84df43141374635846218bc07f908b10ca47c418b86350bfa08142cd85ad001a198435a82bf05fd18d611880ff2116219418b82fb0602081480a45b58c3e161a1e2c2332115041e2da83c50c6a1c9408382748e4b471c31a883711022de45bf87250b621fa40d388b28fd328f4523841b0ebe45e48674635846a09d22dac275078a084c2da86190f4e2dfc31a8b27147620dc3078f9b13bd183e4248724878b16d43078a8704ea10843d38b7f047a017c3f485c71106277c51d8aef034607dc0bd85c5078a43043f187e51ff615ac8d090a5160e2ee4582488396fe108402f85c70c32291444f865580062ce2319c7a11dcd183e2da860f150e20dc0318b7f00f606b44598a448c1f220c2da82750f4e20dc241800316722a1c30789df1f3628ea307c41f0f4e3a9a2dac655119244c413a87a716fe291c2e2860f1512068c0fb863300be08f42e3876513d62bf41e2817b0b6918ce5bf8a470f4e48645998a5b1a922bf2307c7a7046a183c6a48633163519564b0915b0ca91c06366892d1d61195613a87a70caa1ce44b08ab70d9a24b4758823d0c6a1c0463e48c9884209d232ac483106e195411e82748cab195424188370b9a220c3f4872504e91fa611f87650fd1195639c89610c3209d43d3865511922bec1e2817b1eaa1c846b08b1892c3220c522494185123d6212ec72d04b9232e17683a8918b180428148b38e7622ca45ac741066e0e922c7c7450b1d22ce86f8ab69163423419483cf11623f4a44fc1a3244d20de41b888396fe09d20e1c531038522067e38b1890df21b42714863836203fc1104857809634dc0cb483784ea20dc2e6905c90a30f3c72143a3879e0ca41f983a3086920de51f883713c641743d385c7164205f4713896122563c8469048498b3647c241bc3170f4e10ea2efc87b0b22177c8d047f583ee43d485247e9847e108402f47d58b8640d23e9c0ef0a6a11b40d191551f651f1e2e1808122a11ebe8258c068f5739a41518e4c8f2341d474747518cc61d1c1a083a48e530eec5954709956a2772381cf23053e3c4a37ac5bf075d0ede2df81a7076d1afe29e87088cff487c40987828cab18645938635846a2a1a319c40115f9189e11e91d68c1f08d440040559026015413545b5a1821f8c3f28ffb0ad646848528b2d17722ca22d2c1f714d5154e0279090810f070404341858cfe06122a5c5cb160111f614c8e6488a30b3c2a586f31c9e154c24185a51cea11f47388455009a114413583771c3111f6379854b1c9e16d473e84551e0e11f2228cf071cf200fc22845b58d3240ac02684548b4b152c8028e4e82cb05943e345538a96393c37985531cf23c1c22a45538a96393c2a9805116c609ac73e83770e9a39c22a9c5531a2a152c72790051cea124401a86f31c321154228d0051cea19fc0268f3d04d639f41a2856d08a2215c82287290e9a1c54738836b1cdd154e2a982db1cd9154e2a58e4f008e1bcc22a81471c5203722a5c6f30985146e0b28c8488ab11546c482cf1b2d146672782cf1cb914462b68ea889870b841638e7a893b076c1ef4499859a0b7c727447d8e9a39e2239ceb322fa3aba22ac2e5059a39ea20cc0e308aa1062160c4731b120b046c2447385aa0b14727445585b20b0c6c4441981c639b41668d8a88273a042b6803f0e2a0d5c45a43ffa2fe22921f8c1a71639015602a920e879303fc5fc431f849214541224261882610645c6425d8ec644ea10bc60d019e07ee1858c32838f05f422d41098486126203dc10914aa01ec0b9817d16f605ec5a0919716fa183427d8b730f5a2b2203dc07b038e2df430c81fb16de1e9c11e85532432191c8e78b7316f614ac2a58b7516ee11b486e85b483f7071c5be807b03f62e0410b8a950466417a10bc1c716fa07ec5c0896d12e2085c63a90f8842f07dc0848a55038e2df430c807b03f62e043d0855316e6170c41b41fb821229540fd8a95034607dc20b82170ffa35942f941fb838e2df403d823307fe11ca0e3c25d16ca07ec5b7810914aa18c40e388971aca17cc3a8819f13ca2a5212ec8b303f707ec5b28403161907ee03d81fb152a08c484541fb821229540d181fb118907e6313857a834b016c0d281c8838f04242bd8a5483270fbc1f8407b8212295403d88cb15e615ec5be8193215d06863088f5c832718640c9852b038d01ee03d810914aa27dc2e2825d16fa07e45bd861102fa20847ae8a95110a1efc0d08b6f16f209820fcc25d16fa064c295807b03f2234a130cd5103f61d4a0fcc10914aa1e9c3d081f916dd09760848a550b8a064c295807b13ee183429f853d0b4a15ec5b98b75098e119444a8fd51eba2dec2e4845520462f7452841f99aa235b20d0c3c9221a17ca0c9d0af0142042452a89f703262d940fe81a104c207e45bb87a71f722dcc040825d046a2a540d191a110f645443a5860e84bb1e9c03d810914aa27dc90c8b7b0c223d744418fe916162b220fcc6170a86071e3d3807b13ee042452a88d30c8e2dec11a8821152906860c98b6503fa028403d810914aa27dc5ba80d1038e2dec0d085c703f21fbc3fa8ffb0fae04ac39280e9152a070c5978b7717021e9438791dd0f2107e60fe90a5080205cc8cb8b40838f05f42dc86f48327) (ReplayFast.packedGroup 6 0x1c0c6a182991eb11c0e1478297052a352a151c2a3106e31a414782971dad0a8e46f870305360a8c78a48df9d723adc1548eba906f0a1c1468940844718bc30285a1044520862978a169033095c0098027017e1ba2391c26d04d6196400982be8e37174404d81ea873f0e7c1e64607837a28c228ec70f1ef10e8e38781b102223de411485a9220906060cd802d0366219a066c611019a060410843759af60b4c6bb421b8c32050e32388370b9e08fa057c0af01a7000c21e40af86ea02bc06989a70286108403189b5137a23dc51d821a82870dd4057814301a626d44c889bd0a3a41bc683807b0e7216f45cb889710d60e8c18b895b086a1f0447883d3135a27ac4f1451d815e26f41ba89b501a62644683807b0286084c4d380270042044c47b80ef1c160e8c38d4375815e050c303851d06e914661dd903e86eb18644c887a720ba2dfc6b092190a321c8441183748a3b034c10989a7004e00844de84170a3a044c47b80ef1c11181e82f80af815e10f64c88407128d02be0a180d3015e10f43038d0712e22c0c38dc95b0812251a303c003137910f605781430ece034c4da861916fe08f43c289df122a23dc3908821135902be3d389b50866050c0698213134e009c01080af122a08dc0898019004e23dc077894701ba24ac06783091add02be21880030382068c057885f239626f468389711046256a057c1c1003200ac0cb81a30b7a2e5c8e588971aca02bc21e860712e6458c4d746079a0e01ea21ec0190cba40ac86c8924815f0f2c05789ac84fb0f3c21a40d394a225ec069871b0d46034c13e871b121a248400c802b0276065c4d4817d0e4625a41dd82071192181c2248565156226742e289a703962cac3f28721108a2194479853108791c8e09d89a908921594558899d003219bc013865d100246d411889590e6a23cc06f872701a2360238dc921040e27c2351c93f131109f6490814301a60ccc4da40d392422944069827d0a3e25ea2d5c73b034e221a2abc779070d1376580837d0af90cf61b883730b0509f60a1820710ca09f40a182070842269c00c84490cde159401580270cba0cf409d8ab10ece232430680df09ba0fdc1fc8819067e42ac07482e900be09c460a877d0aae286439388e48aaf033c9088c32867b050c09d833c89bb14dc29788ee867b269c51d8143237e0cf413e8019005615ec0cb88971aca137450c916311cd13762bd88971aca2254422860d0e4218c48df84490aca2ac44cd843d8032009c06f89a70982034427186f30f06156483b8d7d086205f46f383bb12cd0cf613e81430c62269c00c84490aca00ac01388e10a6e04ec48589a3112a2ac4422890701be065c2d580d10ada296a13ec1430276050c13e8217067a18348df8957076b05ec67242178b7a085a19ec42712cd09f60a184490aca2ac448585bd134e241c7868895112e3f544358b4511fe46fc2de890121c223ea10bc17d221d07ee2f886031845034e49080d3028729444bd40d381a604ee30e88c881a723240a1859b040e18c44d384490aca2ac409d897f130e270415b82750ba223ac069897c827711242b28ab10286181c09d89a703f6085c203893a842f166c2de89a70a5e3c34449887704fa0cf485580e9154642ac0748801040e18c44e985d1045624e410b88ec867b081c3188d5d04522704499822b01d2085c473427d934e14bc22485651562166c2cc82070c6218bc22383b5082a35744e081d1045617442ab8f7c83f711242b28ab10b7a10f446f89af134213042978f0d1126225444b8877108a3f544358d65168a25748da89730e760ed47ce91630eaa1c8c48b85d10e36266426f84dd1fc6035419e4143827616f431789a70d46050c4d789a11e1a225444b8fd51aca2d144ae91b518c225cc0d89163122d050e351813b134e181c55a8143080e24f20a1c88b112a3f543178b45028625548da8c6112ca06c413e89068287222c44a8fd5168a225c6b2852f028642ac8da80e91f86489449781fb11c9050e3178c61033e06c40a1840711f92ad62de862f12fe261c7868895112e3f546b28b4512a646d4630819f0362050c48146a38892159455845f387a23f4a09dc4490aca2ac44cf876d0d4618742de89a71e1a225c6b2813b215644b40cf81b1122a26b40a1c17d22c617cc4b1413b934e16f4786889310ee14bc2248565156218c40748aa323c61bfc68585990b5a35744cb8445088e2ad40a1813b09692ad62ac8a5504912a5611e91d293e318a422485650c3227c210cc1f704312a3e2288e8a8437105c10d431f863e47b2544c2e923d929ae3bc8c1494b715646be4a558ba211142238a8f096529462018946947f2dfc4ef499b92ca458c4cd49eb8b92217e30e8445003200ac4f5857c88371d7c20d885e93c7278c4cb4a3d9e660b4c7634a3b8a6e23da500c22b0362454a4fbc22b0362423a4f5c9d51601278e360892a93bf111400c802b0bd229d44eac733032926962b284470b96250a4b7c22b079125b639080b092d716cc663420184023ca2382ca010e09258614282fa91931d9c351c62f040e1a8a28cc767088a0064337802b0cba1e9c3c281950bd21cd2261c4c30a3122ce11883c8913f17ec2fa85ae9107287c55980ef17bd103e2078ba09103187458046418c2e19023e3c1a30f8d21260a680e2906f186432047e99c92))))) (q (q (q (q (ReplayFast.packedGroup 6 0x83c16280ad056230ec80e8825011210946244089858a158c18a812317d2078402f408780720a6c12f405d85520c42017c4290b42164c0f7802f0063083c5f4402f858a048c1538a2d05660714628400b9dee112c064868f000217e42b185eb058a002c285802f1816136c8158b2500a215b45f4402f80020b1406485eb089617e4285856320562adc02882a7188e192c66f400b84a600cc00082c51dee1a0c01d843f015a0d14347824f0ac615a4107802f17fa311c670812300a20dc436d82b519a6207c1f48715105a1f0c7ff83250d3a002c3648483010e065a017cef700020b141298033041e02b40178031024601741b88c510852354a02ecef704a600cc000820f058a00bc0188123015a17f42fd83fb08521a3c12985670aca167c2d08d5319aa0fa418786d10ce61ac41d38c97071a2b0a018c001058a02b41a28c0d17d20ad41b8881f17f620b438a83eb180100be34782a7051e41045f84001800231cc017803106fa017201ec5fb0bd624d2018c00118e600c4787800118e600bc01e8373008100f60008c73007a00bc0448382807b00c4017800118e617ec2f58f18806300046398031008e158c2b4803d06d100c660d8bf50062326c04c82d9005e00c464d800118e62adc1558291054e32b46468ca10d1e1ac41e78a43205502660188c9b18360b6413a402f8bf617f41fc85670ad20d0464f800118e6158c017834706a20524650402f82a6306c0178bf5000231cc0268031193638b465682ab013100be0008c7323ee013471f824b1942000463991c1005d092e0008c730bf617ac47b878882a70004639827b0ac615a490541499d8232d204cccad00f20004639859d0b2640dc65384b909222af2018c00118e600c4044cb6318823cf41904031996a00c402ec00118e6014465a881d205632843478088806300046398c41006232b47838320806331040008c73013232848028ca70ada01745fa80310b3a16842c986bd092212e40a481c103d610b40a98c1b009a3c3c1358cb1068a0dac0c28c9e82a7158c59085f90bd6032406a8bc30a0a055c18c41498b3a164c02e86bd09722fd465384910bf2158c2f5808518ba052c0ab8c1b1952141426b8bc28133017462085a10b260eb40f7805d17ea07140008c730ac64014653856d14d902263a68cac80bb0174650800118e6339c77b8699005d01760008c73008e17ec2f58d2302a501062fd85eb0f1100ce355824a800300cc0008041020e0b7c60d83190bd6164c0a7814b0c8500ce65b8099156e0b7c60d865117ea00cc00084230d0a01040a48265100a203481c87c500ba32342fd859f18b61ea202ec05d049a32b43668319090604540444651813200040208ab705be3c7460d40998002010404c8cad054a2fd418c814718360b7c13a4099996e000402085fd0bf617e42b285690b3e1b347f987a90632316c646828b17ea024c09e81470132440a325c56d09b62c92289c49110a5000602080010a263282211ccb508461de465b4513885a3172211c92b0845114e0be8b58884701040008ca1196e10bc13a436998820c861078c1a8083010464d4149868a0da41908c4080830b4c0208cad053e2ada020c2d3008248ac646404185a6000465085fd0bf62adc14e8bf51de60e6c65283f9193e0d341f18275079e2bc2000c00119360b4c14d8041100e209c0a4424b8ace159434491ac8293326c21483108083000464d829b05a60d6412f824b00821a0465840418ac6010401c8ca71522306a000c00112663172000c001191a329421185fd0bf60fe42d082ed045230c42ce85f905de14a4659859f18b62e345508453083a317428980ef1952055c506409f808616742c980a5013e0524259434980b60474044402f805e32b2190c04b1a6109ee1078c40807b065c0ea8c5c805f1d3465a4001851209cc1d685630b3e16841d4834900022044403802f0d0e1a046538cb11522306c16f8928805f000440888070b3e0eb42d0827307520d247e8802f006600f45fa8c41125e3172000c59f075a168413983a9069232941c782890ac60c843f68805000243c413d8cad0c963f440208033194e119c5fa40018512158c000805d1fa219f45fa8687195a119c6534349868a0d245048c9e864332941c7859f075a168413983a9051217f42fd85670ad20d641fc8343193e1f841f18651064124ce2198cb6925f158c2b481d5032d24ae17082c71961245e48b892b05b60b0c6e3492b85b2245e48b82e5059e36e248bcdd9059a3cda26cc53f1789135626a8df31f0e13647c444d589aa3e4426b8e0089ab135426d8dfa922b2e9c29d8a0a92172e941ad835906ba38ba164cc431ba50b0616082c8920f081c8d448ff8eda47d2429c03510a5023601a808c91fb171465741cb8b8a072a35fc60b0d7d071e2dc81c691db182c4b5451b86ae146a0d0c5b903411dbe3b788ec91f7273405748f7808e348a267c0c5099d023e2c6808e8d87187c36143618c3a0d822f6c5ed2101142630e85088f7706b43dd48f3841632fa478c5bf218123b63a0918c8fe31d1c3f848e594524852470c53d1d05237e14083a89097010c8cc48378ede2daa40ec05106ee09aa159c6db103a0aca16bc2d705ba361222fc61b08bd1c0e381883710960aa41538d38906f1c0c69a8f1305563c8a381c703106e0a441498d58906f) (ReplayFast.packedGroup 6 0xcc421387211f6e0a5c7d3405b930a26040d3857b112e35944358893210616fc3188243153e444447e806302f22864075805a839b069c2bd889d109a225c6b288931052420c2df873d17760ecc7e58415103607e40e6839902ea0e54215875b0522405c6d046e994ba101c52046db895e1b6c3748b6d080a2cfa374c57b112e359437a8b4d080e2bda36dca5d080a292a257cb99095e000c36d8be50ece2f4430f88c914da1ba403d857b112e35944358893210608c450c8767040e0fdc18d8bd10c3e10840d3873d084e0eec74b87db03961584390839702e635843c488530862017c2ab80cf200a3c3c6f246e9840e0fe478f8d5d044a088c40c9107097e131c03d80e90af6225c6b2886b112621dc5ec85610fb6223403c86bd179211643e746db80062f9436d807b065a2aaa257c631095e29b403d857b112e35941d78b588db7294c6838a248da305ec54546c987a63892157c89d0fb20aba054c3bb0151043630c810c8d4f1ebc13b87488d3b08f454e4161a39a2ada0afc1610086057a346c0fd098e19421fdc7671ac217c41fd46878b96076c50746858ac647fc7b0459f947a0b1c2cf46818e2e1d2233ecc7b05f51946008801b01c9192e2cb85990d7519266bd8cfb038a373a2fdcdd3059a3cc21c6c5fb071a3cea2fdc2c305b2372a2cfca3d05863b522b2c403159d14ce29982c705a639b2299ce510586393a290cecd1c0a0b0c76d451b888e112429080ae8a0b141428d82c305b63b2a28dced9059e3afa282c2d305c231c226dc4db1b9e0b6c6f444db85ca0b647ad432f865e416226bc0b9200e12a6376878686b302e41ac446781720afa231cdd105a63692214c61d0ec61cac3c240898112008c009861d117a0d1c2e4919e884b34fc36b442381aa0fae0fb81a30e1201f21f2d1c505b20b0c6e4429387ca0a4c1488d0087cb33dc1558db2874b33ec6d882991bad0e361668ddc86f30de461082cd19390de616182d918390dce011801501c90da62b18532867319c43a0802d06721c7a1b2caf915fa2bc484f8a7c86c745fc374435d8b960d3a1acc04301c90b5e2288e7a85ab0d6416b8e5d05aa365a1acce5123b6362a1aac7a7239d0d3e30e828e868f18742c14325836a46bc0f7416f82de0832190c01502de403218ac023002a0372189c5a10b3e0e92188c30502520474565430f86f2204a14bc70b0e86342a146c28d0f563992146c28d1d360a2472d428d851a0a5c72a4263840e0fe212fc30f04be0b1413182dc84bf097c187c311068e0c3c1ac835d1ca62d8c74943119d1e1e441a783511c3e2d8c750430f9d1e0d6c70e42dd85ba39541b18e1e85bb0d641ad8e14858b0b141b2835d1ca90b1675083591cbd09c62de8ccc84bf09c4324900b002a097a138c0511ef6196c138427995c228d20d9c1b304f10ad63b380f0849b093415082a71dad09367ac829d1dd5016e39d842707761f6c0ba856100b61ed43dc87b7102e146c1268396856705f47e789dc809318042f880db0a8a0404282804902b50ac61d6902e855f033c1aa42a983de07a40d88244851f4834135427b8df6142a133c61d203d099653a8fcd02c5097e1b991c0849f3a1c68d81231b29092e1258ff1145d092e7f88fae83c3195c77a41538c322ffa06bc68f0d8d02b63b4876b117247f204cccb91499022600990fe810f06d43d783aa80e71e94493405d8d1a1a2c580403d846e06d456e4037837a03fc114403187a207ba017c4a908c5002e16c8ab700ba002c000859d0b3e00dc0178291007a01cc01c86bb1dee00c2039c02f050e026201ec02f050e0264017828f007a021a017c037005d00e612b85670aca1b9434a8672806f083c0058001068a00dc01c86570d6231341558ce717d100e61a2800b000200dc02e82570bf6159c2b285eb00722fa415382ab188e31341bc868f0ce61b943c4403984ae03242fe85fb0bf215942b4859f0b4217ac0238069005a0bcc15d902d0f3e08a462490050d2a313c01c850b05ba2c4c541841d165100de12b85670aca158c01b8c3d05aa0a7c14e8c4d17d20bcc35884671852312c05581190d0e099c40687cd01ae00e437290c280bb002c000805d041e30f40398287015901ce02e8037041e30f416a808918520d1412f8807104e01ca056c2f5187d022600582f7000101ce08c831280bb002c00082570dd601cc17b82f5005e0b64107805c810f083c62340738ace1594355868f0ce501766148c4d0232216a01ccc4f09b6312a019c2a3156d002e01c808904b2002c107805d06e6314c02080330e9a313202ec039075a0b140568345187a0e1c043880518aa40743bc8c4f00ba01ca01cc089058a0abc2fe85fb07f2159c2b483431632083c7e383cf188d00de01c8037187905263a68cee811302241078c44805f083c61f400b858a002c056820f18a200bc61f82b50d4e207c3d98d71189102661078c3c8017002c214820f005f022416280ad068a31146288c47056a0dac1b7881f187a314c8018cba8017083c017800b00bb0f94624402f855e17f42fd83f8801702b41628c51056a4074412881f2006022462282af068a159c2b1856906860e6c623808700ba30f4626837318a600bc0058467189502261f485fd0bf60abc18d83fb041e0224623842907060b1461d87210ac609d458a805f0dee08ec58b408987d2)) (q (ReplayFast.packedGroup 6 0x51c0f5479590d6451a0c2c6c1179500fe01f81848dd3033c37446c781c6186c5b4405d80ba1b1a3c8c7612215086e3d0821a8de314c43fa431d863a09aa2f6c6010bd90d2e3b886f084f7187c13d41658696059207dc53101f504ce099884a838f18440e3458b8b961e42047c58b011d175612c85d4894f174425340f1a30603c22d3c5a70f291f1628d8c0e8bdb17e42f645ab8b8a16aa31ac8b30c69059614a816482ff05fc77747c38a6a1f1a392c945158a047439247b78e8e3f9208cc1191a1900c60da80308f6b441c3a047b38ef22c023d5c18902e110ae0c781b5085606c40c7818903ae0ffc13f8a3088f718ac3a3847a8f4b111c22483b284cf1d8430e826722f63012056c0ad23e91e5e4f7840113fd1e460c7845e8ed7453482183c08ed310045464763958e1d261e08d0a8e83081c3a047439a1e0f023a0cf1f23011cd67ef8e068e2f08ac43147158a4602ba386c0af23f51c26311918a8deb1c840fd46458c8a0e02374c0d514251b6e2fe82288a0f3e9c28341f38e7a07ca368c61f16211afe0e4812500f91ade89290848c8b3d5c1bf46438a8643ea30bc1110a29183e8bf85148a5f1cf43128f97035a3fda265c61f0ec234cc3c387850df240a48fe44c18e5a2b1a257c87302c1119630889dd0d6e071a20ac745123908ee298823a880f398c74482991a2d06be00e81af23390f0638780af11710e663ee8b9c872b04047cf435b8aa21902151c7a11f7640a46b14091898e1194383870d219a19cc7d38090838704449018fbe820b02842038b30806f06f401b80ff185e415445240a180e62eea042d05520c101ce04281c30a3e2aac0398395014202140e18bd1143214f4068810500062f1c769889710d62f941ad8b5881430e540398085038608dc0828bd10c260c5c3cd83d3014218e444988971ff621ac1cc8ed305463e5c59f835b8b7a0d6a1ccc79b07a6000c5e880d507810286297841501422f62082c51f15562f441cc800308420d5450c8bc7112604148998be4882b14e45e443c19612341c599439987aa06d44288823065208dc50c80d10a7a3b4c0b981ef07060dfc3988ce6872b02145bf8be086ab0f543cd41c38386000c5f2808516fe2f8420a8b98838702140e18b9915562dfc84f8be0838702145bf800317c62e6c1cc8aac814302747c14085810a028408781c314d908ee0688613098203ec43741c381421e9c30c807317a207e450c80d115562b9c03f81c317b2421405380e31a0907e63d381f88403214403d41f9847a41ba0eec7ff0fae04aa042c1f901421e9c30c8235164e01cc5e8860f143203446cd81dd010907e65cc8a6d09960a8a0cec3c1033902860508a6c8333034447040a197c208040fc820700e62f444328a190a7a066405086bf15cd082e65e8558833301cc5e88201040e219450c80d1236a06641ca883f0ab2038c6be41f997c207e400185bf155601ec5fb8be483f32f8410081f923060ca41e788a71fa642a410590bd057a0a0417982f50a5202bc66d420b8bfe18041fb420184162e62086c7f3016335943de4073895e02c403986170ece1e9c1aa810d0f0e286427c8107019e366a058c073095e108411d87a700be08f450c86170ece1e143908fb914da2f2404080b100f62c0c2048b5880e701cc5cc4179836a05e2039c073095e185c10088c70b9e08ec50c8643135626b45f2854317b21ce48af8aab036210045ac8bab12620f547224201895e08043d38a6d0fce2f248e78f9b143108062578235040229b4265c8d5155508065f28073895e2de43d2861700e6080411e8fb9143229b45e480812132300c4b6807a84033ee430b86450c8e473c2d8852b0a8628645368aab17922f640d187c704021f4c3a5887a895f134422ec05b17c102160428d20885747a48bf8226882b08b40d8841507a6089c8218111015e389220ac60d105601ea1ccd09f17c9016e02d820b88062cc207bc22b1001016e02d8b98818f0364265820b01ee031a1b3c30915ad016e02d916f177505e63b383290fe20fcc15e86c280b7016c5e8839902f10d6e1ad8367236510161e9879a87330f4c82181b50ece0e641948fd31f6a229c85487f10c020af417a82f30d860ece29480ae87332d642048b3082f305e4151c00317c905e60bc851f155505e62108d070209016e15181790546016c31889e7054629b402d863117a2090c1cc83b3080a423445386eb23061d9c14b870f015e1b0a202c7670c3e1ea43c284070e422ccc7d28a84876715ec44b8d65153e068c0318a190f2e2b5a1ccc6310546090c536805b033210542bd88931ff60e6484684051516068c0fb80630e1e28648d08b548733105431887a907660e6220acb4d17462a7a1d9c80f0da2389a1cac17b16b10a8e536805b17a20e545cc81bd0c3e1d9c4648207100242ac8da918307ee0fe419b83b3086610c417983a90e8e3e9c82887890d321a2c1518ae687671d9c30f8d611a661cd21cacb990c620e540fc4399955a2e8c5ad4395a3061d9c1948851079e229c1d08241057a0a0417a86c303fe02ba0fcc57b112e35945ac8aab02f611720e6c0d90ff1016e5e884af0db61ba403d805b02f345dc5c4405b868a187c3b381cd00b607e446482071e3e101c0bc8b3283f315ec4498ffb1f42101c542405b868a073430f8983130e2ef402d8179920e) (ReplayFast.packedGroup 6 0x3d43cb419d833e03d402b80b107aa147c11681b11c56042c8f4819d036f07b42e880a3002a011c608419f80ae08b41ea80f503d2061c0cec18d1c5623d410240ff9a0a37ac1568dfc81eb30b402b40b18162015c116883b036203d464481ba8163015c11681b1044e20ec8f483d3208602c464482048163015c05883d3045a47a482180ff0336006436440ff845a06c4113851f07a647a4303806f0ea221fc30182f903da07a42e88f5f0682402c32d825f0d8a011c1768c09157d02c602b81b1045a0f4c11391e92086081411681b1044e09f40c680b081eb08b40d8822723d20f4c821820481630f4c61b88ca80af02c4149817b01ea015c07f88e50c621fc40cf40ff8c62015c0db87f1049202c42008801171902c622080578006015c149857b112e35942df80b1075e01ea02bc293016205ec2bd88971aca015c204819d156d015e149857b112e117c103876707ee0cdc19a83f92156460c40080b102f606dc07a862f05e60bdc41f82e9040a042c07f80af08c20da4267805717da40444ec8cd105a23f5a230c7f123c1117e0db8293016210044ff857b112e35940bd819d08022b421edc52109ae3b7202bc61d074a015c22f86730d9a192a058c3db052603d45af8461157e15ec058889688c303d4149817302fa01cc30e8abf0af6225c43585bf0c1a02643d691b3191e2d421edc1b701ea27ba149c0f5149a102452241bb8f8201ca0dbc3db036e03d431887f1052623940dd817b033f100445491e5033e27945b0444181ea0cc21edc0f5036e0cc63f88b4e852706dc07a87f11f86328a0ddc1b704ea1fc407a8409149106de459823101ea0c5c1ed843481eb1fc407a82750c6211048da89e5036e16842d681bb07ba297c2308767040e0fe415d83f706623c7c28e8de30f3e1d2405782eb20520a4c15a86e704d21df430e838710ae3052230c57b112e359431887a915b2122408244498e66419c1a344418fe203d41dbc27508062e3219ed005067909e629e878081eb000c07a41cb95da20ac56840f581ea15ec44b8d6501fa072c220807b076e04542248767040e458c2b080ff020a0d8413c444181ea072c8da844108932adc2018ad0888315ec44e87d9112e3594435807f0882033c1848403026214fc29e853717222e4c36c8b948883211c3de8b2302e613ec86a41cb81ea15ec44b886b1aca110403d863513b2458c0e58847020a05cc27d8a10888322cc4f488b3236a10ae20189fe86af02dc22440df804e037a01fc357007d00be7b8802e8837111c2664035855600d2208c68d00210e96397846086bb252c1ae433989fe1042047c441011d02462a08090830306040ca4191832210aa190c02306410a4e30f85d4835f15a40d7425f8cde0ce2114c2930749085e1a2825e81fb1c8439980fc840b0444057917e81ff1dc48d240f594e218342de873901ea2714102888b1126225c44e908310d61f6407f8a59236a081c3b3807b148a0fdc067831b042e08a40cf8a3506120ee47e0813105320e5a10bc0e918660c2451a40ff8806291207ac911062e08c407f83c9211603d403d8a590a56106a102c9c514ce14fc29b8a650db229a20afd1cd09ce305207ac44702be03d2101c42f1d1103f610b80728093131c2a280fd0b0e08141018049005912f626385411f8a12f444c446188c20d1a244d16300f507262af817d038e221c24481c88aa7131c2a2889101fa073227ec4fd0aa50b5629b8ba885830b0427382d48fa7018c50547c384a60a323a5ce411ed215b47ba45df815a177c057410984260422311c1a100e50ec639d83b08bbf1c3c81844e190ea138208cc1191a0914d623685350c4617140d180ef0fa61f0c43c874b0bbd0bfe55482fe86670ccc5c649078fe227ea47ec7f11405238632c920091b7345c74482a51ca11c9e50c872713d91fae20f807a86c747a41b145d78bc2175c3f584e491af2f5455385d917252316090812719e104960928d6e88fb346423e8e9a85c7347c68982e319e5023608b808c9173208450d477f900e2eea38ac5310a7a2eca296c77f17962f4c2968bda88930c541064447888e112438a40f381e63e9c07141e7a40a1e120e9c06903a60f4c0f38ffc8023004400d80dc915b02e442048a58fe2282a033c06711ad22362f888c490df1e1c431c5ef229d216e2ff904890a706c4114484d8492089206bc6b101ad0ece337844907820eca34fc59920ad037e00c88fb01bd029600d80130149044e883822880db044c827806d02250ece22383b2806b124401a434984ae3f7c3764035806a19ec1a488ad0d3d105e20b84d98a7a1362410c8211429212e34a8ce6882f326450a44118d264562207c411082e103c5e0441195422acc2088a9a882f105c20e8b8c905b35d46c9856d1b3113d653a84f5064d209e0318a98904b0c5483e481f9f6e1e243768504903706545db8f6285230a4475e48198ef2109240bc74711bd20462a284c72246161a407c6c7182920360b5921c900f2e9c2268bae900b1fc406780d514091ffe60a91cd1692406a2c2c41f0b091fe686383f111b51fd61e1914087630ec48a047f1884245ba281c04f0a051f86397917a836f06dc10189c08fbb1c84399821702091f5e0ae82448f9b2fdc03d45898b1218121a5c4c1052e187c7d38fb720520d2c66d47c786de406466d41eb8296))) (q (q (ReplayFast.packedGroup 6 0x6c604d87c4834b3f6c0d9809b01e1067e0be87fb0ffa15ac6b286be833b183484f91bd149d066644b8d65112a15ac4498ffb03ee05f40d191151dca01f201dc0730f8200ea0b6c61f227900ee0b6803b13dd05b603987c1033201cc0b6803b0b6618340018b41237a2d7a0ccc0730f821014039816d0076293404c848482db01cc01d87c101fb015c546403b81fa00ec0018a1e82cf19741d940ab8482214201dc0fd007601cc2d980570c1a18c43c689c91f3202ac44a8fd5024f214409382408277063447181e8824f0f5401e832910463f4c45090e5114e06d4189864505e60bd413b87a502f20af400f8cdb1f6d03f61aa803b024e03f40398f99112e359403d9163000629c207ec3cf01f222c453880fd2179049e01d813b024e01cc2d987cc82770d5401d8073024e16cc3068637112e35942448057144d049e1e78fd32086229c17a80f9217a0a0415e82f30f4a336a07cc23710a102ae03d91bd143d00f612c82530c8900ee0018073007600f43e08b46807b00ec5d08073007602ac7cc88971aca16cc5fb89ff00f60f3c07c8b91007a29640be88f107962b4207cc5b30e723e6444b8d65112a3f54449862101f21e6c52c40f98346072207ac61f0a0d02ae01d8057153500ee01d80f5213e10045af403b807602ac84f8355143d024630f8090815700ec1aa8057139100ee07c8073024e3e6444b8d65112a3f542b588931ff6427c0fe85b30abe1834310817d2176068c88a807d038e0f9c1f181670806069401d80ab087e179c2698c6b0f9625243d84127a13e29c2080c77508d103e602b80f788062a1a07ac76900af015c03287f100b709d42048b4e80af05b4024805707461fc4318805700ca03e415b831f020a18342d98637113a1f6402d80e9176a14dc0ce827480b7015c07c8065056e2292024c0650fe22f0402480f9040e1e34317805b0ece0da425f80f50c3a01943068631178e14f40688895108a486c27140f580ae03dc024861d236e03e409d8767036201943f8874103120ae45d7405b8092015c07b80f900ca1fc430e91b70276016c0c490d11415016e093860e8093015c07c86170092015c07c80650fe203d402d851504ea03a41b3819881eb01247cc80f9113a1f6408a805700ca1fc407a8100833b033c096812f8fe22b6a07ac0650fe203d2024c0f90f1a015c03287f1024e012207bc0f900ae185c07b8065022a1fc4097860d0c7222743ec80f900ae040628a827501d2033c56d812c81ef03e402b861701f2015c0d880af0ece040407c8767015e081c3c6806500ae18bc30687f100920da407b84bf1406281c33b889310ee1d5c28a4127856e23a2080c01700521d0207cc12700ca1fc45c640498092040407c80650fe228644f6872710290406093806500ae1fc44838b8916860ec44b78b6081f30adc02b404980ae012403286310fe203e40cf8a0a81f346d402b80650fe20adc18389f311fa3e640ce88968093049c03280570362183431887f112ea241c5c4822b033e2e0c07c8101044217c42fe860300922e1437a88ec833f43444fb871706f607ea07ccb8704562e0c33b83c9112e2d843ca8acc81ef081c0d8822b105e03dc165886701f200b462b83d6833b21ac8a389d082db252c02b412f8aea174a093c0651f8d042e4618ba681eb14dc5da40b18106466a032c00300c901be306853f055e223a032c12f00ae01bc0ed83d50162147c11681b10c5e24c48f4822705f217f419d806503a606ec07a842f23623a9c74a8e6b07c60e4459d40f580ae04bc1ea806f045a47a40d882f9044e01940dd862f126217f40e9851f01620cec0ed80f5022a18c4085811105fa2b8c102809b0ab63a447338ea31cb238841c883531681042e02b812f07aa01bc11691e903620be41138065037618bc49885fd03a6076c07a811505f2073c70b406f80ae04bc11681b10c5e24c411385fd00de10bc17681b71cd6470c6908299033a3ac2037c0570a3e04bc1ea80b1045a47a419d81b105f2089c07a81150c6201bc088810b015e0bf4016812715c605b40268051049e1c6c2ad416d95c60f5408a863102da156c38d804b05822ada0b6ce911cce3a8c72c8391069a2d02093c057045a06c4498822702220bf405791e905f2042c01680f5025e01bc2fe80b10c5e18c40b6811504b606740268051080e08a438d8123024e156c694416d8c0617f42f888730d9a05b490b84a10ba2129435790e31925067636685d1209901be02b89310bfa17c411681b1044e47a41ea8115016218bc318825500de08140888c911ffa32242e881df00e622fc2ad8e211d563a1c003818305562afa097c0b100ae08b40d8862f126247a411382f90bfa04bc0cf8065033a10d417681b7051a06ee0238c7e836f0c1407480f50c1a2adc08880cf15c630ca0cec19d0d99067e0978057045a06c411380e923d203d430681f103d23f642e586cd0336014421a830505da0a3455b8111019e22fc619412f80ae08b40d8822701d224c42fe82f923d203d408a80b10a3e18bc30686b5086a01cc1828f99113a1f64176819f00f2019409781b71da214ac022819d14aa01ec0e587c30059067e02b822d016206c4113843505da03d435a80731f3222542b5893103ea147c30681e91fb205cc3668211019e01ec0e5890908f906760b69217094d03d602b851f033a) (ReplayFast.packedGroup 6 0x30540a68135088e19cc40b859b23fe2342053c61d07e6473428283350ef2421c36b406f8f3600ca034c2e51eed00ce001863100660f3c8df88a71fa60bcc17a87a501561d9c197825d079e0ca4189918311423f4c4538823129606d403982770b6618247cc88951faa191424582bd056a09a43394033806601a402b86311116225c435803b0c3a1d9c1208ab700aa03b457d806f01ee1c846b0809b085e172405340f78b7a46cc0fd40e7a3060e6c140880907e501be72a82dd058a011468c82a505163a6c73286b101cd01a602b86310066090401d85630ece187403483ad00aa01bc2178c6f13f2398416f82c71b3639fc07186c70fbe0b9c2cc859b07de0eaa037c03b0c3a01543b380570c62090421d863b00de16c42e480570c62183431b889710d618741208563014e03f406780951aae03747bf804f0b061c848d980f7158102566c582d31b0901be30e8767069e026c31d8779101d01a601980570c6209042928409013100ce01d80570c6201bc01983d3036a1874114835d0ece22d482187ab0b962adc40b805d00d210cc4fc878502ce02540f78a1d0af23e9c66c40958b96075404a857d088a03c2034d193051a01a417682ef0f4a03c2019c3d3036a1874114835d0ece1eac2e5881700ba00cc4a3827f01e108a62e5822880df0a2401d861d0ece0f4c0da88b520861eac2e58291086627e43c28817081201bc0f7857d11ba11140788fa7012a283a037c0e70b96063c0ea857900de3e9c0138925244a037407f42918c3a0d741e990430b9606d421b829103de063c13c87790a96111440b861d01e63e9c3ff42918c3a0d742e581d511ba41e43bc8278851300ec30e835d0ece06d401d8c890b960f4c8c990970f560e2440b805d038210842928409051229844ad80f085133a743c5828d1cd20e7c72d427d84b60cf47af4279982a12ac282425ba00a1372076c3c31471029e36680a701d9093e24c922e845b0bac17487a482cf172c1e986cd069e2adc4968f091f02059c144829b1e5a3dcc74e8ccb1c962374173835f240a0d92114c18f216108865198acf11aa29da101c7790a9507ee30683b514e107d65d18a7083db18743b3809a83bf186c2a541c79faa15ac03e8bb1038d074e0fb916723a106de081870c836706dc20b8a1a82e30f2c0b881b28397172c81b920d2382152a0ddc7210e66188a0dbc4d91796048e29d8bd28233384408c811d024635ca0d9cf251a760a8475e416b870e05ac1c041a5937e276c4e388d5139d0676537822d155d04360be810d00f905c6778828b1a8610cc6ad41679e123e041508d6a824f438440190ee81ef16f4445889710d646cc886812681db236c0768d130556396a07ac0f701ea3c5c1484127915228da07ec9d7137e272c5d189c681ef03d469782871a7503d66a78f171db50116022881a81db236c14f829d1a3902c60588431085a3dca058c2031d61026e9049059117902466e18e2680df18c466c84170aba1e2c7c6403da3061db401e832f01e100f6057810302cd00ee001803d007601cc2d9860d0c6e224c44a8fd5168a02440cc8b5f036e29342ec83d3168e1d9c57d85b30c1a18dc44a8fd5168a224c2ec8b47033229340da895b019e12540b9817100de06945a8406f8b66183431b88951faa2d140378abe812301cc2d9860d0c6e22547ea8b4501fa00f601e80030076045403985b30abe015c30686310c4218dc4498895112e3fec2b58fd510d6049c04881f7019a01ec8de81ad137226ec88891a11aa203a407680eb110616445768fc1228e1a845e687c91f8a003c5ea81770d710246318860d00ae01cc2d9803b022a00f431b88951faa049c44b8d650ad61d9c04886f70e4201ec8b18a2707aa026c0fa83f905762a1c0678a790772149407a914301ba01341c3409b80ae183410880cf150d0246318860d00ae01cc2d9803b022a00f431b88951faa049c44b886b0ece05cc0be80b1065e289c490807b07aa02442e881b301e2026c53c90e11f821c8435e83870d36336207ac3b9061237ac2198dce816300f43b3832f00e605f40b986310c1a015c2d9803b022a18dc44a8fd5024e225c4358a27124201ec1ea8091036603c422c809b106a1af47e08a788123183402b80730b6600ec31b8897109e21ac552853f037500f60ce83d5068a00ec03985b30c1a18c43f88637112622542b58fd5007a03dc0fb80cd01221bdc24a845b0d721c8406480cf08961a0c058840b1086215422780f500062c6a07ac11522662bfc24183d504ba06d440b80c917de24dc07a40b18c1a01cc2d983d50c6e22547ea803d11263fec84f91710162000c58740b187aa426412e81b5102e25345948fa710c605b2048c1cb1632067403985b30c1a00ec31b889301ee072c0018ba1226601ec1ea88951faa00f456880cf036a25ec0b985b30c1a18dc44e87d9112e213c435889300ae0c240588b910ba23f6c03c813104f214dc46b80911729072e07b860d00e616cc31b88931ff6427c201917100f6426459c40b18b6614fc2e086c1016106ee53c8aa50d9e02c42e0419d81ee01cc2d9803b0c1a18dc0cc81bb0c62015c08a8241000635240ce41bb807601cc2d9860d0c6e06ec0cc80f780ae03dc54d419d833a29c20ddc7a30c1a06ec0e4840314b107263278a468377015c5118403144106de5af913300f5)) (q (ReplayFast.packedGroup 6 0x1054113808703ae402c83c40f38ac6172c4a1809109021d14316801b036a06bc07989a50c3a1d8413387e1229a152c07c820d06d21b9c27884e909de142207cc7610c3a1dbc3368b490f1103ce3b085cb1e7e177a063c7610c3a1e843c384291e7e46b43ce40ab8ce2197c33640a78fe22632048c0c7014e02ac048866703c23e5418c40a78ac6172c0da80ab014e434a055c0c701560c6404840c787a606d440b40ab81220c5c30e86670cca172c04480ab21fa231c06382670f51031e4a585cb012202ac063861d03961d1c0da85630d9a0a0407985af0d76322c67682eb184e24b2079c0890c3a172c055857d036a1d1c04890fd1296031c07982810ac641e43bb86670cca168c359847f09de418423480f9027a0c0a07cc39301eb050418140f38f0e227c079885a818f052c0a38e3c8157252c30e81cb036a1d1c33185cb0ac602ac06387870bea1d9c13b80f4818f187405581891296072c0da86670cca1d1c331808903c20a048fd80f50ece031c0789089240d03d636681b51ef60e9c24e81d701ea1e2c55c8f2d1e120a2c6b540f588121c02055c6650cc6195c0da80ab0eea078433688c70f5102ae048894b0c3a072c32b808901ea18a40838239226a0c9c132814f0ee602ac38240f58cca198c32b81b50c3a03d43b9866d0f5103d6890878881e705540ab839281231d1c0da88df05020f4c1ae85cb0c3a024407980f501f22fcc64a81db095a15f207cc35d07a6024431686291dc503d61ae861d01ea2adc60c8edf0672080a07ac6cd192902461e9835d01ea024460a8274812303d404483d30ac6172c0da90d30d5e1d1c2d7847f01220d7430e80f90ece1dcc26b8505125a2adc7848f73050e3cb207cc0f501120f4c2b185cb036a1d1c2d7847f06ba199c33286610c3a02ec01687ab057e141413a40f581120f4c2b185cb036a434c35787470b5e11fc04886670cca18743bb80f5067202ec850857c81eb02241e985630b9606d486986af0e8e16bc23f80910eee1de41ae861d01ea02ac34384ae81eb0d7433386650b9618742b180f50afa13bc8308469239a09d207ac1db10e63b7455b409186ba195c30e90790a9606240eb81db1f9a21cc55b80f509ea13fc0b08edd01220a5c3d440f58cce199460a81cd04f103ce2fa8c668157172c2b181b508f6133c3a386670cca434c2d7860521fa11fc06190a08113063c30e81b50b9608a483c83d3191248348ff858b0032005c04480ab0ee61f843d440ab8b961874083823906321ffa044c61d036a08a41e982751296063c30e81b504520f4c1d291b70ac6172c0448ff9241a47fc46e858b0fe2102455d8b4b01aa34146d682a51bf9022630e81b504520f4c0c790790c3a46dc2c5862b0c52029c3bc8088814f17d431686290c3a42fa044c5550a5a33a2032c06505c20b7c6cb40659b0a0b9472e405f858635e42b68dc080bb0b641668e370ada3cc2019c05507a60f3c1d680330c62426402e80570c1a0d9405391e7150101760198055079e02c202ac06500ba40ec02f803b0c3a183484c80330c62015455b888b014e2c6444a88970b7e10047ea8d6506ca0f2c0dd827d070e05cc8608a8680ab017402f803b0c3a00cc055843300aa02c4399827d02d602240738091182902c62048044812318742b18775200e0242044c61d0ac6473428280b501b21de43ba84f30b121b5a02ac61d111622542b580b100aa02241b980e710321412073d0010172401c10686ed081a0da2044cc15239a1de404484e6816318742b1827d195601d40b980b10192305408091cc81631834572821103fa2a6a055ca9300b901be54782c305ad017601d80332132017c03787330c3a183413e838702e6017455b888b112e359405387bd13d1029e0e48a2080bb00cc84c803b00be01bc30e827d0e660e1c0b98631048210d412e8525080618c4120805d034a28b453980cf0b7e125202ec05d0b32166c2868c59102e0bbc17684c309321e94053405d8c3a217c440805d051a0b9c14084c30932029e079922e80bb1b3402e84ad166e1ac407189fd20420b8c14a8d8680df18c4120821706ca0264292405fa13218c401d894b0066017c019840100dd024660c846880df102458c405f86ca01162018b468067000c8c18033008a017c1e780f91046229c7e990e504ba096c17a82f3217a1e94405405f808a09ac1369011074a00ea022c045079e0ca41bf838102e61c8439986f700e501160588afb01622adc03783d3014e0eb43b38421008a017c30e87850e4202aa022ce6101220d340228e950736470a058c0a700de00cc204906f085a3b740a68145026a111c01d87670c3a1dbc4fc87850d22039c07a8abe814f029c57d80a700de10c41e9803b075a1d9c30e80ab0e42026c2e486cd125a4402053c03b00de10bc1e980b1014d03de217843101db03b416982e11d1503b672882db1cb902c630e84310ece1024076877901621b941b040ed885e10c431d8c150162172434291ff10360ae2058c6cd0f1602c41698e5a80df00cc81d806f007502ae445889710d603da037c033062e01bc3b380ab156e222c0768afb112e21ac07b872103da242c2e480450d9a24b41268d58815700cc54983170ede18742b191830ece029c15d82bd0156207c1b086cd081207b43c585951ebe38cc1f787df084902ae30e87790e5e) (ReplayFast.packedGroup 6 0x642a9425f80320d8a12ac0190691093600c881082270064089423d80321f1a11bc019069508b600c8734845300641ff42278032132a042c019010900de00c80368447006415141cd803207320bcc01902f1088600c82b4843f00648c040ad803202b20c0c0190301085e00c8cda842b006447f420380323ea20ffc019222507ee00c866c83eb006436141f1803240a209cc019027107b600c828283c3006446841dd80321c720edc01920c1075e00c907e839700647d341c9803219ca016c019005906ee2018b9c80571e6c1ea8099005506be1618c6280433dbc0108f5a834b164c2d081f0833f067c78282c71e99067e17082cf1d9106661728df4832314b44bc418fa1263eda0c4c18905a60b847b741899e0a0b6c76b416b859e3cd20b3cf6f05ca375a0b0c2cf1e61056e1fa8bbe82b33d4c71d856d1e9105568f68223043e35720a0c1411b5a0b94785414185c20b7c700413d85ca3652098cc8119061812080c22115d503f607e88b90a6214dc5e940fd97b6208429e8bce81f33cd416c8dc481cf1d1412a8259037a0eaa070c25704a6037e8e68090818f1414048408184ae09540404045808a0266204809081030bf408182fa808b460c0698950805f0cc40178a8d015e2d74048810f008900be1988091015e2d7406381f701be293407089ef019e026430a85c7051e00bc5a890851f722d5c5a980e304760b846d6402f813202bc5ae80e702e6058c2f486970896031c469852b0b8e1854147809103ee037c52680e113de033c04080f916ae2ee45a980e3005e1ffc67a830505c2138409840f981de077479440e7815e2d7404c85c703ee037c52680e113de031c07390a516a63ee45dc8b510a6a2d5a073c1a3015e2d743f787f31ff6359410a91a10faa03a45ab86b716a1026604881f701be293407089ef019e2d6404c83ea81c3031c04880af16ba1a7411e8a9516b2114c8e78b510b722d4c22680d51145037e0578f10818f1fc45a780af0f4e2d72057c33100ae2a34057800316bd02be057909f168d02be198800316be00cc03d832d149a1fc45a780030a3e2d7c6838a8c805702bc06386e504ae08dc0488317005600ec90f861d0b962d2437e8f950d9a1e2c71984ff0f6610ea063c0af0056024418b803b243e158c30e85cb0a4202d48e687750ef247fc7b084ff03bd02be0488317005600ec05785cb069e1412057c003185a0c5c0158033012200ec30e85cb069e305405789f907b502be00c840d0b9618742b18257017247fc40f80e50e561dcc3978f950b4e02bc35380c7057a19cc06f908923f6481c01640df8b96158c0c4820909fa15f2063c0b90b960afc07386610d0206ba057c01904ae20440ff8707057d00ae0158b5c81530b7c764402b96fe0cc2013cc112056196c39880c68033006430e843d0006111401385bd006602a42e5894b0a9615f43908173015e2e5c015889712e645744ae40af804e015c49040a9804e015c21e8033003211140548173068e1c840578919084e23e2057c0af003211140548173068e1ccc21e8027006616f45fb89011746253a057c019088a02a40b983470e66009c02b843d0006248c0fa8b5e815310f400180a9005626f2054c02700ae10f40198919098a23e2015c43d004e00cc2de8091015e111424a8bf70192033c06a88e70da22592013c019087a000c0138445136e00ac48f80d312ee037c4a5873310be24341a385b1104605cc054896881bf10f401380fd0121034e20180908057006430e843d004e02444648100804f28fc00c40218e9a3dd200cc7f1004e008406980190cba00ac351891b1326261c306888b213e16f43e08d07112a03e44ba895312c63f5419483d120561912015c027007626d2013c0df015e009c2a188fb027a00ac47740df820a1fc405780270a86037c2a38445133e26444cb80d1089a1e9c6f9402b8f4e0382013c8fb0042111c28d82f705e2009c01587f1123500ae3f888fb0a36008422382f705e2009c00c802b130e05542db81970281009e00c802701221e9c06e838c8283111c074813d047e050488a81f702fa068c0cf8e2082ab2dfc4c840218042015c4da402182aa024405780190cd600ac013865d004218643d38235021e191c66b85430dfa3ad20aac0570d46186446487f102b1053e1e8876a81f31fc43518057123616dc0a08109033204f2070c0af0c32134400c866b004e197431386fd01c203e20a0c7f1120504f63f888ea820f0b8476d40f9a05603e2080c40312ed03f6204895881f30244060822d182903ce48b8090810f021c79d82cf1eed031e1a18382818b13e432040c18e0a0242055c43920760902048c091020e2cd2048c057150e09d4019807b04ea341c32a408985761ed2043c2c305b63d42035c9a5036a1d84055806a80e31fc45d6406b80e206d441989a50ec201ac3b7866c80d71d848a687450c5a01c428b81b51dc220cc2e589a50122031c84c80890c3a158c4a182670fc20f040c8854b166e1c7c12f806b093e317c07983690182031404340f381121d1431680710a2e1d844d28091036a3b843f08833229a0f0412f8c5f0ac6172c4a1861d0a96127c035871f04ce064406390990cea030c043c0870b1e1f5c8c940878736075c17d815b063101c63c880911296158c2e589430e8a18b40da81af09021ebc03880f32156)))) (q (q (q (ReplayFast.packedGroup 6 0x38f2013c00105860b1c63b401d8c321e2200ac01516c600743bc802700be024416c82e5041e390202fc027002a00743bc86992012204c3998ff50122017c6ef82db1b99017e02e8015003a1de434c9009004e204c1a28ce716c6024426d842100be192467d8d7b1ba20f8c1c582510fda20e41e682ad052a059c06b8db080bf024421082db1a0635fc6f682a7038a0f8c1c58251204e0f3202acd8b05b6365a013c015003a1de434c900919ce204c3998ff516c60174048843308aa07a417383a1004e36446c68d8f19e635d46c381c507160a54515402785ca083c7114023804e0b641618cf8803b007400a869910260d148048ce70e663fd45b1805d0122008c02a82cd041e38ea02ac0910842372c6c18deb1bc20b3c0e283e91bde38041c582510fda20e41e680ff052a41cc6db40239a820b34682401d8046005434c902b002640246738b6300ba4014173801d0c3201544fc86e505d21bf401a84d100be01bc1078d1080df01bc1078e4a80df01bc7928e351c1a3c9c0e282ad011901be28987e880bf34146f98db70a2637f200ec01510261ccc7fa805f0ece47bc5b18b030d32339c01182e7068a402402e8421207602ac0e0801d1a0a360c6f58def1bc236dc1c78165052a45b200ec091019e00741078e4680bf008c00a869905d60b9c81580132012339c80284e720020afc17486ed062e3ec43c3861f197a082c07e84d51f0e35a479585131f19015627384a8804f009c67d40358d9a3ee48104027859a34f2011c05d086d007601d89d7077227d200ac05d004610dc011805d003a1a548158013012240140288f0f068e01cc02f84e7002a09bc21a83290f4e1e8c18d80270462066401d807b155e0ee43dd8be6804f007434a902b200a01441a387a7004e00ec50d4027803a1a548158091200a01447878023068e01cc3d381990612033c16440238122401400e8f0f0d2a40ac02880130046139c1a38073050610cc01387e91b0615b47014027859a0562011d005003a1a548158051068e3c3c048876700e6008c141843303cd008e802801d0d2a40ac02883471e1e01cc02e801504de024418b83ef20d2187c6b087a7086604ec41685250076033c4eb83cb1385007602e82530f06403c01190091e0e195c32c865b003a10cc013876702da00141fc40278122119c2288472803b1e0c04880232012195c32d80350f4e005402a801d0aca0244804865908ce01bc32b804d00ba00cc0138081002246644b040818bde02440378f07019201748028231029a12dc01d825b089216c40b984950d9e029200ec0550bde1e0c04880232012196432b865b006a119c0378f07009a1e8c00a805d014600cc0138703050a007400880810ca1009e0a28011062a2fb401340a380aa17bc3c180910046402432c86570cb600d4233806f1e0e01343d387a3200a04f40a2813301c6004408080a2827b02440528185096e05344249199020312f417f40a5814a05ac7b740558122008c80486590cae196c01a846700de3c1c02687830f4e1e8c00a805d200a094c853816d00e60dcc07280e3109200ac1188145096e2784013805502020614052816b0e95029616182db1e9900d612987671f6e05b400292048047403c00a9005012204f40118767214e2a5c01a4023827a4014048802300a20292011c13d200a024401180a5868e00d60c78072804704f4079902b0cb20afc00d868f0cae1e0c13187a70f46005402e8023005608c44f0861d214e20cc13e8759014a0a146cf87030dfe3d1401a88931116040201acffb10521e3c2b98a7a804704f4079902b0cb20afc011801b2002401413d868f0f06098c3d3825317da00d42ae87cf19b208a40ec8240806b40ac32c86570f061e8c3d3813d00ba024426d80f32002401413d80350e221a3c17a8703057e02fc29185971102066601d8ae8806b03cc8158659057e02fc00d868f0cae400480280911b3e32f4105828501fa001c01a8199055a00cc57440359c263e3c7b68f8b006a3e12131c13d00ba10d209ec7830f4e403c00a90050866098c02883712056477c0488455200a0bac1749001062e09ec65e820b01fa04f4756426381220d1c039882d05ca3acc2888e22802b024433f921f245a00543918455086603ca00ac26b002a404413683a50cb6195c90f900f0cfe1e9c916805d200a094c048876702da01cc8ef833f00aa063c21983170dd220b20c7c26305b20b6c6f88dff0ada35fa02ed005103a0c3c02e921f245a099a02ec30f06d609dc02e902b0d2a063a02ec81d200a0c3c1a3827700e60dac048804d04ce01748498d61085e10c400f882d09a20b647468e850826386a02ec27706d60c3c02e83fa84ef2074802830f068e024413b8013009a099c273807300be10b4141c82d059a39d470c856d1cf9017e02f83e480bb2074802830f068e0244217843107ca01cc02e882c84cf0d1c0488783085e10c41334277903a40141878347012240ac18e86590d2a10bc218806f08ce099e039882d05b2098e3a582e50591017e02e805f0591008601082cf1e723cbc3a68f3482eb1d9c131408f8dd60722040c08104ce03cc09a82fe811323540fb81a30b8a1ce431283bb083e16148998ee9237216942ee875d0eb623040ba85910ea61d5433c808e8033006404440f1803203c20b6c01902d909d600c8b7084cf) (ReplayFast.packedGroup 6 0x22ac312800f2446012c1db87390c2205fc01791b51542021406780908097488c03d81a70abe122490987e30f7e11942d588cd089611ac3ed86bd090e2e9c2e6854d0965003e0158031020a006402e88ab0096003c03d873d038218444c7898b0abe01fc2db81f7226607cc7cb852f035a16143e887ef0dfe1fec23585e1019a190c5da80ef10f6143c2388091019e0844096812b02ee0c24161808b0166357a025c02b020a22ac01787390fea2b52007c38909a222ac053834500fe05e40fb82130e7218444c7898b0abe18945c6840f0ebe43cc8af85d9113636ec0d581a90fde03ac46c80cd107a21743dc800f1062110c32986dd06460fb2018c02b020a006402e88ab0c4a04543f88baf0c22034404087390b6e01f42e7807f03ee012c5c6875f21e6457c5b385d9113636ec2c68bb500f621843f780e911b208446158173097e00c47df8079174e24544038496809704145d7807d00fe022419483d1175e034408a85f30122038c2bb8319114e42b4854804b1bba362c1798bb50c7e149a044cbaf00fa315c3b3807f03ee16dc39c80d10c22157c053811500f644cc0f9852f0b0a230443686ff08d617840448baf122a201c26f40898b9e16dc30880890de6007439090ed0ea502262f080d109c608ec2eb852b03622ed203fc073154101f639c80d10c221864911817d00fa2e340428aa1236a01ec2449213034e1f8c3f28fef15be0acc41488450e422e9c2f185e50f1e3edc37f86f300fe138a042c1f7021a2b5203ec0d10c22157c31281fd11aa1d7c2e1807d038e2a845d387ef0fca1c242448bb5037a070a040c05d005600643f88baf020a22ac0178401171a00bc0c186110e722d140bf909b110a297c87487f721b62a840fb90a480ff14ac298857117690176015805d114901ce037830c80bb00ac00c805d0fe208e491182330c322a844c5898d178223540d18739171a1d9c0398345011201ec56a90df07962e9c7da832f185e0244110808501962ebc211810480e7488c0d1802f242a44bc0bd909d020a1c842e3809a80bb006401587f100c62a841e283b6809703ec11d80ef0fa20b6c58f402b812200642048b7f0f4e00ac0178765021e358c58181050e4201ec2af86110e52244c4878a71144e295c31281f70b0a06b420f8ee91e821d743ad812710d61c4c2c8856f0e9e1a8433d8868805707e4048842b0122100c04880cf005e07e45bf87a70eca2964082817d00562a6c11a8d9b104a389a015c091019e07dc0868ad080330064812802b009618d4071404ba04a024400c8bd301aa012c02e8015012901760158073151205d2025c02b04260264812809100322f4c06a819d00e646fc025807b086610b41dd8dea809740940158213033a0264048801917a603543b38175237e47bc03d83bb009610c41b6836b15b20dd40be8be08097373c26d82d3003e368a015c09900ba2f9c8128091155e012c015841d083e2e7403d8b03079e0ca44288015086629ac1c0402b8096024400c8bd301aa364403f8173204a024400c8bd301aa012c2018b9d155e07dc04c861300ba2f9c10881d30fde29bc7fd802b03aa3e5c10c8a1b19fa01ec08e80a31ba101fe04c9025012200645e980d50096364403f80151b4a0e1c17082c70e6237b480d8dbe80ff024421680aa80972abc04c801917a6184c812809101aa038c0158a6f00fe012c0e9817302fa2f843998cab068e13ec2188a6280970064812865106e601745f3841d083e2e7403d876701e20f3c194804d00960dfa03fc09900ba2f9c8128081083a107c03f4081a04a00640718099002a00ac5378bd30c26024406a81d31cae05cc0be82e117c23a9430e87330dad0176001902480330064812809900ba0f5421b8091037640943d18be700ba0704052819d03ee02644a58be10c2202440158a1b019e26cc04082110fde44cc0bc807a81031d9c81287a317ce029402e81c1033a02641ea802b003202444d98173011a0204026855706fe193419487ea811b017404c90250f4602940e0819d012200ac50d80cf129600644d9817900f60234055c01508c5029604c805d204a006453f407f80f621445ce405d94de006404c861f204a02444d880d3173a1d9c0018be7014a01ec1dd80ab155e081c0ba91ef10ca0aec50d80cf015e0174574809100fe0c246a181cf1b9d01763b3861f0122017421880f7012a13cc0aa40af9ac20dbc21b40ab868a0222052d02501a62e7404c89b3079e229c7e98767057a0a040fa4019812200640dd407381a62e7200cd02500062f9c04c813f13620064015851f07aa252c50d8aaf014601ec03985b70abe14bc30881f70122033c015873900061d9c30f84d1011a44cc2c281f311821fbc43e86a50eba1d6c066821102e602946b087210ade1d3c33d848710b102962198d9118ca38c40f440a3960610cc4284019a04a000c5f3861f01320d144d88a6f00322abc051843301120802051cad91ac22c0c03987210a3201ea00cca6f204a02648df807b07761d9c1978175040e0c1404889b30c6a006417482e7143600545748225019e10cc2168171008637aa04cc091081200ba046c41f00762f9a040c01101ba076c05c83f880df1fc4037808115422abc01d8099129602ba040c057204a024428f81ba80df1fc4069806f0f4e0cca037c7f10f4e2a8202fc5d1013a)) (q (ReplayFast.packedGroup 6 0x22ec31986912306085208ec11d05a60b646d3417b848a025205ac0b5004e3dfa0bcc0b9016e02d401387de826f08540154077826e051c03b41779e060b1c7a54175848a14ca067c68b04aa033c1fb41718632031a0b5c24501d9059e78582d31eed05961a18669057d05760ca81df0335056602b801882ab13dc02786a882372ac411f41138c32046a034c11300d1052616d82cf1c6d03e60a480f882a738e41618e408043008416d81ae81f303e47ba414985b60b0c7a740f9859e3ce2077c0f901dd04fe1c28044827b18bc28084ff0ac61b5c5808f7f0b2e0e5205dc04d017504ee09d82d9059a39b202ac0551d160b646cb405585ca015209dcd890586362a099c09f005504c630185f70bfa17c41f78468825b154446941298e86027a093c55b0b6a1572089c2d905b63802031c0630d9d019e25c855a80b71a443bc80ac80530bdc873401784b2005c01483e0804b094c12b80c6801b460c00684c10e91006e06482790a06038a006d1830446342c59e8091230608dc0f88129003600342cd8127167a460c3b6832f0ba207640f281e30aaa0e1c134803d036e19440ae401b848a092424d8514801b460c68581f10eda0cbc316800d04d21a5401e81b71f6e403c00d81130bd6424c54b824300ce0dac3c9400d822a024459e8d0b230608dc0f881290f320a5c316800d0576009480780c91f6a053402c807f070e0f7402d8061803201ec030806e804b1df40048693004a002c7078dab07de0e046628384804b17b43b6814d00b20d641c284b707de14b46d5813105a6330a006c8a7004e037c006802482530c64175815102ae052c9028fb700121a5434984b7032101fe03f82db05a63c0208ec11d1ba9049e4f28242824b1de4064411f824e049208dc787021b1d9c376408187ba020407541019c16046c6cd40718e2a01c207dc60308d1027e12b82bd00e501961228064808309240324039877e31e200ac15f004e0432005c11f05b20b7c63b4001a00a027c000837106fa0ddc2ce8593002a002c25c40158d1e09ba002c005184a0b6c60f400585b20b94664400180821a648048091000a00e400a8c1f02520b94000801f1991005604880410016164c2ce84b50d3200e400a831902ae304c172810118d9002e020869919cd001604f800b007203ec002801f184a0b6c04840fb80020b0c048400580720012020c5930b3a03ec25c803920420102080d01b01220b3400040fb9096010204fc5670ac6455c04f8047216a010204fc5930b3a027a01cc039245a00e42fc859d0bd6164c28590b5008e027e81984b88073024407d854d0a9e17e42f5809f0a1600e400a831880731a54094800100720054815812f0026139c14b87a9199d027e78380fb09f202442a7859d0b2612e404f88ad0165027e79e8319020204b41ea8011013d04b6671814919d504ae0008129859a0b0c60f40fb8b3a164c25a8ef7096503ae07582cd01f504860948ec505be048207cc2cd01f104a61668120824f0b642fd41258bf60b0c6e040ef81de3712090cdbf058e369208fcc1f05a6305a08ec2df1da9045e001802a821f00041618cc2821b0d5c3ef40f78efa1b8407b86fc82031e8c01540ff9cee0b1c72c40778b2e166c03b40f78eea1f7a05dc0e301ba14043ba80ba80a3014481540a981520b3407b40fb9d860b7c6de40f7858e36a2078c6c11a9503be1618dd681d736f41638da2815302a46e240d78172073a034c0691bb900ee32c803a81a302748a4408984ae0222067c2590e320722066c0450301032e2b483208193305404840b380020b0c1678cc88137026c6a340af81762102052c0a51d860b847a140a5858e0b3c776408d811a31dc16d8c86811b0b4c1708cc881032224125404b809622dc04680811a11022e02580070102022c684407f814a3db2025c04b00fd02ae05582db05c23492055cd4d05a634b2052c2e11da9028e1698efa81370b4c693409985a63be204ac09905b2025204cc09505be3942047cdf705b63752046c08b062222da045c31111890226355808e80a710242018052810b2f4450c853d0a622f5a040c121023633ea025c11f009501fe5658129024901f63a283aa80e7075c685405b803235545d740538fe22d0a025c3111596045c6ea40499f462e2a01dc66109920772019c6d30da900c60188a710fe2000c52f40318f1a00ae018802b006601ec048803b00921024017804b0c3a252c4458a27112e21ac1f887db0b921b3a025c03101221024017802b0076252c018802b006601ec68380310056183401d803300f629c48f9861d112e21ac1f885c9179a451c57640318fe2016c007c7f111561ce40078631009216f43d48aa1213e2fdc5cb8b8d00f6225c4358ad900622eec39087dd0e621bdc3a98a5f02e60eb4194837f19ce0c92018c3290ece3eb41fb400f8fe2091c45580a70032017400785630b8e18540188aa100e61ccc4408a5f0896012c1038767236a3edc1b484ef00f61bcc25f8baf07e20344309887109c9012e8cb818b0e66171c44080530c2a091c5c687f900f606f430a856304be087c10282290c063eb4807827f0c7e106c02586df0f6e1c42025c469060500c600c87f1001e017445582130c2a171c08a919712961ccc0b98a5f047e23545c68fb709ea2d245d782650de2054c5da400f8056041400c803100ba) (ReplayFast.packedGroup 6 0x429a03bc05f00c60064015888b112e21ac44988770ec200cc05680611fc61bfc8a6807b228e011a03ac1c101ed018e03a802a806700ac019807d014a025c054807b01b6231c01880710f42300c0488077025a166408280630f3a0ef40f8802e815300ac898803280c7100c03140a58fe2029204bc02b02fa00ca030c7f1015100ce268806100661172030c7f102b2025c052403380323e6444a8fd5005604fc03080710c3e00cc0488fb708121bec37c802f03ae1d8a019c54f0e4200cc0d0844b0062174404e90e2827f1fc4069c0d300c5025e03080711f2a03da030c7f1012e006402f85bb005601f431080a5172e224c44b8877027e018403d81ad0e1e02a423684a30bb61cec2c84061827e00ac03e80a500e21d1407b86cd00c201ac1ce83d106563fac17a827f05de02440e680ee80d70064015802f0f8201ac082413f8032017c2dd802b00fa02945cb889710d6224c7fd813f00f611bc01540978032017c2dd802b00fa1fc405286ff00322e5c4498ffb112e21ac09f809700f504fe00c8071005645c403182971a161db439f823702da00bc3908270812f025c01540ad8fe202b209ec5cd0965045e08b877e825f045c0b54125822e05ea090c1170551046e08b811a823f045c3e9400d822e0032085c1171845010608b804080cb045c0324109822e050a007c117001d041e08b812e81ff045c6aa40f7822e042207ac117114903ae08b880481cf045c18f40db822e098206cc11721d1034608b8246819b045c48240cb822e0912060c117063102d608b823e815b045c5d740a9822e2ed2053c1170f51029608b8aa08047008c248811e812721cc023408f818e02e40864081822e214c426407d82b201d660181830d221e840568071822e029a031c1171719017e3f8805e80c3045c085405f822e2e9a02ec1170491011e08b8ad48087010c02380c880b7032423380c680af045c038853d05a9012608b8056808b01141c6877901e50116022869904da038402482270055012608b8045200a1a6413680e10c3e1de428587a9046e4002022c1251db900f608b82450275000e08b825304ae000a01ccdff05b6376a01bd005103a0c3c0c740278ab2009a016c14902a5009e07e8017802e0b9404740179eda0b646fb401582ce0b6c0834011822e000e00a86fb0006004402287790eea00e401b84f909fe036c06c8049004e2cdc25b809d0126005c01640278122000c00a86fb008a1de43ba8037009200f400884f90c3e009c07f80a7039a104402b404980ea15a402480f6804f1ea406c80db09f201d40a58135004e167c07b804900b608ac81e805d07320ff40ad405d89f204f400b841a80b71ea408a8243041a2bd402d91830499016e030815a806f00dc01c80910152037c022801100b6231c3d488cf1402018c0ab805712f1016e00a80450eea1bec00180910102097401e87a901ce016a01ec011002a01143bc81150c62300c02e403781be00e400a80450eea1de400886f9000602442a78b37006e231c3f385cd002e02040a884bb08ee07d201bc011002a01143bc8b370006024401e8017010200dc02d403d808a1ea400880910a9e005401c87750df6000c068809d08f212dc22c803d0242017c12e814e80bf01bc130807a80b7090c1274039802a2f7400a906b002a004402280390d9a1ab483980f50fce439c3d44039802a01143ba8011000601d404880df004e00e40bc87df0d9a1de406d8ff30eea01240e684ff166e016c365907d012612d42ab85cd0f522f7423783dc809301d40b4804880b701d410181870093032c1c24045812214840538011002a1be400180910c3e01243b38785042e36d427c84f309fe01140a3814b239e016c2c0802a80b705dc25b80578fe2056a024c011012201248e7814b1b6901260248db502961fc402b8403104d004602d807d00be00543ba87790df61be400180910c3e0c643d48075004e02d43ef813f0aae075c0ba80110a66087412490e707a219f203ec05300bf024418c852080b70c6406f40538f4200aa00ac0c7018200540a58170808b036c4af859d049900e606f84f9018d000e001802a802b130c048400380061d84048803901be031c0138015008a14843bc802f01b613fc31687df00a605741eb890a80a7032c0b48d9c808b014c01c80c701be13e4048821b02e900560298039008a037c04880c70ec205e43168015216e05d2022c0450072037c04880c70ec205e406d81e100a61be437d81d709fe009c31687df09f2016c84683f304120cdc0f681cb0d661aac73983df04060744031405b818e1d840b785210ef2343c0fd403980be0f5c01780910c5a1d8402d807d0632029402f8038814b03ac052814701b603640f481a5019a05a43ef407d80b6017c04888e507b239c41638e5480b7016c029c091207a014a02dc05b048a02440a5805f005e0f5c01c80ea80b701140c1805b180501de3d0835a80bf0c643a287610122316c0c88a010ec202448a6870b20c6011402f80c10ef2072c41b805280bf1d143b08c5b01220c640c881b500fa18b4022814b00d620340f5805f00ee1b3403181cd0196067a0c8c04507be23941d480eb037e06e40e6418b842601ba073c0e703fd04fe12c813e830b27540cb41838c3218ca0c0c7731c6105fe3b686190f4222ec3198691042905f63b686190f42))) (q (q (ReplayFast.packedGroup 6 0x4da001c0050002003400b800700321de400d80e30006004437d84f3014e18b414b8129026204e200dc005001a1be40714019800e1d9c000800d004a005c04680c7081a0064377801d0c0900660028001004a031c05c8007002e3edc0068019018e04bc049820705e6020200cc0c7014e0a5c00e80ce800f0014000800d004a001c803801101c5001e00d80b0800b00040068025002e03240058c1901be1b9400286fd0d121a4c00380191e8e156476e8599014e1dd459e84688033009400080c901be1b9400286fd0d121a4c00380190c7e00ea002c0250002032406f8c190016005c00284690eea0f6a002c0250002032400284eb0016003455881250032007e31f8094803300040128edc800b009400080c90df6037c017808b017e057c17b8132800300ac0028001006a094c0068025002e1d843d080450f121a5437c81d700fa00f4065802900c5001600c80050d2a1bf4371916b001a009c00f85590222082a00fc0050002009400f8019004600d2013c0050002009400f8035001a00f4011c63f027500660028001004a007c1bc812b002e1a5437e86e10dc645ac01a800d005e012c05e8419043a00f405a863d06ba008c34d869f231e01b2002c02b00020094002800d0306009c0888055001a032a002c001006a00bc012801700961c9431f80050d3201d2002c001001a009401a802f00961c9431f8027000a1804105870f00310016000800d005e009402580350e4a18fc013862b000a03cc00b80190ec21c3c02b8604803300040178025009600d403d872480030034071804d006a0034012803f245a034401b877509f203748cc80bb016e0064000810f00a6012201bd22d01a200fc01a800d004a005c05980370ee602ba01bc017006d00fe00688ac806b003401f88ad007e00bc0128017006a007c3c38047021900d601f80591f72017c01f8059005e009400b900510de00d40204059805e009400b804502321e1405f810c807f009402c838c8047008c01f40599e1e00940434047817e0462020c0470612020c0784007896e017c003804100b2123c6a582d31a5501660518f66800f12dc02f80070136124c04c8096800f123424880068047017c809801f0045015e04f9000806f00dc3c440519f6e02c2027cf0f0021010677f82d31ed500fe34a801f0dfa2384077403b80d6024a01cc62f01ce020407d85a10db500de3b0802a803316d42638994801311d400b8cc10a4645ac004870f0bfe1a4c348813d0215005e00680190c3a187c01c869b002e14ac30c802f01c600ec02f80c100d201743bd85d1006e3bdc34784b508ea0214028818e806f00bc01d805f01c614ac34d80c100ba17442598475008e015c0428037078e136a00cc61f00721df400680e30182006201dc53f024500e630c861f0be200e401d877d001a038c0658db51dba0ba4040403b8c3e00ec02d81408077186430f800d01c601940c58040807300e407680390c3e1df402d8edc8073005c30f80390efa003401780e31b6a0ba408040398c32187c2f8800d01c601948758040802f187c00b800d01d5006600f838c802f005c30f805a802f0094006802f002e013c6ee4017805e186430e861f0efa1dec064801700ba00e434d81c10aba006416d8dd3007612c401f8b9e80770b6c6e985d103823364819868f007640ac0c681208033187430f877d01921a6c3bd80390c3237646f8807700de00642d9856d0929013e1848046807f375c3a68dcf00770dac1bb8dcd007e35ea012c00d0181006e06480c7003602ac05c80a1039d0076103812e8037031c06480b9021a429c00d802500be00ec04e8491091e062403f801d0e621cb4044809f00b2044c31f80ec803b031c06480b9021a0234807801d001a049a01dc061230e42e2012c01b018e032405c810d00f2023401280d10076013c072861f08ae13c427e8193041208dc01280c7019202e4365810d01ca42e439682790c3e01647f390c923aa04d40c2808906fe0c04358823c807701e400d803b0192016e00680e28077031c06480b9021a023406890b90e621cb401d84ed0a9a153c558812e8077031c06480b9021a42e42bf861f013a0234012888d096e00ec11686ab00e602942e680a6803701e400d802a80b3029c00a401b80b619a433086590192031c05c810d004a09d400d90b900b20dcc0b283848037060c00a805b0192031c05c810d0ef63ec406480c7200202e480a809305e61e7c2cc85a90a5203b4033800d0035019e0a6815500cd029603f80ab091e438c02f40a1828a03b204ecc3905b630e41698efc812f3d942488f6a80f718fc0534061809e404c03040778616028203ad191014d017602e805480e33064302406b85e6018e392802e80c3031c05c80e4806705847b440318936039a017c0f5001b1fc401580630032056405280750062034c03b809d0ba2222c44a88450b7a045408f8033015a182c2a480610bda03fc017894b001a024408285ad0e6e035424a8fc902e615b415881ee805f0064445889710d6224c84185bd02b2029401587610c5a01c4017806b0f8201ec06c8105035a1cec13885630c3a46dc1b4911106a223cc10481db01d20e5c3658273186901de0318019006602b402f85390056222c44a88450c161d8403b8b3d0e1e040c2d48529097e024406a840909be138c01781170de6) (ReplayFast.packedGroup 3 0x22bc0058070800f000c012800701bd001600280078d2a339c0004005800600940708005004a000c003811d01be1b94070800d002a3b7400486fb014e075c0184009801a06cc07e81110011001e001802501be005c00680070022156400a8111007100560018025001a0492008c767002e000c01280df0dca001c37e8691003e1e12003c003004a002c070800d09d62ac4092800582fe00aa001c001001a035c027805a8003000c02980050002009400b8007011e1e1a003c001004a005c1ed8003000a003400b80e309f213cc0628647021208bc2c9811a800700140008025002e000c29084d7002a095c3b387850d22)) (q (ReplayFast.packedGroup 2 0xc01280c7000a000400680a7000e23dc8028107103a03e40b18033005a15b40824007800a03340008003004a031c77b80b3000a003400b8181004100160128003002e1e1c3b3800509ae021a002c003004a01a2001c001004a000c002884b1db9001600380050dca0afc06180132002009400180170eea) (q (ReplayFast.packedGroup 1 0x40ac0018025000a005c06486990f121d840078003002e0142002c0050172000400681ce800b000c01280b3000a00040068017019a001c3b08e30800f) (ReplayFast.packedGroup 0 0x488001004a000c00280c90086)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29230 : (runProg 6 (evenMask 217) (s29230,get4 s29230 0) p29230).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1.H1 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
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
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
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
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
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
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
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
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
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
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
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
  have Z1148 := (m.sepC 22 (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1308 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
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
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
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
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1470 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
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
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1777 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1838 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1843 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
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
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2002 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z2003 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2008 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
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
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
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
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2199 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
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
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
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
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2643 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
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
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3970 := (m.poolC true [62] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4353 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4365 := (m.poolC true [21, 62] [16] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4497 := (m.poolC true [26, 55] [16] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 30] [40] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6324 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [18, 54] [40] 1 0 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6522 := (m.poolC false [24, 54] [40] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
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
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [18, 24, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 30, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  intro h14 h16 h30 h56 h60 h64 h78 h84 h86 h87 h95 h120 h124 h126
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u23 := (R u87 Z1148 87)
  have u94 := (R u30 Z1519 30)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u62 := (R u126 Z3158 126)
  have good : Claims4 f s29230 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3465,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u45 Z634 45),Z4858,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R u30 (R u14 Z1525 14) 30),(R Z5998 u95 95),(R u30 (R u14 Z1525 14) 30),(R u30 (R u14 Z1525 14) 30)⟩,⟨(R u109 Z2326 109),(R Z7033 u64 64),(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z159,Z3710,Z159,Z159⟩,⟨(R u87 Z980 87),(R Z5211 u86 86),(R u87 Z980 87),(R u87 Z980 87)⟩,⟨Z1833,Z6326,Z1833,Z1833⟩,⟨(R u49 Z2529 49),(R Z7332 u16 16),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z335,Z4076,Z335,Z335⟩,⟨(R (R u87 Z1199 87) u95 95),(R Z5444 u86 86),(R (R u87 Z1199 87) u95 95),(R (R u87 Z1199 87) u95 95)⟩,⟨Z1989,Z6726,Z1989,Z1989⟩,⟨Z2804,Z7475,Z2804,Z2804⟩⟩,⟨⟨(R u14 Z477 14),Z4565,(R u14 Z477 14),(R u14 Z477 14)⟩,⟨(R Z1355 u94 94),(R (R Z5704 u56 56) u120 120),(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨Z2205,Z6915,Z2205,Z2205⟩,⟨(R u126 Z3205 126),(R Z7762 u64 64),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3522,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z772,(R Z4922 u86 86),Z772,Z772⟩,⟨Z1625,Z6056,Z1625,Z1625⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z7182 u16 16),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩⟩,⟨⟨Z189,Z3769,Z189,Z189⟩,⟨Z1003,(R (R Z5273 u56 56) u120 120),Z1003,Z1003⟩,⟨Z1866,Z6410,Z1866,Z1866⟩,⟨(R u49 Z2578 49),(R Z7360 u16 16),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z363,(R (R Z4240 u56 56) u120 120),Z363,Z363⟩,⟨Z1276,(R Z5475 u86 86),Z1276,Z1276⟩,⟨Z2043,(R (R Z6778 u16 16) u64 64),Z2043,Z2043⟩,⟨Z2946,(R Z7523 u95 95),Z2946,Z2946⟩⟩,⟨⟨(R u43 Z516 43),Z4648,(R u43 Z516 43),(R u43 Z516 43)⟩,⟨(R Z1407 u95 95),(R (R Z5749 u56 56) u120 120),(R Z1407 u95 95),(R Z1407 u95 95)⟩,⟨(R u107 Z2234 107),Z6935,(R u107 Z2234 107),(R u107 Z2234 107)⟩,(R u126 Z3293 126)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3599,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z825 u78 78),(R Z4960 u86 86),(R Z825 u78 78),(R Z825 u78 78)⟩,⟨(R u49 (R u1 Z1694 1) 49),Z6182,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨Z2482,Z7234,Z2482,Z2482⟩⟩,⟨⟨(R u65 Z233 65),Z3858,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1096,(R Z5351 u84 84),Z1096,Z1096⟩,⟨(R u45 Z1892 45),Z6468,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u60 Z2648 60),Z7412,(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨Z387,(R (R (R Z4353 u56 56) u86 86) u120 120),Z387,Z387⟩,⟨Z1305,(R (R Z5594 u56 56) u120 120),Z1305,Z1305⟩,⟨Z2076,(R Z6817 u64 64),Z2076,Z2076⟩,⟨(R u107 Z3041 107),(R Z7589 u95 95),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨Z565,Z4745,Z565,Z565⟩,⟨Z1427,(R (R Z5785 u56 56) u120 120),Z1427,Z1427⟩,⟨(R u60 (R u43 Z2250 43) 60),Z6964,(R u60 (R u43 Z2250 43) 60),(R u60 (R u43 Z2250 43) 60)⟩,Z3352⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3652,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z905,Z5023,Z905,Z905⟩,⟨Z1777,(R Z6248 u16 16),Z1777,Z1777⟩,⟨(R u113 Z2511 113),(R (R Z7306 u16 16) u64 64),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R Z296 u86 86),Z3976,(R Z296 u86 86),(R Z296 u86 86)⟩,⟨(R u30 Z1113 30),(R (R (R Z5386 u56 56) u84 84) u120 120),(R u30 Z1113 30),(R u30 Z1113 30)⟩,⟨Z1966,Z6558,Z1966,Z1966⟩,⟨(R u113 Z2712 113),Z7439,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z404,Z4472,Z404,Z404⟩,⟨Z1322,Z5653,Z1322,Z1322⟩,⟨(R u45 (R u43 Z2115 43) 45),Z6869,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨(R u126 (R u109 Z3134 109) 126),(R Z7663 u95 95),(R u126 (R u109 Z3134 109) 126),(R u126 (R u109 Z3134 109) 126)⟩⟩,⟨⟨Z608,(R Z4802 u86 86),Z608,Z608⟩,⟨Z1466,(R (R Z5853 u56 56) u120 120),Z1466,Z1466⟩,⟨(R u45 Z2309 45),(R Z6991 u64 64),(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3418⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3491,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u109 Z663 109),Z4862,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R u30 (R u14 Z1536 14) 30),Z6012,(R u30 (R u14 Z1536 14) 30),(R u30 (R u14 Z1536 14) 30)⟩,⟨(R u45 Z2330 45),(R (R Z7060 u16 16) u95 95),(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨Z164,Z3719,Z164,Z164⟩,⟨Z991,(R Z5221 u86 86),Z991,Z991⟩,⟨Z1841,Z6336,Z1841,Z1841⟩,⟨(R u113 Z2549 113),(R Z7338 u16 16),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u87 Z342 87),Z4096,(R u87 Z342 87),(R u87 Z342 87)⟩,⟨Z1213,(R Z5448 u86 86),Z1213,Z1213⟩,⟨Z1993,Z6736,Z1993,Z1993⟩,⟨Z2830,(R Z7482 u64 64),Z2830,Z2830⟩⟩,⟨⟨Z489,Z4572,Z489,Z489⟩,⟨Z1360,Z5711,Z1360,Z1360⟩,⟨(R u43 Z2214 43),(R Z6919 u16 16),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u126 (R Z3209 u94 94) 126),(R Z7829 u64 64),(R u126 (R Z3209 u94 94) 126),(R u126 (R Z3209 u94 94) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3553,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z776 u95 95),(R Z4939 u84 84),(R Z776 u95 95),(R Z776 u95 95)⟩,⟨(R u30 Z1636 30),Z6102,(R u30 Z1636 30),(R u30 Z1636 30)⟩,⟨(R u109 (R u107 Z2409 107) 109),Z7191,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩⟩,⟨⟨(R Z193 u84 84),Z3793,(R Z193 u84 84),(R Z193 u84 84)⟩,⟨Z1007,Z5297,Z1007,Z1007⟩,⟨Z1876,Z6426,Z1876,Z1876⟩,⟨(R u49 Z2591 49),(R Z7379 u16 16),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z372,(R Z4292 u84 84),Z372,Z372⟩,⟨Z1281,(R Z5487 u86 86),Z1281,Z1281⟩,⟨Z2048,Z6787,Z2048,Z2048⟩,⟨(R Z2971 u62 62),Z7552,(R Z2971 u62 62),(R Z2971 u62 62)⟩⟩,⟨⟨(R u43 Z525 43),Z4676,(R u43 Z525 43),(R u43 Z525 43)⟩,⟨(R Z1411 u95 95),Z5761,(R Z1411 u95 95),(R Z1411 u95 95)⟩,⟨(R u107 Z2238 107),Z6941,(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R (R Z3315 u120 120) u124 124)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3616,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z829 u78 78),Z4981,(R Z829 u78 78),(R Z829 u78 78)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z6202 u95 95),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨Z2486,(R Z7277 u64 64),Z2486,Z2486⟩⟩,⟨⟨Z247,Z3862,Z247,Z247⟩,⟨Z1101,(R (R (R Z5359 u56 56) u84 84) u120 120),Z1101,Z1101⟩,⟨(R u109 Z1924 109),Z6478,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R (R Z2677 u84 84) u120 120),Z7418,(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩⟩,⟨⟨Z392,(R Z4365 u86 86),Z392,Z392⟩,⟨Z1309,Z5608,Z1309,Z1309⟩,⟨Z2082,Z6823,Z2082,Z2082⟩,⟨(R Z3047 u124 124),(R Z7617 u64 64),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨(R Z587 u16 16),(R (R Z4780 u56 56) u120 120),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u60 Z1432 60),(R (R Z5803 u56 56) u120 120),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u107 Z2270 107),Z6969,(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z3363⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3665,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z929,(R (R Z5038 u56 56) u120 120),Z929,Z929⟩,⟨Z1782,(R Z6274 u16 16),Z1782,Z1782⟩,⟨(R u113 Z2515 113),(R Z7315 u16 16),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z300,Z4010,Z300,Z300⟩,⟨(R u87 Z1177 87),(R (R (R Z5408 u56 56) u84 84) u120 120),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z1970,(R Z6672 u64 64),Z1970,Z1970⟩,⟨(R u113 Z2719 113),(R Z7445 u95 95),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u65 Z437 65),Z4496,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1327,Z5663,Z1327,Z1327⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z6873 u64 64),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u109 Z3143 109),Z7669,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨Z612,(R (R (R Z4809 u56 56) u86 86) u120 120),Z612,Z612⟩,⟨(R u30 Z1471 30),Z5962,(R u30 Z1471 30),(R u30 Z1471 30)⟩,⟨(R u109 Z2313 109),Z6997,(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3436⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3500,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R u14 Z693 14) u16 16),(R (R Z4872 u56 56) u120 120),(R (R u14 Z693 14) u16 16),(R (R u14 Z693 14) u16 16)⟩,⟨Z1576,Z6032,Z1576,Z1576⟩,⟨(R u45 (R u14 Z2336 14) 45),(R Z7117 u64 64),(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩⟩,⟨⟨Z172,Z3756,Z172,Z172⟩,⟨Z995,Z5248,Z995,Z995⟩,⟨Z1853,Z6356,Z1853,Z1853⟩,⟨(R u113 Z2553 113),(R Z7347 u16 16),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u87 Z346 87),(R (R Z4106 u56 56) u120 120),(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R (R Z1223 u23 23) u56 56),(R Z5454 u86 86),(R (R Z1223 u23 23) u56 56),(R (R Z1223 u23 23) u56 56)⟩,⟨Z2003,(R Z6763 u64 64),Z2003,Z2003⟩,⟨(R Z2834 u120 120),Z7496,(R Z2834 u120 120),(R Z2834 u120 120)⟩⟩,⟨⟨Z501,(R (R Z4576 u56 56) u120 120),Z501,Z501⟩,⟨Z1371,(R (R Z5721 u56 56) u120 120),Z1371,Z1371⟩,⟨(R u43 Z2225 43),(R (R Z6924 u16 16) u95 95),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R Z3234 u64 64),(R Z7839 u64 64),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3560,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z811,(R Z4946 u84 84),Z811,Z811⟩,⟨Z1670,Z6118,Z1670,Z1670⟩,⟨Z2435,Z7203,Z2435,Z2435⟩⟩,⟨⟨(R u1 Z206 1),Z3813,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R Z1063 u23 23),Z5306,(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨Z1882,Z6434,Z1882,Z1882⟩,⟨(R u113 Z2605 113),(R (R Z7391 u16 16) u64 64),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R Z379 u16 16),(R Z4322 u86 86),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1287,(R (R (R Z5495 u56 56) u86 86) u120 120),Z1287,Z1287⟩,⟨Z2053,Z6794,Z2053,Z2053⟩,⟨(R u126 Z2990 126),Z7571,(R u126 Z2990 126),(R u126 Z2990 126)⟩⟩,⟨⟨(R u107 Z545 107),(R (R Z4693 u56 56) u120 120),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u60 Z1417 60),Z5767,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨Z2242,Z6947,Z2242,Z2242⟩,Z3321⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3632,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4992,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1755,Z6222,Z1755,Z1755⟩,⟨(R u49 Z2496 49),(R Z7295 u16 16),(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R u14 Z262 14),Z3868,(R u14 Z262 14),(R u14 Z262 14)⟩,⟨Z1105,(R (R (R Z5369 u56 56) u84 84) u120 120),Z1105,Z1105⟩,⟨Z1943,(R Z6492 u64 64),Z1943,Z1943⟩,⟨Z2681,(R Z7426 u95 95),Z2681,Z2681⟩⟩,⟨⟨Z396,Z4426,Z396,Z396⟩,⟨(R u30 Z1314 30),(R (R Z5621 u56 56) u120 120),(R u30 Z1314 30),(R u30 Z1314 30)⟩,⟨Z2090,Z6833,Z2090,Z2090⟩,⟨(R (R u60 Z3074 60) u64 64),(R Z7629 u64 64),(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨Z597,(R Z4789 u84 84),Z597,Z597⟩,⟨Z1442,(R (R Z5824 u56 56) u120 120),Z1442,Z1442⟩,⟨(R u107 Z2277 107),(R Z6974 u95 95),(R u107 Z2277 107),(R u107 Z2277 107)⟩,Z3392⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3674,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z933 u84 84),(R (R Z5053 u56 56) u120 120),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u43 Z1802 43),Z6296,(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u113 Z2519 113),(R Z7322 u16 16),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z315,Z4028,Z315,Z315⟩,⟨(R u87 Z1184 87),(R Z5432 u86 86),(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨Z1976,Z6713,Z1976,Z1976⟩,⟨Z2731,(R Z7452 u64 64),Z2731,Z2731⟩⟩,⟨⟨Z455,(R (R Z4500 u56 56) u120 120),Z455,Z455⟩,⟨Z1341,Z5671,Z1341,Z1341⟩,⟨Z2177,Z6895,Z2177,Z2177⟩,⟨(R u109 Z3151 109),Z7680,(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨Z616,Z4838,Z616,Z616⟩,⟨Z1510,Z5974,Z1510,Z1510⟩,⟨(R u109 Z2317 109),Z7018,(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3452⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3506,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z748 u16 16),(R (R Z4890 u56 56) u120 120),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1584,Z6044,Z1584,Z1584⟩,⟨(R u126 (R u109 Z2358 109) 126),(R Z7175 u16 16),(R u126 (R u109 Z2358 109) 126),(R u126 (R u109 Z2358 109) 126)⟩⟩,⟨⟨Z180,Z3762,Z180,Z180⟩,⟨Z999,Z5258,Z999,Z999⟩,⟨Z1861,(R Z6400 u64 64),Z1861,Z1861⟩,⟨(R u113 Z2557 113),(R Z7356 u16 16),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z356,Z4208,Z356,Z356⟩,⟨(R (R (R Z1253 u84 84) u86 86) u120 120),(R (R (R Z5460 u56 56) u86 86) u120 120),(R (R (R Z1253 u84 84) u86 86) u120 120),(R (R (R Z1253 u84 84) u86 86) u120 120)⟩,⟨Z2018,(R Z6769 u16 16),Z2018,Z2018⟩,⟨(R u113 Z2928 113),Z7512,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z508 u78 78),Z4620,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1385,(R (R Z5739 u56 56) u120 120),Z1385,Z1385⟩,⟨(R u107 Z2229 107),(R Z6930 u16 16),(R u107 Z2229 107),(R u107 Z2229 107)⟩,(R Z3260 u95 95)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3581,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z821,(R Z4953 u86 86),Z821,Z821⟩,⟨(R (R Z1674 u94 94) u95 95),(R Z6168 u64 64),(R (R Z1674 u94 94) u95 95),(R (R Z1674 u94 94) u95 95)⟩,⟨(R (R Z2459 u16 16) u64 64),Z7223,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨(R u65 Z226 65),Z3843,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1068 u23 23),(R Z5341 u84 84),(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨Z1887,(R Z6448 u64 64),Z1887,Z1887⟩,⟨(R u113 Z2617 113),Z7401,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z383,(R Z4336 u86 86),Z383,Z383⟩,⟨Z1296,(R (R (R Z5505 u56 56) u86 86) u120 120),Z1296,Z1296⟩,⟨Z2060,Z6801,Z2060,Z2060⟩,⟨(R u60 (R u43 Z3005 43) 60),Z7576,(R u60 (R u43 Z3005 43) 60),(R u60 (R u43 Z3005 43) 60)⟩⟩,⟨⟨(R u107 Z554 107),(R (R Z4717 u56 56) u120 120),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R u60 Z1422 60),Z5774,(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨(R u43 Z2246 43),Z6959,(R u43 Z2246 43),(R u43 Z2246 43)⟩,Z3325⟩⟩,⟨⟨⟨Z88,Z3639,Z88,Z88⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R Z5008 u56 56) u120 120),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1770,(R Z6236 u16 16),Z1770,Z1770⟩,⟨(R u113 Z2507 113),(R Z7301 u16 16),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z277,Z3882,Z277,Z277⟩,⟨(R u30 Z1109 30),(R Z5377 u84 84),(R u30 Z1109 30),(R u30 Z1109 30)⟩,⟨Z1959,Z6544,Z1959,Z1959⟩,⟨(R u49 Z2693 49),Z7430,(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨Z400,Z4452,Z400,Z400⟩,⟨(R u30 Z1318 30),(R (R Z5639 u56 56) u120 120),(R u30 Z1318 30),(R u30 Z1318 30)⟩,⟨(R Z2099 u120 120),Z6843,(R Z2099 u120 120),(R Z2099 u120 120)⟩,⟨Z3105,Z7647,Z3105,Z3105⟩⟩,⟨⟨Z604,(R (R (R Z4795 u56 56) u84 84) u120 120),Z604,Z604⟩,⟨(R Z1462 u124 124),(R (R Z5839 u56 56) u120 120),(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u45 Z2301 45),Z6978,(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3399⟩⟩,⟨⟨⟨Z141,Z3683,Z141,Z141⟩,⟨(R Z959 u23 23),(R (R (R Z5204 u56 56) u84 84) u120 120),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨(R u107 Z1819 107),Z6304,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2524 49),(R Z7327 u16 16),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z331,Z4056,Z331,Z331⟩,⟨(R u87 Z1193 87),(R Z5438 u86 86),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z1985,Z6718,Z1985,Z1985⟩,⟨(R u126 Z2768 126),Z7468,(R u126 Z2768 126),(R u126 Z2768 126)⟩⟩,⟨⟨(R u14 Z470 14),(R (R Z4538 u56 56) u120 120),(R u14 Z470 14),(R u14 Z470 14)⟩,⟨Z1348,Z5692,Z1348,Z1348⟩,⟨Z2201,Z6904,Z2201,Z2201⟩,⟨(R u126 Z3195 126),(R Z7707 u95 95),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u45 (R u14 Z625 14) 45),Z4848,(R u45 (R u14 Z625 14) 45),(R u45 (R u14 Z625 14) 45)⟩,⟨(R (R Z1516 u94 94) u95 95),Z5984,(R (R Z1516 u94 94) u95 95),(R (R Z1516 u94 94) u95 95)⟩,⟨(R u109 Z2322 109),Z7025,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3467,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u109 Z657 109),Z4859,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u30 (R u14 Z1527 14) 30),(R Z6000 u95 95),(R u30 (R u14 Z1527 14) 30),(R u30 (R u14 Z1527 14) 30)⟩,⟨(R u109 Z2327 109),(R Z7036 u64 64),(R u109 Z2327 109),(R u109 Z2327 109)⟩⟩,⟨⟨Z160,Z3712,Z160,Z160⟩,⟨Z982,(R Z5214 u86 86),Z982,Z982⟩,⟨Z1837,Z6328,Z1837,Z1837⟩,⟨(R u49 Z2530 49),(R Z7333 u16 16),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u87 Z336 87),Z4084,(R u87 Z336 87),(R u87 Z336 87)⟩,⟨(R (R u87 Z1200 87) u95 95),(R Z5445 u86 86),(R (R u87 Z1200 87) u95 95),(R (R u87 Z1200 87) u95 95)⟩,⟨Z1990,Z6727,Z1990,Z1990⟩,⟨Z2827,(R Z7478 u64 64),Z2827,Z2827⟩⟩,⟨⟨(R u14 Z478 14),Z4566,(R u14 Z478 14),(R u14 Z478 14)⟩,⟨(R Z1356 u94 94),Z5708,(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨Z2206,(R Z6916 u64 64),Z2206,Z2206⟩,⟨(R u126 (R Z3206 u94 94) 126),(R Z7798 u95 95),(R u126 (R Z3206 u94 94) 126),(R u126 (R Z3206 u94 94) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3525,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z773 u95 95),Z4926,(R Z773 u95 95),(R Z773 u95 95)⟩,⟨(R u30 Z1626 30),Z6064,(R u30 Z1626 30),(R u30 Z1626 30)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z7184 u16 16),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩⟩,⟨⟨(R Z190 u84 84),Z3771,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1004,Z5276,Z1004,Z1004⟩,⟨Z1867,Z6412,Z1867,Z1867⟩,⟨(R u49 Z2579 49),(R (R Z7371 u16 16) u95 95),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z365,Z4252,Z365,Z365⟩,⟨Z1278,(R (R (R Z5477 u56 56) u86 86) u120 120),Z1278,Z1278⟩,⟨Z2044,Z6779,Z2044,Z2044⟩,⟨(R u60 Z2949 60),Z7526,(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩,⟨⟨(R u43 Z519 43),Z4652,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R Z1408 u95 95),Z5753,(R Z1408 u95 95),(R Z1408 u95 95)⟩,⟨(R u107 Z2235 107),Z6936,(R u107 Z2235 107),(R u107 Z2235 107)⟩,(R u126 Z3294 126)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3601,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z826 u78 78),(R Z4961 u86 86),(R Z826 u78 78),(R Z826 u78 78)⟩,⟨(R u49 (R u1 Z1697 1) 49),Z6188,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨Z2483,Z7246,Z2483,Z2483⟩⟩,⟨⟨(R u65 Z237 65),Z3859,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u30 Z1097 30),(R Z5352 u84 84),(R u30 Z1097 30),(R u30 Z1097 30)⟩,⟨(R u45 Z1905 45),Z6470,(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨(R Z2651 u56 56),Z7413,(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨Z388,(R (R (R Z4354 u56 56) u86 86) u120 120),Z388,Z388⟩,⟨Z1306,Z5598,Z1306,Z1306⟩,⟨Z2077,Z6819,Z2077,Z2077⟩,⟨(R u107 Z3042 107),Z7593,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨Z573,Z4746,Z573,Z573⟩,⟨(R u60 Z1428 60),Z5790,(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u43 Z2251 43),Z6965,(R u43 Z2251 43),(R u43 Z2251 43)⟩,Z3353⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3653,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z906,Z5024,Z906,Z906⟩,⟨Z1779,(R Z6256 u16 16),Z1779,Z1779⟩,⟨(R u113 Z2512 113),(R Z7308 u16 16),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R (R Z297 u78 78) u86 86),(R Z3992 u86 86),(R (R Z297 u78 78) u86 86),(R (R Z297 u78 78) u86 86)⟩,⟨Z1114,(R (R (R Z5393 u56 56) u84 84) u120 120),Z1114,Z1114⟩,⟨Z1967,(R Z6566 u64 64),Z1967,Z1967⟩,⟨(R u113 Z2713 113),Z7440,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z406,Z4476,Z406,Z406⟩,⟨(R u30 Z1324 30),Z5656,(R u30 Z1324 30),(R u30 Z1324 30)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6870,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u126 (R u109 Z3137 109) 126),(R (R Z7666 u64 64) u95 95),(R u126 (R u109 Z3137 109) 126),(R u126 (R u109 Z3137 109) 126)⟩⟩,⟨⟨Z609,(R Z4804 u86 86),Z609,Z609⟩,⟨(R u30 Z1467 30),Z5856,(R u30 Z1467 30),(R u30 Z1467 30)⟩,⟨(R u45 Z2310 45),(R Z6993 u95 95),(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3432⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3493,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u109 Z664 109),(R (R Z4864 u56 56) u120 120),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R (R u30 Z1541 30) u62 62),Z6014,(R (R u30 Z1541 30) u62 62),(R (R u30 Z1541 30) u62 62)⟩,⟨(R u45 Z2331 45),(R (R Z7067 u16 16) u64 64),(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z165,Z3722,Z165,Z165⟩,⟨Z992,Z5241,Z992,Z992⟩,⟨Z1843,(R Z6348 u64 64),Z1843,Z1843⟩,⟨(R u113 Z2550 113),(R Z7339 u16 16),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u87 Z343 87),Z4100,(R u87 Z343 87),(R u87 Z343 87)⟩,⟨Z1215,(R Z5449 u86 86),Z1215,Z1215⟩,⟨Z1994,Z6742,Z1994,Z1994⟩,⟨(R u87 Z2831 87),(R Z7485 u64 64),(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨Z495,(R (R Z4573 u56 56) u120 120),Z495,Z495⟩,⟨Z1361,Z5712,Z1361,Z1361⟩,⟨(R u43 Z2222 43),(R Z6920 u16 16),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u126 (R Z3210 u94 94) 126),Z7833,(R u126 (R Z3210 u94 94) 126),(R u126 (R Z3210 u94 94) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3555,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z808,(R Z4940 u84 84),Z808,Z808⟩,⟨(R (R Z1650 u16 16) u64 64),(R Z6108 u16 16),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u109 (R u107 Z2419 107) 109),Z7192,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩⟩,⟨⟨(R u1 Z195 1),Z3794,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1008,(R (R Z5299 u56 56) u120 120),Z1008,Z1008⟩,⟨Z1877,Z6428,Z1877,Z1877⟩,⟨(R u113 Z2602 113),(R Z7383 u16 16),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R Z375 u16 16),(R (R (R Z4300 u56 56) u84 84) u120 120),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1283,(R (R (R Z5490 u56 56) u86 86) u120 120),Z1283,Z1283⟩,⟨Z2049,Z6788,Z2049,Z2049⟩,⟨(R u126 Z2978 126),(R Z7556 u64 64),(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩,⟨⟨(R u43 Z530 43),(R (R Z4678 u56 56) u120 120),(R u43 Z530 43),(R u43 Z530 43)⟩,⟨(R Z1412 u95 95),Z5762,(R Z1412 u95 95),(R Z1412 u95 95)⟩,⟨(R u107 Z2239 107),Z6942,(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z3317⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3618,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4985,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1731,Z6206,Z1731,Z1731⟩,⟨(R u49 Z2490 49),(R Z7286 u64 64),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R u14 Z249 14),Z3863,(R u14 Z249 14),(R u14 Z249 14)⟩,⟨Z1102,(R Z5362 u84 84),Z1102,Z1102⟩,⟨(R u109 Z1925 109),Z6480,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R (R Z2678 u84 84) u124 124),Z7419,(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩⟩,⟨⟨Z393,(R Z4366 u86 86),Z393,Z393⟩,⟨Z1310,Z5609,Z1310,Z1310⟩,⟨Z2084,Z6824,Z2084,Z2084⟩,⟨(R u60 Z3061 60),(R Z7622 u64 64),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨(R Z588 u16 16),(R Z4786 u84 84),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u60 Z1433 60),(R (R Z5807 u56 56) u120 120),(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨(R u107 Z2272 107),(R Z6970 u64 64),(R u107 Z2272 107),(R u107 Z2272 107)⟩,Z3375⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3670,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R (R Z930 u84 84) u86 86),Z5042,(R (R Z930 u84 84) u86 86),(R (R Z930 u84 84) u86 86)⟩,⟨Z1784,(R Z6276 u16 16),Z1784,Z1784⟩,⟨(R u113 Z2516 113),(R (R Z7319 u16 16) u64 64),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z302,Z4012,Z302,Z302⟩,⟨(R u87 Z1178 87),(R Z5411 u84 84),(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z1972,(R Z6686 u64 64),Z1972,Z1972⟩,⟨(R u113 Z2720 113),Z7448,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4497 u56 56) u120 120),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1335,Z5664,Z1335,Z1335⟩,⟨Z2155,(R Z6877 u64 64),Z2155,Z2155⟩,⟨(R u109 Z3145 109),Z7673,(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨Z613,(R Z4812 u86 86),Z613,Z613⟩,⟨Z1477,(R Z5966 u16 16),Z1477,Z1477⟩,⟨(R u109 Z2314 109),(R Z7000 u64 64),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3437⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3501,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z724,Z4878,Z724,Z724⟩,⟨Z1578,(R Z6038 u16 16),Z1578,Z1578⟩,⟨(R u45 (R u14 Z2338 14) 45),Z7159,(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩⟩,⟨⟨Z174,Z3758,Z174,Z174⟩,⟨Z996,Z5251,Z996,Z996⟩,⟨Z1856,Z6364,Z1856,Z1856⟩,⟨(R u113 Z2554 113),(R Z7351 u16 16),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z348,(R (R Z4107 u56 56) u120 120),Z348,Z348⟩,⟨(R (R Z1224 u23 23) u56 56),(R Z5456 u86 86),(R (R Z1224 u23 23) u56 56),(R (R Z1224 u23 23) u56 56)⟩,⟨Z2006,(R Z6764 u16 16),Z2006,Z2006⟩,⟨Z2893,Z7502,Z2893,Z2893⟩⟩,⟨⟨Z505,Z4588,Z505,Z505⟩,⟨Z1382,(R (R Z5728 u56 56) u120 120),Z1382,Z1382⟩,⟨(R u107 Z2226 107),(R Z6925 u16 16),(R u107 Z2226 107),(R u107 Z2226 107)⟩,(R Z3236 u64 64)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3572,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z812,(R Z4947 u84 84),Z812,Z812⟩,⟨Z1671,Z6120,Z1671,Z1671⟩,⟨(R Z2456 u64 64),Z7204,(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨Z218,Z3823,Z218,Z218⟩,⟨(R Z1064 u23 23),(R (R Z5309 u56 56) u120 120),(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨Z1884,Z6438,Z1884,Z1884⟩,⟨(R u113 Z2613 113),(R Z7393 u16 16),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z380,(R Z4324 u86 86),Z380,Z380⟩,⟨Z1290,(R Z5498 u86 86),Z1290,Z1290⟩,⟨Z2054,Z6795,Z2054,Z2054⟩,⟨(R u126 Z2991 126),Z7572,(R u126 Z2991 126),(R u126 Z2991 126)⟩⟩,⟨⟨(R u107 Z547 107),(R (R Z4694 u56 56) u120 120),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1419,Z5769,Z1419,Z1419⟩,⟨(R u43 Z2243 43),Z6954,(R u43 Z2243 43),(R u43 Z2243 43)⟩,Z3322⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3633,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4996,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1756,Z6226,Z1756,Z1756⟩,⟨(R u49 Z2499 49),(R Z7296 u16 16),(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z263,Z3875,Z263,Z263⟩,⟨(R u30 Z1106 30),(R Z5372 u84 84),(R u30 Z1106 30),(R u30 Z1106 30)⟩,⟨Z1950,Z6494,Z1950,Z1950⟩,⟨(R u49 Z2682 49),Z7427,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z397,Z4432,Z397,Z397⟩,⟨Z1315,(R (R Z5628 u56 56) u120 120),Z1315,Z1315⟩,⟨Z2093,Z6834,Z2093,Z2093⟩,⟨(R (R u60 Z3075 60) u64 64),(R Z7632 u64 64),(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨Z599,(R Z4792 u84 84),Z599,Z599⟩,⟨Z1445,(R (R Z5828 u56 56) u120 120),Z1445,Z1445⟩,⟨(R u45 Z2298 45),Z6975,(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3393⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3675,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z936,(R Z5197 u84 84),Z936,Z936⟩,⟨Z1807,Z6298,Z1807,Z1807⟩,⟨(R u113 Z2521 113),(R (R Z7324 u16 16) u95 95),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R Z323 u23 23),Z4032,(R Z323 u23 23),(R Z323 u23 23)⟩,⟨(R u87 Z1186 87),(R Z5433 u86 86),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z1979,(R Z6715 u16 16),Z1979,Z1979⟩,⟨Z2734,(R Z7463 u95 95),Z2734,Z2734⟩⟩,⟨⟨Z459,Z4512,Z459,Z459⟩,⟨Z1342,(R (R Z5676 u56 56) u120 120),Z1342,Z1342⟩,⟨Z2178,(R Z6900 u64 64),Z2178,Z2178⟩,⟨(R u126 Z3185 126),(R Z7681 u64 64),(R u126 Z3185 126),(R u126 Z3185 126)⟩⟩,⟨⟨Z617,Z4839,Z617,Z617⟩,⟨(R (R Z1513 u94 94) u95 95),Z5976,(R (R Z1513 u94 94) u95 95),(R (R Z1513 u94 94) u95 95)⟩,⟨(R u109 Z2319 109),(R Z7021 u64 64),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3454⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3517,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z749 u16 16),(R (R Z4894 u56 56) u120 120),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1585,Z6050,Z1585,Z1585⟩,⟨(R u109 Z2360 109),(R Z7176 u16 16),(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨Z182,Z3763,Z182,Z182⟩,⟨Z1000,(R (R Z5264 u56 56) u120 120),Z1000,Z1000⟩,⟨Z1862,Z6402,Z1862,Z1862⟩,⟨(R u113 Z2558 113),(R Z7357 u16 16),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z357,Z4216,Z357,Z357⟩,⟨Z1254,(R Z5463 u86 86),Z1254,Z1254⟩,⟨Z2020,(R Z6773 u16 16),Z2020,Z2020⟩,⟨(R u113 Z2934 113),(R Z7514 u95 95),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z510 u78 78),Z4628,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1388,Z5742,Z1388,Z1388⟩,⟨(R u107 Z2230 107),(R (R Z6931 u16 16) u64 64),(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R Z3261 u95 95)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3585,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z822,(R Z4954 u86 86),Z822,Z822⟩,⟨(R (R Z1675 u94 94) u95 95),(R Z6170 u16 16),(R (R Z1675 u94 94) u95 95),(R (R Z1675 u94 94) u95 95)⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z7226 u64 64),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩⟩,⟨⟨(R u65 Z227 65),Z3847,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u87 Z1082 87),(R Z5342 u84 84),(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨Z1888,Z6456,Z1888,Z1888⟩,⟨Z2626,Z7406,Z2626,Z2626⟩⟩,⟨⟨Z384,(R Z4340 u86 86),Z384,Z384⟩,⟨Z1301,Z5587,Z1301,Z1301⟩,⟨Z2062,(R Z6805 u64 64),Z2062,Z2062⟩,⟨(R u60 (R u43 Z3009 43) 60),(R Z7577 u64 64),(R u60 (R u43 Z3009 43) 60),(R u60 (R u43 Z3009 43) 60)⟩⟩,⟨⟨(R u107 Z556 107),(R (R Z4719 u56 56) u120 120),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u60 Z1423 60),(R (R Z5775 u56 56) u120 120),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u43 Z2247 43),Z6960,(R u43 Z2247 43),(R u43 Z2247 43)⟩,Z3326⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3641,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z883,Z5013,Z883,Z883⟩,⟨Z1771,(R Z6240 u16 16),Z1771,Z1771⟩,⟨(R u113 Z2508 113),(R Z7302 u16 16),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z286,Z3883,Z286,Z286⟩,⟨(R u30 Z1110 30),(R (R (R Z5378 u56 56) u84 84) u120 120),(R u30 Z1110 30),(R u30 Z1110 30)⟩,⟨Z1962,Z6548,Z1962,Z1962⟩,⟨(R u49 Z2694 49),(R Z7433 u64 64),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z401,(R (R Z4456 u56 56) u120 120),Z401,Z401⟩,⟨(R u30 Z1319 30),Z5642,(R u30 Z1319 30),(R u30 Z1319 30)⟩,⟨(R Z2100 u120 120),(R Z6847 u64 64),(R Z2100 u120 120),(R Z2100 u120 120)⟩,⟨(R u45 Z3117 45),Z7648,(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩,⟨⟨Z605,(R Z4798 u84 84),Z605,Z605⟩,⟨(R (R Z1463 u84 84) u124 124),(R (R Z5843 u56 56) u120 120),(R (R Z1463 u84 84) u124 124),(R (R Z1463 u84 84) u124 124)⟩,⟨(R u45 Z2306 45),Z6980,(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3401⟩⟩,⟨⟨⟨Z146,Z3684,Z146,Z146⟩,⟨Z960,(R Z5207 u84 84),Z960,Z960⟩,⟨(R u107 Z1827 107),Z6312,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u49 Z2525 49),(R Z7328 u16 16),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u87 Z332 87),(R Z4060 u84 84),(R u87 Z332 87),(R u87 Z332 87)⟩,⟨(R (R u87 Z1195 87) u95 95),(R (R (R Z5439 u56 56) u86 86) u120 120),(R (R u87 Z1195 87) u95 95),(R (R u87 Z1195 87) u95 95)⟩,⟨Z1986,Z6719,Z1986,Z1986⟩,⟨(R u126 Z2777 126),Z7469,(R u126 Z2777 126),(R u126 Z2777 126)⟩⟩,⟨⟨(R u14 Z471 14),(R (R Z4540 u56 56) u120 120),(R u14 Z471 14),(R u14 Z471 14)⟩,⟨Z1349,(R (R Z5694 u56 56) u120 120),Z1349,Z1349⟩,⟨Z2202,Z6905,Z2202,Z2202⟩,⟨(R u126 Z3196 126),Z7718,(R u126 Z3196 126),(R u126 Z3196 126)⟩⟩,⟨⟨(R u45 (R u14 Z627 14) 45),Z4849,(R u45 (R u14 Z627 14) 45),(R u45 (R u14 Z627 14) 45)⟩,⟨(R Z1517 u94 94),Z5986,(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u109 Z2323 109),(R Z7026 u64 64),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3488,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u109 Z659 109),Z4860,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u30 (R u14 Z1531 14) 30),Z6006,(R u30 (R u14 Z1531 14) 30),(R u30 (R u14 Z1531 14) 30)⟩,⟨(R u109 Z2328 109),(R Z7056 u16 16),(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨Z161,Z3715,Z161,Z161⟩,⟨(R Z986 u84 84),(R Z5216 u86 86),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1838,Z6332,Z1838,Z1838⟩,⟨(R u49 Z2531 49),(R Z7336 u16 16),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u87 Z340 87),Z4088,(R u87 Z340 87),(R u87 Z340 87)⟩,⟨Z1201,(R Z5446 u86 86),Z1201,Z1201⟩,⟨Z1991,(R Z6730 u64 64),Z1991,Z1991⟩,⟨(R u87 Z2828 87),Z7479,(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨Z483,Z4567,Z483,Z483⟩,⟨(R Z1358 u94 94),Z5709,(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨(R u43 Z2212 43),(R Z6917 u16 16),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u126 (R Z3207 u94 94) 126),Z7819,(R u126 (R Z3207 u94 94) 126),(R u126 (R Z3207 u94 94) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3545,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z774 u95 95),Z4931,(R Z774 u95 95),(R Z774 u95 95)⟩,⟨(R u30 Z1627 30),Z6086,(R u30 Z1627 30),(R u30 Z1627 30)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z7186 u16 16),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩⟩,⟨⟨(R Z191 u84 84),Z3773,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1005,(R (R Z5281 u56 56) u120 120),Z1005,Z1005⟩,⟨Z1869,(R Z6418 u95 95),Z1869,Z1869⟩,⟨(R u49 Z2587 49),(R (R Z7373 u16 16) u95 95),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z366,(R Z4264 u84 84),Z366,Z366⟩,⟨Z1279,(R Z5482 u86 86),Z1279,Z1279⟩,⟨Z2046,Z6781,Z2046,Z2046⟩,⟨(R u60 Z2960 60),(R Z7530 u64 64),(R u60 Z2960 60),(R u60 Z2960 60)⟩⟩,⟨⟨(R u43 Z521 43),Z4656,(R u43 Z521 43),(R u43 Z521 43)⟩,⟨(R Z1409 u95 95),Z5754,(R Z1409 u95 95),(R Z1409 u95 95)⟩,⟨(R u107 Z2236 107),(R Z6938 u95 95),(R u107 Z2236 107),(R u107 Z2236 107)⟩,Z3300⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3613,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z827 u78 78),(R (R (R Z4962 u56 56) u86 86) u120 120),(R Z827 u78 78),(R Z827 u78 78)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z6190,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨Z2484,Z7255,Z2484,Z2484⟩⟩,⟨⟨(R u65 Z239 65),Z3860,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1098,(R Z5353 u84 84),Z1098,Z1098⟩,⟨Z1913,Z6472,Z1913,Z1913⟩,⟨(R (R Z2675 u120 120) u124 124),(R Z7415 u95 95),(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨Z390,(R (R (R Z4355 u56 56) u86 86) u120 120),Z390,Z390⟩,⟨Z1307,Z5602,Z1307,Z1307⟩,⟨Z2079,(R Z6821 u95 95),Z2079,Z2079⟩,⟨(R u107 Z3044 107),(R Z7607 u95 95),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨Z579,(R (R Z4747 u56 56) u120 120),Z579,Z579⟩,⟨(R u60 Z1429 60),(R (R Z5792 u56 56) u120 120),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u60 (R u43 Z2252 43) 60),Z6966,(R u60 (R u43 Z2252 43) 60),(R u60 (R u43 Z2252 43) 60)⟩,Z3357⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3654,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z907,(R (R Z5025 u56 56) u120 120),Z907,Z907⟩,⟨Z1780,(R (R Z6262 u16 16) u95 95),Z1780,Z1780⟩,⟨(R u113 Z2513 113),(R Z7310 u16 16),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R (R Z298 u78 78) u86 86),Z4000,(R (R Z298 u78 78) u86 86),(R (R Z298 u78 78) u86 86)⟩,⟨(R u30 Z1115 30),(R (R (R Z5399 u56 56) u84 84) u120 120),(R u30 Z1115 30),(R u30 Z1115 30)⟩,⟨Z1968,(R Z6568 u64 64),Z1968,Z1968⟩,⟨(R u113 Z2714 113),Z7442,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u1 Z414 1),Z4484,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u30 Z1325 30),(R (R Z5659 u56 56) u120 120),(R u30 Z1325 30),(R u30 Z1325 30)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6871,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u126 (R u109 Z3139 109) 126),Z7667,(R u126 (R u109 Z3139 109) 126),(R u126 (R u109 Z3139 109) 126)⟩⟩,⟨⟨Z610,(R Z4807 u86 86),Z610,Z610⟩,⟨(R u30 Z1468 30),(R (R Z5859 u56 56) u120 120),(R u30 Z1468 30),(R u30 Z1468 30)⟩,⟨(R u45 Z2311 45),Z6994,(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z3433⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3495,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z665 u78 78),Z4867,(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1573,Z6018,Z1573,Z1573⟩,⟨(R u45 (R u14 Z2333 14) 45),(R Z7094 u64 64),(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩⟩,⟨⟨Z166,Z3733,Z166,Z166⟩,⟨Z993,(R (R Z5243 u56 56) u120 120),Z993,Z993⟩,⟨Z1849,Z6350,Z1849,Z1849⟩,⟨(R u113 Z2551 113),(R Z7341 u16 16),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z344,Z4104,Z344,Z344⟩,⟨Z1218,(R (R (R Z5450 u56 56) u86 86) u120 120),Z1218,Z1218⟩,⟨Z1995,(R Z6747 u64 64),Z1995,Z1995⟩,⟨(R u87 Z2832 87),Z7490,(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩,⟨⟨Z499,(R (R Z4574 u56 56) u120 120),Z499,Z499⟩,⟨Z1362,(R (R Z5713 u56 56) u120 120),Z1362,Z1362⟩,⟨(R u43 Z2223 43),(R Z6921 u16 16),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z3211,(R Z7836 u64 64),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3557,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z809,(R Z4941 u84 84),Z809,Z809⟩,⟨Z1668,Z6112,Z1668,Z1668⟩,⟨(R u109 (R u107 Z2420 107) 109),Z7197,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩⟩,⟨⟨(R u1 Z200 1),Z3799,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1009,Z5302,Z1009,Z1009⟩,⟨Z1879,Z6430,Z1879,Z1879⟩,⟨(R u113 Z2603 113),(R Z7384 u16 16),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R Z377 u16 16),(R Z4318 u86 86),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1284,(R Z5493 u86 86),Z1284,Z1284⟩,⟨Z2050,Z6789,Z2050,Z2050⟩,⟨(R u126 Z2979 126),(R Z7560 u64 64),(R u126 Z2979 126),(R u126 Z2979 126)⟩⟩,⟨⟨(R u43 Z531 43),(R (R Z4680 u56 56) u120 120),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1413,Z5763,Z1413,Z1413⟩,⟨(R u107 Z2240 107),(R Z6945 u64 64),(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z3318⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3619,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R Z4987 u56 56) u120 120),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1742,Z6214,Z1742,Z1742⟩,⟨(R u49 Z2491 49),(R Z7293 u16 16),(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨(R u14 Z258 14),Z3864,(R u14 Z258 14),(R u14 Z258 14)⟩,⟨(R u30 Z1103 30),(R Z5363 u84 84),(R u30 Z1103 30),(R u30 Z1103 30)⟩,⟨(R u109 Z1931 109),Z6488,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R (R (R Z2679 u84 84) u120 120) u124 124),(R Z7422 u64 64),(R (R (R Z2679 u84 84) u120 120) u124 124),(R (R (R Z2679 u84 84) u120 120) u124 124)⟩⟩,⟨⟨Z394,(R Z4368 u86 86),Z394,Z394⟩,⟨(R u30 Z1312 30),Z5611,(R u30 Z1312 30),(R u30 Z1312 30)⟩,⟨Z2086,Z6825,Z2086,Z2086⟩,⟨(R u60 Z3067 60),Z7623,(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨(R Z590 u16 16),(R Z4787 u84 84),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1434,(R (R Z5813 u56 56) u120 120),Z1434,Z1434⟩,⟨(R u107 Z2273 107),Z6971,(R u107 Z2273 107),(R u107 Z2273 107)⟩,Z3378⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3671,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R (R Z931 u84 84) u86 86),(R (R Z5043 u56 56) u120 120),(R (R Z931 u84 84) u86 86),(R (R Z931 u84 84) u86 86)⟩,⟨(R u43 Z1789 43),(R Z6278 u16 16),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2517 113),(R Z7320 u16 16),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z305,Z4016,Z305,Z305⟩,⟨(R u87 Z1180 87),(R (R (R Z5414 u56 56) u84 84) u120 120),(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z1973,(R Z6688 u64 64),Z1973,Z1973⟩,⟨(R u113 Z2725 113),Z7449,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4498 u56 56) u120 120),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1336,Z5666,Z1336,Z1336⟩,⟨Z2175,(R Z6885 u16 16),Z2175,Z2175⟩,⟨(R u109 Z3147 109),Z7674,(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩,⟨⟨Z614,Z4828,Z614,Z614⟩,⟨Z1492,(R Z5968 u16 16),Z1492,Z1492⟩,⟨(R u109 Z2315 109),(R Z7012 u95 95),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3439⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3503,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z746 u16 16),(R (R Z4879 u56 56) u120 120),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1579,(R Z6040 u16 16),Z1579,Z1579⟩,⟨(R u109 Z2356 109),(R Z7173 u16 16),(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨Z176,Z3759,Z176,Z176⟩,⟨Z997,(R (R Z5254 u56 56) u120 120),Z997,Z997⟩,⟨Z1858,Z6384,Z1858,Z1858⟩,⟨(R u113 Z2555 113),(R (R Z7352 u16 16) u64 64),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z353,(R (R Z4108 u56 56) u120 120),Z353,Z353⟩,⟨(R (R Z1225 u23 23) u56 56),(R Z5458 u86 86),(R (R Z1225 u23 23) u56 56),(R (R Z1225 u23 23) u56 56)⟩,⟨Z2008,(R Z6766 u16 16),Z2008,Z2008⟩,⟨(R u49 Z2902 49),Z7507,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R Z506 u78 78),Z4600,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1383,(R (R Z5734 u56 56) u120 120),Z1383,Z1383⟩,⟨(R u107 Z2227 107),(R Z6926 u16 16),(R u107 Z2227 107),(R u107 Z2227 107)⟩,Z3239⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3575,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z813,(R (R (R Z4948 u56 56) u84 84) u120 120),Z813,Z813⟩,⟨(R (R Z1672 u94 94) u95 95),Z6132,(R (R Z1672 u94 94) u95 95),(R (R Z1672 u94 94) u95 95)⟩,⟨(R Z2457 u16 16),(R Z7214 u64 64),(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨(R u65 Z221 65),Z3830,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1065 u23 23),(R (R Z5317 u84 84) u86 86),(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z1885,Z6442,Z1885,Z1885⟩,⟨(R u113 Z2614 113),(R (R Z7394 u16 16) u64 64),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z381,(R Z4326 u86 86),Z381,Z381⟩,⟨Z1292,(R (R (R Z5499 u56 56) u86 86) u120 120),Z1292,Z1292⟩,⟨Z2056,Z6796,Z2056,Z2056⟩,⟨(R Z2996 u124 124),Z7573,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R u107 Z548 107),(R (R Z4696 u56 56) u120 120),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R u60 Z1420 60),(R (R Z5770 u56 56) u120 120),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u43 Z2244 43),Z6955,(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z3323⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3635,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R Z4998 u56 56) u120 120),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1768,(R Z6230 u64 64),Z1768,Z1768⟩,⟨(R u49 Z2505 49),(R Z7297 u16 16),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u14 Z267 14),Z3880,(R u14 Z267 14),(R u14 Z267 14)⟩,⟨Z1107,(R Z5374 u84 84),Z1107,Z1107⟩,⟨Z1955,Z6522,Z1955,Z1955⟩,⟨(R u49 Z2686 49),Z7428,(R u49 Z2686 49),(R u49 Z2686 49)⟩⟩,⟨⟨Z398,Z4440,Z398,Z398⟩,⟨Z1316,Z5632,Z1316,Z1316⟩,⟨(R Z2096 u120 120),(R Z6840 u95 95),(R Z2096 u120 120),(R Z2096 u120 120)⟩,⟨(R (R u60 Z3077 60) u64 64),(R Z7642 u64 64),(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩,⟨⟨Z602,(R Z4793 u84 84),Z602,Z602⟩,⟨Z1451,(R (R Z5834 u56 56) u120 120),Z1451,Z1451⟩,⟨(R u45 Z2299 45),Z6976,(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3394⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3679,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z957 u23 23),(R Z5198 u84 84),(R Z957 u23 23),(R Z957 u23 23)⟩,⟨(R u107 Z1815 107),Z6300,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2522,(R Z7325 u16 16),Z2522,Z2522⟩⟩,⟨⟨Z328,(R (R Z4034 u56 56) u120 120),Z328,Z328⟩,⟨(R u87 Z1187 87),(R Z5436 u86 86),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z1981,Z6716,Z1981,Z1981⟩,⟨(R (R Z2756 u56 56) u62 62),(R Z7464 u95 95),(R (R Z2756 u56 56) u62 62),(R (R Z2756 u56 56) u62 62)⟩⟩,⟨⟨(R u14 Z460 14),Z4516,(R u14 Z460 14),(R u14 Z460 14)⟩,⟨Z1343,(R (R Z5683 u56 56) u120 120),Z1343,Z1343⟩,⟨Z2197,(R Z6901 u16 16),Z2197,Z2197⟩,⟨(R u126 Z3186 126),Z7683,(R u126 Z3186 126),(R u126 Z3186 126)⟩⟩,⟨⟨Z618,Z4844,Z618,Z618⟩,⟨(R (R Z1514 u94 94) u95 95),Z5978,(R (R Z1514 u94 94) u95 95),(R (R Z1514 u94 94) u95 95)⟩,⟨(R u109 Z2320 109),Z7022,(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3455⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3519,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z752,Z4897,Z752,Z752⟩,⟨Z1588,Z6052,Z1588,Z1588⟩,⟨(R u126 (R u109 Z2361 109) 126),(R Z7177 u16 16),(R u126 (R u109 Z2361 109) 126),(R u126 (R u109 Z2361 109) 126)⟩⟩,⟨⟨Z185,Z3764,Z185,Z185⟩,⟨Z1001,Z5267,Z1001,Z1001⟩,⟨Z1863,Z6404,Z1863,Z1863⟩,⟨Z2575,(R Z7358 u16 16),Z2575,Z2575⟩⟩,⟨⟨Z359,Z4232,Z359,Z359⟩,⟨Z1255,(R (R (R Z5469 u56 56) u86 86) u120 120),Z1255,Z1255⟩,⟨Z2021,(R Z6774 u16 16),Z2021,Z2021⟩,⟨(R u113 Z2937 113),Z7516,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R Z511 u78 78),Z4632,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1389,(R (R Z5743 u56 56) u120 120),Z1389,Z1389⟩,⟨(R u107 Z2232 107),Z6933,(R u107 Z2232 107),(R u107 Z2232 107)⟩,(R Z3262 u95 95)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3591,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z823,(R Z4955 u86 86),Z823,Z823⟩,⟨Z1678,Z6174,Z1678,Z1678⟩,⟨Z2480,Z7228,Z2480,Z2480⟩⟩,⟨⟨(R u65 Z231 65),Z3848,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u87 Z1083 87),(R Z5343 u84 84),(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z1889,(R Z6464 u95 95),Z1889,Z1889⟩,⟨Z2628,(R Z7410 u64 64),Z2628,Z2628⟩⟩,⟨⟨Z385,(R Z4348 u86 86),Z385,Z385⟩,⟨Z1302,Z5588,Z1302,Z1302⟩,⟨Z2064,Z6806,Z2064,Z2064⟩,⟨(R u43 Z3018 43),Z7583,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R u107 Z557 107),(R (R Z4720 u56 56) u120 120),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1425,Z5778,Z1425,Z1425⟩,⟨(R u60 (R u43 Z2248 43) 60),Z6961,(R u60 (R u43 Z2248 43) 60),(R u60 (R u43 Z2248 43) 60)⟩,Z3327⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3644,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z894,Z5015,Z894,Z894⟩,⟨Z1772,(R Z6242 u16 16),Z1772,Z1772⟩,⟨(R u113 Z2509 113),(R Z7303 u16 16),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R (R Z294 u78 78) u86 86),Z3885,(R (R Z294 u78 78) u86 86),(R (R Z294 u78 78) u86 86)⟩,⟨Z1111,(R Z5381 u84 84),Z1111,Z1111⟩,⟨Z1964,Z6552,Z1964,Z1964⟩,⟨(R u49 Z2700 49),(R Z7436 u95 95),(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨Z402,Z4468,Z402,Z402⟩,⟨(R u30 Z1320 30),(R (R Z5643 u56 56) u120 120),(R u30 Z1320 30),(R u30 Z1320 30)⟩,⟨(R Z2101 u120 120),(R Z6857 u95 95),(R Z2101 u120 120),(R Z2101 u120 120)⟩,⟨(R u45 Z3119 45),(R Z7651 u64 64),(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩,⟨⟨Z606,(R Z4800 u86 86),Z606,Z606⟩,⟨(R (R Z1464 u84 84) u124 124),Z5846,(R (R Z1464 u84 84) u124 124),(R (R Z1464 u84 84) u124 124)⟩,⟨(R u45 Z2307 45),(R Z6981 u64 64),(R u45 Z2307 45),(R u45 Z2307 45)⟩,Z3403⟩⟩,⟨⟨⟨Z152,Z3707,Z152,Z152⟩,⟨(R Z962 u23 23),(R Z5209 u86 86),(R Z962 u23 23),(R Z962 u23 23)⟩,⟨(R u107 Z1828 107),(R Z6320 u95 95),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2526 49),(R Z7330 u16 16),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z333,(R Z4064 u86 86),Z333,Z333⟩,⟨(R (R u87 Z1196 87) u95 95),(R Z5442 u86 86),(R (R u87 Z1196 87) u95 95),(R (R u87 Z1196 87) u95 95)⟩,⟨Z1987,(R Z6723 u95 95),Z1987,Z1987⟩,⟨(R (R Z2783 u86 86) u120 120),Z7470,(R (R Z2783 u86 86) u120 120),(R (R Z2783 u86 86) u120 120)⟩⟩,⟨⟨(R u14 Z472 14),Z4556,(R u14 Z472 14),(R u14 Z472 14)⟩,⟨Z1353,(R (R Z5698 u56 56) u120 120),Z1353,Z1353⟩,⟨Z2203,Z6911,Z2203,Z2203⟩,⟨(R u126 Z3198 126),(R Z7742 u95 95),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u45 (R u14 Z628 14) 45),Z4851,(R u45 (R u14 Z628 14) 45),(R u45 (R u14 Z628 14) 45)⟩,⟨(R u30 Z1521 30),Z5990,(R u30 Z1521 30),(R u30 Z1521 30)⟩,⟨(R u109 Z2324 109),(R Z7030 u64 64),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3489,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u109 Z660 109),Z4861,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R u30 (R u14 Z1533 14) 30),Z6008,(R u30 (R u14 Z1533 14) 30),(R u30 (R u14 Z1533 14) 30)⟩,⟨Z2329,(R Z7058 u16 16),Z2329,Z2329⟩⟩,⟨⟨Z163,Z3716,Z163,Z163⟩,⟨Z990,(R (R (R Z5218 u56 56) u86 86) u120 120),Z990,Z990⟩,⟨Z1840,Z6334,Z1840,Z1840⟩,⟨(R u49 Z2532 49),(R Z7337 u16 16),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z341,Z4092,Z341,Z341⟩,⟨Z1212,(R Z5447 u86 86),Z1212,Z1212⟩,⟨Z1992,(R Z6732 u16 16),Z1992,Z1992⟩,⟨(R u87 Z2829 87),Z7481,(R u87 Z2829 87),(R u87 Z2829 87)⟩⟩,⟨⟨Z488,Z4568,Z488,Z488⟩,⟨(R Z1359 u94 94),Z5710,(R Z1359 u94 94),(R Z1359 u94 94)⟩,⟨(R u43 Z2213 43),(R Z6918 u16 16),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u126 (R Z3208 u94 94) 126),(R Z7822 u64 64),(R u126 (R Z3208 u94 94) 126),(R u126 (R Z3208 u94 94) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3546,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z775 u95 95),(R (R Z4933 u56 56) u120 120),(R Z775 u95 95),(R Z775 u95 95)⟩,⟨Z1630,(R Z6100 u64 64),Z1630,Z1630⟩,⟨(R u45 (R u43 Z2395 43) 45),(R (R Z7187 u16 16) u64 64),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨(R Z192 u84 84),Z3774,(R Z192 u84 84),(R Z192 u84 84)⟩,⟨Z1006,(R (R Z5288 u56 56) u120 120),Z1006,Z1006⟩,⟨Z1873,Z6422,Z1873,Z1873⟩,⟨(R u49 Z2588 49),(R (R (R Z7376 u16 16) u64 64) u95 95),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z369,(R Z4266 u84 84),Z369,Z369⟩,⟨Z1280,(R (R (R Z5484 u56 56) u86 86) u120 120),Z1280,Z1280⟩,⟨Z2047,Z6786,Z2047,Z2047⟩,⟨(R u60 Z2962 60),(R Z7551 u64 64),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨(R u43 Z522 43),(R (R Z4660 u56 56) u120 120),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1410,(R (R Z5757 u56 56) u120 120),Z1410,Z1410⟩,⟨(R u107 Z2237 107),Z6940,(R u107 Z2237 107),(R u107 Z2237 107)⟩,(R u126 Z3306 126)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3614,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z828,(R Z4965 u86 86),Z828,Z828⟩,⟨(R u113 (R u65 Z1720 65) 113),Z6194,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨Z2485,(R Z7256 u64 64),Z2485,Z2485⟩⟩,⟨⟨Z244,Z3861,Z244,Z244⟩,⟨(R u30 Z1100 30),(R Z5356 u84 84),(R u30 Z1100 30),(R u30 Z1100 30)⟩,⟨(R u109 Z1918 109),Z6476,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R (R (R Z2676 u84 84) u120 120) u124 124),Z7417,(R (R (R Z2676 u84 84) u120 120) u124 124),(R (R (R Z2676 u84 84) u120 120) u124 124)⟩⟩,⟨⟨Z391,(R (R (R Z4356 u56 56) u86 86) u120 120),Z391,Z391⟩,⟨(R u30 Z1308 30),(R (R Z5604 u56 56) u120 120),(R u30 Z1308 30),(R u30 Z1308 30)⟩,⟨Z2080,Z6822,Z2080,Z2080⟩,⟨(R u107 Z3045 107),(R Z7608 u95 95),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R Z586 u16 16),(R Z4768 u84 84),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u60 Z1431 60),(R (R Z5798 u56 56) u120 120),(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u107 Z2269 107),Z6967,(R u107 Z2269 107),(R u107 Z2269 107)⟩,Z3359⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3656,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z908,(R (R Z5032 u56 56) u120 120),Z908,Z908⟩,⟨Z1781,(R (R Z6264 u16 16) u95 95),Z1781,Z1781⟩,⟨(R u113 Z2514 113),(R Z7314 u16 16),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R (R Z299 u78 78) u86 86),Z4004,(R (R Z299 u78 78) u86 86),(R (R Z299 u78 78) u86 86)⟩,⟨(R u87 Z1175 87),(R (R (R Z5404 u56 56) u84 84) u120 120),(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z1969,(R (R Z6628 u64 64) u95 95),Z1969,Z1969⟩,⟨(R u113 Z2718 113),(R Z7443 u64 64),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z429,Z4492,Z429,Z429⟩,⟨(R u30 Z1326 30),Z5662,(R u30 Z1326 30),(R u30 Z1326 30)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6872,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u126 (R u109 Z3141 109) 126),Z7668,(R u126 (R u109 Z3141 109) 126),(R u126 (R u109 Z3141 109) 126)⟩⟩,⟨⟨Z611,(R Z4808 u86 86),Z611,Z611⟩,⟨(R u30 Z1470 30),(R (R Z5865 u56 56) u120 120),(R u30 Z1470 30),(R u30 Z1470 30)⟩,⟨(R u45 Z2312 45),Z6995,(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3434⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3498,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u30 (R u14 Z688 14) 30),Z4870,(R u30 (R u14 Z688 14) 30),(R u30 (R u14 Z688 14) 30)⟩,⟨Z1575,(R Z6028 u64 64),Z1575,Z1575⟩,⟨(R u45 Z2334 45),Z7112,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨Z167,Z3735,Z167,Z167⟩,⟨Z994,Z5247,Z994,Z994⟩,⟨Z1850,Z6352,Z1850,Z1850⟩,⟨(R u113 Z2552 113),(R Z7343 u16 16),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u87 Z345 87),(R (R Z4105 u56 56) u120 120),(R u87 Z345 87),(R u87 Z345 87)⟩,⟨(R Z1222 u23 23),(R Z5453 u86 86),(R Z1222 u23 23),(R Z1222 u23 23)⟩,⟨Z2002,Z6758,Z2002,Z2002⟩,⟨(R u87 Z2833 87),(R Z7493 u95 95),(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨Z500,(R (R Z4575 u56 56) u120 120),Z500,Z500⟩,⟨Z1365,Z5716,Z1365,Z1365⟩,⟨(R u43 Z2224 43),(R Z6922 u16 16),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R Z3232 u64 64),Z7837,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨Z35,Z3559,Z35,Z35⟩,⟨Z810,(R Z4942 u84 84),Z810,Z810⟩,⟨Z1669,Z6116,Z1669,Z1669⟩,⟨(R u109 (R u107 Z2421 107) 109),Z7200,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩⟩,⟨⟨(R u1 Z201 1),Z3810,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1042,(R (R Z5303 u56 56) u120 120),Z1042,Z1042⟩,⟨Z1880,Z6432,Z1880,Z1880⟩,⟨(R u113 Z2604 113),(R Z7388 u16 16),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R Z378 u16 16),(R Z4320 u86 86),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1286,(R Z5494 u86 86),Z1286,Z1286⟩,⟨Z2051,(R Z6792 u64 64),Z2051,Z2051⟩,⟨(R u126 Z2989 126),Z7568,(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩,⟨⟨(R u107 Z542 107),Z4692,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1416,(R (R Z5764 u56 56) u120 120),Z1416,Z1416⟩,⟨(R u107 Z2241 107),Z6946,(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z3319⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3620,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4991,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1754,Z6218,Z1754,Z1754⟩,⟨(R u49 Z2495 49),(R Z7294 u16 16),(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨(R u14 Z261 14),Z3866,(R u14 Z261 14),(R u14 Z261 14)⟩,⟨(R u30 Z1104 30),(R Z5368 u84 84),(R u30 Z1104 30),(R u30 Z1104 30)⟩,⟨Z1939,(R Z6490 u64 64),Z1939,Z1939⟩,⟨(R (R (R Z2680 u84 84) u120 120) u124 124),Z7424,(R (R (R Z2680 u84 84) u120 120) u124 124),(R (R (R Z2680 u84 84) u120 120) u124 124)⟩⟩,⟨⟨Z395,Z4424,Z395,Z395⟩,⟨(R u30 Z1313 30),(R (R Z5613 u56 56) u120 120),(R u30 Z1313 30),(R u30 Z1313 30)⟩,⟨Z2088,(R Z6828 u64 64),Z2088,Z2088⟩,⟨(R (R u60 Z3073 60) u64 64),Z7628,(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩,⟨⟨(R Z591 u16 16),(R Z4788 u84 84),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1440,(R (R Z5819 u56 56) u120 120),Z1440,Z1440⟩,⟨(R u107 Z2275 107),Z6972,(R u107 Z2275 107),(R u107 Z2275 107)⟩,Z3384⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3672,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R Z932 u84 84) u86 86),(R (R Z5047 u56 56) u120 120),(R (R Z932 u84 84) u86 86),(R (R Z932 u84 84) u86 86)⟩,⟨(R u43 Z1792 43),(R (R Z6292 u16 16) u64 64),(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u113 Z2518 113),(R Z7321 u16 16),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z309,Z4020,Z309,Z309⟩,⟨(R u87 Z1181 87),(R Z5431 u86 86),(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z1975,(R Z6710 u64 64),Z1975,Z1975⟩,⟨(R u113 Z2726 113),Z7451,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4499 u56 56) u120 120),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1337,(R (R Z5668 u56 56) u120 120),Z1337,Z1337⟩,⟨Z2176,Z6889,Z2176,Z2176⟩,⟨(R u109 Z3150 109),Z7678,(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨Z615,(R (R Z4834 u56 56) u120 120),Z615,Z615⟩,⟨Z1509,Z5972,Z1509,Z1509⟩,⟨(R u109 Z2316 109),(R (R Z7015 u64 64) u95 95),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3451⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3505,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z747 u16 16),(R (R Z4885 u56 56) u120 120),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1582,Z6042,Z1582,Z1582⟩,⟨(R u109 Z2357 109),(R Z7174 u16 16),(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z178,Z3760,Z178,Z178⟩,⟨Z998,Z5257,Z998,Z998⟩,⟨Z1859,Z6390,Z1859,Z1859⟩,⟨(R u113 Z2556 113),(R (R Z7354 u16 16) u95 95),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z354,Z4120,Z354,Z354⟩,⟨(R u87 Z1235 87),(R Z5459 u86 86),(R u87 Z1235 87),(R u87 Z1235 87)⟩,⟨Z2017,(R Z6767 u16 16),Z2017,Z2017⟩,⟨(R u113 Z2921 113),(R Z7511 u64 64),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z507 u78 78),(R (R Z4608 u56 56) u120 120),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1384,Z5737,Z1384,Z1384⟩,⟨(R u107 Z2228 107),(R Z6928 u16 16),(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z3258⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3578,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z820,(R Z4951 u84 84),Z820,Z820⟩,⟨(R (R Z1673 u94 94) u95 95),Z6156,(R (R Z1673 u94 94) u95 95),(R (R Z1673 u94 94) u95 95)⟩,⟨(R (R Z2458 u16 16) u64 64),Z7215,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨(R u65 Z225 65),Z3842,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1067,(R (R (R (R Z5323 u56 56) u84 84) u86 86) u120 120),Z1067,Z1067⟩,⟨Z1886,(R Z6446 u64 64),Z1886,Z1886⟩,⟨(R u113 Z2616 113),Z7399,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z382,(R Z4328 u86 86),Z382,Z382⟩,⟨Z1293,(R Z5502 u86 86),Z1293,Z1293⟩,⟨Z2058,Z6800,Z2058,Z2058⟩,⟨Z2999,Z7574,Z2999,Z2999⟩⟩,⟨⟨(R u107 Z551 107),Z4708,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1421,Z5773,Z1421,Z1421⟩,⟨(R u60 (R u43 Z2245 43) 60),(R Z6958 u64 64),(R u60 (R u43 Z2245 43) 60),(R u60 (R u43 Z2245 43) 60)⟩,Z3324⟩⟩,⟨⟨⟨Z87,Z3637,Z87,Z87⟩,⟨(R u113 (R u65 Z875 65) 113),Z5001,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1769,(R Z6232 u64 64),Z1769,Z1769⟩,⟨(R u113 Z2506 113),(R (R Z7299 u16 16) u95 95),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z270,Z3881,Z270,Z270⟩,⟨Z1108,(R Z5376 u84 84),Z1108,Z1108⟩,⟨Z1956,(R Z6540 u95 95),Z1956,Z1956⟩,⟨(R u49 Z2688 49),Z7429,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z399,Z4448,Z399,Z399⟩,⟨Z1317,(R (R Z5634 u56 56) u120 120),Z1317,Z1317⟩,⟨Z2097,Z6842,Z2097,Z2097⟩,⟨(R (R u60 Z3078 60) u64 64),(R Z7644 u95 95),(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨Z603,(R Z4794 u84 84),Z603,Z603⟩,⟨(R (R Z1461 u84 84) u124 124),Z5838,(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,⟨(R u45 Z2300 45),Z6977,(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3395⟩⟩,⟨⟨⟨Z139,Z3680,Z139,Z139⟩,⟨(R Z958 u23 23),(R Z5203 u84 84),(R Z958 u23 23),(R Z958 u23 23)⟩,⟨(R u107 Z1818 107),Z6302,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2523 49),(R Z7326 u16 16),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u87 Z329 87),(R (R Z4036 u56 56) u120 120),(R u87 Z329 87),(R u87 Z329 87)⟩,⟨(R u87 Z1190 87),(R Z5437 u86 86),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z1982,Z6717,Z1982,Z1982⟩,⟨(R Z2759 u62 62),(R (R Z7467 u64 64) u95 95),(R Z2759 u62 62),(R Z2759 u62 62)⟩⟩,⟨⟨(R u14 Z466 14),Z4536,(R u14 Z466 14),(R u14 Z466 14)⟩,⟨Z1347,(R (R Z5689 u56 56) u120 120),Z1347,Z1347⟩,⟨Z2199,Z6902,Z2199,Z2199⟩,⟨(R u126 Z3189 126),(R Z7684 u64 64),(R u126 Z3189 126),(R u126 Z3189 126)⟩⟩,⟨⟨(R u45 (R u14 Z622 14) 45),(R (R Z4845 u56 56) u120 120),(R u45 (R u14 Z622 14) 45),(R u45 (R u14 Z622 14) 45)⟩,⟨(R (R Z1515 u94 94) u95 95),Z5980,(R (R Z1515 u94 94) u95 95),(R (R Z1515 u94 94) u95 95)⟩,⟨(R u109 Z2321 109),Z7023,(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3458⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3521,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z761,(R (R Z4900 u56 56) u120 120),Z761,Z761⟩,⟨Z1591,Z6054,Z1591,Z1591⟩,⟨(R u126 (R u109 Z2363 109) 126),(R Z7178 u16 16),(R u126 (R u109 Z2363 109) 126),(R u126 (R u109 Z2363 109) 126)⟩⟩,⟨⟨(R Z188 u84 84),Z3765,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1002,Z5271,Z1002,Z1002⟩,⟨Z1864,Z6406,Z1864,Z1864⟩,⟨(R u49 Z2576 49),(R Z7359 u16 16),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z360,Z4236,Z360,Z360⟩,⟨Z1275,(R Z5472 u86 86),Z1275,Z1275⟩,⟨Z2038,(R Z6775 u16 16),Z2038,Z2038⟩,⟨Z2942,Z7517,Z2942,Z2942⟩⟩,⟨⟨Z512,(R (R Z4636 u56 56) u120 120),Z512,Z512⟩,⟨Z1390,Z5746,Z1390,Z1390⟩,⟨(R u107 Z2233 107),Z6934,(R u107 Z2233 107),(R u107 Z2233 107)⟩,(R Z3263 u95 95)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3598,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z824 u78 78),(R Z4957 u86 86),(R Z824 u78 78),(R Z824 u78 78)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z6178,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨Z2481,Z7233,Z2481,Z2481⟩⟩,⟨⟨(R u65 Z232 65),Z3854,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1093 u86 86),(R (R (R Z5348 u56 56) u84 84) u120 120),(R Z1093 u86 86),(R Z1093 u86 86)⟩,⟨Z1890,Z6466,Z1890,Z1890⟩,⟨(R u60 Z2643 60),Z7411,(R u60 Z2643 60),(R u60 Z2643 60)⟩⟩,⟨⟨Z386,(R Z4352 u86 86),Z386,Z386⟩,⟨Z1304,Z5592,Z1304,Z1304⟩,⟨Z2067,Z6812,Z2067,Z2067⟩,⟨(R u107 Z3037 107),Z7584,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R u107 Z558 107),(R Z4735 u84 84),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R u60 Z1426 60),(R (R Z5779 u56 56) u120 120),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u43 Z2249 43),(R Z6963 u95 95),(R u43 Z2249 43),(R u43 Z2249 43)⟩,Z3339⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3651,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z904,(R (R Z5017 u56 56) u120 120),Z904,Z904⟩,⟨Z1775,(R Z6244 u16 16),Z1775,Z1775⟩,⟨(R u113 Z2510 113),(R Z7305 u16 16),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R Z295 u78 78),Z3970,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u30 Z1112 30),(R Z5384 u84 84),(R u30 Z1112 30),(R u30 Z1112 30)⟩,⟨Z1965,Z6554,Z1965,Z1965⟩,⟨(R u113 Z2708 113),Z7438,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z403,Z4470,Z403,Z403⟩,⟨Z1321,(R (R Z5649 u56 56) u120 120),Z1321,Z1321⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6863,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u45 Z3121 45),(R Z7662 u95 95),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨Z607,(R Z4801 u86 86),Z607,Z607⟩,⟨(R (R Z1465 u84 84) u124 124),(R (R Z5849 u56 56) u120 120),(R (R Z1465 u84 84) u124 124),(R (R Z1465 u84 84) u124 124)⟩,⟨(R u45 Z2308 45),Z6988,(R u45 Z2308 45),(R u45 Z2308 45)⟩,Z3417⟩⟩,⟨⟨⟨Z158,Z3708,Z158,Z158⟩,⟨(R u87 Z979 87),(R Z5210 u86 86),(R u87 Z979 87),(R u87 Z979 87)⟩,⟨(R u107 Z1830 107),Z6324,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u49 Z2528 49),(R (R Z7331 u16 16) u64 64),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u87 Z334 87),Z4072,(R u87 Z334 87),(R u87 Z334 87)⟩,⟨(R (R u87 Z1198 87) u95 95),(R Z5443 u86 86),(R (R u87 Z1198 87) u95 95),(R (R u87 Z1198 87) u95 95)⟩,⟨Z1988,Z6725,Z1988,Z1988⟩,⟨Z2787,Z7474,Z2787,Z2787⟩⟩,⟨⟨Z475,Z4560,Z475,Z475⟩,⟨(R Z1354 u94 94),Z5701,(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨Z2204,Z6913,Z2204,Z2204⟩,⟨(R u126 Z3201 126),(R (R Z7747 u64 64) u95 95),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u45 Z631 45),(R (R Z4855 u56 56) u120 120),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨(R u30 (R u14 Z1522 14) 30),Z5992,(R u30 (R u14 Z1522 14) 30),(R u30 (R u14 Z1522 14) 30)⟩,⟨(R u109 Z2325 109),Z7032,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3464⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29230 ok29230)
