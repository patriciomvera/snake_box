import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1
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
private def s27318 : Store4 := (node (node (node (node (node (node (lf 3589) (lf 32263430172) (lf 3589) (lf 3589)) (node (lf 14107824679) (lf 13769709228072) (lf 14107824679) (lf 14107824679)) (node (lf 5984585725245949964) (lf 8385581150655496) (lf 5984585725245949964) (lf 5984585725245949964)) (node (lf 29679183) (lf 8601226628356132) (lf 29679183) (lf 29679183))) (node (node (lf 7048439726935172) (lf 33337176140) (lf 7048439726935172) (lf 7048439726935172)) (node (lf 16241060825228) (lf 17070915889198) (lf 16241060825228) (lf 16241060825228)) (node (lf 45591) (lf 12938067861516) (lf 45591) (lf 45591)) (node (lf 16271600185) (lf 15970863194160) (lf 16271600185) (lf 16271600185))) (node (node (lf 28628560517) (lf 8458838260885528) (lf 28628560517) (lf 28628560517)) (node (lf 10844766128850964) (lf 8742245438120020) (lf 10844766128850964) (lf 10844766128850964)) (node (lf 24422989) (lf 8314801699702804) (lf 24422989) (lf 24422989)) (lf 210207)) (node (node (lf 19662099985422) (lf 16520352668700) (lf 19662099985422) (lf 19662099985422)) (node (lf 36419) (lf 16246161070122) (lf 36419) (lf 36419)) (node (lf 61197991) (lf 31180509232) (lf 61197991) (lf 61197991)) (lf 214359))) (node (node (node (lf 99987) (lf 16515252375587) (lf 99987) (lf 99987)) (node (lf 22726396040) (lf 25814916140) (lf 22726396040) (lf 22726396040)) (node (lf 32132402831) (lf 8316449356544008) (lf 32132402831) (lf 32132402831)) (node (lf 15195757105) (lf 22831718442) (lf 15195757105) (lf 15195757105))) (node (node (lf 6047406603) (lf 14176633763864) (lf 6047406603) (lf 6047406603)) (node (lf 14914706987) (lf 8740317266225206) (lf 14914706987) (lf 14914706987)) (node (lf 102039) (lf 16786373242892) (lf 102039) (lf 102039)) (node (lf 64346813) (lf 8319478650687538) (lf 64346813) (lf 64346813))) (node (node (lf 41758355) (lf 25813864476) (lf 41758355) (lf 41758355)) (node (lf 13081309170838) (lf 29967282188) (lf 13081309170838) (lf 13081309170838)) (node (lf 52837) (lf 16237689069588) (lf 52837) (lf 52837)) (lf 207147)) (node (node (lf 59064985) (lf 7893140329486366) (lf 59064985) (lf 59064985)) (node (lf 8036632260609156) (lf 32002333744) (lf 8036632260609156) (lf 8036632260609156)) (node (lf 6489413298764681256) (lf 16383194750032) (lf 6489413298764681256) (lf 6489413298764681256)) (lf 207209))) (node (node (node (lf 39131781) (lf 30115938350) (lf 39131781) (lf 39131781)) (node (lf 6588487205) (lf 15418977730604) (lf 6588487205) (lf 6588487205)) (node (lf 15192072777) (lf 10189287729164) (lf 15192072777) (lf 15192072777)) (node (lf 29663793) (lf 8175716430542890) (lf 29663793) (lf 29663793))) (node (node (lf 54337163) (lf 7892864646271000) (lf 54337163) (lf 54337163)) (node (lf 20905766181932) (lf 15420862021710) (lf 20905766181932) (lf 20905766181932)) (node (lf 65385173) (lf 14315163262990) (lf 65385173) (lf 65385173)) (node (lf 57953) (lf 7331843665856572) (lf 57953) (lf 57953))) (node (node (lf 21649239689) (lf 28476202012) (lf 21649239689) (lf 21649239689)) (node (lf 49637035) (lf 16247765915668) (lf 49637035) (lf 49637035)) (node (lf 124611) (lf 8597925945964564) (lf 124611) (lf 124611)) (lf 209815)) (node (node (lf 23264053893) (lf 15418974060574) (lf 23264053893) (lf 23264053893)) (node (lf 10890807817) (lf 5990982246471688) (lf 10890807817) (lf 10890807817)) (node (lf 8742248285587656) (lf 8596691142857764) (lf 8742248285587656) (lf 8742248285587656)) (lf 201607))) (node (node (node (lf 52252295) (lf 28504573524) (lf 52252295) (lf 52252295)) (node (lf 8199096845) (lf 8742240069410860) (lf 8199096845) (lf 8199096845)) (node (lf 124627) (lf 7329638200133644) (lf 124627) (lf 124627)) (node (lf 65399539) (lf 25248690224) (lf 65399539) (lf 65399539))) (node (node (lf 14315163293832) (lf 7893826718952472) (lf 14315163293832) (lf 14315163293832)) (node (lf 30702131) (lf 8741144315871304) (lf 30702131) (lf 30702131)) (node (lf 38427) (lf 11428946791444) (lf 38427) (lf 38427)) (node (lf 206093) (lf 8389851421921360) (lf 206093) (lf 206093))) (node (node (lf 41760403) (lf 30115151900) (lf 41760403) (lf 41760403)) (node (lf 97855) (lf 16247770109988) (lf 97855) (lf 97855)) (node (lf 61196965) (lf 22322110502) (lf 61196965) (lf 61196965)) (lf 218445)) (node (node (lf 31048683143) (lf 7048716735240232) (lf 31048683143) (lf 31048683143)) (node (lf 8177095005538440) (lf 11288260397064) (lf 8177095005538440) (lf 8177095005538440)) (node (lf 16386972554410) (lf 8597240898675748) (lf 16386972554410) (lf 16386972554410)) (lf 15419375140888)))) (node (node (node (node (lf 69253) (lf 26222869534) (lf 69253) (lf 69253)) (node (lf 14105727525) (lf 15418976682024) (lf 14105727525) (lf 14105727525)) (node (lf 106063) (lf 13487288901640) (lf 106063) (lf 106063)) (node (lf 6597218146260130862) (lf 12941557522470) (lf 6597218146260130862) (lf 6597218146260130862))) (node (node (lf 11279883) (lf 17070130262094) (lf 11279883) (lf 11279883)) (node (lf 8468586027) (lf 13769712898102) (lf 8468586027) (lf 8468586027)) (node (lf 111315) (lf 15961736372236) (lf 111315) (lf 111315)) (node (lf 31773241) (lf 16248963387440) (lf 31773241) (lf 31773241))) (node (node (lf 14588969297028) (lf 8742237385056280) (lf 14588969297028) (lf 14588969297028)) (node (lf 8470687271) (lf 29966229512) (lf 8470687271) (lf 8470687271)) (node (lf 115421) (lf 6696458010512404) (lf 115421) (lf 115421)) (lf 220447)) (node (node (lf 25677346447) (lf 17070915889180) (lf 25677346447) (lf 25677346447)) (node (lf 100933) (lf 29977240624) (lf 100933) (lf 100933)) (node (lf 64868007) (lf 14317583900722) (lf 64868007) (lf 64868007)) (lf 215387))) (node (node (node (lf 5509637) (lf 17068646789160) (lf 5509637) (lf 5509637)) (node (lf 31182899336) (lf 17065547160620) (lf 31182899336) (lf 31182899336)) (node (lf 8389164252630158) (lf 7331836686534664) (lf 8389164252630158) (lf 8389164252630158)) (node (lf 29679185) (lf 14316489170986) (lf 29679185) (lf 29679185))) (node (node (lf 9434638161548292) (lf 6062590089247768) (lf 9434638161548292) (lf 9434638161548292)) (node (lf 14914706959) (lf 26893916232) (lf 14914706959) (lf 14914706959)) (node (lf 25473621) (lf 8316449893414924) (lf 25473621) (lf 25473621)) (node (lf 64084156) (lf 13081949796408) (lf 64084156) (lf 64084156))) (node (node (lf 48049799) (lf 16515252375580) (lf 48049799) (lf 48049799)) (node (lf 16930540702870) (lf 15349981412364) (lf 16930540702870) (lf 16930540702870)) (node (lf 118501) (lf 6626913899537428) (lf 118501) (lf 118501)) (lf 198961)) (node (node (lf 18979) (lf 16513910201374) (lf 18979) (lf 18979)) (node (lf 5876288089845695494) (lf 16795918985266) (lf 5876288089845695494) (lf 5876288089845695494)) (node (lf 33481412297) (lf 11429459545124) (lf 33481412297) (lf 33481412297)) (lf 203117))) (node (node (node (lf 51718789) (lf 26222881846) (lf 51718789) (lf 51718789)) (node (lf 8199099941) (lf 8458016311513132) (lf 8199099941) (lf 8199099941)) (node (lf 54894281) (lf 8595176093132812) (lf 54894281) (lf 54894281)) (node (lf 32408720081) (lf 7331841249937450) (lf 32408720081) (lf 32408720081))) (node (node (lf 14177456166022) (lf 7048714587756568) (lf 14177456166022) (lf 14177456166022)) (node (lf 14444051) (lf 16521178964052) (lf 14444051) (lf 14444051)) (node (lf 59093657) (lf 6625951021549582) (lf 59093657) (lf 59093657)) (node (lf 206083) (lf 8177093236006972) (lf 206083) (lf 206083))) (node (node (lf 11015690987656) (lf 25817541660) (lf 11015690987656) (lf 11015690987656)) (node (lf 50157211) (lf 15347303339044) (lf 50157211) (lf 50157211)) (node (lf 28627557) (lf 8319474624155668) (lf 28627557) (lf 28627557)) (lf 202053)) (node (node (lf 8033879178167428) (lf 14589757528094) (lf 8033879178167428) (lf 8033879178167428)) (node (lf 5911824443228325896) (lf 7327988395808776) (lf 5911824443228325896) (lf 5911824443228325896)) (node (lf 8742248285573288) (lf 13078728564772) (lf 8742248285573288) (lf 8742248285573288)) (lf 215423))) (node (node (node (lf 9291426234108932) (lf 30115151939) (lf 9291426234108932) (lf 9291426234108932)) (node (lf 5408123594653059084) (lf 26893914158) (lf 5408123594653059084) (lf 5408123594653059084)) (node (lf 6128983214411523140) (lf 6626088192068620) (lf 6128983214411523140) (lf 6128983214411523140)) (node (lf 64342741) (lf 31972683824) (lf 64342741) (lf 64342741))) (node (node (lf 27959302280) (lf 25809688600) (lf 27959302280) (lf 27959302280)) (node (lf 16020005) (lf 16521157978188) (lf 16020005) (lf 16020005)) (node (lf 113363) (lf 21513662484) (lf 113363) (lf 113363)) (lf 211225)) (node (node (lf 79499) (lf 14183076237340) (lf 79499) (lf 79499)) (node (lf 16539167) (lf 29974097958) (lf 16539167) (lf 16539167)) (node (lf 64342725) (lf 22858981418) (lf 64342725) (lf 64342725)) (lf 215375)) (node (node (lf 15828072088710) (lf 7893141671663656) (lf 15828072088710) (lf 15828072088710)) (node (lf 104011) (lf 8174062599686152) (lf 104011) (lf 104011)) (node (lf 6561189211801688108) (lf 16377276035108) (lf 6561189211801688108) (lf 6561189211801688108)) (lf 51141660)))) (node (node (node (node (lf 99973) (lf 14594742986782) (lf 99973) (lf 99973)) (node (lf 7663276553) (lf 8458015774642216) (lf 7663276553) (lf 7663276553)) (node (lf 11759150178276422) (lf 6626912288924680) (lf 11759150178276422) (lf 11759150178276422)) (node (lf 16524813913294) (lf 15965226037286) (lf 16524813913294) (lf 16524813913294))) (node (node (lf 53287563) (lf 17072537792608) (lf 53287563) (lf 53287563)) (node (lf 14911036967) (lf 15418980352054) (lf 14911036967) (lf 14911036967)) (node (lf 111255) (lf 6626912825795596) (lf 111255) (lf 111255)) (node (lf 17144231350488) (lf 12943168139314) (lf 17144231350488) (lf 17144231350488))) (node (node (lf 8139287) (lf 25811237916) (lf 8139287) (lf 8139287)) (node (lf 5588619561984091158) (lf 11288806443020) (lf 5588619561984091158) (lf 5588619561984091158)) (node (lf 114335) (lf 6907839122527252) (lf 114335) (lf 114335)) (lf 208165)) (node (node (lf 7824008685366414) (lf 6063278089326622) (lf 7824008685366414) (lf 7824008685366414)) (node (lf 5840188786643076100) (lf 28369254448) (lf 5840188786643076100) (lf 5840188786643076100)) (node (lf 16270021193) (lf 13494292351036) (lf 16270021193) (lf 16270021193)) (lf 213345))) (node (node (node (lf 18094597) (lf 26222876716) (lf 18094597) (lf 18094597)) (node (lf 5372023466279846922) (lf 7471616935095340) (lf 5372023466279846922) (lf 5372023466279846922)) (node (lf 13040393805) (lf 5991120222297100) (lf 13040393805) (lf 13040393805)) (node (lf 15195230801) (lf 16790399770666) (lf 15195230801) (lf 15195230801))) (node (node (lf 45423243) (lf 10878098357272) (lf 45423243) (lf 45423243)) (node (lf 5444222897720151054) (lf 16519568351304) (lf 5444222897720151054) (lf 5444222897720151054)) (node (lf 25473609) (lf 8316999649232908) (lf 25473609) (lf 25473609)) (node (lf 63087) (lf 16380497262648) (lf 63087) (lf 63087))) (node (node (lf 7656974857) (lf 14591636559900) (lf 7656974857) (lf 7656974857)) (node (lf 7664849433) (lf 29967802382) (lf 7664849433) (lf 7664849433)) (node (lf 117411) (lf 15962810118164) (lf 117411) (lf 117411)) (lf 202035)) (node (node (lf 84643) (lf 7471615056047134) (lf 84643) (lf 84643)) (node (lf 54365831) (lf 31730751544) (lf 54365831) (lf 54365831)) (node (lf 32407669449) (lf 6274522567693348) (lf 32407669449) (lf 32407669449)) (lf 209263))) (node (node (node (lf 10228231) (lf 15419383005238) (lf 10228231) (lf 10228231)) (node (lf 14645746219) (lf 17065547175980) (lf 14645746219) (lf 14645746219)) (node (lf 32405562057) (lf 13490529011724) (lf 32405562057) (lf 32405562057)) (node (lf 32408981712) (lf 23905461296) (lf 32408981712) (lf 32408981712))) (node (node (lf 42278537) (lf 8456089481795608) (lf 42278537) (lf 42278537)) (node (lf 63794867) (lf 17074692878448) (lf 63794867) (lf 63794867)) (node (lf 8741146621743256) (lf 12938336301070) (lf 8741146621743256) (lf 8741146621743256)) (node (lf 220075) (lf 8319479992864828) (lf 220075) (lf 220075))) (node (node (lf 14864921996424) (lf 14592978742300) (lf 14864921996424) (lf 14864921996424)) (node (lf 25550738586) (lf 29973573668) (lf 25550738586) (lf 25550738586)) (node (lf 30726757) (lf 11704364717092) (lf 30726757) (lf 30726757)) (lf 213321)) (node (node (lf 7394316839) (lf 7895889108576286) (lf 7394316839) (lf 7394316839)) (node (lf 31327621829) (lf 6624850704607240) (lf 31327621829) (lf 31327621829)) (node (lf 28628523) (lf 16239836553252) (lf 28628523) (lf 28628523)) (lf 11841667356696))) (node (node (node (lf 40178311) (lf 33337213048) (lf 40178311) (lf 40178311)) (node (lf 25412589197) (lf 30115151918) (lf 25412589197) (lf 25412589197)) (node (lf 32941386389) (lf 6626363069977612) (lf 32941386389) (lf 32941386389)) (node (lf 60983) (lf 14318905096240) (lf 60983) (lf 60983))) (node (node (lf 47001235) (lf 16518484123672) (lf 47001235) (lf 47001235)) (node (lf 30700069) (lf 17074673999948) (lf 30700069) (lf 30700069)) (node (lf 108235) (lf 15964432289812) (lf 108235) (lf 108235)) (lf 218393)) (node (node (lf 9998687764228108) (lf 17069305270300) (lf 9998687764228108) (lf 9998687764228108)) (node (lf 50163359) (lf 14523744937002) (lf 50163359) (lf 50163359)) (node (lf 29151847) (lf 15965777612842) (lf 29151847) (lf 29151847)) (lf 201041)) (node (node (lf 6587436581) (lf 13766462823464) (lf 6587436581) (lf 6587436581)) (node (lf 16108059722890) (lf 7329775102217224) (lf 16108059722890) (lf 16108059722890)) (node (lf 32408721069) (lf 7331290688813092) (lf 32408721069) (lf 32408721069)) (lf 26894700572)))) (node (node (node (node (lf 75403) (lf 11842341328936) (lf 75403) (lf 75403)) (node (lf 22726658697) (lf 8458840408369192) (lf 22726658697) (lf 22726658697)) (node (lf 11759150042745870) (lf 15961199505416) (lf 11759150042745870) (lf 11759150042745870)) (node (lf 123505) (lf 8316453383075878) (lf 123505) (lf 123505))) (node (node (lf 44906123) (lf 11840162641944) (lf 44906123) (lf 44906123)) (node (lf 8468059687) (lf 16517131442230) (lf 8468059687) (lf 8468059687)) (node (lf 114375) (lf 13487825776652) (lf 114375) (lf 114375)) (node (lf 33484820696) (lf 8316454993688626) (lf 33484820696) (lf 33484820696))) (node (node (lf 40185491) (lf 15414394371100) (lf 40185491) (lf 40185491)) (node (lf 24608853655) (lf 15347297047564) (lf 24608853655) (lf 24608853655)) (node (lf 7931769028452512) (lf 12939141603348) (lf 7931769028452512) (lf 7931769028452512)) (lf 207143)) (node (node (lf 50676383) (lf 11840968480798) (lf 50676383) (lf 50676383)) (node (lf 28641168005) (lf 29985120304) (lf 28641168005) (lf 28641168005)) (node (lf 6489413298765219880) (lf 16380510395452) (lf 6489413298765219880) (lf 6489413298765219880)) (lf 207203))) (node (node (node (lf 37032581) (lf 51216430) (lf 37032581) (lf 37032581)) (node (lf 61692587) (lf 13769710276652) (lf 61692587) (lf 61692587)) (node (lf 15192072783) (lf 5780426305054732) (lf 15192072783) (lf 15192072783)) (node (lf 15195218481) (lf 12942094397482) (lf 15195218481) (lf 15195218481))) (node (node (lf 10615537167) (lf 8736602387921944) (lf 10615537167) (lf 10615537167)) (node (lf 15179471401) (lf 30115151948) (lf 15179471401) (lf 15179471401)) (node (lf 23368217) (lf 6624851509913614) (lf 23368217) (lf 23368217)) (node (lf 56895) (lf 16386402865208) (lf 56895) (lf 56895))) (node (node (lf 9857679021583368) (lf 24441805852) (lf 9857679021583368) (lf 9857679021583368)) (node (lf 31748633) (lf 29972572180) (lf 31748633) (lf 31748633)) (node (lf 118435) (lf 6909076073117716) (lf 118435) (lf 118435)) (lf 220469)) (node (node (lf 11817509) (lf 13769706606622) (lf 11817509) (lf 11817509)) (node (lf 10890808901) (lf 16385215355964) (lf 10890808901) (lf 10890808901)) (node (lf 33483510473) (lf 7330053738222628) (lf 33483510473) (lf 33483510473)) (lf 214393))) (node (node (node (lf 43848327) (lf 50415180) (lf 43848327) (lf 43848327)) (node (lf 14642600485) (lf 8458840945240108) (lf 14642600485) (lf 14642600485)) (node (lf 16522794081480) (lf 6274107029604364) (lf 16522794081480) (lf 16522794081480)) (node (lf 64349875) (lf 15966836646960) (lf 64349875) (lf 64349875))) (node (node (lf 54860425) (lf 15413589072920) (lf 54860425) (lf 54860425)) (node (lf 14968341) (lf 7895894745720904) (lf 14968341) (lf 14968341)) (node (lf 42571) (lf 8175712672446478) (lf 42571) (lf 42571)) (node (lf 208137) (lf 8601367288536124) (lf 208137) (lf 208137))) (node (node (lf 7616019) (lf 26893914140) (lf 7616019) (lf 7616019)) (node (lf 16013853) (lf 15349987703844) (lf 16013853) (lf 16013853)) (node (lf 26511909) (lf 12941315307556) (lf 26511909) (lf 26511909)) (lf 211277)) (node (node (lf 5299825134215644166) (lf 8741138678726686) (lf 5299825134215644166) (lf 5299825134215644166)) (node (lf 31327621769) (lf 12940772145160) (lf 31327621769) (lf 31327621769)) (node (lf 62248619) (lf 6626916047021092) (lf 62248619) (lf 62248619)) (lf 25812611096))) (node (node (node (lf 44380809) (lf 17069324955720) (lf 44380809) (lf 44380809)) (node (lf 31855037069) (lf 32241653806) (lf 31855037069) (lf 31855037069)) (node (lf 8600134121530516) (lf 8315212942824460) (lf 8600134121530516) (lf 8600134121530516)) (node (lf 64874167) (lf 16792815695920) (lf 64874167) (lf 64874167))) (node (node (lf 11416121877) (lf 16513104910360) (lf 11416121877) (lf 11416121877)) (node (lf 30702101) (lf 8459670142369870) (lf 30702101) (lf 30702101)) (node (lf 113245) (lf 11289871009812) (lf 113245) (lf 113245)) (lf 215325)) (node (node (lf 9998691925764108) (lf 32241653788) (lf 9998691925764108) (lf 9998691925764108)) (node (lf 25953925280) (lf 15349989276714) (lf 25953925280) (lf 25953925280)) (node (lf 27037223) (lf 41971760) (lf 27037223) (lf 27037223)) (lf 217429)) (node (node (lf 7663276583) (lf 16515252378664) (lf 7663276583) (lf 7663276583)) (node (lf 14651005453) (lf 6696731277808648) (lf 14651005453) (lf 14651005453)) (node (lf 63298221) (lf 8597928093448228) (lf 63298221) (lf 63298221)) (lf 28496930844))))) (node (node (node (node (node (lf 5637) (lf 33337176092) (lf 5637) (lf 5637)) (node (lf 14103629321) (lf 25813882920) (lf 14103629321) (lf 14103629321)) (node (lf 5984586550283113484) (lf 18268315656) (lf 5984586550283113484) (lf 5984586550283113484)) (node (lf 29679151) (lf 11704603792422) (lf 29679151) (lf 29679151))) (node (node (lf 71179) (lf 14596229081166) (lf 71179) (lf 71179)) (node (lf 16243074880652) (lf 16522768597038) (lf 16243074880652) (lf 16243074880652)) (node (lf 36375) (lf 13075507339276) (lf 36375) (lf 36375)) (node (lf 31779433) (lf 16245742149680) (lf 31779433) (lf 31779433))) (node (node (lf 20440228996) (lf 8740313239693336) (lf 20440228996) (lf 20440228996)) (node (lf 10844766130423828) (lf 8742247048732768) (lf 10844766130423828) (lf 10844766130423828)) (node (lf 24422941) (lf 8596276678510612) (lf 24422941) (lf 24422941)) (lf 213279)) (node (node (lf 19662099983374) (lf 17070110579740) (lf 19662099983374) (lf 19662099983374)) (node (lf 101059) (lf 16247771682858) (lf 101059) (lf 101059)) (node (lf 64872167) (lf 31717382192) (lf 64872167) (lf 64872167)) (lf 221527))) (node (node (node (lf 6836920372497540) (lf 16515265781800) (lf 6836920372497540) (lf 6836920372497540)) (node (lf 31182900388) (lf 14591636560940) (lf 31182900388) (lf 31182900388)) (node (lf 8389164252632262) (lf 8386818101245960) (lf 8389164252632262) (lf 8389164252632262)) (node (lf 29679209) (lf 12942094393386) (lf 29679209) (lf 29679209))) (node (node (lf 10342373899) (lf 15413589063704) (lf 10342373899) (lf 10342373899)) (node (lf 14910510607) (lf 8459666921144374) (lf 14910510607) (lf 14910510607)) (node (lf 126615) (lf 6909074999375884) (lf 126615) (lf 126615)) (node (lf 64338621) (lf 8389847395389490) (lf 64338621) (lf 64338621))) (node (node (lf 48049811) (lf 22568521756) (lf 48049811) (lf 48049811)) (node (lf 16930540709030) (lf 14525079255052) (lf 16930540709030) (lf 16930540709030)) (node (lf 54885) (lf 16375128547348) (lf 54885) (lf 54885)) (lf 219437)) (node (node (lf 30249665177) (lf 8456090287101982) (lf 30249665177) (lf 30249665177)) (node (lf 15696546595972) (lf 14525357653042) (lf 15696546595972) (lf 15696546595972)) (node (lf 33483510503) (lf 16795511613520) (lf 33483510503) (lf 33483510503)) (lf 209257))) (node (node (node (lf 43326085) (lf 32263430190) (lf 43326085) (lf 43326085)) (node (lf 8200149547) (lf 16518489366572) (lf 8200149547) (lf 8200149547)) (node (lf 11829656495364168) (lf 6624851241478156) (lf 11829656495364168) (lf 11829656495364168)) (node (lf 32409246441) (lf 8316453919946794) (lf 32409246441) (lf 32409246441))) (node (node (lf 41754247) (lf 8455814603886616) (lf 41754247) (lf 41754247)) (node (lf 20905766181928) (lf 16520373657678) (lf 20905766181928) (lf 20905766181928)) (node (lf 56994457) (lf 16376747580430) (lf 56994457) (lf 56994457)) (node (lf 31777377) (lf 8176268602279996) (lf 31777377) (lf 31777377))) (node (node (lf 21649238665) (lf 30089960476) (lf 21649238665) (lf 21649238665)) (node (lf 49637019) (lf 28364587050) (lf 49637019) (lf 49637019)) (node (lf 124579) (lf 7331425980283924) (lf 124579) (lf 124579)) (lf 222127)) (node (node (lf 30781297317) (lf 16518485696542) (lf 30781297317) (lf 30781297317)) (node (lf 14112033289) (lf 9638992943112) (lf 14112033289) (lf 14112033289)) (node (lf 8742248285587624) (lf 12254091698212) (lf 8742248285587624) (lf 8742248285587624)) (lf 213919))) (node (node (node (lf 70153) (lf 28505374804) (lf 70153) (lf 70153)) (node (lf 14645746213) (lf 25817541678) (lf 14645746213) (lf 14645746213)) (node (lf 108179) (lf 8174063136557068) (lf 108179) (lf 108179)) (node (lf 64349909) (lf 27938287664) (lf 64349909) (lf 64349909))) (node (node (lf 27954583688) (lf 8456776676568088) (lf 27954583688) (lf 27954583688)) (node (lf 13388309) (lf 8742243827507272) (lf 13388309) (lf 13388309)) (node (lf 63003) (lf 11703824700436) (lf 63003) (lf 63003)) (node (lf 208141) (lf 8390126299830352) (lf 208141) (lf 208141))) (node (node (lf 41760395) (lf 32262643740) (lf 41760395) (lf 41760395)) (node (lf 8470158879) (lf 16795915315236) (lf 8470158879) (lf 8470158879)) (node (lf 64346853) (lf 22322114598) (lf 64346853) (lf 64346853)) (lf 221517)) (node (node (lf 31052353159) (lf 11842318522408) (lf 31052353159) (lf 31052353159)) (node (lf 8177644761352328) (lf 11288262494216) (lf 8177644761352328) (lf 8177644761352328)) (node (lf 121453) (lf 12941289091108) (lf 121453) (lf 121453)) (lf 17068642594840)))) (node (node (node (node (lf 71301) (lf 13770109259806) (lf 71301) (lf 71301)) (node (lf 7661177353) (lf 16518488317992) (lf 7661177353) (lf 7661177353)) (node (lf 10892381711) (lf 14311925768200) (lf 10892381711) (lf 10892381711)) (node (lf 32409245391) (lf 15965226033190) (lf 32409245391) (lf 32409245391))) (node (node (lf 37558923) (lf 15421668114516) (lf 37558923) (lf 37558923)) (node (lf 6589011471) (lf 25817552950) (lf 6589011471) (lf 6589011471)) (node (lf 114393) (lf 16236615327756) (lf 114393) (lf 114393)) (node (lf 6777679273082794040) (lf 16386402865200) (lf 6777679273082794040) (lf 6777679273082794040))) (node (node (lf 28493292676) (lf 11566088993820) (lf 28493292676) (lf 28493292676)) (node (lf 8470160935) (lf 29966233608) (lf 8470160935) (lf 8470160935)) (node (lf 113365) (lf 11702187873300) (lf 113365) (lf 113365)) (lf 198949)) (node (node (lf 7821947101064334) (lf 16522768597020) (lf 7821947101064334) (lf 7821947101064334)) (node (lf 11428729413) (lf 55341104) (lf 11428729413) (lf 11428729413)) (node (lf 60657319) (lf 25274906680) (lf 60657319) (lf 60657319)) (lf 221531))) (node (node (node (lf 9703941) (lf 12530072972332) (lf 9703941) (lf 9703941)) (node (lf 87595) (lf 13218612276268) (lf 87595) (lf 87595)) (node (lf 8389164117101710) (lf 8177086256685064) (lf 8389164117101710) (lf 8389164117101710)) (node (lf 29679153) (lf 15965762904106) (lf 29679153) (lf 29679153))) (node (node (lf 9434640309031940) (lf 6414433812757528) (lf 9434640309031940) (lf 9434640309031940)) (node (lf 5444222897855681574) (lf 14183106124872) (lf 5444222897855681574) (lf 5444222897855681574)) (node (lf 23374409) (lf 8386818638116876) (lf 23374409) (lf 23374409)) (node (lf 64075964) (lf 13494268229688) (lf 64075964) (lf 64075964))) (node (node (lf 6414433838244998) (lf 12530044393500) (lf 6414433838244998) (lf 6414433838244998)) (node (lf 14970409) (lf 16246153205772) (lf 14970409) (lf 14970409)) (node (lf 120549) (lf 8315763772384276) (lf 120549) (lf 120549)) (lf 201009)) (node (node (lf 20003) (lf 13218608606238) (lf 20003) (lf 20003)) (node (lf 54366919) (lf 28369254456) (lf 54366919) (lf 54366919)) (node (lf 33481412265) (lf 6626091413294116) (lf 33481412265) (lf 33481412265)) (lf 207213))) (node (node (node (lf 51726981) (lf 26220206134) (lf 51726981) (lf 51726981)) (node (lf 6051088909) (lf 8739491290320940) (lf 6051088909) (lf 6051088909)) (node (lf 32405562063) (lf 11703822603276) (lf 32405562063) (lf 32405562063)) (node (lf 32408983784) (lf 8176266186360874) (lf 32408983784) (lf 32408983784))) (node (node (lf 37558921) (lf 11840171038744) (lf 37558921) (lf 37558921)) (node (lf 30174771) (lf 17070934782036) (lf 30174771) (lf 30174771)) (node (lf 65385161) (lf 6626088460504078) (lf 65385161) (lf 65385161)) (node (lf 207763) (lf 8317830725410876) (lf 207763) (lf 207763))) (node (node (lf 7610840062175368) (lf 13768341875740) (lf 7610840062175368) (lf 7610840062175368)) (node (lf 47011483) (lf 28362956836) (lf 47011483) (lf 47011483)) (node (lf 30724709) (lf 8389843368857620) (lf 30724709) (lf 30724709)) (lf 206149)) (node (node (lf 15690632610948) (lf 16513910216734) (lf 15690632610948) (lf 15690632610948)) (node (lf 5912387943877872648) (lf 6624438387743752) (lf 5912387943877872648) (lf 5912387943877872648)) (node (lf 8742248285049000) (lf 13491046998052) (lf 8742248285049000) (lf 8742248285049000)) (lf 217471))) (node (node (node (lf 9293627404848132) (lf 30115987552) (lf 9293627404848132) (lf 9293627404848132)) (node (lf 25412589221) (lf 50370606) (lf 25412589221) (lf 25412589221)) (node (lf 6128138514200037396) (lf 11701114131468) (lf 6128138514200037396) (lf 6128138514200037396)) (node (lf 17075377129684) (lf 32779563056) (lf 17075377129684) (lf 17075377129684))) (node (node (lf 75283) (lf 14182021897240) (lf 75283) (lf 75283)) (node (lf 16019989) (lf 17070915889228) (lf 16019989) (lf 16019989)) (node (lf 113355) (lf 12940775290900) (lf 113355) (lf 113355)) (lf 213273)) (node (node (lf 8194897429) (lf 14595394670620) (lf 8194897429) (lf 8194897429)) (node (lf 50691767) (lf 15349988228134) (lf 50691767) (lf 50691767)) (node (lf 64342693) (lf 22858985514) (lf 64342693) (lf 64342693)) (lf 216399)) (node (node (lf 8104935117636742) (lf 8456091629279272) (lf 8104935117636742) (lf 8104935117636742)) (node (lf 20748875) (lf 11425699351560) (lf 20748875) (lf 20748875)) (node (lf 12814822679287852) (lf 16789594468388) (lf 12814822679287852) (lf 12814822679287852)) (lf 26220194844)))) (node (node (node (node (lf 71303) (lf 15419376713758) (lf 71303) (lf 71303)) (node (lf 14107828777) (lf 15415736571944) (lf 14107828777) (lf 14107828777)) (node (lf 11757088458443790) (lf 7330599735944200) (lf 11757088458443790) (lf 11757088458443790)) (node (lf 32275027150) (lf 6909078489036838) (lf 32275027150) (lf 32275027150))) (node (node (lf 40705675) (lf 17072546181216) (lf 40705675) (lf 40705675)) (node (lf 8468585999) (lf 16518491988022) (lf 8468585999) (lf 8468585999)) (node (lf 108231) (lf 8315762698642444) (lf 108231) (lf 108231)) (node (lf 33484826856) (lf 16241715605554) (lf 33484826856) (lf 33484826856))) (node (node (lf 14430743) (lf 13765120637980) (lf 14430743) (lf 14430743)) (node (lf 5588619561984085014) (lf 14521858017292) (lf 5588619561984085014) (lf 5588619561984085014)) (node (lf 115297) (lf 8315214016566292) (lf 115297) (lf 115297)) (lf 197927)) (node (node (lf 42286745) (lf 13216729550878) (lf 42286745) (lf 42286745)) (node (lf 5840189336398889988) (lf 29979867184) (lf 5840189336398889988) (lf 5840189336398889988)) (node (lf 16270021161) (lf 14318926078012) (lf 16270021161) (lf 16270021161)) (lf 215393))) (node (node (node (lf 9710085) (lf 15419380383788) (lf 9710085) (lf 9710085)) (node (lf 10492233063875594) (lf 7893829403307052) (lf 10492233063875594) (lf 10492233063875594)) (node (lf 15187877453) (lf 9776970865676) (lf 15187877453) (lf 15187877453)) (node (lf 15195230769) (lf 6626916852327466) (lf 15195230769) (lf 15195230769))) (node (node (lf 45423237) (lf 7469964983286808) (lf 45423237) (lf 45423237)) (node (lf 6589012521) (lf 17069324169288) (lf 6589012521) (lf 6589012521)) (node (lf 31769177) (lf 8177086793555980) (lf 31769177) (lf 31769177)) (node (lf 63039) (lf 16792815695928) (lf 63039) (lf 63039))) (node (node (lf 9855475836790792) (lf 15416273426460) (lf 9855475836790792) (lf 9855475836790792)) (node (lf 16255315481) (lf 15349981936654) (lf 16255315481) (lf 16255315481)) (node (lf 120551) (lf 16237689073684) (lf 120551) (lf 120551)) (lf 211253)) (node (node (lf 85667) (lf 7893827524258846) (lf 85667) (lf 85667)) (node (lf 60657287) (lf 31733897272) (lf 60657287) (lf 60657287)) (node (lf 32407669417) (lf 11704337454116) (lf 32407669417) (lf 32407669417)) (lf 218023))) (node (node (node (lf 10231303) (lf 17068650459190) (lf 10231303) (lf 10231303)) (node (lf 14641550861) (lf 8458428628376620) (lf 14641550861) (lf 14641550861)) (node (lf 59089609) (lf 16239308101644) (lf 59089609) (lf 59089609)) (node (lf 32408457424) (lf 12943168136240) (lf 32408457424) (lf 32408457424))) (node (node (lf 54861449) (lf 8737564460603416) (lf 54861449) (lf 54861449)) (node (lf 16654588003474) (lf 14183076239432) (lf 16654588003474) (lf 16654588003474)) (node (lf 47691) (lf 6697969033705486) (lf 47691) (lf 47691)) (node (lf 222127) (lf 8389848737566780) (lf 222127) (lf 222127))) (node (node (lf 14864921995400) (lf 15417615608860) (lf 14864921995400) (lf 14864921995400)) (node (lf 25279681690) (lf 14525085546532) (lf 25279681690) (lf 25279681690)) (node (lf 28625477) (lf 22053675044) (lf 28625477) (lf 28625477)) (lf 214345)) (node (node (lf 7394315783) (lf 8458839066191902) (lf 7394315783) (lf 7394315783)) (node (lf 28104297097) (lf 7328538151626760) (lf 28104297097) (lf 28104297097)) (node (lf 29152811) (lf 16377276031012) (lf 29152811) (lf 29152811)) (lf 13423423281176))) (node (node (node (lf 44372615) (lf 26894702664) (lf 44372615) (lf 44372615)) (node (lf 31855040141) (lf 32262643758) (lf 31855040141) (lf 31855040141)) (node (lf 32939281045) (lf 6696731814679564) (lf 32939281045) (lf 32939281045)) (node (lf 65400563) (lf 15968178829360) (lf 65400563) (lf 65400563))) (node (node (lf 7400970914441363) (lf 17068239941656) (lf 7400970914441363) (lf 7400970914441363)) (node (lf 30700053) (lf 7895895551027278) (lf 30700053) (lf 30700053)) (node (lf 108187) (lf 16239310198804) (lf 108187) (lf 108187)) (lf 220441)) (node (node (lf 9998691925767188) (lf 27669338140) (lf 9998691925767188) (lf 9998691925767188)) (node (lf 25819966622) (lf 28364533802) (lf 25819966622) (lf 25819966622)) (node (lf 27577895) (lf 16240655521834) (lf 27577895) (lf 27577895)) (lf 211285)) (node (node (lf 7661178405) (lf 22568524840) (lf 7661178405) (lf 7661178405)) (node (lf 10354461197) (lf 8174200038640648) (lf 10354461197) (lf 10354461197)) (node (lf 62248621) (lf 8175715625236516) (lf 62248621) (lf 62248621)) (lf 51157020)))) (node (node (node (node (lf 83595) (lf 13423427475496) (lf 83595) (lf 83595)) (node (lf 31317118629) (lf 8459665042096168) (lf 31317118629) (lf 31317118629)) (node (lf 32132931275) (lf 6909074462504968) (lf 32132931275) (lf 32132931275)) (node (lf 15195757161) (lf 8386822127777830) (lf 15195757161) (lf 15195757161))) (node (node (lf 53302923) (lf 20413167640) (lf 53302923) (lf 53302923)) (node (lf 6319525391) (lf 8458429970553910) (lf 6319525391) (lf 6319525391)) (node (lf 126687) (lf 14312462643212) (lf 126687) (lf 126687)) (node (lf 33484296408) (lf 8386823738390578) (lf 33484296408) (lf 33484296408))) (node (node (lf 41759383) (lf 16513910193180) (lf 41759383) (lf 41759383)) (node (lf 33199842983) (lf 28356665356) (lf 33199842983) (lf 33199842983)) (node (lf 15491736383648) (lf 13488899514388) (lf 15491736383648) (lf 15491736383648)) (lf 208167)) (node (node (lf 59064991) (lf 6415396690745374) (lf 59064991) (lf 59064991)) (node (lf 15696547384002) (lf 31197024304) (lf 15696547384002) (lf 15696547384002)) (node (lf 6489131342348980264) (lf 16380778830910) (lf 6489131342348980264) (lf 6489131342348980264)) (lf 199017))) (node (node (node (lf 39129733) (lf 26894700590) (lf 39129733) (lf 39129733)) (node (lf 61691531) (lf 25814931500) (lf 61691531) (lf 61691531)) (node (lf 13040392777) (lf 5991532539160588) (lf 13040392777) (lf 13040392777)) (node (lf 29676113) (lf 16240641863722) (lf 29676113) (lf 29676113))) (node (node (lf 9502945590383622) (lf 6063277284020248) (lf 9502945590383622) (lf 9502945590383622)) (node (lf 20897309677608) (lf 32262643788) (lf 20897309677608) (lf 20897309677608)) (node (lf 31765017) (lf 11703823127566) (lf 31765017) (lf 31765017)) (node (lf 26267245665342) (lf 16386939738168) (lf 26267245665342) (lf 26267245665342))) (node (node (lf 9857679021582344) (lf 50355228) (lf 9857679021582344) (lf 9857679021582344)) (node (lf 16255308313) (lf 14522665423892) (lf 16255308313) (lf 16255308313)) (node (lf 124651) (lf 8175713477752852) (lf 124651) (lf 124651)) (lf 210231)) (node (node (lf 11815429) (lf 25811261470) (lf 11815429) (lf 11815429)) (node (lf 14112034373) (lf 16247776925758) (lf 14112034373) (lf 14112034373)) (node (lf 33483510441) (lf 8174478674646052) (lf 33483510441) (lf 33483510441)) (lf 215971))) (node (node (node (lf 43851399) (lf 51216460) (lf 43851399) (lf 43851399)) (node (lf 8200149517) (lf 8740315924047916) (lf 8200149517) (lf 8200149517)) (node (lf 43603) (lf 11288799365132) (lf 43603) (lf 43603)) (node (lf 16937804211378) (lf 16241715602480) (lf 16937804211378) (lf 16937804211378))) (node (node (lf 54870669) (lf 16513104895000) (lf 54870669) (lf 54870669)) (node (lf 30700083) (lf 8458844703336520) (lf 30700083) (lf 30700083)) (node (lf 63059) (lf 8316450161850382) (lf 63059) (lf 63059)) (node (lf 198925) (lf 8389849811308612) (lf 198925) (lf 198925))) (node (node (lf 7616011) (lf 50370588) (lf 7616011) (lf 7616011)) (node (lf 99005) (lf 15352403632164) (lf 99005) (lf 99005)) (node (lf 62247653) (lf 16239850215460) (lf 62247653) (lf 62247653)) (lf 212301)) (node (node (lf 5299825683971458054) (lf 8742238190362654) (lf 5299825683971458054) (lf 5299825683971458054)) (node (lf 31329718921) (lf 14315161690120) (lf 31329718921) (lf 31329718921)) (node (lf 62772939) (lf 6908391025828900) (lf 62772939) (lf 62772939)) (lf 26222866456))) (node (node (node (lf 52769417) (lf 27700010060) (lf 52769417) (lf 52769417)) (node (lf 31859235469) (lf 14596199980078) (lf 31859235469) (lf 31859235469)) (node (lf 8600133718083732) (lf 8596687921632268) (lf 8600133718083732) (lf 8600133718083732)) (node (lf 64868023) (lf 14319978842160) (lf 64868023) (lf 64868023))) (node (node (lf 22295061) (lf 7473263518194712) (lf 22295061) (lf 22295061)) (node (lf 30689813) (lf 8741145121177678) (lf 30689813) (lf 30689813)) (node (lf 25475669) (lf 6274108103346196) (lf 25475669) (lf 25475669)) (lf 217373)) (node (node (lf 81439) (lf 33317492764) (lf 81439) (lf 81439)) (node (lf 50691232) (lf 14526160865322) (lf 50691232) (lf 50691232)) (node (lf 62771943) (lf 25274906672) (lf 62771943) (lf 62771943)) (lf 218453)) (node (node (lf 6587436553) (lf 13218611227688) (lf 6587436553) (lf 6587436553)) (node (lf 14649952781) (lf 6907837511914504) (lf 14649952781) (lf 14649952781)) (node (lf 62245549) (lf 7331840444631076) (lf 62245549) (lf 62245549)) (lf 28505319452))))) (node (node (node (node (node (lf 5639) (lf 26213899294) (lf 5639) (lf 5639)) (node (lf 7663276581) (lf 14182026091560) (lf 7663276581) (lf 7663276581)) (node (lf 5984586549879670796) (lf 12937530990600) (lf 5984586549879670796) (lf 5984586549879670796)) (node (lf 15195741743) (lf 6626366559638566) (lf 15195741743) (lf 15195741743))) (node (node (lf 3938827) (lf 15420862808142) (lf 3938827) (lf 3938827)) (node (lf 16243074877580) (lf 17072526508078) (lf 16243074877580) (lf 16243074877580)) (node (lf 60951) (lf 13487825772556) (lf 60951) (lf 60951)) (node (lf 31779385) (lf 16383181627440) (lf 31779385) (lf 31779385))) (node (node (lf 14588969297028) (lf 8459662894612504) (lf 14588969297028) (lf 14588969297028)) (node (lf 93751) (lf 15346490689544) (lf 93751) (lf 93751)) (node (lf 24418845) (lf 11427312061460) (lf 24418845) (lf 24418845)) (lf 215327)) (node (node (lf 10066995192540174) (lf 15421642156060) (lf 10066995192540174) (lf 10066995192540174)) (node (lf 102083) (lf 16385210637354) (lf 102083) (lf 102083)) (node (lf 62770887) (lf 32791128112) (lf 62770887) (lf 62770887)) (lf 210267))) (node (node (node (lf 68101) (lf 16515252389416) (lf 68101) (lf 68101)) (node (lf 15965644998792) (lf 15416273427500) (lf 15965644998792) (lf 15965644998792)) (node (lf 7825252091006094) (lf 7331424369671176) (lf 7825252091006094) (lf 7825252091006094)) (node (lf 15195755089) (lf 13079533871146) (lf 15195755089) (lf 15195755089))) (node (node (lf 10346568197) (lf 16513104885784) (lf 10346568197) (lf 10346568197)) (node (lf 14914706983) (lf 8741141899952182) (lf 14914706983) (lf 14914706983)) (node (lf 8670640303869078) (lf 7331287467587596) (lf 8670640303869078) (lf 8670640303869078)) (node (lf 62241469) (lf 8390122273298482) (lf 62241469) (lf 62241469))) (node (node (lf 41758343) (lf 14591099686940) (lf 41758343) (lf 41758343)) (node (lf 16930540709014) (lf 15349712975884) (lf 16930540709014) (lf 16930540709014)) (node (lf 54887) (lf 16787446980628) (lf 54887) (lf 54887)) (lf 210223)) (node (node (lf 59081377) (lf 8737565265909790) (lf 59081377) (lf 59081377)) (node (lf 101959) (lf 16246163167282) (lf 101959) (lf 101959)) (node (lf 32407670473) (lf 5992772710976548) (lf 32407670473) (lf 32407670473)) (lf 199021))) (node (node (node (lf 51714693) (lf 33337176110) (lf 51714693) (lf 51714693)) (node (lf 6588487181) (lf 17068245184556) (lf 6588487181) (lf 6588487181)) (node (lf 30253883081) (lf 6906326220285964) (lf 30253883081) (lf 30253883081)) (node (lf 32409246417) (lf 8386822664648746) (lf 32409246417) (lf 32409246417))) (node (node (lf 54337159) (lf 6415395885439000) (lf 54337159) (lf 54337159)) (node (lf 20905766180904) (lf 17070129475662) (lf 20905766180904) (lf 20905766180904)) (node (lf 59093705) (lf 5992632319232014) (lf 59093705) (lf 59093705)) (node (lf 199555) (lf 8317006091683900) (lf 199555) (lf 199555))) (node (node (lf 29167530645) (lf 32241638428) (lf 29167530645) (lf 29167530645)) (node (lf 49632923) (lf 15346766466084) (lf 49632923) (lf 49632923)) (node (lf 100003) (lf 7331838297147412) (lf 100003) (lf 100003)) (lf 198981)) (node (node (lf 11842341913732) (lf 17068241514526) (lf 11842341913732) (lf 11842341913732)) (node (lf 14114132489) (lf 9638995040264) (lf 14114132489) (lf 14114132489)) (node (lf 8460291869348008) (lf 22026412068) (lf 8460291869348008) (lf 8460291869348008)) (lf 210303))) (node (node (node (lf 9804452357) (lf 30115151907) (lf 9804452357) (lf 9804452357)) (node (lf 14641547789) (lf 14592978742318) (lf 14641547789) (lf 14641547789)) (node (lf 109141) (lf 8314800625960972) (lf 109141) (lf 109141)) (node (lf 65399525) (lf 31165804592) (lf 65399525) (lf 65399525))) (node (node (lf 27959303308) (lf 8738251655375896) (lf 27959303308) (lf 27959303308)) (node (lf 30696997) (lf 16520352668748) (lf 30696997) (lf 30696997)) (node (lf 12182188888462362) (lf 21513658388) (lf 12182188888462362) (lf 12182188888462362)) (node (lf 197903) (lf 8390129521055848) (lf 197903) (lf 197903))) (node (node (lf 81563) (lf 33336389660) (lf 81563) (lf 81563)) (node (lf 16543279) (lf 28363481126) (lf 16543279) (lf 16543279)) (node (lf 62245573) (lf 12941583743014) (lf 62245573) (lf 62245573)) (lf 210255)) (node (node (lf 12529537205382) (lf 7259822969346088) (lf 12529537205382) (lf 12529537205382)) (node (lf 8177645701663880) (lf 6625950216243208) (lf 8177645701663880) (lf 8177645701663880)) (node (lf 15195216429) (lf 15964957601828) (lf 15195216429) (lf 15195216429)) (lf 26213891100)))) (node (node (node (node (lf 75397) (lf 26213914654) (lf 75397) (lf 75397)) (node (lf 14107824677) (lf 17068244135976) (lf 14107824677) (lf 14107824677)) (node (lf 14919441935) (lf 15961199501320) (lf 14919441935) (lf 14919441935)) (node (lf 32409243343) (lf 12941557526566) (lf 32409243343) (lf 32409243343))) (node (node (lf 40704651) (lf 17070935568468) (lf 40704651) (lf 40704651)) (node (lf 14911036971) (lf 14182029761590) (lf 14911036971) (lf 14911036971)) (node (lf 111303) (lf 16786373238796) (lf 111303) (lf 111303)) (node (lf 33485089513) (lf 16386939738160) (lf 33485089513) (lf 33485089513))) (node (node (lf 28494080644) (lf 11840967949340) (lf 28494080644) (lf 28494080644)) (node (lf 5586648824694721558) (lf 14527762571272) (lf 5586648824694721558) (lf 5586648824694721558)) (node (lf 115423) (lf 11702189970452) (lf 115423) (lf 115423)) (lf 199973)) (node (node (lf 7824008820896918) (lf 17072526508060) (lf 7824008820896918) (lf 7824008820896918)) (node (lf 13578310213) (lf 58486832) (lf 13578310213) (lf 13578310213)) (node (lf 8671741968485542) (lf 27959271480) (lf 8671741968485542) (lf 8671741968485542)) (lf 207763))) (node (node (node (lf 18092549) (lf 13424770706476) (lf 18092549) (lf 18092549)) (node (lf 10488109895271434) (lf 7049404466883628) (lf 10488109895271434) (lf 10488109895271434)) (node (lf 107089) (lf 8317823746088968) (lf 107089) (lf 107089)) (node (lf 15195742769) (lf 16240641859626) (lf 15195742769) (lf 15195742769))) (node (node (lf 4830535840238408708) (lf 13215385795608) (lf 4830535840238408708) (lf 4830535840238408708)) (node (lf 5444221935647476750) (lf 14595422988360) (lf 5444221935647476750) (lf 5444221935647476750)) (node (lf 31765077) (lf 8597924872222732) (lf 31765077) (lf 31765077)) (node (lf 61978812) (lf 15968178829368) (lf 61978812) (lf 61978812))) (node (node (lf 78361) (lf 25814915100) (lf 78361) (lf 78361)) (node (lf 14970393) (lf 16247763818508) (lf 14970393) (lf 14970393)) (node (lf 124645) (lf 8597238751192084) (lf 124645) (lf 124645)) (lf 203057)) (node (node (lf 22051) (lf 7049402587835422) (lf 22051) (lf 22051)) (node (lf 60658375) (lf 28369779768) (lf 60658375) (lf 60658375)) (node (lf 31333388969) (lf 8174203796737060) (lf 31333388969) (lf 31333388969)) (lf 209261))) (node (node (node (lf 6907426824589445) (lf 14182432414774) (lf 6907426824589445) (lf 6907426824589445)) (node (lf 14641550885) (lf 15416273442860) (lf 14641550885) (lf 14641550885)) (node (lf 59089615) (lf 21511561228) (lf 59089615) (lf 59089615)) (node (lf 16593399697616) (lf 8177090820087850) (lf 16593399697616) (lf 16593399697616))) (node (node (lf 42278541) (lf 7470927055968280) (lf 42278541) (lf 42278541)) (node (lf 10774259140674578) (lf 16522789576800) (lf 10774259140674578) (lf 10774259140674578)) (node (lf 56988313) (lf 6626363338413070) (lf 56988313) (lf 56988313)) (node (lf 208131) (lf 8388199470112828) (lf 208131) (lf 208131))) (node (node (lf 14864921996436) (lf 24447577116) (lf 14864921996436) (lf 14864921996436)) (node (lf 25550742698) (lf 29973569572) (lf 25550742698) (lf 25550742698)) (node (lf 27576901) (lf 8390118246766612) (lf 27576901) (lf 27576901)) (lf 209221)) (node (node (lf 15691169481860) (lf 17063668127774) (lf 15691169481860) (lf 15691169481860)) (node (lf 5912387943877871624) (lf 7328125834763272) (lf 5912387943877871624) (lf 5912387943877871624)) (node (lf 120427) (lf 14315683864612) (lf 120427) (lf 120427)) (lf 219519))) (node (node (node (lf 9293627408781830) (lf 32263471216) (lf 9293627408781830) (lf 9293627408781830)) (node (lf 23264578189) (lf 27699223598) (lf 23264578189) (lf 23264578189)) (node (lf 6128983214411523092) (lf 6274519346467852) (lf 6128983214411523092) (lf 6128983214411523092)) (node (lf 62071) (lf 13081949796400) (lf 62071) (lf 62071))) (node (node (lf 40708755) (lf 14594338760728) (lf 40708755) (lf 40708755)) (node (lf 30702137) (lf 16522768597068) (lf 30702137) (lf 30702137)) (node (lf 113307) (lf 13490531108884) (lf 113307) (lf 113307)) (lf 214297)) (node (node (lf 8194894349) (lf 15420031537180) (lf 8194894349) (lf 8194894349)) (node (lf 50691743) (lf 28364529706) (lf 50691743) (lf 50691743)) (node (lf 60132005) (lf 12942120613930) (lf 60132005) (lf 60132005)) (lf 218447)) (node (node (lf 15829951136902) (lf 8737566608087080) (lf 15829951136902) (lf 15829951136902)) (node (lf 61710027) (lf 11425701448712) (lf 61710027) (lf 61710027)) (node (lf 12814822677714988) (lf 6697971986495524) (lf 12814822677714988) (lf 12814822677714988)) (lf 50415132)))) (node (node (node (node (lf 75399) (lf 16518888349726) (lf 75399) (lf 75399)) (node (lf 14105727497) (lf 16515252394024) (lf 14105727497) (lf 14105727497)) (node (lf 11759150178276366) (lf 12937530994696) (lf 11759150178276366) (lf 11759150178276366)) (node (lf 32275025102) (lf 7331290957248550) (lf 32275025102) (lf 32275025102))) (node (node (lf 44899979) (lf 17074693664880) (lf 44899979) (lf 44899979)) (node (lf 14914708015) (lf 17068247806006) (lf 14914708015) (lf 14914708015)) (node (lf 126675) (lf 8597237677450252) (lf 126675) (lf 126675)) (node (lf 33484826840) (lf 16379155083314) (lf 33484826840) (lf 33484826840))) (node (node (lf 14433815) (lf 21226339356) (lf 14433815) (lf 14433815)) (node (lf 25683650215) (lf 15346491738124) (lf 25683650215) (lf 25683650215)) (node (lf 24202299093072) (lf 12251944214548) (lf 24202299093072) (lf 24202299093072)) (lf 200999)) (node (node (lf 25946308249) (lf 7892865451577374) (lf 25946308249) (lf 25946308249)) (node (lf 5840189336935760900) (lf 29980392496) (lf 5840189336935760900) (lf 5840189336935760900)) (node (lf 15194165801) (lf 15968193531964) (lf 15194165801) (lf 15194165801)) (lf 217441))) (node (node (node (lf 18098693) (lf 26220194862) (lf 18098693) (lf 18098693)) (node (lf 10492233332311050) (lf 8456779360922668) (lf 10492233332311050) (lf 10492233332311050)) (node (lf 13040393801) (lf 6624438924614668) (lf 13040393801) (lf 13040393801)) (node (lf 29678161) (lf 8315766725174314) (lf 29678161) (lf 29678161))) (node (node (lf 23122482308) (lf 7892177451498520) (lf 23122482308) (lf 23122482308)) (node (lf 15179472429) (lf 27699223628) (lf 15179472429) (lf 15179472429)) (node (lf 25473561) (lf 8601223407130636) (lf 25473561) (lf 25473561)) (node (lf 61039) (lf 16380765699128) (lf 61039) (lf 61039))) (node (node (lf 9857674860046344) (lf 16515789248540) (lf 9857674860046344) (lf 9857674860046344)) (node (lf 14963225) (lf 16385203297294) (lf 14963225) (lf 14963225)) (node (lf 124647) (lf 16375128551444) (lf 124647) (lf 124647)) (lf 212277)) (node (node (lf 87715) (lf 8456777481874462) (lf 87715) (lf 87715)) (node (lf 8106588688450694) (lf 15352409923644) (lf 8106588688450694) (lf 8106588688450694)) (node (lf 33481411241) (lf 6626366291203108) (lf 33481411241) (lf 33481411241)) (lf 203659))) (node (node (node (lf 18619911) (lf 26893960776) (lf 18619911) (lf 18619911)) (node (lf 8200149541) (lf 8739903607184428) (lf 8200149541) (lf 8200149541)) (node (lf 63283913) (lf 5992632050796556) (lf 63283913) (lf 63283913)) (node (lf 124531) (lf 13080607614000) (lf 124531) (lf 124531))) (node (node (lf 54870671) (lf 12527360039960) (lf 54870671) (lf 54870671)) (node (lf 16020019) (lf 16519547361352) (lf 16020019) (lf 16020019)) (node (lf 63069) (lf 6909075267811342) (lf 63069) (lf 63069)) (node (lf 201993) (lf 8390123615475772) (lf 201993) (lf 201993))) (node (node (lf 79387) (lf 16517131430940) (lf 79387) (lf 79387)) (node (lf 25548117146) (lf 15349719267364) (lf 25548117146) (lf 25548117146)) (node (lf 28625445) (lf 12254120535076) (lf 28625445) (lf 28625445)) (lf 216393)) (node (node (lf 5298136284355380230) (lf 8740314044999710) (lf 5298136284355380230) (lf 5298136284355380230)) (node (lf 31325522569) (lf 11703821554696) (lf 31325522569) (lf 31325522569)) (node (lf 62773995) (lf 16789594464292) (lf 62773995) (lf 62773995)) (lf 26212326424))) (node (node (node (lf 40178309) (lf 14183106911304) (lf 40178309) (lf 40178309)) (node (lf 25412586125) (lf 33336389678) (lf 25412586125) (lf 25412586125)) (node (lf 8600134121530564) (lf 6907838048785420) (lf 8600134121530564) (lf 8600134121530564)) (node (lf 65400551) (lf 16243057784880) (lf 65400551) (lf 65400551))) (node (node (lf 76309) (lf 7895063669542936) (lf 76309) (lf 76309)) (node (lf 16009749) (lf 8458845508642894) (lf 16009749) (lf 16009749)) (node (lf 104091) (lf 16789066016788) (lf 104091) (lf 104091)) (lf 211229)) (node (node (lf 9998691925767180) (lf 28476217372) (lf 9998691925767180) (lf 9998691925767180)) (node (lf 50691260) (lf 14525087119402) (lf 50691260) (lf 50691260)) (node (lf 29150791) (lf 16790411339818) (lf 29150791) (lf 29150791)) (lf 212309)) (node (node (lf 5513169417) (lf 14178781256744) (lf 5513169417) (lf 5513169417)) (node (lf 14651005509) (lf 11700577260552) (lf 14651005509) (lf 14651005509)) (node (lf 63298277) (lf 8316453114640420) (lf 63298277) (lf 63298277)) (lf 27669317148)))) (node (node (node (node (lf 99979) (lf 25813927464) (lf 99979) (lf 99979)) (node (lf 31317118601) (lf 8741140020903976) (lf 31317118601) (lf 31317118601)) (node (lf 32132931215) (lf 7331286930716680) (lf 32132931215) (lf 32132931215)) (node (lf 29679213) (lf 8597928361883686) (lf 29679213) (lf 29679213))) (node (node (lf 7118946179815563) (lf 25809664024) (lf 7118946179815563) (lf 7118946179815563)) (node (lf 14910510631) (lf 7895892329801782) (lf 14910510631) (lf 14910510631)) (node (lf 114327) (lf 16236615331852) (lf 114327) (lf 114327)) (node (lf 63083) (lf 8597929972496434) (lf 63083) (lf 63083))) (node (node (lf 40185479) (lf 17063668104220) (lf 40185479) (lf 40185479)) (node (lf 25683644055) (lf 29967278092) (lf 25683644055) (lf 25683644055)) (node (lf 15491736379552) (lf 14313536380948) (lf 15491736379552) (lf 15491736379552)) (lf 197931)) (node (node (lf 30249665183) (lf 13217266423838) (lf 30249665183) (lf 30249665183)) (node (lf 14595424355460) (lf 31730751536) (lf 14595424355460) (lf 14595424355460)) (node (lf 6489412817325690920) (lf 14319999819844) (lf 6489412817325690920) (lf 6489412817325690920)) (lf 201065))) (node (node (node (lf 43324037) (lf 51157038) (lf 43324037) (lf 43324037)) (node (lf 16103487915146) (lf 14182027140140) (lf 16103487915146) (lf 16103487915146)) (node (lf 15187876425) (lf 10189285632012) (lf 15187876425) (lf 15187876425)) (node (lf 29676081) (lf 6909079025907754) (lf 29676081) (lf 29676081))) (node (node (lf 9505146761122822) (lf 13216727978008) (lf 9505146761122822) (lf 9505146761122822)) (node (lf 10703752285149224) (lf 33336389708) (lf 10703752285149224) (lf 10703752285149224)) (node (lf 59093717) (lf 21512085518) (lf 59093717) (lf 59093717)) (node (lf 62065) (lf 16799258171448) (lf 62065) (lf 62065))) (node (node (lf 21649239701) (lf 26862443548) (lf 21649239701) (lf 21649239701)) (node (lf 50166451) (lf 15349715073044) (lf 50166451) (lf 50166451)) (node (lf 120515) (lf 8316450967156756) (lf 120515) (lf 120515)) (lf 214327)) (node (node (lf 26499621) (lf 14182023470110) (lf 26499621) (lf 26499621)) (node (lf 9816541705) (lf 16385215880254) (lf 9816541705) (lf 9816541705)) (node (lf 32407655081) (lf 8315216164049956) (lf 32407655081) (lf 32407655081)) (lf 219513))) (node (node (node (lf 52240007) (lf 27699267150) (lf 52240007) (lf 52240007)) (node (lf 14645748269) (lf 8459665578967084) (lf 14645748269) (lf 14645748269)) (node (lf 109267) (lf 6625950753114124) (lf 109267) (lf 109267)) (node (lf 125557) (lf 16379155080240) (lf 125557) (lf 125557))) (node (node (lf 54870665) (lf 13218607033368) (lf 54870665) (lf 54870665)) (node (lf 16016933) (lf 8740319682144328) (lf 16016933) (lf 16016933)) (node (lf 42523) (lf 8386818906552334) (lf 42523) (lf 42523)) (node (lf 199949) (lf 8390124689217604) (lf 199949) (lf 199949))) (node (node (lf 8140307) (lf 27699223580) (lf 8140307) (lf 8140307)) (node (lf 96941) (lf 15972892200996) (lf 96941) (lf 96941)) (node (lf 64344805) (lf 16789606033444) (lf 64344805) (lf 64344805)) (lf 215373)) (node (node (lf 24606232199) (lf 6415398032922664) (lf 24606232199) (lf 24606232199)) (node (lf 8177645701663940) (lf 5851894024521736) (lf 8177645701663940) (lf 8177645701663940)) (node (lf 62772907) (lf 8315765919867940) (lf 62772907) (lf 62772907)) (lf 14182424550424))) (node (node (node (lf 52777609) (lf 30115938380) (lf 52777609) (lf 52777609)) (node (lf 12942525941900) (lf 15421642156078) (lf 12942525941900) (lf 12942525941900)) (node (lf 45639) (lf 12250870472716) (lf 45639) (lf 45639)) (node (lf 17075645566134) (lf 15969252575280) (lf 17075645566134) (lf 17075645566134))) (node (node (lf 22297109) (lf 7895475986406424) (lf 22297109) (lf 22297109)) (node (lf 10840917301282836) (lf 8459670947676244) (lf 10840917301282836) (lf 10840917301282836)) (node (lf 25475661) (lf 11289873106964) (lf 25475661) (lf 25475661)) (lf 218397)) (node (node (lf 19657937923086) (lf 14596199980060) (lf 19657937923086) (lf 19657937923086)) (node (lf 50690208) (lf 15352405205034) (lf 50690208) (lf 50690208)) (node (lf 64869095) (lf 26348652592) (lf 64869095) (lf 64869095)) (lf 221525)) (node (node (lf 14105727527) (lf 7893828866436136) (lf 14105727527) (lf 14105727527)) (node (lf 5984586550283113540) (lf 7330049980126216) (lf 5984586550283113540) (lf 5984586550283113540)) (node (lf 16524545476780) (lf 8317002870458404) (lf 16524545476780) (lf 16524545476780)) (lf 30107549724))))) (node (node (node (node (node (lf 4650039322884967428) (lf 25812614174) (lf 4650039322884967428) (lf 4650039322884967428)) (node (lf 6587435529) (lf 14594342955048) (lf 6587435529) (lf 6587435529)) (node (lf 5984586550283110412) (lf 13074970468360) (lf 5984586550283110412) (lf 5984586550283110412)) (node (lf 29138479) (lf 22294847526) (lf 29138479) (lf 29138479))) (node (node (lf 11278859) (lf 16520374444110) (lf 11278859) (lf 11278859)) (node (lf 6589011495) (lf 17074673999918) (lf 6589011495) (lf 6589011495)) (node (lf 12041175985327126) (lf 14312462639116) (lf 12041175985327126) (lf 12041175985327126)) (node (lf 16271069753) (lf 16795500060720) (lf 16271069753) (lf 16271069753))) (node (node (lf 28494080658) (lf 8741137873420312) (lf 28494080658) (lf 28494080658)) (node (lf 7664854567) (lf 14522662278152) (lf 7664854567) (lf 7664854567)) (node (lf 59095765) (lf 6626089265810452) (lf 59095765) (lf 59095765)) (lf 217375)) (node (node (lf 25677872783) (lf 16521157978140) (lf 25677872783) (lf 25677872783)) (node (lf 104131) (lf 16795916888106) (lf 104131) (lf 104131)) (node (lf 62770855) (lf 12943194355762) (lf 62770855) (lf 62770855)) (lf 212315))) (node (node (node (lf 3412485) (lf 16518890971176) (lf 3412485) (lf 3412485)) (node (lf 31182900360) (lf 16515789249580) (lf 31182900360) (lf 31182900360)) (node (lf 8389164252632206) (lf 8386955540200456) (lf 8389164252632206) (lf 8389164252632206)) (node (lf 15195755057) (lf 13491852304426) (lf 15195755057) (lf 15195755057))) (node (node (lf 10346576397) (lf 17062862796824) (lf 10346576397) (lf 10346576397)) (node (lf 14910508559) (lf 8742241411588150) (lf 14910508559) (lf 14910508559)) (node (lf 111193) (lf 8175712404011020) (lf 111193) (lf 111193)) (node (lf 64084188) (lf 8601228507404338) (lf 64084188) (lf 64084188))) (node (node (lf 48053911) (lf 15415736553500) (lf 48053911) (lf 48053911)) (node (lf 16929599868054) (lf 14525347691532) (lf 16929599868054) (lf 16929599868054)) (node (lf 6381115388755739682) (lf 12251945788436) (lf 6381115388755739682) (lf 6381115388755739682)) (lf 220463)) (node (node (lf 15418974878872) (lf 15414394379294) (lf 15418974878872) (lf 15418974878872)) (node (lf 20746823) (lf 16247773780018) (lf 20746823) (lf 20746823)) (node (lf 32407670441) (lf 11429457447972) (lf 32407670441) (lf 32407670441)) (lf 200045))) (node (node (node (lf 43330181) (lf 25817597494) (lf 43330181) (lf 43330181)) (node (lf 14642600491) (lf 7895066353897516) (lf 14642600491) (lf 14642600491)) (node (lf 32401366729) (lf 8313701114325004) (lf 32401366729) (lf 32401366729)) (node (lf 32409244369) (lf 8597928898754602) (lf 32409244369) (lf 32409244369))) (node (node (lf 54345359) (lf 13217264850968) (lf 54345359) (lf 54345359)) (node (lf 91699) (lf 15421667328084) (lf 91699) (lf 91699)) (node (lf 65389273) (lf 11289065703438) (lf 65389273) (lf 65389273)) (node (lf 203659) (lf 8387374836385852) (lf 203659) (lf 203659))) (node (node (lf 29165431433) (lf 33317477404) (lf 29165431433) (lf 29165431433)) (node (lf 50161323) (lf 14522669618212) (lf 50161323) (lf 50161323)) (node (lf 8530729332999330) (lf 8388194101403668) (lf 8530729332999330) (lf 8530729332999330)) (lf 200005)) (node (node (lf 15691170269858) (lf 7472852006637598) (lf 15691170269858) (lf 15691170269858)) (node (lf 5912387943877872708) (lf 6624300948789256) (lf 5912387943877872708) (lf 5912387943877872708)) (node (lf 8741766846058664) (lf 12941289087012) (lf 8741766846058664) (lf 8741766846058664)) (lf 211867))) (node (node (node (lf 9808654857) (lf 30115186272) (lf 9808654857) (lf 9808654857)) (node (lf 14645746189) (lf 15417615608878) (lf 14645746189) (lf 14645746189)) (node (lf 15725791765) (lf 8596275604768780) (lf 15725791765) (lf 15725791765)) (node (lf 65399509) (lf 31703724080) (lf 65399509) (lf 65399509))) (node (node (lf 27959303304) (lf 13769705033752) (lf 27959303304) (lf 27959303304)) (node (lf 30696981) (lf 15421642156108) (lf 30696981) (lf 30696981)) (node (lf 114397) (lf 12253580518420) (lf 114397) (lf 114397)) (lf 206095)) (node (node (lf 79507) (lf 26863505436) (lf 79507) (lf 79507)) (node (lf 16543263) (lf 29974093862) (lf 16543263) (lf 16543263)) (node (lf 62245541) (lf 14315973287974) (lf 62245541) (lf 62245541)) (lf 213327)) (node (node (lf 15829951401634) (lf 7470929203451944) (lf 15829951401634) (lf 15829951401634)) (node (lf 8177645701662856) (lf 7329637663262728) (lf 8177645701662856) (lf 8177645701662856)) (node (lf 12814822679300140) (lf 16239836557348) (lf 12814822679300140) (lf 12814822679300140)) (lf 26217568284)))) (node (node (node (node (lf 83589) (lf 14182426123294) (lf 83589) (lf 83589)) (node (lf 14103628297) (lf 7895065817026600) (lf 14103628297) (lf 14103628297)) (node (lf 14918913551) (lf 16373517934600) (lf 14918913551) (lf 14918913551)) (node (lf 32275027174) (lf 13491315437606) (lf 32275027174) (lf 32275027174))) (node (node (lf 44898955) (lf 16522790363232) (lf 44898955) (lf 44898955)) (node (lf 6589009423) (lf 14594346625078) (lf 6589009423) (lf 6589009423)) (node (lf 126681) (lf 12250872046604) (lf 126681) (lf 126681)) (node (lf 33484559065) (lf 16799258171440) (lf 33484559065) (lf 33484559065))) (node (node (lf 77335) (lf 12528165338140) (lf 77335) (lf 77335)) (node (lf 5588619561984091174) (lf 15352396292104) (lf 5588619561984091174) (lf 5588619561984091174)) (node (lf 114383) (lf 6626364143719444) (lf 114383) (lf 114383)) (lf 202021)) (node (node (lf 7824008820896910) (lf 17074673999900) (lf 7824008820896910) (lf 7824008820896910)) (node (lf 11427678725) (lf 25254721584) (lf 11427678725) (lf 11427678725)) (node (lf 119401) (lf 32791128120) (lf 119401) (lf 119401)) (lf 211297))) (node (node (node (lf 9705989) (lf 25814976044) (lf 9705989) (lf 9705989)) (node (lf 10492233332577826) (lf 12530050165804) (lf 10492233332577826) (lf 10492233332577826)) (node (lf 10892384841) (lf 8599298724896776) (lf 10892384841) (lf 10892384841)) (node (lf 29678185) (lf 16378081337386) (lf 29678185) (lf 29678185))) (node (node (lf 9434640312965636) (lf 7047752515075096) (lf 9434640312965636) (lf 9434640312965636)) (node (lf 5444222897855679502) (lf 15420056715336) (lf 5444222897855679502) (lf 5444222897855679502)) (node (lf 23374361) (lf 7331837223405580) (lf 23374361) (lf 23374361)) (node (lf 32811104444) (lf 16243057784888) (lf 32811104444) (lf 32811104444))) (node (node (lf 7656975881) (lf 14179318126620) (lf 7656975881) (lf 7656975881)) (node (lf 31748663) (lf 15347297571854) (lf 31748663) (lf 31748663)) (node (lf 117443) (lf 12939141607444) (lf 117443) (lf 117443)) (lf 207153)) (node (node (lf 26147) (lf 12528171117598) (lf 26147) (lf 26147)) (node (lf 60661447) (lf 31197024312) (lf 60661447) (lf 60661447)) (node (lf 33483510501) (lf 11704335356964) (lf 33483510501) (lf 33483510501)) (lf 197999))) (node (node (node (lf 3936775) (lf 14594749278262) (lf 3936775) (lf 3936775)) (node (lf 8199099917) (lf 16515789264940) (lf 8199099917) (lf 8199099917)) (node (lf 63283919) (lf 12940773193740) (lf 63283919) (lf 63283919)) (node (lf 32408983760) (lf 8601227433662506) (lf 32408983760) (lf 32408983760))) (node (node (lf 54861453) (lf 7893139524179992) (lf 54861453) (lf 54861453)) (node (lf 48064147) (lf 17072545394784) (lf 48064147) (lf 48064147)) (node (lf 65385113) (lf 12938336296974) (lf 65385113) (lf 65385113)) (node (lf 209815) (lf 8599305704218684) (lf 209815) (lf 209815))) (node (node (lf 14863981684872) (lf 14180660309020) (lf 14863981684872) (lf 14863981684872)) (node (lf 25550742682) (lf 14523743364132) (lf 25550742682) (lf 25550742682)) (node (lf 27576869) (lf 8601224480872468) (lf 27576869) (lf 27576869)) (lf 209223)) (node (node (lf 85543) (lf 7473264323501086) (lf 85543) (lf 85543)) (node (lf 31325523593) (lf 11015016163336) (lf 31325523593) (lf 31325523593)) (node (lf 29153899) (lf 15964957597732) (lf 29153899) (lf 29153899)) (lf 26212317208))) (node (node (node (lf 9293627408781828) (lf 33336411768) (lf 9293627408781828) (lf 9293627408781828)) (node (lf 31855040165) (lf 28504533038) (lf 31855040165) (lf 31855040165)) (node (lf 6128983214008076308) (lf 11701116228620) (lf 6128983214008076308) (lf 6128983214008076308)) (node (lf 31780407) (lf 13494268229680) (lf 31780407) (lf 31780407))) (node (node (lf 47000211) (lf 15418972487704) (lf 47000211) (lf 47000211)) (node (lf 14961173) (lf 17072526508108) (lf 14961173) (lf 14961173)) (node (lf 114379) (lf 14315164835860) (lf 114379) (lf 114379)) (lf 217369)) (node (node (lf 9996488740972556) (lf 16519547359260) (lf 9996488740972556) (lf 9996488740972556)) (node (lf 25954184863) (lf 29975142442) (lf 25954184863) (lf 25954184863)) (node (lf 118375) (lf 13491876431914) (lf 118375) (lf 118375)) (lf 221519)) (node (node (lf 86569) (lf 25813867560) (lf 86569) (lf 86569)) (node (lf 54367883) (lf 6626087655197704) (lf 54367883) (lf 54367883)) (node (lf 63298283) (lf 6909078220601380) (lf 63298283) (lf 63298283)) (lf 51216412)))) (node (node (node (node (lf 99975) (lf 17068644167710) (lf 99975) (lf 99975)) (node (lf 14107824649) (lf 7895890450753576) (lf 14107824649) (lf 14107824649)) (node (lf 11759150178274318) (lf 14311925772296) (lf 11759150178274318) (lf 11759150178274318)) (node (lf 32139496654) (lf 8175715893671974) (lf 32139496654) (lf 32139496654))) (node (node (lf 53288587) (lf 10878086297624) (lf 53288587) (lf 53288587)) (node (lf 14911036943) (lf 8458017653690422) (lf 14911036943) (lf 14911036943)) (node (lf 108183) (lf 12938067865612) (lf 108183) (lf 108183)) (node (lf 17144231350488) (lf 16791473516594) (lf 17144231350488) (lf 17144231350488))) (node (node (lf 14429703) (lf 14589757504540) (lf 14429703) (lf 14429703)) (node (lf 25683650199) (lf 14522663326732) (lf 25683650199) (lf 25683650199)) (node (lf 15491736383696) (lf 19878928404) (lf 15491736383696) (lf 15491736383696)) (lf 202023)) (node (node (lf 30241275545) (lf 8455815409192990) (lf 30241275545) (lf 30241275545)) (node (lf 30791799493) (lf 28374507568) (lf 30791799493) (lf 30791799493)) (node (lf 16267907625) (lf 16243071440956) (lf 16267907625) (lf 16267907625)) (lf 220075))) (node (node (node (lf 18106885) (lf 50415150) (lf 18106885) (lf 18106885)) (node (lf 45438603) (lf 8738254339730476) (lf 45438603) (lf 45438603)) (node (lf 15187877449) (lf 11015017211916) (lf 15187877449) (lf 15187877449)) (node (lf 29678129) (lf 8597241703982122) (lf 29678129) (lf 29678129))) (node (node (lf 73231) (lf 8455127409114136) (lf 73231) (lf 73231)) (node (lf 15179472425) (lf 28504533068) (lf 15179472425) (lf 15179472425)) (node (lf 31765065) (lf 11015017736206) (lf 31765065) (lf 31765065)) (node (lf 60991) (lf 16248963387448) (lf 60991) (lf 60991))) (node (node (lf 9857679021583380) (lf 17065547159580) (lf 9857679021583380) (lf 9857679021583380)) (node (lf 31748649) (lf 28361959444) (lf 31748649) (lf 31748649)) (node (lf 118467) (lf 16787446984724) (lf 118467) (lf 118467)) (lf 219445)) (node (node (lf 91811) (lf 8738252460682270) (lf 91811) (lf 91811)) (node (lf 102985) (lf 16247776401468) (lf 102985) (lf 102985)) (node (lf 31332864681) (lf 6696735035905060) (lf 31332864681) (lf 31332864681)) (lf 213369))) (node (node (node (lf 37556871) (lf 26894762056) (lf 37556871) (lf 37556871)) (node (lf 6588484109) (lf 7895890987624492) (lf 6588484109) (lf 6588484109)) (node (lf 63292113) (lf 11288797267980) (lf 63292113) (lf 63292113)) (node (lf 64875251) (lf 14317562913840) (lf 64875251) (lf 64875251))) (node (node (lf 42277513) (lf 14588952206360) (lf 42277513) (lf 42277513)) (node (lf 14968357) (lf 8458432386473032) (lf 14968357) (lf 14968357)) (node (lf 47643) (lf 7331287736023054) (lf 47643) (lf 47643)) (node (lf 206089) (lf 8601229849581628) (lf 206089) (lf 206089))) (node (node (lf 8141339) (lf 17066889341980) (lf 8141339) (lf 8141339)) (node (lf 96829) (lf 14525353983012) (lf 96829) (lf 96829)) (node (lf 30722629) (lf 22053679140) (lf 30722629) (lf 30722629)) (lf 221513)) (node (node (lf 5299825684777029154) (lf 8459663699918878) (lf 5299825684777029154) (lf 5299825684777029154)) (node (lf 31329723081) (lf 21510512648) (lf 31329723081) (lf 31329723081)) (node (lf 62248651) (lf 12254093272100) (lf 62248651) (lf 62248651)) (lf 13424765463576))) (node (node (node (lf 44372613) (lf 15420057501768) (lf 44372613) (lf 44372613)) (node (lf 31859235493) (lf 16519547359278) (lf 31859235493) (lf 31859235493)) (node (lf 7755433910044820) (lf 8174475453420556) (lf 7755433910044820) (lf 7755433910044820)) (node (lf 65400503) (lf 16380497262640) (lf 65400503) (lf 65400503))) (node (node (lf 7614997) (lf 15413589088280) (lf 7614997) (lf 7614997)) (node (lf 30702117) (lf 8740320487450702) (lf 30702117) (lf 30702117)) (node (lf 15285306889370) (lf 5992633124538388) (lf 15285306889370) (lf 15285306889370)) (lf 212253)) (node (node (lf 5119330265992800268) (lf 30089975836) (lf 5119330265992800268) (lf 5119330265992800268)) (node (lf 25953925280) (lf 15349720840234) (lf 25953925280) (lf 25953925280)) (node (lf 29150759) (lf 23932724272) (lf 29150759) (lf 29150759)) (lf 214357)) (node (node (lf 14103629349) (lf 15415736556584) (lf 14103629349) (lf 14103629349)) (node (lf 10891856397) (lf 6626362533106696) (lf 10891856397) (lf 10891856397)) (node (lf 32408717997) (lf 8386821859342372) (lf 32408717997) (lf 32408717997)) (lf 27700010012)))) (node (node (node (node (lf 83603) (lf 26222874664) (lf 83603) (lf 83603)) (node (lf 31317117577) (lf 8742239532539944) (lf 31317117577) (lf 31317117577)) (node (lf 32132404879) (lf 8175711867140104) (lf 32132404879) (lf 32132404879)) (node (lf 15195757137) (lf 12254897004586) (lf 15195757137) (lf 15195757137))) (node (node (lf 72205) (lf 20421031960) (lf 72205) (lf 72205)) (node (lf 8468059663) (lf 8458842287417398) (lf 8468059663) (lf 8468059663)) (node (lf 126663) (lf 16374054809612) (lf 126663) (lf 126663)) (node (lf 64346845) (lf 7331842323679282) (lf 64346845) (lf 64346845))) (node (node (lf 48050839) (lf 11842310131740) (lf 48050839) (lf 48050839)) (node (lf 33201942183) (lf 28356669452) (lf 33201942183) (lf 33201942183)) (node (lf 15491735330976) (lf 15962810114068) (lf 15491735330976) (lf 15491735330976)) (lf 199979)) (node (node (lf 50676377) (lf 7470927861274654) (lf 50676377) (lf 50676377)) (node (lf 15694935983236) (lf 31733897264) (lf 15694935983236) (lf 15694935983236)) (node (lf 6489413298765205544) (lf 16244145182788) (lf 6489413298765205544) (lf 6489413298765205544)) (lf 202089))) (node (node (node (lf 51712645) (lf 28505319470) (lf 51712645) (lf 51712645)) (node (lf 88621) (lf 14594344003628) (lf 88621) (lf 88621)) (node (lf 15192072781) (lf 6273007517968396) (lf 15192072781) (lf 15192072781)) (node (lf 15194169905) (lf 7331291494119466) (lf 15194169905) (lf 15194169905))) (node (node (lf 41754251) (lf 11565293129752) (lf 41754251) (lf 41754251)) (node (lf 10703752285149224) (lf 14596228294734) (lf 10703752285149224) (lf 10703752285149224)) (node (lf 56994505) (lf 12940773718030) (lf 56994505) (lf 56994505)) (node (lf 62049) (lf 8386962519522364) (lf 62049) (lf 62049))) (node (node (lf 20574972553) (lf 19946524) (lf 20574972553) (lf 20574972553)) (node (lf 50166443) (lf 16246155302932) (lf 50166443) (lf 50166443)) (node (lf 120483) (lf 8386819711858708) (lf 120483) (lf 120483)) (lf 219447)) (node (node (lf 5263725831013024772) (lf 14594340333598) (lf 5263725831013024772) (lf 5263725831013024772)) (node (lf 14114132549) (lf 16247781644368) (lf 14114132549) (lf 14114132549)) (node (lf 33481396905) (lf 8385584908751908) (lf 33481396905) (lf 33481396905)) (lf 199555))) (node (node (node (lf 43855495) (lf 27700068430) (lf 43855495) (lf 43855495)) (node (lf 14642600461) (lf 8741140557774892) (lf 14642600461) (lf 14642600461)) (node (lf 108227) (lf 6696319497816076) (lf 108227) (lf 108227)) (node (lf 31779413) (lf 16791473513520) (lf 31779413) (lf 31779413))) (node (node (lf 21512132744) (lf 7260508016634904) (lf 21512132744) (lf 21512132744)) (node (lf 16016917) (lf 8459669337063496) (lf 16016917) (lf 16016917)) (node (lf 63051) (lf 11291507836948) (lf 63051) (lf 63051)) (node (lf 203021) (lf 8319482677219408) (lf 203021) (lf 203021))) (node (node (lf 8140299) (lf 28504533020) (lf 8140299) (lf 8140299)) (node (lf 50690733) (lf 16246159497252) (lf 50690733) (lf 50690733)) (node (lf 61196997) (lf 11704633152550) (lf 61196997) (lf 61196997)) (lf 216397)) (node (node (lf 31052354215) (lf 13217269045288) (lf 31052354215) (lf 31052354215)) (node (lf 7614145052117128) (lf 5992631513925640) (lf 7614145052117128) (lf 7614145052117128)) (node (lf 61707947) (lf 8386134664569892) (lf 61707947) (lf 61707947)) (lf 14594741413912))) (node (node (node (lf 27022144137) (lf 32263430220) (lf 27022144137) (lf 27022144137)) (node (lf 16243074880676) (lf 16521157978158) (lf 16243074880676) (lf 16243074880676)) (node (lf 61017) (lf 18805186572) (lf 61017) (lf 61017)) (node (lf 127609) (lf 16244131530800) (lf 127609) (lf 127609))) (node (node (lf 28628560531) (lf 7895888303269912) (lf 28628560531) (lf 28628560531)) (node (lf 10844766130430996) (lf 8741145926484052) (lf 10844766130430996) (lf 10844766130430996)) (node (lf 25475613) (lf 6625951826855956) (lf 25475613) (lf 25475613)) (lf 220445)) (node (node (lf 19662099985430) (lf 15420836846620) (lf 19662099985430) (lf 19662099985430)) (node (lf 35395) (lf 15971283161130) (lf 35395) (lf 35395)) (node (lf 61198023) (lf 27959271472) (lf 61198023) (lf 61198023)) (lf 210263)) (node (node (lf 7661178377) (lf 8456778824051752) (lf 7661178377) (lf 7661178377)) (node (lf 5984022775292528652) (lf 8174474916549640) (lf 5984022775292528652) (lf 5984022775292528652)) (node (lf 122479) (lf 8390120394250276) (lf 122479) (lf 122479)) (lf 30115938332))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x7b6c12a11e561b02096197b5ddde05a4e973c68e957b4c3863855ecb2be8a8d78ecc3678e5e8b1bf88ce1c95e7305697ce012806e01998525e988e6077821578ecb9e2f34d370249e39349cd262478d3579bcb32799ce5a3cfcf6a3cf5dff0b482ce0115dd702d83d936ecf8236e585b2b09eb1615cbaa2fe582714a85795f8c2ce1a7561f3138b31586c16a3529ddd3d6dee61614f570d89dd53d2c11e05a4de709c8da73698de53a4c0c22524e272bd8b8936dcaf62e147471c18745367cbce15e8d972388f4d363c36202184ea0e244672e8835a04387f61194d8b02d83d1238cf82395472b2b5838f0d8838d119de66118415b05684651a5ca76307439b3678f590e1cf7e389415b0d6835e5fe9826056982e0e68386135983a17585da5e9985e32c846e11c868e1a588e10e6d82e0d798260d697fa0d89e6e5e9808e0e68ad661786821769839056c35a5fe83621ca815a2b384de0e3472b0d798260d697fa0d8847e7b68389056c15a365872a61744676058362587846611f838e0e28ace021985a12f9791119d61e0d884662b3838e0e584ee023983a7b797a5119d61e37098521bf8362616815a6178aa23638d961ca97fa3628396012808602397925e9810e1fd8db67a68465362d61e056985e365872a5fe8d8e6168aa2370985260583622968ac26158c663a4979213a983a17085f260997a67809dd23d29ee23628e3a7b44e9304387f67998465370c3620258ada0e54d97056985e0d8838a0239ed65e94d8f056985e61683622e68ba25fe872a77f83891cac4d6586415b61683622b5838e0e5804a0218096023979261497a61ca815a2e897e11cadef2616415b6168aa61fd86fe2f48f523d58d8e3658e92370872a07e815a04397e37a297f9587d8160f7961e60997e260b85aa7b29e7260e97fa11f84ee7b4985a38e8d8a394857a7bccc6e6054e2f3638e2d5f8d61e60997e211f982e79cc36216c85b65e99e7261757e3587982660583627bc97fa5f8843660b985616a85b216d983a5e9985e0238ad60e684ea13b9792616810e2a48c662e8846638e8d8a3d28bd21fd9e3a6145ef360b9ecb0d885aa16c85b660e97a661784d679cc08e2b583995e6c83e27b40bb1c280ba2108b0a1da561f60583627b297a6023961e776839a2968ac22b38ad67749856616985e3199e727bc9ee211e868e04a984a149979979cc48e12e9e725fe5ef30f7857a3948d8a38e845e5fe8682586d61a60e445f2e8845d587d82e7b297a60d8961e7748cb261785da1ae9839587d61e5fe847e0f798167b89ed238e8d8a39485757bbcbae27b5ed311f9ed26055ee35fe98165f8851218a9849587deca5e984d660e83861a3869611b84727b88cb25875eeb15e9ee73898f7e3945ee360e88e2587d85e586c5da60b48e30d89dd2077808e586961e0f1870e27b88e208543c72a380460f18a8e0118cf609486517b2deca79b97f97a2c4d67a25edf175982d7b6c0865e4981612d9e717b5c5e660b5ecf0d88ad632c839a00685a57b2deca7b3982d7b4c45a11797922e884f26165ecf11f845660585d660e84ea13b9792616810e2e8846638e8d8a3948f4a7b384366158a923198bcd7b3c3de60597e231b85797b2d82e17585e660e9eca617445b043848a1165ecb60583622b5839a021979219e848a61285121ad944138fcf8238f5ec700480160f48a6611e5ec32ec84797afcd426165ebb0d880160e65eb72b59eaf0d89ead7acc3620e65eaf02183997aac7060258ada1cf5ea71c180962b687417a8c7060258ada1d15e9f0d88ac20e35e9b3df8e397a5cbb22fe5e9300984797a3c9221945e8b60b85d660e5e8728588f17a0cdbe79fcf6a3a45e7b3d49e773da8e1d79bde6e60b5e731a0983979bc5d616c983a1a0982536dcdb63a2815a07e872979acbba11e5e672f48e3a3df8f49798ca0e25e8a31797c7f655e5e5b0d680a614d83b1795cf8e3805e532b28d4d613c90e3828f763c0581f32c8cd5603cd7a55858030288ae60ec57f35fc980260385426075803146851261357f35fa980214a97f1793c44e1108ac22e05e4b2a38c1a2fe5e472c38baa30b5e433d98ea95f8d7e2605850e5fe4b97286898a2298a312e4cb962948b9178fc3fa0f897d1783ca1a2638a35594ca1e783564f2ee8c211f3d64e59489491f0c7ce24687c178ec7062398ad21d15e372ed89ed78cc99a0a75e2f26682a178acf222d0cf863ba4b3f2d08a422cf413b0b18139789ca062359e230b89e1f3bb8f7637c5e1b27f82e228a9e1737b8f863c85e131f587fd3e6c7de2154da33e688223688ed9783c7562144c2b5f598061009819309cc2a2998c25782ce023e38dd1781c99e0a842a72ef89ed0a4c2a624882913b8ce8e3e08ee1780cba22f35dff005847977ecaba2e05df72f98bf62a35df30b2831977bc93e24780fe1f15deb3128c3e7685de7479865a54a5de308a82fd777c11a04889ed776ca7e2959dd70238399774c1de1695dcf0d4837d) (ReplayFast.packedGroup 6 0x7c3426709d890209948f31918eda46381ee19d89762848d7a23c94863de9f3a3cb947237880ce09d4b272848b262cb94867ce947123cccda4188a1235e94867ce94722cb8d1632e8cbe353947e2fa88ba25e88f223a80921cf5e871b29fb15cbccda2848d7a355948632e9f3a3458b2e51c4edb2848a1a0cb9f75117c45e4ce4e7727189aa0b94e6b22e9e8523fc90223f8625361c8b625681fa32f8a06236445f1178ed917ecd86521445f52089fe0b2864639d86e27eb9f3e0939fb646381ee063818606a81a2510947a3038d7e5228cee7ef86aa1179486309856e21c9d09117d44251e8c0e41882ca28886ae39a845e17e80ce742972e51c89967f24e6b218947517ec58e19a985e1178f221038f8639a85f97edc3267cf4e775208646515865639d9fb57f4c9222518d297f3ccea2d18d217cac9fe333947e22d89527ca9ac778a8a2939dc646515865633882ca1b094420e89ac639d918d6b1c236191945651083a2195905e28883260c581866b15fcb2528b0a30b876a78d8b723518d217caccba3339f2a51f5fc71cb88e97f0c1ee4f25ac70f29ac57a1ccce7a15fbb2579edd4efdc321fc98d13b6d3be191933a5228eda7ee9e6a19a918d7eec6461b886565154c2b705842e30a4edb52082ca3b686a27ee9fae7efc12a0938cee417847a2998d8a1945fbb19194825159fb779a918e5108ce21b283a239d5e6b288832679a4edb19186c21b894565108ce20e88e763b6918d39dc22625a862639d8f8e3748f9307b826d3b6d47619186e251594420e886c208d82ca28883260c5816e063947a2188c0e3388e7e187862616389061a9882e1158ede1588e4f3a18e4d39fce7e39e8f2e3dd8eda3e4882a26f8d757ecc3a218953bf35f9481380c1f20b9464738086460d293bd7ebca2209382ca0c85fab07f80457e9ccc62a353d707e8a0632f9f09191ce0228693d5190c64225186454f4c2224f24e0338093d17e8c9da1a75f3f2889f3d7e7ca1a7dd5e2f03d9e2d3dbca1a77c40eb2d08f6d038c0ea03880457e6c8b61c588d17e5cf8e39d5f772648a353bfcf8e3bf890d7d2c98623c5f3b28688a22628a2d3e5cf963b5cf663b55edf07c826d4f6ca1a7b74e033808d7e4f653d738093da35e93d62849df322b8a394f3c8c227b53c32c08b894eeddde0115177227885140cccee34a4e0340c93be380834a4f44eeb2d79df22a34e0336093d63ba8d2638091764ef8b724f093ba4f1c6b63555037241826940cdf3a38091763ba903240d8d8234993d62dc8b5e2d193c24ee9df22a38ce634a8d4e2608c924f387364f19f761c59b3977ccbde35353bb25a8a167d293cd4c8ca2277c523f0b08045380d3be0cf923e7e593220ab8eea2678d2a33b93ba1b389367788e023e38dea25193be0a69f0e07a93d227f82e61ab86f97e5ceea2678d2a4ef832a24d894677cc6da77c5ef322e9ef1384ce863845f9338286227e3cf7639e5f8b3c98ddb3dd8dd97e1ccea7e0cce62a35f7f22b8a2d7dec5c23e38e761885f7721f88764f58b724f05f077c18e017dcdf4e0bf5f6f020820600c81697dac54673b5f6706388497d8c8ba23c5f5f22e88e938ecbaa3218e397d6c2e67d5dee23755f530ab82227af82fd7d3de0a09b5f4b27d88b648f93c607c88761c588d678a985d7d1ca123555f2707e9f097c6c1f27c2c8b67c25f073e38f1d6cfca221b7824e0c642c72679f0505fc2c605f83153baceea4ef53cb25788b67c64eeb3ba923d3e2c9962dc8d313badf467ce8cce4f381fa3ba4eef3e38f893badf264c88cce4f389527d182ae28188b632e88da3ba8eee3e18f763c88df228a82e24f293c61fc87ee6798d366cf5f4733393ce28188b632e834a4f489524f281fa4f188da3ba8f863c88a2a360885a21d93d64f09f432dc8ca54f2c1fa3328cc228188b632e903240d89522368eea3e18f2228a8d8221693d62f79f024f18b4621893ca7928ca17c9df260cc93bd7c9df2640c8cc27d086da4ef5f430b28a2277c869e090824e1695f3f1b8824e77c5f3b4f49f372869f0d7ccc7561f2479b1e69f2f3ba8ea33e18ea17cac1fa2365f271ad93bd7c8c1fa0b95f1f3dd8eed7c6c8da09b9f173ba8f863755f133ba8f863815f0f2639edd7c2c8da3bb8f7637c82e57c1c23e0a65f033308cca2a35ee33e18ded7b7ca1228d5ebf0b99e733808f8e37a5e6b08d9df1798ca1a7985dd72608d29617c96a28a437f01b837d614c11e79a584b2c58b12252582f2ee8c1d5f3c08205a57a72ad8b85586caba2e14e3b2ad8bf9387ce1e3da8f522f344f713d9619385c99634a48e32388e19117d82e05697ce1179ee25fe45132c09dd5117dede7c0984a6058512605815a5f3848260b840a0d485de17897a66179e72614837e3858f7e38e845e7af585305698525f35f0319e9edd7bfc99e0a758532ac8d366145ee31a09ee17a4cb0e2ee9e920f65efb2bd8c1d7bdc11214d84617bcca0e23c5ee317498397b7d83a05697ce174982d)) (q (ReplayFast.packedGroup 6 0x8018f263768d0207b8265340d25a40d948a81283364cea0421ded18e08882ae25d88b628181f27929fba81694725109fee3818e122d088d6236877a340890d816ca12815c98a28b5e4b0ab8dd27959e49812d18e40d948a19c8f93812947e28588ba463925a520a0063c78eca0d38f9224182265158a220b29fae27b816e06387d220994793e4d18e49694828018f26376903652289763e460532af873d813cc36208604b463925a520a0063c88b4240d8d8652260477c58269810d47e80fca0e25e8a2d80ed85e27e947580dcd0a23645fb17e948180cc0962b69eb1807c7d6208600727f985d40dd0367e2c98245d8cce8008d262da8e6a2859f89800cb7e3495f8b7bd9f5d7c9c93e34c5ef7024873d789ca167d75037496918e51f895e28181f27bd903606e94767898a2a5208336229933a51c82227c6c71609a9e3b7c588d540ddef6496918e51f81f2281895e45d947678e80fa51c87162358ef23be9e4236990361e4479780787957bdd25a463947e07c8a0625780c651d9e3a7898a2a52088a622b889a51c948651e87161d387d62358ee67b1ceca78f5e2751d918e51f81f2281895e45d8f222d088d62369e261c58cba51c9e932658b7e1f19e8724f8d2d78ed25a46381f2281895e45d9e3a2358ee62d09e563c88a2a52083364ce82ae0889e4b51082fd78ec7121c59e3a51c5e3f300882178ecb7e1f05e2751f918e1c481f62354f6b3da8ca1600c7561ee517711792593e3c6627e24f8701d807e23b4f832b18aca348893e1ee4f7f09180453ddc7fa2088eca3ac4f73261a0011cbc8ba1cb4f6b2ea9e493d9ca067c94f632819f193d7c8b67894f4f3389e85119c4a61194f4717ca0053ccca1e45d437f2ac837d3cbca9278e4f1b0d59ef53a1c36a7a447230fd9e3d116c406600435b0d68459166c36a7b143ab0d583a90d7c35e16643b30d583b10ebc3560eb44630d6846111ac35a11a46ff1bf87211c9c6fe1c948db22d88d9234c8b623448df22d88dd39cce8639c4dfb3cb8df936acf6a36a4e8f3e08e8d386cf823864f173e08f4d3afcf663af4d9b3dd8d993c0cf763dc4e9f3e18e9d3adcf863ad4e833e38f01392cf8e39247533a087513c4ce823d84f0f3a08f453a6ce823a64dcf3c68dcd36bcf1a36b4f0b3df8f5d372cf7e3724a4f3cc8a4d272cf162724f073c489c93c0cf0a2724e9f3c389c9243cf062434d9b3c0890d1d4ce9e1d4400f366800d0edcae60d583b57f1ca167f1602f267972d80ac34a3db45130d985117b6c36a7b64d8b0d98d89614c36a614581f2b5981d809cb0e5934f9b2878f990e5c3620e547371c187351d0c7061d04cb72308cb5079c8c607943930d883910e2c3620e243d70d983d50f6c3660f64a3b2868a3928cca1a28c4a2f2868a2d0f4c3660f443cf0d983cd0f2c3660f248f722e88f523bc8ba23b47e31c387e11cec7061ce473f1c1873d212ca1e2124a3f2868a3d1dac70a1da447b0da8479213ca1e21348472878845214ca1e21448572878855169c36e1695dd30db9dd1808c23e781431728883150c6ca220c6431f288831d7ebc6e27eb601f2c78d253bacd2a3499fce3398ee90c8ca220c8601b1b09fed805c75a25260131d588921f2421300a82117e2c22625a82727e2985d803c9962dc8d217f1c8ba3349fc5802c1f637b45fb17e9489801c5e617d9bc5800c29a0a881fe038417f288817d7ffc7121ef5ffb1b8824e1924ec33cb8ec13a8c74e78487923a88eb57fdc23e0a75ff37cb878d03ac0ea345432f0cb9f3d7fbc2220bf5fcb46881f252c4ea73dd8ea57efca8e7c08ce63485f7f2fa9f7d37fce8637f4f7b2848f797dfcbde2a35f772849f39398cf6a3985f672638a123785df336094855cbccee34c4da33688d753deca1a0cd9df13aaca221d588927d948d722d88d523ac1ee7d4472f23a872e2fe4e7b07b8a0637bccbe4f24de32869f7d377ca067f04b2707b8a067d4445f39e8a12286845e1919fbe46382222c9948a2638a2e22988ae19a947252189722ca9fee7dd8f912c9d18e0ab89767f28dd63778de23e18f663cb8dee3aa8f7a463867625d8b262849fee25e947e28181f25cb86ae0b95fef4638a1a28b885a229889a51c947a0339fd71d387957c3ca1a0d09f0d7efce7a28dc9922848a1a28d5edf7b7826e52b81ea39ac98239a5f0b2819f097cac99e34a5e0b34c8afe2524e7b1179fd6191948236094867828e7a510c6d25105e0b19a86564639f2a5154e7b5208d8252182ae39e94567ca918e088896a0bf9e0a3e45f2b33b899e34a8d327ca8b727ef4e7b0ab9de2338822a3828f7639e9e865105feb17385c20b95fe73829f8e1894d930038f1a3645fe32ad8a8d7f7c22209b5f4b22e8a167d25fdb1b39de17f5dfb25205fcb08886763e45fbf51c887651d5fb335f948923cc6c6778445f11788f24ce5f777908ddd3bdcf2e3bd5ec3286899228dc34228d427728682753b2cf8e3b24b2f0da9ec123cca1a23c948a09dc336) (ReplayFast.packedGroup 6 0x1e6c33207c8a0682a879a32ea0fa4f2865a4cd479b07c8d262c78b762dc86464cc866251680ce51788761e6533307c8a067ee8dd23758b422359332516871651753337e59e568218f4e4cc5347205a0a652b81c252e934649794694d1e0da843a0860cc9345843c22607c8a063818e0a7958b423768f1e23588da7ee826a28a8cba198878234986462df9491842cf2a20b61071fb94a1832c2ae3c786b6795a0c9840c9962dc87b983fcb020f660fb0ab81f228188da3d88ee61ab9e56806e01a1ba54af070834a52b60af3a08de97c4c9562c84def1998ded7b7c2fe7c488d952bdede36094ad7b7dede3608d7a52f5edf205a0a6070925e0cc9edd80dcab63545edf2819ede32e8d82467946607ca0aa82b5edf2818d82467934251981f282a82ae7f68e063828b4237688d67b7826a198a03619160f707e88d980de036523871652660f32ee8479205c1c20d28815830c1f682bc65a4f252632758a2d205c1c2205925f1ad91331b586e9205d1328299262499925682b822622d8ce283086ce27581f6196826e3748dda7958efe3c983061d2a0c605b8816216884a49760ef196826d83acd7e46960e735f9451838c11e11e60df35f926d836cd7e53060d71889f9637460d31c389ed833c1720be400f3c3800d832c2fe1b086e9831c9f628a60c325793c632e8b6d82fc7167604b6f08881f6196826e4f28dd226b9e567f64b5b2d68b6e2a347531d4800d82ecac62ea8a8d82dcb7e34c60b3270880580dc0c6098a0367a460af0cc921982ac22608883324cd60a7829919a25a94ad829c95e254919d117ce9a38841c311781c226493da070834211760a37d89f5e3538202827caca1cf60870ab9fd97ecc2ae0bf5df31da8949520c8d2293880d418ca027848a4e234505f2b48735117ddf21179482070905e418a0867ec609b2fa873d821ca16333a085825c756211609305f8f7151fc9be20154770ab82e551cc7d63a0525b2518299117c45e51c948251f89f6254947621d871628a8f222d088d607e9259823c08a822cad21d060872678ee9820c74e807607f267a07b2dd8d3181dc18a011607302d83d981bdf0628a606b03c8291819cbc635360631688cb5817c91a250829d816cb6a2a3445f77c925a1178b7a07080fe816a05e2de88aa1f084520248ada1d1605f07080fe78c605b266894222a87c9812c9460a84f2b3b58f296b1dac623660476b188d580ec9062095df377c948180dc71223548a326288a228f5ff32848b957e2dee20b8479b1c58a021e688d57cbc08a1cf5f1b2dd8d257b1e0462365e4b201948b3af8df5521cb7e2da873d51eced638347c77c987c548fcb9e2a48b362f4918f3c58f3945dc0320814f7f7cb88d120fde3620f87e11dec75621245fb1d38825070c1c221685fa1dea049045c11605a477b51d85fa070885a46383364ce925a0888a0a3df8a127dd9b4651c948a28b897225e947e07c877a7c64f7f51d85fa496918e0cd933a08881c245d948621e886651c947a26280fa8048b7e522897607b9e4a48f42530948f7d6d1c98e28b5b132468a2d17ec1c2216917652085fa51d8876218947251e80fa2dea0121f0897e6c481d202287462b28ca56c4c1c2520947621d9472216917603e85fa2de87c2218947a0d38eaa06387de071808a05a544308882ae0be45fb17e948207091766c494862dd947621d886251c944251e5b13220887251c947a5edc0fa2658b7e804544303e89968044b231c588d61fe8a4f3af8ef1099ca026d141c30998a4e0709476229947222b9486226947a46389725ed948a2c894421d3925a2829b126d1c7167fc88d56c4d47e6a2c97a4f657b729382667cd4a4f5208d7e293523f19c826d090c2420114a4f463948225a81c2099917641790625eda03a3c98dda29380c603980ee069826a08782224ce817e48f8315293d4825ed8a4e51f9f8a52259df0b28315293d48a49689fe463896a80e8f222d0917623688d632e87127a48a4e51c57b7463944307b9259070c1c2284826628e81c34639442070867252241c30999442070947e5ed99de2608a163339f5e6d1809208185b60779b115edd18e510867207a81c251f8e6a52247972b4873d070d482463896a7b181c251089f628a8f222d0a035070d48252281c21e554571c59a891e5dec627d918e25a826645d97b628a80fa3c88f2651c8b423a98dda236826a32e89061e541c37b1948227d918e25a944209980c60978a2a3c79e5649681c24ce865a7cf9455070c2ae78682fa04f816e070604b2848a39810cc0a20b5ec707d918d78eddce23885896c6c7d620954430999b1940dc2420794f937cb8791364cb0e0f6426746390365228672099925a463903652289763e4833622988ae226933a51d9472521947a08887d61d381ee09b9ec63744d0328281f27ee871678e4a4f1c5947509ccd92293426746390365228672099925a340903652283364ce918e08889767928271099d18e40d948a5208672463925a))) (q (q (ReplayFast.packedGroup 6 0x81356d702780d559ac1ba328565f5d7812a8968441150c09e034453f14f965e154970914fc54214f9669152d7425b5852a15256d75b597295d0d66a5de85265d062472589559598c0a2891454b154854a598975e5b356d714b8522599975e5b5625b2878a2202b8191895ca1e3096253313a24f2b88b35892c0a6153a2472bb83b115dcba6146811215d624306b845188fca422928d9d88ecbba2c38c2d88dca1e2ee8af630b623306b844188bc2ae27f82e188acf1e831c9528316227504940a2189405888cf0e38d4e3f044851615dce3e15d621f2c38d895d7ca1e288812a02d8191187c61e5d7971a10496a15cdc99e34c56bb17585de6fc461f18797361069699187c40a10996b9186c61e2428619886c41210798057a0c9962678101054c0621bf9e8205462170159dcd882c0c202d8849043c10e88262130179dcd883deaa1cf807e11447a71e99ea9882cba6146857e38fce3e11862070298ae67b9c51e15f9ee60ec62032908a4a2f461ff3a68db1693e1fe69385ea6eb61ff16f85ba67e55cb1d3886a209482b302887220a55af32c85a556ad5ae56a886a572462f078862e16955a721f887222095a556bc86221d95ad87ec846069885587dc9822858cce7d761f3306875e2115483255948187bd9026e384ca73a47ab01f8abe1ea873d87acbb22b384de2fe61e7136808605a61e3137a195877d0a23f08ffe7f0911586aca161d14037007803605a57d72b28ad23544ebb21d8eb95eed7d610483fa10a97b95f5e1aa10783ee5f561ab86a97c1876dbaa13099196dddb767209be61209ce56dde1da12184aa6dd61db6e7849271558c76319be665384ae73958c7876991212a98c5876c4c212d9b9d875c3ee0fe9b8d874cc865e961cf00e802205a61cb2b383916b1c9526b161c7344992d870cd1271c479b254879986fc3464f661bb51a8b8586de06e0be61b307c9a2d794ca163349e527d75c036e09c021239ba986bd8ce70084be6ea61ab1019b4d6d8db6286a9cb61209bb986ac48e1269b85869c0320855b6371a9c3e12c9b61696e1a66969bc217999f5696c5e21779a59869dd2e69385f66eb61a31789929867e19e62c848263e53d725693d5867c4961229b85866d8da70f84ae6d840eb32f80e9865cace0e36073020821526bca0a05382ed0bccb0e81c42df0b789ae0bc61932858bea3348d4d863c82a2698a29862c08e02588ed26cc1720c1482326c88217e2df8a381618725d826d85edf5e85e9f61860ddf6356617f7d89f5e077a17b024820585dc8aa2de87c985cce52161616f1f7804585acbae1f8616725f87c9858c47a2ee8bb2327615f2998b81856c08202288ed368cc0e1d387d63686157768878676240e703b80e601154630219461854cf0e388614f0cc86da1bc4ebb1c5874e27d8eb9852cb7a328431f0b2831d845c76206288497d3ca763355b0f03ea1156aadaaa7d385c616f9ab16aad9ce6c385ea6aa61471708621117c45e1bf50370b09035850c95227f8e067959ee22d08f1e0b888d61fb8a297fadfea1885213360921184fca9e78e613b2cd80d684dcdae3d061331f5882984bcd7a482604f2fc8d597dec2ce169424b7de8dd1090c24a0905e3f21e87d61d39e3d2c8c87a1f5a04e2c853334cc8ee584ac89a28e506308982224874ebb78490623ae8ea73a98d061e340eb25680ea2365fc328182267f05fef0ab9fed849cbf2354612329d8bf9520ca021c594817d3d9d616e99bd462c22a7d39de117fc8da46285fd847d91a1259c6136fde7636f611b3c787d63b28829845cb7a22a87c1844cbf214260fb83ea1168449c4613098d5845c48212b84aa6386113124849664060fb83e9b8e62b849e6d760fb83e98aa12d9b69843c48212c84aa7216107124849a73a60fb122848662e60f712084ae63d60db73c991a1279c61084c01208460cb023a0ab2b59eb14f4c9f64f45e172599e15829cbf213f5f730889f7180dc0921d15f8328087d60998c5e2c85f0735e9201785c95a25d91fd2becafe2be8949532c9f623654af254895e25591e9526d20625a95fd523cd7a551546b2aea035518cace13c9eb1517c18e0c5545b1c588d5511c6ce1b494c94cfc01611e519b2258a39465c4e62cb519311c8a8d462cef639b4fa715e8e3f38f8e55205de1651d421b0708816086834a3e983324cf4fa7829919a3e9925e5184fa708882ae3e88dd279588f25114fa307ba0ed086c1c20d2881652b81c208691a21ada0a64678fa244c91893e8c6b63e88fa632e8a063818b4283d4fa32818d522fa8bde4658fa23c79e563e9e0860cc91513e8cfa63e88a2a35f887646991924d1c9968039fce7e0479b7c1a0c5086e0a620581c24d1925e1e6420f086801a08346df1b78def1ad86e91e6c1f2281879a51982265168dee52f545b089865a07c8a064f28cba3498b725238d02526479b0708332070879a82a81f228181c235f946e4d282ae821a0ca3818a2a7b88b420b8a1062355333795a085) (ReplayFast.packedGroup 6 0x2487418e9c91a2124f133c48e358e8c8ee1e59f61819ccba819639f06f81d205b885a2094f6f2848f6d8e6c3f659863970db836a1a663935f587458e3c08e8cb47931d3885e1e45fe708a86c623c83a27f9638b1b494d18e1c7723bf638321d9559810cbc68b084a612f9c413e1c74e81042eb282814e0ba48d31c588d282047331cc8f86856a18a0266083217a0818dfc8aa3295b1b2189b19256c66e50548d38d6895a28088d18deccf68055fff2169ffd8ddcf860a763732b287358dbc89680f636b2ef87e17bcdd821fd994925ec97a7bc5e632f18801778c89a7984b832ad8b81462c2224629de216f9f918d9c892594636321981728c7635f21981720c2947a8c7635b3b58ef18d5c0868cb635375985ea6f55a4f6939bc674885c669763172c3844d33eca6e2a08cfa8c54513110851211462e329b870a29e870e8b8634f1ce87367aa807e2af84513c1cd9a3c14b935f587351ecc7b22e4634b023a3310f1c5a22ec8bf611b83c5298ca6229f8bf9848d6aa77749a7296a121203c3620da84f90f1c36e16783c5200c802269880d8d1dcc216f9ca18d0c91e248864d814c7a2814633f2b3839575dc91e248864975bc89a1f856b37339d6e3139d752b4cad25ac54cf1b494cd8cec91627b63372b18aca23d496f256896e56c63332b39eb181dc18281d632f2b583958cacbe22a35e8f2479e8d8c9c86256163231d587dd7d3ca567d3472f25f872d8c7cc0a84c488b262888a7cc547f26a947d802ca02802631b6e8a10671663171c288be25252ff4bf88624b46313058816601152ff21788764bf630f5e98ab65855c03700a30e12c8482727630f747849a718630b64688ce61e63077379b961319cfd0a6c91224b8299496c91e49663030db8366193621b7379cf22339a313fcdcde73887ea73a4f7f1f287be2af87453a7c8b62808e9d1e3cff23fd8045037cf7e1e340db036800203761e7224877928cc89a28c891a248884a27a8315516ca0251655ab0fea2053e8c2263e8412f275812d099c9560994f832ad8f81337c97633755a756995a9874c41a8865ac727d9ac55aec5e65ae6107120a105526de16526547727f94751d0cad21d061bf2bda1d10dfc11e87943530d4837d811c95227da0450cac2360ca48e725e88e585bc99286f5fc72849b453ddc97e7f14763214884e1d8a16d0cac32a4c8483f27b812f04b883d345c7d63dd4cdf337866634562ff0c982360a8817e03862fb1f595c98bddd5e64b87f675562f321588b18bbc0f22e262eb25e8a0e7d75dc31c38a7a1c28a6e226a2e92e1c7061c28a6e297898a22987ba1ef80fa2e1427f09f894976fddbe7408c4277062eb30788458b9da5a69b85ae68162e330788558afc9a225257bb22aa2c51c8d7ba8af87226d6840e5f962df2dd844d8b6c6be1be62d71a489ed8b4e2ce71d84b271062cf120849a7335edf2819edd8b2dcde66a851671e50f71c181ea07b88ee2618fb543ac85a84090e7439886221d90e9439d0f621a90e58b1c7061c280f626687bd8b0d8fe64e848e63762bf5ee981a6e783ea70561031c1870a8405bd33609bd1877c99e22f870a33b823e252479b1e682fd7b7c1fa0ab9edd6f4ca8e6f490d574dc70687d5bd32a38d7a4499bd20cf870687d925e3f0911607d895e01090a21698226196826e3749e5642886b63ffa1de8218cba40993c61b69fa174ac99682d5bd32a3a2ba4355bbf6ef9d2a6f485ba7585d2b16b85aa6fb5bbf6ef9d2a1749d358aec6b61be62b742d871643147df06087de2124b231d38a0a25c871607c88d60998ee63b28b21600c88e600605b2ff8b1e32548e728388ed1d0c8e61d0576f2d5a0593d8c95e3d8573f04aa0f15bbd64a5cf91965aad76e5aa96ee12a96915aac4865aa576f5c9969a12496dd5cfd76e8ad84aa131973d8add69a12e96c18acc08a8abcaca1d162ab435a2a735f90e18a8d58e8a7cd7e565629b2878a228a5c0120058191542e2965428d7a541629735f8d82543577b15197798a4cc0e562519704791958a3c36e0da86a57b9d69a5cf849a5b7445b0299ee50d5c35611661cb29984795aac4825aa576f5db972612c96a95c1c08687256b30228745584c93a245a2760a647cf5ac893224d893a24596121f3565b5c1963212696595c1c49613297058a2d62a5a484a65b062875c684be5d9627f2c083cd592e27e58e964a12a962989fe27e5a684b65aa628310484ae191627f12b84c25c94ebb25b8eb95ddcac210f96a301e8391585ca662fe56131329775043c48a043560b585960a5a68416584560b108840a58256175c696a2103961589ed2c235f92c989dc1ae0a744672a9846589ccba2118626f4c5a26b35f931d899d4e235f94e9898cb0e0f3625f02d83c95b4c1a21be568b187968a5b4971a0f98416897568b18783de5a696a20fc84225a2974258256d30f783e2102840e5b49742585625f0f7861e5b39742584625b02c83d15d7c0b20f2574302c972b2c083d15c2c9ce)) (q (ReplayFast.packedGroup 6 0x1c587d61d38ee63bc8eca7908ebe2098792784816e031813e06f421f549821e948953d087e51a471896a4aa89fe0878dd63769ee22d08f26235a0064ff936a88b87ee54c53ff54993231ada14d087e51a47193fe08782224da932254953ff94691c64aa93fe3c9a006553a50654d554f94691c64aa896a09a80c64ff8f26801885a553936a06395260cc81cd553d2aa37c8e0a0ab82fe51d86c21ab86ea54953ff94691c654993fe08782224da93230cc93214ffe53a54b9f1e53292aa27fa51a471896a235871232e9fba09a80c6553a51a4719e9219a93fd94edf1e516953194dcee63b2a081783c34a78363cf281a3cd0cec33a4c8892294b42e328181f20b865332dfa50194bc33a4f6652b3038d75553cd0a553652728589ed948cd7e910954d947c2360c999dd92ac34292a651b9129525945ccea3399df50c0c6d20c065132748949943c9523d9650b12f9841941c86254c601b0aba019940c9961f2483b20e8c25916ca9a916400b2bb8ba614e80093c6c3867a69e5a2928f1993fc3b28888b315fedc921e197f94cecbf292e521b21da0c5454e0fa13e81c137bd152486933637b93414cdc34a6a24def4ce81ee37b8d7e4d2825a1b5a4424cd820e086865a67464fb16b9d4d93dc36e0da86a9054c78605464f31299b5d514de3620d87e1513ca1228b544b51281c20d2944d243cdfe243544f3db9f3651394517e7ca127e764ef820896227e8f2977ae4ee77a9d9230d9d9593bdd9a7698c6276a610793ba10e8419c4593bdb8e6fa848e6da64eb25782220ab81fa23a9f721769edd939ca1635563538219e727c85a5f2bd8baa6f44f476978f468d445ef17b9bad938c5c216e5d2374885b61789bb1748dbc61729d21825cc168255f232819f21937c99e82d64db0148a961e188ce1c9a3f22ce64d71488c11934ccee19264cf1ac82e9932c2c6808807608564c721f8a293cacf2a28a430b1d381720c28da1930c0c20f464bf089866609b64bb1ae8d5992dcab634964b315e8e5a38ba2498cde33623d9f6225f9f2d92bc7ea1e086fd1cdc7a21cd64ab2648a3d922c47e2fe63bb8ee8d7a92264a767786e5928cc563208c6e771649f1379775926daf60f89ac9925dcde6f783e27094067925806601b9a71925d9fe01a9bdd390c17a3738e41002c3b20028461924c3367fc6057229a0558d6d45a8d68825242c2c20c5423b2268909061c23a0c981860c5648f1f68855922cd7e56663bb8ee959d4ecd3b235e93ad921c9f627e89fe4ba64830d88366110548b201948a0bb61b70ab896627fa1b591fc33e8b6543b91e943e360943991ecd7e35e943591dc3362e561ff2a68786036a1fe1bf64738cf85060e2646f01ea46b2b08395919c8c622e82157e9ca168649fa63535d6701380d574eca922b9878a3188b3574bca9a0d586fe3a38e2964fcd8607e8efa37f82dd619d93e619473325f87316f0e0e651245bb16e9bc274e85d274b45bb16e9bf216b9d6516ec5aa16e9bd5157c3a21574b5f33a8ce62a39f022d764631fd81570428155904c0a614783b187bdb8a6f283fa6d45df367e85ce6f5593f64f9df212a84ae6545df364f9916130a1ed64fc4c613284b26405867619993e62b84ce87b593f12ea411619dba263284b66fa4f97619852e64f4a336129df126dc1da081490b0638a320cd89d6276884a25083150c2c9c626d984e0c248330c18302241890a27089c620c8f9635d645f0138a921fda45b1e186fd915c4de8cc5a5f6979a6e17b99f9914c1fa913c6b2621644b1ada4470cf86f9910ca1633393c5513cd7a513643f2ef847990ec1f27dc6437360959190ccd82549630308f8cee8c0642f2dca02d863ce0e8638ed623e882d8c7c8668c74a330cd8a3104bc9ea04b4f832658f81532c952532606333ca06125bc96625b545b25594597e0c86e7e060a3285a0a1368c85e3684d032578d012dbc95e2db5ec72579ec53a8c85e3a84b232198b2190acb523485f272469f25909cb0e60b53d319693d1908c1f66b1641f2dc8d25906c74e905cce27f689ba3bf641312f98b9903ccea34c640b2d48d318f9c67a194459f16786494f0cac210d93c18eecd8256846631988f4d220c8828ee9561220c8828f964075db84513e3c0ce3e34b5f2d78d25900c2220c1632319c865e46e4b63224a3212d2cb622d28a8d834c8be83463ff0a1844d8feca5e2a08cd58fdc8c233563f33a38f3987cca1e87c93cf4f38a8d863ce0e7958ed63c7a18d8fbc1b632963eb3568d562fa8cd51d7c75e3cc53d307d93d1802c22219ca0098eec8828ee63e721c95558f8c75e25263df1ac89ad8f6c6ae1ae89ae07063d71ae81c13dfcf7e02487bd8c9c6ae51d604b21fa325247c91e81263d330092b98f3c1f223663cb04f82dd39ec22239e639f04fa39d39ec67239e63c71ac81c18f0c01e00f82053a7c2f211347e71f98e9d366cd9a3c963bf220887e55463bb21a95858edcd7e50463b3077a3af02382158eac71643e4743) (ReplayFast.packedGroup 6 0x24d892a2ef868a27b54972fba329524cc72162528335f950549fc22683b527b49e927e1c59281512d8fe62d848263753ff2dd8c9549ae32e34952675f283f66d551a7110a0fe11451a308d95353e4cb763294edb0f99cc937bccee81e48a37b4a2151bdcdee0708f9237b8a1222886f68159491228cdee6b58dee2848dee28e88ae1bd8d7a37b88a222694a52e5c1f251648a31bd81c235e91a20968eda1d38dee28494be21691a649a8b96282834a6a29fca52c945a2288ee63bc80c63b28ebe4ff51a7468825a37b8a1222b94bd468c6f637b91a635e81c23e491a13b6cdee6b78eda469cdee469834607051a77e78ded3b6c6f637b8eda52c81c23e4ca1280a4edb1c5821a2e58f6e37b4b9752786f5228ca0625c8f9247146f71bd8dee0cd86f637b8eda1bd92664698dee6a294b622894c22848b96525823a52a94a22c8926d228c6f649991a637b9a8a52d8a262289496528944a08e926e52a81f236c4da333886ca368526709d8ded1bdd2661bd4f670ab8f654d2c8967f1526749981c11bdd34a37b86f652d9adf6a29ad70d281c11bdd4a21bd94c237b88ca070a16e0868a122e5949652f91a649b8b2222694a91bdc8ca37b88ae92a926e46981c208686f61be86c21ab8b25340c2223405ac3862a0a952fcdee80f821a28e54670d983621114e932818e0128cce9228c40df2558716217874e03753430ab8f61499cdee7cda16e18c8219467c6b635642ff0ab947679c82fd37bc1c29128ded0a9c2a61aa505b32c9dd1415ccea2d18d313a6c94677b80fe34d9e313a5cca682e8ca13a3c22251d826b7d58269198c2261984def0708e9a8ae821a22e8a161ada4423568e8e4678bde4169bc24158dee1b194be1968e95416ca221b682ca27b86a204d847937be2ba086a4423a6919e196a0e625a90561b18ded415d3424d2463328588ba87d8cce39a8d2677587062af80928f0893633a8ce626d86322a34e9b3a6925e5194e9b4978e9937bcdee49946ef1ad86d61bb4e9b3a690564168d820879abe086a2b96afca162608cce3ba4ed327f82ae81b88f13a9cea63b4597b016a45965ddc221049c0d629c33e1bd585b704999e14d9c453a8c7163a8473b0248739228c8a27ce8a0e08657af0ab895e90e57ab25a8fa1551ccce939526783792653a6ce9a519519f83a919d54fca6a2e3546f07e946d527cd7a527549335e949152ccd7a52c54bb865872a354534335f934151bca0603a4f3b0d2a1293a6cd7e51b4e97467926625d8ded3a3ce8e52f8d825304e8f35e8d7e52e4def07b8dee390c2ae7dc4e3722ba03d36ccc0e54b4d0f27e8a2918cdeee353406b0278786035a1362cf405382d805201a86312cec08a7b545472af9f2d11ac112151881a390846901ac06a014848e2b69af901ac052123a0b66a9806a014848e6c080521298bc654f8aa311f98591c9c9867d746331239aa501ac06a1df878601484a6123989a1c997ad01ac06a01484a6123a0b618c9aa6363989918cc05282d8632012805a0f78aa6129848e11f9aa65eba0aa10c8db26c29ac26bc8d0e2b99e06796463301484a6123a0b611f8aa22b99aa66269ac2021843282a9af26c285e616d9eae6729aee29681de7748632085820626182a12a8c3de2a98052129848e82d847e38d9aa66268db202197ae82a9af26c28d0e9368b3a2a899c938dc3de38d80527968e8e3d08dae0f78052123a0b66a99ac210c96d65eb4e8f0f78aa63178b3538dcaa638a9e9238d4db3626819665e472706c9afd01ac05212384a26bd40536b5a0b66a88bc611f80528139aea0e2808e17999c5014e0b66a88db26b78aa6014876e0f78bc611f95466b4953e021a0aa6ba9eae2b09ae23198d0e2cf8f3a3a3806a671872603e97a901ac06a7a24db382d9aa22b6c47e80c4aa33ce8e8e1c9405382d9aa22f1847e551953e021838a11fa0b66a88bc6551953e0219ad282a9aea2a899765ea83de0148f562b08ada6b89ade1e18c661c98e963d098a62cf472701687861c988ca08580325f3405382d9aa265d97aa67180527aa9add014c3de11fa0b66a88bc6551953e0148e9a36c9ad609880da1e19ae2616cac27ab4053014847e82d9aa22f1954654f808682a9aea2a89e8a1e1985a6b8597782d9aa22f1847e01e97766b88a925519ad254f8c6682a9aea88883de10c9abe6b58ae63438b323cd8386904819665d622311f807a0e260b712c849a6b4604f11f8ad67ab954654f5e933a38f0e1bf8bca2cd5e4301fa09d781e2222ce58a73439ad5627c48a6b658976278486625554f8fc8b3d551d54612f84a66b455476b9848a6c1553f62698a6123989554dc0f278147c726587c554cc99633ba0b554be53651655271afa04d4ffc74e1f5a39e784536b03c81bd23fcece3b48b427e388fe23652ab1f5a359471c1f22354827285879339a8cce87d8d4e024a09d087e51a47192aa07b92aa087954628495260d2a0564f69a8a28e952e253953e216889a54c8a0654d945a)))) (q (q (q (ReplayFast.packedGroup 6 0x65d840a1069c1525bdb526d384266d649670f883ee3b648e7620989216d987d1e3caaa885466791e943d0bddaca6bd85226cc426f03c9efd00bc02e1e38ec625b878e19982f600b826e29e8a6e25986b623990fa4198bf25498d522858cba4458c2e4208c9e30388aa23490ed259d0d642d89661f588623438f1e3b28fc205c90713f0e03a86d496f1e386660bd802e09b896e3b1cd7e3ff496f25b8d7e43e496f11fa1ce0ab87060088a5e053896e5ee9b0e22a9afe78583923b1886234398c23c89ee20ba84aa6434ec70088042082847e87390d64458fc21ad8ebb07c988661e84aa61c496f25b886221790ed25bc14e11fa1ce0ab87063ae8ec6285896e40a8d7e4459afa3d798a207c833e3f0502b35f90ed3b1c6b60538a0a1f58d5a2f188063b18dfe9334ebb0ab90d642b89663ae9e1a4318a1643d478f199826e2849f762e186f6873a02a22b8fde42d90ae053885e69646671e3802e199900b35f911d1e3c02e35e8a1233f90da85b91051b7cd7a436466735e802d0bdc8e640290d600b88e60bd900a3f0878e3ee8ffe44581f21b790a219982260b286da1ad869e1638cda25da4be3749f9618886ca420500b402878d0bdc78e288802e33f823640a89920bd502b1e3832a23990d53eeca163ee48e735f802d1e3c02e6dc8a1200b8cfe1e3a3fa7b088e51e3d0160aa8fca28487068ba8d5640886ae4f5402f1e38a1240a802e1e3898e09b8a2e40b90c67b088ae2298fb64368fde42b8b2242d502f74d802d40ac02e783878d409e4ba1bd5017286870e22f8a1227b4cfb1bd8b8728493391e3cb864358cfa00b90be1ada4464098ffe1e38fc293a90261b49081402ca123ee4cfb2e1802e09b8a7a29b827643582ca0ca86da0cc9b3e3f090a24208c2e30386ca1969d692e1c02e2e18cfa09b90163039009405c26e4c88a822a28a5e2898a7a29b9bd21c190da87d90ea42ba0823b291a1402d32241c4cfb09b8a7a29b90b630b907a30383321b69f3e6cd907a1b290952e1ca2629e8a822a28a6e2978cfa2e19bd243f4b8733e826e2e19b9221888324214fc703d9e3133ec02e09b90ea4398fc633e8c0e4024cfb09b802e43a90e633e9015406c42610697c1405c83241c4cfb43a9016258902a3438f1e3c89e563b29ee28be817233e8fd23eaa08662986d641a4cfb33e8fd13f1cfc6406a4ee40ac83241e501b43a901720c90753f1d0ea406a4ee4054cfb07ba3268064c23258a0823b29ae120cc17230386d286388312e1ca2640a482b251a07d1bbc6c27ec432f05c83010c7cb2a7f5402f0c7910209b86ee4498a1a264882a43c885e00b902e08d82f70cb8cf900bc34209b908a3f18a7a00e8a6e00b82f6064998222b912a308998520ad7ba2e146ef401831e414902e0ab826e440831e422905240b98e63f187d6438833e1bb908a29b802e42983da23c947a20a50530ca90e13f1c16e05ca51e40b431f09b91021f58a6e00b8fc6446912621890068018f1e7958eca515908a6f0902e7cf90a60f6882a05b831e1b690e120ac706572882a43c912a22a9b0e6b383a24145bc308882ae83354573f1910209b911a4498862401a0063c79e56515833240b82220ab82fa05c9089515cfc6440826e446912621890068018f263768f1e3b2834e42294565ea90a5515dfae05b8c0e84c511b40191026f0912a446885e515511b38d88ae44694577dd90f1446cfc61c18022010911a08281f25155bc33f1910230c8b8643c8b2223991196e4ca7a2a08a8a29b8a5e2899bd1380c9fe3805b7335f90256dbdc8a71784aa6df5b0b71f9c5212a9b71661cc0a6615b030c9823678b5aff25f87060088042285820623b5afb8ea91156bccbf21bd5aef1f5885e28282ea0539e496bacd7a4385a5b1c1a03e8ad995d171c5c669685b61729df16b8cf1e34358bf6f4900140aca7a2a08a8a29b8a5e6f4902952cd4b26e49b6e12298bd6b7c93634a45ef16e953617b9d2154dc5ba1769d21530e06e7ec478f1e38ffe28190bd1e3c9fe27d878d468d0d621aa22a43151136f490d9443cce235d510b0c991a1343c86234350eb22aa10142fc70687d91151e3c706008804200e802e87d878d239c706008804208188e5426c2ae7d69fdd09bc26e42f501f26188ed3eeca220b2a0d109bc26e44490ea09b9112407909a3ee501f09b9112096901e441c6b61c180222a080422978d5608188e633550eb284901d426e16e407cd7e44245c7696a2e616c85c66f5426f09b925e4264fef10fa46d09bc26e4428fee85b8fb93fbdd36441826e4428fee281898e182a52e40794c293a426f74d826e3ee8a2643a95363c79e563fba0860ca901d09bd1062548a2607d8226196826e3768f2654d90eb36090ea4435ad70aba14282159072a08a8a2978a7a29b9bd1639c85a8b190e554dd1068319109530c6ce42654bf27389d22be54b72e78aaa2f39e7a88554b352c84ae1259c4952cd90612098e552acbb27b654a72768d59528dfa2356549f) (ReplayFast.packedGroup 6 0x6dcc8ba949571b22788492d7d71a6dc428f26790567c08b5e7ca427f0a3a46609f5d6b00a80120855baf7289bae12c9d2551bcb1e51b5b736dc9b8974dc08202185c574bc9867185b077e18d296b9c87a1c58801512c0526ad944a6c15ab70149ae5512c4826ad449b5128499748c07a5dda0aa3495c63285991780c991523dca1623d5bcf12f9c3d6e0d8de61d85b26365ac316d9a0371898f612f9c9d530d4c212284a669054c361e848e62354575309455645dac27d758d727f88e962bcbaa3219ef9126d91612684ca93c449b62b849a635571b8b497195d9d8ce1229b815c6db661239bcd5c4db5a1239a015b0d6c258a971212c974e16b97655c4d71a16b97115b0e28674896c212f9699748c5ae132974d731cd824c75caf005a1a572ac11e5f3569f16d969d5c5c4be5c55b9311584826e45c5f08fa4d1716c0320068169714cb467c05c4b12f9bcd708c48a67b5a1b17d9a2e1209a19705c1f66e75c0f4518d824525bd735f92856f2c4367a75b9f1c588768115b936dc85de685849a6905b738b39c416d6da2668584b267b5b531f590956cfc22225a8ffd6cecd820875b373fb8d251a5ca6a1a559d76cd9b166ac85de6755b376cd9aae17a99d16cdc5d217599bd6bfdafe10584226e75aff732840e6f25afb05ca18d266c99a80459175129ba271684966455ae328c864d6b3c47a43d82d227b53d70ab93d56a0ddde5f35a5b6969a8272f85ae6ea5a8317885b66e15a6f63e85b66465a5b7359b8a1729ca1681dcae73185b674359875db8d25660e2ea7bd897965ddf22643de1e516523f30d923d641c6121839ca9639cd1201a56172949615632d5be1c595f9630ccc232d58ab07ea141629cd523568d1a628cd1e944588326587bd13bcace13b8f555d5c48e1458fa73e98c29526d49a7858952257920d5c3c1fa07b91d945dc01645d515391c91515c0c1f64af56ff19c81f632f9a6d5bdc67286156eb0298ae6147a4fd5b9c0e20a556e3023a4695b6c4fa5a3e0fa1bd568713fa1061bd567760284067395033267903158bd18649494322c9932d22fcb4e22f47372af8735583c52e15f43af14883ad45fcc422e787f62f448bf0da88c222f917d466d6a6102975545fcbb27f844d713586f53b8c4462598645249c8ba24989128aba37201f87c90ebc3f21838aee0eb42873b8968e45f8fee3b8968e23088ba24a89120a1970e2b58d32335428745f96860a1967617996e545fd6e65ba8ee25a398a259d917e58b808613aa0aa179970d45fcee25a388ba7a896da583917e5bf8ee25a396ea628967609884225bd919a1fd97021798d425c3517f5838ee25a398a259d8262244892e0a796da10898825b8843658b96ea3b8968e7a78dc213b96f65c087f645f56e35ba98a616c96e1629c8c2231892a24ba3e616958833b8968e2b096ea02184ea7ac56eb3b8968e22e88c68eb96ea62096e5628c8ba231a3ad620c5d659d58072b9a4115f9ca9e0fb8ae62cd57db148a399468c7864684ee33b896e55eec07e8ab450314086f53b8c5d217785e25ba96765c397063b8962d5c1c0829194ee31ae8d421bd84ca5c0428722e88c601d82860824887244a3391bfc6fe3b888855afcaee8928f1230456bb1219951572c47e1238f5661d552754995ca63584a264055cb13384a671155276459c5a1279ce9530e0428b0848a71d54578109ccd512d44a12b84be1229b79512d36a632848263c536b12384b262a52ff12b84be5af50fb178a4f9422ca522958c1d421c5ee19e85c5420c9567e6507f1df95653d1c9d621145ef3d1907e5ae99fe1789a8116ec5ee74885b917be4e217b507f3d196ba17485da681507b0d48ec67624cf333c9ec941de30a642507351290726e2848a6d9507312b84967104fd33f49d163179d193f4cc3a3119d113eacfaa4da90893ead0fa420802e4218faa41e888e41d885a1c1a1f641f871681181fa3f44fab41c92fe43e9082421870641e936a422a1f6840907e41d87166cea0460cf8faa07c8fd14dad0fa35f90814bfd08643e908241e887641da10235f908943ed086284a02a41c508743e99064214f2f2a48ae23cb918e2cd51c7281a4e9468c05a74b519b016a1fd42fc74e42f445f01b845d150c04e15040df28080dd462c33e4da512725791c5446caa692b4c2b1238c29445c95e8f351071f6a095440ca1246650ff8b8802d43eddc200b412f278812d13cc4f25c1413704da36943dc13690f50f33628a667b650ef19691890f1c68e0f150e71ada3d942fc9567e050a7261a0a1428ca264bf50972809f1141ac96a7f7506703ea175414c08e081502f10ea25940accea2c097353ffc9fe53042ff08a82fd3f0d866142c50a1bd445f2ac845e0d44edb022a2b2859a09d3b1caaa7734c2b145811289c496f1a19e35100c40225b8c2a10984225f9496f10097da703842a7084403100896e0fd83fa60c496f10098061019cc9100c3f210083fe606496725b896687b83f21009b9d25bc96e)) (q (ReplayFast.packedGroup 6 0x3da930626c928e2189af92e1ccc62db93111f7c0421eda2ba0cc86b61bb8b861f78f0248e900649b8bde0da93d24c48cc625f8b4a71891966314f032f78bea0da8b7284089967e18d311f7cb8601087b62f78bc68ae83321ad86ee0da925e3c087de22fd2f648a95462db92e91f7c0421ed925e8ae86ee0cc90621ad87de21d92262db8cdd1f7c9fa2f7896a0da88be28a8f1e3c88b423f395461f790823fd912d1f7c96a4b588b63388efe1d287de11e512f25a89fa28a8f222d08bea3e39082492909e7c68cc23da4fcf28792e2420931222e8a166b34f03418896a204802e36689fa4288d0e1f586f63c78f227958eb62018f023f39c5248ea41a4b84fcf74084b67644f0374384b67674d9b4bd92ce551886a3664b87497a2ba1bb833241886b625a885a22a889e22f8b864bd92ce5518d9b1d38ce292192ea28a88b63664b8725a86ee1ada2ba1ed885a22a889e22f81362f7925e0cc90623438f1e9088cde1d38b86795a41648b4cdf4b895464b548bf4c192e64b4954627e92fa28a9e2a42047b78ae86b61bb896a010925e3548cba1ed885a22a889e06d81ba1bd986622f8c962c78d5a27c8a1628a8f263c08fce337a422427d2d64c48f8e2dd92493f3d29a4a5929e03792a126cd23a4a389b24c14ebb29d933e82a48bf2ee8d522b5847a0059b820e447b7010836a3278ca66d38bba5cf946a61481c65dd98660868fce3318a8d1bbc6b61bb479f5dd8bde0da86f204088be2d39f7e1da8cc608689a259289491bcd7762d287b61e788c2331894a59282191bbc6ee2f78bea0da86f22278c9200b81363ae90237e186ea34c8d261a48d3e2214ebb1bb8bde1bc88aa22781362e1896a27f885a28a8f1e7959322010820e1ba86fa1b0847a465821a7fb80168cc8eb92e1c0422858b8611e46f31bb80421bc86f62f780424658a1622e8fbf11e80166b3a33259246f301086ee2f78fbe11e801600c812a08281ca086a3321bc4ebb4089df20538eb9408cd7e4e64fbf46586ed1bcc6b207b99fe68c84ae62146ef010836a49786ee3eb86b64678d5227586f23278ca66d38bba5cf946a5c69dce2a38cb211e98520058fbd1bcc6b6354885a6cf86c252886f27b381b63f5d8660864fbf82a98660869aa91bbc6ee3ebca164674b87005813245d88868e846ef1bb86b635446ef27f896a4978cba1bb8bba327885a28a8f223c98b4237691164c88fa24d846ef0da86ee1ada14e3ef46ef1ad8cba07c9ac62168c9e010973e27f925e2e1836a1be83321bb4b8707c82267b180c683881c5010c36a4978bf21af8d5232ea14e2e1a4ba11c89d627c8a165268f9e01086ee3eb9c663efd3924088d7e4ea9c523298c968df889e2ff938e308939d3ebc96a8218e0a3768fa11bbcd5232e86ee4d8935e07c9ac66e78d7e216935a7d0936d1bbcd5232e86ee511909e6cf8d7e21695427148ca51bbc2224458ee61ba9e561bb40432fc86be3548f9e32e925e01092a23f58d7e4ab9c52329885a90840432fc86be3548f9e49786be2fc90623548cba5c28042830922d010cd5235f925e4188fae3278ca66d38c2e8458fbe1c2804240182566294fbf32e9c522db9e053ebc6ce35f8ce225a885a2278a2a00b8f1e7958eee7f6a40226e89c63bf8d762ff881e3259c524c14f9f3eb91363e7912e35f914e7148ca6216889e20c91413ebd25e3ef91aa3eb91564578ca67148d7e472515f216889e20c91bd3efd15e46b91663ef8d7e4819c52329885a227883247d515f32e94ce45881fa6b19b9e35f885a4579f4245c54cf2548cba08a86ce7b7549b32e925e53391c247f914645a91ee46c86ca821822a3818b4242091ea22a9f425269edd533ccba53393a24d99232719c65a7f054cf32e94ce4a98b6e4c254cf08894ce3818e0a2d08f027e3911653e953a5739c661988ce250b9e2e22a889e56c95e625c830978bcca63e48b1e33795fd533c2ae7f694ce7ec57af50b932a49397ae4605e1b28090816d9db666f19c721209cc16d9de1a71084aa6d95e1b12484866e25b4f3278af63294cc72858cc63555b4b6d29b4e1219b55701dc0670284827045c0712a8492701571b1c2971a00b5e1708385ed781cd7e4c45df335f93a977bc47e1ac81fa91499fe8a09a31719c6d253e4fff21d8ffd3dac89e3da58f783698f6656848a72358f712d848663d4cf32b5839610d83628fe9f4e607825233c864d5aedc665ae9a2d719d6ba8d15b9306e8fee32956bb6e485d65ae5b9368c85aa68a5b832ee8c8e8c58c2d6d6dcc21799a31648dc4617c9a1563cd8f264884b671c9a1e1799c8d648d8de63885da63d58f3122848664b9886179995916fc5be63c848a121992e64885b262158f363c84b66e058f371c9a1e16c9c6516fdb5a63c9c4670f85be6855b5b63f98fa16c987963cc49e7309a325aec5b272955275499b5a63c848a5ae58f36d69c8612d98f16d6c4ba12f848e63857136d69b925c499f1775c51e7025dcf083a3c27e95dc31799ab9) (ReplayFast.packedGroup 6 0x497810601281e21bd87b612084aa00e9b7630c89ba22a8ca227ca26270149f31048a9e5f98f360e1980666681965fb80561fe49bb041803a497804a07886f66dd87b6104848212a8a9e0868bea30c9f2e71e806e26e8ca28989c061fe97e65fb8f360658386601999926ec1b66b647b701282be00e925e041804a07886f61f7879e0159b761ed8a9e0868bea30c8ca222f87fa70183d72c383d6268c012009816922fc76e1e287867cb9cf51fec0a22b9a1391f7c1ae1be47b70fb841e701975e1e7d80a12497e91c0ca9634196e9078c10649781e117ac49212a85ea68541e307886f9012c03a012968d078c44611480b23649669012c6fa04181e22b59eb201e94ba80c804a004925e7b3a0ca0f7803a30c844e36483da3288ade06a96ba1bd87021e784b61218f9663b978263a98e6618479f095848a1e6c51a6554257722852e66641e352e81064978d52078809682788aa03ea14a3a781c5078cd528d281e101ac05a01a41e352e9b0e354810623d86fa349834a0cc89a21e681e2004a331078c03a4978d920f68ca22c4889e4f189ce27489da28c86a607882551e6cd5252e810611380ee8cc47771c397191d8dc56644849e7394753737990a1279c4d1c0c75212284b672097ee1c09c791d4c75212198ee5e0870263a47535e3994665387031e18a9a10a8b3616fde66161446b12284b6720438f5fb9c8a04ad7da70241135e399565f698d1041c1061bd97760d8946a00e925e0e39eb27aba0322d38b76006802202395267df8cc604498f663c99226d6849e61e98fe41d97860988d0a481411356b85bd041c03a5a3812a00e86fa06681ae1bd946a30c9b660868c86041846a6e39bee6da9be25f2999214684220278112206858605e8dce397446b1bb846a12085de7db9a3111adb6e71197ee666840a027805614b85863968daa035876e1e09f2e71e410717486f20419b5e6e9998e5f08ba60278469041c4866df97be6628422027852e20685863968e5236a8dca05e810600197ce034826267b46f36c284866e646ef71f848273844a36ac9ada1209af50c1c70a1c3884600b412b04a82bf06d86f90aec6f6086e10608682ba12184ba6de42bb6e884a26d7421b841a10e131a31904acc9200e80ab54986f500ec0aa00ea2ba1ad834a0cc8d5246789f22859499010c04204a98fe12e993904ac4ce12d9ccd010dcc264b84be757403b8ae804204a8a1600e412b1ad86ea1a383322f7804211e80324978026095812a00591960d28bea052836a082821a0ae8c923218b4e2dd81c61d88a8e92782be1e742bb2f7804211e8016086925e0098bea7ac91a611181ba3a18ca1086cbde01086b61ba847a005821a00991961b083320d28bea02a925e0f283920c18b1e0ae89664fe865a5eb43071ad86ea46580420868bde11e80162fa839200c820a1a383324978026095812a052836a6318c9207181022d286f20afccae17142bb08391fe77b9145052c70a1c3802e22782b900ed19e2f786b6465803902ac6b6010814a28582be354830602a8c9651a86fa08681b661994ba3ae8b7633540ab2ee80a90c1c042327973e61481c60729b923f540ab4c882be354814a28580aa0da8f9d0afc0420528a1634f8bea0af9eb208390861ba42bf2f780424cf414b356919635680422f7803b43d847a04c888600e80163568bde2fa836a7ac86f65928fbe4f388ba23090568fa40ab010836a497896a1bb86b68ae833241887b62fa8bde1dd8cba22f80aa3f98d7e4bd9f868038d9a4b9889e0af40ab49780421bb86b68ae83321ed877622f8cba2f78bea41889ba0868b622f1896a1b38ce235f814a4c480aa21d88624b887de4c1414b35f89fa2f78bea25a836a0528ff67e1a00e33788764278d25052cce21b38bde2fa8bc60da80aa216887605287de3f89f860afcd5627582ba2468d290aecf02211414b00b934642840ab22d89fa28a879a3c78f2227089c60ae82be7958eee3bf8eb6201830635d874a1c087fa052816e02a8bfe2ba881e1c58f323fa87512d8c9fa32e836a3f28d7e48e9f86803922621d8f8e7c6921526ec77632e8a164f148bf25a929a48789ba35f88be4ab95464a849bb495929a32e8bc63c88eb64f18a164a889ba4a7889e1f792968dc88761c59d8220084b673d49bb218883249c477701086b61bb896a49787764a68d7e4ab95464a888be3c88b4207d94c922fd21a34392961f7929d1ddcd7e1dd47df22a8b62858477701087b62f1925e8ae86ee0cc90621ad896a1f78b1e22f8b8648e92e24bd89fa21d8ce228a8f1e3c89e563ad9fda26e89c23bf87761fe4b871ad87b61f78b1e2f78bea0da8b86227802e04d90212e1c0428ae86b61bb833249790621ed87de2c788be2e18d253dac91a7a14f035cf90f62124b870108ca25cf925e3a18bde11e98520098016071a0aa111810122fcbde2fa836a22a88be551a1022659f868039f021d689b394087bb5ee87b922fc8aa3288bfe22f8bea48e90061b38b86))) (q (ReplayFast.packedGroup 4 0x12d98cd1bcc5ea73c848272345f367c85f26ea46ef6c286f212486ed1bcc6f26f84adf91280392a5ca5a26e84b243e4a5b16b85b686b49f361c9c2267c49bb62c9b8612f9bb91edca5a54f404b1ed9b6100ec04a00e86be2fc85060598d52529a0a692e86a6285981e8cb86fa06d8f9122fe19e86647b72d785b25c4410741c810669645372faa1f67e18092803a09d041c5ae16d9765012c6b601281060f5c086078e33282a8d51041c7b626e925e041804a078853622f8ca227c83d61c848bf06d9aa514dc04a0af89ba1ed810601281e249786f627c97c200e9b5e6e3821a2fa9b7632888be1bc9aa60d2819a66385364fb93e64f888621f093ea1d58ed914dc5368989b4927cc1ae6a949bb1ed810600e925e01281e21bd9b7630c8a9627c81b20658ca2662a2626d283fa14789b927cca9600e810601286f66dd87b630c97be2b789f2147998a0669aa127cc42a27c4adf041803a497804a07886f61ed9b4a0af8add2a5c03a041804a49781e21bd9b761ed8c3212187de5f28a966d28ade2bac1b66ac4adf8988ca12a5c42a14389f33d6835526ecf5a60147b700e810601286f60868bea6dd87b612a848226e876e7cb9c7a1df87866c281b25fb49bb) (ReplayFast.packedGroup 0 0xb6327686a52d2cb4a2d884aa12b99592d8e1da73c4b4b6fc9baa))))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(2,5378642594998538279),(3,6505522369361611780),(11,105667),(13,45172365),(14,63275672),(16,16243066171437),(18,8315766739904557),(20,22859012653),(25,6909078241572869),(26,2165675695628361225),(42,16243074618508),(46,32130567823),(54,18151616032777),(55,4088545417140809),(56,6836921314120841),(57,6837403558417545),(58,2183901134749724692),(65,4401787758904895021),(67,3948284123828237),(68,1390574301065611674935820),(69,23123008132),(74,1390112808202592697209865),(75,32136337039),(77,54105771),(78,7118946850904203),(82,32397678763),(84,970258182478383813641),(85,9434640309557764),(86,14315832778760),(95,21516594315),(97,21381067399),(112,50419756),(120,25278106244),(121,12252775786643),(131,55652501),(132,28494080647),(134,16243074091053),(135,32260022326),(142,59088543),(144,6836922120737924),(146,2593897362220654816790),(148,6838365632402564),(149,2198555242800705986090),(153,1876493624525753364),(154,10033596720490504),(155,17133872688276),(156,276136600307031751799606276),(157,65389215),(159,4439366590967124612),(161,55399466),(163,8777501501899929),(164,21515020424),(166,28361962132),(169,4241209726852490394),(174,16243074618532),(175,28102195341),(177,17135753573012),(183,19524392069132),(184,9998206727893516),(186,9997661137811994),(188,32125832847),(189,8386822140885039),(191,1749582217047980564),(192,19660086719502),(193,62496963),(194,558052327569565111041558),(197,11016497343630),(198,13078217176214),(199,3027304756852862243336),(200,13078081645710),(202,50675353),(203,19664385883674),(206,59081375),(212,20075359784997),(213,20217631100425),(214,20484992816653),(215,21043474884114),(223,44911245),(225,199463),(226,23129574020),(227,1390574301208135869686314),(228,15691170269828),(229,30645766788),(230,208749),(234,10347922430381574),(235,10351840919839271),(236,10351220965264902),(237,10351428197436934),(241,4276250814667118212),(242,24471752326),(243,30917873831),(244,30914203270),(245,25278106253),(246,30917873286),(256,31182098473),(278,2021204812185488911),(279,2678969353654309),(280,10492233332577802),(281,3948149370017293),(282,4185966812435077645),(286,31452124810),(294,16240656586797),(296,6626366317426733),(309,25412061740),(315,31859231381),(316,31853726349),(317,8353980144233101),(320,16240656586796),(322,16243072505900),(324,12529670626952),(333,1178124106836380190590101),(335,8389227854724655),(336,9291426235685385),(337,31325260429),(338,8389230546721839),(343,2787442124183280833038),(349,3908838473093135),(358,11842745355909),(359,16930540694675),(361,32528492178),(366,32798500004),(367,24822776355880),(369,32795871380),(378,11702191282725),(379,32798492820),(380,8596276664098852),(382,11757088458445326),(383,1071571583011993445396),(390,10911423485731878),(391,31197055017),(395,32530851479),(396,65383064),(400,25549431974),(401,23129511976),(408,21310432104985),(409,8742247061315624),(421,63824111),(439,32263471225),(443,7331291516149805),(444,4402139600472005157),(445,88108),(447,1034821963283160926724),(448,2111632497415573007),(456,15965241806889),(457,16797136160921),(458,32928518309),(459,2254834587440967422636),(460,15146926024837),(461,31328412357),(462,28506688149),(463,30654171780),(464,32935873173),(465,30657317508),(468,3537448470930546733),(471,16593398374030),(472,4185966817281335341),(474,15833181032070),(477,63276686),(478,14321487286926),(483,10281332988987913),(484,33477995208),(485,32935873156),(486,2198554181633069307404),(487,3392697615340816904),(489,28103232137),(490,61180553),(492,8742248280051849),(493,17075106320552),(494,2190126127609652022409),(496,15970888681608),(497,17142341011592),(499,4259257241962576941),(503,25953376905),(504,31461054090),(505,7516302523357213709),(510,1034912703361620644356),(512,11688643994617868),(515,25278367372),(517,12426413600422420),(520,11759150581194310),(521,65383112),(522,17143540560535),(524,6676547395103),(526,32275014287),(527,8424350236095631),(529,16383207118022),(530,14321487285390),(531,16383207117966),(532,16383207115918),(533,16383071587470),(544,8458432407454289),(545,29584888986),(546,15973171958408),(552,10386267629963785),(559,6274522591290413),(564,2183831177381321289),(565,11969020535539732),(566,11970670340647444),(567,11970670339852308),(568,156453),(569,8597238757468172),(570,3241230900935193),(571,15147331848340),(572,19661164658202),(573,32805062804),(575,1583064343237208938662932),(578,11016496293518),(579,10035666776263702),(583,33193800328),(585,16317709918405),(598,8457466021208121),(601,31182112809),(603,4313724856513952435),(606,32808217236),(614,15970754441864),(616,45161095),(617,32677943980),(619,5118802502559740948),(620,2300897227269826777798),(621,20843670148),(622,4257672155267357220),(626,15208044888101914),(636,3068228172919359508),(651,30256771280),(652,2272956331818542517910),(653,115353),(654,30256767136),(655,30255718560),(659,174925),(662,4403828036926203437),(664,32274471075),(677,2254760449147834491437),(680,31316056621),(692,32939018893),(694,51726893),(695,123585),(698,7366475076892708),(702,8213862748890262),(712,2038623142391593497),(713,2994940296313369),(715,31854777994),(718,7826077126056077),(719,12674635349135400),(720,213845),(722,8597928099768365),(726,4367733621030212258),(727,16240656543789),(728,29711492266),(731,7982882242073),(736,8742248823246024),(740,28506688188),(741,11968538019641881),(776,7572182309449),(777,63037134),(778,20493046666767),(813,33081648818),(817,63810236),(828,2291818005326638421124),(830,63291948),(832,1533938094002944537),(835,24202298039885),(837,1016519721563463126084),(841,65399016),(845,64326293),(865,45665790493),(866,30914203279),(867,25411275405),(869,187185),(871,1034984973987246266408),(872,4297932587429423),(873,221977),(874,203529),(875,207625),(876,2996110820138516),(877,8742249091680424),(878,201485),(879,150285),(880,51728549),(882,199439),(883,207631),(886,215833),(887,4087235841634838),(888,32405567704),(889,15240887951174664),(891,17143552896681),(894,219933),(895,221981),(896,5119507910001701913),(900,221983),(901,33484826825),(902,201509),(903,10316732260993068),(905,8460704588861608),(907,203559),(909,63292117),(910,32140284588),(911,3732916612648975),(912,1587452352362983956),(914,211759),(915,221999),(920,203571),(922,65383060),(924,222005),(925,19532855917076),(926,8326473333273),(927,5606637262255979534),(928,14539541818414106),(929,16448427742887),(931,896254467840275654664),(932,9998210889430041),(933,2264094128876231427234),(934,8707407369032345),(936,850138490570293909512),(937,3092013497195602152516),(938,27836125855),(941,213837),(943,217933),(944,219981),(945,10281332988987908),(946,211791),(948,1750498385116020253),(949,217935),(950,4277589541349825160),(952,15966047651884),(954,4494186806629205154),(955,211839),(957,219989),(959,14539266403634198),(960,8423386415454379),(961,577218729236978143343638),(962,199535),(963,208745),(964,188199),(965,201581),(966,13689750181400079),(970,23034067988560),(971,2021525602898565160),(974,30256766657),(975,203625),(977,16384952213190),(978,23130348164),(979,10911011032551958),(981,30646815381),(982,20287290891304),(983,1588262417285523468),(984,4087236378506265),(985,4087445900508701),(986,33484296391),(987,63292064),(988,3843903804775148682),(989,60140233),(990,63292063),(991,3898583485611846280),(992,17143019446473),(993,6020790444393520654),(994,33484825289),(996,17143558152361),(998,16383070510219),(1000,19253279078937),(1001,1034982964766513582095),(1002,99886),(1003,61975233),(1006,55936671),(1008,31724750988),(1009,27017948308),(1012,16386971722288),(1019,61164169),(1020,4258729891902814256),(1023,896255068865249950230),(1026,16522790367856),(1029,59082394),(1030,5779596979229192),(1031,15146924716692),(1033,61978668),(1034,33480855193),(1035,31333109385),(1036,33484271257),(1037,23932512403),(1044,22185847442),(1045,33483509464),(1046,32931145365),(1047,32939020485),(1049,16590437715113),(1050,9858297498448404),(1052,11704359481389),(1053,4402419562538360844),(1054,1381111266239533025348100),(1055,4474620915042525765),(1058,63037157),(1061,1948551218563944980),(1062,850137609374258180628),(1065,32805064857),(1071,3981685824983572),(1081,10005359996711956),(1082,33483494083),(1083,1089945353048045663257),(1084,11842745355919),(1085,53303467),(1087,63014542),(1088,32405560992),(1089,16592989691593),(1090,33464598169),(1091,26267243543607),(1092,1145030521620654243807394),(1093,23380213643801),(1094,11407237869474308),(1097,11969020128410137),(1100,50690231),(1108,6768341563807876),(1117,39922315),(1119,3359310861627470141453),(1122,13285581986956),(1123,187241),(1124,4367592538999445154),(1125,62215821),(1126,7436843799831081),(1128,3699591022661129),(1129,12529670623366),(1137,5849485163033),(1156,8742237385048600),(1158,24202297252425),(1167,1025761566907089049640),(1174,33193800340),(1175,98999),(1176,30255718603),(1177,1736990112672209195556),(1178,17142332344964),(1182,14595390725148),(1183,19253279076884),(1184,16522770964526),(1194,785430559880025483278),(1215,8318033647131149),(1224,98975),(1228,45782679069),(1229,59091649),(1230,63289517),(1232,4087236379032089),(1234,33483506383),(1242,3068227619003849228),(1260,8742247058685982),(1262,1050398290905776652618884),(1263,2180108357854895044646),(1264,16523999661733),(1266,2092913038010362900),(1268,4088064374488601),(1269,8326480936477),(1270,59093152),(1279,17143558690985),(1294,17074701291560),(1296,19657938711054),(1298,16240656597037),(1299,59093200),(1300,2208392868298450875530),(1301,16240650252333),(1302,23376050819604),(1303,14246448280726),(1304,62212749),(1305,60904099),(1306,61196988),(1307,8206289613385757),(1308,7444245411029359130),(1309,9999035523676692),(1310,171807),(1311,11689678545656332),(1312,2093475991198667276),(1313,17142474166916),(1314,261563174012663313310689292),(1315,8459666923503670),(1316,10703550422472744),(1317,4367980190405057186),(1319,17005309688491),(1321,61962395),(1322,31854777999),(1323,15420046226005),(1324,6696735056362541),(1325,2021525594702891529),(1326,25278107813),(1327,16042700419222),(1328,8313701097821716),(1330,23380216818196),(1346,33349025838),(1355,3876132708717076),(1356,33472999081),(1357,16792832002105),(1361,65383100),(1363,11443182326026280),(1385,16520375747153),(1386,3947871807229455),(1387,32931145362),(1394,1078270508649607589013516),(1410,29973614633),(1411,5480325431006613519),(1412,29970737293),(1413,32274501292),(1414,8742592823282856),(1415,3322579573783420494376),(1419,1135326342749068855900200),(1426,15349719308333),(1427,16524812852395),(1428,16383207117454),(1430,8318859110013477),(1431,15347438930063),(1432,10351839440555529),(1437,4185964470067024423),(1441,16243074091068),(1442,58542121),(1443,12942391724172),(1447,7436156620010020),(1448,15691170269833),(1450,15349720893485),(1452,8390129521842232),(1454,25279670320),(1455,1035021001272032513551),(1456,8318860190095405),(1460,25953377929),(1461,9293627406422532),(1462,25277581452),(1464,31316855445),(1465,1021823418447585514431626),(1466,1108825958293239254543),(1467,29979920429),(1469,19257700396052),(1471,16787448310297),(1472,14594306224661),(1473,55388813),(1474,32405026989),(1475,14594338732565),(1476,8315216174537236),(1477,14514454026765),(1482,31316856454),(1483,33481142455),(1485,33484820633),(1487,32123213455),(1488,31316856457),(1493,3948146684874767),(1495,24471752329),(1497,2253571004612508670500),(1499,4494115958587740834),(1501,31317904009),(1502,4295286025266943503),(1510,4313267320894862479),(1513,8742248823245992),(1514,19254487038489),(1517,33474581161),(1523,23124581002),(1525,60132028),(1526,20218437193225),(1528,25550742675),(1532,8386960110411272),(1534,1921998196476869644842),(1536,8495405637407428),(1539,16519568355912),(1543,17075369240229),(1545,5480325432886974504),(1547,32275025067),(1554,8142874722520726),(1555,10106035520441366),(1556,32123213453),(1557,16524814698668),(1558,3392699689545523247),(1559,24202299088921),(1568,8775229331048584),(1573,3392699276957342220),(1575,3392699266219923981),(1576,2301059815422825958550),(1578,10104592007445018),(1579,62773993),(1583,1145030521620654243791900),(1584,33484826290),(1585,8175715634696237),(1586,2217651986957105928773),(1589,3417152761379353),(1597,8597928905074733),(1601,6697270428590119),(1603,19596479599124),(1605,15147331836069),(1615,8326480935436),(1629,1533938094539289620),(1630,22279223282185),(1632,16798213057224),(1633,4494186877221950114),(1653,25276006548),(1655,21516594318),(1664,4403828449258527274),(1665,16795516313648),(1670,5991529455835685),(1683,12943195449400),(1686,32795871280),(1687,2236369828901105517681),(1691,8597237661982732),(1696,7826077119490701),(1698,59091616),(1706,12943195455636),(1709,16240655489578),(1711,17143552115874),(1712,2254760166012448692778),(1713,7984500744212),(1715,8248428375660715),(1717,1750392625837128212),(1719,33484291800),(1720,1163753641891093773378710),(1721,5984763572326273548),(1722,33337213041),(1723,997550031683802380826),(1724,63298092),(1727,15964957594121),(1728,52772505),(1729,4494186326666609826),(1731,32399263913),(1732,30256767175),(1734,11758256690334734),(1741,33484262025),(1742,32260014646),(1743,3418389980396057),(1745,33479309520),(1746,3392699692494375972),(1747,32408456912),(1748,1948551218833166868),(1752,8315766739854381),(1753,12942121660461),(1755,4294053211561024042),(1756,29852275866),(1757,8175716446294061),(1767,6677217972756),(1771,8315765906236461),(1775,16380515141742),(1776,10068165572442649),(1778,31317905061),(1779,3212551775088563213),(1780,4367733418503521393),(1781,30096514076),(1792,8601227446249517),(1793,6626366555704357),(1795,16522779047960),(1797,6677217972761),(1810,4257172140139497485),(1812,4494221992884798626),(1814,45164173),(1815,17136699139225),(1816,29046954149),(1834,23130352269),(1835,55650955),(1841,17074673992220),(1864,33465387657),(1866,33484804777),(1867,28633549465),(1869,32795859589),(1870,6489025786398395913),(1881,9293627405898246),(1882,55650951),(1883,16110611437194),(1885,29175148210),(1903,4295746327935242320),(1904,8596278273656853),(1908,32528492181),(1909,1737062235410834150415),(1910,31586339477),(1911,15285306858123),(1912,30254931616),(1913,8738942885097529),(1914,4295746327954907708),(1917,8530935482505890),(1918,8742592823282888),(1919,13353362459780),(1920,12814822677698603),(1922,4494256488447059094),(1923,33479309505),(1924,5984022775561750540),(1925,16796055849112),(1926,23380213668425),(1927,174877),(1928,12004196973291532),(1929,32805857988),(1930,181077),(1932,13833189533832),(1934,2021134443441310212),(1935,22967492581961),(1936,31862131337),(1937,32140270759),(1939,4476030912020434056),(1940,60141781),(1941,211743),(1943,8738934552300045),(1944,11697508807116812),(1946,49888921),(1947,5498621380743710760),(1948,147229),(1949,203557),(1951,203589),(1952,8775843361131652),(1955,29175148198),(1957,16524543875243),(1958,199467),(1959,31317905573),(1960,55675557),(1961,28506688165),(1962,52529829),(1963,30646815373),(1964,30646815364),(1965,32928516749),(1966,30646815371),(1967,10104245042033684),(1968,59095193),(1971,16860746438821),(1972,151333),(1973,7826077119486596),(1974,31452124815),(1975,2092772301328890390),(1976,213789),(1977,8318859116306477),(1978,10387092936349736),(1979,8354875116201114),(1980,1921998830070982023740),(1981,30654171797),(1983,17131724417160),(1984,8777776389260450),(1985,8458838263244824),(1986,2092772301059929108),(1987,65389209),(1989,174873),(1990,33484300969),(1991,215893),(1992,19527755643418),(1993,65392839),(1994,33484826777),(1995,30654171789),(1996,8177645703238280),(1997,65389216),(1998,32405567689),(1999,48054431),(2001,64078524),(2002,32805040788),(2003,33350342356),(2004,1659510221278818836),(2006,9893138809500692),(2008,16797136956052),(2009,65397473),(2010,4294045636832810511),(2011,23125371533),(2013,63292105),(2014,32528492187),(2015,8531211309384866),(2017,8777913827689634),(2018,10104240880494604),(2019,215863),(2020,5174288396266005526),(2021,211767),(2025,4349789663881692322),(2026,1968078747563299769476),(2027,48053902),(2029,48053913),(2030,9857472864203286),(2031,2300843185038520583330),(2032,4087235848452633),(2033,65389264),(2035,17143962128088),(2036,65398935),(2038,38400704026),(2039,9857679023157780),(2041,2127673134846066202),(2042,384448640364048011469727740950),(2043,19662099986969),(2044,59085472),(2045,14868009003144),(2046,33065624735),(2047,7613663596814917),(2048,33484280489),(2049,24202295917081),(2050,8326485392921),(2051,17144231355081),(2052,15971963998856),(2053,4439684908055106198),(2055,11759150178277958),(2056,17135753573000),(2057,16524806543015),(2058,32405567681),(2059,33481125529),(2060,51730597),(2061,30657317525),(2063,59091664),(2066,8458431308800589),(2068,31327619716),(2069,59095241),(2070,32408395369),(2071,26749511816),(2072,64087735),(2073,57731693),(2074,22724817556),(2076,28493292685),(2077,7296518382493316),(2079,17144230531737),(2080,22967089928777),(2081,38400704029),(2082,16864778488452),(2083,16864778488461),(2084,3843903804776723094),(2086,16593256024708),(2090,32928516740),(2091,10035942191043610),(2092,5984586550283089420),(2095,1921998826287517700668),(2097,47270111824),(2098,32928516757),(2101,5066202005209113622),(2104,31452124813),(2108,32123213450),(2109,4401504215877573157),(2110,12942121703469),(2112,17143550808771),(2114,12427653247962126),(2116,16586672261260),(2118,12427653247965710),(2119,4401504215877311013),(2120,2032931498161354380845),(2121,32812398765),(2123,8459662896971800),(2124,11759150178277902),(2125,185097),(2127,2021310365301754372),(2128,5173551107811849236),(2129,2861375151289443315222),(2131,50690207),(2132,185125),(2133,2180902050222632630281),(2134,15147331820165),(2135,8742248554809544),(2138,31863707274),(2140,26678202227752),(2142,8600134121500818),(2143,8600134121514648),(2144,4367591989247564450),(2146,15147331832453),(2147,10105486972067342),(2148,63294165),(2149,31854776485),(2152,4401785682935695884),(2154,30659676804),(2156,5213135753460249),(2158,8742248285567144),(2159,17074570515112),(2160,6626360531646506),(2161,6624298947344396),(2162,31049471626),(2164,18281157157),(2165,6625946055496231),(2167,17140997254809),(2168,31854514341),(2169,27836125838),(2170,32274470565),(2172,583809385710567435652383898),(2173,65383108),(2174,16383071587465),(2176,12814822678501420),(2177,2021310365301755407),(2178,14321487269511),(2179,15973572774569),(2180,10280714513697293),(2182,4402422312391178288),(2183,32122162831),(2185,7895481373991464),(2188,11635914785421),(2189,32139230891),(2190,32132126375),(2191,2021454814314518568),(2192,15965644472973),(2193,7472856573456980),(2194,20218434833935),(2195,6489131755068493864),(2196,6489096157701104168),(2197,63037151),(2198,30914203273),(2199,24471752335),(2201,33344815150),(2202,17074671895068),(2203,17074701262876),(2205,7610908781652109),(2206,33344815132),(2207,31320527015),(2209,16247741766157),(2210,4259255867573033508),(2211,49366682),(2212,8739906291555887),(2213,27690344069),(2214,58531461),(2215,17070934770260),(2216,17072550674516),(2217,33337213025),(2218,33344816832),(2220,31865277069),(2222,98976),(2223,600790978725648272820088982),(2226,3537448471198988335),(2229,7826077127376555),(2230,50682528),(2231,17143540567176),(2234,32808217284),(2235,4331669437106172553),(2236,2217904611379285953678),(2237,4258307123239483448),(2239,7613177734705810),(2240,33468270233),(2241,4258307126458343469),(2243,8742248823216296),(2244,6837678436326022),(2245,16455154094728),(2247,11759356201950734),(2248,13218607067705),(2251,32927468164),(2252,31854774916),(2253,8601302889474189),(2255,31853726340),(2256,29173310630),(2258,31854774933),(2259,28506688169),(2260,2994802186271258),(2261,32927468173),(2263,1043666891110413513750),(2264,11759356201950751),(2265,31998186126),(2267,32405564111),(2268,31865278661),(2269,3970782154280478853),(2270,4169151857939541654),(2271,32408457417),(2272,3826102565608661581),(2273,3811381452115773000214),(2274,13769684057631),(2275,32927468181),(2276,28505897092),(2277,49903779),(2280,7755433907398788),(2281,14940098106510),(2284,28501166741),(2285,15418976694824),(2286,33349025984),(2287,13769694822993),(2288,42807445),(2289,25814923805),(2290,19535271836180),(2292,14182011690524),(2293,50428460),(2295,9997659120350228),(2296,4439684908055109270),(2298,8742386795653308),(2299,16593130177165),(2301,17075373451475),(2303,8174410238603925),(2305,2300987368113506960520),(2306,17144227934409),(2307,33481150168),(2311,33484301001),(2312,7984500744217),(2313,32274994855),(2314,8777846451187913),(2315,17143548964505),(2316,16518491980342),(2317,16521178956372),(2320,65383105),(2322,98969),(2323,3391923833625913356),(2324,3391923838998821388),(2325,31854512772),(2327,11407241090701833),(2328,4831698644652268036),(2330,31316855428),(2332,6626366855649412),(2333,30256763551),(2335,50682521),(2336,44385928),(2338,16524545476653),(2339,16386830994574),(2340,59085471),(2341,3537448199273871401),(2342,6626090876424741),(2343,16317833628297),(2344,16386965430833),(2345,6768549330758798),(2346,59089049),(2348,1035018993563531759119),(2349,33484298981),(2350,61978797),(2352,30922330279),(2353,12392677319422029),(2354,8775501783052946),(2357,3377775690885187002919),(2359,17144220045977),(2361,64072380),(2365,49890970),(2368,8776879538801800),(2370,2180107296821870860808),(2371,4088064375798298),(2373,8777914221419170),(2375,41759374),(2378,13448829772528687),(2380,8775229331034760)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s27318,get4 s27318 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s27318 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x11f94fa3f094523279502511942e1519d9666d96524c05503664852e4a2542f53e8aaa50b54f70669ac9533d4fa3f09452327949f4b18aeb06686f9238d2d22388ae938addaa12c9bed386d4a22bad4ce1bd84b22ba48e311f949e31b847e527819e38699ba6fb851e15f80562389079386d7da38a83863868e521e3960e664549f76a9bea5f680567b49079514d4524b4819e528949353e9686047949e6f79bee6649bc601694f5517d4926d5545311f8aea4b494467379cea73b8c3a517544753e944651454fb31b8c5676a54f7027852e1618e5a36a80d209897ce67f54cf06d9b2d528c1b66bd549f1bd84b275785de5f39a79526d99e12c99b5524dc1212c9c31520d9aa66799ba6698352238982551ec47e30c9452517c1b65119af5514c0567629cde2aa9e39511cab250bc05678e4d7373b8d72736502f7c0a061365caf640b445b31c851e116857e365a201506ca4a0ec4f131e89ea9117c7ea1174aef5f68f122bb53fb30da24d054ca921fd81514facaca7cb530320693014f9e38a4dc53e354894e20e894114f3d412566856e53853c755c958e1c5955d4eac6ce54853a74c78c024c153a367299be12c99e54e7d57a56895662c89589014c052679539b69e84b212f848e67fa4520df9a1d4a6c2ae4a6539312b9c4945cd68a45c44d30dc8572134538f077a0714dbd5621c59575427debe51043bb0ee84eb3018c0253643bb5618c0e5394317004838242742c319a865a4fe41cf6cc853a6b6413b093817e2fc831627a82c2529813a03981ce13aa31232383ba112536b89681c54d8c4126ac535f6029ce21e09cdd4d6d33a1bd4ea700b818e1dd90fd234e1c665343a72348ea6820422f0e9822e1894a7f2818a7d4d1c14e33e4ed73b5a01d3cbcc363cb533f12f94912bbcaee935529f278929d4c2c4be4da52fb1019d394bac4e272a52e733998c1449ca06449511b01691194afc03a4af52d3022a051441c88e441412f277812d4b3e48290152af52784794aacab669752a3147a4b14a7c9d651444f75c184f5269c9a6354523f2b8923d4a6cbca6bb503740d92710cecc1611c83394a5ca1e33da3e117ec7d617e527308d832605f96e549bc6ba1bd4ff71c2870e3fd497b3338cee263897a8ba809280fa05234852570a98a8d492c342778523b87d87066af522f81da36548ac02e227830517ec85e17e52271a69f7a1a8521f1d5988129fca0a3f8472f0cd9a89061cfba39aa1f60248a1622e853600f81868f0453739a8cce28588ba28882ca2098d5635386ba7bb85361cb418708d832605f8a220b282c606189ee29f87e1485c2360c9a0913dce3028778f71481c84a00b52032768d5547fc716571482b19f8682192426f20a826d47dc1f246a51cb1d3885e4aa51bf12582dd036cb3e84d80d946bd116819880546ad90e0b7519f2dc89966004e972dc899680387ca3288cc22c28e95242d97214b9a7d0b1c18e947424308d8a2226783268bf82c60b0945d04ec1be04e80ee03982422425173252984a93042c708d899e33b82c69329b0223181de6b8459f08f8cee16751671aea125458cb7a8df515f1d3885e0994f8721b8f85455cb4251650fb2819fba7c59125428d99e7da9c45427c0ee46950832758bc1418ca9a5ba44ff13fa35614142bb13f82b9140c49a14044671438465408cc6a7384feb07e952d3b4c03a5658ed200e91da4df822253786d27fb8e0a3768eea5bd4ed300ea2a23de8eaf00e959235e9595379c86e6d0487f21f8849198e36251e9bc10c7c3e26f840cf0c780ce3798ead0cec7da2f0403b912803a0ce930e1988a120ce9e0e427433b00e833923cc75a30b487f05b9e56510433b198833a1988a123b486623f88a120d29ff23ce9e0e23c90223faa0824188ede3849bc221f48f323c95ea30194f50c2c6d20c2506353f8d7a540502356d8d7a56e4feb42895ed3b4de0e43e48f33038c0253f487f4e98d7a4ea4663455866240891fd198c03a4c88fe24578fea4979b3a0ab908225a906223c8ed2382887621f88627e395b657a86625ed9431457cfe24e895fa497953a8218e0a7e38dda1b38d7a57f82220ab94fa8d78662579942e5ed95b225c8fa1455d30a360803a4c3502300e9021450c85644bc9d635550fb7c19205428cd7a57a509f35e931129fca7e011508703da2ed420cd8235f9601418cd8253f502336092013e1c1723e150072b08ad634b4ff7215802d3facd824e94fe33f895ce55b8ade3fa4fe355b8fe22b795d13f8d56e2849e0e3f84feb36095d1266c0f62664fe335e95d5167c59e9324fd704da2d53f3c63a18f8a310c7c972033831d3efd4623ef81c601ea4713f2cbf205a4fbf0d8946203981c53e7e0fa13e86453e5cbf2268475f306875d3e3c08691a4f3307c9b9d3bad70e5c091393aedf0235441cf1dd80e60734e9f7c08ee9397d3f61969179366da2e73585ce7284d9335f957a5599596337c8765204caf8ed94192e9dc5a81c4b8770183e20fa879d) (ReplayFast.packedGroup 6 0x55b8ade8df889e2e4a23a057a3568cb807a4908ec63c285064ad415f4058ca62278dca0008fc2104815e8fb819e4c7556f55b8d51036cade0f7949e35495b233280023338cfe4058ca632e8fde49d91622278b920368bba88e9f8681f92d63f992db08392b63ba95394b5cfc219dc1b211240db2168dca02a81b2067857e19da2ca1e180da4b6a4224b555b32b7a279543cdca15f8d12146549f0d8836a5a150170008af652995b2527950e573968655090163548cc251a8af60da8bba62f9541543d5b20008af660b968602a8d5a10d8a1256d950e1be55b74b18d824b0550f54381b63cb9289527d5b235480022bd9dfa3098c1e60b88921d58bb602a8f2e527884956cc0022bd95b256d95ba573caf63e3a46a02a802255055bb2b780025a18fde55055b72b7946a2bd8b8e7dda27956ccb762b7926a89e556f5a184fe52e55430da8bba3ae528f6f5928d54fcaf660b550f3f9819a145441310483e20fe9be5104db561049c2d52ddc2a1fa9c25526d9960f899913cbcc6e3209d9536dcac236d4dcb31b8c7a768415f1bd96863728f2e88e973e2a6945e5ba815d4c7c47e4bbdb2a6b295aa65f524776199aa56a9c2544fc8767604fe713698513cbdbde12c9d89372cdca6f94f133449e5d3c2d94e0fe98d1145c516666850e66545171459dd519dd79614597ed0d1caf62b08b8d057d49a66440030d1815e73a9cee30e92f219d80023548cce7a8930e73787f61c599024b7a3567ad8b7e0f7847e3cb9ce519dc3460579cea73b8c3a4b186764c5834a1be46770d1815e73a9cee30ea2690d1c002057834673a8c9e3258b763c49cde2d1836219d990202a87f63f98eba11c9e9d19dc0020d18c962dd8f8d0d1d4b605780023278c963c49cde3c29cea73086fa4c799021fd92464bd867644f834635f92ed52dc15e4ad8c963279cea000931e64094b61fd87a273754b77aa8dc6737531f3c28c963e380013c2c0023258c9e0579cea2de9eaa7378f0a1be81b664087f64bd8d7e4bb926b2848d593c2cc9e22ba279371c7f64ad415f00094fa3718c963c2815e4b1807a50b834a4c58d7e49a931d3c2cdc60578c9653e942e06894fa3718c96000815e10c95024a2415f3718c963c294fa00094b654386fa349833e4bc914a333820e7a8953e057550f54394b5549c34a50b54cf655852263454b73718c965494dc70008fee371517f55d95925589b9e5664dc70008f0a53e94ce37192f237094fa494815e1089281371cade32788aa52d415f64b804260a9d62757a2f6755804e0578aa6371839a45f553f54e82624a0553b69e98861fd9a71533d4ce2df953a543d50e1be553b5338b7a549d4fa4b154cf53e94ce1be834a0cf950e2dd92f24b7931645288763548cce32ea4224c3550f0d294fa2b7a26d540c0d670d851e66e54cf53e92c632794b72278b1e3548d5a32e8a164fed2b64ac92ba03792bd4c0dc3a70988ce68352835e3850761087f660d40ab14180a9499e50a5e350f324688553f4d2825434b1b7c09f8634c891a2c64f432638d313c2c0020df94fa3c2942e06682564a24f0b32781b606782561be92753b1c42a0fd9c2d0fcc3f260a457b1089c19002d7ee61197de143857a3968e5238b9e9a00243af611982a5f783ae6084e2b50080de5024e1b386983e1089d59386c42a109982930ad7ee6108c2a5e5451b6689d5e5d59c71095c256146851666e457f7209da25d599b1103dc821469da5000c002103857d000c40e6e3800260284167304dcb12c9da1206c3f26f1440f53e80023f0840e3729bea2069b568759be61ea9bde06c8c9e3869be1206c40e37280022069be61099bc5372d4fa0008fc210483e23729c2e70c87aa70981b23279c2a386c7ea4bc4dcb000840a1049d5a206c0020f79741103c00210397ca1089bc5103c002103840a60a4057499840e0f897dd000c056000980a15fcfc205ec1ae6bd400706c9809000c0563f0800230481ae6ac84b26cb40033868c9e53e80563f0800200197c9000ce1a0008c9e53e8fc2001c1ae50b400338694fa015983a610984638a979614b881a15f8e5a3949e763728ec6000800605e4e2b0158fc206697b1387e24a66a4e1b0158fc206d81b25ec4c135f284b261040d7148852e665409f2e78e1d015c0c65a193023f486f63869dea3049ce26e39cea73b9ce61e280562aa93fa3d08dae1fe80d6517809e43c999d304ddea0318e2a52d9bea6f99be22e78a922b8878a8948f360e18f0a5f6945e43c999214b881a30454b7031805612c9d96768878a2a7a2521fe8f425178dae5b5949a43cc45243c4e1b3868fc13f4d30211f94ce6e39cea73b8fd252d54cf53e930232580c61149251514dd966fa8056035876e1e0854676254475f685227ba53033f09452327968604793027389b8e73a9cee30f944611f816a4bc808a1fa9cdd511dcee7388c3e52d53033f09452327968604794fa4c0949e05a808a524542f1be92c54c0c47e533930276a942e6fb5303)) (q (ReplayFast.packedGroup 6 0x6409cde1fd92790ead1623f09eaa03692790d5d94e654986a8718a925ba414b3449579039dcea7309ce66408f12737406730c800e0f79162039847e01984da7aa814a329819e06c82b61fe857e0d5815b56a9795052c00e45880e60199eaa136847e30c83de2dd843e0528c8e0ea819a6bd858a3968e5638b9e7e3c5815a6cb80a230c851a1438459146dc7a4469c7d116e23e0ec415b61097ee60d815a2e88aa61fa8bd10eac0e601984da0038b760528c8e10f91627aa847e30c83de0ad8d523568a166078162146858a3968e5238b9e9a30a80a20ec83aa2908a4a1838d9e74c416373a980a6679c467389cde3c68e8a446414b327819e027c2b68994067003814a039847e003916230c83de1518066065819e0f5858a3969e7679f8daa11780a2514878e6f8911a6f74067039800e45885465a18166058847e30c949e0f7877602780f206c81ae3278bba05e858a3969e762d383de7e9820e019907a6ac409f458854630c83de0278c8e0f5858a3969e7636a845e02894521e399926f89bde1fa8459117cb365f243d773a9b8e6029ce27378782117409f32783d6238984202797c90f5db8e2289809039c3d600380e6052d2d632940e75a1814a047949e0039c5a61480e61bd83de30488e25288c9d0d5c35615f4f2f113800d388c442003409f2aa8c3232392d261198360278351304cc126024dcb7bf89465cd4bff1e1954e65e4b370d498350ffcc42511400f0ff8bfe0038b36000840656e400f2ff800e0ff8dca10194f9372c7b219985173cb902273a42b714598590acc1ba1be400f0ff8b363888bfe372840650d904a41080023548cce55b8cba50c8cea07e9736461820e3d89a0e5e89a7669e8fe66b182b60ac80a24be804e0034dcb1998407372840673a4bff3888b360ff95b62ff80022b78d523338ca6503a37e22781fa500940654b94091fedcea6029ce6737805b2a4878601687f90d5deea0d54e232cd83fe0008c96388941650d903e53ec3fe1994b370ff94fa2cd95d22bd956f5278d523308cca55b8bba4fb9541574c00230e95bb505943640fcd523338cba50c86fa07e89520cc9f0a0ab932d3f9cd523338cba3f994312cdc3fe53e95ba2b7903e2cd55bb53e8b722c783fe327889e2b79402501940a3548cce32e80de50354fb0ff95b61998c3a2bda1b930ed4fa30e9ce956dc3fe56c48e33f088e232748a373a8aaa73b8c9e067816a667847e228a24956ccade32b552778e9be14c7d5266e343fb59d83fa0fd983d30ecc3a73b481b06b9ac915edc1215e97dd0ffc81a0ff931e5f79c1270684263fb9c2d4c7c3fe15e9c110ffc81a4c783f30ff83f60fc43ff60283fe730481b2069c126d5840a706481b549881a6e355270f983e273043eb01583ea6e3542f0289d654fbdbd2413531f01e930f8cb8d514bcc1fa54e52df5788d7e57652db539928f36094e149ed57235f9579405c07a8cb4fe7494943607e8a0625482de78788d93d4cbb64fc4f0f5058d825044f0b2339a7d23cc9969409f3223c4e233889da230e9da5388cc463179da92edcd824fb477b2bd8c26307908a2ed877a3894db770a9c7e14e9d992a7df2694c45531548a9d31ac5527618a9f1e29835154c77e1e0983d14cc41a6ec85b267f441b16b85de69444171059be65f2842e6f1441714c8416106983d14cdd5a1079829141d956634853a63840db0019d9603699510f3dbee66485526f643cb2b98a9e2cca15288441cf0f283ce009a1c9057c1ce6b240db1fb9d89001def21fc87ea651400349a80061418cfe0369cea000908a0579ce63178d5233392be14c97362c1982e5a180aa31a956d14cd14a08381f668c415f00180021418af660b968657380060008af660b968602a80863078a7a0369c4630985065c897265278b7e10d9c123548cce3478d1a8239cde49e985a14c8842066a0760639cda25286fa09186e5001cade00141530d39af5001c5060369cea0008fde3548b367398ca60018db6490a3568cb8dc2057990201e9cde054999d36dc00203685063f7800673a8b367398d523338cca30c8cfe5278c6a02a8bba7e1a07e7a892d931ac3de2a48fe67ab9c4611f9e023d48f3e2cf8b321db8ae68239c1273784321e19809001cb367398d5233396865508b0e704a1d60014b372bd8b76550956d054d80a0428151141c0da73a800256c85064a3a26e3178c6a7399ce22bd8db620e982e2cd450700080da56c968673aa26e141982d2cdc43661643eb0fa9809141caf6101cc5e739439b8d58d51001cc3273a96863f09b8e6148ad22aa847e7378352388839a3c38bda2f387ea2929ce23239ce62cd8786001415f88781a6704840660240db4058dca05780da54992c5057c0da40588ae32940db4058dca354800203690020578506494956e5508b0e104a32e01e8e19141c0da4058dca354815e0008cce4c595b650b930e32e8c260cf97b645292f24b78876908415f4058dca89b80db4058d520008ca656c8cfe33380da) (ReplayFast.packedGroup 6 0x2de8b6600184365a18fc2614847e2ee843a0f78b0e0d9a23a8aa8d520398d5a2a38cb28d389d632a83d688283da182a31216281d63969e76398845e0d79bb21e39d31030c06e323800688780c236581c5030c06e3238006030a23a5caa20a2758d59030cf8e5a1406f325806e0018fc210d930e004972901bc06e327837e06781b622a889e047800632581b24b48b020308b765298d5a27389d2285a26605281761a39bbe303958a35f958105dc47e32583de32781b24b48c320f3948251e8d7214b9845052c9a25f381760f6876a05241770f786f65f38c1281a949205440c3325946a32788aa0018b022e3972a89f80c202f89a233b8d525c298a2356414b093831a0a4863e8af406f0018c963278b020d9968610d8ac248a88aa01b8b8d042cb0286e40db7a08d3101bcd5a4208eb9016e02e40a83d9003c1a6329400700383de0019c327048c6e01b8cfe01680da70b844604298d212f8149042c7de11340db016800e1be800670c9c1231b810a05d819a03641770038006016810a029e2321be405b01b8cfe0019c327048c6e00383de0168fc263484be0299c2e052c58a2a48149029c00601698d23f0806e70c9c1231b800e2dd8b7e0299575016c0062068f2e01b800670c9c1231b800e016807206c8b7655d948652d40db0f780d901bc00670c9c1231b800e0f7806e3f098d212f810a70b8a927068d12162814b3968e563cf8f162cf8b321db80a6880410b70c9c1263484be3f08c6e0f7858a3958f160ea93be1fd80a670a87a2709406f04287de01b410b001806e70c9c1231b800e0f784421be819a036c37e7049c0a12399960ad8fa501bc00670c800e036806e3f098d28ee843e70b9c1a3449162029957901be3ba036806e06c8ca501bc0da01c800670c9c1231b800e0f7843e2d98b7a6d5945e2aa9e3a1cf806e70940db003844e0019c327048c6e00383de0168fc2634a3ba12f8b7a1628e563c583aa029c7f67aa9c25016c00e001844253d800670c9c1231b800e0f799965d5837e70240070528fc2016800e001843e1be81ba32984061ba80fa1b083320364007003814a3f0800601686fa0cca2de11380a606a86ea1458b7e1b080db0cf80027aa80da47c95da6359395029c006003805a1138b568b786ea05280aa00083de05d8c3a029810905dcb5660b410b1b080aa5c79cea6029cc2640999e042982e73b410b04280a2153a24a2e78e325af8dae373881e35a942e150817625c825e6139fed001c14a3f0805a00383de001843e5b480fa10186fa1ba81ba05e8ca60d582be14799b266d99a266b8ae63448a9279b933d0afdeaa03694f1001c00e113814a02a82f654f800e016814a3f086fa0bd82be06a838614583de14687ea1628e563c58006610944676a40071bd83822b083aa05680050eacbd62918bd90e1c51673a990273887f24b742bf0bd814a00380aa07183aa30e800e05280aa0bd81c60ea83de0e180a714695021fa85863968e2e0af80a64a888a10e1d99e0e19ced0eacaf6793889259343871538fd10bdcade01642bf66d97960ff99b905ec0aa0f79cea7309ce66678ae63448a920298b323cd83860ed860e1a39ca5058c47e748414b01687de003844e01682be016800e38886fa0668ac202185160f7837e0ad9eae11f814a058815b0398745052c58a3968e5238b9e9a30a80a20ec845a2929c8638f99b5039ca1635640672588ffd016c002003805a0198fc28ee80e610f8406354957633395927a881fa54e80f208340e701680668ee80aa527800e0398c3a1018bba2bd8b6a05240e701680668ee800e11395763f080aa5278b562df9eaa036928222c88124368d5233395423ae95922e6936e7378aee7634067527800e03980660568c3a101843e2d58b6a5a18bba6f48a82550415b019805a06581ae05e997e14794e5019c066145819e388837e0ad928d052dbd22a08eb9019c0e6003805a11384420df814a0678065052d5765668b7e151956221d9d824dba1f656440e7016a3b9019c2b6539405b000800e0f78c3201980aa3f091620398cfe2dd8f923259eaa01681ba0699af60d5814a76899b64189d89052c4be4bb405b1fe805a05681aa5cf847e1628e5a3cf9e7e36a814a50ba1560bd9d862b98a922cc42f79179b29052d83e60d8ae62a68b31039c0663f08c32000800e0f782f610f8ca606e81a61e980e60d592ee01084be053814a76842f700382f6113415b01683aa491858a0188e5a3958daa36e815a50b8786768a46266c415b056983d0ead26612f814e76899b6762851e468405b65399525e3805a65142f70198fc2003916202a8c320f79eaa0ea8c8e227813613688e206a851a1fa86f61628e5a38b82f60eb47eb12f87ea76a8386148a171146d4ce3d68519238c00e01991623f09eaa0ea8c8e13680aa227813630c83de54085863968e2e1fa86f60ebcc320f78d52529970a6dc981e0eb80a25f688a31169da91fac51a49984be5f69da9146d78e5f69955136dcea))) (q (q (ReplayFast.packedGroup 6 0x1e809e2b38362034a3322f98d267c98b1a1c3a1fa00b40d30298fee002404f0ea928a46d8b264d4400b0fc844e02781120fc83de04580020298ace0d88b7e2d586fa0cf804e11f8be67aa863200e820e00288b206a80a33fd9f027e18d5634a89d643c400b0c183aa7c0a21a4c0800a5118459013c3f202983de04580021bd850e0fa81467049cee6029902730804e59880a238c8dae03482628d29a31143c11202786fa0cf8b7e04f8aea06d82b60ea928a46d954653f94ee47d94f1116dd8e3c29db10fcc112045809e0fc86fa1ba833e0cc86c20ff81aa0ad8f510ffc3aa551962d04acce64fb9f85045c002029809e8b78115036c07a036411302780020298ace0d8811204a807a0f98d26330a0aa2f98b1a29b91110fec07a518a47104ac11204a82121138f0d084c3fa0849c11057c14e116412b02981121138002045cbf2865411304482f604581aa05792d9045c0a60278112045812a2df8b560008be62b383620c183aa7e19f0234a8d5624689d6211959a5698db64b6412b0298fee04483fd045c1120bd80a61bd811604a446373787ee73843ff0fc8f0d044c09e00080a630c8b762fc8c9213c86f65dd83f20958112738412b0fa92d9027c12a027a3ba5b483fd117dcee3119ce50d7cc5631e9da5084c3fa11741470448c56722848a655412b027a3ba0ff8aea08483f21be81aa0d7845a044858a051800a3968e2e04a9c361439c89051c45a044858689b800a3968e5238b9e9a4b7812a0519c3672284620289419141c48a5fb42130278212542445f3b197dd027cade027438f6219946233995904ac10e04a41130fa85863968e2e044848a0e343f30fc85790f9cbf2078409f029800202783e60f78412117843e136c1a632843eb084850612283e9117cbf21bd8c320eb845b640851a63444132fc811702181150f9c0022fc86f62b384f20e48cae01e83ae64098d20fd978d0ece12e48343af89e810b0539279029c10a5b683b20eb80a60f943af2dd8676328435f0eb835d0ecc10a0ec80a65b6440706c8ca10ffc2b654243eb702852272243b35b6810a0ec83e70bd819611043d7557885e56043b72fc84a21bd43b35b680022fc86f6027819a12843ab0ea83af3148c8273b43ab738835f3159d99097ccc2269410b0d796da042825e3d4410b2b781090e6cbf200043872b1a4b50d7d6da0c780550d5cd7e484431f06b831b9269ab1042c10a3c396da04282f606580550bdc2b64b642bf4c79c11097c2b6066815d042c10a3e780022fc86f64f782b60678ca21bb825732b8b72504940621d9401042c00204e8c920158bde2fc810a1bd82b683e80720c1906e8998b72268828e04042137049c4614e9ced075dc52355415b738831e70a413b1049c128759ce5015c3ea0159c11042cbf21bda0fa06583ea2e19b5500adf02355400770d9bee0f99d61000c00600a810a0008c3a101851610d8ac238988923e3a02602a4003042813a00a8002001815a084a42607583de10d8d261be833e0958cfe333803a08381fa69d9a7a68c988669f8b9e2a484be2b8961e4638bcd095c10a0df8211075c02a056800207595b9084c15a042813a000800602a82120f7843610c8d261be833e06681b62a78cce00e820e7a981fa01a9a1e69e975665c4213042839a02a415b04e810a00a815a0df86fa0cf80023eb803a7a892de08392f1075c0060428d5205da32d056c10a00a8d522b594a604e800602a80868d583de10d84321be819a3f4814a2c38c26307a2561f6a1e66dc815a4b7803a01aa2ca54391fd042c02a0019686042a42630e410b0428fc25a1813a00a800690981d61be86ea084819a06b81b643f8b7e2c083663548eba3568d1e3468bbe27389d22138a323f380be46941d7001802a0428fc204e800256e81d6095841602c80727a0972e5d742571b5a27d075c6ea04e410b3f0813a00a800604281d6084e2421be41d700a80065a1a42604e8fc20428fd2354800210e86fa06681b60cf8d5a28592de2b4803a3fc925e469821207e8909042c666042817b1f7841504ec02a001817a30e8406075843604e41d7001817a30e802a909968505ec02a000959a001a3ba3548cce32e959207e94ca3be8dfe51d938605ea3ca02aa42607583de10d843244291e2083a42268c9a7a69f97a26219a764e687f21e2923d075c00200a959a8ee8d52333959207e8cba5328efa37f817a8f2a38e370953a55d417b8f28fc105dc01201e972a030414b09590a104ed5ce8ee40c33869ce6730842e602402b2b7802901bd172466972101ad80a6679cc27379ce6344806900ac0c2329800601b889e88e80aa06d819e8df96867aa808605284322c38c2e29d8a5600b83de30c836635494a63568a163358cfe078802a80b813a054857e6c897b201a997d00ac3da00a95ae1a9414b001806e0308ca6052817602a414b0308ca6001806e0528177227a239052c00601b80c23298b0e5a180862278c2e2958395030c06e30c8c8e0308b76) (ReplayFast.packedGroup 6 0x24489160ac9ece04486a605282aa4a2800a7c242b311f84de0ac814a4a2431b0d98baa2c3908a1a58a8d0bde3ba0af96da0e19e950afc3663fd825e2b3843610c8a8e0718bae80c87c67c9a2f10acc20e07e9a7e6879a3215d99710a3df02349421301e81c9075c19a0ed41cb2fca33102edb266ca9b1631d8d1256840af56995be576885e57c400b07e81f644d400700280060c680ba02b844e34980f203e8cce072831e04e41cb0028006000831a02b844e11180ee91581a60bd400702e80ae0c680020e180062ea94660a386fa11381ba0159f8634c898200e84460c780ee0cc833e1ba86c2002a4560ad950646d928a4d489f623a413b3ba917d04adf026c14117444976d02ec0ae0028002001a3ba02e98ae0a340bb002800202e950a87a82b502ec31a11180af00280020018baa0af81ca02e98ae04580ae0368cea3074117000800600282be07281d602e98ae2b383622ea82128cf8dc2008a1f67e1803a5cd883a000831e04a943650a9186705942102ec1d607282be33f800a001800262b813a02e96da5cf847e309883a91088420c7811626589b1045d42a50c94228dc871604540bb0658002067819a0c790466ca812a02e94223b685526c94253764983a1e19d8104acbaa2658f829408b0a04a41d700280060008f0e0758ace094821201e839213783f9094d8ae00041d73c398ae04e41cb0af800a00080062ea831a0758f0e07283622b384f28cfa1e2005801a008807a0ad8fbe7e181be21697360cc8bb60d741cb00281d63c3831a09480c60f282b20c781ca50d833e0cc9186494932e25a81ee3a343cb00281d61f78f0d094c2be000838600281d63c382be0c680020018baa09496da071a2563098c1e20d8b061ba8d2634c8d3e244a2d50d7d4364cb942a461925227e896a28a81ee205425300281d6000835e11f831a13983ca06d82526ca8c7a6bd43cb0ad831e4fc435f002800661580010c7c31e3208c7673941d70c681d6000435332d9df50c7dce231e9d9104ac12a3488cc24fb9f010c6c00262b80050afc002001a1be002943a075c13a2b381d50a3c6fa068844d094db2a65f9af68819ac9075c13a084807a0e5415f1229949056dc82122994d002cade0008bf200241176519c266f783ca761400b0008006002973e056811606596d9056c0060008c861bd800a5cf815a113a195056cc860848c8a2ea96da6dd86ee1128cae23c93ea1549401055c46264040a749e87168a793c5002c00200280a6045c07a0f940a7000800a0018c8a51881c5002c0020018c861118009028c48271e40571c2870e481400b00180023218c322fc800a1bd813a465964a09898c6044924234f8b4a501814e029400b0008006321813a0ad93dd001c0020028006028a1e9001c0061118055044cbb26b34057001813a001809e028943a000800a0da8bb2413838601540a3000800a02884de035cace7ae8b2d034dcde12b9bdd029d902634870261a40a300184462b7800604e8ca20008bf21bd8c320028cae551889e22a91964908a7e02894065049402503940a031814e2588ea1028c15e50140572c68d25001c00a000800692784de87a8c920df94aa0714007028805600186fa00296d20f7811611f800246587aa06e83aa0358111001c116000800a01580a2034919602982b21ea8002002847e46583aa5b486fa1ba81120cf83321b080060ff40a71ea87b20ea943a4b780a605687ee9254117000800a034835d035c0d654085823969e7638b81160d49b566fba24a66441177098e1e76340d76e384626679cde017835236f8155001c15a92587ee01896d200182be03585823958dba0559499044d90265598d202992a261a40d32b780a301580022ad800a2ec836a04480d21ea81162df8b5603c81d622c81a602841d72d5a1f60c19f02785411701580d200081161ea800a1398f0e92580a607581ba0c641d70ea815a1fb9575045c0d20008ab67a58009034c112015800a03480022ec836a2ad8c920c18b462a381d67c092e627680022ec836a0a39fd20c681a20d3868e0c841130158002002836a2f1a3ba8aa8bf21ea86f60448b4e2de9f7e33180f203b811689e83ae3b4994664b927a4f187163648d0a55941178ee80022fc8f49044c0028ee8bf21bd805632b831e0eb80a764098d20f898b9015c442045811201580a6000800a2ec836a46582560008ab61be833e06a83323fd9f86551803a0948d2a24687ae45088b1094c0022ad8ff655187367e1885a32e8d1e7c0820e2d48afe02688b23e68a1e21589e278282520fa8d82509932a493941e46082c234043eb50da422461435f2ad9e95098d6a65c884ae59142570ea943607481c60cf833205b9186494932e0ab94423819ee251d8e0207a8e6a50c41472a09111045c11201584423c341130008bf200280023248bb24659eda07140d32dc80023248b765519406095a372503a0be50040a702980561109439029cade015844232b409f0d7845d002c0a6000800a)) (q (ReplayFast.packedGroup 6 0x1800a00a8022009cbf252a8025016cc6a094404713794a9008c02a7c68b76114800600280b601680460f783660008bf22f7946255183e60088d3e7a886f652a8b0e0ef90561f1805e2448ca28a6801630c889e004a2961f889ee0c48d7202b815a1e1951219691cd017c322602404f60297ee611810e5e340472b7802b000800600a838610e8d2610c83de002836600981a606580fa03b81a22ec94aa5b4831e11f90da5589f866ca8d32260a08a56480461c7871a1df9526738402b002805e144953200183be114802a00083860f7836662b92da01b862a02796da5fc819e06683aa80891e25589546032a2b24d79ab2128804e6c8409f2ec8116051902d01bc0020e1800a001836601b96da06783aa5669562551a4368ac95764db913d01bcbb27a581460aa405f001800a02d8436016802a00092da00c809e017806e0ef821e47886ca1969d5101bc4363498cce01683da54c8139017c0020018436349802a518800a0178b120ef8d321b98996063830e22c81d1017c00610d800200c809e4368cc233394620f7800a02d83660f69f0277d95322eca03255d8012632936e90d402b00286ea00a86d6144402b1be800a06a800200184360c786fa06a84362a78d263339ea67c986ea0c3819a33f83de0d9803200a961611fa1ea004805e6029ce60558bfd017c58a3968e523cf9e9a079994e720840e0d6402b0c18cc27c09df62eb81e2211a295008c28e00883e5009c19610c96d9004c05e737400b000800a00a84f201b80a6465814a0048ca206c84162b793dd004c00a001972a0098012000802a3f2806d029c06e000800a00a80062c38f960f4406f00a8002465800a13c800643f831a05292da3d4950a05e8b022ad972a89f8b8a02f8cee265806d01ad3626ca402b02c806a0008006002817632888aa034820a1bd82f65b6964a073859a2cb90f6826802604c802a6dc833e105810280b80a50cfd40650087165034323141978d0bde196000428f2f7828d082c39a02c41772c08c924da40d32b780b302c800a8ee800201a92da0528bb23fd80060d9838655180d27e1809e5cd8d322658139034c3863fd83662c08b8a265812a2f98bb26f296d902cc6fa0cf83321ba806a3fd800a00180020348bb21a38176027820a0e180b1082cff62ec868e05da1ea50e85ba187841634fa25a06e975e2c58b12214863a04d8fd601b89e622140b30008ff62ec86ea1a381760d99f863498d327c98d3e24489163f5925e214975e02c41770d98b022ad97a60aa8bf9034c006000814a5b68f522b381760e540b3030885a0d740a3030943901ac00a00180022c3806a322936901ac00200180332c38baa307402b0349945002c02a002800600c806a10e840501ac002002803201a845202183e501ac03202c800a1dd800600084362dd8b7a02891961bd80062c0854608280690afc3d621d8862555420b00183660009f7e33180a5028cade002406b6f780a2737403302c800601a843203c80ee00086f683e8bb2592826211e811200c8a1634f820a17b40d70008bea00183662a3828e33182bd01ac002002802a02c86f630c83de0718c9222a84527aa80d601a42bf02983ae651406b01a814a056805e02b8d1216f81e5029d3c602982b335f9565079ca9a2cf8b321e18ae2611405f017994502cc39a00240476519bde761804673740af758992e0439c71017dd8e0439c79013cab278e4047017a13d00ac0060009e46287800a3218b0e2ea87760d98bf22b79f7e0a388c2899802a3a1811234fa06100ac3662c387767df8cc62fc86f62ea8c860a38ade322802a8ac9b0e8b294626dd9b661bb8d1241f402b83e8432071400b000800643f831a002919605292da54286ea1be95461b086da06d833e0138039002c00200190fe0c6800a00a96160bd402b000800643f831a00292da05284de2fd847e2eca3ba0f7836655180460f3802a29a8b02901809e03e9e4202c948100ac3667e19f020a3802a7f49f2a10e89da06f83220d340470d98bb22fd9f86137868e0aa8a6a2c083c240aa40634c80ee248869211b804608381e5002c00200190fe0c6800a542814a2ec86ea02b86d611e802658583d902ccd7214b852675f40af000800643f831a002950a0ac814a2ec83661ba86fa1a380b22c08b160f0809e11485ba03e80ee06e869211b8d3e21480461f880ae231976a27b40b3000800643f831a002950a05286ea1be8bf60ac8bb246283662a38cc600e82be07180b21b583d90afccc6230800200190fe0c6950a052868e06e84522e0a3660afa26e16e8d3e3f5820e07e96790afc8c21a3800216e8d3e3f5977231597250ace1ea052400b000800643f831a0028a662ec8be60af96d9002c0020e180060d990fe551803a1be86ea462831a7e19d2a52b800a5b68bfa1a383660e19f860aa8a6a2c08b1666192ce34c8d3e06e891224588523f542ab7e19f020d4400b43f83660e19f86551803a0c683de10d809e349828e34c8cba34f83be) (ReplayFast.packedGroup 6 0x35c3ba035957505fc99e08d8326442a51e79a903649c829619e868e0068196454417b54ba05a457417708d832605f8a2205ea1de05d419330d9d09061c32a018412733aa015042cc1a3058eb9018ca26018812606482aa25a81ee061805e0908fa23759ee209f8a164ce81c21ac810a0b7427f27f896a3e88dda3c9985e3759ee208981ee2898ed27f090fa49e8cba1fb91668f182dd061c06204982aa25a89fe06182ea3e88dda3c9985e0bd90c63f890c203b8d0e907827e55f42f727f896a3e88dda3c9985e3759ee2374865a08981ee22d9fc243e8cba459a41e07086b20b7814e5548ce28e142eb018812606482aa06181ee424908e54795166e795129078cba6b1886209f95190aac1260188fb23ed820a0119abe47691d26e791ce9078cba6b18862475827f063875e4419f01064c1260188a2609f896a0b29fae1b89f3e3a9816e06a818e068a4f607b819204e927a34388623c78f263b28dda6c6a13224196f6001419325a8cee6af819208382aa0b9886a1d3a00668e9a863c78eca20b85fa14a94d50b9ca2655494d23038d0e0afa1190aad55655f9b9e55a428f1ac800109fc1260188fb23ed820a33b80467eb9f3e6af81aa06891da06491d26e791cd095cb728df41272b78063049932236081ee289a3ba25a89fe4b6828e09fa4323748dd63768226338865a1b281867e58eee7b88b423c9862290d9126445985e17088b62ab82de39d8efe01887ee09587721bf428f4c88a260498d8207ba3ba0619fae7cf820e06a818e30983ba5619a8e218957509fcfa2087426b224921d049d322049425733886ca94a425342f91cd090cd7e54a420b35f91e5079c56615740bf21780bd075d5b250e415712f815502dc85e02d41d31748419073c9de4a741a700e937d064e1023a540cf25c80cd05ec23e3dc41778c0824101dc07609f415b1789a19055d5ca4c241533ee8535052dc066d2414783d976504ecd7e562412736091e1045da4273f88ce7474103254a24503be3823f840df2ca80dd036d15a4e1937e4de8b224dc40d75588fea56140bf1c589561d383a502dc71628080b502eca0a05380bd02bc22225c82ae28287d61d38f062728d6e3849fed009c6b600940a30ab909d025c1fa36c40270099fc62168a1202586ae02b80c222b9ec222680a21e48a0a1ab86ba070814e02e937e55695924a6957d028dfc62169376474955255d956a0ab81ee08889721d38c02028951625e8a7e3f888ea0b988b6034cd6e24340cb79ca085030ca1281540bf2f2948902ec0be46a82de473955637c8df61f59f1e3af91ad02bc276009409f3bc8efa3af8dfe1ff89c20bb40970099fc6226898e7c38a12378a0564ad92b202592ba8208ece2d0804651686324af404707a8e6a3ba40271ad804600986ae55e8a128159566027959680f9a8a22b889a0cd95a2562938a78f82ae3b39ee20baa3d5027e0565599ec2479957a07c809e08e958a001952d027d9760ab9389011c6b628480267b0809e3b4a03e6a288ae0cd80ae35e8a0a1ab91e24e1897601181ee42640af35e9575027ca127b080261ab809e2849ec235e80ae4788e7a02e938502bca128159ec21ab8f7a02b80be46a814e8f540bf2328ee902bd1ce39e9371027d1d235e95763de809e4dd402702b802502dc74e34540272849ec2815914e4b293362b78f3a4c481f600940af1ad80b62849ec202b92b64af9222802913902ec3364f6892205f8a1228e9a8a0b2888675b9f4e2eb8d4d02bce3602b40b73de80ad02cc97607b867239040af35e92c5027c09e4d040a735e9565028c2263388fa23748eca2088efd01ac2ae0888069027cd0a00840978f492c501bd636125969501ac95e3a481f209a404701191e1017e322779404f19c9389011c6725684033295a15d00ad73a4bf9655009d2f64b893064e9952d008c2220ab8a0607c9f5a7ee401326f947e7ff8809002ced24af40078a494e9000c006002801200880b65caa21e1368006004800a00080225b4802602d972a897a3ba3c3a02e0689f3e01a8151009cd8a2c48a5202d972a5a880da2fca3b9008c006004800a02d972a008a21e000802613c84163c3819e3284027001801200280b65ca802200080265b6841652a8bf23c34027008801200080c23c38bf20bd40232b7800a1be819a001800a00480b65ca80a2001800a004a21e03086fa06a8255004c0060028002008801200996d28ee40130028012000802a00c81d65b640332fc94a900ac0228ee800a001801202d925e469401300280020048412004800610d8022002819e06686fa02e4013000800a00880122b78bf21bd804600aa2660eb98e21e6990100ac0060008b0e00880122b78bf21bd8bde10da2aa80c9b0e0354013008a3ba0008006002804610d80220f786fa06a833200c83060048ace025a1aa10d80b60d9a20e2499ea225f8cc680487ca06489322c581267bb8a8d004c31e01387c20c7801254292de05580ae1038d121e195c5008c002)))) (q (q (q (ReplayFast.packedGroup 6 0x4718e6a430435b0d6802628483920e283620db81d307485310e4c0260d88a120db9a4e0e2dec28f0435b08690cd0bdc36a0d8880e5a3421b1ad8ade03b86f60da83622988219061e1960e2808602a405716386a500bc39229e8a822a28a6e297802e0159bd244a8ade061405700b835a061402f015835a015802e1b7405729e8a822a28a6e2979bd20bd900900bc0568db802d061c392438406708a8065015c18601582f72b78399015c18600b88962849f7651389923a9802e225805605ba02a3ed8fde42d90c642b901251081f20bd439b0e4a2a9061ca5e29b83922a28a8229e81866f49aea0d6c02e2848f39061c18600b911e2848f3a436418729e8a822a28a6e2978a266f4835a06190010e4c3b60e683b21c18a8287d83910edc3b20e683590ecc02e2269fc50e6c02e2279fc63ea8ea60e683b62b790d64048fde1b482220ec43b70ed8ade43543b70ed8ade3ed43b70e6802e3ea8ea6287a1de2b790123f790921b4822a0ecc06642d439b43a8ade42b43930e683910e9c0ee1bd8d527ad82190e6ca7a2a08a8a29b8a5e0e6435b29e8a822a28a6e29791110d5c4e63d2413704d82dd0ccc23e3f1432b19b94110bac36a46442e7138a0e1039c0e633d823e2618a1622e82e66128b0e0ef8b020d5861e0ba8d2e00981d50bac0263338d4232594390b9c0e608f8cf604cc65219e864d039ccf6070823e26188ba0399d2e04c865219382e68de8afa2528ee21d9868e29c8a6e2618a1622ea0fa08693ea23b81fe4ee42e733d823e22e898604c864e19486f61a396a904cccf661283be45c96ee19140e704c80e5064c1927409d1230f9d15064c1923188c4a74641930649d050b7ddbe3168c7277241373138c7e771413303b898622e823e0708a162fc81320d583be9398cce04da37a2bea3a28ff9a8a8ee41332858d5604c8bf233d8a7229b81c208f898628588ba33381368de894a8e8876607fa31104dc0ee04d41332fc80ee0708a1613ea4e6333813204dca1a8ee413326188ba08f929604d8cf629c8a6e8de894a27ba3a21d981327ea41c308f8a1607040d7035a2790b0d65a8a2409702599d109fc48661d88ce63a424b12d849e68588ce71341c326181c1080d7060a641c3080a37503bcade49782e603ba47e18c803a07086be1ba86c28b683320b7827e00082ea25782c24d9865a3e88226338824a37742c30b986be0b042eb45a920a47091b247b82ae07ea08608aa35e38191fa2d097b651691e9070d25e07042c31ba86c247141c30b980ee8b683321af86ea910803a1b0a47e0b7827e08381c247193ae4d3932a0b0856e0d641c348291c246091b207e865615b9a2d03bd25e1af86ea1b0a2da0cca47e0b782e609f82ea070832a0ab91c6448954a5428eae338865a7f98a16331943a92e8be603b432b0ba80b207042f74558e050b9c2de09f86be85392324c58ffa03ea47e497a44245182f64a982e608381f62db865a32e9a6a3498d521a592a90b7c34a8b642d30b4846e1a9427f91f832a0618a261afa4421ba925e1b082de0ba9b3a07b865a09f432b28986be91f83a60bda2da1ba83321b08002360832a703822207d925e0878ce24f4865a0eac5c283590690e9ca2603e424785ea17e09186490b8cb427b882e21f991250e8c2ae7e29fed0c1d22e00b88920c141d369381d217585aa67d439b6f4818644743932978a6e2a28a7a62f435f7308d12739435b00e820e86c43572618dc2862a32e1c943532818d8607e9e210cfcb56903432b48c8d8248d412726581250c8ccea265a4090c7dd6a0a7431b00986f90c4cbe677d9f8690a41c307093b10bdc6be55180390bac3560ec42e74a18c064c540fb03e9cc64c640fb35f8d7a4c540ef0ab800254280ee0ec82e6581954a5778ce21b290ee198894e25c95f6570875622480fa2d687c90b9ccda52389761b190ed0b7c06207042ab85f97e285e427f25a8e4103bd0fe06a80ed035c0d600042437caa51635441872b78185079c5da851418700e81861ad8a2600086b21bd925e91f82ae07e8952360821e1b38ce26b590ee47c41c335f8d824ed41871ad8a2600086b21bd925e91f806236093520878ce21b281fa01889fe45b822619697aa09293c904ed21a78a9e19035c6b21bd409717899bd018c1860188d7e02580d66c08825035e2a64379215025c0626c080620618d7e07080960ac82c60018c2204e4097018818607080d60b190aa430906e02590b9070c18635f957a06190b2035417f07e9b9d03bca6e29e8c1e0c140d701881860b1802e05f81ea79a86c2947816e05d910a0b281021ce80d63f8951e55f955a03b94de5038da217e8ce23038e7e19583a22718ece3b7861a7b88e4e16390e615884561a940d70189e6a1b0910a05da51e897816e0b18d8206189fe03581c2090827e30382e654b886a1d3940620b86560e88ede23f8e4e32e81e60a5d1661bd427f555956a502871619583a2707424353694d247294d5070d51a54494c636c9515) (ReplayFast.packedGroup 6 0x7bd9f61129d8b216d98cd102c40a606442b2279581107dafe10a841e6e2442b10a9afd0fbc0264b043e730ca04a21c95690eac0260f942df00995710a9c7d64258bc605e42470a9859908cc2ca35086a61a886e256b41936809d1e129991904dc19204d8c660b7421f021807a07141e72d3a315070c0261ab957225493763d992b503fc0e691280fd05fcb7e9378e9a34940ff03984e6497821e03f914a089817e00e8ce2289865a07d86b64c8800248d86ce0ea93d105fc0e613980fe289a44289b40ff03980ee1ac80e61398a2600086b6039d2c6039821e33880ae01893860ab822a7f686ce35f8e0638295a27b89f8e03f95922549ede0799f2103fca1639a8cce07a8d561ab82fd039c4e24b180e647880ae01880fe4e186c2471863256440ff33b92c603980624e180fe2858cce260824503fd1e24b1959247186d253940e74b1823e039817e32e84e23338cee267a02e7178cca56480ae19481fa018902a4e1823203f94e5039c0e605fc0ae40c817d039c0e633284e105fcd7e56840e718e8cba1b8938653980e603f8cce13840ff4b182ae56480ae28994ca6b18ee6216a3ba795899e0cb9576561817e55880f61d58f7d039d2c6039959202b833255d817e55840e718e823e2618a1639a81c203988ee0a795a203f94162568396586a25a68299fa0fb9a6118ec23e4b181ea07e95922618a1639a81c20398cd223b829e03f94160e5961a896896503fc0fe1e544e35688d7e02b402f00b86f511fc47e138418711f81850b4c2d21bd43170c586f50bac2ea1bd462311f9915035c47e03543130c486f5090c2421bd40ef03b86f5044c47e044425f11f825d187c47e38e461711f9d2d0cec33a1bd460f11f8b2d13fc4fe1bd460b11f9ed5078c47e07845f311f8ba500dc47e00d45df11f89a1172c47e3c045bf11f961516ec47e6a045a711f9eb5166c47e6b3458b11f9bc9161c47e718458311f9c5915fc47e4ab444711186f515ec47e7a7457711f94a915bc47e52e456311f9855157c47e2ce455311f8729153c47e43d454711fa0a9150c47e8d243c70f186f514fc47e8c3453b11f977514dc47e5cf453311fa0f114bc47e865452b11fa0c9149e1121bd452311f9f6d147c47e3d5451b11f97cd145c47e614451311f9ecd103c40e1bd450f2f986f5141c47e77643830e086f511cc4721bd44fb2f886f505ac47e05a447b11f84790ffcbf61bd43bb2fb86f5059c1661bd402f40c8322330802d0c2c02e1bd40af13983fe02b830a4e1872e564430b4e1823a9249586558957609d95a20ee80bd02bc4fa0c2959222d9f0e2849fc6478a05622692c6471956255d958635980ad13ec30a56495a22849ec24b18e7a478430b283a03e7b0a05622691e208884f25688cda25d957655895860c294e513cca0e8158026333a1f65f59981139c31a0ffd59a03b86f60ff93150c4cbf60c444e37ac85a601e9ff5137c286137848612096a5137d722124969503ec0ee1bd8ade0c686b203e44cf13398fa12198d9133c4b61279c3d09fc27e12d84865e044af344943d0e3d9121279c5509fd78612797e9045c4ae04584b612e996265a88ce623424b63d824a886838e1229a1e2339c79045c1161339075092c24a09f9075136c4960f644af886838e12f9a7a76288ce76b402f00ba1810bac02e0ba431300b8311090c02e090410b00b8109128c02e7ef412b00b8129126c02e495446f00b8eb9118c02e714445f00b8e9d116c02e7e1444700b9495110c02e7df443b00ba075106c02e87c43c700b83c5105c02e5db441300b9dfd038c02e038440f00b9df5101c02e2a3431b0d283190ffc6b21ad80010fec4865ef43f317c9b8d0face5e195866a46e43e7220955e560886e5664233421829e08c823e56b409702583e61779dc10f9db1e17d9aad025c09667a43e30f8969e5b143e316b85e25d443cf0f396290f6c3da65085ca64743db16ba1a10f5c53e5bc977a59943cf12296990f2c9166b743c358c969212b96dd056c49a41c8d4200f815a17989f10ecd4560ed848e1299a6d055c3b20ed85b20559a150eddbce63643b3530848e12985b263e439b0e694550e4d4560e485b20e2435b0d683b274985ce75e43b30d685e616c9d4d0e6c39216d9d1e65a848a727439372d99261229c690e2d4c2689435b6a79a5616d9a65086d71270085e62d742078a19641051d6964bf9625049da5a2a59bae4e4994217298b5041c10622f40cb0099f4502cc02e0499f0100fc1468479ba9007c21a0e6908e0d6801e4308fda07e80624039ad642c401f007821a3f6835a018900e0e6908e0e490de0d8836e33380ca0e2401f0868fda0d68062403839a42383924378a2600f801e0d9836e08180460d380b26738616670439b0868392437835a289836200f801e0dba3023ec896a3f68206011806227f900e0d39aaa67399be1ab85ae426439335f83590e2df4a07a94761ab85b902cc21a3ec8fda0e280b2437438b0868fda00f801e0818fb2)) (q (ReplayFast.packedGroup 6 0x33080de0c2822233a8d322c780ce5038e2a50140cf033866a37740cf55f80ce55644a77f181b67cd449713c80a730ca3ba0098a120298bc635640a735e8c3212991e68ee8496284a05602984ae562823a226938a80f8a2e002891a07c957a21e945a4258ee61f4887d12bc81235e8c3212991e6125a3ba284a05655e939e3ab9a8a0cd938a19894e9129cc3228da3b9125cd7a4b24493226a03d0dac3620da82b90f4c4ae14243cf33b8f4104cc132504438f00792390e2c11e05a41d30749a4d098c38a09884b61309695036c0da4dd40df03f838e45e91d247380de47540d308891c61d380d27c840cf19a80cd0f0cbba325438f00e91d90e2c49209843870f083ce125848258e434b8ae838e0e183d20d280ee1ad838a00084b612784a61759a1512bc75212284b671e44a712d849e710438f1ad913203b83d20e184fa129838e03b84ae14485aa133450b1d4848663a44fb8ae834a00044e763b84e665344af17698f5129c3d20e186b65b643db12983da62d43878ae834a0e1449358d84aa58943871248bb20e180ee2b7a489124c6b603e8001057dc7e0579ce10f4c3d206ba2b90f4d462497919603b84922b786b617786fa06d9b6616f91a60f4853e6dd84fa10084ad124c0ee2b786b60e185620c680fe00080ee1be81b61bb8c52320849113ec6ee31d9b750fec39212a83fa5f0442f10b9019124db6e1249ba511fc02649a438f63798fe121992d0d7c35e11f84b6127838e3449c410d7c35e234848a8709c8111fc47e63f8486637447f11f8d12139c486644447f34498ed020c0720208291119c60e005a45510dcd3e044441b06196d901fd19e2dc888e2659f3201f95468e44413225944d0f8d45a2939ae50f5daf24ff43a70e980a9043cc5a04343bf2179b510eac54a0f5433b13e83390b4d26e0b4436f0db8cb2101401326a8011033c86e03341e70798c2d0e4c79e5f0438b02a854283e42ff275a3a5081c41210641cf2258135070c38214241571728cf904dc852213891a49841330189241039da221229889017c0e6169852a3508136017854e0e4405f1ad805e3338d42039854601e85a6154852a1a081320e284363728ee904dc05e3518d420398206169855214a813614486861a0813233b888610d8d3104dc39204d868a27b974e16c968104dd74a16c967d017c0e608185a600986ae14a8cba35081360e483e20ea86b6017959e1a492ca4e286160aba50e56541373518d4215180161548026144868619e981e1ad85867a3888610d81ce8ee40e708185461698552009852a2b583622f181c205582fe32c85121a184360ef84061ad8136351981e22e85861cc80e504dc6b62b58bc6081852a16981c20558cb20d882fe15485120ef840610d854618d868601e8ada0098d461f18d3224480e7245888625b87da32588b204d80e5070c46615180161a08bc6154852a1a581c210d853213980fd070c6b6119854600585522f18696070807a1138d1e199868a03f856a5b396ca19d446719f82060f88bc60ea85460058682070802614a86b6017861619b92ca162952a565869207e938a1b39a110f8c546005868219f9d7611e85867d343ab15180161a0855214a83aa10d866d070c39e0bf81c20eac682081867e19780261ab86421ada3220f8929218593564f5951d0bfcbc608185a614a8ad6055851219e9e8e04c8586607413314a8cb22b58546006867a1449e8e11f855201e844e1698d1a2dd8b7e04c892e250824e1ad85860ea8465070c39e2f18206151801615480262b58cba1a08d460bf847a153867e29d868a1ad888619085863358696039856a2f299063f883e207042ff1a082060e780261ab86661ad867e190805e18592ca567952a565869207e86120bf93891a4d2ca018959d199c5460058bc615486961ad80fe2f294d5081c5a6350945608186ba19986911aed63e5c597611a5cb7614c8c951a4cd4615389ed19dc0262b583628ee8d460cf89ee2ef812919bc5321398c9603f41cf32981ce3254667350868a1699455192c1fa8a8459b06b8159136c65e0f8d52201892910f2d53600985c608384da16685b619982ca6dc8a1645d864a0f88a5a0b2a16a0f2818e7eb805d199c34e6ae464b14885c50f2c3ca34942471a2824516bc576071459b54d85c616b864a13689ba16b95360f885c6192859a22f464b4ba84f66d844db13685af49b9535136c5ae17884da74d9a5a12c8482753835671b46473538a1617c44db16b85e20f8953612984da1329c6e753859b2ec8d4a16644a70f684a50f2cab600783ca4b99eee11684161018d2a7ca8b028d083e918fd7465d685ae5ab463b8e390160a744677a98eea67999ca61b99da67099c631b84650eac0260d3823e2528a1e03f83aa22c973231b977d139c4e618e9cce72d85b2690463b18e863e16c9a4630d9a3d18fdcca30d9cd118edcba30d9cb1139c4e63108c666a59d4616c9d71139d6b213985b26a48c4e6a644e77508c4e75244e32618726) (ReplayFast.packedGroup 6 0x12f80da3664093017945602480cd02cc0b22394167009834e025415305981c1050cd46015412b04a84b212e9bed04addaa12a9bfd036c0da17985b272f40db69285b668a40cf06485e65309a1502ed4560e69a6e1239ac20ed40b302c992a16c994102cc5e6173991d024c05e02480ba530848e02c996902ec05e0249a0261d80b31799455024c48a12f9c9e0249a2651585b671a81de6ad808e2b69052085828a78940931799c7501dc0fe00bcd8200b406f0a1806e120848a589405719f8682091402f4b08013029809a0048d824e0802e32e8cce5638a0607e80561ac80760248cee0939fae1b89532194816e55794e27fe839e255856a301858e2368ee63be8e4a39c8dfe15691be180409301d809a00b8d820298056333958e32e90d243280124e095225388c06024910a47740931b28ce21ac81fa28188b62579116089865a17f8ee63be85921659f963bb8efe39c8dfe08b862635d8af218189c634e837a0dd82ee050827101dc0120268d824e0805630c80a600b828e0b28d461ac8cce56381fa2818cba3c3855215c837201d952219586063998e6e7e58ef623689023d394e101dca227eb94e230c8c066e996965e68c25015cd820268c32029802e333958e07e8a063328cc20049382433807649b850e103845a0b294e2301809208d80b23c393ce01586e240a8651015c0b25388cca433845a333958e32e95221b293e219580563b988de4f18b525cd40573929f96155861a115805502cc99e0cf40930268d8200b80124e080a653880da333958e07e8cba477895e4458ee63be8eca369809101dcd8202680a600b8cce56381fa32e80124e08076477895e4458ee63be8eca36994e20368093024927e54840937eb816e063a31e5604077360809a02980124e08176004809a360938208d80a62678c3200b8cce56381fa28890ce49b94e230180760b18c2501dd02627594a601d8c5e02486a62f0905a11b94be6a540932748cca3338cc211c82ea02c94be41793c676d40772748cce6a6905a34d8b6276e847202c93c500bc09a36080a601d802e433926e090402f01d809a36090ce029809214383fe116802e385955d00bc09a36080a60049382433815256380922f180da47781f200b90962c8945a26f95823b9818e3bb9fae538952230186ca443409301d926e3544077026828e0268d8230c90ce0049382029815256380da0538bca00b86ae07e83e2557807639184d28008f0d01dc14e2828dfa3b0a0b226b402f21680120268d824e08c3202980da21e886655795823aa89d644b87da353926e3e0a489004cd8200482ae02680a65638cce2858e6a07a802e5608d5649b80ba036402f029809a004958e87d8e6a024802e1cf8982794402f026802e4778a1e0298c32004958e87d8e6a0248a16333898222e90ce3dd80da01d86c20aa8d4e26d926e7bba48901dca0a39a81ea33389827d483a21ab814e3548cc60c4402f0298c320268012563a1f639a809243381fe00b817e224899a0c1843a1de402f026801256380a6285a1f633384e22af8d25004c09a02980ce0368d82477801232e8cca07e802e5608076557887a5168ee6795812a821952104ac1fa557895632ea02e2c7826624194e21b49edd01dca1e07e88ca1d5812a33b833280d807609a412b28195228218e062d080f6237871209a402f360809a00481fa32e80ce47780da0ab881242f8c02219955e02e802e088952102ec8661f586b202e402f0298c320268cca433899e0c8812a330926e00b840e0ba8c26420422308a86ce8219ede38388fa3b54013033809a36091de03680a640c952200488fa088958230088668078ede384a085088c0ce0268d824778012255955e0299032548822a4ea8c3228181fa03d8ce20ab817e821826a3c38e0638287121959ee22d09f8e7fa88dd004c09a36080ce47780a640c95224cc80a602680da36080ce477801240c9522338822a4ea8a0607e88da49b800217685c27e4a085004d0325488ce208a899e28188b60ab814e2f281fa51688d68f7955e1c48dea37d8efe3af80f61d2801262094722249581037c2ae8d440cf03380db0268d8255c40cf25781f20ab80ce3818e0a7b88b423768e9244585da7f740cf0ab9fee0338d660b840cf7fb895e281809a3c8a4c61b494e1026ca127b08c3202984967f19f36030889a0cd80da0c2809a55f91da19894dd026c49602980c27f1889a30c9f360cd80da011830a0268252475409b12580a60309fc62268c327cd8336036802603381b65b6820e01182220c28b9206e809a3f0801e471895e0ab80261b38d660b88dd67f7866a03781d20f193f50c2cfe247491c61b494d5088c0267f19f3606d8fc25b68bb2034e48a33280c9033c0a6125804608380c27cd9fc60098c3203381e2021833622680da0aba44e0538fe2554956a47486b222d895e03440cf12580c2029801e03380df284898e009833e7d18cc20c240cf7f1889a30c898e7cd8336036801e28480267d18cba))) (q (q (ReplayFast.packedGroup 6 0x41803e19e868634285e252c89ee025a27a49e959e1a4938a58887d22828d6651d82ae82b404b0128d4601e80725c185b901cc04e0128d4601e807200a8d422d786b600b802607f82922ae81b6329807501cc07206b8202182407b0128d4216086b6013802e00996128ee806a334807a06c80f603c9b4e2e38ca501ec93a245802e00a80260a8960a8fb817e32b404b16086b6013802e009807a35280762fa804a2458932584a07213880f6419960a075404b01e8d4a01384f601280820a68609012c04e00b80261ada27a7d2a2a207e927a04f86ae06b804a64f91aa78c9565013c6b600a804e2d7802606380a2083863208940a3013802a009818e2d7971200880da07b820901ec02a1918219013c04e1488d4a350804e009a33600881668a8404f00a838641c850200986b60568d4208383ca00f863219e8d0a05d94b21a4804e1b4a26501ac02a81c822e085402b00a926d015c64a89e402b01a805e0158d4201e802a05184ca12c963501ec06a350868201780565b0814201ac6b601a40571ad806a01586b60089f4e0b9405722e8d460e2a15a245805501ac02201a84d601e8506088847901ec06a135807a025c0260eb407b01a86820df80b101ad26e1a085c600992ea49ea27a05383d9008c07a009802e008806a01886ae0288096009813200b8eea08394e249b856668b4097008806a018802601d8096031955d025c02601d802e008806a018958e3ba80967c6406b00b8eea00980764af92c24ad806a031c256350a41d01adb9e4ac4023008802601e80c600b820e0d3926e0dc806a3ba99be3708d8e14b99da61b8dc6679406b00b820e1ab806a037402301e80c600b820e1ab9326490806a503802245e40df01199d1031c02600b834e031807501ec02e18c406b01a8079031c02e7c6926e0e380463508d46083966e59c805601440a300091de01d81ee19a865a50495227c6953237b955e260958e025c07655c8d423e4817a10a407b01e80de0d380a2025804635093a249b40a30d399d501ec0127d980fd01ac07a0fa806a0f3801215e8cfa03f406b01e8dc20008d8e011a1f6038940e45e81324c98a06028834e01a816e03181bd038c66a082834e672842610899e23fb979d01ec99e0388946401839601e829200b834200040e3267829e18e9b35037c20a19a8131034da4268c84c667c401b11f801a2ec9f66034401b1299fc67d9802613c831a289841a02b80120328cba00695320f38b1e22693f9006c02602a96da078801a03282320c69f6609786e6489409f0f080a9019d4622a8a3ed012c27a08f828225089220d0832691285ee00b85c67d2868289e8066056821a02781b68ac87bd00bc99e070802e037823e18e804a3338d421a0867a140859e4e3a275037c04a00b81c256b8682006a32e350926e1608501012d26e00b81c226785523338d4635080de04980e217c8049038c01e0b9805611d892e2319706038829d049c0de00b8cce17c9611037c02e9128cc23328d423518cce0708552049899e00781da415845e069868a19f847679a8252126857e03787cd094c92a18f80df3e280de019809d069c1c200b85523508501049c02e070899e33ba02e08f864e2c0a25a5ca8cce0c740df4a486ce488409f1ab937255680de54440670278a7e0198125027c6ae3f893760379515019c14e21d809e069951e1b38065027c6ae07e87160279459049c0264e0958e0b782ae07e990e439402f49b8d26070899e40c9f2a7f48ce609496e27748cea1ad801e009802e03f838e11085f20494253496829e3fb85c61a0859a49b41c391281da070826d093c6b601d41db0098075070c1c203c81da3468452017926d076c1c23398cee774801e3498b7e10590a609389da0768d4e81c926e13b8bb2041424f3498b7e00781c23398b6a1059f1a03c891e1ad8cee774893e24d892a009910a094824e06a88b29238bba1b986a9093c0fe093a3be00483ed094cd4a7bb424f681a4a22ee926e147864604141c3937899e34a874287d9cae07080f2937899e34a874287d9d6a093827a49b8d42017850220a91a5093dd6a808926e01791a5091c80220187d655f87165554243139846a1d8423708d824212d849e6b442436279af508dd89662640cf17d9a31024c05e0338682024422f0238501064d83287497c502ec39a0ec945602e85b612f8191088d1761859cad082d13a01891dd05fcaba05f926e3508d461408b5e0889dde0828227009869219c84da7ed8175088d26e35085020098916288893a2879ee68ee818e2de80f20a8927a06d82be5ad84825be420b49b8d42009820a245893a088822606380f2146829d089c02619f965e88d83aa89942235b086820b0420b350820a140926e3518aba05f8055082d26e3518aba05f805649b8d463508aba0098b5e06381c207fc17e5c485b26d88cb2157901e33541c3146926d063c34e512417f22ea3f5059c02605981765bf869105dc20a47740db4b2867244e40cf0d680b2) (ReplayFast.packedGroup 6 0x2c80a2010810e03c400f6bc8026333812a0838c32070801e405843e10c8f9200381ba0008eea678996e67295aa670401f6bc801e042802a2dd83d602781e500adaf202a801e0098cca330807e00a8b460ba402b0278c961008b0e00a412b2679af20098cca33080aa41582e903ec8aa2dc8996007923a0958bde2fa84a21d687ba1f240d32858cce04940cb100807d01dc0fa1f0807901cc9d603d4007000800601d938a1a488ae01c4077000807605194ea05c800621692ca0328c0a56888ae22a813201e812a27f89623ca85f9032c00201d814653a81724b282ae001885a032813222988ae01e95a23e18ede384832d032c2ae27fa18e0be8902241a10a28a4007000807605194ea00181321a4938a20c886204a40070008076001814628480ca4e283363dea4765688c263798079032c002284807605194ea4b282ae0cb8e062d0a4aa80fa056479959601e8b9604a4077000807622681f24b281d64e2a4aa47980d23818b424458cba03240d300092ca53a86d27fb407700081f203481d64e292ca04c805a00b816e01e812a8318f223ad9b9e04e87160b68cba01d41f3000959600081f2479924a04041f300080d2075938a53a92ca1b49b3e1248131034c00207d885a075938a53a92ca92aa03e479959607c895e28186d27fb8b260e8812a3818b4203441f707d807a04c887604a41f700081d64e2816e0308059075c00208e869105bc16e7dd813105bc00228994ea4b2812a040959605b80d66bc416f0ab80f6275a1e605b98aa0c04147000958904cc002567412b0009579040c0020168a16035935903bc00201c409b21782a501ec00202691ce28d8079026c00203b807a4ac81025569a8a80f95520cd88ae226937255886620264103000807a0328cba4ac91163b99e56040956609d8129040c0024ac807a0328cba4458ee6795810204ad3724f99fed040c00201e8f7a60340ef00094d101ec00203b82b201680024ac812a544807a4dc94d200080ee1b1822a42a923a55681020889ede32e829504ac00201680ee4ac807a4dc82ae42a93e648e955a04a91ce7fb81f2850955104ac0024ac80ee01690aa48e955a40ca02e32e846208881fa554833a0af9ac5042c89e6bc810a32740ef000955d026c002555407f000809a016807e45e81324c99242504903a32b923a50381fa5019b9e6b5940290b80ed01fc09a07580020269242504903a04a9406016923a01f940e3cc940104ac002026a226000809a50481324c99242502a0063c79e566f093dd026c002284809a7b09179026c00204a940628481464c982ae02694167dd88ae378940280f894e50381f21c593463d7414700082763de8071026c002026812b000924102ec0ba0288782041406300094e2018927501ec00201e40fb07a81461e2825e00840ef00093f5034c7ee0b688d501dde62009405b000807500ec8b206a8855000c31a00e800200e837e0d2822d00ec31a03b822200ba44a2b780fa03f9c0e910820e00e81f60d280de07080d21458c5604a40230088059034c02203442370088235027c02202741530088151090c02209042670088369098c0220e4425f00883f9094c022098412b0088129057c022057424f00883d1092c0220d7407f008807d078c022078423f0088249035c0220354233008852508bc0220e941870088185089c0220bd4223008828d042c022042421b0089201085c02213f420b0088cc5080c0222d2414b008814907fc0222e141ef00896b902ac02202a41eb00886ed077c02252941db00882b5074c02215b41c30088fc1069c0228fa4193008a395063c0228a3417f00881d105ec0222e44177008a305059c022592415b00898c5051c0226dd414300896d9049c022355411f0089945045c02271e41070089cdd03dc02235640f30089845039c0226f740e300897c9037c0220ae40db00886a1033c02276440c70089ce502ec02273840b3008978d028c022602409700886a5024c0221a640830089c7d010c0225fb40030d28022529925e00880ee2b680021a785123578a1600ea3b2045400300880ee01080aa1a381e2023800200885d616a96ba12d987d01ed55e01892b101cc0a603f406b03f806a01d406f00883f21bc85ea033406b00680a5019c0a602b405f008847e00040572ae836d014c02222b8001013c02214a804e5b682625928435013cd3e14a804e008851a047a121013c02246584dd012c0222859b7222186225aa402f008800100ac02211b40273548023009824e013834a008802e013926e2b6854201788f60d2852e009927a8a880526c382b21c5804a00a4053009802e013926e2b6854201788f60d2a2a2518959e32f804a025989100ac02e49b8ada150946200a80e668d404f49b8ade00b805e00a804e147805202e81de8648069014c02e0178645013c02e0178ada00a809223d804a0198051012c026008805500fc41e064402f49b802a00986ae013802e1ad804a140907201b83860568d4235281ea)) (q (ReplayFast.packedGroup 6 0xca1ea00f8241001c00e286803200b802206e9fc628b80062448112092403f000807a7aaa1ea04a4017005877e093403b740981a1e09cf9009c022009403300880f500bc00e3db9f3603b4017000802e005849e5fe402f03399661279c99009e0560034023284800d005d95e5e499661f08071003c05a00b802200e800e03480166bc8bde2fa80260869fce0638582128a0725188b761ac919601b807e15980c9009c02e01680166bc80221ac8cba2f180d2003813e03e810e4af807603c401700880d2016800e00e802e00982562b4807a00585a61ac80324af871603c40170098cc2077801608580da0258b763e48dee18ba3ee0678145005c26604280263308cca11c837e0ba84626d38c9606ca23a04c400f016802200f800e00980aa07085520788b76005809e11e403f0168022089803a2f78bea1168d2a0168022089923a003802e34f86b201980fa4af80f27a8846601e8716093403b016803a6bc8022265807a267898200b86b205b810e4af9b9e03c403b248805a00880260778d1e3298c96227803a00381c2027816207981d100ec1b606c819e00e99de8d5837e1138096036862a0244023001803e336805a00b810207d818a29f8192010807a05e8172012885a00880d66bc82960ce8ca66d380562c78aba2e382d207e80ea054865e17485aa0688cf26ed404b016802e040803e010817205e807a07d818a29f8006064804a053805e014812e2279cf612a84866fd837e724405322d80be78480520a9405f053805a01e88b600b995e642889e12e812e08180b60ef80531f58eb235882d63a0404b016802e040803e010817205e807a0018cda07d818a29f81926bc8296012813e0b68232026981e04b889e3299d3e2c785aa03a404b010807a016810207d81920a58cba7868ef23af803e05c80060628a7e1ff89c20d44043001803e336805a04081f606280d66bc88aa4588ca6073946d00fcd7e001401f00781e900ec45201f803e10b9afe10297d100cc17612e817612a9bf9008c76e083401b73d87867404003006805e000808a8ac816a0d5811a0488049000c00200b401f07c81d6219812d000c01e01785be0088a26007801a06d9f360004023008801e017944e262898e2e0401f017801a0078086072401f006802e22b805e031807a46580ba00a81ea007878212080e5007c1161e08081006c05e01481420079eaa007807a014801a090808e0478786010401f00c801d006c01e0068033229802d006c01e014801a06a8235006c0520078c920508ace0068032922401b014801e32481be05093c2076801a0cd8061006c1be0078c9201481422b385629228bae006803a04e8142150a05d010c0b21228041007c0a2187805205780ae037807a02e81560f7801e1e0811f047848a0454157014818605040df0378a1200b40af0148ada05040a301481422b68021014c5ae01480a22ec802e28988a601ea48a87a8aca056808e31e80ad014c0a20148107071853632840df815802d031df7600b40a32ad8bb215d81c6324a489023c0a2031878604140773378079008c7c2008807901cc78601e406705081660948111002c0760028896104891a055400b019800a03740672848cfa01c8182019808605a406701c808e0028896326853602a4003000806501ac00201a420f00082bd081c00209140130008011080c0024fe40a700080a507dc0028a840d700080d507cc0020f941d70009571073c0020ca41a30009521011c002011419700084e9064c00249e418b000a27905cc0024f1416f0008ee9051c002929413b000834d04dc0024ae412f0009581043c0024b040f300092b5038c00244e40cb0009275024c0021b94073225800a28b891a01c8849023c08e02489e27ce8ac22259b46286875e2e3843e08781c61828cf9024c8966c48849023df3a2b088966d183620028076305834604b8a3a062819a02a8536054820501dc8960028c9d00ac26209780e21208041002c8960028c8600a813601d830e80f934a6bc8a125138576246884627a813a0694077284800a321889628b891a21189ea24480f2036402b28f8a3a2468f45002ca12000802a024800a2258ca2222a03e8dc8a2e244891a023807603c823a1b980ca168a341032c8963289b460018a2e2468a3a024823a04e89ea0b3884a10e819a887824a0e04077225802a222a03e8dc8ca228b891a6bc85ca01d40930d9836204c408f3068baa023400b2258ca23068baa00a888a80fa3720028a1228b891a064808f11184061728ace01d400b284889628b89922469b4628e88c22a1802a222a03e8dc8ca2286800a05189ea0b3884a10e819a0438142024981e02385a208f82f20c580c9051c83e0369196071413b000809603685a21b941331c8844a01f412b09f8786093402b00a889604a8ace2b183ba328814205682021728d063da800504ac21244081a2073875e08981422ea8406043c8c203cca1a6bc8a12044402b225819606b8a3e0bf8a39007c27e) (ReplayFast.packedGroup 4 0xe0008a360054003004825a003801e7f184f2006889a0028002001804654b40030658001007c0a6000c00200340070018135006c0064af401700180e1004c00603c400b2298079001c00e004800303f8cfa00880320018ab6002822601a8bde324801a2de8b4e01e8406049820a32c804e417801e00081ee12d801616a85d661f401f14e817d006c03201a800e7dd800638d8c920089b461ed81a5005d93664c87825e2400b00c946200c800600b81b600993ea01e81ae0028b0216f8b4e01f919607a802a05281fe1e083f66e5400b00c800600b81b606680161878ab62138bae922800a003401700d802600b81ae00080320018b1e008801603f8126110820a32e86b2080401700c8006009802e06d8ab630ca48a2e08bb27f1801d001c03200b800606d81ae005808a3b6892624c8022182401700b800606b800206d80321f0807a005848600691965fe877e1e297f5006c00200584861f0807a4659c9a72587825ff40171f0807a005803a006981500ec77e1e29811005c7c200e8079001c0320018022019400700380c201e800e001800200f88ae0419eaa005824100fc006)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1.H2 := by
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
  have Z141:=m.sepC 3 (by decide)
  have Z156:=zu 3 0 [1,11,35] (by decide)
  have Z161:=zu 3 0 [11,19,35] (by decide)
  have Z162:=zl 3 0 [2,1,7,11,19] (by decide)
  have Z164:=zl 3 0 [2,1,7,19,35] (by decide)
  have Z166:=zl 3 0 [2,7,11,19,35] (by decide)
  have Z167:=zl 3 0 [1,7,11,19,35] (by decide)
  have Z172:=zu 3 1 [2,7,11] (by decide)
  have Z173:=zu 3 1 [2,7,19] (by decide)
  have Z178:=zu 3 1 [1,7,11] (by decide)
  have Z179:=zu 3 1 [1,7,19] (by decide)
  have Z184:=zu 3 1 [7,11,19] (by decide)
  have Z185:=zu 3 1 [7,11,35] (by decide)
  have Z186:=zu 3 1 [7,19,35] (by decide)
  have Z187:=zu 3 1 [11,19,35] (by decide)
  have Z191:=zl 3 1 [2,1,11,19,35] (by decide)
  have Z194:=m.sepC 4 (by decide)
  have Z244:=zl 4 1 [5,6,12,20,36] (by decide)
  have Z247:=m.sepC 5 (by decide)
  have Z255:=zu 5 0 [4,13,21] (by decide)
  have Z256:=zu 5 0 [4,13,37] (by decide)
  have Z266:=zu 5 0 [1,21,37] (by decide)
  have Z267:=zu 5 0 [13,21,37] (by decide)
  have Z269:=zl 5 0 [4,7,1,13,37] (by decide)
  have Z270:=zl 5 0 [4,7,1,21,37] (by decide)
  have Z272:=zl 5 0 [4,1,13,21,37] (by decide)
  have Z273:=zl 5 0 [7,1,13,21,37] (by decide)
  have Z276:=zu 5 1 [4,7,21] (by decide)
  have Z285:=zu 5 1 [7,1,21] (by decide)
  have Z298:=zl 5 1 [4,1,13,21,37] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z320:=zu 6 0 [14,22,38] (by decide)
  have Z321:=zl 6 0 [7,4,2,14,22] (by decide)
  have Z323:=zl 6 0 [7,4,2,22,38] (by decide)
  have Z328:=zu 6 1 [7,4,14] (by decide)
  have Z330:=zu 6 1 [7,4,38] (by decide)
  have Z331:=zu 6 1 [7,2,14] (by decide)
  have Z333:=zu 6 1 [7,2,38] (by decide)
  have Z335:=zu 6 1 [7,14,38] (by decide)
  have Z352:=zl 6 1 [4,2,14,22,38] (by decide)
  have Z380:=zu 7 1 [6,5,3] (by decide)
  have Z381:=zu 7 1 [6,5,15] (by decide)
  have Z383:=zu 7 1 [6,5,39] (by decide)
  have Z384:=zu 7 1 [6,3,15] (by decide)
  have Z386:=zu 7 1 [6,3,39] (by decide)
  have Z388:=zu 7 1 [6,15,39] (by decide)
  have Z390:=zu 7 1 [5,3,15] (by decide)
  have Z392:=zu 7 1 [5,3,39] (by decide)
  have Z394:=zu 7 1 [5,15,39] (by decide)
  have Z397:=zu 7 1 [3,15,39] (by decide)
  have Z400:=zl 7 1 [6,5,3,15,23] (by decide)
  have Z401:=zl 7 1 [6,5,3,15,39] (by decide)
  have Z402:=zl 7 1 [6,5,3,23,39] (by decide)
  have Z403:=zl 7 1 [6,5,15,23,39] (by decide)
  have Z404:=zl 7 1 [6,3,15,23,39] (by decide)
  have Z405:=zl 7 1 [5,3,15,23,39] (by decide)
  have Z406:=m.sepC 8 (by decide)
  have Z455:=zl 8 1 [9,10,12,24,40] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z471:=zu 9 0 [11,13,25] (by decide)
  have Z472:=zu 9 0 [11,13,41] (by decide)
  have Z475:=zu 9 0 [11,25,41] (by decide)
  have Z478:=zu 9 0 [13,25,41] (by decide)
  have Z489:=zu 9 1 [8,11,41] (by decide)
  have Z500:=zu 9 1 [11,1,41] (by decide)
  have Z506:=zl 9 1 [8,11,13,1,25] (by decide)
  have Z507:=zl 9 1 [8,11,13,1,41] (by decide)
  have Z508:=zl 9 1 [8,11,13,25,41] (by decide)
  have Z509:=zl 9 1 [8,11,1,25,41] (by decide)
  have Z510:=zl 9 1 [8,13,1,25,41] (by decide)
  have Z511:=zl 9 1 [11,13,1,25,41] (by decide)
  have Z512:=m.sepC 10 (by decide)
  have Z559:=zl 10 1 [11,8,14,2,26] (by decide)
  have Z565:=m.sepC 11 (by decide)
  have Z573:=zu 11 0 [10,3,27] (by decide)
  have Z579:=zu 11 0 [9,3,27] (by decide)
  have Z586:=zl 11 0 [10,9,15,3,27] (by decide)
  have Z587:=zl 11 0 [10,9,15,3,43] (by decide)
  have Z588:=zl 11 0 [10,9,15,27,43] (by decide)
  have Z590:=zl 11 0 [10,15,3,27,43] (by decide)
  have Z591:=zl 11 0 [9,15,3,27,43] (by decide)
  have Z592:=zu 11 1 [10,9,15] (by decide)
  have Z593:=zu 11 1 [10,9,3] (by decide)
  have Z596:=zu 11 1 [10,15,3] (by decide)
  have Z602:=zu 11 1 [9,15,3] (by decide)
  have Z604:=zu 11 1 [9,15,43] (by decide)
  have Z606:=zu 11 1 [9,3,43] (by decide)
  have Z612:=zl 11 1 [10,9,15,3,27] (by decide)
  have Z613:=zl 11 1 [10,9,15,3,43] (by decide)
  have Z614:=zl 11 1 [10,9,15,27,43] (by decide)
  have Z615:=zl 11 1 [10,9,3,27,43] (by decide)
  have Z616:=zl 11 1 [10,15,3,27,43] (by decide)
  have Z617:=zl 11 1 [9,15,3,27,43] (by decide)
  have Z618:=m.sepC 12 (by decide)
  have Z660:=zu 12 1 [14,28,44] (by decide)
  have Z663:=zu 12 1 [8,28,44] (by decide)
  have Z664:=zu 12 1 [4,28,44] (by decide)
  have Z677:=zu 13 0 [12,9,29] (by decide)
  have Z688:=zu 13 0 [9,5,29] (by decide)
  have Z692:=zl 13 0 [12,15,9,5,29] (by decide)
  have Z693:=zl 13 0 [12,15,9,5,45] (by decide)
  have Z694:=zl 13 0 [12,15,9,29,45] (by decide)
  have Z695:=zl 13 0 [12,15,5,29,45] (by decide)
  have Z696:=zl 13 0 [12,9,5,29,45] (by decide)
  have Z697:=zl 13 0 [15,9,5,29,45] (by decide)
  have Z724:=m.sepC 14 (by decide)
  have Z746:=zl 14 0 [15,12,10,6,46] (by decide)
  have Z747:=zl 14 0 [15,12,10,30,46] (by decide)
  have Z748:=zl 14 0 [15,12,6,30,46] (by decide)
  have Z749:=zl 14 0 [15,10,6,30,46] (by decide)
  have Z750:=zl 14 0 [12,10,6,30,46] (by decide)
  have Z758:=zu 14 1 [15,6,30] (by decide)
  have Z764:=zu 14 1 [12,6,30] (by decide)
  have Z772:=zl 14 1 [15,12,10,6,46] (by decide)
  have Z773:=zl 14 1 [15,12,10,30,46] (by decide)
  have Z774:=zl 14 1 [15,12,6,30,46] (by decide)
  have Z776:=zl 14 1 [12,10,6,30,46] (by decide)
  have Z808:=zu 15 1 [14,11,7] (by decide)
  have Z809:=zu 15 1 [14,11,31] (by decide)
  have Z810:=zu 15 1 [14,11,47] (by decide)
  have Z811:=zu 15 1 [14,7,31] (by decide)
  have Z812:=zu 15 1 [14,7,47] (by decide)
  have Z813:=zu 15 1 [14,31,47] (by decide)
  have Z820:=zu 15 1 [11,7,31] (by decide)
  have Z821:=zu 15 1 [11,7,47] (by decide)
  have Z822:=zu 15 1 [11,31,47] (by decide)
  have Z823:=zu 15 1 [7,31,47] (by decide)
  have Z826:=zl 15 1 [14,13,11,31,47] (by decide)
  have Z894:=zu 17 0 [19,21,25] (by decide)
  have Z900:=zu 17 0 [21,25,1] (by decide)
  have Z901:=zu 17 0 [21,25,49] (by decide)
  have Z906:=zl 17 0 [16,19,21,1,49] (by decide)
  have Z921:=zu 17 1 [19,21,1] (by decide)
  have Z922:=zu 17 1 [19,21,49] (by decide)
  have Z930:=zl 17 1 [16,19,21,25,1] (by decide)
  have Z931:=zl 17 1 [16,19,21,25,49] (by decide)
  have Z932:=zl 17 1 [16,19,21,1,49] (by decide)
  have Z933:=zl 17 1 [16,19,25,1,49] (by decide)
  have Z934:=zl 17 1 [16,21,25,1,49] (by decide)
  have Z936:=m.sepC 18 (by decide)
  have Z941:=zu 18 0 [19,22,26] (by decide)
  have Z953:=zu 18 0 [22,26,2] (by decide)
  have Z957:=zl 18 0 [19,16,22,26,2] (by decide)
  have Z958:=zl 18 0 [19,16,22,26,50] (by decide)
  have Z959:=zl 18 0 [19,16,22,2,50] (by decide)
  have Z960:=zl 18 0 [19,16,26,2,50] (by decide)
  have Z970:=zu 18 1 [19,26,2] (by decide)
  have Z971:=zu 18 1 [19,26,50] (by decide)
  have Z972:=zu 18 1 [19,2,50] (by decide)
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
  have Z1040:=zl 19 1 [18,23,27,3,51] (by decide)
  have Z1041:=zl 19 1 [17,23,27,3,51] (by decide)
  have Z1042:=m.sepC 20 (by decide)
  have Z1063:=zl 20 0 [21,22,16,28,4] (by decide)
  have Z1064:=zl 20 0 [21,22,16,28,52] (by decide)
  have Z1065:=zl 20 0 [21,22,16,4,52] (by decide)
  have Z1067:=zl 20 0 [21,16,28,4,52] (by decide)
  have Z1068:=zl 20 0 [22,16,28,4,52] (by decide)
  have Z1076:=zu 20 1 [21,28,4] (by decide)
  have Z1077:=zu 20 1 [21,28,52] (by decide)
  have Z1088:=zu 20 1 [28,4,52] (by decide)
  have Z1091:=zl 20 1 [21,22,16,4,52] (by decide)
  have Z1095:=m.sepC 21 (by decide)
  have Z1096:=zu 21 0 [20,23,17] (by decide)
  have Z1097:=zu 21 0 [20,23,29] (by decide)
  have Z1098:=zu 21 0 [20,23,5] (by decide)
  have Z1099:=zu 21 0 [20,23,53] (by decide)
  have Z1100:=zu 21 0 [20,17,29] (by decide)
  have Z1101:=zu 21 0 [20,17,5] (by decide)
  have Z1102:=zu 21 0 [20,17,53] (by decide)
  have Z1103:=zu 21 0 [20,29,5] (by decide)
  have Z1104:=zu 21 0 [20,29,53] (by decide)
  have Z1105:=zu 21 0 [20,5,53] (by decide)
  have Z1106:=zu 21 0 [23,17,29] (by decide)
  have Z1107:=zu 21 0 [23,17,5] (by decide)
  have Z1108:=zu 21 0 [23,17,53] (by decide)
  have Z1109:=zu 21 0 [23,29,5] (by decide)
  have Z1110:=zu 21 0 [23,29,53] (by decide)
  have Z1111:=zu 21 0 [23,5,53] (by decide)
  have Z1112:=zu 21 0 [17,29,5] (by decide)
  have Z1113:=zu 21 0 [17,29,53] (by decide)
  have Z1114:=zu 21 0 [17,5,53] (by decide)
  have Z1115:=zu 21 0 [29,5,53] (by decide)
  have Z1121:=zl 21 0 [23,17,29,5,53] (by decide)
  have Z1126:=zu 21 1 [20,17,29] (by decide)
  have Z1127:=zu 21 1 [20,17,5] (by decide)
  have Z1128:=zu 21 1 [20,17,53] (by decide)
  have Z1129:=zu 21 1 [20,29,5] (by decide)
  have Z1131:=zu 21 1 [20,5,53] (by decide)
  have Z1138:=zu 21 1 [17,29,5] (by decide)
  have Z1139:=zu 21 1 [17,29,53] (by decide)
  have Z1140:=zu 21 1 [17,5,53] (by decide)
  have Z1141:=zu 21 1 [29,5,53] (by decide)
  have Z1142:=zl 21 1 [20,23,17,29,5] (by decide)
  have Z1143:=zl 21 1 [20,23,17,29,53] (by decide)
  have Z1144:=zl 21 1 [20,23,17,5,53] (by decide)
  have Z1145:=zl 21 1 [20,23,29,5,53] (by decide)
  have Z1147:=zl 21 1 [23,17,29,5,53] (by decide)
  have Z1149:=zu 22 0 [23,20,18] (by decide)
  have Z1150:=zu 22 0 [23,20,30] (by decide)
  have Z1151:=zu 22 0 [23,20,6] (by decide)
  have Z1152:=zu 22 0 [23,20,54] (by decide)
  have Z1154:=zu 22 0 [23,18,6] (by decide)
  have Z1155:=zu 22 0 [23,18,54] (by decide)
  have Z1156:=zu 22 0 [23,30,6] (by decide)
  have Z1157:=zu 22 0 [23,30,54] (by decide)
  have Z1158:=zu 22 0 [23,6,54] (by decide)
  have Z1159:=zu 22 0 [20,18,30] (by decide)
  have Z1160:=zu 22 0 [20,18,6] (by decide)
  have Z1161:=zu 22 0 [20,18,54] (by decide)
  have Z1162:=zu 22 0 [20,30,6] (by decide)
  have Z1163:=zu 22 0 [20,30,54] (by decide)
  have Z1164:=zu 22 0 [20,6,54] (by decide)
  have Z1166:=zu 22 0 [18,30,54] (by decide)
  have Z1167:=zu 22 0 [18,6,54] (by decide)
  have Z1168:=zu 22 0 [30,6,54] (by decide)
  have Z1170:=zl 22 0 [23,20,18,30,54] (by decide)
  have Z1171:=zl 22 0 [23,20,18,6,54] (by decide)
  have Z1173:=zl 22 0 [23,18,30,6,54] (by decide)
  have Z1174:=zl 22 0 [20,18,30,6,54] (by decide)
  have Z1202:=zu 23 0 [22,21,19] (by decide)
  have Z1205:=zu 23 0 [22,21,55] (by decide)
  have Z1208:=zu 23 0 [22,19,55] (by decide)
  have Z1214:=zu 23 0 [21,19,55] (by decide)
  have Z1222:=zl 23 0 [22,21,19,31,7] (by decide)
  have Z1223:=zl 23 0 [22,21,19,31,55] (by decide)
  have Z1224:=zl 23 0 [22,21,19,7,55] (by decide)
  have Z1225:=zl 23 0 [22,21,31,7,55] (by decide)
  have Z1226:=zl 23 0 [22,19,31,7,55] (by decide)
  have Z1227:=zl 23 0 [21,19,31,7,55] (by decide)
  have Z1254:=m.sepC 24 (by decide)
  have Z1257:=zu 24 0 [25,26,8] (by decide)
  have Z1258:=zu 24 0 [25,26,56] (by decide)
  have Z1280:=zl 24 0 [26,28,16,8,56] (by decide)
  have Z1292:=zu 24 1 [26,28,8] (by decide)
  have Z1293:=zu 24 1 [26,28,56] (by decide)
  have Z1304:=zl 24 1 [25,26,16,8,56] (by decide)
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
  have Z1328:=zl 25 0 [24,27,29,17,9] (by decide)
  have Z1330:=zl 25 0 [24,27,29,9,57] (by decide)
  have Z1332:=zl 25 0 [24,29,17,9,57] (by decide)
  have Z1333:=zl 25 0 [27,29,17,9,57] (by decide)
  have Z1360:=m.sepC 26 (by decide)
  have Z1362:=zu 26 0 [27,24,18] (by decide)
  have Z1365:=zu 26 0 [27,30,18] (by decide)
  have Z1371:=zu 26 0 [24,30,18] (by decide)
  have Z1381:=zl 26 0 [27,24,30,18,10] (by decide)
  have Z1382:=zl 26 0 [27,24,30,18,58] (by decide)
  have Z1383:=zl 26 0 [27,24,30,10,58] (by decide)
  have Z1385:=zl 26 0 [27,30,18,10,58] (by decide)
  have Z1397:=zu 26 1 [24,30,18] (by decide)
  have Z1398:=zu 26 1 [24,30,10] (by decide)
  have Z1400:=zu 26 1 [24,18,10] (by decide)
  have Z1401:=zu 26 1 [24,18,58] (by decide)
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
  have Z1423:=zu 27 0 [26,11,59] (by decide)
  have Z1427:=zu 27 0 [25,19,11] (by decide)
  have Z1428:=zu 27 0 [25,19,59] (by decide)
  have Z1429:=zu 27 0 [25,11,59] (by decide)
  have Z1433:=zu 27 0 [19,11,59] (by decide)
  have Z1493:=zu 28 1 [29,30,24] (by decide)
  have Z1494:=zu 28 1 [29,30,20] (by decide)
  have Z1497:=zu 28 1 [29,24,20] (by decide)
  have Z1498:=zu 28 1 [29,24,12] (by decide)
  have Z1500:=zu 28 1 [29,20,12] (by decide)
  have Z1503:=zu 28 1 [30,24,20] (by decide)
  have Z1506:=zu 28 1 [30,20,12] (by decide)
  have Z1509:=zu 28 1 [24,20,12] (by decide)
  have Z1514:=zl 28 1 [29,30,24,20,60] (by decide)
  have Z1515:=zl 28 1 [29,30,24,12,60] (by decide)
  have Z1516:=zl 28 1 [29,30,20,12,60] (by decide)
  have Z1517:=zl 28 1 [29,24,20,12,60] (by decide)
  have Z1518:=zl 28 1 [30,24,20,12,60] (by decide)
  have Z1519:=m.sepC 29 (by decide)
  have Z1536:=zu 29 0 [25,21,13] (by decide)
  have Z1549:=zu 29 1 [28,31,61] (by decide)
  have Z1554:=zu 29 1 [28,21,61] (by decide)
  have Z1560:=zu 29 1 [31,21,61] (by decide)
  have Z1572:=m.sepC 30 (by decide)
  have Z1589:=zu 30 0 [26,22,14] (by decide)
  have Z1590:=zu 30 0 [26,22,62] (by decide)
  have Z1591:=zu 30 0 [26,14,62] (by decide)
  have Z1592:=zu 30 0 [22,14,62] (by decide)
  have Z1599:=zu 30 1 [31,28,26] (by decide)
  have Z1601:=zu 30 1 [31,28,14] (by decide)
  have Z1604:=zu 30 1 [31,26,14] (by decide)
  have Z1610:=zu 30 1 [28,26,14] (by decide)
  have Z1623:=zl 30 1 [31,26,22,14,62] (by decide)
  have Z1673:=zl 31 1 [30,29,27,23,63] (by decide)
  have Z1674:=zl 31 1 [30,29,27,15,63] (by decide)
  have Z1675:=zl 31 1 [30,29,23,15,63] (by decide)
  have Z1676:=zl 31 1 [30,27,23,15,63] (by decide)
  have Z1677:=zl 31 1 [29,27,23,15,63] (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1742:=zu 33 0 [35,37,41] (by decide)
  have Z1745:=zu 33 0 [35,41,49] (by decide)
  have Z1746:=zu 33 0 [35,41,1] (by decide)
  have Z1754:=zl 33 0 [32,35,37,49,1] (by decide)
  have Z1755:=zl 33 0 [32,35,41,49,1] (by decide)
  have Z1756:=zl 33 0 [32,37,41,49,1] (by decide)
  have Z1771:=zu 33 1 [35,41,49] (by decide)
  have Z1772:=zu 33 1 [35,41,1] (by decide)
  have Z1778:=zl 33 1 [32,35,37,41,49] (by decide)
  have Z1779:=zl 33 1 [32,35,37,41,1] (by decide)
  have Z1780:=zl 33 1 [32,35,37,49,1] (by decide)
  have Z1781:=zl 33 1 [32,35,41,49,1] (by decide)
  have Z1782:=zl 33 1 [32,37,41,49,1] (by decide)
  have Z1784:=m.sepC 34 (by decide)
  have Z1807:=zl 34 0 [35,32,38,50,2] (by decide)
  have Z1833:=zl 34 1 [35,32,38,50,2] (by decide)
  have Z1837:=m.sepC 35 (by decide)
  have Z1838:=zu 35 0 [34,33,39] (by decide)
  have Z1840:=zu 35 0 [34,33,51] (by decide)
  have Z1841:=zu 35 0 [34,33,3] (by decide)
  have Z1849:=zu 35 0 [33,39,51] (by decide)
  have Z1850:=zu 35 0 [33,39,3] (by decide)
  have Z1853:=zu 35 0 [33,51,3] (by decide)
  have Z1856:=zu 35 0 [39,51,3] (by decide)
  have Z1858:=zl 35 0 [34,33,39,43,51] (by decide)
  have Z1859:=zl 35 0 [34,33,39,43,3] (by decide)
  have Z1862:=zl 35 0 [34,39,43,51,3] (by decide)
  have Z1863:=zl 35 0 [33,39,43,51,3] (by decide)
  have Z1873:=zu 35 1 [34,51,3] (by decide)
  have Z1875:=zu 35 1 [33,39,51] (by decide)
  have Z1876:=zu 35 1 [33,39,3] (by decide)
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
  have Z1950:=zu 37 0 [36,33,5] (by decide)
  have Z1955:=zu 37 0 [39,33,53] (by decide)
  have Z1956:=zu 37 0 [39,33,5] (by decide)
  have Z1959:=zu 37 0 [39,53,5] (by decide)
  have Z1962:=zu 37 0 [33,53,5] (by decide)
  have Z1964:=zl 37 0 [36,39,33,45,53] (by decide)
  have Z1965:=zl 37 0 [36,39,33,45,5] (by decide)
  have Z1966:=zl 37 0 [36,39,33,53,5] (by decide)
  have Z1967:=zl 37 0 [36,39,45,53,5] (by decide)
  have Z1968:=zl 37 0 [36,33,45,53,5] (by decide)
  have Z1969:=zl 37 0 [39,33,45,53,5] (by decide)
  have Z1996:=m.sepC 38 (by decide)
  have Z2003:=zu 38 0 [39,34,6] (by decide)
  have Z2006:=zu 38 0 [39,54,6] (by decide)
  have Z2015:=zu 38 0 [34,54,6] (by decide)
  have Z2017:=zl 38 0 [39,36,34,46,54] (by decide)
  have Z2018:=zl 38 0 [39,36,34,46,6] (by decide)
  have Z2020:=zl 38 0 [39,36,46,54,6] (by decide)
  have Z2021:=zl 38 0 [39,34,46,54,6] (by decide)
  have Z2022:=zl 38 0 [36,34,46,54,6] (by decide)
  have Z2025:=zu 38 1 [39,36,54] (by decide)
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
  have Z2060:=zu 39 0 [37,35,47] (by decide)
  have Z2061:=zu 39 0 [37,35,55] (by decide)
  have Z2063:=zu 39 0 [37,47,55] (by decide)
  have Z2066:=zu 39 0 [35,47,55] (by decide)
  have Z2072:=zl 39 0 [38,37,35,55,7] (by decide)
  have Z2080:=zu 39 1 [38,35,47] (by decide)
  have Z2081:=zu 39 1 [38,35,55] (by decide)
  have Z2082:=zu 39 1 [38,35,7] (by decide)
  have Z2083:=zu 39 1 [38,47,55] (by decide)
  have Z2084:=zu 39 1 [38,47,7] (by decide)
  have Z2085:=zu 39 1 [38,55,7] (by decide)
  have Z2092:=zu 39 1 [35,47,55] (by decide)
  have Z2093:=zu 39 1 [35,47,7] (by decide)
  have Z2094:=zu 39 1 [35,55,7] (by decide)
  have Z2095:=zu 39 1 [47,55,7] (by decide)
  have Z2096:=zl 39 1 [38,37,35,47,55] (by decide)
  have Z2155:=m.sepC 41 (by decide)
  have Z2175:=zu 41 0 [33,57,9] (by decide)
  have Z2176:=zl 41 0 [40,43,45,33,57] (by decide)
  have Z2177:=zl 41 0 [40,43,45,33,9] (by decide)
  have Z2178:=zl 41 0 [40,43,45,57,9] (by decide)
  have Z2180:=zl 41 0 [40,45,33,57,9] (by decide)
  have Z2200:=zu 41 1 [45,57,9] (by decide)
  have Z2201:=zu 41 1 [33,57,9] (by decide)
  have Z2202:=zl 41 1 [40,43,45,33,57] (by decide)
  have Z2203:=zl 41 1 [40,43,45,33,9] (by decide)
  have Z2204:=zl 41 1 [40,43,45,57,9] (by decide)
  have Z2206:=zl 41 1 [40,45,33,57,9] (by decide)
  have Z2225:=zl 42 0 [43,40,46,34,58,10] (by decide)
  have Z2241:=zl 42 1 [43,40,46,34,58,10] (by decide)
  have Z2242:=m.sepC 43 (by decide)
  have Z2294:=zl 43 1 [41,47,35,59,11] (by decide)
  have Z2312:=zl 44 0 [45,46,40,36,60,12] (by decide)
  have Z2328:=zl 44 1 [45,46,40,36,60,12] (by decide)
  have Z2329:=m.sepC 45 (by decide)
  have Z2435:=m.sepC 47 (by decide)
  have Z2457:=zl 47 0 [46,45,43,39,15] (by decide)
  have Z2482:=zl 47 1 [46,45,43,39,63] (by decide)
  have Z2483:=zl 47 1 [46,45,43,39,15] (by decide)
  have Z2484:=zl 47 1 [46,45,43,63,15] (by decide)
  have Z2485:=zl 47 1 [46,45,39,63,15] (by decide)
  have Z2486:=zl 47 1 [46,43,39,63,15] (by decide)
  have Z2505:=zl 48 0 [49,50,52,56,32,16] (by decide)
  have Z2521:=zl 48 1 [49,50,52,56,32,16] (by decide)
  have Z2575:=m.sepC 50 (by decide)
  have Z2626:=zl 50 1 [51,54,58,34,18] (by decide)
  have Z2628:=m.sepC 51 (by decide)
  have Z2645:=zu 51 0 [55,59,35] (by decide)
  have Z2646:=zu 51 0 [55,59,19] (by decide)
  have Z2647:=zu 51 0 [55,35,19] (by decide)
  have Z2648:=zu 51 0 [59,35,19] (by decide)
  have Z2650:=zl 51 0 [50,49,55,59,19] (by decide)
  have Z2651:=zl 51 0 [50,49,55,35,19] (by decide)
  have Z2652:=zl 51 0 [50,49,59,35,19] (by decide)
  have Z2653:=zl 51 0 [50,55,59,35,19] (by decide)
  have Z2654:=zl 51 0 [49,55,59,35,19] (by decide)
  have Z2659:=zu 51 1 [50,55,59] (by decide)
  have Z2660:=zu 51 1 [50,55,35] (by decide)
  have Z2661:=zu 51 1 [50,55,19] (by decide)
  have Z2662:=zu 51 1 [50,59,35] (by decide)
  have Z2663:=zu 51 1 [50,59,19] (by decide)
  have Z2664:=zu 51 1 [50,35,19] (by decide)
  have Z2665:=zu 51 1 [49,55,59] (by decide)
  have Z2666:=zu 51 1 [49,55,35] (by decide)
  have Z2667:=zu 51 1 [49,55,19] (by decide)
  have Z2669:=zu 51 1 [49,59,19] (by decide)
  have Z2670:=zu 51 1 [49,35,19] (by decide)
  have Z2671:=zu 51 1 [55,59,35] (by decide)
  have Z2672:=zu 51 1 [55,59,19] (by decide)
  have Z2673:=zu 51 1 [55,35,19] (by decide)
  have Z2674:=zu 51 1 [59,35,19] (by decide)
  have Z2675:=zl 51 1 [50,49,55,59,35] (by decide)
  have Z2676:=zl 51 1 [50,49,55,59,19] (by decide)
  have Z2677:=zl 51 1 [50,49,55,35,19] (by decide)
  have Z2678:=zl 51 1 [50,49,59,35,19] (by decide)
  have Z2679:=zl 51 1 [50,55,59,35,19] (by decide)
  have Z2680:=zl 51 1 [49,55,59,35,19] (by decide)
  have Z2681:=m.sepC 52 (by decide)
  have Z2731:=zl 52 1 [53,54,60,36,20] (by decide)
  have Z2734:=m.sepC 53 (by decide)
  have Z2750:=zu 53 0 [55,37,21] (by decide)
  have Z2756:=zl 53 0 [52,55,49,61,21] (by decide)
  have Z2757:=zl 53 0 [52,55,49,37,21] (by decide)
  have Z2758:=zl 53 0 [52,55,61,37,21] (by decide)
  have Z2760:=zl 53 0 [55,49,61,37,21] (by decide)
  have Z2762:=zu 53 1 [52,55,61] (by decide)
  have Z2764:=zu 53 1 [52,55,21] (by decide)
  have Z2769:=zu 53 1 [52,61,21] (by decide)
  have Z2771:=zu 53 1 [55,49,61] (by decide)
  have Z2773:=zu 53 1 [55,49,21] (by decide)
  have Z2775:=zu 53 1 [55,61,21] (by decide)
  have Z2778:=zu 53 1 [49,61,21] (by decide)
  have Z2783:=zl 53 1 [52,55,49,37,21] (by decide)
  have Z2787:=m.sepC 54 (by decide)
  have Z2795:=zu 54 0 [55,62,38] (by decide)
  have Z2796:=zu 54 0 [55,62,22] (by decide)
  have Z2797:=zu 54 0 [55,38,22] (by decide)
  have Z2807:=zu 54 0 [62,38,22] (by decide)
  have Z2810:=zl 54 0 [55,52,50,38,22] (by decide)
  have Z2816:=zu 54 1 [55,52,38] (by decide)
  have Z2819:=zu 54 1 [55,50,38] (by decide)
  have Z2835:=zl 54 1 [55,52,50,62,22] (by decide)
  have Z2836:=zl 54 1 [55,52,50,38,22] (by decide)
  have Z2837:=zl 54 1 [55,52,62,38,22] (by decide)
  have Z2838:=zl 54 1 [55,50,62,38,22] (by decide)
  have Z2839:=zl 54 1 [52,50,62,38,22] (by decide)
  have Z2840:=m.sepC 55 (by decide)
  have Z2841:=zu 55 0 [54,53,51] (by decide)
  have Z2842:=zu 55 0 [54,53,63] (by decide)
  have Z2843:=zu 55 0 [54,53,39] (by decide)
  have Z2844:=zu 55 0 [54,53,23] (by decide)
  have Z2845:=zu 55 0 [54,51,63] (by decide)
  have Z2846:=zu 55 0 [54,51,39] (by decide)
  have Z2847:=zu 55 0 [54,51,23] (by decide)
  have Z2848:=zu 55 0 [54,63,39] (by decide)
  have Z2849:=zu 55 0 [54,63,23] (by decide)
  have Z2850:=zu 55 0 [54,39,23] (by decide)
  have Z2851:=zu 55 0 [53,51,63] (by decide)
  have Z2852:=zu 55 0 [53,51,39] (by decide)
  have Z2853:=zu 55 0 [53,51,23] (by decide)
  have Z2854:=zu 55 0 [53,63,39] (by decide)
  have Z2855:=zu 55 0 [53,63,23] (by decide)
  have Z2856:=zu 55 0 [53,39,23] (by decide)
  have Z2857:=zu 55 0 [51,63,39] (by decide)
  have Z2858:=zu 55 0 [51,63,23] (by decide)
  have Z2859:=zu 55 0 [51,39,23] (by decide)
  have Z2860:=zu 55 0 [63,39,23] (by decide)
  have Z2867:=zu 55 1 [54,53,51] (by decide)
  have Z2869:=zu 55 1 [54,53,39] (by decide)
  have Z2872:=zu 55 1 [54,51,39] (by decide)
  have Z2878:=zu 55 1 [53,51,39] (by decide)
  have Z2888:=zl 55 1 [54,53,51,63,23] (by decide)
  have Z2889:=zl 55 1 [54,53,51,39,23] (by decide)
  have Z2890:=zl 55 1 [54,53,63,39,23] (by decide)
  have Z2891:=zl 55 1 [54,51,63,39,23] (by decide)
  have Z2892:=zl 55 1 [53,51,63,39,23] (by decide)
  have Z2893:=m.sepC 56 (by decide)
  have Z2942:=zl 56 1 [57,58,60,40,24] (by decide)
  have Z2946:=m.sepC 57 (by decide)
  have Z2962:=zu 57 0 [59,41,25] (by decide)
  have Z2973:=zu 57 1 [56,59,61] (by decide)
  have Z2978:=zu 57 1 [56,61,41] (by decide)
  have Z2983:=zu 57 1 [59,61,49] (by decide)
  have Z2984:=zu 57 1 [59,61,41] (by decide)
  have Z2989:=zu 57 1 [61,49,41] (by decide)
  have Z2996:=zl 57 1 [56,59,49,41,25] (by decide)
  have Z3047:=zl 58 1 [59,56,62,50,26] (by decide)
  have Z3052:=m.sepC 59 (by decide)
  have Z3056:=zu 59 0 [58,57,27] (by decide)
  have Z3063:=zu 59 0 [57,63,51] (by decide)
  have Z3065:=zu 59 0 [57,63,27] (by decide)
  have Z3067:=zu 59 0 [57,51,27] (by decide)
  have Z3070:=zu 59 0 [63,51,27] (by decide)
  have Z3076:=zl 59 0 [58,57,51,43,27] (by decide)
  have Z3080:=zu 59 1 [58,57,51] (by decide)
  have Z3092:=zu 59 1 [57,51,43] (by decide)
  have Z3099:=zl 59 1 [58,57,63,51,43] (by decide)
  have Z3100:=zl 59 1 [58,57,63,51,27] (by decide)
  have Z3101:=zl 59 1 [58,57,63,43,27] (by decide)
  have Z3102:=zl 59 1 [58,57,51,43,27] (by decide)
  have Z3103:=zl 59 1 [58,63,51,43,27] (by decide)
  have Z3104:=zl 59 1 [57,63,51,43,27] (by decide)
  have Z3201:=zu 61 1 [57,53,45] (by decide)
  have Z3202:=zu 61 1 [57,53,29] (by decide)
  have Z3203:=zu 61 1 [57,45,29] (by decide)
  have Z3204:=zu 61 1 [53,45,29] (by decide)
  have Z3205:=zl 61 1 [60,63,57,53,45] (by decide)
  have Z3206:=zl 61 1 [60,63,57,53,29] (by decide)
  have Z3207:=zl 61 1 [60,63,57,45,29] (by decide)
  have Z3208:=zl 61 1 [60,63,53,45,29] (by decide)
  have Z3209:=zl 61 1 [60,57,53,45,29] (by decide)
  have Z3213:=zu 62 0 [63,60,54] (by decide)
  have Z3215:=zu 62 0 [63,60,30] (by decide)
  have Z3216:=zu 62 0 [63,58,54] (by decide)
  have Z3218:=zu 62 0 [63,58,30] (by decide)
  have Z3220:=zu 62 0 [63,54,30] (by decide)
  have Z3237:=zl 62 0 [60,58,54,46,30] (by decide)
  have Z3269:=zu 63 0 [62,59,55] (by decide)
  have Z3270:=zu 63 0 [62,59,47] (by decide)
  have Z3272:=zu 63 0 [62,55,47] (by decide)
  have Z3281:=zu 63 0 [59,55,47] (by decide)
  have Z3318:=m.conC 0 (by decide)
  have Z3322:=m.conC 2 (by decide)
  have Z3325:=zb 0 4 (by decide)
  have Z3326:=m.conC 4 (by decide)
  have Z3327:=zb 0 5 (by decide)
  have Z3328:=m.conC 5 (by decide)
  have Z3337:=m.conC 10 (by decide)
  have Z3339:=m.conC 11 (by decide)
  have Z3353:=zb 3 2 (by decide)
  have Z3357:=zb 3 4 (by decide)
  have Z3359:=zb 3 5 (by decide)
  have Z3372:=zb 5 0 (by decide)
  have Z3373:=zb 5 1 (by decide)
  have Z3375:=zb 5 2 (by decide)
  have Z3378:=zb 5 4 (by decide)
  have Z3380:=zb 5 5 (by decide)
  have Z3382:=zb 6 0 (by decide)
  intro h16 h26 h32 h63 h64 h72 h78 h87 h88 h90 h92 h93 h102 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u8 := (R u72 (m.sepC 7 (by decide)) 72)
  have u29 := (R u93 (m.sepC 28 (by decide)) 93)
  have u43 := (m.pinC 42 0 (by decide))
  have u107 := (m.pinC 42 1 (by decide))
  have u45 := (m.pinC 44 0 (by decide))
  have u109 := (m.pinC 44 1 (by decide))
  have u47 := (R u63 (R u45 (R u43 (zu 46 0 [44,42,62] (by decide)) 43) 45) 63)
  have u49 := (m.pinC 48 0 (by decide))
  have u113 := (m.pinC 48 1 (by decide))
  have u125 := (R u126 (R u109 (R u93 (zu 60 1 [61,44,28] (by decide)) 93) 109) 126)
  have u62 := (R u126 (m.sepC 61 (by decide)) 126)
  have u128 := (R u64 (m.sepC 63 (by decide)) 64)
  have bk1 := C4Bank424224423x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk43 := C4Bank424224423x43 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u43 (@R f) m.upC
  have bk45 := C4Bank424224423x45 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u45 (@R f) m.upC
  have bk49 := C4Bank424224423x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk65 := C4Bank424224423x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk107 := C4Bank424224423x107 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u107 (@R f) m.upC
  have bk109 := C4Bank424224423x109 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u109 (@R f) m.upC
  have bk113 := C4Bank424224423x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have good : Claims4 f s27318 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.1.2.1,(R (zp true [13,55] [32] 0 1 (by decide)) u78 78),bk1.1.1.1.1.2.1,bk1.1.1.1.1.2.1⟩,⟨Z998,(R (zp true [19,31,35] [] 0 0 (by decide)) u32 32),Z998,Z998⟩,⟨Z1966,(zp false [3,20,54] [] 0 0 (by decide)),Z1966,Z1966⟩,⟨(R u63 Z2795 63),(zp false [17,53,57] [] 0 0 (by decide)),(R u63 Z2795 63),(R u63 Z2795 63)⟩⟩,⟨⟨Z191,(R (zp true [37,59] [32] 0 1 (by decide)) u102 102),Z191,Z191⟩,⟨(R Z1144 u88 88),(R (zp true [22,41,59] [] 0 0 (by decide)) u87 87),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨bk43.1.2.2.2.1.1,(R (zp false [5,23,29] [] 0 0 (by decide)) u88 88),bk43.1.2.2.2.1.1,bk43.1.2.2.2.1.1⟩,⟨Z3056,(R (zp false [23,39,51] [] 0 0 (by decide)) u88 88),Z3056,Z3056⟩⟩,⟨⟨Z500,(zp true [11,41,55] [] 0 0 (by decide)),Z500,Z500⟩,⟨(R u26 Z1332 26),(zp true [41,55,59] [] 0 0 (by decide)),(R u26 Z1332 26),(R u26 Z1332 26)⟩,⟨bk45.2.1.2.2.1,(zp false [9,17,53] [] 0 0 (by decide)),bk45.2.1.2.2.1,bk45.2.1.2.2.1⟩,(zb 14 0 (by decide))⟩,⟨⟨(R (R Z748 u16 16) u47 47),(R (zp true [13,38,55] [] 0 0 (by decide)) u78 78),(R (R Z748 u16 16) u47 47),(R (R Z748 u16 16) u47 47)⟩,⟨(R u49 bk1.2.1.2.2.1.2 49),(zp false [20,53] [40] 1 0 (by decide)),(R u49 bk1.2.1.2.2.1.2 49),(R u49 bk1.2.1.2.2.1.2 49)⟩,⟨bk113.2.1.2.1.1,(R (R (zp false [15,23,51] [] 0 0 (by decide)) u16 16) u88 88),bk113.2.1.2.1.1,bk113.2.1.2.1.1⟩,(zb 42 2 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.1,(zp true [19,55] [16] 0 0 (by decide)),bk65.1.2.1.1.1,bk65.1.2.1.1.1⟩,⟨(R (R Z1036 u88 88) u92 92),(R (R (zp true [21,22,31] [] 0 0 (by decide)) u32 32) u87 87),(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨Z2041,(zp false [3,29,53] [] 0 0 (by decide)),Z2041,Z2041⟩,⟨Z2844,(R (R (zp false [20,23,27] [] 0 0 (by decide)) u88 88) u92 92),Z2844,Z2844⟩⟩,⟨⟨Z255,(R (zp true [11,13,38] [] 0 0 (by decide)) u78 78),Z255,Z255⟩,⟨Z1163,(zp true [26,41,59] [] 0 0 (by decide)),Z1163,Z1163⟩,⟨bk107.1.2.1.2.2.1,(R (zp false [5,27,57] [] 0 0 (by decide)) u92 92),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩,⟨(R u126 Z3202 126),(zp false [24,51,53] [] 0 0 (by decide)),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨bk107.1.1.2.1.1,(R (R (zp true [13,19,31] [] 0 0 (by decide)) u32 32) u78 78),bk107.1.1.2.1.1,bk107.1.1.2.1.1⟩,⟨(R Z1407 u92 92),(R (zp false [5,27] [46] 0 1 (by decide)) u92 92),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨bk49.1.1.1.1.2.2,(R (zp false [9,23,53] [] 0 0 (by decide)) u88 88),bk49.1.1.1.1.2.2,bk49.1.1.1.1.2.2⟩,(zb 20 4 (by decide))⟩,⟨⟨(R u72 Z821 72),(zp true [14,21,47] [] 0 0 (by decide)),(R u72 Z821 72),(R u72 Z821 72)⟩,⟨Z1781,(R (zp false [23,54] [46] 0 1 (by decide)) u88 88),Z1781,Z1781⟩,⟨Z2654,(R (zp false [15,39,54] [] 0 0 (by decide)) u16 16),Z2654,Z2654⟩,(zb 51 4 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.1,(R (zp true [22,47] [32] 0 1 (by decide)) u87 87),bk65.1.2.2.1.2.1,bk65.1.2.2.1.2.1⟩,⟨Z1096,(R (zp true [21,31,47] [] 0 0 (by decide)) u32 32),Z1096,Z1096⟩,⟨Z2066,(R (zp false [5,9,27] [] 0 0 (by decide)) u92 92),Z2066,Z2066⟩,⟨(R u64 Z2860 64),(zp false [20,29,51] [] 0 0 (by decide)),(R u64 Z2860 64),(R u64 Z2860 64)⟩⟩,⟨⟨(R u72 Z330 72),(zp true [11,19,47] [] 0 0 (by decide)),(R u72 Z330 72),(R u72 Z330 72)⟩,⟨(R (R Z1225 u8 8) u32 32),(R (zp true [31,38,47] [] 0 0 (by decide)) u32 32),(R (R Z1225 u8 8) u32 32),(R (R Z1225 u8 8) u32 32)⟩,⟨bk107.2.1.2.2.1.1,(R (zp false [6,15,39] [] 0 0 (by decide)) u16 16),bk107.2.1.2.2.1.1,bk107.2.1.2.2.1.1⟩,⟨(R u64 (R u63 Z3272 63) 64),(zp false [29,33,39] [] 0 0 (by decide)),(R u64 (R u63 Z3272 63) 64),(R u64 (R u63 Z3272 63) 64)⟩⟩,⟨⟨Z596,(R (R (zp true [13,22,41] [] 0 0 (by decide)) u78 78) u87 87),Z596,Z596⟩,⟨(R u93 Z1497 93),(zp false [9,53] [46] 0 1 (by decide)),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨bk113.1.2.1.1.2.2,(zp false [9,29,57] [] 0 0 (by decide)),bk113.1.2.1.1.2.2,bk113.1.2.1.1.2.2⟩,(m.conC 5 (by decide))⟩,⟨⟨Z921,(R (zp true [14,31,47] [] 0 0 (by decide)) u32 32),Z921,Z921⟩,⟨Z1850,(zp false [3,5,20] [] 0 0 (by decide)),Z1850,Z1850⟩,⟨Z2675,(zp false [17,20,57] [] 0 0 (by decide)),Z2675,Z2675⟩,(m.conC 1 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(R (zp true [31,41] [16] 1 0 (by decide)) u32 32),bk65.2.1.1.1.2.2,bk65.2.1.1.1.2.2⟩,⟨Z1112,(zp true [21,55,59] [] 0 0 (by decide)),Z1112,Z1112⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(zp false [5,17,39] [] 0 0 (by decide)),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,⟨(R u126 Z2973 126),(R (R (zp false [23,27,29] [] 0 0 (by decide)) u88 88) u92 92),(R u126 Z2973 126),(R u126 Z2973 126)⟩⟩,⟨⟨(R u72 Z401 72),(zp true [11,26,47] [] 0 0 (by decide)),(R u72 Z401 72),(R u72 Z401 72)⟩,⟨(R u26 Z1314 26),(zp true [35,47,59] [] 0 0 (by decide)),(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨bk45.1.2.1.2.1,(R (zp false [9,15,18] [] 0 0 (by decide)) u16 16),bk45.1.2.1.2.1,bk45.1.2.1.2.1⟩,⟨Z3378,(zp false [39,51,54] [] 0 0 (by decide)),Z3378,Z3378⟩⟩,⟨⟨bk109.1.1.1.2.1,(R (R (zp true [13,31,47] [] 0 0 (by decide)) u32 32) u78 78),bk109.1.1.1.2.1,bk109.1.1.1.2.1⟩,⟨Z1572,(zp false [17,53] [46] 0 1 (by decide)),Z1572,Z1572⟩,⟨bk113.1.2.1.2.2.1,(R (R (zp false [15,18,23] [] 0 0 (by decide)) u16 16) u88 88),bk113.1.2.1.2.2.1,bk113.1.2.1.2.2.1⟩,(zb 37 4 (by decide))⟩,⟨⟨Z972,(zp true [19,21,35] [] 0 0 (by decide)),Z972,Z972⟩,⟨Z1886,(R (zp false [3,17,23] [] 0 0 (by decide)) u88 88),Z1886,Z1886⟩,⟨(R Z2731 u125 125),(zp false [17,24,57] [] 0 0 (by decide)),(R Z2731 u125 125),(R Z2731 u125 125)⟩,(zp true [11,47] [32] 0 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.1,(R (zp true [14,31] [32] 0 1 (by decide)) u32 32),bk65.1.1.1.1.2.1,bk65.1.1.1.1.2.1⟩,⟨Z1002,(R (zp true [19,31,47] [] 0 0 (by decide)) u32 32),Z1002,Z1002⟩,⟨Z1996,(R (zp false [3,23,33] [] 0 0 (by decide)) u88 88),Z1996,Z1996⟩,⟨Z2810,(R (zp false [18,23,29] [] 0 0 (by decide)) u88 88),Z2810,Z2810⟩⟩,⟨⟨bk1.2.2.1.2.2.2,(zp true [38,59] [32] 0 1 (by decide)),bk1.2.2.1.2.2.2,bk1.2.2.1.2.2.2⟩,⟨Z1150,(R (zp true [26,31,35] [] 0 0 (by decide)) u32 32),Z1150,Z1150⟩,⟨bk107.1.2.2.2.2.1,(R (zp false [5,23,51] [] 0 0 (by decide)) u88 88),bk107.1.2.2.2.2.1,bk107.1.2.2.2.2.1⟩,⟨(R u64 Z3070 64),(R (zp false [23,51,53] [] 0 0 (by decide)) u88 88),(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨(R Z509 u90 90),(zp true [11,55,59] [] 0 0 (by decide)),(R Z509 u90 90),(R Z509 u90 90)⟩,⟨Z1365,(R (zp false [3,23] [46] 0 1 (by decide)) u88 88),Z1365,Z1365⟩,⟨(R u126 bk109.2.2.1.1.2 126),(zp false [9,18,30] [] 0 0 (by decide)),(R u126 bk109.2.2.1.1.2 126),(R u126 bk109.2.2.1.1.2 126)⟩,(zb 14 5 (by decide))⟩,⟨⟨Z764,(R (zp true [13,41,59] [] 0 0 (by decide)) u78 78),Z764,Z764⟩,⟨Z1731,(R (zp false [23,24] [46] 0 1 (by decide)) u88 88),Z1731,Z1731⟩,⟨bk113.2.1.1.2.2.2,(R (zp false [15,24,39] [] 0 0 (by decide)) u16 16),bk113.2.1.1.2.2.2,bk113.2.1.1.2.2.2⟩,(zb 44 2 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.1,(zp true [19,59] [32] 0 1 (by decide)),bk1.1.2.1.2.2.1,bk1.1.2.1.2.2.1⟩,⟨(R (R Z1041 u88 88) u92 92),(R (zp true [21,22,59] [] 0 0 (by decide)) u87 87),(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,⟨Z2047,(zp false [3,33,39] [] 0 0 (by decide)),Z2047,Z2047⟩,⟨(R u64 Z2848 64),(R (zp false [20,23,39] [] 0 0 (by decide)) u88 88),(R u64 Z2848 64),(R u64 Z2848 64)⟩⟩,⟨⟨(R Z269 u8 8),(zp true [11,14,21] [] 0 0 (by decide)),(R Z269 u8 8),(R Z269 u8 8)⟩,⟨Z1168,(R (R (zp true [31,35,37] [] 0 0 (by decide)) u32 32) u102 102),Z1168,Z1168⟩,⟨bk43.2.1.2.1.2.2,(zp false [5,29,53] [] 0 0 (by decide)),bk43.2.1.2.1.2.2,bk43.2.1.2.1.2.2⟩,⟨(R (R u126 (R Z3206 u125 125) 126) u128 128),(R (zp false [27,29,30] [] 0 0 (by decide)) u92 92),(R (R u126 (R Z3206 u125 125) 126) u128 128),(R (R u126 (R Z3206 u125 125) 126) u128 128)⟩⟩,⟨⟨bk107.1.1.1.2.2.2,(R (zp true [13,19,55] [] 0 0 (by decide)) u78 78),bk107.1.1.1.2.2.2,bk107.1.1.1.2.2.2⟩,⟨(R Z1411 u92 92),(zp false [5,30] [46] 0 1 (by decide)),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨bk113.1.1.1.2.1,(zp false [9,24,29] [] 0 0 (by decide)),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩,(zb 23 0 (by decide))⟩,⟨⟨(R u49 bk1.1.2.2.2.1.2 49),(R (zp true [14,22,55] [] 0 0 (by decide)) u87 87),(R u49 bk1.1.2.2.2.1.2 49),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨Z1807,(zp false [24,57] [40] 1 0 (by decide)),Z1807,Z1807⟩,⟨Z2662,(R (zp false [17,18,27] [] 0 0 (by decide)) u92 92),Z2662,Z2662⟩,(zb 53 2 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(R (zp true [26,31] [32] 0 1 (by decide)) u32 32),bk65.1.2.2.2.1.1,bk65.1.2.2.2.1.1⟩,⟨Z1100,(zp true [21,35,55] [] 0 0 (by decide)),Z1100,Z1100⟩,⟨(R u72 Z2082 72),(zp false [5,9,57] [] 0 0 (by decide)),(R u72 Z2082 72),(R u72 Z2082 72)⟩,⟨Z2878,(zp false [20,33,39] [] 0 0 (by decide)),Z2878,Z2878⟩⟩,⟨⟨(R Z352 u87 87),(zp true [11,21,35] [] 0 0 (by decide)),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨(R u26 Z1257 26),(R (zp true [31,41,55] [] 0 0 (by decide)) u32 32),(R u26 Z1257 26),(R u26 Z1257 26)⟩,⟨bk107.2.1.2.2.1.2,(zp false [6,17,29] [] 0 0 (by decide)),bk107.2.1.2.2.1.2,bk107.2.1.2.2.1.2⟩,⟨Z3325,(zp false [29,39,51] [] 0 0 (by decide)),Z3325,Z3325⟩⟩,⟨⟨(R Z612 u92 92),(R (R (zp true [13,26,31] [] 0 0 (by decide)) u32 32) u78 78),(R Z612 u92 92),(R Z612 u92 92)⟩,⟨(R u93 Z1506 93),(zp false [17,20] [46] 0 1 (by decide)),(R u93 Z1506 93),(R u93 Z1506 93)⟩,⟨bk49.1.2.1.2.2.2,(zp false [9,51,53] [] 0 0 (by decide)),bk49.1.2.1.2.2.2,bk49.1.2.1.2.2.2⟩,(zb 33 2 (by decide))⟩,⟨⟨Z932,(R (zp true [14,37,41] [] 0 0 (by decide)) u102 102),Z932,Z932⟩,⟨Z1859,(zp false [3,5,39] [] 0 0 (by decide)),Z1859,Z1859⟩,⟨Z2679,(R (zp false [17,23,30] [] 0 0 (by decide)) u88 88),Z2679,Z2679⟩,(zb 62 2 (by decide))⟩⟩,⟨⟨⟨(R Z162 u8 8),(R (zp true [31,47] [32] 0 0 (by decide)) u32 32),(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1121,(R (R (zp true [22,31,35] [] 0 0 (by decide)) u32 32) u87 87),Z1121,Z1121⟩,⟨Z2176,(zp false [5,18,29] [] 0 0 (by decide)),Z2176,Z2176⟩,⟨(R u126 Z2989 126),(R (R (zp false [23,27,54] [] 0 0 (by decide)) u88 88) u92 92),(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩,⟨⟨(R (R u72 Z405 72) u88 88),(R (R (zp true [11,31,37] [] 0 0 (by decide)) u32 32) u102 102),(R (R u72 Z405 72) u88 88),(R (R u72 Z405 72) u88 88)⟩,⟨(R u26 Z1318 26),(R (zp true [37,41,55] [] 0 0 (by decide)) u102 102),(R u26 Z1318 26),(R u26 Z1318 26)⟩,⟨bk109.1.2.2.2.2.1,(R (R (zp false [9,15,27] [] 0 0 (by decide)) u16 16) u92 92),bk109.1.2.2.2.2.1,bk109.1.2.2.2.2.1⟩,(zb 11 0 (by decide))⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (zp true [13,35,38] [] 0 0 (by decide)) u78 78),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u63 Z1592 63),(R (zp false [18,27] [46] 0 1 (by decide)) u92 92),(R u63 Z1592 63),(R u63 Z1592 63)⟩,⟨bk113.2.1.1.1.1,(R (R (zp false [15,20,23] [] 0 0 (by decide)) u16 16) u88 88),bk113.2.1.1.1.1,bk113.2.1.1.1.1⟩,(zb 38 2 (by decide))⟩,⟨⟨(R Z985 u87 87),(zp true [19,21,47] [] 0 0 (by decide)),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1890,(zp false [3,17,51] [] 0 0 (by decide)),Z1890,Z1890⟩,⟨Z2757,(R (zp false [17,27,54] [] 0 0 (by decide)) u92 92),Z2757,Z2757⟩,(R (R (zp true [13,22] [32] 0 1 (by decide)) u78 78) u87 87)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(zp true [14,41] [32] 0 1 (by decide)),bk65.1.1.1.1.2.2,bk65.1.1.1.1.2.2⟩,⟨Z1006,(zp true [19,35,55] [] 0 0 (by decide)),Z1006,Z1006⟩,⟨(R Z2017 u47 47),(zp false [3,24,29] [] 0 0 (by decide)),(R Z2017 u47 47),(R Z2017 u47 47)⟩,⟨(R Z2836 u87 87),(R (zp false [18,27,51] [] 0 0 (by decide)) u92 92),(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨bk65.2.2.1.2.1.1,(zp true [47,59] [16] 1 0 (by decide)),bk65.2.2.1.2.1.1,bk65.2.2.1.2.1.1⟩,⟨Z1155,(R (zp true [26,31,47] [] 0 0 (by decide)) u32 32),Z1155,Z1155⟩,⟨bk107.1.2.2.2.1.1,(zp false [5,24,29] [] 0 0 (by decide)),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩,⟨(R Z3099 u128 128),(R (zp false [24,27,29] [] 0 0 (by decide)) u92 92),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨bk43.1.1.1.1.1,(R (R (zp true [13,14,31] [] 0 0 (by decide)) u32 32) u78 78),bk43.1.1.1.1.1,bk43.1.1.1.1.1⟩,⟨Z1383,(zp false [5,17] [40] 0 0 (by decide)),Z1383,Z1383⟩,⟨(R u109 bk107.2.2.1.1.2.1 109),(zp false [9,20,33] [] 0 0 (by decide)),(R u109 bk107.2.2.1.1.2.1 109),(R u109 bk107.2.2.1.1.2.1 109)⟩,(zb 17 5 (by decide))⟩,⟨⟨Z776,(zp true [14,19,21] [] 0 0 (by decide)),Z776,Z776⟩,⟨Z1754,(R (zp false [23,29] [40] 1 0 (by decide)) u88 88),Z1754,Z1754⟩,⟨Z2645,(R (zp false [15,29,33] [] 0 0 (by decide)) u16 16),Z2645,Z2645⟩,(zb 47 1 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.1.1,(R (zp true [21,31] [32] 0 1 (by decide)) u32 32),bk1.1.2.2.1.1,bk1.1.2.2.1.1⟩,⟨Z1065,(zp true [21,26,41] [] 0 0 (by decide)),Z1065,Z1065⟩,⟨Z2051,(zp false [5,6,20] [] 0 0 (by decide)),Z2051,Z2051⟩,⟨Z2852,(R (zp false [20,23,57] [] 0 0 (by decide)) u88 88),Z2852,Z2852⟩⟩,⟨⟨(R u72 Z276 72),(R (zp true [11,14,37] [] 0 0 (by decide)) u102 102),(R u72 Z276 72),(R u72 Z276 72)⟩,⟨Z1174,(R (zp true [31,35,55] [] 0 0 (by decide)) u32 32),Z1174,Z1174⟩,⟨bk43.2.1.2.2.2.1,(zp false [5,33,53] [] 0 0 (by decide)),bk43.2.1.2.2.2.1,bk43.2.1.2.2.2.1⟩,⟨(R u64 (R u63 Z3213 63) 64),(R (zp false [27,29,54] [] 0 0 (by decide)) u92 92),(R u64 (R u63 Z3213 63) 64),(R u64 (R u63 Z3213 63) 64)⟩⟩,⟨⟨Z579,(R (zp true [13,21,41] [] 0 0 (by decide)) u78 78),Z579,Z579⟩,⟨Z1421,(R (zp false [6,23] [46] 0 1 (by decide)) u88 88),Z1421,Z1421⟩,⟨bk113.1.1.1.1.2.1,(R (zp false [9,27,51] [] 0 0 (by decide)) u92 92),bk113.1.1.1.1.2.1,bk113.1.1.1.1.2.1⟩,(zb 24 2 (by decide))⟩,⟨⟨(R u113 bk65.1.2.2.2.1.2 113),(zp true [14,26,41] [] 0 0 (by decide)),(R u113 bk65.1.2.2.2.1.2 113),(R u113 bk65.1.2.2.2.1.2 113)⟩,⟨bk107.1.1.2.2.2.1,(R (zp false [27,53] [40] 1 0 (by decide)) u92 92),bk107.1.1.2.2.2.1,bk107.1.1.2.2.2.1⟩,⟨Z2666,(zp false [17,20,24] [] 0 0 (by decide)),Z2666,Z2666⟩,(zb 54 5 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(zp true [26,47] [32] 0 1 (by decide)),bk1.2.1.2.1.1,bk1.2.1.2.1.1⟩,⟨Z1104,(R (zp true [21,37,59] [] 0 0 (by decide)) u102 102),Z1104,Z1104⟩,⟨Z2092,(R (zp false [5,15,33] [] 0 0 (by decide)) u16 16),Z2092,Z2092⟩,⟨(R (R Z2891 u88 88) u128 128),(R (R (zp false [23,24,27] [] 0 0 (by decide)) u88 88) u92 92),(R (R Z2891 u88 88) u128 128),(R (R Z2891 u88 88) u128 128)⟩⟩,⟨⟨(R u72 Z384 72),(zp true [11,21,55] [] 0 0 (by decide)),(R u72 Z384 72),(R u72 Z384 72)⟩,⟨(R u93 Z1293 93),(R (zp true [31,55,59] [] 0 0 (by decide)) u32 32),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2294,(R (zp false [6,27,29] [] 0 0 (by decide)) u92 92),Z2294,Z2294⟩,⟨Z3337,(zp false [29,51,53] [] 0 0 (by decide)),Z3337,Z3337⟩⟩,⟨⟨(R Z616 u92 92),(R (zp true [13,26,41] [] 0 0 (by decide)) u78 78),(R Z616 u92 92),(R Z616 u92 92)⟩,⟨(R (R u93 Z1516 93) u125 125),(R (zp false [17,27] [46] 0 1 (by decide)) u92 92),(R (R u93 Z1516 93) u125 125),(R (R u93 Z1516 93) u125 125)⟩,⟨bk49.1.2.2.2.1,(R (zp false [15,17,20] [] 0 0 (by decide)) u16 16),bk49.1.2.2.2.1,bk49.1.2.2.2.1⟩,(zb 35 1 (by decide))⟩,⟨⟨Z941,(zp true [14,41,47] [] 0 0 (by decide)),Z941,Z941⟩,⟨Z1875,(zp false [3,9,29] [] 0 0 (by decide)),Z1875,Z1875⟩,⟨bk49.2.1.2.2.2.2,(R (zp false [17,23,53] [] 0 0 (by decide)) u88 88),bk49.2.1.2.2.2.2,bk49.2.1.2.2.2.2⟩,(zp true [11,21] [16] 1 0 (by decide))⟩⟩,⟨⟨⟨(R u72 Z172 72),(R (zp true [31,59] [32] 0 1 (by decide)) u32 32),(R u72 Z172 72),(R u72 Z172 72)⟩,⟨Z1129,(R (R (zp true [22,31,47] [] 0 0 (by decide)) u32 32) u87 87),Z1129,Z1129⟩,⟨Z2200,(zp false [5,20,29] [] 0 0 (by decide)),Z2200,Z2200⟩,⟨(R u63 bk43.2.2.2.2.2.1 63),(R (zp false [23,29,39] [] 0 0 (by decide)) u88 88),(R u63 bk43.2.2.2.2.2.1 63),(R u63 bk43.2.2.2.2.2.1 63)⟩⟩,⟨⟨bk65.2.2.2.1.2.1,(R (zp true [11,31,55] [] 0 0 (by decide)) u32 32),bk65.2.2.2.1.2.1,bk65.2.2.2.1.2.1⟩,⟨(R u26 Z1322 26),(R (zp true [37,55,59] [] 0 0 (by decide)) u102 102),(R u26 Z1322 26),(R u26 Z1322 26)⟩,⟨bk109.1.2.1.2.2.2,(R (zp false [9,15,51] [] 0 0 (by decide)) u16 16),bk109.1.2.1.2.2.2,bk109.1.2.1.2.2.2⟩,(zb 11 4 (by decide))⟩,⟨⟨(R Z693 u16 16),(R (zp true [13,35,59] [] 0 0 (by decide)) u78 78),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u93 Z1610 93),(zp false [20,24] [40] 1 0 (by decide)),(R u93 Z1610 93),(R u93 Z1610 93)⟩,⟨bk49.2.1.2.1.2.1,(R (zp false [15,20,51] [] 0 0 (by decide)) u16 16),bk49.2.1.2.1.2.1,bk49.2.1.2.1.2.1⟩,(zb 39 1 (by decide))⟩,⟨⟨Z990,(R (zp true [19,22,35] [] 0 0 (by decide)) u87 87),Z990,Z990⟩,⟨(R Z1939 u102 102),(zp false [3,18,39] [] 0 0 (by decide)),(R Z1939 u102 102),(R Z1939 u102 102)⟩,⟨Z2764,(zp false [17,29,39] [] 0 0 (by decide)),Z2764,Z2764⟩,(R (zp true [13,35] [32] 0 1 (by decide)) u78 78)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.2.1,(zp true [19,21] [16] 1 0 (by decide)),bk65.1.1.2.2.2.1,bk65.1.1.2.2.2.1⟩,⟨Z1018,(zp true [19,41,55] [] 0 0 (by decide)),Z1018,Z1018⟩,⟨(R Z2022 u47 47),(R (zp false [3,27,51] [] 0 0 (by decide)) u92 92),(R Z2022 u47 47),(R Z2022 u47 47)⟩,⟨Z2840,(zp false [18,29,53] [] 0 0 (by decide)),Z2840,Z2840⟩⟩,⟨⟨bk65.2.1.2.2.2.2,(R (zp true [11,13,21] [] 0 0 (by decide)) u78 78),bk65.2.1.2.2.2.2,bk65.2.1.2.2.2.2⟩,⟨Z1159,(R (zp true [26,37,55] [] 0 0 (by decide)) u102 102),Z1159,Z1159⟩,⟨bk107.2.1.1.1.2.2,(R (zp false [5,27,33] [] 0 0 (by decide)) u92 92),bk107.2.1.1.1.2.2,bk107.2.1.1.1.2.2⟩,⟨(R (R Z3103 u92 92) u128 128),(zp false [24,29,53] [] 0 0 (by decide)),(R (R Z3103 u92 92) u128 128),(R (R Z3103 u92 92) u128 128)⟩⟩,⟨⟨bk107.1.1.1.2.1.1,(R (zp true [13,14,47] [] 0 0 (by decide)) u78 78),bk107.1.1.1.2.1.1,bk107.1.1.1.2.1.1⟩,⟨Z1400,(zp false [5,20] [46] 0 1 (by decide)),Z1400,Z1400⟩,⟨Z2483,(R (zp false [9,23,29] [] 0 0 (by decide)) u88 88),Z2483,Z2483⟩,(zb 18 4 (by decide))⟩,⟨⟨(R u72 Z811 72),(R (zp true [14,21,22] [] 0 0 (by decide)) u87 87),(R u72 Z811 72),(R u72 Z811 72)⟩,⟨Z1772,(R (zp false [23,39] [46] 0 1 (by decide)) u88 88),Z1772,Z1772⟩,⟨Z2650,(R (zp false [15,29,54] [] 0 0 (by decide)) u16 16),Z2650,Z2650⟩,(zb 48 4 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.2,(R (R (zp true [22,31] [32] 0 1 (by decide)) u32 32) u87 87),bk65.1.2.1.2.1.2,bk65.1.2.1.2.1.2⟩,⟨(R u93 Z1077 93),(R (zp true [21,31,35] [] 0 0 (by decide)) u32 32),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z2057,(zp false [5,9,17] [] 0 0 (by decide)),Z2057,Z2057⟩,⟨Z2856,(R (zp false [20,27,29] [] 0 0 (by decide)) u92 92),Z2856,Z2856⟩⟩,⟨⟨Z320,(zp true [11,14,59] [] 0 0 (by decide)),Z320,Z320⟩,⟨Z1214,(R (R (zp true [31,37,47] [] 0 0 (by decide)) u32 32) u102 102),Z1214,Z1214⟩,⟨bk43.2.1.1.2.2.1,(zp false [6,9,29] [] 0 0 (by decide)),bk43.2.1.1.2.2.1,bk43.2.1.1.2.2.1⟩,⟨(R u64 (R u63 Z3220 63) 64),(R (zp false [27,51,54] [] 0 0 (by decide)) u92 92),(R u64 (R u63 Z3220 63) 64),(R u64 (R u63 Z3220 63) 64)⟩⟩,⟨⟨(R Z590 u16 16),(R (R (zp true [13,22,26] [] 0 0 (by decide)) u78 78) u87 87),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u26 Z1429 26),(R (zp false [9,15] [46] 0 1 (by decide)) u16 16),(R u26 Z1429 26),(R u26 Z1429 26)⟩,⟨bk113.1.1.2.1.1,(zp false [9,29,33] [] 0 0 (by decide)),bk113.1.1.2.1.1,bk113.1.1.2.1.1⟩,(zb 25 5 (by decide))⟩,⟨⟨(R u26 Z894 26),(R (zp true [14,31,35] [] 0 0 (by decide)) u32 32),(R u26 Z894 26),(R u26 Z894 26)⟩,⟨Z1838,(zp false [29,54] [46] 0 1 (by decide)),Z1838,Z1838⟩,⟨Z2671,(zp false [17,20,39] [] 0 0 (by decide)),Z2671,Z2671⟩,(zb 59 2 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(R (R (zp true [31,37] [16] 1 0 (by decide)) u32 32) u102 102),bk65.2.1.2.1.1,bk65.2.1.2.1.1⟩,⟨Z1108,(zp true [21,41,55] [] 0 0 (by decide)),Z1108,Z1108⟩,⟨(R Z2096 u102 102),(zp false [5,17,24] [] 0 0 (by decide)),(R Z2096 u102 102),(R Z2096 u102 102)⟩,⟨bk113.2.2.2.1.2.1,(R (zp false [23,24,51] [] 0 0 (by decide)) u88 88),bk113.2.2.2.1.2.1,bk113.2.2.2.1.2.1⟩⟩,⟨⟨(R u72 Z392 72),(R (zp true [11,22,47] [] 0 0 (by decide)) u87 87),(R u72 Z392 72),(R u72 Z392 72)⟩,⟨(R u26 Z1310 26),(zp true [35,41,47] [] 0 0 (by decide)),(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨bk45.1.2.2.1.1,(zp false [6,29,51] [] 0 0 (by decide)),bk45.1.2.2.1.1,bk45.1.2.2.1.1⟩,⟨Z3359,(zp false [29,54,57] [] 0 0 (by decide)),Z3359,Z3359⟩⟩,⟨⟨bk45.1.1.1.2.1,(R (R (zp true [13,31,35] [] 0 0 (by decide)) u32 32) u78 78),bk45.1.1.1.2.1,bk45.1.1.1.2.1⟩,⟨(R u26 Z1536 26),(zp false [17,30] [46] 0 1 (by decide)),(R u26 Z1536 26),(R u26 Z1536 26)⟩,⟨bk49.1.2.1.1.2.2,(R (zp false [15,17,29] [] 0 0 (by decide)) u16 16),bk49.1.2.1.1.2.2,bk49.1.2.1.1.2.2⟩,(zb 37 0 (by decide))⟩,⟨⟨Z959,(zp true [14,47,59] [] 0 0 (by decide)),Z959,Z959⟩,⟨Z1882,(R (zp false [3,15,29] [] 0 0 (by decide)) u16 16),Z1882,Z1882⟩,⟨bk113.2.2.1.1.1,(zp false [17,24,29] [] 0 0 (by decide)),bk113.2.2.1.1.1,bk113.2.2.1.1.1⟩,(R (zp true [11,31] [16] 1 0 (by decide)) u32 32)⟩⟩,⟨⟨⟨(R u72 Z184 72),(zp true [35,59] [32] 0 1 (by decide)),(R u72 Z184 72),(R u72 Z184 72)⟩,⟨Z1140,(R (R (zp true [22,37,55] [] 0 0 (by decide)) u87 87) u102 102),Z1140,Z1140⟩,⟨Z2204,(zp false [5,20,53] [] 0 0 (by decide)),Z2204,Z2204⟩,⟨bk107.2.2.1.2.2.2,(R (zp false [23,29,57] [] 0 0 (by decide)) u88 88),bk107.2.2.1.2.2.2,bk107.2.2.1.2.2.2⟩⟩,⟨⟨Z472,(R (zp true [11,37,55] [] 0 0 (by decide)) u102 102),Z472,Z472⟩,⟨(R u26 Z1326 26),(zp true [38,47,55] [] 0 0 (by decide)),(R u26 Z1326 26),(R u26 Z1326 26)⟩,⟨Z2329,(R (zp false [9,17,23] [] 0 0 (by decide)) u88 88),Z2329,Z2329⟩,(zb 13 2 (by decide))⟩,⟨⟨(R Z697 u16 16),(R (R (zp true [13,37,55] [] 0 0 (by decide)) u78 78) u102 102),(R Z697 u16 16),(R Z697 u16 16)⟩,⟨(R (R Z1675 u88 88) u128 128),(zp false [20,30] [46] 0 1 (by decide)),(R (R Z1675 u88 88) u128 128),(R (R Z1675 u88 88) u128 128)⟩,⟨bk49.2.1.1.1.1,(R (R (R (zp false [15,23,27] [] 0 0 (by decide)) u16 16) u88 88) u92 92),bk49.2.1.1.1.1,bk49.2.1.1.1.1⟩,(zb 41 3 (by decide))⟩,⟨⟨Z994,(R (zp true [19,22,55] [] 0 0 (by decide)) u87 87),Z994,Z994⟩,⟨Z1959,(zp false [3,20,30] [] 0 0 (by decide)),Z1959,Z1959⟩,⟨(R u126 Z2775 126),(zp false [17,29,57] [] 0 0 (by decide)),(R u126 Z2775 126),(R u126 Z2775 126)⟩,(R (zp true [13,41] [16] 1 0 (by decide)) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.1,(R (zp true [13,59] [32] 0 1 (by decide)) u78 78),bk1.1.1.1.2.1,bk1.1.1.1.2.1⟩,⟨Z999,(R (R (zp true [19,31,37] [] 0 0 (by decide)) u32 32) u102 102),Z999,Z999⟩,⟨Z1967,(R (R (zp false [3,23,27] [] 0 0 (by decide)) u88 88) u92 92),Z1967,Z1967⟩,⟨(R u63 Z2796 63),(R (zp false [18,20,23] [] 0 0 (by decide)) u88 88),(R u63 Z2796 63),(R u63 Z2796 63)⟩⟩,⟨⟨Z194,(zp true [38,41] [32] 0 1 (by decide)),Z194,Z194⟩,⟨(R Z1145 u88 88),(R (zp true [22,47,55] [] 0 0 (by decide)) u87 87),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨bk43.1.2.1.2.2.1,(R (zp false [5,23,30] [] 0 0 (by decide)) u88 88),bk43.1.2.1.2.2.1,bk43.1.2.1.2.2.1⟩,⟨(R u64 Z3063 64),(R (zp false [23,39,53] [] 0 0 (by decide)) u88 88),(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩,⟨⟨(R (R Z506 u78 78) u90 90),(zp true [11,41,59] [] 0 0 (by decide)),(R (R Z506 u78 78) u90 90),(R (R Z506 u78 78) u90 90)⟩,⟨(R u26 Z1333 26),(zp true [47,55,59] [] 0 0 (by decide)),(R u26 Z1333 26),(R u26 Z1333 26)⟩,⟨bk45.2.1.2.1.2.2,(zp false [9,17,57] [] 0 0 (by decide)),bk45.2.1.2.1.2.2,bk45.2.1.2.1.2.2⟩,(zb 14 1 (by decide))⟩,⟨⟨(R (R Z749 u16 16) u47 47),(R (zp true [13,38,59] [] 0 0 (by decide)) u78 78),(R (R Z749 u16 16) u47 47),(R (R Z749 u16 16) u47 47)⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(zp false [20,53] [46] 0 1 (by decide)),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,⟨bk113.2.1.1.2.2.1,(R (R (zp false [15,23,53] [] 0 0 (by decide)) u16 16) u88 88),bk113.2.1.1.2.2.1,bk113.2.1.1.2.2.1⟩,(zb 42 5 (by decide))⟩⟩,⟨⟨⟨(R u65 Z34 65),(zp true [19,55] [16] 1 0 (by decide)),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R Z1037 u88 88) u92 92),(R (zp true [21,22,41] [] 0 0 (by decide)) u87 87),(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨Z2043,(zp false [3,29,54] [] 0 0 (by decide)),Z2043,Z2043⟩,⟨(R u64 Z2845 64),(R (zp false [20,23,29] [] 0 0 (by decide)) u88 88),(R u64 Z2845 64),(R u64 Z2845 64)⟩⟩,⟨⟨Z256,(R (zp true [11,13,47] [] 0 0 (by decide)) u78 78),Z256,Z256⟩,⟨Z1164,(zp true [26,47,55] [] 0 0 (by decide)),Z1164,Z1164⟩,⟨bk107.2.1.1.2.1.2,(zp false [5,29,33] [] 0 0 (by decide)),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩,⟨(R u126 Z3203 126),(zp false [24,51,54] [] 0 0 (by decide)),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨bk107.1.1.2.1.2.1,(R (R (zp true [13,19,37] [] 0 0 (by decide)) u78 78) u102 102),bk107.1.1.2.1.2.1,bk107.1.1.2.1.2.1⟩,⟨(R Z1408 u92 92),(zp false [5,29] [40] 1 0 (by decide)),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨bk49.1.1.1.2.1,(R (zp false [9,23,54] [] 0 0 (by decide)) u88 88),bk49.1.1.1.2.1,bk49.1.1.1.2.1⟩,(zb 21 4 (by decide))⟩,⟨⟨Z822,(zp true [14,21,55] [] 0 0 (by decide)),Z822,Z822⟩,⟨(R Z1782 u102 102),(zp false [24,30] [40] 1 0 (by decide)),(R Z1782 u102 102),(R Z1782 u102 102)⟩,⟨Z2659,(R (zp false [15,39,57] [] 0 0 (by decide)) u16 16),Z2659,Z2659⟩,(zb 51 5 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.2,(R (zp true [22,55] [32] 0 1 (by decide)) u87 87),bk65.1.2.1.2.2.2,bk65.1.2.1.2.2.2⟩,⟨Z1097,(R (zp true [21,31,55] [] 0 0 (by decide)) u32 32),Z1097,Z1097⟩,⟨(R Z2072 u8 8),(zp false [5,9,29] [] 0 0 (by decide)),(R Z2072 u8 8),(R Z2072 u8 8)⟩,⟨Z2867,(zp false [20,29,53] [] 0 0 (by decide)),Z2867,Z2867⟩⟩,⟨⟨(R u72 Z331 72),(zp true [11,19,55] [] 0 0 (by decide)),(R u72 Z331 72),(R u72 Z331 72)⟩,⟨(R (R Z1226 u8 8) u32 32),(R (zp true [31,38,55] [] 0 0 (by decide)) u32 32),(R (R Z1226 u8 8) u32 32),(R (R Z1226 u8 8) u32 32)⟩,⟨bk107.2.1.2.1.1,(R (zp false [6,15,54] [] 0 0 (by decide)) u16 16),bk107.2.1.2.1.1,bk107.2.1.2.1.1⟩,⟨(R u64 Z3281 64),(zp false [29,33,51] [] 0 0 (by decide)),(R u64 Z3281 64),(R u64 Z3281 64)⟩⟩,⟨⟨Z602,(R (R (zp true [13,22,47] [] 0 0 (by decide)) u78 78) u87 87),Z602,Z602⟩,⟨(R u93 Z1498 93),(R (zp false [15,20] [40] 1 0 (by decide)) u16 16),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨bk113.1.2.1.1.2.1,(zp false [9,30,39] [] 0 0 (by decide)),bk113.1.2.1.1.2.1,bk113.1.2.1.1.2.1⟩,(m.conC 11 (by decide))⟩,⟨⟨Z922,(R (zp true [14,31,55] [] 0 0 (by decide)) u32 32),Z922,Z922⟩,⟨Z1853,(R (zp false [3,5,23] [] 0 0 (by decide)) u88 88),Z1853,Z1853⟩,⟨Z2676,(R (zp false [17,23,24] [] 0 0 (by decide)) u88 88),Z2676,Z2676⟩,(m.conC 7 (by decide))⟩⟩,⟨⟨⟨Z141,(R (zp true [31,41] [32] 0 1 (by decide)) u32 32),Z141,Z141⟩,⟨Z1113,(R (R (zp true [22,26,31] [] 0 0 (by decide)) u32 32) u87 87),Z1113,Z1113⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(zp false [5,17,51] [] 0 0 (by decide)),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,⟨(R u126 Z2978 126),(R (R (zp false [23,27,39] [] 0 0 (by decide)) u88 88) u92 92),(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩,⟨⟨(R (R u72 Z402 72) u88 88),(zp true [11,26,55] [] 0 0 (by decide)),(R (R u72 Z402 72) u88 88),(R (R u72 Z402 72) u88 88)⟩,⟨(R u26 Z1315 26),(zp true [35,55,59] [] 0 0 (by decide)),(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨bk45.2.1.1.2.2.2,(R (zp false [9,15,20] [] 0 0 (by decide)) u16 16),bk45.2.1.1.2.2.2,bk45.2.1.1.2.2.2⟩,⟨Z3380,(zp false [39,53,54] [] 0 0 (by decide)),Z3380,Z3380⟩⟩,⟨⟨bk109.1.1.1.1.2,(R (R (zp true [13,31,55] [] 0 0 (by decide)) u32 32) u78 78),bk109.1.1.1.1.2,bk109.1.1.1.1.2⟩,⟨Z1589,(zp false [17,57] [40] 1 0 (by decide)),Z1589,Z1589⟩,⟨bk113.1.2.2.2.2.1,(R (R (zp false [15,18,27] [] 0 0 (by decide)) u16 16) u92 92),bk113.1.2.2.2.2.1,bk113.1.2.2.2.2.1⟩,(zb 37 5 (by decide))⟩,⟨⟨Z982,(R (zp true [19,21,37] [] 0 0 (by decide)) u102 102),Z982,Z982⟩,⟨Z1887,(R (zp false [3,17,27] [] 0 0 (by decide)) u92 92),Z1887,Z1887⟩,⟨Z2734,(R (zp false [17,27,29] [] 0 0 (by decide)) u92 92),Z2734,Z2734⟩,(zp true [11,59] [32] 0 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.1,(zp true [14,35] [32] 0 1 (by decide)),bk65.1.1.1.2.1,bk65.1.1.1.2.1⟩,⟨Z1003,(R (zp true [19,31,55] [] 0 0 (by decide)) u32 32),Z1003,Z1003⟩,⟨Z2003,(R (zp false [3,23,39] [] 0 0 (by decide)) u88 88),Z2003,Z2003⟩,⟨Z2816,(R (zp false [18,23,51] [] 0 0 (by decide)) u88 88),Z2816,Z2816⟩⟩,⟨⟨bk65.2.2.1.2.1.2,(zp true [41,47] [32] 0 1 (by decide)),bk65.2.2.1.2.1.2,bk65.2.2.1.2.1.2⟩,⟨Z1151,(R (R (zp true [26,31,37] [] 0 0 (by decide)) u32 32) u102 102),Z1151,Z1151⟩,⟨bk107.1.2.2.2.2.2,(R (zp false [5,23,53] [] 0 0 (by decide)) u88 88),bk107.1.2.2.2.2.2,bk107.1.2.2.2.2.2⟩,⟨Z3076,(R (zp false [23,51,54] [] 0 0 (by decide)) u88 88),Z3076,Z3076⟩⟩,⟨⟨(R (R Z510 u78 78) u90 90),(R (zp true [13,14,19] [] 0 0 (by decide)) u78 78),(R (R Z510 u78 78) u90 90),(R (R Z510 u78 78) u90 90)⟩,⟨Z1371,(R (zp false [3,27] [46] 0 1 (by decide)) u92 92),Z1371,Z1371⟩,⟨(R u126 bk109.2.1.2.2.2.1 126),(R (zp false [9,20,23] [] 0 0 (by decide)) u88 88),(R u126 bk109.2.1.2.2.2.1 126),(R u126 bk109.2.1.2.2.2.1 126)⟩,(zb 17 0 (by decide))⟩,⟨⟨Z772,(R (zp true [13,47,55] [] 0 0 (by decide)) u78 78),Z772,Z772⟩,⟨Z1742,(R (R (zp false [23,27] [40] 1 0 (by decide)) u88 88) u92 92),Z1742,Z1742⟩,⟨bk113.2.1.1.1.2.1,(R (R (zp false [15,27,29] [] 0 0 (by decide)) u16 16) u92 92),bk113.2.1.1.1.2.1,bk113.2.1.1.1.2.1⟩,(zb 44 5 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.2,(zp true [21,26] [16] 1 0 (by decide)),bk1.1.2.1.1.2.2,bk1.1.2.1.1.2.2⟩,⟨Z1042,(R (zp true [21,26,31] [] 0 0 (by decide)) u32 32),Z1042,Z1042⟩,⟨Z2048,(zp false [3,39,51] [] 0 0 (by decide)),Z2048,Z2048⟩,⟨(R u64 Z2849 64),(R (zp false [20,23,51] [] 0 0 (by decide)) u88 88),(R u64 Z2849 64),(R u64 Z2849 64)⟩⟩,⟨⟨(R Z270 u8 8),(zp true [11,14,26] [] 0 0 (by decide)),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1170,(R (zp true [31,35,38] [] 0 0 (by decide)) u32 32),Z1170,Z1170⟩,⟨bk43.2.1.2.1.2.1,(zp false [5,29,54] [] 0 0 (by decide)),bk43.2.1.2.1.2.1,bk43.2.1.2.1.2.1⟩,⟨(R (R u126 (R Z3207 u125 125) 126) u128 128),(R (zp false [27,29,33] [] 0 0 (by decide)) u92 92),(R (R u126 (R Z3207 u125 125) 126) u128 128),(R (R u126 (R Z3207 u125 125) 126) u128 128)⟩⟩,⟨⟨Z559,(R (zp true [13,21,26] [] 0 0 (by decide)) u78 78),Z559,Z559⟩,⟨(R u26 Z1415 26),(zp false [5,53] [40] 1 0 (by decide)),(R u26 Z1415 26),(R u26 Z1415 26)⟩,⟨bk113.1.1.1.2.2.1,(zp false [9,24,53] [] 0 0 (by decide)),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩,(zb 23 1 (by decide))⟩,⟨⟨(R u49 bk1.1.2.2.2.2.1 49),(R (zp true [14,26,31] [] 0 0 (by decide)) u32 32),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨bk107.1.1.2.1.2.2,(R (zp false [27,29] [40] 1 0 (by decide)) u92 92),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,⟨Z2663,(zp false [17,18,29] [] 0 0 (by decide)),Z2663,Z2663⟩,(zb 53 4 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(R (zp true [26,37] [32] 0 1 (by decide)) u102 102),bk65.1.2.1.1.2.1,bk65.1.2.1.1.2.1⟩,⟨Z1101,(zp true [21,35,59] [] 0 0 (by decide)),Z1101,Z1101⟩,⟨Z2083,(R (zp false [5,15,20] [] 0 0 (by decide)) u16 16),Z2083,Z2083⟩,⟨(R (R Z2888 u88 88) u128 128),(zp false [20,33,51] [] 0 0 (by decide)),(R (R Z2888 u88 88) u128 128),(R (R Z2888 u88 88) u128 128)⟩⟩,⟨⟨(R u72 Z380 72),(R (zp true [11,21,37] [] 0 0 (by decide)) u102 102),(R u72 Z380 72),(R u72 Z380 72)⟩,⟨(R u26 Z1258 26),(R (zp true [31,41,59] [] 0 0 (by decide)) u32 32),(R u26 Z1258 26),(R u26 Z1258 26)⟩,⟨bk107.2.1.1.2.2.2,(zp false [6,18,29] [] 0 0 (by decide)),bk107.2.1.1.2.2.2,bk107.2.1.1.2.2.2⟩,⟨Z3326,(zp false [29,39,53] [] 0 0 (by decide)),Z3326,Z3326⟩⟩,⟨⟨Z613,(R (zp true [13,26,35] [] 0 0 (by decide)) u78 78),Z613,Z613⟩,⟨(R u93 Z1509 93),(R (zp false [17,23] [40] 1 0 (by decide)) u88 88),(R u93 Z1509 93),(R u93 Z1509 93)⟩,⟨bk49.1.2.2.1.1,(zp false [9,51,54] [] 0 0 (by decide)),bk49.1.2.2.1.1,bk49.1.2.2.1.1⟩,(zb 33 4 (by decide))⟩,⟨⟨(R Z933 u90 90),(R (zp true [14,37,55] [] 0 0 (by decide)) u102 102),(R Z933 u90 90),(R Z933 u90 90)⟩,⟨Z1862,(zp false [3,6,29] [] 0 0 (by decide)),Z1862,Z1862⟩,⟨Z2680,(R (zp false [17,23,33] [] 0 0 (by decide)) u88 88),Z2680,Z2680⟩,(zb 62 3 (by decide))⟩⟩,⟨⟨⟨(R Z164 u8 8),(R (zp true [31,47] [32] 0 1 (by decide)) u32 32),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1126,(R (R (R (zp true [22,31,37] [] 0 0 (by decide)) u32 32) u87 87) u102 102),Z1126,Z1126⟩,⟨Z2177,(R (zp false [5,20,23] [] 0 0 (by decide)) u88 88),Z2177,Z2177⟩,⟨(R Z2996 u90 90),(R (R (zp false [23,27,57] [] 0 0 (by decide)) u88 88) u92 92),(R Z2996 u90 90),(R Z2996 u90 90)⟩⟩,⟨⟨Z406,(R (zp true [11,31,38] [] 0 0 (by decide)) u32 32),Z406,Z406⟩,⟨(R u26 Z1319 26),(R (zp true [37,41,59] [] 0 0 (by decide)) u102 102),(R u26 Z1319 26),(R u26 Z1319 26)⟩,⟨bk109.1.2.2.2.1,(R (zp false [9,15,29] [] 0 0 (by decide)) u16 16),bk109.1.2.2.2.1,bk109.1.2.2.2.1⟩,(zb 11 1 (by decide))⟩,⟨⟨Z677,(R (zp true [13,35,41] [] 0 0 (by decide)) u78 78),Z677,Z677⟩,⟨(R u93 Z1599 93),(zp false [18,30] [46] 0 1 (by decide)),(R u93 Z1599 93),(R u93 Z1599 93)⟩,⟨bk113.1.2.2.2.2.2,(R (R (zp false [15,20,27] [] 0 0 (by decide)) u16 16) u92 92),bk113.1.2.2.2.2.2,bk113.1.2.2.2.2.2⟩,(zb 38 3 (by decide))⟩,⟨⟨Z986,(zp true [19,21,55] [] 0 0 (by decide)),Z986,Z986⟩,⟨bk45.1.1.2.2.1,(R (zp false [3,18,23] [] 0 0 (by decide)) u88 88),bk45.1.1.2.2.1,bk45.1.1.2.2.1⟩,⟨(R Z2758 u62 62),(R (zp false [17,27,57] [] 0 0 (by decide)) u92 92),(R Z2758 u62 62),(R Z2758 u62 62)⟩,(R (zp true [13,26] [32] 0 1 (by decide)) u78 78)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,(zp true [14,47] [32] 0 1 (by decide)),bk65.1.1.2.1.2.1,bk65.1.1.2.1.2.1⟩,⟨Z1007,(R (zp true [19,37,47] [] 0 0 (by decide)) u102 102),Z1007,Z1007⟩,⟨(R Z2018 u47 47),(zp false [3,24,39] [] 0 0 (by decide)),(R Z2018 u47 47),(R Z2018 u47 47)⟩,⟨(R (R Z2837 u87 87) u127 127),(zp false [18,29,33] [] 0 0 (by decide)),(R (R Z2837 u87 87) u127 127),(R (R Z2837 u87 87) u127 127)⟩⟩,⟨⟨bk65.2.2.1.2.2.1,(zp true [47,59] [32] 0 1 (by decide)),bk65.2.2.1.2.2.1,bk65.2.2.1.2.2.1⟩,⟨Z1156,(R (zp true [26,31,55] [] 0 0 (by decide)) u32 32),Z1156,Z1156⟩,⟨bk107.1.2.2.1.2.1,(zp false [5,24,53] [] 0 0 (by decide)),bk107.1.2.2.1.2.1,bk107.1.2.2.1.2.1⟩,⟨(R (R Z3100 u92 92) u128 128),(R (zp false [24,27,53] [] 0 0 (by decide)) u92 92),(R (R Z3100 u92 92) u128 128),(R (R Z3100 u92 92) u128 128)⟩⟩,⟨⟨bk43.1.1.1.1.2.2,(R (zp true [13,14,35] [] 0 0 (by decide)) u78 78),bk43.1.1.1.1.2.2,bk43.1.1.1.1.2.2⟩,⟨Z1385,(zp false [5,17] [40] 1 0 (by decide)),Z1385,Z1385⟩,⟨Z2435,(zp false [9,20,53] [] 0 0 (by decide)),Z2435,Z2435⟩,(zb 18 0 (by decide))⟩,⟨⟨(R u72 Z808 72),(R (zp true [14,19,31] [] 0 0 (by decide)) u32 32),(R u72 Z808 72),(R u72 Z808 72)⟩,⟨Z1755,(R (zp false [23,29] [46] 0 1 (by decide)) u88 88),Z1755,Z1755⟩,⟨Z2646,(R (zp false [15,29,39] [] 0 0 (by decide)) u16 16),Z2646,Z2646⟩,(zb 47 2 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.2,(zp true [21,47] [32] 0 1 (by decide)),bk1.1.2.2.1.2.2,bk1.1.2.2.1.2.2⟩,⟨(R Z1067 u29 29),(zp true [21,26,47] [] 0 0 (by decide)),(R Z1067 u29 29),(R Z1067 u29 29)⟩,⟨Z2052,(R (zp false [5,6,27] [] 0 0 (by decide)) u92 92),Z2052,Z2052⟩,⟨Z2853,(zp false [20,24,29] [] 0 0 (by decide)),Z2853,Z2853⟩⟩,⟨⟨(R u72 Z285 72),(zp true [11,14,41] [] 0 0 (by decide)),(R u72 Z285 72),(R u72 Z285 72)⟩,⟨Z1202,(R (zp true [31,35,59] [] 0 0 (by decide)) u32 32),Z1202,Z1202⟩,⟨bk43.2.1.2.2.2.2,(zp false [5,39,51] [] 0 0 (by decide)),bk43.2.1.2.2.2.2,bk43.2.1.2.2.2.2⟩,⟨(R u64 (R u63 Z3215 63) 64),(R (zp false [27,29,57] [] 0 0 (by decide)) u92 92),(R u64 (R u63 Z3215 63) 64),(R u64 (R u63 Z3215 63) 64)⟩⟩,⟨⟨(R Z586 u16 16),(R (zp true [13,21,47] [] 0 0 (by decide)) u78 78),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1423,(zp false [6,30] [46] 0 1 (by decide)),Z1423,Z1423⟩,⟨bk113.1.1.2.1.2.2,(R (zp false [9,27,53] [] 0 0 (by decide)) u92 92),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩,(zb 25 0 (by decide))⟩,⟨⟨(R u113 bk65.1.2.2.2.2.1 113),(zp true [14,26,47] [] 0 0 (by decide)),(R u113 bk65.1.2.2.2.2.1 113),(R u113 bk65.1.2.2.2.2.1 113)⟩,⟨bk107.1.2.1.1.1,(R (zp false [27,53] [46] 0 1 (by decide)) u92 92),bk107.1.2.1.1.1,bk107.1.2.1.1.1⟩,⟨Z2667,(R (zp false [17,20,27] [] 0 0 (by decide)) u92 92),Z2667,Z2667⟩,(m.conC 9 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(zp true [26,59] [32] 0 1 (by decide)),bk1.2.1.1.2.1.2,bk1.2.1.1.2.1.2⟩,⟨Z1105,(zp true [21,38,55] [] 0 0 (by decide)),Z1105,Z1105⟩,⟨(R u72 Z2093 72),(R (zp false [5,15,53] [] 0 0 (by decide)) u16 16),(R u72 Z2093 72),(R u72 Z2093 72)⟩,⟨(R (R Z2892 u88 88) u128 128),(R (zp false [23,24,29] [] 0 0 (by decide)) u88 88),(R (R Z2892 u88 88) u128 128),(R (R Z2892 u88 88) u128 128)⟩⟩,⟨⟨(R u72 Z386 72),(zp true [11,21,59] [] 0 0 (by decide)),(R u72 Z386 72),(R u72 Z386 72)⟩,⟨(R Z1304 u90 90),(R (zp true [35,37,38] [] 0 0 (by decide)) u102 102),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨bk45.1.2.2.2.1,(zp false [6,29,30] [] 0 0 (by decide)),bk45.1.2.2.2.1,bk45.1.2.2.2.1⟩,⟨Z3339,(zp false [29,51,54] [] 0 0 (by decide)),Z3339,Z3339⟩⟩,⟨⟨(R Z617 u92 92),(R (zp true [13,26,47] [] 0 0 (by decide)) u78 78),(R Z617 u92 92),(R Z617 u92 92)⟩,⟨(R (R u93 Z1517 93) u125 125),(zp false [17,29] [40] 1 0 (by decide)),(R (R u93 Z1517 93) u125 125),(R (R u93 Z1517 93) u125 125)⟩,⟨bk49.1.2.2.1.2.2,(R (R (zp false [15,17,23] [] 0 0 (by decide)) u16 16) u88 88),bk49.1.2.2.1.2.2,bk49.1.2.2.1.2.2⟩,(zb 35 2 (by decide))⟩,⟨⟨Z953,(zp true [14,41,55] [] 0 0 (by decide)),Z953,Z953⟩,⟨Z1876,(zp false [3,9,39] [] 0 0 (by decide)),Z1876,Z1876⟩,⟨bk49.2.2.1.2.1,(R (zp false [17,23,54] [] 0 0 (by decide)) u88 88),bk49.2.2.1.2.1,bk49.2.2.1.2.1⟩,(zp true [11,21] [32] 0 1 (by decide))⟩⟩,⟨⟨⟨(R u72 Z173 72),(R (zp true [35,37] [32] 0 1 (by decide)) u102 102),(R u72 Z173 72),(R u72 Z173 72)⟩,⟨Z1131,(R (R (zp true [22,31,55] [] 0 0 (by decide)) u32 32) u87 87),Z1131,Z1131⟩,⟨Z2201,(zp false [5,20,30] [] 0 0 (by decide)),Z2201,Z2201⟩,⟨bk107.2.2.2.2.1.1,(R (zp false [23,29,51] [] 0 0 (by decide)) u88 88),bk107.2.2.2.2.1.1,bk107.2.2.2.2.1.1⟩⟩,⟨⟨Z455,(R (zp true [11,31,59] [] 0 0 (by decide)) u32 32),Z455,Z455⟩,⟨(R u26 Z1323 26),(zp true [38,41,47] [] 0 0 (by decide)),(R u26 Z1323 26),(R u26 Z1323 26)⟩,⟨bk109.1.2.1.2.2.1,(R (zp false [9,15,53] [] 0 0 (by decide)) u16 16),bk109.1.2.1.2.2.1,bk109.1.2.1.2.2.1⟩,(zb 11 5 (by decide))⟩,⟨⟨(R Z694 u16 16),(R (R (zp true [13,37,38] [] 0 0 (by decide)) u78 78) u102 102),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R (R Z1623 u87 87) u127 127),(R (zp false [20,27] [40] 1 0 (by decide)) u92 92),(R (R Z1623 u87 87) u127 127),(R (R Z1623 u87 87) u127 127)⟩,⟨bk49.2.1.1.2.2.2,(R (zp false [15,20,53] [] 0 0 (by decide)) u16 16),bk49.2.1.1.2.2.2,bk49.2.1.1.2.2.2⟩,(zb 41 0 (by decide))⟩,⟨⟨Z991,(R (R (zp true [19,22,37] [] 0 0 (by decide)) u87 87) u102 102),Z991,Z991⟩,⟨Z1950,(zp false [3,18,51] [] 0 0 (by decide)),Z1950,Z1950⟩,⟨(R u126 Z2769 126),(zp false [17,29,51] [] 0 0 (by decide)),(R u126 Z2769 126),(R u126 Z2769 126)⟩,(R (R (zp true [13,37] [32] 0 1 (by decide)) u78 78) u102 102)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.1.1,(zp true [19,21] [32] 0 1 (by decide)),bk65.1.1.2.2.1.1,bk65.1.1.2.2.1.1⟩,⟨Z1019,(zp true [19,47,55] [] 0 0 (by decide)),Z1019,Z1019⟩,⟨Z2025,(zp false [3,29,33] [] 0 0 (by decide)),Z2025,Z2025⟩,⟨Z2841,(zp false [18,29,54] [] 0 0 (by decide)),Z2841,Z2841⟩⟩,⟨⟨bk65.2.2.1.1.1,(R (R (zp true [11,13,22] [] 0 0 (by decide)) u78 78) u87 87),bk65.2.2.1.1.1,bk65.2.2.1.1.1⟩,⟨Z1160,(zp true [26,38,55] [] 0 0 (by decide)),Z1160,Z1160⟩,⟨bk107.2.1.1.2.1.1,(R (zp false [5,27,39] [] 0 0 (by decide)) u92 92),bk107.2.1.1.2.1.1,bk107.2.1.1.2.1.1⟩,⟨(R (R Z3104 u92 92) u128 128),(zp false [24,29,54] [] 0 0 (by decide)),(R (R Z3104 u92 92) u128 128),(R (R Z3104 u92 92) u128 128)⟩⟩,⟨⟨bk107.1.1.1.1.1,(R (zp true [13,14,55] [] 0 0 (by decide)) u78 78),bk107.1.1.1.1.1,bk107.1.1.1.1.1⟩,⟨Z1401,(R (zp false [5,23] [40] 1 0 (by decide)) u88 88),Z1401,Z1401⟩,⟨(R Z2484 u128 128),(R (zp false [9,23,33] [] 0 0 (by decide)) u88 88),(R Z2484 u128 128),(R Z2484 u128 128)⟩,(zb 18 5 (by decide))⟩,⟨⟨(R u72 Z812 72),(zp true [14,21,26] [] 0 0 (by decide)),(R u72 Z812 72),(R u72 Z812 72)⟩,⟨(R Z1778 u102 102),(R (zp false [23,51] [46] 0 1 (by decide)) u88 88),(R Z1778 u102 102),(R Z1778 u102 102)⟩,⟨Z2651,(R (zp false [15,30,54] [] 0 0 (by decide)) u16 16),Z2651,Z2651⟩,(zb 51 0 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,(R (zp true [22,35] [32] 0 1 (by decide)) u87 87),bk65.1.2.1.2.2.1,bk65.1.2.1.2.2.1⟩,⟨(R u93 Z1088 93),(R (R (zp true [21,31,37] [] 0 0 (by decide)) u32 32) u102 102),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z2060,(zp false [5,9,20] [] 0 0 (by decide)),Z2060,Z2060⟩,⟨(R u64 Z2857 64),(R (zp false [20,27,53] [] 0 0 (by decide)) u92 92),(R u64 Z2857 64),(R u64 Z2857 64)⟩⟩,⟨⟨(R Z321 u8 8),(zp true [11,19,21] [] 0 0 (by decide)),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R (R Z1222 u8 8) u32 32),(R (R (zp true [31,37,55] [] 0 0 (by decide)) u32 32) u102 102),(R (R Z1222 u8 8) u32 32),(R (R Z1222 u8 8) u32 32)⟩,⟨bk43.2.2.1.1.1,(R (zp false [6,15,20] [] 0 0 (by decide)) u16 16),bk43.2.2.1.1.1,bk43.2.2.1.1.1⟩,⟨(R u63 (R Z3237 u47 47) 63),(R (zp false [27,53,54] [] 0 0 (by decide)) u92 92),(R u63 (R Z3237 u47 47) 63),(R u63 (R Z3237 u47 47) 63)⟩⟩,⟨⟨(R Z591 u16 16),(R (R (R (zp true [13,22,31] [] 0 0 (by decide)) u32 32) u78 78) u87 87),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1433,(zp false [9,20] [40] 1 0 (by decide)),Z1433,Z1433⟩,⟨bk113.1.2.1.1.1,(zp false [9,29,51] [] 0 0 (by decide)),bk113.1.2.1.1.1,bk113.1.2.1.1.1⟩,(zb 26 0 (by decide))⟩,⟨⟨(R u26 Z900 26),(R (R (zp true [14,31,37] [] 0 0 (by decide)) u32 32) u102 102),(R u26 Z900 26),(R u26 Z900 26)⟩,⟨Z1840,(zp false [30,53] [46] 0 1 (by decide)),Z1840,Z1840⟩,⟨Z2672,(zp false [17,20,51] [] 0 0 (by decide)),Z2672,Z2672⟩,(m.conC 8 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(R (R (zp true [31,37] [32] 0 1 (by decide)) u32 32) u102 102),bk65.2.1.1.2.1.2,bk65.2.1.1.2.1.2⟩,⟨Z1109,(zp true [21,41,59] [] 0 0 (by decide)),Z1109,Z1109⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(R (zp false [5,17,27] [] 0 0 (by decide)) u92 92),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,⟨(R Z2942 u125 125),(R (zp false [23,24,53] [] 0 0 (by decide)) u88 88),(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩,⟨⟨(R u72 Z394 72),(R (zp true [11,22,55] [] 0 0 (by decide)) u87 87),(R u72 Z394 72),(R u72 Z394 72)⟩,⟨(R u26 Z1311 26),(zp true [35,41,55] [] 0 0 (by decide)),(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨bk45.1.2.2.1.2.1,(zp false [6,29,53] [] 0 0 (by decide)),bk45.1.2.2.1.2.1,bk45.1.2.2.1.2.1⟩,⟨Z3372,(zp false [33,51,54] [] 0 0 (by decide)),Z3372,Z3372⟩⟩,⟨⟨bk45.1.1.1.1.2.2,(R (R (R (zp true [13,31,37] [] 0 0 (by decide)) u32 32) u78 78) u102 102),bk45.1.1.1.1.2.2,bk45.1.1.1.1.2.2⟩,⟨(R u126 (R u93 Z1549 93) 126),(zp false [17,39] [46] 0 1 (by decide)),(R u126 (R u93 Z1549 93) 126),(R u126 (R u93 Z1549 93) 126)⟩,⟨bk113.1.2.2.1.1,(R (zp false [15,17,53] [] 0 0 (by decide)) u16 16),bk113.1.2.2.1.1,bk113.1.2.2.1.1⟩,(zb 37 1 (by decide))⟩,⟨⟨Z960,(zp true [14,55,59] [] 0 0 (by decide)),Z960,Z960⟩,⟨Z1883,(R (zp false [3,15,39] [] 0 0 (by decide)) u16 16),Z1883,Z1883⟩,⟨bk113.2.2.1.2.2.2,(zp false [17,24,33] [] 0 0 (by decide)),bk113.2.2.1.2.2.2,bk113.2.2.1.2.2.2⟩,(R (zp true [11,31] [32] 0 1 (by decide)) u32 32)⟩⟩,⟨⟨⟨(R u72 Z185 72),(R (zp true [37,38] [32] 0 1 (by decide)) u102 102),(R u72 Z185 72),(R u72 Z185 72)⟩,⟨Z1141,(R (zp true [22,38,41] [] 0 0 (by decide)) u87 87),Z1141,Z1141⟩,⟨Z2206,(zp false [5,20,57] [] 0 0 (by decide)),Z2206,Z2206⟩,⟨bk107.2.2.1.2.2.1,(R (zp false [23,33,39] [] 0 0 (by decide)) u88 88),bk107.2.2.1.2.2.1,bk107.2.2.1.2.2.1⟩⟩,⟨⟨(R u26 Z475 26),(zp true [11,38,41] [] 0 0 (by decide)),(R u26 Z475 26),(R u26 Z475 26)⟩,⟨(R u26 Z1327 26),(zp true [38,47,59] [] 0 0 (by decide)),(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨bk45.2.2.1.1.2.1,(zp false [9,17,24] [] 0 0 (by decide)),bk45.2.2.1.1.2.1,bk45.2.2.1.1.2.1⟩,(zb 13 3 (by decide))⟩,⟨⟨Z724,(R (R (zp true [13,37,59] [] 0 0 (by decide)) u78 78) u102 102),Z724,Z724⟩,⟨(R (R (R Z1676 u88 88) u92 92) u128 128),(zp false [20,33] [40] 1 0 (by decide)),(R (R (R Z1676 u88 88) u92 92) u128 128),(R (R (R Z1676 u88 88) u92 92) u128 128)⟩,⟨bk113.2.1.2.1.2.2,(R (R (zp false [15,23,29] [] 0 0 (by decide)) u16 16) u88 88),bk113.2.1.2.1.2.2,bk113.2.1.2.1.2.2⟩,(zb 41 4 (by decide))⟩,⟨⟨Z995,(R (zp true [19,26,31] [] 0 0 (by decide)) u32 32),Z995,Z995⟩,⟨Z1962,(zp false [3,20,33] [] 0 0 (by decide)),Z1962,Z1962⟩,⟨(R u126 Z2778 126),(zp false [17,33,39] [] 0 0 (by decide)),(R u126 Z2778 126),(R u126 Z2778 126)⟩,(R (zp true [13,41] [32] 0 1 (by decide)) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.1,(R (zp true [14,22] [32] 0 1 (by decide)) u87 87),bk1.1.1.2.1.2.1,bk1.1.1.2.1.2.1⟩,⟨Z1000,(R (zp true [19,31,38] [] 0 0 (by decide)) u32 32),Z1000,Z1000⟩,⟨Z1968,(R (zp false [3,23,29] [] 0 0 (by decide)) u88 88),Z1968,Z1968⟩,⟨Z2797,(zp false [18,20,29] [] 0 0 (by decide)),Z2797,Z2797⟩⟩,⟨⟨bk1.2.2.1.2.1.2,(zp true [38,47] [32] 0 1 (by decide)),bk1.2.2.1.2.1.2,bk1.2.2.1.2.1.2⟩,⟨(R Z1147 u88 88),(R (zp true [22,47,59] [] 0 0 (by decide)) u87 87),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨bk43.2.1.1.2.1.2,(R (zp false [5,23,33] [] 0 0 (by decide)) u88 88),bk43.2.1.1.2.1.2,bk43.2.1.1.2.1.2⟩,⟨(R u64 Z3065 64),(R (zp false [23,39,54] [] 0 0 (by decide)) u88 88),(R u64 Z3065 64),(R u64 Z3065 64)⟩⟩,⟨⟨(R Z507 u78 78),(zp true [11,47,55] [] 0 0 (by decide)),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1360,(zp false [3,17] [46] 0 1 (by decide)),Z1360,Z1360⟩,⟨bk45.2.1.2.1.1,(R (zp false [9,18,27] [] 0 0 (by decide)) u92 92),bk45.2.1.2.1.1,bk45.2.1.2.1.1⟩,(zb 14 2 (by decide))⟩,⟨⟨(R Z750 u47 47),(R (zp true [13,41,47] [] 0 0 (by decide)) u78 78),(R Z750 u47 47),(R Z750 u47 47)⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(zp false [20,54] [46] 0 1 (by decide)),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,⟨bk113.2.1.1.2.1,(R (R (zp false [15,23,57] [] 0 0 (by decide)) u16 16) u88 88),bk113.2.1.1.2.1,bk113.2.1.1.2.1⟩,(zb 44 0 (by decide))⟩⟩,⟨⟨⟨Z35,(zp true [19,55] [32] 0 0 (by decide)),Z35,Z35⟩,⟨(R Z1038 u88 88),(R (zp true [21,22,47] [] 0 0 (by decide)) u87 87),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z2044,(zp false [3,30,39] [] 0 0 (by decide)),Z2044,Z2044⟩,⟨Z2846,(R (zp false [20,23,30] [] 0 0 (by decide)) u88 88),Z2846,Z2846⟩⟩,⟨⟨Z266,(R (zp true [11,13,55] [] 0 0 (by decide)) u78 78),Z266,Z266⟩,⟨Z1166,(zp true [26,47,59] [] 0 0 (by decide)),Z1166,Z1166⟩,⟨(R u107 Z2241 107),(zp false [5,29,39] [] 0 0 (by decide)),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u126 Z3204 126),(zp false [24,53,54] [] 0 0 (by decide)),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨bk107.1.1.1.2.1.2,(R (zp true [13,19,41] [] 0 0 (by decide)) u78 78),bk107.1.1.1.2.1.2,bk107.1.1.1.2.1.2⟩,⟨(R Z1409 u92 92),(zp false [5,29] [46] 0 1 (by decide)),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨bk49.1.1.2.1.2.1,(R (zp false [9,23,57] [] 0 0 (by decide)) u88 88),bk49.1.1.2.1.2.1,bk49.1.1.2.1.2.1⟩,(zb 22 0 (by decide))⟩,⟨⟨(R u72 Z823 72),(zp true [14,21,59] [] 0 0 (by decide)),(R u72 Z823 72),(R u72 Z823 72)⟩,⟨Z1784,(zp false [24,53] [40] 1 0 (by decide)),Z1784,Z1784⟩,⟨Z2660,(zp false [17,18,20] [] 0 0 (by decide)),Z2660,Z2660⟩,(zb 53 0 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.1.1,(R (zp true [22,59] [32] 0 1 (by decide)) u87 87),bk65.1.2.2.1.1,bk65.1.2.2.1.1⟩,⟨Z1098,(R (zp true [21,31,59] [] 0 0 (by decide)) u32 32),Z1098,Z1098⟩,⟨Z2080,(zp false [5,9,33] [] 0 0 (by decide)),Z2080,Z2080⟩,⟨Z2869,(zp false [20,29,54] [] 0 0 (by decide)),Z2869,Z2869⟩⟩,⟨⟨(R u72 Z333 72),(zp true [11,21,26] [] 0 0 (by decide)),(R u72 Z333 72),(R u72 Z333 72)⟩,⟨(R (R Z1227 u8 8) u32 32),(R (zp true [31,38,59] [] 0 0 (by decide)) u32 32),(R (R Z1227 u8 8) u32 32),(R (R Z1227 u8 8) u32 32)⟩,⟨bk107.2.1.2.2.2.1,(zp false [6,17,20] [] 0 0 (by decide)),bk107.2.1.2.2.2.1,bk107.2.1.2.2.2.1⟩,⟨Z3318,(zp false [29,33,53] [] 0 0 (by decide)),Z3318,Z3318⟩⟩,⟨⟨Z604,(R (R (zp true [13,22,55] [] 0 0 (by decide)) u78 78) u87 87),Z604,Z604⟩,⟨(R u93 Z1500 93),(zp false [17,18] [46] 0 1 (by decide)),(R u93 Z1500 93),(R u93 Z1500 93)⟩,⟨bk113.1.1.1.1.1,(zp false [9,33,39] [] 0 0 (by decide)),bk113.1.1.1.1.1,bk113.1.1.1.1.1⟩,(zb 33 0 (by decide))⟩,⟨⟨(R Z930 u90 90),(R (zp true [14,31,59] [] 0 0 (by decide)) u32 32),(R Z930 u90 90),(R Z930 u90 90)⟩,⟨Z1856,(R (zp false [3,5,27] [] 0 0 (by decide)) u92 92),Z1856,Z1856⟩,⟨Z2677,(R (R (zp false [17,23,27] [] 0 0 (by decide)) u88 88) u92 92),Z2677,Z2677⟩,(zb 62 0 (by decide))⟩⟩,⟨⟨⟨Z156,(R (zp true [31,47] [16] 0 0 (by decide)) u32 32),Z156,Z156⟩,⟨Z1114,(R (zp true [22,26,41] [] 0 0 (by decide)) u87 87),Z1114,Z1114⟩,⟨Z2155,(zp false [5,17,53] [] 0 0 (by decide)),Z2155,Z2155⟩,⟨(R u126 Z2983 126),(R (R (zp false [23,27,51] [] 0 0 (by decide)) u88 88) u92 92),(R u126 Z2983 126),(R u126 Z2983 126)⟩⟩,⟨⟨(R (R u72 Z403 72) u88 88),(zp true [11,26,59] [] 0 0 (by decide)),(R (R u72 Z403 72) u88 88),(R (R u72 Z403 72) u88 88)⟩,⟨(R u26 Z1316 26),(R (zp true [37,38,55] [] 0 0 (by decide)) u102 102),(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨(R (R u45 Z2312 45) u47 47),(R (R (zp false [9,15,23] [] 0 0 (by decide)) u16 16) u88 88),(R (R u45 Z2312 45) u47 47),(R (R u45 Z2312 45) u47 47)⟩,⟨Z3382,(zp false [51,53,54] [] 0 0 (by decide)),Z3382,Z3382⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R (zp true [13,31,59] [] 0 0 (by decide)) u32 32) u78 78),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u63 Z1590 63),(R (zp false [18,23] [40] 1 0 (by decide)) u88 88),(R u63 Z1590 63),(R u63 Z1590 63)⟩,⟨bk113.1.2.2.2.1,(R (zp false [15,18,29] [] 0 0 (by decide)) u16 16),bk113.1.2.2.2.1,bk113.1.2.2.2.1⟩,(zb 38 0 (by decide))⟩,⟨⟨(R Z983 u87 87),(zp true [19,21,38] [] 0 0 (by decide)),(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z1888,(zp false [3,17,29] [] 0 0 (by decide)),Z1888,Z1888⟩,⟨Z2750,(R (zp false [17,27,51] [] 0 0 (by decide)) u92 92),Z2750,Z2750⟩,(R (zp true [13,14] [32] 0 1 (by decide)) u78 78)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.1,(R (zp true [14,37] [32] 0 1 (by decide)) u102 102),bk65.1.1.1.2.2.1,bk65.1.1.1.2.2.1⟩,⟨Z1004,(R (zp true [19,31,59] [] 0 0 (by decide)) u32 32),Z1004,Z1004⟩,⟨Z2006,(R (zp false [3,23,51] [] 0 0 (by decide)) u88 88),Z2006,Z2006⟩,⟨Z2819,(R (zp false [18,27,29] [] 0 0 (by decide)) u92 92),Z2819,Z2819⟩⟩,⟨⟨bk65.2.2.1.1.2.1,(zp true [41,59] [32] 0 1 (by decide)),bk65.2.2.1.1.2.1,bk65.2.2.1.1.2.1⟩,⟨Z1152,(R (zp true [26,31,38] [] 0 0 (by decide)) u32 32),Z1152,Z1152⟩,⟨bk107.1.2.2.2.1.2,(R (zp false [5,23,57] [] 0 0 (by decide)) u88 88),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩,⟨Z3080,(R (zp false [23,53,54] [] 0 0 (by decide)) u88 88),Z3080,Z3080⟩⟩,⟨⟨(R (R Z511 u78 78) u90 90),(R (zp true [13,14,21] [] 0 0 (by decide)) u78 78),(R (R Z511 u78 78) u90 90),(R (R Z511 u78 78) u90 90)⟩,⟨Z1381,(zp false [3,39] [40] 1 0 (by decide)),Z1381,Z1381⟩,⟨(R u109 bk107.2.2.1.2.1.2 109),(R (zp false [9,20,27] [] 0 0 (by decide)) u92 92),(R u109 bk107.2.2.1.2.1.2 109),(R u109 bk107.2.2.1.2.1.2 109)⟩,(zb 17 1 (by decide))⟩,⟨⟨Z773,(R (zp true [13,47,59] [] 0 0 (by decide)) u78 78),Z773,Z773⟩,⟨Z1745,(R (R (zp false [23,27] [46] 0 1 (by decide)) u88 88) u92 92),Z1745,Z1745⟩,⟨Z2626,(R (R (zp false [15,27,39] [] 0 0 (by decide)) u16 16) u92 92),Z2626,Z2626⟩,(m.conC 4 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.1,(zp true [21,26] [32] 0 1 (by decide)),bk1.1.2.1.2.1.1,bk1.1.2.1.2.1.1⟩,⟨(R Z1063 u29 29),(zp true [21,26,35] [] 0 0 (by decide)),(R Z1063 u29 29),(R Z1063 u29 29)⟩,⟨Z2049,(zp false [3,39,53] [] 0 0 (by decide)),Z2049,Z2049⟩,⟨Z2850,(R (zp false [20,23,53] [] 0 0 (by decide)) u88 88),Z2850,Z2850⟩⟩,⟨⟨Z272,(R (zp true [11,14,31] [] 0 0 (by decide)) u32 32),Z272,Z272⟩,⟨Z1171,(R (zp true [31,35,41] [] 0 0 (by decide)) u32 32),Z1171,Z1171⟩,⟨bk43.2.1.2.2.1.1,(zp false [5,29,57] [] 0 0 (by decide)),bk43.2.1.2.2.1.1,bk43.2.1.2.2.1.1⟩,⟨(R (R u126 (R Z3208 u125 125) 126) u128 128),(R (zp false [27,29,51] [] 0 0 (by decide)) u92 92),(R (R u126 (R Z3208 u125 125) 126) u128 128),(R (R u126 (R Z3208 u125 125) 126) u128 128)⟩⟩,⟨⟨Z565,(R (R (zp true [13,21,31] [] 0 0 (by decide)) u32 32) u78 78),Z565,Z565⟩,⟨(R u26 Z1416 26),(zp false [5,53] [46] 0 1 (by decide)),(R u26 Z1416 26),(R u26 Z1416 26)⟩,⟨bk113.1.1.1.2.2.2,(zp false [9,24,57] [] 0 0 (by decide)),bk113.1.1.1.2.2.2,bk113.1.1.1.2.2.2⟩,(zb 23 2 (by decide))⟩,⟨⟨(R u49 bk1.1.2.2.2.2.2 49),(zp true [14,26,35] [] 0 0 (by decide)),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨bk107.1.1.2.2.1.2,(R (zp false [27,30] [40] 1 0 (by decide)) u92 92),bk107.1.1.2.2.1.2,bk107.1.1.2.2.1.2⟩,⟨Z2664,(zp false [17,18,51] [] 0 0 (by decide)),Z2664,Z2664⟩,(zb 53 5 (by decide))⟩⟩,⟨⟨⟨Z87,(zp true [26,38] [32] 0 1 (by decide)),Z87,Z87⟩,⟨Z1102,(R (zp true [21,37,47] [] 0 0 (by decide)) u102 102),Z1102,Z1102⟩,⟨(R u72 Z2084 72),(R (R (zp false [5,15,23] [] 0 0 (by decide)) u16 16) u88 88),(R u72 Z2084 72),(R u72 Z2084 72)⟩,⟨(R Z2889 u88 88),(zp false [20,39,51] [] 0 0 (by decide)),(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨(R u72 Z381 72),(zp true [11,21,41] [] 0 0 (by decide)),(R u72 Z381 72),(R u72 Z381 72)⟩,⟨(R Z1280 u29 29),(R (zp true [31,47,55] [] 0 0 (by decide)) u32 32),(R Z1280 u29 29),(R Z1280 u29 29)⟩,⟨bk107.2.1.1.2.2.1,(zp false [6,20,29] [] 0 0 (by decide)),bk107.2.1.1.2.2.1,bk107.2.1.1.2.2.1⟩,⟨Z3327,(zp false [29,39,54] [] 0 0 (by decide)),Z3327,Z3327⟩⟩,⟨⟨(R Z614 u92 92),(R (R (zp true [13,26,37] [] 0 0 (by decide)) u78 78) u102 102),(R Z614 u92 92),(R Z614 u92 92)⟩,⟨(R (R u93 Z1514 93) u125 125),(R (zp false [17,23] [46] 0 1 (by decide)) u88 88),(R (R u93 Z1514 93) u125 125),(R (R u93 Z1514 93) u125 125)⟩,⟨bk49.1.2.1.2.2.1,(zp false [9,53,54] [] 0 0 (by decide)),bk49.1.2.1.2.2.1,bk49.1.2.1.2.2.1⟩,(zb 33 5 (by decide))⟩,⟨⟨(R Z934 u90 90),(R (zp true [14,37,59] [] 0 0 (by decide)) u102 102),(R Z934 u90 90),(R Z934 u90 90)⟩,⟨Z1863,(zp false [3,6,39] [] 0 0 (by decide)),Z1863,Z1863⟩,⟨Z2681,(R (zp false [17,23,39] [] 0 0 (by decide)) u88 88),Z2681,Z2681⟩,(zb 62 4 (by decide))⟩⟩,⟨⟨⟨(R Z166 u8 8),(R (zp true [31,55] [32] 0 1 (by decide)) u32 32),(R Z166 u8 8),(R Z166 u8 8)⟩,⟨Z1127,(R (R (zp true [22,31,38] [] 0 0 (by decide)) u32 32) u87 87),Z1127,Z1127⟩,⟨Z2178,(zp false [5,20,24] [] 0 0 (by decide)),Z2178,Z2178⟩,⟨(R u63 bk43.2.2.2.2.1.2 63),(R (zp false [23,29,30] [] 0 0 (by decide)) u88 88),(R u63 bk43.2.2.2.2.1.2 63),(R u63 bk43.2.2.2.2.1.2 63)⟩⟩,⟨⟨bk65.2.2.2.2.2.2,(R (zp true [11,31,41] [] 0 0 (by decide)) u32 32),bk65.2.2.2.2.2.2,bk65.2.2.2.2.2.2⟩,⟨(R u26 Z1320 26),(R (zp true [37,47,55] [] 0 0 (by decide)) u102 102),(R u26 Z1320 26),(R u26 Z1320 26)⟩,⟨bk109.1.2.2.1.2,(R (zp false [9,15,33] [] 0 0 (by decide)) u16 16),bk109.1.2.2.1.2,bk109.1.2.2.1.2⟩,(zb 11 2 (by decide))⟩,⟨⟨Z688,(R (zp true [13,35,47] [] 0 0 (by decide)) u78 78),Z688,Z688⟩,⟨(R u93 Z1601 93),(R (zp false [20,23] [40] 1 0 (by decide)) u88 88),(R u93 Z1601 93),(R u93 Z1601 93)⟩,⟨bk113.1.2.1.2.1,(R (zp false [15,20,29] [] 0 0 (by decide)) u16 16),bk113.1.2.1.2.1,bk113.1.2.1.2.1⟩,(zb 38 4 (by decide))⟩,⟨⟨(R Z988 u87 87),(zp true [19,21,59] [] 0 0 (by decide)),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨bk109.1.1.2.2.2.2,(R (zp false [3,18,27] [] 0 0 (by decide)) u92 92),bk109.1.1.2.2.2.2,bk109.1.1.2.2.2.2⟩,⟨(R Z2760 u62 62),(zp false [17,29,30] [] 0 0 (by decide)),(R Z2760 u62 62),(R Z2760 u62 62)⟩,(R (R (zp true [13,31] [16] 1 0 (by decide)) u32 32) u78 78)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(zp true [14,55] [32] 0 1 (by decide)),bk65.1.1.2.1.2.2,bk65.1.1.2.1.2.2⟩,⟨Z1008,(R (zp true [19,37,55] [] 0 0 (by decide)) u102 102),Z1008,Z1008⟩,⟨(R Z2020 u47 47),(R (zp false [3,27,29] [] 0 0 (by decide)) u92 92),(R Z2020 u47 47),(R Z2020 u47 47)⟩,⟨(R (R Z2838 u87 87) u127 127),(zp false [18,29,39] [] 0 0 (by decide)),(R (R Z2838 u87 87) u127 127),(R (R Z2838 u87 87) u127 127)⟩⟩,⟨⟨bk65.2.2.1.2.2.2,(zp true [55,59] [32] 0 1 (by decide)),bk65.2.2.1.2.2.2,bk65.2.2.1.2.2.2⟩,⟨Z1157,(R (zp true [26,31,59] [] 0 0 (by decide)) u32 32),Z1157,Z1157⟩,⟨bk107.1.2.2.1.2.2,(zp false [5,24,57] [] 0 0 (by decide)),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩,⟨(R (R Z3101 u92 92) u128 128),(R (zp false [24,27,54] [] 0 0 (by decide)) u92 92),(R (R Z3101 u92 92) u128 128),(R (R Z3101 u92 92) u128 128)⟩⟩,⟨⟨bk43.1.1.1.2.2.1,(R (R (zp true [13,14,37] [] 0 0 (by decide)) u78 78) u102 102),bk43.1.1.1.2.2.1,bk43.1.1.1.2.2.1⟩,⟨Z1397,(zp false [5,17] [46] 0 1 (by decide)),Z1397,Z1397⟩,⟨(R (R Z2457 u16 16) u47 47),(R (zp false [9,23,24] [] 0 0 (by decide)) u88 88),(R (R Z2457 u16 16) u47 47),(R (R Z2457 u16 16) u47 47)⟩,(zb 18 1 (by decide))⟩,⟨⟨Z809,(zp true [14,19,47] [] 0 0 (by decide)),Z809,Z809⟩,⟨Z1756,(R (zp false [23,30] [46] 0 1 (by decide)) u88 88),Z1756,Z1756⟩,⟨Z2647,(R (zp false [15,29,51] [] 0 0 (by decide)) u16 16),Z2647,Z2647⟩,(zb 47 3 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.2.1.1,(R (zp true [22,26] [32] 0 1 (by decide)) u87 87),bk1.1.2.2.2.1.1,bk1.1.2.2.2.1.1⟩,⟨(R Z1068 u29 29),(zp true [21,26,55] [] 0 0 (by decide)),(R Z1068 u29 29),(R Z1068 u29 29)⟩,⟨Z2054,(zp false [5,6,29] [] 0 0 (by decide)),Z2054,Z2054⟩,⟨(R u64 Z2854 64),(zp false [20,24,53] [] 0 0 (by decide)),(R u64 Z2854 64),(R u64 Z2854 64)⟩⟩,⟨⟨(R (R Z298 u78 78) u102 102),(zp true [11,14,47] [] 0 0 (by decide)),(R (R Z298 u78 78) u102 102),(R (R Z298 u78 78) u102 102)⟩,⟨Z1205,(R (R (zp true [31,37,38] [] 0 0 (by decide)) u32 32) u102 102),Z1205,Z1205⟩,⟨bk43.2.1.2.2.1.2,(zp false [5,53,57] [] 0 0 (by decide)),bk43.2.1.2.2.1.2,bk43.2.1.2.2.1.2⟩,⟨(R u64 (R u63 Z3216 63) 64),(R (zp false [27,30,54] [] 0 0 (by decide)) u92 92),(R u64 (R u63 Z3216 63) 64),(R u64 (R u63 Z3216 63) 64)⟩⟩,⟨⟨(R Z587 u16 16),(R (zp true [13,21,55] [] 0 0 (by decide)) u78 78),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u26 Z1427 26),(zp false [6,54] [46] 0 1 (by decide)),(R u26 Z1427 26),(R u26 Z1427 26)⟩,⟨bk113.1.1.2.2.1,(R (zp false [9,27,54] [] 0 0 (by decide)) u92 92),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩,(zb 25 1 (by decide))⟩,⟨⟨(R u113 bk65.1.2.2.2.2.2 113),(zp true [14,26,55] [] 0 0 (by decide)),(R u113 bk65.1.2.2.2.2.2 113),(R u113 bk65.1.2.2.2.2.2 113)⟩,⟨Z1833,(zp false [29,39] [46] 0 1 (by decide)),Z1833,Z1833⟩,⟨Z2669,(zp false [17,20,29] [] 0 0 (by decide)),Z2669,Z2669⟩,(m.conC 2 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.1.2.2.1,(R (zp true [31,35] [16] 1 0 (by decide)) u32 32),bk1.2.1.1.2.2.1,bk1.2.1.1.2.2.1⟩,⟨Z1106,(zp true [21,38,59] [] 0 0 (by decide)),Z1106,Z1106⟩,⟨(R u72 Z2094 72),(zp false [5,17,20] [] 0 0 (by decide)),(R u72 Z2094 72),(R u72 Z2094 72)⟩,⟨Z2893,(R (zp false [23,24,30] [] 0 0 (by decide)) u88 88),Z2893,Z2893⟩⟩,⟨⟨(R u72 Z388 72),(R (zp true [11,22,26] [] 0 0 (by decide)) u87 87),(R u72 Z388 72),(R u72 Z388 72)⟩,⟨(R u26 Z1308 26),(R (zp true [35,37,55] [] 0 0 (by decide)) u102 102),(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨bk45.2.1.1.1.1,(zp false [6,29,33] [] 0 0 (by decide)),bk45.2.1.1.1.1,bk45.2.1.1.1.1⟩,⟨Z3353,(zp false [29,53,54] [] 0 0 (by decide)),Z3353,Z3353⟩⟩,⟨⟨Z618,(R (zp true [13,26,55] [] 0 0 (by decide)) u78 78),Z618,Z618⟩,⟨(R (R u93 Z1518 93) u125 125),(zp false [17,29] [46] 0 1 (by decide)),(R (R u93 Z1518 93) u125 125),(R (R u93 Z1518 93) u125 125)⟩,⟨bk49.1.2.2.1.2.1,(R (zp false [15,17,24] [] 0 0 (by decide)) u16 16),bk49.1.2.2.1.2.1,bk49.1.2.2.1.2.1⟩,(zb 35 3 (by decide))⟩,⟨⟨Z957,(zp true [14,41,59] [] 0 0 (by decide)),Z957,Z957⟩,⟨Z1879,(R (zp false [3,15,20] [] 0 0 (by decide)) u16 16),Z1879,Z1879⟩,⟨bk113.2.2.1.2.1,(R (zp false [17,23,57] [] 0 0 (by decide)) u88 88),bk113.2.2.1.2.1,bk113.2.2.1.2.1⟩,(R (zp true [11,22] [32] 0 1 (by decide)) u87 87)⟩⟩,⟨⟨⟨(R u72 Z178 72),(zp true [35,38] [32] 0 1 (by decide)),(R u72 Z178 72),(R u72 Z178 72)⟩,⟨Z1138,(R (R (zp true [22,31,59] [] 0 0 (by decide)) u32 32) u87 87),Z1138,Z1138⟩,⟨Z2202,(zp false [5,20,33] [] 0 0 (by decide)),Z2202,Z2202⟩,⟨bk107.2.2.2.1.2.2,(R (zp false [23,29,53] [] 0 0 (by decide)) u88 88),bk107.2.2.2.1.2.2,bk107.2.2.2.1.2.2⟩⟩,⟨⟨Z459,(zp true [11,35,47] [] 0 0 (by decide)),Z459,Z459⟩,⟨(R u26 Z1324 26),(zp true [38,41,55] [] 0 0 (by decide)),(R u26 Z1324 26),(R u26 Z1324 26)⟩,⟨bk109.1.2.1.1.2,(R (zp false [9,15,57] [] 0 0 (by decide)) u16 16),bk109.1.2.1.1.2,bk109.1.2.1.1.2⟩,(zb 13 0 (by decide))⟩,⟨⟨(R Z695 u16 16),(R (R (zp true [13,37,41] [] 0 0 (by decide)) u78 78) u102 102),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R (R (R Z1673 u88 88) u92 92) u128 128),(zp false [20,29] [40] 1 0 (by decide)),(R (R (R Z1673 u88 88) u92 92) u128 128),(R (R (R Z1673 u88 88) u92 92) u128 128)⟩,⟨bk49.2.1.1.1.2.2,(R (zp false [15,20,57] [] 0 0 (by decide)) u16 16),bk49.2.1.1.1.2.2,bk49.2.1.1.1.2.2⟩,(zb 41 1 (by decide))⟩,⟨⟨Z992,(R (zp true [19,22,38] [] 0 0 (by decide)) u87 87),Z992,Z992⟩,⟨Z1955,(R (zp false [3,20,23] [] 0 0 (by decide)) u88 88),Z1955,Z1955⟩,⟨(R u126 Z2771 126),(zp false [17,29,53] [] 0 0 (by decide)),(R u126 Z2771 126),(R u126 Z2771 126)⟩,(R (zp true [13,38] [16] 0 0 (by decide)) u78 78)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.1.2,(R (zp true [19,31] [16] 1 0 (by decide)) u32 32),bk65.1.1.2.2.1.2,bk65.1.1.2.2.1.2⟩,⟨Z1025,(zp true [19,47,59] [] 0 0 (by decide)),Z1025,Z1025⟩,⟨Z2032,(zp false [3,29,39] [] 0 0 (by decide)),Z2032,Z2032⟩,⟨(R u64 Z2842 64),(zp false [18,29,57] [] 0 0 (by decide)),(R u64 Z2842 64),(R u64 Z2842 64)⟩⟩,⟨⟨Z244,(R (R (zp true [11,13,31] [] 0 0 (by decide)) u32 32) u78 78),Z244,Z244⟩,⟨Z1161,(zp true [26,41,47] [] 0 0 (by decide)),Z1161,Z1161⟩,⟨bk107.2.1.1.1.2.1,(R (zp false [5,27,53] [] 0 0 (by decide)) u92 92),bk107.2.1.1.1.2.1,bk107.2.1.1.1.2.1⟩,⟨(R u63 bk45.2.2.2.2.2.1 63),(zp false [24,29,57] [] 0 0 (by decide)),(R u63 bk45.2.2.2.2.2.1 63),(R u63 bk45.2.2.2.2.2.1 63)⟩⟩,⟨⟨bk107.1.1.1.1.2.1,(R (zp true [13,14,59] [] 0 0 (by decide)) u78 78),bk107.1.1.1.1.2.1,bk107.1.1.1.1.2.1⟩,⟨Z1403,(R (zp false [5,23] [46] 0 1 (by decide)) u88 88),Z1403,Z1403⟩,⟨(R Z2485 u128 128),(R (zp false [9,23,39] [] 0 0 (by decide)) u88 88),(R Z2485 u128 128),(R Z2485 u128 128)⟩,(zb 20 0 (by decide))⟩,⟨⟨Z813,(R (zp true [14,21,31] [] 0 0 (by decide)) u32 32),Z813,Z813⟩,⟨(R Z1779 u102 102),(R (zp false [23,53] [40] 1 0 (by decide)) u88 88),(R Z1779 u102 102),(R Z1779 u102 102)⟩,⟨Z2652,(R (zp false [15,33,39] [] 0 0 (by decide)) u16 16),Z2652,Z2652⟩,(zb 51 1 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,(R (R (zp true [22,37] [32] 0 1 (by decide)) u87 87) u102 102),bk65.1.2.1.1.2.2,bk65.1.2.1.1.2.2⟩,⟨(R Z1091 u87 87),(R (zp true [21,31,38] [] 0 0 (by decide)) u32 32),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z2061,(R (zp false [5,9,23] [] 0 0 (by decide)) u88 88),Z2061,Z2061⟩,⟨(R u64 Z2858 64),(zp false [20,29,33] [] 0 0 (by decide)),(R u64 Z2858 64),(R u64 Z2858 64)⟩⟩,⟨⟨(R Z323 u8 8),(R (zp true [11,19,31] [] 0 0 (by decide)) u32 32),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R Z1223 u32 32),(R (R (zp true [31,37,59] [] 0 0 (by decide)) u32 32) u102 102),(R Z1223 u32 32),(R Z1223 u32 32)⟩,⟨bk107.2.1.2.1.2.2,(R (R (zp false [6,15,23] [] 0 0 (by decide)) u16 16) u88 88),bk107.2.1.2.1.2.2,bk107.2.1.2.1.2.2⟩,⟨(R u64 (R u63 Z3269 63) 64),(R (zp false [27,53,57] [] 0 0 (by decide)) u92 92),(R u64 (R u63 Z3269 63) 64),(R u64 (R u63 Z3269 63) 64)⟩⟩,⟨⟨Z592,(R (R (zp true [13,22,35] [] 0 0 (by decide)) u78 78) u87 87),Z592,Z592⟩,⟨(R u93 Z1493 93),(zp false [9,29] [46] 0 1 (by decide)),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨bk113.1.1.2.2.2.2,(zp false [9,29,53] [] 0 0 (by decide)),bk113.1.1.2.2.2.2,bk113.1.1.2.2.2.2⟩,(zb 26 2 (by decide))⟩,⟨⟨(R u26 Z901 26),(R (zp true [14,31,38] [] 0 0 (by decide)) u32 32),(R u26 Z901 26),(R u26 Z901 26)⟩,⟨Z1841,(zp false [30,54] [46] 0 1 (by decide)),Z1841,Z1841⟩,⟨Z2673,(zp false [17,20,53] [] 0 0 (by decide)),Z2673,Z2673⟩,(zb 59 4 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.1,(R (zp true [31,38] [16] 1 0 (by decide)) u32 32),bk65.2.1.1.2.2.1,bk65.2.1.1.2.2.1⟩,⟨Z1110,(zp true [21,47,55] [] 0 0 (by decide)),Z1110,Z1110⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(zp false [5,17,29] [] 0 0 (by decide)),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,⟨Z2946,(R (zp false [23,24,54] [] 0 0 (by decide)) u88 88),Z2946,Z2946⟩⟩,⟨⟨(R u72 Z397 72),(R (zp true [11,26,31] [] 0 0 (by decide)) u32 32),(R u72 Z397 72),(R u72 Z397 72)⟩,⟨(R u26 Z1312 26),(zp true [35,41,59] [] 0 0 (by decide)),(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨bk45.1.2.1.2.2.2,(zp false [6,29,54] [] 0 0 (by decide)),bk45.1.2.1.2.2.2,bk45.1.2.1.2.2.2⟩,⟨Z3373,(zp false [33,53,54] [] 0 0 (by decide)),Z3373,Z3373⟩⟩,⟨⟨bk45.1.1.2.1.1,(R (R (zp true [13,31,38] [] 0 0 (by decide)) u32 32) u78 78),bk45.1.1.2.1.1,bk45.1.1.2.1.1⟩,⟨(R u126 (R u93 Z1554 93) 126),(zp false [17,51] [46] 0 1 (by decide)),(R u126 (R u93 Z1554 93) 126),(R u126 (R u93 Z1554 93) 126)⟩,⟨bk113.1.2.2.1.2.1,(R (zp false [15,17,57] [] 0 0 (by decide)) u16 16),bk113.1.2.2.1.2.1,bk113.1.2.2.1.2.1⟩,(zb 37 2 (by decide))⟩,⟨⟨Z970,(zp true [19,21,26] [] 0 0 (by decide)),Z970,Z970⟩,⟨Z1884,(zp false [3,17,18] [] 0 0 (by decide)),Z1884,Z1884⟩,⟨bk113.2.2.1.2.2.1,(zp false [17,24,53] [] 0 0 (by decide)),bk113.2.2.1.2.2.1,bk113.2.2.1.2.2.1⟩,(zp true [11,38] [32] 0 1 (by decide))⟩⟩,⟨⟨⟨(R u72 Z186 72),(R (zp true [37,47] [32] 0 1 (by decide)) u102 102),(R u72 Z186 72),(R u72 Z186 72)⟩,⟨(R Z1142 u88 88),(R (zp true [22,41,47] [] 0 0 (by decide)) u87 87),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨bk43.1.2.2.2.1.2,(R (zp false [5,23,24] [] 0 0 (by decide)) u88 88),bk43.1.2.2.2.1.2,bk43.1.2.2.2.1.2⟩,⟨(R Z3047 u127 127),(R (zp false [23,33,51] [] 0 0 (by decide)) u88 88),(R Z3047 u127 127),(R Z3047 u127 127)⟩⟩,⟨⟨(R u26 Z478 26),(zp true [11,38,47] [] 0 0 (by decide)),(R u26 Z478 26),(R u26 Z478 26)⟩,⟨(R u26 Z1328 26),(zp true [41,47,55] [] 0 0 (by decide)),(R u26 Z1328 26),(R u26 Z1328 26)⟩,⟨bk45.2.2.1.1.1,(R (zp false [9,17,27] [] 0 0 (by decide)) u92 92),bk45.2.2.1.1.1,bk45.2.2.1.1.1⟩,(zb 13 4 (by decide))⟩,⟨⟨(R (R Z746 u16 16) u47 47),(R (zp true [13,38,41] [] 0 0 (by decide)) u78 78),(R (R Z746 u16 16) u47 47),(R (R Z746 u16 16) u47 47)⟩,⟨(R (R (R Z1677 u88 88) u92 92) u128 128),(zp false [20,39] [46] 0 1 (by decide)),(R (R (R Z1677 u88 88) u92 92) u128 128),(R (R (R Z1677 u88 88) u92 92) u128 128)⟩,⟨bk113.2.1.2.2.1,(R (R (zp false [15,23,33] [] 0 0 (by decide)) u16 16) u88 88),bk113.2.1.2.2.1,bk113.2.1.2.2.1⟩,(zb 41 5 (by decide))⟩,⟨⟨Z996,(zp true [19,26,47] [] 0 0 (by decide)),Z996,Z996⟩,⟨Z1964,(zp false [3,20,39] [] 0 0 (by decide)),Z1964,Z1964⟩,⟨(R Z2783 u102 102),(zp false [17,33,53] [] 0 0 (by decide)),(R Z2783 u102 102),(R Z2783 u102 102)⟩,(R (zp true [13,47] [16] 1 0 (by decide)) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (zp true [14,31] [16] 1 0 (by decide)) u32 32),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1001,(R (zp true [19,31,41] [] 0 0 (by decide)) u32 32),Z1001,Z1001⟩,⟨Z1969,(R (zp false [3,23,30] [] 0 0 (by decide)) u88 88),Z1969,Z1969⟩,⟨(R u63 Z2807 63),(R (R (zp false [18,23,27] [] 0 0 (by decide)) u88 88) u92 92),(R u63 Z2807 63),(R u63 Z2807 63)⟩⟩,⟨⟨bk1.2.2.1.1.2.2,(zp true [38,55] [32] 0 1 (by decide)),bk1.2.2.1.1.2.2,bk1.2.2.1.1.2.2⟩,⟨Z1149,(R (zp true [22,55,59] [] 0 0 (by decide)) u87 87),Z1149,Z1149⟩,⟨(R (R u43 Z2225 43) u47 47),(R (zp false [5,23,39] [] 0 0 (by decide)) u88 88),(R (R u43 Z2225 43) u47 47),(R (R u43 Z2225 43) u47 47)⟩,⟨Z3067,(R (zp false [23,39,57] [] 0 0 (by decide)) u88 88),Z3067,Z3067⟩⟩,⟨⟨(R (R Z508 u78 78) u90 90),(zp true [11,47,59] [] 0 0 (by decide)),(R (R Z508 u78 78) u90 90),(R (R Z508 u78 78) u90 90)⟩,⟨Z1362,(zp false [3,20] [40] 1 0 (by decide)),Z1362,Z1362⟩,⟨bk109.2.2.1.1.1,(zp false [9,18,29] [] 0 0 (by decide)),bk109.2.2.1.1.1,bk109.2.2.1.1.1⟩,(zb 14 3 (by decide))⟩,⟨⟨Z758,(R (zp true [13,41,55] [] 0 0 (by decide)) u78 78),Z758,Z758⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(zp false [20,57] [40] 1 0 (by decide)),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,⟨bk113.2.1.1.1.2.2,(R (zp false [15,24,29] [] 0 0 (by decide)) u16 16),bk113.2.1.1.1.2.2,bk113.2.1.1.1.2.2⟩,(zb 44 1 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.2,(zp true [19,55] [32] 0 1 (by decide)),bk1.1.2.1.2.1.2,bk1.1.2.1.2.1.2⟩,⟨(R (R Z1040 u88 88) u92 92),(R (zp true [21,22,55] [] 0 0 (by decide)) u87 87),(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,⟨Z2046,(zp false [3,30,54] [] 0 0 (by decide)),Z2046,Z2046⟩,⟨Z2847,(R (zp false [20,23,33] [] 0 0 (by decide)) u88 88),Z2847,Z2847⟩⟩,⟨⟨Z267,(R (zp true [11,13,59] [] 0 0 (by decide)) u78 78),Z267,Z267⟩,⟨Z1167,(zp true [26,55,59] [] 0 0 (by decide)),Z1167,Z1167⟩,⟨Z2242,(zp false [5,29,51] [] 0 0 (by decide)),Z2242,Z2242⟩,⟨(R (R u126 (R Z3205 u125 125) 126) u128 128),(zp false [24,53,57] [] 0 0 (by decide)),(R (R u126 (R Z3205 u125 125) 126) u128 128),(R (R u126 (R Z3205 u125 125) 126) u128 128)⟩⟩,⟨⟨bk107.1.1.1.2.2.1,(R (zp true [13,19,47] [] 0 0 (by decide)) u78 78),bk107.1.1.1.2.2.1,bk107.1.1.1.2.2.1⟩,⟨(R Z1410 u92 92),(zp false [5,30] [40] 1 0 (by decide)),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u49 Z2505 49),(R (zp false [9,24,27] [] 0 0 (by decide)) u92 92),(R u49 Z2505 49),(R u49 Z2505 49)⟩,(zb 22 5 (by decide))⟩,⟨⟨(R Z826 u78 78),(R (zp true [14,22,47] [] 0 0 (by decide)) u87 87),(R Z826 u78 78),(R Z826 u78 78)⟩,⟨bk43.1.1.2.1.2.2,(zp false [24,53] [46] 0 1 (by decide)),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,⟨Z2661,(R (zp false [17,18,23] [] 0 0 (by decide)) u88 88),Z2661,Z2661⟩,(zb 53 1 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.2,(R (zp true [26,31] [16] 1 0 (by decide)) u32 32),bk65.1.2.2.1.2.2,bk65.1.2.2.1.2.2⟩,⟨Z1099,(zp true [21,35,47] [] 0 0 (by decide)),Z1099,Z1099⟩,⟨Z2081,(zp false [5,9,53] [] 0 0 (by decide)),Z2081,Z2081⟩,⟨Z2872,(zp false [20,29,57] [] 0 0 (by decide)),Z2872,Z2872⟩⟩,⟨⟨(R u72 Z335 72),(R (zp true [11,21,31] [] 0 0 (by decide)) u32 32),(R u72 Z335 72),(R u72 Z335 72)⟩,⟨Z1254,(R (zp true [31,41,47] [] 0 0 (by decide)) u32 32),Z1254,Z1254⟩,⟨bk107.2.1.2.2.2.2,(R (zp false [6,17,23] [] 0 0 (by decide)) u88 88),bk107.2.1.2.2.2.2,bk107.2.1.2.2.2.2⟩,⟨Z3322,(zp false [29,33,54] [] 0 0 (by decide)),Z3322,Z3322⟩⟩,⟨⟨Z606,(R (R (zp true [13,22,59] [] 0 0 (by decide)) u78 78) u87 87),Z606,Z606⟩,⟨(R u93 Z1503 93),(zp false [17,20] [40] 1 0 (by decide)),(R u93 Z1503 93),(R u93 Z1503 93)⟩,⟨(R u113 Z2521 113),(zp false [9,39,54] [] 0 0 (by decide)),(R u113 Z2521 113),(R u113 Z2521 113)⟩,(zb 33 1 (by decide))⟩,⟨⟨(R Z931 u90 90),(zp true [14,35,41] [] 0 0 (by decide)),(R Z931 u90 90),(R Z931 u90 90)⟩,⟨Z1858,(zp false [3,5,29] [] 0 0 (by decide)),Z1858,Z1858⟩,⟨Z2678,(R (zp false [17,23,29] [] 0 0 (by decide)) u88 88),Z2678,Z2678⟩,(m.conC 6 (by decide))⟩⟩,⟨⟨⟨Z161,(R (zp true [31,47] [16] 1 0 (by decide)) u32 32),Z161,Z161⟩,⟨Z1115,(R (zp true [22,26,47] [] 0 0 (by decide)) u87 87),Z1115,Z1115⟩,⟨Z2175,(zp false [5,17,57] [] 0 0 (by decide)),Z2175,Z2175⟩,⟨(R u126 Z2984 126),(R (R (zp false [23,27,53] [] 0 0 (by decide)) u88 88) u92 92),(R u126 Z2984 126),(R u126 Z2984 126)⟩⟩,⟨⟨(R (R u72 Z404 72) u88 88),(R (zp true [11,31,35] [] 0 0 (by decide)) u32 32),(R (R u72 Z404 72) u88 88),(R (R u72 Z404 72) u88 88)⟩,⟨(R u26 Z1317 26),(R (zp true [37,41,47] [] 0 0 (by decide)) u102 102),(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨bk109.1.2.2.2.2.2,(R (zp false [9,15,24] [] 0 0 (by decide)) u16 16),bk109.1.2.2.2.2.2,bk109.1.2.2.2.2.2⟩,(zb 6 4 (by decide))⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R (zp true [13,35,37] [] 0 0 (by decide)) u78 78) u102 102),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u63 Z1591 63),(R (zp false [18,23] [46] 0 1 (by decide)) u88 88),(R u63 Z1591 63),(R u63 Z1591 63)⟩,⟨bk113.1.2.2.1.2.2,(R (zp false [15,18,39] [] 0 0 (by decide)) u16 16),bk113.1.2.2.1.2.2,bk113.1.2.2.1.2.2⟩,(zb 38 1 (by decide))⟩,⟨⟨(R Z984 u87 87),(zp true [19,21,41] [] 0 0 (by decide)),(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z1889,(zp false [3,17,39] [] 0 0 (by decide)),Z1889,Z1889⟩,⟨(R Z2756 u62 62),(R (zp false [17,27,53] [] 0 0 (by decide)) u92 92),(R Z2756 u62 62),(R Z2756 u62 62)⟩,(R (zp true [13,21] [32] 0 1 (by decide)) u78 78)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.1,(zp true [14,38] [32] 0 1 (by decide)),bk65.1.1.1.1.1,bk65.1.1.1.1.1⟩,⟨Z1005,(zp true [19,35,47] [] 0 0 (by decide)),Z1005,Z1005⟩,⟨Z2015,(R (zp false [3,23,54] [] 0 0 (by decide)) u88 88),Z2015,Z2015⟩,⟨(R (R Z2835 u87 87) u127 127),(R (zp false [18,27,33] [] 0 0 (by decide)) u92 92),(R (R Z2835 u87 87) u127 127),(R (R Z2835 u87 87) u127 127)⟩⟩,⟨⟨bk65.2.2.1.1.2.2,(zp true [47,55] [32] 0 1 (by decide)),bk65.2.2.1.1.2.2,bk65.2.2.1.1.2.2⟩,⟨Z1154,(R (zp true [26,31,41] [] 0 0 (by decide)) u32 32),Z1154,Z1154⟩,⟨bk107.2.1.1.1.1,(R (zp false [5,24,27] [] 0 0 (by decide)) u92 92),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩,⟨Z3092,(R (zp false [23,53,57] [] 0 0 (by decide)) u88 88),Z3092,Z3092⟩⟩,⟨⟨Z512,(R (zp true [13,14,26] [] 0 0 (by decide)) u78 78),Z512,Z512⟩,⟨Z1382,(zp false [3,39] [46] 0 1 (by decide)),Z1382,Z1382⟩,⟨(R u109 bk107.2.2.1.1.2.2 109),(zp false [9,20,29] [] 0 0 (by decide)),(R u109 bk107.2.2.1.1.2.2 109),(R u109 bk107.2.2.1.1.2.2 109)⟩,(zb 17 2 (by decide))⟩,⟨⟨Z774,(R (zp true [13,55,59] [] 0 0 (by decide)) u78 78),Z774,Z774⟩,⟨Z1746,(R (zp false [23,29] [40] 0 0 (by decide)) u88 88),Z1746,Z1746⟩,⟨Z2628,(R (R (zp false [15,27,57] [] 0 0 (by decide)) u16 16) u92 92),Z2628,Z2628⟩,(zb 47 0 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.2,(R (zp true [21,31] [16] 1 0 (by decide)) u32 32),bk1.1.2.1.2.2.2,bk1.1.2.1.2.2.2⟩,⟨(R Z1064 u29 29),(R (zp true [21,26,37] [] 0 0 (by decide)) u102 102),(R Z1064 u29 29),(R Z1064 u29 29)⟩,⟨Z2050,(zp false [3,39,57] [] 0 0 (by decide)),Z2050,Z2050⟩,⟨(R u64 Z2851 64),(R (zp false [20,23,54] [] 0 0 (by decide)) u88 88),(R u64 Z2851 64),(R u64 Z2851 64)⟩⟩,⟨⟨(R Z273 u8 8),(zp true [11,14,35] [] 0 0 (by decide)),(R Z273 u8 8),(R Z273 u8 8)⟩,⟨Z1173,(R (zp true [31,35,47] [] 0 0 (by decide)) u32 32),Z1173,Z1173⟩,⟨bk43.2.1.2.1.1,(zp false [5,33,39] [] 0 0 (by decide)),bk43.2.1.2.1.1,bk43.2.1.2.1.1⟩,⟨(R u126 (R Z3209 u125 125) 126),(R (zp false [27,29,53] [] 0 0 (by decide)) u92 92),(R u126 (R Z3209 u125 125) 126),(R u126 (R Z3209 u125 125) 126)⟩⟩,⟨⟨Z573,(R (zp true [13,21,38] [] 0 0 (by decide)) u78 78),Z573,Z573⟩,⟨(R u26 Z1417 26),(zp false [6,20] [46] 0 1 (by decide)),(R u26 Z1417 26),(R u26 Z1417 26)⟩,⟨bk113.1.1.1.1.2.2,(R (zp false [9,27,29] [] 0 0 (by decide)) u92 92),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩,(zb 23 4 (by decide))⟩,⟨⟨(R u49 bk1.2.1.1.1.1 49),(R (zp true [14,26,37] [] 0 0 (by decide)) u102 102),(R u49 bk1.2.1.1.1.1 49),(R u49 bk1.2.1.1.1.1 49)⟩,⟨bk107.1.1.2.2.2.2,(R (zp false [27,51] [46] 0 1 (by decide)) u92 92),bk107.1.1.2.2.2.2,bk107.1.1.2.2.2.2⟩,⟨Z2665,(R (zp false [17,20,23] [] 0 0 (by decide)) u88 88),Z2665,Z2665⟩,(zb 54 0 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.2,(zp true [26,41] [32] 0 1 (by decide)),bk1.2.1.2.1.2.2,bk1.2.1.2.1.2.2⟩,⟨Z1103,(R (zp true [21,37,55] [] 0 0 (by decide)) u102 102),Z1103,Z1103⟩,⟨(R u72 Z2085 72),(R (zp false [5,15,29] [] 0 0 (by decide)) u16 16),(R u72 Z2085 72),(R u72 Z2085 72)⟩,⟨(R (R Z2890 u88 88) u128 128),(zp false [20,53,57] [] 0 0 (by decide)),(R (R Z2890 u88 88) u128 128),(R (R Z2890 u88 88) u128 128)⟩⟩,⟨⟨(R u72 Z383 72),(zp true [11,21,47] [] 0 0 (by decide)),(R u72 Z383 72),(R u72 Z383 72)⟩,⟨(R u93 Z1292 93),(R (zp true [31,47,59] [] 0 0 (by decide)) u32 32),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨bk107.2.2.1.1.1,(R (zp false [6,23,29] [] 0 0 (by decide)) u88 88),bk107.2.2.1.1.1,bk107.2.2.1.1.1⟩,⟨Z3328,(zp false [29,39,57] [] 0 0 (by decide)),Z3328,Z3328⟩⟩,⟨⟨(R Z615 u92 92),(R (zp true [13,26,38] [] 0 0 (by decide)) u78 78),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨(R (R u93 Z1515 93) u125 125),(zp false [17,24] [40] 1 0 (by decide)),(R (R u93 Z1515 93) u125 125),(R (R u93 Z1515 93) u125 125)⟩,⟨bk49.1.2.1.2.1,(zp false [9,53,57] [] 0 0 (by decide)),bk49.1.2.1.2.1,bk49.1.2.1.2.1⟩,(zb 34 5 (by decide))⟩,⟨⟨Z936,(zp true [14,38,41] [] 0 0 (by decide)),Z936,Z936⟩,⟨Z1873,(R (zp false [3,9,15] [] 0 0 (by decide)) u16 16),Z1873,Z1873⟩,⟨bk49.2.2.1.1.2.2,(R (zp false [17,23,51] [] 0 0 (by decide)) u88 88),bk49.2.2.1.1.2.2,bk49.2.2.1.1.2.2⟩,(R (zp true [11,13] [32] 0 1 (by decide)) u78 78)⟩⟩,⟨⟨⟨(R Z167 u8 8),(R (zp true [31,59] [16] 1 0 (by decide)) u32 32),(R Z167 u8 8),(R Z167 u8 8)⟩,⟨Z1128,(R (R (zp true [22,31,41] [] 0 0 (by decide)) u32 32) u87 87),Z1128,Z1128⟩,⟨Z2180,(R (zp false [5,20,27] [] 0 0 (by decide)) u92 92),Z2180,Z2180⟩,⟨bk43.2.2.2.1.2.1,(R (zp false [23,29,33] [] 0 0 (by decide)) u88 88),bk43.2.2.2.1.2.1,bk43.2.2.2.1.2.1⟩⟩,⟨⟨bk65.2.2.2.2.1.2,(R (zp true [11,31,47] [] 0 0 (by decide)) u32 32),bk65.2.2.2.2.1.2,bk65.2.2.2.2.1.2⟩,⟨(R u26 Z1321 26),(R (zp true [37,47,59] [] 0 0 (by decide)) u102 102),(R u26 Z1321 26),(R u26 Z1321 26)⟩,⟨bk109.2.1.1.2.1,(R (zp false [9,15,39] [] 0 0 (by decide)) u16 16),bk109.2.1.1.2.1,bk109.2.1.1.2.1⟩,(zb 11 3 (by decide))⟩,⟨⟨(R Z692 u16 16),(R (zp true [13,35,55] [] 0 0 (by decide)) u78 78),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1604,(R (zp false [20,23] [46] 0 1 (by decide)) u88 88),Z1604,Z1604⟩,⟨Z2575,(R (zp false [15,20,33] [] 0 0 (by decide)) u16 16),Z2575,Z2575⟩,(zb 38 5 (by decide))⟩,⟨⟨Z989,(R (R (zp true [19,22,31] [] 0 0 (by decide)) u32 32) u87 87),Z989,Z989⟩,⟨bk109.1.1.2.2.2.1,(zp false [3,18,29] [] 0 0 (by decide)),bk109.1.1.2.2.2.1,bk109.1.1.2.2.2.1⟩,⟨(R u126 Z2762 126),(zp false [17,29,33] [] 0 0 (by decide)),(R u126 Z2762 126),(R u126 Z2762 126)⟩,(R (R (zp true [13,31] [32] 0 1 (by decide)) u32 32) u78 78)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.1,(zp true [14,59] [32] 0 1 (by decide)),bk65.1.1.2.1.1,bk65.1.1.2.1.1⟩,⟨Z1009,(zp true [19,41,47] [] 0 0 (by decide)),Z1009,Z1009⟩,⟨(R Z2021 u47 47),(R (zp false [3,27,39] [] 0 0 (by decide)) u92 92),(R Z2021 u47 47),(R Z2021 u47 47)⟩,⟨(R (R Z2839 u87 87) u127 127),(zp false [18,29,51] [] 0 0 (by decide)),(R (R Z2839 u87 87) u127 127),(R (R Z2839 u87 87) u127 127)⟩⟩,⟨⟨bk65.2.2.2.1.1,(R (zp true [11,13,14] [] 0 0 (by decide)) u78 78),bk65.2.2.2.1.1,bk65.2.2.2.1.1⟩,⟨Z1158,(zp true [26,35,55] [] 0 0 (by decide)),Z1158,Z1158⟩,⟨bk107.1.2.2.1.1,(R (zp false [5,27,29] [] 0 0 (by decide)) u92 92),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩,⟨(R Z3102 u92 92),(R (zp false [24,27,57] [] 0 0 (by decide)) u92 92),(R Z3102 u92 92),(R Z3102 u92 92)⟩⟩,⟨⟨bk43.1.1.1.2.2.2,(R (zp true [13,14,41] [] 0 0 (by decide)) u78 78),bk43.1.1.1.2.2.2,bk43.1.1.1.2.2.2⟩,⟨Z1398,(zp false [5,20] [40] 1 0 (by decide)),Z1398,Z1398⟩,⟨(R Z2482 u128 128),(R (R (zp false [9,23,27] [] 0 0 (by decide)) u88 88) u92 92),(R Z2482 u128 128),(R Z2482 u128 128)⟩,(zb 18 2 (by decide))⟩,⟨⟨Z810,(zp true [14,19,55] [] 0 0 (by decide)),Z810,Z810⟩,⟨Z1771,(R (zp false [23,39] [40] 1 0 (by decide)) u88 88),Z1771,Z1771⟩,⟨Z2648,(R (zp false [15,29,53] [] 0 0 (by decide)) u16 16),Z2648,Z2648⟩,(m.conC 10 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(R (R (zp true [22,31] [16] 1 0 (by decide)) u32 32) u87 87),bk1.1.2.1.1.2.1,bk1.1.2.1.1.2.1⟩,⟨(R u93 Z1076 93),(zp true [21,26,59] [] 0 0 (by decide)),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z2055,(R (zp false [5,9,15] [] 0 0 (by decide)) u16 16),Z2055,Z2055⟩,⟨(R u64 Z2855 64),(zp false [20,24,57] [] 0 0 (by decide)),(R u64 Z2855 64),(R u64 Z2855 64)⟩⟩,⟨⟨Z300,(zp true [11,14,55] [] 0 0 (by decide)),Z300,Z300⟩,⟨Z1208,(R (R (zp true [31,37,41] [] 0 0 (by decide)) u32 32) u102 102),Z1208,Z1208⟩,⟨bk43.2.1.1.2.2.2,(R (zp false [6,9,15] [] 0 0 (by decide)) u16 16),bk43.2.1.1.2.2.2,bk43.2.1.1.2.2.2⟩,⟨(R u64 (R u63 Z3218 63) 64),(R (zp false [27,51,53] [] 0 0 (by decide)) u92 92),(R u64 (R u63 Z3218 63) 64),(R u64 (R u63 Z3218 63) 64)⟩⟩,⟨⟨(R Z588 u16 16),(R (zp true [13,21,59] [] 0 0 (by decide)) u78 78),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u26 Z1428 26),(R (zp false [9,15] [40] 1 0 (by decide)) u16 16),(R u26 Z1428 26),(R u26 Z1428 26)⟩,⟨bk113.1.1.2.1.2.1,(R (zp false [9,27,57] [] 0 0 (by decide)) u92 92),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩,(zb 25 4 (by decide))⟩,⟨⟨(R u113 bk65.2.1.1.1.1 113),(zp true [14,26,59] [] 0 0 (by decide)),(R u113 bk65.2.1.1.1.1 113),(R u113 bk65.2.1.1.1.1 113)⟩,⟨Z1837,(zp false [29,53] [46] 0 1 (by decide)),Z1837,Z1837⟩,⟨Z2670,(zp false [17,20,30] [] 0 0 (by decide)),Z2670,Z2670⟩,(zb 59 1 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(R (zp true [31,35] [32] 0 1 (by decide)) u32 32),bk65.2.1.2.1.2.2,bk65.2.1.2.1.2.2⟩,⟨Z1107,(zp true [21,41,47] [] 0 0 (by decide)),Z1107,Z1107⟩,⟨(R u72 Z2095 72),(R (zp false [5,17,23] [] 0 0 (by decide)) u88 88),(R u72 Z2095 72),(R u72 Z2095 72)⟩,⟨bk113.2.2.2.1.2.2,(R (zp false [23,24,39] [] 0 0 (by decide)) u88 88),bk113.2.2.2.1.2.2,bk113.2.2.2.1.2.2⟩⟩,⟨⟨(R u72 Z390 72),(R (zp true [11,22,41] [] 0 0 (by decide)) u87 87),(R u72 Z390 72),(R u72 Z390 72)⟩,⟨(R u26 Z1309 26),(zp true [35,38,55] [] 0 0 (by decide)),(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨bk45.1.2.2.1.2.2,(zp false [6,29,39] [] 0 0 (by decide)),bk45.1.2.2.1.2.2,bk45.1.2.2.1.2.2⟩,⟨Z3357,(zp false [29,53,57] [] 0 0 (by decide)),Z3357,Z3357⟩⟩,⟨⟨bk45.1.1.1.1.1,(R (zp true [13,26,59] [] 0 0 (by decide)) u78 78),bk45.1.1.1.1.1,bk45.1.1.1.1.1⟩,⟨Z1519,(zp false [17,30] [40] 1 0 (by decide)),Z1519,Z1519⟩,⟨bk49.1.2.2.2.2.2,(R (R (zp false [15,17,27] [] 0 0 (by decide)) u16 16) u92 92),bk49.1.2.2.2.2.2,bk49.1.2.2.2.2.2⟩,(zb 35 5 (by decide))⟩,⟨⟨Z958,(zp true [14,47,55] [] 0 0 (by decide)),Z958,Z958⟩,⟨Z1880,(R (R (zp false [3,15,23] [] 0 0 (by decide)) u16 16) u88 88),Z1880,Z1880⟩,⟨bk113.2.2.1.1.2.1,(R (zp false [17,24,27] [] 0 0 (by decide)) u92 92),bk113.2.2.1.1.2.1,bk113.2.2.1.1.2.1⟩,(zp true [11,26] [32] 0 1 (by decide))⟩⟩,⟨⟨⟨(R u72 Z179 72),(zp true [35,47] [32] 0 1 (by decide)),(R u72 Z179 72),(R u72 Z179 72)⟩,⟨Z1139,(R (zp true [22,35,55] [] 0 0 (by decide)) u87 87),Z1139,Z1139⟩,⟨Z2203,(zp false [5,20,51] [] 0 0 (by decide)),Z2203,Z2203⟩,⟨bk107.2.2.2.1.2.1,(R (zp false [23,29,54] [] 0 0 (by decide)) u88 88),bk107.2.2.2.1.2.1,bk107.2.2.2.1.2.1⟩⟩,⟨⟨(R u26 Z471 26),(R (zp true [11,37,47] [] 0 0 (by decide)) u102 102),(R u26 Z471 26),(R u26 Z471 26)⟩,⟨(R u26 Z1325 26),(zp true [38,41,59] [] 0 0 (by decide)),(R u26 Z1325 26),(R u26 Z1325 26)⟩,⟨(R (R u109 Z2328 109) u125 125),(zp false [9,17,20] [] 0 0 (by decide)),(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩,(zb 13 1 (by decide))⟩,⟨⟨Z696,(R (R (zp true [13,37,47] [] 0 0 (by decide)) u78 78) u102 102),Z696,Z696⟩,⟨(R (R Z1674 u92 92) u128 128),(zp false [20,29] [46] 0 1 (by decide)),(R (R Z1674 u92 92) u128 128),(R (R Z1674 u92 92) u128 128)⟩,⟨bk49.2.1.1.1.2.1,(R (R (zp false [15,23,24] [] 0 0 (by decide)) u16 16) u88 88),bk49.2.1.1.1.2.1,bk49.2.1.1.1.2.1⟩,(zb 41 2 (by decide))⟩,⟨⟨Z993,(R (zp true [19,22,47] [] 0 0 (by decide)) u87 87),Z993,Z993⟩,⟨Z1956,(zp false [3,20,29] [] 0 0 (by decide)),Z1956,Z1956⟩,⟨Z2773,(zp false [17,29,54] [] 0 0 (by decide)),Z2773,Z2773⟩,(R (zp true [13,38] [32] 0 1 (by decide)) u78 78)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.2.2,(R (zp true [19,31] [32] 0 1 (by decide)) u32 32),bk65.1.1.2.2.2.2,bk65.1.1.2.2.2.2⟩,⟨Z1031,(zp true [19,55,59] [] 0 0 (by decide)),Z1031,Z1031⟩,⟨Z2038,(zp false [3,29,51] [] 0 0 (by decide)),Z2038,Z2038⟩,⟨Z2843,(R (zp false [20,23,24] [] 0 0 (by decide)) u88 88),Z2843,Z2843⟩⟩,⟨⟨Z247,(R (R (zp true [11,13,37] [] 0 0 (by decide)) u78 78) u102 102),Z247,Z247⟩,⟨Z1162,(zp true [26,41,55] [] 0 0 (by decide)),Z1162,Z1162⟩,⟨bk107.1.2.1.2.2.2,(R (zp false [5,27,54] [] 0 0 (by decide)) u92 92),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩,⟨(R u126 Z3201 126),(zp false [24,33,39] [] 0 0 (by decide)),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨bk107.1.1.1.1.2.2,(R (zp true [13,19,21] [] 0 0 (by decide)) u78 78),bk107.1.1.1.1.2.2,bk107.1.1.1.1.2.2⟩,⟨Z1404,(R (zp false [5,27] [40] 1 0 (by decide)) u92 92),Z1404,Z1404⟩,⟨(R Z2486 u128 128),(R (zp false [9,23,51] [] 0 0 (by decide)) u88 88),(R Z2486 u128 128),(R Z2486 u128 128)⟩,(zb 20 1 (by decide))⟩,⟨⟨(R u72 Z820 72),(zp true [14,21,41] [] 0 0 (by decide)),(R u72 Z820 72),(R u72 Z820 72)⟩,⟨(R Z1780 u102 102),(R (zp false [23,53] [46] 0 1 (by decide)) u88 88),(R Z1780 u102 102),(R Z1780 u102 102)⟩,⟨Z2653,(R (zp false [15,33,53] [] 0 0 (by decide)) u16 16),Z2653,Z2653⟩,(zb 51 2 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(R (zp true [22,41] [32] 0 1 (by decide)) u87 87),bk65.1.2.1.2.1.1,bk65.1.2.1.2.1.1⟩,⟨Z1095,(R (zp true [21,31,41] [] 0 0 (by decide)) u32 32),Z1095,Z1095⟩,⟨Z2063,(zp false [5,9,24] [] 0 0 (by decide)),Z2063,Z2063⟩,⟨Z2859,(zp false [20,29,39] [] 0 0 (by decide)),Z2859,Z2859⟩⟩,⟨⟨(R u72 Z328 72),(R (zp true [11,19,37] [] 0 0 (by decide)) u102 102),(R u72 Z328 72),(R u72 Z328 72)⟩,⟨(R Z1224 u8 8),(R (zp true [31,38,41] [] 0 0 (by decide)) u32 32),(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨bk107.2.1.2.1.2.1,(R (zp false [6,15,29] [] 0 0 (by decide)) u16 16),bk107.2.1.2.1.2.1,bk107.2.1.2.1.2.1⟩,⟨(R u64 (R u63 Z3270 63) 64),(zp false [29,30,54] [] 0 0 (by decide)),(R u64 (R u63 Z3270 63) 64),(R u64 (R u63 Z3270 63) 64)⟩⟩,⟨⟨Z593,(R (R (R (zp true [13,22,37] [] 0 0 (by decide)) u78 78) u87 87) u102 102),Z593,Z593⟩,⟨(R u93 Z1494 93),(zp false [9,53] [40] 1 0 (by decide)),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨bk113.1.1.2.2.2.1,(zp false [9,29,54] [] 0 0 (by decide)),bk113.1.1.2.2.2.1,bk113.1.1.2.2.2.1⟩,(zb 26 4 (by decide))⟩,⟨⟨Z906,(R (zp true [14,31,41] [] 0 0 (by decide)) u32 32),Z906,Z906⟩,⟨Z1849,(zp false [39,53] [46] 0 1 (by decide)),Z1849,Z1849⟩,⟨Z2674,(zp false [17,20,54] [] 0 0 (by decide)),Z2674,Z2674⟩,(m.conC 0 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(R (zp true [31,38] [32] 0 1 (by decide)) u32 32),bk65.2.1.1.1.2.1,bk65.2.1.1.1.2.1⟩,⟨Z1111,(zp true [21,47,59] [] 0 0 (by decide)),Z1111,Z1111⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(zp false [5,17,30] [] 0 0 (by decide)),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩,⟨(R u26 Z2962 26),(R (zp false [23,24,57] [] 0 0 (by decide)) u88 88),(R u26 Z2962 26),(R u26 Z2962 26)⟩⟩,⟨⟨(R (R u72 Z400 72) u88 88),(zp true [11,26,38] [] 0 0 (by decide)),(R (R u72 Z400 72) u88 88),(R (R u72 Z400 72) u88 88)⟩,⟨(R u26 Z1313 26),(zp true [35,47,55] [] 0 0 (by decide)),(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨bk45.1.2.1.2.2.1,(R (zp false [9,15,17] [] 0 0 (by decide)) u16 16),bk45.1.2.1.2.2.1,bk45.1.2.1.2.2.1⟩,⟨Z3375,(zp false [39,51,53] [] 0 0 (by decide)),Z3375,Z3375⟩⟩,⟨⟨bk45.1.1.1.2.2.2,(R (R (zp true [13,31,41] [] 0 0 (by decide)) u32 32) u78 78),bk45.1.1.1.2.2.2,bk45.1.1.1.2.2.2⟩,⟨(R u126 Z1560 126),(zp false [17,53] [40] 1 0 (by decide)),(R u126 Z1560 126),(R u126 Z1560 126)⟩,⟨bk113.1.2.1.2.2.2,(R (zp false [15,18,20] [] 0 0 (by decide)) u16 16),bk113.1.2.1.2.2.2,bk113.1.2.1.2.2.2⟩,(zb 37 3 (by decide))⟩,⟨⟨Z971,(R (zp true [19,21,31] [] 0 0 (by decide)) u32 32),Z971,Z971⟩,⟨Z1885,(zp false [3,17,20] [] 0 0 (by decide)),Z1885,Z1885⟩,⟨bk113.2.1.2.2.2.1,(zp false [17,24,54] [] 0 0 (by decide)),bk113.2.1.2.2.2.1,bk113.2.1.2.2.2.1⟩,(zp true [11,41] [32] 0 1 (by decide))⟩⟩,⟨⟨⟨Z187,(R (zp true [37,55] [32] 0 1 (by decide)) u102 102),Z187,Z187⟩,⟨(R Z1143 u88 88),(R (zp true [22,41,55] [] 0 0 (by decide)) u87 87),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨bk43.2.1.1.1.1,(R (R (zp false [5,23,27] [] 0 0 (by decide)) u88 88) u92 92),bk43.2.1.1.1.1,bk43.2.1.1.1.1⟩,⟨Z3052,(R (zp false [23,33,53] [] 0 0 (by decide)) u88 88),Z3052,Z3052⟩⟩,⟨⟨Z489,(zp true [11,41,47] [] 0 0 (by decide)),Z489,Z489⟩,⟨(R u26 Z1330 26),(zp true [41,47,59] [] 0 0 (by decide)),(R u26 Z1330 26),(R u26 Z1330 26)⟩,⟨bk45.2.1.2.2.2.2,(zp false [9,17,29] [] 0 0 (by decide)),bk45.2.1.2.2.2.2,bk45.2.1.2.2.2.2⟩,(zb 13 5 (by decide))⟩,⟨⟨(R (R Z747 u16 16) u47 47),(R (zp true [13,38,47] [] 0 0 (by decide)) u78 78),(R (R Z747 u16 16) u47 47),(R (R Z747 u16 16) u47 47)⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(zp false [20,51] [40] 1 0 (by decide)),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,⟨bk113.2.1.2.1.2.1,(R (R (zp false [15,23,39] [] 0 0 (by decide)) u16 16) u88 88),bk113.2.1.2.1.2.1,bk113.2.1.2.1.2.1⟩,(zb 42 0 (by decide))⟩,⟨⟨Z997,(zp true [19,26,55] [] 0 0 (by decide)),Z997,Z997⟩,⟨Z1965,(zp false [3,20,51] [] 0 0 (by decide)),Z1965,Z1965⟩,⟨Z2787,(zp false [17,53,54] [] 0 0 (by decide)),Z2787,Z2787⟩,(R (zp true [13,47] [32] 0 1 (by decide)) u78 78)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) part1 check1)
