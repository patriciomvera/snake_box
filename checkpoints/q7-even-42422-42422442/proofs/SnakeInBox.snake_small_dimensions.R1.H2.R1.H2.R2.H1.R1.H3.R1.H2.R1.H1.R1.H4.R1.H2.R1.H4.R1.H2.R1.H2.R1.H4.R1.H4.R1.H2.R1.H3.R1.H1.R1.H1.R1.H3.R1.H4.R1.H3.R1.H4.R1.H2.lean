import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H4_R1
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
private def s29590 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 3350935) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 26940786647049) (lf 7084360451406527102992) (lf 26940786647049) (lf 26940786647049)) (node (lf 99135754527527676485861384) (lf 9371954912317672259668) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 128108608430249) (lf 936845490254381104) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 900799099506311300) (lf 3342709) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 3288686631) (lf 7600923336363444011038) (lf 3288686631) (lf 3288686631)) (node (lf 14027448521) (lf 14161428530) (lf 14027448521) (lf 14027448521)) (node (lf 1080995317913796814) (lf 7010555472807673069606) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 79724190736521) (lf 1008898686447255592) (lf 79724190736521) (lf 79724190736521)) (node (lf 12416622771) (lf 7084360466799689891884) (lf 12416622771) (lf 12416622771)) (node (lf 6510288969) (lf 101165808320524) (lf 6510288969) (lf 6510288969)) (node (lf 136905641074869) (lf 1098979476094484530) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 1279072873453092876) (lf 1144021520621748288) (lf 1279072873453092876) (lf 1279072873453092876)) (node (lf 17114341567) (lf 8855392017465150701620) (lf 17114341567) (lf 17114341567)) (node (lf 1892581) (lf 134149948997646) (lf 1892581) (lf 1892581)) (lf 14093884496544902529118))) (node (node (node (lf 1089541) (lf 3375433) (lf 1089541) (lf 1089541)) (node (lf 101716168319113) (lf 7822320286348798918672) (lf 101716168319113) (lf 101716168319113)) (node (lf 15772278987) (lf 9372081032898448162936) (lf 15772278987) (lf 15772278987)) (node (lf 1925227) (lf 1071961175657136190) (lf 1925227) (lf 1925227))) (node (node (lf 13624500363) (lf 3539325) (lf 13624500363) (lf 13624500363)) (node (lf 1450033) (lf 8265096195010743402526) (lf 1450033) (lf 1450033)) (node (lf 132506252353737) (lf 720654014831771656) (lf 132506252353737) (lf 132506252353737)) (node (lf 13577312605488510795824) (lf 828759099868315690) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 114909770817673) (lf 1080958479508570156) (lf 114909770817673) (lf 114909770817673)) (node (lf 134702322458773) (lf 7822320301741961707564) (lf 134702322458773) (lf 134702322458773)) (node (lf 680011) (lf 6567806579146423091212) (lf 680011) (lf 680011)) (node (lf 17114800375) (lf 129755123646526) (lf 17114800375) (lf 17114800375))) (node (node (lf 8191210140627843104910) (lf 1080980466318344227) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 12953526433) (lf 8265042170506912530496) (lf 12953526433) (lf 12953526433)) (node (lf 7315726437) (lf 6494019607249497178132) (lf 7315726437) (lf 7315726437)) (lf 3547567))) (node (node (node (lf 13221601413) (lf 3473751) (lf 13221601413) (lf 13221601413)) (node (lf 7181000715) (lf 9372026932528314974224) (lf 7181000715) (lf 7181000715)) (node (lf 1062970472298791108) (lf 14966423564) (lf 1062970472298791108) (lf 1062970472298791108)) (node (lf 13429734148749317144620) (lf 828755800930730020) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 2080514063) (lf 1116999919636250640) (lf 2080514063) (lf 2080514063)) (node (lf 62126769446953) (lf 7084324435803647606824) (lf 62126769446953) (lf 62126769446953)) (node (lf 134704738771093) (lf 6272640657369000624136) (lf 134704738771093) (lf 134704738771093)) (node (lf 1085498367650955440) (lf 8781713122063677227050) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 172051) (lf 1008905279020367907) (lf 172051) (lf 172051)) (node (lf 1564843) (lf 9371900847131911159852) (lf 1564843) (lf 1564843)) (node (lf 8389402717) (lf 104463000387596) (lf 8389402717) (lf 8389402717)) (node (lf 9187586568371679461560) (lf 130857722298476) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 417827) (lf 1117024662070427760) (lf 417827) (lf 417827)) (node (lf 117111478853765) (lf 8855446067257749012544) (lf 117111478853765) (lf 117111478853765)) (node (lf 15906676933) (lf 9003056024455457079316) (lf 15906676933) (lf 15906676933)) (lf 3424537))) (node (node (node (lf 7305658333200028598407) (lf 3309923) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 97318390292621) (lf 7822194193255813709854) (lf 97318390292621) (lf 97318390292621)) (node (lf 8781650092566125297862) (lf 1728672) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 69826572574799) (lf 1044936279626416164) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 927828394321764490) (lf 1008893184392323102) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 8855301943827363070096) (lf 9150449844055423057960) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 1777863) (lf 1098979473275912200) (lf 1777863) (lf 1777863)) (node (lf 68727597867061) (lf 9002866888664269963312) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 18790645768) (lf 954868685058244672) (lf 18790645768) (lf 18790645768)) (node (lf 12953493677) (lf 9150449850652492824628) (lf 12953493677) (lf 12953493677)) (node (lf 1827023) (lf 1062937482520002574) (lf 1827023) (lf 1827023)) (lf 2056427)) (node (node (lf 1368103) (lf 9150296708473952649232) (lf 1368103) (lf 1368103)) (node (lf 8486430125394151096454) (lf 9298239987019668127816) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16577781927) (lf 101166211137574) (lf 16577781927) (lf 16577781927)) (lf 3227941)))) (node (node (node (node (lf 1335429) (lf 3473729) (lf 1335429) (lf 1335429)) (node (lf 97318121824421) (lf 8855247882485865283600) (lf 97318121824421) (lf 97318121824421)) (node (lf 8560262142083443769540) (lf 9298276022413756923988) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 136904835899561) (lf 101167016443954) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 900812294115631236) (lf 3424633) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 4228259879) (lf 9150449838557864919070) (lf 4228259879) (lf 4228259879)) (node (lf 123709085573321) (lf 129757338861676) (lf 123709085573321) (lf 123709085573321)) (node (lf 1974385) (lf 855785095410728998) (lf 1974385) (lf 1974385))) (node (node (lf 88520417992841) (lf 1116999921246863400) (lf 88520417992841) (lf 88520417992841)) (node (lf 12148170901) (lf 8855247897879028072492) (lf 12148170901) (lf 12148170901)) (node (lf 729161) (lf 1062937482385784844) (lf 729161) (lf 729161)) (node (lf 9298276040563618513108) (lf 1071961177267748926) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 156136825323532) (lf 1117002671837872200) (lf 156136825323532) (lf 156136825323532)) (node (lf 1581121) (lf 8855446060660679245876) (lf 1581121) (lf 1581121)) (node (lf 1876131) (lf 801728704534691860) (lf 1876131) (lf 1876131)) (lf 115457101795695841518534718))) (node (node (node (lf 4630585349) (lf 3359055) (lf 4630585349) (lf 4630585349)) (node (lf 128105521225897) (lf 7822347307946563190800) (lf 128105521225897) (lf 128105521225897)) (node (lf 15906463941) (lf 855758701561626632) (lf 15906463941) (lf 15906463941)) (node (lf 16846266603) (lf 13959954512) (lf 16846266603) (lf 16846266603))) (node (node (lf 3020005387) (lf 3441023) (lf 3020005387) (lf 3020005387)) (node (lf 7583703085) (lf 9371900839435329765406) (lf 7583703085) (lf 7583703085)) (node (lf 8855446076609906933904) (lf 81372987424776) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 132507192107217) (lf 96768432144426) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 7674638247921714299016) (lf 1135001672419401772) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 170432221659174) (lf 9298059827641410191404) (lf 170432221659174) (lf 170432221659174)) (node (lf 614427) (lf 9002776796880513089548) (lf 614427) (lf 614427)) (node (lf 1144050661371822310) (lf 129755526299716) (lf 1144050661371822310) (lf 1144050661371822310))) (node (node (lf 123705863954577) (lf 1117009268907638868) (lf 123705863954577) (lf 123705863954577)) (node (lf 581699) (lf 9371846814931498893376) (lf 581699) (lf 581699)) (node (lf 7852630117) (lf 7010555462912068419604) (lf 7852630117) (lf 7852630117)) (lf 3326217))) (node (node (node (lf 1105927) (lf 3539291) (lf 1105927) (lf 1105927)) (node (lf 26941055131685) (lf 6346436652957855711262) (lf 26941055131685) (lf 26941055131685)) (node (lf 1062970471896088716) (lf 14966489108) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 16980484331) (lf 93469494558756) (lf 16980484331) (lf 16980484331))) (node (node (lf 2080497671) (lf 756694358199435294) (lf 2080497671) (lf 2080497671)) (node (lf 106114751766697) (lf 8264916056523206393896) (lf 106114751766697) (lf 106114751766697)) (node (lf 9003002018649834406084) (lf 8560036922513145774088) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16577896691) (lf 134151828045866) (lf 16577896691) (lf 16577896691))) (node (node (lf 5704687637) (lf 1116991674574110772) (lf 5704687637) (lf 5704687637)) (node (lf 1466523) (lf 9371954890327439704108) (lf 1466523) (lf 1466523)) (node (lf 1024093) (lf 129751768203276) (lf 1024093) (lf 1024093)) (lf 8523849851)) (node (node (lf 1466531) (lf 1144050655733727352) (lf 1466531) (lf 1466531)) (node (lf 8412670170696942895236) (lf 9150666030031676768320) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15369543845) (lf 747687708834709540) (lf 15369543845) (lf 15369543845)) (lf 3375389))) (node (node (node (lf 1140924421) (lf 3211625) (lf 1140924421) (lf 1140924421)) (node (lf 11611234445) (lf 9297933719155262193694) (lf 11611234445) (lf 11611234445)) (node (lf 8781650092016033906830) (lf 14161313828) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 69826438291535) (lf 104464611000356) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 9346855575561) (lf 1080971123556745246) (lf 9346855575561) (lf 9346855575561)) (node (lf 7717937171) (lf 8265042157312772997160) (lf 7717937171) (lf 7717937171)) (node (lf 2023635) (lf 114358336749576) (lf 2023635) (lf 2023635)) (node (lf 68727329169461) (lf 8707800048277673082928) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 18791202824) (lf 1008911880586788928) (lf 18791202824) (lf 18791202824)) (node (lf 1564735) (lf 8265042163909842763828) (lf 1564735) (lf 1564735)) (node (lf 12986944728738600517712) (lf 7010555459613533536270) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 1711436586065756268)) (node (node (lf 92370185240710) (lf 6641584550441164013584) (lf 92370185240710) (lf 92370185240710)) (node (lf 57729796874311) (lf 9372081006510169096264) (lf 57729796874311) (lf 57729796874311)) (node (lf 66528037642341) (lf 792727003643379754) (lf 66528037642341) (lf 66528037642341)) (lf 3244331)))) (node (node (node (node (lf 1335431) (lf 3178821) (lf 1335431) (lf 1335431)) (node (lf 97318121824393) (lf 7379562399781945344016) (lf 97318121824393) (lf 97318121824393)) (node (lf 8560262142083443769480) (lf 9298240000213807661152) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 132506789159081) (lf 114361558630480) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 80396297311661228071944203) (lf 3187075) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 7449600049) (lf 8265042151815214858270) (lf 7449600049) (lf 7449600049)) (node (lf 123709085573265) (lf 13959323728) (lf 123709085573265) (lf 123709085573265)) (node (lf 62129856913489) (lf 8781505954281794551846) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 114909770817679) (lf 864785697394393132) (lf 114909770817679) (lf 114909770817679)) (node (lf 12416622757) (lf 7379562415175108132908) (lf 12416622757) (lf 12416622757)) (node (lf 16711885013) (lf 6272631652368769122316) (lf 16711885013) (lf 16711885013)) (node (lf 9298262528114529304756) (lf 1098992670636671056) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 1288081174635470862) (lf 1144024264971190339) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 175926223028272) (lf 9150666023434607001652) (lf 175926223028272) (lf 175926223028272)) (node (lf 1892515) (lf 1098966279941685268) (lf 1892515) (lf 1892515)) (lf 1148553160883421374))) (node (node (node (lf 4630683653) (lf 3539279) (lf 4630683653) (lf 4630683653)) (node (lf 8560118009301034123428) (lf 9150539902853831098384) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 14027366541) (lf 1004392886252634124) (lf 14027366541) (lf 14027366541)) (node (lf 16040943819) (lf 16375873652) (lf 16040943819) (lf 16040943819))) (node (node (lf 95117487743115) (lf 878288798419763216) (lf 95117487743115) (lf 95117487743115)) (node (lf 7583834161) (lf 9371954882630858309662) (lf 7583834161) (lf 7583834161)) (node (lf 1728707) (lf 792721504474628104) (lf 1728707) (lf 1728707)) (node (lf 132507191877809) (lf 1062950678538584106) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1204243) (lf 864790095440904244) (lf 1204243) (lf 1204243)) (node (lf 136902151184553) (lf 8855364991469339918380) (lf 136902151184553) (lf 136902151184553)) (node (lf 2056413) (lf 7010555458514021908492) (lf 2056413) (lf 2056413)) (node (lf 13872496543863466164312) (lf 127557308317776) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 123156108132496) (lf 1144030866671910996) (lf 123156108132496) (lf 123156108132496)) (node (lf 1613893) (lf 9150512907644345892928) (lf 1613893) (lf 1613893)) (node (lf 7852564517) (lf 97866467393556) (lf 7852564517) (lf 7852564517)) (lf 3293453))) (node (node (node (lf 9597689991) (lf 3440993) (lf 9597689991) (lf 9597689991)) (node (lf 59926403964965) (lf 8855193846986918133790) (lf 59926403964965) (lf 59926403964965)) (node (lf 100949364644900102929465414) (lf 122607358967856) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16980517101) (lf 8560081973902582349860) (lf 16980517101) (lf 16980517101))) (node (node (lf 87420906365063) (lf 864777994168983582) (lf 87420906365063) (lf 87420906365063)) (node (lf 106114751733905) (lf 9371720700947792756776) (lf 106114751733905) (lf 106114751733905)) (node (lf 9003002017000365523092) (lf 8707628889501600137224) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 9224480056519836713138) (lf 97868346441776) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 116558232961156) (lf 1135014320561684532) (lf 116558232961156) (lf 116558232961156)) (node (lf 12819259547) (lf 9298276000423524368428) (lf 12819259547) (lf 12819259547)) (node (lf 1810645) (lf 7010429358823966933006) (lf 1810645) (lf 1810645)) (lf 17114833147)) (node (node (lf 88255274378863047984037892) (lf 6198817656675055681552) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 4899528711) (lf 9372062987713613070400) (lf 4899528711) (lf 4899528711)) (node (lf 7047274535) (lf 101166076919844) (lf 7047274535) (lf 7047274535)) (lf 3522845))) (node (node (node (lf 79791760605864921497911300) (lf 3309933) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 130304007577765) (lf 7600869293167915466782) (lf 130304007577765) (lf 130304007577765)) (node (lf 44535523123217) (lf 101166881595440) (lf 44535523123217) (lf 44535523123217)) (node (lf 132507192090831) (lf 9003074047650059616292) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 26939175837705) (lf 1135014319085289502) (lf 26939175837705) (lf 26939175837705)) (node (lf 1089970077883973778) (lf 9298113868637915480104) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 1630359) (lf 720654015100207116) (lf 1630359) (lf 1630359)) (node (lf 136905641320629) (lf 8781695110963702595632) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 221203) (lf 1080969471201927232) (lf 221203) (lf 221203)) (node (lf 4362592287) (lf 9371846808334429126708) (lf 4362592287) (lf 4362592287)) (node (lf 123709890896033) (lf 8781505941087655018510) (lf 123709890896033) (lf 123709890896033)) (lf 1711436585663037532)) (node (node (lf 126455045701766) (lf 7379472327789397770256) (lf 126455045701766) (lf 126455045701766)) (node (lf 44535120437257) (lf 9371900865823608832078) (lf 44535120437257) (lf 44535120437257)) (node (lf 62129453998121) (lf 882798996190953514) (lf 62129453998121) (lf 62129453998121)) (lf 3277107)))) (node (node (node (node (lf 1597579) (lf 3342661) (lf 1597579) (lf 1597579)) (node (lf 128104447402121) (lf 8855301925681393827856) (lf 128104447402121) (lf 128104447402121)) (node (lf 5302214667) (lf 9372081019704308629600) (lf 5302214667) (lf 5302214667)) (node (lf 8855486620552901755048) (lf 1507488) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 13624254603) (lf 3416479) (lf 13624254603) (lf 13624254603)) (node (lf 4228210703) (lf 9371846796239801221150) (lf 4228210703) (lf 4228210703)) (node (lf 14027399313) (lf 16376389748) (lf 14027399313) (lf 14027399313)) (node (lf 62129722695729) (lf 8781713119864653971494) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 97317584773261) (lf 954857689941966892) (lf 97317584773261) (lf 97317584773261)) (node (lf 134702591025317) (lf 8855301941074556616748) (lf 134702591025317) (lf 134702591025317)) (node (lf 1117015867454554312) (lf 7010501415318493364236) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 8523817079) (lf 15839199340) (lf 8523817079) (lf 8523817079))) (node (node (lf 105014166282391) (lf 1117005970372755534) (lf 105014166282391) (lf 105014166282391)) (node (lf 12953575601) (lf 9372062981116543303732) (lf 12953575601) (lf 12953575601)) (node (lf 1990851) (lf 828752501322055700) (lf 1990851) (lf 1990851)) (lf 3293443))) (node (node (node (lf 11074084997) (lf 3490133) (lf 11074084997) (lf 11074084997)) (node (lf 8560118009301034107016) (lf 9298167898639304491024) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 15906611397) (lf 101164465774604) (lf 15906611397) (lf 15906611397)) (node (lf 1941613) (lf 8560036937906308562980) (lf 1941613) (lf 1941613))) (node (node (lf 11611021453) (lf 878307490117713936) (lf 11611021453) (lf 11611021453)) (node (lf 35737416605713) (lf 9298275992726942973982) (lf 35737416605713) (lf 35737416605713)) (node (lf 64327135043605) (lf 10738532360) (lf 64327135043605) (lf 64327135043605)) (node (lf 132506789224625) (lf 107763548586026) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 10403094675) (lf 954862082686615587) (lf 10403094675) (lf 10403094675)) (node (lf 136351858458792) (lf 8265096202707324796972) (lf 136351858458792) (lf 136351858458792)) (node (lf 2056347) (lf 97865930522636) (lf 2056347) (lf 2056347)) (node (lf 136905641238713) (lf 8781713156148537688168) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 123158188531856) (lf 1135030262339436640) (lf 123158188531856) (lf 123158188531856)) (node (lf 11953940565910645915652) (lf 8855392024062220468288) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16443580645) (lf 104463537258516) (lf 16443580645) (lf 16443580645)) (lf 3457297))) (node (node (node (lf 11208351879) (lf 3539297) (lf 11208351879) (lf 11208351879)) (node (lf 59926672416781) (lf 6641602572536254922782) (lf 59926672416781) (lf 59926672416781)) (node (lf 100949364644899552838074382) (lf 104464342835262) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16980484269) (lf 828760198977306660) (lf 16980484269) (lf 16980484269))) (node (node (lf 113810124955783) (lf 900827138461597726) (lf 113810124955783) (lf 113810124955783)) (node (lf 864788446778294416) (lf 9297969753449839362088) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 974919) (lf 8560081958509419560968) (lf 974919) (lf 974919)) (node (lf 68727329415253) (lf 1062950678941237296) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 116560313360516) (lf 927847081589604387) (lf 116560313360516) (lf 116560313360516)) (node (lf 2072769) (lf 7600923348458071916596) (lf 2072769) (lf 2072769)) (node (lf 778319) (lf 765699907113009166) (lf 778319) (lf 778319)) (lf 17114816755)) (node (node (lf 8412526040113757855906) (lf 7379409277394614468624) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 15503794375) (lf 9298113886230101524552) (lf 15503794375) (lf 15503794375)) (node (lf 16577798375) (lf 1098968479770247204) (lf 16577798375) (lf 16577798375)) (lf 3473695))) (node (node (node (lf 110510650499205) (lf 3482023) (lf 110510650499205) (lf 110510650499205)) (node (lf 15906218149) (lf 9150395795362336374814) (lf 15906218149) (lf 15906218149)) (node (lf 62128917192777) (lf 936845485086998576) (lf 62128917192777) (lf 62128917192777)) (node (lf 140203773485263) (lf 828755801064947750) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 10035244958226898321416) (lf 810740302842593320) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 64324987412501) (lf 9298167911833444024360) (lf 64324987412501) (lf 64324987412501)) (node (lf 6510288981) (lf 738678309214519308) (lf 6510288981) (lf 6510288981)) (node (lf 139104933028053) (lf 129754184122416) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 1302683) (lf 1116999922857476160) (lf 1302683) (lf 1302683)) (node (lf 1040447) (lf 9150512901047276126260) (lf 1040447) (lf 1040447)) (node (lf 1013431976714764448) (lf 8781587005880947834894) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 16980549853)) (node (node (lf 57727112241189) (lf 8855211853688846254096) (lf 57727112241189) (lf 57727112241189)) (node (lf 99135164195684672269221896) (lf 9372081009808703979598) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 108807751456828358694338600) (lf 11409817642) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3522869))))) (node (node (node (node (node (lf 1106053) (lf 3375425) (lf 1106053) (lf 1106053)) (node (lf 57727649128485) (lf 7379508356586416799760) (lf 57727649128485) (lf 57727649128485)) (node (lf 114912455614661) (lf 9150666041026793046100) (lf 114912455614661) (lf 114912455614661)) (node (lf 136905372803301) (lf 1044931881311469616) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 7379454313395251101828) (lf 3252619) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 4228259883) (lf 7822284265248361283614) (lf 4228259883) (lf 4228259883)) (node (lf 15101206735) (lf 14966734898) (lf 15101206735) (lf 15101206735)) (node (lf 1144046262788374734) (lf 8560081975002093977638) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 88520417992845) (lf 1008913530189774888) (lf 88520417992845) (lf 88520417992845)) (node (lf 101716973740181) (lf 7379508371979579588652) (lf 101716973740181) (lf 101716973740181)) (node (lf 8120967257) (lf 855771899526365196) (lf 8120967257) (lf 8120967257)) (node (lf 139104664461525) (lf 12349489202) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 156136825372692) (lf 954873085252239432) (lf 156136825372692) (lf 156136825372692)) (node (lf 140200686117023) (lf 9150539922645040398388) (lf 140200686117023) (lf 140200686117023)) (node (lf 1925349) (lf 738678309751390228) (lf 1925349) (lf 1925349)) (lf 14093884496544902398014))) (node (node (node (lf 872488965) (lf 3424585) (lf 872488965) (lf 872488965)) (node (lf 128105521160357) (lf 9150485859658302554128) (lf 128105521160357) (lf 128105521160357)) (node (lf 13893197963) (lf 1004392885984198664) (lf 13893197963) (lf 13893197963)) (node (lf 7449976939) (lf 12751994942) (lf 7449976939) (lf 7449976939))) (node (node (lf 7453250302387237781643) (lf 3359103) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 3288703017) (lf 8855392005370522796062) (lf 3288703017) (lf 3288703017)) (node (lf 123709085524113) (lf 8781289765007005958152) (lf 123709085524113) (lf 123709085524113)) (node (lf 13577312605488242360368) (lf 7010555475006696325162) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 114910844559497) (lf 1116999921515298860) (lf 114910844559497) (lf 114910844559497)) (node (lf 4228276263) (lf 8265042159511796252716) (lf 4228276263) (lf 4228276263)) (node (lf 1007699) (lf 828755799320117260) (lf 1007699) (lf 1007699)) (node (lf 16712130791) (lf 130854635290686) (lf 16712130791) (lf 16712130791))) (node (node (lf 8191210140627843072142) (lf 1080980466318344259) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 12953460897) (lf 8855337980866691924032) (lf 12953460897) (lf 12953460897)) (node (lf 7852597349) (lf 8707628896098669903892) (lf 7852597349) (lf 7852597349)) (lf 3178761))) (node (node (node (lf 11074183301) (lf 3490135) (lf 11074183301) (lf 11074183301)) (node (lf 10994736873683535806474) (lf 9298275985030361579536) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 990906280788394124) (lf 122606285127700) (lf 990906280788394124) (lf 990906280788394124)) (node (lf 13429788191944845590572) (lf 7010528450110397169700) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 43432789811215) (lf 1135014318145765392) (lf 43432789811215) (lf 43432789811215)) (node (lf 62125695639569) (lf 7379472340983537303592) (lf 62125695639569) (lf 62125695639569)) (node (lf 121510330671253) (lf 6494001586253917896712) (lf 121510330671253) (lf 121510330671253)) (node (lf 1085497268139327664) (lf 9003074050948594499626) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 172037) (lf 1008905283517022260) (lf 172037) (lf 172037)) (node (lf 1564827) (lf 8855446056262632734764) (lf 1564827) (lf 1564827)) (node (lf 794717) (lf 107761535320076) (lf 794717) (lf 794717)) (node (lf 1121531562716496056) (lf 134156257230956) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 1351843) (lf 1135039060579942512) (lf 1351843) (lf 1351843)) (node (lf 15369674949) (lf 9150593972437638709312) (lf 15369674949) (lf 15369674949)) (node (lf 15906676901) (lf 129752305074196) (lf 15906676901) (lf 15906676901)) (lf 3473689))) (node (node (node (lf 1122313) (lf 3342691) (lf 1122313) (lf 1122313)) (node (lf 11611234469) (lf 8264916051025648255006) (lf 11611234469) (lf 11611234469)) (node (lf 8191291231262545068174) (lf 1826976) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 8523751535) (lf 1062950678135930916) (lf 8523751535) (lf 8523751535))) (node (node (lf 927828394321764486) (lf 1008895937332641822) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 1466419) (lf 9298023796645367906344) (lf 1466419) (lf 1466419)) (node (lf 2023641) (lf 12349145096) (lf 2023641) (lf 2023641)) (node (lf 66528305913909) (lf 104465416306736) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 153937533632520) (lf 954868679756505152) (lf 153937533632520) (lf 153937533632520)) (node (lf 16980123829) (lf 9298023803242437673012) (lf 16980123829) (lf 16980123829)) (node (lf 2089183) (lf 10738581518) (lf 2089183) (lf 2089183)) (lf 2072701)) (node (node (lf 335911) (lf 9297870661063897497616) (lf 335911) (lf 335911)) (node (lf 1646665) (lf 9372026963314640552008) (lf 1646665) (lf 1646665)) (node (lf 15503777959) (lf 855775199403425830) (lf 15503777959) (lf 15503777959)) (lf 3309861)))) (node (node (node (node (lf 1597573) (lf 3506497) (lf 1597573) (lf 1597573)) (node (lf 101716168335525) (lf 9150395787665754980368) (lf 101716168335525) (lf 101716168335525)) (node (lf 7969930299079227113608) (lf 9372062998708729348180) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 128108474212521) (lf 1098976176351641650) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 1138699) (lf 3449251) (lf 1138699) (lf 1138699)) (node (lf 3288653839) (lf 9298023791147809767454) (lf 3288653839) (lf 3288653839)) (node (lf 132505178595529) (lf 1507411) (lf 132505178595529) (lf 132505178595529)) (node (lf 62129856946281) (lf 1044936279760633894) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 97316511015049) (lf 1134999476013858856) (lf 97316511015049) (lf 97316511015049)) (node (lf 16443154611) (lf 9150395803058917769260) (lf 16443154611) (lf 16443154611)) (node (lf 991321) (lf 1071944681640542220) (lf 991321) (lf 991321)) (node (lf 9298276040563618513076) (lf 12752191550) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 1302559) (lf 1135017070347386952) (lf 1302559) (lf 1302559)) (node (lf 175926223028272) (lf 9150593965840568942644) (lf 175926223028272) (lf 175926223028272)) (node (lf 1925351) (lf 101165808386068) (lf 1925351) (lf 1925351)) (lf 1148555360443678942))) (node (node (node (lf 2483134469) (lf 3440975) (lf 2483134469) (lf 2483134469)) (node (lf 128104984289417) (lf 9298086833846011674640) (lf 128104984289417) (lf 128104984289417)) (node (lf 13624713357) (lf 1044957718224109576) (lf 13624713357) (lf 13624713357)) (node (lf 15906726091) (lf 15570567272) (lf 15906726091) (lf 15906726091))) (node (node (lf 1140957189) (lf 3473791) (lf 1140957189) (lf 1140957189)) (node (lf 4362477609) (lf 8855446048566051340318) (lf 4362477609) (lf 4362477609)) (node (lf 696403) (lf 738678308946083848) (lf 696403) (lf 696403)) (node (lf 132507192107185) (lf 8707664936990316838954) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 7674638256168252850316) (lf 1135014320024813612) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 106115288703145) (lf 9371846803936382615596) (lf 106115288703145) (lf 106115288703145)) (node (lf 1007643) (lf 93467883945996) (lf 1007643) (lf 1007643)) (node (lf 2039929) (lf 130855037943876) (lf 2039929) (lf 2039929))) (node (node (lf 123708011454623) (lf 1135023662652096547) (lf 123708011454623) (lf 123708011454623)) (node (lf 1614019) (lf 7822347334334842257472) (lf 1614019) (lf 1614019)) (node (lf 7315693637) (lf 8707655917696434176020) (lf 7315693637) (lf 7315693637)) (lf 3391755))) (node (node (node (lf 2617319431) (lf 3318163) (lf 2617319431) (lf 2617319431)) (node (lf 26941055131661) (lf 7084306415907579953182) (lf 26941055131661) (lf 26941055131661)) (node (lf 1062970472298741900) (lf 122606553661476) (lf 1062970472298741900) (lf 1062970472298741900)) (node (lf 15906726061) (lf 6567833613938326896676) (lf 15906726061) (lf 15906726061))) (node (node (lf 5301854223) (lf 774708756708950046) (lf 5301854223) (lf 5301854223)) (node (lf 97318390276241) (lf 8855211866882985787432) (lf 97318390276241) (lf 97318390276241)) (node (lf 8117540287063797563540) (lf 6494019600652427411464) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 16846332147) (lf 828760199782613040) (lf 16846332147) (lf 16846332147))) (node (node (lf 5704687637) (lf 1116999922052169780) (lf 5704687637) (lf 5704687637)) (node (lf 2056371) (lf 9150666019036560490540) (lf 2056371) (lf 2056371)) (node (lf 15101305045) (lf 130851279847436) (lf 15101305045) (lf 15101305045)) (lf 8389615723)) (node (node (lf 1351717) (lf 1144050657881211000) (lf 1351717) (lf 1351717)) (node (lf 1630279) (lf 9298239982621621616704) (lf 1630279) (lf 1630279)) (node (lf 1892455) (lf 765702107344224292) (lf 1892455) (lf 1892455)) (lf 3391773))) (node (node (node (lf 2751602697) (lf 3309929) (lf 2751602697) (lf 2751602697)) (node (lf 15906218155) (lf 9371720695450234617886) (lf 15906218155) (lf 15906218155)) (node (lf 1712209) (lf 14966620196) (lf 1712209) (lf 1712209)) (node (lf 7449927759) (lf 107763145932836) (lf 7449927759) (lf 7449927759))) (node (node (lf 26939175854093) (lf 1116982328389730334) (lf 26939175854093) (lf 26939175854093)) (node (lf 11289920812058490978322) (lf 8855364989270316662824) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 1728663) (lf 129751499767816) (lf 1728663) (lf 1728663)) (node (lf 112434676543674628493180980) (lf 8781587024572645507120) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 153937533632520) (lf 1008911876090257472) (lf 153937533632520) (lf 153937533632520)) (node (lf 532543) (lf 8855337974269622157364) (lf 532543) (lf 532543)) (node (lf 12986944728738600517712) (lf 96766553096206) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 1711436586065756252)) (node (node (lf 126455112851618) (lf 7822176171160722800656) (lf 126455112851618) (lf 126455112851618)) (node (lf 44535120453641) (lf 8855392031758801862734) (lf 44535120453641) (lf 44535120453641)) (node (lf 66527500738633) (lf 801734202898137130) (lf 66527500738633) (lf 66527500738633)) (lf 3391789)))) (node (node (node (node (lf 1597575) (lf 3195205) (lf 1597575) (lf 1597575)) (node (lf 128104984289447) (lf 7600923328666862616592) (lf 128104984289447) (lf 128104984289447)) (node (lf 8560262142083443753096) (lf 9372026976508780085344) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 136904835670185) (lf 127555698163816) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 9597722763) (lf 3219847) (lf 9597722763) (lf 9597722763)) (node (lf 4228210727) (lf 8855337962174994251806) (lf 4228210727) (lf 4228210727)) (node (lf 132505178595473) (lf 15839518828) (lf 132505178595473) (lf 132505178595473)) (node (lf 62129856913457) (lf 104464745218086) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 114910844559503) (lf 864785690951942188) (lf 114910844559503) (lf 114910844559503)) (node (lf 12416622741) (lf 7600923344060025405484) (lf 12416622741) (lf 12416622741)) (node (lf 15101272265) (lf 6493992581253686394892) (lf 15101272265) (lf 15101272265)) (node (lf 9298276040562678857908) (lf 13960151120) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 10551960982613777399822) (lf 1144024269602144328) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 175926223028272) (lf 9298239976024551850036) (lf 175926223028272) (lf 175926223028272)) (node (lf 1990891) (lf 10738630676) (lf 1990891) (lf 1990891)) (lf 9408965512754617893054))) (node (node (node (lf 4630814725) (lf 3375445) (lf 4630814725) (lf 4630814725)) (node (lf 8560081976655523119240) (lf 9298113855443775946768) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 15906611409) (lf 950350790235832332) (lf 15906611409) (lf 15906611409)) (node (lf 16040943787) (lf 6272640672762163413028) (lf 16040943787) (lf 16040943787))) (node (node (lf 9731940491) (lf 878294295977984016) (lf 9731940491) (lf 9731940491)) (node (lf 7583703057) (lf 9150666011339979096094) (lf 7583703057) (lf 7583703057)) (node (lf 1990867) (lf 101165808287752) (lf 1990867) (lf 1990867)) (node (lf 132507057856721) (lf 12349423658) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1812111379) (lf 864790088998453300) (lf 1812111379) (lf 1812111379)) (node (lf 105565532881064) (lf 9150512896649229615148) (lf 105565532881064) (lf 105565532881064)) (node (lf 1810587) (lf 8707655913298387664908) (lf 1810587) (lf 1810587)) (node (lf 1693419988264484952) (lf 8781713142954398154832) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 123158188531870) (lf 1080987068958376032) (lf 123158188531870) (lf 123158188531870)) (node (lf 11953868501719538221060) (lf 9298086860234290741312) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 6778560549) (lf 1062950677062189076) (lf 6778560549) (lf 6778560549)) (lf 3326221))) (node (node (node (lf 10134560903) (lf 3473761) (lf 10134560903) (lf 10134560903)) (node (lf 59926403964941) (lf 9150341752166807830558) (lf 59926403964941) (lf 59926403964941)) (node (lf 100948774286038799349235726) (lf 122607493185586) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16175177901) (lf 8707655926492527198244) (lf 16175177901) (lf 16175177901))) (node (node (lf 113809185431687) (lf 864780749256523806) (lf 113809185431687) (lf 113809185431687)) (node (lf 132504104607913) (lf 7084360464600666636328) (lf 132504104607913) (lf 132504104607913)) (node (lf 729159) (lf 828759097586614280) (lf 729159) (lf 729159)) (node (lf 2007157) (lf 855785096081817648) (lf 2007157) (lf 2007157))) (node (node (lf 116560313360530) (lf 1144013272338382900) (lf 116560313360530) (lf 116560313360530)) (node (lf 1126004372394033306) (lf 9372062976718496792620) (lf 1126004372394033306) (lf 1126004372394033306)) (node (lf 16980353237) (lf 7674512145478718750734) (lf 16980353237) (lf 16980353237)) (lf 16980599027)) (node (node (lf 88255274414891845003001860) (lf 6346391609265000529936) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 5302181895) (lf 9372081002112122585152) (lf 5302181895) (lf 5302181895)) (node (lf 7449927751) (lf 855774099891798052) (lf 7449927751) (lf 7449927751)) (lf 3359007))) (node (node (node (lf 92918464454791) (lf 3342701) (lf 92918464454791) (lf 92918464454791)) (node (lf 11879686285) (lf 7822230222052832739358) (lf 11879686285) (lf 11879686285)) (node (lf 62128917192783) (lf 122607895969840) (lf 62128917192783) (lf 62128917192783)) (node (lf 140203907735783) (lf 129753378816036) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 44531361882121) (lf 1144021518340046878) (lf 44531361882121) (lf 44531361882121)) (node (lf 1482805) (lf 9371900844932887904296) (lf 1482805) (lf 1482805)) (node (lf 2023575) (lf 78074720927756) (lf 2023575) (lf 2023575)) (node (lf 139104664576213) (lf 127555160834096) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 221195) (lf 1080971125838446656) (lf 221195) (lf 221195)) (node (lf 8523358271) (lf 7822347327737772490804) (lf 8523358271) (lf 8523358271)) (node (lf 123709622460577) (lf 104463134605326) (lf 123709622460577) (lf 123709622460577)) (lf 16980599029)) (node (node (lf 1384489) (lf 7600833256674315042832) (lf 1384489) (lf 1384489)) (node (lf 57729259970569) (lf 9371954909019137376334) (lf 57729259970569) (lf 57729259970569)) (node (lf 66527500509225) (lf 1044928582776586282) (lf 66527500509225) (lf 66527500509225)) (lf 3309875)))) (node (node (node (node (lf 1335443) (lf 3162439) (lf 1335443) (lf 1335443)) (node (lf 101716705222821) (lf 9150449830861283524624) (lf 101716705222821) (lf 101716705222821)) (node (lf 1695947) (lf 9298276037806919712880) (lf 1695947) (lf 1695947)) (node (lf 9150634525732254580904) (lf 882809991307231294) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 10403045515) (lf 3441021) (lf 10403045515) (lf 10403045515)) (node (lf 7449600043) (lf 7822347315643144585246) (lf 7449600043) (lf 7449600043)) (node (lf 16175079633) (lf 720652915320127496) (lf 16175079633) (lf 16175079633)) (node (lf 62129722499121) (lf 129753513033766) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 114909770817677) (lf 954870334929666092) (lf 114909770817677) (lf 114909770817677)) (node (lf 12148056213) (lf 9150449846254446313516) (lf 12148056213) (lf 12148056213)) (node (lf 761939) (lf 8707601870102859120652) (lf 761939) (lf 761939)) (node (lf 991351) (lf 15973417070) (lf 991351) (lf 991351))) (node (node (lf 105014166282383) (lf 1135020368882270286) (lf 105014166282383) (lf 105014166282383)) (node (lf 12953575585) (lf 9372080995515052818484) (lf 12953575585) (lf 12953575585)) (node (lf 1990819) (lf 8707601874500905631764) (lf 1990819) (lf 1990819)) (lf 3326211))) (node (node (node (lf 13221568645) (lf 3539285) (lf 13221568645) (lf 13221568645)) (node (lf 1400875) (lf 9371954874934276915216) (lf 1400875) (lf 1400875)) (node (lf 14832672909) (lf 950363984375562252) (lf 14832672909) (lf 14832672909)) (node (lf 68727060930667) (lf 91270471270436) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 774698310208405636) (lf 900827137522073616) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 62126769446957) (lf 9372062969021915398174) (lf 62126769446957) (lf 62126769446957)) (node (lf 102762089264516544363790356) (lf 6125057697579801018376) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 1085498367919587536) (lf 114360618450986) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 12013707411) (lf 954862087988478004) (lf 12013707411) (lf 12013707411)) (node (lf 136352328261800) (lf 8855392013067104190508) (lf 136352328261800) (lf 136352328261800)) (node (lf 9224371956932425629850) (lf 1062950676525318156) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 1121531563521933528) (lf 129757942218856) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 303139) (lf 1135030264486920288) (lf 303139) (lf 303139)) (node (lf 14295834821) (lf 9150539929242110165056) (lf 14295834821) (lf 14295834821)) (node (lf 15638241477) (lf 9002893894868871446548) (lf 15638241477) (lf 15638241477)) (lf 3522833))) (node (node (node (lf 13355835527) (lf 3162467) (lf 13355835527) (lf 13355835527)) (node (lf 59926403915789) (lf 7084324430306089467934) (lf 59926403915789) (lf 59926403915789)) (node (lf 114912858267791) (lf 114359947386960) (lf 114912858267791) (lf 114912858267791)) (node (lf 9298240007368016167084) (lf 8707664933691781955620) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 711647915559436422) (lf 927831144039825438) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 1080969475564863656) (lf 9371756729744811786280) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 12618104422856315781190) (lf 96766150443016) (lf 12618104422856315781190) (lf 12618104422856315781190)) (node (lf 68727329415221) (lf 1098979475960266800) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 10671546515) (lf 927847081589628992) (lf 10671546515) (lf 10671546515)) (node (lf 1482925) (lf 7822284277342989189172) (lf 1482925) (lf 1482925)) (node (lf 1040479) (lf 792721504877281294) (lf 1040479) (lf 1040479)) (lf 17114816747)) (node (node (lf 8412490009117514285188) (lf 7600770206279531741200) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 13490512007) (lf 9371900862525073948744) (lf 13490512007) (lf 13490512007)) (node (lf 15638257831) (lf 11007164452) (lf 15638257831) (lf 15638257831)) (lf 3490079))) (node (node (node (lf 110512261111941) (lf 3506545) (lf 110512261111941) (lf 110512261111941)) (node (lf 130303739076749) (lf 9297969747952281223198) (lf 130303739076749) (lf 130303739076749)) (node (lf 53331750363153) (lf 1044957720908464176) (lf 53331750363153) (lf 53331750363153)) (node (lf 140203773452495) (lf 8707628905994274553894) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 10035389090457605750796) (lf 878307491728326696) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 64324987297813) (lf 9371954888128416448552) (lf 64324987297813) (lf 64324987297813)) (node (lf 5973385289) (lf 747685508469276684) (lf 5973385289) (lf 5973385289)) (node (lf 139104933028021) (lf 130853695766576) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 1269907) (lf 1135012670153392192) (lf 1269907) (lf 1269907)) (node (lf 8523341855) (lf 9298086853637220974644) (lf 8523341855) (lf 8523341855)) (node (lf 1013431976714698912) (lf 8781695092272004923406) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 16980484317)) (node (node (lf 26940786663433) (lf 9150359758868735950864) (lf 26940786663433) (lf 26940786663433)) (node (lf 99135754491495030974873608) (lf 8855446078252865290324) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (node (lf 136905372803303) (lf 101166882226224) (lf 136905372803303) (lf 136905372803303)) (lf 3359031))))) (node (node (node (node (node (lf 1138821) (lf 3408193) (lf 1138821) (lf 1138821)) (node (lf 57727112224777) (lf 7822230214356251344912) (lf 57727112224777) (lf 57727112224777)) (node (lf 128106595147913) (lf 9298239993616737894484) (lf 128106595147913) (lf 128106595147913)) (node (lf 132506789388457) (lf 1062946279820984368) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 900812293645844612) (lf 3375481) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 3288686607) (lf 8265006123018195828766) (lf 3288686607) (lf 3288686607)) (node (lf 16174948559) (lf 116011228921918) (lf 16174948559) (lf 16174948559)) (node (lf 1144046262788341966) (lf 9002803832771928522790) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 97316511015053) (lf 1080971124227833896) (lf 97316511015053) (lf 97316511015053)) (node (lf 134702591025331) (lf 7822230229749414133804) (lf 134702591025331) (lf 134702591025331)) (node (lf 794713) (lf 882793497290637324) (lf 794713) (lf 794713)) (node (lf 139104664330421) (lf 129754318340146) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 156136825372684) (lf 1008916280780783688) (lf 156136825372684) (lf 156136825372684)) (node (lf 17114325151) (lf 9298113875234985246772) (lf 17114325151) (lf 17114325151)) (node (lf 1990885) (lf 747685509006147604) (lf 1990885) (lf 1990885)) (lf 14093884496544365527102))) (node (node (node (lf 1409359877) (lf 3457353) (lf 1409359877) (lf 1409359877)) (node (lf 128104447385737) (lf 9298059812248247402512) (lf 128104447385737) (lf 128104447385737)) (node (lf 15906513099) (lf 1004399483054063624) (lf 15906513099) (lf 15906513099)) (node (lf 7315742763) (lf 13154648132) (lf 7315742763) (lf 7315742763))) (node (node (lf 1155085) (lf 3383707) (lf 1155085) (lf 1155085)) (node (lf 4362477613) (lf 9150539910550412492830) (lf 4362477613) (lf 4362477613)) (node (lf 132505178546321) (lf 720657313366704136) (lf 132505178546321) (lf 132505178546321)) (node (lf 13577312604388730732592) (lf 8707655929791062081578) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 114910844690577) (lf 1135001672419213347) (lf 114910844690577) (lf 114910844690577)) (node (lf 170432221659186) (lf 8855337969871575646252) (lf 170432221659186) (lf 170432221659186)) (node (lf 679963) (lf 7010528436916257636364) (lf 679963) (lf 679963)) (node (lf 17114783987) (lf 134153170223166) (lf 17114783987) (lf 17114783987))) (node (node (lf 8191210140077751713934) (lf 1080980471888609364) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 869299194036617376) (lf 9150485886046581620800) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 7047258181) (lf 93468420816916) (lf 7047258181) (lf 7047258181)) (lf 3211529))) (node (node (node (lf 13221666949) (lf 3539287) (lf 13221666949) (lf 13221666949)) (node (lf 1053936882281627786) (lf 9372062961325334003728) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 1062963874826322060) (lf 950363984912433172) (lf 1062963874826322060) (lf 1062963874826322060)) (node (lf 139104396091627) (lf 8707628904894762926116) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 5301739535) (lf 1144003925214478352) (lf 5301739535) (lf 5301739535)) (node (lf 62126769446929) (lf 7600833269868454576168) (lf 62126769446929) (lf 62126769446929)) (node (lf 134705007206549) (lf 828753600028393480) (lf 134705007206549) (lf 134705007206549)) (node (lf 1990771) (lf 129753781469226) (lf 1990771) (lf 1990771))) (node (node (lf 434197) (lf 1008905279020490804) (lf 434197) (lf 434197)) (node (lf 2056383) (lf 9150593961442522431532) (lf 2056383) (lf 2056383)) (node (lf 8389369941) (lf 114358605185036) (lf 8389369941) (lf 8389369941)) (node (lf 1121530463204868280) (lf 134156391448686) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 1368227) (lf 1144046259834699888) (lf 1368227) (lf 1368227)) (node (lf 14295801989) (lf 9298167925027583557696) (lf 14295801989) (lf 14295801989)) (node (lf 16443547845) (lf 130851816718356) (lf 16443547845) (lf 16443547845)) (lf 3490073))) (node (node (node (lf 1140924423) (lf 3506533) (lf 1140924423) (lf 1140924423)) (node (lf 95119232770189) (lf 8855211861385427648542) (lf 95119232770189) (lf 95119232770189)) (node (lf 8781650092566125297806) (lf 1004399484933111844) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 7584211023) (lf 1098979475154960420) (lf 7584211023) (lf 7584211023))) (node (node (lf 927828394254614662) (lf 1008893184392585246) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 3557187603) (lf 9371810772940340330536) (lf 3557187603) (lf 3557187603)) (node (lf 1777815) (lf 104462731952136) (lf 1777815) (lf 1777815)) (node (lf 68727329300565) (lf 107763951239216) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 18791202836) (lf 954870336271843392) (lf 18791202836) (lf 18791202836)) (node (lf 16980025517) (lf 9371810779537410097204) (lf 16980025517) (lf 16980025517)) (node (lf 1826975) (lf 91268994875406) (lf 1826975) (lf 1826975)) (lf 68727732084845)) (node (node (lf 319495) (lf 9371657637358869921808) (lf 319495) (lf 319495)) (node (lf 44535120453701) (lf 9298276015816687157320) (lf 44535120453701) (lf 44535120453701)) (node (lf 1908841) (lf 1062940782262845478) (lf 1908841) (lf 1908841)) (lf 3326245)))) (node (node (node (node (lf 1138823) (lf 3522881) (lf 1138823) (lf 1138823)) (node (lf 92919941079177) (lf 9297969740255699828752) (lf 92919941079177) (lf 92919941079177)) (node (lf 8560226109437932765320) (lf 9372081013107238862932) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 136905372803273) (lf 11946688562) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 1006739467) (lf 3506553) (lf 1006739467) (lf 1006739467)) (node (lf 7449485351) (lf 9371810767442782191646) (lf 7449485351) (lf 7449485351)) (node (lf 114912858284177) (lf 1827000) (lf 114912858284177) (lf 114912858284177)) (node (lf 62129856946257) (lf 1062950678270148646) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 114908697059465) (lf 1144006675268616232) (lf 114908697059465) (lf 114908697059465)) (node (lf 134702322573477) (lf 9297969755648862617644) (lf 134702322573477) (lf 134702322573477)) (node (lf 15101272277) (lf 10738565132) (lf 15101272277) (lf 15101272277)) (node (lf 9298276040563618382004) (lf 1062957276547874884) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 1288081172555055118) (lf 1144024264971190307) (lf 1288081172555055118) (lf 1288081172555055118)) (node (lf 175926223028272) (lf 9298167918430513791028) (lf 175926223028272) (lf 175926223028272)) (node (lf 1990887) (lf 1044923084413141012) (lf 1990887) (lf 1990887)) (lf 1148555360443547838))) (node (node (node (lf 4630618117) (lf 3457359) (lf 4630618117) (lf 4630618117)) (node (lf 128105521160329) (lf 8265096187314162008080) (lf 128105521160329) (lf 128105521160329)) (node (lf 15906463885) (lf 9127485448) (lf 15906463885) (lf 15906463885)) (node (lf 15906726059) (lf 15839002732) (lf 15906726059) (lf 15906726059))) (node (node (lf 3020038157) (lf 3506559) (lf 3020038157) (lf 3020038157)) (node (lf 7583703081) (lf 9150593953745941037086) (lf 7583703081) (lf 7583703081)) (node (lf 942163) (lf 747685508200841224) (lf 942163) (lf 942163)) (node (lf 132507192074449) (lf 97867943788586) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 7674638256168252850312) (lf 1144008874291871788) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 136902151184565) (lf 7822347323339725979692) (lf 136902151184565) (lf 136902151184565)) (node (lf 104576584825608356753915930) (lf 6567833600744187363340) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 13872496543863466164312) (lf 8707908152260916215888) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 123708011454609) (lf 1135023662652096579) (lf 123708011454609) (lf 123708011454609)) (node (lf 1630403) (lf 8265069192104676802624) (lf 1630403) (lf 1630403)) (node (lf 7315693605) (lf 96766955749396) (lf 7315693605) (lf 7315693605)) (lf 3178765))) (node (node (node (lf 4764803079) (lf 3375457) (lf 4764803079) (lf 4764803079)) (node (lf 59926672416811) (lf 7379454321087469649950) (lf 59926672416811) (lf 59926672416811)) (node (lf 1695823) (lf 96767761342512) (lf 1695823) (lf 1695823)) (node (lf 139104396091621) (lf 828759099465662500) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 87420906365067) (lf 878296495940796446) (lf 87420906365067) (lf 87420906365067)) (node (lf 132503030833321) (lf 9150359772062875484200) (lf 132503030833321) (lf 132503030833321)) (node (lf 9003002018649834406036) (lf 828755799051681800) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16443662515) (lf 7010564485504485965872) (lf 16443662515) (lf 16443662515))) (node (node (lf 117110136283269) (lf 1135006070465789987) (lf 117110136283269) (lf 117110136283269)) (node (lf 1400987) (lf 9298239971626505338924) (lf 1400987) (lf 1400987)) (node (lf 1843421) (lf 134149814779916) (lf 1843421) (lf 1843421)) (lf 8523833459)) (node (node (lf 29140078370853) (lf 1144052854756982908) (lf 29140078370853) (lf 29140078370853)) (node (lf 5302198343) (lf 9372026958916594040896) (lf 5302198343) (lf 5302198343)) (node (lf 7449944167) (lf 792723705108496420) (lf 7449944167) (lf 7449944167)) (lf 3440925))) (node (node (node (lf 4899086345) (lf 3342697) (lf 4899086345) (lf 4899086345)) (node (lf 130303739125901) (lf 7084360459103108497438) (lf 130303739125901) (lf 130303739125901)) (node (lf 53331750412361) (lf 14161362986) (lf 53331750412361) (lf 53331750412361)) (node (lf 8523735119) (lf 114360215797796) (lf 8523735119) (lf 8523735119))) (node (node (lf 44531361898509) (lf 1116999920575774750) (lf 44531361898509) (lf 44531361898509)) (node (lf 12148170899) (lf 8265096200508301541416) (lf 12148170899) (lf 12148170899)) (node (lf 2023647) (lf 130851011411976) (lf 2023647) (lf 2023647)) (node (lf 139104933028083) (lf 114361021104176) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1269787) (lf 1008913531800387648) (lf 1269787) (lf 1269787)) (node (lf 4362592287) (lf 9150485879449511854132) (lf 4362592287) (lf 4362592287)) (node (lf 1585320401457348696) (lf 855785093800116238) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 1711436586065690716)) (node (node (lf 1035920284480454790) (lf 6641602564839673528336) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 57729259986953) (lf 9150539936938691559502) (lf 57729259986953) (lf 57729259986953)) (node (lf 66528037642313) (lf 101166479573034) (lf 66528037642313) (lf 66528037642313)) (lf 3326257)))) (node (node (node (node (lf 1204363) (lf 3227973) (lf 1204363) (lf 1204363)) (node (lf 101716168335497) (lf 7822284257551779889168) (lf 101716168335497) (lf 101716168335497)) (node (lf 1663051) (lf 9298276029010826690656) (lf 1663051) (lf 1663051)) (node (lf 9150666052579048063176) (lf 129754721419372) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 10403029131) (lf 3375485) (lf 10403029131) (lf 10403029131)) (node (lf 2886000655) (lf 9150485867354883948574) (lf 2886000655) (lf 2886000655)) (node (lf 15101206729) (lf 15972810835) (lf 15101206729) (lf 15101206729)) (node (lf 62129856716849) (lf 107763280150566) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 88520417976457) (lf 878307491996762156) (lf 88520417976457) (lf 88520417976457)) (node (lf 16443187381) (lf 7822284272944942678060) (lf 16443187381) (lf 16443187381)) (node (lf 16711950553) (lf 6567779557548658819084) (lf 16711950553) (lf 16711950553)) (node (lf 2023543) (lf 15570763880) (lf 2023543) (lf 2023543))) (node (node (lf 88521357615247) (lf 954876383787122766) (lf 88521357615247) (lf 88521357615247)) (node (lf 21475369008) (lf 9372026952319524274228) (lf 21475369008) (lf 21475369008)) (node (lf 1925315) (lf 6272631656766815633428) (lf 1925315) (lf 1925315)) (lf 3162371))) (node (node (node (lf 9463472261) (lf 3391829) (lf 9463472261) (lf 9463472261)) (node (lf 8560118005452542083208) (lf 9371900831738748370960) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 14832771213) (lf 1004393985764278284) (lf 14832771213) (lf 14832771213)) (node (lf 15772246187) (lf 6494001601647080685604) (lf 15772246187) (lf 15772246187))) (node (node (lf 95117487743109) (lf 774708755769425936) (lf 95117487743109) (lf 95117487743109)) (node (lf 35737416605737) (lf 9298239963929923944478) (lf 35737416605737) (lf 35737416605737)) (node (lf 1728659) (lf 855771899257929736) (lf 1728659) (lf 1728659)) (node (lf 132507057856689) (lf 104465013653546) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 3422724115) (lf 878307492533633076) (lf 3422724115) (lf 3422724115)) (node (lf 1116998273120764072) (lf 9298086849239174463532) (lf 1116998273120764072) (lf 1116998273120764072)) (node (lf 2056395) (lf 96766418878476) (lf 2056395) (lf 2056395)) (node (lf 1693419988130267224) (lf 130855843250256) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 1008911880453079184) (lf 1117015863829921888) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 11953940559313576148996) (lf 9371873836529263165504) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 107598678076773038304034852) (lf 1098979474081218580) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (lf 3375377))) (node (node (node (lf 11208302727) (lf 3490145) (lf 11208302727) (lf 11208302727)) (node (lf 26941055082509) (lf 9297915704756752678942) (lf 26941055082509) (lf 26941055082509)) (node (lf 100949364644900102929465358) (lf 12349341779) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16980484325) (lf 9002803831672416895012) (lf 16980484325) (lf 16980484325))) (node (node (lf 113810124972175) (lf 864777994370547742) (lf 113810124972175) (lf 113810124972175)) (node (lf 132503030800529) (lf 7822230227550390878248) (lf 132503030800529) (lf 132503030800529)) (node (lf 974937) (lf 7010555456314998652936) (lf 974937) (lf 974937)) (node (lf 68727597867123) (lf 882806693846089776) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 954862087049461892) (lf 1144021519816441908) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1581237) (lf 9372080991117006307372) (lf 1581237) (lf 1581237)) (node (lf 2072797) (lf 81373390077966) (lf 2072797) (lf 2072797)) (lf 16980599019)) (node (node (lf 99517145063557) (lf 6641539514444890226704) (lf 99517145063557) (lf 99517145063557)) (node (lf 98531217785703672605851654) (lf 9150512912042392404040) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 6912794663) (lf 882795697656070180) (lf 6912794663) (lf 6912794663)) (lf 3408159))) (node (node (node (lf 110512261111943) (lf 3408241) (lf 110512261111943) (lf 110512261111943)) (node (lf 15906250925) (lf 8264952079822667284510) (lf 15906250925) (lf 15906250925)) (node (lf 53331750412305) (lf 855780691794182192) (lf 53331750412305) (lf 53331750412305)) (node (lf 132507192058063) (lf 130852890460196) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 44533509398541) (lf 774711505823563816) (lf 44533509398541) (lf 44533509398541)) (node (lf 29140480991253) (lf 8855446054063609479208) (lf 29140480991253) (lf 29140480991253)) (node (lf 9076798002143725928598) (lf 828743704692031500) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 134706483601589) (lf 8781713125362212110384) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 10671579283) (lf 1116998268757737507) (lf 10671579283) (lf 10671579283)) (node (lf 69823350956063) (lf 8265069185507607035956) (lf 69823350956063) (lf 69823350956063)) (node (lf 1013431976714764496) (lf 8781532962685419290638) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 16980599021)) (node (node (lf 26940786663461) (lf 7822194185559232315408) (lf 26940786663461) (lf 26940786663461)) (node (lf 57729796874249) (lf 9298276019115222040654) (lf 57729796874249) (lf 57729796874249)) (node (lf 108807751488355205487820840) (lf 1062942981286101034) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3326259)))) (node (node (node (node (lf 1597587) (lf 3211591) (lf 1597587) (lf 1597587)) (node (lf 97318121808009) (lf 9298023783451228373008) (lf 97318121808009) (lf 97318121808009)) (node (lf 1925323) (lf 9372063014101892137072) (lf 1925323) (lf 1925323)) (node (lf 9150666052579047833768) (lf 936853186835775550) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 11476787339) (lf 3473789) (lf 11476787339) (lf 11476787339)) (node (lf 7449436175) (lf 9150512888952648220702) (lf 7449436175) (lf 7449436175)) (node (lf 15101206673) (lf 828739306377019400) (lf 15101206673) (lf 15101206673)) (node (lf 62129454063665) (lf 134151559610406) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 114910844559501) (lf 1008900885470511148) (lf 114910844559501) (lf 114910844559501)) (node (lf 16443154597) (lf 9298023798844391161900) (lf 16443154597) (lf 16443154597)) (node (lf 1007709) (lf 90169349013516) (lf 1007709) (lf 1007709)) (node (lf 1040503) (lf 16376070260) (lf 1040503) (lf 1040503))) (node (node (lf 8191075032088930599054) (lf 1144027568137027662) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 106115691389089) (lf 7600959383852160712768) (lf 106115691389089) (lf 106115691389089)) (node (lf 8929278100447367282850) (lf 9002749779680795328532) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3350935))) (node (node (node (lf 10000375941) (lf 3359063) (lf 10000375941) (lf 10000375941)) (node (lf 3020251147) (lf 9150666003643397701648) (lf 3020251147) (lf 3020251147)) (node (lf 15906414733) (lf 1004407179904008204) (lf 15906414733) (lf 15906414733)) (node (lf 68726792478765) (lf 6494019616045590200356) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 1171471) (lf 1008913528579162128) (lf 1171471) (lf 1171471)) (node (lf 62125695672337) (lf 9372080983420424912926) (lf 62125695672337) (lf 62125695672337)) (node (lf 102762974726248130400632852) (lf 6493992579054663139336) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1085498367919587504) (lf 8707908131370195288106) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 12013723795) (lf 954862082686738484) (lf 12013723795) (lf 12013723795)) (node (lf 1116998273120764072) (lf 9150539918246993887276) (lf 1116998273120764072) (lf 1116998273120764072)) (node (lf 1810525) (lf 1098979473544347660) (lf 1810525) (lf 1810525)) (node (lf 1121531563521933496) (lf 130857453863016) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 319523) (lf 1144037461594194016) (lf 319523) (lf 319523)) (node (lf 15369576645) (lf 9298113881832055013440) (lf 15369576645) (lf 15369576645)) (node (lf 15638241445) (lf 8707800032884510294036) (lf 15638241445) (lf 15638241445)) (lf 3375385))) (node (node (node (lf 11208417415) (lf 3195235) (lf 11208417415) (lf 11208417415)) (node (lf 11068532859376786243596) (lf 7379472335485979164702) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 131405666967695) (lf 129757338665068) (lf 131405666967695) (lf 131405666967695)) (node (lf 1957999) (lf 97867541135396) (lf 1957999) (lf 1957999))) (node (node (lf 7600770206283894702214) (lf 927848736225869854) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 1080969475564863632) (lf 7822284270745919422504) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 1777875) (lf 1044936277747367944) (lf 1777875) (lf 1777875)) (node (lf 68727597867109) (lf 12349472816) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 10671546503) (lf 927848738507571264) (lf 10671546503) (lf 10671546503)) (node (lf 2072757) (lf 8265006135112823734324) (lf 2072757) (lf 2072757)) (node (lf 778271) (lf 101165808336910) (lf 778271) (lf 778271)) (lf 2089211)) (node (node (lf 8412526037914533249156) (lf 7822131135164449013776) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 15503843527) (lf 9298167929425630068808) (lf 15503843527) (lf 15503843527)) (node (lf 16040911047) (lf 765703206855852070) (lf 16040911047) (lf 16040911047)) (lf 3522847))) (node (node (node (lf 110512261177481) (lf 3178869) (lf 110512261177481) (lf 110512261177481)) (node (lf 15906218125) (lf 9371756724247253647390) (lf 15906218125) (lf 15906218125)) (node (lf 62127843385361) (lf 14161412144) (lf 62127843385361) (lf 62127843385361)) (node (lf 9372026984762366017742) (lf 93469628776486) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 10035389090457605750792) (lf 900827139132686376) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 1387172460461703188) (lf 9298239969427482083368) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 8120901717) (lf 765699906978791436) (lf 8120901717) (lf 8120901717)) (node (lf 136905641205973) (lf 134152230699056) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 1269899) (lf 1135014321366990912) (lf 1269899) (lf 1269899)) (node (lf 8523341855) (lf 9371873829932193398836) (lf 8523341855) (lf 8523341855)) (node (lf 1013431976446263456) (lf 129751902421006) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 1139548161054703836)) (node (node (lf 57727649128487) (lf 9297933711458680799248) (lf 57727649128487) (lf 57727649128487)) (node (lf 99135754527523827993837576) (lf 9150593983432754987092) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 136904835915977) (lf 855780696961564720) (lf 136904835915977) (lf 136904835915977)) (lf 3424567))))) (node (node (node (node (node (lf 1204357) (lf 3440961) (lf 1204357) (lf 1204357)) (node (lf 57727649128457) (lf 8264952072126085890064) (lf 57727649128457) (lf 57727649128457)) (node (lf 128106595131529) (lf 9372026969911710318676) (lf 128106595131529) (lf 128106595131529)) (node (lf 136904835899593) (lf 11812470832) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 900812294115631238) (lf 3408249) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 7449485355) (lf 8855301933377975222302) (lf 7449485355) (lf 7449485355)) (node (lf 14027448465) (lf 114361557999696) (lf 14027448465) (lf 14027448465)) (node (lf 1144045712696983758) (lf 96768163708966) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 114908697059469) (lf 1116985077504344104) (lf 114908697059469) (lf 114908697059469)) (node (lf 12148170917) (lf 8264952087519248678956) (lf 12148170917) (lf 12148170917)) (node (lf 8120901705) (lf 1044923083876270092) (lf 8120901705) (lf 8120901705)) (node (lf 134705544077493) (lf 134152364916786) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 1279072873453092876) (lf 1080973874818842696) (lf 1279072873453092876) (lf 1279072873453092876)) (node (lf 139650863194270) (lf 9371900851529957670964) (lf 139650863194270) (lf 139650863194270)) (node (lf 1876163) (lf 765699907515662356) (lf 1876163) (lf 1876163)) (lf 14093884494345342271550))) (node (node (node (lf 2483101701) (lf 3539273) (lf 2483101701) (lf 2483101701)) (node (lf 101716705222793) (lf 9371846788543219826704) (lf 101716705222793) (lf 101716705222793)) (node (lf 14027415693) (lf 101164197240840) (lf 14027415693) (lf 14027415693)) (node (lf 16040960235) (lf 1071971071261786192) (lf 16040960235) (lf 16040960235))) (node (node (lf 1140957195) (lf 3408255) (lf 1140957195) (lf 1140957195)) (node (lf 3288702993) (lf 9298113863140357341214) (lf 3288702993) (lf 3288702993)) (node (lf 132506252353681) (lf 7674512142180183867400) (lf 132506252353681) (lf 132506252353681)) (node (lf 132507192107241) (lf 9002803834970951778346) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 6493974569610265067656) (lf 1135001675037114412) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 170432221560870) (lf 9150485875051465343020) (lf 170432221560870) (lf 170432221560870)) (node (lf 1007691) (lf 8707628891700623392780) (lf 1007691) (lf 1007691)) (node (lf 17114783975) (lf 127556503011396) (lf 17114783975) (lf 17114783975))) (node (node (lf 106113677910161) (lf 1117009266760155220) (lf 106113677910161) (lf 106113677910161)) (node (lf 565315) (lf 9298059838636526469184) (lf 565315) (lf 565315)) (node (lf 7047258149) (lf 828759098391920660) (lf 7047258149) (lf 7047258149)) (lf 3293449))) (node (node (node (lf 13221798021) (lf 3391835) (lf 13221798021) (lf 13221798021)) (node (lf 1417261) (lf 9372080975723843518480) (lf 1417261) (lf 1417261)) (node (lf 1062970472298791052) (lf 14161182740) (lf 1062970472298791052) (lf 1062970472298791052)) (node (lf 16175177963) (lf 9002776810074652622884) (lf 16175177963) (lf 16175177963))) (node (node (lf 2080497675) (lf 1144021517400522768) (lf 2080497675) (lf 2080497675)) (node (lf 91882494649641645356941328) (lf 7822194198753371848744) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (node (lf 134704470204565) (lf 7010510420318724866056) (lf 134704470204565) (lf 134704470204565)) (node (lf 7852679219) (lf 130853293113386) (lf 7852679219) (lf 7852679219))) (node (node (lf 696341) (lf 1008913530995081268) (lf 696341) (lf 696341)) (node (lf 1466539) (lf 9298167914032467279916) (lf 1466539) (lf 1466539)) (node (lf 761941) (lf 127552744914956) (lf 761941) (lf 761941)) (lf 2056315)) (node (node (lf 1400995) (lf 1135043458626453624) (lf 1400995) (lf 1400995)) (node (lf 125908377182341) (lf 9371954901322555981888) (lf 125908377182341) (lf 125908377182341)) (node (lf 16443547813) (lf 134150351650836) (lf 16443547813) (lf 16443547813)) (lf 3522841))) (node (node (node (lf 4899020807) (lf 3178857) (lf 4899020807) (lf 4899020807)) (node (lf 130303739125925) (lf 9150359766565317345310) (lf 130303739125925) (lf 130303739125925)) (node (lf 8781650092566125265038) (lf 1044957720103157796) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 7449960527) (lf 12349374500) (lf 7449960527) (lf 7449960527))) (node (node (lf 1187857) (lf 1008913529518686238) (lf 1187857) (lf 1187857)) (node (lf 7717953587) (lf 7822320299542938452008) (lf 7717953587) (lf 7717953587)) (node (lf 1728711) (lf 107761266884616) (lf 1728711) (lf 1728711)) (node (lf 68727329300533) (lf 8560226095687728234544) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 153937533632520) (lf 1008911876090232867) (lf 153937533632520) (lf 153937533632520)) (node (lf 138551351476396) (lf 7822320306140008218676) (lf 138551351476396) (lf 138551351476396)) (node (lf 1843297) (lf 93468018163726) (lf 1843297) (lf 1843297)) (lf 14020088513050675347548)) (node (node (lf 843815) (lf 6346436645261274316816) (lf 843815) (lf 843815)) (node (lf 57729259987013) (lf 9372062992111659581512) (lf 57729259987013) (lf 57729259987013)) (node (lf 66528037642343) (lf 11141382182) (lf 66528037642343) (lf 66528037642343)) (lf 3162411)))) (node (node (node (node (lf 1204359) (lf 3547567) (lf 1204359) (lf 1204359)) (node (lf 101716705222823) (lf 9371756716550672252944) (lf 101716705222823) (lf 101716705222823)) (node (lf 8560262138234951729288) (lf 9150666047623862812768) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 136905372803241) (lf 104465953980478) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 2885787659) (lf 3539321) (lf 2885787659) (lf 2885787659)) (node (lf 4228259855) (lf 7822320294045380313118) (lf 4228259855) (lf 4228259855)) (node (lf 132506252353743) (lf 14161576004) (lf 132506252353743) (lf 132506252353743)) (node (lf 62129856946225) (lf 12349390886) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 97317584773263) (lf 864785690750451747) (lf 97317584773263) (lf 97317584773263)) (node (lf 134702322573461) (lf 9371756731943835041836) (lf 134702322573461) (lf 134702322573461)) (node (lf 14564368585) (lf 6125057699778824273932) (lf 14564368585) (lf 14564368585)) (node (lf 9150688575524852891828) (lf 13154844740) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 1288081174635470874) (lf 1144024267454660680) (lf 1288081174635470874) (lf 1288081174635470874)) (node (lf 21475369022) (lf 9371954894725486215220) (lf 21475369022) (lf 21475369022)) (node (lf 1892547) (lf 1071944682177413140) (lf 1892547) (lf 1892547)) (lf 1148555359906676926))) (node (node (node (lf 2483200005) (lf 3490127) (lf 2483200005) (lf 2483200005)) (node (lf 6789194545579406164104) (lf 8855391997673941401616) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 15906513093) (lf 122606285062156) (lf 15906513093) (lf 15906513093)) (node (lf 16846282987) (lf 15973220462) (lf 16846282987) (lf 16846282987))) (node (node (lf 9887652990688889487364) (lf 3539327) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 4362477585) (lf 9298167906335885885470) (lf 4362477585) (lf 4362477585)) (node (lf 1745107) (lf 765699906710355976) (lf 1745107) (lf 1745107)) (node (lf 132507192074417) (lf 855785095679164458) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 7674638256168252833928) (lf 864790088797028387) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 136901614280873) (lf 8265069181109560524844) (lf 136901614280873) (lf 136901614280873)) (node (lf 1810635) (lf 828759097855049740) (lf 1810635) (lf 1810635)) (node (lf 1693419988264583256) (lf 8781695128555888640080) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 105563922088080) (lf 1135023667417153620) (lf 105563922088080) (lf 105563922088080)) (node (lf 1663171) (lf 8855365002464456196160) (lf 1663171) (lf 1663171)) (node (lf 7852564549) (lf 828760197903564820) (lf 7852564549) (lf 7852564549)) (lf 3244301))) (node (node (node (lf 4764852231) (lf 3408225) (lf 4764852231) (lf 4764852231)) (node (lf 24741897609229) (lf 8264898036627138740254) (lf 24741897609229) (lf 24741897609229)) (node (lf 43435743043599) (lf 96767761440816) (lf 43435743043599) (lf 43435743043599)) (node (lf 16175177957) (lf 7010555471708161441828) (lf 16175177957) (lf 16175177957))) (node (node (lf 113809185431691) (lf 878300893987373086) (lf 113809185431691) (lf 113809185431691)) (node (lf 132503030833297) (lf 9297933724652820332584) (lf 132503030833297) (lf 132503030833297)) (node (lf 9002984002601856041108) (lf 7010528434717234380808) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16577880243) (lf 8707664940288851722288) (lf 16577880243) (lf 16577880243))) (node (node (lf 98966046916740) (lf 1135006070465912884) (lf 98966046916740) (lf 98966046916740)) (node (lf 2056363) (lf 9372026947921477763116) (lf 2056363) (lf 2056363)) (node (lf 16980386013) (lf 720657313769357326) (lf 16980386013) (lf 16980386013)) (lf 8523833451)) (node (node (lf 88253503491431971867082756) (lf 1144052856904466556) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 6912811079) (lf 9298276011418640646208) (lf 6912811079) (lf 6912811079)) (node (lf 7047274567) (lf 801730904363253796) (lf 7047274567) (lf 7047274567)) (lf 3490077))) (node (node (node (lf 4899282953) (lf 3178861) (lf 4899282953) (lf 4899282953)) (node (lf 11879686309) (lf 7379508364282998194206) (lf 11879686309) (lf 11879686309)) (node (lf 62127843434569) (lf 14966669354) (lf 62127843434569) (lf 62127843434569)) (node (lf 140203907735787) (lf 127554355527716) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 26939175854089) (lf 1134996726899245086) (lf 26939175854089) (lf 26939175854089)) (node (lf 16308936883) (lf 8855392010868080934952) (lf 16308936883) (lf 16308936883)) (node (lf 2023623) (lf 134149546344456) (lf 2023623) (lf 2023623)) (node (lf 136905641320661) (lf 8707908134668730171440) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 253979) (lf 1080969471201902627) (lf 253979) (lf 253979)) (node (lf 8523358271) (lf 9298059832039456702516) (lf 8523358271) (lf 8523358271)) (node (lf 1585320401457315920) (lf 12349194254) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 14020088513050675347548)) (node (node (lf 1035920284480454790) (lf 7084324422609508073488) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 57729796874309) (lf 9298113889528636407886) (lf 57729796874309) (lf 57729796874309)) (node (lf 66528037642281) (lf 855777398426681386) (lf 66528037642281) (lf 66528037642281)) (lf 3162419)))) (node (node (node (node (lf 1335435) (lf 3293509) (lf 1335435) (lf 1335435)) (node (lf 128105521160359) (lf 8265006115321614434320) (lf 128105521160359) (lf 128105521160359)) (node (lf 7181295691) (lf 9372063005305799114848) (lf 7181295691) (lf 7181295691)) (node (lf 9150666052579048063144) (lf 134152767930484) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 11476770955) (lf 3391869) (lf 11476770955) (lf 11476770955)) (node (lf 7449436199) (lf 9298059819944828796958) (lf 7449436199) (lf 7449436199)) (node (lf 16174948553) (lf 16376291444) (lf 16174948553) (lf 16174948553)) (node (lf 62129722695761) (lf 114360350015526) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 97316510998665) (lf 927836092177694764) (lf 97316510998665) (lf 97316510998665)) (node (lf 101716973625493) (lf 8265006130714777223212) (lf 101716973625493) (lf 101716973625493)) (node (lf 16711885001) (lf 828752500785184780) (lf 16711885001) (lf 16711885001)) (node (lf 8121147507) (lf 1099008063799459948) (lf 8121147507) (lf 8121147507))) (node (node (lf 88521357582479) (lf 1008919579315667022) (lf 88521357582479) (lf 88521357582479)) (node (lf 12953575609) (lf 9298276004821570879540) (lf 12953575609) (lf 12953575609)) (node (lf 1925283) (lf 6493992585651732906004) (lf 1925283) (lf 1925283)) (lf 3285391))) (node (node (node (lf 10000343173) (lf 3424597) (lf 10000343173) (lf 10000343173)) (node (lf 8560118009301034123400) (lf 9150593946049359642640) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 15906513037) (lf 101164465676300) (lf 15906513037) (lf 15906513037)) (node (lf 9224444023324234301610) (lf 828753601907441700) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 9731940485) (lf 878296495001272336) (lf 9731940485) (lf 9731940485)) (node (lf 26941055115281) (lf 9372026940224896368670) (lf 26941055115281) (lf 26941055115281)) (node (lf 1744981) (lf 936836692550746120) (lf 1744981) (lf 1744981)) (node (lf 132507057660081) (lf 8707746001783609655338) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 10134659219) (lf 927848737702264884) (lf 10134659219) (lf 10134659219)) (node (lf 136352328261812) (lf 9371873825534146887724) (lf 136352328261812) (lf 136352328261812)) (node (lf 1663131) (lf 828760197366693900) (lf 1663131) (lf 1663131)) (node (lf 136905775554793) (lf 134154378182736) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1008911880453079184) (lf 1117015865977405536) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 97926681115941660810297348) (lf 8265096213702441074752) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15906709733) (lf 12349243412) (lf 15906709733) (lf 15906709733)) (lf 3440913))) (node (node (node (lf 13355786375) (lf 3514795) (lf 13355786375) (lf 13355786375)) (node (lf 59926672416805) (lf 9371702681051725103134) (lf 59926672416805) (lf 59926672416805)) (node (lf 100949364644900102929432590) (lf 104464342736958) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 15906676909) (lf 96768029491236) (lf 15906676909) (lf 15906676909))) (node (node (lf 113810124955787) (lf 878307491057238046) (lf 113810124955787) (lf 113810124955787)) (node (lf 132504104607889) (lf 8264952085320225423400) (lf 132504104607889) (lf 132504104607889)) (node (lf 680007) (lf 7674638242969750470664) (lf 680007) (lf 680007)) (node (lf 66528306159669) (lf 1044936280431722544) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 954862087049461892) (lf 900827140743299136) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1581229) (lf 7379562419573154644020) (lf 1581229) (lf 1581229)) (node (lf 794719) (lf 738678309348737038) (lf 794719) (lf 794719)) (lf 2072827)) (node (node (lf 6641602578041397330052) (lf 7084261372214724771856) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 13893181639) (lf 9150539933640156676168) (lf 13893181639) (lf 13893181639)) (node (lf 16040927463) (lf 1062939682751217700) (lf 16040927463) (lf 16040927463)) (lf 3440927))) (node (node (node (lf 92918464454789) (lf 3457393) (lf 92918464454789) (lf 92918464454789)) (node (lf 11611185293) (lf 8855247890182446678046) (lf 11611185293) (lf 11611185293)) (node (lf 62127843434513) (lf 855780692599488560) (lf 62127843434513) (lf 62127843434513)) (node (lf 140203907735759) (lf 134151425392676) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 44533509398537) (lf 878296496611885096) (lf 44533509398537) (lf 44533509398537)) (node (lf 64324987412517) (lf 9150593959243499175976) (lf 64324987412517) (lf 64324987412517)) (node (lf 1777753) (lf 81373255860236) (lf 1777753) (lf 1777753)) (node (lf 139104933028069) (lf 9003074054247129382960) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 10671579275) (lf 1116998271643877440) (lf 10671579275) (lf 10671579275)) (node (lf 516127) (lf 8855364995867386429492) (lf 516127) (lf 516127)) (node (lf 8302034753247350751392) (lf 107761669537806) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 16980549869)) (node (node (lf 22542605918217) (lf 8264916043329066860560) (lf 22542605918217) (lf 22542605918217)) (node (lf 99135754527527676485877828) (lf 9372062995410194464846) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 108807456308923179341512744) (lf 1098971778305130538) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3391797)))) (node (node (node (node (lf 7158066364012550996100) (lf 3342663) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 128104984289445) (lf 9371810759746200797200) (lf 128104984289445) (lf 128104984289445)) (node (lf 1663115) (lf 9372081028500401651824) (lf 1663115) (lf 1663115)) (node (lf 9150666052578913616040) (lf 1044939577892864062) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 13624270987) (lf 3506557) (lf 13624270987) (lf 13624270987)) (node (lf 7449403407) (lf 9298086841542593069086) (lf 7449403407) (lf 7449403407)) (node (lf 16174948497) (lf 76974940848136) (lf 16174948497) (lf 16174948497)) (node (lf 13577312605488510992432) (lf 6567833617236861780010) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 97317584773257) (lf 1008913530458210348) (lf 97317584773257) (lf 97317584773257)) (node (lf 16443154581) (lf 9371810775139363586092) (lf 16443154581) (lf 16443154581)) (node (lf 761883) (lf 6494019602851450667020) (lf 761883) (lf 761883)) (node (lf 16712130803) (lf 127556100358206) (lf 16712130803) (lf 16712130803))) (node (node (lf 8191210140627843104918) (lf 1008922877850550356) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 12953526449) (lf 7822320312737077985344) (lf 12953526449) (lf 12953526449)) (node (lf 1876069) (lf 90169885884436) (lf 1876069) (lf 1876069)) (lf 3514795))) (node (node (node (lf 11074117765) (lf 3424599) (lf 11074117765) (lf 11074117765)) (node (lf 7181017131) (lf 9298239956233342550032) (lf 7181017131) (lf 7181017131)) (node (lf 15906611341) (lf 14161117196) (lf 15906611341) (lf 15906611341)) (node (lf 68727060930605) (lf 6567806592340562624548) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 43431850270731) (lf 1080971122617221136) (lf 43431850270731) (lf 43431850270731)) (node (lf 35737416572945) (lf 6641602578033813061672) (lf 35737416572945) (lf 35737416572945)) (node (lf 134704738771141) (lf 8560027915313891016712) (lf 134704738771141) (lf 134704738771141)) (node (lf 1085498367919390896) (lf 127554758180906) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 1220629) (lf 954870335466537012) (lf 1220629) (lf 1220629)) (node (lf 1564851) (lf 9298113870836938735660) (lf 1564851) (lf 1564851)) (node (lf 6510321749) (lf 12349177868) (lf 6510321749) (lf 6510321749)) (node (lf 1121531563521802424) (lf 134155988795496) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 352291) (lf 1144037463741677664) (lf 352291) (lf 352291)) (node (lf 13490495621) (lf 9371900858127027437632) (lf 13490495621) (lf 13490495621)) (node (lf 16443613413) (lf 114359142055956) (lf 16443613413) (lf 16443613413)) (lf 3408153))) (node (node (node (lf 13356032135) (lf 3260771) (lf 13356032135) (lf 13356032135)) (node (lf 11879686315) (lf 7600833264370896437278) (lf 11879686315) (lf 11879686315)) (node (lf 113813078204559) (lf 1310803) (lf 113813078204559) (lf 113813078204559)) (node (lf 69826572574827) (lf 855785095276511268) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 927820697673220230) (lf 954870333990141982) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 1080969475564830864) (lf 8265006128515753967656) (lf 1080969475564830864) (lf 1080969475564830864)) (node (lf 1827033) (lf 1062950676256882696) (lf 1827033) (lf 1827033)) (node (lf 68727597867093) (lf 7674701315354766327856) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 86871553228934) (lf 954868679756480547) (lf 86871553228934) (lf 86871553228934)) (node (lf 2072749) (lf 8855301945472603127860) (lf 2072749) (lf 2072749)) (node (lf 1843423) (lf 855771899660582926) (lf 1843423) (lf 1843423)) (lf 2056435)) (node (node (lf 8412526040113556504708) (lf 8855148803294062952464) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 13893165191) (lf 9371954905720602493000) (lf 13893165191) (lf 13893165191)) (node (lf 16040911015) (lf 792724804620124198) (lf 16040911015) (lf 16040911015)) (lf 3178789))) (node (node (node (lf 756683911430455428) (lf 3195253) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 8707655931444491223180) (lf 7379562407478526738462) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 62128917192721) (lf 14966718512) (lf 62128917192721) (lf 62128917192721)) (node (lf 1144046262788374758) (lf 828759099599880230) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 10035389090457605734408) (lf 954870334661230632) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 1387172460461588500) (lf 9372080988917983051816) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 729173) (lf 792721504743063564) (lf 729173) (lf 729173)) (node (lf 136905641205941) (lf 1062950679075455026) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 156132396138508) (lf 1144019869408149568) (lf 156132396138508) (lf 156132396138508)) (node (lf 12953575583) (lf 8265096207105371308084) (lf 12953575583) (lf 12953575583)) (node (lf 106994141370981130044981282) (lf 130851414065166) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 2089087)) (node (node (lf 57727112241161) (lf 9371720687753653223440) (lf 57727112241161) (lf 57727112241161)) (node (lf 99135754527527676485877768) (lf 9298167936022699835476) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 136904835915945) (lf 882802294725836848) (lf 136904835915945) (lf 136904835915945)) (lf 3506487))))))
set_option maxRecDepth 524288 in
private def p29590 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x213414588a51052115a1a8c8f711ea13ec390904b0e763fd4524905b158e415c1b484af02de15742b1875d0f1619742eb8f4f0fa61f644528879100620b41c582b11596183433786770c062b0c2ce8ac50da20f34065845906a2105482ec5510a75416e0a385471f993fd627d872120961cec47a88f71fea2b1c1c29056a0b31414818856ca0af12bc2b1878d0f2214c43ad87590bae13242dd859ca0ab1f2c44c87bf02c9414e3748acea0971c842888515158e412c56450518306413e7ee87be9fef05bc7fb504d9ec20592825c53f1e9a213c44c87cb0ac6051c0c1816f14921d74825408986d20e3a043c08700060222825c3850f1941261578390a08f15740608190a083126c2ba46f78e42158c37686f70ea24102822c1471fd712ac7f550439fe22b02820c78b207f19bc339859ca07b156c2b6903b909a22943e9818ea073157c808503782ee03340ce503589fe3fee2558ffaa0673fe425e5031871e40be42a902d90ae202a815c5170c1a1d0a814c55f0a2a401a813c84d204b22944515023914a228c80b502181d2060280fc749203b156c38e836f0f05406e1bc8e22a02f156c38e837b0f0540561be818e9fd304fc7e144fb8da613ec56387010df2405480b8fe91591406619987429fd32b3c55f83670a9206ac7f88a4915a205bc0a2874903063fa43e7501789f62b1c37c8acf0e021b4c2ab854106ce3fc456887490ed6225c44c884f2025405663184fb158e1be456787010da60d9c2a48ff115a21d248088ac90ed6225c44c884f0ab6404e282856ca02314442a58578a01f1e0c806c8a3114a200c1c7500b8cc61e127ffc71d1ffd40262af8feca00b0f5c20850039132225a7fec89b106e12f227dc4ab0da6151c7fa8ad11ffa40148018ac9028e13ec52481ab1fda2b3c3a484ff097a20e47f4c857113e1daa27dc1470a2a151c255816f1fd212f427d8f631585401e2a68578a0073ff42a384ab0da613e480390030979401e27c8ff515a2151c41a8899109e156c2b650058a8e12ac36985650abe2924564816f09f240147f54837911620da802cffd2007052c800c355157d3ff65608ff515a20dbc2a386d30e3a3ffc7fe8ace9fff156c3a48fcf0f06225c44c88a69ffb151c25586d30df62afc0a584ff1ff712f40b28ff9906a22643df4ff783061f2c44c87d5031d3fd62a385630e421d747f88ac10f1a0e1452481471f993fce3e988a5109a15b27f8c75d0e423fbe2b183810f193fb628a8fda9fd712f47f4c83711161f340c14fe78bae1e2a7f2c76b0ada37fe6ff88969fc71b4c3b54fe18dda1bdc2ce4fdf90ae1f6a7eec8990f953f6e2a785789fb3215442b888c9faf0db47eacf55071e1f4c7e9c8a510053f462b187210f193f3e3a4876a9f9b05bc7aa81831f971f4c45287c89f1f157c7c74fc98e423f1e3808fc58a221cfa0e8c03303a13f0e2a883bb09953f0628581688bc7025c7c845e18bc6178427a405f838a178c02f4fbf911a3ef642b87c48fbf1fbc3ef4fbb8b8a131c3894fb98b6e185a7dbc5b90c2d3ed608280ba9f67171438542138bb6084c7ca4a9389c2138c5494fb18bae19fa7d7c54b09993eb628b86130e810ee61d383b8902f212c40b4fab885a10fc29d4fa98eee0d9a7d3c13b1f4b00f40a74881887614ea3cec50f09e907be02284c702ad017e02f81ee8e8b1e74440473d8e7a138c3a24fa382fa05ec00f4fa18b2619fa3cac79500013e7e2e1865a9f3b0e9c2d784b907713e6e0e180430636077a7ccc50f099910e621c84290a751fbe44887ee8f431e843e34f97838600fc13b81d69f2b01640f648738f3a21ca441c1c3008e17240ee46438b520e9c01683b90dd2190a437c86f0c81218e2bf879d10c521c6314862b0a751fc60e185c70d9a077c00382f08fcf1b3438547ad8c5a09123cbc7970fe1112e3d688910fcd1116225852f08891ec6438884b0f61205644188149f27070c02385c903b51f8644187e09f2318cc1224f8f8a9614342bb4f8d914a1f4a071c5c10ef90386070800d01c5333e5058a310dd2290a663ccc71e7d332e505806d16d9331e7a1868b1e8933066638cc119960a246674cc79f1a331c1418cc29f1b0a4c1408cd49f170e4c7c4c8891116201a549c55f0ae61e2c29a84608c3f187c5268a950bde2a4a7c3c87910493e162af8513094615da529ca6f14f217b453b461f8c3e294c2f68a508c3f17c42f98ab28c3b187c2c0861c9f070acc1538b189f03157c257850d09e932fe0fe81f5197d3dfe2af85150af13df62af84830836118a7b4c5611ed13dee04b826101753de631986809eef1d843af859c8c633d640d2841382ee007a206c41309c21032317c6310c5e14ea7bac84f1ee7226441a40a382ee028a7b8c181106e222c3e64f6f8f9637fe44c884e9bab375410d8dfe9edb33e410d8cfe905f1c8c38f87550b391e7e3cf882e9ed715841eb841b0902118a7b4c3d708cd3d9e3ae878e9ecb152c2a78aa69ec7157c24a854d0ae91a1620d84408d071a142c586829ec31f4c45287bc9ebf1e0c7aec7db10ae22b27adc6350a753d660ad817503493d5e2dc86149eab15740b78f4e9ea705e40cf4f518a161cba7a7c36d031d3d362ab84f90a7e15b27a5c55708fe14142b740998a0a15a204ac095013214ea2cbc5970b06010c0ef4f4982760bc27a3c1bb03a1) (q (ReplayFast.packedGroup 6 0x2154428889910ae222c3e5880b0f8206241ca816b014a0a8416082bf00c601bc53289d3025e129452e50d586ba1d5c87490d321ae2c1c86a8fd120e22c3a86ac35106d20e1486a8b0ea1af43a4873875706a2435c7e88b4906de435286bc369070a2d2486ac71d03c6435c86a5103a05e200a880c52b0a3a060a87fc16521fb41fc40344cd895e133287dc4ab09fa052c37185470979415e2579056a1f312bc7e150f7808202ea87ac85921e720341ca50d3a1d20d741a890f316162c1c281871b0aae150c809885510a2215c445880b111a1f048698394a1e7439c5a2850b028a05943e0888b100e4352878c36f071d21de43c8876a1d343a458b50ef8aaa19443be50ed8e4617ec39d50eb89ea1cec30683e0a1d30d7458090e78aae051484250e58aaa1df2871c5ef0e652b262ab8ac89f3305940b4813f028a051c0378b01162a2c4425785530e0a3e62870c5550a75437e0a29034a1bb12bc37c855320ad133637c84cca1b7200c1c950d989fe42c286bc803114a1fec19450d585560e52869c733040e05a2868c1e306513da62458f6895932b2485150cf828e060a85ec72f112f42f444b50cd8a92051482a8abe9ebf156c7af50cb828a1b8485fc50b217d432628585490956051c36f84bd218342ac397500f8ab6403a3edc55706fa03048608191114a1f6c42688570ada22b428e8782a16f12ac0a390b68deb1bd4383859c9fcb1b847f250c78bda0ffa862c41b0a75430e379859ca13f155c2a08749213d43063e988a3031e14ac3c150ad8a8a42b285fc1651f7e1cba85ec899110d42b63a48719095613f436f90aca177151c0a390349ebf3d7c0c750778ac641da85cc4ab216f1b7c25e50b5a05a063a859c45d01c10e467e98390a15f157c84b50ad897a20d441c889910ae221c453889f0e5a1e043458766a1573dcc4434fe58aae140c2a08fe4a05f22943fd501782ba024c00f5001a04a2212567c3cd107b229441e84da959b1c94393859c959340bc1c94ac78a56405a561c55f09422b062898574901b203c4064a49915620b643c882c93cf194424f844686a30d4456690011582279c52490ad15920d645618acf0a1a152456390a5828e3ebe36f903495870d4456690ad159205bc2ae871b06b22b3c7d7888b0fae42a24f3c351159a069c0d589e71592155c28185430ada2144842888b027e051c3e08ac702d212bc0368ac30a1e3f0a83bc7510f192b46036816895832b045688fd714912b461a8900115a22b240d4833b20ed3ebe1a88acd0a1622243e0872f02ca1b4c36f8faf095e2b1a83bc9e720ee2b02837c36b071d2b46560836b06a22b34560906f15a20e1419d8f0aa0030d445669001149242bc8598ac121562b242868ac7028e151c81a86df214942ae27b816f0aba42aa859c4f70aba0d445668f550fa622943de884d21462b242868ac72163051c0b250afa15a401c564507b8aba0dec83d50ad82de15741a88acd0a0642ae2a1856d109a22943e990a986ee063a853c67707ae106c23050a38a06150c2b650078abe401a800d00109ca4234851509f8f06409c2b65097894e15ea800c565212e2b448518383213e155c84281452001425e2b290a3214e2b247ed8acf0e9242a445288a3212d42a63de888506a22b3438d908d09d6142c7a881650da63eba853c55b06a22b3428185430ada213445288a306f2156c1a88acd0e361e0c3a490a586b22b3a851c35121430cec70c506f86de156c38d85030a8615b44268855114a215c3fd88a310161e1c8378392a13f2b242bc85310a661e34279819ea13b15941c28f52a137141c839c5ed0e65402e2ad837d201515a628084790ad1419e259853a89f7124c233435186a22b442ad907320ce13ec56481ab149205bc1bd818f0fb6215c456909b159e1d2480b509b86b241ca7d7c13f028e3ebc56350538c06424c2ce4abf828a060a27dc35115a2156c27d8a49211605bc1a88ad10ab6426a27dc4fb157e150c839835115a2156c809884d10a2229444588a30f82427439f871506b22b3c3a49052a13b419c83981a713ce14142888517158e2b0c0a39098a137213445287d3202942660368162a12f156c38e9052a12b139484650938c8a1d543be50918b7a0762846c565211941ee3a4907b031d423e27684f3211b0dfc7a944cd8aa61332845c543202542262578faea07740ec80947dd901e1f72843c54d093a15da839cac120ce41cc5648fd7149206a44f38ac1157e41de16c82af1db9419e55f8e18a0a70de43c14abfa0ee0e8455f501191161ff255fd07720ce0cb455f835115a2156c27d8e3118c6421456490111fda414c56350858a861414809908382ca4206428907f91161f0283ec7230e3e167283dcf5d202d41de5609077066541e63a4900ca0ef0d44568900d0e920d74567507589b61ef4452883ca0e72b041a88ad120e30dbc82c500d86de403480e4fd39fa6228a82cc55b0a864162837c28d065141b633b8460a0d7158c1c1819f0a721e32834c75b0eb21672821c4b30eb21b421a8c3512085419e1968145157d40b63ed902d072141962b1875d070a1e4a830c4af20c1418e1e584f4a0c31544266505f895e133282bc3bb0991412e243841b08853fd62db865a9d2f0b6c6fd4acb85620e52562c4af099123de42b885491eb0f34280846d0ab215042b68e971dda) (ReplayFast.packedGroup 6 0x159481b5013882a0294223485587fa215480985171ec5132637484c8a10b157c2a684950aed404e58a8ffd962e3fae0a38fe98aae421242acb1507fa187458e854906a22c4442a8515162e051c03787c18aae1f0242acb1510aa1ff466dc54d1632157c1a88575093a27bc17082c319b53f0e3748fea899312ac2a484c8907320e444f485596222c5c1a8806f028e155c30e8b1d0a921f06809885111161f040b044c98ed6052c7fe43fd8c3a2c742a4835116360ff42648b150a1a143c58b8b11106b155c809885111161f0489a44c9a16e20d444c884f09922c442898b170f8b155c84544c980de44ea1fecb1b06a2187458e8fc310aa2c642f783fd09922c542a590ff09922c54257850b0e6a223442b87c51fd20592412c4951f1d132628586df216e42ac39a43fd96360d4442a8b190bde187458e8fc3162201bc89d8b150a9612bc037850b114613640b487c30f8a21e442b8825111a0ff439a83b10da6132289dc50b028e42dc820c83511321efc0b348559f862c6c30e8b1d0a922154561854b214a2c5242acb1b0e363f0c42a83510ac6187458e8b110be644ec58a854b208144ee28586df216e1cc685587309f873f0c58b51398aae04fc8425137819a034400f4fc38c3a2c7458d85572116213c44c8835216e2c54428888b0f82421409f84af06a22c6c89a8fc3162142de2858549216d44d6285806f02d1447685488848ffb15343fe4feb8a923faa2b6c5570ad942860b7906c914b1c6c39748559636187458e8351163e156c38c850b21922c5442a850d0a1e2c5c588911d2115215658d8b1f10aa1c6430e8b1d06a2432458a854b0a1622944f7806b11462c44850872f21ff1b4c82b50a1895e223442b87c51fd20582452c61d163a1c6480387490352296c0b7837d1ebd228e285806f0be605a47df873290ab0d4458d861d163a2c7c3a4855b0e322c5c845884d114a228c3c0865d0a16215442b888d0e6617bc58c90ff0be62c442f2909f06d242840dc81b3094a047c087856502f2104427881a4a26715342418440a26305bc83d50bd8e321d242a486e1217a1daa897c8870e5944b61bc909ea2570c4c199418f8aba063a848c1c321211d5609f905e8ea71d543a9859ca253121c22048239116208a322c64d0c89449e3e0888b100e0e3a3e3c7c707f2203c41347d1901e1f4284bc54f212d1916322859ca24b153c56151238e662214890c8a50ab6228c3c1511f8abe3f6a88ec5f322373f64399503da07a13547af50978abe06a484b511381aa2c4a0bbc46b0aca244448a846d1626194406a841b033a118c223817502ee0f7c882c0b7003d12ee25584baa1ff17942f986c1092e2c4286ec1450f9743fc1ca461d86a21f2c30e82ab221d42c60a285470dc640d27f6c55f0af215d47ccc4a7035d1ff62af90408fa71f5c44587fd21a11f2e3e9854f0abe18740c583510f962c6c7f68515035e15d425184a716222c6428485f12162187c7cc47cb82de062c2858f990f7e1f0c44c88790f96209428591050a9e42c42868b1521a7151c86750b18abe15e42ba81af08d6128c2488b11162601bc7a7c3cd07fd1f4e30e90d322263d3c7aa87d3114a1ef485884f70a1213fc59190dd167142c685881651672446609f84cd8a2213327a7c5051e9d445e1b6910a9e9f18747a791129fd7052c7f54f4f8a8605bc7a74ff38e421cfa7a7c55d1fe63d3a889d0d30c3a05bc2ae8757162e150c809884d114a1f4c88951158296060a889c55d202a063c58f83691fa1444623c847316223dac589510f86e2443a3ccc00110961e62887c16f216b157485a510d909a22943e98f54a217150c0b7903b8aba40ea7c8c1c71f2144260358168a20f04fc0c150158aba4052853c46b08ea429c58950d78e361cca560c54302de157456090d5909a42a645287d320db15748544ac18a0615b2315c3d720d918761a890d50abe153c315861d1fda14541ae857514b206bc23584a70922128c5328a5f14ba05141e6806f0a1217c40b083ff0c3f3e1c3e1461da1aa18ac52d854f0abe0d4430e81af13a615e42bd82bf00d6144c24d808705c232c230ed0d50c56299c2a78a5b06a2187c86b8a65058217bc30e835d067920e642b88388c3b157c76e8f15024a2b0430e50d78a16153c2af8ac3094e29742ba806f0a1a29842558547028e05843df8899106a12f4371903386ba296230fc55f0af63e14253861f0c3a38aa3ddc80f0f75336e1a8808700d6336a418c161105341fc3db47fb914a20a2315c55f0ff63fb41ae8333035220c43154e97806e01fa418c83106a11fee1a8862b06761fec0d4883185560b6476e47fb8a9e157c1a887fb0af6129c15582d91bf51fee1a882ab1d2d1eb60e387ac8c57157c3fd8b1b1fda0d440d489ef00d6153c28a8911122a05e43ab816b0efa0d74199873f0e7a13a4391871f0b6e14ec315859c82d71b4c37d86f916022c540a284ab0a8e13fc819816a8ff705e42a7855f0eae0d4428587fb21ae2c7c3c6878f09c613cc274865d0aea069429d846b08ba02f420a8f9916261f1c2ac8455101e20c286bd1050a161c6486b8732a20b153c2f785f316322b0c58850e986f2434286bc88d10ae1f147cc47fb8a160da41c28b1f0e32078c19487fb114a1ef47cc50d586a20d7486a8a5b14c629642ab8543036614140a29013109e))) (q (q (ReplayFast.packedGroup 6 0x51465f905e957f15ac44cc85120fe058a412cb15104a1274448c3fd162d2226212853a904b209458b851510ab15342ba4825962a0ff62a3856b0587214483f90d8855b184c206405787fa2154288805713de0ab4161846b1f1e2c5c23d847f08ea2c441dd8b1916261834303c3d708110b0e1a8805713de01ac30e8b1d0a9221541fe86070586209458885090aa2126c2428b17162615ac1e68851104641fc1fc83b1112120964f7806b0942428a161c2ad06a2015c4f7806b0c3a2c742a4885507fa2c6417082c31962021c4128ff71131181e156835100ae27bc035861d163a152442a83fd1f1e32dc58b8087157e15aa156c05703720ab424d908b10aa0ff42888cda855b21541fe85111111015e30e8b1d0a920d443038b1100de015c23590af05593e0e2a58578855b18741a883fd10aa2c742a48607162201bc02b85091f05015e15683510c0e2c44037861d163a152442a83fd0a223e3c58b904508da2c4c2a8841b00ae110c44884cb014a1efc09f8fdd0311015e15688551f1e2c5c3038b11208a11b4589841b06a201bc1e28cb9010a014402b8462a1d304fc8305045855a21547c78b1706a2181c588806f0c3a2c742a48098855b181c588835100de187458e8549055a11ac82290af894e428e04c8b16a08b0ab43038b110a120d44037861d163a152442a83fd1f072c642f88f83076211ac2a8849d11223fde58b907f10a215aa7c1c46b0802208c42883051117127458b42ad8c0e2c4442a83fd0a22187458e82ad1116222458b81b308da2c4c06a841b08ca197433b8b1f0e921f1466bc84d204a21fa445c2ad0c0e2c44284835100de187458e854910aa0ff4288888b0212047c4448b170ad62144411907f19ae17941ff840107960f341d88b13112214bc2314cd79622142403786c319ae1544448c5111122132a66bcb1107620fe41e583cd0852118c5894cbf8e022c02445c06f19d10ab61a88607162201bc42a8b19055a042408a888b08de11e45898b171efa154420d80572286110a445c60706a22c440378b190be2142430e8b1d0a9221541fe851111122c5c2b58851104641fc20083b106ce058c380888a855b2c4458c885507fa1444156847910f3222458b486d87862b12156cb19055a0d42303c4990c0e21541fe8f8f162e21e4306886d00c61f1455fc85120fe226628890f9112304fc0b0487990aa3e3c58b861d07fa2c644488e2916324444080887891233e3c58b85111c5211cc58983bb07ae102a303c4990c0d222e09f84ce8c0f21541fe851112222454303860d1116047c36086c30c4e22441dd905708121bbc449c3d90b3922462df85c10e7613bc204488b8c1a21b2303c85507fa1444444861d0c0e045443c48898a9615d2303cb190c3a21541fe851106a22c5c0d99113228221b430388891dda046443c4889840239b478981db03b23e4c18c8043099d21fe38e878090f315441dd9057088a110c2df841d0cb50ab616d82ad19ad21b61dd840c90cb156489f48618aba3fda42fc547208918c62b2863090bb1c74874485b8a922afa315c48b0c5513ee2b084fa83a316cc0e848578aae428a425c1fb197d203e1578f828adf155c2b742eb83820baa121c1bf04850ed61d383b4876f0e9c1db43b3874e0eca229c55908a512f625584bc8f07156c3c141938aba064a0c6c55d031906462ae81908f0b156c3c247818ab61e023c4c55b0f1111662ac845888af156422b44518ab2114222ac55908a9074e0dd81d2839f06ec0e747f9901e1fe240dc85710351f3e42b87ce9083224c4204849912621fa409c89310251ee643c87b8903b222c40e483f91162222400c899107d024644c80908fef22643fb47eb91321faa3cdc8010f35211e400886c9033200440c47a790961e9a422c89110890f5644883d48f2b22443ca45b590ca16d22bfc85f0afd211642d857e908721842bf484190ba15fa296c8490a5920fe423852c89b7210426d481f908a136a40ec83f09b5206e42184da87ab206c1ea47ab903a0f523cdc81f07a902463d5809080031e6c00045698aae15a22b5c505060b155c2b5413d860a1b3409e82f0a0af143c2a890568f0f156c3c350878e363d427f3c5631fcd3f6e2af90869f3b06b48574f958ac63f6a018c0311f391fc60e28f948bc7071c2f1430d861a1fc27b3c5631ecd077e0e181de83bb070c0ee43c987560f22368c4b30da107660e181d883b7070c0ed41d78386075a0f8c1c503e115ee2af857a8af3157c2bc45778abe15da2bac55f0ae907b60e281ec83d707140f541e9838a07a2268c4af09a1132e25784ca899f12bc26744638ac2118a2bec55f0af90f861d683e0848b071c12244658ac21192230c56108c1119e2b0846688d3158423447938ac61e4a3c5c5630f151e3e2b1878e85e307241784f4983923d220d1c565034506762b2819c9ea715947a9419f8aca067a0d0c56503411e362b1878c8f23158c3c850858a2642127e8c7511fa1410e3929042842707141094f638a263d8a7acc5651eb1450e01d8084a0a71cfc39e90ed0e3e414a0d2c5650349429e2b190a6a2831264674513f831a14a4229513d8932104289ac3d7091a1042889c47322264442840c00f02a90266282855702d2420404c50ff8836111a800d0010e5d42ae0f18cc49fcf1c9c7f3508b90aa0ff42888f62a06f) (ReplayFast.packedGroup 6 0x6ba87bc44100820f227b8c54f0aea13848928b1113de11c4589865108363df42238441012643da39ac067163227bc39a8f70a33f153c2ba48218f0240944104735a2e21cd48c5519d8882111420f919b807a02ea7fcd0fb1ff205828ccc41d0b39465e3fd902508a2465629387809ee32c4423e8f70a3273e348128ac7958e40528c8c4db1f0e0ffa8c7c6e3029242fa8c5d17123162c728c6d07502c5462e2a6918aa17b142c85e518b8dea2c6c85285750a1a2c528c4c54d1585461e3a491858e321e028c1c1691f7e435a8c0c037010145fe3de902522fb0de43c1517b802a053a8bcc7a1115d45de04e8f9090cb1f5c4158864a2eb05a48b9cfbf210d45c603381b8a2a317b48a8516f899a04fc0b1515188020ffc1d884d902c61cb409f9150a2db18e4350516b8e321e0a8b4c66d0f0d1d563698754a2c703a422951358e32427a888c3cd08a517d62fa884110d13dc64f782dd101e3bb266dc2b301f9296e2df865a8b6b03145894177883a14ea033c17700ce11ac2a685b50af524567ef819090f721ec41945b580ce11ac2da81768deb14542ba42ad8a92051c7b890b682ef015c88882d5162e019c2359163162211b4589841b055a44d403186f5163a19442aa84470202118c23284f10cee05dc58f8a5b12230df488546f58a86106c2828911122a336c2b6813f028e05144268b1516023e348b4846308ca13841ee86710dea41828b4c0bd01aa296c8b3c16f031944d62a18505025a02f406a913514b50ab60338b1722c62c442368b13083644441568b1b0a0a11ac0d9854301aa118c23284f10cba19dc58f87190ada2134812878706d245960bc81a4a2c7015c8888b1700ce11ac03e8611081a0ec41dd8b150a7e14147a6884f1ee6444e0a384baa2232c5c28280671632444488980bd2282296a8a1c7750a7545062a191358ada05bc44cc84d10f73e340c642ad962e019c235805710f62c6430782d5055a2c7432886c2855b2c5c2a08899055a018c65f8cdb8a821f02156c05700ce21ec58c82d508d604bc09680a5017a0ab458980d514b632fc0b781811f96063243dc47908e62c44589807d10f5226658b85410a0a32fc66d8063113215b266dcb170a820ab4589806700ae336c58c841b05aa14142358911122a06cc06a812908c6119405b84f107be197433b8631163e0da43a48785204e15b266dd11108f20424588887b8a2e184c89a42ad8a0a019c235805708da2c4403e82ad19b60ec458a887b0976243e7b9884f0ad921ee02b807d00ce11ac66d890e8f3f078411940998f3e21ea033c067093a026458b91412286420e28290828133450403380570132018c03e8b170a0a450c42888231622121c24f8b131632431e1e690c6813304fc0a38b15162e019c8a0914310a220fc04c516182b6007a8afc71922b31d243c15141962e45648a0515d82f206728add1010ed521e628b861310f2103a8accb1b197f051c65f8b14a2af226c3b551538cba1c4e20d84608e1b1c4c2c2870c9fcb1b7c2a29034922714542be490f828e2c52033c0671c5122462ef81f08ccf18bc340406780ce127433348258ea21e3a333c067104a2c6c58b890f2116214483f850b21b2059458a86671121243e4128b1b163a429458a8b172116214483f883f00ce04842858165027e0266285871b210e1ccc36985e501322c442f68891893e2c62201c7991085026628784cf080644f2033c09900ce209458d81a914b6142c163816881332c5c2a1809900cf019c2dac1a90b6a296a3f6c6630f0d16d62da87e3858e436239ac54f0cd7144c2ba42c782de42a43de406780ae19ac16a868900ce224458a8b172116214483f883f109a155c3b188251636142c07381f302ca04fc0a29155058e2c42256c3ed10790b1e38d850b210e1ccc2d183ed107a12b463c86eb058e1d143f6466b91222c5458b8067104a2c6c58c908b10a241fc28581650ccf154c285813f028a1cd45808b110e0a143c82f4067963a209458d90a5162a073c0338b1d0a92428a2dac1cf1629019e58e88251636429458a8067039f152c286857480cf2c744128b1b162e422c4278fdd00ce2c047f2852b10b5019e02b8825163a018c58d90a5162a2c5c845884d10a220fc8a982d505e641fc47b85570366142c0f98165027e050c0a091551622019c0e780a52116214441f884f1fba21342ab85490a161c6c39983ed107a14940c241cf8ff6244c4878129017a035458983cd08ae199c3358453082a148420c883d0f321c5c2a88443088e1f8c42183b10c72073c36e85eb0b69455628790f8a2a72c6c58b85570a162c64648871b0e6620f42f285ed07962c44287913ca14b152485251478da6421a39ac83f228e1cd41d891518da613428a7c6df210d45268a48168a29b011c2e481dea29341fc8a4514b9fb215ba39ac5ed0e694526428856ea28f208c41f85ed07ee136439951438a1615ba445c7510f1520964458824a15f3f7442d508b8a8615aa43cc4ef0e81209641290af2116144404c8878a117422c445d14311154516309873ca287209465f91418a0a150c841856aa27f1d041d885e507ed32fe2a88cbea1172094857806300ae336c5888509211542be288854310f1422e412851110f220942b5885120fe154465f8164a08b106c2314ff78cc60de43c34cdb87760ab265fc511027e)) (q (ReplayFast.packedGroup 6 0x19846a5483382de13fc0a38547208212f4419883b1f1a1f44810818ca3bf0d648ef5213a02a3f7c456837b0e3a1fb2907cf631651477e0a381ab035a477c43dd20f10f6484a7b0d0d91ec24052909cfe514d121ee8fa90d8855b05bc15690b7227603a443d520f9fca27f28efc1ab035a483c8ef8b512262299a8efc4ff095614548ef8a690e9215347b1857514ba120c52f866124230f3466b51df89fe051c0b7921120f640543eb8f6320fe477a908d07b13f9483e27f8147035606b490889fb14ce2d4c3ae83810f1a138c2a68f630aea2c9c235848300da483c59952118a2a3fc44ff8a6b0a9a3d8c2ba8b2b08d6120c0368b37241f0f34432465f8f32197a900c0a72401483640c8000a41700fc05d50e38656438a8bfc05706b245fa904c147097948167f88b48a2ff015c8bf91fb240a2cf2903c86300ca0002902cb3f24071c6c8658355160948060008819076945fe02b917f23ff2ce459f91cf1fe247845a051fd8e9213228bfc0571fd62d1c0a38ff11692473c38e874922fe059232fc65f10853e7e3168f9ea3f7051c7f58b471fca2d128fcc16f20da3e3442687c4a3ef05bc83d837b22162d1a8fac7bd23e73e342b851f18a2a1ff28c5d18b08ad07860f08236a3b30cac8ec8168a3df025c12251ed875e14ea8f5c6e10e5d47a6065818ca08f0df482351e78cee11828f2cf5d0f0d478e15980c101f9478638e912c904301b4410475b8f1a1e447f987430eb61d642eb85b90b39477e0b1806d1651438e87183508c6b18d40508244a3bb1ffc8088fdf158f22a4563460b807e077a300c6010c1616728edcfd9210d47660358350a3af210c40b83b4877b182c1de840880cf030c0338454a3ab030c0c651d386ee3c2a8e8c2011db9473e27f85051671473640c87e4a3973b9425c8daca39319ec33c859ca38f13cc3c6501582de40528e2c16f031d470e40d888ca38316e47ab91bf8b1a1c2a8dec611094210428ddc7dd111d46e68a891b79ede15b28dac6cb0e1546ce04980baa35f0f5c230519d8ea61df2831d06307ed456e42791599fba400c8ad515182de060a853c651093e1b0a487c90f0979428e1e485c1088d3ff602c81f09f071b4c65fc5550ca233a2342c4850d0921be422886e963f1d4458ec7210f152c6e38e9158963318242ce4b1585aa1b0a0b5c82d10a5019e294818c80af05ac02b8067162a2c742a78b17893615ea58ac05702d62c52588c50d1f0527be28984a10af9019e58b8b19163e2c448d7806713de01b40b580572012208458d4b1f82d6421402b4b1780ae05ac58e8b158a9a2c5c58a850d0af12c5e0b58057210a2c4403389ef00da2c5c89d8b1a962f05ac814805780ce27bc58b8ffd162a428c58f847b00ae143c5884b1f962e141403389ef2116214483f90a700ce3ff458a8b1f2146143c2a98651092e43e41dd919c963f2c7458b850500ce27bc8518b1f2116214483f8cbf214f2b445884cbf962e2c748518505163e32fa851cffd162a2c5c282806713de2c6423f908b10a220fc411907f2146154c8538b1b22a22c5c58c806713de11fc845885120fe3ff458a8505234d429e7fe8b152146019c4f78b17163211fc84588510a0a1be482b8b1100da429a8bcc06d22f1428e03389ef162e2c6423f8b1d197e2c440368543214532fe58b908b10a220fc4278ffd162a415c3698cbf210e2c6a65fc6d320063f7458b8543197e456a8d8c2b30d4115c60b785709627183c39e405780ce27bc02b846b08f611d45888b130c220eec30351af82d614142858b1720122c6a860d0c109794546588806d22a1469e287916fa1f204fc0b250a7a0fe45ba66bc55b0e3a469a58fc46b00ce27bc2a0847b08ea2c4458990a707ae106c58f84610e92197466b856ca35b1144524878090cb030c0b1907f10c946ae62a883ca35313cc0cf51a38c1e0cbc39e43ff879a030c432882307fd30de2a281490dd212f22dac71b02d230dc83a416b8b6a019c0dc849b02d545e62848168a2e314d42244827807602022b8c0c103190fe68bc90d882d716d48b88b1908d6019c4f7849509062c44589806d0a120f340b58b1b0bda0ffc41387a102d105ae1fc85b522e215cc2b8816b162a1be4562842f19d31d5c3be416ba2e232fc2da84951622120c58983cd0ab2142403389ef00da12ac0b58715231905ae8b88cbf0b6a1254588848316260f34284806713de01b41fc857308d605940b587c30e763e1c67443f980ce27bc8d18b1100da14241fc8b1b163220862f69182901f1d2439ac7190e691cfe1c291a487f3468c58891710b6a120c58983cd0a12019c4f7806d163a15cc2b88b1908d6015c4078b1506ce1c0439f8ac50e2a1c841d88b1f07f21d243308820a3430204580c00f029d1cfe380832f0e7d203e8d18b1122e216d42418b13079a156465f8b1d0a92142403389ef00da15cc58c80570956203c58f87490cc21324580832f23421c548d3c781103a22a28d0c5090e7e1b4c820d0410979203e8d080670e42203c8d2c75d0f19203e4f7819b05ba203c0628d6aa34716d424a9170a31720b43ec4f718eae14ea6a9c7490f0133a62f283fe8e6b19843c045b580ce45c48c587351ee2153c2ba84e1039e27bc8928b1100da194467485b5007600d422245b5962a051c03389ef0102003c02881511efa16d46a951a180ce) (ReplayFast.packedGroup 6 0x380c5b487bd07d220f2063c0e7128a250463a8edf1bfa31dc0d38115020629d466a8d6902de0324063904d031e050c0a087d70f2a20743d183eb00e112361d0848c8ecb0914319862d0d7d123603b82d106560cc45c580b7000a000c38d850b024e04bc05e876514ea03941bb848d092606445b48b890fae17b490e4765824e02f4097871b0a1603543accb7508d6127c24c8b8916d219942f683cd08ae48744154041807a01042654417a47e105a26dc66d09262dd226bc82d09b5105e89b827a882748ac91490770996417c3ac83c70e1509ee91f81a303420574209413386f2488c5c7407380ee01cc00f40bf807e09ea000d215200e0cac000833117162dfc1ac90a51719000690a832b00020cc492340019fd614141ac921506562e142a0856d0656485438d8359170a24f449c893b0a0a155c0f9884d10a2214c41f907f10ee41cc84390d716ce1b5436e85e702d2059401280bf082a148441e83cb009a00045b983d50f56120423087a310821974038863b08fe46c2000c04d004a24f449c84170832218c0a08000817f0cac90a8505127624e449e8359170a1c6c426884f10a220fc83990870daa1b7486b85e720fe400c5b3816902ca00947ee87fb0a82155c0f99257108a210c42087a309ae20f402687ab00e211cc05f81330a5605043cc80a7030904ce801876c817f1d94345880108aa04cc05f879889af0cac90a8359170a148c26b876d0c7e1a2c34b8699160a11441648b73090231e292bc32b242a0d645c290030a821d2c31d876c927714147f5925710a220fc49d90d6a4af48541958359170a150491dc5050ad924ee2f2832b242a3fac5c082d306b22e142a0871b127624fc282925716ce125c2b6912d10a22e1c83f81690d861b0403186270c9e19cc2068acd20d210f43c6839d00c6381c68680f12476281292bd21506560d647f58b851702150438d85050aae15b4426885120fe05a403683ed07ea281441e849f19213fbe3ae8feea4ab01f4096525383a617dc42387e4a4a305bc86a8f4ca49f05e40d0524d97121c6c7fb8b8ea4973e34850524989ca13c420752479fd62e0a922c6d31fb3421c7ec87c481a70f7c06984628f3f41fc80881690652018c3cf5243865217943cf52418b261c3a8ffc07d23fd427e38e909ea47f05d40ad819e921f14fc487523da39a0ed291dc4a5025d48e61bf81a0a46f056c84648978e5e225c3b851738a1645cc0b252018156480290ad215246b0e8491252338bee01c43d3886aa4471d74847878ca00f0e8480350bf8da642fa8dec513237945860ae9160a00f0cac1989215200e488c9128b82a437153490d5231828e13fc917c16f209948b69158579244f138c835c4e520d5470e8e18732a00f489c803522b8a6614c41c191a924530e0c3c65227a42a48960a28d92959f15645674b178a9a2c5a803d0072447485491051918ab20f348c8473189fa1cc425e5221828e364a90cc5ed1c55401e19592211702401c41f850b2432435a910d00720fe0cac28582d313de2d9c5688a051f3a129c29e857d09ca4234539816f02d2018c096812f017a02940c687d51fba061290fc6390ed948662f6908516cd401e454832b06b22e1490c8b8707021d743c684e3200d486638d9218a43b20fc399521b893a15ea568c50b15a148663a4917ca42f1c648644fbf82923efa90ac32b02a521961e68864a40b353477e82551ced480e3f087aea3ff1844252840ca3bf1b8436f8b7e9a53092412a8d28a3b704dc0af5081800642028ecc043239f171c0ef44bb89760592826d04d031d2196036886484f7170c13d81de9f9f2a9c1bd8c0c907320e47e7517f8dc62832800c74920021e0a43dc50b10f5438e00282449f7f15149024faf891e15ea136c26d0f593dd628985789ae733c465080f11ab535b623f856a90f7150437091db0ad90ab602b8fbf055a2cec43d8359167e35b427b87fc9adb06ac530816f035a43345828d6d20f62d026b6ca6113ea35cc53089f507023d9c33b80e106ee03046b64d73a3ea476243dc359167e47fc9018b3c8d0b05140b243638ca21a12156c05706c606ac0d68fbf055a0d6443d4b09a0a2058a43dc05710f647c40a385471ec235cc533487b90f647c4584487b828e21ea6b9cfaf14d12c265a98a6713f60e047b3867701c20ddc0608d72855b06ac0d689f914ca0ab41ac8b4c855b20cc369816f09fe0ab47e18b4b161214541968ff320f62d3a1f2cf7521f50d8e1f2836321c540d62aa8651088105660a38db682a70564003815286c7051c2a380571fd645fc5a290350dc60d8c583517f8742247448f81470a8e40d4369873d0bf6180c3a990eea1c73efc8ef4fe58f7a40bc42e44bba0fe21447a643e59f7e015c8bf91cf23be438c5a3855b0e3a3f940a3854721b212ac3de87bf20fe20f47b98851079612ec18283b108d60f9459491f78a2e183420450e3a39e438c8e78feb23ed48163749034a3ef1d2426491f7160e298c196837f23f70de478551df9fd62d0a8bfd17f00ad474e2ed81f0a2ff45fc8fd4fe59fca2d428bfcfeb2409438e7f28b4523c22d427f2c1471fca3fa45a34fbf80ae45fc8ef8359035629847df8b4102de41ec59f4fbf967e06ac53081ad13ea3fc459e850b02de1c6c8668b051f7e0e048e94fbf8a16438c7df91d8a3bf015c8ef917ea043)))) (q (q (q (ReplayFast.packedGroup 6 0x214483f80770656104c2828331141605a441f90d70e360e842ab80010d8a143c1e38a028d8b0b1c02780770656104c1988a0b0f8a2144282871b0d8a27541d0800109b6154c506922b225a283a209c2c7009e1f14428907f00ee1414000833106563fa40b4813f1002104a06bc0d7003d2006163804f0d8a000419588010a0a1f14428907f02d201b43c48a6e90030b1c0278fd90da63fa409f8001100213948304801874242323d2c6d320ad104e8aa8cca87ab141423d806d229101de1d08076837b010c2684077837a1b14163804f00020cc419580770e2a0f541c187a51296252420947a58e3601da209c4171fd204fc835841287ab1c6c53c4077858e013c28286c50aae0004198832b00ee29e47ec87c50da6214441f907f0e6605a482b8a6f078f0fb440d4077837a0b44163804f00020cc41958383247e423427284f302ba41dc1e387a50b9e0f5403b87e5046607c41d48581236a417c0228ac48fcb010c02384ca8f4b48ac0de47938b1e165434043c7837a48ac0de838320ee48fc163804f00020cc419585cf07aa1e4c2dc83c715891e4e000838320ee0cc41958793008a2b148da92288f270e0c20945cf8b1200242cd814f0e16417a1ead23f082e053c1d5894b248a13421d4c1f10e4e177c3c941bd85a21b14163804f06620cac0de8a791732069c3e2871d109a40bc812837f06f20ca43c3828d1bf906f6163804f0a0a00040f987e51fd206f40b4907f10a21f120dec0e7096e009438d85050aae150c7ec87c5028221344278851205e409441f81bd0e66168c410881d0752173c02683ed00e21e8c3d287a907aa1e54424884702e610642fb8801101e1d3437548218a4645f23f2c71b058e013c28286c50aae00041958a7d034e1f14428883f20fe1ccc0b487e51037317c40e47e587da1e245b847ab8a8215b4925884c89b720fc83f84da8f3f140c23c914b20e51e26287905721f20c9e369813f22e506f60de81c1064d1b160b78377031e3e3442682c70f8a013a200c52108a10b1e198832b0d8a06ac0d682c71ec6282c53c8b6d199614248fa8168858f000436281cf08d606b40d5854b0a1a0cac163813f09960ec43c489d50ffa29dc2008f6314dd1e260b780010a961434163813f0f12417a3cdc54b0a1a132c21881ce8f131b4c88e90868c3f1f6441687d70aba1e6a200c50b0bda01b40b4861f08010b1e00086c503560cc419587890d12073c23581ad03560b1c4ea850b0eb21f0c7c38f63090629bc5298a7100da3d3a3cdc0c3079a2074229c52108a51e262868789058f142c16381648f131ff453b47598a160592362cb1100011806285882089b7142c26d90868b8b149c22844db8eaa0592063c50d0a9601ec3668f49018d0fa636683b38b7e1c2a03acac500ea417a1cec3a10af10ace0bc81b0818f1c2c2e284ca80f7417c562813b00eb01140a7406586f6479480a404f86560cc45c5850b0002013c503806500f62da403a87bd234d01ee032832b009e281c1988b8b0a1601b40b487bd00eb3e342b8839c80cb0cac0278a0706622e2c38d850b018e0e8462b8c5900ca2da40368169196a1ef41138215045a20f46fe8de31c3e0f34146828b07d22dd47108d5f08ba3872032c3a1018e0cac0278a0706622e2c28589471286000426d806504f6357c0d183c100f6492465a822901de37f2032c3a1065600041988b8b0a16013c06384db247e251c4a18065196a089c10a807b00ea37f46f1801f050202746f7406587c6031c1d08c5918ae0cac0278a0706622e2c38d850b03e601a403283291bc61ffc1058217041e206c6e98e1f1bfa173c2d382b324a50196195804f140e019403483a100020cc45c5850b0e36031c26d923f0a1e0f8c62c8c57128a12dc0f390f9077604fc0a78e1b02ca000c00283b30f7a037c408883d089a0f5226dc50f140e29d42b887d720fe45ba254c5590e36142c1e6806d15a230a483a448da2aa12a2233cf5902660694318853707be118a099c4f102ba118c211801e8193119c23284f10a6e0692063c3a106560ddc0998a74809f0cac4a38943091a0324027837714ea069c20b404f8192031c24682d106560cc45c5871b0a1625144a3894303e60e8420b8dfd18ae316453a84db0652378c3ff820b042e08547ef881b1ba6387c65a8191009e009c2d381d30b9e0fb4065879b0fc9136e146828b1c42357c22e87588193031c195833117160dfc0648381171d032653a836901921d241ac8b8c81931dfc06488ad1fbe4052064cb8f0e36493426d8788818f0cac06480c7073b0dfc53a40c781920da41d080c705a20cc41958b8b0e36142c1ce812d044208b43cf87d723890e761b4871b017a06443eb87dd202222bc194828d0e360da41c08787171d03261d0848d0656251c4a1841714ea0ddc063832b06622e2c38d850b019205943de8f8d205e0644145832881930cac1988b8b0a161c6c06383a10002316462b8e1d01ce251c4a181f302de05040a1818f0fae41fc808881d02d20ca419283cb009a0fac031828d05022da40388e211bde143c20887a30c6618043f786c505d5031e168832b06622e2c06383a1025e032470040c7891a0cac4a38943018e0da41bb8a75034e48dc846901704f5031e168832b06622e2c38d850b03e6031c1ce8e0681933134627871b0a16018c116807d02d2) (ReplayFast.packedGroup 6 0x144c1eb848908154a6e8018768a53304fc80b4cdb81821ee466d5297900e0e4a549c677091e3ebc5498574a52b124406952938bda2e72948c2c521694a3e2db861495eb0aac1588af4a51b1b7c3b5528b86fa457a944c8ad1fbe4712816c2af20590f7e38d850b1006201c817883f20fe0c9484382f902c901861ef806080fb01f420851bf8b0246fa943c5870b321c2a942d2590dc630122f0c5e103d91ca62c785990e523a9a941c5870b1e185266cc58f075a16541d78cd8a18313f4860528198d6312417a8c82a4ff40943c3527d8d521e2a93dc06d197120a641480fca4f301f411b52778086499a93ac4df158901760f481eb00ba1782939d0251fed1e761ed879ca4e30e0492e8578a4df01ac2f79182860704ec18182f0a17313f485c526d8b06164c385526b80a201fa02ac23100aa08e2934c4df0a75499e2e181dea0470dec811526585ae0e922eac5c703b915fe8fa8aec85d70c9419482eb0baa15fa563c7d7158d498e78e83a11c6149861c08f66a4bf09246ed525d89c6469292dc5c70e15496636f86e11701015602a81f0a483160c92052578a1605a439980630bca08da92ac6e10ed53b3e15887190cc60dcc76752538006001406d50058a261224802502d81820dc48168190a49b0b0415d8350a2070e4c8818324a047059482687bd0a56408a890c71906ea0e4c85a88030a564482925c50b0e6549265358b37018627fa77bcef70dc21b7c5ad4ef796c61b8c5de4ea7875a12c427a40b1816202d400f494992923a9c12b82491d853a9e77b82511d4d1e5e1e381d90b8e1df22bfc7970afd23be47788f1003d491e39282f0a45b13842bb5223894a495290ec55b204a20f4291916aa42b12442bb84e109ca118c8fbc5370339212638d8848a3eb142c88451758a1645d28c1c50b2305452619891489fef1c747fb51e5870a488a8ecc50b21ad45462a1915098af153462b48438072210a61bc5151fe518ae27f8c3683a3158c31541bb83760742856c55b2159405e2869016a38f06ac91651b9864247628d8c54f0de90bbe1779042a34f19842e287848a7f052c29f45698ad211e442988770d4941a6393872520d240fc3c7479d895e1e728cbc46d079a1142870c1790aca1d5c8704cdb80da336a29fc53f09f246e28b9d173127e1b7c4a851738dc61b844d7516f893e110a899c3ab075e44ca8a5c50d0a962b12797c3ab075e153424e84409e5b0eac1d6858f0b0e144c2518409081601f430b4e399e5a3b9c3478f2e99b319fc2344cc9843a076a49cc6650cda2712425c93919b2212c71c820119914526169860f046d44de00580190176447624f9034a23743e475882571d4143e612482511db142a62429034a0e711ac81ac3ab075e40d2728c4931ca141ae1d583af0aaa19442244e839a5e34ec1268d229ca30ebc1d691e699b324e466c8e5103ee3a0a81ec3ab075a47da6c1c5110995108e6c482f71b05033e067842308c51dbe7ee900322021dba80bc54b09952c662ff8b1890bf13fc42f475b8a2a1c843ad4771857a405a3b4c7690a3a1dc280bc63f0d4136be0b78daea00f1474295903a9847176c6114add95c22b7436f8ae29ffb000c00280e49ff72ccc3368b529e032f443368bb084db025c1364def871237ba612c30106a5308e6118c249d9f0e4c7e987869d3f16f401f81da9ce331ac637824918fd31766258c5d04ae314272dcc6f049e310272acc7304b23222725c6c705d5391e08481b69c7f096c6494c7b98fe31041258c6e98cf16e430d4c658b7a089401c81da843308646fe4c2b8fde0baa170c6b505c1308e6118c2b0402319a611c203184530966328c25040a31ea611c2071845177e2ef81ea9c3f0bbc36845db8bb607aa02cc05903d1387631186409c3701540f64e0180aa07a26fec0550bb607b252bc37906ee295a6f7cc630abe15940d94de38a022e7a6d7c749207935a61088055187b177c0f64c35986a0a2461e48ab8e3222aa6afc64b0b391fc62ef87f09a5b00ac7a34d218cda1e1268ac5110aa61be456246758cea0f742304cd58aa2106c242864f07861102665cbc7150a42741c291c6998714042368304997b14042b748ab8a020f34236866d0ade465c42644d580b20ea20b5c4730cc222ac3c084d509b20c140b58450915722ac456882d11ee114426983049977078c1bc8e88996b42ec4cf4c798a16151c0a38ffa927324e410181fd040e32ea49cc939040a07e46614939927232f263bc037010931d6001800f02a1026e0ca809b01b53166008801315991eee3dd885898af120c2ba4c4f8b8e076217fc6e305fd313601f81d69853000419c4b73809e0ce2071c5530e06038c5624a538f7e1fe67ee817e85ff43ec0a5883b0ff20bfa4a4ce471ce2093472a494585ee371a4a0ce571a3a0964739493d9d6a3b8c124824d049639a479080bf1a8124ee0f18e8e927307fc71a48498a0617bc88d856c908708740eb48418a8605bc8a890a90f91206e40d88411d9e092472d4841849a09447254821802a055a40dceab1d3e095c71f4801812a010405d47319e0236bc17d8e588d8b1b1468a82491a591b16127824b1c9519366908e9f04aa38fa209c6e30e610f1e2e181d88313177c7fe417f82fe147c0c442c78aa61934381877c81af13c40ad815d01ae118a03bc5211039013e163804f0f8a)) (q (ReplayFast.packedGroup 6 0x1cfa37bc7510e4249f437b877ca6bf1c8499c4f8390b22a4e4068aca945320fc0dc8a93146a28a43fe4a938a161c647c1872e945306e42b991251442153c83f883f0a162a4c5148fc10e3647642ac83cd103a0fd4648535d8b6e1cf28ebc3a723ad2b9e21e84d080df2b9c037806b14414d6e1f883b49bb30bd417c8dd8a6b3023c121c62504853876329844485c309d417045b1801a001404141d38d1a3872017c5b105f600bc0e952159c460e64703466b86ea2182251c4a30cd505d60ba819c8923124490a535786ea411c15790daa6ab36dc17a8f02a6a7364c17a8e0c87b30f64207430f861e3d2239bc5b90e6e1c2a9a8c00f002a037a9a7c6930d323d029a6c16f113215aa611cc2300b94d2e2819140a28706a47c247bb8f7603ea861cfe321113c7e1c28179234a3d9c2799177034933961cf8ee31d2607f40fd81f51e3e33947348f31807216f40ee4ef3896a12bc0ab477b8ef6450a310c6211de61a4477646218d2a1a4c79842c78aa60b1c861877c8b4316842e883f50d2e17da1d4c3a909aa05740d2408b811618841225321a64232029a4c7fb204a1362971c13f25c54d1e3888d830e150c6618c85d49cc3393473081fd1c6d36666cc82f91cc94d1638e8328a687051443046078902181a8b6cf6b017a0b148b653418aa61d443be41398272053a259c4af09661c4299fc3730fd946561c483ea96e72dcc19b44d988ae115426c9194a42b035490a81a90a5e14cc231933d89e2067299dc78714921162748c37903c63a4299cc75d0f154cde1f983b4a66b099c93350f586de0e4480f4913894e244a6b6c2c521ea35b20c8c3751f1a0642033c7fb1f1a019a436c6fd10d9336e66d87d890db14444364c2998520cda90ac1a9242901f6252807ca1d743b487545b58a1616d2400c4af1001173e00d85ce8edf15243b7461f88e2187a099c15b0265410627f90408c6f107431b53338df2415a998c063265f184c207532d8d9a1c4233dc5630cf545b607d80a522d932f623d8cbca65717f41ec8408a653149441e50479f1a411a573c9eb00da2b9a993c04303bd4c962df87108787473c1e181dea6471d243b6491586fa2452990c4b509660bc28d3c78709b2469a985c7211fe61cec3078332922b1d2448a52fb91ee1a8a48acd21115a032c48a487980c621e27efc62f0cfd11e623c92fb174511e623c930a8a3f23dc7ef923b0a3e063a7afc71d1ebd4c7e31f876ca63b1444830531b802600641d680db08c51846061819083c318440f051ed896247b293fd27f10994c667248e7304a6347298bc4b30e1d4c5620d84649bff37fc3b64cd58c22102233ac4af0ac2106c242867519a943162b090c4a6270f14265529fa2aa415c8d7c13f217d45b620d848120ce111c32e916c8d4b18fc15e86a4a0cf106c24091ae8cf7106c33d906699ab335494f50678b3a3ddc83351e7883612148f35311892e10420e8c41b03a14c3e08d81190d854c368cb8bae93cf15544f350d582de150c86a8304a5f711e497d530b88e62e72984c3dd09e90f961f28f4c9edf3dbc8a8506d8e3641b2974c7e3176d0fae39583eb25d14c1e2378450a60b002400d814ea607136c56353018ea20b1c83452ff903a2142834d0690f194bf620d80d2a5f711b45d752f9867a386297bcddb03ea379a891c71b22454bb61e68523103d403e80792ed071d4bd67f392f3a51e3d5c3be52f184b63812977c4790add0f262e483c8a2473d548dd909aa20f1c648914099879a11bc04c41f79972376c0fb8de6a0bf441c82f52ed900a3f7488052eb8ca2127c35f52e9866e3862973c70521114b967ca84e320ed4b8e3699088a5c305bc0a2904ca5bf0a2c6f3522385aa488a96ec31521dd4a960b792a486e30dc482652db8ea243ba1f5c35d07d54b660698fa2a5af0df40c950d18f160bbc81f506d86ee43422e0c5c10b7e2b123e9c3770fa641b2969c6e111490fae7eb83eb23f2486c5e243eba4364b4c8fc8fd70aba2f0462f83eb090e12645d68ba1079a17b48e1c50b0e36470a1f5d1f925a63f5c71483eb214a2eda1f5cc5f17821574285871b0f122e842f683eb23054b4e58b849f02de47e42858fd70e3642945db87891742228c56f82d520da15243ea87d71fba41fc96992d502d101f627784e30c2201f296ac063025d41162439044a5a702940c252d18da6133a967c58b0cb54b3641f872ca59718e4741825304b23a82964c3c5088540ee2a0903a8ad30aa42b4522d8cba48b2851d0a308854b1e15782b1147d4b163fa87450dd54b0e24e8f8ea49b211443e42b5a49a2bf415a8b4ca21b443442b52c1893e111295fc1e31bcd1ec63d88640a57b1c1c1e1c3c309a14a6e94d884ea5770e1c71152b98a9a126c2bb52b7815a061295ac2bb07294ace5498677091e14bc298846109de1e2a85cc5030d4515162a290b8a563220c22243eb87d6470a916c54d090648b438952af890615da956c2211f2d4aae7d1853aa5530f0c8a552a78e1a14d429891b5078616fc22046a38a8215b204cc6a30132115a952c371056242d2879d0f3111d3ece2658fb320bd227643b889c8403381c65c82011bb54a461b69290a3bf4a948ef8b8ca54b0bcc8ef86e317fd4a8e28984890ae93e2e7c5872ea5430b141ca529f9eee14ea942c5ed23b142262869088a4b34a1492c8b92a53b) (ReplayFast.packedGroup 6 0x37346ef820b1bf51ea610d82091bc11e563ca8cad041232aa3cac211043a372238bc2471b9a33fc6ad803927910ba60f9803104a6189412681bf277e08f414a829305d2024c703821d1bb5024e1238cab1962326c650803f01250ba61748869102635ea174c04b0b560e9c2fc85a11af6475c40888190e2e1e543d4807105d203ec19290110f6d0c5e42385f6806337b418b8df10b5600c49df8dcb0c72091c18893bd102e088410d8223195e37a46f983c91ab1205e6fb831103ae07640018007008600e42c085850b7a361c6578df30972205c42181ff03da3772421d05715a910ee82b8152862f37b49df8dcb008e091c2e4831103bd00c69df8dcb00620c5c10d8dec879321a440983c8862f00c49df8dcb048e0c5c6f993c321550c5e9df8dcb048e10ec02181d7062e37b221dc843195e4efc6e582471f2637c41f98d87278a001c9e18c4f03b237dc2c284b90876205e17c82f11bd510ee5b381bd8aa206f2018d3bf1b9618e412393b319fa00fc9e28247277e372c31c93b319fa00fc6f493b51bee16a44218caf00623e6c2de85c91be637c440b83c9805235ea018c247277e372c31c93b319fa00fc4218caf1b0e00c46f883c908764f0c1e14031848e4efc6e58639276633f401f8de9276a37dc2d48031102f205c4358d591bd94f1e2de860a9ab307cc10582231bba37cc2e883f30d3217da018c247277e372c31c93b319fa00fc9da80311bed210e9df8dcb0c72091c01c8843276637a467e93c7041a37741458d59279304048d953c7848e00e49e2d3c303ad210e9df8dcb048e210c9e1c3111bd916c608b85b0a783089c16c4fb580a601fa006c081001a02ea2d8c5b10175392e09a8e4a8127024c7da53bf84a237e26e8cdd104a237b29dec247189e171c30593bd2766086c70a82531bd94ef667e821b1a014eee113833c999300e466442e1873e08a417053b984361cf29dbcd0d1c0e092c6fc44bf9f360c749da8711268e12fc3f253b5863a473a9d9d3b304b2094c6f453b39bea092c7024cfd99fe34241268cfca763199471742bf857e0e4a9d7c0ad1a7d4a460b79290a75b0e4c9d5c80720fe45e29d4c80720dd3f8e3a38fe289b31f7445787d9105a030c33084d8a40f16cc1db91cda39a06ea8f1c069240d06f602381bc8f6b411c3da91e2a74f0f342388456a74b004c00c80dea0031b7c38c9000a74744043c1537d854e4df29d0c553095e1be468a84390ef94e7e0d983eaa73b0e14972527fa4fe1f129cdc72123494e660d68f7ea72f06b45885395865a3fca9c9c13f2715455e2a3920881ef20dc295915681eb051407a817f0f9a3f7483f880502c203dc1ca40f581ea03cc9c8c395271f43f40b0538d8a5606129c1c5090e024e2c562813f07624e0a9c5c70126394e262a68483088506062a3814703014e1e63a9180a70b06ac88f53838f8e05829b6c54b095e4aa49b690c51efa17747bb53818aa614ea9bfc0c526914b5e06092d6a6fb02b407f5297a0fe4a5a99bc45d0d0535ee2d293369aeb08a430c4ca39af635d41f98ca29e7b33b479e83f31e554a2638c8786a18315441dd844088b31f6441687d70aba0f34065807708b1402e1be9289201540ce2a3814720661b8c86046fb8df6468a818d0310f89446683f868495930dbc1c98803204a407c9bd910f1592299c38e88051fba407429590331a5a403c88c8a6095930dbc1c98803204a407c9bd910f0e3a201c41f88051ee62b245318ecf14ca449452e8507114a1b4c1ae8a5921f6403c530813f21114dee8878a68a63f0da48d252afa63e4aba9bcc1c9038e0d4a51ec2af14794dd698f8a78a55f4abc53d409f813e037a98fd31f15721ba4552531f8dc21b8c55352cf99fe03a465852af8dbe29ca71ec2531c7945fe2c092ce999f333c8bf8a049def3bdc5e78bbb0dd22d8292cd25918362e443748c02a2ff1b7c8bf52398cc619b459850418a1205927a7c3cd0ab2142425581470a8e41040b186d30f7a1f0c41e8f870e2a3d3c2f2873aa25b13fc0b7814b209944560b78f5ea157087c8484d2d8a8e445251ac26f108528ce2d6825b1a5928c60d59238942b1e848bc46f78a9e1bda502c9dd142a01bc5188a2f140a0d64519870d0dc230a478e4a2f93ba0d5450a4a2d8a9a4aba4f5c549263d01be5148a2d0a0a277450a8ff1146a1c749bc8a05065a01bc39e86fb225a28ca037c9dd142a4de4502832d26ea28bc306860f0bf607ac0378087215627aa9baca29145a150c28289dd142a3fc451a93750ad94bee97d889ea6f328a48738a2c9453277450a8a2906b228ca514c9dd142a28a4814534386f62882514cff1146a06ac5144a218a924d0a4eec9dd146a0dbc8188a210f8a28b29bbc7c526eb49cc426536b870a3f4289ac50322694da61b985410a0a40c42b649dd9fae27749b08a31144228b442b8859101a41ba96ec0cb036a358a514d13113b928865108fd713b91bde37b91b094434dd45198a21145e28a451a836b0ea20e1478592dd26d528a69ba8a33144228bc9b48a3107122c5c514880721e14dd65108a2f20f228d49b9c7fd26df138c39f4a21a6d228c438d936f21363d8c510537182ee16729b7ca93111d4db62419314a6d728140a981451b714da69b08a3526d241e45195369a6c228d41ae8a0526cf05149b2c71d26c70dbc80753618e42))) (q (q (ReplayFast.packedGroup 6 0x214441f907f095a2ca428783c1099e1b4c3808fd916a112b6282855705e64e2c5a8883507ce0d440278c5487cf1c6c8ec84ad1f810f3e59f84ab079e0f9a1f7c92b124e0dfc20b43cf847a12444f88b35079a15641e7423d87de2d4411e8b470a0a27f42a187c5109e21447b9907f04f60d44197851d167e051c8899209184a058c1d886d310f22ca228ec3ef16a208f45a389fd0f8a214483f85110e02147459490e91849147611e8b470f8a0fbc5a8870113fa214483f827b06a20cbc8a243ef847a2d1c4fe83d51652147411e83e79fd62d1a11ec9fd05e61f6c02b83e7100e08f45658b4c879f0ad45a8850b0e36207c41e87a1110a43643ac908725c62cfa11ec2f313fa1f6c02b82b516a20f9c454850b0e360f3c1f78523047a207c50a8b288a47156c2ac8b5525662cd21f7c523203a2d541c283ef191508f615a8b510a161c6c2f587bd107a12ac11e8b3e8bd7436428ec789167d0f9e15a8b5120fe45e486c8b29167e144c2a584da879f27f415a8b510a160f2c1e788a920fe45e48fa816916520d4403191bc879f0bcc4fe87db00ae0f3c8c48b28879f0ad45a8850b125224948bc806d079a0f3c3df918322ea2cd47b985eb07ce14749598b548a3b407428e874d0e9e444c92686ea8fb70ad45a8871b035627c44518b268f6b29a48fc8b46857f0afc5aa871913fa142c53487b50fb62d1a3dac2bf16aa27f453487b50a1a152c98142bf93fa29a415f8d0116190afe6818a69057e439c5a342bf80ae27f47f78715231e2cfc0a282bf039d340e534902d13f91ed65349357055a27c40368b17169a11f43da4d01a05a33f61aa805699f71ef48bc4cf1a3ba4d12592cb250e424c7c5928721056a2d1c885873f14d12c965aa82b520e22d1a15acb250569313e28a8c56964b40a40d581ad14d2313c4fe81cf19e20afe907846b0a1221942418b34856b015c6788cfd056a386415f81a914d205bc5929231209a2cfc284854b09462ca215fccf11b6e14544fe854d1ec6315c2ba8b29166a11ac03683cd27064e1c67142b599fa0cbc1a88d0119f641fc4038b2507260afc15a891313f934061c4834526f60ba415a4cfd87120d9a67dccf102c233ec0d489fd00da483a67dccf1208227c2678c13f028a051c5868b3f19931c048444cb3a04a1fec3308477234d2c961b4939b16aa2c941be8a68964b0da49cd8b55205206ac1b98056959329941628ac88c23136430849f1a10a27c458b8b2496071534241857a93e342145818057243627c4162868905ba381a581d085160531d60a98d929607486c4f88b03223e143459081471b2631d48c0815319720bcc0358b2786a2013c70c4b03a43627c45948cb314ba2c0c5888b20960705bc27f88331f861b4c36f8b03164e14549ca907b165532ce59491c716562c445908147212a4ae459290ad20522c9a658d095223d32be28a8fda889b113491c8665169d32b60d5835914d1244e0d4891299570f3433080c323164752627c1af07120ab2612c50921311f963f291ce8d5b1d447f3854f223e3dd4271888b0d5a4bca1ffc06d07fd21ae5328a670bda2972434c16f10bd063e0b791511f96063a433cf5b06a50d8e2aa8362861f1b3418748478e4617ec3a1431d863a313a421d04f02c520a616b81a70749206601b91a0902f0b4493c48139da60a0474447f1802600740af8ea68f5314443a142039d16080c73f479586ee28820aac03702a919d6282868484f7141488441eb8aa219d20f4c1a3034213cc29c922880b307ac02c81e90b1e000c13d471782de3f0a30dc58d0c35104e0a58547082516c60a285b08b93126c0e745b1828e2c122d5c06d1e9d16860b790cc87df1d740bc8f1f18490e6602b82e906ba0d16534905b167d0ba65888f99039d0a6e036882922f10a66283861e847b12840e7421d8dde40fa049c31325cd01262db86a70cb500c61a183451f5500869df8ddb004238940248031049a381c12980931c2210c46804093848e3e4c10f8e13048e3e4c2e48cc9008e077c18382f3276a3e6c3d481f31966168443387ef1c12362c7258e16809300840188253049a4efc1238ddb009234147b68f9280930c443058f970b923752010c03104a609349df8247004201246ed8311012633fc9e38e0281270c4410d90ab1f2e341a024d3bf1bb60084709803104a6093468082471d3e087c6fd40218062094c12693bf048e00841f983ef01260124188821d1f2e075c01c8c9a843b086c1108cb08093373467c8cab073e01249e04093a77e024c6ed420f8e2a20f209ac55109a1024e01083f307c600c4129824d048e32cc6fd8d01043a00e42d84049822e047465b40218062094c12693bf004201246e68cff1f2e0c446fd4049804200c440b83b104a618e41238093007e3e5c0ed831b060e0c442c0804906aa0b62024c23d0b560e9c0df8117020a04746ae82951bc207b40248cb31c22362c704802926b604d4906409381261114681839905b2127c16d409385260a6c14c8cfb1a161fc467840218062094c9df8247041e008401482e90f2a024c67c8cab022e46cc14a8d5681270ba43ca8253049a087414a809285d3094c1268dcd1962083438b82951bbd083e018824d277e0ba42e8881305d217443d493bf05d217446e4820f1ba10ba6018824d277e0ba440982e90f52205e9df8dda9027) (ReplayFast.packedGroup 6 0x40f24aec3ab136234544e7492b875624aa49bc6611b1d24ae4dd8d15133d23761d5800b003a405c8a5866b8e02053a0acc92b0abe19ac4ce81591332145445ac721124905660ac88dd0cd62674495875d122e153c2a588b5133522de0b7905102c90566285815912ba24ac1b688b7245d19ae49589d30f7a19ac4cc88b70eb119ae4fa88dd132e266c0ac895d075634544ca835d126e052c2a3866a93eb24ac4cb899b13e3153c4f649d39256265c4cd854f13a623744f6c757122d274e7c6815912ba0dd48e2499782b241e44ae44c989fe1322495c99702b22574494c36b2061249e2888701099d249639f87f09243126c81a491b86de427a48bc56502f247b20acc15906b2266a0acc91710a220fc0ac899912361b841aa8936922f05644cc891710ae265a48dc1591332245c4cb85031149245e45b815913320eac38d8917217e452a48bc159133222d6852899489771cc46da82f51cc908961128f3082b3245c4ca84bb132e14540ac89371f7e266c9c288dd1fe222d489644bb922e056449b899509f2052425d4159865a245c4ca800b003a05440ac491787563454288899b122e0cb4380914b1fe6265c4ce89198a0a478248bc919132e0eac68a899b0a22245a48cc3ab001600740a79016922f150449b83ab001600740a792d10ded232e1be8dae916f0eac09f8147202e265245ac37b133901e605b8079025d222e4458255049e3a8a445cd310492349243ccd171a46094469d47bb8f760c12435c665176920be0e68e4c8b43142c2d04813a0aa05fa3edc26f06391ed64388ff48e9b010c18d81d68def1f140a2915a8633088418c45b190260a4c1418e7e885f03ac64d42bf9a5e345c1248d2280b30d441bf82bf034e016495f42bf86a207140d391e506fe423c4968cbb073e07141a881a70e7e0dfc49683a506aa0de467242b5845e474c11c423da04e1f1204ccff7152622ba049c1d50126038c0d49009273a16c4658805706d63f6c0d48cb100ae4e740bc8757201227c424890970a9e157c26e84e50a76457420a80bd01322d4c5a582b50479026604c92391d9e2cc41e6933a81c7024c0ea80e31962015c21780e3057e4e7437b87b513fd1bde37b8f5309ca447a37bc9f106d21d3215fc057273a27ec4f891790f7a40942a785b116a61bdc1b787871f5e3fea071c42f0356015c3ed82bf0eae153c2af84af0a1a038c1ae882f161616c45a9814526c51f6e21781ab0fb60afe1ae82be8fb71d5c3ed81ab00ae153c2af84af0a1a038c26d8807105e43c43fe92a1169d20be0bc91ed070a1cfc3c793790c5e2b323edc42f0356015c2a7855f116e22d44fd87b513fe1d440bc83850e7e1e3c27184e90e4e1c941ae862f0b3a038c15f47b586de0d141ae89ec8e9b0abc9d646f796962d4c162861d86de4eb22d8c71d0e362d4a217cf63201206ac2d8861d1a2a0eac37c80570a2a46c42a786f7065e3f245898c57085e24b449088b50bd6245a37bcd15099a01142af81390d5b1d5c9d045b1a01206ac356861d0dee3b7419785b102a636b237bd009236206ac02b874d13ea246c48c8b21058a14248bc8b3b0f7a1e8437b848f204a2d04596855b0e3a4bb480e474da01206ac02b90d920fe201c157936b21e227fa356d0090356145428ec7fd05b910be68a86f910da147421785ff2339147668a86f910da10bc39d882f0ef9024e0ea835901263f5c02b42bf866e1472049c2bf012632b40d745eb858a0dbc65990da87330b7469a409383aa153c04984a314b9024e15f81ad03aa17ac53583990d5a29941f1854f0e561c6c84d85ed089a223478a8fbd066e43640498a608733075415f81ad0bd629ac46688cb0dee0ba45338a610e36463c1cc8a588bd7015c2a7871d0bd629947f682e90a2a29848198a668bd717ac356ca67093a46c215fd21b057d17ae38d909b110a1716812933e8ae3336c2b842bf83aa0d644f8900900ae0afc58b85c50bd61ab44fd912313f11ab68c98cfa8bd72d4c4ff8601169d17165358ac913a50afe4f883e32012153c7ca857b09c61ab44458e2b057e21ac02b90b305ba358c70380c1056227e215fcf9509c6222c2a7857b25ca42cc1a082be889b1d4497a4099969e2cdc15885ed089a0262291c145272114762d884ad82a636da1f7c3cd08de19842e29184879f426c4468fbd22f10d160a28719201d0afe2a7857b1bf2358c14e82851c5e1ac470342b588fa11bc4fd8491166508f633186890efe08f402b837305620ad40d4819b05ba3c8c99b8ede856b381c16e849102261a0c713423d8a9e06ac2bd93371c5d07561e782bf03aa29a415a823d13e22d441f5871b11460d441a280011c310d1658882bf83aa29a415f83cf056a06b45a88057068a3d54286854b09b61f5a1e7c1d50f690afe0ea81b1047b075415a82bf16a107560ea8367047a2d1c15a8b510e360754586918f167e0f060d58b10847b07548738b0c83ab08f40ea81a9034e2d1c02b9031047a07540d3836b00ad075611e892b124e075420b8369095a2d1c3e2884d10b240bc40683ef00ae0e4c1c28b550e3a49fc146934483ab0f3c11e81d525862d1a0eac3c100ae14143e2884d10a22164817883f20fe20340b4806306d60e4c59282a105562d441a8871b23b2075492143c1879e12b45a387c507822132256cb11079d0f060a685430f8a)) (q (ReplayFast.packedGroup 6 0x231c2528d628fb304141d784b121c2141446183ab0d46214483f8165027e113c86c806e894b3fc40da440f86de45a211ec3ab0aa22b147f1891682d302240b481590ad6041411e800b0026020428284750ace2664182885120fe213428285590cea05940a38983127e0f34036936113f21c74616883c82d30224282815908ea159c1d583ad0a2e19ac4cc856b060a214483f840f02d244240b193311209103e282815908ea02242b3840f13320c14426810503723fc42b584a50cc24dfa252cfeb1361103e282815908ea04142b3800b003a26642b5830502a2214483f84a502d3145c28283ab075a051c13d88ff0c26103c0318168894b006400980df02b203146a7423d820a159c0ac800b003a006400980dd133215ac0d88151094a145c33587d911be051c11e8c430e421fc23ecc0c31ac512962828475060a21347c6800b003a05442b381b100260204252816f23a9129646c88df00da12923c9c66110fd19ae24b903c894b051c652423d91e605642ca858f0cfa24dc474416b828e1fe2082c16b020a08f448889cf12ba0d7429f8954847b05ac2b38999020a056448a89f501964d320b5c567133204140b581590ab223cc38e866b047a23a4252849f11b20f34280846d1986324497f423d8cc208f46a9466b91e605641d5800b0b2a00742c788f111de345488e835d0cfa23a446781570cc2052c6e2456b8756002c00e85110aa22b14335844f8aa2360a082c75d02d605641d585950032163c0098b1d03e21a040728b29089e1aac9608119020a032c6b141058032165412288cd00420412227c58f0b2a1d7458e868102d6056424f911d094a1d7458e865d27360da4009858f03e2442c47888f511b105ae0ac85950b1e05ac9b08687075e12c487087930ad6113c4be837f06f219b4710456b83023fa2227c74906f208f4690416b8b2a163c3ec816b0e421a04832416b8fb2069c2b38999075e12c487081590b2a163c33e844f12fa26044b987c50a0a1d24239816a889f0ebc25890e10ad620b44e184730cc21f1479a884d09321fec812898b232e149c80e416b8cc205ac4268c952692113c66b482da6d215ae2b3899913ea0604841856a8fb34d8424f83ab034e159c4cc83af096243843c9898112fa1d243e2884f1fba400c3b6863925821104052855102fe051c4b24793a6c20ebc25890e10a0a1f14428907f02ca04fc0a3814503021e4c9c59079135d1e4e83c8950830305144fc895481130eac1d784b10112060447690e1138e152441681a9136e1f144278fdd20061e4c24f87d90a561db431c92c1088202942a8817f028e26a23c9c089030223b441681a9136e069c4bc8159138211cc3c982b10cca3bec0928f34905b02240ac83ab105a2ca44e08793276123061d583af093a1534221482d830223b4044882d1182486c4db48c18032165412289230026163c0f883af096243840bc856500422304082cdf51bca0a541408d61020a3812460c9c709623eac3ae8919139520b604480130b1e07c41d781590756002c00e882d093e2cec22189a90a9a26dc714846d131205448ff81471212078c6c2482d8112060447680190b2a091449180130b1e07c41d784b121c2271c0ac83ab0b0e270432d87930cca18fc15484451d323b0477a849902260a5409189892506328a3ecc543169606144d480a5167506060448159030226dc2a187d9031906060b783ab075e12742a68443014a06043e48f8d031906061d5818113524a640bf47d99f1a213491d418d82de47a2044c7d902b202240c689791182002c00c80130a9a42144c4808100da20b447680dd169d20b61d784b121c2245c4e3875d20f2272a3ecc18d02b2022450a89c10756002c2ca858f002606bc2a689170eba2cd44e5867d1312020494186611e790636009801901be0564460808912962264476816f031a1f644168a1516a2272c7b19261131219749d34b518efe05bc460808902b216542c789c10cfa11dc3308cab16a235e24a5c0bd018623b444cc1791461022600c801301be226447689b702b2230423a908b10a241fc33a8859101a252c4bc81b90112493a4a5c35512952d4e33683791ae1226646089b702b211d4061816f1132422a5a8c49513112d3e0618ca0969b06b490d4b4b8a86433a5a3c6df133d2cfe05c865a96770eac1d7855122dd1c1628785530756002c00e870509952cde4d886df139d2c9e4d286df1385298636f898a89430eac00583ad0026144c53084a1164d2cd61d5800b075e00642a684950886110413e80ba8e0b1c145624b338756002c00e901722961c16382814e966339cc6a4824f1d892cb60d4921a9653127c05c8e1c964f01fc2054b25892e194c8604b0d83524b0a564c4a703523e3a549d0172372452a534c76b200644ba530c3ab075a144c2508cd4942b0eac00583af003215343fe8f630936143485184410ca602ea4fec06d13fa145c4ab49fd87560eb4031806d265e255a47ec06d00d623f24fdc5170756002c1d6902b0c1a0cc47da840e93f30eac09f8147124e26c24fac46d08e6264c25289c493a70e0c414473188da22ea25dc4bb0e620bdc6cc499d8f262c7a4cdc50108da4352445c88b1c9e390c1258d1891df0eac005801d0032004c46f8d1511dd26662a185490a8e24aa2d5c5ab12ad265e89b906a932b47c44e244a5894a) (ReplayFast.packedGroup 6 0x2240bc88b10aca01bc395872909ee144c28684cb0a1e42347a9897d12ca26041b490008a1f06a40d588b912fa25944ab806d2275132e037872b01121594394850d0a26132c0d485730016004c040808902f222c4037856d0b321cac2c3870902b20eac2ca858f0d0e19b46768f451e6a3cac1f883fc899701bc39580890aca1ca4286851309ee05e445881591ea60da41f78179116241e42b643ef8ab226bc38d898b139e12ac33683cd103a22a494442c3905622a41f7423d81120b0c11e43058e3620f2161c50f00de140c2b385650e56056400c801306fe16ac0d384cb0a321cc42b7885120fe037c8b282c3060a13cc45580dd00de249459b473188ea1cc2265c5ab034e0dfc03783ab0032004c06f916509ca15449228ac486432b1419084ca8e5b4a1c0a784d08b570dfc00c8013249e037c847806f0e5616ac396835906aa30a48b9837f02b216542c7873f10521a1c49c8f448e5b16642c383590e1116ae84684e50ece12c61aa84b08a1f0b0c037872b06aa143c1ac91728a1f1d9c28784b0899f12e467b44b18756002c00e814f250e133a161cfd900dd0a460a3890e847b02240378159058616ac11e89810ece1f1442690250cda12c211ec567058601bc2d5817902b216542c7872d10ae21644068395071e0da411e84e50a1e3d4c0d289930d0e06e4088846d05223cd211ec8570ece273c42790030a8208f23b3c55313d91cb603787190e5a05622d5c2c300de056406e856d0b561c64396c857109a409420745ab82b201bc16180dd0ada166439585870e1216542c7896512fa1b7c343866d1e8915b64d890a5139d14f625c8dc489631c648c3878706e625f21feca6113050e360dc924e85870b0c3ae89170a7a01bc281856d10b220341c683f98eba154448b438da0de2592161c75d122e14f40378503058615b2182d0d9130503761d784b121c1022606e806f0112239c0ac838d11e2150428183f9060a214441f90870da6453c46f83ab1fd204fc09a43f9875e11ac23688d90f8a213c85288df20ae455486086d3027e18e43b7438da0e6239c281855906b20e340d988d90e36215c62f83cd25fd0376044806f0e5623a406e83f911b24a0c2f68e2b06b206ca1fcc0dd02b2022447388e908e60e3638283fd11bd03760ac808911ce23a4239806f0a0623c42a0830510a220fc38d914f210e426c46f86d320ae2362044c08911e201bc38d8b3311be463c1ae88ce81130eac005801d0112405c8a5831f029d022604488d711be01bc36f84fd0ec6166439585870e1200642c78013114a223c40680e503e236041b58e9d05160e32044c08911be037459988f081bb022446f850d0ffa022446f806f0a920564474818101ba23ca0c0c5950b1e1a0493040dd8a160eac8a586d30a960ebc38c8749101e229c4549003107e1d9c39686390bda110424a88d881130d6404488f0818715347ce8a1481134294037c3f90186022403781590b2a163c8f8887f0cfa23cc8f888e90cc203720b4cf2f167e230206ec00b003a23740b488de8187022403785150abe16ac45e80c3116a2602061c0891fe222f403783f902b2002c00e8019002615349cc80dd118e2374061818102a2355245ec06f0a9a22f2459c8fd116522f6044806f0a2a15d424e88bd02b216ac45c80c300260fe400c80dd00de02248f8877f02b216542c789730cfa19846bf48bd811201bc28a8159273215d446e846b117a28a40b791f11ec626946558982917b01bc044801307f200649cc80dd02b2051c005801d11ba05440658d549163157c1d784b10a9e3dc243fc0890b2a163c390882d8d024ce22d5c159019600641fc801301ca0db41c4806f011216542c78f550fba22bc2d5901f105a1a1c1c38d710cca2652416c08900de14542af88b48b57022403785150abe0fe42d588b50032004c07281590b2a163c343838716a6273a2d5c0130b1e00641fc80e5011205641d5800b0b2a007468a835d02ae16ac343838716a635444ae814b12a916ae037808923e22672037c3f900de02242d589bf105a0da47f8896d1faa239a416c06f011216ac9cd89be8b5701bc2d583f92262239a2d5c06f07f2239c044892b137605bc1ae8947202a1f547ee8d2c894b0dbc80f88af101a41221fcc06f07f216ac04484a520f24d844df44a5875e12c487089ba87f316ac04483f9094a47c49b089c4894b23748f889a521b21ef4812901f13e2270a1fcc08911ba16ac252815926c220b433085eb13ba0dbc38e83f90f0d20b646e88c713620b140c084ff0f9516ae2528089105a21fc45c815923e225cc23b88dd12ca3d8c45c85150b5521fe00c801301be2262416c06f12da0d5c03780891fe226fc1bf84a5117a056400585950032163c48f80bb015a20b48b2887f136619f4810487f89e6139403788bd011205644fd898508e201b47a7856b133d20b69d284a580de02240ac85950b1e004c25287d912da0dfc7f889bf0d0e07c433683791d22240c1988f088ff306a47ed44a580de022425283af096220b40d487f8905b0ebc2588caf0ff3438483c89ba894b01bc04484a5137e1f662a681a91efd12969b0808882d305440a38dc4820b02b467b406f811205a408284a5118601bc1ac88b880df04143ec83ab094a230c68a806f20b622c2252c013020a00643ec80dd1162159c0ac80cb122a))))) (q (q (q (q (ReplayFast.packedGroup 6 0x34d2410c0051041292668e8e5704963922518c115017528be12c8e6294533c744fdcdb705f6399a4fcc5bd1f3527d6589909093e3171c30549ef9dba3acc124824d0496399c78c80bf1a7d277601c81d6939709446d549c5a1f23a824e1cda31b42095c6ca48138a16204a4e0c2a11282095c12a8d48936738b41d18ef893630d347d549af8da643924d2c58d1f41267e44f899d8f9e05fa4cbc5510a222b12437c5a910dd26561bc913493271d74834498b99160f9a4c4c41b2251261e0d49008930b415c8aa86d3027e248a4c1c54920a21d624aec5611ca63a941278d3292ab0abc1b5910292a343cc399494ba32a2a824a2c2450c6a05f429d453d84b614f249fcdc91ba60c8c6e7493990f2094c12d8e40926f3b6c72682f71d9524ae274862f20f924961988b190e79248e2a491588b4f0e8470342058b4e08147a346ed8dda1b42490c0211a1237d41278dd6922b1544862490f8b8609e47cd4909940a18045474905828a371a17ec6e105f9240e4778e2291ff143403a461f8c3e475247ec003160123d627c8fc291e700148bd48f18a2223a437e873a91df0e84785414982921b8c6da48e98b7616e456248df8e42145461b85b90e85236692a889f1f7a1d62467c50d1f651d562a487470a623f7480181830eaa1daa466c483083643dc87f48c78eee296a3f7c7ef10c908c6118820306a1230e1ad80569183083470d48bf889602ba25ac4af096a0c4c0aa48bd8dd21b8459e48bb96161b7c58248b5842237f2458c03d1de512ce3bb84b291571374934488fa5963a0c1258eb090ff4b2c76c45618ac2095412c824b1c8915862b08d1b0492349a2b0c24d04ae3442259c5bf0965117e2c085830cfd036e009801901b506460c8884c876f1584273845f0a750c9e19381b4857f0afc1db8e4d049639021dbc255049e3a820ddc3f3076d00ce01981ba852313e41484079893201e214cc509053107a61c181e890db00cc90345b389fe444a2d5c5b30b55099e1338f9e90cb0be472540498c4e0122419c4ff22ad1cde36487368d0f0ebc343482999b201ba18cc039063120762a8886c8f533944037476fa26601ba3b3d0a900dd0a9e15782a700ad19ee03790ea8cf319e433d47318eba4342394c3a724011c4638c921c878715441e146f78a1647aa343d31b00dd17ae28092ee86370c6c021814e8b5700cc1dc457d8f0229249d345738b02163439185ff0f521c422b6c16f256d06ee2d9923d037514f60769203146503b601580ed015d143e12b825919f1136617a82f91ced132e2a89312840f472c77e41fd9cc6096468b41fb83f6331473f82071d1507ee26581fb03fa3372265ccd303fe3b5a101c20309963982101c2031c6d132e0fa81f91dad12c61918e5886e3159429d84eb033d08f64a28d9e833313ac29d41599c5e38a43468e2c81874274279906481130dfc06a924e80df05640378089033201bc044823d018605bc25884cb12fa0dc482d89ae86e3142c1d59017027e0dc2265c06f0112030c25883ab0a1e3f5c04444b19fae25b20c0ce0d0646379a061c15900de022411e80c302de06040cc89bb20f626fa0c0c15900de022411e80c303021cac7f784e3096106060c0819907fb2d1c4dd418198f206021fcc5430ded06067ec899e818708f4037872b0b32161c1fc8709272e166411e858700de1cac1fc83ab0e12405c09f854b0a1a1b4c061818107fa15d21ffc74920150ff6044816f00de0564235849507fa22ec45f88c70a0e17b4161871925990ff626583fd07fe261a265c99307ff141c14c43fd89b247521fccf63011208f403781590756452c005801d02a20fe41fe8983028e20cc6c881ad11750fe61d5914b07f2030c8b9850b001600740a8872b164e4a0c2f6846f099605a41ff8a2e82d316542c3816889971b7c0a382991b1a06b446143f980160eac8a5801d02a21cac1fc80c32506132c4e181470bda3702265c00b0756452c00e81510e564a0c0a3913b1b760fcc6e043f98756452c39580c3134a4a0c2f68f3e87df221484d429988e2219211ec23d05320d641af8056847b08f41238996853308f44908298864f153c0d7857a85330064044818b002608f40728159223a0e240c592dc847b02247eb823d06b20224037815912da22c40b6872b0ab21c6c14c88b91e5a2ccc4ab89650a160f34255907521b10a668ea8f630532255a11ec08900de0d6411e910d12e508f6044806f0a06056423990d48333032c9a54089847a0664044806f064e1d9c4cf8cb50dc60d744a34327833208f403789bb064e42944cf4327847a0664037871b13760c9c8658946864f022411e819906aa26ec4b6907907f226fa0ccc08902f20064009853d07de0c9c0ac806f0112132c0cc8179116225f438d90c91622259229ec15900de02242658199095313947ed43ef81be28c2193c15900de022426584e5033212a429e8179116215f458889ef0ada129c285832706d241e41f7453d80de02242548159099606642ca858f0cfa24e471745199e8a14f479544a98112132c250c4f30e7d06662798179116206a40cc8519234a0c9e1d584a120f215b480b83272295128600580131186273c2f5836f1386128404084a9131514660d5817911620eac4be850f8e3642944b29017235e452a265c0890032004c2658385213a45940d480de8997) (ReplayFast.packedGroup 6 0x3d7494541cb80c2072c1aa8894839722740d38a0500c222f41ac8bff0a9222ec60087490afe2ff41aa815316fe05140e586d306ae1dac59c889f015a26722bfc37f06b22ffc1bc915f1e1622a4000907f0afd22760308359154205bc5ff889d20f6300245ec06117f622ec45e8c0091970d745ff48bd86b20d541ab83a317fe054c5bf8b390e9205144f58dad113e0af43e78a0510b6069c0b78aa09177018444ecff117fa0d641aa815316fe1c348ef8904912b054c9128b7e8da31b44539486f8b422e1a3adc5a10c022d9a30cc5150eb61c8446f80110b22071400481c30e861864040822e9063302440bc60117b11dc64f5889d0ee11fae4848aa48afb19842be46d195522a9c85e8aa48cd319a4311886e8d77094477c46718da6248a31dcbb924262efa2f9c46900dd177e2828a83177645041f580c1140913ee59f8b8489df150c465406189f601841aa84ee8b8b02cc88244ef925216ac2e285050f8a47842ef885120fe20fc0bc8567177e1d741d485f317724e6c5dd871b23b23f0484d91a5084217940318b9f09c613bc89e81b88be71d743e2885120fe20fc0bc856726c22eec8ec8fc10bca018c2f9823305aa1e340dc91a8846708dc18882328be72eec7ec8add067624ea2efc369070a40c45df45c592522ef22d5c7c5109a3e34850892915050b2638d925684bb4adc29589ea846b18ec8f1406189f601820e5cd9307420d5c39e89f5145101863e2885120fe19d45c2806112522d6a030c7c510a241fc33a883f109e1fac2a185ab17024ddc5c38ff107021d746148b830e363f6484d884923b23f045b38ad50bca018c8fc8a7302f20ea440b8235046e28140e582a10592018431f80ad04b916ae3e2885120fe19d441f884d0a0a155c48c8b871fe20e046148b83234a262c8ec8fc109c613bc5b385e500c64c42297d273112913ee1ae84fa8a43428454144fb86b21f1442c880d10a241fc33a8b5b09f62b2c5c044fb8f8a214483f8675109a3e347aa8a7320e22e1c9b592db248a2e0a273c5c5100512861b58f0a88cf0d5c78f4465857a02b46974421894242721dbc2c502650ad6290933a843317cc8c1421787d640b450240f9815a03e2099d3ab072904ae23e857081ff46b42908cd681a701b441880fe8193153486240b980b6139c29d83b7013d02c68e685aa80e72d945ae891916c5018645e88ba80bf0354044805f092630c44a1893901a602c48ae84f309ca328c35780732032035402f8493128624e40398060816304b401a812a80e730c416a80730259018604492f900bf02244a1893900c20b3c16a80b11f22035402f8333043102d61298cde81630b3c1b380d509260b541998c31019211947b484fb067e14bc21084e109de0f7436880b119d2319c35d40b19fc2414a030c0d50112250c49c8c3109260ad41b385df00c219c403980b9025101862ef8089056a0d9c06a8943127230c42498491016a01cc0948061016209f410b930e816b02d45718ae512322b7a05ac0b515fe41c457c40b5a0f2439c57d40b186ce0354249812904ee0d9c06a8c31092604a405a8467029e0cfc58e406181aa04a405a80b102660182594c1f50405177e0f98089056a0d9c24985df04f209dc95845df81aa07cc02f80891651017e2ef805f09f52ca60f98333040607cc19981f48ce32b6456d907915a50ad606a849306be0ad412286350ce2119215ac089128624e406a8c3109262ca408a92fd003e00fc24992fd18f20ad419b860f192a08ca63cc35f066631e4328833312b92ca61af80d50112250c49c8c31092604a40398e0113ba0ccc15f835103ea08c24dccda71db60be4765494381aa124c33b8385019124e60e181c9011212445949305127226e416a8333163a250a4dcc1c7038612444dc8367194a19442b04ca580ae24a448e49b986be26e449890e712d126e64a189b921ce26f24dcc36f20f241644dc49398386071408c8115127208cc117860f066d24e62488333260a24e44a1c931128641c44a949398386072458e487992723ac443c824f1cc52ca606a8ca509e2106c5944ca581aa4572651c0d50926119427d85372679034e06a801f026647dc0694089834e0222362c6c51e05186e2c2861a994338c417d8d928d8b399c17b8f1c8c9b1b143264c9b809617449194c9591221b02644c073046530c61d78c308bb7176c6328ea91d0e0a4c7714c6598ca3a4c1418e7c98cb0a041448eb484333acc6b782951d1d07d67338c6504323b740fa8e8e98f30d44639ce6718cb47446714461875a0ebc230806e98ab0cc439e4c378a164b82618c3ad165201ba593cb271b2d30b6257938096ab4bdc7034b539f2e075c01c812696a33aa412b8ec48eeb392459b8e568da31ddc3ba86d09653124c23146d18da219124aecb2912b927167658e5904ae3bfa4aec9c51c99143e4ae850f1bae0954684495d9b9a4bc467f45618ac225725a7c15324412d1e01c8c65239e1cf259fc1451b6d2cf62a984d0911f499c43fc88f10fd2cee3f28ac4966f09241268e72966b092412a8d2a96032c0472b46a78c4e1a9c7d8495d92ba2cd412d8e3c966b344c1288d1e9653446c720824d1cc52c9e4e1824d1b352c6672a8b1918612c769aa8e66963331cc12b8c88960b39346d382f51d95005600a800701752c06754824f1a69298677c8a5b84b6)) (q (ReplayFast.packedGroup 6 0x2f428580fd181a2fbc5ec855b0cda103c1e6933b00ee22a207ec50b20f20e3c5f88bdb1006201c2ac83cd107a20fc83f8c5b24960fd47e040b980da11c407e40a78116072c5dd80a7150602e40c68bb70366177a0c6c1cb0a164acc5d5818d0e364acc5d591890ffa2e7c27184590cba4ce205cc1cb15062efc1be91c50fae1f7483f88af22be2ef405c835d16b502e60a28758814f072c05380b926e6022a0cec5590a162b4423883cd0f7a1fec22983048173072c5dd896312be2efc05c8bb701f31f14428907f107e2134812902f0e32142c1bc8fd90cea47643ac916b064a1c4436385a302821d3c17540b983962eec04581790172449484b875706be2e7c502806d01f21edc83f8ad081f3015c07c937d018a11ac5d5919f09ba032205cc1cb177e2eec0458689177a02e40ce8a0481f3015c15380f8833b1d2438c850b06f22c6c1f79107115220fc83f90110e5e2b443ac9345064a1b7443281e701f70c5c3fa40b9977e2eec5de874902f21c6428581a909222eac3368379210a4ae45cf84e5079a067466b80bd0569027e2a4814511b102461c2838c8117024407d8c030116027c603836f068a02e204fc33b01160b0c04f433b812203ec7eb8aa281f7027c048808b01f60cec5658803204a3fdc1618c0a867703ec04892a5154903ee048808b0ec6142c38d80fa858705e42a7855f070a41dc7b384e309d21c9c62b866681f72b2c158836b1006201c1ef8f8b205e20fc83f832524961d6443286c70bd24b1204fc08b013e2fec3e2885120fe19d405cc35d1701027e048808b00c22ff407d80b902f21d5c2aa81cb070a17b40dc838d1ea60dc40ae841b013d03ee03080910aba2a849488a0481733b3c600409183962ee404580b9177603ec5dd854f17720b0c5df863b1506450c2488b9f01222eaa161c54f0e360ef42518a83173e426c8dd90a081f7281430086d08173072c05340918e320b0c41f909a811702440458c0918060cec83c8c0b1fae2a941c2875d02f226a44d381cb0a9a2b2c158836b100620243fd87b910ee0ef450283b717ae144c24a80fb01722fb21dec1a90952427219dc06117f902e683383d7019219e464283bd0675022e048850b017226844d18c050e363f5c83c90cb1546301c5c081790eba0e141b5906f1006201c817883f20fe0ca419288a523b21d647e0804b0ba20b8c36388650dba050c0a083530fe61fd41ad87990116218a05cc0910a16072c05c83bf02f217b450282c524de3b3c86e8af1181a2e143ae838507522b2c403883f20fe47647e0835b0bca018c16e8232877f4a9455340b98122142c2f785ed140a3f5c9508805100e3f74801883f20fe15f483c92d323b23f042f2806308aa187c502860102f215342af875d070a245c9bc86a10a2612542068411077e13c41ed80b90c611a865b3835b164111562a4825c81f7199423b80c50d42115407d86392025187e7b1861e8eb73f5c83c8aa88bdf152404881cb079e17bc5028fd7037235b42108aa08bdf02442f6c0e70833142c38d8acb05620dac40188071f162544817907f0bde17b419483250eb23f040f2814300e21fbc3d143cf80c2090683c8c008123072c04880a780c22eda048c1cb177602445dc871b165a28141e786d08123072c5dd871b0a162ef45dc896312be2a0c0b7837721421f4c82687d50fae050c0a0883f20fe404484d908723b23f041948325173e1b7436a85e50bce018c0f28865200a1fcc3fa8bab0f4e1e6443180cb00e21064053824101211b467b18b9e8aff11f416188230aed15f650281cb035e42141db8a8e8aef142c03690c68ae3043c771455d83962edc5fe81b312950a8e151882e89f747cc3e443ff86f236e21f7cfe52211072e1ac83ef039613ec1ff8b17210a40a42a692711812300c6058aa517ae1d24846889909ca02f438e8fdb0aee2814241857d17d90ffe1f781cb09f62c5c842854d24e20ffc84684e51fb615dc50284830aba205c602455d8aba1c6c2858571217a0d545b345718ab618045f588a3079a2b4457787bd000246aa1ffc71b210a2a8c5548a8f154e426c442883f204a0b0c8c3922d15350fbe1ac81cb09f62c5c814854d24e20fbc6048c0307fe302a1f7c1cb09f61534938908502de2c5c81483ef140a20c42bf855d8c3e301a1f7c71b210a1d6c2ae8b17093a15c48988c0523260fba2b8cc0716062fc42b885ed079a316c8e14571980e2c0c2378bf089f7072c0d58571093647c41ac885509c63fbc27d83550da113ee0e58571093621542718fef06b247c427d87eb181113ee0e58571093621542718fef06b247c41aa815310de30a427d475b97b644c45ec457186b215c230fc60117b515c63ad81cb035615c45518c0518063fc444e45718eb6072c0d5854d0ae22a9c5528ff11ec6313c37a8aa9151e2a6c23586118e9203fe28483cd0cc21c7407f45718eb6072c0b78571035a28140d5854d1812187c62786f5181a3f3c5f7846b0c2115c60b781ad140a153430f87eb1ec61bd423591310ae22f6a3f5d1311815187e0d68a051fe20e043ae878d1ec6138c38a8bd718ae142430f8bec8eb7072c0d583550eb62a8c44a8c048eb7072c1aa872b035606b43ad87ea90df05bc83d886e8eb71cac0d68a051ec61d6c418489da262301a3f5cf630fd520c64188c04912b16845c0457fa5ae) (ReplayFast.packedGroup 6 0x4d447ac40f5a3e2090400740d1a0f2003e0f380d102ca47c49b0800f183e2e6c162852300da3d8c5f4400f82f24d842b28f63001e05145ca83b716e1003e00786d3124620143df92a1184a2f8a007c81d0a96237425785152112452c47f93050762003c098813702ee13d431883cb07c2172c10b8be3172a01b4284917901ea1f1a10bc549058a0e5410b8805100e14247ee9003124641fc5b8898d1322216c880876d0dce1b6c0b08173046903468f8816511ba05e49b080d1183e0b144e687010a96145482b8be900da11f414d9383017a0f349b68bf881a31c04844813f20ae10440688be288234a8410b88050a12114c1ad8b2a82cb47c49b08411148e4d845209361141e23142a588dd095e05e428a8565103a05dc7b18a27028a15242a584af0a1243340b287cb0a561efc3e1900312463e1c3b686d30d361a64844914b11fe0ec409b906288231c048449361027e1c0482b80d1144d079e9b08c0d03ce2e1c0a28a05082247c4603441181ea1454162851325420edc2918af310062014404854d17b6018c30987fb1fba1ee443b916d092a104442d817f17e20f2c294916283cf28148f89361180e4a84402845306b62d02099c1e701460f3c09982ed140a0184157836f0e3a0e2c4018805205e40947ee885d267e2bb45fd86fb16fe05140bf835f015a2ce2099c0a3079e079c83885dd0c3e1c0435084a5055e415c09946a1a0f228e22eec061140a12945ff41e7879e177417681e68cf31be465f4667895e20742a886459eee4dc20f3c3cf03cd05de391907d1eee05da31dc4af0a5210543aa853a8c6343143b08f7720fa4c222eed3610c75028e3ec80a2848341e404c8c04819f3f74299816d20bd028e0519071079e028c2ee861f0481017e067805e8c3f1c741b79079201e04fc0a284cd171917761e780a304821c741b79393201d14d656584999fa61fb2120c24100c24d9c5bf424180c2232c030877f0481111e7c187c4878b118c03742db86b60b6a051c7d901450bb62b281790d59028e1e780a303ce1d9c9b0863b0df213349998511103a43bc876813f0a6a1d4c4f389bd131e02942a18501236e05fa0f3d3610c760bb41e2915512522e3c0a281e6878b04fc7f48c1903ce0dac1c790570ce22012176d38b0e0204fc82b8fe903cf2f7c068c36b0a1201da051c3cf014615542b2936b02f21d5c4f6863b095e1be426693330a22207487090c5082a10741ae835f00ea01ec982813720fa13d431a83cb06a60da41c7880310161fec47b87c518262f7c5f98665260d02ce24c932a81470f3c9b0863b014605e42578551016624a4341838918262fcc33282b11e363bec1ad81e6814705e431d84af0aa202cc2b580a28167159406a848701fa4c542ee8fde814715940bc863b095e20742a886570cce028c1b49030814715940bc863b095e20742a886570cce141406880cd0166107c051834f0a7503462b281790c7612bc40e85510cae0e2430f81a51ea6040c08880d1088a111c1e285350c6a4de41a9801f05da0d9a30fc63b0a2205740ad86450c62187a333c68318322d246098bf30cca18fc7a0465790e2196a322c13f028a4e2c2658953003d18ee0308c008c631f2c15d8fe91825187e5a0892d1692007c89c84ca8bdf0ec42f7461d827e05fa2aec36b0ab917be20a844082eb05d402f45ed854a0d6c5a2440fa0f22aba1c8c391081d17a605292c08bbf155482545ab8a9a23322bec4830e2503de2a380f68abb4a5c86c451380d64e3c95044f3815a267c4f540f790be03dc41944bd838a070c11744a9907212f2253c6e91829128e33b8f6888e3195c6af4455856228f2229cfdd200611521f7c8450f450f6e24190fe879f051c27f83bf86d601da1dec11f0216493a1c6c42103720df6087833a86e306e42104345870a3d9a19dc73f070a13cc8b24317870a05e41a942eb884e10d429d42b583723862146d1a506d248c20c6c58d0319085e0b290fd254104ce51c813317b9079e1658332831b164c34040fd81aa4112053c5150117127442a4077a24e0592032c0a700ee01947eb8aa480cb01dc0e580650366029c10b85ab15410196053807701160194959836b071e142c3448803100e3e34817883f20fe3d548ec88a502ca3f0454d871b01f6168c0a18559065228140f18c9b094e0fd464883e680cb01943b1835f01260a941ca88031f1a3d545548373068a0d74539406586d61c6c3ad8c0d154e4484032828d19e101de03b81cb0116029c07e892917f903f607e9373181503f683c8c09212e0d7c8928a05054e18745eb407782f203f43ae838526f2022c05380770396063441284210e7e19dc3378673037213cc392806f159a4594322810f019a044436186050bb60d7c3b2418d81fa022c0538077070a1d740bc83a912521a2407d8a050e360dac5ff90cb071e2dfc4018807205e20fc83f832923b23f040f185e500c62bb416a823281fb03f404580a700ee06344948c00831b0dac1a2905906ba2dfa07ec08b014e01dc1e78bff181a26ac4d680f880ef1a2403b8421035203f203bc077212e28143b1835f01c60ae41ca8807107e451c65f40778d1201dc07eca0501f70abc285836b0e364eb41c989551f16200c403902f107e41fc194924b02ca44240f385a301f6219203bc71b092206a42539085257213947a9915d06d2))) (q (q (ReplayFast.packedGroup 6 0x27e007809f00c90c2e1c78f891ea10ae615c937486130e7c2d34305820646ca0ddc5a503750236046853c81db096c07642058eba0c5a013c02704090ba63af8e1e85bb151c2d942db8ce619bc33b806f0b390b1e28583e6858b142c18240ed811a03b2160c5c7097d0ae639592ae855f15242b6429b9ae64b3c077842e829b455418f905681c7018c0b040e1a6521ef2069cfdd256d0346392882c81734534549409f8022152c28684db2751016e008801f813e05142958982802300441e7800f00c9004600f801101a21d5c3b180e70a9614342af83890ffa0d7c0718801057202b41cc402f86120c2c844401f805e05e400880e701a2152c257800f003e0dac02d8c21201a0abc38e8747072243145fa405b801e034400880e7005e007c0bc84af01a6038450a805b019207ac3a3900d1391016e007836b002241e41c78bf7055e031405c401f82f2152c28684af07121ff43ae838508aa43141d48131003e0cdc063831706ce097c7698e7f06463b2a00fc55f0a9612bc0bc875d0a76107420f838526f2245c286814d22c2007c8b2805b1f02316438392a881c3003c83c8c1c81a70044068800f058a43d47b183b717cd00be00880d101ce0e240d78b108023003c0698011148a00bc068936714160384973401180220344017850d0ffa0b0a069c29b002100be00880d10a1a003c14d8a430ffa03442a584af001e41e4522836b071e20143ae801102f20e141d4838908aa431409880d3005e0d6c16e40d38a96034c33888fe85372c340684011801e034414d801107120ba4160401187120ba42868ab31596200c8128ff700222aea14dc0d107120ba400782c115720c4414d89e085834a9416d429b81a2003c47688eb15662ae41b58549071e200c40288070eba1fec801907f05360b1c3328315027e455486182c1046a149c9834315a082248c3d282c08623003c83c8aba85b7003c7eb8ab285630c4c15842c7801e3f5c54e42c1801e3f5c54a42bb91d218520a6c14d09950ac618a90888173201440487b9017226145f342ab8a1a022a14dc49d0a9612bc20d80c9252a05ec2e292c91f4509062a48fdd20061874861401180223e52069c1451415034612080d301a21f14428907f06ba19d400790711731034600780d3182e4d9c068424181a624a40078c1720f23052069c92901a508d654e83cd1529034e00780d31fae2ab2117c52910b5034e007836b136a26dc1e7806501a60e243ae838502f20e3498083a9071e201c83f823517160cdc0a28ed30b62058415583671d5e018c57b8263045d08d61c2836b0bda00be7698e81062a0c44180831303c63b847278ecd1b5221943ef802e843b305c5569131182903d61d683af0be5034e07a80d30f8a2164406884d1f1a003c7aa8acb156503d6069800f181e4a9455640d381ea24a406940f5871203d41b8415f870a128207ac929001e303c06982b106d60e1471183850ae20cea069c00f182e41e49b38c1501a30d745c540a38df2028a067cf7710ce167204cc47d079a444422880e90d160fea008c08b035d003e0088515001e0e242a6808b035e15e2008c011013219e406840a38a2243b42a990930ca21d5c1634099801e00441e780a30132034c0678543099a04fc7e640cf899a04fc9b280ce81c304fc9b240cf819e2adc070835f14d5038695a880b11ee17ac9998a9881a7033c266813f1fae034a067cd150756133437c85530a221c847e88b1f0ea24d04478873b0c4e3f9c19f86ed260a1672051c0a3019e44e426640cf80c2028e05180cf01c20db407a816f15ea42d207ac0e1065e0db41c481b3070e383a070c4cd027e034e9b28ab0819f028c5fd8aa124263002051c0a3099a0c4c7e440a397f62a847aa8f8d10063f441b4838b05760d9459c4011879e003c00880cf1fae034c0518389036a057c1c480f5046a14442b1872126be4c2c3f882410cee1bbc070903f1ac6031446d415f8a220e240af88e311ce1c849af930b04820872069cfd714e6439c55040a381463f5c06980f50a863fa46b6814514ed03d687389d4819f003c1e780cf1fae0a6c07a870102be238c473872104821cc214dc9291541090628886fd0c061cea11ad071042f439c53e40119252004207ad3931fd1004600780d101ea00447eb815f881e2ac2008c389042e4d7c33986770f521c842b18511095e06cc98586ef0dfa40fc0088017003603940af84f507c240ac9118332842f1ea439085630a2212bc380873b0c061cc4008801b02be19ec0f3c67726bd05962a8863708e21f92099d131171d03d600780cf01a203d488b80f5088e439c53b40f59fae034e5558a75028a2abc06986d31246201456540d394ea415c548850905624372067c9291fae0344007838903662aac6f78511095e103c5588721019e0cbc52782c100ba078c16d8dde819f2abc2a48aab0e0237bc28884af0e820d6c531863f256a38544028551019e1ed2051cfd701462a8a068c3cf001e0262051c2b100c2443c550409980c23f5c550400f879e028c099800f05da46c49b0835d23e203449b38099170103463b1835f140a024c05682b908d62e1c0a280d3092a2f6a007c3cf014604cc07a800f01a247c40b292c70e3a0dbc9b3839309ce2e4a0b2d1f1258e1c048a5816507761c741b793ad072612645f0416586e628fc38e85348263) (ReplayFast.packedGroup 6 0x72c2868f650e32051426d80d786f202a2055c145013e02ac0a9870d0572371a055c09f003e2aec7b1939713c2143454a85c91566038462b8a9c813f06ac1e08077969e072a02dc719231d004600780570022016c542800f16ba2f145e3874909922edc2a4807720ae1b4c3b5889f0f9e3ef482b86ef077620742a88511095e15940a2800f12da25a442d816d0c8a17f407183d880ef003c5e3809f17822d745e280ab142e003c5d080d70a1201dc5e340d787960f34064c0fd175902ae0078ba116ba259c4b580ab1789027e0078b5d178a1d242648bb7103a14444b68969013e415c1dd860d092e2c943778409083a224a04fc00f16ba2f143a484c9176e003c5d0850916ba25b44b48bc502f207ac5d683cd00ef156c38e809e80b7003c02d8a8b151a003c53680771ec629fa03bc00f23e22a1c284855b0e92003c38e90cd0d0a14943de9025107a354c3c983cb0cba15f4540405b8a2a003c02d80770ff2280203bc00f23e22d7c2a68b6516c61d242a4892f126224d428a855f00ee054c5ad814701ee1b9406483e3210a035c5ac906707ae3dac22f819b032a065c1bc892b188a13d206bc14709fe12ac330879319ae229c1e98fdd1ee605fc0c1831105b90326007814116ad01de7b1800f23e22d7c3a48b5708fa03fc5ac8077027e050203bc41b09062074257854d126224d428a84cb01ae03ea02dc05b001e03245de84ff095601dc2ad8145001e1c7434287bd0f7e409441e8fdd079644043c0865d0afa47c45d9866117950326064807681c30f3407040c98e92132428a80c90ff22812064c1530e921324007817912c225944b1895f028a14542af91f10a9a2ee40558b9f210a03245d590671ed6117c0cd81970c620de462240c98e3a1d2423b86610f26032445484d3223102ae38e855b028a142461290cd0f7a1efc3d0852502e205cc8128fdd1246207c6a980ab02fd016e03b805b0a2a003c0c287f9143906160a2800f23e23d8c5e58ba70283309493987bc81f714542af81790c61038623e81450cc230943de87bf0ff63f74117845081931d248d687810a5242bc453405b80ee016c2a580c9001e2c3450c8f63142214243a485490a96003c34287bd0f7e409480182410f261db40528317142503262ad800f12261bd4561848f14221c745098509079a027e34280e12199016e03b91f100b6207446e854b095e05142af81791ec6027c06487610ebe198c07d86670cfe4c146e240fb8a2a28b420d848302f2157c2c883dd0c62065c231409f82f21d242a585150abe003c04f8b9d0e3a1e4c3308477114e22a431d907f235a134c342409f8e92156c0a2800f0a12027c4ac895b0e3a1a1486687bd0f7e14940b88173204a20f449182410f0202ae2e983d10db61b9c055865e813f01b407380998cc21a0c6e2881919d9016e8f887490ab60514007897112de1c747b18ba30a12309486687bd00b61494812883d175e1e041e5848322a501de0078bd300ee3efc5df4077801e2f4c007851500ee1fe450f4077801e05148f88bcd0a9615247b18ba90a12309486687bd0f7e1f0c294852b0ff6400c49182411f0e1db436980a50c72452c1ed83b101322ed2008c00f00ee00445e28b5d178e42f45e14077801e29b45458a8d217a2a22008c00f066e004403281531dee1c340a38db48023003c008805680b715243de87bf204a400c49187810eda1b6c334401180b614342a58337001e00442bc807716c22d7c26d88a91fed01de0a2871d06f23c2c0548341033640447598d6f052a0ca2008c05b0a1a152c0078ac900222d8c5b0874906f245ac26d88a880230cdc0a2809f06f201dc166871d001e0044054907f2022136c612816106522e9403181e081531f3445493a28023003c0088a1a813f003c1bc885d0ffe40447de88a916362f3c8fa8a1c80ef003c57190bd15c1016e0078b6517a6007c5e84011801e28745008a1f0a921b847ff400f9fae24a407d800f05e6016c008850b013e298c47088e5054a1c6c1b5906f00ee15744a88315100620140a085a3205e3f740f283250d8e02a43758c2b10f902a60a181410a9221943f98799015205cc0c240fb925203ea16ac635185903ee007836b01f6016c78f8385040a0c04785415f8f5a096c77c40fb82be0a941ca815f054a0bcc008809f0e36201c41f8f512496168c83f8803205e201428587cb21b20dac07d832510ca1b1c3fa87450dd641e46098453083103ee34480110a161f2c0a1880720fe3f0441f8f512496168c401902f013e0dac07d832903c6326c1f683f50e222bec51d82d5093e3bb20afc09f00b62d2483c835d03a9003e494800f02bd016e1af805a82bf057c0f980110e360044285809f20de0dac401880707be0c2c03b902f204a20fc83f8b8f02860ca47fb90d71f821c4407d85a307da326a0afc929013e0044837836b10060f7c8178b8f10ba2b5a02dc92900b60d6c007c09f0022142c0078fd702be05141df415f87120cdc0af8a7487230e14785405b86b624a404f805b07222e3202dc09f00b641e45c742438896090a1c8c14526ca30621c7c3e916390e2e0da8e1886fb141c22c437380de0354618882886e33b5425c8eda86df154440041e583ca0ca21b6c37d08410d9622f85aa863f13f436f84a8813f0f3c04f43178c720f6a18ac71b21e61cba188c1710e51)) (q (ReplayFast.packedGroup 6 0x16fc9ae415f806e057a188c6c924b50bb61238244855700fc00a814f0785099604b826524150a960078a1884c3091c05d421d83b2075c2c190e283cb14c48b84197801e2f020c3c42b110106063778fc482e328747df8a0082cf15f42708c56808f00fc023844882bf420403f415d84c247ba062c45d1ef1030606280c10196284a062c9d7018a2a02099c5850b26196a082cb27138609244e540efa2960eec0708ba681c7151c2a2883b106e1f4444d81870a564a32070d07f1849029e25582dd0bde14b2034d0250ab61c7441e8163184a1e042e9806923ad003601a800c80b31d2405340118022003c02c80e106b22d945ae87570a9e157c00780e302a62d6c0a38c4701de46c40cb8a6d02f2261c29d8a01084e0412077c3371b6d038e3ab854f001e038c17684cd054a29b2071cb110a1a003c2af824716c20cdc26d8ac714da06a40b38a0081c30044123836701c6072c0a3805901c22e3c0a9831106fe0ffa070c24706ce072c0a3854709fe054c099815d1b2606b41d180e11b5a05bc0c187c90f9a3e3483f916702c603bc0af8a0e8267072c0a381530e1a04cc6e38171032e0ae20b8c1cb028e054c0aec1ab1b2504ce5cd90a51731038e008824706ce01640718b8f026629d41bf901b048e0d9c1bf837911dd038e123836716224e5c0d583a10736038c070815d02be02b41bd81971a8204fc3cd415d82de4e5c5cd8a0f055e1f247c691d5189e2df2071cb1103564e5c286854b01c605740af82a50a1a152c2af8247119e1d7c0b3c801275d057e8988a0c82bb2e6c5cc8a0f09b61f3415740e394f6038c53e40a78a5e27aa02dc4c510e10166053805b02a648d402c40a782e2016e02c8359014e016c2888011095e01640a2815d07420cc491288fd23b623f41cb83a112060c54631813b0bc206020aec145048e36dc0af8e6702ba07920afc9f923721cf20aecc8d04ae09541248f191a7e3acc1a789b08193091c72b8d3502be2c02053c01100b2051402d80a7246e0c5470c40a7848e069c1d083a3055636dc76e8255103a3e6c733405b8022016402d8145014e032410e801f0a16408c55740c9982e2ac42d08c18814f004402c805b048e05141bf80a70112069c0379237211a493c0ae80cd01920e7c0b383791b723b8c49e831b029e1eb401e89c0862b364c184831b029e376c01e82551a19059e0088c171832059c609871b0a161524370863f112d03260d3908d09e213941bf924f246e36dc1d2831b029e0b441de81131cce0114671840b1e26073478783f115d1029e008824700b2051405380c9015a0aac1d092371b263e9468642ab9b6e34fc479919a8193032451c4167828a305c60c89bd0e36142c37b888d1f7a059c24f85c525a9032685e8a36814f305c00f8c1880b7016c0a99225028a0e846db405b8a9614341ce824701724e5c2af85791cce0e8c76e89ef04aa0d3c1b78d3e80b3004412383670eae0514007805b178e065c54280a700b20bb45db800f2176032436990ef1781032627f84ab001e065c542871d0ab643643de87bf204a20f47ee83cb22021e4c0644059801e05145e1871d00b21d62053c00f048e0d9c0a28a17015a05fc3e6907f0eb243645e182ed176d016e02d80a700b6051419b8db70556054a16ac255145d016e12383670a9e157c3ab814500b640248d881af02f20bb40a98c470a76109c67b80ad140a10944d790ba80b7051419b831500b612b412380b906ce1d5c286855f06de0afc1a682d480b70514007805b143602b40bf87cd20fe436418b405b80b60c5e03282470a1a147218ac145001e287c5e880ad10250c460998a7482e705cc157430b829e2c72152c13f032d0786243841b25b24312008c01103c20a941858b0702de41ec049430b801e015c9a182cd86b20752152c00f00ae05bc0c58b49161e024c0a28fbf10b6072c3e487cd0a964e5c7c6907f13fe459c612924925462caa0f0c35703c107960a08edc83c300440f281e0845f13345ad41e5801e44c40f2835f16c507960a2819683c300440078b650f2a0d7c5e9413382662e320cbc16f032e464c3e49100832f0dec7af4185a26207520b9d0470f9100460088359001e015c1af801082e3054c59f416d8cc619b45d740d78836430204cd2a9233101de37c815280b341fc06b4011802201dc02c8357160d016604c801100ee01641ab8a6281f723f474b405981f60d5c0b689f702e20cc402c4171834e0dfc04492650d0648e41bc8f0882db0dfc0a291fb06620d440358fe502c105061d18e188133004403b809906ae075204cc0fb217a026207dc3571691027e3c481ca81330d5c5a24077813e01dc04c80e194f629f43a4851523e229dc7b18c4f10aa29bc538846b01fd026604f80770a2a038404c89e3035a3f6a04ccf6323e22ad40738abd028a2a5c0368c4f01322a7a070c09f00ee03ec3a484c903964e5c07091f113be05047b189d882831d2426481cb272e073c2358611189e276a070d1f106ae29947b18c4f14ba038452f40fb86ae29aa03bc1ab207201da055c6630cda2dda04fc09f015629e453d8a7d0a92038c0e58147063d038e53c87190e921524285854b0a1a038c5618a7720ae0eec8aa86d3027e248c53488a70bca203c3038a7081c74e5c4ea850d14f229bc2e48a770afe315c53840ab813e02ac55e8ab900b6) (ReplayFast.packedGroup 6 0x22c28a849d039e0194033809b09c60a3205cc00f1765029e0078bca8137003c5454067801e0e4c5e9402f805e019c2a685150af20e6c1ce91f11ec6315c03783a30c32026a04cc1851655019e2a6802f0a2a15e40d7936100ce159c008406786ba153401785150aea11ac62b91f11ec6003c0338099077e284c50f8611054902662a4800f0a2a315c8f88f630132029c5da8ba907a22efc2ac83cd0a1201b4158816316123f1c3de8525041d029e7b1851518ae47c404c8549014e01660078058814f003c2a685150aea11ac62b91f11ec62ee45d18baf27160ac4380850900da04fc7e3873d0e2a17948c88525161102660078099014e2ea403683d3015a230a053c147001e1d2427988c28133051c27f84ab001e2f345d18baf0ab601b41e6871d2319019e007854d0a2a15d42358c5723e23d8c50e8bcb17662f4c5d38661079a14240368067177a4e2c1588701027e3f1c39e80ef0e2a179441584012321019e00783d7118500be2a68567005e019c2418c570af6138c05380990021029e1cd91a48133315c2708f7d0a9a120c2bd81ab039e106c7b1836124a60c148514067805e3d8c06091c70132019c51189e10a1205bc1ac8a4306aa43345054067813200bc06091c70a9a3d8c05381cf162211ac1d08359073602e42a483550eba1e343c787150e4a1974467813f103203140b781830f921f34033907f184a2f52062ca95153a0edc11a8509184a15643de8c27107902e60e7849b1ec6306c5f2812b1571029e04c802f0182471c7b181cb09fe051c05c876306aa029c0628717153902e601781cb028e026406091c71ec60d645f28bf505322ae204cc02f0182471c037854d1ec6157c06384af039e2c44286849b07420e8c1ac839b017203641aa875d0b9e1e343c787270e4a0aec46788fd103203cc02183110272026429d40f3847230f442589d10b4227a206ccb1107360d6428591c71ec628ac51289e30ab20f341aa875d141a1e340a287590e2a22dc3de851b107902e601780c716220e6c1ac83a30742073c24d850d018215347b180d901e60d543ae878d0f1e1c9c39282bb119e23f440c8357017208e461e884b04620af457540f3805e031c588839b06b20e8c1d081cf093611ac28680c1238e15347b183550eba1e343c787270e4a0aec467813f11fa20641ab865d017208e461e884b046202b40bf87c90f9a019c4118a4d0aee294206cc02f018e2c441cd835907460e840e7849b0a1a03042a68f6306aa1d743c687270e4a0aec467881906ae14342af809301720dbc05682391a5e119415b8afc818f00bc06083590a9a49c40e591c707420d540a9870d029242943f18a7a818b051c05380c510761f44869817f02de02b41ab8a66818b051c419862b05720a645f240c1805e026e2b3806986aa0042017c54d1ec6157c01780690136059c241841b18ae15ec0e7832709ba13842718f7d0336065483b877b06c9026e007809b035e2c440328f63028e0304007809b035e2c44032802f00d215347b180c7018a113497283692462486453f40c7801e0a940638ba28137026c062802e818f01b4007814706ba3fe45af40c58ace0d74008409b805e0b0c034cb17005e126c19387fd0a1a138c7b1800f00ca19441af835d0e7e1d5c02b815321ca1b4c0a3883310761e843e8817f015a0efc50d8a1f14021c640b082ff08260fd412d8dbc805f1534034809b005d030650d8ba517620a64544402f801e01a42a68f63005e06bc588857900ca138c8d280c106d248c40638a88805f01a43ae80d9001e15347b1855f0e7e05e419d834509c613a438a87270a7602f42ba80c5082a11ac102802f00ca12ac27f80c7174a2ec42ac83cd09ae4442063d0a5143a2ecc0ce8ba68137120c62b809b0af500be01780c681b301a458b87fd01374dbc0d740698a9a3d8c2af800f01fe059c241841b18ae15ec0e784dd09c206bc0328f7d01b2026c034845f0b56195c13e835b079e0cdc0b8882701e503fe034800f1ec603fc5e68a1f17a218045d440ff80d2003c7b1856707b61d2407f8a1b17922e945d8847d0cc200443b888c281ff3d8c2b3921700ca073c235801106b6015c3a48241077e03fc15242418e9202b412087bf10ea229c1ee873525261a921eecad117450f6e50e8bcf17962ecc2bf8ba680d3003c24d81cf00ca3d8c2b3801106b6015c1eb83db00d10f5e50e8ba700da0f5a15fc88f057d0f6e39583d9a14a01921ebc0ad07a713fc0a3884302fd0f4609f814719922efa1e7c44104fa110a1e5c00f15050f1600789d68783003c53f43bf801e28421dec4fb055d0eee6ec8e0b05f6373a0b6c16d10d503ce77b870d19c23c440798d3c857b18fc15e80ad1db210dc69743b7952a01b44f0405986b6016402b40ff81fe284a1ccc14714a643621cad1bf0d01029e5058a7916da0a645bc40698a9a126c2b3801117a2156c5e78749177612ac27f80a715120d6c0348bd1035212447c28bb11e0248445d2406980ae1d2427f8549028e12a436c86e5095625d450d80ad02fe1f243e687d120fe20dc45082dd0eda18f403440a7828e15240b781830f9a1f4441b88a1243e029a1c9d2171ec22a2a1c4c14701c502d664e80b519990dae3128640865314148a041bb805206ea192c00f17910c7e28886ef0e750c6e0078968862f0eb41d783c4862b)))) (q (q (q (ReplayFast.packedGroup 6 0x3c054804d004a00bc1aa8bc681530d5402680c5048e00bc054800f1786043c50b80ad001e00bc50b81b9214a34345db814d1742003493d410f86aa003c026802f01522f0c28585490e9201641bc8b1b220e229c45485e5200640443b6885d0c722b7c24f8b1481ef003c4b640a981520d5406240a9801e013402c802f06aa02a450b80f702e6059a07bc0ad005e003c4b6896907322edc380812a81530d54026874900b202a40878166815300bc00780a90da61c0407b8bb6815300bc007896d12d202a45db812ba63a0c4c28884af02f215942a8881d02ee0ba43a085fb0ccd02a60a3871d0a920de458d80a9114e20dc7ee81a8809b003c012812b12320d540b5835b005e015c0b7816117a2034c0268a1e82c300941aa8919025605ac2a0816082d7003c546412b801e0d540bf8919004a0d6c50f8057015a04ac5e883d507122ea40a68bbe8257009448c835502fe287c1aa835b00ae02b43e2812b109e05ac030417f801e05e41aa89190aae0164012897f130206b45e887c502fe21345df849f03d605345da8ba908da0f3464882c4835b00941aa8919035a2efc095c701095e00941aa89190a0a26044bf81790aca01643e28851104607ac9c58551029a20745da831302ee04ac5d441ad80b205fe0a385410f8a213c7ee8f73200644040bf876c825711b41e6812a8353400c991817f8c72051c16e817f076217a20cac9411382296c4d94185938229844a0417196022cd452440659a56096c7244059805e019402c80ef86aa03ba02cc065004a00bc02c8355001e2f1a0b3c02f014f003c5424059805e01941aa8059032d0196012835500ca029c0b1c00f17a5029e1aa806526ee029a032c00f06aa00940b1806482c305bc91d884f1fba434c0b0915082c724642a08bcd06b6015c31f87c5109e3f74801876d0a5644048698161827e4e2c030410f86f64452032c355004a01941928bcd12e225bc07c40658a0a1504032835b00ae18fc97d932280cb2f4438d90c900ca1e7c0a68ba8804b003c01240c989f2378a012c355019200940b1810f005e2a143f18161176d058e01280c902c23fac03041619f9244ac9c541498a221cea087d361004b009446140c986aa043c064802f17862f140a48a8502c21b4c3808869176d05862a4802f25d214441bb90e910c10526017810f01924d845e1410f86aa0d6c02b8025021e1f144278fdd02924d84545414982de45445a5813f27162ef2087c50506b6015c012810f0da61bc437f870102924d84351884d109e3e3480187690c7e058416d935e82930a444b0410f86b6015c01291a30e420cbc7d685050a821a8c426884f10a63e347ee900310ee043c0b0863f02921db42f2852b0e8214445a5852082c3428454341498a8218fc0a4876d0cba1e441b490070ad20f02087c5050d46214c43b884f1fba21343fd91a30e420cbc7d682ef0eba158c017838502f241941d493790cba058408785e50c1205245d18bb912e62d2c8e485292619043e197874109ca3d4c8b281b9021e042411941618a221d042f285ff029225cc33341498c7e0aa434f412b8a2244fc4cb40c9801e1cac1aa80c9118503be0078bc4804b0d5401280c10193003c0128355005e1d74077838502f203241238bc50a86140c0488a1d017a02b415387bb08f611d423f8ba7017207445e540ef804a00bc1aa8bc515822a2a06cc02f036503261d4836d019100961aa875d001e00bc01280d901de2a241c6838502f20ea4064c0c9084103be007802506aa00bc8fc8bc281b3003c5e18a1b037203642108a8881b301c4192800f02de0abc3e48fdd1f1a213c8b391d5197a02f45d884a3174900961aa80d9004a04ac077814881930e14123833b1e3e319408180cd01920812077c75d070a05e49bc90a51fd23f64032813f0da60bbc077906105b6138c8324149805e034c2ab81b310ae4294426885100ca20fc83f91d91f82127c0a683c1058e0fd462d412b81b20d5401781b9158210841e290a507aa01940a683c0804b03641aa8247029200941b684210e7e0cec1a28f1f0e4e040c06a82050d020c1c3138560804b00bc06980e70aae152400781b3150e2354468885718be18fc7ec884d10a204ac36a86dd107e41fc3a580248293003c01781b908422b045438071078903661aa800f005e03640a48a85071a0e140bc875d0752003c01782470ac642945db84af02c20c04102863520b9058600790a5176e12bc12385b10aa214ec31a8eaf1d420a2473c4149805e034a06cc00f0eba1dfc0dc8a17077a332a064c3070191034e0c5939e80e3152406c404d8a9242e4069884e804b21248ec92851f821d6416285e7004a01341f78070825737fc85c4021804238b207fcab5250a2a5a079c24b1d8903be2a892bc81b33d2c4278fdd20060972063cd3f1dba096478c40c5801e230a045c6df2409019e6f382811c0d00be017808b0a2a13dc90d81a9035a12740e7806700ca003c2a38147116e2a22033c02f0116145490d81a9035a12740e7806700ca151c00787e314da1b8c86f406786ba00bc0458515093a073c033806501161454271921b035206b406291a506d2003c9188a88818b022c28a921b035206b40078bd11ec22a22033c067005e022c28a849d039e0f62033c02f0116145490d81ad00ce03060078bce80cf00bc90d81ad0352) (ReplayFast.packedGroup 6 0x5bc04c81830f9a208c09580e113e504ae1e6850907ed030e00780571fe2003203cc00f001a0ab4814400d805e01e400681eb004a07545a285a1160d003603c8025001e015c008800d02562d12006c1eb03aa003c02b802500f2004410c871b216209740178a63001a003c02b8383249e030c8bb81450dee081444382e30fee0bf210ccb07238e296203cc025001e015c026821904d229641ac807884d32b0410cc02521ce2c2a0f5c00f06b2015a0cec00f19f900360078057034e0032095d1c714cd007e0d98e18801b003c0268057001a2c1c00f82cc801b1e240268b2302560034007805713ee01b4671832b04320d42095c04d164609a4179804d001e015c28589f7123a247c159871b0c022b444518b430f7a0d4409581eb009e2cbc567819d01d631c2134c04d001e015c4fb8b2300da0bcc48e891f05661c6c30088a316860d440f5804f165e30e41e685b4848329ac0d5824084bb072c120c00f00ad08ce1508233046908de13491ee80bb01747738eef0d1a3bc202ec05d0d2e1a4477a405d80ba3ba211ace390d2a1a6c79c42338d261a747994231809a0042117ce5b18d5083e6358e3f1881080e6ed9215049237e20ffd14d093e4b0436186050c1507ee2578551016e4aaa0f8c2531d5107a68a68b3a825f376c716825b1a19049e55e8377024d027e04f8202824f442c55e40e5824e04bc22d80e483a306bc4df414386f2050a06bc48101ad06b64888a7a8343477c5c584a717f906260d78b8c82eb325c64784b9188d056e1d683ab0811050e1bb89e482630ddc53a4113809a060207cccef19ce12e465440cd959a4692055c58505e1028e3678302813f380461140919712007c60840758eba01d404f407381b620a2038c16f06ee40ea02ec68b1dd50136873804d001e009402e8a010ace06e43e28851107e41fc038827b15a6030c0489361071a06245b08337059101c6026800f004a24bc4998b6502b60094026800f0ace01740dc87c5109a2d949398b5f126224d403981a1014631d2026d0e7004a0174026875d00e2027e1c192290f1e19dc0989247015501c607c8025009a0e0c9cd87c510a241fc1ac8071172e033486c809e80e303e43e2884f1ee6009403890b70396044c1ea871b253e2daa089c7c5109e3dcc03890b7039603e4012804d07064e6c5b9885120fe01742b3847f0eb204fc089848d1e25044e038804d0eba1f144278f73216e072c0bc808880e300940268383273603e45c8807106ae2c2a07cc025009a0e0c9cd87c516e6214483f883f109a05e41ac875d00ba155c50591d9210e1d647e085a3199e050c07c86890752322c74782c701dd03e650492850f12280a066c3d516dd01361ac804c80ab2c4c30782d300aa171c0ef8b47000607c48a4404d8f8a214483f8505004a0134066868517350336066804d0f8a214483f850502ea1a14012894d129e044c07c8b9682271f14428907f109a4094282871d06f209ec3c38ad90cba044c30782d3090a1b020bac04d0f8a214483f8505004a1a143e2884d204a3fdc5c940cd809a1f14428907f0a0a01740128685141901363e2885120fe141434287c5109e3dcc0128919019a05d40268b99216e072c4288fd920fe1b4c82b917916e101363e2885120fe213c8018fdd0a8609ec56d833116261b4c1ab876b161e14ac0264175804a24640668b9500e20d5c58740cd8f8a214483f850500ba009448c8685141d02ae2338204811312bc48a407990f6075202fc51103590176873802500be003c03c8b6100ba159c3e28851107e41fc7e091d900c6179419b838502f21d74007838d075207ec11b8ad280f34d8402e405f804a01741c1939b00ea069c91f83590aca05e4061909d01121394275805f035d01d61c1939b034e48fc1ac875d0f520b5c4e9922b245207a4913833918521c9406684d500ea173c92d87371911017e2a8862f072a01d202ec5050f8a214483f8685004a017428287c510a241fc055805f001e24cc497807902b703e45b0407983423fa202fd0e7004a01742b3800f00e50176873802500f21f14428907f109e3dcc0d3805f00de0d641bf908d09ca01740ad8b991736254c85b8759082e072c09f84ca82b714148f08b97129e253407c405d834e423427584e506fe0b5c2b292651c46381c198805d0512379a089c66d23c22dea02fc493022613c40ad805e8227035481b817480f3141403c80250f8a214483f80ab26ee044a0d0c00f027e051c1174113801e1a145af40ab801e1a145b24079834e00940bc837f0112068403c85050d061f14717885120fe1a1405540798a0a1a0c0d387c5109a214488c8078815702ac5ca4079817a01bc3fd927312a62df420b866508e6115c71383cd022601e45b841af9fd6072a0d6c84702e6199a0b6c68902d906a60128fa88303009400840b38a2e02ca0bfc1cb079505de38f831e82e71c7c0c04167804a0d9a0b2c0250965058e01288b082c3009451a414d804a3e5a095c35105a6015a087c58b02c903be0ff8c9a818b00945a940b98ec2219a02cc573237d01362a492b6804b0d740178025009a03ba012c059009a00941aa81628153213442790251fba4e343c14059a0e201341aa805912222a2a02cc04d06aa0de438e805902f225ec4be87c5109a213c8128fdd0f061e1c295866d21a602e40f58bbc809b)) (q (ReplayFast.packedGroup 6 0x43c0b8843d00824d1c738843d086e009409c8092809305041ab802501ee03f40458437025e006408280491fea18b47548ebb0d2a3b1a097c6c514520d241a5834702c631bc7d54105811610dc07e814106ae45fc01280190c423acc316865b087a10b421f834d069e22ac2e081cb020a05d428c853b218a158c33e408b81ee05041ab800d004a00bc0b8862d069a0d3c1a38ff50d8a1cf400c812f0aa2072c0c4808b035e2e2a097c12b025e3b7412a8c3f1a8e14ec34e84251a8904be6348e571cde14ec34e84251cd904ae6358c4104aa31fa07ec0f706ae00340a0823b02e210f421f917f004a03f401e8163020a415c5628997029e137c271928f002a00c47f783a5127a069c08a823918e6295a082c02502a503f61ab800d047605c457381cb040e092473b8e6b0972367a07bc14106ae04cc0068025229a099c05f890f0186072c10380e3049603d66a684cf1a85038e7648da509723ae2070cc6d18fa092c61f40dd9cee093c6a640db87460d5c039800c8187154422783b309a102f67e2815281770be470b40999b4e096467a40819b663bfc17c8f1680d70d5c00682591db900761d0850e80370e7c3624017926e271416a8d3d05ee345a004c017001e007402688d31262159c00d8009038a07240a78145036601ac6c483231b0901ce6fc8ddb049e3432037cddb1c1a0bdc718401d805e0072035c017126201ac61b897680db0d7c006406b802e24c400d8009029e2884896897b099a2582027c4d90479007618d801786b2018c00e81c3038a005c47c804f07422d52027c01d002e23e40e181c51651005e00e804f06ae12f40358017074a0da40e1800d038e080a00bc009002e28c2035c1c306ae00340e38170803b0d5c006859b038e070c0e285890392018c00e807300d6222c326806d00de0c8c17b83310e1634a4742406b803a018c2cd858901020cc4000870b00d610fc9828ae6810301cc00e806306ae002400b83a5146212f2039c1c3003600240e48397061501be1ab800d038e002415f406d838e070c0e281c9111619341918e351c66092c687401d86ae00340e181c5039201b403781cd003a0e8449f406f80da00bc4858901009a2324277887b121a4e6c483406d80c600bc1ab800d072e01b4037890107020dfc48684ef119101be0e182a280db070c151890a80d70d5c00681c70386006c00481c91036252417c814f0209018e1cf8140803b070c0e281c9039a397c2588e36803300640178b88803301348fc8a768027003c5ae400b80160d64036800b0aa6004c00789ed11ad004e005801900de0eac00983eb00c6177a009c00f00d601b400587051666255c1ea80f6801701b400983ab001600742a880250e5901561ab800d00aa0e8c09740198026006403989b6803302041ab806d001600649cb80bb013101ce0098073138e013403888ec80e70d64040406d805e01cc0368081001e25941f2802512690206009800f12f101ce07b806d86ae003403681af1376004c4db83fd039616642c38709001600740128157128e077c87d814b106e3674071889b04b61da2036c359001e01bc00583ad12ca1554039876f0132120c7be865900da46ca039c00f01ee013492888d680db15ec031c11b02060c5a02ac357032a0032009c06300aa004c03785950b1e121c2308ff10cfd018e02a801300de121c03191b102d1018e009806f090e0c5c05e83ad01fa003c07b832911ad01568f880130f520dcc007806300aa15ac0e581af1ec2239a02ac05512d9018e00780130f5226042b581d080ab235c27780c28027015400980f723e2018a009c0550a0a01cc06d8013123622e2009c04d00c619ac02a80dd12ae11ec03685670016004c040806f036e121465b40dd81b64da403940db80aa036c007898081b7018c0f3806e80e701cc031806f07560eb41b191e7139d01ce007807300aa013446b407380c6015403980c38ece25f2039c50506ea147c80388ad0f0a197423080f508d602f40c8856e80c701540358063027e0eac0078147028a2594493893480d7003c45c40638026002c031807f00aa003c4b988fb00d601ca031c05500de002c00980c300c6020428b861302b611ac24480f71332141455f40c380aa003c4b989fd00e701cc07b89990f8101ce02a806f0756002c00e88dd253a05444ab847d0906329a02ac3570016161c06180550b2a0d5c00c82450b0e01cc32d80da80e73fc402a80dd00e5036e1ab800b003202ec006818301c101561ab800b003202ec03783af0b2a0eb412280550d0e036c095846880ab16541ab8019048a002c05d800d0b0e0dfc02a80e105a6076c0c1c3a31241015602a86b70d56118202ac59506ae00641228ff10016163c2c3835503be060c1988054830701bc005858f002601fc0f68cc1033a122c3598182833b004c2c781ed001601fc230903d0d4e060e42588b282571aa435880e186ae003400585870ac2030e01281de813301bc1d583af2711024e20e8871088101e69a98dda801b01e40068093033a2c1a049c00d0186015e1798010801b003c02b800d06b207547f8804d00e224645354079801a159c03c80932296030c38080108127003c02b800d1ec647c46278079039e11ac81c81ab272e024c2b383b1018600441968cc90e0204fc39e85e50132090452f8a650c22297204cc5490ec6) (ReplayFast.packedGroup 6 0x1594019818d004a062c3bb85bf027a02241a487e7034a0d2c9b087390222042406a80bd00d21034310868304bd062e11a8179032e0634008826903160a0c135ce4904d63692137c0c3046a00cc0cb8011033e051a135c2fb1d91067e09e8349067e067a061c235032e0044012802f001a06cc63180791b26376c17d8e310eee02243668349069602f406142699cae36b417d8efc84cf0eec2118d908197032c007884114950976008802504ba4c8211ac0250066054c00683370a2208d40a9830f0aa201ea11ac0250066003419b802f046a06cc131d361046108d60cb801100de00940a984c70469097e0498f34846b00340128033066607cc25b81970469097663482f7192d00ce008806d0065091e0068336846b376c0588e2484670a5c71d41d9990631ac17b8c98832710cc44440fd8d9a4d1a068c0fd06a5013e0278e5d01a23c1a0c5cf251cd20bec6dc41479942376a098ce6d1e6e0bec6df40d185f636c2065c02f001e2b7a030c0110a7e0182049c00f012501f66258c4305ea314a03ac0790021006675682f71d91004e6258c5104aa30ba008c025005e051c0098147004a00bc0088ff11716006403a807d14e900660a38025005e00341ac80111fe22dcc5c680d1003101d6012807480fb062c0178147004a00341ac8b8d24c23fbc32e86770e2a04c40b78b750196064c3ea87d706fa3f748088b69055e41b4503807d15ad051e02691f9028d05b60ec873c828f00940b6802506b2051c53d416d801e29b20a3c025005e29d428286a3035e47844288a7d07023fc453c855124ba136a05cc0b904050506007816c80bb01741198699046903be2d283f301dd02b669c8cf705f23532054cdad1da20be477e40919e9a1ba494d4069812205048fc80910282013455b871d0f8a213442790251fba01a409f910122f901a604881410f8a013455b871d0a8601a41bc80a880d302440a0804d028e00640d7800d015a277c9c58ab306ba01a20a3c09121ce0502048c00f028e091c54389110121091e0268090825f091c0974127848e049a04fc247013d096e1238c4c83ff091c0ff41e9848e07a2006c35700190876123821c84a3091c1554133848e04ca122c247264d0906123919a847b091c3d6423b848e2772062c247018908e612389f88433091c4f84217848e482a101c247128907ee1238b46802b091c00a41ef848e231a0f6c2470e9907ae123909083cf091c9da41e1848e0b020efc247063906a612381a883b7091c8a641d9848e42aa0ebc2470c150756123863483a3091c1e141cf848e473a0e6c24724cd07261239276838b091c8bb41c3848e3e420dbc247078d06b612387648357091c8dc41a7848e178a0d0c247061906761238596832f09e4006419584e200320c8c24703bd063613a800c831309bc006418384ee00320bdc273001905e6135800c82ef098c006417584be00320b5c24703b105a612381d682cf091c16c415b859e00320abc6530019054613f800c829f091c0b3414b85960032048c02f0121051e0078bcc8283015c1aa8018825f466c0b188210aa20252048c197025e00940c08ff10122303a097c359032d049e19081e8813f3e4c1e38c4d013d047647e8c7680e318cc07b406980e201a2005c00b03f5033600580cc80bf002c02f410f80160782067c00b019d0416005892481ff002c4c940fd80163dda07bc00b0b3901c6026807080cb2cc498c825100c901c6038899521ce01c40d6885710a241fc41f884d0a8606bc28187190ab61cbc39986d320ae244454b80ff106a0b1c7e0849f14aa0fd41958c8680e301c45a68c19009a049a038c0710301034631f80491e3101c60388025009a085a064c449023a110204fc1e50f2d024e23c8ba1175a11bc5e040338126027c019804902ce09e4012838e817b12bc21c4093812612bc019804902ce09e458e83490696113c6468438813f00cc024816704f228a2049c0330092059c13c802514522c74044c5bf265900ce012803302a5016e017800f01ee2b7a02cc1f3013d00ce00580590a2200cc024816704d609d401280090e7a05dc18a874309da41f4044805a80b301240b38279004a01641d98f490d89016602481670c9609e413e858d0ebe0164068804902ce09f413c864b0ebe01642c6826b04ea19f40498edc81133b741a1810480b31544012802f083602241a4817b02f21b140f78443090e0e2a019c00b0066175c3138059004a00242db89a50b39016600580330bae009400485b70c4e16747bb872500b21e340c68343067e0224386904280b3002c01985d7004a00242db86270b3a1c9405e800b0066175c01280090b6e189c2ce86ef02a500ce01280fd0e6e4ce40128231004a01240b3827900b203f4087858d048e04bc0648f571f760f8c01940c9804a05cc3098011001e018429f80c9151647f40b5412f809216347dc817301ee0602087c58d03e63ee40b98152820b3c2c1418eb281fb01642c6804902ce09e401286c50d9e02f421d928e8067399c0198f0e80b301240b38279004a3d2402c86c481ef003c030853f14950166005804902ce009400484710bb209ac13a80592672176c0128231070d016e012816500b64c92049ceb3050e3c6a045c025005e0682024c00b02820d5c099800d004a002402481650b7e0ecc46393250a22189c314862d0aa2))) (q (q (ReplayFast.packedGroup 6 0x82c6f382892575069e01781b3004a0ccc70c4197805e06cc912801083230ccc39e418f804a02fc01f930e831b087c9dc407b898e130c03d806e83030094131417d9e521a6479341699df234d47728ea9028700b404788bf26b102460a7807680c3054c82b811c80af00440c0818d0122291a011c011001e015c03080228177382405d8d8a827f009409c40d7804a3e9a050c119004102560be80950a76028403240c3895e4c5a00fc02f001a007c00880c30d8a0d1c06b8033004a3d2409f8231071504fe09f8fa702a104fe2c6858502b6052c30b40c381ae00942dc8fbb0e1a1c2c09f84b70186186c0f981059cce02c478740c3805e0f8c061810503e904fe01280d70e1a12dc8df8fbb23823edc1f181f30187399c4368f0e803f0094006802f01861cdc39f801e8187035c3ae80c3024f009409d833f248e1e3206bc01101ae28a2082c00d02b60ad206bc5b9004a02f403687e6807f00fc2de8190819700440078196818300bc5e180d50181020604080cb04b226e202ac0551609032e0ef8cf48133078c065406b91e60bb2014c9c1005204fc0358d4b038a0d04679828f1a8100a6150825904963b1400880031e8600a40218347031d00a612c802503b63ca40c881690b7a3cec78c813d041633ac0148e9a80d72704150813f1a921a3c31180250022000c0ed8d4d1a8616a41d3809903e601ac0c885bd068e351c69c85cd03821b1c69f85f5108a088437188110376327a035c011008601aa04cc01103da01ae1a380ac8097012c0a74055813207f2025c06b000e06fc02583a1017a25740df8007074201541a7802502c6054c646855101ad026612a82571a7501ae00381bf0096053c1d0834712b901760038011029e0e840a1814f0742001c0df804b12b9001e0df804b0022009400181db029e0e8402e81e1020a072c0358099000e09641a3808080d7012c0df814f00ba078408283a1000608e439e806a81330dc404c406b811601ac7a1410580ba078401281db037e053c0f2839b0742012c001855103d6112426884e30836107412282390f1a160433e806900d626cc9a78f3a80bb053c1cd802503b6012c00181bf0012096c0eb85810b0616142de8105034e049c045855103d609444c484e30236469433e805c811706bc04541eb8aa207a2093c1db00d249647f7855109c6049a0d3c02503ae053c02580030b7a06fc0f781a703d63d0a0f7d261198e01a20f5c0031dfa093476441e1829e0e8469f41df9a7a0be469b41c7844607aa003c0110496096400341bf829e06ae1d0804882ff14ec0b582fb188d008e008802f150a2a241f2817e800f0bcc76180071b46076c75b85af03da08e475e802303b63adc09e81ab19a1001e17981db1d6e16bc17c8eb11d5604f46688007035707cc111820b04363af473d8ea507e617441e482a90bed068e6498c7f04ae31aa0acd26102b201a20d0c75701af0d041a380d681bb03747644197805e051450b81971082275a07bc84701ed065e0178110809b013456f4195a36a0d4a0c7cf0505f2370a0bccead1b4a0be476440b59cea3b1c1278d4a80970e8c0a7402390fe21e47588d3b011e00440b08179016a3c3401183a70b4a063c78b87db04123a3402585d1037e08fc0d08eff05ca0b9c201418f82f23c342d28011004a1b4c0c781ed000e02020c7c3f300220e9c0df81f304123a342e883c90bf21b8c36b81bb102208fc422418d8022439c3bf8180831706dc0ca4179804a076c0c4402981e20aa4014416f836e000c589416b98d231ac29d41578022050e1a386c4815700441a3806e800f05a40b58007015504ce11e8005266903f62df843d01f903be1848e18805300a407740f3827a07ea063c1a9006501c60e38070808f15840a840038266053c00180250432077c02380c704161dcc3bc80f31df2009410c800303be011c063820b0ee61de40798d3504a63aa4012821903be011c00180c704161dcc3bc80f318fe31f40ea853a81e703cc1a380f30682050c79082891d35050e0a180b904b230cc1448c3a8287096461a40f3827e0964079413f9a5609346a44133818e0e8401282190006037e6868e2d04b2381a063c0250432000c0634099813236ca001c1ab004a076c09981e70072000c0ef814301bd04ce3bb8025027e04cc227932482871ddc012855108661c340a7860f192a452206fc0250eee011c0d5814f03ce078436585c703b603f4002823d02ae0d4a023c1e700720014001802503b608640ef85330a6e14e40238777069a07843648133088649f424f848502f2053c01281db02de0e94000812701be139414d81a3028624f20bcc02f056505be0128157872e27ba023c1e70a6614dc02340718bae01c209fc0250eee49b40f7413d844208ea088c04d142d036601781b881af0d3405c40d58022003406b804d0f56035206bc00d002221ec2808ba509f22eec01980d901ae2ec206cc00d0022013406a816f11ea0ddc43d818f177604fc8aa899b1749035643d8a88814f047c08a815080ef003c3698011005e003403b80a710d22edc37c8bc514420da49cd818080ef003406a86d3002200940a280d900ee364a06cc01107f205143e28f6f0135035600680d881871b1400840bd963a0042019c1570066030c0bc8025040a08c2044c0110eee013a019c33f005e003413781b90186) (ReplayFast.packedGroup 6 0x147248011004a0064135813b1d6605549dd80a3029100a600f80a5000a18e402380650216048c0ad8029005639246b38ebb0b5a023407687b310e6074c7638d691cfa07e475f8eb30b76101c2eb8d748057023c00f8005014a18e40328243003e0014052863900ca029c07380af0056376a014c01f000a029431c8047021601940538029000a029431c806501ce050c6fc4029803e00140528639008e3ae46bb829d052a3cac6b48e94803f012c0b08039004a007c0ee80290b02386c0334029805a02940b08039007a00a2016c04b0072009400f81dd0b3e220c2ea80a502c200f411280e7009e003c0478033001a0044017805502fa00b405787af0f66205443983b5077212dc02c8f3b0be2013402d40598022189434c86431e7d015601980a5000a05a2027c0a502c2009401c803d0066007c44184450242381c71280e7009600e4012801f03ba167c2c080a502c200f4019802d011e02bc3d988730502386c1b58e9a809700e4012801f03ba160444180a502c200f400680051d520104025800f009e04346b3828b118239f2027c005005e04440da8df88097001401c801f02c23aa407380eb24d6359a020c033014a111200fc0a502c200e401e8005041a007c7548e7d0516359c6fc81090053003406c401f82c202941068039007a00a474382951ad60a4c771801f1c0d00f601281cd002d00a6140824b041a00141428c651aca379c00fc00d005e066c723401b800a1dd459b86ba802f00140148ef903e234d2009c179015a092c054400b840e03e407880f4800b00140368005001a0d040af8025002205dc1a3800b066e2c72005c025000a00341a0815f066e00141a0800d02be05dc00f802502661c3426084c7095e12dc0ba80590209001e0088c9902d60bec6244005800a004c0d48132800b002c0088347000a04cc003801a800b004c1a7834d068200940ea801703ce171c00281c305da3d9c2c981470e161c3c3bc88ab03d1005e0ea8013069e0d341a08347001600940048011002e1de40af88ab007a05742c1858b0b26490406180cf00823dec0648119098e01f201ec3410026005c0af877903aa0d3c1a68347004a083c616924105da20840089281032e025200bc14f0027018c005c017001606a400b80030026061200bc00b0265004e00581330026002c012834102be490411b4013895e005c01e87030de61de4009804109be0682009c0970026098201ec00b029d005e00b803d068e012c0018074807b12bc00187770ef2068c0d04017895e000c1a7800b029e0d1c262877706820d340d180b880274bac03890a68017002c1368359002e004c0278055000600f4045926280ab004c00b83470179013e0058049068e0094008816f1639007601280090039005e009800b0c5a009400483590092005c3278153003b05cc28880f6802f002c00b8025039204ac00e4017801600940e480130e1a055a009c025002e054c0058025002e07241d08013003b002c2a884af069e18b41014017802e000400e803d8016009400181bd2669005e1a3800b004a06dc00b401d868e005e1d080748017002c00b8003003a005c001800b007a0094004801106b20d1c1a0834d163201541d28153009612bc0b984c50a221bf442380ce80170d0401e804f06b2025c017800b074a012c03585650362046c0d6406b807a0d6400583a500960d3403585b900060094004805f02a601fa035c34f005e4c3c35e86c30362071421384350aca06640d2400b8006025c1a7802500120e84035824102a623f40ea8c5d001501ae1a38074807b005c0018185002e00941ac926d046d005e1a38011000e00f404e81c5002e01ac08183a1048212ea035c06b020e1afc0ac406b802209041334017802e004201ec007068e004401e8017803a005a01ec007068e0044035809701020d3c1a68025007a058c12088fd02a6154482b80ab0742021409682eb086249d2042c22d010902ae00381568103001c1a383590022020405583a10096005c04b930f048102ae00380aa8103001c1a3801100d712ec1d08266800f013c099800d004a001c0e3839f00d603140e28080818b0d6400680250d7a07bc04581bd03a10206099800707420e7c00680df018a020206fc06b0266001c012800d03b604d40004081801a099406f4007804a04cc0068359068e0d04008816d074a001c0c3808104721af400688f30385061e0c7826482db04cc1a38011074602ec035c025026600340ce806a809f04cc0068025009e061c1cf816c830f04cc027803f001a0d1c00881870e7a08e404041878266013c012800d0662087201fc00d004a053401f8c54809f04cc1a3800d069e0d3400880250322013c0ec825d030a054c0c389968323006c00841338682057c0c88177029e00940c88177069e04cc87241a7802200bc0d9806e83230d1c00886c5004a0cda0afd39b028d021e012819080ff00440128b1d265a28a2029c037001a009403f808702be014c3ce8721028d065e0088c8118d20bd462341478226010a048c0250665010e0088025005e06cc0218153244901ee01781b3002201ec2668091028d01ee01781b31bb607cc28884b70022009403d40438a2212dc01781b3002200940cb81a703e6010c6ed807b80f6389468a814f0161010e01781b3004a010c0d781cf00ed06be0c68e071c32)) (q (ReplayFast.packedGroup 6 0x2640a5807b03060392003c001001a00bc00181b302be0cfc706801105f201dc71840038006001c0078001001a00bc00580d31509001e0078001001a0354003806d0135001e56080038002003c006806d01810006000814f0eae004401285550006002405f842d0eee004c0448349000e3eac0bf8c968027000c0048001029e1ddc01280bf001602dc3ab801102c6035c09f81d91f55002600580030002053c3ab8005004a439410c80a10035000e012800b0002053c0098009000a000c0328651002900262aa87570012177c0228ef3021d0056000814f000a01943bb802d0eae002c00a836d024e069a00ac001000a01a434181410169004e0018001029e0014032877700761944117802d0aaa1d5c00c8011005e27ec044834902fe106c21284290262024c20682290121000e000814f0016001401281db0006004c3bb8445024a0082009c00b0002005c0a78555004a027c10d81db0eae06343be86550c92072459e8015067e004a00bc36d02250056008802f036602ea009c001004a002406681130045000e0058001029e00940ed85df0eae00640028009002e038463d8003007a195432481c900260d2419f8193019a04a40898ffc80270014009801080030d640128001002a02fc031801f0c9e191c0138041004a00d400e8152804f007c00a864f0002002c0318025017e02dc002804707360e8401a802b1f4e04e40ca401f800200540318025017e06ac0234015800a00e40058001000a009410c814d05a207fc02e8020800300140008031002d0006002802500c605c401e800303b607240db81bd0002072c024820701c605bc125808b1a99002e00c8005004a002400a801f004e00341d1839b07420d640b8803d002e000c02481db0392170c31c80ff037a072c0058056804f036400f4001837a000200fc015003200146868df91972007c06580e901e2358c703802900e6376c0198e2d26b21fa43f08a33004e07dc1098e2a8053005468680191972007c06580f11c0e062400a801f000a4edc0b3821b1c31007e0028025001a0d649db802100e60e7c0c582d30091005600f8029004a007c00680151f4a0e8c1d08359006a086405f8251007e022c02540358022009400d8a29163a10fc07e4029801a00140128021017e38641cf8046803f0014012802f0372007c0148183017e0082014c011004a386403c833f02be0cda00fc02f03720064008802511e6054c7d38241096e05ec0c182011bb601bc05884c71c49006600f8029003200dc70c4019803e006469f4029803e006469f800d004a00d4014821902c202fc079804b009a085c47981d106b2022a026c029001a009405f8005022a0082025c0051d923d0c1268efc805300a4002800d0073006c018c3a3004100a600f80290057004451480d70d8900a621b800d003e009400485bf02ca1ddc0248647007232340188029025e090429c92a700be2082014c11524c9007e014802b003e00341cf80418742011a00dc0050eea006c5a8401f802200a4020801f0056012c08a8078808f00146fc80471bb5012e19f80290082045408b8101004a057c6b18e07067a085496f4041800a009406c8041067e057c19e8227042a319470340478492381a020c02901b200ac00f8074805700949564029805200aa016c005005900a60028025001a0e7c09e8170803f007c0128029066d00de08a80d880530094002800d074204f46fc925f01dd007e0128029003e0cc4030401f805212d401b8025003e00ac7d288fd02a6051c09b85110e421cec27a8405010900ae0128333000a089c110802c80530c640148331005500b60b8802c805700940a9814702be0e1403d4029863200dc002802500120244006839f072e05c41878fa5008e04e40a9811d002a02cc40e80d0803f158c0a34019800a0094052801f00520064006803302a20104113802b01b24eec6318052805700ac00280a5003200cc00f81510082089c00680290022009401781b500f20cfc0af83348057001405280190066007c0a88041044e00a401280fb008200ac0178019001a00a40dc819f003e01d2023c4c702a500ae00280a5003200cc00f8151001a00ac0128041044e021c19e40418032003401480d91c31006600f80a5000a05c406d80188077001406e40398022009403f8b1d003a0fa200cc01f000a029403280c7014a007c00281710052059c108806500721aac05a802b0032093c1194039803e0014052806502e200ac0148039018e006412780d91bb500e6052801f000a05c401480650076089c01c403b80c6059a015c029003e0294002802b02e2019411586b505c2059c01cc359009100ae014801f014a0014006803302a208ac01586af05bd00ae00280a50066007c0a8822b005200ac02880390076101c0414039800a0294019801f02a200e435c8040807300140528033003e0544115800d00520b7a015c005014a00cc00f8151005622d402380391d8e0a7c73e4047800a359c6bf82971ac900e600280a50066007c0a8800d045600a416f86b90d1200e414e8f348073189414e8e750b5a1ec4076402b806600147628f41053a35f2014c02b003e0294002802902e2093c08f8dda805300ac014801f014a00140198151021635f414e8f411ad20a5474d402d80660542015c029003e02940028ec5006605c408f80728033) (ReplayFast.packedGroup 2 0x1028a0042000c003000a0094118875d000e00046db800906d21e343928f49040900060128001048d00260018025072208c2003c18100070004006800b00320094017800300861c840d985630eba1e2c63080071b26054c47988fd0a2222448ed8de709ea))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29590 : (runProg 6 (evenMask 217) (s29590,get4 s29590 0) p29590).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H4_R1.H2 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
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
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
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
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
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
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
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
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1257 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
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
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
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
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1663 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1753 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1777 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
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
  have Z1843 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1844 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1860 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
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
  have Z1996 := (m.sepC 38 (by decide))
  have Z2009 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2199 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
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
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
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
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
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
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2548 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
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
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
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
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4213 := (m.poolC true [14, 31] [16] 0 0 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4233 := (m.poolC true [14, 47] [16] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4329 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4429 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4445 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4461 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4563 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4575 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4617 := (m.poolC true [35, 62] [16] 0 0 (by decide))
  have Z4618 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4677 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4679 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4685 := (m.poolC true [41, 61] [16] 0 0 (by decide))
  have Z4687 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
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
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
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
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5989 := (m.poolC false [3, 27] [40] 0 0 (by decide))
  have Z5997 := (m.poolC false [3, 30] [40] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6025 := (m.poolC false [3, 63] [40] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6061 := (m.poolC false [5, 27] [40] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6245 := (m.poolC false [15, 23] [40] 0 0 (by decide))
  have Z6247 := (m.poolC false [15, 23] [46] 0 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6253 := (m.poolC false [15, 27] [40] 0 0 (by decide))
  have Z6261 := (m.poolC false [15, 30] [40] 0 0 (by decide))
  have Z6263 := (m.poolC false [15, 30] [46] 0 0 (by decide))
  have Z6269 := (m.poolC false [15, 39] [40] 0 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6453 := (m.poolC false [23, 27] [40] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6461 := (m.poolC false [23, 30] [40] 0 0 (by decide))
  have Z6463 := (m.poolC false [23, 30] [46] 0 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [40] 0 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6545 := (m.poolC false [27, 39] [40] 0 0 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6565 := (m.poolC false [27, 63] [40] 0 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [40] 0 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6705 := (m.poolC false [54, 63] [40] 0 0 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h12 h14 h16 h23 h27 h28 h64 h76 h78 h87 h93 h94 h102 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u91 := (R u27 Z1360 27)
  have u29 := (R u93 Z1466 93)
  have u30 := (R u94 Z1519 94)
  have u38 := (R u102 Z1943 102)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u11 := (R u43 (R u27 (R u12 Z522 12) 27) 43)
  have good : Claims4 f s29590 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),Z3613,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1001,Z4828,Z1001,Z1001⟩,⟨Z1863,Z5856,Z1863,Z1863⟩,⟨Z2664,(R Z7337 u16 16),Z2664,Z2664⟩⟩,⟨⟨(R Z189 u76 76),Z3849,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u23 Z1149 23),Z5270,(R u23 Z1149 23),(R u23 Z1149 23)⟩,⟨(R u102 Z2076 102),(R (R Z6530 u64 64) u128 128),(R u102 Z2076 102),(R u102 Z2076 102)⟩,⟨(R Z2836 u87 87),Z7504,(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨Z380,Z4294,Z380,Z380⟩,⟨(R u94 Z1334 94),Z5433,(R u94 Z1334 94),(R u94 Z1334 94)⟩,⟨(R u43 Z2247 43),(R (R Z6922 u16 16) u28 28),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z2988,(R Z7695 u28 28),Z2988,Z2988⟩⟩,⟨⟨(R (R u14 Z693 14) u16 16),Z4588,(R (R u14 Z693 14) u16 16),(R (R u14 Z693 14) u16 16)⟩,⟨(R u93 Z1602 93),Z5639,(R u93 Z1602 93),(R u93 Z1602 93)⟩,⟨(R u113 Z2506 113),(R (R Z7172 u64 64) u128 128),(R u113 Z2506 113),(R u113 Z2506 113)⟩,(R Z3232 u64 64)⟩⟩,⟨⟨⟨Z35,Z3652,Z35,Z35⟩,⟨Z1029,Z4870,Z1029,Z1029⟩,⟨(R u109 Z1930 109),Z5872,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2681,(R Z7374 u16 16),Z2681,Z2681⟩⟩,⟨⟨(R u65 Z239 65),Z3879,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1201,Z5298,Z1201,Z1201⟩,⟨Z2092,(R Z6732 u16 16),Z2092,Z2092⟩,⟨(R Z2864 u64 64),(R Z7568 u28 28),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨Z397,Z4354,Z397,Z397⟩,⟨Z1353,Z5475,Z1353,Z1353⟩,⟨(R u45 Z2306 45),Z6960,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u107 Z3031 107),(R (R Z7814 u64 64) u128 128),(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨Z774,Z4677,Z774,Z774⟩,⟨(R u94 Z1663 94),Z5756,(R u94 Z1663 94),(R u94 Z1663 94)⟩,⟨(R u49 Z2523 49),Z7215,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3339⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3721,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u23 Z1058 23),Z4900,(R u23 Z1058 23),(R u23 Z1058 23)⟩,⟨(R u102 Z1990 102),(R (R Z6100 u64 64) u128 128),(R u102 Z1990 102),(R u102 Z1990 102)⟩,⟨(R Z2757 u38 38),(R Z7413 u28 28),(R Z2757 u38 38),(R Z2757 u38 38)⟩⟩,⟨⟨(R u23 Z308 23),Z4040,(R u23 Z308 23),(R u23 Z308 23)⟩,⟨Z1219,Z5317,Z1219,Z1219⟩,⟨Z2197,Z6793,Z2197,Z2197⟩,⟨(R Z2891 u128 128),Z7627,(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨(R u14 (R u12 Z460 12) 14),Z4449,(R u14 (R u12 Z460 12) 14),(R u14 (R u12 Z460 12) 14)⟩,⟨(R u94 (R u93 Z1494 93) 94),Z5498,(R u94 (R u93 Z1494 93) 94),(R u94 (R u93 Z1494 93) 94)⟩,⟨(R u45 Z2332 45),(R (R Z7015 u64 64) u128 128),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3102,(R (R Z7850 u64 64) u128 128),Z3102,Z3102⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4712,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1772,Z5779,Z1772,Z1772⟩,⟨(R u113 Z2554 113),Z7285,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3434⟩⟩,⟨⟨⟨Z139,Z3773,Z139,Z139⟩,⟨Z1124,Z5216,Z1124,Z1124⟩,⟨Z2043,(R (R (R Z6290 u16 16) u64 64) u128 128),Z2043,Z2043⟩,⟨Z2795,(R Z7448 u28 28),Z2795,Z2795⟩⟩,⟨⟨(R Z350 u87 87),Z4233,(R Z350 u87 87),(R Z350 u87 87)⟩,⟨Z1253,Z5379,Z1253,Z1253⟩,⟨(R u107 Z2228 107),(R Z6846 u28 28),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z2959,Z7665,Z2959,Z2959⟩⟩,⟨⟨(R (R (R u12 (R Z586 u11 11) 12) u16 16) u28 28),Z4566,(R (R (R u12 (R Z586 u11 11) 12) u16 16) u28 28),(R (R (R u12 (R Z586 u11 11) 12) u16 16) u28 28)⟩,⟨(R u94 Z1556 94),Z5614,(R u94 Z1556 94),(R u94 Z1556 94)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z7064 u16 16),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨Z936,Z4781,Z936,Z936⟩,⟨Z1833,Z5812,Z1833,Z1833⟩,⟨(R u113 Z2616 113),(R (R Z7310 u16 16) u28 28),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3491⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3617,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1016,Z4834,Z1016,Z1016⟩,⟨Z1884,Z5860,Z1884,Z1884⟩,⟨Z2669,(R (R Z7343 u16 16) u28 28),Z2669,Z2669⟩⟩,⟨⟨(R Z193 u76 76),Z3860,(R Z193 u76 76),(R Z193 u76 76)⟩,⟨(R u23 Z1153 23),Z5274,(R u23 Z1153 23),(R u23 Z1153 23)⟩,⟨Z2080,(R Z6556 u28 28),Z2080,Z2080⟩,⟨Z2840,(R Z7523 u28 28),Z2840,Z2840⟩⟩,⟨⟨Z384,Z4304,Z384,Z384⟩,⟨(R u94 Z1339 94),Z5439,(R u94 Z1339 94),(R u94 Z1339 94)⟩,⟨(R u43 (R u12 Z2251 12) 43),(R Z6928 u16 16),(R u43 (R u12 Z2251 12) 43),(R u43 (R u12 Z2251 12) 43)⟩,⟨Z2993,(R Z7745 u28 28),Z2993,Z2993⟩⟩,⟨⟨(R (R (R u14 Z697 14) u16 16) u30 30),Z4612,(R (R (R u14 Z697 14) u16 16) u30 30),(R (R (R u14 Z697 14) u16 16) u30 30)⟩,⟨Z1625,Z5643,Z1625,Z1625⟩,⟨(R u113 Z2510 113),(R Z7177 u16 16),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3237⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3680,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1033,Z4883,Z1033,Z1033⟩,⟨(R u102 Z1975 102),Z5997,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u113 Z2712 113),(R (R (R Z7387 u16 16) u64 64) u128 128),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u14 Z255 14),Z3883,(R u14 Z255 14),(R u14 Z255 14)⟩,⟨(R u23 Z1205 23),Z5302,(R u23 Z1205 23),(R u23 Z1205 23)⟩,⟨Z2100,(R (R Z6763 u64 64) u128 128),Z2100,Z2100⟩,⟨Z2869,(R (R Z7577 u64 64) u128 128),Z2869,Z2869⟩⟩,⟨⟨Z402,Z4363,Z402,Z402⟩,⟨(R (R u27 (R Z1385 u11 11) 27) u28 28),Z5479,(R (R u27 (R Z1385 u11 11) 27) u28 28),(R (R u27 (R Z1385 u11 11) 27) u28 28)⟩,⟨(R u45 Z2310 45),Z6969,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R Z3047 u91 91),(R (R Z7829 u64 64) u128 128),(R Z3047 u91 91),(R Z3047 u91 91)⟩⟩,⟨⟨Z812,Z4684,Z812,Z812⟩,⟨(R u49 (R u1 Z1694 1) 49),Z5760,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u49 Z2527 49),Z7230,(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3359⟩⟩,⟨⟨⟨Z88,Z3741,Z88,Z88⟩,⟨Z1096,Z5193,Z1096,Z1096⟩,⟨(R u102 Z1994 102),(R (R Z6232 u64 64) u128 128),(R u102 Z1994 102),(R u102 Z1994 102)⟩,⟨(R u102 Z2768 102),(R (R Z7422 u64 64) u128 128),(R u102 Z2768 102),(R u102 Z2768 102)⟩⟩,⟨⟨(R u23 Z317 23),Z4190,(R u23 Z317 23),(R u23 Z317 23)⟩,⟨Z1238,Z5322,Z1238,Z1238⟩,⟨Z2202,Z6801,Z2202,Z2202⟩,⟨(R u113 Z2921 113),(R (R Z7632 u64 64) u128 128),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u12 Z475 12),Z4458,(R u12 Z475 12),(R u12 Z475 12)⟩,⟨(R u94 (R u93 Z1498 93) 94),Z5502,(R u94 (R u93 Z1498 93) 94),(R u94 (R u93 Z1498 93) 94)⟩,⟨(R u45 (R u14 Z2339 14) 45),(R (R Z7033 u64 64) u128 128),(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,(R u45 Z3108 45)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4726,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1781,Z5783,Z1781,Z1781⟩,⟨(R u113 Z2558 113),(R Z7293 u16 16),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3451⟩⟩,⟨⟨⟨(R u12 Z152 12),Z3794,(R u12 Z152 12),(R u12 Z152 12)⟩,⟨(R u94 Z1129 94),Z5220,(R u94 Z1129 94),(R u94 Z1129 94)⟩,⟨Z2048,(R (R Z6346 u64 64) u128 128),Z2048,Z2048⟩,⟨Z2804,(R (R Z7467 u64 64) u128 128),Z2804,Z2804⟩⟩,⟨⟨Z354,Z4240,Z354,Z354⟩,⟨(R u27 Z1270 27),Z5385,(R u27 Z1270 27),(R u27 Z1270 27)⟩,⟨(R u107 Z2233 107),(R (R Z6873 u64 64) u128 128),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z2965,Z7674,Z2965,Z2965⟩⟩,⟨⟨(R (R (R u12 (R Z590 u11 11) 12) u16 16) u28 28),Z4570,(R (R (R u12 (R Z590 u11 11) 12) u16 16) u28 28),(R (R (R u12 (R Z590 u11 11) 12) u16 16) u28 28)⟩,⟨Z1572,Z5620,Z1572,Z1572⟩,⟨(R Z2456 u64 64),Z7110,(R Z2456 u64 64),(R Z2456 u64 64)⟩,(R (R Z3180 u30 30) u64 64)⟩,⟨⟨(R (R Z983 u87 87) u91 91),Z4786,(R (R Z983 u87 87) u91 91),(R (R Z983 u87 87) u91 91)⟩,⟨Z1843,Z5816,Z1843,Z1843⟩,⟨Z2639,(R Z7320 u16 16),Z2639,Z2639⟩,Z3521⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3632,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1021,Z4859,Z1021,Z1021⟩,⟨Z1888,Z5864,Z1888,Z1888⟩,⟨Z2673,(R (R Z7356 u16 16) u28 28),Z2673,Z2673⟩⟩,⟨⟨Z218,Z3866,Z218,Z218⟩,⟨(R u23 Z1157 23),Z5280,(R u23 Z1157 23),(R u23 Z1157 23)⟩,⟨Z2084,(R (R Z6669 u64 64) u128 128),Z2084,Z2084⟩,⟨Z2846,Z7543,Z2846,Z2846⟩⟩,⟨⟨Z388,Z4330,Z388,Z388⟩,⟨(R u94 Z1344 94),Z5464,(R u94 Z1344 94),(R u94 Z1344 94)⟩,⟨(R u107 Z2271 107),Z6933,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z2997,(R Z7757 u28 28),Z2997,Z2997⟩⟩,⟨⟨(R (R Z749 u11 11) u16 16),Z4619,(R (R Z749 u11 11) u16 16),(R (R Z749 u11 11) u16 16)⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),Z5647,(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨(R u113 Z2514 113),(R Z7186 u16 16),(R u113 Z2514 113),(R u113 Z2514 113)⟩,(R Z3262 u128 128)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3688,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1037,Z4891,Z1037,Z1037⟩,⟨(R u102 Z1982 102),Z6044,(R u102 Z1982 102),(R u102 Z1982 102)⟩,⟨(R u113 Z2719 113),(R (R (R Z7397 u16 16) u64 64) u128 128),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z276,Z3984,Z276,Z276⟩,⟨(R u23 Z1210 23),Z5306,(R u23 Z1210 23),(R u23 Z1210 23)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z6767 u16 16),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2876,(R Z7593 u28 28),Z2876,Z2876⟩⟩,⟨⟨Z406,Z4430,Z406,Z406⟩,⟨Z1457,Z5490,Z1457,Z1457⟩,⟨(R u109 Z2316 109),Z6974,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R Z3076 u28 28),(R (R Z7836 u64 64) u128 128),(R Z3076 u28 28),(R Z3076 u28 28)⟩⟩,⟨⟨(R (R Z825 u76 76) u78 78),Z4692,(R (R Z825 u76 76) u78 78),(R (R Z825 u76 76) u78 78)⟩,⟨Z1731,Z5771,Z1731,Z1731⟩,⟨(R u49 Z2531 49),(R (R Z7247 u64 64) u128 128),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3378⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3760,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1102,Z5204,Z1102,Z1102⟩,⟨Z2017,(R Z6248 u16 16),Z2017,Z2017⟩,⟨(R u102 Z2774 102),Z7429,(R u102 Z2774 102),(R u102 Z2774 102)⟩⟩,⟨⟨Z331,Z4213,Z331,Z331⟩,⟨Z1244,Z5326,Z1244,Z1244⟩,⟨Z2206,Z6814,Z2206,Z2206⟩,⟨Z2942,(R (R Z7642 u64 64) u128 128),Z2942,Z2942⟩⟩,⟨⟨(R (R Z507 u76 76) u78 78),Z4464,(R (R Z507 u76 76) u78 78),(R (R Z507 u76 76) u78 78)⟩,⟨(R u93 Z1504 93),Z5506,(R u93 Z1504 93),(R u93 Z1504 93)⟩,⟨(R u109 (R u102 Z2360 102) 109),Z7045,(R u109 (R u102 Z2360 102) 109),(R u109 (R u102 Z2360 102) 109)⟩,(R u109 Z3134 109)⟩,⟨⟨Z906,Z4768,Z906,Z906⟩,⟨(R u43 Z1793 43),Z5787,(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨(R u49 Z2579 49),(R (R Z7297 u16 16) u28 28),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3458⟩⟩,⟨⟨⟨Z164,Z3816,Z164,Z164⟩,⟨Z1134,Z5240,Z1134,Z1134⟩,⟨Z2056,(R Z6453 u28 28),Z2056,Z2056⟩,⟨Z2816,Z7484,Z2816,Z2816⟩⟩,⟨⟨Z365,Z4248,Z365,Z365⟩,⟨(R Z1304 u91 91),Z5406,(R Z1304 u91 91),(R Z1304 u91 91)⟩,⟨(R u107 Z2239 107),(R Z6885 u16 16),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z2976,Z7679,Z2976,Z2976⟩⟩,⟨⟨(R u45 (R u14 Z625 14) 45),Z4575,(R u45 (R u14 Z625 14) 45),(R u45 (R u14 Z625 14) 45)⟩,⟨(R u23 Z1580 23),Z5624,(R u23 Z1580 23),(R u23 Z1580 23)⟩,⟨Z2476,Z7149,Z2476,Z2476⟩,(R (R Z3184 u30 30) u64 64)⟩,⟨⟨(R (R Z988 u87 87) u91 91),Z4804,(R (R Z988 u87 87) u91 91),(R (R Z988 u87 87) u91 91)⟩,⟨Z1850,Z5842,Z1850,Z1850⟩,⟨Z2647,(R Z7325 u16 16),Z2647,Z2647⟩,Z3559⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3641,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1025,Z4864,Z1025,Z1025⟩,⟨(R u45 Z1905 45),Z5868,(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨Z2677,(R (R (R (R Z7361 u16 16) u28 28) u64 64) u128 128),Z2677,Z2677⟩⟩,⟨⟨(R u65 Z227 65),Z3875,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u23 Z1162 23),Z5284,(R u23 Z1162 23),(R u23 Z1162 23)⟩,⟨(R u102 Z2088 102),(R (R Z6712 u64 64) u128 128),(R u102 Z2088 102),(R u102 Z2088 102)⟩,⟨Z2853,Z7561,Z2853,Z2853⟩⟩,⟨⟨Z393,Z4346,Z393,Z393⟩,⟨Z1348,Z5469,Z1348,Z1348⟩,⟨(R Z2294 u76 76),Z6938,(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨(R u43 Z3005 43),(R (R (R Z7765 u28 28) u64 64) u128 128),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨Z756,Z4664,Z756,Z756⟩,⟨(R u94 Z1653 94),Z5651,(R u94 Z1653 94),(R u94 Z1653 94)⟩,⟨(R u113 Z2518 113),(R Z7192 u28 28),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3325⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3713,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1041,Z4896,Z1041,Z1041⟩,⟨(R u102 Z1986 102),(R Z6063 u28 28),(R u102 Z1986 102),(R u102 Z1986 102)⟩,⟨Z2734,Z7406,Z2734,Z2734⟩⟩,⟨⟨(R u102 Z289 102),Z4012,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨Z1215,Z5310,Z1215,Z1215⟩,⟨Z2175,(R (R (R Z6778 u16 16) u64 64) u128 128),Z2175,Z2175⟩,⟨Z2885,(R (R Z7617 u64 64) u128 128),Z2885,Z2885⟩⟩,⟨⟨(R u65 Z437 65),Z4445,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R (R Z1463 u76 76) u91 91),Z5494,(R (R Z1463 u76 76) u91 91),(R (R Z1463 u76 76) u91 91)⟩,⟨(R u109 Z2327 109),(R (R Z6991 u64 64) u128 128),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3093,Z7843,Z3093,Z3093⟩⟩,⟨⟨(R (R Z829 u76 76) u78 78),Z4702,(R (R Z829 u76 76) u78 78),(R (R Z829 u76 76) u78 78)⟩,⟨(R Z1756 u38 38),Z5775,(R Z1756 u38 38),(R Z1756 u38 38)⟩,⟨(R u113 Z2550 113),(R (R Z7271 u64 64) u128 128),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3395⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3764,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1111,Z5209,Z1111,Z1111⟩,⟨Z2022,(R Z6263 u16 16),Z2022,Z2022⟩,⟨(R u102 Z2780 102),(R Z7434 u28 28),(R u102 Z2780 102),(R u102 Z2780 102)⟩⟩,⟨⟨Z344,Z4220,Z344,Z344⟩,⟨(R Z1248 u87 87),Z5350,(R Z1248 u87 87),(R Z1248 u87 87)⟩,⟨(R u43 Z2222 43),Z6824,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2952,(R Z7648 u28 28),Z2952,Z2952⟩⟩,⟨⟨(R (R Z511 u76 76) u78 78),Z4561,(R (R Z511 u76 76) u78 78),(R (R Z511 u76 76) u78 78)⟩,⟨(R u94 (R u93 Z1549 93) 94),Z5610,(R u94 (R u93 Z1549 93) 94),(R u94 (R u93 Z1549 93) 94)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z7055 u16 16),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,(R u109 Z3143 109)⟩,⟨⟨Z931,Z4775,Z931,Z931⟩,⟨(R u107 Z1818 107),Z5805,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2603 113),(R Z7305 u16 16),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3464⟩⟩,⟨⟨⟨Z180,Z3830,Z180,Z180⟩,⟨(R u94 Z1139 94),Z5244,(R u94 Z1139 94),(R u94 Z1139 94)⟩,⟨Z2066,Z6469,Z2066,Z2066⟩,⟨Z2827,(R Z7491 u28 28),Z2827,Z2827⟩⟩,⟨⟨(R Z374 u16 16),Z4262,(R Z374 u16 16),(R Z374 u16 16)⟩,⟨Z1317,Z5410,Z1317,Z1317⟩,⟨(R u43 Z2243 43),(R Z6917 u16 16),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z2984,(R (R Z7684 u64 64) u128 128),Z2984,Z2984⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4580,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u27 (R u23 Z1590 23) 27),Z5635,(R u27 (R u23 Z1590 23) 27),(R u27 (R u23 Z1590 23) 27)⟩,⟨(R Z2484 u128 128),Z7160,(R Z2484 u128 128),(R Z2484 u128 128)⟩,(R u94 Z3203 94)⟩,⟨⟨Z993,Z4809,Z993,Z993⟩,⟨Z1859,Z5852,Z1859,Z1859⟩,⟨Z2652,(R (R (R Z7331 u16 16) u64 64) u128 128),Z2652,Z2652⟩,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3614,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1002,Z4829,Z1002,Z1002⟩,⟨Z1864,Z5857,Z1864,Z1864⟩,⟨Z2665,(R Z7338 u16 16),Z2665,Z2665⟩⟩,⟨⟨Z190,Z3854,Z190,Z190⟩,⟨(R u23 Z1150 23),Z5271,(R u23 Z1150 23),(R u23 Z1150 23)⟩,⟨(R u102 Z2077 102),(R (R Z6532 u64 64) u128 128),(R u102 Z2077 102),(R u102 Z2077 102)⟩,⟨(R Z2837 u87 87),Z7507,(R Z2837 u87 87),(R Z2837 u87 87)⟩⟩,⟨⟨Z381,Z4296,Z381,Z381⟩,⟨Z1336,Z5434,Z1336,Z1336⟩,⟨(R u43 Z2248 43),(R Z6924 u16 16),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z2989,(R (R (R Z7696 u28 28) u64 64) u128 128),Z2989,Z2989⟩⟩,⟨⟨(R (R (R u14 Z694 14) u16 16) u30 30),Z4600,(R (R (R u14 Z694 14) u16 16) u30 30),(R (R (R u14 Z694 14) u16 16) u30 30)⟩,⟨Z1608,Z5640,Z1608,Z1608⟩,⟨(R u113 Z2507 113),(R Z7173 u16 16),(R u113 Z2507 113),(R u113 Z2507 113)⟩,(R Z3234 u64 64)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3654,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1030,Z4873,Z1030,Z1030⟩,⟨(R u109 Z1931 109),Z5972,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u49 Z2682 49),(R (R (R Z7376 u16 16) u64 64) u128 128),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z244,Z3880,Z244,Z244⟩,⟨(R u23 Z1202 23),Z5299,(R u23 Z1202 23),(R u23 Z1202 23)⟩,⟨Z2093,Z6745,Z2093,Z2093⟩,⟨(R Z2865 u64 64),Z7570,(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨Z398,Z4360,Z398,Z398⟩,⟨(R u27 Z1371 27),Z5476,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R u45 Z2307 45),(R Z6961 u28 28),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R u107 Z3033 107),(R (R Z7816 u64 64) u128 128),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨Z775,Z4679,Z775,Z775⟩,⟨(R u94 Z1665 94),Z5757,(R u94 Z1665 94),(R u94 Z1665 94)⟩,⟨(R u49 Z2524 49),Z7223,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3351⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3722,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1067 u29 29),Z4901,(R Z1067 u29 29),(R Z1067 u29 29)⟩,⟨(R u102 Z1991 102),(R Z6172 u16 16),(R u102 Z1991 102),(R u102 Z1991 102)⟩,⟨(R Z2759 u38 38),Z7415,(R Z2759 u38 38),(R Z2759 u38 38)⟩⟩,⟨⟨Z309,Z4044,Z309,Z309⟩,⟨Z1220,Z5318,Z1220,Z1220⟩,⟨Z2199,Z6794,Z2199,Z2199⟩,⟨(R Z2892 u128 128),Z7628,(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨(R u14 (R u12 Z470 12) 14),Z4450,(R u14 (R u12 Z470 12) 14),(R u14 (R u12 Z470 12) 14)⟩,⟨(R u94 (R u93 Z1495 93) 94),Z5499,(R u94 (R u93 Z1495 93) 94),(R u94 (R u93 Z1495 93) 94)⟩,⟨(R u45 (R u14 Z2333 14) 45),(R (R Z7021 u64 64) u128 128),(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,⟨(R Z3103 u128 128),(R (R Z7851 u64 64) u128 128),(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4716,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u102 Z1774 102),Z5780,(R u102 Z1774 102),(R u102 Z1774 102)⟩,⟨(R u113 Z2555 113),(R (R Z7289 u64 64) u128 128),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3436⟩⟩,⟨⟨⟨Z141,Z3774,Z141,Z141⟩,⟨(R u94 Z1126 94),Z5217,(R u94 Z1126 94),(R u94 Z1126 94)⟩,⟨Z2044,(R (R (R Z6292 u16 16) u64 64) u128 128),Z2044,Z2044⟩,⟨(R u23 Z2796 23),(R Z7449 u28 28),(R u23 Z2796 23),(R u23 Z2796 23)⟩⟩,⟨⟨(R Z351 u87 87),Z4234,(R Z351 u87 87),(R Z351 u87 87)⟩,⟨Z1254,Z5380,Z1254,Z1254⟩,⟨(R u107 Z2229 107),(R (R (R Z6847 u28 28) u64 64) u128 128),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z2962,(R (R Z7666 u64 64) u128 128),Z2962,Z2962⟩⟩,⟨⟨(R (R u12 (R Z587 u11 11) 12) u16 16),Z4567,(R (R u12 (R Z587 u11 11) 12) u16 16),(R (R u12 (R Z587 u11 11) 12) u16 16)⟩,⟨(R u94 Z1558 94),Z5615,(R u94 Z1558 94),(R u94 Z1558 94)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R (R (R Z7067 u16 16) u64 64) u128 128),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3158⟩,⟨⟨(R u27 (R u23 Z941 23) 27),Z4782,(R u27 (R u23 Z941 23) 27),(R u27 (R u23 Z941 23) 27)⟩,⟨Z1837,Z5813,Z1837,Z1837⟩,⟨(R u113 Z2617 113),(R Z7312 u16 16),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3495⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3618,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1017,Z4835,Z1017,Z1017⟩,⟨Z1885,Z5861,Z1885,Z1885⟩,⟨Z2670,(R Z7351 u16 16),Z2670,Z2670⟩⟩,⟨⟨Z194,Z3861,Z194,Z194⟩,⟨(R u23 Z1154 23),Z5275,(R u23 Z1154 23),(R u23 Z1154 23)⟩,⟨Z2081,(R (R (R Z6565 u28 28) u64 64) u128 128),Z2081,Z2081⟩,⟨Z2841,(R Z7526 u28 28),Z2841,Z2841⟩⟩,⟨⟨Z385,Z4306,Z385,Z385⟩,⟨(R u94 Z1340 94),Z5440,(R u94 Z1340 94),(R u94 Z1340 94)⟩,⟨(R u43 (R u12 Z2252 12) 43),(R Z6929 u16 16),(R u43 (R u12 Z2252 12) 43),(R u43 (R u12 Z2252 12) 43)⟩,⟨Z2994,(R (R (R Z7747 u28 28) u64 64) u128 128),Z2994,Z2994⟩⟩,⟨⟨Z724,Z4616,Z724,Z724⟩,⟨(R (R (R Z1646 u16 16) u28 28) u30 30),Z5644,(R (R (R Z1646 u16 16) u28 28) u30 30),(R (R (R Z1646 u16 16) u28 28) u30 30)⟩,⟨(R u113 Z2511 113),(R (R Z7178 u16 16) u28 28),(R u113 Z2511 113),(R u113 Z2511 113)⟩,(R Z3258 u128 128)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3683,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1034,Z4887,Z1034,Z1034⟩,⟨(R u102 Z1976 102),Z6012,(R u102 Z1976 102),(R u102 Z1976 102)⟩,⟨(R u113 Z2713 113),(R (R (R Z7391 u16 16) u64 64) u128 128),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u14 Z258 14),Z3884,(R u14 Z258 14),(R u14 Z258 14)⟩,⟨(R u23 Z1206 23),Z5303,(R u23 Z1206 23),(R u23 Z1206 23)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z6764 u16 16),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2870,Z7584,Z2870,Z2870⟩⟩,⟨⟨Z403,Z4364,Z403,Z403⟩,⟨Z1450,Z5480,Z1450,Z1450⟩,⟨(R u45 Z2311 45),(R (R Z6970 u64 64) u128 128),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3052,(R (R Z7831 u64 64) u128 128),Z3052,Z3052⟩⟩,⟨⟨Z813,Z4685,Z813,Z813⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5768,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2528 49),Z7234,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3363⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3756,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1098,Z5198,Z1098,Z1098⟩,⟨(R u102 Z1995 102),(R Z6236 u16 16),(R u102 Z1995 102),(R u102 Z1995 102)⟩,⟨(R u102 Z2770 102),Z7423,(R u102 Z2770 102),(R u102 Z2770 102)⟩⟩,⟨⟨(R u23 Z320 23),Z4194,(R u23 Z320 23),(R u23 Z320 23)⟩,⟨Z1239,Z5323,Z1239,Z1239⟩,⟨Z2203,Z6806,Z2203,Z2203⟩,⟨(R u113 Z2924 113),(R Z7633 u28 28),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u14 Z478 14),Z4460,(R u14 Z478 14),(R u14 Z478 14)⟩,⟨(R u94 (R u93 Z1499 93) 94),Z5503,(R u94 (R u93 Z1499 93) 94),(R u94 (R u93 Z1499 93) 94)⟩,⟨(R u109 Z2356 109),(R (R Z7035 u64 64) u128 128),(R u109 Z2356 109),(R u109 Z2356 109)⟩,(R u45 Z3113 45)⟩,⟨⟨Z883,Z4728,Z883,Z883⟩,⟨Z1784,Z5784,Z1784,Z1784⟩,⟨Z2575,(R Z7294 u16 16),Z2575,Z2575⟩,Z3452⟩⟩,⟨⟨⟨(R u12 Z158 12),Z3799,(R u12 Z158 12),(R u12 Z158 12)⟩,⟨(R u94 Z1130 94),Z5221,(R u94 Z1130 94),(R u94 Z1130 94)⟩,⟨Z2049,(R (R Z6348 u64 64) u128 128),Z2049,Z2049⟩,⟨(R u23 Z2806 23),(R (R Z7473 u64 64) u128 128),(R u23 Z2806 23),(R u23 Z2806 23)⟩⟩,⟨⟨Z356,Z4242,Z356,Z356⟩,⟨(R Z1279 u29 29),Z5399,(R Z1279 u29 29),(R Z1279 u29 29)⟩,⟨(R u107 Z2234 107),(R (R Z6880 u64 64) u128 128),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z2971,Z7675,Z2971,Z2971⟩⟩,⟨⟨(R (R (R u12 Z591 12) u16 16) u28 28),Z4571,(R (R (R u12 Z591 12) u16 16) u28 28),(R (R (R u12 Z591 12) u16 16) u28 28)⟩,⟨(R u27 (R u23 Z1577 23) 27),Z5621,(R u27 (R u23 Z1577 23) 27),(R u27 (R u23 Z1577 23) 27)⟩,⟨(R Z2457 u16 16),(R (R Z7117 u64 64) u128 128),(R Z2457 u16 16),(R Z2457 u16 16)⟩,(R (R Z3181 u30 30) u64 64)⟩,⟨⟨(R (R Z984 u87 87) u91 91),Z4793,(R (R Z984 u87 87) u91 91),(R (R Z984 u87 87) u91 91)⟩,⟨Z1844,Z5839,Z1844,Z1844⟩,⟨Z2642,(R Z7321 u16 16),Z2642,Z2642⟩,Z3528⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3633,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1022,Z4861,Z1022,Z1022⟩,⟨Z1889,Z5865,Z1889,Z1889⟩,⟨Z2674,(R (R Z7357 u16 16) u28 28),Z2674,Z2674⟩⟩,⟨⟨(R u65 Z221 65),Z3868,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u23 Z1159 23),Z5281,(R u23 Z1159 23),(R u23 Z1159 23)⟩,⟨Z2085,(R (R Z6700 u64 64) u128 128),Z2085,Z2085⟩,⟨Z2847,(R (R Z7545 u64 64) u128 128),Z2847,Z2847⟩⟩,⟨⟨Z389,Z4331,Z389,Z389⟩,⟨(R u94 Z1345 94),Z5466,(R u94 Z1345 94),(R u94 Z1345 94)⟩,⟨(R u107 Z2273 107),Z6934,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z2998,(R (R (R Z7758 u28 28) u64 64) u128 128),Z2998,Z2998⟩⟩,⟨⟨(R Z750 u11 11),Z4620,(R Z750 u11 11),(R Z750 u11 11)⟩,⟨(R (R (R Z1650 u16 16) u28 28) u64 64),Z5648,(R (R (R Z1650 u16 16) u28 28) u64 64),(R (R (R Z1650 u16 16) u28 28) u64 64)⟩,⟨(R u113 Z2515 113),(R (R (R Z7187 u16 16) u64 64) u128 128),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3263⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3707,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1038,Z4892,Z1038,Z1038⟩,⟨(R u102 Z1983 102),Z6046,(R u102 Z1983 102),(R u102 Z1983 102)⟩,⟨(R u113 Z2720 113),Z7398,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u102 Z277 102),Z3988,(R u102 Z277 102),(R u102 Z277 102)⟩,⟨(R u23 Z1211 23),Z5307,(R u23 Z1211 23),(R u23 Z1211 23)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R Z6769 u16 16) u28 28),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2878,(R (R (R Z7596 u28 28) u64 64) u128 128),Z2878,Z2878⟩⟩,⟨⟨(R u1 Z411 1),Z4431,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R (R Z1460 u76 76) u91 91),Z5491,(R (R Z1460 u76 76) u91 91),(R (R Z1460 u76 76) u91 91)⟩,⟨(R u109 Z2317 109),Z6978,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R (R Z3077 u28 28) u64 64),Z7837,(R (R Z3077 u28 28) u64 64),(R (R Z3077 u28 28) u64 64)⟩⟩,⟨⟨(R (R Z826 u76 76) u78 78),Z4696,(R (R Z826 u76 76) u78 78),(R (R Z826 u76 76) u78 78)⟩,⟨(R Z1753 u38 38),Z5772,(R Z1753 u38 38),(R Z1753 u38 38)⟩,⟨(R u49 Z2532 49),(R Z7253 u28 28),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3380⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3761,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1105,Z5205,Z1105,Z1105⟩,⟨Z2018,(R Z6252 u16 16),Z2018,Z2018⟩,⟨(R u102 Z2776 102),Z7430,(R u102 Z2776 102),(R u102 Z2776 102)⟩⟩,⟨⟨Z333,Z4214,Z333,Z333⟩,⟨Z1245,Z5342,Z1245,Z1245⟩,⟨(R u43 Z2212 43),(R Z6819 u28 28),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2946,(R Z7644 u28 28),Z2946,Z2946⟩⟩,⟨⟨(R (R Z508 u76 76) u78 78),Z4466,(R (R Z508 u76 76) u78 78),(R (R Z508 u76 76) u78 78)⟩,⟨(R u93 Z1518 93),Z5507,(R u93 Z1518 93),(R u93 Z1518 93)⟩,⟨(R u109 Z2361 109),Z7047,(R u109 Z2361 109),(R u109 Z2361 109)⟩,(R u109 Z3137 109)⟩,⟨⟨Z907,Z4769,Z907,Z907⟩,⟨(R u43 Z1802 43),Z5788,(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u49 Z2587 49),(R Z7299 u16 16),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3460⟩⟩,⟨⟨⟨Z173,Z3817,Z173,Z173⟩,⟨(R u94 Z1135 94),Z5241,(R u94 Z1135 94),(R u94 Z1135 94)⟩,⟨Z2057,(R Z6456 u28 28),Z2057,Z2057⟩,⟨Z2818,(R (R Z7485 u64 64) u128 128),Z2818,Z2818⟩⟩,⟨⟨Z366,Z4252,Z366,Z366⟩,⟨Z1307,Z5407,Z1307,Z1307⟩,⟨(R u107 Z2240 107),(R (R Z6900 u64 64) u128 128),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z2978,(R (R Z7681 u64 64) u128 128),Z2978,Z2978⟩⟩,⟨⟨(R u45 (R u14 Z627 14) 45),Z4576,(R u45 (R u14 Z627 14) 45),(R u45 (R u14 Z627 14) 45)⟩,⟨(R u23 Z1581 23),Z5632,(R u23 Z1581 23),(R u23 Z1581 23)⟩,⟨Z2479,(R (R Z7151 u64 64) u128 128),Z2479,Z2479⟩,(R u94 Z3191 94)⟩,⟨⟨Z989,Z4806,Z989,Z989⟩,⟨Z1853,Z5846,Z1853,Z1853⟩,⟨Z2648,(R Z7327 u16 16),Z2648,Z2648⟩,Z3560⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3642,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1026,Z4865,Z1026,Z1026⟩,⟨(R u109 (R u102 Z1918 102) 109),Z5869,(R u109 (R u102 Z1918 102) 109),(R u109 (R u102 Z1918 102) 109)⟩,⟨Z2678,(R Z7370 u16 16),Z2678,Z2678⟩⟩,⟨⟨(R u65 Z231 65),Z3876,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u23 Z1163 23),Z5292,(R u23 Z1163 23),(R u23 Z1163 23)⟩,⟨(R u102 Z2089 102),(R Z6715 u16 16),(R u102 Z2089 102),(R u102 Z2089 102)⟩,⟨Z2856,(R (R Z7563 u64 64) u128 128),Z2856,Z2856⟩⟩,⟨⟨Z394,Z4348,Z394,Z394⟩,⟨(R u94 Z1350 94),Z5470,(R u94 Z1350 94),(R u94 Z1350 94)⟩,⟨(R u45 Z2298 45),Z6942,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u43 (R u27 Z3009 27) 43),(R (R (R Z7767 u28 28) u64 64) u128 128),(R u43 (R u27 Z3009 27) 43),(R u43 (R u27 Z3009 27) 43)⟩⟩,⟨⟨Z758,Z4668,Z758,Z758⟩,⟨(R u94 Z1654 94),Z5652,(R u94 Z1654 94),(R u94 Z1654 94)⟩,⟨(R u113 Z2519 113),Z7198,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3327⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3715,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1042,Z4897,Z1042,Z1042⟩,⟨(R u102 Z1987 102),Z6070,(R u102 Z1987 102),(R u102 Z1987 102)⟩,⟨Z2736,(R (R Z7410 u64 64) u128 128),Z2736,Z2736⟩⟩,⟨⟨(R Z294 u78 78),Z4016,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1216,Z5311,Z1216,Z1216⟩,⟨Z2177,Z6779,Z2177,Z2177⟩,⟨(R Z2887 u128 128),(R (R Z7622 u64 64) u128 128),(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨(R u65 Z440 65),Z4446,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R (R Z1464 u76 76) u91 91),Z5495,(R (R Z1464 u76 76) u91 91),(R (R Z1464 u76 76) u91 91)⟩,⟨(R u109 Z2328 109),(R Z6997 u28 28),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R Z3099 u128 128),(R (R Z7845 u64 64) u128 128),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4704,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u102 Z1768 102),Z5776,(R u102 Z1768 102),(R u102 Z1768 102)⟩,⟨(R u113 Z2551 113),Z7276,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3399⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3765,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1114,Z5212,Z1114,Z1114⟩,⟨Z2029,(R Z6269 u16 16),Z2029,Z2029⟩,⟨Z2782,Z7440,Z2782,Z2782⟩⟩,⟨⟨(R Z347 u87 87),Z4226,(R Z347 u87 87),(R Z347 u87 87)⟩,⟨(R Z1249 u87 87),Z5351,(R Z1249 u87 87),(R Z1249 u87 87)⟩,⟨(R u43 (R Z2225 u11 11) 43),(R (R Z6828 u64 64) u128 128),(R u43 (R Z2225 u11 11) 43),(R u43 (R Z2225 u11 11) 43)⟩,⟨Z2953,(R Z7650 u28 28),Z2953,Z2953⟩⟩,⟨⟨(R u107 Z551 107),Z4563,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u94 (R u93 Z1550 93) 94),Z5611,(R u94 (R u93 Z1550 93) 94),(R u94 (R u93 Z1550 93) 94)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z7056 u16 16),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,(R u109 Z3145 109)⟩,⟨⟨Z932,Z4777,Z932,Z932⟩,⟨(R u107 Z1819 107),Z5806,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2605 113),(R (R (R Z7306 u16 16) u64 64) u128 128),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3465⟩⟩,⟨⟨⟨Z183,Z3831,Z183,Z183⟩,⟨Z1140,Z5245,Z1140,Z1140⟩,⟨Z2067,Z6476,Z2067,Z2067⟩,⟨Z2830,Z7497,Z2830,Z2830⟩⟩,⟨⟨(R Z377 u16 16),Z4276,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1327,Z5411,Z1327,Z1327⟩,⟨(R u43 Z2244 43),(R Z6918 u16 16),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z2985,(R (R Z7686 u64 64) u128 128),Z2985,Z2985⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4582,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u27 Z1591 27),Z5636,(R u27 Z1591 27),(R u27 Z1591 27)⟩,⟨(R Z2485 u128 128),Z7164,(R Z2485 u128 128),(R Z2485 u128 128)⟩,(R u94 Z3204 94)⟩,⟨⟨Z995,Z4810,Z995,Z995⟩,⟨Z1860,Z5853,Z1860,Z1860⟩,⟨Z2659,(R (R Z7333 u16 16) u28 28),Z2659,Z2659⟩,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3615,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1005,Z4832,Z1005,Z1005⟩,⟨Z1873,Z5858,Z1873,Z1873⟩,⟨Z2667,(R Z7339 u16 16),Z2667,Z2667⟩⟩,⟨⟨(R Z191 u76 76),Z3858,(R Z191 u76 76),(R Z191 u76 76)⟩,⟨(R u23 Z1151 23),Z5272,(R u23 Z1151 23),(R u23 Z1151 23)⟩,⟨(R u102 Z2078 102),(R Z6538 u28 28),(R u102 Z2078 102),(R u102 Z2078 102)⟩,⟨(R Z2838 u87 87),Z7510,(R Z2838 u87 87),(R Z2838 u87 87)⟩⟩,⟨⟨Z382,Z4300,Z382,Z382⟩,⟨Z1337,Z5437,Z1337,Z1337⟩,⟨(R u43 (R u12 Z2249 12) 43),(R Z6925 u16 16),(R u43 (R u12 Z2249 12) 43),(R u43 (R u12 Z2249 12) 43)⟩,⟨Z2991,(R (R Z7729 u64 64) u128 128),Z2991,Z2991⟩⟩,⟨⟨(R (R (R u14 Z695 14) u16 16) u30 30),Z4604,(R (R (R u14 Z695 14) u16 16) u30 30),(R (R (R u14 Z695 14) u16 16) u30 30)⟩,⟨(R u93 Z1614 93),Z5641,(R u93 Z1614 93),(R u93 Z1614 93)⟩,⟨(R u113 Z2508 113),(R Z7174 u16 16),(R u113 Z2508 113),(R u113 Z2508 113)⟩,(R Z3235 u64 64)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3656,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1031,Z4874,Z1031,Z1031⟩,⟨(R u102 Z1972 102),Z5984,(R u102 Z1972 102),(R u102 Z1972 102)⟩,⟨(R u49 Z2688 49),(R (R (R Z7382 u16 16) u64 64) u128 128),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z247,Z3881,Z247,Z247⟩,⟨(R u23 Z1203 23),Z5300,(R u23 Z1203 23),(R u23 Z1203 23)⟩,⟨Z2094,(R Z6748 u16 16),Z2094,Z2094⟩,⟨(R Z2866 u64 64),Z7574,(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨Z399,Z4361,Z399,Z399⟩,⟨(R (R u27 (R Z1383 u11 11) 27) u28 28),Z5477,(R (R u27 (R Z1383 u11 11) 27) u28 28),(R (R u27 (R Z1383 u11 11) 27) u28 28)⟩,⟨(R u45 Z2308 45),Z6963,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R u107 Z3037 107),(R (R Z7817 u64 64) u128 128),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨Z776,Z4680,Z776,Z776⟩,⟨(R Z1676 u128 128),Z5758,(R Z1676 u128 128),(R Z1676 u128 128)⟩,⟨(R u49 Z2525 49),(R (R Z7226 u64 64) u128 128),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3352⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3724,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1091 u87 87),Z4902,(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨(R u102 Z1992 102),Z6202,(R u102 Z1992 102),(R u102 Z1992 102)⟩,⟨Z2762,Z7419,Z2762,Z2762⟩⟩,⟨⟨(R u23 Z310 23),Z4046,(R u23 Z310 23),(R u23 Z310 23)⟩,⟨Z1221,Z5320,Z1221,Z1221⟩,⟨Z2200,(R Z6796 u28 28),Z2200,Z2200⟩,⟨Z2893,(R (R Z7629 u64 64) u128 128),Z2893,Z2893⟩⟩,⟨⟨(R u14 (R u12 Z471 12) 14),Z4451,(R u14 (R u12 Z471 12) 14),(R u14 (R u12 Z471 12) 14)⟩,⟨(R u94 (R u93 Z1496 93) 94),Z5500,(R u94 (R u93 Z1496 93) 94),(R u94 (R u93 Z1496 93) 94)⟩,⟨(R u45 Z2335 45),(R (R Z7026 u64 64) u128 128),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R Z3104 u128 128),(R (R Z7852 u64 64) u128 128),(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4720,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u102 Z1775 102),Z5781,(R u102 Z1775 102),(R u102 Z1775 102)⟩,⟨(R u113 Z2556 113),(R (R Z7291 u64 64) u128 128),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3437⟩⟩,⟨⟨⟨(R u12 Z146 12),Z3782,(R u12 Z146 12),(R u12 Z146 12)⟩,⟨Z1127,Z5218,Z1127,Z1127⟩,⟨Z2046,Z6304,Z2046,Z2046⟩,⟨(R u23 Z2797 23),(R Z7451 u28 28),(R u23 Z2797 23),(R u23 Z2797 23)⟩⟩,⟨⟨(R Z352 u87 87),Z4235,(R Z352 u87 87),(R Z352 u87 87)⟩,⟨(R u27 Z1257 27),Z5381,(R u27 Z1257 27),(R u27 Z1257 27)⟩,⟨(R u107 Z2230 107),(R (R Z6862 u64 64) u128 128),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z2963,(R (R Z7672 u64 64) u128 128),Z2963,Z2963⟩⟩,⟨⟨(R (R (R u12 (R Z588 u11 11) 12) u16 16) u28 28),Z4568,(R (R (R u12 (R Z588 u11 11) 12) u16 16) u28 28),(R (R (R u12 (R Z588 u11 11) 12) u16 16) u28 28)⟩,⟨(R u94 Z1563 94),Z5616,(R u94 Z1563 94),(R u94 Z1563 94)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R (R Z7094 u64 64) u128 128),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3163⟩,⟨⟨(R u27 (R u23 Z953 23) 27),Z4783,(R u27 (R u23 Z953 23) 27),(R u27 (R u23 Z953 23) 27)⟩,⟨Z1838,Z5814,Z1838,Z1838⟩,⟨Z2628,(R Z7316 u16 16),Z2628,Z2628⟩,Z3496⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3619,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1018,Z4836,Z1018,Z1018⟩,⟨Z1886,Z5862,Z1886,Z1886⟩,⟨Z2671,(R (R (R Z7352 u16 16) u64 64) u128 128),Z2671,Z2671⟩⟩,⟨⟨(R u1 Z195 1),Z3863,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u23 Z1155 23),Z5276,(R u23 Z1155 23),(R u23 Z1155 23)⟩,⟨Z2082,(R (R (R Z6568 u28 28) u64 64) u128 128),Z2082,Z2082⟩,⟨Z2843,(R Z7527 u28 28),Z2843,Z2843⟩⟩,⟨⟨Z386,Z4310,Z386,Z386⟩,⟨Z1342,Z5441,Z1342,Z1342⟩,⟨(R u107 Z2269 107),(R (R (R Z6931 u16 16) u64 64) u128 128),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z2995,(R Z7750 u28 28),Z2995,Z2995⟩⟩,⟨⟨(R (R Z746 u11 11) u16 16),Z4617,(R (R Z746 u11 11) u16 16),(R (R Z746 u11 11) u16 16)⟩,⟨(R (R (R Z1647 u28 28) u30 30) u64 64),Z5645,(R (R (R Z1647 u28 28) u30 30) u64 64),(R (R (R Z1647 u28 28) u30 30) u64 64)⟩,⟨(R u113 Z2512 113),(R Z7183 u16 16),(R u113 Z2512 113),(R u113 Z2512 113)⟩,(R Z3260 u128 128)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3684,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1035,Z4889,Z1035,Z1035⟩,⟨(R u102 Z1979 102),(R (R Z6025 u64 64) u128 128),(R u102 Z1979 102),(R u102 Z1979 102)⟩,⟨(R u113 Z2714 113),(R (R (R Z7394 u16 16) u64 64) u128 128),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u14 Z261 14),Z3885,(R u14 Z261 14),(R u14 Z261 14)⟩,⟨(R u23 Z1208 23),Z5304,(R u23 Z1208 23),(R u23 Z1208 23)⟩,⟨(R u45 (R u43 Z2114 43) 45),(R Z6765 u16 16),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨Z2872,(R (R Z7587 u64 64) u128 128),Z2872,Z2872⟩⟩,⟨⟨Z404,Z4366,Z404,Z404⟩,⟨Z1452,Z5488,Z1452,Z1452⟩,⟨(R u45 Z2312 45),Z6971,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R Z3073 u64 64),Z7833,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z823,Z4687,Z823,Z823⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5769,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2529 49),(R (R Z7237 u64 64) u128 128),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3372⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3758,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1099,Z5199,Z1099,Z1099⟩,⟨Z1996,(R Z6245 u16 16),Z1996,Z1996⟩,⟨Z2771,(R Z7424 u28 28),Z2771,Z2771⟩⟩,⟨⟨Z328,Z4196,Z328,Z328⟩,⟨Z1240,Z5324,Z1240,Z1240⟩,⟨Z2204,(R Z6808 u28 28),Z2204,Z2204⟩,⟨(R u113 Z2928 113),Z7635,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z505,Z4461,Z505,Z505⟩,⟨(R u94 (R u93 Z1500 93) 94),Z5504,(R u94 (R u93 Z1500 93) 94),(R u94 (R u93 Z1500 93) 94)⟩,⟨(R u109 (R u102 Z2357 102) 109),(R (R Z7036 u64 64) u128 128),(R u109 (R u102 Z2357 102) 109),(R u109 (R u102 Z2357 102) 109)⟩,(R u45 Z3117 45)⟩,⟨⟨Z894,Z4730,Z894,Z894⟩,⟨(R u43 Z1789 43),Z5785,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2576 49),(R Z7295 u16 16),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3454⟩⟩,⟨⟨⟨(R u12 Z159 12),Z3800,(R u12 Z159 12),(R u12 Z159 12)⟩,⟨Z1131,Z5237,Z1131,Z1131⟩,⟨Z2054,(R (R Z6446 u64 64) u128 128),Z2054,Z2054⟩,⟨(R u23 Z2807 23),(R (R Z7478 u64 64) u128 128),(R u23 Z2807 23),(R u23 Z2807 23)⟩⟩,⟨⟨Z357,Z4244,Z357,Z357⟩,⟨(R u93 Z1286 93),Z5403,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u107 Z2236 107),(R (R Z6882 u64 64) u128 128),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z2973,(R (R Z7677 u64 64) u128 128),Z2973,Z2973⟩⟩,⟨⟨Z618,Z4572,Z618,Z618⟩,⟨(R u27 Z1578 27),Z5622,(R u27 Z1578 27),(R u27 Z1578 27)⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z7129 u28 28),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,(R (R Z3182 u30 30) u64 64)⟩,⟨⟨(R Z985 u87 87),Z4800,(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1847,Z5840,Z1847,Z1847⟩,⟨Z2645,(R (R Z7322 u16 16) u28 28),Z2645,Z2645⟩,Z3551⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3635,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1023,Z4862,Z1023,Z1023⟩,⟨Z1890,Z5866,Z1890,Z1890⟩,⟨Z2675,(R (R Z7358 u16 16) u28 28),Z2675,Z2675⟩⟩,⟨⟨(R u65 Z225 65),Z3873,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u23 Z1160 23),Z5282,(R u23 Z1160 23),(R u23 Z1160 23)⟩,⟨(R u102 Z2086 102),(R (R Z6705 u64 64) u128 128),(R u102 Z2086 102),(R u102 Z2086 102)⟩,⟨Z2850,(R (R Z7551 u64 64) u128 128),Z2850,Z2850⟩⟩,⟨⟨Z390,Z4332,Z390,Z390⟩,⟨(R u94 Z1346 94),Z5467,(R u94 Z1346 94),(R u94 Z1346 94)⟩,⟨(R u107 Z2274 107),Z6935,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z2999,(R (R (R Z7762 u28 28) u64 64) u128 128),Z2999,Z2999⟩⟩,⟨⟨Z752,Z4652,Z752,Z752⟩,⟨(R (R (R (R Z1651 u16 16) u28 28) u30 30) u64 64),Z5649,(R (R (R (R Z1651 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1651 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u113 Z2516 113),Z7189,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3317⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3708,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1039,Z4893,Z1039,Z1039⟩,⟨(R u102 Z1984 102),Z6048,(R u102 Z1984 102),(R u102 Z1984 102)⟩,⟨(R u113 Z2726 113),Z7399,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z285,Z3990,Z285,Z285⟩,⟨Z1212,Z5308,Z1212,Z1212⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z6771 u16 16),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2879,(R (R Z7611 u64 64) u128 128),Z2879,Z2879⟩⟩,⟨⟨(R u1 Z414 1),Z4432,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z1461 u91 91),Z5492,(R Z1461 u91 91),(R Z1461 u91 91)⟩,⟨(R u109 Z2325 109),(R (R Z6981 u64 64) u128 128),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R (R Z3078 u28 28) u64 64),(R (R Z7841 u64 64) u128 128),(R (R Z3078 u28 28) u64 64),(R (R Z3078 u28 28) u64 64)⟩⟩,⟨⟨(R Z827 u78 78),Z4698,(R Z827 u78 78),(R Z827 u78 78)⟩,⟨(R Z1754 u38 38),Z5773,(R Z1754 u38 38),(R Z1754 u38 38)⟩,⟨Z2548,(R Z7255 u28 28),Z2548,Z2548⟩,Z3392⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3762,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1107,Z5206,Z1107,Z1107⟩,⟨Z2020,(R (R Z6253 u16 16) u28 28),Z2020,Z2020⟩,⟨(R u102 Z2777 102),Z7432,(R u102 Z2777 102),(R u102 Z2777 102)⟩⟩,⟨⟨Z335,Z4215,Z335,Z335⟩,⟨Z1246,Z5346,Z1246,Z1246⟩,⟨(R u43 Z2213 43),Z6821,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2947,(R Z7645 u28 28),Z2947,Z2947⟩⟩,⟨⟨(R Z509 u76 76),Z4468,(R Z509 u76 76),(R Z509 u76 76)⟩,⟨(R u94 (R u93 Z1546 93) 94),Z5508,(R u94 (R u93 Z1546 93) 94),(R u94 (R u93 Z1546 93) 94)⟩,⟨(R u109 (R u102 Z2363 102) 109),(R (R Z7052 u64 64) u128 128),(R u109 (R u102 Z2363 102) 109),(R u109 (R u102 Z2363 102) 109)⟩,(R u109 Z3139 109)⟩,⟨⟨Z923,Z4771,Z923,Z923⟩,⟨Z1807,Z5799,Z1807,Z1807⟩,⟨(R u49 Z2591 49),(R Z7300 u16 16),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3462⟩⟩,⟨⟨⟨Z177,Z3827,Z177,Z177⟩,⟨(R u94 Z1136 94),Z5242,(R u94 Z1136 94),(R u94 Z1136 94)⟩,⟨Z2058,Z6461,Z2058,Z2058⟩,⟨Z2819,(R (R Z7487 u64 64) u128 128),Z2819,Z2819⟩⟩,⟨⟨Z369,Z4254,Z369,Z369⟩,⟨Z1315,Z5408,Z1315,Z1315⟩,⟨(R u107 Z2241 107),(R Z6907 u28 28),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z2982,Z7682,Z2982,Z2982⟩⟩,⟨⟨(R u109 Z657 109),Z4577,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1582,Z5633,Z1582,Z1582⟩,⟨(R Z2482 u128 128),Z7155,(R Z2482 u128 128),(R Z2482 u128 128)⟩,(R u94 Z3193 94)⟩,⟨⟨Z990,Z4807,Z990,Z990⟩,⟨Z1856,Z5850,Z1856,Z1856⟩,⟨Z2650,(R Z7328 u16 16),Z2650,Z2650⟩,Z3561⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3644,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1027,Z4866,Z1027,Z1027⟩,⟨(R u109 (R u102 Z1924 102) 109),Z5870,(R u109 (R u102 Z1924 102) 109),(R u109 (R u102 Z1924 102) 109)⟩,⟨Z2679,(R Z7371 u16 16),Z2679,Z2679⟩⟩,⟨⟨(R u65 Z232 65),Z3877,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u23 Z1164 23),Z5295,(R u23 Z1164 23),(R u23 Z1164 23)⟩,⟨(R u102 Z2090 102),(R Z6721 u28 28),(R u102 Z2090 102),(R u102 Z2090 102)⟩,⟨Z2859,(R (R Z7566 u64 64) u128 128),Z2859,Z2859⟩⟩,⟨⟨Z395,Z4350,Z395,Z395⟩,⟨(R u94 Z1351 94),Z5471,(R u94 Z1351 94),(R u94 Z1351 94)⟩,⟨(R u45 Z2300 45),(R (R Z6945 u64 64) u128 128),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u43 (R u27 Z3018 27) 43),(R (R (R Z7768 u28 28) u64 64) u128 128),(R u43 (R u27 Z3018 27) 43),(R u43 (R u27 Z3018 27) 43)⟩⟩,⟨⟨Z772,Z4672,Z772,Z772⟩,⟨Z1657,Z5754,Z1657,Z1657⟩,⟨(R u113 Z2521 113),Z7200,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3328⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3716,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u23 Z1045 23),Z4898,(R u23 Z1045 23),(R u23 Z1045 23)⟩,⟨(R u102 Z1988 102),Z6072,(R u102 Z1988 102),(R u102 Z1988 102)⟩,⟨Z2743,Z7411,Z2743,Z2743⟩⟩,⟨⟨Z300,Z4032,Z300,Z300⟩,⟨Z1217,Z5312,Z1217,Z1217⟩,⟨Z2178,Z6781,Z2178,Z2178⟩,⟨(R Z2888 u128 128),Z7623,(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨(R u65 Z446 65),Z4447,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1465 u76 76),Z5496,(R Z1465 u76 76),(R Z1465 u76 76)⟩,⟨Z2329,(R Z6999 u28 28),Z2329,Z2329⟩,⟨(R Z3100 u128 128),(R (R Z7847 u64 64) u128 128),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4706,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u102 Z1769 102),Z5777,(R u102 Z1769 102),(R u102 Z1769 102)⟩,⟨(R u113 Z2552 113),Z7279,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3432⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3767,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1121 u30 30),Z5213,(R Z1121 u30 30),(R Z1121 u30 30)⟩,⟨Z2032,(R Z6280 u16 16),Z2032,Z2032⟩,⟨Z2787,(R (R Z7443 u64 64) u128 128),Z2787,Z2787⟩⟩,⟨⟨Z348,Z4228,Z348,Z348⟩,⟨(R Z1251 u87 87),Z5376,(R Z1251 u87 87),(R Z1251 u87 87)⟩,⟨(R u107 Z2226 107),(R Z6843 u28 28),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z2957,(R (R (R Z7651 u28 28) u64 64) u128 128),Z2957,Z2957⟩⟩,⟨⟨(R u107 Z556 107),Z4564,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u94 (R u93 Z1552 93) 94),Z5612,(R u94 (R u93 Z1552 93) 94),(R u94 (R u93 Z1552 93) 94)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R (R Z7058 u16 16) u28 28),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨Z933,Z4778,Z933,Z933⟩,⟨(R u107 Z1827 107),Z5809,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2613 113),(R Z7307 u16 16),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3467⟩⟩,⟨⟨⟨Z186,Z3842,Z186,Z186⟩,⟨(R u94 Z1141 94),Z5246,(R u94 Z1141 94),(R u94 Z1141 94)⟩,⟨Z2068,(R (R Z6490 u64 64) u128 128),Z2068,Z2068⟩,⟨Z2834,(R (R Z7500 u64 64) u128 128),Z2834,Z2834⟩⟩,⟨⟨(R Z378 u16 16),Z4280,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R (R Z1330 u28 28) u30 30),Z5413,(R (R Z1330 u28 28) u30 30),(R (R Z1330 u28 28) u30 30)⟩,⟨(R u43 Z2245 43),(R Z6919 u16 16),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z2986,(R (R Z7687 u64 64) u128 128),Z2986,Z2986⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4584,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u23 Z1592 23),Z5637,(R u23 Z1592 23),(R u23 Z1592 23)⟩,⟨(R Z2486 u128 128),(R (R Z7169 u64 64) u128 128),(R Z2486 u128 128),(R Z2486 u128 128)⟩,(R Z3205 u128 128)⟩,⟨⟨Z996,Z4811,Z996,Z996⟩,⟨Z1861,Z5854,Z1861,Z1861⟩,⟨Z2662,(R Z7335 u16 16),Z2662,Z2662⟩,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3616,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1008,Z4833,Z1008,Z1008⟩,⟨Z1879,Z5859,Z1879,Z1879⟩,⟨Z2668,(R (R (R Z7342 u16 16) u64 64) u128 128),Z2668,Z2668⟩⟩,⟨⟨(R Z192 u76 76),Z3859,(R Z192 u76 76),(R Z192 u76 76)⟩,⟨(R u23 Z1152 23),Z5273,(R u23 Z1152 23),(R u23 Z1152 23)⟩,⟨(R u102 Z2079 102),(R Z6545 u28 28),(R u102 Z2079 102),(R u102 Z2079 102)⟩,⟨(R Z2839 u87 87),(R (R Z7511 u64 64) u128 128),(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨Z383,Z4302,Z383,Z383⟩,⟨(R u94 Z1338 94),Z5438,(R u94 Z1338 94),(R u94 Z1338 94)⟩,⟨(R u43 Z2250 43),(R Z6927 u16 16),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z2992,(R (R Z7732 u64 64) u128 128),Z2992,Z2992⟩⟩,⟨⟨(R (R u14 Z696 14) u30 30),Z4608,(R (R u14 Z696 14) u30 30),(R (R u14 Z696 14) u30 30)⟩,⟨(R (R Z1623 u87 87) u91 91),Z5642,(R (R Z1623 u87 87) u91 91),(R (R Z1623 u87 87) u91 91)⟩,⟨(R u113 Z2509 113),(R Z7175 u16 16),(R u113 Z2509 113),(R u113 Z2509 113)⟩,(R Z3236 u64 64)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3660,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1032,Z4875,Z1032,Z1032⟩,⟨(R u102 Z1973 102),(R Z5989 u28 28),(R u102 Z1973 102),(R u102 Z1973 102)⟩,⟨(R u113 Z2708 113),(R Z7385 u16 16),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u14 Z249 14),Z3882,(R u14 Z249 14),(R u14 Z249 14)⟩,⟨(R u23 Z1204 23),Z5301,(R u23 Z1204 23),(R u23 Z1204 23)⟩,⟨Z2095,Z6758,Z2095,Z2095⟩,⟨Z2867,Z7576,Z2867,Z2867⟩⟩,⟨⟨Z400,Z4362,Z400,Z400⟩,⟨(R (R u27 (R Z1384 u11 11) 27) u28 28),Z5478,(R (R u27 (R Z1384 u11 11) 27) u28 28),(R (R u27 (R Z1384 u11 11) 27) u28 28)⟩,⟨(R u45 Z2309 45),Z6967,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u107 Z3042 107),(R (R Z7826 u64 64) u128 128),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨Z811,Z4682,Z811,Z811⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5759,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2526 49),(R Z7228 u28 28),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3357⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3735,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1095,Z4903,Z1095,Z1095⟩,⟨(R u102 Z1993 102),(R (R Z6230 u64 64) u128 128),(R u102 Z1993 102),(R u102 Z1993 102)⟩,⟨(R u102 Z2763 102),Z7421,(R u102 Z2763 102),(R u102 Z2763 102)⟩⟩,⟨⟨(R u23 Z314 23),Z4048,(R u23 Z314 23),(R u23 Z314 23)⟩,⟨Z1227,Z5321,Z1227,Z1227⟩,⟨Z2201,Z6798,Z2201,Z2201⟩,⟨(R u49 Z2902 49),(R (R Z7631 u64 64) u128 128),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u14 (R u12 Z472 12) 14),Z4452,(R u14 (R u12 Z472 12) 14),(R u14 (R u12 Z472 12) 14)⟩,⟨(R u94 (R u93 Z1497 93) 94),Z5501,(R u94 (R u93 Z1497 93) 94),(R u94 (R u93 Z1497 93) 94)⟩,⟨(R u45 (R u14 Z2336 14) 45),(R (R Z7030 u64 64) u128 128),(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,Z3105⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4724,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1777,Z5782,Z1777,Z1777⟩,⟨(R u113 Z2557 113),(R (R Z7292 u64 64) u128 128),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3439⟩⟩,⟨⟨⟨(R u12 Z150 12),Z3793,(R u12 Z150 12),(R u12 Z150 12)⟩,⟨Z1128,Z5219,Z1128,Z1128⟩,⟨Z2047,Z6332,Z2047,Z2047⟩,⟨(R u23 Z2803 23),(R (R (R Z7452 u28 28) u64 64) u128 128),(R u23 Z2803 23),(R u23 Z2803 23)⟩⟩,⟨⟨Z353,Z4236,Z353,Z353⟩,⟨(R u27 Z1258 27),Z5384,(R u27 Z1258 27),(R u27 Z1258 27)⟩,⟨(R u107 Z2232 107),(R (R Z6868 u64 64) u128 128),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z2964,Z7673,Z2964,Z2964⟩⟩,⟨⟨(R (R u12 (R Z589 u11 11) 12) u28 28),Z4569,(R (R u12 (R Z589 u11 11) 12) u28 28),(R (R u12 (R Z589 u11 11) 12) u28 28)⟩,⟨(R u94 (R Z1571 u78 78) 94),Z5619,(R u94 (R Z1571 u78 78) 94),(R u94 (R Z1571 u78 78) 94)⟩,⟨Z2435,(R (R Z7106 u64 64) u128 128),Z2435,Z2435⟩,(R Z3179 u64 64)⟩,⟨⟨(R u27 (R u23 Z954 23) 27),Z4784,(R u27 (R u23 Z954 23) 27),(R u27 (R u23 Z954 23) 27)⟩,⟨Z1840,Z5815,Z1840,Z1840⟩,⟨Z2633,(R (R (R Z7319 u16 16) u64 64) u128 128),Z2633,Z2633⟩,Z3517⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3620,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1020,Z4837,Z1020,Z1020⟩,⟨Z1887,Z5863,Z1887,Z1887⟩,⟨Z2672,(R (R Z7354 u16 16) u28 28),Z2672,Z2672⟩⟩,⟨⟨(R u1 Z200 1),Z3864,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u23 Z1156 23),Z5279,(R u23 Z1156 23),(R u23 Z1156 23)⟩,⟨Z2083,(R (R Z6650 u64 64) u128 128),Z2083,Z2083⟩,⟨Z2844,(R (R (R Z7530 u28 28) u64 64) u128 128),Z2844,Z2844⟩⟩,⟨⟨Z387,Z4329,Z387,Z387⟩,⟨Z1343,Z5442,Z1343,Z1343⟩,⟨(R u107 Z2270 107),Z6932,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z2996,(R (R (R Z7753 u28 28) u64 64) u128 128),Z2996,Z2996⟩⟩,⟨⟨(R (R Z747 u11 11) u16 16),Z4618,(R (R Z747 u11 11) u16 16),(R (R Z747 u11 11) u16 16)⟩,⟨(R (R (R (R Z1648 u16 16) u28 28) u30 30) u64 64),Z5646,(R (R (R (R Z1648 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1648 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u113 Z2513 113),(R Z7185 u16 16),(R u113 Z2513 113),(R u113 Z2513 113)⟩,(R Z3261 u128 128)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3686,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1036,Z4890,Z1036,Z1036⟩,⟨(R u102 Z1981 102),(R Z6040 u16 16),(R u102 Z1981 102),(R u102 Z1981 102)⟩,⟨(R u113 Z2718 113),(R (R (R Z7396 u16 16) u64 64) u128 128),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R Z270 u38 38),Z3886,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u23 Z1209 23),Z5305,(R u23 Z1209 23),(R u23 Z1209 23)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z6766 u16 16),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2873,(R Z7589 u28 28),Z2873,Z2873⟩⟩,⟨⟨Z405,Z4429,Z405,Z405⟩,⟨Z1454,Z5489,Z1454,Z1454⟩,⟨(R u109 Z2315 109),(R Z6972 u28 28),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R (R Z3075 u28 28) u64 64),Z7834,(R (R Z3075 u28 28) u64 64),(R (R Z3075 u28 28) u64 64)⟩⟩,⟨⟨(R (R Z824 u76 76) u78 78),Z4688,(R (R Z824 u76 76) u78 78),(R (R Z824 u76 76) u78 78)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5770,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2530 49),(R Z7238 u28 28),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3375⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3759,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1101,Z5203,Z1101,Z1101⟩,⟨Z2009,(R Z6247 u16 16),Z2009,Z2009⟩,⟨(R u102 Z2772 102),Z7426,(R u102 Z2772 102),(R u102 Z2772 102)⟩⟩,⟨⟨Z330,Z4204,Z330,Z330⟩,⟨Z1243,Z5325,Z1243,Z1243⟩,⟨Z2205,Z6810,Z2205,Z2205⟩,⟨(R u113 Z2934 113),Z7639,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R (R Z506 u76 76) u78 78),Z4463,(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,⟨(R u94 (R u93 Z1501 93) 94),Z5505,(R u94 (R u93 Z1501 93) 94),(R u94 (R u93 Z1501 93) 94)⟩,⟨(R u109 Z2358 109),(R Z7037 u16 16),(R u109 Z2358 109),(R u109 Z2358 109)⟩,(R u45 Z3119 45)⟩,⟨⟨Z904,Z4732,Z904,Z904⟩,⟨(R u43 Z1792 43),Z5786,(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u49 Z2578 49),(R Z7296 u16 16),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3456⟩⟩,⟨⟨⟨(R u12 Z161 12),Z3810,(R u12 Z161 12),(R u12 Z161 12)⟩,⟨(R u94 Z1132 94),Z5238,(R u94 Z1132 94),(R u94 Z1132 94)⟩,⟨Z2055,(R (R Z6448 u64 64) u128 128),Z2055,Z2055⟩,⟨Z2815,(R (R Z7482 u64 64) u128 128),Z2815,Z2815⟩⟩,⟨⟨Z359,Z4246,Z359,Z359⟩,⟨(R u93 Z1287 93),Z5404,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u107 Z2238 107),(R (R Z6883 u64 64) u128 128),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z2975,Z7678,Z2975,Z2975⟩⟩,⟨⟨(R u45 (R u14 Z622 14) 45),Z4573,(R u45 (R u14 Z622 14) 45),(R u45 (R u14 Z622 14) 45)⟩,⟨(R u27 Z1579 27),Z5623,(R u27 Z1579 27),(R u27 Z1579 27)⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R (R Z7136 u28 28) u64 64) u128 128),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,(R Z3183 u30 30)⟩,⟨⟨(R Z986 u91 91),Z4803,(R Z986 u91 91),(R Z986 u91 91)⟩,⟨Z1849,Z5841,Z1849,Z1849⟩,⟨Z2646,(R Z7324 u16 16),Z2646,Z2646⟩,Z3553⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3639,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1024,Z4863,Z1024,Z1024⟩,⟨(R u45 Z1904 45),Z5867,(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨Z2676,(R (R Z7360 u16 16) u28 28),Z2676,Z2676⟩⟩,⟨⟨(R u65 Z226 65),Z3874,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u23 Z1161 23),Z5283,(R u23 Z1161 23),(R u23 Z1161 23)⟩,⟨(R u102 Z2087 102),(R (R Z6710 u64 64) u128 128),(R u102 Z2087 102),(R u102 Z2087 102)⟩,⟨Z2852,(R (R Z7556 u64 64) u128 128),Z2852,Z2852⟩⟩,⟨⟨Z391,Z4342,Z391,Z391⟩,⟨Z1347,Z5468,Z1347,Z1347⟩,⟨(R u107 Z2276 107),(R Z6936 u28 28),(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨(R u43 Z3002 43),(R Z7764 u28 28),(R u43 Z3002 43),(R u43 Z3002 43)⟩⟩,⟨⟨Z755,Z4656,Z755,Z755⟩,⟨(R u94 Z1652 94),Z5650,(R u94 Z1652 94),(R u94 Z1652 94)⟩,⟨(R u113 Z2517 113),Z7190,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3324⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3710,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1040,Z4895,Z1040,Z1040⟩,⟨(R u102 Z1985 102),(R Z6061 u28 28),(R u102 Z1985 102),(R u102 Z1985 102)⟩,⟨Z2731,(R Z7401 u28 28),Z2731,Z2731⟩⟩,⟨⟨(R u102 Z286 102),Z3992,(R u102 Z286 102),(R u102 Z286 102)⟩,⟨Z1213,Z5309,Z1213,Z1213⟩,⟨Z2155,(R Z6773 u16 16),Z2155,Z2155⟩,⟨Z2882,Z7614,Z2882,Z2882⟩⟩,⟨⟨(R u65 Z434 65),Z4444,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R (R Z1462 u76 76) u91 91),Z5493,(R (R Z1462 u76 76) u91 91),(R (R Z1462 u76 76) u91 91)⟩,⟨(R u109 Z2326 109),(R Z6982 u28 28),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3080,(R (R Z7842 u64 64) u128 128),Z3080,Z3080⟩⟩,⟨⟨(R Z828 u76 76),Z4700,(R Z828 u76 76),(R Z828 u76 76)⟩,⟨Z1755,Z5774,Z1755,Z1755⟩,⟨(R u113 Z2549 113),(R (R (R Z7256 u28 28) u64 64) u128 128),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3394⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3763,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1108,Z5207,Z1108,Z1108⟩,⟨Z2021,(R Z6261 u16 16),Z2021,Z2021⟩,⟨(R u102 Z2779 102),(R (R Z7433 u64 64) u128 128),(R u102 Z2779 102),(R u102 Z2779 102)⟩⟩,⟨⟨Z341,Z4216,Z341,Z341⟩,⟨Z1247,Z5347,Z1247,Z1247⟩,⟨(R u43 Z2216 43),Z6823,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨Z2950,(R Z7647 u28 28),Z2950,Z2950⟩⟩,⟨⟨(R Z510 u78 78),Z4556,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u94 (R u93 Z1547 93) 94),Z5608,(R u94 (R u93 Z1547 93) 94),(R u94 (R u93 Z1547 93) 94)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z7053 u16 16),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨Z930,Z4774,Z930,Z930⟩,⟨(R u107 Z1815 107),Z5804,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2602 113),(R Z7303 u16 16),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3463⟩⟩,⟨⟨⟨Z179,Z3829,Z179,Z179⟩,⟨(R u94 Z1138 94),Z5243,(R u94 Z1138 94),(R u94 Z1138 94)⟩,⟨Z2059,Z6463,Z2059,Z2059⟩,⟨Z2821,(R (R Z7488 u64 64) u128 128),Z2821,Z2821⟩⟩,⟨⟨Z372,Z4256,Z372,Z372⟩,⟨Z1316,Z5409,Z1316,Z1316⟩,⟨Z2242,(R (R Z6916 u64 64) u128 128),Z2242,Z2242⟩,⟨Z2983,Z7683,Z2983,Z2983⟩⟩,⟨⟨(R u109 Z659 109),Z4578,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u27 (R u23 Z1589 23) 27),Z5634,(R u27 (R u23 Z1589 23) 27),(R u27 (R u23 Z1589 23) 27)⟩,⟨Z2483,(R (R Z7157 u64 64) u128 128),Z2483,Z2483⟩,(R u94 Z3202 94)⟩,⟨⟨Z992,Z4808,Z992,Z992⟩,⟨Z1858,Z5851,Z1858,Z1858⟩,⟨Z2651,(R Z7330 u16 16),Z2651,Z2651⟩,Z3564⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z3651,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1028,Z4867,Z1028,Z1028⟩,⟨(R u109 (R u102 Z1925 102) 109),Z5871,(R u109 (R u102 Z1925 102) 109),(R u109 (R u102 Z1925 102) 109)⟩,⟨Z2680,(R Z7372 u16 16),Z2680,Z2680⟩⟩,⟨⟨(R u65 Z233 65),Z3878,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u23 Z1167 23),Z5296,(R u23 Z1167 23),(R u23 Z1167 23)⟩,⟨(R u102 Z2091 102),(R (R Z6730 u64 64) u128 128),(R u102 Z2091 102),(R u102 Z2091 102)⟩,⟨(R Z2862 u64 64),Z7567,(R Z2862 u64 64),(R Z2862 u64 64)⟩⟩,⟨⟨Z396,Z4352,Z396,Z396⟩,⟨(R u94 Z1352 94),Z5472,(R u94 Z1352 94),(R u94 Z1352 94)⟩,⟨(R u45 Z2301 45),Z6959,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u107 Z3028 107),(R (R Z7811 u64 64) u128 128),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨Z773,Z4676,Z773,Z773⟩,⟨(R u94 Z1662 94),Z5755,(R u94 Z1662 94),(R u94 Z1662 94)⟩,⟨Z2522,(R (R Z7201 u64 64) u128 128),Z2522,Z2522⟩,Z3337⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3719,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u23 Z1046 23),Z4899,(R u23 Z1046 23),(R u23 Z1046 23)⟩,⟨(R u102 Z1989 102),(R (R Z6098 u64 64) u128 128),(R u102 Z1989 102),(R u102 Z1989 102)⟩,⟨Z2749,Z7412,Z2749,Z2749⟩⟩,⟨⟨Z304,Z4036,Z304,Z304⟩,⟨Z1218,Z5314,Z1218,Z1218⟩,⟨Z2195,Z6788,Z2195,Z2195⟩,⟨(R Z2890 u128 128),(R (R Z7626 u64 64) u128 128),(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩,⟨⟨Z459,Z4448,Z459,Z459⟩,⟨(R u94 (R u93 Z1493 93) 94),Z5497,(R u94 (R u93 Z1493 93) 94),(R u94 (R u93 Z1493 93) 94)⟩,⟨(R u45 Z2330 45),(R (R (R Z7000 u28 28) u64 64) u128 128),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R Z3101 u128 128),(R (R Z7848 u64 64) u128 128),(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4708,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u102 Z1770 102),Z5778,(R u102 Z1770 102),(R u102 Z1770 102)⟩,⟨(R u113 Z2553 113),(R (R Z7282 u64 64) u128 128),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3433⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3771,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u94 Z1123 94),Z5215,(R u94 Z1123 94),(R u94 Z1123 94)⟩,⟨Z2035,(R (R (R Z6289 u16 16) u64 64) u128 128),Z2035,Z2035⟩,⟨Z2789,(R Z7445 u28 28),Z2789,Z2789⟩⟩,⟨⟨(R Z349 u87 87),Z4232,(R Z349 u87 87),(R Z349 u87 87)⟩,⟨(R Z1252 u87 87),Z5377,(R Z1252 u87 87),(R Z1252 u87 87)⟩,⟨(R u107 Z2227 107),(R Z6844 u28 28),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z2958,Z7661,Z2958,Z2958⟩⟩,⟨⟨(R (R Z559 u76 76) u91 91),Z4565,(R (R Z559 u76 76) u91 91),(R (R Z559 u76 76) u91 91)⟩,⟨(R u94 (R u93 Z1554 93) 94),Z5613,(R u94 (R u93 Z1554 93) 94),(R u94 (R u93 Z1554 93) 94)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z7060 u16 16),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨Z934,Z4780,Z934,Z934⟩,⟨(R u107 Z1828 107),Z5810,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2614 113),(R Z7308 u16 16),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3488⟩⟩,⟨⟨⟨(R Z188 u76 76),Z3843,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z1144,Z5268,Z1144,Z1144⟩,⟨Z2069,(R (R Z6492 u64 64) u128 128),Z2069,Z2069⟩,⟨(R Z2835 u87 87),(R Z7502 u28 28),(R Z2835 u87 87),(R Z2835 u87 87)⟩⟩,⟨⟨(R Z379 u16 16),Z4292,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R (R Z1333 u28 28) u30 30),Z5417,(R (R Z1333 u28 28) u30 30),(R (R Z1333 u28 28) u30 30)⟩,⟨(R u43 (R u12 Z2246 12) 43),(R Z6920 u16 16),(R u43 (R u12 Z2246 12) 43),(R u43 (R u12 Z2246 12) 43)⟩,⟨Z2987,(R Z7693 u28 28),Z2987,Z2987⟩⟩,⟨⟨(R (R (R u14 Z692 14) u16 16) u30 30),Z4586,(R (R (R u14 Z692 14) u16 16) u30 30),(R (R (R u14 Z692 14) u16 16) u30 30)⟩,⟨(R u93 Z1601 93),Z5638,(R u93 Z1601 93),(R u93 Z1601 93)⟩,⟨(R u49 Z2505 49),(R (R Z7171 u64 64) u128 128),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3211⟩,⟨⟨Z999,Z4812,Z999,Z999⟩,⟨Z1862,Z5855,Z1862,Z1862⟩,⟨Z2663,(R Z7336 u16 16),Z2663,Z2663⟩,Z3578⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29590 ok29590)
