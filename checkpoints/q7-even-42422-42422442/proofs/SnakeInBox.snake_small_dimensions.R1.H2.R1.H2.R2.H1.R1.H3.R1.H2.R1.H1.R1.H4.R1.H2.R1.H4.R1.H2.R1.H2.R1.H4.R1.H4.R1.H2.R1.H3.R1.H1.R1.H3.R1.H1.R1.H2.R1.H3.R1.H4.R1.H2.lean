import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1_H4_R1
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
private def s27949 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3195205) (lf 57349) (lf 57349)) (node (lf 8191210140077751713934) (lf 9371810759746200797200) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 13758980235) (lf 9371873836529263165504) (lf 13758980235) (lf 13758980235)) (node (lf 15638257863) (lf 8781695095570539806740) (lf 15638257863) (lf 15638257863))) (node (node (lf 79790579942186610048679940) (lf 3441021) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 1044936279962468516) (lf 954849988058529820) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 62128917192781) (lf 122608298491966) (lf 62128917192781) (lf 62128917192781)) (node (lf 17114718443) (lf 8560226089090658467876) (lf 17114718443) (lf 17114718443))) (node (node (lf 10671480971) (lf 1134999476013858856) (lf 10671480971) (lf 10671480971)) (node (lf 16443154611) (lf 9371783745845017919518) (lf 16443154611) (lf 16443154611)) (node (lf 1827015) (lf 8707529810309797806088) (lf 1827015) (lf 1827015)) (lf 8389615723)) (node (node (lf 954862087049461892) (lf 1080976073842098252) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 4362592313) (lf 138550948364346) (lf 4362592313) (lf 4362592313)) (node (lf 16980353229) (lf 6789167508031340363788) (lf 16980353229) (lf 16980353229)) (lf 3252619))) (node (node (node (lf 1597579) (lf 3457359) (lf 1597579) (lf 1597579)) (node (lf 352291) (lf 9297870665461944008728) (lf 352291) (lf 352291)) (node (lf 130305886871749) (lf 9298167931624653324364) (lf 130305886871749) (lf 130305886871749)) (node (lf 15638257865) (lf 828755800662409258) (lf 15638257865) (lf 15638257865))) (node (node (lf 110512261177481) (lf 107212584484888) (lf 110512261177481) (lf 110512261177481)) (node (lf 7315169293) (lf 12482723868) (lf 7315169293) (lf 7315169293)) (node (lf 132505178579145) (lf 950373881590972452) (lf 132505178579145) (lf 132505178579145)) (node (lf 16175194349) (lf 8560090984400371990570) (lf 16175194349) (lf 16175194349))) (node (node (lf 44531361882121) (lf 13691805772) (lf 44531361882121) (lf 44531361882121)) (node (lf 11511056563710483300376) (lf 7527082322370501181480) (lf 11511056563710483300376) (lf 11511056563710483300376)) (node (lf 1777877) (lf 7674611221371986198536) (lf 1777877) (lf 1777877)) (lf 14020088513050675347548)) (node (node (lf 10330428896601853558792) (lf 6641512492847125954576) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 97926681115941660810297348) (lf 116561923440716) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15101305041) (lf 8707800028486463782924) (lf 15101305041) (lf 15101305041)) (lf 3277077))) (node (node (node (lf 10000343173) (lf 3490145) (lf 10000343173) (lf 10000343173)) (node (lf 1324080283297005574) (lf 112160387203096) (lf 1324080283297005574) (lf 1324080283297005574)) (node (lf 8707854109071898083468) (lf 1044957718224109576) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 15906726091) (lf 1062963872007028816) (lf 15906726091) (lf 15906726091))) (node (node (lf 11476885643) (lf 105564055535644) (lf 11476885643) (lf 11476885643)) (node (lf 925761) (lf 927847081589604380) (lf 925761) (lf 925761)) (node (lf 1744981) (lf 1062972119015325738) (lf 1744981) (lf 1744981)) (node (lf 13724936101522781798452) (lf 8560172053591711318066) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 936836693155233932) (lf 17046986878) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 11585104751532957843482) (lf 8855301938875533361192) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1827037) (lf 9003074032256896827400) (lf 1827037) (lf 1827037)) (lf 69827243729007)) (node (node (lf 7969822190145161576584) (lf 7084261372214724771856) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 13893181639) (lf 139653010145376) (lf 13893181639) (lf 13893181639)) (node (lf 1892515) (lf 8707691943194918322190) (lf 1892515) (lf 1892515)) (lf 3408159))) (node (node (node (lf 11208302727) (lf 3457393) (lf 11208302727) (lf 11208302727)) (node (lf 2751766537) (lf 9298023787849274884120) (lf 2751766537) (lf 2751766537)) (node (lf 8781650092566125265038) (lf 1004407180038225934) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 139104396091597) (lf 9002776810074652622884) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 112159649513604) (lf 13087522846) (lf 112159649513604) (lf 112159649513604)) (node (lf 8929061900174174208146) (lf 7084306415907579953182) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 680007) (lf 1099000916973879352) (lf 680007) (lf 680007)) (node (lf 2023667) (lf 8781713142954398154832) (lf 2023667) (lf 2023667))) (node (node (lf 46731190509573) (lf 927847087293972544) (lf 46731190509573) (lf 46731190509573)) (node (lf 16912957620) (lf 9371810779537410097204) (lf 16912957620) (lf 16912957620)) (node (lf 1810525) (lf 828750301762093068) (lf 1810525) (lf 1810525)) (lf 17114734785)) (node (node (lf 10478164980977407000588) (lf 109960827043856) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 128107132035269) (lf 9372026955618059157562) (lf 128107132035269) (lf 128107132035269)) (node (lf 7852564517) (lf 9002749779680795328532) (lf 7852564517) (lf 7852564517)) (lf 3195187)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3342661) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 106113677910161) (lf 8855355968876922372112) (lf 106113677910161) (lf 106113677910161)) (node (lf 1679437) (lf 9371900858127027437632) (lf 1679437) (lf 1679437)) (node (lf 16577781927) (lf 765702107344224292) (lf 16577781927) (lf 16577781927))) (node (node (lf 79791760605869320014209028) (lf 3359103) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 12550758539) (lf 11274616860) (lf 12550758539) (lf 12550758539)) (node (lf 53331750363153) (lf 129756533358700) (lf 53331750363153) (lf 53331750363153)) (node (lf 9372026984762366017742) (lf 9003083054849314373668) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 113810124955783) (lf 12080930868) (lf 113810124955783) (lf 113810124955783)) (node (lf 12416622741) (lf 7822284265248361283614) (lf 12416622741) (lf 12416622741)) (node (lf 1630359) (lf 6125057697579801018376) (lf 1630359) (lf 1630359)) (lf 8523833403)) (node (node (lf 2080579607) (lf 1080980469741125716) (lf 2080579607) (lf 2080579607)) (node (lf 1581241) (lf 113262583201856) (lf 1581241) (lf 1581241)) (node (lf 1040479) (lf 8707628891700623392780) (lf 1040479) (lf 1040479)) (lf 3326211))) (node (node (node (lf 1089541) (lf 3473749) (lf 1089541) (lf 1089541)) (node (lf 1400995) (lf 7379454317788934766616) (lf 1400995) (lf 1400995)) (node (lf 130306960662733) (lf 9372026969911710318676) (lf 130306960662733) (lf 130306960662733)) (node (lf 15638241449) (lf 1062942981286101034) (lf 15638241449) (lf 15638241449))) (node (node (lf 7379454313395251101828) (lf 878307490654584856) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 16040419471) (lf 13825064988) (lf 16040419471) (lf 16040419471)) (node (lf 132505178579089) (lf 1062972118612672548) (lf 132505178579089) (lf 132505178579089)) (node (lf 16175145169) (lf 8707691958588081111082) (lf 16175145169) (lf 16175145169))) (node (node (lf 79724190736521) (lf 14227767363) (lf 79724190736521) (lf 79724190736521)) (node (lf 12953526453) (lf 112161460944936) (lf 12953526453) (lf 12953526453)) (node (lf 15101272217) (lf 8560090965708674318344) (lf 15101272217) (lf 15101272217)) (lf 1711436585663037532)) (node (node (lf 10330573028832560971784) (lf 8264825971336519286800) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 112713432342661) (lf 139651667968076) (lf 112713432342661) (lf 112713432342661)) (node (lf 8302034753247350751392) (lf 9003056020057410568204) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 3408153))) (node (node (node (lf 11074117765) (lf 3195235) (lf 11074117765) (lf 11074117765)) (node (lf 15503532199) (lf 131951596797976) (lf 15503532199) (lf 15503532199)) (node (lf 100949364644900102929465414) (lf 122606285062156) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16040943787) (lf 1071986464424575084) (lf 16040943787) (lf 16040943787))) (node (node (lf 15944059559941) (lf 116559171977244) (lf 15944059559941) (lf 15944059559941)) (node (lf 7583834129) (lf 1144019866924613660) (lf 7583834129) (lf 7583834129)) (node (lf 102762974726248130400632852) (lf 950360688390766642) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16443662549) (lf 8781695112063214223410) (lf 16443662549) (lf 16443662549))) (node (node (lf 3422724115) (lf 918841538850160698) (lf 3422724115) (lf 3422724115)) (node (lf 12550824107) (lf 8855364989270316662824) (lf 12550824107) (lf 12550824107)) (node (lf 1810587) (lf 6051198665889813790732) (lf 1810587) (lf 1810587)) (lf 14093884496544365527102)) (node (node (lf 1946378259) (lf 7084306408210998558736) (lf 1946378259) (lf 1946378259)) (node (lf 13893165191) (lf 7527136375461634375738) (lf 13893165191) (lf 13893165191)) (node (lf 1990851) (lf 738678309751390228) (lf 1990851) (lf 1990851)) (lf 3178789))) (node (node (node (lf 11208417415) (lf 3195253) (lf 11208417415) (lf 11208417415)) (node (lf 3825541129) (lf 8855355973274968883224) (lf 3825541129) (lf 3825541129)) (node (lf 53331750412365) (lf 950349691261059092) (lf 53331750412365) (lf 53331750412365)) (node (lf 1135039063399416012) (lf 7674647265562168016932) (lf 1135039063399416012) (lf 1135039063399416012))) (node (node (lf 43432789794827) (lf 900827138461597726) (lf 43432789794827) (lf 43432789794827)) (node (lf 31339638579221) (lf 102265185058846) (lf 31339638579221) (lf 31339638579221)) (node (lf 974919) (lf 1099008065611399276) (lf 974919) (lf 974919)) (lf 17114783975)) (node (node (lf 83418980840616371454885892) (lf 1080969474624847936) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 69823350956091) (lf 9371864822732938641460) (lf 69823350956091) (lf 69823350956091)) (node (lf 6510321693) (lf 1044923083876270092) (lf 6510321693) (lf 6510321693)) (lf 16980517089)) (node (node (lf 1279072873654419468) (lf 123154966773776) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 8560262142083443769540) (lf 8265042170506912530496) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 15638241477) (lf 6789167512429386874900) (lf 15638241477) (lf 15638241477)) (lf 3359035)))) (node (node (node (node (lf 1335429) (lf 3457353) (lf 1335429) (lf 1335429)) (node (lf 123708011454609) (lf 711652306021744664) (lf 123708011454609) (lf 123708011454609)) (node (lf 44535388872717) (lf 9372081002112122585152) (lf 44535388872717) (lf 44535388872717)) (node (lf 62129453998121) (lf 936838893184614436) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 92919001325703) (lf 3506559) (lf 92919001325703) (lf 92919001325703)) (node (lf 352269) (lf 1008898681950502940) (lf 352269) (lf 352269)) (node (lf 123709085573325) (lf 950352990869733412) (lf 123709085573325) (lf 123709085573325)) (node (lf 7584211049) (lf 7231952430489609371686) (lf 7584211049) (lf 7584211049))) (node (node (lf 1187857) (lf 1135014320561684532) (lf 1187857) (lf 1187857)) (node (lf 16443154581) (lf 9371810767442782191646) (lf 16443154581) (lf 16443154581)) (node (lf 6510288981) (lf 8560027915313891016712) (lf 6510288981) (lf 6510288981)) (lf 17114816755)) (node (node (lf 10268893331) (lf 1135030259721961539) (lf 10268893331) (lf 10268893331)) (node (lf 1614019) (lf 138551351017536) (lf 1614019) (lf 1614019)) (node (lf 2089183) (lf 8560090967907697573900) (lf 2089183) (lf 2089183)) (lf 3211529))) (node (node (node (lf 4630585349) (lf 3391835) (lf 4630585349) (lf 4630585349)) (node (lf 125906229469349) (lf 98966247473176) (lf 125906229469349) (lf 125906229469349)) (node (lf 121509793800333) (lf 116009215262728) (lf 121509793800333) (lf 121509793800333)) (node (lf 132506789159081) (lf 1062947379332612146) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 1138699) (lf 1008913529116033048) (lf 1138699) (lf 1138699)) (node (lf 130854635782310) (lf 16912449564) (lf 130854635782310) (lf 130854635782310)) (node (lf 8855446076609906966672) (lf 1044957720237375526) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 16443662515) (lf 8707746001783609655338) (lf 16443662515) (lf 16443662515))) (node (node (lf 114908697059465) (lf 16107044899) (lf 114908697059465) (lf 114908697059465)) (node (lf 106115288604825) (lf 138549740404776) (lf 106115288604825) (lf 106115288604825)) (node (lf 761931) (lf 8560117987306438590472) (lf 761931) (lf 761931)) (lf 16980549869)) (node (node (lf 101715631349909) (lf 864770297587531792) (lf 101715631349909) (lf 101715631349909)) (node (lf 7822338331541218279556) (lf 138552290541646) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1892581) (lf 765699907113009166) (lf 1892581) (lf 1892581)) (lf 3522841))) (node (node (node (lf 13221798021) (lf 3178857) (lf 13221798021) (lf 13221798021)) (node (lf 2751782949) (lf 8855274908481676066840) (lf 2751782949) (lf 2751782949)) (node (lf 100949364644899552838074382) (lf 1004396184787566604) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1941613) (lf 7674593222366639472676) (lf 1941613) (lf 1941613))) (node (node (lf 5167620109) (lf 138551552344092) (lf 5167620109) (lf 5167620109)) (node (lf 11289920815357093109794) (lf 1008918473160097820) (lf 11289920815357093109794) (lf 11289920815357093109794)) (node (lf 9003002018649834406084) (lf 1098994319501459506) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16443547861) (lf 8707800052675719594040) (lf 16443547861) (lf 16443547861))) (node (node (lf 12013723795) (lf 1135009371618508858) (lf 12013723795) (lf 12013723795)) (node (lf 9224227823600260169882) (lf 112162266251316) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1826971) (lf 7674512144379207122956) (lf 1826971) (lf 1826971)) (lf 17114718399)) (node (node (lf 3959676955) (lf 9371702673355143708688) (lf 3959676955) (lf 3959676955)) (node (lf 44535120437257) (lf 9371810782835944980538) (lf 44535120437257) (lf 44535120437257)) (node (lf 7315726437) (lf 855771900063236116) (lf 7315726437) (lf 7315726437)) (lf 3326245))) (node (node (node (lf 13745036271623) (lf 3342709) (lf 13745036271623) (lf 13745036271623)) (node (lf 101716168335525) (lf 9298167903037351002136) (lf 101716168335525) (lf 101716168335525)) (node (lf 62127843434569) (lf 116009483894820) (lf 62127843434569) (lf 62127843434569)) (node (lf 69826572574799) (lf 7674674287159932289060) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 9731956875) (lf 1080971123556745246) (lf 9731956875) (lf 9731956875)) (node (lf 64324987412501) (lf 113260301500446) (lf 64324987412501) (lf 64324987412501)) (node (lf 1777875) (lf 6272523563778688778248) (lf 1777875) (lf 1777875)) (lf 2007273)) (node (node (lf 99516071190661) (lf 1144019869408149568) (lf 99516071190661) (lf 99516071190661)) (node (lf 106115691405471) (lf 9372080995515052818484) (lf 106115691405471) (lf 106115691405471)) (node (lf 8389369933) (lf 6567779557548658819084) (lf 8389369933) (lf 8389369933)) (lf 1974465)) (node (node (lf 10551960982613777399822) (lf 8855274904083629555728) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 8560262142083443769480) (lf 8265060184905422045248) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 15906676901) (lf 6789203541226405904404) (lf 15906676901) (lf 15906676901)) (lf 3244351)))) (node (node (node (node (lf 1335431) (lf 3457357) (lf 1335431) (lf 1335431)) (node (lf 1008911880453079184) (lf 1134990677302804504) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 100344827939109294114947084) (lf 8855365006862502707272) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 13282128667113555558440) (lf 765703206855852070) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 92919001325701) (lf 10939924496) (lf 92919001325701) (lf 92919001325701)) (node (lf 7315218445) (lf 1008905279020367900) (lf 7315218445) (lf 7315218445)) (node (lf 132505178595529) (lf 950360687451242532) (lf 132505178595529) (lf 132505178595529)) (node (lf 7584194641) (lf 9002839861568947552294) (lf 7584194641) (lf 7584194641))) (node (node (lf 1140973577) (lf 13087752250) (lf 1140973577) (lf 1140973577)) (node (lf 35737953542185) (lf 9298077834343338311710) (lf 35737953542185) (lf 35737953542185)) (node (lf 6510288921) (lf 7674593206973476683784) (lf 6510288921) (lf 6510288921)) (lf 16846250171)) (node (node (lf 10671546503) (lf 1135039060579942512) (lf 10671546503) (lf 10671546503)) (node (lf 46734412161093) (lf 123158724870216) (lf 46734412161093) (lf 46734412161093)) (node (lf 12986944728738600517712) (lf 9002839847275296391180) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3244303))) (node (node (node (lf 2483200005) (lf 3375457) (lf 2483200005) (lf 2483200005)) (node (lf 1026913085091496068) (lf 9297969744653746339864) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 8117504253868195217548) (lf 1004403881100640264) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7449976939) (lf 1098979474886524984) (lf 7449976939) (lf 7449976939))) (node (node (lf 11476770955) (lf 107212987154460) (lf 11476770955) (lf 11476770955)) (node (lf 532521) (lf 1135009369000722460) (lf 532521) (lf 532521)) (node (lf 1745107) (lf 950367284923760682) (lf 1745107) (lf 1745107)) (node (lf 68727329415221) (lf 9003074050948594499626) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 114909770817673) (lf 16912449571) (lf 114909770817673) (lf 114909770817673)) (node (lf 864792845361676440) (lf 7379562412976084877352) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 1007691) (lf 8560226073697495678984) (lf 1007691) (lf 1007691)) (lf 16980549869)) (node (node (lf 6789122479188201341064) (lf 1143993478645252112) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1630279) (lf 138552693194836) (lf 1630279) (lf 1630279)) (node (lf 1876131) (lf 1098966279539032078) (lf 1876131) (lf 1876131)) (lf 3473693))) (node (node (node (lf 1543626759) (lf 3178861) (lf 1543626759) (lf 1543626759)) (node (lf 7046766631) (lf 7527136356769936703512) (lf 7046766631) (lf 7046766631)) (node (lf 131405532684431) (lf 1062972117002059788) (lf 131405532684431) (lf 131405532684431)) (node (lf 7584194637) (lf 6789167521225479897124) (lf 7584194637) (lf 7584194637))) (node (node (lf 79174300680324) (lf 878300893987373086) (lf 79174300680324) (lf 79174300680324)) (node (lf 133603213615283) (lf 1135030259721961500) (lf 133603213615283) (lf 133603213615283)) (node (lf 9003002017000365523092) (lf 1044957721445335096) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 9298262528114529304756) (lf 9003074058645175894072) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 46731190509587) (lf 900825489529700416) (lf 46731190509587) (lf 46731190509587)) (node (lf 16980123829) (lf 138550545711156) (lf 16980123829) (lf 16980123829)) (node (lf 2056395) (lf 738678309214519308) (lf 2056395) (lf 2056395)) (lf 17114833089)) (node (node (lf 12550627475) (lf 9297969740255699828752) (lf 12550627475) (lf 12550627475)) (node (lf 99135164195684672269221896) (lf 9298086856935755857978) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 7852630117) (lf 6272631656766815633428) (lf 7852630117) (lf 7852630117)) (lf 3326247))) (node (node (node (lf 22541666230281) (lf 3219847) (lf 22541666230281) (lf 22541666230281)) (node (lf 101716168319113) (lf 9372080980121890029592) (lf 101716168319113) (lf 101716168319113)) (node (lf 62127843434513) (lf 122606956314666) (lf 62127843434513) (lf 62127843434513)) (node (lf 132507192058063) (lf 9002839860469435924516) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 113809185431687) (lf 13087604776) (lf 113809185431687) (lf 113809185431687)) (node (lf 64324987297813) (lf 138549069316126) (lf 64324987297813) (lf 64324987297813)) (node (lf 1777815) (lf 7674485120582419595272) (lf 1777815) (lf 1777815)) (lf 1108019664322756792)) (node (node (lf 810731505810817156) (lf 1135017070347386952) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 140200551866527) (lf 113262180548666) (lf 140200551866527) (lf 140200551866527)) (node (lf 15101305037) (lf 9002749775282748817420) (lf 15101305037) (lf 15101305037)) (lf 3187075)) (node (node (lf 8191075032088930599054) (lf 7527136352371890192400) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 7181295691) (lf 7822347334334842257472) (lf 7181295691) (lf 7181295691)) (node (lf 7047274535) (lf 9002839851673342902292) (lf 7047274535) (lf 7047274535)) (lf 3506497))))) (node (node (node (node (node (lf 155653) (lf 3227973) (lf 155653) (lf 155653)) (node (lf 88521357598865) (lf 7527172381168909221904) (lf 88521357598865) (lf 88521357598865)) (node (lf 15772278987) (lf 8265096213702441074752) (lf 15772278987) (lf 15772278987)) (node (lf 15638257831) (lf 8781713109969049321492) (lf 15638257831) (lf 15638257831))) (node (node (lf 79791760605864921497911300) (lf 3473789) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1044936279962468488) (lf 1008893184392282140) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 53331750395921) (lf 116012436684880) (lf 53331750395921) (lf 53331750395921)) (node (lf 140203773452495) (lf 8707800041680603316260) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 113810124955787) (lf 1135014319756378152) (lf 113810124955787) (lf 113810124955787)) (node (lf 134702322573477) (lf 7379562407478526738462) (lf 134702322573477) (lf 134702322573477)) (node (lf 2023647) (lf 765699906710355976) (lf 2023647) (lf 2023647)) (lf 8389615675)) (node (node (lf 954862087250813060) (lf 1135019269370642508) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 175926223028280) (lf 139650460008506) (lf 175926223028280) (lf 175926223028280)) (node (lf 1135030266232471756) (lf 7231889365801174908940) (lf 1135030266232471756) (lf 1135030266232471756)) (lf 3260675))) (node (node (node (lf 1335443) (lf 3539279) (lf 1335443) (lf 1335443)) (node (lf 417827) (lf 6641584554839210524696) (lf 417827) (lf 417827)) (node (lf 112713566560397) (lf 9298239989218691383372) (lf 112713566560397) (lf 112713566560397)) (node (lf 15638257833) (lf 882798996190953514) (lf 15638257833) (lf 15638257833))) (node (node (lf 110512261243017) (lf 10939990040) (lf 110512261243017) (lf 110512261243017)) (node (lf 11476983951) (lf 12885426204) (lf 11476983951) (lf 11476983951)) (node (lf 114912724066449) (lf 1004417077119418404) (lf 114912724066449) (lf 114912724066449)) (node (lf 16175194345) (lf 8707664936990316838954) (lf 16175194345) (lf 16175194345))) (node (node (lf 5435957261) (lf 13826023502) (lf 5435957261) (lf 5435957261)) (node (lf 1405158271937314856) (lf 7822230227550390878248) (lf 1405158271937314856) (lf 1405158271937314856)) (node (lf 14564368537) (lf 8707628889501600137224) (lf 14564368537) (lf 14564368537)) (lf 1711436586065756268)) (node (node (lf 10330573011789929414664) (lf 83572547584016) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 97926681115943859833552900) (lf 123158993305676) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15101304993) (lf 8781587004781436207116) (lf 15101304993) (lf 15101304993)) (lf 3293461))) (node (node (node (lf 11074084997) (lf 3514795) (lf 11074084997) (lf 11074084997)) (node (lf 1324114368224616482) (lf 113259898847256) (lf 1324114368224616482) (lf 1324114368224616482)) (node (lf 1695823) (lf 1004380791624548364) (lf 1695823) (lf 1695823)) (node (lf 15906726059) (lf 1098992669026058320) (lf 15906726059) (lf 15906726059))) (node (node (lf 13624500363) (lf 107215269134364) (lf 13624500363) (lf 13624500363)) (node (lf 925713) (lf 954868679756480540) (lf 925713) (lf 925713)) (node (lf 64327135043605) (lf 1071972721200316458) (lf 64327135043605) (lf 64327135043605)) (node (lf 13724904574675183108148) (lf 8707746006181656166450) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 936836693155233928) (lf 17047249022) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 94905178124557991190806554) (lf 9298023796645367906344) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1810643) (lf 720654015100207116) (lf 1810643) (lf 1810643)) (lf 69826975227967)) (node (node (lf 7969822190145161560200) (lf 7379409277394614468624) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 15503794375) (lf 138554572243056) (lf 15503794375) (lf 15503794375)) (node (lf 1990891) (lf 8707800029585975410702) (lf 1990891) (lf 1990891)) (lf 3473695))) (node (node (node (lf 13355786375) (lf 3482023) (lf 13355786375) (lf 13355786375)) (node (lf 7046766629) (lf 9371810764144247308312) (lf 7046766629) (lf 7046766629)) (node (lf 8781650092016033906830) (lf 1062972117136277518) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 9298240007368016167116) (lf 6789203550022498926628) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 112159850864772) (lf 878304192522305566) (lf 112159850864772) (lf 112159850864772)) (node (lf 1089973376418857106) (lf 7527028273677414498334) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 974931) (lf 1062972120357503038) (lf 974931) (lf 974931)) (node (lf 2089207) (lf 8781713156148537688168) (lf 2089207) (lf 2089207))) (node (node (lf 46732801187861) (lf 954868685058244672) (lf 46732801187861) (lf 46732801187861)) (node (lf 16913006772) (lf 7527172400960118521908) (lf 16913006772) (lf 16913006772)) (node (lf 6510321749) (lf 855771899526365196) (lf 6510321749) (lf 6510321749)) (lf 2072817)) (node (node (lf 1279072873654468628) (lf 112159850332176) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 128107668906181) (lf 9372080998813587701818) (lf 128107668906181) (lf 128107668906181)) (node (lf 6778560549) (lf 6789149498030877360148) (lf 6778560549) (lf 6778560549)) (lf 3309875)))) (node (node (node (node (lf 1106053) (lf 3375433) (lf 1106053) (lf 1106053)) (node (lf 123705863954577) (lf 9298086833846011674640) (lf 123705863954577) (lf 123705863954577)) (node (lf 42336231399437) (lf 8855446067257749012544) (lf 42336231399437) (lf 42336231399437)) (node (lf 15503777959) (lf 801730904363253796) (lf 15503777959) (lf 15503777959))) (node (node (lf 84122371432583) (lf 3383707) (lf 84122371432583) (lf 84122371432583)) (node (lf 15772115115) (lf 864783491727163420) (lf 15772115115) (lf 15772115115)) (node (lf 62127843385361) (lf 129757338665068) (lf 62127843385361) (lf 62127843385361)) (node (lf 1974385) (lf 8707628905994274553894) (lf 1974385) (lf 1974385))) (node (node (lf 13892706439) (lf 13087703092) (lf 13892706439) (lf 13892706439)) (node (lf 16443187381) (lf 8265006123018195828766) (lf 16443187381) (lf 16443187381)) (node (lf 2023575) (lf 6567779555349635563528) (lf 2023575) (lf 2023575)) (lf 17114833147)) (node (node (lf 1677910023) (lf 1080980471888609364) (lf 1677910023) (lf 1677910023)) (node (lf 1581217) (lf 116561118134336) (lf 1581217) (lf 1581217)) (node (lf 778271) (lf 9002776796880513089548) (lf 778271) (lf 778271)) (lf 3350935))) (node (node (node (lf 872488965) (lf 3490133) (lf 872488965) (lf 872488965)) (node (lf 1466531) (lf 7822176175558769311768) (lf 1466531) (lf 1466531)) (node (lf 121510062301325) (lf 9372081013107238862932) (lf 121510062301325) (lf 121510062301325)) (node (lf 128108474212521) (lf 1098971778305130538) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 7379454317793297612932) (lf 900827138058944536) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 12819161231) (lf 14227767324) (lf 12819161231) (lf 12819161231)) (node (lf 123709085524113) (lf 1098994318561935396) (lf 123709085524113) (lf 123709085524113)) (node (lf 1085498367919587536) (lf 9002839863767970807850) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 88520417992845) (lf 14228676692) (lf 88520417992845) (lf 88520417992845)) (node (lf 101716973658265) (lf 116559507521576) (lf 101716973658265) (lf 101716973658265)) (node (lf 1777865) (lf 8707664918298619166728) (lf 1777865) (lf 1777865)) (lf 2072827)) (node (node (lf 88520954929301) (lf 8855121781696298680336) (lf 88520954929301) (lf 88520954929301)) (node (lf 117111478853765) (lf 116562057658446) (lf 117111478853765) (lf 117111478853765)) (node (lf 843877) (lf 9003074034455920082956) (lf 843877) (lf 843877)) (lf 3424537))) (node (node (node (lf 13221601413) (lf 3228003) (lf 13221601413) (lf 13221601413)) (node (lf 15503515783) (lf 138548666662936) (lf 15503515783) (lf 15503515783)) (node (lf 100948774286038799349235726) (lf 950349690724188172) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16846250155) (lf 1099008062188847212) (lf 16846250155) (lf 16846250155))) (node (node (lf 1946296333) (lf 116561319460892) (lf 1946296333) (lf 1946296333)) (node (lf 1369155863667081232) (lf 1008916274136809500) (lf 1369155863667081232) (lf 1369155863667081232)) (node (lf 134704738771141) (lf 1004403883919212594) (lf 134704738771141) (lf 134704738771141)) (node (lf 16443662517) (lf 8781713126461723738162) (lf 16443662517) (lf 16443662517))) (node (node (lf 10134659219) (lf 1008913531397734458) (lf 10134659219) (lf 10134659219)) (node (lf 12550824091) (lf 8855446054063609479208) (lf 12550824091) (lf 12550824091)) (node (lf 1827027) (lf 6272559594774731063308) (lf 1827027) (lf 1827027)) (lf 14093884494345342271550)) (node (node (lf 1946378251) (lf 7379454313390888255504) (lf 1946378251) (lf 1946378251)) (node (lf 8486430125394151096454) (lf 7600923351756606799930) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1597603) (lf 765699907515662356) (lf 1597603) (lf 1597603)) (lf 3195173))) (node (node (node (lf 13356032135) (lf 3228021) (lf 13356032135) (lf 13356032135)) (node (lf 7046897705) (lf 9298077831044803428376) (lf 7046897705) (lf 7046897705)) (node (lf 62127843434573) (lf 950352989795991572) (lf 62127843434573) (lf 62127843434573)) (node (lf 1135037413930598604) (lf 8707664933691781955620) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 9961376916589078724614) (lf 918841536971112478) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 64325255864371) (lf 105563719991326) (lf 64325255864371) (lf 64325255864371)) (node (lf 581655) (lf 1099008066416705644) (lf 581655) (lf 581655)) (lf 2023669)) (node (node (lf 99516071190675) (lf 1080971125838446656) (lf 99516071190675) (lf 99516071190675)) (node (lf 69823350956063) (lf 9298113875234985246772) (lf 69823350956063) (lf 69823350956063)) (node (lf 6241820749) (lf 1062937482385784844) (lf 6241820749) (lf 6241820749)) (lf 16980517057)) (node (node (lf 1302559) (lf 131951059927056) (lf 1302559) (lf 1302559)) (node (lf 7969930299079227113608) (lf 8855337980866691924032) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 15638241445) (lf 8560054943508725055508) (lf 15638241445) (lf 15638241445)) (lf 3391803)))) (node (node (node (node (lf 1597573) (lf 3490121) (lf 1597573) (lf 1597573)) (node (lf 864779649745617040) (lf 810731499300290584) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 59928551661581) (lf 7600977402648716738632) (lf 59928551661581) (lf 59928551661581)) (node (lf 13282160193960349040712) (lf 1044925284241702948) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 110512261111943) (lf 3539327) (lf 110512261111943) (lf 110512261111943)) (node (lf 892971) (lf 1080956277062172700) (lf 892971) (lf 892971)) (node (lf 132505178595533) (lf 1004396186398179364) (lf 132505178595533) (lf 132505178595533)) (node (lf 7584211025) (lf 7674674288259443916838) (lf 7584211025) (lf 7584211025))) (node (node (lf 9346855575561) (lf 1144013272338382900) (lf 9346855575561) (lf 9346855575561)) (node (lf 134702322458773) (lf 7600959365160463040542) (lf 134702322458773) (lf 134702322458773)) (node (lf 5973385289) (lf 6567788562548890320904) (lf 5973385289) (lf 5973385289)) (lf 17114816747)) (node (node (lf 10671562903) (lf 1135030264486920288) (lf 10671562903) (lf 10671562903)) (node (lf 1630403) (lf 139650862661696) (lf 1630403) (lf 1630403)) (node (lf 1826975) (lf 8707664920497642422284) (lf 1826975) (lf 1826975)) (lf 3293449))) (node (node (node (lf 1409392645) (lf 3490139) (lf 1409392645) (lf 1409392645)) (node (lf 125906229436549) (lf 7379508360984463310872) (lf 125906229436549) (lf 125906229436549)) (node (lf 130305886822541) (lf 122606285029384) (lf 130305886822541) (lf 130305886822541)) (node (lf 15638012073) (lf 1098976176351641650) (lf 15638012073) (lf 15638012073))) (node (node (lf 1006739467) (lf 1080971123154092056) (lf 1006739467) (lf 1006739467)) (node (lf 130853293572238) (lf 17046683676) (lf 130853293572238) (lf 130853293572238)) (node (lf 8855446076609906933904) (lf 950357389318963242) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 16846315699) (lf 8707800044979138199594) (lf 16846315699) (lf 16846315699))) (node (node (lf 88520417976457) (lf 16107462768) (lf 88520417976457) (lf 88520417976457)) (node (lf 12953526441) (lf 139649252048936) (lf 12953526441) (lf 12953526441)) (node (lf 1007709) (lf 8707691939896383438856) (lf 1007709) (lf 1007709)) (lf 2072821)) (node (node (lf 101715094446217) (lf 1008885487810871312) (lf 101715094446217) (lf 101715094446217)) (node (lf 8412634141899923931268) (lf 139651802185806) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1925349) (lf 882793497424855054) (lf 1925349) (lf 1925349)) (lf 3375389))) (node (node (node (lf 7231862348606289805445) (lf 3211625) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 31338833174565) (lf 9297996766251510611992) (lf 31338833174565) (lf 31338833174565)) (node (lf 131405666967751) (lf 950357387305697292) (lf 131405666967751) (lf 131405666967751)) (node (lf 68727060930661) (lf 8560036937906308562980) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 81000833945388945089052676) (lf 139651063988252) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11289920812058490978322) (lf 1135019264605519900) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 8117540287063797563540) (lf 1099000916571226162) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 16443547829) (lf 8707908139066776682552) (lf 16443547829) (lf 16443547829))) (node (node (lf 12013756563) (lf 1135014320964337722) (lf 12013756563) (lf 12013756563)) (node (lf 12953542837) (lf 116560312827956) (lf 12953542837) (lf 12953542837)) (node (lf 1728715) (lf 8559955859918876213260) (lf 1728715) (lf 1728715)) (lf 9408965512754617893054)) (node (node (lf 10671579283) (lf 98965710602256) (lf 10671579283) (lf 10671579283)) (node (lf 57729259970569) (lf 8855355991966666555450) (lf 57729259970569) (lf 57729259970569)) (node (lf 7852597349) (lf 1062937482922655764) (lf 7852597349) (lf 7852597349)) (lf 3162407))) (node (node (node (lf 40133852209159) (lf 3252619) (lf 40133852209159) (lf 40133852209159)) (node (lf 92919941079177) (lf 9371954879332323426328) (lf 92919941079177) (lf 92919941079177)) (node (lf 44535523123217) (lf 122606553661476) (lf 44535523123217) (lf 44535523123217)) (node (lf 69826438324303) (lf 8560118002699601379364) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 113809185431691) (lf 1135014319085289502) (lf 113809185431691) (lf 113809185431691)) (node (lf 31339638464533) (lf 116558836432926) (lf 31339638464533) (lf 31339638464533)) (node (lf 1827033) (lf 6567671468958578475016) (lf 1827033) (lf 1827033)) (lf 2007225)) (node (node (lf 117108257235077) (lf 1144021520621748288) (lf 117108257235077) (lf 117108257235077)) (node (lf 12953575583) (lf 105565599039546) (lf 12953575583) (lf 12953575583)) (node (lf 6241755165) (lf 6789140486433576091660) (lf 6241755165) (lf 6241755165)) (lf 1843393)) (node (node (lf 10551960982613777367054) (lf 9297996761853464100880) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 8560262142083443753096) (lf 8855355995265201438784) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16443547813) (lf 8707664924895688933396) (lf 16443547813) (lf 16443547813)) (lf 3350935)))) (node (node (node (node (lf 1597575) (lf 3490125) (lf 1597575) (lf 1597575)) (node (lf 1008911880453030032) (lf 6198817661073102192664) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 100344827939107644646129676) (lf 8265096218100487585864) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 13282160193960348811304) (lf 828753601639153702) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 110511187370117) (lf 13087408144) (lf 110511187370117) (lf 110511187370117)) (node (lf 303117) (lf 1080962874132037660) (lf 303117) (lf 303117)) (node (lf 123709085573265) (lf 1004403882979688484) (lf 123709085573265) (lf 123709085573265)) (node (lf 7584161873) (lf 9003074048749571244070) (lf 7584161873) (lf 7584161873))) (node (node (lf 44531361898505) (lf 12886237248) (lf 44531361898505) (lf 44531361898505)) (node (lf 35737953542169) (lf 8265069173412979130398) (lf 35737953542169) (lf 35737953542169)) (node (lf 5973286937) (lf 8560036922513145774088) (lf 5973286937) (lf 5973286937)) (lf 9372081034555501134010)) (node (node (lf 711652314142883974) (lf 1144046257687216240) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 55530505183301) (lf 131954818023496) (lf 55530505183301) (lf 55530505183301)) (node (lf 1585320401457348696) (lf 7674701295563557027852) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3293455))) (node (node (node (lf 4630683653) (lf 3408225) (lf 4630683653) (lf 4630683653)) (node (lf 8412526037914533249156) (lf 102264782405656) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 8707800064226900869260) (lf 1004407179635572744) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7181262891) (lf 882809991307231294) (lf 7181262891) (lf 7181262891))) (node (node (lf 13624254603) (lf 286748) (lf 13624254603) (lf 13624254603)) (node (lf 335889) (lf 1144016568389681180) (lf 335889) (lf 335889)) (node (lf 1728707) (lf 950373881993625642) (lf 1728707) (lf 1728707)) (node (lf 68727329300565) (lf 8707691962986127622194) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 720655664502898824) (lf 16912769148) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 1531963) (lf 7600923341861002149928) (lf 1531963) (lf 1531963)) (node (lf 614427) (lf 8707800026287440527368) (lf 614427) (lf 614427)) (lf 16980549853)) (node (node (lf 7969714099905612644488) (lf 6198817656675055681552) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 5302198343) (lf 139652204838996) (lf 5302198343) (lf 5302198343)) (node (lf 1925351) (lf 6567779558648170446862) (lf 1925351) (lf 1925351)) (lf 3490077))) (node (node (node (lf 2617368583) (lf 3244397) (lf 2617368583) (lf 2617368583)) (node (lf 57728185999399) (lf 7600923333064909127704) (lf 57728185999399) (lf 57728185999399)) (node (lf 8781650092566125297862) (lf 1098994316951322636) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 8389501005) (lf 7231889378995314442276) (lf 8389501005) (lf 8389501005))) (node (node (lf 918813498284261508) (lf 10603487262) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 837768498751226002) (lf 1135039055815114780) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 729159) (lf 1062965522885083192) (lf 729159) (lf 729159)) (node (lf 2023543) (lf 9003074065242245660740) (lf 2023543) (lf 2023543))) (node (node (lf 29139004497941) (lf 900827140743299136) (lf 29139004497941) (lf 29139004497941)) (node (lf 12886425780) (lf 139650057355316) (lf 12886425780) (lf 12886425780)) (node (lf 1663131) (lf 747685508469276684) (lf 1663131) (lf 1663131)) (lf 2089201)) (node (node (lf 12550627467) (lf 9371756716550672252944) (lf 12550627467) (lf 12550627467)) (node (lf 99135754527527676485877768) (lf 9371900854828492554298) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 7315693637) (lf 6567779561946705330196) (lf 7315693637) (lf 7315693637)) (lf 3178801))) (node (node (node (lf 40133852274697) (lf 3375485) (lf 40133852274697) (lf 40133852274697)) (node (lf 128105521160357) (lf 756691601501437980) (lf 128105521160357) (lf 128105521160357)) (node (lf 53331750395977) (lf 122607493185586) (lf 53331750395977) (lf 53331750395977)) (node (lf 16175194343) (lf 7674728330355460833316) (lf 16175194343) (lf 16175194343))) (node (node (lf 10671497359) (lf 878307491728326696) (lf 10671497359) (lf 10671497359)) (node (lf 12416622771) (lf 139648580960286) (lf 12416622771) (lf 12416622771)) (node (lf 1728711) (lf 720657313366704136) (lf 1728711) (lf 1728711)) (lf 2056315)) (node (node (lf 954846693886673028) (lf 1144024267454660680) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 17114325151) (lf 116560715481146) (lf 17114325151) (lf 17114325151)) (node (lf 16980386013) (lf 6272640659568023879692) (lf 16980386013) (lf 16980386013)) (lf 3195139)) (node (node (lf 8191210140627843104918) (lf 7600923328666862616592) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 5302214667) (lf 8265069192104676802624) (lf 5302214667) (lf 5302214667)) (node (lf 7449927719) (lf 8707745989688981749780) (lf 7449927719) (lf 7449927719)) (lf 3522881))))) (node (node (node (node (node (lf 286725) (lf 3260741) (lf 286725) (lf 286725)) (node (lf 106113677910169) (lf 7600977371862391160848) (lf 106113677910169) (lf 106113677910169)) (node (lf 13893197963) (lf 8855392024062220468288) (lf 13893197963) (lf 13893197963)) (node (lf 16040911047) (lf 9003074038853966594068) (lf 16040911047) (lf 16040911047))) (node (node (lf 79791760605869319544422404) (lf 3506557) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 1044936279962452104) (lf 1134993975837704220) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 62127843418129) (lf 122609506451536) (lf 62127843418129) (lf 62127843418129)) (node (lf 17114718439) (lf 9002947946860493013028) (lf 17114718439) (lf 17114718439))) (node (node (lf 13892706443) (lf 1144006675268616232) (lf 13892706443) (lf 13892706443)) (node (lf 134702322573461) (lf 7527136360068471586846) (lf 134702322573461) (lf 134702322573461)) (node (lf 1826967) (lf 828750301493657608) (lf 1826967) (lf 1826967)) (lf 8523833459)) (node (node (lf 1237015) (lf 1144026468625399884) (lf 1237015) (lf 1237015)) (node (lf 1581247) (lf 109964048269376) (lf 1581247) (lf 1581247)) (node (lf 794719) (lf 7674611223571009454092) (lf 794719) (lf 794719)) (lf 3293443))) (node (node (node (lf 1597587) (lf 3391829) (lf 1597587) (lf 1597587)) (node (lf 1351843) (lf 92369177608216) (lf 1351843) (lf 1351843)) (node (lf 130305886871693) (lf 9372081008709192351820) (lf 130305886871693) (lf 130305886871693)) (node (lf 16175145189) (lf 936842191719497770) (lf 16175145189) (lf 16175145189))) (node (node (lf 6198790635083801870468) (lf 13087473688) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 16040419495) (lf 13422362652) (lf 16040419495) (lf 16040419495)) (node (lf 132506252353741) (lf 1044957720103157796) (lf 132506252353741) (lf 132506252353741)) (node (lf 16175177961) (lf 9002812842170206535722) (lf 16175177961) (lf 16175177961))) (node (node (lf 5435957257) (lf 14227767331) (lf 5435957257) (lf 5435957257)) (node (lf 1405154423310975000) (lf 102265856147496) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 15101272265) (lf 7231925392399170682888) (lf 15101272265) (lf 15101272265)) (lf 1711436586065756252)) (node (node (lf 10330573028832560988180) (lf 7084234350616960499728) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 117111747322053) (lf 131955086458956) (lf 117111747322053) (lf 117111747322053)) (node (lf 15101272225) (lf 8707908114877520871436) (lf 15101272225) (lf 15101272225)) (lf 3326229))) (node (node (node (lf 13221568645) (lf 3539297) (lf 13221568645) (lf 13221568645)) (node (lf 10847144904496058220550) (lf 116558433779736) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 61028331806735) (lf 950340894631034892) (lf 61028331806735) (lf 61028331806735)) (node (lf 16846282987) (lf 1062977066146562152) (lf 16846282987) (lf 16846282987))) (node (node (lf 7453250302387237781643) (lf 109964249595932) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 4362412049) (lf 1080969471201902620) (lf 4362412049) (lf 4362412049)) (node (lf 102762974726248130400632900) (lf 1098994318964588586) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 112434676543674628493180980) (lf 8560226096787239862322) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 936836693155217544) (lf 864793393975787578) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 12819325107) (lf 9371810772940340330536) (lf 12819325107) (lf 12819325107)) (node (lf 1810635) (lf 7674485122781442850828) (lf 1810635) (lf 1810635)) (lf 14093884496544902529118)) (node (node (lf 1269787) (lf 8855148803294062952464) (lf 1269787) (lf 1269787)) (node (lf 13490512007) (lf 139654083887216) (lf 13490512007) (lf 13490512007)) (node (lf 1925315) (lf 8781587005880947834894) (lf 1925315) (lf 1925315)) (lf 3490079))) (node (node (node (lf 11208351879) (lf 3506545) (lf 11208351879) (lf 11208351879)) (node (lf 57728185999397) (lf 8855337958876459368472) (lf 57728185999397) (lf 57728185999397)) (node (lf 1712209) (lf 116009215361044) (lf 1712209) (lf 1712209)) (node (lf 1135039063399416036) (lf 7010564478907416199204) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 1171471) (lf 864780749256523806) (lf 1171471) (lf 1171471)) (node (lf 1482805) (lf 98966650126366) (lf 1482805) (lf 1482805)) (node (lf 679959) (lf 1099000917779185732) (lf 679959) (lf 679959)) (node (lf 2023655) (lf 9003074085033454960744) (lf 2023655) (lf 2023655))) (node (node (lf 46732801122309) (lf 954870336271843392) (lf 46732801122309) (lf 46732801122309)) (node (lf 1564735) (lf 7822338320538517733428) (lf 1564735) (lf 1564735)) (node (lf 6510321741) (lf 882793497290637324) (lf 6510321741) (lf 6510321741)) (lf 2072801)) (node (node (lf 1279072873654468620) (lf 113259361976336) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 128106595131529) (lf 7600959383852160712768) (lf 128106595131529) (lf 128106595131529)) (node (lf 15906709733) (lf 8707610881700160389140) (lf 15906709733) (lf 15906709733)) (lf 3326259)))) (node (node (node (node (lf 1138821) (lf 3408201) (lf 1138821) (lf 1138821)) (node (lf 106113677861009) (lf 9298239956233342550032) (lf 106113677861009) (lf 106113677861009)) (node (lf 59928551710733) (lf 9298239982621621616704) (lf 59928551710733) (lf 59928551710733)) (node (lf 1908841) (lf 828752502127525924) (lf 1908841) (lf 1908841))) (node (node (lf 92918464454791) (lf 3408255) (lf 92918464454791) (lf 92918464454791)) (node (lf 1053944578863022218) (lf 918826688060915740) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 62128917192721) (lf 134155385176180) (lf 62128917192721) (lf 62128917192721)) (node (lf 7584211053) (lf 6789203551122010554406) (lf 7584211053) (lf 7584211053))) (node (node (lf 13892837519) (lf 878307492533633076) (lf 13892837519) (lf 13892837519)) (node (lf 12148056213) (lf 8855301933377975222302) (lf 12148056213) (lf 12148056213)) (node (lf 9076798002143725928598) (lf 6789140484234552836104) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 16980599027)) (node (node (lf 2080563219) (lf 1144030866671910996) (lf 2080563219) (lf 2080563219)) (node (lf 1597507) (lf 123158187999296) (lf 1597507) (lf 1597507)) (node (lf 1843423) (lf 6789203536828359393292) (lf 1843423) (lf 1843423)) (lf 3547567))) (node (node (node (lf 1409359877) (lf 3424599) (lf 1409359877) (lf 1409359877)) (node (lf 88255274414891845003001860) (lf 8855193843688383250456) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 130306155323533) (lf 9372081019704308629600) (lf 130306155323533) (lf 130306155323533)) (node (lf 16175145161) (lf 828760198708920370) (lf 16175145161) (lf 16175145161))) (node (node (lf 7379454317793767399558) (lf 918841536568459288) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 16040583335) (lf 15033171996) (lf 16040583335) (lf 16040583335)) (node (lf 132505178546321) (lf 1099000915631702052) (lf 132505178546321) (lf 132505178546321)) (node (lf 7852679219) (lf 7674728333653995716650) (lf 7852679219) (lf 7852679219))) (node (node (lf 114908697059469) (lf 15033720928) (lf 114908697059469) (lf 114908697059469)) (node (lf 12416622761) (lf 123156577386536) (lf 12416622761) (lf 12416622761)) (node (lf 14564270233) (lf 8781451894593591590920) (lf 14564270233) (lf 14564270233)) (lf 16980599029)) (node (node (lf 84122774184073) (lf 810727101253779472) (lf 84122774184073) (lf 84122774184073)) (node (lf 125908377247941) (lf 123159127523406) (lf 125908377247941) (lf 125908377247941)) (node (lf 942183) (lf 720657313769357326) (lf 942183) (lf 942183)) (lf 3473689))) (node (node (node (lf 11074183301) (lf 3260771) (lf 11074183301) (lf 11074183301)) (node (lf 1035920284480454790) (lf 139648178307096) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 100949364644900102929465358) (lf 1004392886252634124) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 15772246187) (lf 6567788577942053109796) (lf 15772246187) (lf 15772246187))) (node (node (lf 42333143965709) (lf 123158389325852) (lf 42333143965709) (lf 42333143965709)) (node (lf 1466419) (lf 1135017065582231580) (lf 1466419) (lf 1466419)) (node (lf 119311307415701) (lf 1062965522482430002) (lf 119311307415701) (lf 119311307415701)) (node (lf 16980549861) (lf 9003074055346641010738) (lf 16980549861) (lf 16980549861))) (node (node (lf 10403094675) (lf 1080966176089964602) (lf 10403094675) (lf 10403094675)) (node (lf 12550758555) (lf 102266661453876) (lf 12550758555) (lf 12550758555)) (node (lf 1827019) (lf 6567707499954620760076) (lf 1827019) (lf 1827019)) (lf 115457101795695841518534718)) (node (node (lf 3959660571) (lf 7527028265980833103888) (lf 3959660571) (lf 3959660571)) (node (lf 1646665) (lf 8855301948771138011194) (lf 1646665) (lf 1646665)) (node (lf 8929278100447367282850) (lf 801728704534691860) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3260709))) (node (node (node (lf 7305658333200028598407) (lf 3277173) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 7046766601) (lf 8855364980474223640600) (lf 7046766601) (lf 7046766601)) (node (lf 44535523155985) (lf 1062965520469164052) (lf 44535523155985) (lf 44535523155985)) (node (lf 1135039063399366860) (lf 8781451909986754379812) (lf 1135039063399366860) (lf 1135039063399366860))) (node (node (lf 9961593089371192508422) (lf 954870333990141982) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 29140480991253) (lf 109961766567966) (lf 29140480991253) (lf 29140480991253)) (node (lf 974871) (lf 5239505895649074839560) (lf 974871) (lf 974871)) (lf 2023657)) (node (node (lf 117108257235091) (lf 1135012670153392192) (lf 117108257235091) (lf 117108257235091)) (node (lf 69823216705567) (lf 9298167918430513791028) (lf 69823216705567) (lf 69823216705567)) (node (lf 8389369941) (lf 1098966279404814348) (lf 8389369941) (lf 8389369941)) (lf 16980385985)) (node (node (lf 10551960965571011592206) (lf 138548129792016) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 8560226109437932765320) (lf 9371846814931498893376) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16443613413) (lf 8707628896098669903892) (lf 16443613413) (lf 16443613413)) (lf 3506491)))) (node (node (node (node (lf 1138823) (lf 3539273) (lf 1138823) (lf 1138823)) (node (lf 1008894837821472912) (lf 10200776728) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 100344827939109294114947140) (lf 8265060189303468556360) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 13282160193960349040680) (lf 1062939682751217700) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 84122371432581) (lf 1597475) (lf 84122371432581) (lf 84122371432581)) (node (lf 2885984269) (lf 1134999473395925020) (lf 2885984269) (lf 2885984269)) (node (lf 114912858316945) (lf 950357388916310052) (lf 114912858316945) (lf 114912858316945)) (node (lf 62129722695761) (lf 8560118003799113007142) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1140973581) (lf 1144021519816441908) (lf 1140973581) (lf 1140973581)) (node (lf 9002839869819446395028) (lf 8265042151815214858270) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 5973385241) (lf 6789149491433807593480) (lf 5973385241) (lf 5973385241)) (lf 17114816699)) (node (node (lf 10268893319) (lf 1144037463741677664) (lf 10268893319) (lf 10268893319)) (node (lf 1663171) (lf 113263120072776) (lf 1663171) (lf 1663171)) (node (lf 1843297) (lf 9002812825677532119052) (lf 1843297) (lf 1843297)) (lf 3326217))) (node (node (node (lf 2483134469) (lf 3539291) (lf 2483134469) (lf 2483134469)) (node (lf 810740302977712260) (lf 7527082313574408159256) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 130306960629901) (lf 1004392885984198664) (lf 130306960629901) (lf 130306960629901)) (node (lf 8855486620552901755048) (lf 936849888300892216) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 9597722763) (lf 1135014318682636312) (lf 9597722763) (lf 9597722763)) (node (lf 130854635782286) (lf 864793387331960860) (lf 130854635782286) (lf 130854635782286)) (node (lf 8855446076609772716176) (lf 950360687853895722) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 9224480056519836713138) (lf 8707908131370195288106) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 114908697043081) (lf 16107044931) (lf 114908697043081) (lf 114908697043081)) (node (lf 12953526425) (lf 8855274917277769089064) (lf 12953526425) (lf 12953526425)) (node (lf 761883) (lf 7674701293364533772296) (lf 761883) (lf 761883)) (lf 2072813)) (node (node (lf 119307280490633) (lf 1080943082922541072) (lf 119307280490633) (lf 119307280490633)) (node (lf 8412670170696942895236) (lf 123159530176596) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1990885) (lf 936836692953399310) (lf 1990885) (lf 1990885)) (lf 3391773))) (node (node (node (lf 1006706695) (lf 3309929) (lf 1006706695) (lf 1006706695)) (node (lf 3825541159) (lf 9371783742546483036184) (lf 3825541159) (lf 3825541159)) (node (lf 131405532717255) (lf 1004403881369075724) (lf 131405532717255) (lf 131405532717255)) (node (lf 68727060930637) (lf 9002758795676143108132) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 112709673787531) (lf 756694358199435294) (lf 112709673787531) (lf 112709673787531)) (node (lf 92487031319405306755432466) (lf 1135020364117164060) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 9003002018649834406036) (lf 1004407182856798264) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16443416757) (lf 8781695115361749106744) (lf 16443416757) (lf 16443416757))) (node (node (lf 7748434236364146507923) (lf 1144016570873266234) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16980123835) (lf 123157382692916) (lf 16980123835) (lf 16980123835)) (node (lf 2056403) (lf 8707529812508821061644) (lf 2056403) (lf 2056403)) (lf 2089213)) (node (node (lf 10671579275) (lf 7527082309176361648144) (lf 10671579275) (lf 10671579275)) (node (lf 57729796874249) (lf 9298077849736501100602) (lf 57729796874249) (lf 57729796874249)) (node (lf 7047258181) (lf 1071944682177413140) (lf 7047258181) (lf 7047258181)) (lf 3211559))) (node (node (node (lf 13745036271621) (lf 3449251) (lf 13745036271621) (lf 13745036271621)) (node (lf 128104447402149) (lf 9298239960631389061144) (lf 128104447402149) (lf 128104447402149)) (node (lf 62128917192783) (lf 122606687879206) (lf 62128917192783) (lf 62128917192783)) (node (lf 69826438291535) (lf 8707691955289546227748) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 87420906365063) (lf 1144021518340046878) (lf 87420906365063) (lf 87420906365063)) (node (lf 64325255864357) (lf 123155906297886) (lf 64325255864357) (lf 64325255864357)) (node (lf 1777863) (lf 7674476113383164837896) (lf 1777863) (lf 1777863)) (lf 1908953)) (node (node (lf 117110136316053) (lf 918844288233209928) (lf 117110136316053) (lf 117110136316053)) (node (lf 12819325087) (lf 109963645616186) (lf 12819325087) (lf 12819325087)) (node (lf 8389369885) (lf 7674584201973245181964) (lf 8389369885) (lf 8389369885)) (lf 1144052859925168320)) (node (node (lf 88521357615255) (lf 9371783738148436525072) (lf 88521357615255) (lf 88521357615255)) (node (lf 1663051) (lf 9298077853035035983936) (lf 1663051) (lf 1663051)) (node (lf 15369543845) (lf 9002812830075578630164) (lf 15369543845) (lf 15369543845)) (lf 3375425)))) (node (node (node (node (lf 1204363) (lf 3359055) (lf 1204363) (lf 1204363)) (node (lf 303139) (lf 86871619387416) (lf 303139) (lf 303139)) (node (lf 130306155323595) (lf 8265069198701746569292) (lf 130306155323595) (lf 130306155323595)) (node (lf 13282160193960214593576) (lf 1062940782262845478) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 92919001391241) (lf 864780748316999696) (lf 92919001391241) (lf 92919001391241)) (node (lf 892965) (lf 1135006070465789980) (lf 892965) (lf 892965)) (node (lf 132505178595473) (lf 1004407181514620964) (lf 132505178595473) (lf 132505178595473)) (node (lf 13577312605488510992464) (lf 6789203553321033809962) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 5435957263) (lf 13087801408) (lf 5435957263) (lf 5435957263)) (node (lf 31339638497305) (lf 8855392005370522796062) (lf 31339638497305) (lf 31339638497305)) (node (lf 15101272277) (lf 9002758780282980319240) (lf 15101272277) (lf 15101272277)) (lf 2072701)) (node (node (lf 1253401) (lf 1144046259834699888) (lf 1253401) (lf 1253401)) (node (lf 46734143692805) (lf 138551887888456) (lf 46734143692805) (lf 46734143692805)) (node (lf 1585320401457348688) (lf 7674728317161321299980) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3522833))) (node (node (node (lf 4630814725) (lf 3440993) (lf 4630814725) (lf 4630814725)) (node (lf 1026919682161262724) (lf 105563317338136) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 8707854109071898132620) (lf 950373879711924232) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16040960235) (lf 936853186835775550) (lf 16040960235) (lf 16040960235))) (node (node (lf 10403045515) (lf 1335324) (lf 10403045515) (lf 10403045515)) (node (lf 925737) (lf 900825483422728220) (lf 925737) (lf 925737)) (node (lf 1990867) (lf 1044951123436044330) (lf 1990867) (lf 1990867)) (node (lf 68727329300533) (lf 9002839868166017318962) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 7674566190327676371080) (lf 16912449603) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 34638576115755) (lf 7822284270745919422504) (lf 34638576115755) (lf 34638576115755)) (node (lf 1007643) (lf 8781587002582412951560) (lf 1007643) (lf 1007643)) (lf 16980484317)) (node (node (lf 7969822190145161576596) (lf 6641539514444890226704) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 6912860231) (lf 131956428636256) (lf 6912860231) (lf 6912860231)) (node (lf 1990887) (lf 8560090969007209201678) (lf 1990887) (lf 1990887)) (lf 3522845))) (node (node (node (lf 9597689991) (lf 3285391) (lf 9597689991) (lf 9597689991)) (node (lf 57727112241161) (lf 7822284261949826400280) (lf 57727112241161) (lf 57727112241161)) (node (lf 8191291231262545068174) (lf 1004392886386851854) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 110016824881924623630630988) (lf 7674611236765148987428) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 918813498284261508) (lf 10940039198) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 1089973376486105250) (lf 1144052852273938460) (lf 1089973376486105250) (lf 1089973376486105250)) (node (lf 974937) (lf 1062972119954849848) (lf 974937) (lf 974937)) (node (lf 8523800691) (lf 8707908152260916215888) (lf 8523800691) (lf 8523800691))) (node (node (lf 46731190542357) (lf 918839888039215168) (lf 46731190542357) (lf 46731190542357)) (node (lf 138551351525556) (lf 8265006135112823734324) (lf 138551351525556) (lf 138551351525556)) (node (lf 2056347) (lf 765699906978791436) (lf 2056347) (lf 2056347)) (lf 2089185)) (node (node (lf 837756402512576650) (lf 102264245534736) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 128106595147973) (lf 9298167921729048674362) (lf 128106595147973) (lf 128106595147973)) (node (lf 7315693605) (lf 6789140490831622602772) (lf 7315693605) (lf 7315693605)) (lf 3309873))) (node (node (node (lf 40134926016521) (lf 3391869) (lf 40134926016521) (lf 40134926016521)) (node (lf 128104447385737) (lf 10603446300) (lf 128104447385737) (lf 128104447385737)) (node (lf 62127843418185) (lf 122607895838776) (lf 62127843418185) (lf 62127843418185)) (node (lf 17114734831) (lf 8560172045895129923620) (lf 17114734831) (lf 17114734831))) (node (node (lf 113810124972175) (lf 1008898686447255592) (lf 113810124972175) (lf 113810124972175)) (node (lf 12148170917) (lf 7084387480700872769566) (lf 12148170917) (lf 12148170917)) (node (lf 2023635) (lf 6124985639985762959368) (lf 2023635) (lf 2023635)) (lf 8523849851)) (node (node (lf 954862087250813074) (lf 1144024269602144328) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 1144019871287689374) (lf 123157785346106) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 14832804045) (lf 8707610877302113878028) (lf 14832804045) (lf 14832804045)) (lf 3219847)) (node (node (lf 8191210140627843104910) (lf 8265006115321614434320) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 13893214411) (lf 8855365002464456196160) (lf 13893214411) (lf 13893214411)) (node (lf 16040927463) (lf 8707800032884510294036) (lf 16040927463) (lf 16040927463)) (lf 3547567))))) (node (node (node (node (node (lf 155655) (lf 3293509) (lf 155655) (lf 155655)) (node (lf 123705863954585) (lf 8265060158517142978576) (lf 123705863954585) (lf 123705863954585)) (node (lf 8634004080183119200394) (lf 9298113881832055013440) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16040911015) (lf 747687708834709540) (lf 16040911015) (lf 16040911015))) (node (node (lf 79791760605869320014209030) (lf 3539325) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 1400875) (lf 1144001175226662940) (lf 1400875) (lf 1400875)) (node (lf 62128917192777) (lf 127558315409512) (lf 62128917192777) (lf 62128917192777)) (node (lf 17114718415) (lf 9003074047650059616292) (lf 17114718415) (lf 17114718415))) (node (node (lf 10671480967) (lf 1144021519011135528) (lf 10671480967) (lf 10671480967)) (node (lf 12416622757) (lf 7600923336363444011038) (lf 12416622757) (lf 12416622757)) (node (lf 2023623) (lf 1062937482117349384) (lf 2023623) (lf 2023623)) (lf 8523833451)) (node (node (lf 1677910035) (lf 1008922877850550356) (lf 1677910035) (lf 1677910035)) (node (lf 12953526433) (lf 112163071557696) (lf 12953526433) (lf 12953526433)) (node (lf 778319) (lf 8560054939110678544396) (lf 778319) (lf 778319)) (lf 3318163))) (node (node (node (lf 7158066364012550996100) (lf 3424597) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1368227) (lf 7084306412609045069848) (lf 1368227) (lf 1368227)) (node (lf 114912724033677) (lf 9371954912317672259668) (lf 114912724033677) (lf 114912724033677)) (node (lf 15638241481) (lf 1044928582776586282) (lf 15638241481) (lf 15638241481))) (node (node (lf 7379382255801213173892) (lf 864780748853870616) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 12819193999) (lf 13690830876) (lf 12819193999) (lf 12819193999)) (node (lf 123709085556881) (lf 1062965521542905892) (lf 123709085556881) (lf 123709085556881)) (node (lf 16175177937) (lf 8560118005998136262698) (lf 16175177937) (lf 16175177937))) (node (node (lf 10035389073414974177288) (lf 14228414548) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 106115288703129) (lf 105564391079976) (lf 106115288703129) (lf 106115288703129)) (node (lf 1843417) (lf 7674647250169005228040) (lf 1843417) (lf 1843417)) (lf 1711436586065690716)) (node (node (lf 10330573028832560988168) (lf 7526956208386795044880) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 125907840344261) (lf 138552156323916) (lf 125907840344261) (lf 125907840344261)) (node (lf 15101206689) (lf 8781695091172493295628) (lf 15101206689) (lf 15101206689)) (lf 3375385))) (node (node (node (lf 10000375941) (lf 3162467) (lf 10000375941) (lf 10000375941)) (node (lf 11342766215) (lf 123155503644696) (lf 11342766215) (lf 11342766215)) (node (lf 61028197523471) (lf 1004384090159480844) (lf 61028197523471) (lf 61028197523471)) (node (lf 16040943819) (lf 1071984265401319528) (lf 16040943819) (lf 16040943819))) (node (node (lf 1155085) (lf 112161125400604) (lf 1155085) (lf 1155085)) (node (lf 7583834153) (lf 1135012667535654940) (lf 7583834153) (lf 7583834153)) (node (lf 102762089264516544363790356) (lf 1099000916034355242) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16980549875) (lf 8707908135768241799218) (lf 16980549875) (lf 16980549875))) (node (node (lf 1543675923) (lf 878307492936286266) (lf 1543675923) (lf 1543675923)) (node (lf 12819325099) (lf 7822320299542938452008) (lf 12819325099) (lf 12819325099)) (node (lf 2056413) (lf 720657313635139596) (lf 2056413) (lf 2056413)) (lf 14093884496544902398014)) (node (node (lf 2080612379) (lf 92368640737296) (lf 2080612379) (lf 2080612379)) (node (lf 15503843527) (lf 139654889193596) (lf 15503843527) (lf 15503843527)) (node (lf 1925283) (lf 9003074035555431710734) (lf 1925283) (lf 1925283)) (lf 3522847))) (node (node (node (lf 13355835527) (lf 3178869) (lf 13355835527) (lf 13355835527)) (node (lf 57727112224777) (lf 9371846792941266337816) (lf 57727112224777) (lf 57727112224777)) (node (lf 44535523156041) (lf 122606285127700) (lf 44535523156041) (lf 44535523156041)) (node (lf 1080994218402152652) (lf 7231925407792333471780) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 43432789811215) (lf 878307491057238046) (lf 43432789811215) (lf 43432789811215)) (node (lf 31339638579237) (lf 6862999530218191224862) (lf 31339638579237) (lf 31339638579237)) (node (lf 778263) (lf 1062972121565462608) (lf 778263) (lf 778263)) (node (lf 17114783987) (lf 9003083094431732973676) (lf 17114783987) (lf 17114783987))) (node (node (lf 83418980840614172431630340) (lf 1008913531800387648) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 35738356244511) (lf 9298077846437966217268) (lf 35738356244511) (lf 35738356244511)) (node (lf 8389402717) (lf 936836692819181580) (lf 8389402717) (lf 8389402717)) (lf 2072769)) (node (node (lf 10478164980977407000588) (lf 116557896908816) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 128107668971721) (lf 7822320312737077985344) (lf 128107668971721) (lf 128107668971721)) (node (lf 16443580645) (lf 6567806583544469602324) (lf 16443580645) (lf 16443580645)) (lf 3178809)))) (node (node (node (node (lf 1204357) (lf 3424585) (lf 1204357) (lf 1204357)) (node (lf 123705863905425) (lf 9372080975723843518480) (lf 123705863905425) (lf 123705863905425)) (node (lf 59928820162629) (lf 9372026958916594040896) (lf 59928820162629) (lf 59928820162629)) (node (lf 57731273269289) (lf 855774099891798052) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 110510650499207) (lf 3473791) (lf 110510650499207) (lf 110510650499207)) (node (lf 352293) (lf 954855485616750620) (lf 352293) (lf 352293)) (node (lf 114912858317001) (lf 1004393987374891044) (lf 114912858317001) (lf 114912858317001)) (node (lf 62129856913489) (lf 8707664934791293583398) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 7600770206283894702214) (lf 1008913530995081268) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 16443154597) (lf 9298023791147809767454) (lf 16443154597) (lf 16443154597)) (node (lf 1777753) (lf 7674584199774221926408) (lf 1777753) (lf 1777753)) (lf 16980598971)) (node (node (lf 2080563207) (lf 1135030259721961507) (lf 2080563207) (lf 2080563207)) (node (lf 565315) (lf 131954281152576) (lf 565315) (lf 565315)) (node (lf 1827023) (lf 7231925394598193938444) (lf 1827023) (lf 1827023)) (lf 3178761))) (node (node (node (lf 2483101701) (lf 3359067) (lf 2483101701) (lf 2483101701)) (node (lf 99517145063557) (lf 9371702677753190219800) (lf 99517145063557) (lf 99517145063557)) (node (lf 130306960629957) (lf 9372081028500401651824) (lf 130306960629957) (lf 130306960629957)) (node (lf 16175145129) (lf 855781796473192498) (lf 16175145129) (lf 16175145129))) (node (node (lf 7379454317793767399556) (lf 954870333587488792) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 104465014505614) (lf 16107044892) (lf 104465014505614) (lf 104465014505614)) (node (lf 8855446076609906966728) (lf 950352991003951142) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 16846332147) (lf 8560172049193664806954) (lf 16846332147) (lf 16846332147))) (node (node (lf 88520417992841) (lf 15033983072) (lf 88520417992841) (lf 88520417992841)) (node (lf 12416622745) (lf 131952670539816) (lf 12416622745) (lf 12416622745)) (node (lf 1777817) (lf 7674674271766769500168) (lf 1777817) (lf 1777817)) (lf 16980599021)) (node (node (lf 88520954912905) (lf 9663905808) (lf 88520954912905) (lf 88520954912905)) (node (lf 117111747289221) (lf 131955220676686) (lf 117111747289221) (lf 117111747289221)) (node (lf 106994141370981130044981282) (lf 8707529813608332689422) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3490073))) (node (node (node (lf 13221666949) (lf 3309923) (lf 13221666949) (lf 13221666949)) (node (lf 1384489) (lf 7084387477402337886232) (lf 1384489) (lf 1384489)) (node (lf 100949364644900102929432590) (lf 950352989259120652) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 9224444023324234301610) (lf 6789149506826970382372) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 5167521805) (lf 131954482479132) (lf 5167521805) (lf 5167521805)) (node (lf 11289668610479358230546) (lf 927853678659469340) (lf 11289668610479358230546) (lf 11289668610479358230546)) (node (lf 121510330671253) (lf 1062972119552196658) (lf 121510330671253) (lf 121510330671253)) (node (lf 16980549845) (lf 8707746009480191049784) (lf 16980549845) (lf 16980549845))) (node (node (lf 12013707411) (lf 1080971125435793466) (lf 12013707411) (lf 12013707411)) (node (lf 16845856939) (lf 105565196386356) (lf 16845856939) (lf 16845856939)) (node (lf 2056415) (lf 6789068428839538032652) (lf 2056415) (lf 2056415)) (lf 17114783983)) (node (node (lf 2080595987) (lf 8855193839290336739344) (lf 2080595987) (lf 2080595987)) (node (lf 57729796874309) (lf 9298023806540972556346) (lf 57729796874309) (lf 57729796874309)) (node (lf 1876069) (lf 828750302298963988) (lf 1876069) (lf 1876069)) (lf 3309861))) (node (node (node (lf 1122313) (lf 3309941) (lf 1122313) (lf 1122313)) (node (lf 57728185999369) (lf 9371873814539030609944) (lf 57728185999369) (lf 57728185999369)) (node (lf 53331750412361) (lf 1062972117538930708) (lf 53331750412361) (lf 53331750412361)) (node (lf 1957999) (lf 9002812838871671652388) (lf 1957999) (lf 1957999))) (node (node (lf 87420906365067) (lf 1008913529518686238) (lf 87420906365067) (lf 87420906365067)) (node (lf 64324987412517) (lf 112160789856286) (lf 64324987412517) (lf 64324987412517)) (node (lf 103367511432038938879508502) (lf 720652915320127496) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 2023609)) (node (node (lf 117110136283283) (lf 1135014321366990912) (lf 117110136283283) (lf 117110136283283)) (node (lf 1432179870104240158) (lf 9372026952319524274228) (lf 1432179870104240158) (lf 1432179870104240158)) (node (lf 6241820701) (lf 6272631652368769122316) (lf 6241820701) (lf 6241820701)) (lf 1974497)) (node (node (lf 10551960982613777399830) (lf 139647641436176) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 8560262138234951729288) (lf 7600977398250670227520) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 15906676933) (lf 9002776801278559600660) (lf 15906676933) (lf 15906676933)) (lf 3162431)))) (node (node (node (node (lf 1204359) (lf 3391821) (lf 1204359) (lf 1204359)) (node (lf 1008911880453079192) (lf 864774695634042904) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 100344237589254090412032012) (lf 8265069196502723313736) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 108807456308923179341512744) (lf 1098968479770247204) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 92918464454789) (lf 878285499884830736) (lf 92918464454789) (lf 92918464454789)) (node (lf 7315218469) (lf 12080021532) (lf 7315218469) (lf 7315218469)) (node (lf 123709085573321) (lf 1004400584444756004) (lf 123709085573321) (lf 123709085573321)) (node (lf 7584194665) (lf 8707691956389057855526) (lf 7584194665) (lf 7584194665))) (node (node (lf 44531361898509) (lf 12483584058) (lf 44531361898509) (lf 44531361898509)) (node (lf 1515577) (lf 8855337962174994251806) (lf 1515577) (lf 1515577)) (node (lf 6510288969) (lf 7231871349203642138632) (lf 6510288969) (lf 6510288969)) (lf 16846315707)) (node (node (lf 10671546515) (lf 1135039058432458864) (lf 10671546515) (lf 10671546515)) (node (lf 1613893) (lf 116561655005256) (lf 1613893) (lf 1613893)) (node (lf 12986944728738600517712) (lf 8707691942095406694412) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3195149))) (node (node (node (lf 4630618117) (lf 3318163) (lf 4630618117) (lf 4630618117)) (node (lf 1026919682362613922) (lf 8264952076524132401176) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 8707854109071898132676) (lf 950352988990685192) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1925227) (lf 1062950677867495480) (lf 1925227) (lf 1925227))) (node (node (lf 10403029131) (lf 1144021517937393688) (lf 10403029131) (lf 10403029131)) (node (lf 130854635749518) (lf 1080966172666970140) (lf 130854635749518) (lf 130854635749518)) (node (lf 696403) (lf 1004407181917274154) (lf 696403) (lf 696403)) (node (lf 2007157) (lf 9003056036550084984874) (lf 2007157) (lf 2007157))) (node (node (lf 114909770817677) (lf 16107724912) (lf 114909770817677) (lf 114909770817677)) (node (lf 12416524441) (lf 9371783751342576058408) (lf 12416524441) (lf 12416524441)) (node (lf 679963) (lf 7674728314962298044424) (lf 679963) (lf 679963)) (lf 2072797)) (node (node (lf 101715631349897) (lf 1134986279256293392) (lf 101715631349897) (lf 101715631349897)) (node (lf 8412670172895966150788) (lf 131955623329876) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1876163) (lf 1062937482520002574) (lf 1876163) (lf 1876163)) (lf 3440925))) (node (node (node (lf 2617319431) (lf 3342697) (lf 2617319431) (lf 2617319431)) (node (lf 2751782921) (lf 7379562404179991855128) (lf 2751782921) (lf 2751782921)) (node (lf 131405532717199) (lf 1004407179904008204) (lf 131405532717199) (lf 131405532717199)) (node (lf 8389533805) (lf 6567806592340562624548) (lf 8389533805) (lf 8389533805))) (node (node (lf 112709673787525) (lf 878294296917508126) (lf 112709673787525) (lf 112709673787525)) (node (lf 102816485367955) (lf 1080987063388209180) (lf 102816485367955) (lf 102816485367955)) (node (lf 9002984002601856041108) (lf 1004417078461595704) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 139104664330421) (lf 8781713129760258621496) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 1220629) (lf 1144021520219095098) (lf 1220629) (lf 1220629)) (node (lf 16980074677) (lf 131953475846196) (lf 16980074677) (lf 16980074677)) (node (lf 1728667) (lf 9002677717688710758412) (lf 1728667) (lf 1728667)) (lf 17114833137)) (node (node (lf 12550660251) (lf 8264952072126085890064) (lf 12550660251) (lf 12550660251)) (node (lf 99135754527527676485877828) (lf 9371864826031473524794) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 7047258149) (lf 1098966279941685268) (lf 7047258149) (lf 7047258149)) (lf 3309863))) (node (node (node (lf 40133852209157) (lf 3187075) (lf 40133852209157) (lf 40133852209157)) (node (lf 128104447402121) (lf 9372026936926361485336) (lf 128104447402121) (lf 128104447402121)) (node (lf 53331750412305) (lf 116009886548010) (lf 53331750412305) (lf 53331750412305)) (node (lf 16175194347) (lf 8781478931584518651940) (lf 16175194347) (lf 16175194347))) (node (node (lf 9731956871) (lf 11275624488) (lf 9731956871) (lf 9731956871)) (node (lf 64325255864341) (lf 131951999451166) (lf 64325255864341) (lf 64325255864341)) (node (lf 2023641) (lf 8707493781512778776584) (lf 2023641) (lf 2023641)) (lf 1908921)) (node (node (lf 117110136283269) (lf 927851487487967304) (lf 117110136283269) (lf 117110136283269)) (node (lf 17114325179) (lf 112162668904506) (lf 17114325179) (lf 17114325179)) (node (lf 15101305045) (lf 8707601870102859120652) (lf 15101305045) (lf 15101305045)) (lf 3162371)) (node (node (lf 87421577519247) (lf 7379562399781945344016) (lf 87421577519247) (lf 87421577519247)) (node (lf 5302231115) (lf 9371864829330008408128) (lf 5302231115) (lf 5302231115)) (node (lf 7449944167) (lf 8707691946493453205524) (lf 7449944167) (lf 7449944167)) (lf 3408193)))) (node (node (node (node (lf 1335435) (lf 3408207) (lf 1335435) (lf 1335435)) (node (lf 319523) (lf 7084261376612771282968) (lf 319523) (lf 319523)) (node (lf 114912724082829) (lf 8855365009061525962828) (lf 114912724082829) (lf 114912724082829)) (node (lf 16175145191) (lf 801734202898137130) (lf 16175145191) (lf 16175145191))) (node (node (lf 110511187435657) (lf 1144021517400522768) (lf 110511187435657) (lf 110511187435657)) (node (lf 892941) (lf 1144013269854748700) (lf 892941) (lf 892941)) (node (lf 123709085556937) (lf 950367284521107492) (lf 123709085556937) (lf 123709085556937)) (node (lf 132507192107241) (lf 7231925411090868355114) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1140957193) (lf 13423370312) (lf 1140957193) (lf 1140957193)) (node (lf 35737953443865) (lf 9298113863140357341214) (lf 35737953443865) (lf 35737953443865)) (node (lf 14564368585) (lf 6567806576947399835656) (lf 14564368585) (lf 14564368585)) (lf 68727732084845)) (node (node (lf 31337759285257) (lf 1144052856904466556) (lf 31337759285257) (lf 31337759285257)) (node (lf 97926681079912863791333380) (lf 139651399532616) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1585320401457315920) (lf 8707745985290935238668) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3178773))) (node (node (node (lf 9463472261) (lf 3473761) (lf 9463472261) (lf 9463472261)) (node (lf 1368103) (lf 109961363914776) (lf 1368103) (lf 1368103)) (node (lf 8707854107422429315212) (lf 1004417075240370184) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16846266603) (lf 1062957274937262148) (lf 16846266603) (lf 16846266603))) (node (node (lf 11476787339) (lf 1597468) (lf 11476787339) (lf 11476787339)) (node (lf 532497) (lf 918839882200645660) (lf 532497) (lf 532497)) (node (lf 1728659) (lf 1062965521945559082) (lf 1728659) (lf 1728659)) (node (lf 68727329169461) (lf 7674728338052042227762) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 936828446616682632) (lf 16913031292) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 11585104751532957909018) (lf 8265006128515753967656) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 104576584825608356753915930) (lf 9002947931467330224136) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 2089087)) (node (node (lf 7969822186296669536392) (lf 86871082516496) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 5302181895) (lf 138553498501216) (lf 5302181895) (lf 5302181895)) (node (lf 1892547) (lf 8707664921597154050062) (lf 1892547) (lf 1892547)) (lf 3359007))) (node (node (node (lf 10134560903) (lf 3375473) (lf 10134560903) (lf 10134560903)) (node (lf 3825541157) (lf 8855301930079440338968) (lf 3825541157) (lf 3825541157)) (node (lf 8781650092566125297806) (lf 950352989393338382) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 132507057823949) (lf 8707628904894762926116) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 112159850864778) (lf 10603749406) (lf 112159850864778) (lf 112159850864778)) (node (lf 1089970077883973778) (lf 92369580261406) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 729111) (lf 1098994319904112696) (lf 729111) (lf 729111)) (node (lf 8523800679) (lf 8781695128555888640080) (lf 8523800679) (lf 8523800679))) (node (node (lf 46732801155093) (lf 918841539252813888) (lf 46732801155093) (lf 46732801155093)) (node (lf 16913006778) (lf 8855301945472603127860) (lf 16913006778) (lf 16913006778)) (node (lf 9224371956932425629850) (lf 801728703997820940) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 2089153)) (node (node (lf 1279038238836817932) (lf 105562780467216) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 128107132035271) (lf 9298239979323086733370) (lf 128107132035271) (lf 128107132035271)) (node (lf 7852564549) (lf 8707601874500905631764) (lf 7852564549) (lf 7852564549)) (lf 3162419))) (node (node (node (lf 40134926082057) (lf 3416479) (lf 40134926082057) (lf 40134926082057)) (node (lf 828755251310133384) (lf 864777994168942620) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 44535388905489) (lf 116011228725310) (lf 44535388905489) (lf 44535388905489)) (node (lf 16175194319) (lf 8707745998485074772004) (lf 16175194319) (lf 16175194319))) (node (node (lf 13892722831) (lf 1008913530189774888) (lf 13892722831) (lf 13892722831)) (node (lf 12148170901) (lf 9297996769550045495326) (lf 12148170901) (lf 12148170901)) (node (lf 1728663) (lf 7674512142180183867400) (lf 1728663) (lf 1728663)) (lf 8389615731)) (node (node (lf 7822230218758660702340) (lf 927853686511222860) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1581121) (lf 131953878499386) (lf 1581121) (lf 1581121)) (node (lf 16980353237) (lf 6567806579146423091212) (lf 16980353237) (lf 16980353237)) (lf 3227907)) (node (node (lf 8191210140627843072142) (lf 8855301925681393827856) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 15772262603) (lf 9298086860234290741312) (lf 15772262603) (lf 15772262603)) (node (lf 16577798375) (lf 8707908119275567382548) (lf 16577798375) (lf 16577798375)) (lf 3178821))))))
set_option maxRecDepth 524288 in
private def p27949 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x19761e280268c6f0e3c26183a0885f08ac77443f38456000c687829b051e0a7467a8d211a7602e479743239a5e1bdc69c406b80d60932168c78b10e1070e0ed81d9004d05a643c879681771ddc00440058be21992001cf4d049e1dec11280030b6617ac2f885f31a7234ec69f829f052633d469080b9051a0cec7a28d2704461ab40028d2f04e234642fc83f2800b000c2f88d3b052634842d98225053e33d405c828d068e34d47a28d27067617cc69f8f4d049e1dec00283810645001611186ad05a1000e112842119fe05a40018005005200cc01d823d19ea34dc0e18d3b052602ec69041c3886610ba05dc30f1a7e0bf469386ad1e9a093c3bd8225187a30fc05c80d901c2044420484330862108c05d8d3a82d3108467f822502d234ec14f829319ea348402480b9047a0364070811108120bf46938149061e34fc35682231a7602e47a6824f0ef6089461e8c3f0cda130c69b8431084602ee0e186370c9619242af80bb069a3d3c35682230bb20dfc1af871d0cba3cf442c466d88121ab469d85d901723d34127877b044a30f461f8f43059e34dc2188423038618dc32586490abe02ec1a6866d05960dfc1af871d0d8a1974435887310b519b60a486ad044621ba0b4c42119fe1dec112816919ea012411e830f05fa34fc693842f081210cc69b8f43059d10be2108cff0092089411e830f1a7e10bc61e8c3f01c219b43bcc73d0e5e02da336c30f1a7e0bf469386ad060e3d34127877b0cda19ac31e8d3d0d4a34e414185d30d863c94434887910a510be26084c31a6e0ede1c88433076d0b3e1c785df09860e8a0b4c42119fe3d34127877b044a0a44690864302d234fc1878739047a3d243328f3f051a1a2c693833b04460524167811519f20aa41518d3d1a3217ec3f042cf884233fc0a48223061e3d34127877b06c60dfc16582cf0fb51086112804d061a08f20b4c6b705223484112864301821dec61e8c3f02ae05a411e82fd1a4e1ab43bc8d371eae10bc2108f53038602fc67c811502923d427abc391076e19ac798857f1eab147c26a4f53885e10842af4f518446190c7a6824f0ef61cbc1a7866506be1a2c1bf8f4f859621be79e87da8ef30524356838f0bbe130c7a183a308120344335871d10dd05a61488d210ef6089400680511e7e0a3469b8d2706760e3c2ef84c304461ab40a482d50fbe1de43cf87ff02d203441d14f4d8ef608947948d37071e3d3c11c8237001a00a4024804d19ea33fc148829f1a4234ec79f8643051a0c3c69383571a7e19ac2ef84c31e993d3e7948d37071e1dec2e785f10be634ec69f829f052633d469080491e6a02e418682fd19fe349c07084c300763d362048f4307451ec643b87de8f1b1e343d8486f8d8a05a4220c44110dd3d2e1c883b69e8f01ac2864805900a21b642e886c9e87052435682230ffe3cf63bc87df05a53cd611280490469212e112884a8ef73cd43bd4f3b90ee1f4a79ac2231a4e08847a1477b85ca08943bd8237046a17c40248d3b053e33d23bec22500a217d411d477b9e7a349c3bd8f471a5d1dee17282250ef63cec690477b84f634e41388d190bf23cf4693824f05ca08943bd8d3d0efa08f42e785f10bea17cc69d8d371a7e18e41c786ad0b5e3cd4424477d9e7a349c0268cff05e21bcc69f477b85ca09c468c8f3d1a4e093c11282a919f2016c12087d30faa1de43be88510ef63d2c11e8029009201440268cf51a6e33fc059838f029200227a5c27b1a7209c468c85f9049e173c2f88d3b0d2e18527a4c225001a02e411e8cf50be20a7c69d4f4785ca089417482eb19fe34fc02685f30479019e1c9806708b218141e54f4585260d2469046418c7e19042af4f3d9e7a3d0e69082e5044a3d0c2d985b506920b8400e828c9e870b947a0c225047a0034007834905c2170c1464f3f809233d40068225053e34ec797c3491e5d3cf617282251e770a441498cf51a7601242f8823c9e731bc41414f37844a1ac42f9823d001e0b7a167c7790fbe0b3a3f0c2cf0fc23cd63be87d504850c8e1918f338fbe21dc3f34f31872201442fa83b29e5f190c1464f2d8a42135a3d1c21f04851e1e0b384418f0e1e8a1f9c24305a21f5443c87e084b7088c12d83f3000e0b4a21dc4410a8a10ea401c87310053cae35882e09e53089402885f504713c9e32680c30519212e2f986b105c2003c11e47818f02212c2d74f2584ea0c3c69c8d3f0d22174c2fb86149e4715dc28e85a88cd319a42d9866c9e43222c3df4f1f80ae0fca408c86310213c762c68525095616a278dc25904a234421f1c58d09220ff422e43dd87c60f742864f198c8a1a2278bc7190e2e173278acef10402191e0ea802687e717e412243ed87e613d41f646458c8e19142af4f138a5a06fa788c52d0381209641d861d90fe209230dc61d0b56186a787c56f098e078441388750f6d3c362b481e10b323c2e3da8f0990fe20ea783c3f7082d3c1620284629e070cac0ba81be89cf13b427387469e03163c1e083fd091e117277fc3c108c13bf61e08efb8b1a125c22e4ef986ea293a77bc7470f8a210c4484ef5839a0cfa779c64d0abd070e060828d069e157a0dcc1c309f206e2060c34d01820a32778c19703a60802777c1d703f53bb62c285110ac6166a775c5650906105a05dcd3d0d1a34ea05bc0b70176157a774c14f05bd) (q (ReplayFast.packedGroup 6 0x19541fb8414a06b0ff421e50338b1e0f0428650318e7e1bf43ba87250c5a1adc37c502f8fd61f02816c1bd038205b47e74f6f8b263dba815c0c7072e194421d4f578d7e3d5a814c58d0af2127c2d450278aea3e2a791c6bf1e454096442881b9086206a7abc4b70aea3d5a811c1c703c5408637e85750e4934fe2c28d3e9eaf1c940b18f569ec316147b040ef81de03d4013467d8cfa3e7a791c5751e453f260c98fc88b3716142cd4c3d8b1a081c61e433986120ce280fc58b031207ba80ec56f02ba3e2a80dc46f1ffd3c961128f24a033055c7cd5017892a10da407c875101d40567d781a0a02713747af47fd908a3e2c3dec7fd0f7940460c98203013e06ea77fc67f1dfd2226445858911121d1a807c5690e1240360e6836d1ee33dc4805c4df09ba3bda804c59320111b5e29186d6a0130dec0fd480b903a202a77fc5931dfd401e06b80269dff043477f44c7896e131a802c59306ca03ec0ff50039a6e1fda800c56f1fcd3ffe1dd83da9fb715cc7ed4ffd82ae3ee62908fb89ff7058c0f14f2382c63c8a3c2c009106e1e127e3c569038e3ede2c58fb68daf1b5c7e34ff98312069226ac4b90afe13527fbc36b07053fd641d87b590fe1ed40f24ff3818e07827f6c5731fd920ae421882a8f3b1ff43ce481d911620720d4c03f01b106860d484df03413e8e2c682071f453fc629e853303c53fbe17881e29f7312e47dc44d189721342305c4b90c15218643188609fdb03340f44f55897215fc36b8f549fd7055c0e281e29f731b3c7dc4fcb8a2a3f2a7e3c4b90afe3f1a7f4c1930b26080c0fc81c1037a03bc0b58fce9fcf05740f14d358b1634d27f2c4b91f8d3f8e08981e49a5f0d9c0c483831a5e3d627f0c57502b63efc7c381a49def162477b4f5f8b123d7a7efc17702de009a7eec1cd1f7d3f6e06681e09fb30ff42af4f698b0a159c37e8f689faf1eec42188849def3bdc0f74fd58a4606f27e9c15703c53e560728f949fa3027c7884fcf812a022c01347eb90fe1faa26ac52309a91fee3fe87fa9f9b223c410c86310413bae775853b03c93f2e0ae81a49ed31d1c7b4859a9f93164c1bc8eee9f8f05d426a45978a2e121c2cb4fc5897a157a7e1c0b7004d3f0624e84609f7f056c0f14f258bd608da61fc1c70dfa0db40f18c3f1e493eee2c98fba9f7b145c24485989f770dc47774fb98afe13527c1c0ff1e013d862b48f60908303ec10d47bf8fea1fe444588430f7e21047c181ee90b712e442d4fb79ec2062442281ef0f8f1ff43e34fb58af2129c2d44fb38ad214647b08fb1834a3ebe41e87ab90ea1eaa7d6c6e50dc217327d5c88b1e493ea63fa87f91116210c3df884103de14d42cd4d359a6a07ba7d3c59306ea3bba7c6c5890ad23e327d2c5931f470dd461e4f739ee61efa7d0c04702f200740704711897a1c4435a4f2d89723cb27cfc5910e2a0de43a94f9d897215f426a4f9b89721352268c3a509a13e662b38585107221ec2ce86990e4d3e5e2f286649f2b031c09d4f93897213427c8c84310813e3e0a782da9f1b14647b5859a9f1707340f14f8983c63e1e69b87a89f0b071c0c48d1903dd02be0c48f58815b02b400580ae9f07137c2cd4f818d921b447bfc6810d0a17327bec07b07b13dee36586d30b993de60ae8f23896e3c8a7bbc7030e493dd629781bc9ee316247b84f73911620e2792c5891e493dc62cd883911163c963df88891e4921f62c4887c9e5f15d47974f6f83aa03bc0fc4f6d9dda3dae1c1884110861fe27b4c8391ecf222c4444f6590723bb27b1c28b0b993cbe1b58f2e9ec314642cd4f5f8e8e222444587f507053d761b5858b10fb159c6908f3d10fa137443f883b0b353d6e43f887c9eb3162c1b381d103dd3d5e440882709913d4641d8eec9e9f20ac42188850e493d363928f499a7a3bb2774c52f066a3ba2413c875104d3d162b78f3f896e144426488251dd93cf62c486fd1a421d1c43e887f11193cbe2c486fd1a4221f443f87c1111a3c960f784ed0e8d3c8e2648f09904e21d43db81e29dd308140c981bc9a7f1c942cd8d3d9e1221f2322c4b90da219142e64d3b8a7a1c92366c6c70d9a17323e2c8430f8934e678581e29a6f21fc3da4d35870634be3df888b0fe9348637e87249a33078c67cc7bf187f222c3d94c3d83263bba3efc58d1e451f4e1dd83d88c1715f41d284d28c13020c3e988770f1d0cf630586090a1901ae113860b00d50c8e2e185c702a60b82071c3f31a4e000c687821d187a30fc19e828f053a0a6c6908d3b19ea08a43218871017203041a7879710d633fc01c82ed02920c8c67c822d0f9221dc3ef82d50d5a038c69f4cf9987e30f40018d0f053a34ec1478d210452190c060829b19ea21c41a787970b9e178468c866a90d7011c07047af90861eba19ec86b1a6a0fcc693833d1a4208a419d80031a1e33e467a8871053a34ea67cc0030536343a437c22910dd0c8e0018d0f04be098c191486b99f221ac6904d198e7234fa67cc0031a1e08a414d829d19ea34ec1a388718c8621be05c828c848717ec121486b80060a3c68740e38e7217b433540df81be003407148698e6a0d7a42dc57709a9216629586330df1090e10e825304851de602380e10ef20d8a403c55f016e108c07047e1906e201a3cbc425086a157a3c5c73906c51dee0a78777808e05e2336c4230abd) (ReplayFast.packedGroup 6 0x44ee1b981fea26f195489b5139819a15cc0f251378e061c9a89ac82f11093d3e7a784c8a267196c3935131851e0a6c6c5512f809a44b62f9823c8c03013c7a543e78a66166a1efc3e707be14322ffc6010bfe1432895c689056544a62b184c8a24f17c411e51258732131a891cf910b3144860e6857503c9447e246859ca04715a4811511d90f20e0a43fc15b10fd446e0e681e49113222441c51199ee643ca88bcd371ea1060e2c08661086d05f60c1800f02f944560ae887ea22704347805111a15e1132887c52b0c5a0fa287dc56f21f63bb2886c4a9027d442e00680a6a21320b43d948298a2620a2004c39f10120022883c04901b144160868462a2071bf47ab40058c860012880d02721ff3c2c7b050fd82ba15bc7b090fb907634dc81150f99a723d8287bc3950abd43d63f98008a1e7158c2cc50f18d7e3dda877c1d106da1c247b850ed8be243ae024823ca1d3091c13f483390661f841cf462b8c560e9c1f450a581ce429411650e781ce07b2872c8090fa1438e2f783b2a1c3071c0f750df8796143286ec7b31e422074855d0ab03d9436e785859a9b6b039c6da50d9816a036286bc7150ea543561e0845aa1a7422441d5059907634dc7ad9058a1a314e420c50cf910a3e442ce50cd87ee20b2865c6e10d690ec602583b0a193142c0de50c787764102862c5630a2211ec1cc9060a0c7418c26450c3840243060808107004d41ae24983fd20d501b6123806ca17f0cdc85ec09d037142ee04e81c0a17313d428481bea16f18a42e650b58a5e0cdc0df50b38bea3d2a858c50b038142be410883ea15b064c0e050ab89d6112a854c4692081429e1cb83eea14b14ec0f65089819a4222851c66f0e89428602583b2a13f19fc22d509d88923f343a2509b9e7e0a1284cc80f07b1425e0728200a12b1064849c8190f71424600b8178a11f20843e1508d8dfa1d12845c60d07dd42262b98d37102e078429d8416a10f011c06c50858a721d12841c53d0e8d037605b80dca103075c100507f8082029a83ec01d02f141ee2908fb90d9e055c7c981a3072e13ac1ec50198d6e406283cc401087141de1dd844a906318544188852a0eb17b437c50738bda1992838c3ff0abd41be05a80e0a0db06240e381eca0d719fc22f472f8e5e157a834c5690b36071c833c8391e4207b267cccf903d941963a284ed0345418e30e883b0b3520a61cc84c7082a20644145061898e187441d8598a0bf065c013505d8dfa1d1a82dc3790ee941667f88724a0af03ec09d50558a5618cc816d02d07dd414e44087249a1f183437c43f387e60b9c687505187fa116a827c53b089520962cc882509911e163c28832a09b17a41d9504b8aea3dda824c33b06bd411e05c80e08f3f02ec3cf50458c920a32821c0510bea08f2820c3f7089140e62b4903ca06318cc1f8902d8a0e1be27e0cf931f3605dc1d94fbf8df20e5c30683d69f7b105429c87269f67013c1d94fa987fa11727c2c41d0abd3de633884489e9b0f041f44f4382ae3e7279fc041008a134a031c0630a193c7e1d68f929e37055c26b4f158ca21c9a787c71d2061191636486449e1b161c81c4f038a4640b261fc5671e99222e2ba8c3e90ff16147d948798b0a3ea243bc58b1f0921d62b78f788f7f16143df487385d63d0a431c5931e29217625b8f0e90af1614786484f8ac63cfa426c5751f7d21262c78fc0908f16147de484384ae3c6a41bc25d1e3d1d362918f0283e3162c0f84241843e09022cfc5850b3d0b4e11182d285ab088c16a439f871e0e7a1d0c38f07410e8e1c783a28897161c22544c9896e1322262c4b7098916762c2859c8e8f16243a341ed8b1607b20f9c58b03e51d262c487488e8b16243a244518b121d32227c58708a111362c3844e8893161c224422d8b0e113210ec21d045920be421882e8f77210c3dd48139086204a3bfc8730efd20c643c8830900321e440047cb90f21f2a40cc863103113be43a84ee8f1321fc3c4481790fe205a416c88b10591fa644587e88fe71fcc42b48098fe620223cdc8370f351e4e41b87928f4321743d0483590ee20d205dc87701751fbe43b87ee8b5f21342d74835908e16ba419c84f0b5d20c642485ae8a7f20d429f482f906614fa416c82f0a7d1e26418853e89df20b427740098f1200223c1c78300111dfe3bf8008a07f17e4122c21f0489165e2c2859683df162c0f7503d8a3216662c28598a053007417044d18a3e15f42685011832607ea3a5c5890e953ed62c68fb49f1f14b48084eff89323bfa79bc22b1f1d0b3e01d82ce9e5708ac795484b8606212a782c3031e6d349e2c78f04847b089411e423b844a08ea1dac39107691ad625e86b4818308a40604155897e055211bc225046d08e61128238846b089411a424d844e09322d4c58d0b51136625c84d889a712e426944d78972135a203c395080d0ec61c883b087670e441d9445d8b1e11721e5c39307950a36114828c88bf163c22f445b8b1e116a230c58f08c1118e2c784628ea716443a94d0f8006343a1f9c3f31a4d0b8611582e085c708ac17142df84560b7a16dc22b05b50b7611582dc83ff164c0ff41f98b2607e2777c5931ddd07ee2c981fa83fb164c0fe47118a4a40a2373c6e70e2121c611488709e4f08a47934ef18b263bc281dc191037508062c98200a07307b429d844aa06f))) (q (q (ReplayFast.packedGroup 6 0xe42fc87d091fb0b0459745dd84520a342e2802686fb04bc1bf82e5120646e44e8819d120e0c34188817506fa32744828cd50bba04446408133025630ec630802f11f928be5178c728bbb173c2f185e10bba3394675804b076d28be1478c7893a30dfc2c68593042e274211cc5eb009208e24e8d1b906fe16442c991d2920f1634282859309e647340de490386fe4714183812f06fa240c64e490586fe46fa481c29d051e338c4388cb691ff31cc14e8c8a91ab2354628829718b1235614a82a1198121a66268c93053232a2097c37f11aa23fc481812f05360a7c62e8c63061e0a9a097c90310d223fc46a837f025e47044e882a707020a7c66e42a78a0616442c684f30e6a1dd435286f8825f0a9c2c685050b2613cc097490390d223fc46a837f0b1a14142c984f3188631541c08c57054e04be1868217025e0862480c6ad05a90a9e480829b18ba0a441538c929203310c626828f054e314246ac8d511ff21a41bf91d091fb329410e48d58a0613cc62488d519b2235e18786f891ab03944348a2f18920dfc2c68593042e067410c811123b615442a685030a0a13cc8ef8345068e0d5c06286f90d6e0c440df8155120a23f447f8f5d11ae23547e748ff920624047e748fd91fe23f47e749058b22241448351df86fe140c279835f0e661be28edc50309e61be418782850b1a164c8ed8218a3bb16442c691a98c5e1dd2624c37f10d228bc0728c49235247641be83450de20c528ecc5eb23b90df62c9859106fe0df28d4c58d0b264762624c5910b1a164c8d4813f0d5231243ba51dd84fa010c11c51c384ee470a8ecc1af042d1f4630a87d1043928be5178c5707023152517c37f238228bc1ab91c4945f47044e880e506fe140c2c8858d09e61dd437c86a90c5e1a8c312837f0b1a164c10c821706be04fc0d7809504720c541a482b493a30dfc2a8854f0b1a14142c984f306020c3c18881550de2471466c83510432085c4e88229037e027404a8289145d47061bf91c123b20c3c14d8c9ca3b7027410b51c18e6a4702652c055194a1f3a8ecc5030b22163427987750df21a948e0c29f19c532963c9808098930d5c1be486998920dfc14d829f052231cc6458c79060e31f41c08c81068e21a2620d1c11882098465251c184c647028ebc607049947561278c7304a2098c63a91c3190d30e61fb86fd232930d661c826904be30d261ccc9b04c230e266accd504be32728e9c37d190147461978cb0a39f06c410b51cd843204cc0df51cb8c0609328e4c06100ba0aca8e3cb0907322c0a8e2d1b90b22164c5758b9306da2dca8e1c60300c209328e0c26d186932c62c68593042d323e8e08c8f04c632c28e0c25904a232928dfd1a9190146f628b8be6a373164c8dc91bb86d60da457451b98b22164c5c1836715f528be47c802693a31634282859309e6085c10c808b037d04be09781be920f164428284f313a228bc4838fcf037d40362ba8703201946de02b8244a36b1a442fb8616a367016c12245fb8bf609128d8c58d0b26085c63951af80b640fa8d6c1c70ad207825a4c477091a2d22879c51121e546ae7fa859ca35316342c98218a34f185c3f987d8a34b01740874cd9a34a33641318c9aa34b097c1358ca4a34720243ca514186e645028d0c529041e3ed28cfc3bb08de112a8a0c20922813b4676882f305d239aa768ce7505da3aea609c4811825305623584711829304e23a8487182537f66fe8e8305e63b428cec05f035a461a33cc5210afe1b3c7c9445b8cf20f1c22d465f8afa0ff4249865f075a10da1f2c3e50bd201141da502d8a5640b28cdc51708de166205ec14d017a009a8b2c51722c9466628b859ea32f136c27585991ee607ba8cac4750ce2464c3a284dd09d216648578448a327223c44888211f22112426d8598a323148c04a81730375463e2b48f6b0b35463631486f8a3171be40df8e49808a17a41f283b29c8f392434b8e46a31301240704d0984c609641368d08a30f010405551858042004c07051838be208e2412c5111049460610281faa233144488c517f8be608da8bec0b7210d45ee73082931d0d45e66bc829f1d0d45de79386490182157a75ed0ff1fb937d66fa8293051e39aa72bc01d030137d6751829d1cad37c605b915701b1376e6f88df51cde0bdc6ed4df585ea0bcc6fa4df19d7a37c417c8e62a2eb0a441478d70a2e735fc14d8e5683d3011c0c041df83be14d40f449a7934e120c2468a68934f26ac24089a6a2e308b48b7c5310b3145b62b28598a2d7159424085989dd720ec40b8d370ad23baa8b4c04d00a2134a5b3c5670aca2d9a8b3c6570cb22d9a8b2c5670b31458e29c8448a2c3223c4108f78a2bf3e4c7cd804f02f14576256863107e1456e066847f024d101677884050402218c2ad83c908b91016284819908ba1014013515988c2117c284855b0401182e28f860aa2af011c02584d281df45340778647a29a07fc0fe81990c8d03de07880f7004d455604b808d004d1c8639080cf21a1454e28c859a8fa31fcc3e8513f841244fa8a8c1d703f9453e27c850907dd03e61e480f908b940be817833ea29b074c0cb81faa2971afc42750638ac6418a872d0e5073d45260cb8fbaa28f1e4c42a514590763d828a1c3f70459417e0cc905e9ef311f41fb83bb1ef1450607d81fca27f0dcc89ec0fb03fd) (ReplayFast.packedGroup 6 0x602921c4870b3d49062fa83b4a47f0eec8cc8839103a42a291ec04d046905560b58154a4770dac55940538a5a05cc02952399fa63e6a91bc1c703c919b62bf84b90e1e1ccc1a5866d1f2543ee1b590faa46b1efc1c15233838e34d271ec6b70a491d463a88e3ca463055c813522f8d6e48847ce522d996e296a915c83b1a6e408a914c0f10285349e6938fd0a44f0eec23383d8902320447ff522585620ad4032824ca44717bc2f68f92a443055c811482390461f1c0f6521f833e0f6a90ecf871ff1486e2f78664a1274864902909321a148662ba9218a3b7141c27b863123b5486632d9205242f3f5c3934fa9892a3ea290ac6b709ad484e2dd86649a4f142469352118c860302907c0f702754836328829f120531d62b68c74a417128c1d28438a413025c09d4fb78ace3eda88cc5672231481e02e802690cf04540f2415583b205521d8c427076120d641a8866a40b15cc06881e4a05f12a421d478782921e1a1d6c3ad09b1051e0a38149205d1e463c8883aa4070ae415f82c1139d1e1e3c387e2a403032c0f251ff8cae0df2029c3ab1e7e455c8b48052a3fb19542ba80cd090a0794874c7b90f7a206444390e8a18f119c863502fa05e3d62047c3a50a3e197404783eaa3f712442d451f989561f7a84cc3ad18b9193e84c883c85170ffc145864ea3ef159c2cd51bf894e46fa229c4530a1947d61b38b809f7b15c47de50dd81ce0fdc86e81e4a14f0ee48535095819a425489c51f387ee3df28f8c571226547be3268406a3db11b478351eb9e2e157a8f4c66f21ad4796812841a9efb11b4225485ba3ca106a292c51d10b5125e29283c1092e0faa32ec3930cb91e467ad837c88ff11fc7be416982d21e428f3c485019e196420c51e5872e1adc62e4c7582be31d28f1c6fd0e062f428f0c36b1781182605580570c11477e2359040a3b702841f850b7844e42da62ac5c90b8a0e5462a50b3a2ce39121a1cf670e95088e02890b2844308841118342a3ab013489351d38bca0a128e8c5b30b6a1c6a8e6cf270abd4716321828ca09b2df41b68bc087c30f8482651c18be208ea8dfc49b080d46ee073844aa37346c471b42679da639d41338d32a363374c0cf8d06a3133b4c3488ed6a3030b9c6f9517b89e6157a8b1c46922d9453e1e48462a26f34f47bb512f8cb6033c20c512b88d22ff2892c933126e009a300c5ef0c011c867ad88170ae2196c39051238aca454a88ccff91f5e454a887cf3f037543ee1b38b829dbf46ec76f8b00a1d31c9c868c53321a1432632a837ca16f170411485c72255418614685b3047940ee1c984bb0a190b5e291816d2075055616b81549f7745ec14e828f1d713d2e14f82911d6105560c88154878b13dc864406d878a01b276fc3671dbd349e1f883eb0bd23d2a465c2b91659232646488cb004d022645f88bd004d021e0438001011104160828d269ee7237447080269e9f0d9c4ee4f4d826a06e2797c37522a113d624d85a909ea13e422e855b03f115ae2b591249dbf0da457d4edd8ae244da61fc6bf187d305623a8c14904b158c4124df9838e3cba640c591190137860c991809a1302e48c44ce58a22158c8304cc1832633022a0c51d0a810c4e189912e99c70b643734cd98ce2458c3a44cd582c643ea61dc6fd06d63dc23f6c33f0fda1fac3e2888d187533061028fba996f11bc1dd844899633c8c29e8f56994b075c2c9870f0b02157a64ec1d703f1323e101819303823dbc7e74c8787ee467a640c4bb072614bc371850c98c331844c18659133131e66678ca905de33aa63ac6bf1e9d318e891888498c3196c32b898098bb14742bb8f9298b30e541c9849b01fe117262bc391072a15e4253843698ab1c6c2af41ad835a1432624cedd0d1a3b7a621cddb1bf20b9c6f048439a12210c72982611a3531068a78f1098770744619c36d13a31d1c4e5c4ed03dd060e254818292ff0a3c14e8ea892ef119447e818312eb25d4234847b12ed25d64bf846f12e9060e1c88395030524161c88393013e14b41f549039b2e0a4c6c048fd87220e4c8874875839a0eda41bc52109a51f460c98729866a3dd2391d0391e163f7233dd11903dd19de6e682ef1b91153e4af839912c9126624c8f4c8a8315dc26945018c4642da1dbc51510e90df639185330e510a9e05186330509087e2ce8f7303e104be02585ef076d023604690e8814b19ec33b85cc803f0df4052812f06fe007c28082a6803f087c1bf837d06ae16342c88775014a04bc2a7854d0a06150427987d10df208e435486a30c4a18b430f88ff1962241c17f804702ea1ad41da8437230a038400f80b90c9e17323e8c37f014a04bc1878311120e32c447f45018622241c658830f0a020d1c517421f86fe0df41ab91dd014a13cc28186f9025e0c444838cb1043e0d1c280cc7d0702320210fc4f306fe04bc05285030df20c444838cb1061e28ba052c32d014902ae10f8836814b04bc28084f30fa20cbc48186f711fa1d8c482803f00c202ac052824d026a16c42dd860707d21aac219866a920b240c19786f711fa1f44183837f0a0213cc65888ff145e321c61982bf0d4e0a8c64283f102860f544e54903865e1f44183812f120600fc03080a502664752481c6f718811f463e886f7060e323a3e8c32f06fe0b9437b88fd0d160c1c1848cb12362319c63a8c870bae)) (q (ReplayFast.packedGroup 6 0x4c0615d82bd13fd4bfe1b38b7ea5fb065403152138b62484a97dc42d0cd13f0e0c88fc29ebf0dac0e386fd1ebe34d62768d34a5f314841da4ffb8ade3fea7e4c2031f914bde2e68f170d960b648654f33864a3ccc96e52f5903a3d9c82092f389d21d128fdc57923f54bc62ba9266a2db34f48b652efa58607fa880c15b220121962ba8864a1f3056c87c4ef58e063bd241ac31b106a1b0a976c36907054bae44687468fcb1adc81042cda096055c16686b706290b46381836703a237e444585750fda30cc0a382f125ba1ab443d87e5250a0b442ec86c2a5d341c42e6526d892249b2973c32f1ee9420e95b883887cf1fd41f387bf1ece1374841500ba0164b966198838908334dc902464f8a2e0eec327483383f62104100438f871e20ca971c40f07a20e7a402c4c30c6e201436152e189f201a296fc2ed05e2385a301c60300d101ae16886c280d301ac12680690a194b7635682d2a5b7178417c803904394b662eb821ca5af094c10e52d586d621da969c1930382323c098c13125a3074c0fc525f9b9e3cdc7165079903a3c840e3925e89eb126c27a465d832a080c07a81f880a7027c296857d074a182c251805307d605b432e80d520f111060a484c30d5a059c22086c4860b0c1421752cf829a0772966c671256d419e0e390670b3933e692c84df19f146b61128227066209fa610c5730aea308267cc1c719f246b2965c569235a4b2669b883b0b39087e0e3821ea36f3cec3d891b70b5a0b4a8d1c5d507a6021c8d1839ea58f3c2c81352c5910a3e4487952c38a5e0cd402ec1c1037a017402080bc8477010c2f5823aa58342f404e842104fd1cf625f84b903011cbe39e872ea277064c102913aa21f148c0b9910ea57f064c89f52bd83263dbc0fc814303a63f3a95dc0550056044c04152b98baa02ac1cf88010fa93f9623b908e990b148c7f2464b8c960a32641cc83190a157a60cc47718314ade40e8f671f994ad62b692a49c7b15d469b8f5b204e38f47bb52b38f6621ec813904b1c7b055c71e529b906e1b6286fce7304b2393a6eecddd05e239e219ec33d21bd21960ad887690bf1594241859c8a63217c432881d1f2216742cf853109b61122866c5870aca4332937c14d02f1421625c84bd0db13f36226822d09d2421227ac0fd09ea082c2a2854908ba208e28481f888a319fc937444f88ee47ac41c929b104507ce0f981f109d613b429d853d089e3f3422852b1801e00341a4828d0b860b82957c3d3073d122e088927317d2122c60552ad865e3fa67f481d3191d4aae26e8f3ca55315a42cd52a781be35aa952c15d10ed4a560e8836703e1453e1b592948217042c8a7500b83a21c24805859ea52b3d9c7909294979b2f443388bcca3d7207479091eaa2e31f0c8b8882109b61132411c59d0b3e14c4411508f8ace1672827d04f1072423a951c83b1eb63c7e2b3926881271b442908f1e80db024c03650fb863634ba76fd0fb1dbd13d610584f4a253144489444c58a2213128edc4ad23b515ae289856aa0f715fc83d4df1897237c261dc5671875191632284d0983312342448c18a437486c21c51378ace44dc8fb52a18d9e1342181c3030d621b6294fc3b909d2428c231529d8ace49aa619c1d11ece3c843848c32a3770dac338874aa11f039c23b92930b3e14d429884db03e2423c8dd482389be208a94dc5350b39208e073882304594a6634392908fe3039c23b92930b3a0d9441c87531e42207433787f09f570dac7d5529788ee413a94ac1f103e614f4273529388ee167482788388c4318841e1c3c307d145be18d8b909e1b11dc0738517108e0eec41c916f103a3c32948c37721ad4a3e23a859c8e973c847b387490e9614f44e548798be61b621f3c36b0fea1fe443c8f671f220f9c273528d862e1be28ffc6bf23fd4a2e026823c8493092414152898bda1b621d6d12d075a08f2943c7170e32140478b86e50df14a1637e87269a8b047c6a25283897e12f416f52818d0e49ba360c8350d8133663a584e919b1492637e8748818b0a24062514f87fa453a895d12b24922faa895c487225549fe28082849e1f14ac787527d8a423e7288cc5192231413e40e8f2101ce07cc0f884eb209d49ee28c91f6a4f31a1c5bc52638656498a074c0e90cea1e1293bd1cb056d43de25d90f6a4eb06bc1414343868620e25f2c9f708ee2f92939d27313ee12345f549fb891211bc4fd52738912121c4ff52718ace3482937c0ff092a49b61fe845ea4d734f439344c58ac61312934c70324cf195c3935265891a11dc5d7526381463c4a32fc49308b60e4c828445b8972163c1fe849308b6197a7ecc58f1fb142ae23b80e7103a3c8429e8539215542961d784d28fe31fc485252619002214a852c477214947ae07390a50fe313ac22647818f021fc2247c3fd091e43528b7c7c31e42208441c916f0895197e32f91ea9f8b173478b8fc4a4bf0fdc07390aaa4bb07b48528535103a20e481e51718f863c84410883922e1193e237864f233549262439248a4b712545c44ff381ee3fca92cc56921b646b2895c47517c93f0e27f81951f850f1e1e3850ca163120489544f789ee42c27f9cff30275495e0c8816b037549563388ac0a4a70574264525182ba408a927c011004605e2926c0b701c1492e7cd84d90a3e3cc2924c46f17f9491e0a79245809a) (ReplayFast.packedGroup 6 0x2e943b28bc301d31bf490c40b180b23e8c5de405980a62f1404a8465074e2abc2b4859d10720164072914f15ee03ec7914059955e0e9c0298bc50f3e27ac0588b7f200a2bdc1b581c700b230ec5e140b180a62f145578569012a11942ce8839126624dc6198cf880b31b5c5db879f13d6014c5e283a7155e15a404a84650b3a20ec30e88391e4224d44988155200a2bdc0e39197229e3eac0f7874b00b21c1c3828185031a02c409c80e902ae0e76297832f037d03a628885691e8a496426380370166177c074877f0f3203b2058c053178a2abc0e383a70ad20254232859d10723eac38287070a2220f44078933126a24dc498852f065e07047e88f7500de02747e78b9b02ae2cbc05883d907b63d142ef839d0c1e1e12802c193040632727f4c5950ee93f260c98fc586ea42021d5c3ab09122e6a04ac3a7012a3c8e15f89ea812b24cc49b809519f3210457b4c85a4162dfa420c52f2559025655783a7012a2ef40298bc5038e403c61d8b7f06ae2f0a04ac3a700a62f145578933126e14a43cf89eb2342083c5d285a90ae615ec5e1832f26163fa457b8683018e05040a2809501ed1e7e15f83a68e9f1d945e14683838e0dac0f287b31e423d9c87084ed20b90e9e5c78105037b1dcc5de4105820a2e3c1d38d371eb62abc2b481bd00a62f143b38bc30dfa1c9c14f81e4813302640df45858daa32121d3caaf0ad220ec1d389eb108e2e6c2ce83ab890649947808ba4874f083441d8aaf0ad2166c2ce851708ca2e6c04f8142837b2abc0e381cd15ee33045bf4105955e2e3c0298bc5020a06f45bf4325808606e20dec933126e403c57b8193040a0dcc9618de0820b2e3c08289eb01ca2abc6608af7066a14bc3b38bc30196014c5e286fd155e33e40ab81bd23ee41a441c8845030a13b47b3879d037e1d14037866f024e122424192651736123c5d241bd955e15a426f85170a22419c5cd8bb709064c5a098c1571fb5041609880e5020a2abc2b4859d155e071c2978335041a20e441d8f211a6e07b40c29221037904c62328131173611bc07f8bae8263083449989370a5a027c19a8fd1037214240c883eb009e03da082c0fb15ed014e029875f171d02ee0c982031ede24cc49b80bb013a3f3c59781d3262607e205dcf8f1736145c101819302622aba029caaf0eba2ef42b480bb032624cc49b805308ca167441d8d37057e27ac1018fc916fe3e2c0ab8f8f1736145c082813183720c5c802918e820b064c1018f6f02623f3a029caaf0eba2ef42b4805316fe0c942ce883b1a6e2abc3ae8bbd0ad2014c5bf83250b3a21143ce80bb03260de484080e51f9227ac08281df02ae0b14597812700de42d2192c0bb1f9227ac0c983792102075c4998937091249945cd810302120c942418ba4864b0f04296859107fa123c340874f0d0640cc2a184bf1f8a009c1d3809b07d5041605d805316fe3f24079c10513d5014e02980f2820b032c5574053955e07343ae8bbd0ad2161405d81930e061b8c297832500a620e441d8d371eb6448481387272096031c0ab86510d6e3e6c5db84b7105a0fd4206810480a724cc8fb908f1dda145c5db8b9b097240cc5d7926508d2014c4f543258eba2ef405d81930b22150c2a4850d064a27ac1019008864b0ee42a4854706f61d4c100866f01ca11645d7926522223f920acc1c7019a11b486e40bb81761d745de40bb8ebe02ea082c43d174902ee3718aaf15ee15a40e38933171e02ec0ab810506ca4bfc86b8687175e0eac4f581e31a6e20ec776859d23362edc2348b9b00a7014c5d2410582ae2abc2b481c703c61ecc69b8f211076438426f91f701e502ee05d80f38eaa2f0a05dcb8f0dc62abc57b8569038e24cc49b80f30a223c8c7768b57107220ec41e881d1a6e3d6c40781e301760d9497f90d70cde1a1434086870a5e0cbc7bd8baf0df2183497b862717360eec65b846f0a720f5c2618724817724c45578569171e071c776883b1a6e078c0b081e510723c840f880b3126a0564870818f01761f9c7b685111e46067415c832481e72e3c55786e315ee15a42ca81c70b222edc25c852301e627ac10c83ab0f7e4a4c1c18baf062e0b1434381b91eea2cbc97e850903220264082912487572abc2b4836525fe435c38a905481e72edc4208bb70a462abc2b481c712661efc1c183170f3e1f047908d3710720794954908f018e145c2328b9b00a6027c5d290b9037e04fc23483eb032a06445d783ab01e644923cfcaaf0ad2071c3df8383062e2edc291819d126a24c487081f1030a137c0c6818f23ee06fc41d809d1a6e2cbc0f181e5063200cc059879f02cd21062918aaf038e24cc49b836525fe435c3438baf1f023e745d28469211e2abc420883aa62f182c5d25315813a06fa989c2c501f627aa988c1a3099201ec35b88591735482e07d8f2ea0ab1fc43438bae87534154597408f8752156c2a484a30c16482c029814d24de03540478fde8753156c2a484a30752035c21c530f8a560fc2957c5d5255d4c362be83a5086d118e1bd810d0ea615642ae84630a120802799c2eb1e6546a68d486f88d674a0c21786b30abd3c460518f10a61706440b592e6a02b40542cd4f6b9ed63d82984c4b109a212ca983c1570a4934ee69d81e4a60b0b9c7665303845608a41a85301897a0b82901d20316834c045a082c31391)))) (q (q (ReplayFast.packedGroup 6 0x21143ce883b102e20e440e80cd07ee15ec7be8c87024e0e5c1dc8b9b00de147c1f5440580a629245579265207220ec40b8839103a2ebc35b83ab174a15ec64383971736147c26b43ab8d6e49f2079c6b718ba14940ab839700b22abc4f580f303be183c0868bae82df05bc86040598d6e01641d583a793d60e9c5bf840508c31dcc5c7440598ba149402783970a3a11cc3d987b71a6e183c7b3880f0fee2ebc2028ba508fe1d945e187030eba2f141b4874920ba0e0c33786db062e11841f086f8880b24cc49b926d09221d743b2866f080a2f145e18365249111ce557852502ae409c3a743a78a4a055c62e83970aee2abc0298a4913d624cc49b81d70e0a077c0668ba509a218ac5cd8baf0a3601ec23983bb07b2203440a878d074e3f12382c1d718ba149402783970aee12e42c989eb126624dc3d987b70f723d9c40788190c1e2ebc3158ba50e0a11941ba84048e0b2abc066857300a6292420b853907ea157c77e871517362f1428d807b253e0f6223fc05314920ee41e08b9b0a3611fa315c577097242649368fd907c6181478b460f8f7220643db880f00a62924557857b174a13445cd851b00f611cc3e9457b8ae603348f643ab80b21adc5578053149227ac5db84b70ade05743b98b8f0c1e15142bd857917862e9406681df0f661edc3dc8827103215ac5cd8efd175e161c23683f708321c7c41681cd16fe15e45d28545155e014c524815d019a077c3db88270ad62e6c77e8baf08da149c1d5460f80b22edc3b98b8f00a6292428a8aaf02ba15bc35b89eb0eba1d945e28bc30c1e2dfc80e83690f661edc69b8f670f56209c3fb905d07061b6c27687048c1f27ac3ae8bc50eca2f0c37e8aaf00a629240ae856f0c1e2e9406681df0f7a221c89943ab87560c5c18f8707165d183e3078baf07c614247e2460f8eba2f143b28bc30dfa2abc2938053149214540ae856f0c1e18ac1ba9081030a3f2c3d48d370c3a3d6c0ef84c720561c9a315c1d70b26014c5248933126e0c5c18f8b2f0e0e11cc5cd885909fa141c37286e10c56173494390708e0f014c5248515155e05741ba90810a1621645cd807b030a142c0d186f90f5a1834408460f8b4e3cba1d5c05314922abc3db87ab1f9606147e243a98b1215bc25b81cd203a1c24884405993d62ef402c8bb7075227ac5de83ab0c1e2dfc5578053149205742b485190b3220f43d5883b0c3a2e3c10d8c9d030a142c7e58705862e0c7c9888b2e87530eac5db860f16fe2abc0298a4902ba33941cb85690a32166441e87ab0d6e0dc484081851f96068c18b806f00f601e41d48b9a8c1f2abc0298a4907b705742b485190ffa166202ccbbd13d60eac5578053149215a428c8599107a1eac407883b1a6e1adc02c8b7f07662e942688b9b00f649f483d8157204e2f0a1d9caaf00a629242b485190b3220ec69b81cd227102ee3af8bc480b301645c7837103ae02ec0fe43a7830a13e4557805314923e4c7cd839702ae068c844807b050f2e942688b9a81770e2c5c74059977a27ac1d58aaf00a629242b485190b3220ec69b837f043601647978b7e80b31adc55781cd1f1644e40ab927d1749014e02983a706fe02ec02c877483e3071c61d405983e202ec5e1805916ae0e9c0298bc5155e083c10389eb028e2bda0f8c28703e22eda143c053178a02ec5e186fd074e2abc2ba805916ae3d5c35f84dd1bf23cf457b836506d230f45bf41f1874e014c5e280bb17862abc02c8b5703e22dfc1438f5f1f4a2bda143c5770a5202ec5e1805916ae0e9c0298bc5155e0c5c18c8b2f050e2bdc6fc81470d6e27ac62e852523423c7404e804f076613dc8c64287955e014c5e283a700b22d5c05d8bc307b607c61b492b31c7a1fa43fb8ef507060ba417590271fae40820a3c57506d6071c7af8df90d06045417b8d1903e102ee09c8aaf017627ac2b48287176e051c423885f17364a845d24147850e2edc5578569028e20ec69b8fb902ae408c7c58af707b73e945bf4147828e081c5de8287176e2abc05d89eb0cf23ee41cb815707b62e9442f848321a50f6e0a38207177a0a1c5db8fb902ae1b3c2bf84b9155e15a405d89eb09a22e6c42388391076207469b81e31f16077c0e2853b16fe0454387919f1fb22eba143caaf017627ac02c8b571dda058c41d8d3703df032c0ef4147874e02ec1bf8765043102ee55783a700b22d5c0298bc50eca2ef42b480bb04062bdc1b581c719aa2edc7dc815720461ecc69b8f21107607bc26f859a81772abc1d38765177a014c5e285690a5e01645ab80bb15ee0dac1f38cd507062edc18b83191f722cbc0ab809d204607043d981851e42438205dcaaf074e1d945de8053178a15a49058b7f039a0da438480bb02ae078c058c7b31a6e3d9c41d874709ba166a04ac1d70326080c0fd405980b22ef43b28bc300a62f1402c8bbd012a46845d28aaf01622dfc38481cd2431025655783a701622dfc0298bc50e120da40e68059177a14a4499893713d602541ed8bc30aea051c57b8193065e4c2c7ba81c102ae05c47c590c10f6607e43f48f6703aa0d043a49125050e19bc8e4409580b22ef42d38094828f0e9c55780b116fe014c5e2870906d207340ce8f5f1bf2222c3f682c5028e3cca058c3a701623c8a1edc05902731d945de40b1955e02c457b81c700b22ef40298bc52342) (q (ReplayFast.packedGroup 6 0x2bdc21f843d0b260ebc24a855f175e1c548cf877501ca0dc410486468193014c5248bbd0a322abc25c8bc30aea00245ab815b23ee440441d8b7f1a6e3d6c4268ff1204607143928af70d6e164c2908f9b1f26157c1d7871502f21dd41049148815b15bc929400980122abc0298a4901922d5c0b78bbd015a2edc2b7851524a60edc413853d11021c943a740ad81922d5c0b78bbd0ee6014c05684650fbe084c2bb851d126624dc36a81171f3505be0568009155e014c52489eb0ad214647b0883b0c3a494c5db86d5030d04c6413853d20a503260568aaf00a629244f5815b01922e3c0b781df019a04845d281a10f5620f409841a180a62924557815b015a119400489eb03420c745978773177a1464244926520c62e6c1e08bb70a5618cc0dec3a507d105be0298a49155e34dc41d81319ec206f2064c15b0636048c0ef87b70f5604940d040ad81922e3c0388009155e014c52489eb0eca1d745e18bc5204222143dd87af015a2d5c0f7811b8a4e014c5248aaf02ae05745db85770daa3e6a08bc3a702ee05ba064c77300e32abc0298a4913d62ef481c883b1a6e01c45ab815b03dd01c6064800900a629245578bbd0ad2146481c883b0c3a494c5db8071174a34dc08b835316fd045e5578569021307340f1810382ae038e36a927c8193014c5248aaf177a15a481c883b1eb634dc4f58b8f01922d5c0718b7f01e7073490040e3955e15a400489eb06ae2f0c0658d3a8193014c5248aaf207220f43d5883b1a6e02b60ad81df0636047c0d04075838e4802038c05314922abc5de9039107634dc4f58071038e44e2038c05314922abc5de9039107627ac0668d3703be01c4004805314922abc5de85690a3240e441d861d24a62edc4f5815702b62d5c7aa8721178501c657b840900a629244f58b9b096a01ec0388075007e038a03acaf700e200a40298a49155e2ef44f58b9b00f6102425a80cd1ace33d410d80ad00820114021837f0766093c6a88d9d1aea2dfc0ad839b043a0dc43e48d9b0fde0dba038c9eb155e033420484b500a629245de9039108a1e745cd807b22b601c40728933126e036c82f8d6704360ecc5bf8371210101c64f5805314922e6c03d8015001a029c0714009955e014c52489eb00122bdc0c481c700e2032403a8bbd0ad240e441c883b1e4234dc7f181ec80eb27ac0298a49019201ec5cd806f00e2002457b86b701e62e9403a871081e72abc0e38053149203340798bb702ba145442e8059072e1ecc24b9079175d03ce55780cd0ae6071c0298a4903123174292839702ae42247ed87c10f72183c0f68819175e039420b83f51df903260388aaf00122bdc0e380531492062435b89eb01922edc0798ba50ae603340818c5d0a4a0e5c0ab90891fb61f0440687a90f72183c0f681a310322ebc072851b082e11fc5cd83f51df5040e4f58aaf01e62e94066857300e2002457b81c700a629245de8ff5207103ce4f5800915ee01c40648bb700a629240c486b709a22e6c28d80f30346055c1d540f393d6002457b807101922edc35b84d1155e071c0298a4903121e9c3d58f21107a439c0f69039175e03945de83e3092214941e4907f01c5032655781c700a629240c4856f02ba14540d187a70f521eac7908d370c3a20f487380591fb6131c81c8baf018e2e941cb8bbd07fa15e4248843880e32abc0048af7038e014c52481890d6e27ac03880c9176e057428a81a30f4e1ea47908d3703da045c02c40c993d61adc004846500a6061c5de851d0aee16a403ac773042501c655781c700a629240c4807b0242046c5cd81ed0f8234dc02c8bb7030e13445de8ba50262149202cc56f02ba0782004c6b713d6014c52480c9176e03cc232805900de01d403d807900e204845cd8b2f00122f0c35f8b57065a14ac81840098272014c5248515155e057449a8931090600248a240bb8c664c3a004c56f1a6e18740f084c70392072c2ef800880b303cc0648bb700b227ac0818b8f01762f0c084876d1779042608692648177014c5248515155e05743b98bbd01761bf4232805314921224241926523ee2e6c5d283fd107220f486a8f670f5619bc832410381e611940298a4901922edc28a8aaf02ba15bc35b89eb02062f0c0848bbd091247dc5cd901510760c5c18f8287165e2f14202c6e310b1042655780531492057408481a10f520a1c1fdc75d178904260298a490a2a2abc0ae875d178a0a1c3d4810903450a1e5578053149214540ae856f1a6e18747ad81df098e4a1406380cd072e194421d8ba4821313b4446838120b9040e0298a4901922edc557815d0ade040c5bf8f8b1a6e20ec3b28f611779040e1bf80f3155e014c52480c9176e057402c89eb0eca2ef410d848324ca2e94081810907fa329425f8c651862010489240f393d603cc5de8773057e2e3a079c053149203245db8515155e057402c80e513d624d449890f319ca21142ef879d01e6032c093885700ea01ec03881c903960022079caaf00a629244f580c9176e43cc41d8d3702ba3fb2064c05901ca03cc08680c8830f122424182868193014c5248bbd0a321adc55789eb126a24c45d79265261240e441c883d108a207440787ab0f3a10140ab8473174a13445cd807b233e0eec7ff81270342068c1fd844d04d6174c2fb86150192061c0c590f488e7014c5248aaf2072) (ReplayFast.packedGroup 6 0x186c42988010bea372c1d68d030142028c35e84d102f917d601d863684b71854186803b1b95021603583cd053a38242fa80511e5208f412782e50f1a38840428d0323b209cc7138e190ba21a5c2fc861710a21ae417e8f3b0f6238ac70f86ad04b502163c680851c411e3614e8e0900a217d4183823c810b0a7470480510bea3ca4127806b079a19440428e1904ea18ac713860f0d2e186c21088551b961e4c016819f0f19021614e8e0900a217d411e82e51e52093c03583cd00ae1ee46e5802d033e02143c787c305fa387a3e1c149236d1ee614e8e090bea10823d6c80107591856186830f1b9638ac30a86368f4b0bc416f8e1e8c2b0c3c71582fd060e387c4398e2080d71854681829d1c121944315860f009201ac11c8f29046a389c711830d060e0f4c1368dcb1c4206e40cf8a2880d70a7470486510c56183c02486b91c56176430a8d03049e01ac210830d0bd617d47138e2307a61a5c38383ad80620f4c1d092af098210240c0801d10d501ae14e8e090ca218ac30780490d7238ac2ec86151a06372c01684411c463cc4920843109820eb417282fd060e387c71081490d5a067c0b3806b0f491106016824f053a3824328862b0c1e012435c8e2b0bb211043f0880910aa1e543d48e21033e21cc3c68e1f07a60bf471385eb21d51ea6127827104f6386471385f907a61a5c30b4441805a0a7470486510c56183c02486b91c56176431b82cf07a6196c71385eb04f608f471082e505fa067c2208e1e8c2b0a7470486510086476471385d10c56183c34b87a9049e09cc70c85f90c2a214479d91b31b6204a486c47a980861ae4715862b0c1e47647138f29046a388c17282fd061a0c1c70f8dcb1c421ab401d8873100a0b3c1e784091c4a04d435e47a78812037a3cfc14912011e36042808700aa044486c8db08f0b17cc875876d8c56183a3a7c6e105bd1d2e2e186d88e433cec055471f8e3e35741478d588e3f0a6c1488e088e0f498430d47058b8619aa265c421061e1ae436c929b099645a235ec62b01be183a35cc30f225918ae14f82911c51183e6b582931ab916a604e839a8a3f4304431451d863621fa273cf2909ad131e1b5874a88ff15a40e680cb235511ce27284e31ded11863e388930f86208407386711f990fee44687c10e12139c7ac43e986d2463a1f1c21b0432064c84043d78ade05741b38876873714bc1cd43c9813a04ea1d9c3f7225d0e9e84190f287370cdc0e041398aea44ca064c15d098d0026064815700122abc0298a4902ba3ee45db411b8eca0022064c0090272014c5248aaf0b2a046c5c7839b16fe03245e283ab15ee075c1d38b57063621fc7c6818506ca20ca1d5c36b1f8d0e9e004839b06ae2dfa1cdc05314922abc2b48343a1fe3e2a143c2092415062e1a18f6082371d9c00440c98eaa0026004811100a62924557893512622f0c2ba80c9176e057428a811b177a47dc41c883b107a207469b861d1eb61eac7f8902303c6077c26387270a7607240e580c7006e0e5c3288413174a10ec24a84a3175e2e6c8cf818b04231dfc3cc80ea831701540c581a2823711845e180c9176e046c2bc8ba504221d745e2805314922abc0ae857500124b5457b84f5175e0fdc1d48c848423168c08dcbc300121dcc5c782110416046a108caaf178600240298a4901922edc293815d0aea3c742d48fb51736119424d8ba5175e0fdc32d8828819303245e18009050e08441058b8f02372bdc08d83fa86e30c6c7f0411b955e15d40298a491ebe4b5418d811b16ad0a1e0648bc30ee61d745c78bc50a3a00247da8ba50fbe126c5d783f70dfa1624557857500a6292414384e306e22dfc9058af7038e0dac29f87c7203d0dc62ba81cd105a4aca143c6fd0aee1474004805314922abc499893703c22bdc90581a116fe0d9471e92ea83c306240e3836b1ded068607d80ef22ae3cfc09d4187a04a1c9a0b7c7b90f7a2064443872706fa14e442d40c997862ef4064805314922abc28c91f710763d6c69b857d174a045e902853d23e103260298a49155e2ef45e1851923ee20ec7ad8d370a4203245bf90272032412a064c05314922abc5de8bc30a3247dc41d8d3701922e9408b8af7038e481208bc52100a629245578bbd178614648fb883b1eb6032425c8575001224cc49b859303ae0dd408b855f0df61c540b787250d6e3e6c7c980fb009e3bc40bc416f8a421b547cd817701de08243ba411786ea075c2908009126624dc2ac816f0daa3e6c08b80c305fe0d420b7c05314922abc28c91f7107634dc5d28b5702b603440ef40c980a629245de8519155e2f0c2ba8935126203241fa83fd175e05bc5ab815b030e20e441d883d103a34dc7ad880f109a077c7f881c90396148439287270d6e1af435c84d11f262e6c1cb846f077632dc32783d70c7201cc01585f70f09061e0298a491ec22aba0b7c0c90802156c0298a49177a14645e191f7107634dc0b78af701c64884557416f80a629245578bbd178614648fb883b1a6e0024499893701c6055c08b902716fe0dc482d411782ee3f7c82f80f5040103260298a49155e2ef45e1851923ee20ec69b80c9022e040c7f841178192040c5578bc30aea014c5248bbd0a3247dc41d8f5b0e4a1adc2688b9b0e4e194469b8839103a12e40048933126e409c0ef81e320462dfc06381c50a76))) (q (q (ReplayFast.packedGroup 6 0x1b6c1c88013004a008400d8943127e022482e85751e7a1adc62e8b8f125509f613e8013004a008400d82d11ee51d5e1b4822085a3248c13e88ef121e0e444bc8943190206147ac8f2110723bb448888310b3a19e43ab82d0922315a4488497986ce248c13e88ef121e402c8778475094a158c239490f8e06159c487897706ce07447b8894292ef004c012802100363dca487cc81030a004c012802100363dcc2b3870306ce07447ac87c10fd63d6c482c34105261c9a38dd19b0e361672477c1f5114909f60fa827d1157134c452471b9156119423a88fd116509f60fa89230e36229438185930a5e064c81d88ef04fa20e2477c52f0b26064c81d87031dda23bc3d9827d9ece09f2477c52f19f2159c8cd8593032640ec36d83911f1616747f2815708ca23bc1b48f3d0d6e135c49548ef913e24144be471b8e3624fa444c5690ac62442418c923233625e42ce846508ee11d4252890514191c6e0fa88a50a5e164c0c9903b0db60e4433c894312561c241b488891dd9134e0c98c80894b248c237846512ee23f44bc44738722262c33c899883eb134c0fa892287f70da41fd84730f110f6625688fc87af0eec2378c65034e0f642ea831f10610b4623a898a84431c24338874883eb06740fa81eb06ce02bc3e3889319f20f5c7e382210d821584384858d0a4e09f435e422187ae067448782d10a8226320faccf903ea073411086c10e1212942b08f610ad220ec69b863703c91b061c8898d0cf2267a31bc8390fd207341b48291068115861c8898684430e344a187090b0e40743d9856f096e073441683f91a6e1fdc3db88271ece1fa428a83690e9208843a383830cea1b741a1c31b0d8107d60fa84a500260094010801b01120e442ba8343125624bc4a1815706d2158443e44a5833a150449541f580260094010801b0112004c0ce8025098205ec3818c750ada12dc2e4833b0b8a1c7438d8587039a40740ae87b31a6e1ef47b3882d1076221c1fb8f610e4e194431b83430e0609f42c9871d06760e441ca84bb1242250c2bc843706d21d2462a84a50cde07d213ec6db12860da43a341f584fa07d4004894311b319c46ea463791b223ac477801f0af218da4c3c9930cf2261a488c39100260094010801b119219e4468490f83a20d9c7db80af0f823d6c69b8391119a4074813904b130e055c2b0c6b71e59134e269875d19f205742b7834289a724ac371859106fe0e4433c8521207606143ae8d0509a6135c67c85610d6e1b544888f771a0622140ad8f911ec2243a488c91122de21fc4c94d058eba055c2908391033a004c01281790daa3e4c2b0834380260094010801b125e0d0c0444d03925e242c28c831b1f6247da67cc013004a008400d80888a830e4400980250a82317467ac6d502f133967c48ff899b31c3c6424c758a2a31d264ec5210daa135a445c6d5111532162c981d721ed222e291888a9887376c62182e905da39e213ec58d0a4e40ea11dc27d0475319628b901a988335cc6c082971b2d30f60f28127038a425a618c57f1f252f1609b80de978719047cb4bbd809a0c3411a45f58ba60f4c2fa4bb79ec2056c82c43038be60c0a5d7c2fd069241825d2c567258a43c25cdc48d08fd2e3e4468f5b0ada49a2405cd73051e36021ccc3bb07320fdc913880b08952dfe7c8908e96af05d47ea4b2f8d7e44a2591d1f709ba4172590d1d91a092bde7688df694930dcc0eac2090b2603ec9059141227e29242ab81d509f2142c03485bb0c0e2abe14682b49493082407d920b22820abc15b81d5208928a6114822701f60dcc1574a23832616a21d3c4750ce20e9a4f5c20b241524de086906a8f6b04543da49358986078a360c0ad0192177c3604933863648ca498c55b086d1fbe3f7885e9203033442f8f0b03bd222e0ba84d69103131c7b2487382ea038a431c19304063e9a42dc59b09be3d620f9c47903e5215e36a852490a33d9c40e867108f233620f9c36b03e520a623586550dfa4a1433892f510f5205689a8edc88c3064c07d81f883e719c423080e703e5046e3b7811a90230c6c0af8ff8900f45a4896433d9e8e0cf23f7cf0b22711fb677983508fa73a6472782ef1d1913262b684c8860b1ac418247b9861e45fa3d6c7ad1d26094473847ad84be095472847a99f0e068a3d3cd1504a234323d2cf871f951e3601892ae8f0b083485d46bd803600940cd903a8d3f098c74a44c98a261322347c1ed1072137c2cc417f808205fa22dc57d08b518de010802503ba43da315c56f254918562f2869f0cc9184e02a83d30106451c30d40858baa0f3c3478085073d01ae149806a8c1f109c1f044418096201a1d6c18102f20e8e2918f9284df21cc3d383a2810b1f84042425b84ba17e41e980310bb64ae40558659234d021642a861280d7096c71080851c46176c035829d1c121944183878504de09e413d8d030c56389c220860f0c2a1ea2137ce2b060e08d479a82370016003c02680431aba16c42da85eb1b96340c2098e2709861e94137825d049a3862137cb2109a22c8a12dc0851c46176c03583cd053a38243288317075a18dc715825b046a08dc02680430bd6372c6818c411c4e0bdc137819f144518de12d87848c2b214c6e580490f590eb614e8e09010a388c2ed806b079a096c12786510c56183c02486b91c5643ac2f58e270d2e) (ReplayFast.packedGroup 6 0x195447943b381ce23c416488e680e31654258801b0042043c491889b0b8a16fc3b3875f0d1201c407388eb11e223d40c188f280e316dc2e2866308ee16546e18dc50d1a01c21c7c5b70b8a198c4a4895311c6253c07386551b85036e053889b071e036c1d98767058626621d9c38f0ed624fa06dc0a7076623641c78923113611dc2ca839100260e4c01083bd12be25bc2b2867912ca036c4618511019a166441d8845102e1e742bd854f12b614ac1fc862d07de01bc09380e506ea0f8e1f18f2e87f325cc49185c50b7e12c4344896b0ce2368a1dec0a70766248c44d85950026171401085bf01b60ef4258868907f2248423b8595019e359c6d1821b0ce2014a1fcc2c913390ef63b180a7071e24fa1d9c38f11361d7c3ad875513320b244b7438f9246226c0fac56708ee167441d8817076624820c1c5651871029e05381831135029e053892311b207d41c7894308ee413c227836b0ce224743b88052871f165437187150ac21fc20fac01b004207d400980251ee507d60fa88d886df0ef41c741f599820afc48e40a7914a07d449184770b2a004c01288b702f6060c00d80a706de1a2c2598013004a008400d891f011224ac03d815d19fd0dbe009802502f6006c05384770b2a0084038891f011224ac03d815d19f61dc410d41f591fa002428c892308ee165446c81f50dd615842cc883b0c3a20e47b3818304361d7c1bf88b7072a12ec65281eb03ba250c428893f0ce214641c68013004a008400d86fd211a465436f86dd01122254495836f07f202b435d87808dd707d446c8519124611dc2ca8013004a008400d8561116e166441e87ab0dd622b404446eb8a560e441c98fa7030a068c037807907de18cc47c41f591b2060c2ca892300260094010801b021e158445b821502f6231429588fd0dd622e4476815d0f8e319c0fa46eb8a3211dc2ca85610b3220e4790839100260094010801b01ce24440c4929721ce36cc6d6866f06ca071c46488cf098619c46dc88d30dd6435a462c51908ee166441c8f21002600940bd8595042a006c05388e90312439c78681c7118923a647488b911da01ec4bc48fd894223f24bcc15d19f523660ee8918830707740c189188f8f23d449185c50b7e1a2446c88f08c2318447ff471b88de320a0c1c013004a008400d80890e361f1c4918979128624fc0c18391001224fc25286710cf22474440892a92f31c6c2ca85610f8e248c4bc89430dfa002423a859d10763d6c9784979928607c43b8891c8e371c6c4bb48b78722004c01285210afa3e4c67a88258afa20da3e3c75f0eb60024160891c8e37482c1ca84bb194a075c2ca89230406082438d87c70dc61c541bc8f9f190a19bc2be883309f2061441288b185820022412c8c3115225bc4b5896508ea057441291150a621adc18b86f90c1a195c34e47c78e360e5425d8ca504123fa238dc75b0722080c2ca8561072a12ec652892312f240bc32887c70e3620ec69b8f5b127e4a1439388b711623fc238dcf610e351f1e2ca856111a21f1c469908f12fb1bf493549798406004c01280210036031c45280891ec220ec69b81df02ae05740ad890b01c624aa458c15b11622452488c18901ce11dc8b8925c8d1f15a40e3847701ce45c48f5868e921f1b6c3a2490d8ad23f9a477c46d1b69225e1018193112d22d610188b383263f42457d0ff203922862ba90270f7a221c7bb489fa2d642bc863489786f644f240ac20322791c8e381858707ee20522a0c1cd0ad240e40658ff4894b1d9c49f41dd9142248c0ee847700260094010801b08fe02220eec8970a82248c252856103ba22dc44f899511a6073445790390e4620ec48a8d3703c622c61c8815702ba32744c648af88de11d44be83d9133922b60ae892a8f8f11bc23a88c507b2233a0eec75f03b90f6e6218ddb05d60bbc6ee41dd894a07744b9889703ba22a42a089671246230c2b083db12b614ac7b0883b1a6e3d6c3e3875512dd1f1e1c890272096055c0ae86b709ae25921edc39108de0f6c81c87230cf2148441d890d12de34dc36a87c6894b0774252891c912720e48b143db87b62592252c4a50e7e17142df87710d12226c19d85c50042224c4bb80fb155d224e00980250042006c45644a5894a22ba3e3d23109ad12962a0892f06da074428c8fb7203e3c843e388391126248c1108eed0b3e129423948af912e2292456c3731ee5225e0ee891d112e22ae3b8800891130bcc7164561911223342ba856f0ac1225e49188971072228423a88ad21e622aa456c89710724a3c49148ab8ace244244bc541112e24ba450c541125d225e49181dd123a11d445088969113159c44448a19ece0884338836d256e039400980250042006c89d8f72912f077448e875f128520be1b98de08a8307741fdc77312390b467da892084fb082c7da41f58dc61af20eec1dd04fa1d9449f41dd84fa07d44bb89230676004c01280210036077404485750eba1c0c38e858d03a20cec2c384bb18aa250c2bc83fb07ee248213ec27d125d07d613e81f50a820b4444b88a1125d1396272882e91431dbc029489791621dbc459454186d222ac4a142d184fa07d4491858705a222c42938541114222bc0e684b70ade0b2444b820b1f6a1d9445688b507ee1c0c40a42d184fa0b4449748318406288a168c4d30eca14bc2c981932076)) (q (ReplayFast.packedGroup 6 0xdcc8a682b7017e041c2ee8333088e0a040218282888f0dcc15b80bf229a041c2ee828d0b860ef43b38333229a1bc41718361045e0c521fdcd4f1aae0bac6a643bd8ee60adc08680fb07790fe63b38360877b1f443b883bd0586271a1f5c6ad10090fa6241847e87b3391c34686911c890ef64e78b4b16920ef21ebc52d013606ea15bc3730b2607f42a485570aba45dc15b43bd95262d2c516854116690e361768888843f15a410f422d8ebe2e2c0b3c75b1161014e2b481cd071a059c4f3805315e643bc5dd822d107220ec7908d3710ce4a52029c38d02ce279c0e6856900a62eec3848369016248021c6cf6110723c840578af30ad220ec69b81cd03ca0e345dd80538dc61d545dc8053077a2eac168c68708c5059e52282d1177607342b4892512520f5c57983670f7e0e0c116883910763c8469b8f59252a3e2c0f28185031a063c059815700661e0c3d0816706322cac1d9c09d216908b62b4859d076608b21ebc2d1112e2eea168c92712561c241b4900f15e621044188b5316560c6480983e880a7279c07d892712561c0c1eb82d1148a064c075820303f23dbc1bd8aab03a62eec7e7805285a31c0c1eb8b8b0ace14648fb883b1a6e2aac0e682d103c90f5e07d892712560dcc104914103aa2aac07781c5012e04ec90c80d717410ef623b847e85a33d841c68bbb077a002416883bfa5463d821decf61071a0ed63ad8bba8767123423a848113ce2eac9408ba0871b1c2431b42d18eaa2ee213ecfc715e508b63ad800884231d545dd405397162494494852f0ace1bf40f88af30766014c1c6827d042220e441d8f671eb61c9c39285d90d6e0ed41168f690e920e0c36d86df0dba18e418b86f90b5e18bc4368b2b06321b0a116cb8b0766014c13e821110763d6c69b8839103a07c4579838d032614bc2b3836506d22dec07581d72102279c16880e5021a06fc5d581571202078c5d0853b045a467c5cb43b58dfa159c108883b1eb61c9435b88391ece0e3426e851720ba2e5c1b4862d16f640b40eb82d0876707c457981930a5e0e840e082030592279a1d0c337071f0b1c595427d971607c4579827d062e0e3416892ed03ae2dea1c6c7f50ff23d9c7c88b2323ee0d9428b8b9701d63bfc4f38fe5175509f65c581f115e6064c29781c10406279c13e8567110a3e444238fe5172e3bfc5d5427d8a5e2e2c0f88af3032606fc0ab827c85a3064c18b833707062cac1b282c5040203ec4f3427d83262e2c493892b0a5e07040df8203009e279c4808ba1045a49041da82c50b6616d493f8b2a845b159c2ca84a10c5a3c3c283930e842314bc8fb908f0a2e11945cb83ed07d618b41e0805308ea2eaa0f9c3350a5e081485641dd8a223d5a0e5c181004e065478141c986564c520c1c569176d05660ae906281d7064c40a40778afe3362039c3310f0901c6038897700ee01cc48e40778ee603aa039c0eb1246004c012802100361dbc892807712861d9449f88bf0aea0dac33886fd0e9222347ad928503e620a4328889b18ae2482038c071125e0564039889b0592046a0acc3fb01d701c4497407380e20774491807301d6060c0ac87650ede482c4a78953031715c44144159830607740388158830701c40c140eb81d6060e105892e81d703ac0acd20b129503ae29382d0814f149c13e407380e601de038875d125d01ce03881dd132a27ac4ab4071814e01c40ac807300ee1d6c4a140779242236449184690aca0fdc0f581110b2a250c37187551f3e1c543378c8518c248fc29885830b3a130441c883b103a205c7ad91432152105420c83bf016600dc075879910060e842ea85df0d3a0df4239407383ba2464053807102b22484491838f08d2075c2b281eb022216541c6889510c60dd48a08833114a247445f81850a32167441c883b107a207469b880f0f5608b40c186710cea19cc1d9800909c61b743a083d9219a247c0e481cb07ae01cc03b82108307060c0c5438f871e1d0c0c1438f86ca075c23485650722218c07d88a5040222fc28c903d030a20e441d883d103a34dc11683b3071e14f437e890d127e19e449543b38b0e111c2778537240908b623483f7190e08b448f867107b200220c1c4690aca13742748599215e41020acc0a71242077448c807102b200240c186e3124611a41c883930ebe1d54948866f127e19541d9852f247e14c4160895b0d3a027c84543b38caa11a42b283910726167491f8531107220f434e881d0f56183485484eb09b60b04454895b0a560fbc03780a1034e09ac47d41838012248c4bb818308d215942ce8839123a46ec4a141f5813e3c4a0c1c9431246060c252415980260094010801b1ee61dc43ad891d1286029c03883d9123e0dac1ec8975233220e47b3815909da41743b1893e82b3466441c8f2100260094010801b21c2022206dc517218e20744494071814e248c44d80db00e207d447989830aca0564468438f8aca0fdc8c992f50e8a20e426e859880e31d8c038410f908a1e7409340719246226c03883b3071e01c42ca84b1003600840878923113611dc2e285bf07f21d543448dc50ce223d41de898487f316544788981077b0864477438f80e21654258801b0042043c491889b08ee07742e285b70cc60e3c7f486e30e2a0ecc6e183bd11e226042b287f0877b11dc1de904f089e0d948f443bd91d6) (ReplayFast.packedGroup 6 0xdfc1ae426f86362892131c18510fd09662ba86fb0a8e34dc7ad81e320321c9212ad21b0cd1094e3ad82458592002211cc4bf2601088e04e828482ff0dac4e5905c826b1a342b0408186ea430a030c32d231900e612c91ae805b18f4003c5ed0e621992000c0011922001c8ec80011922001c0218553097a12e425f8543005a32e40308c4f0102331409a8039060e09e463591c1098632fc21f841316ca0bc416f8cb2826b00046488245010312f425c85f3061e1ccc36c4061997a00b465c85d50002324400380430d7233140408307061a0bf40308cb518d632cc08884c3007609ba040c0011922001c02186b909fa13c479a82790df101860008c91000e010c35c8cc5197a00b465c85d509720b9418682fd18d632cc261803b0d5a279c4028135079e32ea016c0011922001c02184fd09e2410c35c83070df1001e0008c91005a32d41838007005f09ec7924007997a01840008c91005a32d418384fb09e2410c1f78081005e4754662800718d50206627829f197d001e61b8001192200b465a8307208632e41e9826d0972130c2fa8b470ffe09c40034061986e09b40008c91005a32d4183804900c23cd48768243047a1ae48218271197e31ac2e78cc5197232bc34b85f50bf2498430b402d986e000464884ff09e20c5c1118c6b037e067c0168cbd010208e4627804902fe018435c8a3305ee331211cc081000232448218c37023e02040168cbd0002324418b822318d6067c27884ff037e09a427d8cb907de15941e98413146632fc17b824119890206016800119220c5c27884fd11ad00b661b800119220c5c1118c6b033e13c427f81bf04d212e40168c4f010209d45158239061e33142618f29197108e60008f251921088e25c84bf009a0c340c04081995e015c015811f04d2067c040878f04464a0c65982e90f85088e134800119220b9417e87c3196500b60008c910bd630dc1348049047208f4210827505ca0bf46358caf196600b40cf87c300ae1e3c3f38081057e0c820d9c255164d05fe25c84fb09e20fbc1f88427044504be25c84bf248902d62f986f881531f3c3f082ce80c312e41694039897212fc18481b302fd00d61e9856c805f0c2c12040078e4232ba000c001196a001c3798cc4800f0a6c14e8c4f197e00d40178001196a001c1c38c76805f0b9417c824318d5001e00385e1000232d410e87c90f9a1ec443680390e3a0d8c17d8309196600bc6354039897204bc65c803905f60c246598c6b0d5a130c3624039897204bc65c824318d6130c39a8b6a806b098c1288261197a32bc8e18c36805f41242ab4007897200f401a8cb9025e313a000cc7704be02d40008caf0972094c0178061000e00fc0998c6b00720a7406f8cbf081210b40978cbb1972178c10e87cf0fc20e7c1e683cf015209dc65e402f84a6097c05a802f186d0b4e1e683d307aa32e41d88cba805f00bc25c829d197e04bc1698cb91976178c1e8821d0f9e1f843c9839f00aa102462f812b01bd015602a811901050b4e2168bc484a70a6c627424589fa13c437c4243808e1cf2120c7390b5d001e25c84bf00821a7a000c0010bc2175c66286f11979000600087d50f9602d496b8029005e00e461b8c6b0d7631da000c0b504a612e400387b10f92000481f8245197a16ac96b803d005e32e41f28c368003094c25c800100ae4b5c96c8c370bc632f41f28cb8816b0b9417392831965001e12987a304a616b405a8cb305a6001c12040b58bf232f41218cc304a612f425f822b05c60b7c17f830106ae31ac662854f25b632fc3e787e1048212e402d805718be30dc1f280b51972313c20982ce816b00fc25d84bf016a481a35dc4b9097e1a7e0d7817a8ceb13c48bd46738fae1e6c076466387a210444e686311405197e14984211a9518de906890305223aa230ac61505360a7c1488e5e8c2b176c6bb828f1b11176e149829d1add16fe14d829f194d16ee17a93048b5f17b4842459fa53a167a2c3c80b05360a4472c43e786d60f9a2bdc50b25c115b601892b88acb00c48d141598a2205622b0c57525090f2610683c881931454064455d8bb64b8a2a0c541175d155e178879e8a9f18f430a40ad8a2a02b22a0c2fd256114de2b48c208a63316403840c3818647ba049c57d0125141e3b88f0e89df15f432f44eb86e63be2273c56d21e1130628b9242896714647fc44b181424572252c573094a14ec29c9217227112962b980cd0832425440c853d11061c9a227c193232203ba223c03f21b10fae3dc84e682a70c041a581531e550ef614e829f1ab10b8612b82550f4d0ade2be90a484670e2411982b705c2381c12f8e1a85c3094412a8e0c84670b8415b824f077a0dcc223844f051a00a402182330c8616ec17e824f1e521dc4239824f0f7218d41e683eb04aa095c59043eb894a09a474b8de31d1a3a4474c85d907d5129668e8d171a2633f42ef83ea88e711cc252826b04d2346a252c4731a2a09b474a447384aa095c12c8d3088c7118c128825521bd118e231825f0d3d118e727826b1ca5113e114914d088e177400d81070c8d07ee2c9855f09fe07ea170c2e505c23ee41b042e185ca0b8415b824f077a0e241ed83850e66111c14685b30e95111e114800d004202fc32342e1888e0a341b985c3229a0b82223c01d05b50ef611b82350b66003414642b7877a))))) (q (q (q (ReplayFast.packedGroup 6 0x7342b4836704fa07940918115043d09f63d98d371e4220ec42d422d8ebe069c116827c8c73171c013422d8ee21d9c47889e7045a15a431c8af31dd2055c3858c291856123496490268e173ba40ab8569124e24ac3858bb891eb3c2c2cb48f1a57e23c213ec27d00a6069a479c07b0c9d09f65d081a70ebe29147b0883b1a6e07342b4827d11e223cc07989e691e7082407d8a2903ca031c0ea814101de125403848f195e618e68078bba84fb0d941b9827c851720e441d87e91a6e05267ad8148845b1c243818c2a80a7014c5c541a79556069c5bd41db85161732062c0d50802076c07880c4834f069c31c822d15e62e2c43188ef857e279a476c53b240123ae495892710822bca05ac5eb016908b631c8b8b0cfa08b441acbbb03e22ee233ec763116118e60d3875f1776330457987710ece0dfc2b481c7020a2ee437e84b313ce1234847883b1a6e01d2259c569041a4bc44428f910f76423c26081e508ca2e5c063809f02890b165bf8884834f18e42598a45106a2dec28c859517422aac5c58f61107620f47ad87ab11d6075c1ba88331162065c0cc850b030a2e2c493892b034e2cac33e8bb91776408435b887e834f0c7c0d382c500de23a44f348eb95562e2c57983ab02ce2eea474c0fb221a239e06a900690ff142c27c832d0c5e1be241aca45106a2ee243ed2f1001120d641a875f177520d628c91f710763d6c45586fd25e22aaa3fdd2010a7a4bc2259caab148a18e42b48f61107634dc7ad8bb916a612cc426853d0dbb1dc493380088c731d9c3b1800905822e2a259cf61107a1eac41d8d370ad216545c58b530636056c43f8f6b0966078c0c2836515e607144194149839a3bd42ba904b204e44847f781488bb31bf42b3851910fa47dc7b488391076211436e86df1ece3d6c3fd8749250a0e0c2ec86391069238e8f990a71e0d23668b4909a91af146c03f861091a70d3c1a680c38186157a239c1730395118e2948207032606ea1f2c46308e6010c8e0430b87ca0c2c50b403f828600fc0a048498f4a45540a1445f81fa127422f882386ea208a137c26f164d208e33f915888bf117c3b1835c8baf23dc18c8908852b175c7548c41052a39d222fc2090cfe03f424e845f1092156c41148d1803a07a22ddc8d1119e0a742dd48d185ce0bac8bc479f8f3e3522467cd71053e39aa464c20d066242f245cc8b9118b45d48b948c38b0e22e617382eb0fa122b66d582f11b250386005801501c1184e01886128f4b0e543d2425d87a60972444c393072a01c424e909e902b02e440a47a58726222403840a58cfe01c40524059838e06243d28058803b007400780e0912b0bdc70b48939e6a08d4021813a9113127422e473d8022008c0c041b5832206020d6c1b50e7a06b2441c01700160602436c04d0c29219e731829d1d7521460358e369033430432341d583aa03ec904480b808e01241ed48058a462012403c06b100e202a40ac03f01c1202e0358e28900f0a3c70a43bd877a385414d8d6a900b15fc8218807186113662bf84d884e7010c13982349007200c6f48eab05e23a72401c8031bde0ba4752480385ee0bac6f347ff85d61ff66c5829f1d711fe614882931aa90a361468f408fcf201c7c947d586da18aa3e7c97f0f9d1f466bc82911cc11f3e72c82931ce91f363c082931bbd1f2e14e8ed123022bda3e4c29d1b260b9c6cb47c7858600223e1c01d001e03623dfc00d1cad1ec605c886a8f4f0bac64a47a385e631323d0c29f1ce91e7e1488dd88f370be41478de8851b16cc2da902905191e3e2f584208f0f17cc875478584ea3c923c1c04304691e066f6829d1bb11d2e0568a468e8b0ccc1424119824a04646a246e985862762342c6850dd24a423a1c17503711d0644287bb03bd1ad62468c6285b30b6435a47318afa14847c9426184d20984739472182663dd20bfc57502fe1a0c3e08f5b053e15820bfc1c702fd1c4e7748157222e409a385c6eb06ca02c481346eb840a064c97790108d8f1b1c56f46d98ace3b7424090ce8d8f1b1c5448b2d164a40343af8b328d8f2a245968b25164e15d4877816716651b16106809d258209fc2f582828d87121432a81868d770ff480b410f821e43ca34fc83b10bd17d67b38f91164517c62ba8485019a19540c391388bdb15a43fe8eec8bd3497c70682ef1c71030606091cc8bc3053496783570301175e6208299054239622d6c0b710d50266195809883a307441b392348a4b31747d9852484bb09742d645af8d8e1ad221ec581087916b6015860887bb17a41ee92f90a1916ae0358d6b1c520a5470a456d8a4214322abc57d206912ee7598da1052a3a0a20cc5f108410fc62b492c903bd061e29d853d030e10621d8d15f02f90e1e113822905610b4e3af82d28643002c84842ff9a6e3f4a17ec48122da3b72169c75b0eba0ec41f8852f0e160c8417f8387039a0b4c38986fb171a07745c580090aea156412c883b0b3a165c2328481170a0bf45c343f185a62d3c1698a3d05a61d745c682ff064244041c343ef84b245121f2c16302b629721e6c00d20f90ec61698b4e870f0b4c3af871516e50c86169875f15450c2e0af8ac2860f17a42f38f9285ff1d7c17f43019e160b8a17fc2d30e162e4217ed30d20e6134217dc5691d790b8e2b4884682930524019878725b90b4e385871504ef) (q (ReplayFast.packedGroup 6 0x3b430d809b116205840c687630dbd0636351861a82c3026c076861b116205843b1863b15fd058638e80ed02630dfc1af40ed91621dbc30d88b1013604c40ed81c70ec615bc0768161177e3bb44f6883910761ed48a74161857e2652076c36b038e1d8c197856f06fe044435187031dda3db449c893d107220ec41e8f21229e34dc40790e1204607940c2818f031a055c0b080b306860e740fa877f166201bc5ce879904d603b2381c763177d1a8e2b7868302fe22347ad829f2509076e0ed8af51dda20ec7ad8d370ec6045e57c811715dd076e2b78af51dda20ec7ad8d3706fe1a8c10c8763065e14bc47088dd15f226fc81092850d6e19440ed86f9078a055c0f746a38ade2bd4776883b1eb620e47b38763065e14bc30fc4a911c2237457c86fd20424a1435b865103b61be435586db2145076e312861f0d461bb478b82d903b5186e458876311621dbc0b388b1013604c4457861b1dbe2f040e3856f1dda20e441d8b83178e1fa47ad8703120922be04d816715f5186e3b18afb0c361dbc5e38bc1124e260230dc76f178e2bec2b78bc10a22071c8fb883b1a6e0794063902302ae25044a18155120601d45d489ef018a3f3c886839d082703940c29068868714bc0e4821925cd04c6458876302610d060f883ab149504c6098816701360d041a1897914390d0e776883b1eb634dc2b7815d07562be4942829f03bd0d062ca89768263059c458809b026222c404d876f06822bd44788a4686830dac57a41318ede25da04dc8b10ec6026a052c0a5072a4414038409b91621dbc0b3809b02620d0c1a08eed107634dc5c081cd1ff62d621a0c51123ee20ec7ad8d3710721fa4493856f16b61bf42b08b4d039a0da41a04343977e2f045be8369130a2d52098c413013604c445882bf115e3bb441d8d370ade0d0c30d89ec86873bb441d8d370ade186c776883b1eb6158441c86fd1a6e1fa42b7834313ba07341a0d11b05320d02457c2bf13d20cbc0c9852f040603ec7b7930b215a1e944968fce8827026c0b38413178e14448fb883b1a6e04c40b3856f0c3627bc0798b828c37064c10180fb03f23fac973441382ce2f0204dc41301360afc4ad409b882604c40b3861b133a05547e4874b1dda20e441d881d1a6e3d6c4e59021057e039403881930ade279444c90c102e20e74037809b13c2467c327853b12691d2e15f89e88c370afc4f7441390c604c2043c61b228e021a098c8b10ede22c43b18130867f031c817413182ce04c43a5833f0826262c776883b1eb6158437e8d3710721fa451d81cd06d20d0414c91208827059c45881310e960cfc4c5856f1dda20ec30e80c9072e34dc80e815d1eb615840ef8413018e19445bb902f0196277219fc16702621d2c4578a7117ba26444c7833e915f291c37e899316f91d2e4578a4c826304c41f1c37f06c504c60b388b106fe25d40cc850b06ea1d2c1f1810d00e20e1c09882bf13450e1e31786a30c4a187c37891cb070e3c5c15882d91ec51d2e1bf897503320dd407d88cb02621d2c35b887f139f0ae451241318a16061427c8131177e05644ec9114919718bc4e741318a16061427c81310d6e21fc37c8317222a232a4ecc6b72519273e3519276876f03f480243a9891a032c1f8434386d2277219fc1cd203a0ea41b48709076e1ecc3db8d370fd23d9c41387f706820d0c19f48af978222bc5c141358dfa04d24e5c2bf13d904c62b78130938f0b244f6499f81961d049784131876e04c4056499d821a3f224adc95b13d126564f481f1137d25de4bb8afa8dbf2e0431dcaf9201e2efa1a1c63b0d5a14542b7874707061b7c1a14993839a40741b487b30f7a1fa44438341052615824c6cae909ea082c5bc8fb510522dda4c5cbbf1dda20ec69b8a4b203a2e0209ac7b30f7a3d9c44381350e91261e113822504fd26162b786bf2556440a4c1cf090ad526065ad8b55129307c44a4497983e2292a4bbc97721fa29324bbd1e10c5629ca3f5c37f0ee91d2e2b7874b12ee221429e87ea92ef15bc1db874b149629344428d2092eb075c1ba88328fd71c945df815914951d2e7c8882b1dda1d2a166cd370fd60b3204cc17101311246248903492df0dec4b7914d00e220624b7c37b05a2043428581fe92d73e7c1bc850b210125961bc81d706a117de20f842b0abd02162fb808482f708ac0088023044a05ec18a495f8d0e01c47bf495b93a6249c4f642cd9eb60b324a5d1df174503b663280ec92932efc66a8b5892572bd4494cae515f2249e0b1914a924b268c50e821f1475248e16489a291e34ad45df48d780120b244f4470b80120b244ee45f181fa3ea2259c47111ad0b3677a82cd204d12961bc83e280a72dec0298bb482931fac0a4427d8d6e343a082caab0ee223c41aa870b094a23c4660827d174215cc08289e7019a217c41d8d37246e2c742f88b1e820b23c42528cc115e61294385875f038e0dfc0828bbb17721bf42594921832a070248fc48108fa306a074c1c701d112963b98aab0ece247a242c655090a129248fca4504fa2e845da8bb912233d84484c83b12073d6c69b811691e32dec13e88f10ece2ee2478cba1039a23c247ec1cd240923ee17e800891e31c0c90c427d8ee609f242dc57525e23f5c900427d881209f45da470b8ee62ed213ec1a7155508b62b4911e834f069c1168052843f) (ReplayFast.packedGroup 6 0x92a110c2211411059e1bf821b02ce0afc4f143f58eb60fd4227c573001227a407a8bbe87eb1b8c7cf871503ae0de4981837f094a148425c859307ea064c269850d00ce18141088ba287eb086c0b38ba2878f05b40b990c0876f0ee41b441bd8c5a12840de43698ad2167441c836910750ed63728fad1e2e41c21b4c81d0896096625c853b07ea09642af42779fb21c6478b8fad078d092e6118c1f1fca11dc888416786f23bbc0eb871526061b8c7cf88b702cd0886502847522221672108c57d0c89059e2be81fb08020ebc82f416184220ed409ac9e700122ee45da8575034e03d606686c323f902ee04d81670176149c3b78765014e27ac09a80f504161f7c8fc873f0a6213d40f58009049615d44c683691c7a03ec3fb888d0706088485b831725a6290a07ac09b02ce02ec05384f50eca1dbc07a413593d6029c10584f50eca1dbc29381eb02c247e43ef8465001204d4125cb8117622e9c5ce836922c2088209ac5750dfa26341b48e3d0fee2034446813507061d1c3a482211f1613742748691243e2e520ccc6d5260d058627a80f5974215cc0048bb910522eaa05dc167013605842908199017609dc3678fb90cf2055c1c8804f076e03d42b480b10496064c418820302da3dbc48b84b1089e009c1b2865d0706400c230424b9f72055c07a80b1017628ea07ac3b71f7219e4027839102ae1b3c05d85210972164c52381931062080c0b6877d1ede12c45aa892d165a17a47e7802701ea4af409d860f10861bbc1258068876f3ee40ab80bb0dae291c51d80b186d215a438480b11f1509de0b080bb04ee058405d88af148e28ec52581498dfa15a41b4828b01622c8c0a4888c817702ec2cf83571f7219e402785930972075c387857f0abe01dc0c98831040619740b6877d1ede0edc0138f53084608a42d5459f81761b3c290857f01f60dd4778835722bd12c618b85d71e0502ee38186c106fe03ec1ba886312ea3bc44e78a4b0dfa14242b4873f017620ec7ad90210d6e12c205dc59b0b3a145c2328a3f014202ea258ca4b0a1214848af857d14821fac2588a3f0a2e11ec32d859e8e070dfc39f88af12ea106c4e746c190c6291a0ccc199080d11862a481c52471101e33e8130870f0cb436a85212351066604d8167080e06740b0852106fe06641c3857f0d9e1c0c7dc4387833205847b0883b1eb60674290837f01f60dd44ba8ef1030a14745ac92710d6e457c2be890316a106661ab81610e7e06640ce837f12ea106c0d2c2b9166106667b0883d0f5620ec28c81610e7e1b540ce852106fe0dd44ba850b0332106c0d28317063e1be447c83870ee906961bf819d12ea06140d2815701c60ae44818b2888371b5443f8774880f026c0b3840702c206745aa815b0a4203ec1ba8ef1083615fc367915e883714845df86fd0835114639f87ea88370b0400487a5174603443a091f0880f026c0b38161033a24b449786d50a420dfc4ba8199080e2e8c1ab80d1177e1bf490c91f10cb614ec44287bb1036077c0ab84d70a6e0e5c20d44079f3a03147ef416186fe014c203816106ae11440b0840783ae101c5224161833a0dfc5da816116a511462288ba103d623ac5dc8bb512222912228c40908cd101e101846082cf0dfc0b3876513d60d7422881670eba101c3b7820b0aee47e427a85270daa3f042d885b3060e488c344820b0c730f64004440782ce026c3ae8bba82cf026c0b388f10e3a1b045e08bbb0a423ee40ab87b502da080c2b4846101d607141b281e31a6e1fdc41d83830b360c5c28b88b30fd10ede0c982031ede164c0eb870f076e19742af8639080d1ed63bf8fb902ae1ed4526477f9f721b3c2bf852106fe1dfa478c16708a204c44318bc117522f1c4888a4c91971204465859c82c30c6c0b048e9949a2f1c0048f610902232e41d8d37102e3d6c36f48af8326080c0ba92e68dbf432435b86550dbe1c9a22ec45d00e1225e24086550b3e1b7e7de8ff1072e3c6a289c31f16591146053809b0a261d8c204875b0be2225c1bf84510dbe21cc1ae46df8dbe2f045268b8305f62d6a36fc0e30daa055c2688bc10ad21b7c2b48a5514de299c7c58f0b2335225e29087a58afa03ec06283750f4a420477881990f32009c79f88e88f33089c11482ae8a27026c2898799112e10242f8852f0e3a1b0495082031f7205b40ab80eb08c20d940e28bc10ad2078c69b87f710760e0c2cd83170a2e1fa64bd8c8e8f330dfc44b87748a27026c289879908121d542f88fb92542055c3f48a7314aa29dc533856911ea3e2a3f4c15717821ed62b486df9ec220ec69b86de8f331604204837f0eaa17c43678fb90a421dfe1ab8703a2be052c4ba46218ad23d842cd851714cd128e25186208a27144c09846df9f162e0a351c09b0c770dfc02945138136144a30dc6410cc9144e1bf85130ee917c60d38c268a270dfc4ba85090be201c40cb819906ea031407d81d708121c544b59303004e0ebc233c1a717690ebe1d78f810e610e662b7898283b70e5c0ed43438a26119c1cc42639ece41720fac07101ed063e10781931ede13d4038818e83b70fd421b418f9f9e009c0b8846282c3098c4ba409b91621dbc04d40ed99aa2d3204dc61b02ce22c404d80ed0ec605844a4836b130226145df418d813e12b4987416182c21d8c57c41618e3a24aa076c8b10ede))) (q (q (ReplayFast.packedGroup 6 0xf7657c8afb15de0f0e37e828a831b027c31690b903190a2e32d80d1243204e429d91e482ff1d6c4398af50a6e2efc8f081c70b162f045d186fd02fe1a0c44688911eb61f142b090e1081a13920e4c1750a42106c0e44117817601dc458875b0786045c14586d507ba13440f88a4d12222ea21eec28b070f071c2b481f10c4220ec69b81e302ae038c4818ba8822f045c15c8ade822f2be43ad837f070e287428c86db022e3da457d41178eb60cb42908edf0ad22bec50e8f61107220ec7b38d371eb6187c08b43c380ee02ec458875b15ea07861e183dd23c2071c69a81e087bb144c52343c386fe0e1c36d81e1977e2f0452386fd03c10ebe2ce84c108ea2e521d5c18507650e862b488ca871f0e3c1d0834114f10e861d581890a3a2dc21c7c1f1149a07c40c4851d16b50da6523818906d230b45b6836b12650da65aa91e110c90c065238b5521f62df2171c1c70dc616442908a470d7a24b4004818925223e04343866f16aa2eb4426831b1fc21ecc26d851b103a2e64268894a859b1b2436881608517292c13ec3ab178d040e0f88a4d03e215a42908f61107623a469b8ba90206408a13bca1d001215a436a85211ec220ec69b84611eb6205c28c801f06fe225c1638adf070e1b9437088e111ba092c577419b947628fc1b3828b09810046004819b003e00441638a2480230cb4008419b8dc61b5429085191ec2002441d8d37102e3d6c8118897058e055c7ce8f9b1652018413b410995f2287436a85210a323d8441d8d37102e3d6c0848897001104267b0883b1a6e15a4574810915dd008e57c86e306ee1a14290801f0d7a1b54671871503360cb4011419b8dc60ddc3428521003e1af436a8ce30e2a0044011c00900460b1c50d40238ad2148428c8f61107634dc40b8f5b08c2225c163930304962b8a008c5210dc61b5437c92910d0e1a0434286bd19c612e403084050a0209dc00c801100463e4c0cd83cb07b909de2a4854706ee4c0c0b340af8daa14842ba8a4716fa0d9c0578d2f10ee1f0428981571f3a135c18b82cd080a3cc20dec06102cf338c0b0c95f2521040603b8af4817701dc04d8161013602ec03b805386fe014c5da8af302ce291429780090742040437181a7177215d4948866f0012120432a859d107620fc7ad8861219209f434e4167831214745a940bb80ee026c1bf8053017605863ad8bb5020320d457940bb80120dfc3ba86e325221a1c038868102020cbc29780bb071e338c37c809d130e1402080c37f0eea1b8c94881010d0e01c2080c46702c200241bf87750dc64a4410b838f02020cb448f8e3507021d420b0c00906fe1dd437192910d0e1024257810181760e3c196840481771b8c94886810d0a3dec160898880ef01dc058c76f11610206293849f074a134436486f10786092a03bc0bb0136058403b8081020218ec7dc8157016227747dc8157120202c42b48b7725422dd424482e307e220e441d881d1a6e078c29d811520ee2de449b824482631d8c004410193d21d8c1224081826201de05d809b01021c3c080819311de01dc7dc816d02e6094a080c37f11de01dc7dc867906ae493c1e6804f0379020605d809b02ce02043a581011395096642f83af120220ec1cb81571eb61f9426b4101857e267444c810113ca278c2348909211d04062be80931f9203944ce80710326148425c81d70b260f1c1da89e50c1614344f083b908de0da2040c0bb139602ec04d81670e960dfc10d8975030a0afc797810d00e2041c080889913463d8428e883b13a63f7c071890313c50116022808084a7075c1ba827682cf279c5da81a710be20ec4818bb882c302ec04d816102ce094c3aa82590cf20e5c367852113de0ebc5c18301175109663aa8bc084a7279c3aa85f1184e0fa45ed416782c202ec0b3825304b214844f78417039a1fbc5e38ba906021adc450913702ae145c3058b9e860315a47ce84d102ae2e7c1808f8a882f05840b3825317050ede42f89010fde0ebc41d81570a7a0e5c7ad92150e490ebe0668eeb10bd09660b081671782094e05d8253075e1b8c0c9825905a61d6c00482c90dc60dec3a9875b0326096426989dd0a4200244f688990db23e044f18093082e3e721d7c37f04361d6c00482c90dc60b44038875b00120dec29089dd13da22644d181cd0db225bc1f789e3075e1d4a129c253076d105e79b86e712bd096629086d502ea222c197825887eb392437c43b7817627a212cc8732315059e35181618176026c0b081671f721dfc0c9816d0eaa01dc33c8fb9009e27bc3b182c904b109de98190c284b3075c4cd8080837b417c4ba4167813602ec0b0816707ea06f412c8483019a15a4290885f120220ec0ab8d37102e3d6c89c853b0a7a105c1cb84d70d6e1c945e3425982ce27ba0dec167037a3f2407289ef0326075c2c985210972250c5e389411752024c2be8277076a2ecc2868477076d06f60b3852103ae164c1bf821b12862f1c4f78a4d12822ea47b0857d107220ec40e82590fd6116c7978bb301ca11dc2259077077206f45cf43f582c2059c5e0424b8972024c2be82219e2e4ba20b3c5210eb60fd40b38569001212042ce883b1a6e205c7ad86df138d059e1fa85690dc63e7c337871503ae0de4981837f094a03943ad85210972164c0b3819309a614341dc845900ce181410882210592) (ReplayFast.packedGroup 6 0x2c221e2c7cd051e1e021d7c20f013e12ac693418f841e008c0aa884103ae063c4ae438fa38e2c121a1c06b1ba5098e27a80a717fe2fd41fb867108d6098a0c7c529116a13d40c990ad0cba07e4037818f01ca258c4ac834312c10dc65e5837105b311ac97a41db896e03240ed853e850f057425b81cd0aea3b7443d8885105a1eec41581e708160322131c5890f12207c44692f3089101ce03982630ece0d02131c07316aa1dcc1b1407385b21d9c03982d90ee6056c1318bc1177e2bd42ba86fd038e078c3de88870db909de14f8d6084c70d8403982d90ee6056c5e08bbf0dfa2efc3b88009050e267c4f442238f2e19a20c0c29b0f4105b60088b2680e701cc0a2c3c516a901ce1fa82d907de1dc41068073078a0e3c49684171062232404e85a915ea055c0c881c7209a1d9c0048bbf0cae15d437e892f16fa1c9c1318885020a1eec0b98ff281ef1dc415e800881e31e0c11a804d037101ce16c83ef07ea0f1419a852f041a03c420b88c90d8a0274039873d09fe14140c88771030207a4009804d0792051411180ff05461bc43148633095e161c30a9287083a10a42af834b117103c619a852f041a105c464809d09ee03c405a842081e333041aa8417066a1b14113820d013a1dc457a81c7119205b40b98bbf125e002432b827701e203dc06280c70cd2050c5d18465075d105e3b88009057a2cb2206c5b50e090fd616c8767078a2efc1e289e9081a071c1c786fd07ea0b62206c3ef05b20f141b08cc115e90fd642d88aa87df0f1452342d985b20f163b983c487d70fac53a865b14d10fae32b865914d50fa66bb82ef1b250f8e0a781e887bb0f7432b865917e90f76606865b17e50f163b28362875f15d40a481e702ae3d346fe40f98afa12e42c7849507fa03e42ab81c30c350e8606a8f030322065447340f184ee03c41e44277866209da1c7cbc10ee60aca1c3c011060f1d945c8407f8aee149c29283070df101ee61992b280f301e44e4807f13ed01e603d807916710dc65e68bca86d3055c0ae927d02090d060088b4e863f00445c5430181ea2e1a171c5151961041e22a850c817b3ba4417913b03e60434083892d008201c405e42d980222e3216bc0111721098e88184e709ba098c43d42b7802228f2159c0111725074e0cb81d3106509f60958137056609d43554277813a0b5c23990bc84b3037c2be8df0848b06c493a421f8dfa4bc20f8c49d03e101b6036851e80c31b4c03041f1821a208a0f0c29f0bb5074609590d883932ef41f541a589fe15ea04dc3930135068638a8964833b1c5c16c419b8dc216ba094c129088d00b6350802c819315bc064417f806215720b7c105158505262b890e8826b14147e1411784861de2085c517113d04262f984ca80eb15d403a41038c160c4426840a58cb60292080d05f04a502ee07d8799034102be0bb82b6814b15d4068816f2409026e2db85c901490046058801081033c5c3f685cc80ef070c125405d811e0202008c67d0021014e08089e6802302ec03b809b0022014c08b80af02120dfc10c875b0ad2071c297817f0206087c3f7810b178e24fc49d8b81174e0dac1f3929307062ec418b867f09de124c83590510a120172085c1f11282250c5c18ba90afa04d40a48bb309de124c08590510386142488741498ad23f9441c883b2156051e69b8f5b245e1c9209ac66f0cfe1a3c5d94117815e2efc3ad8bc116aa051c4f440af82122bd457985690a5e06743ad89bf11c22be446e8afb029209645748aef015e20e441d881d1a6e3d6c69086b71f3a1344398846102ae2bb41cb845b03c6077c2448af10a7641dc089864e815f211c7f28aed15e218b41d2849880a7026c03b80bb0022042402980af022e04d43f5417f93de07c44f64135848a1b8c297837f001222644f6889b0742278c09a929106b904d62b48f810d0e3e74268815724560eba08bc0bb11ad042609a81090eb6045a084c13515ea15a43ad8a1d15ca2be457d8bb70d6e042209ac053015e04d439f8116826b02bc09a80090592071c4d189ed13a6062428c8370826b02bc5df830105c62f02057c245137d004603b837f0176086404d8011015e008c4f38af3176a040e0e38100815f02bc09a810306821cfc0f04135815e2bcc36a8af902132bcc290873f15ea15a450e8f6111c2237c46d88dd137e20ec2ec82591a6e3b7c577846109a21cc422d8aed072e23cc57840af815e040c0bf875b178e1b540e3838709a227bc3f78ba88207071c4f38bb502031fbc0d340af8eb62bea008c45100ee0dfc05d82190136004409a8023865e14bc36a817510e6222c0dc83c507e9004603b80bb0136008c09a80af0022040c080827d14f1040e8fa8fc7124629d2080c6e30ad21c54948868713da1fc45d84011826a02bc081801102120c5c0804109826a02bc36a85210dc6004437c8101021218cc363831f124904263718521033604247e3419b833626ac10f8a50821315a40e3836506ce3d3c51d8b7503120fbc78692790ea504062b481d10e1502be5df86d5125a078405786e302ce024c2278ba2804701dc05d809b034a040457c8109004609da0d2c9e71772119c2428b1c82ff1d6c5e040bb81760f8a08bc38f06d102ee05d807711621d6c1bf811702ea0cbc439888b0a6e0e5c0e4817f031a0f740d281f1173e2ea428b890923ed)) (q (ReplayFast.packedGroup 6 0x7ac34581110196084c073866907ba4a9a073c1eb0222084c065871123f612748d281a91a86039c20b8bfe813f1d943b9809f06c502be3b983071545027e04f84fb0332027e04f87730eba132c5c9409f8ee60cbc0c580f90a6246840ce809f1082063c24880ae813f01643b991a1013e03a439f871d002213940ca419d8ee6099a0c5c5770b0903e63b980c281d30b0455140c381860b0416189b08187004407a40b180222a82057c95d0022231a03dcb0900222a0202ec9af0022277a02cc0b10ee62a8c3b2875d08c601ec10585a30b4a169c061877300b202c43b7841b00ba2e44058876f07ba0fd42ca8073015e2c345888b050dfa01fc068828b030e0e5c23e846b1606125c58340af81621dbc1ee859500e6071c08d807f17ee034405292051812052428a815d073221742358bed072e125c600407f87ea4a1444287bb03c6055c0ae885707dd01761c3859500e614c418b858d0aea01fc58688e51622087c37e887b110a3d9c3dd8813105603a458484b910ae1b5402e9099015e055c2308b03076a077c37c819d018e088407c8623160e12cc57040e9961a16340ae80c903c6077c1cb81c5018e095421c843b160e154c1b68671121d01fe2ca80731726162c37e81db0012071c2ba821f110a1eec0f1815710ae2e2a03dc77308c602c43ae876500f627ac2938fb517222bac2728b9280f7118c2938fb50eca1d74061877301621dbc03d84f500fe30346088bcf17ea2ffc07487090ce20fdc235826280ff118c3b980c30eca01ec3ae8059062e02c43b7811b23c6149c7da83f50a621654039858d031612e42bb88570daa1f7c8fc815702ee3f0403f85b30b72474428586db01de3dbc1b291bf20ae157c06381c503ce1ecc3de8f67110e41741f0872683170c7c5c3407b8eca149c7da83f50b2a1d7403980b10ede083c03d8c11179e0d9c3ea818b10ed01ee0e387650a4e3ed41fa875d0162478c08d807b0caa1c9c43d88851e421eec8368f9503c9083e2ca8073161a2c44587828715f9030e23187730162083c3b980b1088e030c51e419587ea2c44582838f0785030e23185950eba01cc02c83170e86149c7da81b902e20ebc27b83110df207040ca84ff061a495c3b2876f0cd214c42c684b7004e070c91485a10936030c40344b78b7217044c38634841f083c51e446381621dcc4ef876f0f8d111e3b2841b8ee60d7a20bc0750f7a221c242821f17ee47ec6004415a5be38cc17c8e0a87c319545fb4371a5f646e21b3c36718210db65e190750c350d9e1b68b0e80bb163402e405980b202c4277405980b20c1e2ca875d00e50c0605782d9a29a2062131c4e109c64272074c0a707ea0734384826280b3016407441998ee60c1a0c5c199180d03a63b2877301622e4202cc77301d2046c02c80b10eba062c8d08a3d014e129c2ba857906ce0b641b881c706022e145c5851b09ce038a1b8c0a715d50b66253857902063e0c10f887b110a3d9c3d782d906022e2a1b3c5751622071c1808c0901c6040c0ab8bed03c6146c90e43018312162c0ed815d1f963e1c7f842d9960e2c243388fcb09da4232133c71d06bd062e08d80b101eb0b0c4ef40e981622a8a02cc0f5023602c43b9875d170e016455181c70a4e03a4531832f090a28041078023037230240ab8171075e0e645f6405980b22e1a03dcbf706ce2f24315807b1741016655181c701a2486405280590dfa302207ac11b04ce02c43b9875d0a4e03d40c58a1f16222c14107832f0a12008c0dc88851612055c0b8882b0ad60ebc581418b88c613d45318a590316296a07ac773016213bc2ba82d9160a03d44e042d98aea118c52c80f51349099e08d80b10ede1dcc3ae830105b2099c5754287960a142444287bb0dfa16241438b092462215a133c9eb170e478c10584f50aea14c432a831f0e4e15dc42b86d5082e1f7c62e91f9110a0c240bb8465072e3ecc87183e1103610542d985b50b72099c1fb927f16750c7e8f184f50aea1954393887b063e0dc45e8431f89ea15d40e6831f1802302425b8722863f1624143831e85b329fc55f8ac909ea195420d86fd1582111c16c887a86031dcc05884ef0aea0c044ef44ef8ee62a8a274c4e9092313d4008818b15510ff6008923a84ab16341fe849104aa18f4277864081870d3c06145098caa106a27dc765095511e623c92cc89df13ec82844e980222a9a09ec0fb0279076e0ae8575038e078c3db87bd104e221c78a81da88c7081c23144e782ae3392272c1c70dfa48645c344db802229f2265c011156512c600882bf135d048e0088a14823b04740918cec88c714a42318309215912ae0088ab08943240c5c3449f8fba0b2a22ec1890a3241a216dc15105b510866098420872b065c968439387260e5422e449d802a442a24cc0b9220d124e1e987070f1911ce4da801113fd018e02f806288df152449840d380ae034a233cc0b00222b5a228c4b90ad905a682f820081a700ac041405b87a6016a059c02b01664aec0b480d280b700c42ea8055228e46d201cc0b30072016c339444f8bde4282225c5151021111e92a8ac88843305460b847d18390c8e191855e883715c4942407980f226921b3c41b17ee0d9c5eb436d86da0dac5e7441b86d60db45e44417861e0c34925440b8b6a170c33243f5802215cc2ba8bf487df00446038ba101d2) (ReplayFast.packedGroup 6 0xb0c4f9418f831e041436a83730716292c55885691ec22e6c41d89ed1a6e03ec0fe418f9dda20ec69b8ab1015a292a0c5c15d0455059e69b92508133026412940fd80c203f40ce83530316063c004835315421bf41a9816705a206f4082416782ce28ea0c7c56715762f8458081c7014a042c4fa8bd7027229541068199217e0af459b418b86a6062c0c7894d129e2adc0ca8a51070a1baa0cac6fd0ace14647b0815910761adc69b890317a60da40f181df038a032c8a089f0831f0d4c55083531232245c10f80a5110a27747c888411ec228ea0c5c56712aa255c55d8be10cae02944fa884114aa3d8441d8d371eb6240c393837d17ae0a1c7f84139838e454c41d8d372002408c0ab80e381c6069a07ec19d0272002407e8567032a0b44082851105fa3c7c109818f110a3e442cb818b154a2a9c4d78f831551062e807818b15da2bbc7c18af0832b159c78f88851f2206548778a7c832b403c7b08a1c81fb002407e82d1020a144413388bd117e21040c789ae81fb159c17f8a150a323c7c17e8213031e22145538aa9135e3e4407e8f0103290bfe2b3821f014a0efc44289a3114622941b98f91041203bc5248597012e08bc51f86330e890a2e35b86d510ea041209cc06100120a2c16881050a2204e2168c38b00450a2e55983bf14990a1e35b836884cf1c4c082422ba58e47da111caeb201e2a8a0cec05900c21dd209cc1391565059e7b08d3d043d02d60088aac80c31d6c4588060811b0ae454940618ebe1d6c0ce808d181a018415e8b42811b0234197822b0ace02d44b488e51182071c085895d10e6258c0b38eed0d6e20ec17f817a816b0d7c03080b482cf195c085837d1e92069a05ac6e3011a0cbc297822b2522059c34386d3016a1be42a786272256099c11185670b3a20ec69b81c703ca078c0638157062a0d2430a4267961a0af457042318a2246f2030c19d011a0cac030896d12d22304052889d013a261a030c6e3011a14bc030835f02cf1b8c0b086cb02cd08ae1bd808d0a5e1b8c197822b0df21b4c3659049034205845b9422b811a134c82481a103260cbc297822b037e05c40b590c303ae2dca115c08d2092064c371832f0a5e2dcc7cf90810552153c03f81290c2906861158229034225120dec5630cae49ac776408d8ebe02320acc5671a7d023602c808d171902ee2a484f9017502360468a3c8217195c0688481212502365c8875b15460164085851923ee20ec7ad8d370ace085c371808d0b2205645b981bd0daa14840e48ce30d7a1184118872725e20f744b48685049508c629e8ff103ca055c06380e30cd20ef20acc51923ee20ec69b902702b2055c133410b811a08c43ad8b9102162a8c371808d1ec206f441d86d50a42240c37c833901c62e1a133c0e30a3223ec5c3410b811a042c118ca270eb60af452f410b8eb62e44046810b037a088e56282bd151506f67b0883b1a6e3d6c48181a702ba3fc443e410b8daa412437182d1037a23045628ab51582059c7cf8627012619bc55e810b157d06f637182d100e20dec29086d50ace16447b0883b1a6e11841af89030e2a338c342930304962e1a0acc5191ec220ec69b80ad02b105ee1158225062905660ac82fd1809056605681a6811b1d7c0ce875f011904e6954883b1eb63c7c00440ad839a2432046c059209202345308bcf158e3d8441d8d370c3a04e458781bd0d6e1b540568c068273071c811890d240a055c60380e317e9023682486e3011a293c45381390d961b4c0b04139942e159c371832d10b21d6c1338a5714be459428b8657014a20e441d8139134a20747ad8a590e4e14e494892810cde48b2046c6e306be023435b86cb0da61b540b0896302b22302046c35f00b206f410b85190ace1d6c371832d10b24a44343912b0b3220fc430883b1a6e01c438a8591050e13c429086f502f6059c118808d1716088c562847300ea2c32111c5190ace166441d8f5b1a6e195c1618727136214f4486408d811a0a0414282a5012e201c38f81c304450a1e37192910cde1d6c19680610df2059c306822912d201ac34e41bd86ee1c5437181d712ea4c0c27c81bc84cf1b8c19688590eb6295c2438a5e84c714847df873084ab3e3c18488b483fb07f40ff84f908c108ce00880f48427159c78f847518c5083e481869e83cf0c3414241398cb603442ba85991076205c7ad90d10271076e008819c835301d44ef419d80b22e320ccc15702ea408c88b8104814b15d405241958b2e2a920c7c5670d6a3c7a0c5c009173626fa08dc03f008e0dc207cc05915b2448c2608eed15a62b34081810481eb016455640e9838a07348a08afe81cf01641a98b7c815f0e2c71b40a5845a20ec69b8f5b0ff5027e151823280ff0c3c8ec86f880b3046c3b2875d01f2027c03f8059014a004456e8a8509ea029c56a8ad3015e27ac55c40af80221d5c44788211ef22b3405082c71529029604f80a500222acc05384e8814b027c008807f14f9027e0cc807f0ee6067404f89eb15d5027e3b980f480ff0b043b280af0ee62a8c3ae8773013e0164037852701ce277c0748b91038e01fc5318bf7031202940c58c0880ff1a2c1ee81c703d61bf403f921914b103a63b980e9070d062e28a900102ba1ea2074c773172615d42538579038e162c37e821f110a1eec0f1815710ae28f40ed8b8a81cf)))) (q (q (q (ReplayFast.packedGroup 6 0x292a028c0a5043e27ba00fc01f06b20164028802280db2a9c55280db1551014600f876311620142030c19324c605ac0b890c100d9014600f805106b22a8a029c47717110146030801f06b21d545c9801f00a20d64111405180c201d40e68051003e1b5c2b480531dda20ec69b80f3003e0d644ef4075803e0d6402886d704aa08c410181cd032615a42cd883b1a6e078c0ab92e680a30144030c01f06ae0d645b94051803e0d6402881cd0ad23d8441d8d37015a078c7fe8b8a80a3007c1ac8a3c80970dac028401f8096004400f8ab08097007c0748b90808b23340088966804702d45c6401f80b2007c55680e900b200445c6801f80c2008c00f84ca8047018407a8045003e01e40748bd11592026c025805900fe280410c8075004634dc7a88c0880ff14bc19781c702aa01fc604817510e606345fb8bed0cb60344902847b029101fe0e3897312e2159c2888eed107634dc481902303ca2fdc0ab80c700fd01e6580835300f1026e00f8061099601840758353003e011403c8ac914c6159c8a9883b120604e45fb4079950e0044588401f81d6007c37e8045009601e4071836b01360afc15c91f11eba1adc008835300b2039c011887304322a3404e887f0e99039e00889af0ace0dac04d92850ca20f9c1c183171eba1adc00880e7151e0274317887f03ce0eca073c01111022a9c544866f095218bc35540e38096007c075807906a62a8c297832f02aa159c0e3891b09ca24744398b8b0a223bb441d8d37204607940ab80c7035201fe25480c51f9e06fc209813e80f3011426d80eb008a0d4c575401f808a03d403c807f00b20dfc10b801f0dfa159c17284db06d630ec7ae809b038a073c94291f1053a0a7c0358347069e0d2463f8d631c1e38bc1868d090d5a0b546e887e30fc203241678e3a819310c4220407f81ea02c403cc0eb06a62a8c075835300f201142b38a3d1ec220ec69b890300fe04e403a89f880ff270458280cb03be055c0ae80e280f305dc1a98aa3008a01640bb8353042e1bf42b3804b147a14647b080e702b220ec114834d069e222435b8f5b12064a14328807909ca2c1203cc3531ec220ec69b861d00f2069c93e873100fe0c3421183bc80ff0d4c254813908b615f40818b030e362c1a03cd25101922c12022c04500c2132c03c8353008a03f203cc04501ea01845c14045808a12c403c886300f20114008837f0dfa012c02c8975024614640ac86b710fe0ae4544407981ea02c4022c0790a421b540bb81d700fe064c197815502ea222c0df817b0722011203fc17706a601e407a804b00fe2a8c02c835304361b5429085930ace046c7b080e710760d1c1a78f5b1dde0964942887f0ca207241de411b86a6269445388a9041e2964275830080ff05dc1a980790a42159c025807f142e14648fb883b1eb61e94942865b157d01fe0bb835300f21484025807f1ec220ec48187a5170d025e1dd826280ff0d4c37e856703e21e9452d8a5901a2196c90c8469030d01e6025809700f205dc03f811b02dd01fe3b88aa30ee2277c2b38eed107621143ce8d370dfa14440ac86b70a5e0cbc0c980cb03be055c1ce818b06ca0d147b483150db601fa0c5c1930ee2032c0ef8157073a01bc61e848905762e149318b2682ef012c3b880f516e501e604b804b00b21dc410d835f154601e408dc9e7041e069a03cc6fd0ace01642888eed02b220ec41e86b71a6e3d6c3d5928500d60d1c77781850a1621fc51e815d222a077c0d183170196141c03c409781ea025c95f8863128a251c42040978096025c551804b012e046c52e8911034d046e776883b12062e1c2b38eed10763d6c94286510c3a34dc51e80c982ba03240ef8397067d03f60308b92812f0dcc04b40f981364a1207ac33b01d703a41af409b90f617d44424097841228a407d8a490136191c01f8097045e1aa43a240e98ee2012a073c5671ec201ac4be409f8a22062a025c05900962efc04f8061009601645e0409f809603d4025809f03b502f658580111505027e0048353013e012c02c8b7d00b22ab402c821f10f630cc57a409f833a027c02580590179027e02580f50096076c004804b01ce012c02c809f155a1bf402c821f039a221442d92190f7626a4503902705160da204fc2090cae012c02c892f0652012c1c2805914520b6452480fb148e075404b811a80a31fd41f38f211ece14d429989d0809703f402582d71561012e07e8061178e012c02880fd06a62e0416881050ac6027c8778a84813f403c57c4051809603f41a9806100a22b746178be317364afc50740518096064c10280fd06a6014456d8999132e2f7c1b992bf22760b640868a0d02e20f5c60c847e80a30c9c0c9820516ae04141a980512276043407283a717b101460c9820500a20dcc0ff810d01ca0e9c56a4051832608145cd837303fe03941d380eb021a282a025c00901fa0d4c030804b00a20d4c04f8ab915fe294c2b49153038e20ec69b920502722f5204fc09f14322a1497280f8813f15a40e6900f14420a2c7b0883b1a6e23f40f183691631014656e8a7917c615a4145851921b6073447e81e306d23092025c1eb01fa0d4c0c78ab914a63d8441d8d3706e603a408286d506a62ae42b4895312a20e2c16c819509f205dc0fe84d7013e012c028871e81d3057448681df01d2032c4f94195a27e) (ReplayFast.packedGroup 6 0x81c102804481130e2c02c8218808b01140288088837b004c01080d8836b004c0128021003624740088088835b0ffc32084368097012c7fb41a98dfa30fa080c289020106160c2818c8347119c32c8bf100222b420d0c011159d067606a840108790666570801114f5063662486930d323b8a0c2c6910d363b820c1c8d510d101be0378dce82cf0bbc706415b853e351a0aaca9f1dda34f437e9271037a1afc54d4127a0861f9a08dc073153104560af8a14822715f41d1410f874a0632076c0ff03e9033600484871549032e3118248817726bc02889e8814b2a740308b6c8147028c78881b5037102460488920813f01440394017a5060ad4157860723ae01a400b874e8133327c63484c3195501fe2da82de80fb120408940759c160ba470640618ee21f1c082807519aa018400f89d280c31dc403a810519aa1d9c030875f020a01d4776883b1eb634dc0e3801f00fa083419a807f16e22dbc48a89132046042c0ab8b690e5206e406281911f9d01fe004821f16b101f60828075003e3bb441d8167146101d63b3801f020a014449440618ebe0182037c2f51b91018600f806100de03b4082406f80c2007c082851100a22b9c58091030ece2bfa030c01f020a0184807809f16b501860828051013e2b92029c0750022014c5c9405180a21d8c0c14051814a075c0d1811100a214bc0c980bb00ea164c2ca801100c201bc64087550dc612940d08f9f08a2039433783b900ce1164302821100fa30340ce8bf280fb0044246822d107220742268bff090a2fba037c0610346014c03a8011181e01fc7dc81570751018603a801100c21d5400f815b0586068a030c1a300a601d42b480111812303c288848d0b3220ec69b806103522d82030c07500a600444b8897300de02940d1811100ea01441ba8061240501be0298075002201fc02880a50346303c24685690a22166441e880f0e1e14bc5f6806f133a3002037c15512e6064c0378099168901be03e861080a701440298183014a1c3c0eb8375133a4c0c0c2405380a202944ce81a300a2045429680a500ea15a4008805317f2069c23b83f710be03347e4883910762114072881d102e1e748f38127180a0aec0378b3d0c62046a029c1830ec6068c776883b102e20e440e80530222014408a852d014a01d42b480111f920394065819909060b0c0878b4117fa01bc319811a83332fbc23c8bf280a70294028899d0812069c0d18183014a160466c870f022204540eb805100ea00440298fc906ea039498180cb021e01bc0c98763168201843198199066e42d48218313205906a60b181ee80a701d40088052822b0294028899d022906960b190c4822b060c3b18114830b0144052818300e23f241e38fb8822b068c03a8111002204542b4859d107634dc41c881d014a01447e480e505862ff40c28bea8347029402880750022218c4ef419d8ad20eda0c2c8ed233d060e03a817682b730145af8927181904564fd8be481770cec052c07502e901fe7f480758ee201d203cc37305b101d61b980511dd2055c03a8de1038a00242b48d390459002e0058017020501d60288ee903e60104102807506e644ec8a6889900fd01d695f80518022014403a80791ec220ec69b803f02b607bc4ef40798022014451e4075834a01463af876700ea3d8403c815b00a220ec69b803f03de27b203cc051003e2d62028c77100ea3d8441d8f5b007e0144004407580f21d8400480790eb200fc03a40798ece292c0d180bb124e041429080a50ee200fc2b48a7700f2423c41d8f5b250a408435b80cb07d63d0c1f84113858a142205dc03f1345027e0b185ec807f027c08a801f007e0b4c2b480110dc606740ad8f6105f620e441d881d1a6e3d6c5b981d70eaa1d6c7cf8b91001219bc0c182e3109a3fc435b8b8b0a761c9c25c8655170e15f42688fd9170a32dc5c4409f803e04541a0403f807e1d8c0c2403f807e061400f8011013e02ec0d485191ec220ec1598b9122062e2c29087a5022506a601f82b68177007c01f8340813f00441a082b705f62dca01fc01f030a00fc104876b2416027a01fc01f030a082422f807103460dcc07d8a29017600fc08284ad0952058c51f90c51481068e00f8a30830b067428c81150ad216540088f61107620f469b87ab0566002407d81a502b60bec5b98975030a068c03781e303be3fc429d80c701a2465409f925b170d069600f8340833b0adc08ac7670412482c08a801f013f45040e28f61107634dc2b4809f1fba21345c0409f92162d345ac80bb013e041208ac2092416007c1048a2906e603ec01f8465149628ec4528a31174a02ec0824113802212845c840bb84120dcc89f80bb228102ce08980b28073045401c40e3853e038a0cdc01f0f15045e00f811683330cdc1534195803e0fe20c7c01f00e5016e136805a831b14ac251407b820a01ea0c5c6d71009061e28281a482f7007c1b04177803e0d8a0bac01f06b505c600f835c82d710cc227415d8e1a066a0a4c01f048104e600f82428243007c79a411b88da238a081c1cb02f103f61b981d481eb048433140f3808206b2075c01f112503a629a818681cf0bd43cd40e38cbe078206dc24f07c902d619886c4815b44c43e8409b847e0b8203fc10d00e2430203cc9ab134e122423b8a65222629b201fc393007e03ba03ac9a3014a)) (q (ReplayFast.packedGroup 6 0x1640088093167e2cf40d28b38815b05b4544409380b200440498b3e81532a8c18c8a88814b49cc24589fc814700140bb40938022069c66a8ae080ef002c64c8cdf05de3322005c00b0f4e32aa005c2e705ea3342002c38b001600147cb8643070a1c7c2a7801f03bd00b629786f8800b0014005838b0036007c3af802d01460262016c00500160e2c205801b003e02940169043224e106406d800f104a4a2408282df100604540f1402d82f6002c1c280052426102c00d801f012600b494480772449024e2c380ad01b20bdc17a842f0236072203bc0130502091c00f80450afa024c29088d91e2e01dc0e1850306a21be42178152814b1d7c002800b0716006c00f8061014715f429081270e3d0016005838b0036007c002864320e619943af809302f60d24030809907b6055c0be852f0df213dc0208009020a0af416180a3136e02bc54a40a3803e016435f91ff110a20ac59784c91522028c5654099820a018400f8059014a055454c403d807a36641778d8c807b0b9c17a8d948017006c21a84250016190c9088871069e41cc7cb86750df213f428187968017007c876801b086610b41c5800b20e63e5c33285cf0132006c204810302920a3c712803d01ca3a9a01ec28f04be00f46f58def01ce079a01ec03d05e6079c10e80a91d6d052670880090d36384a081c1031cfa039473d4103851e3abc75680e58d36002204cc00b0cca007c00d83850716484c04981e9110605f43e1814b0b5214bc12681c102520aba032c01f152d002e0bd801f21da006c21983850716002c51780650972000409c8105051e0262032c0130c7e006c2128435032a18f4219842d003e01140d680b7069607640328047020645f2032c013003e43b400d804500b20f6c00482c3056a0ac4072812900ca06e447389a1135a275c22e89bc80c301840c7400b8c7e16cc00d8433086a0e141c592130816007c0a492892536002c2a8830506a1079e2f1803d04ca0f3c87292d88017004c023857d008a01dc8be80b7001506568a881fb03ee3bba0a9c013003e01142c381e702a6092c0ca82910f46311a0f3c8c50b0e0b9c174879e83c70a441fd41df8f0a0ac20e7c2390645072621782df1bd237bc00782f5224e37620cacc510536324a090c6150b0e1ce405680e705ee1e7a08dc2911a91042e1788e3881c70a4c07082e901c5038614f8d7e8037065400d835503c5031e063863680fb18dc05a82e900f900e601c80e11d760bc476c40e9803e0a32070c03905ee0ba476640c7816a0bac6d582911d7102d66c982911d45006e1c580ed0712006c71b40af87920a8c05a401b8ece05ec1c5801d003603b400f80af0f0e0c4c3b68dd306920ba471840af8ece05ec1c5801d01da392c17b82eb1ba638c405783490ed902be00d878f177a0e241c5801f01be23447d0809d09ee148c37c40a185d2364a03ec7f91bd900e67028df305d637da00ec0ed0036007c004801d07160e2401c80a100fa031c11d80ae818f0e2c00f8767216502be00f87670012459c00d80ed0f0a1e3c79280b5237228d40688a1281430e2c1c4801f0ece459c6d2823b0f1e46e40dc80e8807303b400e838b0eda0024076801d00720e2c00f876722ce35aa03ec2c3003e275406889ac8073007c004869b0c1a0b0c076801b003a0e2c3b3916700b20f6472082a90072275c37489d500fa1d7c4ed40399b6e007c02c813b01d609cc0508e1d095e110c01c401d870a1d9c00f80af0ebe2d643b3801f16ce006c090878721d60ccc2f5800922ce410c00e8b69250a22147c8859716c60b0c81680a113a900760098767003e2d9c00d90eb0b6a01240049167008a12040bd801d01c234240e182df06a2151c37d8727110a3e448b590f30a1e049c08240af803e01643af811a803703b400d80ed039200241c480af0716079c063801f0ece459c7d080e92362205440340e9803e016451b8a13146a28e424080e9021502be0e480ed00120e2400f876722ce02ba0e4c0ed032a0d540e481e3039e0e240ef41cf871239d20e4c1c901da0c5c0e780df041a079e40387b1102a06e20f1c0090cb2195c5d341c981da0e2c1de80ed032a0e240f381c90692078c1c5801f1f4237241748e0a83cf03b40f2c38b100d078e0ca80ed0f9e07241c58e0c83bf25fc0e4c3490391076e17b8fba83ab0bd417c8df6839f03b400d41cd99260a4c65441cb9942328c2af41c98f961ec414d87c8837b16fc62541b5836a0a741f441b5853a36aa0c0c5bb10ce06046cc82ef1ae504367348e8505d639c2076c7670cd1036e00f8419064a449a06cc8c31189022e14f8d7a81133d2c6c140719dda3ebc2254045808a009448d4045802222f2012c38b0452089440385c7071216e43b38225044e1994352828101b623da00cc019011606e400ac013002a002a010c3c51bea0bc47dd4013804217142db81b50026199c8c2808900370e2c1de4013803601c424a85cb0026009407683928043222400dc1b500260084038802500360114086837301b217741c5915081b31dc42e285b70396004c01080d9037901163b880450b8a16dc04481c903971d9c3324089802616dc04441c98026008406c8059042a0ef20dec0130b6e1854044c01f047901160da8767036a1dc402281bd002617142db8665003e08f41de404580260094010801b0112) (ReplayFast.packedGroup 6 0x3cec73287db07020b2a015c0d1062e056400a810d1a1604941348e6f07b6002c17280d5007a036446792110056039c7338601099e1cd404840e7882203d414289cc80574844015868b024a1024330817702f60dfc1a78f531cce177c1e8839f01bf1f8424f40d1862e0f6c17280d101ab421c06f87bf079a02e4268811302d637d2068c31702b2039c467401582b20c5c172800b07b6005406880d5118a0c5c46786430d4e03b433391d324050356172831700160f6c00a815901b2233c06a92110cc203c41a7817a81ab0b9418b800b07b600540ac80d9119e484420e872f0145034618b82e500160f6c00a80d102b2233c09d838b0e6a05da00ac045025a04dc00a80d50f623e846fa81158032045a06ac0d50856107c21681151bea05342af834f0c9504b684380df0f7e0f34213811281a30c5c068880b025a4362068c1591a160c5c1348169017e002c01e85bb054648448e2827f069e03c459480d1151105a618b80d91bea202c216906e82b30b9c17a831700160564405829d051e3b347529047242221c41a7879682cf15fc4684159862e0562081c10305ea0b9c6694103995a0bac64b403d807a040a0b2cce105de326a0acc29b0079051e2b3814682a7071c2b490f9003905166398c7d05ce31ea0a0c1410d1a1a5c7008ec905d23b520a0d18902820ba46ff86911c05050676386911d9504f61e9808682470ecc10c402d866e00b2081cd7105d635e205ecd1104d63432052c1031375026602c80a50046026405e409381260072082c4150cee375a081c023139103f671c81671c5903ee2c7845281f3390c71a82f51c2103c62148f8481df1ac494d40db80b2473a066c4f30a0a06ea058c26d04c1029e2aa928306a1026604c848d09122c5a04cc9c3090e2712039c68b090211d40d08072812f007466a81a680f31b242684073a16211d45f7407180b2036c011800900b201cc0388471162901ce2438475162501c602c8b1b17f6008e011833b080d01b617b834280971a940814023816201c4008852f0cfa2ac4025875b016201c429780110cfa2ac402586e30e2a01641bf802311760074004807306ca1d4c94c866f155211d484788391076207430e82c715120cdc0368aab187e054c35f914b0a721c0437f86530caa13140b2807880db01641bf8023003e0114082806c80e700240088073058e2a22039c011001201641bf80230cfa2ac416489af016201c4297804b003a0cdc0398aab187e054c8a5853d02ae1a641d5867a80e71b8c02c837f0046007c02282cd00db00243718011080a2a940668517098220f44079291253219bc554809700d9012e02c837f0046004400e801f008a2acc1fe804b03523d7461d80a70dfa0c5c0548aab0d6e07140398099001101ce31786f90a061b6c37086e51ed2417408d851711222a9c5528f9123b6217c4d7407180e600445558233002200740388a1480e702c411980730246007418d804b099501ce3ad8123003a03bc93d883b102e0c6c2b3911902ae01cc1b28011003e011403280090a421b8c94c8105155249f426b8475154e0e5c81b40ef8cfa12aa053c56706d603e2048c6410bde19aa03cccb706de1122039c01d0a32062418d911c80cb1b8c86b401d803a007c0a2401d80ca1d7c04880790ece007c03980191462146454b8b5916b6071c37e91f702b2486441d86b7003a34dc1b4902280e7007c4e987710f8d0196032807281333e6434684c680cb0044032409180a2019203cc01f15c901ce00f8b4e80bf1d540bb4053844a17cc37986f101220a0c021823c807f089401f820906e601e404c80fc807f00fc024804300a6082c253813c80a700fc02f8009014e00440298073057a2cfa039c011045e01cc5ae40a79546017c458403f80be00fc0538774807f03ec02c8581044a00fc00f823501de100406a843e81df20c40788140807f0164112805f224e03bc00482c1004600fc5514155830a1a5c0c640fb803e410a02fc4a900be198407d8169044a0674078815504061da43b5814192ea05d202fc0fb095208940bb8209072a05040a1805f02ab12a407d8169044a05540fc8f29230611ba02fc05f02290556254814101aa05520b4c049008604fa0aac3951091054e77686bf0f21035e21f801a8133035c04c414b85d6385a0a4c29b036904061909186804b192401240138026040203cc01300f104d60098168824f004c11040818026020208dc0130495045600988e6820b004c7c0408f8026023a078c01320bd03be0098840818b004c09a40af8026140204cc01301dd02460098f7a804f004c36640258026173200ec01f16a100663b8876700260064012809d235a0cc4464820d0a5e0e6c3af809103220074473809902e6483a00cc77100260b940128331041a1d9c00c809d119246b400d800502f6031401380af11ce06441cd4027804e06442d440278026009c473886c80c33eec3e782eb1be9009619a87670ee2018400d80130ee20094078820d074203de00283bc80c31d7c03080f6804b007c01240f1841a007c07840f781ee2a22027c17902fa013c618410380b21cd43ba40e78e6a028a039c2e500e503961378319063a28f206dd12b17d22fec2388c0a80df01bc06d82f31129036e71c82f91c19024e0498a8880eb036c1c6807481b737346e782e71b9101be0378dd68127))) (q (q (ReplayFast.packedGroup 6 0x1dc03c8103001602a403482e7002206cc72a40bb8b6a17ac2f3801f003a0f6c16e82df017617941a4861502a21bd431480bd0e4206fa05ec01d07b60d2405e876701ca1f3a05ec01d07b60d240218176817717ac2f2801d0bce0f6c1a487c30c2902361498e5c80fb0044160808c80f30bd4175807880ab18dc06382930ffe038201dc03b1b2a0ba46cc403b85ee0bc46c640338072093c13d827100aa00cc01d8d411dca3a6c02b8eda80ab37fc6fd8d0100fa379201dc03305e23b0c7638e8f00ae34aa01bc01f2086000c00e803700aa1fe414988ad1b3e36ac01d82f70c6e00f467b80bb1afa095c02b802f1b4902ee138800e80ab000c01b801f208600746c487fd1a960bc417b8d7f0c6e00f4007827b04e2015201bc01d05220a7c01b4065868a0192043c4bb01760a84043408587a6021201bc2e51d7202f46f6928b0b6a2ef401b863705d610bc7514037a0863ac401e80371a4502f617290431d620bdc1788ea91d4600f4691800f006f00dc127827b04e23ad402b8e8a817735d46d082971b0902d60aa80088167074c0bc40b1967e004454840ab8e1e007400f8cdd19b639d439987371db207541778ebb0692053c1a58295088200540f481130eed028637784f6811f0d240ba4007800e2cfa045c1cf018102264568d5480a3014450080111371021e72e82991ae902162fc861907a6214c42a88010f261e3406780d280bb17542e985d11db50146028808500b226bc05d89bf02a6268a028c08700a201741aa89ec80a300744d786fd010a07744f3852300a226fc0e3921913c6051c3e0883b111a4aa484784df09ba145c0f6908d13c21114337848f13c9021e02c8087017626fa043c9dd010a403c4d7408580b21cfc0c789b28107007425e84bf05be020a03fc4bd097e0b7c03f4083988a316c1788c5280ff31b467482f1199901f608f825c807f0de401f40799cc6325c0054053828a05640a5800a80871d9c0f2838900531dc4002400f846a08dc007807e804f02c405e40138452004a012c2290049001e0288a8a80070c4c35c80430156000c00380891a01001e18987b9003e02ac0138053060621e42e18083062e1ae40218787003a00a4003807d00121bc414182a5028100a60018027003e014c43c83030156020c18b87b9049e1ae402190430f0e0074189868b0c5e0a0c0148409081a028403e8dfb1bfe047c15186131b5d00a63dc862f0d16000c055824f003e410c18980891bf6124c6ff4003804e007c02988790d5e170c18180030be6421405580830f72093c8218787003a0c4c1748029033e01e400380a1016a3b0c667811f02f60d342af8085081215943788ec6810b01642c1407986261ee400f90430156009c029830310f2007404182e90052067c12787870d1618bc03c840d01423b1c761811f027901e63dc86b90086020c18b862f05061a2c00f90430156009c0298303003a0ba4014824f0f0e10240648291011e0a9415180bf0d4e021a014c02900a7009c00f9043062620940bb801b004e01e2014c02701561ae40218303011234aa001c02701060c5c3dc824f0d72010c014801f20861e1c00e83130be615140778109106e014c045840d0c5e102420e828300060ba404383f31a5234946798085052234b41528d1e810f0ba40cf868b08120324148811f011e0a8c88689e702c6021c7608ec51b7a0f4405940878926021c1ea8ebe819336442498d8e811f3a842498e9e8007007c82186b900861ee402980270a8a0424206841d01060c5c189808b0c5e0a0c41b85f301de156c2ac878700b21adc3b8835f011e0d441558002811f01641518003a21a03240478119000503264f3884f13d1014e01385450212170c2de85f30626007c82180ef0156020c18b86b900861e1c3dc801d00fa014c37882a5054602fc1748dfb1bfe3404701805b1b5d02fe7638d2b1d863b2c02d8dbe804f02ac04183170d72010c00f87870f72007418982250e7202fc782807d0c9a009a05fc0c90e761cb439c80ab0106007c3c383131e0a0c5c00e807d017e0d342af8ccf05d231ba064c73b0e7202ac0418317003e410c3c3801d0626212c0ba807d0ec63c9c06b40bf999a0ba463640a181423552055c0ab01060c5c35c80430f723ce4189801d0d7200342a0865101060c5c15287b904ea050439988ab02ed02ae041801f0f0e00742f98f0501c5020e05f80c880af02ac3ec87f30fae1e4c2fc80570baa0f4c30b82c3010502fe1c480c90716007c3c38089017d03263998176817f09dc71b40278196009a048ced700b63702047c11902390226189801f20860224045c739003e19a42058825251102263b8819a80f31dc40bb40558526022c0448d8704b633c2020c1d702e900962fe8024807b09e43c1402b821e01e4047811a802b059c2d6400b862e00540ac83db005602440bb8091062e0f6c00a804102b2002c172817502fa49bc38786790afe110439a88ce805706bc7054015862e056400a810d1a1639bc1ed800b05ca09a4092802b007a202c02a8e6b1bea1a643d8809102ee05d43878347069a03247328e670702037c0bf409182b20e2c705405580aa04547d0405584d210242198e670bbe00c41e8839f10121e5402a8dbb03a2382a01ec317021a342c092826901b2233c09f82a3017e0aa472691c51cda015c2fd83470d26) (ReplayFast.packedGroup 6 0xd2402e829d053e005c3b1800901861a5c34c81371d01009627c804e802313e4063400f8ece05d40368065001e1cd43998011003e06f4097829f010500460368735003e00441de9043004a00b633c817c804b004400587330e6a00c403683bd005a2ef2008c7330e561cd4007806d00ca1cdc008829f002d0046039806d001e1d9c399801d003e410c26c807702b60c2c008802480ef007c8218735001e01b403580310e6e002c03b813b019a0aa407f88d3205e18e203bc09d0f0501ce9058030808f04e405b80470bee109c0254071881e0232036c76702ea1cdc395800f00ca01b40358733001600741a680711c2631c463981050b5a17dc7088695026101c6007806b0e6e00c439a801f208643ac68485b10b661aec3b18735001618e43aa868880df38b40858dce8063003c399801d006201bc03580b9210e441c082406f80620194007872b0e6e01b600f806b00ce0d244378c731e4e073a018c735077a01bc00587330e6e1cac39a800f00ca01b400e801f208648f4127807100ce35a46b68d5f1aca0bac13b803d04e233bc0188d5a80e301ac007406f853e003a036c29f002e01ac00e80671ada357c1788d4680cf0d240744017803a007c6bc8c4d037a07846a482f1002e35c2032c29d001d00b604e80a10059018e1a5817480bb01740318ecd05da3812031c2f905de37ca02ece871bbe0bc47354057803a1cd43998c790ece05d4055815900f23a1a025c01f03ae49bc1d185e0801f003c3b387350e561cdc399801d003e392c6458c891c2a0be41778dd31c62012c2d580b707c600d44358175099a19b2025c767011d00d600f83e307461dea007c7350e561cdc399800b003e410c007824f1c8a322c6448e3f00ba015c71b827904e2341c70e80630092012c08880dd081200d2031cd07010a35aa02bce4b003e410c00e82f705d6374c718804d029e0eb2018c03100ad012e01883d30c1100be1e6818b0f7d003e39a800b005e003c722402f803e3cd43c18d6b023e341a007c01f001e00ba01dc06d1c9500be025801f046e16c479a8783177a410c3b387350e660074044802f0076097470e81871f4e00dc13682a301d60292025c76702e900ee76d8dfb05e23b0a017cd411a020bc46954025804628440af807a802f0d24793808a802739fc1498e5a801b02540e98012801700ec005876302ed002e37b86f50de2003401d801d003e012c005806f0e6a1cdc39580250692005c0638052802f00941a5834902a2007400b802f00a7014c3e7402f8a0a032c0d585aa802f007c02780628017012c00b86330dee1bb437a86f1001a00ec005801f008a0164017817123ba1dd41a2806500e24204033850d097a0582038c17100ca18cc03e807102e2150c03e807702e20d24051801f0c2a0f8c3bd857d00e501de94c833c80e7007402c827f035e027404c84b501f101c61a2834b069218cc00f92830d66143422a8067067a0aba017c04b002e1bdc37a86f1001a00ec39a87370e5618cc00e805902ea0d241a2802f1dde42040388073037e086c095812080e70074094812080e305d42c98072805f05d41a58349003a007c03e814f00ee013c2a6858f030600bc03885a9026e072c66b80c119cd01f602c806302463dd203bc17500e70d2c1a4807c8097005c31986230dee1bc4006803b0016007c022801d07b601dc03481770e6a1cdc395815d001202bc0ba804b069a02ea025c01f008a01642af81270c9a100c21084af0b5a021a017c01d00b208646468c7305ea31f200bc03b002e05d2012c01f05b5005e37b86ed0dea1bc4006803b0016007c02c80ad00961dd439b872b00e6009400b809f005d01f60658614805f0d2400e80a90f9d005e012834b069217f400b85050a96060c01785c300fa241c031407d803e10ba00bc025068a0d2c1a4801f014e00941a2834b069217f400f8f190abe115c00b4025a196009405d40738076016405687750e561cdc004804b0dee1bb437a86f1001a002c00f8045003a01f42c98041013e02a405580bd07b601dc86580c70bfe143431a8081024e0f041ef83470b5a068c0398086818f065c0c983b080fb00ec02c80ad0eea1cac39b800900961bdc378800d003a01f406380cf00f20564744868d1d0d033e06383490696185400e80530197007c09c83e30193110433c40c7803a040c1a480c719520bd467540c781820a4c64940c185ea0a5c663407d8076003437886f7015a012c02c8775001202ac03e80bd86921f3a03ec01d00b20f6c0ab82bd00fa0a7c34c80b115164b2c0cc40bb8f9e007403c8fba815b1d54037c03b02ed00be344858f020e157a006c03b0016007400f802f02ee1e3c11e90eb00061cd400680370a8200e201dc00b003e1d9c0bd806f00760d2404d878f21d600da04dc76702f60d24021405383b60f1201dc6f100de0e24005801d003e014c3c790eb007300e414f803b07f5014e00e838900a501be3b383890d4a0012034c1030135018e00e8059042e01ba005c6f70bce17ac2da801f003a02ec217800b00a70e2c02980fd0039002e312801d0bce17ac00f85b5017610bc2f285b10dea1bb431486270016018c03480ac81370594665406980ee09443e991c3186a180a031c01d001601dc00f8c9b1cea01a43e980ad01364674031810101e600241e5868d0d3239dc07d87ac8017)) (q (ReplayFast.packedGroup 5 0xf6415282a90502050c01581008007004400383890002004c002838b001e001c001801f2086004c00d8015210e0064398817c802b0f3408987be801f000c00e876d00ce003a009c771000d00460038389000200a4003838907160074008809b00e9004600e80030022019c035803b10a1004603780111bae0ba4719401185d60bdc6e6400f801e0a7c13b8d5f05d635b2007ce311c960bac71b400d800205ea003c1770003001c00787670e6a1cac39b8733003a007c000800d0c2a0054008802101b606c42c98041019205f2008c7330e6e1cac39a8767000e002c0078001001a00547dd8615003a007c0318017078a0be401284d5002206dc00e82f90c2a016400984c3004e086403d813700460fb40b78c0317ce025c23d80711d05009e00f820300be014404f82bf02dd009600e80070e661cd4006801f001e185439b872b0ece000400a8017078a018c02c82170b26110426c867d0615005e0d8877a802b3eec30a801d00a601843e78063006a0bd4008c1cd08810036003800f0e6a1ccc00e801f001a004400b81b10029005e00f9043005900560c5924700a9004600f800d0e661cdc821876702ea0134017804b247a002c39a800f000e00043959087006a074409b813306a2004406d8283055a09f405a400d803e1ccc39b87350ece003c00380010e5600dc79a804903a20034008c04902ea007c0228593008202dc9269107007e04d2006c7370ece003c395801f008a0164018821880030004006801f025e0074149807e801b000400e86151f7604e41e282f90526329a003c7670e6a1ccc00e801f000e05d41a4800d027204bc0a481bc801b003c003876700b205d41a38733003e002c39b872b0e6a0044006801703560d3491e82450546080410c82a50ec600240aa8137053e1a3434b8da6801b05d41a683470692007400f8059002e06bc0d8818100d2202c1428015008e45f4220829d004e0fb400683a30125005e00f8059042e074c012897480231d9c007800702ea0d2439a87370e66002c00f8059002e015c06d81b1002225d200bc175068e0d2400e801f208648f40268033035e091415182a5017e00e40d882eb002d00e67728edb1b8e350402d8ee6802f005c7674033803e01640598216802f3b4c0d782451a660a8c1528090800f1d9c0ba801f002e0074399873500ce013c01c803d208613643b3800b00b21d8c004805d01120b0415e80330162001c59e8a8b19aa066202ec01d053e1a5c6c88d5305e236a2027c34d068e007c00b800f0ece1cac39b804500b202e479a80490932074409a8031842e03141d94017801e1d9c39a872b0e6e1ccc005801d02ea) (ReplayFast.packedGroup 1 0x11000e000c02183890002004c002801b0716002c006834d069e03dc09c80b9210e006447f85f7001223fc00f817d008a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27949 : (runProg 6 (evenMask 217) (s27949,get4 s27949 0) p27949).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1_H4_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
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
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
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
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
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
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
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
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1148 := (m.sepC 22 (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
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
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1593 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1663 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1664 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1667 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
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
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2034 := (m.upC 38 1 [36, 34, 54] (by decide))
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
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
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
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2199 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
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
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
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
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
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
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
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
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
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
  have Z2638 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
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
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3926 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4141 := (m.poolC true [13, 26] [16] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4205 := (m.poolC true [14, 26] [16] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4489 := (m.poolC true [26, 41] [16] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4497 := (m.poolC true [26, 55] [16] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4505 := (m.poolC true [26, 61] [16] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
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
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [17, 33] [40] 1 0 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6444 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  intro h16 h22 h24 h27 h30 h64 h78 h87 h88 h91 h94 h124 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u86 := (R u22 Z1095 22)
  have u23 := (R u87 Z1148 87)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s27949 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3633,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z776,Z4867,Z776,Z776⟩,⟨(R u109 Z1925 109),Z5773,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u113 Z2604 113),Z7284,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z162,Z3876,Z162,Z162⟩,⟨(R Z1037 u88 88),(R Z5067 u78 78),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z2063,(R Z6264 u16 16),Z2063,Z2063⟩,⟨(R u87 Z2828 87),Z7474,(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨(R u87 Z340 87),Z4306,(R u87 Z340 87),(R u87 Z340 87)⟩,⟨(R u94 Z1340 94),Z5267,(R u94 Z1340 94),(R u94 Z1340 94)⟩,⟨(R u107 Z2235 107),Z6760,(R u107 Z2235 107),(R u107 Z2235 107)⟩,(R u45 Z3113 45)⟩,⟨⟨(R Z510 u78 78),Z4636,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u24 Z1630 24),(R (R Z5661 u27 27) u91 91),(R u24 Z1630 24),(R u24 Z1630 24)⟩,⟨(R u109 Z2363 109),Z6961,(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3322⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3684,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4935,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1975,Z5830,Z1975,Z1975⟩,⟨(R u124 Z2662 124),(R Z7322 u16 16),(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z186,(R Z4052 u78 78),Z186,Z186⟩,⟨(R u22 Z1114 22),(R (R (R Z5127 u27 27) u78 78) u91 91),(R u22 Z1114 22),(R u22 Z1114 22)⟩,⟨Z2087,Z6326,Z2087,Z2087⟩,⟨(R u128 Z2868 128),Z7583,(R u128 Z2868 128),(R u128 Z2868 128)⟩⟩,⟨⟨Z366,(R (R Z4484 u27 27) u91 91),Z366,Z366⟩,⟨(R Z1434 u27 27),Z5344,(R Z1434 u27 27),(R Z1434 u27 27)⟩,⟨(R u124 (R u107 Z2271 107) 124),Z6812,(R u124 (R u107 Z2271 107) 124),(R u124 (R u107 Z2271 107) 124)⟩,(R Z3179 u64 64)⟩,⟨⟨(R Z586 u16 16),Z4738,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1755,(R (R Z5681 u27 27) u91 91),Z1755,Z1755⟩,⟨(R u128 Z2475 128),Z7023,(R u128 Z2475 128),(R u128 Z2475 128)⟩,Z3417⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3762,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z957 u23 23) u27 27),(R (R Z4994 u27 27) u91 91),(R (R Z957 u23 23) u27 27),(R (R Z957 u23 23) u27 27)⟩,⟨Z1995,Z6012,Z1995,Z1995⟩,⟨(R u113 Z2713 113),(R Z7384 u16 16),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4150 u78 78),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u24 (R u22 Z1216 22) 24),(R Z5150 u78 78),(R u24 (R u22 Z1216 22) 24),(R u24 (R u22 Z1216 22) 24)⟩,⟨Z2155,Z6436,Z2155,Z2155⟩,⟨(R Z2968 u60 60),Z7713,(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨(R Z403 u88 88),(R (R Z4510 u27 27) u91 91),(R Z403 u88 88),(R Z403 u88 88)⟩,⟨(R Z1490 u30 30),Z5378,(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨(R u109 Z2313 109),Z6879,(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3222⟩,⟨⟨Z616,Z4774,Z616,Z616⟩,⟨(R u107 Z1815 107),(R (R Z5701 u27 27) u91 91),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2514 113),Z7133,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3462⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3829,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u24 Z1001 24),Z5019,(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨Z2047,Z6140,Z2047,Z2047⟩,⟨Z2774,Z7421,Z2774,Z2774⟩⟩,⟨⟨(R (R Z298 u78 78) u86 86),(R (R Z4208 u27 27) u91 91),(R (R Z298 u78 78) u86 86),(R (R Z298 u78 78) u86 86)⟩,⟨Z1305,Z5198,Z1305,Z1305⟩,⟨(R u43 Z2216 43),Z6564,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R u124 (R u107 Z3028 107) 124),Z7837,(R u124 (R u107 Z3028 107) 124),(R u124 (R u107 Z3028 107) 124)⟩⟩,⟨⟨Z477,Z4562,Z477,Z477⟩,⟨(R u94 (R (R Z1570 u78 78) u86 86) 94),Z5616,(R u94 (R (R Z1570 u78 78) u86 86) 94),(R u94 (R (R Z1570 u78 78) u86 86) 94)⟩,⟨Z2329,(R Z6922 u16 16),Z2329,Z2329⟩,(R u128 Z3299 128)⟩,⟨⟨(R Z693 u16 16),(R (R Z4840 u27 27) u91 91),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1875,Z5749,Z1875,Z1875⟩,⟨(R u49 Z2531 49),Z7200,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3555⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3641,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z811,Z4879,Z811,Z811⟩,⟨Z1943,Z5778,Z1943,Z1943⟩,⟨(R u113 Z2616 113),(R Z7294 u16 16),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z167,Z3880,Z167,Z167⟩,⟨(R u87 Z1082 87),(R (R (R Z5076 u27 27) u78 78) u91 91),(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨Z2067,(R Z6278 u16 16),Z2067,Z2067⟩,⟨Z2834,Z7486,Z2834,Z2834⟩⟩,⟨⟨Z344,(R (R Z4422 u27 27) u91 91),Z344,Z344⟩,⟨(R u94 Z1345 94),Z5271,(R u94 Z1345 94),(R u94 Z1345 94)⟩,⟨(R u107 Z2239 107),Z6779,(R u107 Z2239 107),(R u107 Z2239 107)⟩,(R u45 Z3121 45)⟩,⟨⟨(R u43 Z519 43),Z4678,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u128 (R u94 Z1664 94) 128),(R (R Z5665 u27 27) u91 91),(R u128 (R u94 Z1664 94) 128),(R u128 (R u94 Z1664 94) 128)⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6967,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3327⟩⟩,⟨⟨⟨Z35,Z3712,Z35,Z35⟩,⟨(R u113 (R u65 Z875 65) 113),Z4943,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1983,Z5859,Z1983,Z1983⟩,⟨(R u124 Z2669 124),(R Z7328 u16 16),(R u124 Z2669 124),(R u124 Z2669 124)⟩⟩,⟨⟨Z190,Z4084,Z190,Z190⟩,⟨(R u87 Z1190 87),(R (R (R Z5131 u27 27) u78 78) u91 91),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2091,Z6336,Z2091,Z2091⟩,⟨(R u128 Z2883 128),Z7593,(R u128 Z2883 128),(R u128 Z2883 128)⟩⟩,⟨⟨Z380,(R (R Z4491 u27 27) u91 91),Z380,Z380⟩,⟨(R u124 Z1452 124),(R (R Z5355 u27 27) u91 91),(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u107 Z2275 107),Z6834,(R u107 Z2275 107),(R u107 Z2275 107)⟩,(R (R Z3184 u30 30) u64 64)⟩,⟨⟨(R Z591 u16 16),Z4746,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1770,(R (R Z5686 u27 27) u91 91),Z1770,Z1770⟩,⟨Z2483,Z7029,Z2483,Z2483⟩,Z3433⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3767,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u87 Z969 87),(R (R Z4998 u27 27) u91 91),(R u87 Z969 87),(R u87 Z969 87)⟩,⟨Z2017,(R Z6040 u16 16),Z2017,Z2017⟩,⟨(R u113 Z2720 113),(R Z7392 u16 16),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z258,(R Z4166 u78 78),Z258,Z258⟩,⟨(R u24 Z1221 24),(R Z5156 u78 78),(R u24 Z1221 24),(R u24 Z1221 24)⟩,⟨Z2178,Z6494,Z2178,Z2178⟩,⟨(R u124 Z2975 124),Z7724,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R u1 Z414 1),Z4524,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u94 Z1497 94),Z5399,(R u94 Z1497 94),(R u94 Z1497 94)⟩,⟨(R u109 Z2317 109),Z6902,(R u109 Z2317 109),(R u109 Z2317 109)⟩,(R Z3235 u64 64)⟩,⟨⟨(R u45 Z625 45),Z4789,(R u45 Z625 45),(R u45 Z625 45)⟩,⟨(R u107 Z1828 107),Z5709,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2518 113),(R Z7173 u16 16),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3488⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3843,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u24 Z1006 24),Z5032,(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨Z2051,Z6174,Z2051,Z2051⟩,⟨(R Z2784 u86 86),Z7438,(R Z2784 u86 86),(R Z2784 u86 86)⟩⟩,⟨⟨Z315,Z4220,Z315,Z315⟩,⟨Z1310,(R (R Z5247 u27 27) u91 91),Z1310,Z1310⟩,⟨(R u43 Z2222 43),Z6694,(R u43 Z2222 43),(R u43 Z2222 43)⟩,(R u107 Z3042 107)⟩,⟨⟨Z484,Z4574,Z484,Z484⟩,⟨Z1576,Z5631,Z1576,Z1576⟩,⟨(R u45 Z2333 45),(R Z6927 u16 16),(R u45 Z2333 45),(R u45 Z2333 45)⟩,(R u128 Z3304 128)⟩,⟨⟨(R (R Z697 u16 16) u30 30),(R (R Z4844 u27 27) u91 91),(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨Z1884,Z5756,Z1884,Z1884⟩,⟨(R u113 Z2551 113),Z7217,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3589⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3656,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z823,(R Z4904 u78 78),Z823,Z823⟩,⟨Z1956,Z5788,Z1956,Z1956⟩,⟨Z2647,(R Z7301 u16 16),Z2647,Z2647⟩⟩,⟨⟨Z175,Z3885,Z175,Z175⟩,⟨(R u24 (R u22 Z1098 22) 24),(R Z5083 u78 78),(R u24 (R u22 Z1098 22) 24),(R u24 (R u22 Z1098 22) 24)⟩,⟨Z2077,Z6298,Z2077,Z2077⟩,⟨(R u24 Z2847 24),Z7524,(R u24 Z2847 24),(R u24 Z2847 24)⟩⟩,⟨⟨Z353,Z4464,Z353,Z353⟩,⟨(R u94 Z1352 94),Z5276,(R u94 Z1352 94),(R u94 Z1352 94)⟩,⟨(R u43 Z2243 43),Z6788,(R u43 Z2243 43),(R u43 Z2243 43)⟩,(R u109 Z3143 109)⟩,⟨⟨(R u107 Z542 107),Z4703,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z5670 u27 27) u91 91),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u109 (R u107 Z2420 107) 109),Z6987,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3352⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3735,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z924,(R (R Z4979 u27 27) u91 91),Z924,Z924⟩,⟨Z1987,(R Z5966 u16 16),Z1987,Z1987⟩,⟨Z2673,(R Z7349 u16 16),Z2673,Z2673⟩⟩,⟨⟨Z194,Z4104,Z194,Z194⟩,⟨(R (R u87 Z1196 87) u88 88),(R (R (R Z5136 u27 27) u78 78) u91 91),(R (R u87 Z1196 87) u88 88),(R (R u87 Z1196 87) u88 88)⟩,⟨Z2099,Z6384,Z2099,Z2099⟩,⟨(R u113 Z2928 113),Z7614,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z386,(R (R Z4497 u27 27) u91 91),Z386,Z386⟩,⟨Z1456,(R (R Z5361 u27 27) u91 91),Z1456,Z1456⟩,⟨(R u45 Z2299 45),Z6843,(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R u128 Z3195 128)⟩,⟨⟨Z603,(R Z4758 u78 78),Z603,Z603⟩,⟨Z1779,(R (R Z5691 u27 27) u91 91),Z1779,Z1779⟩,⟨(R u113 Z2506 113),(R Z7055 u16 16),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3439⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3793,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u24 Z990 24),Z5008,(R u24 Z990 24),(R u24 Z990 24)⟩,⟨Z2022,Z6052,Z2022,Z2022⟩,⟨Z2734,Z7405,Z2734,Z2734⟩⟩,⟨⟨(R u22 Z267 22),(R Z4184 u78 78),(R u22 Z267 22),(R u22 Z267 22)⟩,⟨(R Z1276 u27 27),(R Z5167 u78 78),(R Z1276 u27 27),(R Z1276 u27 27)⟩,⟨Z2202,Z6526,Z2202,Z2202⟩,⟨(R u124 Z2986 124),Z7755,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R u65 Z446 65),Z4546,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1518,(R (R Z5590 u27 27) u91 91),Z1518,Z1518⟩,⟨(R u109 Z2321 109),Z6911,(R u109 Z2321 109),(R u109 Z2321 109)⟩,(R u128 Z3246 128)⟩,⟨⟨(R u45 Z634 45),Z4798,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1850,Z5716,Z1850,Z1850⟩,⟨(R u49 Z2523 49),(R Z7180 u16 16),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3496⟩⟩,⟨⟨⟨Z146,Z3849,Z146,Z146⟩,⟨Z1017,Z5049,Z1017,Z1017⟩,⟨Z2055,(R Z6234 u16 16),Z2055,Z2055⟩,⟨Z2795,Z7447,Z2795,Z2795⟩⟩,⟨⟨(R u87 Z329 87),Z4240,(R u87 Z329 87),(R u87 Z329 87)⟩,⟨Z1317,(R (R Z5251 u27 27) u91 91),Z1317,Z1317⟩,⟨(R u107 Z2226 107),Z6718,(R u107 Z2226 107),(R u107 Z2226 107)⟩,(R u128 (R u124 Z3089 124) 128)⟩,⟨⟨Z499,Z4586,Z499,Z499⟩,⟨Z1601,Z5652,Z1601,Z1601⟩,⟨(R u45 Z2337 45),Z6935,(R u45 Z2337 45),(R u45 Z2337 45)⟩,(R u128 (R u124 Z3308 124) 128)⟩,⟨⟨(R Z748 u16 16),Z4855,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1888,Z5763,Z1888,Z1888⟩,⟨(R u113 Z2555 113),Z7238,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3609⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3675,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z827 u78 78),(R Z4919 u78 78),(R Z827 u78 78),(R Z827 u78 78)⟩,⟨Z1967,Z5798,Z1967,Z1967⟩,⟨(R Z2652 u60 60),(R Z7307 u16 16),(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨Z181,(R (R Z4002 u27 27) u91 91),Z181,Z181⟩,⟨(R u22 Z1105 22),(R Z5122 u78 78),(R u22 Z1105 22),(R u22 Z1105 22)⟩,⟨Z2081,Z6310,Z2081,Z2081⟩,⟨(R u24 Z2856 24),Z7529,(R u24 Z2856 24),(R u24 Z2856 24)⟩⟩,⟨⟨(R u24 Z359 24),(R (R Z4472 u27 27) u91 91),(R u24 Z359 24),(R u24 Z359 24)⟩,⟨Z1424,Z5290,Z1424,Z1424⟩,⟨(R u43 Z2249 43),Z6800,(R u43 Z2249 43),(R u43 Z2249 43)⟩,(R u109 Z3151 109)⟩,⟨⟨(R u107 Z556 107),Z4716,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1742,(R (R Z5675 u27 27) u91 91),Z1742,Z1742⟩,⟨(R Z2457 u16 16),Z6999,(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3385⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3758,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z932 u86 86),Z4989,(R Z932 u86 86),(R Z932 u86 86)⟩,⟨Z1991,Z5992,Z1991,Z1991⟩,⟨(R u49 Z2682 49),(R Z7360 u16 16),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4124 u78 78),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u24 (R u22 Z1212 22) 24),(R Z5146 u78 78),(R u24 (R u22 Z1212 22) 24),(R u24 (R u22 Z1212 22) 24)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6422,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2953,Z7628,Z2953,Z2953⟩⟩,⟨⟨Z397,(R (R Z4505 u27 27) u91 91),Z397,Z397⟩,⟨(R Z1460 u91 91),Z5373,(R Z1460 u91 91),(R Z1460 u91 91)⟩,⟨(R u45 Z2309 45),Z6869,(R u45 Z2309 45),(R u45 Z2309 45)⟩,(R u94 Z3202 94)⟩,⟨⟨Z612,(R Z4767 u78 78),Z612,Z612⟩,⟨Z1784,(R (R Z5696 u27 27) u91 91),Z1784,Z1784⟩,⟨(R u113 Z2510 113),(R Z7066 u16 16),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3455⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3810,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u24 Z996 24),Z5013,(R u24 Z996 24),(R u24 Z996 24)⟩,⟨Z2041,Z6088,Z2041,Z2041⟩,⟨(R u22 Z2750 22),Z7413,(R u22 Z2750 22),(R u22 Z2750 22)⟩⟩,⟨⟨(R (R Z294 u78 78) u86 86),Z4204,(R (R Z294 u78 78) u86 86),(R (R Z294 u78 78) u86 86)⟩,⟨Z1287,(R Z5185 u78 78),Z1287,Z1287⟩,⟨Z2206,Z6552,Z2206,Z2206⟩,⟨Z2997,Z7764,Z2997,Z2997⟩⟩,⟨⟨Z466,Z4554,Z466,Z466⟩,⟨(R u94 Z1558 94),(R (R Z5596 u27 27) u91 91),(R u94 Z1558 94),(R u94 Z1558 94)⟩,⟨(R u109 Z2325 109),(R Z6917 u16 16),(R u109 Z2325 109),(R u109 Z2325 109)⟩,(R u128 Z3294 128)⟩,⟨⟨(R u109 Z663 109),Z4836,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1859,Z5736,Z1859,Z1859⟩,⟨(R u49 Z2527 49),Z7189,(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3506⟩⟩,⟨⟨⟨Z158,Z3868,Z158,Z158⟩,⟨Z1029,Z5056,Z1029,Z1029⟩,⟨Z2059,(R Z6244 u16 16),Z2059,Z2059⟩,⟨Z2819,Z7451,Z2819,Z2819⟩⟩,⟨⟨Z333,(R (R Z4268 u27 27) u91 91),Z333,Z333⟩,⟨Z1327,(R (R Z5256 u27 27) u91 91),Z1327,Z1327⟩,⟨(R u107 Z2230 107),Z6742,(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R u124 Z3102 124)⟩,⟨⟨(R Z506 u78 78),Z4616,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1614,(R (R Z5656 u27 27) u91 91),Z1614,Z1614⟩,⟨(R u109 Z2357 109),Z6944,(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3318⟩,⟨⟨Z772,Z4860,Z772,Z772⟩,⟨(R u45 Z1904 45),Z5768,(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨(R u49 Z2579 49),Z7255,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3635,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z808,Z4868,Z808,Z808⟩,⟨(R u109 Z1930 109),Z5774,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u113 Z2605 113),Z7287,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z164,Z3877,Z164,Z164⟩,⟨(R Z1040 u88 88),(R Z5068 u78 78),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z2064,(R Z6270 u16 16),Z2064,Z2064⟩,⟨Z2830,Z7475,Z2830,Z2830⟩⟩,⟨⟨Z341,Z4308,Z341,Z341⟩,⟨Z1342,Z5268,Z1342,Z1342⟩,⟨(R u107 Z2236 107),(R Z6766 u16 16),(R u107 Z2236 107),(R u107 Z2236 107)⟩,(R u45 Z3115 45)⟩,⟨⟨(R Z511 u78 78),Z4644,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R Z5662 u27 27) u91 91),(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,⟨(R Z2381 u78 78),Z6964,(R Z2381 u78 78),(R Z2381 u78 78)⟩,Z3323⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3688,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4939,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1976,Z5833,Z1976,Z1976⟩,⟨(R u124 Z2663 124),(R Z7325 u16 16),(R u124 Z2663 124),(R u124 Z2663 124)⟩⟩,⟨⟨Z187,(R (R Z4074 u27 27) u91 91),Z187,Z187⟩,⟨(R u87 Z1186 87),(R (R (R Z5128 u27 27) u78 78) u91 91),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z2088,Z6328,Z2088,Z2088⟩,⟨(R u128 Z2871 128),Z7584,(R u128 Z2871 128),(R u128 Z2871 128)⟩⟩,⟨⟨(R u24 Z369 24),(R (R Z4488 u27 27) u91 91),(R u24 Z369 24),(R u24 Z369 24)⟩,⟨(R (R Z1435 u27 27) u60 60),Z5346,(R (R Z1435 u27 27) u60 60),(R (R Z1435 u27 27) u60 60)⟩,⟨(R u107 Z2272 107),Z6814,(R u107 Z2272 107),(R u107 Z2272 107)⟩,(R (R Z3180 u30 30) u64 64)⟩,⟨⟨(R Z587 u16 16),(R (R Z4739 u27 27) u91 91),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1756,(R (R Z5682 u27 27) u91 91),Z1756,Z1756⟩,⟨(R u128 Z2477 128),Z7024,(R u128 Z2477 128),(R u128 Z2477 128)⟩,Z3418⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3763,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z958 u23 23) u27 27),(R (R Z4995 u27 27) u91 91),(R (R Z958 u23 23) u27 27),(R (R Z958 u23 23) u27 27)⟩,⟨Z1996,Z6032,Z1996,Z1996⟩,⟨(R u113 Z2714 113),(R Z7386 u16 16),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4152 u78 78),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u24 (R u22 Z1217 22) 24),(R Z5151 u78 78),(R u24 (R u22 Z1217 22) 24),(R u24 (R u22 Z1217 22) 24)⟩,⟨Z2175,Z6438,Z2175,Z2175⟩,⟨(R Z2970 u60 60),Z7714,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R Z404 u88 88),(R (R Z4512 u27 27) u91 91),(R Z404 u88 88),(R Z404 u88 88)⟩,⟨Z1492,Z5380,Z1492,Z1492⟩,⟨(R u109 Z2314 109),(R Z6885 u16 16),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3229⟩,⟨⟨Z617,Z4775,Z617,Z617⟩,⟨(R u107 Z1818 107),(R (R Z5703 u27 27) u91 91),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2515 113),Z7159,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3464⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3830,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u24 Z1002 24),Z5020,(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨Z2048,Z6156,Z2048,Z2048⟩,⟨Z2781,Z7434,Z2781,Z2781⟩⟩,⟨⟨(R (R Z299 u78 78) u86 86),Z4212,(R (R Z299 u78 78) u86 86),(R (R Z299 u78 78) u86 86)⟩,⟨(R Z1306 u91 91),Z5200,(R Z1306 u91 91),(R Z1306 u91 91)⟩,⟨(R u43 Z2217 43),Z6616,(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨(R u124 (R u107 Z3031 107) 124),Z7843,(R u124 (R u107 Z3031 107) 124),(R u124 (R u107 Z3031 107) 124)⟩⟩,⟨⟨Z478,Z4566,Z478,Z478⟩,⟨(R u94 (R (R Z1571 u78 78) u86 86) 94),Z5617,(R u94 (R (R Z1571 u78 78) u86 86) 94),(R u94 (R (R Z1571 u78 78) u86 86) 94)⟩,⟨(R u45 Z2330 45),(R Z6924 u16 16),(R u45 Z2330 45),(R u45 Z2330 45)⟩,(R u128 (R u124 Z3301 124) 128)⟩,⟨⟨(R (R Z694 u16 16) u30 30),(R (R Z4841 u27 27) u91 91),(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨Z1877,Z5752,Z1877,Z1877⟩,⟨(R u49 Z2532 49),Z7205,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3560⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3652,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z812,Z4887,Z812,Z812⟩,⟨Z1950,Z5779,Z1950,Z1950⟩,⟨(R u113 Z2617 113),(R Z7296 u16 16),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z172,Z3881,Z172,Z172⟩,⟨(R u87 Z1083 87),(R Z5078 u78 78),(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z2068,(R Z6280 u16 16),Z2068,Z2068⟩,⟨Z2840,Z7497,Z2840,Z2840⟩⟩,⟨⟨(R u87 Z345 87),(R (R Z4424 u27 27) u91 91),(R u87 Z345 87),(R u87 Z345 87)⟩,⟨(R u94 Z1346 94),Z5272,(R u94 Z1346 94),(R u94 Z1346 94)⟩,⟨(R u107 Z2240 107),Z6782,(R u107 Z2240 107),(R u107 Z2240 107)⟩,(R u109 Z3134 109)⟩,⟨⟨(R u43 Z521 43),Z4680,(R u43 Z521 43),(R u43 Z521 43)⟩,⟨(R u128 (R u94 Z1667 94) 128),(R (R Z5666 u27 27) u91 91),(R u128 (R u94 Z1667 94) 128),(R u128 (R u94 Z1667 94) 128)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6969,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3328⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3713,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4946,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1984,Z5862,Z1984,Z1984⟩,⟨Z2670,(R Z7330 u16 16),Z2670,Z2670⟩⟩,⟨⟨Z191,Z4088,Z191,Z191⟩,⟨(R u87 Z1191 87),(R (R (R Z5132 u27 27) u78 78) u91 91),(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨Z2093,Z6342,Z2093,Z2093⟩,⟨(R Z2889 u88 88),Z7595,(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨Z381,(R (R Z4492 u27 27) u91 91),Z381,Z381⟩,⟨Z1453,(R (R Z5357 u27 27) u91 91),Z1453,Z1453⟩,⟨(R u124 (R u107 Z2276 107) 124),Z6835,(R u124 (R u107 Z2276 107) 124),(R u124 (R u107 Z2276 107) 124)⟩,(R u128 (R u94 Z3188 94) 128)⟩,⟨⟨Z592,Z4747,Z592,Z592⟩,⟨Z1772,(R (R Z5687 u27 27) u91 91),Z1772,Z1772⟩,⟨(R u49 Z2490 49),Z7032,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3434⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3769,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u87 Z981 87),(R (R Z5000 u27 27) u91 91),(R u87 Z981 87),(R u87 Z981 87)⟩,⟨Z2018,Z6042,Z2018,Z2018⟩,⟨(R u113 Z2725 113),(R Z7393 u16 16),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u22 Z261 22),(R Z4168 u78 78),(R u22 Z261 22),(R u22 Z261 22)⟩,⟨(R u24 (R Z1226 u23 23) 24),(R Z5160 u78 78),(R u24 (R Z1226 u23 23) 24),(R u24 (R Z1226 u23 23) 24)⟩,⟨Z2195,Z6496,Z2195,Z2195⟩,⟨(R u124 Z2976 124),Z7727,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨(R u65 Z434 65),Z4536,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u94 Z1498 94),Z5408,(R u94 Z1498 94),(R u94 Z1498 94)⟩,⟨(R u109 Z2318 109),Z6904,(R u109 Z2318 109),(R u109 Z2318 109)⟩,(R Z3236 u64 64)⟩,⟨⟨(R u45 Z627 45),Z4790,(R u45 Z627 45),(R u45 Z627 45)⟩,⟨Z1833,Z5710,Z1833,Z1833⟩,⟨(R u113 Z2520 113),(R Z7175 u16 16),(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3489⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3845,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u24 Z1007 24),Z5034,(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨Z2052,Z6182,Z2052,Z2052⟩,⟨(R Z2785 u86 86),Z7440,(R Z2785 u86 86),(R Z2785 u86 86)⟩⟩,⟨⟨(R Z321 u23 23),Z4224,(R Z321 u23 23),(R Z321 u23 23)⟩,⟨Z1311,(R (R Z5248 u27 27) u91 91),Z1311,Z1311⟩,⟨(R u43 Z2223 43),Z6696,(R u43 Z2223 43),(R u43 Z2223 43)⟩,(R u128 (R u124 Z3079 124) 128)⟩,⟨⟨Z488,Z4576,Z488,Z488⟩,⟨Z1582,Z5641,Z1582,Z1582⟩,⟨(R u45 Z2334 45),(R Z6928 u16 16),(R u45 Z2334 45),(R u45 Z2334 45)⟩,(R u128 Z3305 128)⟩,⟨⟨Z724,(R (R Z4845 u27 27) u91 91),Z724,Z724⟩,⟨Z1885,Z5757,Z1885,Z1885⟩,⟨(R u113 Z2552 113),Z7222,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3591⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3658,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z824 u78 78),(R Z4908 u78 78),(R Z824 u78 78),(R Z824 u78 78)⟩,⟨Z1962,Z5789,Z1962,Z1962⟩,⟨(R Z2649 u60 60),(R Z7302 u16 16),(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨Z177,Z3886,Z177,Z177⟩,⟨(R u24 (R u22 Z1099 22) 24),(R Z5084 u78 78),(R u24 (R u22 Z1099 22) 24),(R u24 (R u22 Z1099 22) 24)⟩,⟨Z2078,Z6300,Z2078,Z2078⟩,⟨(R u24 Z2850 24),Z7525,(R u24 Z2850 24),(R u24 Z2850 24)⟩⟩,⟨⟨Z354,Z4466,Z354,Z354⟩,⟨Z1353,Z5278,Z1353,Z1353⟩,⟨(R u43 Z2244 43),Z6795,(R u43 Z2244 43),(R u43 Z2244 43)⟩,(R u109 Z3145 109)⟩,⟨⟨(R u107 Z545 107),Z4704,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z5671 u27 27) u91 91),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6988,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3357⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3739,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z929,Z4982,Z929,Z929⟩,⟨Z1988,(R Z5968 u16 16),Z1988,Z1988⟩,⟨(R u124 Z2674 124),(R Z7351 u16 16),(R u124 Z2674 124),(R u124 Z2674 124)⟩⟩,⟨⟨(R u1 Z195 1),Z4108,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R (R u87 Z1197 87) u88 88),(R (R (R Z5137 u27 27) u78 78) u91 91),(R (R u87 Z1197 87) u88 88),(R (R u87 Z1197 87) u88 88)⟩,⟨Z2100,Z6406,Z2100,Z2100⟩,⟨(R u113 Z2937 113),Z7619,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z390,(R (R Z4498 u27 27) u91 91),Z390,Z390⟩,⟨(R u124 Z1457 124),(R (R Z5362 u27 27) u91 91),(R u124 Z1457 124),(R u124 Z1457 124)⟩,⟨(R u45 Z2300 45),Z6844,(R u45 Z2300 45),(R u45 Z2300 45)⟩,(R u128 (R u94 Z3197 94) 128)⟩,⟨⟨Z605,(R Z4763 u78 78),Z605,Z605⟩,⟨Z1780,(R (R Z5692 u27 27) u91 91),Z1780,Z1780⟩,⟨(R u113 Z2507 113),(R Z7061 u16 16),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3451⟩⟩,⟨⟨⟨Z87,Z3794,Z87,Z87⟩,⟨Z991,Z5010,Z991,Z991⟩,⟨Z2028,Z6058,Z2028,Z2028⟩,⟨Z2745,Z7406,Z2745,Z2745⟩⟩,⟨⟨Z269,(R Z4188 u78 78),Z269,Z269⟩,⟨(R Z1278 u27 27),(R Z5170 u78 78),(R Z1278 u27 27),(R Z1278 u27 27)⟩,⟨Z2203,Z6528,Z2203,Z2203⟩,⟨(R u124 Z2987 124),Z7759,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨(R u65 Z449 65),Z4548,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u94 Z1546 94),(R (R Z5592 u27 27) u91 91),(R u94 Z1546 94),(R u94 Z1546 94)⟩,⟨(R u109 Z2322 109),Z6912,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3263⟩,⟨⟨(R u109 Z657 109),(R (R Z4826 u27 27) u91 91),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1853,Z5728,Z1853,Z1853⟩,⟨(R u49 Z2524 49),(R Z7184 u16 16),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3498⟩⟩,⟨⟨⟨Z150,Z3854,Z150,Z150⟩,⟨Z1018,Z5050,Z1018,Z1018⟩,⟨Z2056,(R Z6236 u16 16),Z2056,Z2056⟩,⟨Z2801,Z7448,Z2801,Z2801⟩⟩,⟨⟨Z330,Z4248,Z330,Z330⟩,⟨Z1321,(R (R Z5252 u27 27) u91 91),Z1321,Z1321⟩,⟨(R u107 Z2227 107),Z6720,(R u107 Z2227 107),(R u107 Z2227 107)⟩,(R u128 (R u124 Z3091 124) 128)⟩,⟨⟨Z500,Z4588,Z500,Z500⟩,⟨(R u87 Z1606 87),(R (R Z5653 u27 27) u91 91),(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R u45 Z2338 45),Z6936,(R u45 Z2338 45),(R u45 Z2338 45)⟩,(R u128 (R u124 Z3309 124) 128)⟩,⟨⟨(R Z749 u16 16),Z4857,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1889,Z5764,Z1889,Z1889⟩,⟨(R u113 Z2557 113),Z7244,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3677,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z829 u78 78),Z4921,(R Z829 u78 78),(R Z829 u78 78)⟩,⟨Z1968,Z5802,Z1968,Z1968⟩,⟨(R Z2653 u60 60),(R Z7310 u16 16),(R Z2653 u60 60),(R Z2653 u60 60)⟩⟩,⟨⟨Z182,(R (R Z4004 u27 27) u91 91),Z182,Z182⟩,⟨(R u24 (R u22 Z1107 22) 24),(R Z5123 u78 78),(R u24 (R u22 Z1107 22) 24),(R u24 (R u22 Z1107 22) 24)⟩,⟨Z2084,Z6312,Z2084,Z2084⟩,⟨(R u24 Z2859 24),Z7562,(R u24 Z2859 24),(R u24 Z2859 24)⟩⟩,⟨⟨Z360,(R (R Z4474 u27 27) u91 91),Z360,Z360⟩,⟨Z1425,Z5293,Z1425,Z1425⟩,⟨(R u43 Z2251 43),Z6801,(R u43 Z2251 43),(R u43 Z2251 43)⟩,Z3153⟩,⟨⟨(R Z559 u91 91),Z4718,(R Z559 u91 91),(R Z559 u91 91)⟩,⟨Z1743,(R (R Z5676 u27 27) u91 91),Z1743,Z1743⟩,⟨(R (R Z2458 u16 16) u64 64),Z7010,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3388⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3759,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z933,(R (R Z4991 u27 27) u91 91),Z933,Z933⟩,⟨Z1992,Z6000,Z1992,Z1992⟩,⟨(R u49 Z2700 49),(R Z7370 u16 16),(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨(R u65 Z227 65),(R (R (R Z4141 u27 27) u78 78) u91 91),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u24 (R u22 Z1213 22) 24),(R Z5147 u78 78),(R u24 (R u22 Z1213 22) 24),(R u24 (R u22 Z1213 22) 24)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6426,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2963,Z7693,Z2963,Z2963⟩⟩,⟨⟨(R Z400 u88 88),(R (R Z4506 u27 27) u91 91),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1466,Z5375,Z1466,Z1466⟩,⟨(R u45 Z2310 45),Z6870,(R u45 Z2310 45),(R u45 Z2310 45)⟩,(R u94 Z3203 94)⟩,⟨⟨Z613,Z4768,Z613,Z613⟩,⟨(R u43 Z1789 43),(R (R Z5697 u27 27) u91 91),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2511 113),Z7071,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3456⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3813,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z998,Z5014,Z998,Z998⟩,⟨Z2043,Z6094,Z2043,Z2043⟩,⟨(R u22 Z2754 22),Z7416,(R u22 Z2754 22),(R u22 Z2754 22)⟩⟩,⟨⟨(R Z295 u78 78),(R (R Z4205 u27 27) u91 91),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R Z1301 u91 91),(R Z5188 u78 78),(R Z1301 u91 91),(R Z1301 u91 91)⟩,⟨(R u43 Z2212 43),Z6554,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2999,Z7828,Z2999,Z2999⟩⟩,⟨⟨Z471,Z4556,Z471,Z471⟩,⟨(R u94 (R (R Z1566 u78 78) u86 86) 94),(R (R Z5597 u27 27) u91 91),(R u94 (R (R Z1566 u78 78) u86 86) 94),(R u94 (R (R Z1566 u78 78) u86 86) 94)⟩,⟨(R u109 Z2326 109),(R Z6918 u16 16),(R u109 Z2326 109),(R u109 Z2326 109)⟩,(R u128 (R u124 Z3295 124) 128)⟩,⟨⟨(R u109 Z664 109),Z4837,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1862,Z5742,Z1862,Z1862⟩,⟨(R u49 Z2528 49),Z7191,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3545⟩⟩,⟨⟨⟨Z159,Z3873,Z159,Z159⟩,⟨Z1030,(R Z5057 u78 78),Z1030,Z1030⟩,⟨Z2060,(R Z6252 u16 16),Z2060,Z2060⟩,⟨(R u87 Z2820 87),Z7468,(R u87 Z2820 87),(R u87 Z2820 87)⟩⟩,⟨⟨(R u87 Z334 87),Z4276,(R u87 Z334 87),(R u87 Z334 87)⟩,⟨(R u94 Z1334 94),(R (R Z5257 u27 27) u91 91),(R u94 Z1334 94),(R u94 Z1334 94)⟩,⟨(R u107 Z2232 107),(R Z6748 u16 16),(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z3105⟩,⟨⟨(R Z507 u78 78),Z4618,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u87 Z1618 87),(R (R Z5657 u27 27) u91 91),(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u109 Z2358 109),Z6946,(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3319⟩,⟨⟨Z773,Z4861,Z773,Z773⟩,⟨(R u45 Z1905 45),Z5769,(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨(R u49 Z2588 49),Z7274,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3637,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z809,Z4876,Z809,Z809⟩,⟨(R u109 Z1931 109),Z5775,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u113 Z2613 113),Z7288,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z165,Z3878,Z165,Z165⟩,⟨(R Z1041 u88 88),(R Z5071 u78 78),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z2065,(R Z6272 u16 16),Z2065,Z2065⟩,⟨(R u87 Z2831 87),Z7477,(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨(R u87 Z342 87),Z4310,(R u87 Z342 87),(R u87 Z342 87)⟩,⟨Z1343,Z5269,Z1343,Z1343⟩,⟨(R u107 Z2237 107),(R Z6769 u16 16),(R u107 Z2237 107),(R u107 Z2237 107)⟩,(R u45 Z3117 45)⟩,⟨⟨Z512,Z4648,Z512,Z512⟩,⟨(R u128 (R u94 Z1655 94) 128),(R (R Z5663 u27 27) u91 91),(R u128 (R u94 Z1655 94) 128),(R u128 (R u94 Z1655 94) 128)⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6965,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3325⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3708,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R Z4940 u27 27) u91 91),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1979,Z5837,Z1979,Z1979⟩,⟨(R u124 Z2665 124),(R Z7326 u16 16),(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨Z188,(R (R Z4076 u27 27) u91 91),Z188,Z188⟩,⟨(R u87 Z1187 87),(R (R (R Z5129 u27 27) u78 78) u91 91),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z2089,Z6332,Z2089,Z2089⟩,⟨(R u128 Z2877 128),Z7586,(R u128 Z2877 128),(R u128 Z2877 128)⟩⟩,⟨⟨(R u24 Z372 24),(R (R Z4489 u27 27) u91 91),(R u24 Z372 24),(R u24 Z372 24)⟩,⟨(R (R Z1437 u27 27) u60 60),(R (R Z5352 u27 27) u91 91),(R (R Z1437 u27 27) u60 60),(R (R Z1437 u27 27) u60 60)⟩,⟨(R u107 Z2273 107),Z6832,(R u107 Z2273 107),(R u107 Z2273 107)⟩,(R (R Z3181 u30 30) u64 64)⟩,⟨⟨(R Z588 u16 16),Z4741,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1768,(R (R Z5683 u27 27) u91 91),Z1768,Z1768⟩,⟨(R u128 Z2480 128),Z7027,(R u128 Z2480 128),(R u128 Z2480 128)⟩,Z3420⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3764,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z960 u27 27),(R (R Z4996 u27 27) u91 91),(R Z960 u27 27),(R Z960 u27 27)⟩,⟨Z2006,Z6034,Z2006,Z2006⟩,⟨(R u113 Z2718 113),(R Z7388 u16 16),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z244,(R Z4156 u78 78),Z244,Z244⟩,⟨(R u24 Z1218 24),(R Z5153 u78 78),(R u24 Z1218 24),(R u24 Z1218 24)⟩,⟨Z2176,Z6442,Z2176,Z2176⟩,⟨Z2971,Z7718,Z2971,Z2971⟩⟩,⟨⟨(R Z405 u88 88),Z4514,(R Z405 u88 88),(R Z405 u88 88)⟩,⟨(R u94 Z1493 94),Z5381,(R u94 Z1493 94),(R u94 Z1493 94)⟩,⟨(R u109 Z2315 109),Z6895,(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R Z3232 u64 64)⟩,⟨⟨Z618,Z4780,Z618,Z618⟩,⟨(R u107 Z1819 107),(R (R Z5704 u27 27) u91 91),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2516 113),Z7160,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3465⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3831,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1004,Z5025,Z1004,Z1004⟩,⟨Z2049,(R Z6170 u16 16),Z2049,Z2049⟩,⟨(R Z2782 u86 86),Z7436,(R Z2782 u86 86),(R Z2782 u86 86)⟩⟩,⟨⟨Z300,Z4214,Z300,Z300⟩,⟨Z1307,(R (R Z5235 u27 27) u91 91),Z1307,Z1307⟩,⟨(R u43 Z2218 43),Z6648,(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R u124 (R u107 Z3033 107) 124),Z7844,(R u124 (R u107 Z3033 107) 124),(R u124 (R u107 Z3033 107) 124)⟩⟩,⟨⟨Z479,Z4568,Z479,Z479⟩,⟨Z1572,Z5626,Z1572,Z1572⟩,⟨(R u45 Z2331 45),(R Z6925 u16 16),(R u45 Z2331 45),(R u45 Z2331 45)⟩,(R u128 (R u124 Z3302 124) 128)⟩,⟨⟨(R (R Z695 u16 16) u30 30),(R (R Z4842 u27 27) u91 91),(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨Z1879,Z5754,Z1879,Z1879⟩,⟨(R u113 Z2549 113),Z7211,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3561⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3653,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z820,Z4899,Z820,Z820⟩,⟨Z1953,Z5784,Z1953,Z1953⟩,⟨Z2628,(R Z7297 u16 16),Z2628,Z2628⟩⟩,⟨⟨Z173,Z3882,Z173,Z173⟩,⟨(R Z1093 u86 86),(R Z5080 u78 78),(R Z1093 u86 86),(R Z1093 u86 86)⟩,⟨Z2069,(R Z6288 u16 16),Z2069,Z2069⟩,⟨(R u24 Z2844 24),Z7512,(R u24 Z2844 24),(R u24 Z2844 24)⟩⟩,⟨⟨(R u87 Z346 87),Z4432,(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R u94 Z1350 94),Z5273,(R u94 Z1350 94),(R u94 Z1350 94)⟩,⟨(R u107 Z2241 107),Z6783,(R u107 Z2241 107),(R u107 Z2241 107)⟩,(R u109 Z3137 109)⟩,⟨⟨(R u43 Z525 43),Z4692,(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1678,(R (R Z5667 u27 27) u91 91),Z1678,Z1678⟩,⟨(R u109 (R u107 Z2409 107) 109),Z6982,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,Z3339⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3719,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z907,Z4948,Z907,Z907⟩,⟨Z1985,Z5868,Z1985,Z1985⟩,⟨(R u124 Z2671 124),(R Z7343 u16 16),(R u124 Z2671 124),(R u124 Z2671 124)⟩⟩,⟨⟨Z192,Z4092,Z192,Z192⟩,⟨(R u87 Z1192 87),(R (R (R Z5133 u27 27) u78 78) u91 91),(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨Z2094,Z6344,Z2094,Z2094⟩,⟨(R u49 Z2902 49),Z7612,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z383,(R (R Z4494 u27 27) u91 91),Z383,Z383⟩,⟨(R u124 Z1454 124),(R (R Z5358 u27 27) u91 91),(R u124 Z1454 124),(R u124 Z1454 124)⟩,⟨(R u107 Z2277 107),Z6836,(R u107 Z2277 107),(R u107 Z2277 107)⟩,(R u94 Z3191 94)⟩,⟨⟨Z593,(R Z4755 u78 78),Z593,Z593⟩,⟨Z1774,(R (R Z5688 u27 27) u91 91),Z1774,Z1774⟩,⟨(R u49 Z2496 49),(R Z7037 u16 16),(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3436⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3771,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z986 u91 91),(R (R Z5001 u27 27) u91 91),(R Z986 u91 91),(R Z986 u91 91)⟩,⟨Z2020,Z6044,Z2020,Z2020⟩,⟨(R u113 Z2726 113),Z7400,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z262,(R Z4172 u78 78),Z262,Z262⟩,⟨Z1254,(R Z5163 u78 78),Z1254,Z1254⟩,⟨Z2196,Z6518,Z2196,Z2196⟩,⟨(R u124 Z2983 124),Z7728,(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨(R u65 Z437 65),Z4538,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u94 Z1500 94),(R (R Z5587 u27 27) u91 91),(R u94 Z1500 94),(R u94 Z1500 94)⟩,⟨(R u109 Z2319 109),Z6906,(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3237⟩,⟨⟨(R u45 Z628 45),Z4791,(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1837,Z5713,Z1837,Z1837⟩,⟨(R u113 Z2521 113),(R Z7177 u16 16),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3493⟩⟩,⟨⟨⟨Z139,Z3847,Z139,Z139⟩,⟨(R u24 Z1008 24),Z5038,(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨Z2053,Z6218,Z2053,Z2053⟩,⟨(R Z2786 u86 86),Z7441,(R Z2786 u86 86),(R Z2786 u86 86)⟩⟩,⟨⟨(R Z323 u23 23),Z4232,(R Z323 u23 23),(R Z323 u23 23)⟩,⟨Z1315,(R (R Z5249 u27 27) u91 91),Z1315,Z1315⟩,⟨(R u43 Z2224 43),Z6713,(R u43 Z2224 43),(R u43 Z2224 43)⟩,(R u128 (R u124 Z3083 124) 128)⟩,⟨⟨Z489,Z4582,Z489,Z489⟩,⟨Z1588,Z5645,Z1588,Z1588⟩,⟨(R u45 Z2335 45),(R Z6930 u16 16),(R u45 Z2335 45),(R u45 Z2335 45)⟩,(R u128 Z3306 128)⟩,⟨⟨(R Z746 u16 16),(R (R Z4847 u27 27) u91 91),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1886,Z5760,Z1886,Z1886⟩,⟨(R u113 Z2553 113),Z7223,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3595⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3660,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z825 u78 78),(R (R (R Z4909 u27 27) u78 78) u91 91),(R Z825 u78 78),(R Z825 u78 78)⟩,⟨Z1964,Z5791,Z1964,Z1964⟩,⟨(R Z2650 u60 60),(R Z7303 u16 16),(R Z2650 u60 60),(R Z2650 u60 60)⟩⟩,⟨⟨Z178,(R (R Z3926 u27 27) u91 91),Z178,Z178⟩,⟨(R u22 Z1101 22),(R Z5086 u78 78),(R u22 Z1101 22),(R u22 Z1101 22)⟩,⟨Z2079,Z6306,Z2079,Z2079⟩,⟨Z2852,Z7526,Z2852,Z2852⟩⟩,⟨⟨(R u24 Z356 24),Z4468,(R u24 Z356 24),(R u24 Z356 24)⟩,⟨Z1357,Z5280,Z1357,Z1357⟩,⟨(R u43 Z2246 43),Z6796,(R u43 Z2246 43),(R u43 Z2246 43)⟩,(R u109 Z3147 109)⟩,⟨⟨(R u107 Z547 107),Z4708,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z5673 u27 27) u91 91),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨Z2435,Z6990,Z2435,Z2435⟩,Z3359⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3741,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z930 u86 86),Z4983,(R Z930 u86 86),(R Z930 u86 86)⟩,⟨Z1989,Z5972,Z1989,Z1989⟩,⟨Z2677,(R Z7356 u16 16),Z2677,Z2677⟩⟩,⟨⟨(R u65 Z221 65),Z4116,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R (R u87 Z1198 87) u88 88),(R Z5138 u78 78),(R (R u87 Z1198 87) u88 88),(R (R u87 Z1198 87) u88 88)⟩,⟨Z2101,Z6410,Z2101,Z2101⟩,⟨Z2942,Z7623,Z2942,Z2942⟩⟩,⟨⟨Z392,(R (R Z4499 u27 27) u91 91),Z392,Z392⟩,⟨(R u124 Z1458 124),Z5369,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u45 Z2301 45),Z6857,(R u45 Z2301 45),(R u45 Z2301 45)⟩,(R u128 (R u94 Z3199 94) 128)⟩,⟨⟨Z606,(R Z4764 u78 78),Z606,Z606⟩,⟨Z1781,(R (R Z5693 u27 27) u91 91),Z1781,Z1781⟩,⟨(R u113 Z2508 113),(R Z7062 u16 16),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3452⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3799,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u24 Z994 24),Z5011,(R u24 Z994 24),(R u24 Z994 24)⟩,⟨Z2034,Z6064,Z2034,Z2034⟩,⟨Z2748,Z7409,Z2748,Z2748⟩⟩,⟨⟨Z277,Z4190,Z277,Z277⟩,⟨Z1279,(R Z5176 u78 78),Z1279,Z1279⟩,⟨Z2204,Z6540,Z2204,Z2204⟩,⟨(R u124 Z2988 124),Z7760,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨Z455,Z4550,Z455,Z455⟩,⟨(R u94 Z1549 94),(R (R Z5593 u27 27) u91 91),(R u94 Z1549 94),(R u94 Z1549 94)⟩,⟨(R u109 Z2323 109),Z6913,(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R u128 (R u124 Z3291 124) 128)⟩,⟨⟨(R u109 Z659 109),Z4830,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1856,Z5730,Z1856,Z1856⟩,⟨(R u49 Z2525 49),(R Z7185 u16 16),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3500⟩⟩,⟨⟨⟨Z152,Z3861,Z152,Z152⟩,⟨Z1019,Z5052,Z1019,Z1019⟩,⟨Z2057,(R Z6240 u16 16),Z2057,Z2057⟩,⟨Z2804,Z7449,Z2804,Z2804⟩⟩,⟨⟨Z331,Z4252,Z331,Z331⟩,⟨Z1322,(R (R Z5253 u27 27) u91 91),Z1322,Z1322⟩,⟨(R u107 Z2228 107),Z6725,(R u107 Z2228 107),(R u107 Z2228 107)⟩,(R u128 (R u124 Z3095 124) 128)⟩,⟨⟨Z501,Z4592,Z501,Z501⟩,⟨(R u87 Z1612 87),(R (R Z5654 u27 27) u91 91),(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u45 Z2339 45),Z6940,(R u45 Z2339 45),(R u45 Z2339 45)⟩,(R u128 Z3314 128)⟩,⟨⟨Z751,Z4858,Z751,Z751⟩,⟨Z1890,Z5766,Z1890,Z1890⟩,⟨(R u113 Z2558 113),Z7246,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3614⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3680,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R (R Z4925 u27 27) u91 91),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1972,Z5818,Z1972,Z1972⟩,⟨(R Z2654 u60 60),(R Z7316 u16 16),(R Z2654 u60 60),(R Z2654 u60 60)⟩⟩,⟨⟨Z184,Z4010,Z184,Z184⟩,⟨(R u24 (R u22 Z1108 22) 24),(R Z5125 u78 78),(R u24 (R u22 Z1108 22) 24),(R u24 (R u22 Z1108 22) 24)⟩,⟨Z2085,Z6320,Z2085,Z2085⟩,⟨(R Z2861 u64 64),Z7578,(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R u24 Z363 24),(R (R Z4476 u27 27) u91 91),(R u24 Z363 24),(R u24 Z363 24)⟩,⟨Z1427,Z5299,Z1427,Z1427⟩,⟨(R u107 Z2269 107),Z6804,(R u107 Z2269 107),(R u107 Z2269 107)⟩,Z3158⟩,⟨⟨Z565,Z4720,Z565,Z565⟩,⟨Z1746,(R (R Z5678 u27 27) u91 91),Z1746,Z1746⟩,⟨(R (R Z2459 u16 16) u64 64),Z7016,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3399⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3760,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z934 u86 86),(R (R Z4992 u27 27) u91 91),(R Z934 u86 86),(R Z934 u86 86)⟩,⟨Z1993,Z6006,Z1993,Z1993⟩,⟨(R u113 Z2708 113),(R Z7371 u16 16),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u65 Z231 65),(R (R (R Z4142 u27 27) u78 78) u91 91),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u24 (R u22 Z1214 22) 24),(R Z5148 u78 78),(R u24 (R u22 Z1214 22) 24),(R u24 (R u22 Z1214 22) 24)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6430,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2964,Z7695,Z2964,Z2964⟩⟩,⟨⟨Z401,(R (R Z4507 u27 27) u91 91),Z401,Z401⟩,⟨Z1477,Z5376,Z1477,Z1477⟩,⟨(R u45 Z2311 45),Z6871,(R u45 Z2311 45),(R u45 Z2311 45)⟩,(R u94 Z3204 94)⟩,⟨⟨Z614,Z4771,Z614,Z614⟩,⟨(R u43 Z1801 43),(R (R Z5698 u27 27) u91 91),(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u113 Z2512 113),Z7123,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3458⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3823,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z999,Z5015,Z999,Z999⟩,⟨Z2044,Z6112,Z2044,Z2044⟩,⟨Z2755,Z7417,Z2755,Z2755⟩⟩,⟨⟨(R Z296 u86 86),(R (R Z4206 u27 27) u91 91),(R Z296 u86 86),(R Z296 u86 86)⟩,⟨(R Z1302 u91 91),(R Z5192 u78 78),(R Z1302 u91 91),(R Z1302 u91 91)⟩,⟨(R u43 Z2213 43),Z6556,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u43 Z3011 43),Z7833,(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨Z472,Z4558,Z472,Z472⟩,⟨(R u94 (R Z1568 u78 78) 94),Z5612,(R u94 (R Z1568 u78 78) 94),(R u94 (R Z1568 u78 78) 94)⟩,⟨(R u109 Z2327 109),(R Z6919 u16 16),(R u109 Z2327 109),(R u109 Z2327 109)⟩,(R u128 (R u124 Z3296 124) 128)⟩,⟨⟨(R Z665 u78 78),(R (R Z4838 u27 27) u91 91),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1866,Z5745,Z1866,Z1866⟩,⟨(R u49 Z2529 49),Z7192,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3550⟩⟩,⟨⟨⟨Z160,Z3874,Z160,Z160⟩,⟨Z1031,(R (R (R Z5061 u27 27) u78 78) u91 91),Z1031,Z1031⟩,⟨Z2061,(R Z6256 u16 16),Z2061,Z2061⟩,⟨(R u87 Z2822 87),Z7469,(R u87 Z2822 87),(R u87 Z2822 87)⟩⟩,⟨⟨Z335,Z4294,Z335,Z335⟩,⟨(R u94 Z1338 94),Z5258,(R u94 Z1338 94),(R u94 Z1338 94)⟩,⟨(R u107 Z2233 107),Z6750,(R u107 Z2233 107),(R u107 Z2233 107)⟩,(R u45 Z3108 45)⟩,⟨⟨(R Z508 u78 78),Z4620,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R Z1621 u91 91),(R (R Z5658 u27 27) u91 91),(R Z1621 u91 91),(R Z1621 u91 91)⟩,⟨(R u109 Z2360 109),Z6955,(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3320⟩,⟨⟨Z774,Z4863,Z774,Z774⟩,⟨(R u109 Z1918 109),Z5770,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u113 Z2602 113),Z7279,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3639,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z810,Z4878,Z810,Z810⟩,⟨Z1939,Z5777,Z1939,Z1939⟩,⟨(R u113 Z2614 113),(R Z7293 u16 16),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z166,Z3879,Z166,Z166⟩,⟨Z1042,(R Z5072 u78 78),Z1042,Z1042⟩,⟨Z2066,(R Z6276 u16 16),Z2066,Z2066⟩,⟨(R u87 Z2833 87),Z7484,(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨(R u87 Z343 87),Z4312,(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R u94 Z1344 94),Z5270,(R u94 Z1344 94),(R u94 Z1344 94)⟩,⟨(R u107 Z2238 107),(R Z6775 u16 16),(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R u45 Z3119 45)⟩,⟨⟨(R u43 Z516 43),Z4676,(R u43 Z516 43),(R u43 Z516 43)⟩,⟨(R u94 Z1663 94),(R (R Z5664 u27 27) u91 91),(R u94 Z1663 94),(R u94 Z1663 94)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6966,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3326⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3710,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4942,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1982,Z5856,Z1982,Z1982⟩,⟨(R u124 Z2668 124),(R Z7327 u16 16),(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨Z189,Z4082,Z189,Z189⟩,⟨(R u87 Z1188 87),(R (R (R Z5130 u27 27) u78 78) u91 91),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z2090,Z6334,Z2090,Z2090⟩,⟨(R u128 Z2880 128),Z7592,(R u128 Z2880 128),(R u128 Z2880 128)⟩⟩,⟨⟨(R Z375 u16 16),(R (R Z4490 u27 27) u91 91),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1451,(R (R Z5353 u27 27) u91 91),Z1451,Z1451⟩,⟨(R u124 (R u107 Z2274 107) 124),Z6833,(R u124 (R u107 Z2274 107) 124),(R u124 (R u107 Z2274 107) 124)⟩,(R (R Z3182 u30 30) u64 64)⟩,⟨⟨(R Z590 u16 16),Z4743,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1769,(R (R Z5685 u27 27) u91 91),Z1769,Z1769⟩,⟨(R u128 Z2481 128),Z7028,(R u128 Z2481 128),(R u128 Z2481 128)⟩,Z3432⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3765,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u87 Z968 87),(R (R Z4997 u27 27) u91 91),(R u87 Z968 87),(R u87 Z968 87)⟩,⟨Z2015,Z6036,Z2015,Z2015⟩,⟨(R u113 Z2719 113),(R Z7389 u16 16),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z247,(R Z4158 u78 78),Z247,Z247⟩,⟨(R u24 Z1219 24),(R Z5155 u78 78),(R u24 Z1219 24),(R u24 Z1219 24)⟩,⟨Z2177,Z6444,Z2177,Z2177⟩,⟨(R u124 Z2973 124),Z7723,(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨(R u1 Z408 1),Z4516,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u94 Z1494 94),Z5384,(R u94 Z1494 94),(R u94 Z1494 94)⟩,⟨(R u109 Z2316 109),(R Z6901 u16 16),(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R Z3234 u64 64)⟩,⟨⟨(R u45 Z622 45),(R (R Z4787 u27 27) u91 91),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R u107 Z1827 107),(R (R Z5707 u27 27) u91 91),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2517 113),Z7168,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3467⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3842,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1005,Z5028,Z1005,Z1005⟩,⟨Z2050,(R Z6172 u16 16),Z2050,Z2050⟩,⟨(R Z2783 u86 86),Z7437,(R Z2783 u86 86),(R Z2783 u86 86)⟩⟩,⟨⟨Z309,Z4216,Z309,Z309⟩,⟨Z1309,Z5236,Z1309,Z1309⟩,⟨(R u43 Z2221 43),Z6660,(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨(R u107 Z3037 107),Z7849,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨Z483,Z4572,Z483,Z483⟩,⟨Z1575,Z5630,Z1575,Z1575⟩,⟨(R u45 Z2332 45),(R Z6926 u16 16),(R u45 Z2332 45),(R u45 Z2332 45)⟩,(R u128 (R u124 Z3303 124) 128)⟩,⟨⟨(R Z696 u30 30),(R (R Z4843 u27 27) u91 91),(R Z696 u30 30),(R Z696 u30 30)⟩,⟨Z1880,Z5755,Z1880,Z1880⟩,⟨(R u113 Z2550 113),Z7216,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3581⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3654,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z821,Z4903,Z821,Z821⟩,⟨Z1955,Z5785,Z1955,Z1955⟩,⟨Z2638,(R Z7299 u16 16),Z2638,Z2638⟩⟩,⟨⟨Z174,Z3884,Z174,Z174⟩,⟨(R u24 (R u22 Z1096 22) 24),(R Z5082 u78 78),(R u24 (R u22 Z1096 22) 24),(R u24 (R u22 Z1096 22) 24)⟩,⟨Z2076,Z6296,Z2076,Z2076⟩,⟨Z2846,Z7518,Z2846,Z2846⟩⟩,⟨⟨Z348,Z4452,Z348,Z348⟩,⟨(R u94 Z1351 94),Z5275,(R u94 Z1351 94),(R u94 Z1351 94)⟩,⟨Z2242,Z6787,Z2242,Z2242⟩,(R u109 Z3141 109)⟩,⟨⟨(R u43 Z530 43),Z4701,(R u43 Z530 43),(R u43 Z530 43)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z5668 u27 27) u91 91),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6985,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3351⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3733,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z923,Z4951,Z923,Z923⟩,⟨Z1986,Z5871,Z1986,Z1986⟩,⟨(R u124 Z2672 124),(R Z7345 u16 16),(R u124 Z2672 124),(R u124 Z2672 124)⟩⟩,⟨⟨Z193,Z4100,Z193,Z193⟩,⟨(R (R u87 Z1195 87) u88 88),(R (R (R Z5134 u27 27) u78 78) u91 91),(R (R u87 Z1195 87) u88 88),(R (R u87 Z1195 87) u88 88)⟩,⟨Z2096,Z6350,Z2096,Z2096⟩,⟨(R u113 Z2924 113),Z7613,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z384,(R (R Z4496 u27 27) u91 91),Z384,Z384⟩,⟨(R u124 Z1455 124),(R (R Z5359 u27 27) u91 91),(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u124 (R u107 Z2278 107) 124),Z6842,(R u124 (R u107 Z2278 107) 124),(R u124 (R u107 Z2278 107) 124)⟩,(R u94 Z3193 94)⟩,⟨⟨Z602,(R (R (R Z4756 u27 27) u78 78) u91 91),Z602,Z602⟩,⟨Z1775,(R (R Z5689 u27 27) u91 91),Z1775,Z1775⟩,⟨(R u49 Z2505 49),Z7049,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3437⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3773,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z989,Z5002,Z989,Z989⟩,⟨Z2021,Z6050,Z2021,Z2021⟩,⟨Z2731,Z7401,Z2731,Z2731⟩⟩,⟨⟨(R u22 Z263 22),(R Z4176 u78 78),(R u22 Z263 22),(R u22 Z263 22)⟩,⟨(R Z1275 u27 27),(R Z5165 u78 78),(R Z1275 u27 27),(R Z1275 u27 27)⟩,⟨Z2199,Z6520,Z2199,Z2199⟩,⟨(R u124 Z2984 124),Z7750,(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩,⟨⟨(R u65 Z440 65),Z4540,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u94 Z1501 94),(R (R Z5588 u27 27) u91 91),(R u94 Z1501 94),(R u94 Z1501 94)⟩,⟨(R u109 Z2320 109),Z6907,(R u109 Z2320 109),(R u109 Z2320 109)⟩,(R u128 Z3242 128)⟩,⟨⟨(R u45 Z631 45),Z4795,(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1849,Z5715,Z1849,Z1849⟩,⟨Z2522,(R Z7178 u16 16),Z2522,Z2522⟩,Z3495⟩⟩,⟨⟨⟨Z141,Z3848,Z141,Z141⟩,⟨Z1009,Z5041,Z1009,Z1009⟩,⟨Z2054,Z6220,Z2054,Z2054⟩,⟨Z2787,Z7442,Z2787,Z2787⟩⟩,⟨⟨Z328,Z4236,Z328,Z328⟩,⟨Z1316,(R (R Z5250 u27 27) u91 91),Z1316,Z1316⟩,⟨(R u43 Z2225 43),(R Z6715 u16 16),(R u43 Z2225 43),(R u43 Z2225 43)⟩,(R u128 (R u124 Z3085 124) 128)⟩,⟨⟨Z495,Z4584,Z495,Z495⟩,⟨(R (R Z1593 u23 23) u27 27),Z5649,(R (R Z1593 u23 23) u27 27),(R (R Z1593 u23 23) u27 27)⟩,⟨(R u45 Z2336 45),Z6933,(R u45 Z2336 45),(R u45 Z2336 45)⟩,(R u128 (R u124 Z3307 124) 128)⟩,⟨⟨(R Z747 u16 16),(R (R Z4848 u27 27) u91 91),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1887,Z5761,Z1887,Z1887⟩,⟨(R u113 Z2554 113),Z7225,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3606⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3672,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z826 u78 78),(R Z4911 u78 78),(R Z826 u78 78),(R Z826 u78 78)⟩,⟨Z1965,Z5797,Z1965,Z1965⟩,⟨Z2651,(R Z7305 u16 16),Z2651,Z2651⟩⟩,⟨⟨Z179,Z3976,Z179,Z179⟩,⟨(R u22 Z1102 22),(R (R (R Z5115 u27 27) u78 78) u91 91),(R u22 Z1102 22),(R u22 Z1102 22)⟩,⟨Z2080,Z6308,Z2080,Z2080⟩,⟨(R u24 Z2853 24),Z7527,(R u24 Z2853 24),(R u24 Z2853 24)⟩⟩,⟨⟨Z357,(R (R Z4470 u27 27) u91 91),Z357,Z357⟩,⟨Z1413,Z5281,Z1413,Z1413⟩,⟨(R u43 Z2247 43),Z6799,(R u43 Z2247 43),(R u43 Z2247 43)⟩,(R u109 Z3150 109)⟩,⟨⟨(R u107 Z551 107),Z4714,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1731,(R (R Z5674 u27 27) u91 91),Z1731,Z1731⟩,⟨(R Z2456 u64 64),Z6997,(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3373⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3756,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z931 u86 86),Z4986,(R Z931 u86 86),(R Z931 u86 86)⟩,⟨Z1990,Z5978,Z1990,Z1990⟩,⟨Z2681,(R Z7358 u16 16),Z2681,Z2681⟩⟩,⟨⟨(R u65 Z225 65),Z4120,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R (R u87 Z1199 87) u88 88),(R Z5144 u78 78),(R (R u87 Z1199 87) u88 88),(R (R u87 Z1199 87) u88 88)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6420,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2946,Z7625,Z2946,Z2946⟩⟩,⟨⟨Z394,(R (R Z4500 u27 27) u91 91),Z394,Z394⟩,⟨(R u124 Z1459 124),Z5372,(R u124 Z1459 124),(R u124 Z1459 124)⟩,⟨(R u45 Z2308 45),Z6863,(R u45 Z2308 45),(R u45 Z2308 45)⟩,(R u128 (R u94 Z3200 94) 128)⟩,⟨⟨Z608,(R Z4766 u78 78),Z608,Z608⟩,⟨Z1782,(R (R Z5694 u27 27) u91 91),Z1782,Z1782⟩,⟨(R u113 Z2509 113),(R Z7064 u16 16),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3454⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3800,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u24 Z995 24),Z5012,(R u24 Z995 24),(R u24 Z995 24)⟩,⟨Z2038,Z6072,Z2038,Z2038⟩,⟨(R u22 Z2749 22),Z7412,(R u22 Z2749 22),(R u22 Z2749 22)⟩⟩,⟨⟨Z286,Z4192,Z286,Z286⟩,⟨Z1286,(R Z5183 u78 78),Z1286,Z1286⟩,⟨Z2205,Z6548,Z2205,Z2205⟩,⟨Z2991,Z7763,Z2991,Z2991⟩⟩,⟨⟨Z459,Z4552,Z459,Z459⟩,⟨(R u94 Z1552 94),(R (R Z5594 u27 27) u91 91),(R u94 Z1552 94),(R u94 Z1552 94)⟩,⟨(R u109 Z2324 109),Z6915,(R u109 Z2324 109),(R u109 Z2324 109)⟩,(R u128 Z3292 128)⟩,⟨⟨(R u109 Z660 109),Z4833,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1858,Z5731,Z1858,Z1858⟩,⟨(R u49 Z2526 49),(R Z7186 u16 16),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3505⟩⟩,⟨⟨⟨Z156,Z3866,Z156,Z156⟩,⟨Z1025,Z5053,Z1025,Z1025⟩,⟨Z2058,(R Z6242 u16 16),Z2058,Z2058⟩,⟨(R u87 Z2817 87),Z7450,(R u87 Z2817 87),(R u87 Z2817 87)⟩⟩,⟨⟨(R u87 Z332 87),(R (R Z4266 u27 27) u91 91),(R u87 Z332 87),(R u87 Z332 87)⟩,⟨Z1323,(R (R Z5254 u27 27) u91 91),Z1323,Z1323⟩,⟨(R u107 Z2229 107),Z6727,(R u107 Z2229 107),(R u107 Z2229 107)⟩,(R u128 (R u124 Z3096 124) 128)⟩,⟨⟨Z505,Z4596,Z505,Z505⟩,⟨(R u87 Z1613 87),(R (R Z5655 u27 27) u91 91),(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨(R u109 Z2356 109),Z6942,(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3317⟩,⟨⟨Z761,Z4859,Z761,Z761⟩,⟨(R u45 Z1892 45),Z5767,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u49 Z2576 49),Z7253,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3615⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3682,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4927,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1973,Z5819,Z1973,Z1973⟩,⟨(R u124 Z2659 124),(R Z7321 u16 16),(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨Z185,Z4048,Z185,Z185⟩,⟨(R u24 (R u22 Z1111 22) 24),(R Z5126 u78 78),(R u24 (R u22 Z1111 22) 24),(R u24 (R u22 Z1111 22) 24)⟩,⟨Z2086,Z6322,Z2086,Z2086⟩,⟨Z2867,Z7581,Z2867,Z2867⟩⟩,⟨⟨(R u24 Z365 24),(R (R Z4480 u27 27) u91 91),(R u24 Z365 24),(R u24 Z365 24)⟩,⟨Z1430,Z5301,Z1430,Z1430⟩,⟨(R u107 Z2270 107),Z6807,(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z3163⟩,⟨⟨Z579,Z4732,Z579,Z579⟩,⟨Z1754,(R (R Z5679 u27 27) u91 91),Z1754,Z1754⟩,⟨(R (R Z2460 u16 16) u64 64),Z7018,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3412⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3761,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z936,(R (R Z4993 u27 27) u91 91),Z936,Z936⟩,⟨Z1994,Z6008,Z1994,Z1994⟩,⟨(R u113 Z2712 113),(R Z7379 u16 16),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u65 Z232 65),(R (R (R Z4144 u27 27) u78 78) u91 91),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u24 (R u22 Z1215 22) 24),(R Z5149 u78 78),(R u24 (R u22 Z1215 22) 24),(R u24 (R u22 Z1215 22) 24)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6434,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2965,Z7712,Z2965,Z2965⟩⟩,⟨⟨(R Z402 u88 88),(R (R Z4508 u27 27) u91 91),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R Z1489 u30 30),Z5377,(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u45 Z2312 45),Z6872,(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3211⟩,⟨⟨Z615,(R (R Z4772 u27 27) u91 91),Z615,Z615⟩,⟨(R u43 Z1802 43),(R (R Z5700 u27 27) u91 91),(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u113 Z2513 113),Z7124,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3460⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3826,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u24 Z1000 24),Z5017,(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨Z2046,Z6118,Z2046,Z2046⟩,⟨Z2772,Z7419,Z2772,Z2772⟩⟩,⟨⟨(R (R Z297 u78 78) u86 86),(R (R Z4207 u27 27) u91 91),(R (R Z297 u78 78) u86 86),(R (R Z297 u78 78) u86 86)⟩,⟨(R Z1304 u91 91),(R (R Z5196 u27 27) u91 91),(R Z1304 u91 91),(R Z1304 u91 91)⟩,⟨(R u43 Z2214 43),Z6562,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u43 Z3016 43),Z7834,(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨Z475,Z4560,Z475,Z475⟩,⟨(R u94 (R (R Z1569 u78 78) u86 86) 94),Z5613,(R u94 (R (R Z1569 u78 78) u86 86) 94),(R u94 (R (R Z1569 u78 78) u86 86) 94)⟩,⟨(R u109 Z2328 109),(R Z6921 u16 16),(R u109 Z2328 109),(R u109 Z2328 109)⟩,(R u128 (R u124 Z3297 124) 128)⟩,⟨⟨(R (R Z692 u16 16) u30 30),(R (R Z4839 u27 27) u91 91),(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨Z1869,Z5748,Z1869,Z1869⟩,⟨(R u49 Z2530 49),Z7198,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3553⟩⟩,⟨⟨⟨Z161,Z3875,Z161,Z161⟩,⟨(R Z1036 u88 88),(R Z5063 u78 78),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z2062,(R Z6262 u16 16),Z2062,Z2062⟩,⟨(R u87 Z2823 87),Z7470,(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩,⟨⟨(R u87 Z336 87),Z4296,(R u87 Z336 87),(R u87 Z336 87)⟩,⟨(R u94 Z1339 94),Z5266,(R u94 Z1339 94),(R u94 Z1339 94)⟩,⟨(R u107 Z2234 107),Z6758,(R u107 Z2234 107),(R u107 Z2234 107)⟩,(R u45 Z3111 45)⟩,⟨⟨Z509,Z4624,Z509,Z509⟩,⟨Z1625,(R (R Z5659 u27 27) u91 91),Z1625,Z1625⟩,⟨(R u109 Z2361 109),Z6960,(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3321⟩,⟨⟨Z775,Z4864,Z775,Z775⟩,⟨(R u109 Z1924 109),Z5772,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u113 Z2603 113),Z7283,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3632⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27949 ok27949)
