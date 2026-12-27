import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H3_R1_H4_R1_H1_R1_H3_R1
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
private def s25186 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 918841539252813888) (lf 90119) (lf 90119)) (node (lf 12416606373) (lf 954863184077553718) (lf 12416606373) (lf 12416606373)) (node (lf 974871) (lf 1153051256106614792) (lf 974871) (lf 974871)) (lf 1144050111280365750)) (node (node (lf 2080497675) (lf 86868935114782) (lf 2080497675) (lf 2080497675)) (node (lf 69823350956063) (lf 109959216758856) (lf 69823350956063) (lf 69823350956063)) (node (lf 14832804045) (lf 936853181466918932) (lf 14832804045) (lf 14832804045)) (lf 3252619)) (node (node (lf 14832607393) (lf 113261241024552) (lf 14832607393) (lf 14832607393)) (node (lf 13490512007) (lf 1004393985898496014) (lf 13490512007) (lf 13490512007)) (node (lf 15906676901) (lf 7010609516003201613862) (lf 15906676901) (lf 15906676901)) (lf 3260741)) (node (node (lf 57728185999397) (lf 900825490133680192) (lf 57728185999397) (lf 57728185999397)) (node (lf 100948774286038799349235726) (lf 792708304429285384) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1067481769849749676) (lf 1153035866164822072) (lf 1067481769849749676) (lf 1067481769849749676)) (lf 3187075))) (node (node (node (lf 1597587) (lf 1008916274136809539) (lf 1597587) (lf 1597587)) (node (lf 93696104730989123407855638) (lf 900825486107148352) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9076798002143725928598) (lf 936839987327189004) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 17114816755)) (node (node (lf 5435924489) (lf 7379517371482252951582) (lf 5435924489) (lf 5435924489)) (node (lf 35738356260921) (lf 9298167931624653324364) (lf 35738356260921) (lf 35738356260921)) (node (lf 12986944728738600517712) (lf 936853186835775550) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3227925)) (node (node (lf 8191210140077751713934) (lf 1144014369366392872) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 114912455598217) (lf 140752454975524) (lf 114912455598217) (lf 114912455598217)) (node (lf 15503777959) (lf 1153019372550635562) (lf 15503777959) (lf 15503777959)) (lf 3375445)) (node (node (lf 103915728511141) (lf 954875282731991116) (lf 103915728511141) (lf 103915728511141)) (node (lf 62127843434573) (lf 6272640657369000624136) (lf 62127843434573) (lf 62127843434573)) (node (lf 62129856946281) (lf 9003056046445689634876) (lf 62129856946281) (lf 62129856946281)) (lf 819744752982736926))) (node (node (node (lf 1006706695) (lf 1144026468625399884) (lf 1006706695) (lf 1006706695)) (node (lf 66524816023593) (lf 8265096213702441074752) (lf 66524816023593) (lf 66524816023593)) (node (lf 1007709) (lf 1071971067906097164) (lf 1007709) (lf 1007709)) (lf 9445872513899808129212)) (node (node (lf 1237015) (lf 9371810767442782191646) (lf 1237015) (lf 1237015)) (node (lf 9445602264933595545776) (lf 9371954912317672259668) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1925349) (lf 1153012775078117412) (lf 1925349) (lf 1925349)) (lf 3211559)) (node (node (lf 1466531) (lf 927853678659469352) (lf 1466531) (lf 1466531)) (node (lf 99740291179273090748661770) (lf 1071979318672736304) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 128108541542600) (lf 1153019372953288752) (lf 128108541542600) (lf 128108541542600)) (lf 3162467)) (node (node (lf 12819243151) (lf 123156846018656) (lf 12819243151) (lf 12819243151)) (node (lf 7583965257) (lf 7674638242969750470664) (lf 7583965257) (lf 7583965257)) (node (lf 16577896691) (lf 1153035866970128452) (lf 16577896691) (lf 16577896691)) (lf 107215269134376))) (node (node (node (lf 13490004103) (lf 1135030264486920288) (lf 13490004103) (lf 13490004103)) (node (lf 1548349) (lf 918844282663174216) (lf 1548349) (lf 1548349)) (node (lf 1728667) (lf 1153024868229808142) (lf 1728667) (lf 1728667)) (lf 9445881518900173848766)) (node (node (lf 14563942537) (lf 9298086841542593069086) (lf 14563942537) (lf 14563942537)) (node (lf 125907840344261) (lf 950356287525617672) (lf 125907840344261) (lf 125907840344261)) (node (lf 7315726437) (lf 7674701308757696561188) (lf 7315726437) (lf 7315726437)) (lf 3506487)) (node (node (lf 15503515783) (lf 1144037459110920232) (lf 15503515783) (lf 15503515783)) (node (lf 100344237589254090412032012) (lf 639585914816921608) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1941613) (lf 8781695110963702595632) (lf 1941613) (lf 1941613)) (lf 3375473)) (node (node (lf 1071961176731336846) (lf 9298023804341949300790) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 64327672045589) (lf 7674692286165279014920) (lf 64327672045589) (lf 64327672045589)) (lf 16980549861) (lf 105564660326464)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1008913531800387648) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12685090981) (lf 1008906379606097974) (lf 12685090981) (lf 12685090981)) (node (lf 1777863) (lf 792711602964119564) (lf 1777863) (lf 1777863)) (lf 13872496543863466033208)) (node (node (lf 13892706443) (lf 819749700785061918) (lf 13892706443) (lf 13892706443)) (node (lf 69823216672799) (lf 1144024264971583560) (lf 69823216672799) (lf 69823216672799)) (node (lf 1810637) (lf 855774099891798052) (lf 1810637) (lf 1810637)) (lf 3416479)) (node (node (lf 120958896832666) (lf 11543707688) (lf 120958896832666) (lf 120958896832666)) (node (lf 57729796874311) (lf 122608297689108) (lf 57729796874311) (lf 57729796874311)) (node (lf 1892455) (lf 8560145025396877279270) (lf 1892455) (lf 1892455)) (lf 3424585)) (node (node (lf 57727649128457) (lf 1008911881190768704) (lf 57727649128457) (lf 57727649128457)) (node (lf 131405666967755) (lf 828750301493657608) (lf 131405666967755) (lf 131405666967755)) (node (lf 69826572574799) (lf 8560145037491505184828) (lf 69826572574799) (lf 69826572574799)) (lf 3416479))) (node (node (node (lf 2483101701) (lf 109964249989192) (lf 2483101701) (lf 2483101701)) (node (lf 101717107957911) (lf 7822338327135587500096) (lf 101717107957911) (lf 101717107957911)) (node (lf 8120901717) (lf 855780690384781324) (lf 8120901717) (lf 8120901717)) (lf 68727329366077)) (node (node (lf 1225023082331226120) (lf 8264961087021922041886) (lf 1225023082331226120) (lf 1225023082331226120)) (node (lf 11806208975238779568176) (lf 1144026463994773580) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 141302345375905) (lf 1044949473497514064) (lf 141302345375905) (lf 141302345375905)) (lf 3408159)) (node (node (lf 15100813471) (lf 1008911876090232872) (lf 15100813471) (lf 15100813471)) (node (lf 128107668971721) (lf 140752454991910) (lf 128107668971721) (lf 128107668971721)) (node (lf 62129454227497) (lf 8560145027595900534826) (lf 62129454227497) (lf 62129454227497)) (lf 3359063)) (node (node (lf 846773498580123812) (lf 1135019267827138636) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 5436465225) (lf 7010510420318724866056) (lf 5436465225) (lf 5436465225)) (node (lf 62129856913457) (lf 1153051259596275772) (lf 62129856913457) (lf 62129856913457)) (lf 900827138461597726))) (node (node (node (lf 4765048839) (lf 113262784872526) (lf 4765048839) (lf 4765048839)) (node (lf 1581241) (lf 9371900858127027437632) (lf 1581241) (lf 1581241)) (node (lf 1007691) (lf 140753461166092) (lf 1007691) (lf 1007691)) (lf 14093884496544902529118)) (node (node (lf 1237139) (lf 900806794409476126) (lf 1237139) (lf 1237139)) (node (lf 614467) (lf 1135023662652391508) (lf 614467) (lf 614467)) (node (lf 1925351) (lf 1153014974101405732) (lf 1925351) (lf 1925351)) (lf 3195179)) (node (node (lf 10773348921001831055364) (lf 112158239719464) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 15772278987) (lf 950363987328352312) (lf 15772278987) (lf 15772278987)) (node (lf 7449976939) (lf 1153024870511509552) (lf 7449976939) (lf 7449976939)) (lf 3211625)) (node (node (lf 11476983951) (lf 138550008840304) (lf 11476983951) (lf 11476983951)) (node (lf 123709085573321) (lf 7674647250169005228040) (lf 123709085573321) (lf 123709085573321)) (node (lf 2007157) (lf 8707908152260916215888) (lf 2007157) (lf 2007157)) (lf 113262784528424))) (node (node (node (lf 1006739467) (lf 138551552344176) (lf 1006739467) (lf 1006739467)) (node (lf 12953559213) (lf 927851482454802504) (lf 12953559213) (lf 12953559213)) (node (lf 9224371956932425629850) (lf 8560226076996030562318) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 141304358772929)) (node (node (lf 118759605141654) (lf 1008893185466564638) (lf 118759605141654) (lf 118759605141654)) (node (lf 117111747289221) (lf 936823494854443016) (lf 117111747289221) (lf 117111747289221)) (node (lf 7852630117) (lf 8781587017975575740452) (lf 7852630117) (lf 7852630117)) (lf 3244349)) (node (node (lf 22542605918217) (lf 138546787581992) (lf 22542605918217) (lf 22542605918217)) (node (lf 121510062301381) (lf 828737101985054728) (lf 121510062301381) (lf 121510062301381)) (node (lf 13429734148749317144652) (lf 1153052358302613552) (lf 13429734148749317144652) (lf 13429734148749317144652)) (lf 3506545)) (node (node (lf 62126769446953) (lf 8265042165009354391606) (lf 62126769446953) (lf 62126769446953)) (node (lf 990910679573217476) (lf 8560145008904202862600) (lf 990910679573217476) (lf 990910679573217476)) (lf 2023543) (lf 864791194952532022)))) (node (node (node (node (lf 1335429) (lf 107215269593152) (lf 1335429) (lf 1335429)) (node (lf 103366442500260) (lf 100063612108854) (lf 103366442500260) (lf 103366442500260)) (node (lf 2023635) (lf 140747017928716) (lf 2023635) (lf 2023635)) (lf 8523849851)) (node (node (lf 927828394254614662) (lf 927836091842150430) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 17114341567) (lf 927853680941187148) (lf 17114341567) (lf 17114341567)) (node (lf 1040479) (lf 828759099197292592) (lf 1040479) (lf 1040479)) (lf 3244301)) (node (node (lf 10551960965571011592206) (lf 900819985864507432) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 99135754527527676485877768) (lf 1004393987374891044) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 6912794663) (lf 1153035864956862502) (lf 6912794663) (lf 6912794663)) (lf 3391821)) (node (node (lf 11611234443) (lf 1144019870012129344) (lf 11611234443) (lf 11611234443)) (node (lf 8781650092566125297862) (lf 6493992579054663139336) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 140203773485263) (lf 9002893916859104002108) (lf 140203773485263) (lf 140203773485263)) (lf 3359103))) (node (node (node (lf 4630618117) (lf 954875284275494988) (lf 4630618117) (lf 4630618117)) (node (lf 135802505322675) (lf 9298077853035035983936) (lf 135802505322675) (lf 135802505322675)) (node (lf 15101272277) (lf 140749836845068) (lf 15101272277) (lf 15101272277)) (lf 14020088513050138345532)) (node (node (lf 3422724115) (lf 7379562407478526738462) (lf 3422724115) (lf 3422724115)) (node (lf 1441187618913452080) (lf 1008919573745631310) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 843877) (lf 6272640672762163413028) (lf 843877) (lf 843877)) (lf 3522847)) (node (node (lf 15101075617) (lf 1144019866924613672) (lf 15101075617) (lf 15101075617)) (node (lf 8560226109437932765320) (lf 1004400585250062384) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 66527500509225) (lf 8560226092389193351210) (lf 66527500509225) (lf 66527500509225)) (lf 3318163)) (node (node (lf 1062952877965025444) (lf 113261241368654) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 53331750395977) (lf 1153012773199069192) (lf 53331750395977) (lf 53331750395977)) (node (lf 62129722499121) (lf 1153029269497610302) (lf 62129722499121) (lf 62129722499121)) (lf 1008913529518686238))) (node (node (node (lf 10134610055) (lf 116561319690324) (lf 10134610055) (lf 10134610055)) (node (lf 4094058539) (lf 9371954901322555981888) (lf 4094058539) (lf 4094058539)) (node (lf 1827037) (lf 7674593210272011567118) (lf 1827037) (lf 1827037)) (lf 115457101795695841518534718)) (node (node (lf 10671546515) (lf 7822338308443889827870) (lf 10671546515) (lf 10671546515)) (node (lf 1613893) (lf 1144037459111051360) (lf 1613893) (lf 1613893)) (node (lf 1990891) (lf 1153018272636338212) (lf 1990891) (lf 1990891)) (lf 3211569)) (node (node (lf 1026915284114751620) (lf 1008919572671741992) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 59928551710789) (lf 1071979319612260414) (lf 59928551710789) (lf 59928551710789)) (node (lf 7181262891) (lf 8560172052492199690288) (lf 7181262891) (lf 7181262891)) (lf 3178861)) (node (node (lf 16040419471) (lf 1144052855360962684) (lf 16040419471) (lf 16040419471)) (node (lf 123159329751240) (lf 7010591485112017682440) (lf 123159329751240) (lf 123159329751240)) (node (lf 13724936103172250681444) (lf 1153051260938453072) (lf 13724936103172250681444) (lf 13724936103172250681444)) (lf 123158389325864))) (node (node (node (lf 11476787339) (lf 139651063988344) (lf 11476787339) (lf 11476787339)) (node (lf 2072765) (lf 954873079682203720) (lf 2072765) (lf 2072765)) (node (lf 8389402717) (lf 96767761055764) (lf 8389402717) (lf 8389402717)) (lf 1157564759124213952)) (node (node (lf 1269787) (lf 86869472575518) (lf 1269787) (lf 1269787)) (node (lf 8412634141899923931268) (lf 1044957718224109576) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7852564517) (lf 1153049058962374692) (lf 7852564517) (lf 7852564517)) (lf 3408193)) (node (node (lf 57727649128487) (lf 918834391085056054) (lf 57727649128487) (lf 57727649128487)) (node (lf 8707854109071898132676) (lf 140746615259144) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 139104127639725) (lf 8560145031993947045938) (lf 139104127639725) (lf 139104127639725)) (lf 3277173)) (node (node (lf 12953460909) (lf 8265060179407863906358) (lf 12953460909) (lf 12953460909)) (node (lf 729159) (lf 8560226073697495678984) (lf 729159) (lf 729159)) (lf 8121147447) (lf 954870335600754742)))) (node (node (node (node (lf 1335431) (lf 1144021520621748288) (lf 1335431) (lf 1335431)) (node (lf 1499191) (lf 7527172407557188288576) (lf 1499191) (lf 1499191)) (node (lf 1826967) (lf 101165807632396) (lf 1826967) (lf 1826967)) (lf 1007723)) (node (node (lf 3288457225) (lf 94568604172318) (lf 3288457225) (lf 3288457225)) (node (lf 140200551833759) (lf 9298113888429124780108) (lf 140200551833759) (lf 140200551833759)) (node (lf 2089183) (lf 140749300826160) (lf 2089183) (lf 2089183)) (lf 3375377)) (node (node (lf 86441664369572064459407374) (lf 1008906378532012072) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 110514274869385) (lf 1004407181514620964) (lf 110514274869385) (lf 110514274869385)) (node (lf 15638257831) (lf 6567833617236861780010) (lf 15638257831) (lf 15638257831)) (lf 3408207)) (node (node (lf 130304007577771) (lf 109962706485320) (lf 130304007577771) (lf 130304007577771)) (node (lf 8781650092016033906830) (lf 7674584199774221926408) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 17114718439) (lf 8781587031169715273788) (lf 17114718439) (lf 17114718439)) (lf 3473791))) (node (node (node (lf 11074084997) (lf 112163273179212) (lf 11074084997) (lf 11074084997)) (node (lf 1515577) (lf 927847083871420480) (lf 1515577) (lf 1515577)) (node (lf 1843417) (lf 140750239547404) (lf 1843417) (lf 1843417)) (lf 141304224653501)) (node (node (lf 1243039678052057092) (lf 8265006123018195828766) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 141300197728433) (lf 1135020364117508174) (lf 141300197728433) (lf 141300197728433)) (node (lf 942183) (lf 7010510435711887654948) (lf 942183) (lf 942183)) (lf 3260709)) (node (node (lf 417827) (lf 1008916274136809512) (lf 417827) (lf 417827)) (node (lf 1663051) (lf 936845485086998576) (lf 1663051) (lf 1663051)) (node (lf 108807751456828358694338600) (lf 1153049059365027882) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3473761)) (node (node (lf 16040468651) (lf 116559776251988) (lf 16040468651) (lf 16040468651)) (node (lf 6510223437) (lf 1153014972222357512) (lf 6510223437) (lf 6510223437)) (node (lf 13577312605488242360368) (lf 1153035866567475262) (lf 13577312605488242360368) (lf 13577312605488242360368)) (lf 1144021518340046878))) (node (node (node (lf 13356032135) (lf 123156241973344) (lf 13356032135) (lf 13356032135)) (node (lf 4228276267) (lf 1135012667536113728) (lf 4228276267) (lf 4228276267)) (node (lf 1810587) (lf 7674638246268285353998) (lf 1810587) (lf 1810587)) (lf 141304358887615)) (node (node (lf 12282159239) (lf 9298077834343338311710) (lf 12282159239) (lf 12282159239)) (node (lf 97926681079912863791333380) (lf 138546787582064) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1990819) (lf 7674674287159932289060) (lf 1990819) (lf 1990819)) (lf 3227955)) (node (node (lf 88859811120682653817520134) (lf 1144030862041055272) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 59928820162573) (lf 140751447777360) (lf 59928820162573) (lf 59928820162573)) (node (lf 15906726059) (lf 8781587024572645507120) (lf 15906726059) (lf 15906726059)) (lf 3342701)) (node (node (lf 16040583311) (lf 7822284278442500816950) (lf 16040583311) (lf 16040583311)) (node (lf 1728707) (lf 8707691939896383438856) (lf 1728707) (lf 1728707)) (node (lf 139104664576213) (lf 1153052362060709992) (lf 139104664576213) (lf 139104664576213)) (lf 138551552344104))) (node (node (node (lf 5167489035) (lf 900806791724859422) (lf 5167489035) (lf 5167489035)) (node (lf 4362592287) (lf 1008916275210747976) (lf 4362592287) (lf 4362592287)) (node (lf 15101305045) (lf 1044931877552914452) (lf 15101305045) (lf 15101305045)) (lf 3187075)) (node (node (lf 221203) (lf 100067101294632) (lf 221203) (lf 221203)) (node (lf 5302198343) (lf 122608163454988) (lf 5302198343) (lf 5302198343)) (node (lf 15638241477) (lf 8560054953404329705510) (lf 15638241477) (lf 15638241477)) (lf 3547567)) (node (node (lf 31339370061861) (lf 100067101769782) (lf 31339370061861) (lf 31339370061861)) (node (lf 1062970472097464516) (lf 6789041405042750504968) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 130307497500845) (lf 1153025970560024632) (lf 130307497500845) (lf 130307497500845)) (lf 3424633)) (node (node (lf 12282388627) (lf 8265069186607118663734) (lf 12282388627) (lf 12282388627)) (node (lf 679959) (lf 1153035862943596552) (lf 679959) (lf 679959)) (lf 16577880247) (lf 900825489529700416))))) (node (node (node (node (node (lf 155655) (lf 927848738507571264) (lf 155655) (lf 155655)) (node (lf 16443187379) (lf 954863184614424630) (lf 16443187379) (lf 16443187379)) (node (lf 103367511432038938879508502) (lf 738668406630367244) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 66528306077753)) (node (node (lf 2080497671) (lf 86869471985694) (lf 2080497671) (lf 2080497671)) (node (lf 4228309023) (lf 1135017065582559304) (lf 4228309023) (lf 4228309023)) (node (lf 16980353237) (lf 140750239547412) (lf 16980353237) (lf 16980353237)) (lf 3260675)) (node (node (lf 12617777306) (lf 116559775957032) (lf 12617777306) (lf 12617777306)) (node (lf 15503843527) (lf 1004407180038225934) (lf 15503843527) (lf 15503843527)) (node (lf 16443547845) (lf 8560136018197622521894) (lf 16443547845) (lf 16443547845)) (lf 3293509)) (node (node (lf 57727112224777) (lf 918839888643194944) (lf 57727112224777) (lf 57727112224777)) (node (lf 100949364644900102929465358) (lf 828737101985120264) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1135037413930401964) (lf 1153049060304551992) (lf 1135037413930401964) (lf 1135037413930401964)) (lf 3219847))) (node (node (node (lf 7158066364012550996100) (lf 1008916280780783688) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 93696104730989123407757334) (lf 900825486644019264) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1777753) (lf 936842186350477324) (lf 1777753) (lf 1777753)) (lf 17114816747)) (node (node (lf 5436219405) (lf 7527091324072197799966) (lf 5436219405) (lf 5436219405)) (node (lf 35738356260913) (lf 9371954907919625748556) (lf 35738356260913) (lf 35738356260913)) (node (lf 1585320401457348696) (lf 140750240350270) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3277077)) (node (node (lf 1319071) (lf 900825483422728232) (lf 1319071) (lf 1319071)) (node (lf 128107668906181) (lf 1004399485067329574) (lf 128107668906181) (lf 128107668906181)) (node (lf 9076870068535266164902) (lf 8560136020396645777450) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3391829)) (node (node (lf 130304007577765) (lf 1008918478260535372) (lf 130304007577765) (lf 130304007577765)) (node (lf 5436465229) (lf 6494001586253917896712) (lf 5436465229) (lf 5436465229)) (node (lf 62129856946257) (lf 1153049060572987452) (lf 62129856946257) (lf 62129856946257)) (lf 878301993499017246))) (node (node (node (lf 2617319431) (lf 954876383787122766) (lf 2617319431) (lf 2617319431)) (node (lf 1405189058262908968) (lf 954868681635692608) (lf 1405189058262908968) (lf 1405189058262908968)) (node (lf 761883) (lf 140751447654412) (lf 761883) (lf 761883)) (lf 9335178535360133824700)) (node (node (lf 2080563219) (lf 7600959365160463040542) (lf 2080563219) (lf 2080563219)) (node (lf 9445602264933595545760) (lf 116556286525524) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1990885) (lf 6567806592340562624548) (lf 1990885) (lf 1990885)) (lf 3227943)) (node (node (lf 1351717) (lf 954875276826345512) (lf 1351717) (lf 1351717)) (node (lf 13893214411) (lf 140752455073840) (lf 13893214411) (lf 13893214411)) (node (lf 15638249672) (lf 8560118009296671146032) (lf 15638249672) (lf 15638249672)) (lf 3228003)) (node (node (lf 16040583345) (lf 1135030262943416416) (lf 16040583345) (lf 16040583345)) (node (lf 7584096337) (lf 8560081958509419560968) (lf 7584096337) (lf 7584096337)) (node (lf 16443662515) (lf 1153049061109858372) (lf 16443662515) (lf 16443662515)) (lf 109964249595944))) (node (node (node (lf 13490004101) (lf 1144037463741677664) (lf 13490004101) (lf 13490004101)) (node (lf 8389140541) (lf 7822347338732888768584) (lf 8389140541) (lf 8389140541)) (node (lf 2056395) (lf 7674701296663068655630) (lf 2056395) (lf 2056395)) (lf 9408965512754617893054)) (node (node (lf 14564139169) (lf 8265096195010743402526) (lf 14564139169) (lf 14564139169)) (node (lf 112713432342661) (lf 1004399483054063624) (lf 112713432342661) (lf 112713432342661)) (node (lf 7852597349) (lf 8560145024297365651492) (lf 7852597349) (lf 7852597349)) (lf 3178809)) (node (node (lf 1035927981061849222) (lf 8053981224) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 100344827885064449117683724) (lf 738665108095467528) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 68727060930661) (lf 1153049059767681072) (lf 68727060930661) (lf 68727060930661)) (lf 3441009)) (node (node (lf 1071961176328683662) (lf 9371810780636921724982) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 64327135043605) (lf 8560136001704948105224) (lf 64327135043605) (lf 64327135043605)) (lf 16980549845) (lf 107215270019136)))) (node (node (node (node (lf 1106053) (lf 105564055928896) (lf 1106053) (lf 1106053)) (node (lf 16443220153) (lf 1008906380142968886) (lf 16443220153) (lf 16443220153)) (node (lf 2023641) (lf 855761998686830604) (lf 2023641) (lf 2023641)) (lf 13872496543862660726840)) (node (node (lf 10671480967) (lf 864785697058848798) (lf 10671480967) (lf 10671480967)) (node (lf 12953575607) (lf 9372081006510169096264) (lf 12953575607) (lf 12953575607)) (node (lf 2072797) (lf 140748495519780) (lf 2072797) (lf 2072797)) (lf 3383707)) (node (node (lf 14765490330) (lf 138550008840232) (lf 14765490330) (lf 14765490330)) (node (lf 57729259970569) (lf 17181696020) (lf 57729259970569) (lf 57729259970569)) (node (lf 7449944167) (lf 8560226090190170095654) (lf 7449944167) (lf 7449944167)) (lf 3457353)) (node (node (lf 57728185999369) (lf 105564659908672) (lf 57728185999369) (lf 57728185999369)) (node (lf 114912858300559) (lf 936836692550746120) (lf 114912858300559) (lf 114912858300559)) (node (lf 13503584177088541573222) (lf 1153025970828460092) (lf 13503584177088541573222) (lf 13503584177088541573222)) (lf 3473789))) (node (node (node (lf 4630585349) (lf 1135017070347386952) (lf 4630585349) (lf 4630585349)) (node (lf 135802102669491) (lf 8265060184905422045248) (lf 135802102669491) (lf 135802102669491)) (node (lf 6510288969) (lf 936845484885409804) (lf 6510288969) (lf 6510288969)) (lf 68727329235005)) (node (node (lf 1225023082331209736) (lf 819742001116659742) (lf 1225023082331209736) (lf 1225023082331209736)) (node (lf 1441187619047702584) (lf 1135019264605880396) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 9445746397716005191888) (lf 140751448309840) (lf 9445746397716005191888) (lf 9445746397716005191888)) (lf 3440927)) (node (node (lf 1581217) (lf 105560632983592) (lf 1581217) (lf 1581217)) (node (lf 128107132035209) (lf 1004399485335765034) (lf 128107132035209) (lf 128107132035209)) (node (lf 66528037642313) (lf 1153025969620500522) (lf 66528037642313) (lf 66528037642313)) (lf 3424599)) (node (node (lf 8707709976289488486564) (lf 1144026467081896012) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 62128917192783) (lf 7674593206973476683784) (lf 62128917192783) (lf 62128917192783)) (node (lf 62129856716849) (lf 1153052359107919932) (lf 62129856716849) (lf 62129856716849)) (lf 927848736225869854))) (node (node (node (lf 9597689991) (lf 1135020368882270286) (lf 9597689991) (lf 9597689991)) (node (lf 4228358195) (lf 1008911877164236864) (lf 4228358195) (lf 4228358195)) (node (lf 614427) (lf 792721504877281294) (lf 614427) (lf 614427)) (lf 14093884496544902398014)) (node (node (lf 1302679) (lf 900806794946347038) (lf 1302679) (lf 1302679)) (node (lf 1614019) (lf 9372081013107238862932) (lf 1614019) (lf 1614019)) (node (lf 1990887) (lf 6789194542823244169252) (lf 1990887) (lf 1990887)) (lf 3244331)) (node (node (lf 1315106069256880132) (lf 1135019264605519912) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 13893197963) (lf 1004407182856798264) (lf 13893197963) (lf 13893197963)) (node (lf 7315742795) (lf 7674701315354766327856) (lf 7315742795) (lf 7315742795)) (lf 3228009)) (node (node (lf 16040419495) (lf 139649520484464) (lf 16040419495) (lf 16040419495)) (node (lf 123709085556937) (lf 8560090965708674318344) (lf 123709085556937) (lf 123709085556937)) (node (lf 68727597867123) (lf 8781695128555888640080) (lf 68727597867123) (lf 68727597867123)) (lf 123151745089571))) (node (node (node (lf 2885787659) (lf 139646433361955) (lf 2885787659) (lf 2885787659)) (node (lf 16980123837) (lf 9298086864632337252424) (lf 16980123837) (lf 16980123837)) (node (lf 1810525) (lf 8707800029585975410702) (lf 1810525) (lf 1810525)) (lf 141304224555201)) (node (node (lf 118759605059720) (lf 1008893186003435550) (lf 118759605059720) (lf 118759605059720)) (node (lf 125907840311429) (lf 950373879711924232) (lf 125907840311429) (lf 125907840311429)) (node (lf 7315693637) (lf 1153035864822644772) (lf 7315693637) (lf 7315693637)) (lf 3277117)) (node (node (lf 57727112241189) (lf 1144052852273938472) (lf 57727112241189) (lf 57727112241189)) (node (lf 130306155323589) (lf 846751500762972168) (lf 130306155323589) (lf 130306155323589)) (node (lf 13429788191944845590604) (lf 1153055656837546032) (lf 13429788191944845590604) (lf 13429788191944845590604)) (lf 3539313)) (node (node (lf 7583703081) (lf 9298059833138968330294) (lf 7583703081) (lf 7583703081)) (node (lf 1098999269854716114) (lf 1153025967338799112) (lf 1098999269854716114) (lf 1098999269854716114)) (lf 8121147507) (lf 878307492667850806)))) (node (node (node (node (lf 1597573) (lf 1135012670153392192) (lf 1597573) (lf 1597573)) (node (lf 134153036562610) (lf 1135007169977909302) (lf 134153036562610) (lf 134153036562610)) (node (lf 1728663) (lf 90162369560588) (lf 1728663) (lf 1728663)) (lf 1024123)) (node (node (lf 1006739465) (lf 954857689606422558) (lf 1006739465) (lf 1006739465)) (node (lf 140200686117023) (lf 8265096220299510841420) (lf 140200686117023) (lf 140200686117023)) (node (lf 778271) (lf 1044931881311469616) (lf 778271) (lf 778271)) (lf 3260685)) (node (node (lf 10551960982613777399830) (lf 918834384642424872) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 99135754527527676485861384) (lf 950356289404665892) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 16040927463) (lf 8707908129171172032550) (lf 16040927463) (lf 16040927463)) (lf 3457357)) (node (node (lf 15772000427) (lf 918844286689706056) (lf 15772000427) (lf 15772000427)) (node (lf 8191291231262545068174) (lf 6789140484234552836104) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 17114718443) (lf 1153029269363392572) (lf 17114718443) (lf 17114718443)) (lf 3383707))) (node (node (node (lf 2483200005) (lf 1008918477656555596) (lf 2483200005) (lf 2483200005)) (node (lf 9076653869361651925142) (lf 9371864829330008408128) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14564368585) (lf 936852081955274764) (lf 14564368585) (lf 14564368585)) (lf 141304224768237)) (node (node (lf 12013723795) (lf 7527136360068471586846) (lf 12013723795) (lf 12013723795)) (node (lf 141300197744829) (lf 1008919574282502222) (lf 141300197744829) (lf 141300197744829)) (node (lf 876645) (lf 6494001601647080685604) (lf 876645) (lf 876645)) (lf 3178789)) (node (node (lf 303139) (lf 918844280247222312) (lf 303139) (lf 303139)) (node (lf 8560262138234951729288) (lf 1004403883784994864) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 108807751488355205487820872) (lf 8707800044979138199594) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (lf 3375457)) (node (node (lf 11879669927) (lf 1135020367338766414) (lf 11879669927) (lf 11879669927)) (node (lf 62127843418185) (lf 6789167505832317108232) (lf 62127843418185) (lf 62127843418185)) (node (lf 62129454063665) (lf 8560226103384309628990) (lf 62129454063665) (lf 62129454063665)) (lf 89620801781790))) (node (node (node (lf 11208351879) (lf 116561319755860) (lf 11208351879) (lf 11208351879)) (node (lf 8254890035) (lf 105561170247744) (lf 8254890035) (lf 8254890035)) (node (lf 1810643) (lf 7674611224670521081870) (lf 1810643) (lf 1810643)) (lf 141304358985975)) (node (node (lf 12282159251) (lf 8265060166213724373022) (lf 12282159251) (lf 12282159251)) (node (lf 46734412161093) (lf 1135030259722158176) (lf 46734412161093) (lf 46734412161093)) (node (lf 1925315) (lf 6936777502612443775012) (lf 1925315) (lf 1925315)) (lf 3326257)) (node (node (lf 10846928731713944436742) (lf 1008922871206674472) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 42336231399437) (lf 140751649882174) (lf 42336231399437) (lf 42336231399437)) (node (lf 16040960235) (lf 1153029268558086192) (lf 16040960235) (lf 16040960235)) (lf 3244397)) (node (node (lf 12819161231) (lf 7379562420672666271798) (lf 12819161231) (lf 12819161231)) (node (lf 123159329734856) (lf 7231952413996934955016) (lf 123159329734856) (lf 123159329734856)) (node (lf 13724918087124272316500) (lf 1153052360450097232) (lf 13724918087124272316500) (lf 13724918087124272316500)) (lf 13087146024))) (node (node (node (lf 11476885643) (lf 94568603516958) (lf 11476885643) (lf 11476885643)) (node (lf 16980091053) (lf 954873080219074632) (lf 16980091053) (lf 16980091053)) (node (lf 6241820749) (lf 17181179924) (lf 6241820749) (lf 6241820749)) (lf 141304291655872)) (node (node (lf 2080595987) (lf 1134993975838375966) (lf 2080595987) (lf 2080595987)) (node (lf 8412670170696942895236) (lf 140752454746120) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 6778560549) (lf 8781713118765142343716) (lf 6778560549) (lf 6778560549)) (lf 3440961)) (node (node (lf 31338833174537) (lf 927841590339813430) (lf 31338833174537) (lf 31338833174537)) (node (lf 990906280989769924) (lf 6051171642093026263048) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 130307900154029) (lf 1153025970157371442) (lf 130307900154029) (lf 130307900154029)) (lf 3252619)) (node (node (lf 12886352044) (lf 9298077847537477845046) (lf 12886352044) (lf 12886352044)) (node (lf 974937) (lf 8707800026287440527368) (lf 974937) (lf 974937)) (lf 8523800691) (lf 1008913531129298998)))) (node (node (node (node (lf 1597575) (lf 918844288233209928) (lf 1597575) (lf 1597575)) (node (lf 31339772796967) (lf 7600959383852160712768) (lf 31339772796967) (lf 31339772796967)) (node (lf 2023623) (lf 17181179916) (lf 2023623) (lf 2023623)) (lf 17114833147)) (node (node (lf 5435940873) (lf 1135001674701570078) (lf 5435940873) (lf 5435940873)) (node (lf 17114325151) (lf 9371900864724097204300) (lf 17114325151) (lf 17114325151)) (node (lf 1826975) (lf 140749435043890) (lf 1826975) (lf 1826975)) (lf 3522833)) (node (node (lf 88521357582479) (lf 100063074762792) (lf 88521357582479) (lf 88521357582479)) (node (lf 114912455614601) (lf 950373881590972452) (lf 114912455614601) (lf 114912455614601)) (node (lf 16577847527) (lf 6789194546121779052586) (lf 16577847527) (lf 16577847527)) (lf 3440975)) (node (node (lf 103915460059301) (lf 1135017068803883080) (lf 103915460059301) (lf 103915460059301)) (node (lf 1712209) (lf 8560027915313891016712) (lf 1712209) (lf 1712209)) (node (lf 16040911055) (lf 1153035866433257532) (lf 16040911055) (lf 16040911055)) (lf 3506559))) (node (node (node (lf 13221568645) (lf 112163273244748) (lf 13221568645) (lf 13221568645)) (node (lf 35737953558569) (lf 927847084408291392) (lf 35737953558569) (lf 35737953558569)) (node (lf 1777865) (lf 140750642249740) (lf 1777865) (lf 1777865)) (lf 139104664527069)) (node (node (lf 1243039678052057092) (lf 864777997390446622) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 106115288670369) (lf 1144027563506466894) (lf 106115288670369) (lf 106115288670369)) (node (lf 942187) (lf 7674593222366639472676) (lf 942187) (lf 942187)) (lf 3309861)) (node (node (lf 1351843) (lf 109958679560232) (lf 1351843) (lf 1351843)) (node (lf 5302231115) (lf 1044951123838697520) (lf 5302231115) (lf 5302231115)) (node (lf 128108541542600) (lf 6936777509209513541680) (lf 128108541542600) (lf 128108541542600)) (lf 3490145)) (node (node (lf 12819243175) (lf 1135023665873649748) (lf 12819243175) (lf 12819243175)) (node (lf 7583965261) (lf 6789194527430081380360) (lf 7583965261) (lf 7583965261)) (node (lf 13577312604388730732592) (lf 1153049060707205182) (lf 13577312604388730732592) (lf 13577312604388730732592)) (lf 100066497314856))) (node (node (node (lf 7305658333200028598407) (lf 123158389456992) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 11585104751533025017882) (lf 1144019866925072448) (lf 11585104751533025017882) (lf 11585104751533025017882)) (node (lf 1826971) (lf 1153018271159943182) (lf 1826971) (lf 1826971)) (lf 9445881521099734106334)) (node (node (lf 10805764233) (lf 9371864810638310735902) (lf 10805764233) (lf 10805764233)) (node (lf 97926681115941660810297348) (lf 139646433427568) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1597603) (lf 8560118002699601379364) (lf 1597603) (lf 1597603)) (lf 3359031)) (node (node (lf 10847144912192639614982) (lf 123152819290152) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 51132458639373) (lf 140753059438696) (lf 51132458639373) (lf 51132458639373)) (node (lf 16846282987) (lf 9002947953457562779696) (lf 16846282987) (lf 16846282987)) (lf 3162479)) (node (node (lf 855780697633505422) (lf 8265006136212335362102) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 1990867) (lf 8781478916191355863048) (lf 1990867) (lf 1990867)) (node (lf 16980549875) (lf 1153055660595642472) (lf 16980549875) (lf 16980549875)) (lf 139651063988264))) (node (node (node (lf 5167489029) (lf 918821190502776862) (lf 5167489029) (lf 5167489029)) (node (lf 8523358271) (lf 1008916275747618888) (lf 8523358271) (lf 8523358271)) (node (lf 15101305037) (lf 140749299908628) (lf 15101305037) (lf 15101305037)) (lf 3195139)) (node (node (lf 1302683) (lf 105564659515432) (lf 1302683) (lf 1302683)) (node (lf 98531217785703672605851654) (lf 116011227922444) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15638241445) (lf 1153014974235623462) (lf 15638241445) (lf 15638241445)) (lf 3178821)) (node (node (lf 26940786647049) (lf 100067101835318) (lf 26940786647049) (lf 26940786647049)) (node (lf 1062970472298815684) (lf 7010402333927667777544) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 139104127393965) (lf 7674728341350577111096) (lf 139104127393965) (lf 139104127393965)) (lf 3449251)) (node (node (lf 16308953267) (lf 927841586850152502) (lf 16308953267) (lf 16308953267)) (node (lf 778263) (lf 8707908112678497615880) (lf 778263) (lf 778263)) (lf 17114783975) (lf 900827140743299136))))) (node (node (node (node (node (lf 155659) (lf 954870336271843392) (lf 155659) (lf 155659)) (node (lf 12685041829) (lf 9298113876334496874550) (lf 12685041829) (lf 12685041829)) (node (lf 1777875) (lf 747675606019325964) (lf 1777875) (lf 1777875)) (lf 13872496543863466164312)) (node (node (lf 5301854223) (lf 1134993975837786142) (lf 5301854223) (lf 5301854223)) (node (lf 8523341879) (lf 1144024264971518024) (lf 8523341879) (lf 8523341879)) (node (lf 1810645) (lf 140753058463764) (lf 1810645) (lf 1810645)) (lf 3285391)) (node (node (lf 14765260954) (lf 123156845821992) (lf 14765260954) (lf 14765260954)) (node (lf 13893165191) (lf 140752454795278) (lf 13893165191) (lf 13893165191)) (node (lf 16443547813) (lf 1153024869840420902) (lf 16443547813) (lf 16443547813)) (lf 3342661)) (node (node (lf 31339370061833) (lf 927847087897952320) (lf 31339370061833) (lf 31339370061833)) (node (lf 100949364644900102929432590) (lf 936823494652624904) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1135037413527748780) (lf 1153051259327840312) (lf 1135037413527748780) (lf 1135037413527748780)) (lf 3375485))) (node (node (node (lf 1089541) (lf 109962102440008) (lf 1089541) (lf 1089541)) (node (lf 105015777091763) (lf 9298059838636526469184) (lf 105015777091763) (lf 105015777091763)) (node (lf 6510288981) (lf 140748897206284) (lf 6510288981) (lf 6510288981)) (lf 2072701)) (node (node (lf 5436219401) (lf 7600878300367170224158) (lf 5436219401) (lf 5436219401)) (node (lf 35738356228145) (lf 112158240014412) (lf 35738356228145) (lf 35738356228145)) (node (lf 1585320401457348688) (lf 1044942876427747396) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3326229)) (node (node (lf 12953329823) (lf 918839882200645672) (lf 12953329823) (lf 12953329823)) (node (lf 119310502109321) (lf 1004403883113906214) (lf 119310502109321) (lf 119310502109321)) (node (lf 1908841) (lf 1153024870108856362) (lf 1908841) (lf 1908841)) (lf 3473749)) (node (node (lf 130304812916909) (lf 112161729675340) (lf 130304812916909) (lf 130304812916909)) (node (lf 53331750412361) (lf 6789149491433807593480) (lf 53331750412361) (lf 53331750412361)) (node (lf 62129856946225) (lf 8781713131959281877052) (lf 62129856946225) (lf 62129856946225)) (lf 864780749256523806))) (node (node (node (lf 2617368583) (lf 1008919577168183374) (lf 2617368583) (lf 2617368583)) (node (lf 1515703) (lf 954868682172563520) (lf 1515703) (lf 1515703)) (node (lf 1007699) (lf 140753058463756) (lf 1007699) (lf 1007699)) (lf 9445872510601273245884)) (node (node (lf 2080563207) (lf 7822320294045380313118) (lf 2080563207) (lf 2080563207)) (node (lf 565315) (lf 1135023662652325972) (lf 565315) (lf 565315)) (node (lf 1876163) (lf 6936741473815424745508) (lf 1876163) (lf 1876163)) (lf 3326247)) (node (node (lf 1315073083908046852) (lf 1008918473160097832) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 15772262603) (lf 140752455090226) (lf 15772262603) (lf 15772262603)) (node (lf 15638233288) (lf 1153022671488221232) (lf 15638233288) (lf 15638233288)) (lf 3309923)) (node (node (lf 16040468623) (lf 1144037462198173792) (lf 16040468623) (lf 16040468623)) (node (lf 114912858317001) (lf 1153018270757289992) (lf 114912858317001) (lf 114912858317001)) (node (lf 16577880243) (lf 1153051260133146692) (lf 16577880243) (lf 16577880243)) (lf 112161125400616))) (node (node (node (lf 109960357789828) (lf 10939727984) (lf 109960357789828) (lf 109960357789828)) (node (lf 173731159212093) (lf 8265069196502723313736) (lf 173731159212093) (lf 173731159212093)) (node (lf 1663131) (lf 1153025967741452302) (lf 1663131) (lf 1663131)) (lf 141304359002337)) (node (node (lf 101165808402568) (lf 954849989938020382) (lf 101165808402568) (lf 101165808402568)) (node (lf 117111478853765) (lf 1004403881100640264) (lf 117111478853765) (lf 117111478853765)) (node (lf 7047258181) (lf 8560226089090658467876) (lf 7047258181) (lf 7047258181)) (lf 3359035)) (node (node (lf 26940786663461) (lf 138546787516456) (lf 26940786663461) (lf 26940786663461)) (node (lf 100344827939109294114897932) (lf 747672307484426248) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 68727060930637) (lf 8781713125362212110384) (lf 68727060930637) (lf 68727060930637)) (lf 3457393)) (node (node (lf 1450033) (lf 7600959378354602573878) (lf 1450033) (lf 1450033)) (node (lf 102762974726248130400632900) (lf 1153024867827154952) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 16443547861) (lf 116561320181844)))) (node (node (node (node (lf 1138821) (lf 107215269527616) (lf 1138821) (lf 1138821)) (node (lf 16443187365) (lf 9298167919530025418806) (lf 16443187365) (lf 16443187365)) (node (lf 1777815) (lf 936826793187459084) (lf 1777815) (lf 1777815)) (lf 13872496542763149099064)) (node (node (lf 13892706439) (lf 900814494077878302) (lf 13892706439) (lf 13892706439)) (node (lf 106115691372703) (lf 7822347340931912024140) (lf 106115691372703) (lf 106115691372703)) (node (lf 794719) (lf 792727003643379754) (lf 794719) (lf 794719)) (lf 3178765)) (node (node (lf 14765490336) (lf 139649520484392) (lf 14765490336) (lf 14765490336)) (node (lf 99135754527527676485877828) (lf 122608298491966) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 7047274535) (lf 8707800042780114944038) (lf 7047274535) (lf 7047274535)) (lf 3490121)) (node (node (lf 1400875) (lf 105564659974208) (lf 1400875) (lf 1400875)) (node (lf 131405666967751) (lf 6125057697579801018376) (lf 131405666967751) (lf 131405666967751)) (node (lf 13503521126143666995278) (lf 7674728343549600366652) (lf 13503521126143666995278) (lf 13503521126143666995278)) (lf 3506557))) (node (node (node (lf 1409392645) (lf 1144024269602144328) (lf 1409392645) (lf 1409392645)) (node (lf 105015777091751) (lf 918839884616663104) (lf 105015777091751) (lf 105015777091751)) (node (lf 8120967257) (lf 140749299908620) (lf 8120967257) (lf 8120967257)) (lf 14020088513050675347548)) (node (node (lf 1204243) (lf 819742001653530654) (lf 1204243) (lf 1204243)) (node (lf 1441187619047702576) (lf 1144026463994839116) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 8302034753247350751392) (lf 140753058922600) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 3473695)) (node (node (lf 1843361) (lf 105561169854504) (lf 1843361) (lf 1843361)) (node (lf 8560262142083443769540) (lf 1004407181917274154) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 66528037642281) (lf 7674728333653995716650) (lf 66528037642281) (lf 66528037642281)) (lf 3359067)) (node (node (lf 1062952877965025450) (lf 954876382243618894) (lf 1062952877965025450) (lf 1062952877965025450)) (node (lf 6510223439) (lf 8560036922513145774088) (lf 6510223439) (lf 6510223439)) (node (lf 62129722695761) (lf 1153055657642852412) (lf 62129722695761) (lf 62129722695761)) (lf 954870333990141982))) (node (node (node (lf 11208302727) (lf 1144027568137027662) (lf 11208302727) (lf 11208302727)) (node (lf 4228358187) (lf 1008911877701107776) (lf 4228358187) (lf 4228358187)) (node (lf 1007643) (lf 855771899660582926) (lf 1007643) (lf 1007643)) (lf 14093884496544365527102)) (node (node (lf 1237127) (lf 9298059819944828796958) (lf 1237127) (lf 1237127)) (node (lf 1630403) (lf 123153356292192) (lf 1630403) (lf 1630403)) (node (lf 1892547) (lf 7674638258362913259556) (lf 1892547) (lf 1892547)) (lf 3309867)) (node (node (lf 11611185285) (lf 1144026463994478632) (lf 11611185285) (lf 11611185285)) (node (lf 8634004080183119200394) (lf 140752455139384) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 7315742763) (lf 1153025970023153712) (lf 7315742763) (lf 7315742763)) (lf 3260777)) (node (node (lf 12819193999) (lf 138550008840312) (lf 12819193999) (lf 12819193999)) (node (lf 1008921229322191048) (lf 1153019370268934152) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 66528306159701) (lf 1153049061915164752) (lf 66528306159701) (lf 66528306159701)) (lf 123156241842216))) (node (node (node (lf 2885804043) (lf 139651063988336) (lf 2885804043) (lf 2885804043)) (node (lf 1548461) (lf 9371873840927309676616) (lf 1548461) (lf 1548461)) (node (lf 6510321749) (lf 8781587005880947834894) (lf 6510321749) (lf 6510321749)) (lf 141304291885248)) (node (node (lf 972878685320429704) (lf 9298167906335885885470) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 8412670172896167502018) (lf 936823495659749384) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7315693605) (lf 8707908128071660404772) (lf 7315693605) (lf 7315693605)) (lf 3350935)) (node (node (lf 31339370061863) (lf 864791195556511798) (lf 31339370061863) (lf 31339370061863)) (node (lf 130306960662733) (lf 855758700151930888) (lf 130306960662733) (lf 130306960662733)) (node (lf 13429788193594314358860) (lf 8560136024794692288562) (lf 13429788193594314358860) (lf 13429788193594314358860)) (lf 3178869)) (node (node (lf 7583834161) (lf 9371846809433940754486) (lf 7583834161) (lf 7583834161)) (node (lf 1098997070630109380) (lf 7674728314962298044424) (lf 1098997070630109380) (lf 1098997070630109380)) (lf 8523817079) (lf 918841538581725238)))) (node (node (node (node (lf 1138823) (lf 1135014321366990912) (lf 1138823) (lf 1138823)) (node (lf 134153036513444) (lf 1144014369366868022) (lf 134153036513444) (lf 134153036513444)) (node (lf 1827015) (lf 107756703088652) (lf 1827015) (lf 1827015)) (lf 1040507)) (node (node (lf 3288457229) (lf 1008900885134966814) (lf 3288457229) (lf 3288457229)) (node (lf 12819292319) (lf 954875278705459276) (lf 12819292319) (lf 12819292319)) (node (lf 1843423) (lf 1062946279820984368) (lf 1843423) (lf 1843423)) (lf 3293453)) (node (node (lf 10551960982613777399822) (lf 927841584031383592) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 114912455614661) (lf 1004399484933111844) (lf 114912455614661) (lf 114912455614661)) (node (lf 16577798375) (lf 8781695105466144456742) (lf 16577798375) (lf 16577798375)) (lf 3490125)) (node (node (lf 1053936882281627786) (lf 927851485944463432) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 8781650092566125297806) (lf 6936714436824497684488) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16040943823) (lf 8560226102284798001212) (lf 16040943823) (lf 16040943823)) (lf 3408255))) (node (node (node (lf 4630683653) (lf 1008918479804039244) (lf 4630683653) (lf 4630683653)) (node (lf 9076626847213796245654) (lf 7822347334334842257472) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1777877) (lf 140750105313292) (lf 1777877) (lf 1777877)) (lf 141304224719085)) (node (node (lf 945853788618670227) (lf 7600923336363444011038) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 141300197744825) (lf 9298167932724164952142) (lf 141300197744825) (lf 141300197744825)) (node (lf 827427) (lf 6567788577942053109796) (lf 827427) (lf 827427)) (lf 3195173)) (node (node (lf 319523) (lf 927851479636181032) (lf 319523) (lf 319523)) (node (lf 8560262142083443769480) (lf 1004406082808283184) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 108807751488355205487820840) (lf 8781587021274110623786) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3408225)) (node (node (lf 12819243179) (lf 1008922876307046484) (lf 12819243179) (lf 12819243179)) (node (lf 5436448841) (lf 7674611221371986198536) (lf 5436448841) (lf 5436448841)) (node (lf 13577312605488510992464) (lf 8707800055974254477374) (lf 13577312605488510992464) (lf 13577312605488510992464)) (lf 107212987826206))) (node (node (node (lf 13355835527) (lf 1135023667417153620) (lf 13355835527) (lf 13355835527)) (node (lf 4093992987) (lf 1135012667536048192) (lf 4093992987) (lf 4093992987)) (node (lf 1810635) (lf 1153014972625010702) (lf 1810635) (lf 1810635)) (lf 141304358985919)) (node (node (lf 10671546503) (lf 918821192918990878) (lf 10671546503) (lf 10671546503)) (node (lf 42336097181701) (lf 1144037459111116896) (lf 42336097181701) (lf 42336097181701)) (node (lf 1925283) (lf 7010564478907416199204) (lf 1925283) (lf 1925283)) (lf 3162419)) (node (node (lf 10847144912192706764834) (lf 116555749425192) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 59928820162629) (lf 140752455188542) (lf 59928820162629) (lf 59928820162629)) (node (lf 16846266603) (lf 8560226095687728234544) (lf 16846266603) (lf 16846266603)) (lf 3260781)) (node (node (lf 16040583335) (lf 7527136373262611120182) (lf 16040583335) (lf 16040583335)) (node (lf 696403) (lf 7674674271766769500168) (lf 696403) (lf 696403)) (node (lf 13724936101522781798484) (lf 8781713156148537688168) (lf 13724936101522781798484) (lf 13724936101522781798484)) (lf 13087211560))) (node (node (node (lf 13624500363) (lf 819741997224230942) (lf 13624500363) (lf 13624500363)) (node (lf 1564735) (lf 9298113886230101524552) (lf 1564735) (lf 1564735)) (node (lf 8389369941) (lf 882795691481792532) (lf 8389369941) (lf 8389369941)) (lf 141304157438144)) (node (node (lf 2080595979) (lf 1144001175227334686) (lf 2080595979) (lf 2080595979)) (node (lf 8412670172895966150788) (lf 122607358050316) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15906709733) (lf 6936741474914936373286) (lf 15906709733) (lf 15906709733)) (lf 3506497)) (node (node (lf 57728185999399) (lf 954863188104085558) (lf 57728185999399) (lf 57728185999399)) (node (lf 1062963875027697860) (lf 6124958618387998687240) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 139104127590605) (lf 1153035865762168882) (lf 139104127590605) (lf 139104127590605)) (lf 3375481)) (node (node (lf 1466419) (lf 9371864823832450269238) (lf 1466419) (lf 1466419)) (node (lf 729111) (lf 8781587002582412951560) (lf 729111) (lf 729111)) (lf 8523800631) (lf 107214598504502)))) (node (node (node (node (lf 1335435) (lf 954873085252239432) (lf 1335435) (lf 1335435)) (node (lf 34638441930791) (lf 7822320312737077985344) (lf 34638441930791) (lf 34638441930791)) (node (lf 1630359) (lf 882795691481792524) (lf 1630359) (lf 1630359)) (lf 16980599027)) (node (node (lf 5436219407) (lf 1144008873956327454) (lf 5436219407) (lf 5436219407)) (node (lf 1144019871287656606) (lf 1008918474234003532) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 1843297) (lf 140749837697080) (lf 1843297) (lf 1843297)) (lf 3178773)) (node (node (lf 8191075032088930599054) (lf 100063611633704) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 119311039013061) (lf 1004417077119418404) (lf 119311039013061) (lf 119311039013061)) (node (lf 16040911015) (lf 7674638261661448142890) (lf 16040911015) (lf 16040911015)) (lf 3457359)) (node (node (lf 130303739125925) (lf 1144024268058640456) (lf 130303739125925) (lf 130303739125925)) (node (lf 44535523156041) (lf 8781388844198808289288) (lf 44535523156041) (lf 44535523156041)) (node (lf 17114718415) (lf 8707908141265799938108) (lf 17114718415) (lf 17114718415)) (lf 3539327))) (node (node (node (lf 13221798021) (lf 1135019269370642508) (lf 13221798021) (lf 13221798021)) (node (lf 66524816023607) (lf 9298086860234290741312) (lf 66524816023607) (lf 66524816023607)) (node (lf 761939) (lf 1044949469739221004) (lf 761939) (lf 761939)) (lf 9445872513900345131196)) (node (node (lf 1243039678052057092) (lf 864777997927317534) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 141300197695665) (lf 1008922872280514644) (lf 141300197695665) (lf 141300197695665)) (node (lf 106994141370981130044981282) (lf 8560036937906308562980) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3326245)) (node (node (lf 1368227) (lf 1135017065582231592) (lf 1368227) (lf 1368227)) (node (lf 7181279307) (lf 1044957720908464176) (lf 7181279307) (lf 7181279307)) (node (lf 15638249700) (lf 7674647272159237783600) (lf 15638249700) (lf 15638249700)) (lf 3514795)) (node (node (lf 11879637135) (lf 1144030865128407124) (lf 11879637135) (lf 11879637135)) (node (lf 62128917192777) (lf 6936768480020026228744) (lf 62128917192777) (lf 62128917192777)) (node (lf 1990771) (lf 1153051259730493502) (lf 1990771) (lf 1990771)) (lf 107214597963816))) (node (node (node (lf 1122313) (lf 123156242038880) (lf 1122313) (lf 1122313)) (node (lf 11585104751533024952346) (lf 9372081002112122585152) (lf 11585104751533024952346) (lf 11585104751533024952346)) (node (lf 1728715) (lf 1153019370671587342) (lf 1728715) (lf 1728715)) (lf 9445881521099733975230)) (node (node (lf 12416458903) (lf 8265069173412979130398) (lf 12416458903) (lf 12416458903)) (node (lf 97926681115943859833552900) (lf 1144052852273938544) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 8929278100447367282850) (lf 8560136017098110894116) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3408183)) (node (node (lf 12282290311) (lf 123153356161064) (lf 12282290311) (lf 12282290311)) (node (lf 59928551661581) (lf 140753462091886) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040943787) (lf 1153035865627951152) (lf 16040943787) (lf 16040943787)) (lf 3285391)) (node (node (lf 1071961176731369638) (lf 864791191529979958) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 1728659) (lf 9002839845076273135624) (lf 1728659) (lf 1728659)) (node (lf 16443662549) (lf 1153052362329145452) (lf 16443662549) (lf 16443662549)) (lf 100067102187574))) (node (node (node (lf 1207006482449645572) (lf 927828389891735582) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 35738356211743) (lf 9298167929425630068808) (lf 35738356211743) (lf 35738356211743)) (node (lf 16980386013) (lf 936849882931986452) (lf 16980386013) (lf 16980386013)) (lf 3219847)) (node (node (lf 1269907) (lf 109962706092072) (lf 1269907) (lf 1269907)) (node (lf 13893181639) (lf 122608297689100) (lf 13893181639) (lf 13893181639)) (node (lf 16443613413) (lf 8560081975002093977638) (lf 16443613413) (lf 16443613413)) (lf 3195205)) (node (node (lf 57727649128485) (lf 1135007173199233078) (lf 57727649128485) (lf 57727649128485)) (node (lf 1695823) (lf 7674485120582419595272) (lf 1695823) (lf 1695823)) (node (lf 1135037413930598604) (lf 1153029269094957112) (lf 1135037413930598604) (lf 1135037413930598604)) (lf 3506553)) (node (node (lf 1089971177395601554) (lf 9298086854736732602422) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 974919) (lf 8781695088973470040072) (lf 974919) (lf 974919)) (lf 17114783927) (lf 918839882200645667))))) (node (node (node (node (node (lf 548883) (lf 1008911880586788928) (lf 548883) (lf 548883)) (node (lf 16443138213) (lf 9371900852629469298742) (lf 16443138213) (lf 16443138213)) (node (lf 1827033) (lf 765690004797243404) (lf 1827033) (lf 1827033)) (lf 13872496543863466164280)) (node (node (lf 10671480971) (lf 1144001175226744862) (lf 10671480971) (lf 10671480971)) (node (lf 8523341855) (lf 1135017065582624840) (lf 8523341855) (lf 8523341855)) (node (lf 16980353229) (lf 792723705108496420) (lf 16980353229) (lf 16980353229)) (lf 3350935)) (node (node (lf 120958896832666) (lf 11543642152) (lf 120958896832666) (lf 120958896832666)) (node (lf 1646665) (lf 122607358050324) (lf 1646665) (lf 1646665)) (node (lf 15369543845) (lf 7674701309857208188966) (lf 15369543845) (lf 15369543845)) (lf 3211591)) (node (node (lf 57728186064937) (lf 954868685662224448) (lf 57728186064937) (lf 57728186064937)) (node (lf 100949364644899552838074382) (lf 792721504474628104) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1957999) (lf 7674701321951836094524) (lf 1957999) (lf 1957999)) (lf 3391869))) (node (node (node (lf 872488965) (lf 109964249923656) (lf 872488965) (lf 872488965)) (node (lf 101717107957927) (lf 9371846814931498893376) (lf 101717107957927) (lf 101717107957927)) (node (lf 5973385289) (lf 846773490995822604) (lf 5973385289) (lf 5973385289)) (lf 68727732084797)) (node (node (lf 1225023082331226124) (lf 7822239229252087496734) (lf 1225023082331226124) (lf 1225023082331226124)) (node (lf 35738222010417) (lf 1135019264605814860) (lf 35738222010417) (lf 35738222010417)) (node (lf 1585320401457315920) (lf 140750643003460) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3359007)) (node (node (lf 15100813471) (lf 954868679756480552) (lf 15100813471) (lf 15100813471)) (node (lf 128106595131529) (lf 1004407181648838694) (lf 128106595131529) (lf 128106595131529)) (node (lf 66528037642341) (lf 7674701312056231444522) (lf 66528037642341) (lf 66528037642341)) (lf 3490133)) (node (node (lf 130304812884133) (lf 112161729740876) (lf 130304812884133) (lf 130304812884133)) (node (lf 62127843434569) (lf 6936723444023752441864) (lf 62127843434569) (lf 62127843434569)) (node (lf 62129856913489) (lf 9003074060844199149628) (lf 62129856913489) (lf 62129856913489)) (lf 878307491057238046))) (node (node (node (lf 2617434119) (lf 1008919579315667022) (lf 2617434119) (lf 2617434119)) (node (lf 12953526455) (lf 9298113881832055013440) (lf 12953526455) (lf 12953526455)) (node (lf 679963) (lf 140753326931980) (lf 679963) (lf 679963)) (lf 2089087)) (node (node (lf 3691241495) (lf 8265042151815214858270) (lf 3691241495) (lf 3691241495)) (node (lf 581699) (lf 1144030862041284692) (lf 581699) (lf 581699)) (node (lf 1876131) (lf 8560054952304818077732) (lf 1876131) (lf 1876131)) (lf 3162411)) (node (node (lf 1315106069458231330) (lf 112157702848552) (lf 1315106069458231330) (lf 1315106069458231330)) (node (lf 13758980235) (lf 1004406083345154104) (lf 13758980235) (lf 13758980235)) (node (lf 1925227) (lf 7674692308155511570480) (lf 1925227) (lf 1925227)) (lf 3178857)) (node (node (lf 12819194023) (lf 11543707760) (lf 12819194023) (lf 12819194023)) (node (lf 123709085573325) (lf 6789203534629336137736) (lf 123709085573325) (lf 123709085573325)) (node (lf 9224480056519836713138) (lf 1153052359644790852) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 112163272884264))) (node (node (node (lf 1138699) (lf 13087211632) (lf 1138699) (lf 1138699)) (node (lf 1581245) (lf 927851481917931592) (lf 1581245) (lf 1581245)) (node (lf 2056347) (lf 1153029266276384782) (lf 2056347) (lf 2056347)) (lf 141304359002305)) (node (node (lf 118757994446984) (lf 9298113863140357341214) (lf 118757994446984) (lf 118757994446984)) (node (lf 125907571875973) (lf 1004407179635572744) (lf 125907571875973) (lf 125907571875973)) (node (lf 7047258149) (lf 8707800041680603316260) (lf 7047258149) (lf 7047258149)) (lf 3178813)) (node (node (lf 31338833174565) (lf 139646433361960) (lf 31338833174565) (lf 31338833174565)) (node (lf 130305886871749) (lf 792708304429219848) (lf 130305886871749) (lf 130305886871749)) (node (lf 13429788193594314408036) (lf 1153051258790969392) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3482023)) (node (node (lf 4362477609) (lf 7822320307239519846454) (lf 4362477609) (lf 4362477609)) (node (lf 102762974726248130400632852) (lf 7674701293364533772296) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 1135041812513980628) (lf 13087637624)))) (node (node (node (node (lf 1204357) (lf 105564055994432) (lf 1204357) (lf 1204357)) (node (lf 16443220133) (lf 9371954895824997842998) (lf 16443220133) (lf 16443220133)) (node (lf 1728711) (lf 1071934784021839884) (lf 1728711) (lf 1728711)) (lf 2056315)) (node (node (lf 13892837519) (lf 918828892587393054) (lf 13892837519) (lf 13892837519)) (node (lf 140200686117047) (lf 8265069198701746569292) (lf 140200686117047) (lf 140200686117047)) (node (lf 778319) (lf 801737501433020464) (lf 778319) (lf 778319)) (lf 3195149)) (node (node (lf 1302559) (lf 864791188308672552) (lf 1302559) (lf 1302559)) (node (lf 99135164195684672269221896) (lf 17181696160) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 7449927719) (lf 8781587019075087368230) (lf 7449927719) (lf 7449927719)) (lf 3293515)) (node (node (lf 1342130965958639626) (lf 1135012670757371968) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 131405666967695) (lf 6272631650169745866760) (lf 131405666967695) (lf 131405666967695)) (node (lf 13503584176538450182222) (lf 8707746011679214305340) (lf 13503584176538450182222) (lf 13503584176538450182222)) (lf 3539325))) (node (node (node (lf 2483134469) (lf 954875282128011340) (lf 2483134469) (lf 2483134469)) (node (lf 105015642841255) (lf 918839885153534016) (lf 105015642841255) (lf 105015642841255)) (node (lf 8120901705) (lf 140749434142732) (lf 8120901705) (lf 8120901705)) (lf 14020088513050675216444)) (node (node (lf 1812111379) (lf 9371765731446508404766) (lf 1812111379) (lf 1812111379)) (node (lf 1441187619047669808) (lf 9372081008709192351820) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 9445746397716005191840) (lf 140753327358060) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 3490079)) (node (node (lf 15101075617) (lf 1135012667535654952) (lf 15101075617) (lf 15101075617)) (node (lf 7969930299079227113608) (lf 140752455024682) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 62129453998121) (lf 1153029268155433002) (lf 62129453998121) (lf 62129453998121)) (lf 3391835)) (node (node (lf 1062952877763674276) (lf 113261241303118) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 7583965263) (lf 8781397851398063046664) (lf 7583965263) (lf 7583965263)) (node (lf 62129722695729) (lf 7674728344649111994430) (lf 62129722695729) (lf 62129722695729)) (lf 1008895937332641822))) (node (node (node (lf 13355786375) (lf 1008922877850550356) (lf 13355786375) (lf 13355786375)) (node (lf 4228358171) (lf 9298167925027583557696) (lf 4228358171) (lf 4228358171)) (node (lf 104576584825608356753915930) (lf 1044923084010487822) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 14093884494345342271550)) (node (node (lf 1499287) (lf 9371846796239801221150) (lf 1499287) (lf 1499287)) (node (lf 1663171) (lf 1135030259722092640) (lf 1663171) (lf 1663171)) (node (lf 1892515) (lf 8560081973902582349860) (lf 1892515) (lf 1892515)) (lf 3326251)) (node (node (lf 15369347237) (lf 954876376337989672) (lf 15369347237) (lf 15369347237)) (node (lf 1679437) (lf 936853181668393022) (lf 1679437) (lf 1679437)) (node (lf 7449960491) (lf 7674728336952530599984) (lf 7449960491) (lf 7449960491)) (lf 3342697)) (node (node (lf 16040583339) (lf 139649520484472) (lf 16040583339) (lf 16040583339)) (node (lf 123159329751244) (lf 6936804508817045258248) (lf 123159329751244) (lf 123159329751244)) (node (lf 68727597867093) (lf 8781713142954398154832) (lf 68727597867093) (lf 68727597867093)) (lf 123151745310760))) (node (node (node (lf 10403045515) (lf 138551552344184) (lf 10403045515) (lf 10403045515)) (node (lf 16980091053) (lf 8265096218100487585864) (lf 16980091053) (lf 16980091053)) (node (lf 6510321741) (lf 1153035863346249742) (lf 6510321741) (lf 6510321741)) (lf 1157564759124213952)) (node (node (lf 118759605141640) (lf 9371954882630858309662) (lf 118759605141640) (lf 118759605141640)) (node (lf 7822338331541218279556) (lf 1004417075240370184) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7852564549) (lf 8781695104366632828964) (lf 7852564549) (lf 7852564549)) (lf 3375425)) (node (node (lf 26940786663433) (lf 900819992575541302) (lf 26940786663433) (lf 26940786663433)) (node (lf 130306960629957) (lf 936823494652559368) (lf 130306960629957) (lf 130306960629957)) (node (lf 139104127639757) (lf 1153024870645727282) (lf 139104127639757) (lf 139104127639757)) (lf 3228021)) (node (node (lf 1369155863667154984) (lf 7822338321638029361206) (lf 1369155863667154984) (lf 1369155863667154984)) (node (lf 1098999269653364932) (lf 1153029265873731592) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 8121147495) (lf 927848737836482614)))) (node (node (node (node (lf 1204359) (lf 1144019869408149568) (lf 1204359) (lf 1204359)) (node (lf 134153036562596) (lf 1144014369366933558) (lf 134153036562596) (lf 134153036562596)) (node (lf 2023647) (lf 96767761055756) (lf 2023647) (lf 2023647)) (lf 1007731)) (node (node (lf 5435940877) (lf 94568604106782) (lf 5435940877) (lf 5435940877)) (node (lf 17114325175) (lf 954875279242330188) (lf 17114325175) (lf 17114325175)) (node (lf 1827023) (lf 1071953479075741744) (lf 1827023) (lf 1827023)) (lf 3326221)) (node (node (lf 10551960982613777367054) (lf 954863182198259752) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 128106595147973) (lf 1004403882979688484) (lf 128106595147973) (lf 128106595147973)) (node (lf 15638257863) (lf 1153049059096592422) (lf 15638257863) (lf 15638257863)) (lf 3359055)) (node (node (lf 97318390292645) (lf 109962706419784) (lf 97318390292645) (lf 97318390292645)) (node (lf 8781650092566125265038) (lf 7010501413119470108680) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 140203773452495) (lf 8707800054874742849596) (lf 140203773452495) (lf 140203773452495)) (lf 3441023))) (node (node (node (lf 4630814725) (lf 112161125695564) (lf 4630814725) (lf 4630814725)) (node (lf 9076653869361651826838) (lf 8265069192104676802624) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15101272265) (lf 936853181466918924) (lf 15101272265) (lf 15101272265)) (lf 141304224653533)) (node (node (lf 151734014066692) (lf 7822284265248361283614) (lf 151734014066692) (lf 151734014066692)) (node (lf 141300197744817) (lf 9371954909019137376334) (lf 141300197744817) (lf 141300197744817)) (node (lf 876647) (lf 6936723459416915230756) (lf 876647) (lf 876647)) (lf 3227941)) (node (node (lf 352291) (lf 954873077803057192) (lf 352291) (lf 352291)) (node (lf 8560262142083443753096) (lf 1004407182319927344) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 108807456308923179341512744) (lf 1153035865225297962) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3440993)) (node (node (lf 11879669903) (lf 116559776186452) (lf 11879669903) (lf 11879669903)) (node (lf 62128917192781) (lf 8560054936911655288840) (lf 62128917192781) (lf 62128917192781)) (node (lf 13577312605488510795824) (lf 8781587032269226901566) (lf 13577312605488510795824) (lf 13577312605488510795824)) (lf 107212987891742))) (node (node (node (lf 11208417415) (lf 1144030866671910996) (lf 11208417415) (lf 11208417415)) (node (lf 8254890027) (lf 1144019866925006912) (lf 8254890027) (lf 8254890027)) (node (lf 2056413) (lf 7010555459613533536270) (lf 2056413) (lf 2056413)) (lf 141304358953151)) (node (node (lf 12282224791) (lf 918821193455861790) (lf 12282224791) (lf 12282224791)) (node (lf 46734412128261) (lf 9372081019704308629600) (lf 46734412128261) (lf 46734412128261)) (node (lf 1990851) (lf 7010591500505180471332) (lf 1990851) (lf 1990851)) (lf 3195187)) (node (node (lf 10847144904496058220550) (lf 1135023662652096552) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 44535388872717) (lf 140751447679056) (lf 44535388872717) (lf 44535388872717)) (node (lf 15906726091) (lf 8707800048277673082928) (lf 15906726091) (lf 15906726091)) (lf 3309933)) (node (node (lf 16040386703) (lf 7600923349557583544374) (lf 16040386703) (lf 16040386703)) (node (lf 1745107) (lf 8560117987306438590472) (lf 1745107) (lf 1745107)) (node (lf 13724936103172250566740) (lf 1153051262549065832) (lf 13724936103172250566740) (lf 13724936103172250566740)) (lf 138549404860456))) (node (node (node (lf 909820593553129611) (lf 864777994169024542) (lf 909820593553129611) (lf 909820593553129611)) (node (lf 4362592311) (lf 9371900862525073948744) (lf 4362592311) (lf 4362592311)) (node (lf 8389369933) (lf 936845484885409812) (lf 8389369933) (lf 8389369933)) (lf 3162371)) (node (node (lf 253979) (lf 1134993975838441502) (lf 253979) (lf 253979)) (node (lf 1630279) (lf 122607894986764) (lf 1630279) (lf 1630279)) (node (lf 16443580645) (lf 7010528451209908797478) (lf 16443580645) (lf 16443580645)) (lf 3522881)) (node (node (lf 57727112241161) (lf 1008906383632629814) (lf 57727112241161) (lf 57727112241161)) (node (lf 1062970472298815690) (lf 6493893499862860808200) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 139104127590573) (lf 1153024871048380472) (lf 139104127590573) (lf 139104127590573)) (lf 3408249)) (node (node (lf 11289920813158002606098) (lf 7822347328837284118582) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 680007) (lf 9002947931467330224136) (lf 680007) (lf 680007)) (lf 17114783987) (lf 1135014320695902262)))) (node (node (node (node (lf 1597579) (lf 1008916274136809507) (lf 1597579) (lf 1597579)) (node (lf 34638307680295) (lf 8265042170506912530496) (lf 34638307680295) (lf 34638307680295)) (node (lf 2023575) (lf 140748494503948) (lf 2023575) (lf 2023575)) (lf 16980599019)) (node (node (lf 3288440841) (lf 7084369466302363254814) (lf 3288440841) (lf 3288440841)) (node (lf 1581121) (lf 1008918474770874444) (lf 1581121) (lf 1581121)) (node (lf 12986944728738600517712) (lf 140750106132540) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3195157)) (node (node (lf 8191210140627843104918) (lf 1135007169977434152) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 128107132035269) (lf 1044957720103157796) (lf 128107132035269) (lf 128107132035269)) (node (lf 16577781927) (lf 8560090984400371990570) (lf 16577781927) (lf 16577781927)) (lf 3539279)) (node (node (lf 130304812884139) (lf 927853684967718988) (lf 130304812884139) (lf 130304812884139)) (node (lf 53331750412365) (lf 1153011673687425032) (lf 53331750412365) (lf 53331750412365)) (node (lf 1144045712696983758) (lf 8781695117560772362300) (lf 1144045712696983758) (lf 1144045712696983758)) (lf 89620801191966))) (node (node (node (lf 107763146489989) (lf 1144026466477916236) (lf 107763146489989) (lf 107763146489989)) (node (lf 66524279136297) (lf 9371873836529263165504) (lf 66524279136297) (lf 66524279136297)) (node (lf 761931) (lf 1062963868517138444) (lf 761931) (lf 761931)) (lf 9445872513900345000124)) (node (node (lf 151738241949700) (lf 9298023791147809767454) (lf 151738241949700) (lf 151738241949700)) (node (lf 141300197630113) (lf 1008922872817385556) (lf 141300197630113) (lf 141300197630113)) (node (lf 1892581) (lf 8781397866791225835556) (lf 1892581) (lf 1892581)) (lf 3162407)) (node (node (lf 1400995) (lf 1144024264971190312) (lf 1400995) (lf 1400995)) (node (lf 5167996939) (lf 1062946276331118640) (lf 5167996939) (lf 5167996939)) (node (lf 128108541542600) (lf 8560090987698906873904) (lf 128108541542600) (lf 128108541542600)) (lf 3539297)) (node (node (lf 16040468647) (lf 123156845953120) (lf 16040468647) (lf 16040468647)) (node (lf 6510223433) (lf 7010555456314998652936) (lf 6510223433) (lf 6510223433)) (node (lf 7852679219) (lf 8560226106682844512324) (lf 7852679219) (lf 7852679219)) (lf 105564055535656))) (node (node (node (lf 4899282953) (lf 123158389522528) (lf 4899282953) (lf 4899282953)) (node (lf 11585104751532353863706) (lf 7822338331533634011208) (lf 11585104751532353863706) (lf 11585104751532353863706)) (node (lf 2056403) (lf 7674692289463813898254) (lf 2056403) (lf 2056403)) (lf 9445881521099197104318)) (node (node (lf 12416458889) (lf 927828392173748254) (lf 12416458889) (lf 12416458889)) (node (lf 117111747322053) (lf 1004392885984198664) (lf 117111747322053) (lf 117111747322053)) (node (lf 1876069) (lf 1153024869706203172) (lf 1876069) (lf 1876069)) (lf 3424567)) (node (node (lf 15503646887) (lf 1135030259721961512) (lf 15503646887) (lf 15503646887)) (node (lf 100344827939109294114947140) (lf 140753864745076) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 15772246187) (lf 8707908134668730171440) (lf 15772246187) (lf 15772246187)) (lf 3342703)) (node (node (lf 1071953479747289230) (lf 864791192066850870) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 1744981) (lf 1153022668803866632) (lf 1744981) (lf 1744981)) (node (lf 139104664461525) (lf 1153055660864077932) (lf 139104664461525) (lf 139104664461525)) (lf 107214598930486))) (node (node (node (lf 1171471) (lf 1008893184392364062) (lf 1171471) (lf 1171471)) (node (lf 69823350956087) (lf 9371954905720602493000) (lf 69823350956087) (lf 69823350956087)) (node (lf 1843421) (lf 140750105313300) (lf 1843421) (lf 1843421)) (lf 3227907)) (node (node (lf 1269899) (lf 112161729380392) (lf 1269899) (lf 1269899)) (node (lf 15503794375) (lf 17181696012) (lf 15503794375) (lf 15503794375)) (node (lf 15906676933) (lf 6789203551122010554406) (lf 15906676933) (lf 15906676933)) (lf 3227973)) (node (node (lf 31338833158153) (lf 1144014372453990454) (lf 31338833158153) (lf 31338833158153)) (node (lf 100949364644900102929465414) (lf 1152999579059339272) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1135037413930598572) (lf 8560226100085774745656) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 3539321)) (node (node (lf 12685090995) (lf 8265096208204882935862) (lf 12685090995) (lf 12685090995)) (node (lf 581655) (lf 1153049057083326472) (lf 581655) (lf 581655)) (lf 16577781943) (lf 918839888039215168))))))
set_option maxRecDepth 524288 in
private def p25186 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x94471b8bb48c4f1e0436a44e9839e2fd225ac6d90ee61b2a107c5490a16159c25e87510f021d020d3c24b17cd068631e84570c89066e05d8be1041e2fdc0d08bc1054e2dbc0d3819b096612d42778bed007a38d40ce8bb500d6063c36386790d1a1a743738b8516de01ac2808be117ee00b4132807d0c4a189a0cdcaeb03422f041078bf703362e1401e8bed07c618ac5f884e90c4a069c280867d02da14e45d5467d807a0534481858309020fba315c1870c06053448445398a3214f20cdcb6f034e066c0ce8bb500d604dc28080bb17c2083c5fb84e90c4a2e14016824d04aa14e40c786c70cf21a3434e807d0c4f0d3c2be8b6f170a00b426980bf07be0f8c17a8bec8a732f9c5b78b85005a02ec5f0806b041e2fdc2748bf90c56189c31281a70a0215845768ae9096e151c2a7855117ea113c32c872d0e5e15f43458689069e1d843ca807d0c9a1a3c348867d0d021d2435080bf03422f043b685cf060e2b6c2da81870a7113a60d3850116de06845e080bb17c20a9c1078bf709d2066c0ce8bb5170a04dc035802d04ca1b9c37486eb0cf21a0434286c70ede1a4c0c7807d09760d3c2ea83df07c62fb42b6c2cb05e913a60d08bc101762f84153820f17ee009401e8bed170a0b141f182650dd21a0437f876f05b639342eb41a78ada00f4165820f1c7e053c0d3834f05ea39642198aeb1c89069e0d08bc101762f84153820f17ee2fcc3148e3f029e13a413286eb0d0a1d540d3456d97da2dbc5f9820f17ee06845e080bb17c20a9c7208b84834f069c2b64e698e0239763ae87709c830d7401882c50c5213a41f1826505ba38ec3744e3f841e2fdc71a8bed170a0f8c71f46e383aa2f9a0d3c5af1bc639845f8419b83422f0409d815109f614045f88bf30b5e061c48340bb840a2f245c2820f17ee04ec5b7802d033638d45f682c509de0f8c05d82dd034e0d745f985010ab205440068194834f2dbc0cd8e3517da083c5fb8b85005a0f8c1028bc901622ed4720806b170a08145e480b1041e2fdc2df813904122f5436386d5031e07dc72e854f04362f9c5fa81d5175502ee05887010d0a1a8c05d419b970a00b41028bc90162083c5fb85bf027208245ea81a10336069c0a6814f176a2fcc2a6806b09d2063c36386cb0cf21a0434e87510db207dc72e821b17ce2eac371834f06ba2fb416582f507be02ea371cbf30ad207546f1420f841e1b8a2c2c1cd0b09399e3c186d0841f083c1038bc91c6f06845e0824b17ce0734715420f841e38dc5f04e658cf21b1c0c7475997ea07645be46878d0e1d62731c7810d7d3986289853c9cbf055c0228b7c8d871a04361437b8d821e0c36441a183420dec0d082b71cbb093412c8bc9040a2f82720c6790d3a02f215bc1b3176906860d08bf70dc639045f381a117ee092c15b4e4183422fdc1078be1036a38de5da82071c811b8e1078be08a6b1b543c086e2856f081c5e441a19756068471b8bd50a6a08745f38bf9056e07ca72dce510d193966165803d0a0e0bc272bc1c116f9395632c86728edb0f7c1f18bed0ba70b2c01e850705e514d65d58b85034238dc5ea8e3517da0b14277803507c6174c5f886030a1a05d43b685d70c4a395435f86790df61d1c16e8535069e15942c18bf29cab2f540ba850d1c9f04d40aa476d82ea143409a876d0cf21afc0aa45d3970a068471a8bed07c617242e98e3f96de2fb45758bf306ea0d744d0848507dd174e0d08e3517da13ec2e98bc9027605445b7800d09de393c5da806b1c7e0d3c2c08e53899214f2728c7810d8d393e2ac81948ba704d45c281a11c6e2f5405885bf043607dc36a86790df61db471a8bed058a13bc01a83e30ba60b6c726c603060e150c5f8437b83762f9a1bac37b08aa0dd2724c43b0669390e705810a8343390c5f6850703462fcc0d08be116de065c5da814d04a22f241038bf709d22fdc3148b85005a01ac2a68aeb1c9215ac725c07d0eae1a5639886949c930b2c1a782f105ea391e2198e45890a0faa721cb6f032e2ed403581a317e606845f084eb06ba38fc720c251179138fe01882c5040e2e145fb83e300fa0b7471ec6911c771dcc37f4e3980d601f271bc20104122f245f0825104962ed40da8be69c6b04ec01e850702a138ce3a98e318ee61ada717c4ed0066052a716c55f00ea06523a1c6810e8612f2715cb6f0b0b02545be45838b0613042c24e29826e01140ab4e278d3238963c986a69c47100c355877b0e553886021850d02ad387e484852f13313876136814d042d386e2f68e198c16385e1578e158ef21dec37945458a8a21e4465852d11911c2e3b3870a9c2707fc08645458a8a220c29588808a8b14bc29888f08a87151425f85429c2305c40b28b9a9c1f03ec08e4afb86460c5c210433795f62bf42104331866e10241984e0d887603aa705c0fd01fe008a704c43b01d9381e39a8e058f121c8a701c7890e6938061a5839887f710041fd864a9bff125c17e8343078a0e4a6fec49507920bf41cb4dfb892603dc30a8115081b192c077c6af0e7a1e6a072c0ef081a0392039c073032937e62a685669bef15bc2ba84dc9beb15c42bb84dc9be7048c6f54df184fa379a6f7c5a70b4636726f6c48d084a11b42514deb81f6047a6f4c46f077212926f3c0c70225379623783b906c1378e5fa8bf30b4a2f026f0c1330291) (q (ReplayFast.packedGroup 6 0x75c5d5821d17ce0adc5da81cd09d22df215bc21d17ce075c5d5820f0d661e040028bd501762e640038bc102f20f842588758843b075c5d5820f0d661e0436386bf000a2f5405d8b99000e2f040bc8133043a18ac0aa8153176a12dc34541d7841e1acc3c086c701762e640038bc102662dbc04a8b7d03ae07245fa8bb50a9e0ada107c00517aa02ec5cc8007178205e40d24007800e06d45da820f01762e640dd81c109662eaa15fc1c30cfa02ec5cc8133038219ea15cc6450d6d0ade035818e841f00145ea80bb1732059c5d5818117e2083c29c8bf2828f1e0435981a4800f001c5c582bf17f1001e0a38be117ce00145ea8007054202ec5cc88fb02ce093415b8baa828f00140a38bf305722fe229cc4f50a710ae615c863901ca04b433a4147828e083e05d8b99000a2f540998167175606f45be81b3176a1534036818f0d961dcc35b8e2f1709051e05d8b9909da2f9c0028bd50266051c35987810d7e1b1c1078bb50a9a161410e8bab037a19ee28e8b7c8b0b02ec5cc8133031e0004036815316fa06f45d5420f800a067c5ea4007800e00145ea80bb173204cc2c2820f176916160028bd501762e6433d8585175519ee5f081bb0d0916f65fa8b7d05eb153c28e41a581762e6409981a4800f16f45d582f5176a06ec00345bd85ea2ed40028bd501762e642c2c1670b0a0704259cb7d0963011409984b302ae12c425b814701f21472259c1330d7e1b043c087830d661b240a384b30a3916165f380070db106962c28144800f02ec5cc8133034a2fcc0038b6e8aff0144210451d80da063a26fc6a30eba1ae217ac00517aa02ec5cc8133041f06645f98b6f09da00bc0a586b30f021afc0cfc0bb173206cc0da8bab17ce059c31540f99ca21aca05ec7310e0502ce73186b2815b04cc0a540078a9a01ac73284de800b001405d8b990266080c5fb84f1170a00cc0a586bb0e621c0c35c875d0d461adc3b986910ea607fc5f0814115d62bbc5b7819f175603e40b58bf1041e07f40078021015a02cc05e83df07c62fb400384f905e62bec114c51509b9001e2608007069e0bd2107c0bb1732080c5fb84f1170a00cc5758aef045208ac2a1830715f614720cfc19f037606cc5f3824d176903e65c281ff01762e64099820317ee13c4019814b0d661e0435f819f01f2083c28781b917e9083e05d8b99026606dc72f40f996de1b1c35f8be101762e640998bb500d6063c25b824d1c52395c5f340078a8e02ec5cc84f100fa01ac5da85590d1100160cf8b8503fe2f841018bf70afe02ec5cc813309e200cc0a586b90eba15045f88bf9057a16f4351867b000a2fcc05b800703e606bc0dc8bf50b42083a023c301004500165b78b8504062fdc05d8b99026613c4019814b0d721d743b885bd033e07fc5f086a3098613442bf81fb0d6e1dcc2a08bf10cf617541f18bed07be135c26586910d661e0436386bf047207d40a080b7000a03e403e834f0b020bd40cc800b176a058c12b824d175605ac023467b81762e6401985cf017d15fe2de84d1098602ec5cc813309e200cc0a586b90eba1dc435b87730d221744312862917e615f42bf834f03322dbc71c8bb48a83132c261853c833f050405d8b9902662bac5778bc1033e05940be8bab17e2089c28c8163002e015c0fe8203098617145c28bf7006613c40a586bb0a821cc41838afb0e0614765f682b5858a0f8c16d419f833e089c0a0851d0dc6005c02981fd16fa07fc2618be1056a1acc3c086c70cf62ed429e86d08a3b2f040cf80bb173204cc28e851917ea2fc436881ff0b52139c5da814717c21a3c3598be70f02074c3638b7d0cf701b433d46e3833e089c0a081628da32fc45e0819f0396071c5fa8be70b5207fc5f0868f856a0a8c35a8e6703dd19ee05d8b990266063c2a7824d0dc62fd20cfc19f0f021acc15ac0bb17320ad41018bf68b0b02ec5cc856780662e1215ac13309e2051a0cfcbab047207d40a086bf0d8e07fc1018b8517c22fdc0cf8bb504ae093412a8be7008e18945fc82b509772fd41f0c50f0a9e1a3a15ac2b50cb219b2023c0bb173204cc01981450d721d743b884f115da2ba42b3818f096e12ec2a8815502ae17442ea80470be20f84110844f0dba1e24397456780d62dba0cfc0bb173204cc5f08033028a1adc3b9875309e2067c2ae85590cf6159a0cfc0bb173204cc5e08be10066051435b87730dd21a4435a87830da22dbc04a8b7d00e206542c281b103a22f9c5fa82a30a1e07bc0ab85a900022fc427a819e8acf2fcc5fa8de30a92159a2c2c5851781067e05d8b99006607340ca8be7033e2dbc5f082a304ca01f4312834f0af9137e35980bb173200bc5f3813309be2eac0a5814509da05945f98bc1034a1b661268be08dab10cc21044df8d6602ec5cc802f0daa2fc428c80bb173204cc0a584df0a791b5635980bb173200bc09984e70295016602c81628d271dcc3a5468f826e1afc36381570d1700040c7468997e618a42b54685849a2f9a340c6cb0d8638a233ec54f17e919ee3148bf28cef19dc00444e98c5601145f384e902ad19e633d80088c8b1dcc374463d826a05540ab821f008a2f9c0e68b7c89d3143c274462b826a08740aa81530a1e01145fa81d116f90b7616284ef07c60b721b7c6a10ee61a420cdc36f06ce11a205dc0bb17c2066c5ea82011792) (ReplayFast.packedGroup 6 0x3ba1f0c48d085a11c41f040ef855204ac07746af87ae391a077c6af120a11fc24a872310e60aa447c8439095e03bc07881068d5f1c8c43984930d5e242c484842d08e2128c39987930d4e23fc083849311f203c471f48ff88b2040a391c2a9024a1c8c72089048e4703ec1548125020e2424216848d0d5e242c23884a30e761cf43be87350f121c8c154812511f217c42428489120623fc1ea85cf07ca1824169823911fa032c21d80e89c8b0f5416983e48db71e4c36d4e41855237ae23f80fb0936032c21c8deb095e0acc0834bc9890a041a357c2a902561aba5ccc5930ded1abe15486af120a125421c8bf68d5f0aa4357890d0cce186c1498873055223e4141829119451abe24682a904d6122c5e48873020e23e414480f11bce1abc30a8b9897930aa4135848b15df03ec08347298f261ca420146f78bee17ec26e4293824a12645778293083e197231cc27d0c721dba154c2a9025a1bdc4824b6f87ae391237bc2a911f623e4091887304fa242411e848d085a031c33e82af03da241a322c44d0c891b6648186b787ae10d41f542a991f223ec154887304fa124c484823d0db2242c35b80f11be218e635382630c711ade36c86b7120a10e423f88f911f60aa4439890b1792242411e85f116de1824214890307ae041c1f5820b0ded2dbe3ba87930d4e1dba36cc6b7120a125421c847f095e0aa443988f911f619945b746b791f223ec154887304fa031c2498909047a10b433e82ab0d6e1b626f9c5cf12051ade47c88fb055221cc13e8909047a124c063842d0cfa0abc2f8848b120e1adc0788df10d4e1e4c3ba87330c1616cc25346b791f623e4484823d055221cc13e8493018e10b433e86b705551bde47d890703e607b464846b58df21bda154c49b11f6032c6f586b508fe10e425782a9053619b235ac6b512091a2e39d82630d151ad6484842d091a126c0658deb04ea03ec47c88fb047a378c485847104c61ad26f1c48b04e2041a5e4c9090b92173c5e4471d8f3219ae3b3871c8553032c24d8df304ea23e448480fb0be2199448689070cd61e443c982a88d6f0984083466b892209d46f142a983da23e4484823d0dde0aa413086b681df19a4335890d01de242a71fc2831bcd38de30d865c9c57178c241863e81df124c14480ee9c07192c34484a29bc718543254bf78cd62fda6cec52b0aca36726efc66517ef11f42574bf5885e2fce295860a97db013c032428d81f60a3224fc42b077a127a5e4c77112052ed61fe8310975712442fa82850c9503be30880ef1bcd2e6639e879b0c892e2e21583bf09411ba637786f50f261cf4353873b0dd2044a358c6f90d611b7e3bd86de970b15946ef4b7d88fe1dc25b7c90d0c2a1dbc077c0ef0c89069e0d381128d171a2c155467d8dde1bd43c9873d0d4e1cec0898443094518f613f863d0cf9067e0cf879095df12641498dea8d7f1afc3534aed8c46188426e4aeb8d5e1a2c1564ae987ae12041f5477187ae0faa3b7c0c70b091db6238848d0dde1ccc3c282ad094a16c4318475986720de23aac48b0e9709c431f47498e7a1cea35ac6b509451c0e18084208dcf1bbc37346ff8a2613d429f46eb8b0e16e2374c3f509451b9e13182ac8dc7164c2cc84dc8db3098c48546d788e237b4368c7350f121e1c364c61304c618ba363c48b0c8112ee24884ba8d7f1e4c399428d89360a3406b811e8977128c39987930d4e1e4425d46b7825a11fc08346b585561a3e39d868b8e7a1bd2344c7330d0b1e4c3c8467d892217d413f864a8cf71ccc6f64645892217d4144864a8c7b1e4431cc7930dde0aaa0a9c281092611c40a984e90f0e0fcc3c48735094518ae17e8334857f0afc31745bd8f121e1a2c2c49304f203dc089456787aa10941f385219c0e37b2274c4910c22054c32587870f121e5225dc1130802192a259c0cb01d10f8631784a3057f380c3c342b78c2618ba10ec73d0d5d083e30481d78e761cf43be41a785560696353819f8f261bba0aac0cf0bfa08ca0a9c6110c5d052601b8148829710cc24283e8828f120416f83e880b304f42908058817713d429e4007828e00165f38005179209645da80070392052c7158bc0800f051c5f38005179209645da814b178202ec5cc81331756087c0b2815316fa07445fa850f000e05520a9c14b178202ec5cc8bab02ca00145e4814717ce087c0998045000e054a0a5c14717ce00145e480bb173204cc0a58bf70b7e09645da81b7036606e45be8bab17ea011410f850f02b61b043c186d703ee02c45c2414b828e2f9c0028bc902961e0c35a8259176a06cc5d5824b17c2082c5ea80bb1732059c0d2414b8d82052c5ea820b034d052e0a38be7000a2f240cf814a834f2f840028bc9028e069a0a5c2591769051e0a3814b1769051e0a380bb173206d40e38bc102ca2eaa0a5c14701762e64099814b0ee61b2c15f8bc102ca2eac0ea81d30b79052e0eb86b701762e6409985670295075e0a38005179202ec5cc84f117ee09445f0820f178205e40eb420f828e02ec5cc81bb1756059c0ebc20b17a9051e05d8b990266051c5d581c703aa074c5da8bf516fa0bd436587730d6e06920a3c147176a02ec5cc81a509621acc5be878103b212ea0a3c0051792073c5fa850f0c7a001e0a386be800b02ec5cc8133000a2f540038bc102f2083c35987810d7e))) (q (ReplayFast.packedGroup 6 0x185414182249c5f0cec1c04e2188960e02708c4e71bc1380e23685cf1bf7128470383e697170fbc72c82168f272e2c30247838e5a1e0c3c982d10b920fba6f5c6770d3937a60eb84a697170ff418647938a5618323c4ce250e66129a3c1c7090e5a14ac18683fd0c151e0630d865a8ef70cec1bf47798b120dfa3b9c03b07d11d9e06c804f809e10823afc0d300451d762478e8a8eb712346f446f188e21bc233ec48d0cf91ba624686e88e9f03dc7364745884e380a2b3c46d0acd1d060958dea8e7b0a1c6fd4731891a2e2a0a4c4f30291147609a851c82df05bc708472f82ee3882325c1331c5d04562498114894f123425341f7827207da0abc13502ad056e09a815a831f04dc0c742d9858a0b6216dc2c505b50e06247838087cf0f541f343e587aa0f92252c48d09491246248864a8233124c08c41118926044208bc493022d1936248864c8c9312443244651892219421c3c48f070d0e16247838486ff123c1bf4383891e0e0a0a2c13302891c3639e870c8cff1dcc33f46a18ee61a8233cc7830cf11bf63c186fc8d3f1e0c34f47138ece1c4a201c77b08051cb63bd87788d071e2434147118f121c42227c793089d1b963c986e48ddb1bb43af472b8dda1d3a382c6ed0e090d0639883408d471d7435144bd8f0212f233bc7810ced1c3e3c0875a897b1d0425e47078e8a12f2227c72d089d1a0e397844e88071cac20143418e1e0d0217dc70705f5002634180088cff19fc0044e938bda0a2e30a80f70515056609a8158893f123424f4e91818e044e2498112894312342504e5781f6048c065811e8c9f12443274df1892637c2707c12d1cad052e1eb814a9bbf12646ef4bf7892a2fda16ec03505b90bd609b82f49c03126c7074663892e3802176c2cb05d90bce16582f28b8f0f6c2e34073827e01ca05ac3dd0169054609d815082c704f40b144af892a12ba256c495095912ae24a84aa87df0f5c1f743e987ae0fa21f6c3d707d90d36167834c85df0b2c17742f185960bc21c9c4970725065609f8194872b125c1ca4391892e0e421cbc497072d0e6624b83988cc31264331465b8932196a32fc4990cbd07f60a081fc823b126c08e411f8936047a32ec4990cb90f2e24c8660851f10dc1e5428d851e0a32716c13f1c59032606480e69c070ed47014e8f81ae0a54090c49b02413a3624c807f010a261414b82fd0b3a0e6423186629d17044422583809d130cec1af44cb89ee179c265853c9d0f098415b4e85892e0bf421043cb892a11ec1e584ac9d0707ac2dc47158e7a1c5237cc6f90f1914fe27d853e8947123425146f1885a1bc2740c23f0be2182273fc47b078e0dc2378c6f10c5d39f61228e6a833f067c1574e7b87ea1a9a73cc6ef0559187e30f861d09b939de23386428e131dec3844e758c161dd43c8c79309221e443254e7383ae182a5d5c615175512ee25d8e7187ea0fcc1124e6f8bfa12642c382970cc51d662b087589cdb10b430a82870975390611f85f10c15380e298805f05a60c4a6f3c43507d52ebe2498e408d4f124c15786ef0de61e4c3bd86a70ef2044c5cec4010c15242e2a986f6921314b42988996920f0be418847638b761de43bd8762920b07ac6b149038d4e1e4c3ba860a920301740f580a891fb37fc4c243eb8bc60faa47dc4930512379a439c5e90be21084067896c8e4f107407346f98e7a1c9a34dc6f90d351e1e5fe8b9d02d62eba38bc7930e2d051e1eb81468ecb14c4217805f05f20ea4188473b8ece1d92241c6ef055d0fae1eb848307d5069e24981a682ab09140aa46f18c121b6639d8786858716f4378428b850e089624882c281df03bc096828a82031c8c30440ef81de04ac14540ef92122414216848d051623ec077810104e2242c23884a30e6a1e243c386c90b92173c36c40ef9212241447d80ef044a23f4439890b04c6184c1f085c90b9e380c481487381de17f424c88fb0c36198c4838909085a1234145812310e60f0c13c80f7094e1ccc2ce879312021a9c04281149c070f5c1228435042e38d41f6490d867211a247ec909120a23ec216848d121a17b430a827b0c9637cc3c8890b0f261ccc6f684a70946240c23583d70bc60fac21983bf11f908960778225052e2432112c27512122414216848d01de17b46f9890b0c2a192c3c887930e6637b4251890308d60f5c2f183ef1c6a085c11282149be7123423886111c052ed62828210851703bc72b828a8e771e243bb428b9be603bc1238e6b1206241c6f980ef048e033c4828909085a1234145890b08e2128c39b877b0e121cec39e877d0b9e03a4072843b00ba23f429583bd081b2ed430242c3881a044a146c5fd1c6d0a2e1458df304d603bc146887301ee2414484842d048e0b0c333890d050e185425d846d1cd6240a145cdf3051603ba735c0cf1ccf10d40744e378932199c71b4e6587aa173c1f34e5f84c60aaa6f9cdf301de395e21c8e4c9be7241448488fb085a123472f890b08e2128c39a87890f0e395c36484351be5397e7238873121223ec21680ef1cae10d421d890311fa37b439987370f261dec3538709048a161407283ff00ba0efc188852b120d395e0778e4d819e09140744e4781f6378a720c113034b06941574e3f892217b413d861503da192c47fc19f055923e670581048e4738143bb42a98bda13a2077c2a904ce) (q (ReplayFast.packedGroup 6 0x18fa383c707017a0b624c4c7331c4a0cc24c3c0c71bda1ccc71280f71d31222e006888a92db0bf476c488b8912390a3f1c0851dce0e0a2cbc7050d7916462cb859109b91f8627f82f081db196c32e858704ea3bbc1c240ab92da03b40558ee30fc21f8c23c843907d21dc4281888b05e21dcc4c480e4911711e421c877107d20b94445496d8fc61f840558ee301da11e421c877107d20ba4445c439021a23e4066820b01d103b60768ee3015610e46ef8991131a17b46f18e0f01f625b44458985818e39b2076c0ed11163b8c055847f130703ec0824981810a3a92076c0ed131d1c8e005809081db261c07689830e4610a44c647239dc602ac21c847f095a11cc7438985079226044c582d31aa20ff44c685cf0a560f9439186049d0f0cec249847307aa3b8c055847f01ee26342e7810d1d0e1e14760c613089d35460558e0f12da031c771847f092611cc1ea898d0b9e17c439487851d0e0432076c98707aa3b8c055843908f60a3c256898107360f1c213898b130a123c17c8d511bbe26344c8852b0bda1624076871b0f2e3b02076c72d0e12100c3058311018208e40764eef8e3e1ac408a4d51930e263c23a80ab1dc610e423d84ad078e26141478981084e04340828e0f04c203c423280fb12da222c06386130506021408c86a91c0a16f43188d510ac20b441bc4eed80960192771c12d01550ce619c8110931312143b8820b021902ae0558de713113b2e39686089313263c4c48471015610d407784850ee21724765898108560efc39887370e5a1c24206898c9d9702ac24284350ee217241f480ef131211c43f087e3028e0b944c183b9094a1cd439b85bd0e5a26342168e8112da033c12280eb00c2382c76540ed80ba03b2574c2fd072112062408ae907d2172416887929dbb1cb438487929d9f1594767835e9db316743314ed18f1a3ace3a484a49d1b0cec227440b8816107c0734e6f810a0452717c2f90ef5379617984ff06ed022e043808b0045354676c83e4881b017c298840c973b0e1404c85b8921b17d474e48fd80fe0264375839881572624055898113160ef44c3842508da128439c873b0e7e1a6c39b870901de017c47e49018b3a0e6247ec52f03d60c4c18880a90b720b4c17b82f900fe161c4c1898510e70d0c1cc475d8a0e15b21a3c66b0e710ce61ff838085c30e7c3bd40ab931610ec4c4898708da10943f087e3078602ac25087331c4a0b8419c80e700c601847058de28673033c065896d11160cc614180f71d210b864c48987084a262c1e1846d01562634250873508761f843f1898f0b9e3b7403180611c163b42055c9891316261c1e1846d084a048c250888b0e7e1ce434d873b131a0d1c170898306720f3c198805d06420cac07781f303d614b46a880ab06ba16ea198c98913160f0c212846d09421ccc71283311d8e03c408880c1018e3834122896c866326244c6846d066201fc17e859d07321c0e2328ec68673261c1708989131626341e1842508da128439f869b0e6e1cb439a8e050e221ccc38b833901de07cc0f5852d1c8224046ae896d1d1a19ca19cc9830916261c4c583c3087611b42128007067238bc197833505a213e429283e50ada172401e82710216085c230845b047221cc30542e19312262c1e1842508da128439f869b0e661c5c71288fd0e063b8c1704703878a261477589910c361c0c1ff8eb28e073bac4c883850eba39bc063896c85c326244c583c3131a109423684a10e721cec39b872d0e6a381439987171c4a001c17083318e9e2642170c2e1130a0bf41a1859d07210b8630d849911fa122c21d87e10fc60cc4292890d065e0b4417182e107ca172413886430ac215bc2dd86f70216390c04f84610e063032486c41d05ee38343ae823917390cc6198833505c60bdc20783011c1624341c043479312261c4c583c3131a109423684a10e7e1a6c39b872d0e6a16f439987171c4a048c4c786750b9e3a8c1688347130615943af4347911623f4771888b11fa10ec1a383c5130a379419985250c0a10041fe875c9bcb107417b8e0d0eba08e4762434789120d1c6374339887601fc0428093130a0bf41c9832f06720b446f24eeb8b123ba61c2838307fe3b9e22581109dcb07ac0774ee3920203ba770c5870cc10d1e197834706020bf40484edf8aa6160276ec5cf08da109425087370e5a039c07284130832107411c88730c113b6e20d8398823f0a6408f4ed18b7a3b42746c5fd1d193b662e7898c9daf03ec76ac0d7052a047a769c709061d3b4623a8e8702053b3e224862c9d9b082c0834ecb9d0e042a736c0f71cd93b0e30885ed1d853b2633586ac8e0701443814ec7891609c40854ec588021822761c5890c91171e2fc81fb0b8d3b061bf8ebf8892192275ec44d092123ee71286850c8b191447d4ebb88620faa75cc5fd052e197275bc5ed0e7923f603f808511f93ad62f6864883f316741ca40d381a607e2759c0f702213ac637b865a9d5f1854756c5ed09213aae21983ea9d5309c43214e2f85ee0bf47174347868e0dca753c5ed1be53a9617c83809c5f38bc4c2475f8c2618b206cc0d90ebd3a8e23685cf1bda381e70383e49d431a2425148f988fe23e2068c0d100453a7e2f68e9d8c22124274dc5650b6d3a66141811283f307e405a4e978a060bc274ac34307213a2e23f84ac9cdb) (ReplayFast.packedGroup 6 0x9dc0fb41c799ee2ccc0778cf5054a0a7c0e381d503762d345908167165107561028af6838f2cd41528b1f02da2b7c28c81d5038e08bc0f38af516622c1c5a08b2b005a02c417a80b70d421b2a58fccf70832101c58f80ea966b2d6c5a14b33966633d258fc4fb15fb00e40a84af984e233d257bc4170932106424d8d6c854b0a7c1528afd15ee0a8457f8af9162f09c458a42a5962e2c7c5aa8b43054a2d3258fcb17163e2cd4599c271053e2c5258fcb17012a2cda58bc29f19ee07ca587c29f08b6126424a8451021209c45874b15893212543374af1962a2bc40bd8b1e962b05f47364ae3867618441354adf962e2b7c58a817f15c52b7e0c2817915bd2c5e5998b1702f62b925adcb4d030e2d6a798c4cd02c2008a59ecb1515c6060c59e4f25809a012c0ef4b258ce618fa591c6cb0a1e0114361815a96230bd407c80ac82db05b45998b1502ce2c8a0b6c16d162205e4592416d82da059458b45198a323c7e02681629df715340c74b0f8cde2c3a736c18915bd2d1e2a78efa930b15242b445f58bea261259acb47166a0a845994e378932126c14e4e338cde2d5270fc877050e24c2443c27904f6221a6fdc4170932106424d829d03a608d26b8c0431a3d35b614e81bb046934ee036818e82b3010c0ac4b4785460a945a34d2b8a9e063a694c5a90a1614da691c29f0ce52c0669181c103762c02691cb03164f06f45934d1f8a1e055a68cc57309b93406122829c99ff0114286815699ef09b467ac45b08a2042a66bc4a5094e10fc1f8838099ab10947364cd381f2063a257c439095d33160be81831775330e0148de0996b13b46448e330ad132ce28584e71e3e32260178de0974701ac0c748318256040a3c4c085075a1e2408a482f906220bc011490b887204c407446678aa615f22aec32709f200ec179437f8856129a160c3f107fe128435f8112857712240854293885e14ac76e426b87561624135864907e60ff4250834706fd09ae3cc879b0cd61d241bf83f10941092601d84f9064e0bc210fc5590a0206742c041f184d6199c15d821f0526242c26984c504d6199c12482c103e2160210fc61b0cce0a4c4858e37098a197c2bd855d043d17ee21685fb094d0a3639d8738843f0a4c4858e37004217dc14681fd043d17ee7928738843f087c13586671a4235bc1268d72852709ac71b85fb0cce3cd414946c7860e14ea149c26b043e2e8c0a0861b0cce0a343638c890f760a4c798879e991304ec09e814102fa05c465a46c784d6087c09f8141027632cc64486c719a532ce1358141043e03bc6618cb303e234ea661c141043e199c6b94cb3827e050412681f11a3132265d1813d028205ac0c0824919fd2e8e09f81411ada35c41268d1e971b2e8c0be817103122e325d1cc89030605ac5d14c8999662e422bac4870aea1902484c0ef1212387c4e346c799aa0934661421f8cce186c32f821f04d633d40dc81bf1a02331210fc6670c36197c10f826b1a5606e4694421f843e1b1c333861b0cbe09ac67a81b91c6e09ac2fd80bb1a45157609f855d1bf60652363c66704d60aee30d86c6843f09ac333861b0d8e186c333865f043e34ac2a98e3719ee03bc0ba816b19ae0aec6444f3f90be14ac4114d2b8cce09ac67a4cf78a023cbc0a8421f84d6199c30d848b0c82087c0cc8cf584920b0260ac033006e00bc60a421f851a38dc2fb85fb0cce09ac30d848b0c823d0405d863f1e7e3d0c10f8cc599ee092c67a421f8c82348c695821f049633140b587bb0f7a37d27a1c26b0cce094412c8d8a9a03094412c8d009e8304f40b1801b1be93cfe0d1820d05813cf61288d2a9e773ce479d8827076e206a79dc3bd076220e279cc85b10460e9c4234dfb803e1bda6c4c4251bf534a612c824b1a49348e69482590496348a694cd8904a234a279bc23f1e652fde0988bf69e6b0f1429e4d1b8396346a716ce2d0aba01cc2344cb382ee32ca799c42d0a5a39cc2514f31850635ca797c01100261bda796c5150c013cae21684a29e5310fc25048fb88de1282144c46f076e1282112c0c70be210b4144822511f6128a793c6f709ba166432d4de9885a0ef46f48bf29e4b1cec2db4f2388920dfa790cdf50c81051e2198146821b1bdc1e54103820611640864b998cba2e6432f4f1f8a6e3c7639586bc9e3712240834ef98c2a3be278cc6a9066135466a88e909e2f139c6f080b302ad165e2cb82d8841f083c2514f15890e15ec3204f138af60de2788c38f079d3c3e19d838281ab118c32f40d181aa03423bcc3b306760be43bc4f0d8aca184c318410185a604041f24ef19de20462785c6230cc13c2671886909e0f11042514f0588e60f9a779c5170a2a10821e2c4f71de50ae61e2837284cb0ae41324ef99df21282781c5ed0be2281a0ebc60903ae1282780c5ed0be2283a112c4430882089277fc3c30949052e172814a9ddf3bbc1964efd8d0e15a277dce51031d3be63c887329def173c3044ef58b7a1aa2779c4f503411bee25e86fa9de33b241c248fb91f61cca777c03b0ad93b9e16784689dc726242514ed980be02a274cc08507093a1e238898a9cdb11b42504d518d7e37b24c8c2610c5d107e20f8120931f11b43a746458f2e19124c6c46d131703dc14386150975242e4c5826b0c36199c245864109fa38dc485865e9317199c30d848b04d6)))) (q (q (ReplayFast.packedGroup 6 0x121410686ae9dbb17f41e54b0996123a7a73dcef50c59134626184d10af92d462498b50960310a42178a6e942b0e7c47d492b8ac206b2357c6af1e1d191635586448e9f0c141cc47298c36190234fc48508d114460468022858f11941c9404987aa3c141f2872901620b5c0248511016e1a7c16340d381fa034a17bc2871d5d03b60768f311496395c23783b905ee277421684a10e6e1cb409180fb1bc629547a28e8112550ec61388e7a85ef10b413a82991602295a160c5ed142903b67988a4b1e4e0bdc2e48edd1e62292c0768a5511761d3c79382f70b9210b42378a210762128439b8709069e0b4c1388245042e39641e98e971b1a35ec07b8d2d0c060934160830c85ef10b423782f69e4f3cc452588bb01da29543a7843b019e122c406880b04e209140758ee380c601847214edd9d36290a3a7c9dd085a11bc77140ed9e62292c216846f1176189433a8f451e4e277407682f794420ec470384a114861cdc1f482d11dba14c449540ed88de03b43a78a5681db10ec067880d101612642fe80f71e6e0f5c1f48b6f0daa3a1428182f705fe28e4576839f010a03b279bcf3714853d162e78f45086a290a7a2c5c90b9e2dbc5214f279e62292c23788bb1e4e292a7a1c26d01553d0602680649e6b16f470284770852173c1f28f350c19381e1d882d31c0e12825a2c43517fa2f245a28e0a841f17b41074f3f872a0e6417e83d29e17199c785857c97172e2c3b84f3788ee10b425183d50682173c39a85bd0e66124c23b80f70c26113c79ac3510c592e2e2198b8a9e6304ac13381029e4f10b47714f0f9cb20fba786c3b911f53b0609d82109d47172474dc43516dd3a5e245821f0c8639fe233810a9cf7122c2f18b8a9cdf180c1574e6d88ee098c1488e3785860ab2315c437079218aa719c2810f220fd470d4e0381ee09e473d8d849bf7079c0774dcb867602140888ec907011d8e3b1860a9b930b0c1584d8984da11fc332861b0c821d542b885770bb63c9a6c2c0f704f22eba3c8c5ed05020abc5d786ef089a1e426bec27b033e2c8234cc0a70d3235d67128685022a11347564d6d86ba353a63ecd7b07c631f268ac13f11f13406227876099fb09b40814cf7859a0f642104cf5837e06ec3304cef87d210d474b8b6e998b35f46c2835d18611016202841301cd2cbe5978162997f033402d434b88ae119c082407781fe0d2c03b4cbd828204f411a472788121c9a59bc279166d2ff61f48485086a2dbc28182f10ee62fde072820b02052fce0f38918975b34dc6ba82511b352e3607e814103fa135c705460d87aa11cc34146078c0e0fcc3064b5f8d0a2c825aec5ed16b716243278b558e3a3c3a5a8c0f71d812d3610b82110b8607f2331c0890cc52d2e0f480ee8f471e843d18022968b033403080e6968709ec1318b4289d317b414084e8968717b423985cf09d12d0621b83c909592cf623f8b3c8df311dc2e782d30d921be41f24b3d88621dc259bc27704f622ba59ac5f11e6d2cce23b8f0c966310ac5f9455b8ab2156a597c13d1e612cb60c08cc4965711b46c44341884a3a8a17dc2c906810b1e16382fa9653144c05d411f81ae047a0a4c13302910a9621882a483ff04b40ff4b2788722fda590c61504f63ab2485c247019e242a58fc5891e46193225dc611050212ea58ccaeb02292c5e07d8123020d127e24f83bd0e722c5639d85ba8dab0f5c36a4b0f9c4a124c309858501ee0fe422744b3824612ca586c2170422170c2f34b0b85961cba135c61504d50a461318f0c83e30a440f84b098f2a16f431643e9890a0fa2583c2cb059e39fa57fc5cf1bb51e1e57f878702ee060c65f4b0585960fa2581cdc91aaa16946e54b018bda3be257fcbfd1a2a05a46774adf9e7e216a0b7cb8d15be05bc65e817b17592be61438af789222bd6200811295e712641ec82cd0d4317f43504af1850e39ba1f4c43507d12b9e30d8499059e0f6424580fb08d12b7e5c68bc3199e05a467e472f890a0fa2350c0cf0841156e0cc858088a3200416988048833210441682d310ad101e1a58392866f0eec74d42a588f20fa2117c5130ab61372102c4391bbd07fe23f84ae83ab10b470141d38d122eaa0e3c92d124e173c4974003800633dc055416d826a1cba0a2caf1167901c6237898a80070a940ea81c7082a105c20c840700e205140e081b7038a2c045a5833716122cb45a8850f005a01ac2a7818f0d961b0c35080b70006347c11d815a828b33d40e3829f028901c667a82a503aa071c14f8071028b2c5c582407180e22cdc57a8271039a2cac035814480e30a7c24b8499092a126c0ff804b012209c403380711c66051614f81d903a637ec102816d162a2cbc5908aff16ba00bc0a2854f19a507fe14f81ff19ee126424d829d1bf608bc102816d01dd07fe20a84170832101c19b809f15cd07560e381d503fe2c0c152ccf70932126c22841ff83fe075467b849909360a94228c27b04f22272152cb0d1632037c57380ef02f605a45938b3683ff116c22882090215075614f8499093634020e3c29f093212540e38af90cdd071e57f81c7161e0a7c06f8af3004e075467a820903fe082c5908b0b168a2d7c2df80b109e238dc10c822d03ee2ca431381690d6637820eaccf504122c8457f802f16aa33d40ff820b16162d145af80b10b7e13c405686b30c4e) (q (ReplayFast.packedGroup 6 0x8e43b984490c062c041fb835185a617b4590828b0f2e0ffc1a8470b81e613a41fb8241127111261fb84e904823cc47ad80f3160200244a982d7876a17b423982d307ca1c8439284491c4a1a146ba870b01261244187844d07fe044a004cb010bda207c4108a6f16421cf414584730f2a020c04080c31c0a0f9478282d7001113a607983f70cfe172474d84e91ca60fdc1da80f30b923a6c5808e2689d313a449c467f8cfe0fda224c7210e4a1a1438984490921101e6168bc50126316a079c3f701e61d142038a0f018e3dac6c2440787ee35f42fa8bf281e70fdc079896103ce0904701852d15a103ce067843b080e17245b783f70f9e08e412080f309161f2a3e7c0cf0876101c2e48b6f07ee0914706806300c21f3c27480f28f9f122c1388213028213a43e88e4289d3079c6be440787ee13a43a284070cfe10a4507863912da2b5a274c3f70f9e13a456b847705862b06120896089d31f3c1fb867f0482257c131847709d11f3e7988f5b07ee1f3c4b6842912c2079c12089919b0a10041a647cf8916033c1fb867f047209043e5c2711c1a1f443e68ee281e70fdc4a987cb0f9e03cc4af496d9bce2b02403c3db0bf210823b1c1e712b5101e20387458482191611e8918880f3dbc7808609069a1cb40f38bf30c8a25821fbc40707ee122c79882710ec629442fa874513b51d8e79883f71bce290421482710916101c30d80ed07761d144ed88070b92190c2b08929047f17c40f5852d047e1d8a403cf31080e0fdc24582710e8a276c1418de7148203dc1838929018e17c4239842909263a0411f87750eee389436d8e05023201261118221010a01223a2c809100e033c12287199dc63832203c3f71e62287c6f38a41080e0b4c2398271076a122c1a7861b01da0f4c29586070b9202ac3218dcb0aee0bb2203cf31143e0fdc6f38a4114a23d6c30a8ead0f2e1c243a2892887ef3cc4527899107ee276c2038a411cea3c62203c43b16de172423b861306621aa42de862d0aca292a1fbc99108763cc452784771012201c06780d3048a383403180611c16008c20385fd0c261b545208e750d521c641fb83ff1e86042c2298e851c2d0fde07b83f7022228dc03f896c8dab1b541f4440793223cc4527834f14a217b42038a411ece39d43ca4407819e0914706806301a620244038061004610ec1f484850bca3d1c18c873d00fe02142038a369c2f385c51b49919e62293c23b834f143e0ed47bf899114820b4c2e786070a56292a4c8c9db0be2287c21783e9086a2dbc6778e590b921774007833113221aac11c8eca9323184c19881fd0d5208442de89909eff3cc450f83b5149e11dc1a780cf048a24a4298877314820b4c2e786068ee7121421a8cef0ee603aa7b0c1e90a5a090470146d58932033c2fe82450daa0c647064607885e181a777c27102051be6580895312721be44af4d9185a63642729cb0114de394c4a94ed3848203ba749c0cf048a03aa736c5e10bb6137270cc27d1c3139960f6852b1c65389e2f68b211d2635f4169873d0f2e0ffc04c8ed28e2b07b438a4e17867602147134dcb8a8636fa5adc7550c8213f47b04b098bda1a146ba8dcb0c9d069607b8279034a04523c9c0c71b091c562958e028e1b0eec34cc08516b519fe2f68b2105161e5c1fa8eca8c0f0f943928e050e161ddc3c9455f8a5a181a1a6ce170c1103ce21480f28587098c13c86c905860aaa164c55f069903d63ba8e251be103ce2e78477092617b41408611059213a41b187950f2e381479a872d1cca0f9407980f50c1200d405b835d06aa0a9c34e869907f3020c33b433d88ee0cf4364436385023a7a1a8c70906190cfe042833b08ee124c07b82790c2604541fb86a907f21a0a19ec13904c609e407b83b508ee1e143c6878f1c4a2c3c38686b50b0a04541a882ad07fe026418742d584f239b2164c281161104e6309826304f203dc1da84770c621e143c6878f1c4a1b9458787150d6a044c08a813904ba0b2419e833f055a030c0628095031e0d8c36582d50cfd389e1d1838093030ed419d8980808f0b34023462b87920bf421b8eef0c5525960f681e712c937f62fe82970cc1372e03f85871bf9029e71380a69263103449843f789260cec04283a31b9604441fb8f7d8d061aa27bdc5fd052e0f2a004c0090d4602da7bcc5f1047a18227bbc1ed175d3dd611e86389ee707a42968e029ee308f406381a68c1b0cec3064f6f850209f45074f6d8c86171c6fa4f6b83ce258222bc4571cfd2c3610b84fd16193da62e7862e9ecf3d6c74f8a509ecb11940854f638bc23d862ed86e28bcb17945b74f5f8cea19727aec5770c853d6e13c828714a13d6626284cd0a793d5e2308420899312fc2644cf7899a135c3008cf69eab1314266853a9ea7131c267853c889311241b04e75892603dc3098f348ebb00f43ae4e538a6217b430a82871ce913062608e529ea30cac2a14f4f81fa07f209cc1370272097a7a6c48502153d2e2ff85f91be93d262e286009e8f0c843b982f09e8b15640ca4365827604fc0d4436386c610fc1b24f378a56373258ac1eb0a5a16ea49bc52d126d1e2e58a878a9ccb10a47324f2789fe155c2be4f0f8ab215f2264c4c90af93bd604283809613184458442c18be20b024b3c1a30b05036606985fd01b2008c0ae82369237246c2fa89668d5f) (ReplayFast.packedGroup 6 0xa7c08782a5034e191c140866f19460a741b187950b7a1e6c3a486991cfa091464e82410e1a254a0d3c34d04ba0a940d3823d19fa25da0d3c1a7067a3dd44ff41a784f203dc131823f034e1bcc74d872d0b920d821a6c25d054a0a7c122834d0cde2b0464e434d854a0d2e14f834b05850cf623a86e084bb3dd412e42c38bfa0a5c7af425d885a112439a85bd0e661b94712847101ee09e4131825c854b10e415285cf08ea1b241618785047238942748584854b383c1528f75051e040c13683f6854b10e47458e0f093a03dc13c82631eea0a9400489ee854b10e423c82a50ee2140c7a380e701ca03041a6425d8c261b24587858504ba045412d86310b96152c061806d067a07da38ac6b505591c4e0f682ac87ef0a7c0f9854312f224241fb470d88ea173c364470b81ee2bc237cc4f301591b862e782c281b30a5c06c46dd83da0aba36dcaeb02250e761ce8e2e8d4f1b8c6fe4699885a112233fc40f08d1191623a86c88c7318e45308531128d18e6296852b1265181e0f68085163113a606080e888bf0efc1bf42218be2031c11086e10e92087422f44b59ef21dd43be8e250e92117e6f884430945112623884a283af10b40eb436187ea3b121a8c59d1bf90cf625a818e82030ecc08042d584823cca11fc2791cbd04e607b82790f11012612081e7055d00260048049087204b41a783e908fe12b45be85031e8e2fda024c1390092002423f812d1e62383c4ec85f1050608fc1028a4914862eac16a8797124e0d8450e872d085e390211fcf31009204e400480f70926291c19e8a430aca290c50e842f1c1e276421c847f025a12b41cd823f124d0cf6096847f148e184c23b8439095a0e6c1a78b411486249c51a8cfd0aca14b40f5833b0b0607cc59f8d010b750b565a0870d146904e6004843908fe04b4256834f02720fa45be8bfd06422fda09cc009025a11fc7078049087212b41cd8139040a378c07882d507920cf419fc241047a245a19ec33d09d2280216acf0305aa08f478182d5067b031c13e8f77067a2b1a16ac45f140104e60048e0f00920cfc1a882d5047a28144f3856502710b5600480491c1e0cfc1a880091c1e01240f682d508910d461a8823d14010d46562863914010cfe004812d08fe383c0248b41067e08f402480091c1e04b423f8b41067e012431c8350867f281419f89f689d3281c73289e688bf281c4fb82810d31112653a8a05085e14ac2f88e1887ef07b464943b58b761a6c3b543618a5624da1a8c9571ee62b121a6c239034d012602480091e6204b40ff8eef0cd90cf63c881e7123501260248009025a3cc40d2ccfd0155040623982d30a56181a024c0090092383c11e823903fe199421c812d01d2030407985851cea1aa2079ccfd12f9012600481ff0cca03cc02485cf020207b47018d850a5a031c48f41019426031c4b28d84809303cc00481ff0cca11cc0248449058607b450940f39c1e00261fb80f30b923a6c08080090482254a004c0f30b923a6c004810114de0fdc38a8abc82030fdc00480f3020208e4120893905a60ed430185c9069e069413882171cb20f4c6e541a587ee03cc08082410012172474d86f8820303cc2e784730b9200241fb834f034a09e419e85f1018e0d341da82d3020208840fa835104e2085472c8e9707a636341288d2c86a336140f3895e869b36140f68a78867b27a438a8a08834b03cc2e7800907ee0d3c0d283b505a6172474d8b01048a0cf4138821707a639646bd433d92be03dc13c81e70a621a9a0d2c5c9069e29f41228271042e0f4c53c8e59077631f2080c0c704fa1b7437086db0e2208743778e91022e0abc225809506c103ce00483f701e617c411e827d00920404217834d0c1207b43ba877f157a389435a8e91055603c41308f4c820308f453786391bce29f2024c27d047a17c4214847302020122079c00907ee03cc4f4842f034a27fc19e8de714190696079800913d20ed423982d30c0e14ac50440f380120fdc1a780cf01e608e4120877312a6002407983f7048211cc49c83b505a6181c295895a81e7033c004834f0e1613a40798952801306941fb82410012191216bc42908e60f920d2c00907ee069448c867f0f25012606385f1092610a423986090eea1ddc71286db1c0a012408b41a580120fdc0f38279055e1bbc71283311c0614b4504400980120fdc0d28239048217f4067843b04f20a5c11b83511bfa19fc16b435188be186c742895f067e254216bc34f06a216740df83cf1a95069600487130b923a6c0d289530b92173c06785fd048a32f421d8af30e7a257a0d2c7130b923a6c1fb81e7034a380c2968abc834b0fdc38980090b9e079c21d80cf04f2069470180850a5a0b5c12285fd052e37f45a4861b1d0a2ad239ec48b0c3609c4392cdfd0e43171c10b86430a021b8a389c00909d21c2c36a89528e170fdc0f3844988920fd46c244e987ee10a427484490cff07b44ad44e987ee10a40f3844984f226421a8c3a307760b5e2ce8ab081e709143b9400981e6002453f83f715821c54568400981e60fdc22480090b923a6c58082d7076a13a411e860306a227fa16bc5f513d1002622485ed1e623d6c07983f7069e002433f82390ee603041454009960217d400482d713fd112607983f7069e033c274823904821dcc4a9870b076a13a41a780f3019e))) (q (q (ReplayFast.packedGroup 6 0xc4413a80990db115d62fe80cf0cea0a5c4978543046e0f2c0f581bf1ac515be1de852b060e1224216849d14ba205c40c8a490ce609c4236810b08ca119c29386410c7e15d449b840107fa15bc2ed84dd07a20444188830311f90d0619f8245019e10b409587351c0a0b0c399868505ee011c52b85fd197a12243ee846d14aa09c430d810b101a17ec3a68dfc85871ccc3428737008e0cfc244812b085a0bdc1a087590a560ef416184818e121cb421a84808eb312241a087590fbb290c2fe8499060e091406783d7086a0fa43b3c0eb05d21d9c03247598e661a1417b87370e121cb42168a49077e3a6c2e4893081b305047604047825610b402384491bda129c1e180d9028e290a06cca251bce2872023c33f048a033c069848902561ccc34282f70ff2240c7a1810b01fe011c3ac848902560cfc399868505ee033c12287f91e86042c23380d3120603dc39a8e05085a28946f38a1d1bfa167423687dd0f12286a023c245019e17f465e849901a6204c06c82710876011c7ab810a920729744818817103209c400a888a81b31fec06c47f98e661a1417b82450912184c3fc83410585240e4958a270eb3018c70643418c2611c439a85bd0e660f542e7834116a218b416887588ff3033c24483d71d3610d41f48147160a172407582e90ff2289c1f084990bfa09843b38e429027289440a8813120524ae51388171032240e706806100451f7623382750bfa198413884890ff61fe42cc85fb0afd0b0e524849d0c4a0b0c055846704da0aea25ac34307290dbe2bd8642867f0cfc063842d06de08f413e84b50cfa0abc2e4877103ce262474d8ded12a91dc611e842d018e09f433e82af0be2262425184a7088616cc4818df086df0cfc095842d06de19764c485f78786129a293c6050b9225b4055436f885a149c521836f1bd9149e6f38a5508920dbe3998e250ee10d8613685e312d90cfe2fb8de70cba0dbc1388489085a15ec4b682bb12c21724078846505a20ddc1cd84a70e661cd439b8e251c0a1cb413c811306c227f419f436f84e2379c244834f025610b424e89f712f20f0c25387330e6a1cfc39c8e251c0a1ad439d892b01e2119c1b787dd0c8615842dd85270a5609e415789750226180c2368b2b01860f9401a82d9016e1a8c38047dd885a25e41e184a70e6a38144ba846d0fba1f7c2fd49fd88da0f921b7c34f0ce60dba495c27105751fa61a189008cff0d0c33f83988cbb17dc138812b1bce10b43f587e913b211b46f6898b0e6a278c702865d12da17ec15d465d825602aa2fdc61b0b92176c2f083e50dc60b444b0856f0c6a3ac22fbc12b093a0d3c216867513fa27fc1e184a70e661cfc71286b5140a07b413682bb01e2119c07e836f0bee197432d8587039e070c49585fa86df043c13c829d022a044c61c8c830102030c01680b706de01f22fbc5e90bee07f45068213047209e41574a0d885a129c39b872d0b92283430485e704722ed2506c42d094e1cdc1f4814705a20a4c12e89ea940b04ac4fe825d12f927fe12e8a1293fb27844ee83c30c2602ac13682bb13fa17242e78e9b13b127f621684490e6a16f439b84710c5a15844b082d105260d044e9814713b127de0f6897893af0efc25349918e92129a4c7c0851dd51446044851092c312244b0496d891215ec73b82ba92c311941bc47e392c20eb43f14965810a3ba24b0c3ff0709053e0a781b092b7122c2bd8e7f0c81255e3568e250cd61ccc794838092a70eb423784a10e66389438b8338928f110c25043398676021419c494584e238aa49bc48b04e21d542e483e505a224ce7b28372923709c471584671e9920862c387ca903f2fc467281691a151f4614b8cf5046d1f3e295849e8f97186c6fe47918b3a28d23becef30a791dd62968e408ee30cc44ee42e18bd210041fe85f10226275413a86610b0e167417089d68ed70a5c650474d8b3215fa3a2c4ff0ad91cf60768a2c8e1b0a1c14189e28dc313b46f046df85a620d236cc6eb0cc11aae37482ac8d4f0ef4253437f85f20dfc399871705c1182e00489448bab17a477045cb816213b405b84df015915fe2e38df70c850d8e21686ef0dea1a143a4836289d307a42968e3289c70a342dc44798a5a07a42dc443d8bb21a9a1fbc71f0d620442184c3cb0b3a28f202ac0550afd088e2148ef68203173c080422188ee3b3a0d3c42908ea173c7bc86d90d9103ce0d382230442088c07981a7061217d448f43098612088c0798281034e079c15787911c661bbc06385311aea27ac584808513f90c2611180f3034e0c2412081a701e6088c184828103ce0abc3c886ef0dea0fd406386850e9228341b1cf071d590c2648f822512bd088e70780f3034e088c120895f1cfa263c4ab422381e6191c14f866f048a3272079c0f3034e088411180f301ee069c7018309123e14b45094223834e33f4111434d83da2a9a1a5cde506e503ce70780f2861309f40638bae84472d2c4e440f3834e03cc67e89c281e70d2c0d380f30443090411e891e81e709e421681a7092603cc2f880c70662088425a8d850d5638942df872d0dbe1ccc30582231bda129c25184e302e214342ea85b3087a3974201874d061214da079c1a701e50d2e0d3829f048a0d2c3378c9d067b09044b542a5852e0b0c0aa860f03ea096a053c0a7022908fe23382c2834f) (ReplayFast.packedGroup 6 0x112216bc3430e9d0b0e238846d15910a9e759879a84bf1c5c7128085022e04541ff8e2083f70f0c34784a68227186c6fe8f630b323db2023c1fb0226097c138848b008e0b0c21d82a7019e091457980d90e310a9e161827901ee10ec30d8271091610b43c482a708de128c3748733131201247128585022a030403f87bb0f7a245407782fd0b3a0e6422e83491d0a1bdc2f08f5c85870b5c184842d08de128c3998e2504f203dc08a858507fe1cfc35a80490f120c3c1618de70c360d444a7430f8c360d4449a430985ae10b423784a313121ccc712827901ee04542c283ff0e7e1ad4024830905862442184c0491bce245a16bc279054e379c21682d708da297c1df84a70e7e1ad418742d781ee10b43c4861b0dd201241a88940854f09e46f382d708da03dc21684a30dd2262402489128227097c0fd82710916011c21681131bce033c12280d9054e38340308063061211bc251873f0d6a262c13c80490fb6390a184c27906120d8c4c6830f8092250a153cde7085a0a9c23784a30e661cfc71286b500e20c3c13c80f70b0a04541ff833f05870b4c161433f809224fa187c42d08de128c39f86b504f201244ac42a784f20a9c184ca9b01ee11b4374804912990b0e6f687370e121cd470283bf085a27f4187830d013239ba153c98d085a1a9c52f411384be07ec023842d04f2379c153846f09461ccc39f89890d0a1ad402482c30256011c12f81fb061210ec6f382a7085a11bc25183b90e663894087829d04f209c4245849d0ce61d546dc8b530bb60f3c17e810b01e211940898115018201fc74283990a361802184c279085a379c153846f09461cfc35a898900921ccc342830904e2122c24e833f1c0e172459282c38c1e0b0a19fcb2113d90c265908a06854f0a9c2368ded1312262c4fa42d793de1dc454a42c39d5a2482153c9ef044a2a6a12fc12b03f609c42458047054e379c12f82d70bfa033c1228cbd058610ec7068af31dc50b0e24e873d076e10b423784a30e6a38141e98309059620147aa87fb08a20b0a184c61b04e2122c392861b1ec637f2170c43b15e50b5e216812b008e07ec2458271054e097c23784a30e6e1cb439987171c4a186c24e810b01e20b8439e83b706121724321856105ae10b425187390e762c52184c42d0c0a14b416b425f9bce186c40087ff145237b43998e2504be37f47b182450e410b5e198890e854f04ac0fd8271008e115c15342c385ae35ec3018dbe854f379c1a6846f054e0914067842d09461ccc342833f090209c4245871905850a9e21684a30e6638944c582a685870d04216830905850d36519898d14510cfe17b8818861311bc24e8e070b922c92153c33113c50a960498bea84bf0cc44ea41fb893a04ac023842d01ee07ec13c867506120a9c23784a30e663894372858501820cfc12285fd052e0a941e582371af206fc12f433f885a11bc25187331c4a0cc407b82790dd2097450981ed055e090448f430984ba09e407b830908de262c3748add03da0abc12086d8861310b4557874d154d0a9e12e827901ee0c244f982a712962a6419ec24103ce11b437482ae86130974063823d069a36120fdc0f7085a12740fd87330e6a1ce471286850e760cc433a873d067a0cfc2a889e112a617f414b83088aa316f407b842d08e2184c73a85650c5a172474d89d90bfa0a5c4a9879107950cfe4ea83c30bfa0a5c49283cb0a5a07ac375433d85ee16f452e8a3308e2184c2b28e750c5a3a8c1a042fb8b9e204a153c245019e1b543b9423f847a09f415741fb8892128c2378a3082ab033407540c58af606ba023c047067e031424e82450bfa033c65e82710c36122414b8dfd0b26167415d81550b3211940fd823f05962bcc1b9843b07a108fe26e85e10afd084e1ec8ee6808f0314023833f025610b424e821301ee09e412e87dd0e661b9411f8261054908fe24e823f0575097e1538d4c8427033c2fe824509320f5c21a83e9028e1d9a062c609067a16d4023833f02561274339824504e212241a7842d092615d41ea846d1bda1ccc71286e504f203142e4863f0426183c0fa80f70f120454227825f0102154417d86cd031d0f9e0f687ce818b37b439b872d0e6a38143998e2508da10b41f389fd058a00d407b8585022a100406280c30102181405b84e50d3a1a9433b870510d614ac16c45758aea26f2304c33d0b6a011c09586088e9b0bdc1e189910f35182624e8673091209c430485c91cfe1d52304c2810bda10b42fd84a31bda129c221844109221e5c3cd872d043a182408a824100fe0f0c04283bf14e237fc4a7433d8b6a011c21687f90eb21cfc35a874d04ba07b413c833d055d204e120855e8ff30a0421685ed1be617ec3eecded094e0f0c5624759889237b456546d984ba25aa353c5fb13ad16d60238de7028e10b436c85b50eb211243538adc8eb3051c74d85c907d20b4436c87370e9a0ef4149474d84ba2b722dac1470b6a1b6621685ed050237cc2fd84a7077e0f0c54145fb96be1cca2dac25d151515d6139895a8adf0efc1e18a208a4f14ac2da448185ee205a1a0c2f714910b0e17b8a26808f10b402389d7008e0cfc095842d0e661cd439b87391c4a1a14702872d0e121cec16182f7068214ac1de8481077a14ac07b8307048a10b424e856f0bfa15d4138861b0a4e10041fe81130222)) (q (ReplayFast.packedGroup 6 0x11c0968aa28daf052c557858381f6160a223c0fb088d052e0a586d71535052e0a58aa30c4a0a7c25c414b908220fc12e88db024610d40a584b28daf173c3ac86d71545207e39a86458b7a19123acc625025a03cc46d843909662abc11c8245155a27d421485cf0eb238547bc448185021202373ccef05dd1ab6096886a87071ac43ce86ad0cd602142c4838287f71e54354861507f61612350c2810c1e1b9a1d4c2f907520e1232cc69b0d6a0abc054823900ba382231ec46d102d18e611e87588c63126c76b8cf68b97048c065808f1c01171e30e85c681ab0354318451d88f60f1c1b942698a3a22ac07d82691426160e0918de28a3f032c18681c11cad147628e8a091422011c67e89788a3b09a4509812d1ddd111e0968de284d3284413489dd04c6184c31284b914120f842e485cf088d12e60ff80570cd909a6095810304d225e2223ce9b1401102e2438f12880b13ec3be41578a1e153c0ab435f9cc6394471484b70a39050e0a18cbb02ee207a0a1c1430306207a186c1231c010aa6023800884130a6c047866108c6119c1cc841d024107ce23a85cf0551076e2968e82834b08f431e411f84f238da082c54d00d601f4072ce5b031d030609680c10872377c079407381f6047a02bc1ff0cd2015c096807281930d7c2d0830c818304b40ff8669034901ce67e81f280af015c0ff8669087204b46ef847f020a040c07d826d0156079c03981ed110101ce09681ed01e6258a02bc439025a11fc435807301ce0334065810501fe015c1e381da80af01cc096843901ce032c23f810501fe03344358499093a377c0ff86691c1e032420584050182039411c8e13020609b4104820b1d36015c1e481db812224ac60b8093170d015e2c1854303b600fc17684bf00ae05bc25c863883b7150c17784470a3e15140ed85cb165e05ba25cc4b903b6324a31cc8830b973614496451f98f2333c6af85cb1a7d137e26f87888973151425c8d5e83bf38f403e416389321a82039c12d00e6040a074c0fb0f4e1e947054073825a21ac0b1806301d20a3c21c8ddf04da160c039404f819a013a0edc0090c71058e096893081d3012c23f806507920414037c06f01f60242039c12d08fe041409681ff1c1e24dc07f80fd01d201cc0ed890900c22e346438c71192a32340b18c8e83b719640ef8f25165d01ce23384611c1e11fc24c8e2d00e6147c26981da81d304b421c813b0412054407484c511f124de031893199fa242228fc43903fe04b443584990a3e195c210831b17d9147e33081e10a3e3c7a0edc1ff03b623e432c893083b7033409688f91a2a04f40ed48f9825a033447c4931827a04fc0ef492b825a312a484c5431212324a490c51515f6150a29ac5351bde36542d08d968a6b36646cf85ad1b49090e17c83a9010a3bc20fbc2430a6a07da48ac0e301ba1082489c4ed19110cde2c483af0c220cdc3b089118e2e1a143bd83fd0c91240e1db84a486130c243c648fd885a3a9a274c24109d123ee14d8e5690d710e47454817885a3a84590445d8dde1174374868507e63af23e7c2950f9d1c86390860f0e65107e20f866088070e7c47d84030e651c1e16287068d031a0428e42b589de0ad2409c54d1a75175e18f82ec856b0f8c15a8e690bad058e325854d0d66394412c818f00da313202bc05902c6015c21047ff806613b405686b31ca2153428e47f98b4a26123f1c5a313091f762e085c50429086e0258e57012107de2df81f682b3086c0ac46c58d8a1b3c0abc1570002063a3e7c0d7011e1ef607d81208f7704c4257414b9d362ff4105814b16891e4614a8e568f1302c405b434986920e623c1c5a90b5e37723b9c3a116b9189e26480ba89732214440856510f50566731862702b212e40fb47719ac6180c6b547678ece358c2d38d5c8ecf16ac2d48dcc8e2b03dc063828302311946272816d05b21bf436045fb875a1b622dac1ed1c3512462fd844d885a129a123c12b048e39aa225c17d1911111e60a8447182600d460e4447805a00c463a44458c3611f4332863e817337ac05c4403891e11bc74644018bfa19821c1c38507060ff475f43f787ee12443cb879b08060874223811887ef11342228e2302310e1e1d687150e6616d41fb4117822e04541ff8401089611341c3871d0ca11c6639987188eb309dc72f474d81ee09e408a473d891215ec13986428e4b09e42ba472181ee185473884a68e33045c08a83f5128d1c5638b8e2512c90fde25284a7087e0fda36cc4710949097e0428e250e2e097c13a83cb0b0e3ba236ac3ad0aeb097c39985748d4f10944fe46a5885a2c021b3c3671e4d19f61d78b9c8cef026c47e464f885e1e0a206c42f081912ee23884ba852311dc14846319db60f2a2c9c42b077e02142c943f988ae1d52040c08107f1183e07b86851c4a185457c46099b6e36d42d08db28aeb02141d68575094e110c21f83f1022a3b2477a43f787ea0fda2dac44309490fde04283f70705166e04283ad0aea129413a87330cc2389438b85870fc5166638a873e8b270be44ab457f875a097a2bac3ad094a097c39945518b360e62240ce250d0a1934327844d15e9117614086ef0dea19f434287491e0e0fea228c52f093d0d8e02f852f17fd0d3616782cb06f10d063088630867f303404f8c58847708ec157430f8c9e0ff458f43098e92) (ReplayFast.packedGroup 6 0x111c57384990c361ec41098f3900e6006c03783d1010a31a2223c4d3099a216c03988630b3e19cc1bfc5891bb10466039885f10ce214c1d58cd50e661a14318811910e103261d58cd50e6e1c2439a871108da10ac17c833b05a603241bf411995ce04621f1c21d1eaa03a403986750cfa111c1f1882910de1f9c2c9852f0fa9164e131859287c7135c262821d0cea19f42f38f5507c62b7c4308aff109d0f8e26b84c5043a01cc07486750cfa111c2f38f5505961c2c41588550a56370c6ed83e319091c2e03980e9043a19d433e844707561a947aa826308e2128439a85bd0d92173c3f2881d0a56164e1368da2888f209c433885b10d221441d28cd5074f173c40f421d80ae10e402b80e900e60e9c3da886710da2c843cd821d0e150e9e02b80e900e6111c41488710f6e0be41d386310b121e643358e98888f015c07480730b261ea43dc8b210b121e5c3cc87090cd61cec223459381d2015c7aa80730b2601cc00f801b012214ac0968085189d164e4168b210f321e6c335821d0d5a0e6c4c74575885a04e20b1cb0b109d046642f87b710520eb413c859281d3058c408807301d220241d685751032046439986851d5e09d472b457591f6058a074c05701d1058e3e0881100e61e9c0428163101215d475b88188aeb0304408416387b20b341d6857502320a1c141873710321fac38481630eca10ec3fd43ff88662c2a1c2c5cf100904661658cd507d22012074c073101a0ebc40888190c2a162475a879b0e9203a4226880881d3203403988111032162430a8eb50f2e1c243cc866b0e76111c3fd879b043a0ebc1c283ff01d203dc1438085023103a603988111032162430a8eb50f2e1c243cc866b0e76111c3fd801300361e9c07481271dae0a3c3f5871910010e163bd83851002021414781270f4d111e1d7842f0a560be42234719850a1dcc03f80cb02391a263998a14854f0a9c5d5464d9cb63bea318c27b0c2a1624326407380e61fbc31887ab0d1217d4426407380e6383c42346318d1201cc4238439887204a406586308d1301cc02b884680e73cc440182cb07d2210c236884900e6212c2458689109a1264573861b0f56084c07882790dd201243e4468985960fa4421846d0d1201cc2c1884a80e7212416583e910863cc440185cf04ba1eac0918e5704ea01cc47e884c80e73cc4401825d0f5601cc3f782630c2617c411e86f083a709f40e9468993161eaa33ec2cb07d119ee31a857c8cd311f425545c7832e2bf22dac54d1745120e04a8c60888f19f448343f78c2a3ab43448f2a866f11241f98e9c861f16244884117822e111c098420583da09fc1878482822f04b40988e0f08fa10e4256839b164e02ac102849d066e2224134897f12f6045c0048973078e25c219bcb27015608141598307066e226444e88970e3210bc11e827f0b690cde23e8439095a2c9c05582050566171c19b85f5139d0cde0638493093a10bc2f88669066e272c1e389af05f202141fb46698be208f40f68bf51c2a08fa2e3c27d050225fa19cc2f9074e16247918eb4866f271c00489a4852b176c2e341d381ee3542098c29512fa0ce409889c31bda0cdc0e989d0866f0cdc47d889a852b0cdc44d8e57066e0a5444d4337867204c44e18ded0e7e1ad4798833701550ce609889c30cf6226c3a389a90eb61ccc38b8e25077211bc4dd8669133610d41eb80f713160cc419c89d112fa26cc17e81628e8f26ec3348147133519ee23d89ba8cd304c44e1845f1d36172439b87090e5a273409889c3077e1034077447b890a3a6c21a812301f63b342594243890219ea098c4b9107e26a423d87bb0cd2274409889c9087212b41e389b30b120acc3a08e0f0e8e226c4be80f7018e090a41fc9cd093a23e23e8c5fd0fa11c563078e7887070ebc08b430f8d0a1c5c2c483af061d0cde077827900922732159c715051e127402b82b3066e26ac1c18009139d0e0e02b89cb051e21ac4d543378e2a0acc055847f16820a3c19b8383112220fc4e3489180ae21ae0ff886b0cd90e0e05589a5133e223c0f685890196395c70081c103b2325a19bc6ad07360cdc4d28117133d0cde356839b093a00244e3811713610ace356839b08fe2d040ff828f12120acc19b889111560e0c38548ab9156267a448c05711b626aa159ce5705662bba19bc28f12122c9c23f8b4100ae2274447889111363b9419b41178502045a484c49d138e26940048741112d23e63a080091135236e02b849d139e1d04004889c915712744d8874100122242435c43908fa12b41cd8b41015621ac4e78899136209ec30a80cb0b123804326807f16a921ae055886b088e2272435c43908fa12b41cd8b4116421e6439d8447112216240ed80ee861b032c186483f8e2a0a3c3bb849d134a27240048447112d1dde31284b88e2b266424e80570d5a26741cd877701561d0444689970012264c1e3899507060214485871512dd1dde4cb829f09721ddc223888c8eef1ab41cd8057133a266424e80090502264c1e38995022f16241c18085022d02ce059816c8c8b173c11186450eed1f8623d87ba8e33225c44c852b1119164e04285930afe1c623a3c28512f91b5e28585370dae1d1a0acc0b102b1086e0e0821a8eb300ec3f046d79cc605b2301ccad0c06327211dc1e70475052e36b814b1dde2aba36bc6d711b6))))) (q (q (q (ReplayFast.packedGroup 6 0x2b54475876583da1c523b1c2cd059e19fa086c10d17311d1e18c80648e4b0a7459b8d8a8e271ad4389472183da1d8a247c48f1d19116622c846716491c561408714842305341084371836e3492137c2770b31053e13782950c3617f465e82971bfa1f443718371029d0c4e29783128e1715e468c43cb87961c2c330471d8f0215c437b471b81be327a15fc2bf08911c660e18d488dc7167403786e28db709f406386da8e17186c33a43418f0a0d0235fc3310d7e1d6a379c7490eb51b7e6168c11013a310a347c45508c618fa1c1c58907050fce216868e8517183c39985f707ea0fcc145445d88ba096a2ccc5991dfd1aae04f8c908cff0e6403746598ae6064c0d641259e6228a432c812511a104ae0958c9e824b049451485830cfd1a3e2fb868f0db904960928cfd134119fe54c82630cfd1a7e33281fe8b3307b42cc467f8cfe2a6c32c88fb11a11a260918c9e8cff18543448a8d0cfe27bc7078a93075a124454b46898c2a1964468867f0f9e27ba33fc1a5152d196654b8a951ec2250a328cbe519be060c6d1464f8b821802324c2cd059e0e4403743fd88e60ff2306c48f0c19121e21684a086df07940528099067d06161e185ba82ff121c1b7417b82f605fc0c28cce82f7350c0bd8cda8c7311c414883b71da1039e065812301cd0cde3428749066d188e47f8e9e8c4309e413b88ac855703dc13c86e90555181e2d089848be313ac01882d88baf139c0c18de08b2f01ac0b4837a8b27121c1bb457589f614f2086c6210c461b8c08645319b1614c46b74537827a04fc0ee453184b23492229c453174d12be2168425159104a609484ae88a7114c681445d8dca1bba229c183196d067e13f819f1219111e2b2878b0521065627c85d6801b15640ce850102a200340ca443982e233fa213c50f1c9d107e2a78d2b0b52142c36786ed0b15106601d87448827139c0b5850d0a6d00ae185802a816702cc708440b88c2114c085414b829628ca201c3bf078629821ffc3d70d3d0ff62138e4487db287c511804711610d561aa8c3b1b820d646e2435586aa37441ab8c4686ab0d541ae8c428297052c556437b8a9e35c41bd818e845317e4114426584ca02b21f3c28108b90ad601a82b4805700ac32843b184f21c82147c037051d0b2675583b0803b007c00e40f38c4a03ca03ac07505910f8e583806e822709bc08943bd877a193a1d4c4970cfd007600e888a874b09cc4b643838c921c741d441fb83da1b6c15683f503f50dfe07b847104c61aaa1b8cdf51e960d1e0af823685c31224242856c851f13cc2cb81488513104c2344209917e22dc2e788bc81ab0a6c2ce808f01aa0824329841e827304e4430423f8e361e5c19c407380e62072111c39f08de0fcc1fe84a1068e1dea10ec18703022e42109c42b073a1c5c344420588de2b8a0b1c3d5084a100a09cc5cf109d04761d583d1195503a6074852b051103a61b88826818321442e7886880e7173c415406f9e62047409c806f01d201cc0b18205010a1d34358879d164203041708862818302143a686b10f3a2c84096828f001203040a5420582c601bc10284371c9a04b4102c163023a1e443d84163823a04e4074807302c602143a686b10f3a2c84102885b018221b2102c0850e9a389437780f704f2181c00481ed04c608fc1094163823a01bc0098021003e006c0b187a306fe1fca0b1c11d00de058c3da837f10b5058e074806f0272047413b823d0be201cc10286dd0de61cb41c1837f10c62b9c430821d0446108c0b1437f886e0dfa1c1c7b100ae1ee208ec13900de03a403980130042007c00d842d023a0eb421d837f094e1ccc39f86b5074a0e0c3da87a3079b07b411e82ae874b09e42bf43838026008400f801b04ea09dc72b87a2823b04e403780e900e610ec579842d075a129c248873f10da07b408e87250f710dfe24d80cb1cae0a6c67b421d8be20b2c31c86f30e5a3de411185c9109e10cc1f6421385960b3c3fb87ed08161f7a09cc0e9042601cc03783ff10a6217c23684250faa079c1d684a10e7e0eb408e81390f6d047607d80cb1cae048c08e827500fe1962109c07301d2015c433887108720e0c3db406f8cfa01ba08cc7b1001220d2037c21d00de3cec1e680e907c604647aa82cb0426209c428883905a636fc144c5310fa5084e10e806f1e760f3407483e302321a947aa80730426186c1bf85870512208c2ba8ae70f510a26165852b1b7e0e9420c828905a61cdc3968dfd07ce1fc220cc0130042007c00d882f19aa37f439b87ed0e5a0f9e2f8823d16610dfe79d83cd0d4a3d5403982cb0026008400f801b06fe14ac6df83a507ce20bc66a87390e7611e43e343e785120d1c1ce43a58dbe213a1bfcf3b1046207466a87390e7611e43e143718a5a1f0a109cf3b079a01cc16584d3099a167c3398dd31b82162420c406f81d208741f181191eaa01cc26984cd00de2074428852b0426167c339837f10ad084e03980e9043a0f8c08c86a500de2b9c42781390f5901be1f180e9043a0464039806f1046209c1d582130aea1ea2109ccd50e661a145908ae7105901be10e80e907c60464352807300de11b41d284a10e661a1459082131eaa0f4457386731e6e21b2109c0e9043a0f8c08c807300de1a9424382cb059e0f441b8856102720f9c3da406f87c6121c10e8f5515be) (q (ReplayFast.packedGroup 6 0x10e40ab84270b1607bc6308d2504fe0ce20c0c0391e8105f60848d49051e1b6a0acc109003a05641ba8175864e150a0accd49186a042405b803906561f220a8c32b0f1504ae2a68efd0d8901961838064816f36a46a48cdf003a0d3c61a81b1016e34140958da30b5e05f465a85490a9a36ac0e58d24816f00bc6a484ed003a0d3c0b286e10d661af472886870b6a02da095c10919be00bc6a484ed003a0d3c28c80ef02f235dc11682271b1635bc05686bd0d0e096405bc0950ff20c6a057c0af016d04265f28d49013e30d2029c065009a34140ba871b1aed007661a8403003a364c02984ff02a20c846cd810906be1dca084ccdf003a364c0a882491b4630d420183211b36014c20c848500760b2c095877309ce30d4017871302b21a447188de1030205ac6bb8d05027a013470580df021105661dc807c82a330d45f28759003a364c0ac803d00a613fc0d1815082b330d45f280530eb2337c61a855b17c9014e00e8d9308060c1c61a8da900a60c84124870d1b36368c2d684e102b21dcc0c3c5070b8e3494035854d18fe15a40168e4a82b3368c6d48d9b0b5a30d466f81591a0a061c0d889a4830f025c3ef415982d6104c78e891280a736a400e8d93186a100c0ac8507007a0b8409d8be505960c1c095849d030e366c18f8da309c20b6c6308f111b56168436b8d0500a6390a16dc0931869061e3928c3482b3337c5f28307025612743928d9b063e368c328809318c23c446d585a1196500762018159060e00741ab8c351a920a3c6d485810656368c272839b00620b14095849d0b2e349409b806b03be11bc04a8c611e2236ac2d4854f0a1634ac20f86cb0d2638ec3a18d290a660b6c2f981870b9a075a2cbc501007206760ce81508b033524225cc350146366a147c3070e1a13ac22580bd0146077c04a87571b3601ac630828f1a490d5e00e815906ae36a41b8c50106bf068c57e435782b2100c1838c350e1a0d7c6cd832b1b46112c05e875709d604ac24e81df0be201a41ab435f889602f43ab84eb03be1f8c0358069063736ac3208d24803b056461a8403060e04ac24e8cdf09e60c6c6a480a31b360cac6d1801d02fa1af439580951a520d5e6308f111b550c6e61a840302b20dc46d4871319be13cc183812b093a077c1ab8d9b06360cac1e78da30b0234941af8dab0b2e175c0b586888baf153c66981488b2f36ac2798c3500622c44630435f9e2206fc6308d0502d60d7c35981488b0306640dc86631e89077e01881de86e300c4183870d089602f438287570d2e01f403580691a4a31841478d9b014606dc6a4428f865607446d185f11b55056661a81590f8235220accbe5186a00c4095849d051e0dc40d185011dbe165c4b38581091615542ab863f079e08341038f3f18fe06f46bb8d6f1a0a056434e87888b2f1c645f2437197ca30d40188403060e36a41ae844b0e0a1a5c049807d18c201ac1b8428f97ca30d4201830719be0a3c6d4855b8142366c389812b093a156c6d185d70d6639440498c611e2206dc6d58d2b1a49156e095849d09ea156c6928093079e31841c78596851f337c5f2835d051e05a468287e581261f7e0de8c608fa7081c6b747c9812a3bb4630478f99be13cc01880ac8f17144c29f4773814635223acc09f1a91077e0ef82d88e43037c0814715838a3182201c721186a04ac24e83d31b361c54201471380d601a4389472581422f92390cbe5186a04ac24e83d30e3302846cd471586b20d5c6d487591b251c4e1b88c608e1b0d641ae8d9b0db70c846c94689837a34122cbc1bd1b56165c682464183a23182305c64b18fd111e3908a4b03d624a2095c68902550d1e6c9878b1869035607d80d486831c941a38340885f182c4ae43839546002456a4347853a1c346c5434191820a7444f82851b1504ae0ff83410256327c1a3842f055228ac55183830e2910be526877315990e0e51581ed15390d1e45c88e911de38fc475434183fe04ac1a08347112a327c4e082a913450d1e30d848b0c8218fc27e8347193e0e0c1548833106a2a743e4859d0e390e0e30d86410c7e13f45268acd10ba217c38e810d03da1c621a3c61b0916190431f84fd0f621ebc38e87af0f62186c5ad434182560d040ff88ed11d6234c47488b903da0eec223852d10fd0d061a081ff068e00245668a4d0e262b4a1a3ca2b153a09e40f680f71b161b6c3c7434183fe3d6c6c5842f1a920e0c54e8acf068e0d021c1c38318691f46550800915a51f261e78a8f075e366a3c7c29713e11c4e13c82910e261e3a3e1c29704d11f0604f8be48f7722cc2b288be8f571eac143827914ad1eae45d827b11e910be14e81b5038607040dd82191a4a36ac6308d0516460bd21c1c0a3012a027c6cd8c6117ca0f4c788832b1b5616a46d1434195a22a744748acf08ee183c1a043478aca00245664339839a362a188ce5b1a550bde5d5897b05ee222217cc5ff068d08fe295842f078217b41c1823f05f20ce43848099062110f62ef843c8f53186c1a84797847a0fca3c5c35d1b510ce629585890b721d8438b868506710dfe13c837e8c0f09b408545f189c2181a15ec2bd0ce9175e01485d688970d742f8401d89ce112a00ac01500391b5e0bb86d682b305cc0ac43fb850e0fea105c6b70416399a3c0c09516fd050e0a180068ef7353404a8c648ee7) (ReplayFast.packedGroup 6 0x98415f87950b7a09ba15fcbab14163b0c4fc426f9ed2270212dc26d137d069637783e71c4a1a14221844115ed035e0c381f504ce0694069826d04de096c23880d70f5623f44c588f081af035c15f8471102e271a15fc611045e0984405880d14a603b447e83e1145a09d42e485cf09121ef452183ef05d2022a137c25b04ce09b42388261015609ec2cc425b834a07d41368267015609b4130825b048a09bc4de81231cd5096e2128297045b173c4e741a583ea08b4130825b057e09b43098269034a271a15fc22d03ea096c13d826108e2166212dc61304c2096c1348adb058208f432286f11d462b1a137c89d04ba273a12dc26d12fe098412d41f5857e07d4117826d1381096e238826e83ef096c1fa80c303ee0a5a15fc22d03ea09b409888fb11320ade6fd837e853311c415f429788e20c2415b42338532395a0fac8fb030e098411681f5046609b430983e10b92173c74d8892846708b412e81f5845e098416e826d0c2603dc13c8f7112ee17f40678245052e08cc07781f508ba012216ec22f04da2252105c48504150b6e2ce8f7a850b30b41428d66859b0cc4134427f84fe09a2147c78116e10a1e5f78b7106ba3002142c35d1aa509660b58bb0845f08bc0ff4249812a028c637422f80ae08ba03bc19100ed08be13382710cd908b61338f42844f2e243558c1883df0a1c142889e8397173c092419d964222b20c3c26d0261060604e80a316c105f60508c0882e311d47b4416d82da31b40508c0e82db026c0498c4082cb0594611809b180d059604980a118a5056624580fd08d1055e244893282a303ec14e4075871601d20a4c5770e3904d61dd8aa28253186c78a4109860e0f4a013c4d7059e1b8c01340d180d6077a05bc453016e05ac0bb8b94816f33745f181691a0502c630e83c5045d010e07080db084100b6068812080571abc3ae4027859a19fa00ec30705e10006000802700860dc45f2801d186a042400e834f000200b4013804306e22f940298da3037e00ac68240538a2615d2021c02d0002009c66f8043037e34140b58b291b45010e66f8027005a00741a7804317ca02c46928c35005e04143488e311bc205242738d931b460c9c37f4043805a00040218d9b01361c52021ccdf004e00741a7836b1b2630d427980b11a4a04147848cc2804f000400e834f1b52009c6d184e1186a04a405b8be50086366c1ba85ad030d010e0168001016e2f940948039008600746d480271b4630d41a781c50372318469280691df61b3434a8e3900621b6c0294043800200b46d480270086368a05bcc35016e024c63040b780020714016402b8056364a021c1bf1a0a14340dc8d250a9a1a0438a40279b5200b400e8513186a04a429f8043000200b40dc8d2500d600741a7802702b102c600081b90059010e5f28151064e0dd2016c001003a0d3c01680b706e22f940218da30162341461a802b1b2604261b587188163000401680b706e22f943f28c348087000401680b706e22f940d18dab003a0d3c61a8e350e26009c6c98c7f058a04d469281370a9e0424682850f008602c43608d7102e635dc10682011b5a35bc2778164816304dc16286fd0cf20b7405887d31b5904260008c35037a042209ac001186a06dc084cc610126025c0848be481cb0f0c4a840b799be36ac000801d069e02dc000802d19be00741a781b718c230d4389802f00fa1a440728d9306d6025c6cd40e59c621be205bcc351a4a1c4c033c54f01ca0412016cdab1b521524000801d069e00b46d1850b0b4217c43a887531ca21c3c71d80b7026a2f940ab8d2505ea34ac2c68c6100ce0df410d41578b8e14142838dad1b260b7463f41359b5600741a785f10eae1a543a88e63026a05b46824135800200741a781b31a4a30d4035802700f902de6d5801d069e17c43a88e511cc6000466f80b71a4a0bd463081bd1a0a05ac0ab4105805e38e205bc01d069e17c43a98e3119be02dc682816b0dc200cc63f402d9b5236ac000801d069e04a427d8c35020a2f942e38d2500d634ac366869500fa00b463f4105800230d46d5801d069e009c08285490366065c68280ef1c6a04d428781731b2631fc6bb82c509d608341008dad1ade059616e85bf0df504a66d4801d069e337c61a802f025204160828d2482b3193403e412999be00740008da9186a00bc1a781b718c201a403e86911c62182a084cf511b3502de0d980018b0202dc0008501021204ec00e8c3506d6364c018836d1a920d3c0ac8dab02a2368c27281651a4a01ac03e81df0d221a3418386c31ca2063c25b81811a0a05c421c8e4f18c208641c7806f07a204a43f0834103b204320b2c1591b5630d40f78d4882b302dc0008501021200e400e8c3506d6364c018834f02560674692412b80d60c4403e4001816e007461a836b1b2600043488e310f1d00060008dab016e007461a836b1b2600c46a4834f012a01f4630806b0255000605b801d19be30d41b58d93006235241a7878f0d661aec7318695012a01f4630800100d634940e48d0502ca347a05bcd49016e112a095c1d11a4902de6d481591b4613846a485af016e042400e834f186a05f40e58dab030234140b8850d025634940f7c1d10905072e6d4801d021202dc0ac8c3502fa35246d185af069e152428585f10ea21a1c7318e510e1e1b4c0c08d0502e2))) (q (q (ReplayFast.packedGroup 6 0x20f4074883b1072206c29582631b41009e00d80271e622052013c02701163cc4400408b8206004a013c34f00623cc40134031898a004c0378f590c55009e40888050ff60404406401380363cc40138815102220142e780131002135c26285e709a615f433a8b851019009e01380c10062219c12e808b0f6903a60e5883a8063004c01380c102723bfc39b872d0c7220ec09282fb0f8d009e060801b1e6219d4434886f02723d643ec852d166a09046c182450fed004e0d68561069e004c1678489035e0d2c01380310232219a018c4d7098a006c2f384cd0a763cc433a80e91bb5009e1cd84c5099a14ec798801b0cea030409c82cb0042032c08c842d004e01cc6d18dc3188a00c4250849f0e721cec293858702561d8c69c81cd1b760a8c1c288148273006c236847110a90466060801b1e622044161882903da11443ea4111819636b2060c01b1e62217c09c84d7098a179c33a80c1035e150c56f8dda818320d442f801b0272218479884d7098a179c269885b0afa19d45c24027803614ac039402180360304433401f994a12a46e1401b8036044424e802700de007c4388009078e210200fc01b022217d4055820b003e383c3fa401f8bea12740048e0f0fd9006e0888f310116009c3db87a70f722c843ce86b50f6e004c010801f00361ed40a38e0f0f450446798808b004e07c408c811107860e6c3248587101a1ed4436824310a104460f8808b02320f4c798802702220aac438881904f203dc37480490fb50446798808b004e1e9c3dc827b022107c610580aa8223022c01387b70f5a1ee43d8846d07dd009e30d806f092e0f64167848b08d203c4573869f03e202ac013820b0231009e116806f09b6167401386491bfa01fc1cd825b0e663894088874d018e1faa12dc44d19aa214a116c06f0026008400f801b0f6e1e9c3da87ad1bda1cfc35a814706a21e8a08cc11910bd082e2bd81ac835f01bc16582cf09120ae20d6c4890699045e0658116826309cc0554117835a02aa081c06f05960b3c28e408b8026008426d808b061903ce1e984a481df06bc055c0cb01de040c07d8f310156082c098847104b6048c17b8bc90e6a03cc2de86c9022e08b212dc8fb0205082e2458b170207040c44c825b0e7e1ad41058889112e051c41880aa828f09dc1e6410381de082c081814684b703bc6f68699055a03ca0a3c0ef12f603dc19882831c4a354439980f30eb6117c4d381471331082e12d80ef1e6202ac158820b056e09e409886d50c360d444d8420b84160ac612d8f310156226476985fd08861cfc35a80cf048a3cc405582b104c604c430d889703da1b7413a824d080208dc0df8d1a888703bc6f6875b08be110c07942b19bf60ac215bc2b701dd110e447814711190bde08b80ef1bda1d6c22f80f31356051c4ce425b822e273c08b889d041703bc081c0470205054e3458448822f045c07980ef04163cc40558e9b1bce1724098826302a5082e08b80f304b603bc44c842d041602ac221813108921ccc342824705ed110e08b8de701e5082e08b80f3055a03bc12d84710415041e065810684b7045c23d80f2825f032c58b41178886045c07d812f01de1094236825b1daa25ea221cf31015618f4077412f8246045e077846d1e62082c05540ef81de045c055812f088308bc0814117853e03bc3bb811681df03bc21cc123056503be79880ab112a270407789be8567032c08142ad9bce04c2155c3d3131508fe2388263055503ce15689b5025a0acc449823f055a26d408b80f313710ace15689b5024f11fc117812715dd08fe15689b5015608fc3a08892847f10e44de82ad136a26e409782b3022e18440048125136e08fc4d683c7878e1ab221cc2ad00ae26d2156c43911260c3472b807f04ea3cc40558441135a0eb422184451bf60ab2222cf31015610e4449812301f6098c6f1813088871bbc37a87170e92335a220c4390b96224a21cc9b91e6202ac4db80ef9ec203ba203c1e5080e104a217cbff02d2345a213c5a70b4633b4689816917f5107e06782f888331d9c6b48dd90b66374a16ec2dd1aaa357c2d18d6085bb0b742d685a71ac90b7616e8d5688272c0c2d585b11ba9101e2d485b31b9d10164598047145d0d161a283768533184414c4403878235721fac61f1e410fbe2f6842d1df105c679a824f02e10a3e203828f0132027c6084337866e285a1f3cceb1b02059c688431187820c421c1c38311dd0f4e237846d02490e2e79e8d7286e310b42968e730bed0db6112826886bf35345f5809f18710d5e1b581b086831f444764339885e21fa19bc4a30e66183c12d88ac863717bc2f587068627138c251431183d63b62013c4c5004d0c3e01c82168613017c18942f19b72093469b42e98a8610ec20242dd8b423562160c3a1061d0afe0658b4c84e3032c5c5415987ba0562108c0cb042109be06587dc842b032c10a42178196085a136c22f0889036606580d884cf032c586408b811e01bc04540cb84e2032a0d2c2810349096e7508baa8417262c40b889883eb23040238a5a830f173c14b40d78f0a0cdc3c640cb830e07d411780d7019609b44e240cb81ae08bc12d80d70196099c16e82610eca3d0a065c0d7045e0984065826f0246395c1058acd04ea07cc55e426f8196035c117826d02460c341058ed7011e26d423a8611045e) (ReplayFast.packedGroup 6 0xf861f0812d12310f86798890f04c6184c48e83e10b92173c74d89168a4304ec09f80c482af119416140cb8196055a1a3c0cb068d09be065826e8217032c08540b7819602da28ec0cb0e5114660658720859f032c16743f981960fe2010c0cb0041004e065801285ef032c17b451181961a3a058c0cb016104a60658128877f032c1df42cb81960b2a285c0cb0a61141606585348363032c0d844578196115a27dc0cb1e9913be0658bac878b032c1e241038196040a271c0cb1b25068606581a089bb032c62f40ef819603ba00fc0cb003d136e0658be289b3032c6a344d7819630ca26ac0cb16d5134e0658be0899b032c61344c581962ef225cc0cb179d12de0658d9a8943032c6bb4483819635242418c3488231b8c208449b910e387a0d4c0cb0351109e3c384270285104609583ca8577032c4b082ba82ef3cc433640b382ee02ca1cfc0ab0ce10d862088360845b032c1164015819600520c4c1890941088e5ec8bd306ba2da20ebc39f0446075a144c4b71bb2375c2d28d628243126c07d8289024112de3c18d670b4216bc6b4426f898e13542be826e88a717642ef808a881f114c5274361881e0f6c1b044a7987e30f42d08c4089432f5c5968b92893f127c2d685a719e5127e67385a119d111d60958660888b07340e883ca84df04ec09f801e83fb085413781fc874b0e94222445d84521d3c0114459852a0302229c047117d11461228266880b1014515415183fa0852085c1510215112e0bb8cb0889304ac32d433f82820cfa223c44719f205a45db4447830605ac5d043a5874a34240b48be8874b060c1d2444599c632e40bb8b96888733c46608177173d07d60fa8a508883188445e828313bd10f643c80851269104e1288bb68817118402780e8880f3cc433a41e79e62101c0f381eb1485101e49381ed12a91006065840a81a313ac1ae80d0843b032c15d418b831608721fac305011a0e4a1f1c39f1d110c26237890283ff3aec0ff413187820c22062c13101890f6601b86f880ef022403b43cd8282170c04543c781d211a21dfcf3108b1082e30d820a83e7098c0f943a582d62ea219fc4d90bce08520c0c93d04c6248a04ec17d000e02740c08b7682fb0cfc0be436f9e6224ba1b2c17f06e906061b7818082330464330417982f22f0a04ec09d012e2d9a19fc09b06c905f619f80a502f906260bd81890306332a0c4c18902f50e8e1dc83bb01e90e161e183bf119101be0378124853310b414c436586de0cfc0498c2a851b16ec14684a685bb0b7420385af08250d86291808a86af0b441a6c5210d4d0d2e0658d86861b032c64f424781963c6a06bc0d71c1e03d206bc2fb01ae091c3c888e4848f3a1c56240d78c8e12141238e9b0b92032c73e8b17061a184423887ab01ae23f4317826314a50c3656c804711e50bee32380aa83ff19cc48d40ab9e6202ac096c12d088102ae33981ff015600060658000815703d405580ed01560bec56d8aa508de262c2c188f085f70bec5548b210f36246c3a48ded02490bee2c1846f0f56098447a83b907dd09860238eee81db28b40768a528157098417d407780ee02aa17dc95b01550bde1ab80aa825304a40554211842202aa0a7c14f015507c60f880aa8293052405542cf9e2a02aa165c65901550b0e30380aa85731cf40554113822602aa15bc3a5015506ae0d580aa8563387405540c1818202aa156c57301550aae2b880aa8347068c055414d829a02aa0cbc197015506660cc80aa8327064c0554191832202aa0d8c1b101550a7e2bc80aa84e715dc05541a9835202aa0bfc57b0155004e00980aa81eb3cc407a88e90b060ab207acacd02fe172415680ab1496002454e827304d203dc1b08abd085203d47bc4273855a122c1558ad101562164089417f85562b44156861b015609cc0bf829e855b032c5678acd04b60aac5688a4b11f623a4131827901ee362c7b887c28557032c15580fb02462f2455e8f1b153a292c2c18acf16862b32155c8e90556032c32380ab159a19cc004895b15390aae5258acf088e1a82151c3cb0ce50a7e56680091539031606280aa84873cc4121825b897219d2121c583024f049c117cf311175049e09388fb024e08bc6f388e500ae23a46f6873f0d6a122c05587b3022609a413b823b110108be0938057053e19d2093c22f053e23d42c181270ce108be159812d0c8e348a116c48b0c85004e00983f48453004c28840b1802602c2016c0130059082e009843c829f004c0a741f180261c2a0a4c01302910436009810c8397004c11441af802639b20d6c0131ec5044e00981128357004c6c4413980261642095c0130ded04660098aec8207004c72140e98026382a060c0131be9022e00984dc8047004c011407396c6059c5b2406f91c6002455f40278062009c1d183ad153900c61d783bb07862a3a013cab107722a42010c3650155007e0d580aa8037098c14b40138cfa004c262801b09a6022c2be401380260f8c00f80311ea9007e013801b00260f8c11784d7098a179c037862b0182007c41388291056159403982631b4d007e00983e300360304165802110de2154434852b05a60ecc00f8dbe8043009c009822f0596098c01085651b3a363c16988528043004c11784d7098a006c2f382cb10a200846c840c1898a004c037862b004e08bc26b801b0bce)) (q (ReplayFast.packedGroup 6 0x302a26bcc63186e024c5f3409f819e0afa04cc5c709ae026404f8c0a89af2db404a8b7a89ab146401d86e700c2122c24fc0d9020505ae24f816b1a1a168468742c98aee339215acd531a8a35ac63d8771056900ae3ae802b0591134e3ae85d306d63922266c36b0e890c2e6e6830b1b810f261e4801a898b064c0d4443b867221ec0238948881f2f346a0809f185d062e21d801a8313103c1f6417b8ad2098c3eb41798312062c0bd81791735130613b8283075510461318884878f15041c284c108210cce26984dd0136024c26b41718666006a052c48b078d028e05180a509b2028426640a5814a05c2051c4c509a6028c26a45c7977e30a40498c568b7f06c427e85908b6b07340d4444582561112286c50d02d63c5a10ac215042d16c61dd83af128116b620383850c3608b22d3c657074d085611582148b2f18d4203459382fe06c22c8c1b11e1e06a22c6c1a306e9162e1d3800085fb0bf400d45818916083422b8ea8886f10dc00d457b83a207140d4457982fe05da2bbcd7f02ce342a1cfcf31073d10467988410881f3cc420744419e621102085cf31021511167988444880b3cc420241f59e6207d20ffcf3103fd096e798825a81db3cc407641ef9e6207ba24dcf31093515d679887ba84133cc410443cb9e620f2a2b9cf311ca9052e798814a838f3cc40e345719e6224a22b7cf310f4915a679887be8abf3cc4407455b9e6224922a6cf31145d151679887fc8a7f3cc4515453b9e6228ea29acf31146914ce7988a388a633cc451f45279e6222d225dcf31146d11e679889d8889b3cc4520443f9e62291221ecf3114790fde7988a5487e33cc452743ed9e6229621f0cf3114610eae798887687533cc449343a79e6219c21c2cf310ce50e067988a5c86ff3cc445e433f9e6222e219ecf31113d0c3679888b685f73cc445f429d9e62230214ccf3105390a5e7988a5a85033cc44ef427b9e62294a11fcf31149907ee7988a5683ef3cc452841e99e62276a0d3c5dd0115000e798800282a7131c09d833e823b0d0c02bcae9003501261e08f368037015c024801b11f6232202bc01b023a015c541812d02a6097454040578036209402481ab00362a0400d8153023a03dc13c8de714e20cf449d404980922a1400dc1f7023a006c13b81e900ae054c3cb88ca80af015c0d3401b803607a445081f791f6069a0f4c1a703d207da0f9c23d1b0907a60f9811d03d209f43cb81ed06fe2a1a0f9c11d03d209f43cb8de7130e29ca0f4c11d034e006c02b815303d20a8c4f541a7834e012408e801b13da10e4467827d0f2e2a2200dc049003607ec46780fb03e63b1c54541fb823a006c0248a891ec224fa0f9c01b009207a43c888ce83d303dc08e827904c607ec0d3401b823a07cc0f4801b04ba07de02b815280373cc40f9811d03d2006c312825b05b507a60f48233119507a602b81f3043204740a9837f04f203dc1318613047e07a43b68e250dca07dc2c241f380ae07cc798823304f6233404282970cea0b6a13dc2330c360a0413d88ca8503186c119811d02a610b4140838503da17dc39c873b1bfa151437542818c3608cc0a9804706a2150c21e829707a214b41d58ca884f702141a8829683e7054c1e181f30e3e1cfc2fb8eff089a0fc421f8381052e1ea454341f3823a08cc358814f0e9a23320a7c0cf048a053a0d3c12d02a5012602482b2834b098c0004171813e135a024c123023a05c40968153009203dc4c684bb14e6379c5434171823a232c0968048823b3cc40b88a25091604720b8cf31034e289c0968153091a184408e84850912287450c8ded0e6a16f4511817111f904760d289830239069e47d811c834b048c08ecf31116204b40a9811d144e0a2c510411d9e6204b40a981a5144a22c42b786d90e66389419889d31e62288409683ed0cea0b6c08e41a59e6222c409681530c362884511842d0cba274c6fe83510b0e0e1c14b418182fe164a024c15303e6012414583850921012617d81a71e6207cc32381530cde23340d28281008e01240c0830c83e7054c07d8e57024609d4083846b07ed04760a9811d052d069e0d3815394f63cc450f8153118e03d47b0893882a73cc450f858314fa07cc53f815314f5083e245811283e729ec7988a1f04f62c843ce86b5009224e200dc12d003607cc46288c7074e1a620f9c01b025a0a5c46384711d36172436885fa834f09ec47e41878b9e061a00dc12d02a6006a0c3c8fd085a11c414c82a1041d006e23d8e570d4a09d40d381870b9e006a0d3ca6f03e629fa0c3c8fd14ed054e096847b1cae08cc3528275034e098c0a9818713cd054e11e8152834f27a40d38a6e86e33cc433a8000852f0a5c0968a64852f0a5c1b8858311850a5e5358f3114360dc4461826314d210b414b85cf08f6298a1b8cf3114360dc4535825d14d10dc6798837114da26340ff8a6286e33cc450d8279093a29a4533842d008e0f4432e83c30ed627921abc6650cd10cde0c881a8805b03ec01642a39e6209a41e1826103d60cdc120852d089a10b41f98371051a1cdc39c82750bd21584396873b0abe11e42e485870546068219bcde7140611b4212810f066e379c50182790daa27ec30d8ded0e663894245874d0b3a01fc1f0817f05720ea44b085c906ad0f860ab8f3e84c304b448c891d07c2247c2c1826110e9) (ReplayFast.packedGroup 6 0x2560228bd910262de425c82dd0055019e04a84b8808b00ac0d1802b008a06645d94045897209440158b9316d201ac0688bd700ce0ab42a985550aae2f6c08281bb174a34ac07c8044820b120c25c40458156170c0358ae50a1e34ac36586cd0d861a5408283bb17aa01147a783ff032a1402022c02b097208640ad8045049a09945bc406797262da4035818d09fa014c26e857d17b60d3c03340d197262da401784fd00a6139c0568b9316d201ac35986bb1ca21a54082834f0afa151c0c74053894600ac25c8053032e02545d9405397b2014c5eb8b9301a22ecc0ef85a117b600ac26b84b883bf014c5eb84e10c4a37e43a9814f9c62192c5c140d197b2014c5eb802b015616840dc8bda80a7077c5ef863517b2014c5c984ed044e2f540688bd3043e1acc35e8e510d0e0cb4256822317b615240a7432d805612e45d984dd05ea0b76126826583822f42113cbdf17b202ac25c85a317b615cc256844317a1034618b830080a702ac015819700a62da45d9831717b603442d18bd306022f5210fc3d91725077e5ef846d015611f40158bd5078210dc255863517b2168c5ed81d983721372015cbbb03b22f6c01582dd17b100ae5ef8227005605fc203402b844e2e0c5dd802b03b22f6c0ef8bd501562f7c0f68109079e0c041be8bd304ca2e4c10f8bb316d2153c035832d1a562e94367850f0dda163c3238384865b14e40154265806a12e427982650c4a101a113c1df0a662f520efc1d917b62eec2d580aa812b081c128402b97762f5c0158bd50b6602aa015cbd71776142c28e80ab001a16a45d98bdb17be2da4113802b012a01ac2548bd316f213941c7832d079e0d3c0ef453388da2f7a28ecbbb0a3a2f5a285c50b17ad14765ec85af0155142e5dd80ab16d202545bc85a90af62f6a280c3d917a5137625c8bb303b2135e0e18482895b06e40ec425184a22f1a241c24d17a111b62548b8883b32eec5b481d9022e074425641d989062de40e881a903b211b2256c09516f1128e31a8bde89072eec04a8b6888db2f4425c800d088709345d942f596f22ecc17a8bda88231044000442f8716142a125c483085e092c219c77b187110be62e8d41012a30ba208c2a5049631746178093179900160028333064e103e126816488170ebc1e189f887ef18cc20343e3804e0f3c00343d1983e2e7c0508cea87170f441c543b9828204fc28583b907a309341258d208773050409f83ad8716142a1d1c0ab07460f0c419439f86be092c20743878a5e0f046e6436d98da31a42d08c6a866b062c21a82f2865f040c22e830704fe0bfc65f432d871e0c1a195c06300c2008a194c1b701dd007e0e7801e864f137426b4259815605c41e0810904b100ae280836b0056199a192c5130d8d0c8e1e180aa864311fc21b84ac863f0f0405542dd8b4a02aa166c1eb01550b1e16e80aa82af11540ab4283862a135400d427b868609a2093c127011e0b1a123c1ed0155069602787470841041e12280d881eb140c17940d785fa0e5a055c1070156035c09180f4824f023c74740f581ae03ec123812d020e0e9c07a85cb01ad03d609680f5079e32ac1dc8126820f035c14d8106824f0eb454841079cae035a076c0fb0439035e09380ed025a03d40d283f704f61a643998e25059a04b407681a5080e035c08382db0a6509a617e8392820f049c09680f501ae1b541c382750506161c13481071db9069609381a501da04b407a8ad9008e0aca0d2c12d020e069218ec45b0815085620883aa83fb08540fe431988de0f8a183c30707a10bb618382ec85e70c1c17942ef860e0bba18bc3070a85006e19a801a862b0cb400d430b865e006a172c2e500350c0618f801a85ff0c8400d42df85be006a171c2e300350b9e191801a859f0c6400d42b9862e006a13fc31500350976173801a845f0ca400d4225864e006a0fdc32b0035075e18e801a835b0c9400d406180c2006a031c063003506ae219801a833b0c0400d418785fe006a094c19d0679049e0948127000104a607688f304c608ba06bc12d025203d40c381ad035623d447880d704fe23f20d6c18701ea08bc0fd827b01ae0db20c3c0f5025211c40c3822f131607ea0c3c12901ea06ac47a818711e106ae07a847104ba262c56d412981da03d456c88f315ba0894134898d01ad03b609480ab0c3604b408382cf01d904e61818550825302ac0948665020d04a6094848b0e96186c05541298156172409c81290bb617840eb80f508fa06ac0d68009106d06b60d6830a835721940d541d78c36251409481d710ca122c371830a83af10b41e984a30e6e1cb47bc8eb904d104e6055861b027223944a2839f020d04e61cf80f50156186c09c817f057217241a682d1057504e6217826911e208bc11e88d5073e03d42368107073e03d4055861b09161ecc28e830b0eaa09cc2c385c90bb604e40eb442f8f66083c055439f8f6606ac05541d783ae237a185c1490a3909661858bf88487110c217818304b108de1228236829f18942b54107880e379c12180f5020e0adc10e82b302fe17244b0804705a20d34561410781ea03b42038243073e041c4328aa50eb61ccc712820f0ede09a2083c0f5080e0e7c12180ed1bce0f4c245842d008e128c083873301e238946f8814f04d10a9661c82a518c9137626e8b6d012e2dea26ec09b0142)))) (q (q (ReplayFast.packedGroup 6 0x7840c88015098a017c22b8475008a0bb42b6800b0156164420c8385086e0a0c17e8090808b00a404682c6805f0b84081402380be025401081dd0322078429b80290082005426280ad00fa00bc24282e5008a008c051841701a22dba051c3d700aa116c27d402f844a0ae401480a3008202b400a81b1000610040ab83910122002c02a856d0256072c7968579005d01f602f8095004207740c881e10052010407c807d0a2e1b1a07cc0290082025401081e103ba064402f80ad002a14dc262848500062dbc161846501a202441c88517034d03461eb805100aa3bcc09581cb0c9d02b620482e7086a01f617682f31d2a1c8a02fc015098a03ec10e8029008200540d882c3091615f2017c5c5073d008604a8021002a13140568015035204fc01480410076157417082f30ada0d840d6859300be1254255802f009e040a02fc2c70076010402f802f074e0c7424c865503350086056803b090a005419b8029008204b474d83350042011427d832b063a01f42d3831700bd02b601480150352073404e4095802a00a404a803b0352072404e4095827a00a4020801505c206a40e48103009a0272046c57900bd01d60958118808313fc27c82c6803f070c00f4029825a02b404a827f05fe075c00a80290326023406882f7008201d407c84ff099a1004159800f0006115c08b80fb023611a4210848b03fa17042f34117839a04fc222849b070a0d7a07cc0d101eb00540d84041812a023400a80d105ee02b40148041099a06c2020c27f05fe09740d8828f02ae115c1e78591073218dc0e7859d02420102068c029012a09fc0db81b901a20b8c07a40d1805206e40db81b3032204fc04a827f05fe02fc1e7821d197e03a205fc39901a2045a046c09505be0f3c17f80ad00520644172808d027e026624280d10585023609f81b9039e074401683cf0b3a010624d80988053005407c8041005206a40e183cf0b3a005407c8f11012a0bfc1c282a480830054047808d002a02fc02081c101f20f3c24b8029012a09fc17f81d70ada100407782b3001e3a4c15f891503fa165c10183ac811b005407c83cf0082023404a80ab015a00a40eb82e5090a040c3e285690f9a0fac237817b0b31042e00a808f89fe03ba020c09504fe042a014c015035200a40008407015a010400a8131011e126c26087cb04c104c613a8041002a03e40f1813d026101060148275002a03e405681a9038a0f3c00083890b3a0102014c015035205141268275002a03e4056809506020bfc0e281bf079e0e242ce802900830e9c245849b08ae0482014ccc9177234e462a8cfb005201042864145802a03e4056809503ae02fc0a284c7002215b41f5817a828b005407c813181de13fc1e78275015a025413f81d7002a05142be813109162dbc16184cd01f6126c79783ca828b13fc13a82ab0692101c047810d093504c62be867b029218ec097849a817f00540d440ad812a0c0417f8015015a05bc05b80bf0372070c098824d074902fe04a82ff015a0c0400a816f017e07041d280b7036e0934098c447171e112c66341058586122c20340bf812a0bfc056827f197e02fc1e782e3020a087409f80e8811f06dc04780f9079d045e22a82c2815b02b404a827f036606fc0de810b820a03d61e780bf82ae0e62056c015012a0bfc180814502f2075c05581eb01ea13140568cd1029e045a056c015012a0bfc180814502f202ac0f580f5098a04c45e18bc5170214a401980ad029e1ae435180bf07be042a098c015012a0c0405581eb0306358c098814f8b2e06c2098c015012a075c17f8301015607ac07a81831ac605140bc84c5022f2dbc085c09504fe16b41c284ff099a3cbc48a82b2820b005407cc36b01dd03d659d8b1303062b82068c46501fa117204ac12d002a0c1c084834306d60da417b80ef027e06cc0da81b70372064c09c82d710e60b0c23380e905d600ec20d8661012a0f341c28410812b106c330841d0f7a0adc203831701170a94121849a80fb178c07a405f883202aa022c017020500f60aa8102802b00543ae8507007a007402f80150eba141c01e813b05c2011202fc13b00c203a427d40538a5e017c5e5841309b5005601e813b0912014c00a80610205005609680530912141c01e833502760bcc6f386b70bba081c27d80150206119407e831d00960134203807d0346065c1bb842f03860cba03ec24b0596022c09585ff021501a629780aa80cf04c40554053825a014c16f80ab0912141c01e83350006100409d8103019a067417480eb09a6083410085810b5a0dc4033805b051e06ec208406780ce0e2c0e0811680cf065c0e8828880a71224283803d02760bcc022c103007a141c19a80cd0d6e0834075402f825605da015c4b9008a2f745c984f10156014c5ec862900562f6c2a485a10b462f5c5ea8b69005e02b435e86870ad60d3c111819506022cf4084402b83b200aa029c4b9008a2f745c984f1005606645d98b69005e02b43598e5100a6135c17a4053805606645d98b93008a2f742788b69005e02b43598e5100d600ac0e2818f0a9e2f6a022c053008a2f645b4806705660d645ea8bdf0952101a033c067176600ac0cb8b93012a1aec34a8b69005e01f403481b716f102560338bb30056065c5c98b69005e01145ec84ed0159019e0228bd900ce2e4c04a814f0d95) (q (ReplayFast.packedGroup 6 0xc01f80ef004601041ba400f807e0134001800f09ea013c00585130b3e0c942bd827a809f000c065403f800600fa026c02704b62ca402684cf017501362448003009a118c0058372809b13d415684488097000c124403f802a032a013c17f000600fc1b2802701de01060dc800a807f05fc001802280770ca40d8401980320192001c12d000500e677986c6804b36c4271824d1a5d000e01483e9000614840a94003800600940168029005f053401f4003804a062c016802f019a00a40ce81710052000c15d8401053e1df2017c489020500b6244851900c2018c24f402585660c1c012848900520d0c1bc829f02fe0fa40a982ad0256115c01787e9071e00b2017c38d005b096c32d402b892e037c0708043063a0c0c10883cd056100962448029060e0d0c1bc817f005a162c015807f074e1584055839b005e149401281eb076a0c42017c17f0b1601fc0558363004b03b40bf821d01e2126c10a81151c4a1ccc22f8024805b00ac2448029060e0d0c1bc817f07d2037c0258153005e040a015c48900520c1c1a1837902fe0e9c076829f015600ac0168199086604e424d86c70a5e2412016c307091200a41a1837902fe0e9c01583b9005a10040708497085e00e416b804f0a3617140f8403980561224014830706860de40bf83a7077200b421780df055a0a7c0818139079a0c3a016c48900520d0c1bc828f034600b401f8102805b0c1406682d7037e016a015c48900520c1c1a1837902fe0e9c07683e9053201dc09c810703e20f6c2fc821d01fa00ac22e802d051e037c017c03904cd00b610e80fd020e0c1c03b8343091200a41bc813903e20f6c2fc802b08ba0fa40bf81a3007e037c133402b892e0e340e18043051d009e00a858c804b257c1318570804703d41ba400f89120ab41a2400b825a00160058007036e00540478025000e003c0028027074615b40448098800b00ac014800b015600941e083af0786001c0db81c1000a003c00a80c501de0d9c156811d12a221141b0802d00460e9c02f824311ba021c10d402d85c2005420a819d059e03a412183f708d100ae015800b000e070401281b7001e00b432f842f077202ac1e082e7044a00bc074846108b6014402a892101d608ac7a4402f85c20b0a016c00b000e0704016402b815600941e082b90052118c2338391043a009a012c00b000e070400b802b004a00b67a983c6804b00a40058007036e0704012802b002e003c055801500760cd401684670ca618cc10e8f0a805b1984203841b018a010400e801a8057002c00381b7038202ac01484ff09f200ea012c385002f002c00381b7038200a40124007800a00a400a812d000e01ac00b802d0566037c0ba802a805b001c026800b025a01ac01482b301c2036c00b800f093600bc0da8299005a01042008003074e069411884ee805f04b400b806b00520e146dc4017800e003c00a82b301be036422b8dfd057e085c00b8503005d01ae026812d015600a41e083af0786035c25d88dd12a23d84559405f81560f0c1d784bb156e13a4559404d8a3e002a022cceb1a2231bc2588d36805b0054077402b81560b240b58041074e0f9a003c015005603bc0148045000e01b427c812d000a003c0058015027e064c0c881b5064e0134016805f093605a41c28cea808b00ac03684f9025a003c055802907820eec1d783c301ae2a3c170815706ed00ae0968005001602ac0148015033201141e083bb075e0f0c06b8951151e0314015806b0142300c0b48c0480d72dfc5b98b75057a059c5bc402b812e026c039802b057a2dc2022c005001606640368029002a001c0b68165009a01ac0b48b1d008901b60968005001600a400a8075033201f4003814302da0594026806b86f601b40358c0c80fb02ac1e083bb075e0f0c06b8951151e12ec05b80c504c62ad203ac12d000a02ac0148015084e01d403e83af01c901f601480ab000e0db404984a680eb003c014839701ae12d420482ef003a140c5b7404d98a2024c6104045963613e429e83171242089400381730566037466c4005801602ac01481bd037600141e080d7008a01d478f812d009901d609e800f02ba00bc00581b30215013605583c3075e12ec2058277064d011609e800f097e0584017403b8a0a18241268d331a62168469a402585e20002002c00b037a00a40d981bb000a003c00a800b036603bc27f813d009a00ba007c00b015600a401d800f037a06ec0d98327004a0f0417180d700890096003840f0665003e0018401004a13e40078015062e14f417382b90a2a3bcc00182b30802245404f4025805200ec055807505c60f0400381570302096c0124075805202ac01d807505ca0f040038435004a0fac12d4075825a00a40558457007601d417683c109fe140c003822d080e009203ac00b002a00a40558075056600ec168808d08360bf42d883e3004a01f4203838501560f2c3e5843b067206d4130830901de1ccc39a85611c4a1c44198831910f901f607d8104804b00ec0128029002a01f2046c0290076062c00d407d87a234440598dcc80eb00ec0a183c105c6011417e8157072101161e183af077604b4547404182fe1352011c12b0a4601d2010c4d50b21002e0108029004614dc00a84c50082002c02f804503fe164202fc45708e9002e04a802103ba00a401180410a6e) (ReplayFast.packedGroup 6 0x9d420f86c680b704b4226812700b20c342e5853480b300cc237833b01e1015601980210311006e00d802902e1013e019813501460aa41f6403f806600841f6403587920c82019c03f025a00d401f80330b0601b201fc03f006704b401982630c4a0dc2019c12d006611ec01ac15b056500ce04b808b0646335439c873b0e6e1c2439687351c0a1094238808d01420b3404781d50b9e02ec08d83e5081a05143028549006a02b418d40218c4a00840278033080e098c250403380aa013c1238033087223ac0768263023d015602782410066002421c887e809f00cc02680fb09f600cc11f844d02020134010805480670494019807d0c4a101c23b804f0eb6262c39982971c4a0cc414085fd04be01c2027c613006601f40108625080e11dc05184870e6a16f431682a90146189465781170c0500ce02c847700fa013c24387350b7a028c30980ed0c5a173c07d84870e721cec27d83a903ce00ca02cc47700fa013c24387350b7a008405186250c2603b431685c90412121407a404f809e04941bf404f80fa189420380fb0eb61ccc39a86850b7a184c06e80ed09f610fc027853b02e604840b18297049e0a6c6dc404f8f9e03541408bab052d00ce05d8064804318940198021080e013c02c83df0b9e08fc03e8cd5084a1ccc342805a80e30b6c29d405b848a0a045d5829711f604c410440598c4a00842038033009e11dc02c805b089a01f4243842d0e6e1cb412281c7022a11e202dc47704722dbc24281ab010e016c23d804c80b7121c062873680b33a6c21f404f8c2611dc05181110c5a1e143c686850e92013c03e8f0d19aa121c2118b6f087d013e712824503d22eac0fb804f06620cfa027c0d5053601d40b984bb1b722d5c0274033848e08e41318dc901d9008601084f7062e132c73081ab00161cba010c12d0a32101c101820d00b21c9c01980210316016c0b5403398e632b46458c9b0066137c7084059848a101c10685190b9208e409180e30062016412182610286059423784a50e6a16f403880a30ebd0166018840700b205ac168805b04c2050c0b2846f094a1cd438885bd019601c61b7888512d209f4095405b804200a400d40518b0609dc01f875b0e7e1ad43998e2502c208ec3b78882807f00fc028805b0b0609dc0b0809503a6379c04b405b813a09dc0b04051825a00fc04d809f048e08f42c18793012100fe01f8051025a122c0978091013e04340a14051807e014424e858305460262028c03f00b6160c6f3809700620144248898d012901a614a8459070a004e00985e10341016e01f82470062186c02d8e9b045a03cc2b087390e762084039405b807e041c2e4820b007e00c404b814f01e60f542128567069a1cd439c873b104200d4123803100e6052427580ab05b201c4034805a8157123438080bd0d461d5c2b586190a9602bc341403f806202cc096809b013a12440288233007e0aca010c3630155000e001802080a7014c055401d80060072084c003021105ce00183ce82df000c176416d80060a0a0b5c00304b105a600185be82cb000c21d41618f2e02aa024c04901550576001826e82b7000c202406f800601ba0aac28d0155051e0a380aa81e7000c079415180060d020a7c00307a5052e001838282930c4c0554145830a02aa0a1c003067104f616080aa826b000c2ba80aa82631974055412b87e602aa093c28b0155049631c80aa82430814055411d8c6202aa064c0c90155040608080aa8237076c055411985aa02aa08bc0030c4d04563ba80aa821b3d84055410b80061322082c00312cd03e600184d081eb000c13840f184d602aa076c291015503ae14980aa81cb2cd405540e18006199a06ecb330155035e6f480aa81a31de405540cd9dfe02aa065c2210155031e33b80aa818b0ef405540bb8a5a02aa05bc589015502ce00189f28163168405540ad8ac602aa051c56501550286001855a813f000c54f409d80062aaa04dc0031541026600188a2812f000c09240958006235a048c00311a5023e001854c811b000c2a2408b800614fa044c3a10155021e1d980aa80fb0edc0554075877602aa039c5b7015501c629580aa80db000c1f0406b8b7202aa032c5bb0155016e0018948806302ac00182b307860eec0188123025a234c29f89f1018e07b40f98a9e806304b402d800301560e6c1e080310b3a0d44231805680b702ac00183c307820eec1cd805b00ca00c429f813515420bf40f68a9f00da27c403880030a7e09e403540718156000c1e183bb00ca14fc09a805b154207b454f82630c4501b611e819e80d7049c46940658156016c1e0839b08fe10dc0bb84aa80b704b402d405f82ae015c2bd826880b702ac00183a300620f041cd83850316000c24582fd05060f1402d85db0026144c381805680b714443a580b100ad01560c584b280a3000c0a5404f849e123a026c02d067d012e29380470a7500fe0018aab008e2362016c0030a7e002411f4027848a0542007c37f047e000c087840500e207d2001c12d004e02ac001804f002a002c2bd800f0372027436f802d0096100a007c027009e00fc1dc80ed001600542bd800f01de06a414f81bf021a022c013804f007e0ee400a80ef053e043407680ab001e000c01683c1070e126c6dc403f801600540e181cf0351009e013840680470714005400f801e))) (q (q (ReplayFast.packedGroup 6 0x13e0648032809b0fec007404b855200ca024c119001d011e11d800e80870ec400740418e9a003a01fc39d006500ee4c0803280130024019403981a200ca01bc079006500be1a98032805b0cec019402b86b600ca014c46f0065009e123800e804b09e4007402384fa003a00fc089006500760108ab88037008455a4019855e003a008c02111cd003601088ec8017008447040018b96003c01080030792002c1d380290002091c17e8077001a057464c818b0036146403080630656036c07480b5056a081c0b4400d801a000c00581a300ee042c07c802900020bf424b818b07d2006c0a9832b07ba0acc02184510c010036019800f00060f2400583a70052000412382fd050a0d1c0068caf03160fa400d815300ee037c0318cc5054236f40e181c1017d0036019800f001a00a41a38247050a0d746538dc30162062c6e3801b0386037c6d882a119890036019800f00520d1c1238285188a306c62380b10316312400d81c301be30e41508c308017003c019802100060bf41e480010016091c1cd81510eb61cfc34d80a900fe055c480400b80ba062c00d4001800607ec11780e700060f24203800f004200cc001830107d20e6c1e481fb000214941238151022e12bc142828702aa024c1ae8c67036e07040124001801e000c0fd8525048e00340008c2d16e2055c00581b7038230941268c3880170084019800307920bf46088399018e002c3b486f311d9003600183c9080d002e019800f0042000c12383c90736161c03587610ed212043a4875b0b3a2b5a001c033001e008424b800300160bf40c5800d06160c5403180610b96146406c80e9080214941f4812d00ea091c0ab84570586015c052846b0b0e23b4473842502910036005801500bd002e00684971bce055c22b8159003a002c0b784c30a06009c10b400b801a122c16181570b0604b4001800b072a07e409c8595002206bc1df40118282004409f80190f3e3d4c029400b801a122c00e8157092e115c0ac82c30802160c001857b0722106c01d82730556002c00f8141002204fc00c80530f3d007e20082b3045200ac017401d82ae0034245813b029a0fd4081400d800600cc010812d00ea10e4476846f019a1cdc00688e71d360fa42e482d101d623da006c033004204b4476846f019a1cdc384842b05a6019c442400b883a102427a8038800700cc007800b000601d4006801502ae09e400e81c103860e5200ec033008e36ba006c00f006601d41238015005a30aa005c00f0066000c03a82470926068c006801509b22ce46a78c2b1a3a0b1403c807b06b60d4c09b8c7702ae03dc12b800b0d0601fc04186a904d2161416980c30171002e007849301ee1d3412b8f7c800700dc00584ff02ae000c1ca82690726154c070801d02de1024181801108a62dba001c003004600da005c033001e01d401f8003006e002c01181bf003e09e46838db51a4e318c67087ff190100fe0018041006d000e019800f006e01d4123800304f2352c00f800a8007003c0198075048e13fc0d48003178205f40e8800a806f003c0198075048e00fc6a78049035200cc0078075048e00dc13c8d4a806f003c0198021048e01d4615835306b615646668037026613cc1628b3909b2124c07b85b507b2316435986b90102397406185850d523894341873304a6185c30c80cd1a7a12f400485090ba2356c27e83cc809306c401fc03f001e012402581c3037e09e4019807518c633846d78d07010600dc2868b291b65012e0ab83948093003c0198075009209e40258dae8093003c13c8049009706d40774049806601d4023cdb506ba30da01fc00f006601d40e0807f048e124c13c80f70e9a36bc5a7834b014e1aa41ad835306ba1a0c6da82570332349a010c12d004200ca01ac75b006500b60198d6d1aad003e0198049001e0aa4159400f808e003c14b802d025a1ea401f402d806600b402680550b920124140800f052e157c19886a91c0a0ff421f8431009500b602a8281009200d4009802c806b00cc2e4800f052e01240878047006a10dc1e4835707da013c23b83310c2639ea02ac055025a00fa02ac00f052e09b4026c049005a004c1404049808e003c024837f01aa0a5a024c033025a015401082fb009200cc0968055009a01f423784870e6e1cb4216833d022a0eaa02ac0330b060084023800f01aa0e02025c72f0bca2cf42ee86e30015011e0968047009a048c0198021008e0fc4723804c808f0acc09180330096011c159875b0e66015415484410afd0156019846f008e0dfc19e80e50755012e02a804b0565015601980210b0610f2024c56f001e083c14e4047808e012402c818b1c9a00cc044800f024601540fa833f06fe1d6c39c873b0f960eac2c3811a80b300cc0238049001e0acc091805503ea0cfc41082128093003c29882330a4d011e1598033005a11bc087800f00aa07d402585fd0c36166a009c6bf0065003e01982b30246004c0f78647053204b401880471b7200a41f4805b08e6003c1f7804c808f191c0968384802700cc06781070092062c159812d0062048c323800f00aa0e1402685ed008e10b423780591df2149c13a849705fa201c00985ff02be08da009c48b0182004a024c033056604b401881230c8e04240078055070a01342f68047085a035c024846f054e3be411c83c5067a) (ReplayFast.packedGroup 4 0x33439f84390e721cec35a87330d0a009c096800f115a379c4538129115e00440068109009e0022008c0010c3600a419182390032098413a80490baa046a006c0010316122c16180ff01fa0cac15f814d0079002e0008439020e003c3d0400980062292003c12d000e000401a87331c4a010403f80250646010c39f86b50916009c36a801904720364004811300d20acc0ab804b02722aea004c0010026016a003c12d000e008c00483311c4a1bbc023895c800f0004004800710ba083c505400780020024087814b1416379c07b8615009a01bc02b8ab3000601dc004885d0212062c069800586563a4a000c12d0002001421c800d0212000c00d803b010a1c7c3588040800b0004084800305660014091800b00960072002c001063e0acc01487310e661c5c016803b009e3a9401f807f0b0e048c008800707d100060968407002e00ac010800102e6005407781b90009005e0158001003e13fc0708016805700040b9801f0042005467584b716b22d5c0f28dc100a215840cc8c431a6e00dc015802f04ae095422783d90ec21acc5a3807280a300040b98054802b041400a80548043000400f802702e6101c6ae401f8646007c00d400f80420144007405b8546003a02cc147001d00ce09e803280af1834019405586aa00ca029c11d001d)) (q (ReplayFast.packedGroup 2 0x185446e803300a602dc3b0879900d619ac29280390316061c0b64009800204b424583230052009c066873f0d6a002c00480cf048a044c03485ff05f2057c13a8235003200140068207070a0fe2006c38500190016069812d02e6042403b818b000900366ae8d1119d606d40e0816700890026000800b0052) (ReplayFast.packedGroup 1 0x7000204b42c18009000622a46f388e311d610a443f81150efe1ad402c4003800204b400485830f5e009c018848b0226001447780690006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25186 : (runProg 6 (evenMask 217) (s25186,get4 s25186 0) p25186).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H3_R1_H4_R1_H1_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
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
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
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
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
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
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1469 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1562 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1564 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1565 := (m.upC 29 1 [21, 13, 61] (by decide))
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
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1666 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1744 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1773 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1776 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1843 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1961 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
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
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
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
  have Z2174 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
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
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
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
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2641 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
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
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4557 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4601 := (m.poolC true [35, 47] [16] 0 0 (by decide))
  have Z4603 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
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
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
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
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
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
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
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
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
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
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 30] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 39] [40] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6477 := (m.poolC false [23, 53] [40] 0 0 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6605 := (m.poolC false [30, 39] [40] 0 0 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6669 := (m.poolC false [39, 63] [40] 0 0 (by decide))
  have Z6671 := (m.poolC false [39, 63] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 30, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h22 h29 h64 h70 h76 h78 h84 h87 h90 h120 h124
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u74 := (R u90 (R u78 (R u76 Z497 76) 78) 90)
  have u12 := (R u76 Z565 76)
  have u14 := (R u78 Z671 78)
  have u23 := (R u87 Z1148 87)
  have u26 := (R u90 Z1307 90)
  have u93 := (R u29 Z1466 29)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s25186 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z4560,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u90 Z1335 90),(R Z5694 u120 120),(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨(R u43 Z2224 43),(R Z6880 u64 64),(R u43 Z2224 43),(R u43 Z2224 43)⟩,(R Z3047 u124 124)⟩,⟨⟨(R u8 Z302 8),(R (R Z5204 u84 84) u120 120),(R u8 Z302 8),(R u8 Z302 8)⟩,⟨Z1582,(R (R Z5811 u120 120) u124 124),Z1582,Z1582⟩,⟨(R u109 Z2360 109),(R Z7266 u74 74),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3322⟩,⟨⟨(R u78 Z713 78),(R (R Z5320 u22 22) u84 84),(R u78 Z713 78),(R u78 Z713 78)⟩,⟨(R u107 Z1819 107),Z6116,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2555 113),Z7531,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3637⟩,⟨⟨Z1004,(R Z5464 u22 22),Z1004,Z1004⟩,⟨Z2018,(R Z6752 u74 74),Z2018,Z2018⟩,⟨(R Z2783 u120 120),(R Z7758 u64 64),(R Z2783 u120 120),(R Z2783 u120 120)⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4603,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1383,(R Z5757 u120 120),Z1383,Z1383⟩,⟨(R u107 Z2241 107),(R Z6953 u70 70),(R u107 Z2241 107),(R u107 Z2241 107)⟩,(R u109 Z3143 109)⟩,⟨⟨(R u8 Z366 8),Z5249,(R u8 Z366 8),(R u8 Z366 8)⟩,⟨Z1626,Z5830,Z1626,Z1626⟩,⟨(R Z2457 u16 16),(R Z7371 u16 16),(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3415⟩,⟨⟨Z776,(R Z5362 u84 84),Z776,Z776⟩,⟨Z1876,(R Z6348 u64 64),Z1876,Z1876⟩,⟨(R u113 Z2617 113),(R Z7587 u64 64),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3707⟩,⟨⟨Z1132,(R Z5482 u22 22),Z1132,Z1132⟩,⟨Z2052,Z6793,Z2052,Z2052⟩,⟨Z2841,Z7789,Z2841,Z2841⟩,Z4206⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4648,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1431,Z5774,Z1431,Z1431⟩,⟨(R u45 Z2300 45),(R Z7024 u70 70),(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3208⟩,⟨⟨Z512,Z5276,Z512,Z512⟩,⟨Z1673,Z5856,Z1673,Z1673⟩,⟨(R u113 Z2507 113),(R Z7410 u64 64),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3500⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5390 u84 84),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1913,Z6484,Z1913,Z1913⟩,⟨(R (R Z2678 u84 84) u124 124),(R Z7642 u64 64),(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩,Z3765⟩,⟨⟨(R u87 Z1182 87),(R (R Z5500 u22 22) u124 124),(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨(R u8 Z2068 8),Z6823,(R u8 Z2068 8),(R u8 Z2068 8)⟩,⟨(R u113 Z2921 113),(R Z7822 u64 64),(R u113 Z2921 113),(R u113 Z2921 113)⟩,(R Z4276 u84 84)⟩⟩,⟨⟨⟨(R u76 Z176 76),Z4704,(R u76 Z176 76),(R u76 Z176 76)⟩,⟨Z1519,(R Z5792 u120 120),Z1519,Z1519⟩,⟨(R u109 Z2324 109),(R Z7144 u64 64),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3262⟩,⟨⟨(R u76 Z609 76),Z5296,(R u76 Z609 76),(R u76 Z609 76)⟩,⟨Z1769,Z5982,Z1769,Z1769⟩,⟨(R u49 Z2523 49),Z7462,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3578⟩,⟨⟨(R u87 Z981 87),(R Z5411 u84 84),(R u87 Z981 87),(R u87 Z981 87)⟩,⟨Z1965,(R Z6713 u70 70),Z1965,Z1965⟩,⟨Z2734,Z7679,Z2734,Z2734⟩,Z3826⟩,⟨⟨(R u87 Z1199 87),Z5670,(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨Z2174,Z6850,Z2174,Z2174⟩,(R u90 Z2990 90),(R Z4330 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4572,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u90 Z1344 90),(R Z5698 u120 120),(R u90 Z1344 90),(R u90 Z1344 90)⟩,⟨(R u107 Z2228 107),(R Z6889 u70 70),(R u107 Z2228 107),(R u107 Z2228 107)⟩,(R Z3075 u64 64)⟩,⟨⟨(R u87 Z342 87),(R Z5210 u22 22),(R u87 Z342 87),(R u87 Z342 87)⟩,⟨Z1591,(R Z5815 u124 124),Z1591,Z1591⟩,⟨(R u109 (R u78 Z2364 78) 109),(R Z7299 u16 16),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,Z3331⟩,⟨⟨(R u78 (R Z721 u70 70) 78),(R (R (R Z5324 u22 22) u84 84) u124 124),(R u78 (R Z721 u70 70) 78),(R u78 (R Z721 u70 70) 78)⟩,⟨Z1843,(R Z6204 u74 74),Z1843,Z1843⟩,⟨Z2575,Z7541,Z2575,Z2575⟩,Z3654⟩,⟨⟨Z1008,(R Z5468 u22 22),Z1008,Z1008⟩,⟨Z2025,(R Z6769 u16 16),Z2025,Z2025⟩,⟨Z2795,Z7771,Z2795,Z2795⟩,Z3875⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4612 u124 124),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1389,Z5762,Z1389,Z1389⟩,⟨(R u43 Z2245 43),(R Z6974 u70 70),(R u43 Z2245 43),(R u43 Z2245 43)⟩,Z3176⟩,⟨⟨(R (R u8 Z378 8) u16 16),Z5253,(R (R u8 Z378 8) u16 16),(R (R u8 Z378 8) u16 16)⟩,⟨(R Z1647 u64 64),(R Z5834 u120 120),(R Z1647 u64 64),(R Z1647 u64 64)⟩,⟨Z2481,(R Z7383 u16 16),Z2481,Z2481⟩,Z3462⟩,⟨⟨(R u76 Z810 76),(R Z5377 u84 84),(R u76 Z810 76),(R u76 Z810 76)⟩,⟨Z1880,(R Z6400 u64 64),Z1880,Z1880⟩,⟨Z2641,Z7607,Z2641,Z2641⟩,Z3716⟩,⟨⟨(R Z1142 u70 70),(R Z5486 u22 22),(R Z1142 u70 70),(R Z1142 u70 70)⟩,⟨(R u8 Z2056 8),Z6798,(R u8 Z2056 8),(R u8 Z2056 8)⟩,⟨Z2847,(R Z7793 u64 64),Z2847,Z2847⟩,Z4220⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4664 u124 124),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u90 (R u76 Z1451 76) 90),Z5778,(R u90 (R u76 Z1451 76) 90),(R u90 (R u76 Z1451 76) 90)⟩,⟨(R u45 Z2309 45),(R (R Z7035 u64 64) u70 70),(R u45 Z2309 45),(R u45 Z2309 45)⟩,(R Z3232 u64 64)⟩,⟨⟨(R u107 (R u76 Z542 76) 107),(R Z5281 u120 120),(R u107 (R u76 Z542 76) 107),(R u107 (R u76 Z542 76) 107)⟩,⟨(R u49 (R u1 Z1697 1) 49),(R Z5860 u124 124),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u113 Z2511 113),(R Z7422 u64 64),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3519⟩,⟨⟨(R Z906 u22 22),(R (R Z5394 u84 84) u124 124),(R Z906 u22 22),(R Z906 u22 22)⟩,⟨(R u109 Z1930 109),Z6538,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u49 Z2682 49),(R Z7659 u64 64),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3794⟩,⟨⟨(R u87 Z1186 87),(R (R Z5504 u22 22) u120 120),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z2080,Z6833,Z2080,Z2080⟩,⟨Z2946,Z7833,Z2946,Z2946⟩,(R Z4288 u84 84)⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z4716 u120 120),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u78 Z1559 78),(R Z5799 u124 124),(R u78 Z1559 78),(R u78 Z1559 78)⟩,⟨(R u109 Z2328 109),Z7158,(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3300⟩,⟨⟨(R u76 (R Z614 u74 74) 76),(R Z5303 u120 120),(R u76 (R Z614 u74 74) 76),(R u76 (R Z614 u74 74) 76)⟩,⟨Z1775,Z6005,Z1775,Z1775⟩,⟨(R u49 Z2527 49),Z7476,(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3601⟩,⟨⟨Z992,(R (R Z5415 u84 84) u124 124),Z992,Z992⟩,⟨Z1980,(R Z6721 u70 70),Z1980,Z1980⟩,⟨(R Z2757 u22 22),(R Z7686 u64 64),(R Z2757 u22 22),(R Z2757 u22 22)⟩,Z3831⟩,⟨⟨Z1219,Z5675,Z1219,Z1219⟩,⟨(R Z2203 u74 74),Z6858,(R Z2203 u74 74),(R Z2203 u74 74)⟩,Z2999,Z4474⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4580 u124 124),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u90 (R Z1354 u74 74) 90),(R (R Z5702 u120 120) u124 124),(R u90 (R Z1354 u74 74) 90),(R u90 (R Z1354 u74 74) 90)⟩,⟨(R u107 Z2233 107),(R (R Z6900 u64 64) u70 70),(R u107 Z2233 107),(R u107 Z2233 107)⟩,(R u45 Z3108 45)⟩,⟨⟨(R Z348 u72 72),(R Z5215 u22 22),(R Z348 u72 72),(R Z348 u72 72)⟩,⟨(R u87 Z1607 87),(R Z5819 u120 120),(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z7333 u16 16),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3375⟩,⟨⟨(R Z746 u16 16),(R Z5354 u84 84),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1862,Z6296,Z1862,Z1862⟩,⟨(R u49 Z2591 49),(R Z7556 u64 64),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3672⟩,⟨⟨(R u87 Z1071 87),(R Z5472 u22 22),(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z2043,Z6781,Z2043,Z2043⟩,⟨Z2827,Z7780,Z2827,Z2827⟩,Z3880⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4628,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1399,Z5766,Z1399,Z1399⟩,⟨(R u107 Z2269 107),(R (R Z7000 u64 64) u70 70),(R u107 Z2269 107),(R u107 Z2269 107)⟩,(R Z3182 u64 64)⟩,⟨⟨(R u1 Z414 1),Z5268,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R (R Z1651 u16 16) u64 64),(R Z5843 u120 120),(R (R Z1651 u16 16) u64 64),(R (R Z1651 u16 16) u64 64)⟩,⟨(R u49 Z2490 49),Z7398,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3467⟩,⟨⟨(R u76 Z822 76),(R Z5381 u84 84),(R u76 Z822 76),(R u76 Z822 76)⟩,⟨Z1886,Z6452,Z1886,Z1886⟩,⟨Z2648,Z7618,Z2648,Z2648⟩,Z3756⟩,⟨⟨(R Z1147 u70 70),(R (R Z5491 u22 22) u124 124),(R Z1147 u70 70),(R Z1147 u70 70)⟩,⟨Z2060,(R Z6805 u64 64),Z2060,Z2060⟩,⟨Z2856,(R Z7802 u64 64),Z2856,Z2856⟩,Z4236⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4680 u120 120),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u29 Z1471 29),Z5782,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 Z2313 109),Z7089,(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3237⟩,⟨⟨(R u107 Z551 107),Z5286,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1731,(R Z5865 u120 120),Z1731,Z1731⟩,⟨(R u113 Z2515 113),(R Z7433 u64 64),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3546⟩,⟨⟨(R Z932 u84 84),(R Z5398 u84 84),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1949,Z6620,Z1949,Z1949⟩,⟨(R u49 Z2700 49),Z7668,(R u49 Z2700 49),(R u49 Z2700 49)⟩,Z3810⟩,⟨⟨(R u87 Z1190 87),(R Z5508 u22 22),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨(R (R Z2100 u72 72) u120 120),Z6840,(R (R Z2100 u72 72) u120 120),(R (R Z2100 u72 72) u120 120)⟩,⟨(R Z2968 u26 26),(R Z7839 u64 64),(R Z2968 u26 26),(R Z2968 u26 26)⟩,(R Z4296 u84 84)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z4728 u124 124),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u90 (R u78 Z1564 78) 90),(R Z5803 u120 120),(R u90 (R u78 Z1564 78) 90),(R u90 (R u78 Z1564 78) 90)⟩,⟨(R u45 Z2332 45),(R (R Z7176 u16 16) u74 74),(R u45 Z2332 45),(R u45 Z2332 45)⟩,(R Z3314 u120 120)⟩,⟨⟨Z618,(R (R Z5307 u120 120) u124 124),Z618,Z618⟩,⟨Z1780,Z6012,Z1780,Z1780⟩,⟨(R u49 Z2531 49),(R Z7482 u64 64),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3615⟩,⟨⟨Z996,(R Z5446 u22 22),Z996,Z996⟩,⟨Z1990,(R (R Z6730 u64 64) u70 70),Z1990,Z1990⟩,⟨Z2769,Z7707,Z2769,Z2769⟩,Z3847⟩,⟨⟨(R u87 Z1229 87),Z5682,(R u87 Z1229 87),(R u87 Z1229 87)⟩,⟨(R u43 Z2212 43),Z6869,(R u43 Z2212 43),(R u43 Z2212 43)⟩,(R u43 Z3009 43),Z4492⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4588,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1360,Z5753,Z1360,Z1360⟩,⟨(R u107 Z2237 107),(R (R Z6922 u16 16) u70 70),(R u107 Z2237 107),(R u107 Z2237 107)⟩,(R u45 (R u29 Z3125 29) 45)⟩,⟨⟨(R u8 Z359 8),(R (R Z5219 u22 22) u124 124),(R u8 Z359 8),(R u8 Z359 8)⟩,⟨Z1617,Z5826,Z1617,Z1617⟩,⟨(R u109 (R u107 Z2420 107) 109),(R (R Z7342 u16 16) u64 64),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3392⟩,⟨⟨Z750,(R Z5358 u84 84),Z750,Z750⟩,⟨Z1867,Z6320,Z1867,Z1867⟩,⟨(R u113 Z2605 113),Z7567,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3682⟩,⟨⟨Z1125,(R (R Z5478 u22 22) u124 124),Z1125,Z1125⟩,⟨Z2048,Z6787,Z2048,Z2048⟩,⟨(R u87 Z2831 87),Z7784,(R u87 Z2831 87),(R u87 Z2831 87)⟩,Z3884⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4636 u120 120),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1413,(R Z5770 u120 120),Z1413,Z1413⟩,⟨(R u107 (R u76 Z2275 76) 107),(R (R Z7015 u64 64) u70 70),(R u107 (R u76 Z2275 76) 107),(R u107 (R u76 Z2275 76) 107)⟩,Z3199⟩,⟨⟨(R (R Z481 u12 12) u14 14),Z5272,(R (R Z481 u12 12) u14 14),(R (R Z481 u12 12) u14 14)⟩,⟨Z1666,(R Z5850 u124 124),Z1666,Z1666⟩,⟨(R u49 Z2496 49),Z7403,(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3493⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z5385 u84 84),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1890,Z6469,Z1890,Z1890⟩,⟨Z2652,(R Z7626 u64 64),Z2652,Z2652⟩,Z3761⟩,⟨⟨(R u87 Z1178 87),(R (R Z5496 u22 22) u124 124),(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨(R u8 Z2064 8),(R Z6817 u64 64),(R u8 Z2064 8),(R u8 Z2064 8)⟩,⟨(R Z2865 u64 64),(R Z7807 u64 64),(R Z2865 u64 64),(R Z2865 u64 64)⟩,Z4252⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4694 u120 120),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u29 Z1477 29),(R Z5786 u124 124),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2317 109),Z7112,(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3246⟩,⟨⟨(R u107 Z558 107),Z5290,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1754,(R (R Z5869 u120 120) u124 124),Z1754,Z1754⟩,⟨(R u113 Z2519 113),Z7447,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3557⟩,⟨⟨Z960,(R Z5407 u84 84),Z960,Z960⟩,⟨Z1959,(R Z6671 u64 64),Z1959,Z1959⟩,⟨(R u113 Z2714 113),Z7675,(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3817⟩,⟨⟨(R u87 Z1194 87),Z5666,(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6844,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2978,(R Z7847 u64 64),Z2978,Z2978⟩,(R Z4308 u84 84)⟩⟩,⟨⟨⟨(R u8 Z251 8),(R Z5199 u84 84),(R u8 Z251 8),(R u8 Z251 8)⟩,⟨(R u29 Z1575 29),(R Z5807 u120 120),(R u29 Z1575 29),(R u29 Z1575 29)⟩,⟨(R u109 Z2356 109),(R Z7233 u74 74),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3318⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R (R Z5315 u22 22) u84 84),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u43 Z1789 43),(R Z6068 u70 70),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2551 113),Z7496,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3620⟩,⟨⟨Z1000,(R (R Z5450 u22 22) u120 120),Z1000,Z1000⟩,⟨(R Z1994 u70 70),Z6738,(R Z1994 u70 70),(R Z1994 u70 70)⟩,⟨Z2779,(R Z7747 u64 64),Z2779,Z2779⟩,Z3860⟩,⟨⟨(R u90 Z1283 90),Z5688,(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨(R u43 Z2218 43),(R Z6873 u64 64),(R u43 Z2218 43),(R u43 Z2218 43)⟩,(R u107 Z3041 107),Z4554⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4564,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u90 Z1337 90),(R Z5695 u124 124),(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨(R u43 Z2225 43),(R Z6886 u70 70),(R u43 Z2225 43),(R u43 Z2225 43)⟩,Z3067⟩,⟨⟨(R u8 Z305 8),(R (R Z5205 u84 84) u124 124),(R u8 Z305 8),(R u8 Z305 8)⟩,⟨(R u29 Z1584 29),(R Z5812 u120 120),(R u29 Z1584 29),(R u29 Z1584 29)⟩,⟨(R u109 Z2361 109),(R (R Z7271 u64 64) u74 74),(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3323⟩,⟨⟨(R u78 (R (R Z718 u70 70) u74 74) 78),(R (R Z5321 u22 22) u84 84),(R u78 (R (R Z718 u70 70) u74 74) 78),(R u78 (R (R Z718 u70 70) u74 74) 78)⟩,⟨(R u107 Z1827 107),Z6140,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2556 113),Z7534,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3639⟩,⟨⟨Z1005,(R Z5465 u22 22),Z1005,Z1005⟩,⟨Z2020,(R Z6754 u74 74),Z2020,Z2020⟩,⟨(R Z2784 u120 120),(R Z7762 u64 64),(R Z2784 u120 120),(R Z2784 u120 120)⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4604,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1385,(R Z5758 u124 124),Z1385,Z1385⟩,⟨Z2242,(R Z6965 u70 70),Z2242,Z2242⟩,(R u109 Z3145 109)⟩,⟨⟨(R u8 Z369 8),Z5250,(R u8 Z369 8),(R u8 Z369 8)⟩,⟨Z1627,Z5831,Z1627,Z1627⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z7376 u16 16) u64 64),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3417⟩,⟨⟨(R u78 (R u76 Z804 76) 78),(R Z5373 u84 84),(R u78 (R u76 Z804 76) 78),(R u78 (R u76 Z804 76) 78)⟩,⟨Z1877,Z6356,Z1877,Z1877⟩,⟨Z2626,Z7600,Z2626,Z2626⟩,Z3708⟩,⟨⟨Z1134,(R Z5483 u22 22),Z1134,Z1134⟩,⟨(R u8 Z2053 8),Z6794,(R u8 Z2053 8),(R u8 Z2053 8)⟩,⟨Z2843,(R Z7790 u64 64),Z2843,Z2843⟩,Z4208⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4652,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R Z1437 u12 12) u26 26),(R Z5775 u120 120),(R (R Z1437 u12 12) u26 26),(R (R Z1437 u12 12) u26 26)⟩,⟨(R u45 Z2301 45),(R (R Z7026 u64 64) u70 70),(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3209⟩,⟨⟨(R u43 Z525 43),Z5278,(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1674,(R (R Z5857 u120 120) u124 124),Z1674,Z1674⟩,⟨(R u113 Z2508 113),Z7412,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3501⟩,⟨⟨Z883,(R Z5391 u84 84),Z883,Z883⟩,⟨(R u109 Z1918 109),(R Z6492 u64 64),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R (R (R Z2679 u84 84) u120 120) u124 124),Z7647,(R (R (R Z2679 u84 84) u120 120) u124 124),(R (R (R Z2679 u84 84) u120 120) u124 124)⟩,Z3769⟩,⟨⟨(R u87 Z1183 87),(R Z5501 u22 22),(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨(R u8 Z2069 8),Z6824,(R u8 Z2069 8),(R u8 Z2069 8)⟩,⟨(R u113 Z2928 113),(R Z7826 u64 64),(R u113 Z2928 113),(R u113 Z2928 113)⟩,(R Z4280 u84 84)⟩⟩,⟨⟨⟨(R u76 Z182 76),Z4708,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨(R u29 Z1523 29),Z5796,(R u29 Z1523 29),(R u29 Z1523 29)⟩,⟨(R u109 Z2325 109),Z7146,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3263⟩,⟨⟨(R u76 Z610 76),Z5298,(R u76 Z610 76),(R u76 Z610 76)⟩,⟨Z1770,Z5984,Z1770,Z1770⟩,⟨(R u49 Z2524 49),Z7463,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3581⟩,⟨⟨(R Z986 u84 84),(R (R (R Z5412 u84 84) u120 120) u124 124),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1966,(R Z6716 u70 70),Z1966,Z1966⟩,⟨Z2745,(R Z7681 u64 64),Z2745,Z2745⟩,Z3828⟩,⟨⟨(R u87 Z1200 87),Z5671,(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨Z2175,Z6851,Z2175,Z2175⟩,(R u90 Z2991 90),(R Z4332 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4574 u120 120),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u90 Z1346 90),(R Z5699 u124 124),(R u90 Z1346 90),(R u90 Z1346 90)⟩,⟨(R u107 Z2229 107),(R Z6893 u70 70),(R u107 Z2229 107),(R u107 Z2229 107)⟩,(R Z3077 u64 64)⟩,⟨⟨(R u87 Z343 87),(R Z5212 u22 22),(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R u87 Z1603 87),Z5816,(R u87 Z1603 87),(R u87 Z1603 87)⟩,⟨(R u109 (R u78 Z2365 78) 109),(R (R Z7306 u16 16) u64 64),(R u109 (R u78 Z2365 78) 109),(R u109 (R u78 Z2365 78) 109)⟩,Z3341⟩,⟨⟨(R u78 (R (R Z722 u70 70) u74 74) 78),(R (R Z5325 u22 22) u84 84),(R u78 (R (R Z722 u70 70) u74 74) 78),(R u78 (R (R Z722 u70 70) u74 74) 78)⟩,⟨Z1853,(R (R Z6232 u64 64) u74 74),Z1853,Z1853⟩,⟨(R u49 Z2576 49),Z7552,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3656⟩,⟨⟨Z1009,(R (R Z5469 u22 22) u120 120),Z1009,Z1009⟩,⟨Z2026,(R Z6773 u16 16),Z2026,Z2026⟩,⟨(R Z2809 u23 23),(R Z7775 u64 64),(R Z2809 u23 23),(R Z2809 u23 23)⟩,Z3877⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4616,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1390,Z5763,Z1390,Z1390⟩,⟨(R u43 Z2247 43),(R Z6976 u70 70),(R u43 Z2247 43),(R u43 Z2247 43)⟩,Z3177⟩,⟨⟨(R (R u8 Z379 8) u16 16),(R Z5254 u120 120),(R (R u8 Z379 8) u16 16),(R (R u8 Z379 8) u16 16)⟩,⟨(R (R Z1648 u16 16) u64 64),(R Z5835 u124 124),(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨Z2482,(R (R Z7387 u16 16) u64 64),Z2482,Z2482⟩,Z3463⟩,⟨⟨(R u78 (R u76 Z815 76) 78),(R (R Z5378 u84 84) u120 120),(R u78 (R u76 Z815 76) 78),(R u78 (R u76 Z815 76) 78)⟩,⟨Z1882,Z6404,Z1882,Z1882⟩,⟨Z2645,(R Z7611 u64 64),Z2645,Z2645⟩,Z3719⟩,⟨⟨Z1143,(R Z5487 u22 22),Z1143,Z1143⟩,⟨Z2057,Z6800,Z2057,Z2057⟩,⟨Z2850,(R Z7795 u64 64),Z2850,Z2850⟩,Z4228⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4668,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u29 Z1467 29),(R Z5779 u120 120),(R u29 Z1467 29),(R u29 Z1467 29)⟩,⟨(R u45 Z2310 45),(R Z7056 u16 16),(R u45 Z2310 45),(R u45 Z2310 45)⟩,(R Z3234 u64 64)⟩,⟨⟨(R u107 (R u76 Z545 76) 107),(R Z5282 u124 124),(R u107 (R u76 Z545 76) 107),(R u107 (R u76 Z545 76) 107)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5862,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2512 113),Z7424,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3521⟩,⟨⟨(R (R Z908 u22 22) u26 26),(R Z5395 u84 84),(R (R Z908 u22 22) u26 26),(R (R Z908 u22 22) u26 26)⟩,⟨(R u109 Z1931 109),Z6540,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u49 Z2687 49),Z7661,(R u49 Z2687 49),(R u49 Z2687 49)⟩,Z3795⟩,⟨⟨(R u87 Z1187 87),(R (R Z5505 u22 22) u120 120),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z2086,Z6834,Z2086,Z2086⟩,⟨Z2947,Z7834,Z2947,Z2947⟩,(R Z4293 u84 84)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z4717 u120 120),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u78 Z1561 78),Z5800,(R u78 Z1561 78),(R u78 Z1561 78)⟩,⟨Z2329,Z7159,Z2329,Z2329⟩,Z3306⟩,⟨⟨(R u76 (R Z615 u74 74) 76),(R Z5304 u124 124),(R u76 (R Z615 u74 74) 76),(R u76 (R Z615 u74 74) 76)⟩,⟨Z1776,Z6006,Z1776,Z1776⟩,⟨(R u49 Z2528 49),(R Z7478 u64 64),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3602⟩,⟨⟨Z993,(R Z5417 u84 84),Z993,Z993⟩,⟨Z1981,(R Z6722 u70 70),Z1981,Z1981⟩,⟨(R Z2759 u22 22),(R Z7687 u64 64),(R Z2759 u22 22),(R Z2759 u22 22)⟩,Z3832⟩,⟨⟨(R u8 Z1220 8),Z5678,(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨(R Z2204 u74 74),(R Z6862 u64 64),(R Z2204 u74 74),(R Z2204 u74 74)⟩,(R u43 Z3002 43),Z4476⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4582,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u90 (R Z1356 u74 74) 90),(R Z5703 u120 120),(R u90 (R Z1356 u74 74) 90),(R u90 (R Z1356 u74 74) 90)⟩,⟨(R u107 Z2234 107),(R (R Z6902 u70 70) u74 74),(R u107 Z2234 107),(R u107 Z2234 107)⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨(R u8 Z354 8),(R Z5216 u22 22),(R u8 Z354 8),(R u8 Z354 8)⟩,⟨Z1608,Z5823,Z1608,Z1608⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z7338 u16 16),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3376⟩,⟨⟨(R Z747 u16 16),(R Z5355 u84 84),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1863,Z6302,Z1863,Z1863⟩,⟨(R u113 Z2602 113),Z7557,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3675⟩,⟨⟨(R u87 Z1072 87),(R Z5473 u22 22),(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z2044,Z6783,Z2044,Z2044⟩,⟨(R u87 Z2828 87),(R Z7781 u64 64),(R u87 Z2828 87),(R u87 Z2828 87)⟩,Z3881⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4630,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1409,Z5767,Z1409,Z1409⟩,⟨(R u107 Z2270 107),(R Z7003 u70 70),(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z3186⟩,⟨⟨(R u65 Z446 65),Z5269,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1655,(R Z5844 u124 124),Z1655,Z1655⟩,⟨(R u49 Z2491 49),Z7399,(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3488⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5382 u84 84),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1887,Z6456,Z1887,Z1887⟩,⟨Z2649,Z7619,Z2649,Z2649⟩,Z3758⟩,⟨⟨(R u87 Z1175 87),(R Z5492 u22 22),(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z2061,Z6808,Z2061,Z2061⟩,⟨Z2859,Z7803,Z2859,Z2859⟩,(R Z4238 u120 120)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4684 u124 124),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u29 Z1473 29),(R (R Z5783 u120 120) u124 124),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2314 109),Z7101,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3238⟩,⟨⟨(R u107 Z554 107),Z5287,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1742,(R Z5866 u124 124),Z1742,Z1742⟩,⟨(R u113 Z2516 113),Z7435,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3551⟩,⟨⟨(R Z957 u23 23),(R Z5403 u84 84),(R Z957 u23 23),(R Z957 u23 23)⟩,⟨Z1950,(R Z6626 u64 64),Z1950,Z1950⟩,⟨(R u113 Z2708 113),(R Z7672 u64 64),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3813⟩,⟨⟨(R u87 Z1191 87),Z5663,(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨(R (R Z2101 u72 72) u120 120),Z6841,(R (R Z2101 u72 72) u120 120),(R (R Z2101 u72 72) u120 120)⟩,⟨(R Z2970 u26 26),(R Z7841 u64 64),(R Z2970 u26 26),(R Z2970 u26 26)⟩,(R (R Z4300 u84 84) u120 120)⟩⟩,⟨⟨⟨(R u65 Z237 65),(R (R Z5193 u22 22) u84 84),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u78 Z1565 78),(R Z5804 u124 124),(R u78 Z1565 78),(R u78 Z1565 78)⟩,⟨(R u45 Z2334 45),(R (R (R Z7187 u16 16) u64 64) u74 74),(R u45 Z2334 45),(R u45 Z2334 45)⟩,(R (R Z3315 u120 120) u124 124)⟩,⟨⟨(R u45 Z631 45),(R Z5308 u120 120),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1781,(R Z6028 u64 64),Z1781,Z1781⟩,⟨(R u49 Z2532 49),Z7483,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3616⟩,⟨⟨Z997,(R Z5447 u22 22),Z997,Z997⟩,⟨(R Z1991 u70 70),Z6733,(R Z1991 u70 70),(R Z1991 u70 70)⟩,⟨Z2770,(R Z7711 u64 64),Z2770,Z2770⟩,Z3854⟩,⟨⟨(R (R (R Z1253 u72 72) u84 84) u120 120),Z5685,(R (R (R Z1253 u72 72) u84 84) u120 120),(R (R (R Z1253 u72 72) u84 84) u120 120)⟩,⟨(R u43 Z2213 43),Z6870,(R u43 Z2213 43),(R u43 Z2213 43)⟩,(R u43 Z3011 43),Z4496⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4592,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1362,Z5754,Z1362,Z1362⟩,⟨(R u107 Z2238 107),(R (R (R Z6931 u16 16) u64 64) u70 70),(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R u109 Z3134 109)⟩,⟨⟨(R u8 Z360 8),(R Z5220 u22 22),(R u8 Z360 8),(R u8 Z360 8)⟩,⟨(R u87 Z1618 87),Z5827,(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R (R Z7352 u16 16) u64 64),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3399⟩,⟨⟨Z755,(R (R Z5359 u84 84) u120 120),Z755,Z755⟩,⟨Z1870,Z6326,Z1870,Z1870⟩,⟨(R u113 Z2612 113),Z7568,(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3683⟩,⟨⟨Z1126,(R Z5479 u22 22),Z1126,Z1126⟩,⟨Z2049,Z6788,Z2049,Z2049⟩,⟨(R u87 Z2832 87),(R Z7786 u64 64),(R u87 Z2832 87),(R u87 Z2832 87)⟩,Z3885⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4640 u124 124),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1418,(R Z5771 u124 124),Z1418,Z1418⟩,⟨(R u107 (R u76 Z2277 76) 107),(R (R Z7021 u64 64) u70 70),(R u107 (R u76 Z2277 76) 107),(R u107 (R u76 Z2277 76) 107)⟩,Z3201⟩,⟨⟨(R (R Z483 u12 12) u26 26),(R Z5273 u120 120),(R (R Z483 u12 12) u26 26),(R (R Z483 u12 12) u26 26)⟩,⟨Z1668,(R Z5851 u124 124),Z1668,Z1668⟩,⟨(R u49 Z2499 49),Z7405,(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3495⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z5386 u84 84) u120 120),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u45 Z1892 45),Z6474,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R (R Z2675 u120 120) u124 124),Z7634,(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩,Z3762⟩,⟨⟨(R u87 Z1179 87),(R Z5497 u22 22),(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨(R u8 Z2065 8),Z6819,(R u8 Z2065 8),(R u8 Z2065 8)⟩,⟨(R Z2866 u64 64),(R Z7811 u64 64),(R Z2866 u64 64),(R Z2866 u64 64)⟩,(R Z4266 u84 84)⟩⟩,⟨⟨⟨Z139,(R Z4696 u120 120),Z139,Z139⟩,⟨(R u29 Z1489 29),(R Z5787 u124 124),(R u29 Z1489 29),(R u29 Z1489 29)⟩,⟨(R u109 Z2321 109),(R Z7117 u64 64),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3258⟩,⟨⟨(R u76 Z596 76),Z5291,(R u76 Z596 76),(R u76 Z596 76)⟩,⟨Z1755,(R (R Z5870 u120 120) u124 124),Z1755,Z1755⟩,⟨(R u113 Z2520 113),Z7448,(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3572⟩,⟨⟨(R Z962 u23 23),(R (R Z5408 u84 84) u120 120),(R Z962 u23 23),(R Z962 u23 23)⟩,⟨Z1961,(R Z6688 u64 64),Z1961,Z1961⟩,⟨(R u113 Z2718 113),Z7676,(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3818⟩,⟨⟨(R u87 Z1195 87),Z5667,(R u87 Z1195 87),(R u87 Z1195 87)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6845,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u90 Z2979 90),(R Z7848 u64 64),(R u90 Z2979 90),(R u90 Z2979 90)⟩,(R Z4312 u84 84)⟩⟩,⟨⟨⟨(R u8 Z260 8),(R Z5200 u84 84),(R u8 Z260 8),(R u8 Z260 8)⟩,⟨(R u29 Z1576 29),(R Z5808 u124 124),(R u29 Z1576 29),(R u29 Z1576 29)⟩,⟨(R u109 Z2357 109),(R (R Z7237 u64 64) u74 74),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3319⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R (R Z5317 u22 22) u84 84),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1807,(R Z6070 u70 70),Z1807,Z1807⟩,⟨(R u113 Z2552 113),(R Z7500 u64 64),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3632⟩,⟨⟨Z1001,(R (R Z5451 u22 22) u124 124),Z1001,Z1001⟩,⟨(R Z1995 u70 70),Z6740,(R Z1995 u70 70),(R Z1995 u70 70)⟩,⟨Z2780,Z7748,Z2780,Z2780⟩,Z3861⟩,⟨⟨(R u90 Z1284 90),(R Z5690 u124 124),(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨(R u43 Z2221 43),Z6874,(R u43 Z2221 43),(R u43 Z2221 43)⟩,(R u107 Z3042 107),Z4556⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4568,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u90 Z1338 90),Z5696,(R u90 Z1338 90),(R u90 Z1338 90)⟩,⟨(R u107 Z2226 107),(R Z6887 u70 70),(R u107 Z2226 107),(R u107 Z2226 107)⟩,(R Z3073 u64 64)⟩,⟨⟨(R u8 Z309 8),(R Z5206 u84 84),(R u8 Z309 8),(R u8 Z309 8)⟩,⟨(R u29 Z1585 29),(R Z5813 u120 120),(R u29 Z1585 29),(R u29 Z1585 29)⟩,⟨(R u109 (R u78 Z2362 78) 109),(R (R Z7286 u64 64) u74 74),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,Z3324⟩,⟨⟨(R u78 (R (R Z719 u70 70) u74 74) 78),(R (R Z5322 u22 22) u84 84),(R u78 (R (R Z719 u70 70) u74 74) 78),(R u78 (R (R Z719 u70 70) u74 74) 78)⟩,⟨(R u107 Z1828 107),(R Z6168 u64 64),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2557 113),(R Z7538 u64 64),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3641⟩,⟨⟨Z1006,(R Z5466 u22 22),Z1006,Z1006⟩,⟨Z2021,(R Z6758 u74 74),Z2021,Z2021⟩,⟨(R Z2786 u120 120),(R Z7765 u64 64),(R Z2786 u120 120),(R Z2786 u120 120)⟩,Z3873⟩⟩,⟨⟨⟨Z35,(R Z4606 u120 120),Z35,Z35⟩,⟨Z1387,Z5759,Z1387,Z1387⟩,⟨(R u43 Z2243 43),(R (R Z6970 u64 64) u70 70),(R u43 Z2243 43),(R u43 Z2243 43)⟩,Z3158⟩,⟨⟨(R u8 Z372 8),Z5251,(R u8 Z372 8),(R u8 Z372 8)⟩,⟨Z1630,(R (R Z5832 u120 120) u124 124),Z1630,Z1630⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z7378 u16 16),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3420⟩,⟨⟨(R u78 Z806 78),(R Z5374 u84 84),(R u78 Z806 78),(R u78 Z806 78)⟩,⟨Z1878,Z6364,Z1878,Z1878⟩,⟨Z2628,(R Z7604 u64 64),Z2628,Z2628⟩,Z3712⟩,⟨⟨Z1136,(R (R Z5484 u22 22) u120 120),Z1136,Z1136⟩,⟨Z2054,Z6796,Z2054,Z2054⟩,⟨Z2844,Z7791,Z2844,Z2844⟩,Z4214⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4654,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u90 (R u76 Z1442 76) 90),(R Z5776 u124 124),(R u90 (R u76 Z1442 76) 90),(R u90 (R u76 Z1442 76) 90)⟩,⟨(R u45 Z2307 45),(R (R Z7030 u64 64) u70 70),(R u45 Z2307 45),(R u45 Z2307 45)⟩,Z3210⟩,⟨⟨(R u43 Z530 43),Z5279,(R u43 Z530 43),(R u43 Z530 43)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5858 u120 120),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2509 113),Z7414,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3506⟩,⟨⟨(R (R Z904 u22 22) u26 26),(R Z5392 u84 84),(R (R Z904 u22 22) u26 26),(R (R Z904 u22 22) u26 26)⟩,⟨(R u109 Z1924 109),(R Z6532 u64 64),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R (R (R Z2680 u84 84) u120 120) u124 124),(R Z7651 u64 64),(R (R (R Z2680 u84 84) u120 120) u124 124),(R (R (R Z2680 u84 84) u120 120) u124 124)⟩,Z3773⟩,⟨⟨(R u87 Z1184 87),(R Z5502 u22 22),(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨Z2076,(R Z6828 u64 64),Z2076,Z2076⟩,⟨(R u113 Z2934 113),(R Z7829 u64 64),(R u113 Z2934 113),(R u113 Z2934 113)⟩,(R Z4282 u84 84)⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u84 84),(R (R Z4710 u120 120) u124 124),(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨(R (R (R Z1545 u14 14) u22 22) u26 26),Z5797,(R (R (R Z1545 u14 14) u22 22) u26 26),(R (R (R Z1545 u14 14) u22 22) u26 26)⟩,⟨(R u109 Z2326 109),(R Z7151 u64 64),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3293⟩,⟨⟨(R u76 (R Z612 u74 74) 76),(R Z5299 u120 120),(R u76 (R Z612 u74 74) 76),(R u76 (R Z612 u74 74) 76)⟩,⟨Z1772,Z5992,Z1772,Z1772⟩,⟨(R u49 Z2525 49),Z7474,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3589⟩,⟨⟨Z990,(R (R Z5413 u84 84) u120 120),Z990,Z990⟩,⟨Z1969,(R Z6717 u70 70),Z1969,Z1969⟩,⟨Z2748,Z7682,Z2748,Z2748⟩,Z3829⟩,⟨⟨Z1201,Z5673,Z1201,Z1201⟩,⟨Z2176,(R Z6855 u64 64),Z2176,Z2176⟩,(R u90 Z2992 90),(R Z4348 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4576 u120 120),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u90 Z1348 90),Z5700,(R u90 Z1348 90),(R u90 Z1348 90)⟩,⟨(R u107 Z2230 107),(R Z6895 u70 70),(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R Z3078 u64 64)⟩,⟨⟨(R u87 Z345 87),(R Z5213 u22 22),(R u87 Z345 87),(R u87 Z345 87)⟩,⟨Z1604,Z5817,Z1604,Z1604⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z7320 u16 16),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3372⟩,⟨⟨(R u78 (R (R Z723 u70 70) u74 74) 78),(R (R Z5326 u22 22) u84 84),(R u78 (R (R Z723 u70 70) u74 74) 78),(R u78 (R (R Z723 u70 70) u74 74) 78)⟩,⟨Z1858,(R Z6264 u16 16),Z1858,Z1858⟩,⟨(R u49 Z2579 49),Z7553,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3658⟩,⟨⟨Z1042,(R (R Z5470 u22 22) u124 124),Z1042,Z1042⟩,⟨Z2028,Z6779,Z2028,Z2028⟩,⟨(R Z2810 u23 23),Z7776,(R Z2810 u23 23),(R Z2810 u23 23)⟩,Z3878⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4620,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1391,(R Z5764 u120 120),Z1391,Z1391⟩,⟨(R u43 Z2248 43),(R (R Z6981 u64 64) u70 70),(R u43 Z2248 43),(R u43 Z2248 43)⟩,(R Z3179 u64 64)⟩,⟨⟨Z406,(R Z5255 u124 124),Z406,Z406⟩,⟨(R (R Z1649 u16 16) u64 64),(R Z5836 u124 124),(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,⟨Z2483,(R (R Z7391 u16 16) u64 64),Z2483,Z2483⟩,Z3464⟩,⟨⟨(R u78 (R u76 Z816 76) 78),(R (R Z5379 u84 84) u124 124),(R u78 (R u76 Z816 76) 78),(R u78 (R u76 Z816 76) 78)⟩,⟨Z1884,Z6420,Z1884,Z1884⟩,⟨Z2646,Z7612,Z2646,Z2646⟩,Z3733⟩,⟨⟨(R Z1145 u70 70),(R Z5488 u22 22),(R Z1145 u70 70),(R Z1145 u70 70)⟩,⟨(R u8 Z2058 8),Z6801,(R u8 Z2058 8),(R u8 Z2058 8)⟩,⟨Z2852,(R Z7796 u64 64),Z2852,Z2852⟩,Z4232⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4672,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u29 Z1468 29),(R Z5780 u124 124),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2311 45),(R Z7060 u16 16),(R u45 Z2311 45),(R u45 Z2311 45)⟩,(R Z3235 u64 64)⟩,⟨⟨(R u107 (R u76 Z547 76) 107),Z5283,(R u107 (R u76 Z547 76) 107),(R u107 (R u76 Z547 76) 107)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z5863 u120 120) u124 124),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2513 113),Z7428,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3524⟩,⟨⟨(R u90 Z926 90),(R Z5396 u84 84),(R u90 Z926 90),(R u90 Z926 90)⟩,⟨Z1939,(R Z6568 u64 64),Z1939,Z1939⟩,⟨(R u49 Z2688 49),(R Z7666 u64 64),(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z3797⟩,⟨⟨(R u87 Z1188 87),(R (R Z5506 u22 22) u124 124),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨(R Z2096 u120 120),(R Z6838 u64 64),(R Z2096 u120 120),(R Z2096 u120 120)⟩,⟨Z2949,(R Z7836 u64 64),Z2949,Z2949⟩,(R Z4294 u84 84)⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z4720 u120 120),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u90 (R u78 Z1562 78) 90),Z5801,(R u90 (R u78 Z1562 78) 90),(R u90 (R u78 Z1562 78) 90)⟩,⟨(R u45 Z2330 45),Z7160,(R u45 Z2330 45),(R u45 Z2330 45)⟩,(R (R Z3312 u120 120) u124 124)⟩,⟨⟨(R u76 Z616 76),Z5305,(R u76 Z616 76),(R u76 Z616 76)⟩,⟨Z1778,Z6007,Z1778,Z1778⟩,⟨(R u49 Z2529 49),Z7479,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3613⟩,⟨⟨Z994,(R Z5444 u22 22),Z994,Z994⟩,⟨Z1983,(R Z6723 u70 70),Z1983,Z1983⟩,⟨(R Z2760 u22 22),Z7700,(R Z2760 u22 22),(R Z2760 u22 22)⟩,Z3842⟩,⟨⟨(R u8 Z1221 8),Z5679,(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨(R Z2205 u74 74),Z6863,(R Z2205 u74 74),(R Z2205 u74 74)⟩,(R u43 Z3005 43),Z4484⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4584,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u90 (R Z1358 u74 74) 90),(R Z5704 u120 120),(R u90 (R Z1358 u74 74) 90),(R u90 (R Z1358 u74 74) 90)⟩,⟨(R u107 Z2235 107),(R (R Z6910 u70 70) u74 74),(R u107 Z2235 107),(R u107 Z2235 107)⟩,(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨(R u8 Z356 8),(R Z5217 u22 22),(R u8 Z356 8),(R u8 Z356 8)⟩,⟨(R u87 Z1615 87),(R Z5824 u120 120),(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z7339 u16 16),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,Z3378⟩,⟨⟨(R Z748 u16 16),(R Z5356 u84 84),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1864,Z6304,Z1864,Z1864⟩,⟨(R u113 Z2603 113),Z7558,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3677⟩,⟨⟨(R Z1093 u93 93),(R Z5474 u22 22),(R Z1093 u93 93),(R Z1093 u93 93)⟩,⟨Z2046,Z6784,Z2046,Z2046⟩,⟨(R u87 Z2829 87),Z7782,(R u87 Z2829 87),(R u87 Z2829 87)⟩,Z3882⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4632,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1410,Z5768,Z1410,Z1410⟩,⟨(R u107 (R u76 Z2272 76) 107),(R (R Z7008 u64 64) u70 70),(R u107 (R u76 Z2272 76) 107),(R u107 (R u76 Z2272 76) 107)⟩,Z3195⟩,⟨⟨(R Z455 u74 74),Z5270,(R Z455 u74 74),(R Z455 u74 74)⟩,⟨Z1658,Z5845,Z1658,Z1658⟩,⟨(R u49 Z2494 49),Z7400,(R u49 Z2494 49),(R u49 Z2494 49)⟩,Z3489⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5383 u84 84),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1888,Z6460,Z1888,Z1888⟩,⟨Z2650,Z7620,Z2650,Z2650⟩,Z3759⟩,⟨⟨(R u87 Z1176 87),(R Z5494 u22 22),(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨(R u8 Z2062 8),Z6812,(R u8 Z2062 8),(R u8 Z2062 8)⟩,⟨(R Z2861 u64 64),Z7804,(R Z2861 u64 64),(R Z2861 u64 64)⟩,(R Z4240 u120 120)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4688,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u29 Z1474 29),(R Z5784 u120 120),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2315 109),(R Z7106 u64 64),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3241⟩,⟨⟨(R u107 Z556 107),(R Z5288 u120 120),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1744,(R Z5867 u124 124),Z1744,Z1744⟩,⟨(R u113 Z2517 113),Z7436,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3553⟩,⟨⟨(R Z958 u23 23),(R (R Z5404 u84 84) u120 120),(R Z958 u23 23),(R Z958 u23 23)⟩,⟨Z1955,(R Z6628 u64 64),Z1955,Z1955⟩,⟨(R u113 Z2712 113),Z7673,(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3814⟩,⟨⟨(R u87 Z1192 87),Z5664,(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6842,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R Z2971 u26 26),Z7843,(R Z2971 u26 26),(R Z2971 u26 26)⟩,(R (R Z4304 u84 84) u124 124)⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z5196 u84 84),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1572,Z5805,Z1572,Z1572⟩,⟨(R u45 Z2335 45),(R Z7195 u74 74),(R u45 Z2335 45),(R u45 Z2335 45)⟩,(R (R Z3316 u120 120) u124 124)⟩,⟨⟨(R u45 Z633 45),(R Z5309 u120 120),(R u45 Z633 45),(R u45 Z633 45)⟩,⟨Z1782,(R Z6056 u70 70),Z1782,Z1782⟩,⟨(R u113 Z2549 113),Z7492,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3618⟩,⟨⟨Z998,(R Z5448 u22 22),Z998,Z998⟩,⟨(R Z1992 u70 70),Z6734,(R Z1992 u70 70),(R Z1992 u70 70)⟩,⟨Z2777,(R Z7722 u64 64),Z2777,Z2777⟩,Z3858⟩,⟨⟨Z1254,Z5686,Z1254,Z1254⟩,⟨(R u43 Z2214 43),Z6871,(R u43 Z2214 43),(R u43 Z2214 43)⟩,(R u43 Z3018 43),(R Z4504 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4600,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1365,Z5755,Z1365,Z1365⟩,⟨(R u107 Z2239 107),(R Z6939 u70 70),(R u107 Z2239 107),(R u107 Z2239 107)⟩,(R u109 Z3137 109)⟩,⟨⟨(R u8 Z363 8),(R Z5221 u22 22),(R u8 Z363 8),(R u8 Z363 8)⟩,⟨(R Z1621 u93 93),(R Z5828 u120 120),(R Z1621 u93 93),(R Z1621 u93 93)⟩,⟨Z2435,(R (R Z7361 u16 16) u64 64),Z2435,Z2435⟩,Z3412⟩,⟨⟨Z772,(R (R Z5360 u84 84) u124 124),Z772,Z772⟩,⟨Z1874,Z6328,Z1874,Z1874⟩,⟨(R u113 Z2614 113),Z7572,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3684⟩,⟨⟨Z1128,(R Z5480 u22 22),Z1128,Z1128⟩,⟨Z2050,Z6790,Z2050,Z2050⟩,⟨(R u87 Z2833 87),Z7787,(R u87 Z2833 87),(R u87 Z2833 87)⟩,Z3886⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4644,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1420,Z5772,Z1420,Z1420⟩,⟨(R u45 Z2298 45),(R Z7022 u70 70),(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3206⟩,⟨⟨(R (R Z484 u14 14) u26 26),(R Z5274 u124 124),(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨Z1669,(R Z5853 u120 120),Z1669,Z1669⟩,⟨(R u49 Z2505 49),Z7406,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3496⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5388 u84 84),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u45 Z1898 45),Z6476,(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨(R (R (R Z2676 u84 84) u120 120) u124 124),Z7637,(R (R (R Z2676 u84 84) u120 120) u124 124),(R (R (R Z2676 u84 84) u120 120) u124 124)⟩,Z3763⟩,⟨⟨(R u87 Z1180 87),(R Z5498 u22 22),(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z2066,Z6820,Z2066,Z2066⟩,⟨Z2893,(R Z7814 u64 64),Z2893,Z2893⟩,(R Z4268 u84 84)⟩⟩,⟨⟨⟨Z141,(R Z4698 u124 124),Z141,Z141⟩,⟨(R u29 Z1490 29),Z5788,(R u29 Z1490 29),(R u29 Z1490 29)⟩,⟨(R u109 Z2322 109),(R Z7127 u64 64),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3260⟩,⟨⟨(R u76 Z597 76),Z5293,(R u76 Z597 76),(R u76 Z597 76)⟩,⟨Z1756,(R Z5871 u120 120),Z1756,Z1756⟩,⟨(R u113 Z2521 113),Z7456,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3574⟩,⟨⟨(R u87 Z979 87),(R (R Z5409 u84 84) u124 124),(R u87 Z979 87),(R u87 Z979 87)⟩,⟨Z1962,(R Z6708 u64 64),Z1962,Z1962⟩,⟨(R u113 Z2720 113),(R Z7677 u64 64),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3823⟩,⟨⟨(R u87 Z1196 87),(R Z5668 u120 120),(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6846,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u90 Z2982 90),(R Z7850 u64 64),(R u90 Z2982 90),(R u90 Z2982 90)⟩,(R Z4322 u22 22)⟩⟩,⟨⟨⟨(R (R Z272 u14 14) u22 22),(R Z5201 u84 84),(R (R Z272 u14 14) u22 22),(R (R Z272 u14 14) u22 22)⟩,⟨Z1578,Z5809,Z1578,Z1578⟩,⟨(R u109 Z2358 109),(R Z7251 u74 74),(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3320⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R (R Z5318 u22 22) u84 84),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨(R u107 Z1815 107),(R Z6072 u70 70),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2553 113),Z7507,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3633⟩,⟨⟨Z1002,(R Z5452 u22 22),Z1002,Z1002⟩,⟨Z1996,Z6742,Z1996,Z1996⟩,⟨(R Z2781 u120 120),(R Z7753 u64 64),(R Z2781 u120 120),(R Z2781 u120 120)⟩,Z3863⟩,⟨⟨(R Z1306 u93 93),Z5691,(R Z1306 u93 93),(R Z1306 u93 93)⟩,⟨(R u43 Z2222 43),Z6875,(R u43 Z2222 43),(R u43 Z2222 43)⟩,(R u107 Z3044 107),Z4557⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z4570,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u90 Z1342 90),Z5697,(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨(R u107 Z2227 107),(R Z6888 u70 70),(R u107 Z2227 107),(R u107 Z2227 107)⟩,(R Z3074 u64 64)⟩,⟨⟨(R u87 Z340 87),(R Z5207 u84 84),(R u87 Z340 87),(R u87 Z340 87)⟩,⟨(R u29 Z1588 29),(R Z5814 u124 124),(R u29 Z1588 29),(R u29 Z1588 29)⟩,⟨(R u109 Z2363 109),(R Z7295 u16 16),(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3328⟩,⟨⟨(R u78 (R Z720 u74 74) 78),(R (R (R Z5323 u22 22) u84 84) u120 120),(R u78 (R Z720 u74 74) 78),(R u78 (R Z720 u74 74) 78)⟩,⟨Z1837,(R Z6188 u74 74),Z1837,Z1837⟩,⟨(R u113 Z2558 113),Z7540,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3644⟩,⟨⟨Z1007,(R Z5467 u22 22),Z1007,Z1007⟩,⟨Z2022,(R Z6767 u16 16),Z2022,Z2022⟩,⟨Z2787,Z7770,Z2787,Z2787⟩,Z3874⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4608 u120 120),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1388,Z5760,Z1388,Z1388⟩,⟨(R u43 Z2244 43),(R Z6973 u70 70),(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z3165⟩,⟨⟨(R (R u8 Z377 8) u16 16),Z5252,(R (R u8 Z377 8) u16 16),(R (R u8 Z377 8) u16 16)⟩,⟨Z1636,(R Z5833 u120 120),Z1636,Z1636⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R Z7382 u16 16) u64 64),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3460⟩,⟨⟨(R u78 Z807 78),(R Z5376 u84 84),(R u78 Z807 78),(R u78 Z807 78)⟩,⟨Z1879,Z6372,Z1879,Z1879⟩,⟨Z2639,Z7606,Z2639,Z2639⟩,Z3713⟩,⟨⟨Z1139,(R (R Z5485 u22 22) u124 124),Z1139,Z1139⟩,⟨Z2055,Z6797,Z2055,Z2055⟩,⟨Z2846,Z7792,Z2846,Z2846⟩,Z4216⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4656,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u76 Z1445 76),Z5777,(R u76 Z1445 76),(R u76 Z1445 76)⟩,⟨(R u45 Z2308 45),(R (R Z7033 u64 64) u70 70),(R u45 Z2308 45),(R u45 Z2308 45)⟩,Z3211⟩,⟨⟨(R u43 Z531 43),Z5280,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R u49 (R u1 Z1694 1) 49),(R Z5859 u120 120),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u113 Z2510 113),Z7418,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3517⟩,⟨⟨(R (R Z905 u22 22) u26 26),(R (R Z5393 u84 84) u120 120),(R (R Z905 u22 22) u26 26),(R (R Z905 u22 22) u26 26)⟩,⟨(R u109 Z1925 109),Z6536,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2681,Z7654,Z2681,Z2681⟩,Z3793⟩,⟨⟨(R u87 Z1185 87),(R (R (R Z5503 u22 22) u120 120) u124 124),(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z2077,Z6829,Z2077,Z2077⟩,⟨Z2942,(R Z7831 u64 64),Z2942,Z2942⟩,(R Z4284 u84 84)⟩⟩,⟨⟨⟨Z194,(R (R Z4712 u120 120) u124 124),Z194,Z194⟩,⟨(R u90 (R u78 Z1557 78) 90),(R Z5798 u120 120),(R u90 (R u78 Z1557 78) 90),(R u90 (R u78 Z1557 78) 90)⟩,⟨(R u109 Z2327 109),(R Z7157 u64 64),(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3294⟩,⟨⟨(R u76 (R Z613 u74 74) 76),Z5301,(R u76 (R Z613 u74 74) 76),(R u76 (R Z613 u74 74) 76)⟩,⟨Z1773,Z6000,Z1773,Z1773⟩,⟨(R u49 Z2526 49),Z7475,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3598⟩,⟨⟨Z991,(R (R Z5414 u84 84) u120 120),Z991,Z991⟩,⟨Z1975,(R Z6719 u70 70),Z1975,Z1975⟩,⟨(R Z2756 u22 22),(R Z7684 u64 64),(R Z2756 u22 22),(R Z2756 u22 22)⟩,Z3830⟩,⟨⟨(R u8 Z1218 8),Z5674,(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨Z2178,Z6857,Z2178,Z2178⟩,(R Z2993 u124 124),(R (R Z4360 u22 22) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4578 u124 124),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u90 Z1351 90),Z5701,(R u90 Z1351 90),(R u90 Z1351 90)⟩,⟨(R u107 Z2232 107),(R Z6898 u70 70),(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z3105⟩,⟨⟨(R u87 Z346 87),(R Z5214 u22 22),(R u87 Z346 87),(R u87 Z346 87)⟩,⟨Z1605,Z5818,Z1605,Z1605⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z7332 u16 16),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3373⟩,⟨⟨Z724,(R Z5353 u84 84),Z724,Z724⟩,⟨Z1859,(R (R Z6292 u16 16) u64 64),Z1859,Z1859⟩,⟨(R u49 Z2588 49),Z7554,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3668⟩,⟨⟨(R (R Z1065 u22 22) u23 23),(R Z5471 u22 22),(R (R Z1065 u22 22) u23 23),(R (R Z1065 u22 22) u23 23)⟩,⟨Z2032,Z6780,Z2032,Z2032⟩,⟨(R Z2813 u23 23),Z7778,(R Z2813 u23 23),(R Z2813 u23 23)⟩,Z3879⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4626,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1397,(R Z5765 u124 124),Z1397,Z1397⟩,⟨(R u43 Z2250 43),(R (R Z6991 u64 64) u70 70),(R u43 Z2250 43),(R u43 Z2250 43)⟩,(R Z3181 u64 64)⟩,⟨⟨(R u1 Z411 1),Z5257,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R (R Z1650 u16 16) u64 64),Z5837,(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨Z2484,(R (R Z7394 u16 16) u64 64),Z2484,Z2484⟩,Z3465⟩,⟨⟨(R u78 Z819 78),(R Z5380 u84 84),(R u78 Z819 78),(R u78 Z819 78)⟩,⟨Z1885,(R Z6448 u64 64),Z1885,Z1885⟩,⟨Z2647,(R Z7617 u64 64),Z2647,Z2647⟩,Z3735⟩,⟨⟨(R Z1146 u70 70),(R (R Z5490 u22 22) u120 120),(R Z1146 u70 70),(R Z1146 u70 70)⟩,⟨(R u8 Z2059 8),Z6803,(R u8 Z2059 8),(R u8 Z2059 8)⟩,⟨Z2853,Z7797,Z2853,Z2853⟩,Z4234⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4676,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u29 Z1469 29),Z5781,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2312 45),(R Z7063 u16 16),(R u45 Z2312 45),(R u45 Z2312 45)⟩,(R Z3236 u64 64)⟩,⟨⟨(R u107 (R u76 Z548 76) 107),Z5284,(R u107 (R u76 Z548 76) 107),(R u107 (R u76 Z548 76) 107)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5864 u120 120),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2514 113),Z7429,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3525⟩,⟨⟨(R u90 Z927 90),(R Z5397 u84 84),(R u90 Z927 90),(R u90 Z927 90)⟩,⟨Z1943,Z6605,Z1943,Z1943⟩,⟨(R u49 Z2694 49),Z7667,(R u49 Z2694 49),(R u49 Z2694 49)⟩,Z3800⟩,⟨⟨(R u87 Z1189 87),(R (R Z5507 u22 22) u124 124),(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨(R (R Z2099 u72 72) u120 120),Z6839,(R (R Z2099 u72 72) u120 120),(R (R Z2099 u72 72) u120 120)⟩,⟨Z2958,Z7837,Z2958,Z2958⟩,(R Z4295 u84 84)⟩⟩,⟨⟨⟨(R u65 Z231 65),(R Z4724 u124 124),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u90 Z1563 90),Z5802,(R u90 Z1563 90),(R u90 Z1563 90)⟩,⟨(R u45 Z2331 45),(R Z7162 u64 64),(R u45 Z2331 45),(R u45 Z2331 45)⟩,(R Z3313 u124 124)⟩,⟨⟨(R u76 (R Z617 u74 74) 76),Z5306,(R u76 (R Z617 u74 74) 76),(R u76 (R Z617 u74 74) 76)⟩,⟨Z1779,Z6008,Z1779,Z1779⟩,⟨(R u49 Z2530 49),Z7480,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3614⟩,⟨⟨Z995,(R Z5445 u22 22),Z995,Z995⟩,⟨Z1986,(R Z6725 u70 70),Z1986,Z1986⟩,⟨Z2768,(R Z7704 u64 64),Z2768,Z2768⟩,Z3845⟩,⟨⟨(R (R Z1223 u22 22) u23 23),Z5681,(R (R Z1223 u22 22) u23 23),(R (R Z1223 u22 22) u23 23)⟩,⟨(R Z2206 u74 74),(R Z6868 u64 64),(R Z2206 u74 74),(R Z2206 u74 74)⟩,(R u43 Z3007 43),Z4488⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4586,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u90 (R Z1359 u74 74) 90),(R Z5706 u124 124),(R u90 (R Z1359 u74 74) 90),(R u90 (R Z1359 u74 74) 90)⟩,⟨(R u107 Z2236 107),(R (R Z6920 u16 16) u70 70),(R u107 Z2236 107),(R u107 Z2236 107)⟩,(R u45 (R u29 Z3124 29) 45)⟩,⟨⟨(R u8 Z357 8),(R (R Z5218 u22 22) u120 120),(R u8 Z357 8),(R u8 Z357 8)⟩,⟨(R u87 Z1616 87),(R Z5825 u124 124),(R u87 Z1616 87),(R u87 Z1616 87)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z7340 u16 16),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3380⟩,⟨⟨(R Z749 u16 16),(R Z5357 u84 84),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1866,Z6312,Z1866,Z1866⟩,⟨(R u113 Z2604 113),(R Z7560 u64 64),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3680⟩,⟨⟨Z1122,(R (R Z5477 u22 22) u120 120),Z1122,Z1122⟩,⟨Z2047,Z6785,Z2047,Z2047⟩,⟨Z2830,Z7783,Z2830,Z2830⟩,Z3883⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4634 u120 120),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1411,Z5769,Z1411,Z1411⟩,⟨(R u107 Z2273 107),(R Z7010 u70 70),(R u107 Z2273 107),(R u107 Z2273 107)⟩,Z3198⟩,⟨⟨(R (R (R Z480 u12 12) u14 14) u26 26),Z5271,(R (R (R Z480 u12 12) u14 14) u26 26),(R (R (R Z480 u12 12) u14 14) u26 26)⟩,⟨Z1660,Z5846,Z1660,Z1660⟩,⟨(R u49 Z2495 49),Z7402,(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3491⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z5384 u84 84),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1889,Z6464,Z1889,Z1889⟩,⟨Z2651,(R Z7622 u64 64),Z2651,Z2651⟩,Z3760⟩,⟨⟨(R u87 Z1177 87),(R (R Z5495 u22 22) u120 120),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z2063,Z6813,Z2063,Z2063⟩,⟨(R Z2864 u64 64),Z7805,(R Z2864 u64 64),(R Z2864 u64 64)⟩,(R Z4244 u124 124)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4692,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u29 Z1475 29),(R Z5785 u120 120),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 Z2316 109),Z7110,(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3244⟩,⟨⟨(R u107 Z557 107),(R Z5289 u124 124),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1749,Z5868,Z1749,Z1749⟩,⟨(R u113 Z2518 113),Z7445,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3555⟩,⟨⟨(R Z959 u23 23),(R Z5406 u84 84),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1956,(R Z6669 u64 64),Z1956,Z1956⟩,⟨(R u113 Z2713 113),Z7674,(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3816⟩,⟨⟨(R u87 Z1193 87),Z5665,(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6843,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R Z2972 u26 26),(R Z7845 u64 64),(R Z2972 u26 26),(R Z2972 u26 26)⟩,(R Z4306 u84 84)⟩⟩,⟨⟨⟨(R Z244 u70 70),(R Z5198 u84 84),(R Z244 u70 70),(R Z244 u70 70)⟩,⟨(R u29 Z1573 29),Z5806,(R u29 Z1573 29),(R u29 Z1573 29)⟩,⟨(R u45 Z2337 45),(R Z7232 u74 74),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3317⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z5310 u124 124),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1784,(R Z6064 u70 70),Z1784,Z1784⟩,⟨(R u113 Z2550 113),Z7493,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3619⟩,⟨⟨Z999,(R Z5449 u22 22),Z999,Z999⟩,⟨(R Z1993 u70 70),Z6736,(R Z1993 u70 70),(R Z1993 u70 70)⟩,⟨Z2778,(R Z7740 u64 64),Z2778,Z2778⟩,Z3859⟩,⟨⟨(R Z1278 u26 26),Z5687,(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨(R u43 Z2216 43),Z6872,(R u43 Z2216 43),(R u43 Z2216 43)⟩,(R u107 Z3037 107),Z4508⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4601,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1371,Z5756,Z1371,Z1371⟩,⟨(R u107 Z2240 107),(R (R Z6945 u64 64) u70 70),(R u107 Z2240 107),(R u107 Z2240 107)⟩,(R u109 Z3139 109)⟩,⟨⟨(R u8 Z365 8),Z5248,(R u8 Z365 8),(R u8 Z365 8)⟩,⟨Z1625,(R Z5829 u124 124),Z1625,Z1625⟩,⟨(R Z2456 u64 64),(R (R Z7369 u16 16) u64 64),(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3413⟩,⟨⟨Z773,(R Z5361 u84 84),Z773,Z773⟩,⟨Z1875,Z6332,Z1875,Z1875⟩,⟨(R u113 Z2616 113),Z7583,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3688⟩,⟨⟨Z1130,(R Z5481 u22 22),Z1130,Z1130⟩,⟨Z2051,(R Z6792 u64 64),Z2051,Z2051⟩,⟨(R Z2834 u120 120),Z7788,(R Z2834 u120 120),(R Z2834 u120 120)⟩,(R Z4190 u84 84)⟩⟩,⟨⟨⟨(R (R Z87 u70 70) u74 74),Z4646,(R (R Z87 u70 70) u74 74),(R (R Z87 u70 70) u74 74)⟩,⟨Z1422,Z5773,Z1422,Z1422⟩,⟨(R u45 Z2299 45),(R Z7023 u70 70),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3207⟩,⟨⟨(R (R (R Z485 u12 12) u14 14) u26 26),Z5275,(R (R (R Z485 u12 12) u14 14) u26 26),(R (R (R Z485 u12 12) u14 14) u26 26)⟩,⟨Z1671,(R Z5854 u124 124),Z1671,Z1671⟩,⟨(R u113 Z2506 113),Z7408,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3498⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5389 u84 84),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u45 Z1899 45),Z6477,(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨(R (R Z2677 u84 84) u120 120),Z7638,(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩,Z3764⟩,⟨⟨(R u87 Z1181 87),(R (R Z5499 u22 22) u120 120),(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨(R u8 Z2067 8),Z6821,(R u8 Z2067 8),(R u8 Z2067 8)⟩,⟨(R u49 Z2902 49),Z7818,(R u49 Z2902 49),(R u49 Z2902 49)⟩,(R Z4274 u84 84)⟩⟩,⟨⟨⟨(R u8 Z160 8),(R Z4700 u124 124),(R u8 Z160 8),(R u8 Z160 8)⟩,⟨(R u29 Z1492 29),Z5790,(R u29 Z1492 29),(R u29 Z1492 29)⟩,⟨(R u109 Z2323 109),Z7139,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3261⟩,⟨⟨(R u76 Z608 76),(R Z5294 u120 120),(R u76 Z608 76),(R u76 Z608 76)⟩,⟨Z1768,Z5972,Z1768,Z1768⟩,⟨Z2522,(R Z7460 u64 64),Z2522,Z2522⟩,Z3575⟩,⟨⟨(R u87 Z980 87),(R Z5410 u84 84),(R u87 Z980 87),(R u87 Z980 87)⟩,⟨Z1964,(R Z6712 u64 64),Z1964,Z1964⟩,⟨(R u113 Z2726 113),Z7678,(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3825⟩,⟨⟨(R u87 Z1197 87),(R Z5669 u124 124),(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨Z2155,(R Z6847 u64 64),Z2155,Z2155⟩,⟨Z2989,(R Z7851 u64 64),Z2989,Z2989⟩,(R Z4324 u22 22)⟩⟩,⟨⟨⟨Z300,(R Z5203 u84 84),Z300,Z300⟩,⟨Z1579,Z5810,Z1579,Z1579⟩,⟨(R u109 (R u78 Z2359 78) 109),(R (R Z7264 u64 64) u74 74),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,Z3321⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R (R Z5319 u22 22) u84 84),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨(R u107 Z1818 107),(R (R Z6100 u64 64) u70 70),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2554 113),Z7512,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3635⟩,⟨⟨Z1003,(R Z5453 u22 22),Z1003,Z1003⟩,⟨Z2017,(R Z6747 u64 64),Z2017,Z2017⟩,⟨(R Z2782 u120 120),Z7754,(R Z2782 u120 120),(R Z2782 u120 120)⟩,Z3864⟩,⟨⟨(R u90 Z1334 90),Z5693,(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨(R u43 Z2223 43),(R Z6877 u64 64),(R u43 Z2223 43),(R u43 Z2223 43)⟩,(R u107 Z3045 107),Z4558⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25186 ok25186)
