import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1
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
private def s34570 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3195235) (lf 16375513136) (lf 57349)) (node (lf 3288670245) (lf 8855392002071987912728) (lf 3288670245) (lf 3288670245)) (node (lf 53331750395977) (lf 113262583201856) (lf 53331750395977) (lf 53331750395977)) (node (lf 139104127639725) (lf 765699906978791436) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 11342520455) (lf 13086851100) (lf 11342520455) (lf 11342520455)) (node (lf 12282388627) (lf 1135007169977434140) (lf 12282388627) (lf 12282388627)) (node (lf 5973385289) (lf 900825483691229248) (lf 5973385289) (lf 5973385289)) (node (lf 8389599349) (lf 1071944682177413140) (lf 8389599349) (lf 8389599349))) (node (node (lf 114359947853960) (lf 1144014371850010678) (lf 114359947853960) (lf 114359947853960)) (node (lf 139101174472877) (lf 123155906297886) (lf 139101174472877) (lf 139101174472877)) (node (lf 2089183) (lf 8855446074954330406990) (lf 2089183) (lf 2089183)) (node (lf 139104664527069) (lf 11409817642) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 1279072873654419468) (lf 7084261376612771282968) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 99135164195684672269221896) (lf 7822239234749645635624) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 15638257863) (lf 127557510332520) (lf 15638257863) (lf 15638257863)) (node (lf 3227943) (lf 130852890460196) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1335443) (lf 3482023) (lf 9003074055346641010738) (lf 1335443)) (node (lf 1044928033423917192) (lf 864777994168942620) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 1080987069898670280) (lf 16643981388) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 13503521126143666995278) (lf 6567806579146423091212) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 9597722763) (lf 11275624488) (lf 9597722763) (lf 9597722763)) (node (lf 105015642841255) (lf 1135017065582231580) (lf 105015642841255) (lf 105015642841255)) (node (lf 16711885001) (lf 8855365002464456196160) (lf 16711885001) (lf 16711885001)) (node (lf 2023543) (lf 93468420816916) (lf 2023543) (lf 2023543))) (node (node (lf 954846693886673028) (lf 1008916280780783688) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 140200551833759) (lf 7822284265248361283614) (lf 140200551833759) (lf 140200551833759)) (node (lf 876645) (lf 9372063014101892137072) (lf 876645) (lf 876645)) (node (lf 140204310388927) (lf 936856485370658884) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 106113677910169) (lf 9371702677753190219800) (lf 106113677910169) (lf 106113677910169)) (node (lf 7969930299079227113608) (lf 1080956277062467624) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 108807751488355205353373736) (lf 720657313366704136) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3522881) (lf 134151559610406) (lf 3522881) (lf 3522881)))) (node (node (node (lf 13221568645) (lf 3383707) (lf 16376103028) (lf 13221568645)) (node (lf 59926672416811) (lf 1008898681950502940) (lf 59926672416811) (lf 59926672416811)) (node (lf 134705007206549) (lf 139654083887216) (lf 134705007206549) (lf 134705007206549)) (node (lf 62129856946257) (lf 936852085981970444) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 9887797121271134789642) (lf 13087719478) (lf 9887797121271134789642) (lf 9887797121271134789642)) (node (lf 3691323417) (lf 1144030862041055260) (lf 3691323417) (lf 3691323417)) (node (lf 2056413) (lf 927851479636213832) (lf 2056413) (lf 2056413)) (node (lf 2039929) (lf 7674728321559367811092) (lf 2039929) (lf 2039929))) (node (node (lf 12282224791) (lf 1080980471888609364) (lf 12282224791) (lf 12282224791)) (node (lf 1614019) (lf 1134993975838081054) (lf 1614019) (lf 1614019)) (node (lf 1990851) (lf 1062972117538930708) (lf 1990851) (lf 1990851)) (node (lf 3293449) (lf 747687701318516772) (lf 3293449) (lf 3293449))) (node (node (lf 1466531) (lf 138548666662936) (lf 1466531) (lf 1466531)) (node (lf 59928820162573) (lf 109962706092076) (lf 59928820162573) (lf 59928820162573)) (node (lf 9150666052579048063176) (lf 747672308155727880) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3457357) (lf 104465013653546) (lf 3457357) (lf 3457357)))) (node (node (node (lf 13355786375) (lf 954870333587488792) (lf 129756331606096) (lf 13355786375)) (node (lf 130303739076749) (lf 13422362652) (lf 130303739076749) (lf 130303739076749)) (node (lf 1777875) (lf 9298059833138968330294) (lf 1777875) (lf 1777875)) (node (lf 132507057856721) (lf 90169483231246) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 927828394254614662) (lf 17046986878) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 16845873331) (lf 9297915704756752678942) (lf 16845873331) (lf 16845873331)) (node (lf 6241820749) (lf 9372026963314640552008) (lf 6241820749) (lf 6241820749)) (node (lf 2072827) (lf 765702107344224292) (lf 2072827) (lf 2072827))) (node (node (lf 972865490711134344) (lf 10200776728) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 1630279) (lf 9372026940224896368670) (lf 1630279) (lf 1630279)) (node (lf 15638241445) (lf 122606686961702) (lf 15638241445) (lf 15638241445)) (node (lf 3440925) (lf 1098968476816900132) (lf 3440925) (lf 3440925))) (node (node (lf 819747502366670982) (lf 9298023787849274884120) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 131405666967695) (lf 8855392013067104190508) (lf 131405666967695) (lf 131405666967695)) (node (lf 16040943819) (lf 7674728314962298044424) (lf 16040943819) (lf 16040943819)) (node (lf 3359063) (lf 129754989428784) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 1106053) (lf 3211625) (lf 8560172053591711318066) (lf 1106053)) (node (lf 7046766629) (lf 8855446045267516456984) (lf 7046766629) (lf 7046766629)) (node (lf 12396716465226540220488) (lf 136352327729216) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 139104127590573) (lf 1062937482385784844) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 11342520453) (lf 131954482479132) (lf 11342520453) (lf 11342520453)) (node (lf 417813) (lf 927847081589604380) (lf 417813) (lf 417813)) (node (lf 8120967257) (lf 9150485886046581620800) (lf 8120967257) (lf 8120967257)) (node (lf 136905641320661) (lf 738671705970737172) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 12013707411) (lf 107215269232704) (lf 12013707411) (lf 12013707411)) (node (lf 69823350956087) (lf 139648580960286) (lf 69823350956087) (lf 69823350956087)) (node (lf 12986944728738600517712) (lf 9298167936022699835476) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 1139548161054703836) (lf 130852622024752) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 10551960982613777399822) (lf 7822131139562495524888) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 128106595147973) (lf 9371765736944066543656) (lf 128106595147973) (lf 128106595147973)) (node (lf 16040911015) (lf 1827004) (lf 16040911015) (lf 16040911015)) (node (lf 3195179) (lf 103365233475622) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1409359877) (lf 3408249) (lf 936853188714823742) (lf 1409359877)) (node (lf 1342096881098178570) (lf 954849988058529820) (lf 1342096881098178570) (lf 1342096881098178570)) (node (lf 1728707) (lf 123159127523406) (lf 1728707) (lf 1728707)) (node (lf 132507192058063) (lf 93467883945996) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 10403045515) (lf 900827139132686376) (lf 10403045515) (lf 10403045515)) (node (lf 1107989974220161190) (lf 123151745384476) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 761931) (lf 8265096213702441074752) (lf 761931) (lf 761931)) (node (lf 8523800679) (lf 1062930883168043028) (lf 8523800679) (lf 8523800679))) (node (node (lf 116558434312324) (lf 113262784528460) (lf 116558434312324) (lf 116558434312324)) (node (lf 175926223028272) (lf 9298023791147809767454) (lf 175926223028272) (lf 175926223028272)) (node (lf 1892581) (lf 122604673695752) (lf 1892581) (lf 1892581)) (node (lf 1148553160883421374) (lf 1044949473497514064) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 123708011454623) (lf 8264916047727113371672) (lf 123708011454623) (lf 123708011454623)) (node (lf 8560262142083443753096) (lf 9298113868637915480104) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 136904835915977) (lf 81372987424776) (lf 136904835915977) (lf 136904835915977)) (node (lf 3227973) (lf 11408900138) (lf 3227973) (lf 3227973)))) (node (node (node (lf 11074183301) (lf 3506559) (lf 130854635290686) (lf 11074183301)) (node (lf 26941055082509) (lf 1144006672784883740) (lf 26941055082509) (lf 26941055082509)) (node (lf 9003002018649834406036) (lf 7379562420672666271798) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 62129856716849) (lf 12617613324) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 11610988677) (lf 1597516) (lf 11610988677) (lf 11610988677)) (node (lf 991297) (lf 1135039055815114780) (lf 991297) (lf 991297)) (node (lf 1826971) (lf 1144024264971223112) (lf 1826971) (lf 1826971)) (node (lf 136905641238745) (lf 8707800032884510294036) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 1677893641) (lf 1080987063388209219) (lf 1677893641) (lf 1677893641)) (node (lf 46734412161093) (lf 8855364983772758523934) (lf 46734412161093) (lf 46734412161093)) (node (lf 7315726437) (lf 14966587440) (lf 7315726437) (lf 7315726437)) (node (lf 3244301) (lf 91270471270436) (lf 3244301) (lf 3244301))) (node (node (lf 125905692598437) (lf 7822239225953552613400) (lf 125905692598437) (lf 125905692598437)) (node (lf 100344827939109294114947084) (lf 123156845821996) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 9150666052579047833768) (lf 93467615510536) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3408207) (lf 129753781469226) (lf 3408207) (lf 3408207)))) (node (node (node (lf 11208417415) (lf 1135014318682636312) (lf 129757942218856) (lf 11208417415)) (node (lf 1062944631225090188) (lf 15033171996) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1777815) (lf 1144014369366573110) (lf 1777815) (lf 1777815)) (node (lf 132507124957392) (lf 12617629710) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 10805698697) (lf 900819991971561526) (lf 10805698697) (lf 10805698697)) (node (lf 12819194011) (lf 7379472335485979164702) (lf 12819194011) (lf 12819194011)) (node (lf 6241755165) (lf 1080977167783411788) (lf 6241755165) (lf 6241755165)) (node (lf 2056435) (lf 1044925284241702948) (lf 2056435) (lf 2056435))) (node (node (lf 2080595987) (lf 83567984214040) (lf 2080595987) (lf 2080595987)) (node (lf 15503794375) (lf 94569274638376) (lf 15503794375) (lf 15503794375)) (node (lf 16443547845) (lf 14966669354) (lf 16443547845) (lf 16443547845)) (node (lf 3359007) (lf 9002812838871671652388) (lf 3359007) (lf 3359007))) (node (node (lf 1035927981061849222) (lf 9298059816646293913624) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 8781650092566125297862) (lf 9371954890327439704108) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1941613) (lf 129751499767816) (lf 1941613) (lf 1941613)) (node (lf 3359067) (lf 13153894448) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 1597573) (lf 3178861) (lf 8560226096787239862322) (lf 1597573)) (node (lf 57727649128457) (lf 9298239960631389061144) (lf 57727649128457) (lf 57727649128457)) (node (lf 14027448521) (lf 123158724870216) (lf 14027448521) (lf 14027448521)) (node (lf 1135039063399415980) (lf 6567779557548658819084) (lf 1135039063399415980) (lf 1135039063399415980))) (node (node (lf 13490135177) (lf 878296495940796446) (lf 13490135177) (lf 13490135177)) (node (lf 7852154901) (lf 1116998268757737500) (lf 7852154901) (lf 7852154901)) (node (lf 8120901657) (lf 954868679756578880) (lf 8120901657) (lf 8120901657)) (node (lf 136905641205973) (lf 8707601874500905631764) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 1946361877) (lf 1080971125838446656) (lf 1946361877) (lf 1946361877)) (node (lf 12953575583) (lf 7822239229252087496734) (lf 12953575583) (lf 12953575583)) (node (lf 123709890896033) (lf 9372026969911710318676) (lf 123709890896033) (lf 123709890896033)) (node (lf 9335178535360133824700) (lf 11946688562) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 105014166282383) (lf 9297870665461944008728) (lf 105014166282383) (lf 105014166282383)) (node (lf 128107132035269) (lf 8265006128515753967656) (lf 128107132035269) (lf 128107132035269)) (node (lf 1908841) (lf 15571083368) (lf 1908841) (lf 1908841)) (node (lf 3178801) (lf 9002812839971183280166) (lf 3178801) (lf 3178801)))) (node (node (node (lf 2483134469) (lf 3219847) (lf 13154877508) (lf 2483134469)) (node (lf 1342130965958639626) (lf 1134993975837704220) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 64327135043605) (lf 136353669906516) (lf 64327135043605) (lf 64327135043605)) (node (lf 9372026984762366017742) (lf 1098955282677366796) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 13624500363) (lf 1008898681950724136) (lf 13624500363) (lf 13624500363)) (node (lf 9076653868811560468630) (lf 139646433067036) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1007699) (lf 9371900858127027437632) (lf 1007699) (lf 1007699)) (node (lf 16712130791) (lf 7674647256766074994708) (lf 16712130791) (lf 16712130791))) (node (node (lf 3691241495) (lf 138549404860492) (lf 3691241495) (lf 3691241495)) (node (lf 106115624304800) (lf 8265042151815214858270) (lf 106115624304800) (lf 106115624304800)) (node (lf 1876131) (lf 116011094343692) (lf 1876131) (lf 1876131)) (node (lf 3252619) (lf 1071984265401319528) (lf 3252619) (lf 3252619))) (node (node (lf 15101075617) (lf 105563317338136) (lf 15101075617) (lf 15101075617)) (node (lf 15772278987) (lf 9371954888128416448552) (lf 15772278987) (lf 15772278987)) (node (lf 132506789388489) (lf 103364831543304) (lf 132506789388489) (lf 132506789388489)) (node (lf 3375433) (lf 9002812842170206535722) (lf 3375433) (lf 3375433)))) (node (node (node (lf 1105927) (lf 89620398440472) (lf 8781713136357328388164) (lf 1105927)) (node (lf 103915460059301) (lf 94563100622876) (lf 103915460059301) (lf 103915460059301)) (node (lf 729159) (lf 8265006136212335362102) (lf 729159) (lf 729159)) (node (lf 62129454063665) (lf 114358605185036) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 43432789794823) (lf 15033983072) (lf 43432789794823) (lf 43432789794823)) (node (lf 4362412057) (lf 1144052852273938460) (lf 4362412057) (lf 4362412057)) (node (lf 1663131) (lf 8855392028460266979400) (lf 1663131) (lf 1663131)) (node (lf 1121531563521933528) (lf 8707908119275567382548) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 84122774184073) (lf 1144037463741677664) (lf 84122774184073) (lf 84122774184073)) (node (lf 97926681115943859833552900) (lf 8855392005370522796062) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7315693637) (lf 1826976) (lf 7315693637) (lf 7315693637)) (node (lf 3244303) (lf 8560054952304818077732) (lf 3244303) (lf 3244303))) (node (node (lf 1026913085091496068) (lf 9371765728147973521432) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 61028331806735) (lf 139649520484396) (lf 61028331806735) (lf 61028331806735)) (node (lf 7315742795) (lf 8707664918298619166728) (lf 7315742795) (lf 7315742795)) (node (lf 3539279) (lf 1044932977064558640) (lf 3539279) (lf 3539279)))) (node (node (node (lf 40133852209157) (lf 1335324) (lf 134156257230956) (lf 40133852209157)) (node (lf 62126769446957) (lf 17046683676) (lf 62126769446957) (lf 62126769446957)) (node (lf 2023647) (lf 9150539923744552026166) (lf 2023647) (lf 2023647)) (node (lf 16846332147) (lf 747685509006147604) (lf 16846332147) (lf 16846332147))) (node (node (lf 14026907785) (lf 927841589735833654) (lf 14026907785) (lf 14026907785)) (node (lf 1126004373065187498) (lf 9150359766565317345310) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 16980353237) (lf 1144037459110920268) (lf 16980353237) (lf 16980353237)) (node (lf 1711436586065756268) (lf 765703206855852070) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 1302683) (lf 1080947480969052184) (lf 1302683) (lf 1302683)) (node (lf 15503777927) (lf 123156577386536) (lf 15503777927) (lf 15503777927)) (node (lf 7449944167) (lf 130856849883184) (lf 7449944167) (lf 7449944167)) (node (lf 3522847) (lf 1098981674178215972) (lf 3522847) (lf 3522847))) (node (node (lf 22542605918217) (lf 1080947480969445400) (lf 22542605918217) (lf 22542605918217)) (node (lf 8781650092016033906830) (lf 116560447045686) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 68726792233005) (lf 6272559594774731063308) (lf 68726792233005) (lf 68726792233005)) (node (lf 3375457) (lf 1098992666072973360) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 1597575) (lf 3162479) (lf 8781695112063214223410) (lf 1597575)) (node (lf 128104447402121) (lf 9372080980121890029592) (lf 128104447402121) (lf 128104447402121)) (node (lf 132506252353737) (lf 13825065036) (lf 132506252353737) (lf 132506252353737)) (node (lf 69826572574827) (lf 9002749775282748817420) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 1138699) (lf 954870333990141982) (lf 1138699) (lf 1138699)) (node (lf 7852040213) (lf 927851479636181020) (lf 7852040213) (lf 7852040213)) (node (lf 14564368537) (lf 1135012667535753280) (lf 14564368537) (lf 14564368537)) (node (lf 1135043461982863572) (lf 6567806583544469602324) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 5704491029) (lf 109964249628744) (lf 5704491029) (lf 5704491029)) (node (lf 140200686117023) (lf 9371765731446508404766) (lf 140200686117023) (lf 140200686117023)) (node (lf 1013431976714764448) (lf 9372026976508780085344) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 14093884496544902398014) (lf 134153036365940) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 8191210140627843104910) (lf 7084306412609045069848) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 128107668971721) (lf 9371810772940340330536) (lf 128107668971721) (lf 128107668971721)) (node (lf 66527500509225) (lf 16376291444) (lf 66527500509225) (lf 66527500509225)) (node (lf 3350935) (lf 114360350015526) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4630814725) (lf 3441021) (lf 13960183888) (lf 4630814725)) (node (lf 1053936882281627786) (lf 864783491727163420) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 102762974726246480931749908) (lf 136354475212896) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 1144046262788341966) (lf 8707664920497642422284) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 42334217805837) (lf 1144021519011135528) (lf 42334217805837) (lf 42334217805837)) (node (lf 991287) (lf 1135020364117164060) (lf 991287) (lf 991287)) (node (lf 104576584825608356753915930) (lf 9150666030031676768320) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 17114783975) (lf 1062952876085444628) (lf 17114783975) (lf 17114783975))) (node (node (lf 12282175639) (lf 1008922871206674499) (lf 12282175639) (lf 12282175639)) (node (lf 1597507) (lf 9371846796239801221150) (lf 1597507) (lf 1597507)) (node (lf 1892515) (lf 14161117196) (lf 1892515) (lf 1892515)) (node (lf 3514795) (lf 15839002732) (lf 3514795) (lf 3514795))) (node (node (lf 352291) (lf 116558433779736) (lf 352291) (lf 352291)) (node (lf 42336231399437) (lf 9372062974519473537064) (lf 42336231399437) (lf 42336231399437)) (node (lf 136905372803273) (lf 738665108900970504) (lf 136905372803273) (lf 136905372803273)) (node (lf 3162443) (lf 1044938479052324906) (lf 3162443) (lf 3162443)))) (node (node (node (lf 4764852231) (lf 878301993096364056) (lf 8707908152260916215888) (lf 4764852231)) (node (lf 130304812884139) (lf 1116987273641295900) (lf 130304812884139) (lf 130304812884139)) (node (lf 778263) (lf 9371810780636921724982) (lf 778263) (lf 778263)) (node (lf 13577312605488242360368) (lf 130851279847436) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 13892706443) (lf 16643981379) (lf 13892706443) (lf 13892706443)) (node (lf 12819341483) (lf 756691603917439006) (lf 12819341483) (lf 12819341483)) (node (lf 6510321749) (lf 8855446071655795523656) (lf 6510321749) (lf 6510321749)) (node (lf 8523849851) (lf 9003074038853966594068) (lf 8523849851) (lf 8523849851))) (node (node (lf 720660063086346376) (lf 1144052856904466556) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 954873085387358340) (lf 9298167906335885885470) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 6778560549) (lf 122608164306980) (lf 6778560549) (lf 6778560549)) (node (lf 3408153) (lf 801730896981262372) (lf 3408153) (lf 3408153))) (node (node (lf 10847144904496058220550) (lf 7822284261949826400280) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 100948774286038799349235726) (lf 9371846803936382615596) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16846266603) (lf 1044938476770623496) (lf 16846266603) (lf 16846266603)) (node (lf 3391829) (lf 11945787440) (lf 3391829) (lf 3391829)))) (node (node (node (lf 79791760605869319544422404) (lf 107215269134364) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 1369155862660481064) (lf 927841584031383580) (lf 1369155862660481064) (lf 1369155862660481064)) (node (lf 2023575) (lf 9298167919530025418806) (lf 2023575) (lf 2023575)) (node (lf 9224480056519836713138) (lf 103364831641620) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 936836692953890952) (lf 1080971125167358006) (lf 936836692953890952) (lf 936836692953890952)) (node (lf 1126004372394033306) (lf 109961766567966) (lf 1126004372394033306) (lf 1126004372394033306)) (node (lf 1040479) (lf 1135043453861691468) (lf 1040479) (lf 1040479)) (node (lf 1711436585663037532) (lf 882798996190953514) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 10478164980977407000588) (lf 6198817661073102192664) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 44535120437257) (lf 7084369471799921393704) (lf 44535120437257) (lf 44535120437257)) (node (lf 7986798631) (lf 1062972119552196658) (lf 7986798631) (lf 7986798631)) (node (lf 3309861) (lf 114360215797796) (lf 3309861) (lf 3309861))) (node (node (lf 57727649128487) (lf 7822347312344609701912) (lf 57727649128487) (lf 57727649128487)) (node (lf 62127843434573) (lf 138550679928886) (lf 62127843434573) (lf 62127843434573)) (node (lf 110016824868412175078228012) (lf 8707529812508821061644) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (node (lf 3490145) (lf 15570108464) (lf 3490145) (lf 3490145)))))) (node (node (node (node (node (lf 90117) (lf 3309923) (lf 1062952878098710578) (lf 90117)) (node (lf 26940786647049) (lf 9150539907251877609496) (lf 26940786647049) (lf 26940786647049)) (node (lf 62127843418185) (lf 116561118134336) (lf 62127843418185) (lf 62127843418185)) (node (lf 139104396091621) (lf 87970325856268) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 92919001325703) (lf 113254932439068) (lf 92919001325703) (lf 92919001325703)) (node (lf 16308953267) (lf 1144014369366392860) (lf 16308953267) (lf 16308953267)) (node (lf 8120901717) (lf 7600959383852160712768) (lf 8120901717) (lf 8120901717)) (node (lf 8121131093) (lf 1098966279941685268) (lf 8121131093) (lf 8121131093))) (node (node (lf 82814444134824463330082835) (lf 900825489529700416) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 138551351550124) (lf 131951999451166) (lf 138551351550124) (lf 138551351550124)) (node (lf 1826975) (lf 9372081009808703979598) (lf 1826975) (lf 1826975)) (node (lf 139104664527037) (lf 12617777200) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 1302559) (lf 7379409281792660979736) (lf 1302559) (lf 1302559)) (node (lf 99135754527523827993837576) (lf 8264961092519480180776) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 15638257831) (lf 1540179) (lf 15638257831) (lf 15638257831)) (node (lf 3309863) (lf 134151425392676) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1597587) (lf 3506545) (lf 129754318340146) (lf 1597587)) (node (lf 127554691580040) (lf 900806791724777500) (lf 127554691580040) (lf 127554691580040)) (node (lf 696403) (lf 16912449612) (lf 696403) (lf 696403)) (node (lf 140203907735787) (lf 846770197829599244) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 10403029131) (lf 13087604776) (lf 10403029131) (lf 10403029131)) (node (lf 135801968418983) (lf 1144024264971190300) (lf 135801968418983) (lf 135801968418983)) (node (lf 14564270233) (lf 9150512907644345892928) (lf 14564270233) (lf 14564270233)) (node (lf 8523817079) (lf 801722100888240148) (lf 8523817079) (lf 8523817079))) (node (node (lf 116558434312338) (lf 1135017068199903304) (lf 116558434312338) (lf 116558434312338)) (node (lf 1144019871287656606) (lf 8265006123018195828766) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 876647) (lf 9372081028500401651824) (lf 876647) (lf 876647)) (node (lf 1148555360443678942) (lf 1062957274937262148) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 123705863954585) (lf 94568200896536) (lf 123705863954585) (lf 123705863954585)) (node (lf 8560226109437932765320) (lf 1116985074618302504) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 136905372803303) (lf 6567707497755597504520) (lf 136905372803303) (lf 136905372803303)) (node (lf 3547567) (lf 801734195516145706) (lf 3547567) (lf 3547567)))) (node (node (node (lf 10000375941) (lf 3408255) (lf 8707746012778725933118) (lf 10000375941)) (node (lf 24741897609229) (lf 1080956277062172700) (lf 24741897609229) (lf 24741897609229)) (node (lf 134704470204565) (lf 138555109113976) (lf 134704470204565) (lf 134704470204565)) (node (lf 62129856946225) (lf 1044938477039058956) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 81000834017453136196747268) (lf 12886237248) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 8120623129) (lf 1080987063388209180) (lf 8120623129) (lf 8120623129)) (node (lf 1810587) (lf 1008916274136842312) (lf 1810587) (lf 1810587)) (node (lf 8121131113) (lf 8707745989688981749780) (lf 8121131113) (lf 8121131113))) (node (node (lf 12282159239) (lf 1135023667417153620) (lf 12282159239) (lf 12282159239)) (node (lf 1630403) (lf 1144001175227039774) (lf 1630403) (lf 1630403)) (node (lf 1990819) (lf 14161182740) (lf 1990819) (lf 1990819)) (node (lf 3326217) (lf 846768000416923684) (lf 3326217) (lf 3326217))) (node (node (lf 3020234789) (lf 139648178307096) (lf 3020234789) (lf 3020234789)) (node (lf 59928551661581) (lf 11543347244) (lf 59928551661581) (lf 59928551661581)) (node (lf 9150666052579048063144) (lf 8560036922513145774088) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3490125) (lf 107763548586026) (lf 3490125) (lf 3490125)))) (node (node (node (lf 10134610055) (lf 1008895936929988632) (lf 130855843250256) (lf 10134610055)) (node (lf 130304812884109) (lf 622620) (lf 130304812884109) (lf 130304812884109)) (node (lf 1827033) (lf 9371846809433940754486) (lf 1827033) (lf 1827033)) (node (lf 1085498367919587536) (lf 846770197963816974) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 9597722761) (lf 17047249022) (lf 9597722761) (lf 9597722761)) (node (lf 12684976283) (lf 9371702681051725103134) (lf 12684976283) (lf 12684976283)) (node (lf 8389369941) (lf 9298276015816687157320) (lf 8389369941) (lf 8389369941)) (node (lf 17114816755) (lf 90170691289124) (lf 17114816755) (lf 17114816755))) (node (node (lf 972865490711117960) (lf 819738698689249304) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 5302198343) (lf 9298275992726942973982) (lf 5302198343) (lf 5302198343)) (node (lf 16443613413) (lf 14966636582) (lf 16443613413) (lf 16443613413)) (node (lf 3473693) (lf 11006246948) (lf 3473693) (lf 3473693))) (node (node (lf 1035927981128999074) (lf 9371810764144247308312) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 131405532717255) (lf 9150539918246993887276) (lf 131405532717255) (lf 131405532717255)) (node (lf 16040943787) (lf 8707800026287440527368) (lf 16040943787) (lf 16040943787)) (node (lf 3408215) (lf 1540144) (lf 3408215) (lf 3408215))))) (node (node (node (node (lf 1138821) (lf 3228009) (lf 8707746006181656166450) (lf 1138821)) (node (lf 57727112224777) (lf 9298167903037351002136) (lf 57727112224777) (lf 57727112224777)) (node (lf 12396716473473078755400) (lf 138551351017536) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 1135039063399416036) (lf 10738565132) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 92919001325701) (lf 136352529055772) (lf 92919001325701) (lf 92919001325701)) (node (lf 958515) (lf 954868679756480540) (lf 958515) (lf 958515)) (node (lf 6510288921) (lf 9298059838636526469184) (lf 6510288921) (lf 6510288921)) (node (lf 139104664576213) (lf 6567779561946705330196) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 12013723795) (lf 954870336271843392) (lf 12013723795) (lf 12013723795)) (node (lf 69823350956063) (lf 7084369466302363254814) (lf 69823350956063) (lf 69823350956063)) (node (lf 1585320401457348696) (lf 9371954912317672259668) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 1139548161054703804) (lf 134151156957232) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 10551960982613777367054) (lf 8264852997332330070040) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 110514274869385) (lf 7379562412976084877352) (lf 110514274869385) (lf 110514274869385)) (node (lf 16577781927) (lf 14966833214) (lf 16577781927) (lf 16577781927)) (node (lf 3244331) (lf 936839987327270950) (lf 3244331) (lf 3244331)))) (node (node (node (lf 2483101701) (lf 3424633) (lf 12752224318) (lf 2483101701)) (node (lf 1342130966025822242) (lf 1008893184392282140) (lf 1342130966025822242) (lf 1342130966025822242)) (node (lf 1990867) (lf 138552290541646) (lf 1990867) (lf 1990867)) (node (lf 140203907735759) (lf 801717702841729036) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 11476787339) (lf 107213658619944) (lf 11476787339) (lf 11476787339)) (node (lf 1107989974220161174) (lf 131948912148508) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1007709) (lf 8855392024062220468288) (lf 1007709) (lf 1007709)) (node (lf 8523800631) (lf 1071938082557001748) (lf 8523800631) (lf 8523800631))) (node (node (lf 1237015) (lf 116559171977292) (lf 1237015) (lf 1237015)) (node (lf 106115691421857) (lf 9371810767442782191646) (lf 106115691421857) (lf 106115691421857)) (node (lf 1925349) (lf 116011094310920) (lf 1925349) (lf 1925349)) (node (lf 9408965512754617893054) (lf 1062963872007028816) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 12953329817) (lf 9150359763266782461976) (lf 12953329817) (lf 12953329817)) (node (lf 1663051) (lf 9371900844932887904296) (lf 1663051) (lf 1663051)) (node (lf 136904835915945) (lf 738678308946083848) (lf 136904835915945) (lf 136904835915945)) (node (lf 3293509) (lf 846774597889441834) (lf 3293509) (lf 3293509)))) (node (node (node (lf 13221666949) (lf 3539327) (lf 8707800059272789360708) (lf 13221666949)) (node (lf 59926672416805) (lf 11543085084) (lf 59926672416805) (lf 59926672416805)) (node (lf 9002984002601856041108) (lf 864791189114060854) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 62129722695761) (lf 104463000387596) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 94567463469188) (lf 13826023502) (lf 94567463469188) (lf 94567463469188)) (node (lf 335897) (lf 1144046255204073500) (lf 335897) (lf 335897)) (node (lf 1728715) (lf 8265069196502723313736) (lf 1728715) (lf 1728715)) (node (lf 1121531563521933528) (lf 8781587009179482718228) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 5972893705) (lf 1080987068958376032) (lf 5972893705) (lf 5972893705)) (node (lf 55530505183301) (lf 9298086841542593069086) (lf 55530505183301) (lf 55530505183301)) (node (lf 7047258181) (lf 122607493185586) (lf 7047258181) (lf 7047258181)) (node (lf 3293453) (lf 765702099828031524) (lf 3293453) (lf 3293453))) (node (node (lf 774711505958748292) (lf 8264961083723387158552) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 100344827939107644646129676) (lf 131952938975276) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 9150666052578913616040) (lf 103363220209672) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3440975) (lf 134151828045866) (lf 3440975) (lf 3440975)))) (node (node (node (lf 13356032135) (lf 1144003925751349272) (lf 130857453863016) (lf 13356032135)) (node (lf 1062952877763674252) (lf 16107044892) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 2023635) (lf 9298086854736732602422) (lf 2023635) (lf 2023635)) (node (lf 132506990739664) (lf 104463134605326) (lf 132506990739664) (lf 132506990739664))) (node (node (lf 14026924169) (lf 900827140072210486) (lf 14026924169) (lf 14026924169)) (node (lf 16845889707) (lf 774706002426953758) (lf 16845889707) (lf 16845889707)) (node (lf 8389369885) (lf 1080987063388209228) (lf 8389369885) (lf 8389369885)) (node (lf 2056427) (lf 1062939682751217700) (lf 2056427) (lf 2056427))) (node (node (lf 2080595979) (lf 927825091356753944) (lf 2080595979) (lf 2080595979)) (node (lf 13490512007) (lf 100066832859176) (lf 13490512007) (lf 13490512007)) (node (lf 16443547813) (lf 14161510448) (lf 16443547813) (lf 16443547813)) (node (lf 3408159) (lf 97867541135396) (lf 3408159) (lf 3408159))) (node (node (lf 1384489) (lf 9371846792941266337816) (lf 1384489) (lf 1384489)) (node (lf 8191291231262545068174) (lf 105565330604086) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 68727060930637) (lf 134149546344456) (lf 68727060930637) (lf 68727060930637)) (node (lf 3391835) (lf 1044949469739221040) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 1138823) (lf 3195245) (lf 9002947954557074407474) (lf 1138823)) (node (lf 7046766601) (lf 9372026936926361485336) (lf 7046766601) (lf 7046766601)) (node (lf 132506252353743) (lf 131954818023496) (lf 132506252353743) (lf 132506252353743)) (node (lf 1135037413930598572) (lf 846766899294666764) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 13490266249) (lf 13087522846) (lf 13490266249) (lf 13490266249)) (node (lf 303125) (lf 1135012667535654940) (lf 303125) (lf 303125)) (node (lf 15101272277) (lf 1008911876090331200) (lf 15101272277) (lf 15101272277)) (node (lf 139104664461525) (lf 9002749779680795328532) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 46731190542357) (lf 1135014321366990912) (lf 46731190542357) (lf 46731190542357)) (node (lf 17114341567) (lf 8264961087021922041886) (lf 17114341567) (lf 17114341567)) (node (lf 123709622460577) (lf 9372062998708729348180) (lf 123709622460577) (lf 123709622460577)) (node (lf 1139544861982818492) (lf 104466222415934) (lf 1139544861982818492) (lf 1139544861982818492))) (node (node (lf 105014031999119) (lf 9371657641756916432920) (lf 105014031999119) (lf 105014031999119)) (node (lf 114912455598217) (lf 8855301938875533361192) (lf 114912455598217) (lf 114912455598217)) (node (lf 66528037642313) (lf 15839518828) (lf 66528037642313) (lf 66528037642313)) (node (lf 3211569) (lf 936852087726800934) (lf 3211569) (lf 3211569)))) (node (node (node (lf 4630618117) (lf 3375485) (lf 1044949475376562256) (lf 4630618117)) (node (lf 11611234443) (lf 1144001175226662940) (lf 11611234443) (lf 11611234443)) (node (lf 102762974726248130400632900) (lf 138552693194836) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1144046262788374758) (lf 9395634188) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 7453250302387237781643) (lf 1080956280485314600) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 532535) (lf 1008919572671741980) (lf 532535) (lf 532535)) (node (lf 1007691) (lf 8855446067257749012544) (lf 1007691) (lf 1007691)) (node (lf 16712130743) (lf 8707664924895688933396) (lf 16712130743) (lf 16712130743))) (node (node (lf 10268893331) (lf 138551552344140) (lf 10268893331) (lf 10268893331)) (node (lf 106115624304800) (lf 8855337962174994251806) (lf 106115624304800) (lf 106115624304800)) (node (lf 1925351) (lf 122608164110348) (lf 1925351) (lf 1925351)) (node (lf 3293443) (lf 1099005863165591656) (lf 3293443) (lf 3293443))) (node (node (lf 1008911880453079192) (lf 109961363914776) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 13893197963) (lf 9298239969427482083368) (lf 13893197963) (lf 13893197963)) (node (lf 132506789388457) (lf 1044923083607834632) (lf 132506789388457) (lf 132506789388457)) (node (lf 3408201) (lf 97867943788586) (lf 3408201) (lf 3408201)))) (node (node (node (lf 1006706695) (lf 774708756306296856) (lf 129755526299716) (lf 1006706695)) (node (lf 95119232770189) (lf 927836086473162780) (lf 95119232770189) (lf 95119232770189)) (node (lf 974937) (lf 8855301946572114755638) (lf 974937) (lf 974937)) (node (lf 13577312605488510992464) (lf 127552744914956) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 1215988393071165446) (lf 16107462768) (lf 1215988393071165446) (lf 1215988393071165446)) (node (lf 8120705065) (lf 92369580261406) (lf 8120705065) (lf 8120705065)) (node (lf 2056347) (lf 9150539933640156676168) (lf 2056347) (lf 2056347)) (node (lf 136905708339416) (lf 8781695095570539806740) (lf 136905708339416) (lf 136905708339416))) (node (node (lf 88520954912905) (lf 1135039060579942512) (lf 88520954912905) (lf 88520954912905)) (node (lf 125908377215173) (lf 9150539910550412492830) (lf 125908377215173) (lf 125908377215173)) (node (lf 7315693605) (lf 1004393987374891044) (lf 7315693605) (lf 7315693605)) (node (lf 3293455) (lf 8707628904894762926116) (lf 3293455) (lf 3293455))) (node (node (lf 1026915284114751620) (lf 7379562404179991855128) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 61028197556239) (lf 7600878308063751618604) (lf 61028197556239) (lf 61028197556239)) (node (lf 7315742763) (lf 9002812823478508863496) (lf 7315742763) (lf 7315742763)) (node (lf 3211601) (lf 1062947375842476080) (lf 3211601) (lf 3211601)))) (node (node (node (lf 40134926082057) (lf 1597468) (lf 40134926082057) (lf 40134926082057)) (node (lf 62126769446953) (lf 864791188308672540) (lf 62126769446953) (lf 62126769446953)) (node (lf 1826967) (lf 9298113876334496874550) (lf 1826967) (lf 1826967)) (node (lf 16443662515) (lf 765699907515662356) (lf 16443662515) (lf 16443662515))) (node (node (lf 14027071629) (lf 954863187500105782) (lf 14027071629) (lf 14027071629)) (node (lf 1126004373065187482) (lf 9371720695450234617886) (lf 1126004373065187482) (lf 1126004373065187482)) (node (lf 138553499295956) (lf 1117024657037197388) (lf 138553499295956) (lf 138553499295956)) (node (lf 1711436586065756252) (lf 11141382182) (lf 1711436586065756252) (lf 1711436586065756252))) (node (node (lf 1269907) (lf 1116976278524887064) (lf 1269907) (lf 1269907)) (node (lf 8486430125394151096454) (lf 131952670539816) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7047274535) (lf 1728560) (lf 7047274535) (lf 7047274535)) (node (lf 3178789) (lf 12617809956) (lf 3178789) (lf 3178789))) (node (node (lf 57727112241189) (lf 1116976278525280280) (lf 57727112241189) (lf 57727112241189)) (node (lf 1712209) (lf 123157516910646) (lf 1712209) (lf 1712209)) (node (lf 110016824881924623630630956) (lf 666609713886167052) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (node (lf 3408225) (lf 13959299120) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 1204363) (lf 3375473) (lf 9003056040948131495986) (lf 1204363)) (node (lf 128104447385737) (lf 756691601501437980) (lf 128104447385737) (lf 128104447385737)) (node (lf 15101206729) (lf 14227767372) (lf 15101206729) (lf 15101206729)) (node (lf 69826572574799) (lf 90169349013516) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 1006739467) (lf 1008895937332641822) (lf 1006739467) (lf 1006739467)) (node (lf 1499191) (lf 954873077803057180) (lf 1499191) (lf 1499191)) (node (lf 15101272265) (lf 1144019866924712000) (lf 15101272265) (lf 15101272265)) (node (lf 1117027414004498644) (lf 846770198366470164) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 117108257235091) (lf 927851487487967304) (lf 117108257235091) (lf 117108257235091)) (node (lf 12819292319) (lf 7379562407478526738462) (lf 12819292319) (lf 12819292319)) (node (lf 1013431976714698912) (lf 9298276029010826690656) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 14093884496544365527102) (lf 1540256) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 8191210140627843072142) (lf 756688305382555672) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 128107132035209) (lf 900812289551695912) (lf 128107132035209) (lf 128107132035209)) (node (lf 108807751488355205487820840) (lf 16376389748) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3375425) (lf 127554489745446) (lf 3375425) (lf 3375425)))) (node (node (node (lf 9463472261) (lf 3506557) (lf 15570796648) (lf 9463472261)) (node (lf 1417261) (lf 92364077334556) (lf 1417261) (lf 1417261)) (node (lf 134704738771093) (lf 138553498501216) (lf 134704738771093) (lf 134704738771093)) (node (lf 1144045712696983758) (lf 9002812825677532119052) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 9887652997285959254020) (lf 13087637548) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 4362526761) (lf 1144027563506122780) (lf 4362526761) (lf 4362526761)) (node (lf 1827037) (lf 9298239982621621616704) (lf 1827037) (lf 1827037)) (node (lf 17114783927) (lf 1098981673104474132) (lf 17114783927) (lf 17114783927))) (node (node (lf 10671546515) (lf 1008922877850550356) (lf 10671546515) (lf 10671546515)) (node (lf 565315) (lf 954849988058906654) (lf 565315) (lf 565315)) (node (lf 1990891) (lf 14966423564) (lf 1990891) (lf 1990891)) (node (lf 3178761) (lf 1099009161700474990) (lf 3178761) (lf 3178761))) (node (node (lf 1351843) (lf 123155503644696) (lf 1351843) (lf 1351843)) (node (lf 59928551710733) (lf 9372080988917983051816) (lf 59928551710733) (lf 59928551710733)) (node (lf 136905372803241) (lf 846766899026231304) (lf 136905372803241) (lf 136905372803241)) (node (lf 3375437) (lf 1062952877561839658) (lf 3375437) (lf 3375437)))) (node (node (node (lf 4765048839) (lf 878307490654584856) (lf 8781695128555888640080) (lf 4765048839)) (node (lf 130303739125901) (lf 1144008871808172060) (lf 130303739125901) (lf 130303739125901)) (node (lf 974919) (lf 900819986133090358) (lf 974919) (lf 974919)) (node (lf 132507192107241) (lf 134149814779916) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 10671480967) (lf 16644595832) (lf 10671480967) (lf 10671480967)) (node (lf 12819341467) (lf 7822176178857304195102) (lf 12819341467) (lf 12819341467)) (node (lf 6510321741) (lf 9150593976835685220424) (lf 6510321741) (lf 6510321741)) (node (lf 17114833147) (lf 129752305074196) (lf 17114833147) (lf 17114833147))) (node (node (lf 7969714099905612644488) (lf 711652306021744664) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 1026930679425286276) (lf 9371954882630858309662) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 15906709733) (lf 1044957720103157796) (lf 15906709733) (lf 15906709733)) (node (lf 3424537) (lf 103365099257892) (lf 3424537) (lf 3424537))) (node (node (lf 88859811120682653817520134) (lf 8265006119719660945432) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 100949364644900102929465358) (lf 1008900880974053420) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 15906726091) (lf 12617580552) (lf 15906726091) (lf 15906726091)) (node (lf 3424597) (lf 107764756545584) (lf 3424597) (lf 3424597)))) (node (node (node (lf 9740205152083657170950) (lf 109962102112284) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 1369155863667154988) (lf 954863182198259740) (lf 1369155863667154988) (lf 1369155863667154988)) (node (lf 9076798002143725928598) (lf 9371954895824997842998) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 2007157) (lf 882793497827508244) (lf 2007157) (lf 2007157))) (node (node (lf 114358739894408) (lf 1116992774085738550) (lf 114358739894408) (lf 114358739894408)) (node (lf 12953559213) (lf 10603823134) (lf 12953559213) (lf 12953559213)) (node (lf 778271) (lf 1144050653250650188) (lf 778271) (lf 778271)) (node (lf 139105067245805) (lf 1044928582776586282) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 1279072873654468628) (lf 6346391613663047041048) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 57729259970569) (lf 7379517376979811090472) (lf 57729259970569) (lf 57729259970569)) (node (lf 6912794663) (lf 14966734898) (lf 6912794663) (lf 6912794663)) (node (lf 3326245) (lf 8781695104366632828964) (lf 3326245) (lf 3326245))) (node (node (lf 2751782921) (lf 8265069170114444247064) (lf 2751782921) (lf 2751782921)) (node (lf 53331750412361) (lf 139650191573046) (lf 53331750412361) (lf 53331750412361)) (node (lf 110016824881924623227781164) (lf 9002677717688710758412) (lf 110016824881924623227781164) (lf 110016824881924623227781164)) (node (lf 3514795) (lf 1071986461069115440) (lf 3514795) (lf 3514795)))))) (node (node (node (node (node (lf 90119) (lf 3342691) (lf 12617924658) (lf 90119)) (node (lf 57727649128485) (lf 9298113859841822457880) (lf 57727649128485) (lf 57727649128485)) (node (lf 62128917192781) (lf 123158187999296) (lf 62128917192781) (lf 62128917192781)) (node (lf 132507057823917) (lf 103364831576076) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 110511187370119) (lf 116559171977244) (lf 110511187370119) (lf 110511187370119)) (node (lf 1089971177395601554) (lf 900825483422728220) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 5973385241) (lf 8265042170506912530496) (lf 5973385241) (lf 5973385241)) (node (lf 8389566549) (lf 10738630676) (lf 8389566549) (lf 8389566549))) (node (node (lf 10134659219) (lf 900827140743299136) (lf 10134659219) (lf 10134659219)) (node (lf 1564735) (lf 136350046027806) (lf 1564735) (lf 1564735)) (node (lf 1843297) (lf 8855446078252865290324) (lf 1843297) (lf 1843297)) (node (lf 139104664395965) (lf 127554087092272) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 10551960965571011592206) (lf 711652309108768792) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 99135754527527676485877768) (lf 9150404808059149271080) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 16577847527) (lf 1728700) (lf 16577847527) (lf 16577847527)) (node (lf 3326247) (lf 846770199574429734) (lf 3326247) (lf 3326247)))) (node (node (node (lf 7158066364012550996100) (lf 3252619) (lf 130853829984306) (lf 7158066364012550996100)) (node (lf 127554691563656) (lf 86866519113756) (lf 127554691563656) (lf 127554691563656)) (node (lf 679955) (lf 17046683724) (lf 679955) (lf 679955)) (node (lf 132507192090831) (lf 8707628891700623392780) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 11476770955) (lf 819747502097350696) (lf 11476770955) (lf 11476770955)) (node (lf 105015642742935) (lf 113254932774940) (lf 105015642742935) (lf 105015642742935)) (node (lf 16711884953) (lf 9298086860234290741312) (lf 16711884953) (lf 16711884953)) (node (lf 8121147447) (lf 103364025516052) (lf 8121147447) (lf 8121147447))) (node (node (lf 954846693886673028) (lf 1135017070347386952) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 1581121) (lf 8855301933377975222302) (lf 1581121) (lf 1581121)) (node (lf 843843) (lf 9372081032898448162936) (lf 843843) (lf 843843)) (node (lf 1148555360443547838) (lf 1098986071956291652) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 12953329823) (lf 6715389545532692463640) (lf 12953329823) (lf 12953329823)) (node (lf 8560262138234951729288) (lf 1144006672785178664) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 132506789404873) (lf 8707529810309797806088) (lf 132506789404873) (lf 132506789404873)) (node (lf 3178821) (lf 103365501911082) (lf 3178821) (lf 3178821)))) (node (node (node (lf 11074117765) (lf 3441023) (lf 114361960628286) (lf 11074117765)) (node (lf 59926403964965) (lf 1116985074618007580) (lf 59926403964965) (lf 59926403964965)) (node (lf 9003002018649834406084) (lf 139654620758136) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 62129856913489) (lf 1062952875548573708) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 9887797121271134789636) (lf 13087801408) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 532521) (lf 1117015860944044060) (lf 532521) (lf 532521)) (node (lf 1827019) (lf 1080973869248512072) (lf 1827019) (lf 1827019)) (node (lf 13872496543863466164312) (lf 9002893894868871446548) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 6715326495144419672198) (lf 1144030866671910996) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1663171) (lf 7822347315643144585246) (lf 1663171) (lf 1663171)) (node (lf 8929278100447367282850) (lf 14966489108) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3178765) (lf 7674593222366639472676) (lf 3178765) (lf 3178765))) (node (node (lf 88255274378863047984037892) (lf 7084369463003828371480) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 100344827939109294114947140) (lf 113261241024556) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 8855486620552901755048) (lf 91268592222216) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3539277) (lf 114360618450986) (lf 3539277) (lf 3539277)))) (node (node (node (lf 11208351879) (lf 1008913529116033048) (lf 134154378182736) (lf 11208351879)) (node (lf 846771849111306380) (lf 13825064988) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1777863) (lf 1008906378532192310) (lf 1777863) (lf 1777863)) (node (lf 132507124990184) (lf 93468018163726) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 10805698701) (lf 864791194952532022) (lf 10805698701) (lf 10805698701)) (node (lf 16845873323) (lf 94568603549726) (lf 16845873323) (lf 16845873323)) (node (lf 6241820701) (lf 9372081006510169096264) (lf 6241820701) (lf 6241820701)) (node (lf 17114816747) (lf 103365100175396) (lf 17114816747) (lf 17114816747))) (node (node (lf 1269787) (lf 864774695634042904) (lf 1269787) (lf 1269787)) (node (lf 98531217785703672605851654) (lf 9372062969021915398174) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15906676933) (lf 122608164356138) (lf 15906676933) (lf 15906676933)) (node (lf 3490077) (lf 7674647265562168016932) (lf 3490077) (lf 3490077))) (node (node (lf 1035920284480454790) (lf 7822320290746845429784) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 131405532717199) (lf 9371900847131911159852) (lf 131405532717199) (lf 131405532717199)) (node (lf 15772246187) (lf 114358336749576) (lf 15772246187) (lf 15772246187)) (node (lf 3424599) (lf 12751192112) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 1204357) (lf 3309929) (lf 9002893911361545863218) (lf 1204357)) (node (lf 3288670217) (lf 9371954879332323426328) (lf 3288670217) (lf 3288670217)) (node (lf 123709085573321) (lf 139650862661696) (lf 123709085573321) (lf 123709085573321)) (node (lf 9298240007368016167084) (lf 6272631652368769122316) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 110512261111941) (lf 138551552344092) (lf 110512261111941) (lf 110512261111941)) (node (lf 3422855189) (lf 1008911876090232860) (lf 3422855189) (lf 3422855189)) (node (lf 8120901705) (lf 9371846814931498893376) (lf 8120901705) (lf 8120901705)) (node (lf 139104933028069) (lf 846766899831537684) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 7748434236364146507923) (lf 1008911880586788928) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 69823216672799) (lf 7379517371482252951582) (lf 69823216672799) (lf 69823216672799)) (node (lf 1585320401457348688) (lf 9150666041026793046100) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 1139548161054572732) (lf 1310768) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 88521357582479) (lf 8855148807692109463576) (lf 88521357582479) (lf 88521357582479)) (node (lf 128107132035271) (lf 864783492532666408) (lf 128107132035271) (lf 128107132035271)) (node (lf 15503777959) (lf 14966882372) (lf 15503777959) (lf 15503777959)) (node (lf 3309867) (lf 1044926379994775590) (lf 3309867) (lf 3309867)))) (node (node (node (lf 4630585349) (lf 3449251) (lf 936856487249707076) (lf 4630585349)) (node (lf 10994736873683535806474) (lf 1080950779503951900) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 1728659) (lf 123159530176596) (lf 1728659) (lf 1728659)) (node (lf 140203773485263) (lf 103363488645132) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 13624270987) (lf 954870334661230632) (lf 13624270987) (lf 13624270987)) (node (lf 1107986125593821334) (lf 136347495530524) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 761883) (lf 9150539929242110165056) (lf 761883) (lf 761883)) (node (lf 16712130803) (lf 1098959680723877908) (lf 16712130803) (lf 16712130803))) (node (node (lf 2080579607) (lf 116561319460940) (lf 2080579607) (lf 2080579607)) (node (lf 106115624304800) (lf 7600959365160463040542) (lf 106115624304800) (lf 106115624304800)) (node (lf 1990885) (lf 1044957718224109576) (lf 1990885) (lf 1990885)) (node (lf 3162371) (lf 13959954512) (lf 3162371) (lf 3162371))) (node (node (lf 15100813465) (lf 9371720692151699734552) (lf 15100813465) (lf 15100813465)) (node (lf 5302231115) (lf 8855446054063609479208) (lf 5302231115) (lf 5302231115)) (node (lf 128108608430249) (lf 765699906710355976) (lf 128108608430249) (lf 128108608430249)) (node (lf 3342661) (lf 8560090984400371990570) (lf 3342661) (lf 3342661)))) (node (node (node (lf 13221798021) (lf 107213658325027) (lf 114362363281476) (lf 13221798021)) (node (lf 59926672416781) (lf 819749693805658140) (lf 59926672416781) (lf 59926672416781)) (node (lf 9003002017000365523092) (lf 7600923349557583544374) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 62129722695729) (lf 7674728317161321299980) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 1171471) (lf 14228414548) (lf 1171471) (lf 1171471)) (node (lf 991273) (lf 1135043453861691420) (lf 991273) (lf 991273)) (node (lf 1728667) (lf 8855365006862502707272) (lf 1728667) (lf 1728667)) (node (lf 136905708437736) (lf 9002947938064399990804) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 10330573011789929414664) (lf 1117015865977405536) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 97926681079912863791333380) (lf 9371873817837565493278) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7047258149) (lf 130852622024787) (lf 7047258149) (lf 7047258149)) (node (lf 3326221) (lf 6567806592340562624548) (lf 3326221) (lf 3326221))) (node (node (lf 1026915284316102818) (lf 9150404799263056248856) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 1695823) (lf 136350985551916) (lf 1695823) (lf 1695823)) (node (lf 1925227) (lf 1044909887320358920) (lf 1925227) (lf 1925227)) (node (lf 3457359) (lf 103366038798384) (lf 3457359) (lf 3457359)))) (node (node (node (lf 7305658333200028598407) (lf 1144021517937393688) (lf 134155988795496) (lf 7305658333200028598407)) (node (lf 1062952877763625100) (lf 16643981340) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1728663) (lf 9371873831031705026614) (lf 1728663) (lf 1728663)) (node (lf 1990771) (lf 129751902421006) (lf 1990771) (lf 1990771))) (node (node (lf 14027071631) (lf 100066497495094) (lf 14027071631) (lf 14027071631)) (node (lf 12013887643) (lf 8264916051025648255006) (lf 12013887643) (lf 12013887643)) (node (lf 15101305045) (lf 1117015860944044108) (lf 15101305045) (lf 15101305045)) (node (lf 2072701) (lf 1098968479770247204) (lf 2072701) (lf 2072701))) (node (node (lf 10671579283) (lf 954846689523630104) (lf 10671579283) (lf 10671579283)) (node (lf 15503843527) (lf 105564391079976) (lf 15503843527) (lf 15503843527)) (node (lf 15369543845) (lf 14966816816) (lf 15369543845) (lf 15369543845)) (node (lf 3473695) (lf 1044938478649671716) (lf 3473695) (lf 3473695))) (node (node (lf 26940786663461) (lf 927825091357147160) (lf 26940786663461) (lf 26940786663461)) (node (lf 8781650092566125297806) (lf 12214435894) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 68727060930605) (lf 720657313635139596) (lf 68727060930605) (lf 68727060930605)) (node (lf 3440987) (lf 1062963868517138480) (lf 3440987) (lf 3440987))))) (node (node (node (node (lf 1204359) (lf 3309933) (lf 114361155321906) (lf 1204359)) (node (lf 92919941079177) (lf 9298275989428408090648) (lf 92919941079177) (lf 92919941079177)) (node (lf 15101206735) (lf 138551887888456) (lf 15101206735) (lf 15101206735)) (node (lf 1135039063399366828) (lf 8560027917512914272268) (lf 1135039063399366828) (lf 1135039063399366828))) (node (node (lf 110512261243017) (lf 900809546275553310) (lf 110512261243017) (lf 110512261243017)) (node (lf 958501) (lf 1144019866924613660) (lf 958501) (lf 958501)) (node (lf 14564368585) (lf 1080969471202000960) (lf 14564368585) (lf 14564368585)) (node (lf 9298276040563618513108) (lf 90169885884436) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 5704458261) (lf 1144019869408149568) (lf 5704458261) (lf 5704458261)) (node (lf 106115691372703) (lf 9150404802561591132190) (lf 106115691372703) (lf 106115691372703)) (node (lf 1013431976714764496) (lf 9372081013107238862932) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 2089087) (lf 114361827065936) (lf 2089087) (lf 2089087))) (node (node (lf 8191075032088930599054) (lf 92369177608216) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 128107668906181) (lf 9150449844055423057960) (lf 128107668906181) (lf 128107668906181)) (node (lf 66528037642281) (lf 15973736558) (lf 66528037642281) (lf 66528037642281)) (node (lf 3244337) (lf 12617826342) (lf 3244337) (lf 3244337)))) (node (node (node (lf 2483200005) (lf 3391869) (lf 1071971073140834384) (lf 2483200005)) (node (lf 15772000427) (lf 11274616860) (lf 15772000427) (lf 15772000427)) (node (lf 102762089264516544363790356) (lf 139652204838996) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 1080995317913796814) (lf 846774595876175884) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 1155085) (lf 1080956277062393896) (lf 1155085) (lf 1155085)) (node (lf 450601) (lf 1080977167783411740) (lf 450601) (lf 450601)) (node (lf 614427) (lf 9150593972437638709312) (lf 614427) (lf 614427)) (node (lf 17114783987) (lf 9002812830075578630164) (lf 17114783987) (lf 17114783987))) (node (node (lf 10671562903) (lf 139651063988300) (lf 10671562903) (lf 10671562903)) (node (lf 12953567392) (lf 9150485867354883948574) (lf 12953567392) (lf 12953567392)) (node (lf 1990887) (lf 1098994316951322636) (lf 1990887) (lf 1990887)) (node (lf 3326211) (lf 15570567272) (lf 3326211) (lf 3326211))) (node (node (lf 303139) (lf 10201169944) (lf 303139) (lf 303139)) (node (lf 15772246155) (lf 9372026945722454507560) (lf 15772246155) (lf 15772246155)) (node (lf 136904835899561) (lf 10738532360) (lf 136904835899561) (lf 136904835899561)) (node (lf 3424585) (lf 882808892466692138) (lf 3424585) (lf 3424585)))) (node (node (node (lf 2617319431) (lf 878296495538143256) (lf 130855037943876) (lf 2617319431)) (node (lf 130303739125925) (lf 954857684640038940) (lf 130303739125925) (lf 130303739125925)) (node (lf 729111) (lf 9150449851752004452406) (lf 729111) (lf 729111)) (node (lf 13577312605488510992432) (lf 9003074034455920082956) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 1216014781350232070) (lf 16107724912) (lf 1216014781350232070) (lf 1216014781350232070)) (node (lf 8120705049) (lf 6715371534432717832222) (lf 8120705049) (lf 8120705049)) (node (lf 9224371956932425629850) (lf 9298113886230101524552) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 136905574121688) (lf 127553281785876) (lf 136905574121688) (lf 136905574121688))) (node (node (lf 119307817394325) (lf 1144046259834699888) (lf 119307817394325) (lf 119307817394325)) (node (lf 117111478853765) (lf 9298113863140357341214) (lf 117111478853765) (lf 117111478853765)) (node (lf 7852564549) (lf 122606552743972) (lf 7852564549) (lf 7852564549)) (node (lf 3326223) (lf 9002776810074652622884) (lf 3326223) (lf 3326223))) (node (node (lf 10846928731713944436742) (lf 864774696439644184) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 61028197523471) (lf 8264961094718503436332) (lf 61028197523471) (lf 61028197523471)) (node (lf 7449960491) (lf 882808890184990728) (lf 7449960491) (lf 7449960491)) (node (lf 3342673) (lf 1071954575231434800) (lf 3342673) (lf 3342673)))) (node (node (node (lf 9740061028098481635332) (lf 107214597963804) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 1369129474381414440) (lf 900819985864507420) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 2023623) (lf 9371900852629469298742) (lf 2023623) (lf 2023623)) (node (lf 16846348531) (lf 87970862727188) (lf 16846348531) (lf 16846348531))) (node (node (lf 14027071625) (lf 954870335600754742) (lf 14027071625) (lf 14027071625)) (node (lf 1126004373065121946) (lf 100066161770526) (lf 1126004373065121946) (lf 1126004373065121946)) (node (lf 794719) (lf 1135039055815114828) (lf 794719) (lf 794719)) (node (lf 1711436586065690716) (lf 93469226172458) (lf 1711436586065690716) (lf 1711436586065690716))) (node (node (lf 1269899) (lf 1134990677302804504) (lf 1269899) (lf 1269899)) (node (lf 1646665) (lf 138549740404776) (lf 1646665) (lf 1646665)) (node (lf 7449927751) (lf 1826864) (lf 7449927751) (lf 7449927751)) (node (lf 3195173) (lf 104464611000356) (lf 3195173) (lf 3195173))) (node (node (lf 3288670247) (lf 1134990677303197720) (lf 3288670247) (lf 3288670247)) (node (lf 44535523156041) (lf 131953610063926) (lf 44535523156041) (lf 44535523156041)) (node (lf 110016382146554406048989228) (lf 6567707499954620760076) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (node (lf 3440993) (lf 1062977062656868400) (lf 3440993) (lf 3440993))))) (node (node (node (node (lf 1335435) (lf 3408241) (lf 127555295051826) (lf 1335435)) (node (lf 92919873962120) (lf 10603446300) (lf 92919873962120) (lf 92919873962120)) (node (lf 16174948553) (lf 15033172044) (lf 16174948553) (lf 16174948553)) (node (lf 69826438324303) (lf 91268860657676) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 2885787659) (lf 1116999920575774750) (lf 2885787659) (lf 2885787659)) (node (lf 4228309043) (lf 1080973869248479260) (lf 4228309043) (lf 4228309043)) (node (lf 16711950553) (lf 7822347334334842257472) (lf 16711950553) (lf 16711950553)) (node (lf 1135041812513980628) (lf 8707628896098669903892) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 117108257235077) (lf 954873083104755784) (lf 117108257235077) (lf 117108257235077)) (node (lf 17114325175) (lf 864777994974527518) (lf 17114325175) (lf 17114325175)) (node (lf 1013431976446263456) (lf 9372081019704308629600) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 14093884494345342271550) (lf 1062953976402378814) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 8191210140077751713934) (lf 9150341748868272947224) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 128107668906121) (lf 8855337967672552390696) (lf 128107668906121) (lf 128107668906121)) (node (lf 108807456308923179341512744) (lf 846753704886501384) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3408193) (lf 129753513033766) (lf 3408193) (lf 3408193)))) (node (node (node (lf 10000343173) (lf 3539325) (lf 15839232108) (lf 10000343173)) (node (lf 26941055131685) (lf 927833887449874460) (lf 26941055131685) (lf 26941055131685)) (node (lf 134705007206597) (lf 139653010145376) (lf 134705007206597) (lf 134705007206597)) (node (lf 1974385) (lf 97865930522636) (lf 1974385) (lf 1974385))) (node (node (lf 9887797112474035109892) (lf 1008913530458210348) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 4362526745) (lf 1080980466318344220) (lf 4362526745) (lf 4362526745)) (node (lf 1810643) (lf 9372026958916594040896) (lf 1810643) (lf 1810643)) (node (lf 16577781943) (lf 12617678868) (lf 16577781943) (lf 16577781943))) (node (node (lf 12282159251) (lf 1080980466318344227) (lf 12282159251) (lf 12282159251)) (node (lf 581699) (lf 1080950779504328734) (lf 581699) (lf 581699)) (node (lf 1925315) (lf 14966439950) (lf 1925315) (lf 1925315)) (node (lf 3211529) (lf 15973220462) (lf 3211529) (lf 3211529))) (node (node (lf 1368227) (lf 131951596797976) (lf 1368227) (lf 1368227)) (node (lf 59928820162629) (lf 100067101294636) (lf 59928820162629) (lf 59928820162629)) (node (lf 132506789159081) (lf 8560027915313891016712) (lf 132506789159081) (lf 132506789159081)) (node (lf 3391821) (lf 1098981674580869162) (lf 3391821) (lf 3391821)))) (node (node (node (lf 10134560903) (lf 900827138058944536) (lf 127557308317776) (lf 10134560903)) (node (lf 103915460010125) (lf 12214255644) (lf 103915460010125) (lf 103915460010125)) (node (lf 974871) (lf 7822320307239519846454) (lf 974871) (lf 974871)) (node (lf 132507192107217) (lf 8707529813608332689422) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 13892706439) (lf 16912769148) (lf 13892706439) (lf 13892706439)) (node (lf 12685041835) (lf 8264898036627138740254) (lf 12685041835) (lf 12685041835)) (node (lf 8389402717) (lf 9371954905720602493000) (lf 8389402717) (lf 8389402717)) (node (lf 16980599027) (lf 130851816718356) (lf 16980599027) (lf 16980599027))) (node (node (lf 972865490711134356) (lf 756688302966538264) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 8412670170696942895236) (lf 9150666011339979096094) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16443580645) (lf 14161313828) (lf 16443580645) (lf 16443580645)) (node (lf 3375389) (lf 936838887815643172) (lf 3375389) (lf 3375389))) (node (node (lf 100616656707719) (lf 8855301930079440338968) (lf 100616656707719) (lf 100616656707719)) (node (lf 100949364644900102929432590) (lf 7822347323339725979692) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 15906726059) (lf 8707718961494147710984) (lf 15906726059) (lf 15906726059)) (node (lf 3473749) (lf 114361826410544) (lf 3473749) (lf 3473749)))) (node (node (node (lf 9740205152083657170948) (lf 109964249595932) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 1369155863667154984) (lf 1008906378532012060) (lf 1369155863667154984) (lf 1369155863667154984)) (node (lf 1777753) (lf 9298276005921082507318) (lf 1777753) (lf 1777753)) (node (lf 68727597867123) (lf 1044923084413141012) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 114359947870348) (lf 1135007172595253302) (lf 114359947870348) (lf 114359947870348)) (node (lf 16980123837) (lf 113260301500446) (lf 16980123837) (lf 16980123837)) (node (lf 1843423) (lf 1144052852273938508) (lf 1843423) (lf 1843423)) (node (lf 139105067245757) (lf 1062942981286101034) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 1279072873654468620) (lf 86871619387416) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 57729796874249) (lf 819747496258879528) (lf 57729796874249) (lf 57729796874249)) (node (lf 16040927463) (lf 116011631607876) (lf 16040927463) (lf 16040927463)) (node (lf 3162407) (lf 127554355527716) (lf 3162407) (lf 3162407))) (node (node (lf 7046766631) (lf 8855364980474223640600) (lf 7046766631) (lf 7046766631)) (node (lf 62127843434569) (lf 109964048269376) (lf 62127843434569) (lf 62127843434569)) (node (lf 139104396091627) (lf 81373255860236) (lf 139104396091627) (lf 139104396091627)) (node (lf 3539297) (lf 15838576688) (lf 3539297) (lf 3539297)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3178857) (lf 104465550524466) (lf 77978150488493595035746308)) (node (lf 2751766537) (lf 9371900836136794882072) (lf 2751766537) (lf 2751766537)) (node (lf 62128917192777) (lf 131954281152576) (lf 62128917192777) (lf 62128917192777)) (node (lf 139104396091565) (lf 882793497290637324) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 10268778629) (lf 116561319460892) (lf 10268778629) (lf 10268778629)) (node (lf 417829) (lf 105558217064476) (lf 417829) (lf 417829)) (node (lf 6510288969) (lf 8855337980866691924032) (lf 6510288969) (lf 6510288969)) (node (lf 139104933028083) (lf 6272631656766815633428) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 10403094675) (lf 105564055633984) (lf 10403094675) (lf 10403094675)) (node (lf 35738356211743) (lf 138549069316126) (lf 35738356211743) (lf 35738356211743)) (node (lf 12986944728738600517712) (lf 9150593983432754987092) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 139104127525053) (lf 129753110380592) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 10551960982613777399830) (lf 7600770210677578252312) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 99135754527527676485861384) (lf 9297978760649094119464) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 16040911047) (lf 1540191) (lf 16040911047) (lf 16040911047)) (node (lf 3162411) (lf 93469628776486) (lf 3162411) (lf 3162411)))) (node (node (node (lf 872488965) (lf 3375481) (lf 134152364916786) (lf 872488965)) (node (lf 1400875) (lf 927828389891653660) (lf 1400875) (lf 1400875)) (node (lf 1745107) (lf 116562057658446) (lf 1745107) (lf 1745107)) (node (lf 140203907735783) (lf 9002776796880513089548) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 13624254603) (lf 864783498371137576) (lf 13624254603) (lf 13624254603)) (node (lf 855784546461073558) (lf 116553870311452) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 9150593986187708924056) (lf 9371873836529263165504) (lf 9150593986187708924056) (lf 9150593986187708924056)) (node (lf 8523800691) (lf 1044916484390125588) (lf 8523800691) (lf 8523800691))) (node (node (lf 116558232961156) (lf 1144024269602144328) (lf 116558232961156) (lf 116558232961156)) (node (lf 4362592305) (lf 9150449838557864919070) (lf 4362592305) (lf 4362592305)) (node (lf 106994141370981130044981282) (lf 1004392885984198664) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 1148555359906676926) (lf 13154648132) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 15100813471) (lf 7822194189957278826520) (lf 15100813471) (lf 15100813471)) (node (lf 8560262142083443769480) (lf 8855364989270316662824) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 132506789404841) (lf 9002677715489687502856) (lf 132506789404841) (lf 132506789404841)) (node (lf 3195205) (lf 1098971775351783466) (lf 3195205) (lf 3195205)))) (node (node (node (lf 13221601413) (lf 3473791) (lf 129755123646526) (lf 13221601413)) (node (lf 59926403964941) (lf 1134999473395925020) (lf 59926403964941) (lf 59926403964941)) (node (lf 8117540287063797563540) (lf 139654889193596) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 62129856913457) (lf 1098981672567603212) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 11610988683) (lf 13423370312) (lf 11610988683) (lf 11610988683)) (node (lf 532505) (lf 1117024657037197340) (lf 532505) (lf 532505)) (node (lf 2056415) (lf 1117002666804346952) (lf 2056415) (lf 2056415)) (node (lf 136905775554793) (lf 107762072190996) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1253401) (lf 1080987063388209187) (lf 1253401) (lf 1253401)) (node (lf 1613893) (lf 8265069173412979130398) (lf 1613893) (lf 1613893)) (node (lf 1876069) (lf 122606553661476) (lf 1876069) (lf 1876069)) (node (lf 3195149) (lf 8560036937906308562980) (lf 3195149) (lf 3195149))) (node (node (lf 95119098552453) (lf 819738700165857304) (lf 95119098552453) (lf 95119098552453)) (node (lf 100344237589254090412032012) (lf 116559775957036) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 9150634525732254580904) (lf 846770197561163784) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3359055) (lf 127554758180906) (lf 3359055) (lf 3359055)))) (node (node (node (lf 13355835527) (lf 1080971123154092056) (lf 8781713156148537688168) (lf 13355835527)) (node (lf 1062952877763674276) (lf 14227767324) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 2023641) (lf 1135007169977614390) (lf 2023641) (lf 2023641)) (node (lf 132507124990160) (lf 9529851918) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 14026924173) (lf 878307492667850806) (lf 14026924173) (lf 14026924173)) (node (lf 12819259563) (lf 6715389548831227346974) (lf 12819259563) (lf 12819259563)) (node (lf 8389369933) (lf 1008919572671742028) (lf 8389369933) (lf 8389369933)) (node (lf 2089211) (lf 882795697656070180) (lf 2089211) (lf 2089211))) (node (node (lf 2080612379) (lf 900803493189877784) (lf 2080612379) (lf 2080612379)) (node (lf 13893181639) (lf 9372080983420424912926) (lf 13893181639) (lf 13893181639)) (node (lf 15906676901) (lf 14161362986) (lf 15906676901) (lf 15906676901)) (node (lf 3522845) (lf 8707664933691781955620) (lf 3522845) (lf 3522845))) (node (node (lf 8486322021408760414342) (lf 8265042148516679974936) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 131405532684431) (lf 8855446056262632734764) (lf 131405532684431) (lf 131405532684431)) (node (lf 9224444023324234301610) (lf 127552476479496) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3473751) (lf 936856480001851440) (lf 3473751) (lf 3473751))))) (node (node (node (node (lf 1335429) (lf 3342697) (lf 107764085456946) (lf 1335429)) (node (lf 7046832169) (lf 9150666008041444212760) (lf 7046832169) (lf 7046832169)) (node (lf 132505178595529) (lf 116561655005256) (lf 132505178595529) (lf 132505178595529)) (node (lf 1080994218402152620) (lf 738667307924226060) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 11342651529) (lf 139651063988252) (lf 11342651529) (lf 11342651529)) (node (lf 7852154917) (lf 1080969471201902620) (lf 7852154917) (lf 7852154917)) (node (lf 5973286937) (lf 927847081589702720) (lf 5973286937) (lf 5973286937)) (node (lf 139104933028053) (lf 7674584206371291693076) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 1220629) (lf 1008913531800387648) (lf 1220629) (lf 1220629)) (node (lf 12953575607) (lf 819741998700740638) (lf 12953575607) (lf 12953575607)) (node (lf 1585320401457315920) (lf 9298239993616737894484) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 1139548160517701820) (lf 103366039699506) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 105014166282391) (lf 9150296712871999160344) (lf 105014166282391) (lf 105014166282391)) (node (lf 128106595147913) (lf 7822284270745919422504) (lf 128106595147913) (lf 128106595147913)) (node (lf 9076870068535266164902) (lf 14966980688) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3326251) (lf 11140464678) (lf 3326251) (lf 3326251)))) (node (node (node (lf 1409392645) (lf 3187075) (lf 1044942878306795588) (lf 1409392645)) (node (lf 10994736873683535806474) (lf 1116979577059786780) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 1744981) (lf 131955623329876) (lf 1744981) (lf 1744981)) (node (lf 140203773452495) (lf 882782497342357516) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 11476885643) (lf 1008898681950502947) (lf 11476885643) (lf 11476885643)) (node (lf 1107989974220062870) (lf 138546787221532) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 680011) (lf 9298113881832055013440) (lf 680011) (lf 680011)) (node (lf 17114800375) (lf 9932505108) (lf 17114800375) (lf 17114800375))) (node (node (lf 3691192343) (lf 123158389325900) (lf 3691192343) (lf 3691192343)) (node (lf 12953567420) (lf 7822320294045380313118) (lf 12953567420) (lf 12953567420)) (node (lf 1876163) (lf 14966390792) (lf 1876163) (lf 1876163)) (node (lf 3227907) (lf 1062977066146562152) (lf 3227907) (lf 3227907))) (node (node (lf 123708011454617) (lf 100065759117336) (lf 123708011454617) (lf 123708011454617)) (node (lf 99740291179273090748661770) (lf 9298167911833444024360) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 136905372803301) (lf 87970057420808) (lf 136905372803301) (lf 136905372803301)) (node (lf 3342663) (lf 8707664936990316838954) (lf 3342663) (lf 3342663)))) (node (node (node (lf 7231862348606289805445) (lf 1597475) (lf 127556503011396) (lf 7231862348606289805445)) (node (lf 59926403915789) (lf 900814488306286620) (lf 59926403915789) (lf 59926403915789)) (node (lf 729171) (lf 7822284278442500816950) (lf 729171) (lf 729171)) (node (lf 62129722499121) (lf 107761535320076) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 43432789794827) (lf 14228676692) (lf 43432789794827) (lf 43432789794827)) (node (lf 991257) (lf 1144050653250650140) (lf 991257) (lf 991257)) (node (lf 2056395) (lf 8265096218100487585864) (lf 2056395) (lf 2056395)) (node (lf 136905708437720) (lf 114359142055956) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 88520954929301) (lf 1135030264486920288) (lf 88520954929301) (lf 88520954929301)) (node (lf 97926681115941660810297348) (lf 8265096195010743402526) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7852630117) (lf 134151156957267) (lf 7852630117) (lf 7852630117)) (node (lf 3162383) (lf 846770199440212004) (lf 3162383) (lf 3162383))) (node (node (lf 8412490009117514285188) (lf 9297978751853001097240) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 61028331806795) (lf 138550008840236) (lf 61028331806795) (lf 61028331806795)) (node (lf 7449976939) (lf 9127198728) (lf 7449976939) (lf 7449976939)) (node (lf 3490127) (lf 936846584397054000) (lf 3490127) (lf 3490127)))) (node (node (node (lf 1122313) (lf 107213926793244) (lf 130857722298476) (lf 1122313)) (node (lf 35737416605737) (lf 16912449564) (lf 35737416605737) (lf 35737416605737)) (node (lf 1827015) (lf 8265096208204882935862) (lf 1827015) (lf 1827015)) (node (lf 16577896691) (lf 738678309751390228) (lf 16577896691) (lf 16577896691))) (node (node (lf 10805682313) (lf 107214598144054) (lf 10805682313) (lf 10805682313)) (node (lf 855787295240175770) (lf 8855211861385427648542) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 16980386013) (lf 1135030259721961548) (lf 16980386013) (lf 16980386013)) (node (lf 14020088513050675347548) (lf 11007164452) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 10671579275) (lf 1008889885857382424) (lf 10671579275) (lf 10671579275)) (node (lf 13893165191) (lf 113260972589096) (lf 13893165191) (lf 13893165191)) (node (lf 1892455) (lf 127558314950704) (lf 1892455) (lf 1892455)) (node (lf 3490079) (lf 1062952877159186468) (lf 3490079) (lf 3490079))) (node (node (lf 2751782949) (lf 1008889885857775640) (lf 2751782949) (lf 2751782949)) (node (lf 8781650092566125265038) (lf 113261912113206) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 62129722466349) (lf 6051198665889813790732) (lf 62129722466349) (lf 62129722466349)) (node (lf 3318163) (lf 1071971067906097200) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1335431) (lf 3342701) (lf 8707908135768241799218) (lf 1335431)) (node (lf 128104447402149) (lf 9372062965723380514840) (lf 128104447402149) (lf 128104447402149)) (node (lf 16174948559) (lf 139651399532616) (lf 16174948559) (lf 16174948559)) (node (lf 1957999) (lf 8707601870102859120652) (lf 1957999) (lf 1957999))) (node (node (lf 7379454317793297612932) (lf 927831144039825438) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 958485) (lf 109956263641116) (lf 958485) (lf 958485)) (node (lf 16711885013) (lf 1116998268757835840) (lf 16711885013) (lf 16711885013)) (node (lf 1135043461982863588) (lf 765693303735009300) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 1946329093) (lf 1144021520621748288) (lf 1946329093) (lf 1946329093)) (node (lf 140200686117047) (lf 9297978755151535980574) (lf 140200686117047) (lf 140200686117047)) (node (lf 8302034753247350751392) (lf 9298240000213807661152) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 14093884496544902529118) (lf 129754989854828) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 8191210140627843104918) (lf 6715371531134182948888) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 128106595131529) (lf 9298023796645367906344) (lf 128106595131529) (lf 128106595131529)) (node (lf 62129453998121) (lf 16375513171) (lf 62129453998121) (lf 62129453998121)) (node (lf 3309873) (lf 107763280150566) (lf 3309873) (lf 3309873)))) (node (node (node (lf 4630683653) (lf 3416479) (lf 1098992670905106512) (lf 4630683653)) (node (lf 15771984011) (lf 819747494782369820) (lf 15771984011) (lf 15771984011)) (node (lf 102762974726248130400632852) (lf 131956428636256) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1144046262788374734) (lf 8560090967907697573900) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 42334217674757) (lf 1080971124227833896) (lf 42334217674757) (lf 42334217674757)) (node (lf 450585) (lf 1117005965339246620) (lf 450585) (lf 450585)) (node (lf 1007643) (lf 9298167925027583557696) (lf 1007643) (lf 1007643)) (node (lf 16577880247) (lf 97866467393556) (lf 16577880247) (lf 16577880247))) (node (node (lf 10268893319) (lf 1008922871206674467) (lf 10268893319) (lf 10268893319)) (node (lf 12953551008) (lf 9298059819944828796958) (lf 12953551008) (lf 12953551008)) (node (lf 1892547) (lf 1099000914021089292) (lf 1892547) (lf 1892547)) (node (lf 3350935) (lf 1071986464424575084) (lf 3350935) (lf 3350935))) (node (node (lf 319523) (lf 113259898847256) (lf 319523) (lf 319523)) (node (lf 1053955576127045770) (lf 9298275998224501112872) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 128108474212521) (lf 6125057697579801018376) (lf 128108474212521) (lf 128108474212521)) (node (lf 3457353) (lf 936852087995236394) (lf 3457353) (lf 3457353)))) (node (node (node (lf 2617368583) (lf 13087473688) (lf 134153572876356) (lf 2617368583)) (node (lf 103915460059277) (lf 1080958476085461020) (lf 103915460059277) (lf 103915460059277)) (node (lf 974931) (lf 9298023804341949300790) (lf 974931) (lf 974931)) (node (lf 13577312605488510795824) (lf 129751768203276) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 10671480971) (lf 16643981347) (lf 10671480971) (lf 10671480971)) (node (lf 12819341491) (lf 7084306415907579953182) (lf 12819341491) (lf 12819341491)) (node (lf 1810525) (lf 9371900862525073948744) (lf 1810525) (lf 1810525)) (node (lf 2056315) (lf 8781713109969049321492) (lf 2056315) (lf 2056315))) (node (node (lf 119307280490633) (lf 1135043458626453624) (lf 119307280490633) (lf 119307280490633)) (node (lf 1026937276696404162) (lf 9150593953745941037086) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 7852564517) (lf 116011094540324) (lf 7852564517) (lf 7852564517)) (node (lf 3391763) (lf 93469494558756) (lf 3391763) (lf 3391763))) (node (node (lf 10847144912192706764834) (lf 7600923333064909127704) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 100949364644900102929465414) (lf 9150485875051465343020) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16040960235) (lf 936852085713534984) (lf 16040960235) (lf 16040960235)) (node (lf 3375445) (lf 1098976173398310960) (lf 3375445) (lf 3375445)))) (node (node (node (lf 9740205152082650513412) (lf 105564055535644) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 11216124835161333661736) (lf 100060658843676) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 1630359) (lf 9150593966940080570422) (lf 1630359) (lf 1630359)) (node (lf 16577880243) (lf 801728704534691860) (lf 16577880243) (lf 16577880243))) (node (node (lf 87970460827784) (lf 1008906383028650038) (lf 87970460827784) (lf 87970460827784)) (node (lf 1126003272882405530) (lf 105563719991326) (lf 1126003272882405530) (lf 1126003272882405530)) (node (lf 778319) (lf 1144046255204073548) (lf 778319) (lf 778319)) (node (lf 14020088513050675347548) (lf 103365502828586) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 1279038238836817932) (lf 1143997876691763224) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 57729796874309) (lf 139649252048936) (lf 57729796874309) (lf 57729796874309)) (node (lf 7449927719) (lf 1062965522482430002) (lf 7449927719) (lf 7449927719)) (node (lf 3227941) (lf 107763145932836) (lf 3227941) (lf 3227941))) (node (node (lf 26940786663433) (lf 1143997876692156440) (lf 26940786663433) (lf 26940786663433)) (node (lf 53331750412365) (lf 136351656640566) (lf 53331750412365) (lf 53331750412365)) (node (lf 110016824881924623630434348) (lf 846758103201513484) (lf 110016824881924623630434348) (lf 110016824881924623630434348)) (node (lf 3473761) (lf 1071984262045827120) (lf 3473761) (lf 3473761))))) (node (node (node (node (lf 1597579) (lf 3457393) (lf 8781713126461723738162) (lf 1597579)) (node (lf 127554691580068) (lf 819741997224149020) (lf 127554691580068) (lf 127554691580068)) (node (lf 16175079633) (lf 16107044940) (lf 16175079633) (lf 16175079633)) (node (lf 69826438291535) (lf 765688905688498188) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 2885804043) (lf 1144021518340046878) (lf 2885804043) (lf 2885804043)) (node (lf 3691405351) (lf 1117002666804314140) (lf 3691405351) (lf 3691405351)) (node (lf 15101272217) (lf 8265069192104676802624) (lf 15101272217) (lf 15101272217)) (node (lf 1135043461982748884) (lf 9002776801278559600660) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 83572884127876) (lf 954873085252239432) (lf 83572884127876) (lf 83572884127876)) (node (lf 17114325151) (lf 7600923336363444011038) (lf 17114325151) (lf 17114325151)) (node (lf 843877) (lf 9298276037806919712880) (lf 843877) (lf 843877)) (node (lf 115457101795695841518534718) (lf 12751994942) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 10805829785) (lf 9297915701458217795608) (lf 10805829785) (lf 10805829785)) (node (lf 8560262142083443769540) (lf 1008898681950797864) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 108807751488355205487591464) (lf 76974940848136) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3506497) (lf 130853024677926) (lf 3506497) (lf 3506497)))) (node (node (node (lf 11074084997) (lf 3359103) (lf 15973449838) (lf 11074084997)) (node (lf 26941055131661) (lf 954855485616750620) (lf 26941055131661) (lf 26941055131661)) (node (lf 121510330671253) (lf 138554572243056) (lf 121510330671253) (lf 121510330671253)) (node (lf 62129856946281) (lf 882808890453426188) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 9887797121270128132100) (lf 12215148598) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 8120705079) (lf 1117009263874179100) (lf 8120705079) (lf 8120705079)) (node (lf 1810635) (lf 9298276011418640646208) (lf 1810635) (lf 1810635)) (node (lf 9372063017957968363702) (lf 104463537258516) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 10671546503) (lf 1080980466318344259) (lf 10671546503) (lf 10671546503)) (node (lf 614467) (lf 1116979577060163614) (lf 614467) (lf 614467)) (node (lf 1925283) (lf 1062965520469164052) (lf 1925283) (lf 1925283)) (node (lf 3227913) (lf 16375873652) (lf 3227913) (lf 3227913))) (node (node (lf 1400995) (lf 136349643374616) (lf 1400995) (lf 1400995)) (node (lf 44535388872717) (lf 105564659515436) (lf 44535388872717) (lf 44535388872717)) (node (lf 136904835670185) (lf 90169080578056) (lf 136904835670185) (lf 136904835670185)) (node (lf 3440973) (lf 12617859114) (lf 3440973) (lf 3440973)))) (node (node (node (lf 11208302727) (lf 107212584878104) (lf 8781713142954398154832) (lf 11208302727)) (node (lf 130304812884133) (lf 12885426204) (lf 130304812884133) (lf 130304812884133)) (node (lf 103367511432038938879508502) (lf 8265042165009354391606) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 132507192074449) (lf 765699907113009166) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 13892837519) (lf 16913031292) (lf 13892837519) (lf 13892837519)) (node (lf 12685041819) (lf 8855193846986918133790) (lf 12685041819) (lf 12685041819)) (node (lf 6510321693) (lf 9150666034429723279432) (lf 6510321693) (lf 6510321693)) (node (lf 16980599019) (lf 134150351650836) (lf 16980599019) (lf 16980599019))) (node (node (lf 972861642219094152) (lf 774702701744455704) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1026937276495052932) (lf 9298239963929923944478) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 15638241477) (lf 14966620196) (lf 15638241477) (lf 15638241477)) (node (lf 3391773) (lf 1044925280483147812) (lf 3391773) (lf 3391773))) (node (node (lf 127005875314855) (lf 9150449835259330035736) (lf 127005875314855) (lf 127005875314855)) (node (lf 131405666967755) (lf 8265096202707324796972) (lf 131405666967755) (lf 131405666967755)) (node (lf 16846282987) (lf 104462731952136) (lf 16846282987) (lf 16846282987)) (node (lf 3490133) (lf 127555966140464) (lf 3490133) (lf 3490133)))) (node (node (node (lf 10268778631) (lf 10939367452) (lf 10268778631) (lf 10268778631)) (node (lf 11216124835161333661736) (lf 1116992771199516700) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 6510288981) (lf 9372080996614564446262) (lf 6510288981) (lf 6510288981)) (node (lf 68727597867093) (lf 1062937482922655764) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 114359947870344) (lf 1135014320695902262) (lf 114359947870344) (lf 114359947870344)) (node (lf 16980091053) (lf 116558836432926) (lf 16980091053) (lf 16980091053)) (node (lf 1827023) (lf 8855392031758801862734) (lf 1827023) (lf 1827023)) (node (lf 139105067180221) (lf 1098971778305130538) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 10478164980977407000588) (lf 6715326495137909162008) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 99135754527527676485877828) (lf 7600878305864728363048) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16577798375) (lf 116012436914256) (lf 16577798375) (lf 16577798375)) (node (lf 3211559) (lf 129753378816036) (lf 3211559) (lf 3211559))) (node (node (lf 57727112241161) (lf 8265096191712208519192) (lf 57727112241161) (lf 57727112241161)) (node (lf 62128917192783) (lf 12885524544) (lf 62128917192783) (lf 62128917192783)) (node (lf 132507057873069) (lf 738678309214519308) (lf 132507057873069) (lf 132507057873069)) (node (lf 3162467) (lf 15972810800) (lf 3162467) (lf 3162467)))))))
set_option maxRecDepth 524288 in
private def p34570 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1e7c42087fb0ed21fe40c384ad0a1548062808319032e134c39251dba3b61da28ffc3e10c6947f637286e30a8947ee021811f23f3006c06551d588561b8c33c476f8ede475419451f78a021b9c18f872aa3eb037c1f551f3884e11228f8c4dd09ea1e6c3f888330652143432786f4a3df109c22251ed8ff61fe28afc5d70cb6457a8f5c167025a45e40c351e989de1c328c6c5af231944962be855b2249479e22a850aa3cb40141438f72a3c31abc28086870d1a1b6c8f051e38226464e2119192a3c31c8c8efc6230c4e15128eec4a502b9476627c91d8a3b721043f8519d89f246728ecc50b0fe221048cec769107e46728ebc4a5231546ee27c91baa33f13ac8cf51bf89fa46fa0b7c16f01ae06528eac7fb0f3d472e26c91caa3a712842dc86d2a3a31fc48e7c841107d473627c86ab06121c628e5c1152349472608c91a6a38f13e4355830d0e31471618d81412109467e185919ea35746ac3b251c38b7219a28e0c48b0a1546fe24b84ed0a3146f618584fb237713748be91a3106a114c41b87f30a1546e63558309234546de27e9194a36b0d9c1d351b3a13e1bca8d8c837106946be41c87db086d46b63ef91ab8ff620ec3794387870e46a63ec87b3906e1eca3edc82d0fb5469e27291a5884611fc21b90ab20fd468e27c86d922fa1c648d0c835106e210a3acc7d9106e1d628cfc4f90db245f441a88370ed6210c8cec18708ba1c628cdc6e70d5e466628083130e49465e3ec88370ed5465624e9180a32710dc3b0c7db105a1d840bd51918afa1c8a8c7c6f30a16427e84f8834a31b1abc28085a30a8a1b943118722a31704e40ae5189884e1a442ef8544a30f1a1c3468544a30b1fec3b75183a14205ea3afc8370ebd46062778518a2ff04e435d82aaa2fb1b64379517b82ce42248bcc17b22ef1da48bac8410eb945ce09a9084a2e30ed426a461589fa18528b7c4970d9d071601c81c48efb029486b473b80ee1df4417873a8b1b16342c5847aa2db178c319516b8dce45a635d8724a24706f42c69122a2cf010c06551658ad2110c34f51638ab6170a8b0c55d0b85457e2ad860ea223098c888515d84ea440c3ba511d8b0644728adc7030ac6184a8acc5890c65455e250847aa1c316242f190e103d1455623c815ea2a71754116451388ca119c28951518afa18ca116c09f0459453e2768448a29b1acc8a5c4a10b7e1b428a4c0ab0471451e19d83c306a1444602180cb22220c0a8a2d07b0195450e3c387728f571fbc3d55141a2021dca89fc369074d44f63818302a277042489cc043023d44de2bf8544a26b0dac0125133867610c41a751318eea440c13b512f813602ea896c63d0c1544ae24a847aa25315742e251278096110c09351258cb61712891c06b03cd178602585e08dab1e4432682768d9b1b3423386d4a2431e54405c8251015447e0ba81730049447603281e88e8f20c43a3511b8f161cc4868472d8e5a001a88cc77d105e445e3c88274a22b159c30651138ae2191c2cd51118e0e1bfc83d5077a1ee09f2389c1bb20ed1c2e38584c10e250d7e1a0835ea21f01ac23d510d8afa17122f9c5f304ee442e8818812a21306ec022825d039543562e981b921a9441e03281e4a20b09ec3a3910390621e4a40bc015024d1cde39b8816a20320bc3be50d5813a0f0c86a822e902306ec026856d03a117e62a7833b00660f0c1a886850bf11e0640885f48e631cc43c048058a4e1cdc40250ff8ba608aa87ec60b21f717642ed84d4a1f309dc87bc77d105e1e4287ac143055d43ce0dd856b0ce6074c0068284a1e319cc34b50ef8efe43b64188788a1d7177411c50e98f0e1d12873c341009a15b41ad50e5868201342b6835c8f0f20bc3c350e38bba183a870c0130471437e23482aea1bb17e40618815902a1d2e3f7874aa1b71d243d4c8250f5143660dd804d0ada073a3bbc8250eed1e963a287a5018604641a850d78bc608e286ac5f521a71e1c41788108c2b13b424985168c2318442958614a1a306e402b81d8a19f21043b450cd8abe1702865c5650e114326339869aa18f100c2c99058a18b01542b981d8a187088c10e85610b81430605884d4a17f02b426a50bd8b12175c31d451389fa144c39184cf07d11ede41087b68b9713f424d841b0a2d17262e585290b9142ee0fc81ed1b7942e627e849d0a31426e27f909a872b0e541c4847aa16f178c31a50b585ee42ce37586e90a8942c6846819d075305bc01243a3875211941d145e18682110c2b4835e8bbf17842ef84d4a15f128c0af50ad89460582855c7f30b4320dc3ec459f8b42147c2cf50a982de02ca853c4e5086a05e4852c7db105a1d82851c4df02f21424850c75f213f20dc3f947cf875a0f1a39cc7390f9d427624d84fd081a426425f851488b3117422c8718a1370d9c1f7509986ce13f420683eaa12f1b9c39350958dc21c4231ccdc103fa373231bc6390a6618da849c4a502c1424638c908f8ede1fec42441638bca13520acc16308d20562178c7a710621f4a177c2f109a60bba846c13b02da0672845c55d0b81422627d81672101421e30086090a8942160b88196a10711d4233809507494206183907ca0ff13d423f84d90a1527364e682c7056e31524e6c9df0566273283ec131030d41ee05180a709a941e629f852b20ef01240e9507582120a12839c1b50389) (ReplayFast.packedGroup 6 0x6e4114422f837208ba115c1b9045508c60dc8230869b0cec1a6434f86760d3a1a8c33b06a10f6627b83d8886f108c21b4433884610ca21cc4230871143627a850c8e3313e438c418589f606120c5c4fb03151c6e27c871a8e2f13e438b471f89f21c7a1eec4f707b90f5e27b83d687b713dc1ed47658ff61d92397c8250e5d1cfe412873e8fc720c43f147a790621e9a3bac8310ee91fae41888128f8320843e04757905a1d5a3dec82d10551ebe41b87ae820720dc08147b9906e1ef23ccc8410f710d963cc83648fd31e6440747d58f321f523d6c7990f591d4e3f787528e831fbc3a04527905e149a1d7c82f075d1cb6417872c8fcf20bc40c474f905e1d3a293c7ff0a4d1f9640185268fc7200429344b98fda12e23dcc7e909711ebe3f584b888bf1f9c22f47578fca117a39ac7e308bd0ebe3dc83ae86cb1ebc1b241038eae040a003c735000d1cbe397800683b715cc0db81da8a0f13d428352c98262061e27d81868a1313d428452c7826a065a38ec4f90e39420627d9080a32314048c851f5894a47d2947c4a3251d4b160d89222a2e7140c8b951818a02460288ec1bd2239454e0dc9152a29306fc8a45107837a441a3bec1bf0ef943262b590c8a587162485b50978a02425a0e9c1bb03a507460dd81d086af0d041ab435d86820d7233cc42b0cf10436216810c839b06ec0e641cf8376073a0e5c1bb0395079e0de81e683d306f40f4451b89fa146a28cc4fd0a31145e27e85168a2b13f428a41e5837a07920f1c1bd03c507860de81e0889b109c2264447884e111a225c42708950ede1a283b686b30d041ac435b86820d6a1f5c4ff07d5147627e851c86e70d0c1b94239837e08e21f6c4ff07d90fa627f83e887df13fc1f743f189fe0fc2395c5010e551c8e28087228e4f1404393428583820a1283ac1c120e94b0609c90928337140c0cd41958a060652842c5032109065e28181968333140c0cc47258a021c92394c5010e51494e18d9252a57f1b6c92d52bd862e440a8eac6b523a94236281908ca57704cc0ad52158d9e1b3492e86ad24290676281819ca5730da423d52b786ce10441d352b58c2217ac79c52b389424ac62dc86caa3231ae48c852af8d261a2c8ef52ad89fe0d9c23d52ab82ba058408d923882df140c0b752a98636050415551af8d0a46ba94dc68525354a9e0b392068f8720ec3fd87c2a35f108c27591aea54b1f7c41d47b386c61f3c1c087b30f794a8e2b085c4a54304e40af51af8de604648d7529fa3520dfa3fcc4f50ff14a7606b80db00494a6e2759192a53304d4910450b89ea142a94bc1a323894a5627e81a322e54a4e27d812d030d4a161fd9284a41f06ec90752918dbe1b742a247b5905a1ed23d1c60325211116222837e8ecf1e8c3b352918bfa1512947c135033e02440ad528d89de48ba41fc84109f220fc38c528b89fa46028ecd1d908aa114c84851f58d661b4a8b4c50306ce10448fa43218a060c848b444458f8e1ec221ac42308690d4e22283530c1d4a2627e841f0a29465627e81ad23294a1e24f84fd09de06b428c528586c60e12941c1ad0b95470624b91c0a503490c5de527f894a1b3a93ec6d30b0211ea8c9c119232549ee35786cea4f304640bd4733800e1fbc399527789be059c906c4fb2419435e0df90d6a4eb156c2a24449884e13c42245273821e05ea83ec4fb061a41f2921c501248549c62518091020203fc05080cb008e010c1d0926f88ee056a3efc7fb0fbd1f1e42087c6a4db13bc935c4fd0346127c28c50eb837e43aa934c6af23c21b2c8ea918ca4cf12dc255817aa383109c8e052658846120c08c868309ca10da931c19f238949865df82c516d1207e410881ea4bf11a423c86cea4bb1ac42d186caa4b714043578724a3831a3c8e046399f1a084c31c52598a06067c8b95257822605ea848c4f92121495636c918ea4a7140c0a081710339463e340918ea4a311dc23a82aaa49f046c012524d8d161512912c4f509ba1b6491247d989c61f628b5c11909ca1a0c8c942a9861e13f48b542a7854e11e4154524b8eca1fec41d47d98db21a8c21184830cfe1f62848d091030d440e35d922a8f131e248818274a49304e424c815ca457140491552478982130c1795245884619fc21b51c58a064712921c31d22d5490627584910cfe478a91fc5930bd63cba91ec0912159488e27e92228fb310dc3ec87df106e1fec414884310761b1438b863f0ddd48ee2d08828a473021c03f8024a46f1a8c8d1518f89ea122426e918ea46b108c1a484328fc321043f0845ea4671ad435c8544a46312dc8e3444989321122917c4fd0832126c28a47a18f461e82916c8470f9b20843e6522b8db61c92903c4fb061a481a914c2fd0665489e24484df0a15489638c91d10a15488e20f851aa443140c18f90848a0f121c2038506a43f10ac26a521da0f6009290dc41707dd486635986cea42f1b648e352158b5e48442a2520585fa4812909c11102f548462fe86df0e11483e2b081cca2eb05ec8ba883ea3cf140c8f352078db2481c83e51e7862242128e0c4f108911fe626f91c08ed31e6c3cf88410ff61da43fc91e7030d453e213914ea41b470409687fd030e1dc63d187708eb720b43ad520b8bd641c2904c6b10d5a15128cec8412339481e84791c6906b20dc41a86f4a40b1b8438652038f36)) (q (ReplayFast.packedGroup 6 0x8f40e25411a08240141478f72a7cf4f9c284540f8ace09840e9540d81be0652a05c34908695026952917ca80f0c345f85405801608e237bc8390ded500e04f8228a803104c28d53ff84b643aa9dbc0a5276d4ff625684ab21214fee11a8544a7f31a0c3408a04a7ef0dec79353f5a1da1e4a9f9c367081e0e9a9c7c4df09124e3a9bec4df26f94fc609c90aca7df4f4c1cf53ed8e6e17d2869c5f521a608ba9f5c787045d4fa635991d2a7cf20fc3f84129a3b64f32091c129001a048a9f2c311065d4f8e25085b9073d4f8683f93df8fe6168493253db8b0607a2918c4e520fe1fcc3af937ca4570a0c34e497b977e06c44bd520389024bd28bcc187232e10da4bdcbc713462efc0d28a4b12f62f2408984e520fe1fcc3af85a124ca4df457849a78ab61c2a4bdd3db1496269c4bd4bdf85fa0cba4bdcbbf12f62bb617e8ae9861e0cba4bdc1a512f526b62ad86cc92f713944bd89a915da2f54089816722f241f48cd8be892f7139483f87f30fea16843ad89ad12f62b9c0898bdf058210dc0a68b690cf6480c574936b15d526b683f87f12306473c86789a5246248ac35789ac8a4f15c429353db978e268c4d38a4b27b62f229eec6d9235d4f6e5e787f90fe6168499c51158bba44528c1c11309ca059c8c187f8a7b342843fc53d7814a08e29ead31b0fe14f4e020835ea7a30d1426a53cf860a0cba9e6c4d90a114f2e31583e8a793476c83f53c7a11e1c729e2c57d23f94f0e392872924f61b4c37286e3278315f42ae8544a77f47f439153bda19e4b22915d231135a0c4c91553bb8bca02c411c53b9808a074a9dbc52b04710d962d685b70a89001e1b28006a76b0b0c52c53b38ac6175c2a253b1a1b60d329a1c5bf0da5480e03781492686480a9d7c5eb14a12f7e097812d034a2b9a4d3d3af134e122c5ef53af890a11fc4d453ad8f5a1dea9d5cfe908623aba9d4d1f323de1c2408e93a78aca0d6a9d2c593091a1a8c27c83ad06c6186c1eb87cb0f9a0e1442384b10e2d4e8e0b3907ca743059c0c3539f86e611ea9cec34920a54e6e08c8ebca17742ec1e4538b886648ee91d86c4a6431f2c4229320870b1ed43ab838502564e2a9ccc68502323aea9cbc55d21164e5629a8696a72715a41ab52af8db613c424c91f3255e4ddc3915391a6fa4e3e850850a8ce319c434b538d8c060d6a9bac4f10d1e4dd29c5c06f02c14e2609c8160a70f0d9c1f4538582de429a9c1c7f325cf1d7c8d892e6a70312cc1e4537f8f7a1ed4955537d82ce05ea9bdc083026e4d429bcc3ad0f310d660238358a6ef11e40ae5375894a48529b9c0470ad20d729b8c36324354dbe252936d8b761b4a9b5c4d908fe10041a492f0a6d3037401253678b761b3297bd2f7086d019603281e88f03149c3c053658d5e1b4a9b1d1db0a114d860478158a6bf1b6c9aec6af0e454d6e0478160a6b30a0c33c535788ca11dc0af53558d564baa9a9c5b50a894d46252815ea69f15b41af534d88f205829a5c7cd0fed4d2609a8160a68f0fdc90d53458b720e9c1d184750bc24aca9a1c34708694d062eb860ea67f1f34423871c870f0d24270838708694cf6023835aa45b0f5c9168716a67711e40cb47598eb210da99cc4e3022a1a1421b533783be1af42c7533587924cce3e08762a66316fc2da835aa65f0c7c995532d802a047a995c6e70e494ca633d86cea64f1b6438b5325874a4c8e23a86d2a6430f5c98fc4b30e2d4c7625b8718811b02341aa83a0a637433c8e79231a46241f2870c49321c14c6636c93178d461c5a98ac423074e0e8c1b083470e6a1684219531382e20672988c01b023d46a68d48432a61f02ac86b530d8d461c621f2c5df07ca0eda985c36707d54c2692e92910e194c1e1b183d88fc7166c3f18808a60b01041ac53038ac61832050c0a10195435624e851c8287050c86a5301893a145297fc4d90cfe41fc855d0ab08654bf637f84d4a5f7137c285816725f31fc48678184a56f024c25085bf256d4bde2d087f30a154bd61a48435078a1f043ee52f387be1352978c4350b424bbe3f98508a53f13841a4929f08691ce61eb86530e72208a976c13b00494bae36c8718a5d305c40ca52e7a4ce1bca901c4a10b7e480c1d252e58b221b42971c56906b51a7e1a48ec08d331a7c2968698a5c344c483952df875a0f6296ec509215610da96dc13b02194b662c481e8a5af177c31a47e58db61c9a399c7330fc94b5635d8724a5a7157c1ad52d18c7e0f5a3acc759029943d60ee90f4a59f029406552aba5561b12966c5eb0ca54b2e026856d03a54aae22d837ea44f1b6c391521b875a0f5a909c75f1041480e23a86d0a3d7012c1ad51e38c360f5a8d2c5bf0745464e2af83568e5f1cbc3a451898d661b428a3c03d0082111a030c06108f543fe087844aa1c313b428a50d5827a0092862c3f90bd60f141eb90bb8f8e1eea858c68923111e9619d87a4a14f12649554353884e0d4a851c4e52325210627a9202906f13ec8f5483189ca478a3b4c4f50ed120be28190b0905b108c853482b89ea428a412c4d92349208627592129033091c86a481389fe486a0e2c5590389203e275917c900713d4913422d836e08b2400c551228d1ffe0df90e08ff707dc85d47ef83fe43123f6c1b921fd062627d818883ab06dc0ea450f89ea143a0ecc1b703b1075e0db81d68453) (q (ReplayFast.packedGroup 6 0x81c6944d27841a0804693555581de057a6b7cd551a52082c6b7555396420d2458d4d618ee61e1c8a94d539aa635540f78d609aa707d41008d529033154440c41e78b06017c0f355518ba608baaa7c2111a4d30ae30d8c2aaa9b16240f153eb8baa4faaaa5c61b14c955262e785f4aa8f0c2c1868beaaa6b160ca9a5545aa8e08040f782072a89551ea8681eb1aaa07d41068d532a7a349aaa2c1eb2a1a3584a9e8d28aa87017c0f2554180be0782a9fd3f504f554f602f953b8b0607925b7c4ff0a022ddc30d8b6eaa7303d4334553780a601d2a9ac1e500321512a99c74b0175548e02a9522aa63027c117552f89fe140431b552d8baa08baa95c6472a5315c42ce552780ae548aa92c05703b1548e2bb81d8aa431754a7e551f8baa5452a8ec63d29d1546e02b857303b154662f1951882f3059c26f8178a79b11fc9e655198b1218eaa8bc7e90f09545604f94fda9fa09d2a89c589220d544624f8518aa1f12943694f7185263dc2a86d50d1ade08246aa550d8402083c6ad54238942129404b415182a2508a05ec033069a436c05e550b847a54260159072a8bf15c4a2f5507813a53faa2fc54d28be54128ffc5d70b1219748ff5505806241caa81d0e706b6010411255018726439aa7fc5d504f253f69fa822ea9f7015c2b994f984f243dc0ec54f78a3e148c2fa54f580ee53ce3d68742a9e3027411754ef86c60fec1ec54ed87fe0f6a495c92d12560092a75c49f035e0572152c4790e461c942c482a503d13d9633982848327064c0c683349d63333466283fb19d13a3e7478eb105263d92747c28705123a3a660c4051981330e1fc83fd198533061ff8407198133361fb8401199953a62eb860aa9cf0fa407583f0a9cb3a141498eeea9c73b3c1498f78a97b01740a894bca9c3125c278868f23dd537e314836d07d153762ad85630d95536e24383fb0a115236243948ca9b3121c28754d7908e21243e691ed07ae114428454d58c36478c355933ea9a71264043811d02b553467168f5b049e3f82a67c5b50da13cde020855f072e0d6a798c5dd0ace09543074f099e6e3c243268f30a99b094c02280caa9970954a5154c9856a0adc4ce54c7859a0ae41678996a98b0adc63b54c383560cc2a60c81f0fed52fe278835ea5df0dd42e04dc18aca15a43854db788024bba0ffc1ff040a07e41088db683ff07fc10581f31b8136e6a5f8fe283ff07fc6dc54bf9ee609247244f6d9f723db411e8fdea97b00f404b5247a48e1c3aa5dc65b22c552e600f8011019552de2b381cea5bb11fc96e54b58342065a094c47f025152ce23f90a2a96306bc94554af8ad60732a56cfd905160a2414390011d5e507c7b150cb89e21a4c86591eea95742840be54a99ec6386c1268f7ea94f0a1c7774f69850e3d5a7b3cfc11fca08f4120823f1eea411ca078e4a83ff07fc7a04eb59d6a3da47e9823d1ecd3da612082451eb13d3600d81269d6b3ebc7d1824b1e993a2e75a8f69052e3a2a75ac29505263ad2708d4a71c2208f471554a7848608fc7ac54a59c423e8c1248f4ca947159c0e654a18086049a0c0c4e9017205fa032c58900c905de0bb84ad0301527e27886030d261c22a4ec7270e521ae48fe549b89b61422a4cc0490899525e024804d088d525629b853d0c69524e2958634a7fb04c43528489061a4ff4a48d3d50a15523e1829276a827504c3f9548d89ba1422a45c49309da1462a44c4b307ad521e33994858ac61a5aa3fd1ef28fe47caa41d0870e1d52068f991ef021251fe025811ea8fb130426182f4a78f0c349e393a2a8f710742de83a6a8f316340f4482fa11a51dc0ce882f09a20dbc1f5547788ee04fc1f5947587660092a39c3ef07da11dc268819ca8e3176c1db546f892a0e9aa36c2390bc61774333546b8a661702a34c043008e111a835c59320d50ea6a2983a8a8cf4a44387529d8ab608821d4d29d28a6066c0cc813f0751519604480810049503e022940ea8c7122c28551998dce4662a30c09301fd517e2ce945d8fd21dea977c34909b21f3c3dc92eea8b716f4334545982e206629e4d3c92591515e1b780dd07d550b629d869a9e1f024ca164e799e1e39e41468ee4a8ab1aac912545382da04ec0cb54518d0a209297bc4d925ed513e9d6834ca5b705b496d544d86220662a25c59d00ee51263a0880ca88f0eb41ed54458c0e1c3a8b5c48322d54bd630d871ca5db04fc97651e388060eb41b191e2a5a3100c1d692d125e9510e20a851aa883120c24689e4a67704bc0968a1ea4034cec28c846708d24802a1fc49b08360e9a99dc4c309820c6499d83190e4950f60888e84a877126c20d851ca873044c742543782ce4a4aa1ac6070e1550ce24d84190a3946b629d860e9f4f0edc26a472ba35a10da372c6e50e5538c671882431f4d50c68329015051e3de2a17c5f10de950b62de841d074550ae303826ca84b5094a16942b1f4950b611e82491c4550ae1218e2ca84b3d6ca128f4ea85308f41258fbaa84f09147f05425847e384a713c23d0492389aa11c1050289508629a869aa83f0124a0ec56b03a5506e04983a2873312241cc54198c0e099a8e8c4ab0a1527fe38e8581a3a214221ccc483092227fa1c6c399071a11ea2bfc5810afe11eaa0bc4d9086d0e1e2018386a82b11fc242848113cd504e3dc83c8934f15744d341b98372) (ReplayFast.packedGroup 6 0xc1c63d5659986e09c45e45657986e09cc5b85655861630f2b29d07505ed594634986090e21575686791cf2ba9506e208909a86df1044a0d406d86de01b2b27c70f0e1a1a2c843564d81260e9ab25c7cd0fb959261ef8420ac8f14c42a18696ac8b0114b0053958a524e52b21c52f0a821a5ab20c6810d06343ab1fc589044558f629785370b85585e29496168d7f14dc2a086bf2b9958ee29785370b8158e610e911d0449565e29b83430a7a0d14acb5637aa8605821e3c4b3078d58d609c82aea69f01349a7563380920742b18c04926d158be0f081e300d21632b16c493229e4b8c9e1562b828611ea895c36b225546b629691acac532dbc6ca56278102077410e5625837606fc1325623844a0d94845c225043a160c84555eb862657ac28c5621ac42159426a86eb0c154b4e1c892d2ac4315942ed860aac3f159c0e8561d8c223ce2b0dc5dd0c1558662ad85c12c2f14cc305561588ce11a41555613882a0edab08c52b0a761a5ab07d60729094b5618b92d4ac1b098430855e5843e579411255ffac0e57fab05c46309a957a633995e8ac13158c2b2844cac0f14b429d860a999f120c2468ccea9af535c38e560587ee526a9b4c56703a5036606c9368ac0720441d156018ad60742affc5630d2957f636d870eabf713fc1b3912aabf30c4c84b55f79066473c90b55f58912136c34190aaabe717fc2a250df88ce437aaf8c313066157be29481e8abdb0c4c19755eb88ce4caa1d9c367076542ae200834921561422af4c56b0d2d1b96a7486e50c15579e2f886f0abcb017c0f4542d8a5650b21a9c49506a5578e6b28718abc3164c1c255df893610348da55d7a19e473caeb55dd8dea4e062559380abb71a04aecc5eb0de1575e18595d5a61a12dc94955d3aba60ae42c98c52aba7123427083490d064e2aae8c6a50d463162ae7c6810d0632baae6c343085211eaae3d5c707ee2a62ae5c4db0a0d572606380c900494aee24c811b2575571e1fa8401156557167fc86611ff90436099810ca6ef119c9bb55c3826e01b2ad2c1c1037a0ab2937c46524dd564e04895a52b2557061d383a12353157c1af4887884613843d74885910a221c012407da3520dfa03dc07b000201f2adfc13926b556f6351830b23454c2e208930a8f7f0eb42f585930f7d56ee35d86b505094dfe2f5859308060eb41b187388f7f1234273867f06924dfc3df83c4a8c31074a3055b9882a145c232846907d6569e2688194a8171384a055535837a54d2a7dc1f929f5542e26f9490870f12041c3529f89024a7a5b7cb6f16e5509e11f94f09d6333047584cc387fe330a96ec4d925b933362028ccca5ff080ca854f71852e3dc2212c23d284d023624a808c875f11fc97f4103884a040a19fc33f075d467e0b3919ea99b1404ad353538ad24d4aa5dc6d9239952d62be94ba854b04d4a5a415180d20a9202ec05d02a1510605294cc89231244a2055b7893a49ea99cc485267107160da81c4900300cc40047d989f21f62978c47f09b24bc2393c1350e4d4f0e24993c2a963127ca58520183524802adac4ef260153ae09c94eaab67120c8d755b18c36522438d5231823248c2a3ac6d9061647621f7c3ef07da0dbca3a55af835e522a393c1a123cd1ae635c86b523fa477c393512b884e44aaad6c3fb06c60f5a1f2c4d5015a0f92862c3ad09ce43128d7d29b096e46baad5c19f026a05840b79238ab530eb4a7755a788520d0c25286af08f5569629b852f0b8e1fec2e155a38d061a044a155a1811e1712395c6850e55567e9528436ab3b124c27691eeab330d1429e83430a6e1054acc559b86820d0c29b852f0936106c1cf83a10126170a82dd2a50de1416682c8feb0c86416aaccc63307d13a4e74582871d25565e31983f089a7134c387559591aa55ee30d88e28ff71074ac041ff83fe55ec3fd8f470406370aac9c3410686128c1d255918e32563e22e8186ab1b16ec111558b86020cda174c2e909a9562624090a2ab0f1b84387517989ca45e2ac2c50108520d0cabac6bb2ae9560e37084d492530d040878111088e126442d491b92520fdc200891a925324a41fd8918ab030d041a1809109460e82abfc4172afb0d141a193caaaf707fc6e68f5f03e23e329f1c34106864f8aa55c4d929564f32abcc497088d55de252842906861accabac13908f504a60948186a2f304640b39178aae70464272917aaae324241a4890aaadf24d44938349128955b685982f2876703641d983eaaad753a430585d90e454b461b184e9091e0d240898435253e1f5c3e392d0a78713b4223535388860d72906c5ab26a520c624288308df3127435793c28de31bc425586f89adb127c8c04d65895612dc9064d599ada35646b24d29aac234a2a7cc04727ff15941af40e18012002c07048dd91ba237c2a248bd838206fc17b4891814a4ffa42ac86f10aa224493b88bc9adf015ca7c47ef836e1fba694cd291add356611e8d58aad3003c06554b7808a52daab3c5612acb01140e755618b06078a699cd332ac23562ab1c013047155861248d6caabf1cfc3c5555d9aea34ec11f8d68a28345040ea4db7891a36daaadc5610436556601f81ce83cf08640f35557811e06caaa7c7790e8201d2a83c7410ef1356e299860e9aab1d3c06a4d2d847e541a694cd291a5a080c6ad4d29840a553a693cd271aaa)))) (q (q (ReplayFast.packedGroup 6 0x314ab6bc1792dad5b6e164817907063cccb6496cb85925bc424c95bf2e0e5bc424c95f52b7e0b240bc96cb2dfa5b6c30a83f3082a303460393a518015c261b6847aadfb5bc41c184992b7e0b240bc8f332db70b345c856cb87065bc416481791ada3012afac383059213c4b8292af8b962ff20bcc17905924abc64893e1150d4abe16485052e0a05e4afa8c0282f30b24b84817907b30ae46254179ae121414b8284890592100426d85090fe2433cb6d817907b20b240b396f1011e126415c8c5902c204acaa3818687b3122454a949114e505e624484db0a0a5c14200850905925c243fa87bd0fe61d7cb86816702f2301c2c996cb2df905e61c182c92de21414b8297090912136c20085092e1a5b6c04787f30ebe1fc43e38f2d082e0ae462688e711ca0d8c1d692af02f20f62b86c2b914e55c2e15c8b78ae135bc424c82c92b7e5c1c26d848905925bc4282970502721264adf84010a121fcc3af82cd02ba5b7451c5707859a2e3299fc61b267e486ab82d6d705925bc4b82809117f95c16b8282c917fd5c16b788159021e136c24482c92722297a8ead1d523bd4d36233934cae074dac5ff57018b22194ab7fc61b15115bf6362829702f55bee0898436adf3044c9be56f7816a0f62b7ac00f0042047ab79c06504455bc616482cf13615bbe089936a8eaf1d5c3fa56ed8806478c30d83ad06c61f2c91684b10ead5bae8f9844d092a439a35cc6b90e495ba6203840519015b9e1fd8ca0adcb10045fe56e3859e0b344cc56df9dde07b477956d3869224bab68c30b18815a36ae480f6a6a7012c9a9568b84e20ca2affc24f1e0d4e2e203938aaa47101c287543fa7fa258a9c5c7f129b14d1e22392e323e54c561b194d90fe21f1c9a352738092072a922c131060e062a920d27323e5488e0e081bd05610f6607b8101019a0fcc1ec51db8ebe499a82dd1db21113cce2779222971f1a2c9ac4ac183ee548a4d4c2711351209e1938f028b2b165413986588fbb045456047b7822a299a177c1c1037e0bba0bcc10f016a05e21c1c3832da517263f9875f26f90e0e1648bff24820b24b68943f07061edc33f87dd0b9220a4b4647dd8cfe139c048882718a617ac0ac84830cfe1f72413c0910836120c211849f09f604c435293152716164441345c98f6e120c33f943f2da2139cb6f82c9190e17ac2e493610fbb043c82d92448b93321c33f86c10b922e2c2ca8f332bfe3cba3dbc2c92dbe300a1c1d43f24825b4424f84e7059204e4adf968b091a2e3c33f882906922e4c21985990fba05843db806f07052e3e92096d1093e56fcb6f82c9059a2e3ab45d2412da20b2424f95bf027248f4b45543fa4825ad4b68538b81221b142c8923d08ee50fa1c1c48d2716116c1c156e186c60fd41c056dfa9164902413d38b104e0d1c3f0836107415b3e34c8f3ea7e302449f85241a4820b2436086992b9e3cfa9c0c5650ac647ba920d38105925b3c92096c985723142920c16724820b2424496a50fe21fcc867875f2db25b6c24c808f26c20584087812b2d9205e2b67d24105925b3c4ed8499059a56fc5c856cfa702490424496a50fe61d7cb6792492dbb043c9be56c9816a5b240c256db85720b345bc56d985722712b68d2412d9d4e0692082c912ca126415c8a732b7e0b3451c52418592302cb66816724820b24601948b2da14cceb6a96bd26664e02b6ac4eb2da9593623a84670b7a5932b6bc2c918095b4616496d118095b562f896bd24961bd2b68d6d12da70b246055213a4261fcab68d6cd09125a943f9875f02ce2082b0ccf392c323cd2b67c2c913615b361648a5ead971a945f556c9819a03dab63c317066959862719660ad8b19fc41456c3844a087409b93daad8359fc79c56bf84e62dd2b5ec4e9017205f24d2c0b913495aee05c89f6ad733cfc3618f34ad6f2af41398a3ead6b127cb4c56b38bda1bc2b25c3492c964dc2b32c3c52cca1bbab58c355228e51a4a4b804e8edf1dbc0c356af8a2618ac20984bf09820fa423a8722ad5b490c4d755dd8ec61d9c3e0883d2bb95aae11c82f8a6e30fd49b855d789120c2c351812d2bae3594b53c7f12d4e42425d0c4892d492e6e5cd8cc50b322e825cdc5950b262e6ab54c41b0c295a9e256850aad4b137428556a389ce1bd425983c4ad43492c0be569f883a19aab4ed24317f15a6e3b387d0ad33107c28e4829880620a2b4bc4830d06059c85152df87ee4b7ab4ad3a519395a4e15c8c58ad230b345cc568b859a2e2ab25d64b2d155a3e1a4968aad1b314c64386a52ba520a627083490b2620a2b45c48309c210cab44c13722555a1e61b862b18510f1e3eb87dd239e1f041e38718ad0b1af495c5683a28e057ab40c6bb063a1ca2b3fc56506ad20a62468828acfb0d9c20895c0acf7139ca1756798d021a0c6845677882643829c5c483271559b624d840d0a294aae873966d06b520a621987dd0b421edc41492aaaceb0c2c4e1567385ea17962f283b69e530d2479443cbacca0f2ab38c5290c69453e249914eacdf126c1b3840d074144d61a19134acdb1594133564f892651a4b1655dfa522593a9f7c40d06ce126c9f795deacd71d1c39e4f299e42464c79445138c56104ca0085130a2959a62f586eeaccf477c3915665868e19ecace5663882a1852b30c1150e55597e11e8f72acbb156c2e0565b8616) (ReplayFast.packedGroup 6 0x1da63cd88410ed2473c229931ca28f1b8417f870e9e27451c9a34827904e3c4abcac2770f2a1cc4a93511ba23608b2b04c6af0e5147ceb04844d23e6125499e57938b06441aa98c5d32a615e461de837906995e3e24f851caf1b08ec3075777872e5ddabc5d2e906455e263218f3caf0f0954aad57858c865522a83c02d2a0e01dabc1c0d50ea61e32bc0c7850f1e5dfe0ec8005045d5df61858836aef7069ca1d57798c5648cc9df57778abe171abbac41b09361452bb9c1ad2a21535618694d4aee303ac0b68194906b17ac27586d923c620d43e4576f835e5442799c4151e655db609b819f01b6065275bc293050e3ada0f8c1f104063e3a146ce85051a3c42bb5cf731d7a0a3480257699bb60dec81857678aba1b1c34b576587620fc299fc3f9267d458eb0b9162aec7136426d84df154d4be60b392f90a195d860dd81bd0439541ea8381c4aebf13a42758ceeac5f1d7c3f9850c9a5334a4b174c9d89123272baec48925f55d260d5958aa8270eb41fb85eb282614322e5c1a70b955d16ba29748aeb708a487781d6ac3f587c13581caaeb300fcbabc56103a15d569b0808f0e260872a4fc42d084e049a97ec70725f94936278949f249a1c22ba9c05329a3009c03b4bc78ab21e9c5e34e13a9a2384ab58c4952d6146ae36c84eb23562082940cbc925022f3241fc6d90616059c3b7832908ba20fa1edc7c7239e0f6aba8c4e32e695c1635886ad0a8a461cb82574f8c564d7aabcc69d2af21a5aba6c2052a095d2e04d80beae933b8c1078ee8ae8f0b2c16689aaa9a35d1ca6882491c895d1e127824b1c59384e7b78e1329a15d1610082091e093b9e7768e6f08623b9ab9bc58d273d56e619282c91399208e088883688a3206c41187c723da143428784a908a20f5a9bcc4f709b64de29d2cedf05263e0a98fc107023d4606213842b0d390f7618e86f887b70f741ed845b263d3cce06f95b9034e12fc26183eb1e5311dc0ca4d6d8dce1c8a5e3c115069d1e962a883c30f492f161bd834c978309549b447d989e21a3c90244919786107c7998615179e2f1c33f94331e7e292c5e0811306923a149a98f26888b2f2c2228bd1092213b42778bc7179e0b2452587d9177e044cb9b89a289232f2c2228bd11786172c5e084030b2612444d18d6d178a10547944d6d891a100c35184f906c65bb499f812b025a0c148428ae48923172c5e0849f274a145c20a8bc4888b2f2c5e19745179e35b48c086db09de522ca1d849108ce146c5e38bc10e460fcc20a85930692185c5e2937106c61112ba2cbcb2e8a522c5e35745978619fc414943b17813ca65e08bc30c2a3ca45e35743883e4352ba0c6af26dd5cfe342872b2e7b114c8d1573b8bba4522940d73b179e463c36c8bd105724a02b9dc2cf13462f7c3938ae5061e0c4c5de93fd17a15ce626f850a8d770c5c35d932aac3b2f0c2f5863d0dda5872b9bc63d29622f3c95a8bc2ae6b044c41b445986161162472c8e52c9b04e435995a488b3473c8678458abc3137428648bf838206f415388beab73069cadc541788fe505a0b9c1732bc151de20e964ca6b31adc9ac4ccf8912333aa05c48128150e162468384a74b0fe49d253a989e24ea23d2c0330f4951d626e9474827704eca3b534589424d123acc4850eb11ece1fa87b2a5a30fe496857338b521b2ab97c4972e5d5cc6339869cae5f1a3c90c509f89ba427a991c46526455cb6185861b0e395cae2c4916cae1f04c4b875729861630d2b93c307061631d25ebd6a5090e2f5ab92d31b2e2d5c8e2d786d0a33b0c2c8ce44598312062c25b8458ae43045496e571f858e0adc62b483f907e1e6a38ed0cf239e1c6c38e84b72b1d47462b5869c90830c2c3cd879f1082473c8f691d108b15c76135961f04c9384e1268e12ae371ac436957198d0a5acab8bc7f10a195c569068224ae27158438957118ac61a72648c6d90de90e0e1c18c91190d0e0e2038382a30b47b48c29463095a4a4a848c48b025a0c3435594911aca12b4848570f8d564242b83c5b907455c162d786ccadcf122cb5256a7859e5b62aeacd65025a122435195d52d4d5b6e067861f0e650ece20883b2adaf16c42d28544a7a310a49e856cb82a6088ab64c7772a095a562c98652ad2713748be55e185020432042c085215d427e84f86f4aba71a043418c72aba317b437a54db8bda40f29e5c24d0de14e463d388088cfb19f4402521f8a8a42cc90f534b8b7a4362990c41727954abe079866aa4770db44094e8f87f63a3a64ec4df0b921422648c4072dcd314e9a594da8b33137c9c843d9a47610da1c1c3ff190505e6b7882c9070613ec0bc83d918a612342cc8c93192213bc24f8d6d1e66145c2118c9b192a0fcc20a86a3191e0d8c30d95e12641166662983d92de20b241c18599193a13bc24f8d6d1e66145cae883f3082a574c6589695195532762cc817905925b222cccc5307b25bc41648383255e5a4c277849f1ada145cadf83f3082a5b2c2cc8593274a32749c4918b00de043c1c3459999562e4c2cc8ca0ad9732c45cc8ca70b33462c2cc8363021e4a7ab49cc5307b205e41648cb3195257d63418828a55f05e416483831e663012629c2c907065c1427792ae87b30b24b6583d92bea5b2c1c182c92de25b6cb6b8615082a18541f98d6d09325a4c62993a52dfb0ae46264c538572)) (q (ReplayFast.packedGroup 6 0x4c22c25c2011f1d4f6e10e93db0449612609a97f8b08f0c4491458458c365eba420c3ff0c362102c21c5bb0cd552262b9975aa62f0d8c1fe861b29124c5ac20c6b330714db6359936cb07f1adc14182aab07b42840bb583baf4a0a04bd55839893a4db2397c72f017560de1fc85eb0db23244c1ac61b2f5e20ca8fcc04323f20482b70c5eb20dd1f3eb70806f0f9d48be0d397428ad3127491784190b72474c27686cd08ea15a2c19c7e10fae5a3ab25c67f2c9560c620a978eace3175cb389340b05f525ca0e582d8a0a11129e9c1bd0376087a2b4c39f2f8e15a49e95737a21e5cda03ec48106920fd41b1807c9063059c418582b8b7260aa8bbc16726fa45dc0c3582b894a543c23a86cd073e0e9c347868d27a5058e0b182f8b0530ab4c13c2192a7958de33990749f1704e4b1b4f5d8d62168c3694f459f163d740fa8f449f1707bc1008f8aa76719ac9d986689dff13c421394e10d1e4704366916f0682157c02596f508e21ac4356931f0a8a4a4477f5825834a0cd290ac4f1092e1a3c90a582383560cda5e2c02d17894d6e0d5935ab043006401181452b99607e24b86d2b03b120421b581b83560cd29e2c6af2c124f143925819835a5d0a984d4e10d1e13c46e09308b02f13ac4115815881e4e1ac07c5350b8d6036a5194af0e155ff60d89442aff706a48e2578f835a5e3ab9ac4e52e695e0e3bb81c4a267107c87045138a2618ac260935ca1a30454a4c4effa1f61c2277dc05306f601dca24859e9df3015c86880d30ea61e0a77ac55f26793bc604f83d12f0608c2770c23b3029397e24c91ee9b5b4ddca8747ab80a601da1a7c34f04823c321a7d80f1dc217a411d834f301a3bfc0e58049052e39ca1a7d80f1dc2397c77c85510f560dd40f585e904765ff477a97fb008a507477f93b90ac23bec32686c30b3e20243d380371ce60d3c0498dac806f00dc8994e5fb01e3b843d6c23b25951eaec078ee10bd208ecbfe97fb008a072c11d980f1dc217a4bfe97fb008a3bd4a0e8eff0a9e397c6d681eb0f5a1c4c2b0856d1df63be41bd864d069e1eac40686c30b3d0d3e016837b069e10bc093801b22cd1eb6c078ee11cbe36b473987ad21ce3be23d6c1eb0476603c77085e92ffa5fec77887ad0e86052403d837b1df660562b093b89de300a411d980f1dc217a4bfe97fb008a507477f854f22660dec77d856103a5397ec078ee10bd208ec01f955b1df61524bfe8ef52ff61934a0e8eff302a07ac10a8ef10ae61b0c2cd8807220254940718e5eb02b08ecc09c03f0395545e2b980572a2d60463708708b01f0914780580d847615ac9dc97fd2ff5602e2188f26b01315cca8b580780824e9ac02c027077e2f12c01c53b0d39600638196110c253806c008e01047a37fac00c249047e3b829c8d3910b3d5ffe29d8612affb5ff412682471de95ff677e823f1e0d5fee7018e0904823802bfcc08f21255fde0d68178afeb436422557e9834e4712789cf1302bd5bde185871ca64b1284992534389421acc9a154ef8ab20d3c9d6d3ad03895266bf4940aa79b0134a4c530d86025112976d2ed08f51f3e1b183ad2dee1f3a420c8412799211e24483fb2fea53bc3e387cd0fe2211c28484ab26195fd624486a3096612a49f357f382ce1dbc194845d0f361e748e7875f24ce1c62bf8c1ab26c150be275942eafdf044c21a57ed89e2470434794e10e12012c9d357eb861649dabf4c7d70f8e4dc2bf3c6af26555f960d890b88f871f0c37a43cb8ec61d9c3e0883d0dea1bc425983ca865b069419657e3ad7a12dcb3d53d9a7b24df2bf0c17109a95f7e27296faafbb06a494557db8d5e4cbabecc4f109a951d60b39474afaf492c40757d5a19e4e82be9c135033e4ba2be8c167061605f43ae90cf239e4e8422e92eaad435a848be57cf8aba15fc2e25771826a067c0b7977124715f36047815e8e57138c240872aaf9704cc8ee57c982ce4f3c94957c789420e9abe2c3e10c6d58ce2b59632af8707040de82a6978b152c5e2577f8aee1754bbf422da2021e1c86885230459545e0ec95170b355f063039146af7f156c305531da63a198ab20c40127995876a128265177d567e24084e32b3e5acaabac1c1037e0be2630c59318c15446a888b630d0a2d4aa88c6810d062d52a14c5012ae9018609b8060a56b1a145db5157a2ae3b8a7a5c2471e95455e77a82431c053436ae78cbf0d0a32b25e6d6411a3e1a146864bc98d021a0c61944918bbe0f7c1db4445979212444d181ad088912465e48a4b09222efc22281a715ca455c088917b179a2ef28abc4e917852f36088977d24862f42248c1b1088b111424897431799124622291570922268a222d2b5088a2f3295acbcb178646dc95a8bcea2af5ad45e5951109de58745e74f4f893e06b4adf45c38b8a170c3599156884b3d3ca1484251f493d3e7ad8f6f04823d3abded20718755eee82086c320752f7e1898bdeac0710742dc960303fd49e62729278af73067c94c57b7894a4d0abdac4df22f55ece32f931caf63154c1279504a89b06a4a2657af8f8e473c90d97ad88b61c5abd5c6b305555ea62f885eb17c1574627595d0af4f101428657a5a3ae4b04bd1c03d024d5e86359830f2f3f04e4155979d894a48648fa855d24555e6e29485832f331a74368579780d6079298ed18d0dc64d72420c3db0fe1) (q (ReplayFast.packedGroup 6 0x1ca624284e50ed61684c3a96fa86731ca446d83a509fa0ce4abb88cb0e6618f430e893510da0fe43d0841b30e218f4c4047a190da18f4008853d004614bcada89590c16223cc3881210bd60444764473389fa55dc1a080110032490c43689550832610449a89271172025c1fa8073083e4384ab78de08e531ca446d83a50672232c27e95770022006442b88d50832610420f88c9118e025c45183f500e63792394c8cb06160e9446d833930de04ac394830b274221ca397c4fd068a10a427795828e53186c3b687710f9a212c97a871b08b61b64ad883f307f256d449943398672230230ec8db0a7a14dc35786351ad90ce646d833911c61874439469f89c646e230ec3410a7a150429b852f21121dc442594bb11ba5384ab988ce8673236c1d2849d09fa14f429b86af1ada6084c0c863481a36064c10407180e2236c06888d106721874c5b81a7236e14bc29e922f0c16232c1a08537240218c44aa895928766264abd85eb20a1187649a920112110ce691788cb0a7a14dc38a8631119248bc0d391b70a5e14f430598b311aa5b8446f40d180e2236c46580d1067218741d291b7245e235446f861f89ce60da30ec1a7074b01c4468433991a21274c3088ef057a217c15d987a81a3238cbed88da80e3236c03880d12fb6238a068c8db00e2232446583f709b60eb419c80d10d56535c355833907ee136c27b861b0c3a122c097850927ce1fc425887e106c60e9230ec451090e0fdc26d85090fe21f1cad480cd2fa6215a228c85711aa1fec46340d187ee0344460433987ee0344182845111820c2419c445187ee136ca2c917310ae033424585090fe21f1c1ed95a90c360e96a6688c68673069446240d18a060d040088023238a6184929957701da125c250811f10ae21cc46788c702221a7a067c3db2e2d01c646488db00e223541d28893310e466c35788cb292a5a04394830511be17ac1fb84db075a0ce428694130fe21fcc3fe90cf0f721e8496483c5118a213c46080332d16491484080d1019e05a439743a5874a23521e9c091215d0e9629e85370c62238c465861b0a0a232c1fb83410686114479e905520c603d407984211cb212841e1970107490dfe04883a480e301c4449434b8db259ea038c8cb11b64fdc48d98c1262a4e8cc5e807111c6236c9fb891b0696246447584db2e490d2e9fb891b29b21fc498d88c080e362f49fb863d067262fc24588c50e6607ac471861f0c3a0c2c6b2850f230a1fc43f987f5109211648ce87b90f6a578c06883d507a612b40b486a7118e213c46492850fc601c41bf834b2db51cce39982d111711cce24583390c3e18741858d650a1e46143f887f30fea212422c919d0f721ed4af180d1019e0f541e984ad02d21a9c16888ab115221343f1928500e21ccc1a5837eb17f231442b86b326de0b1445153a3a3364fdc4638487119258143f887f3219e1d7cc5f88e310e6215c9d1981b061e2302c5fd8c310e54c56c5f93151191630646493f71236630446558c382224df2c60c617262a62fe9fb88c6b10b121c9b887c7310962f63578d6cb1772324c5cc349118d1f8e3f1854b0a920f12c5bd7db122d62d617d832ea157048485558b38c362352c58c61b0d561c5ac57c305274153369fb88d4a157186c74090ab10ad4b260b39277030e4b2409594cd10b151360b8944cb15b0a1417c58ab8362522a92bc4df24ad58f6251834106860e7c1d080952c7962a633f81af1e7d629e8d086f4b14b1254c51c4f106820044011811f088d5b1e0d596c6b143044c73d495390c219fc4344941928219fc4a9589f8cfe2492ac9c4a32b7e564ac4ec3ad125d626e0cf813524795b4eb69893ab133069ca45956eb12f044c76a588fb11e4a2ac4acf7f1cae090c7e4589391b605e44495335875a0fd427496bd01724cd2c48cfbf1fc6090481e542988520d0c24c9428b11f119ca4a92268f7f242424f81ad2f1e50eca45928b07e6107c482890b12261efc488588da786507cace588b8a0a06ca726c34121c255c472650ab8226233a749c47f21550c6618c98249d173a4c1458e8ab11310848305887a92a4d7ac42c7f12c094d8e9b193a0b10708340fd8f8eb103223c4a2895525a2249ac3fc1b1121161f605f90e92aa146e634291b8b093067cc24587b8346612445558798cf649fac39c6af30e6618a20cc41927c561de277849d25114fde20e93e2a50b0d8c1fd92850702152c16887e2911b4fdc79a488586822514a708958803f0d040088023003e006444294e1111961d633d95b6b0e74afc0c791b6b0e30d040088023023e4f0ac37c6b330c561b6370986aacc31214b3055cd892e1accae65821a4864cbcc10545586125152c35c50302e24f42c34c2fd0dc20d040088541004614bc386811f27861a6ac33c0110046049ca75586583521462749ce8b05123a4ac31c4fd093a5732bacc21b2eb1611e0d29846b0c31acc28181412b99617e08791d6a50b121c94244d38986134a923c6e1248d617627891eeb0b70bf417d8610abe71814af9585989de1452862c363069243129c1c7f902224e0ac2bc56b2e6161560748336b0a7174ca13585194c2298c1a48a66b09f47b4af05309a6120d04a7047cfad4a114c97547b18b76199222fc4f707ea0d8c21184e106921cd43f0845f0f721ec43e687ceb09b186c79e5309892e) (ReplayFast.packedGroup 6 0x404c1448ecc8d37369c1448dd28c3b37ec1458df489ef154ca8443999e120e6432186471e5d0e66783863f1e090ce613b90f703ad0bce0479350857f06b4b5a40d1824e009409b90a680e314bc29b85410a7a0e6446e807105e621cc06882bf118a51d442542bf873214f42a085370a5e237415f80d111890afe03882f3073221cc06884f7057e0ce4921861d233e0b544a942bf80e20bcc43982bf01a213dc34d83412b3a19ec8cf82d510b2490c43644f780e2034427b869b8592243a27bc07105e65fdc068c2f310e60e6403888cb01a21a6c3df84f68f8b04e424c935a89ef14f42a085370a5e23740b381ab09ee1b04b2188030fe61d7c1a093e1231e1b6493387c5128913de360964309ee253c4a884eb0db21a048be8d4f106662743cc47c5893243fa3dfc31330361a6e0388695859e215a318c6d92da9106626f938281a30e6403886c10a8214bc06898ab0d29034603886c108320344acd441986825674179887302ce0e6403888cb0022008c20c81af30ce18c44a188f5240e25148cc812726ed18c61a0959d10e6232c03882f307321064c3384f70846120c31883630d3623fc35281310fc21f5c932469b80e20e6443988cb31521062318c48302ce4a6c4924419868256740088023024218c442e8419123e044c0d88e828c630d04ace863110920c9434d801106825674011812110be044cc3f8e828d370d04ace892c8c630d04ace86310d360b3c430469b86820d240d88f248c6300440118121068218c433f834910d206c4c50463187ea1b0429e852f128606c4318860b128258ec91f46318362107c79643a58906108c27b836330650e6603883a50c620e6446288bb0a330bf437086c10a8214bc303930d0e1613c434d43998f7e18c41d282f300e2232c4398399125e24245ef893527fa2bb4477439982ce02e43e287fb314a0e6428c80110046048411d94b9121e24ec43282fd022637da3e2c7c507ee0fd449047c5817208eca5c8167068220ac3e284f1199e216c28c893b2da620b470381130356219228cc5192c09216e05c89212956247a3e2c2fd017213a41d686e10e1e17a41e487c50ece5af2415c167121e24142448db71056242c27889288f7f18c41d288cb09de4a34397982d29724b1420f88791212241405c83f51c991cbe27797c08c630b240384519a1425af21d2c3a517be14643df82f2874b2354465807105e61464397853d0a6e18c443988e311a21b04008802309125ce43f887c7239e4c5c1d288c72b266294855472f8a3201c4465853d0a6e1cbc318886710ea216cc26888e90b70bcc03888cb10b652c40bc485b89de1b04008802330e20484c34891710b6242c30d81131d0121d627786c1122252c4c34486785e60c943dfc17900e11cbe28c988e8d7f119c913451985e601c428c86bf0e5e490c46887bf10ea23e436080110046566cbfb963b11d661c442c81210b26625c47a47bf80e20afc3df472f8e5e1afc4a587bf00e213bc16a977310cd1cbe29e85370c621efc35f851905e601c436088cb0e5e186c4a8959b05e601c436083412c76249c2c9904f2fee61c4ab7472f8e5e2544360959b0d8258ec83589268e5f0c2c46890490e5e0b6c81f47bf8d7e146403888cb0a7a14dc488890f0f7e245c318861b12221b04acd89052c7641aa3dfd24311ce1efc161885a8d7f1afc28c80711097238c92188c5057e230235fc51905e601c424488cb0d7e0ffc28787f12e5a231235fc7151222222440187f12b2a5bda28cc2f300e2146443981ab09125ce43f890cf05fa5f2442b4519836223421d2c8c127fa238a179c3a511265fa44558887119601c444986bf0a32069c23c81710e5e1b04acd949523ee56541798913121224449bf890485e705c436085410a5e0c44425869505e63cea455c8930a32069c454c4692d31221e03888930d7e069c0b8872f0d820d040088541004614bc793948b02421a547428f3f08620b54430484f88f24cba19cc2d50671146644986bf00e214640d391e710b60b0c47345198a321afe449850300e21b0409a884f074a127c94b86be874b0e94468484faf72224a3e5c7cb108a4c5a1d2c893074a213618898249097479c23487fd0fc52126496867f12650bce2a08023050a568c37082fd05e51f8e1a080110046047cb21844a8e67044c97b43a59126231439983a50a0601c436087e3026a12640cf91c50d7d1ff6278986c8fc701c416a88568e6701c446582c90912242443c890b27be581230ec91705aa21b228cc857057a230220cd89f123d0e9692183a52f72215a1d2c0710586230219cc2bf10b103460d8943280e301c444988db074a127427e83390832146448b86af01a2187228cc3a511b61ccc28c87a183625d0a399c1b1236d146646d919b08320e94bf2895912aa0d0429e852f09da24d430585eb036250ecab78f2288330e9446d84190e2a232c29e853703625d0c31898b31e7912e60d8943a88330e9419c88db1196242425c83f907ea244420c890489730ce41d2851909da242c21184d710f2059c46584f709de244c36c8909075a12e43ed888710861f2446d87331222106448298192ae21204bf7885a8e67186c90d845b264d1466399833911b60e9424e88cb0a2a14643d0890b2ee6107c20d885b122221e448292d112111e861d281ad30e11cce46d97e50749))))) (q (q (q (ReplayFast.packedGroup 6 0x1c41a183eb030e234431e88c90802114406f95d711250fc6008891111c6061c468836f118a01c41a1834507d6033446484db07e2236c24485090fe2116406f889287e300442a0852f0a7a14dc1f888dd11920d04a7093e3119e62e482643f180222444471818711a20dbc462807106860d141f4861707d6033427f86d907e2236c9f188c7291a1fc48e784592976224c46081412aee573442b9661119d0fc626e841286df004448888e300e20d0c1a283e90c2e061c468836f07e2237c26e840d11b6104e244858126311036008891111c60fc446f86d9030e23441b78071068a0d0c1f580df11260fa430b80cd27c6231ca4687f1239e1c5c22e894310e50fc61b7818711a200441a088c907e2236ca7093e3119e231c1a48f2125e206ac42b811310e50fc600888c900e20d141a183eb06de3cb407285191ca221cc05c88ba86df01c41a2834307d6037c4498011019a061c468863d11921004463845127c604b446d975d10e5061e0c3836f036223121b7c01106de01c4209930109da233c43984d7030e5abc47181ad1e66215c44981132ef90dbe03880110826236c1b784ef0a2a127c34a436f80e20044b5788e311b61a8c1a1834508260fa430b852f11be4c6442188450b421ef41b788cf0cfe120c36288c90b2206249f788c686df01c4b3b8010831319fcb47418780e20d0c1a2801108260fa430b96af11c614bc86a88cb0c2a236c46f88cf0d464c64241867f09c6210c42285a10f7a10cc362859127de62ea008c8c907e206240388187118e0044467841521c1061e0388341068a4264074966e8023235400888df0bd614bc29e860b06824e72008c36f031201c427f834109de1b6c9e8816500221abcada987329c24afcc31840d1126233c182812b118e1384240818706921dac2d09875086500460c488d50a6e14bc46d8011119e195cc2c849b0b29195e46d8011119e062446a80710a6e14bc2068595918e17042c983490b2900460c4836f0682004401184932786047c5ef9585118a0acc46045958682413a1f8c18900e20fc4277944287e30fc446a88df0bd606240388415129d0fc60c48071082a43521b7c9130313235403883450a7a0d0c29b88d112a223140c48633122e238c1f480cd01be104444988c708b24e2a0c4c8d100e20fc406680df11262e3c03883f101be224c06688d112a223141b788d5068a0d0c43981670b2a236cc49880301da1fc43fb83e92c7a433c40f8617118e06242038593064e19622cac07109fe0d04a709577119e55cc46043f190e6165442b88d512a22314468836f07e2224c1a280712616231c47587f1219e13fc84488c12aee50a446d9697119d165646a88d106de0fc44498071068a4c2c46388eb0fe61d7c2ca887309e2059c92b88ce87e3234403883452616231c46488732f72215c3fe96ef119d0dbe46f8951118a14bc29e88d511a201c41a2834306de224c06f916907e20fac463861707e6252ca46860b0fee207c3298657063e0c9c4a2436f919214bc29e88d511a2237c4a888c512aa231c203948d0fee207c3f890cf00e213fc1a283430bd6182c5e38ccf07e2185c1b7865311b6165c35788a31a9e0d241bd88cf1bd2125c04798209a9f17ac1a09052999f01c406683e1248a5a044604bc780e20d041a2834307d60fa4795904b0c2e03a4329837b1bc525560388345178d25464688071068a25544498951178f10449859581019a2e3e42b848b025a4bec439495192aa224c29b853d11a201c41a28343118e121c4a88633122e238c1f480ed1192136c5c7949111820c3c9144b8f91aa234446389511192572c3f991b109b6238c46f85eb19212566187833292a3231c297853d11aa01c41a2834311922f7c46f860b12a217ac1f483f101da3ce24a8c61711aa234446495cb0fee207c20388df0bd65a544a8495580e2254e06f81a5062251624a8d19b11b5165646888d51192101426d887317be231428687f1219e1b84c3588932112490c460436f91aa165445180710682194cb4a859106de231a4a7c8db11aa01c41a1834507d214dc29794e91192566c2e090c7118d252e038834506864c8446a85eb119125161a09043068a01c41a183eb2616231c1bd8ddd01ea3c723b4c30b0ed100d601a8bc69287137c97c485d807221724a0c0272a6d1cce23f8732927713ac64849358306622a03ec4e100f924ce01c94ee925f1214bf7492d8aa25e42494c2492e99249e26d8e92910f15644434925848254c2490c2552229247e24297de806f155401b491b8cde5d9a48cc4df2ebd232e27794008dd31ba44654917ab2e01c2489d59900e1179613094b6816302c42f24911aafa01c2487d57f00e1242eb8a9622921313e4b7643d989060f62482c499275123e628295c691df138490148eb890e548a473c09328f5232e35b8b8e91730b24b7148ab89de5112447c4ed2c9d2226024811e910f00e41a848798d62160ca8748758a5214d435885ab10cf607c34e486589be4d8a430c6e926b1217ea5797f490bb1564a2781c490b70014001914120e5216602394f928de4e9a3c4c5d50f1208aa425c2df0bbd2126125824d1bfd18e69d5900083f707ec31c820f041a370a0fdc1f503fa07ec6e64209841207bc0fa81fd1ebd0826424820104123e32424cf41041e3d1a415c5dd22b51fee29598028f7f) (ReplayFast.packedGroup 6 0x44c097875900de4f5c07d4899837e2bb430383010e164f943978bdf228e08d4278907d22f24ac415b812c8e672cec44c82c316a647dc33586652d3e105c30b8b2f310a2d12096c70b0cf61ccc63a812d16311cce385867b11ea1ccc58848f58e1619ec096940711ea2554aea83f318e247dc335412d825a247c3eb832f219e62ba958caed14ba181c180870b056e45e64b08aed135e26e44e1897d08fe19ec098830d22f141f65768c3d137641f415b8b12a0fb19ec534907d0ed6168448f8c2ca0fb059c83e8bf28a8313842a0529d8cce15f43354f8989e21b74345870c9f0b3e1411e8f889de31754778529b868649340384d658382359200ec01d2ad1465e48f9197286d49ae2d392909c6b0a2471a4fbd8bc6197cb1f863a9d373f3474d82971f793f3611f8e489f77133ca6f92909f573a6c1448faa9c473a941448fcc8e431c847118fbb047e39127ddcfbb1c4709341208e22a283503c93593689d23006c00680ca844f45041138e911d114a3601d80caa3df048cb7a91ee9ddb0a5c7765285861e0cd293ac4272fb149c65b48f0d1de649c40fc920f1e6949c6b6f8f0ca4d700fc07b52579f52092c7e452359eae3adc7b146ff8e061bfc91a524d882e0faa922c00f0042049a91fc41d24e1429608c9265214a060291ac6790f4547be948924ca2a312947ae91872e0a49fa77ec0150012049a775c849014a1a52704c4991d59380e0e592730d4d21261a78e0310923c1a701c34f1df9212611e8eea8d2b1a544248eeb0492382234acee32bfe380a127c695049d3ec624485089f47048ca1c4ead89e24b2cc17985c889b13c42264ea3847e3a8c1458eac9d3f04640888a069d3309347d14df99bf23a7c1448fb09bf30a5c1458e989be737cc11f82471d5137ce6f982411bf13d5608893d89e9760bc8f74eb7847a09047bf4e1f847a0924714424384863d8a707c5d70cb64542127d8951c1e093c7a54e0f9c1e091470f4e199c3208fc7aa4e91a28209047484e0d9d6e383474a5229850e408a90cc4a50cf64862121cfa9048638ca913cffd049e38ca7a6c00b1e99486e0529166a407386c7b1823f1ead455e0a9803d023d089e113823d22ad47de2d191869d0f08fc74351b9a74a467614a82971d2946162b593b8a2af0a4c74b82451d51450674e8e9704963a1a89bc3ad11dd3e9ea54824b0492395a5dacdfb263e3e9a35fc6bf25152556096848b10c924eeb1997590d99216e5d28bb50bd62eea3c0c85b29111aa616789a0854b0a94261926a8d4f06ac0438158810b04dc04245d18dce464222bc207041a3d7a1ddc30b25d61a9c35484570db213e42758167233e20fc4aa97d10ed646c43d7893b0ba2153c12683bb0f0125560b389548d731b9c35c5115882218d287bc1ab011e5d5410e8561044543be20292cca18f069c8db5099a3c24262857c6b324fd42ae37382f88f3f0ca43cd879f0f9f473c8f687cea1435cdc156509f850e0a2c7c1437f88ea119c1bf4ff184724eec0ba84d49faf41ec8b34f599eb23f5c1438f609eb30a541458f589f9f3f3c1458ff0a133128435792b0a0d711ac2ef9208a0a34834366504b89d64b9a824d59d23d6453a821c119202749e4852940a9fc318fcaa44fa58aa200cc1a64f8d982e0c2c57c4f718a9a082c8394f538e7e53426adc5291ab53d1e34386789e833cb479383bf1c153cee6028f2f960230b45f9957314d13cae24b847a9e4b14645314f238bae5efa790c4a107413c2610b95128e7701543f7837d00521cea766c56704be1c4a764c241124a4fd413c4ebb89be58bc0bb47c3896a12dc3e183c89d270b3c61c4e819e1a0cac7f14e59892651fa726c75d08aa5f52716c03925c13896004932c9c2f1d1405f4e0d85123daa703c1df055d38060918ebc9bff046408889d89bf7002c9884df5892e157c34886ca9be3587cb0e4de9822a2a2a2afc55f0aba47ba6f1c1ab27e137860d98f1a9bbb1abc24e95b70aba1b4a6e1d23902b536de04795429b4f0c141554d65adea5daa6a7c01503d1333e024975697c31b4ca87849d03652f762b3929c978f159c2b1850e971f5cdc157495586162546ac792ea929f190c49d494b82464e6a4a2cbe117ba186c5f249438e064c0a214c5a70851238e32185cf078617d2214c1bf085610a44714911884e4d3a471c5dd24e9237e0fc951a91bb10ac21493c091b7087c1048b6891ab0a8496c48cb847e027446548d1842a550a467c1910365232e3c38228919300cc04e83c330f9231e31e960c918b1d043cb8274918301049ff48bb8a9a07cc2b9859c9147175c31a48938086527a2cac7030b2921ce213842d2f45215e230960a85e30d341788408908b08ec12087131be11c867f08e2d048e3e9234ac6950492093411f8f528d2b196470b823d1c491966120824b1c19195e2a092a5101d076e403880922021d1c0ed8001018516562b191808b0314a429586328a83120491a453d894602548da452f88ea1c841f445198a32393c82683c120a5146628c9061077e395a28cc3bd07863942287cf711d1a0a5475d445983aa43bc3f642eb8d661abc19142e985d60ba2228c6b7226d104e0848120881b427c28743f19c02455a0c3c0710022105c0c3436f8c5662f20c3c18711a200441f8836f11b64f8c463840111910dbe1f8836f118a004448888e3068a)) (q (ReplayFast.packedGroup 6 0x3cc77b471f873a025c0038aed00360e74214858b0eae372c0158f6d0e3e153421286030c7a19a442a8759110755347c2486f8012004c065485586ea0df41bd933d1fcd1d6602a857328951d5e07783368e3f07cc1058f852a82372a2c5cb690e3e1d5c7fc81f304163e3c2c58dce8eaf081410181ed1bce162c7cd471f9efa3d8c10881f91b7e3d242c5c0f100be4b64334442995da006c2148336873b006c0038aed073a509419b88db085255345b4866901ea15d60c58f7d1b7e08447b14429843e089402f92d92a710e760038aed085243cc1ce84d30a110e7619b801b085215ac0e9803f0e024b14c0692cb00122bb4879941f0376001c31e822303d215bc1ce93091c460ccc940439d864a25ec1ce8e228853603400d8aed0e1610a402693a7083a024ca2d96f301f510a638596310851142637082f6894f00b477d4429b01a3c3c385801b089a0cdc36681b1034a129c214850900124da2284c00715da4b640f486690b16105c3709205097612f4261973705ee042c0a244298e16603400d822301124da21eac34525350f2625f84c301650e761e4823f1f72371c1ce8fb48793367471f8e43073b0dec2a582110b3a448413e433d89860bda0b5c3331fc5006e0b5801b134e001c57681d327720034024833d1d363f8a19ecf651c463eac11f8e351bed0cce7e68fbe803705ac19b81a50376269c192982d12f613c47c4832f060a21540e6801b0b4e1e8c387416b800e0ccca12982d15da0c9419b832f034a25ec182885509e23e240f78b6902d603a40f383251d0218f413f87910f0e39a47df9153124a08b47cf865b1f3907be19e818b03ce07bcc25433d9ec608340fa8dbf03ce3d22199c007064a0cdca5c80ef024225ec2788f8902d60b065b4820783163d8c1068dbe8317081c1008dce82d7269c2d3821d037a1e8ca33416981aa1d4c3cb412d8a421882090cfbf2cbe3f8a05bc343068a0fa4038409781e60cda00dc1bb24d60732003c007003610a417e81b1034a1c2c5ef875909e241f200dc42911322bb400d84f10259006e17e832f05ce06942fe88990472006c5768013028a02ac00588910362180c05b81bf064a04840b4816b0cc2196c2d385bb01f60fbc2a29787012e19bc745416b8bfa226411c800b02d22bb4009860303a64f6c10f80f50ffe19a20b4c2fd11222264192897b0bfa08e40058603066502de1a1834500e2105c05b412d8eb217f437082fd025a08e2003c2fd17be611c0b5870b02d213c4003917882d722640b484f1064a0cdc4bd8603112205ac0e98db882d717f444c940482d31b8438788990bfa36146c48ff0825b006c005870f0c061c346fd81d31eca3832094c9a5138d0166052928c800f22640df8aed091604b417e8429034a4cec1ce86030bfa2f7c52a867b14ba001c4408955155a48249598757154a105c094400795da226409682fd085206941ce8a5514ba19ec5ef933b064a29ec4bd82c114e217a4245830d0d564ff402c8abf000e10041fb8a9f149a2ada02cd3fd0916016459d86cc80b31aac18685fd0c0617a40df800707e6100402c8a4d10fa4824094cfbb0e1a12fc05b84650d9d02de43783e880b301c447c92092565001e21184db09ea142409487f10fe612d425b816902d6433c8e787e10f720f240c5871f06c20cf41e280b7019a016430b857507aa0d244098883000d0b0633d82c3145e0b049b38a1a94f7295433d84f12409295644c8bdf0852069417e812d091606fc57682b714ee287c52a8a7f261229ec55387f30b420454a0b4aa7ac82581453a8a4d14f1295654193cf2ba9293620e83b328d9255651293fd156121be98793bb07d51d5e27a8aad152e2ac498483fb06c61aacbb18aa70a12108c3ab439d88520bf40968899037e2bb4385867b10de0fcc20e841701e603d41ce80711c2625543328591149a295436f870f09e22b9c161972116772afc16085bb147d2b9e53b8a7514f201f453d4a558e1615ac0df85450b4e293ea0281ce949b14eca02941c92ab178c5ef870b0ad608e40058fbd039d21be44c81bf064a199c335929d0bc64c3c4d3877d01f6556c709897b10de23d67c4854488530bf419b439d949a293c528892714aa4c249da438f8d2a49c2096c2fd02590cce0e78db8812f556c2fe81bf0666025c21485a70f460dcc7c4897b094e34cc23d4333aab65b5c1ce838f08563e2423d8d3312f504b609685fd0666107420b80b111ea22641928337047222444bd800b26d236e247ac6e1113213c447a82388667611c0968899037e2bb419993091676255457382c315e12cee2fe8899112213c421386e10472002c7f893691a650cce44c812d0bfa0c9459d82390016006c055812101fa25ec9b48332967722440964955a91e0cba199c1111d1a3a941248df6825b22640df8aed064a04b459d82fd0eb21c2c25f83330cce19ac94e85e3261e269c94d91ef0a8a19cc11c877d00162d12199c2fd0e160c941f98955060a491c19990f301e6384c4bd4b45a83a384c4bd8e78825b04b459dc4f10eb123d600580af1bf6215c9a3475985fa561a096c12d05fa1c2a096c4df09162bb433d812d0bc6199c1f985090fe6168448f884d0e670adc588412d837e2bb409682fd27ca1ccc588412d85fa19ec08992dd07e6199c44c930f09be2bb43ac8bdf037e0cdc0d2812c8eb3) (q (ReplayFast.packedGroup 6 0xef4b0c4d658c6e3cf468acc351a2a309a4a2c3750362306c05a80b9128a10547968f4107825b024a2c6371e7a2514161c2fb1e350aa641781b123360aa41614d3386260cd268ac61b185d204e35794dd2ad50b0e34c88131e7e0b0cae9488798361844bd48f38905f299c4dc8887308e30b44438bdf105e2bb444348ed81723aea443c9b9110e23b4689c1a5238923b647689b8905f20bc61a48ed91da30b266bd1b10ebe5f8a638c4bf099e1c3262ec6cd0d5a1a72615ccd719aa4a9c62e4be5a54e281a5e4c167186a481c5f84bc798de4a9c6854b53894a1b440af9827055d2d16bce90a096772f246184ae78a7e0092553c0912b4129ee09c983a94ab0c5cbf34a4d848a3ff2501c2b3162127fe2b0856b0da1271e1598bf4934f490c4cc49a597e230c49fe8c34933330d4a3a8c3292f70acc5f849319b7224ae4488120924706ac34c8167061e137cb638d131a2a0cc4401868105f61fcc7858be50ebe46c49e5817c923b0ae461849158626606a486c72715fd241ec27883a9207137c0b388f7a80e476436c8c3287b70ffc1ed48f38fe65ce2476caff0ff21fcc3af8167104230ca453d19b1869221e15b8bf0909f186ca76482f909e20bc588484fa1222bfa417d40724ed204e63882b7140512c6427922087df12c41f744afa11e0eea22dc26d04ca4e04b0d42e981620ba21f7c4af24590b9636c98a7238d065630d86d909ce17ac1d697af0f7620ccb32413b9856311a07fc2e505c602c426a40f9a75a221a036c41701be0f5409d80f901fe01b40ca882f10263594a3283ef0cb608921f7c0df082e03ec22d83d507da0fbc25f84cf076203245e385450c261c34339976a902706eca07946501f5065607f80f9032a204c0d282c511d120be08f9157008603ea409c0df24a5116e314923a85830794157419581f203fc0d280df24a6204a036c0ff02760654036882f01be105c07d885308b6229c1604853808a5d5a417c0df01de5d64709826d24a6006a036c19501fe069407c813b01be0f5403680ef28ca5d64709826d10a60b1c5df406daec2037c20b80fb032a16cc1ea882f042e01b49dc482f81be105c07d813b105e229e11d842527761df41f6482f81be0f5420b80fb01fe069407c813b114e099c064882f023e0b9c70648a7977e0b1c4d14863858e0b144ae481390c623a222dc0df07aa105c136826701de06fc929881300d90e066ff8de912c9065620b866a81ff037c20b80ff0329066e8c3870a832b04ec06f83d5082e26940ca8477249a133c26888bc832b105c06f83d5134a269c315813b032a134492684750336569419b978a81f3037c1ea8417033e04d44d381950336134492680f9134a0c44268924d08ea18acad2978a81f3021ca6980f9294249ba09dc0df0276105c1ea845b0702269407fc0ff007603f237fd7630a1504ee09d86ff01be494c0cf895308b60e041ea88a728ca23a647482c70566265a453c30301be105c07d825d114d23a65bc82b71331229e18180df07aa105c07d80c9105e047c43bc2d71c1904ee162887680db037c07d80c92b9204ec036487781be494c0cf895310c70b2c15a89c490275534891881290a307bc10446ff81be105c17f86ff04724eec31283ec8dff0bfc0cf895308b60e0406f83d510a203bc4378025008a0bfc43780df24a64f6c17f80df07aa105c37f86290c4a218c8ad91672371218e92986e10cd625ec8fb85af24be5c142a2931305ae3d1a37fc0df07aa105c37f485185fe037c929819f12a6116c1c083d5082e03eca32981310a21bfea39881305ae11d41b686ff0ccd2146314862512f6461c366865b049e006a3dac8b9058e0b144ce445b81be105c315831f28e50e060dd81c10702067cb7a8e0c8703037c20b80ff01be105c07e89a712a6037c79989c708d211dc0a08135249a12fc2688199149a0e0447b890d057a218a1c0c1bb037a0e04a30845b0412229c15988a488b706ec0e085b92c8e1d5a1c0c61711da14c499e830500de214448c96f5088e21dc47484870802526c4ff87f508b61aac3da8381069223ca476c915058e21aa474c923123a23a434f890290ef003c00b8931120e24ac34f88ec90a321dc1638850949b0bfc00e49c781be4ba24d3c0df082e0fb440984d11e51269606f80250276569ca2b497b917227324aace91294123e6213946922892266003888385fa608a42ac2071ec6083c0fa8f7d304e3d223abd09f1ed60a5481346039bde3a1c74444d38a5a603a214c4291d69006e0f78b68800f006c00383010c0e09ac064870b09a65064370914705ee13c48649601066e03ccc21458b9c225292214c289044d00e601c8f58873b180ca70920900964acc9d34039850e0a2c70c401b85fa0e7400d804526d25074385401b803600e47ad401b800e006c1ce8aed0852162c7b68039064a18f43ab8dbb10aa3d0c44180f31dc9220eaa6866890ab084483b87ee8e3f41dca8d4039800e2bb400d839d0852162c21286031eda1c7c11e803906ea4cf47da837706f63edc0788dc680732bb400d839d0852162c38f823d000e3db431e8039083a19a444182050a9a22ec40391012a36398c0718dc700561d6201cc01b000e2bb41ce84290b163db438f8205047a153421286030c7a4cf47da803910aa19a4aa68f850eb222ec6e3880701c64404a8d8e6290ab) (ReplayFast.packedGroup 6 0x1394342973d27b9058600d842f110e12745f797e90ec2254409c81ad1e9e05848eb923d14f601bc087830515c22eec61f96bf2fe52eee6918cfd17760e1c6724ae196be2d045708387166d25463b0801b188e2544185973513813bde0b3927892a3221c5f797e9160e1d864438bef2fd2127400d84e5085e3c2c09c81ad1e9e05848eb923d00de043c53d83050ec23bdc581816702f61d7486791cf12a13bde8eb810f027205840378ef715f62be41c38ad28ec313947948b6119ee33840b3876128153ca62728f2902ce05ec3af879d065209cc5bb4f2996862b8c1c38b389e172fbc4438f291e1510dea0484369e533bdc36c97e92cc225f2785c01b1386121624291ae9df7077c10f4bef97de2fe61598bf88edf0c2c0b397f30ede043c09591dc9d4b0af44c84bef910e13947528bef1def1a148cf4bef85662fd457a8f3317de60dc5f64ea580363a6e1598bfa9d1f2fec15e89c29d1b1d9c41e95d8910f006c4434e899322334e1688ae0910f0c946698119085e3a1c7448bc9104a19ec85781231d0a06cc92980df01da18dc4438c3e9d1330ec272842f0d0a1b648d7966108a6468c1828df71375334e74382b319a60acc63c869f17e53a1e61e8bc9188d3a0661d89bb2432467a6fbc6b32f3d265e4c58993132251544bf48879d9e3b743248eae8037006c92188872ae62fda443c01b132e221c6fb4e2385fe50d26fbce23003637dc73cd2311609398e2de969e9c9b1a1482543878b2e0e1a443c887160938d623c97cc9c47006c61c4e1186c60fd494f4dff864e40aa6fbd7b9132f490c4cb4b4581722cfa4cbc01b2b7117462b283a28a274234142431fa65e0c7c23c93128037174428982bf0035226e162889785662b5200dc5d10036144a44ac26710a609aa00dc6e726ba188c31597e7060a1abc280842f24fe19ec44a8d15003522568e9950f24fe01c425281392c9a454446e8b4480371b9c9ae86af2a1e197c8e9862b0c4e188cbf397410a024cbc00d81c10376226c92288951d1e225a00dd50f0cb616bc93f8071064a454446e89970035371e00a8133273d265e03884f305d2261c16d921f076e002c06381d104d1261e133964504d5006e18181cd130e006c3be8e12930f099c212801a8a2717444cb85132fce0c14adb867b1a29144e6e386e726ba185c28985692fb6260c4c386ff1309371ebf383051b8e1abcc1c82bd0d5e4cbc9218def85a22b526e3c729286d265e2e88dc7248610bc0918325030606cca1c9573058a265c35791d3282a059c9b38de98cf6428a6e3d2431b8d379e7398ded103239ea6e3d7db16fb0b1c159897e96f72dfc5bd988516f936ee8d996a4985711fc242898a8dff0464a4c45d18dfe17446154d65871a5cda68ac1671a29341ea6e8d069a2b49e472690a29a0f13bc34687088ba310bc2e84d058a6a2cea2e8c6af0dce1c8c68391950d5e1b9c39184a52b6e1b4c34e85d10a763412683c5290a563416c18863499ab47f49ae4cd397922fe2615c6ff18561abc25286cf0cf64722668cbc9160d30ae37f83252f7210bc9218f3a97c7043c9504bc9823251425e3d75118f12cee29d86348dff5f6c37f43e589e60f9237fc6ff058e26d2597c2b313952476c3a88308dff1bfc48e89a5a486248e15989ae923b4afc92183051246059c9499277057a1ca45f946ff8dfe24744be4923857a2bd248ec2bd24862bd237fc6ff123a27044dd96ad21121dac8d895b7137a19ecaec491d857a5a74ba88903860a5f9a37fc42f08fe1bfc3f9875f1206101458196f91379240e217847f0dfe1fcc3af890312fa2c0c48e8b06920710bc23f86ff0fe646c43dc875f2df226f448189c0923b044c2f5890da4ce1032481c5eb2bb24df421896a28e5f1cbcc1648f7849a3b6a441c8831861221e0d1929891070b2435a42d598620b544dc44b1834e12c216ac2d50d6b001c60143318762179a0cbc1af0661001e5338197121a001a0cbc6b51132065c0038c1b1206220c27486c102ce23dc4434903800e306c0cb8883122a2692441d7a1061e059c0d58de30662248c17d8883080253643f9875f2d7a2f3c92a8be29107334c92a8cd48d6b001c44186b4914f128c048967c905f10142008cd08d6b001c3938aff0d6a065c4178903186920be8cd891d17e11ad600381ab061e29ec4534197832e001c61682a9835e5ad20cbc007032e30cc00382a9233620bc35a8727183613a45978c2f183617ac86a919b082a345431b906f30b60cda597cd05169e342c63785eb05c91ad639386b4905f0aa4003830f035629ea154c82f0552001c3938b2e928b04dc0b048a98bde2f3a35ac1af169e2f1c68442a9800e20bc15486e7062622a4af595f109860bec39295f90d6a4ddc7a6907521ae42aa454cd07057231ba417c82f114f0c3c60d833130b61a646178c331676482a417c007055306bc61641a1834247120cbd4b11859001e533882f0552001c0b88311035222a40cb40078552001c4538945061e34cc597cc3317922bfa4a2c335114f06c441745b18c0a16c4335463182ce18c2154c82f0552064e0d48311210a064ca2642a9905e0aa42778bdf03625ff46b242a9855226e2443c8a718610aa64178945055206c4a1d8cd5165e221c6158d9d85f625624a2c82f05520dd40d88c1b128a382c1ac8f271aca105486a8f2d06ee)))) (q (q (ReplayFast.packedGroup 6 0x2b8c37a4b5b856e2fb259cc3eb00e12c5e20285eb081a2b8eb519267068e43fa4f5c011185927a637097ec932f04444e1482d892e1a3c93d4761890e26ca094c47b003701ac10e4011905a04a40d6849f2516006c4cb830b003604a400882b30ec231f47a782c5176d265e09481ad093e4a2c00d8011132e2d8c1c78760932f04a40d6801b0022498c8b9830505661d8463e492f88aa0612094c011025239e441692630022225e1598bf6905b00442b4c2c7137d0e3e1858b048253004461c401b8022006c6224011802204a4c0c856900220e3c0948897246224bc44b830b02ce0464ab98d1524f219ec3ae90af1c46433c5ea8c65274202e48218455105a317c1a385b92566420c2fe4983894a38d49b7492f912e48c418584a5125e1acc68a87610cf61b442dd82c5175d24be18595730ec231e244bc2c5112d247e048841d2f8d225e44b86b3215e4dbc33d91c915b9225e44b936f08f212947ae85bb085e023c112822302be01246a7812691a70acc58b45af821e0bca2b4c129071e004400d8569232a16ba32bc2d905ba0aaa2d7c6570d6642bc8e9867b0b5e059c469847f1bd242ba469d58919b916be2d78b5a8caf3cf42d7957317f516be2b4811916864dac59c841d305515a6252842f0ad21acc09c865709fa61048fa90af2f3a16bc15691811d49195e58486572462347232bcb0917921a1432b486d811e4a8232bd6551a2915a658498190ad22f2479e4569aae631fa21ac6b10d5a57ca0b0cea5055d04a6008838f003610bc1928161086a61dc0d9812302521acc8e985690cae19ec9b38e230d9a483c2d78357052a3b9a32bc30b1a2915a61929877036604a435991d3085e048c2b4867b26ce388c3669261241e16bc1ab8ee7058e070c4bc4569858e47244c54129885e048c19281b316fa50e40949573139510d621a86b323a62dac4f583250b7610d43598be117dd10d64cb82c72ae627420b0c011071e006c21a81610ad221b44be8e8909ca41fc3f985a1125e044c8d8875f192205dc1e182d115b115a600d8011071e10d40b088d30d662b8c24e85690d9e19ec32b81670616467c8cb89e9208627d232bc4e5123e26444c286571305247e48f87db1072203c6694ae395c60c2c4dd975105a22eba571c98b05a22b72469c01b00220e3c21a816111a60c2c5718b19058a267a58cd2a7135d2b8eba882bd05a22e1a469c8d3057a0aec4bc48d39bde25fa0b0c16111a62b8c8c189c295c72f245b3416182c21acc24e85690d9e19ec4f5816710623d0a4f5c99305a22b8a469cbb105a228320b0c16111a5265e7a08b1891a727441688b8890db51d4bf589c0886b10d483f87f30ebe3bdc1c78cd08faf51d4bf589ce886b0e3c008801b086a21b4c2089970fae19ec8a69415058e4f74505486d802216ec1c784e51f0a21b424e936730723d749e9867b0d421ab48d182c711a51f5e3eb898b233e282a3ebc91f0fae1f6c8678839286e203c5ac499786162c02469c5bb10d2107c9d9486d90da234c5898bc71395234e00d8997177521b6184830b162510d62dd842f086a1274c20936730723d7420f86ad30861a742b395e4886b0b1c469438f802210d41c7886c92770b145c445fd85660b145c1438f82e210bcc2492632fa62094bb681e100e261240cf8135094a05749a492451276038c07591510bfa199c1c785e304d121b6008922f086a21b4217831b1bed23864708951830e0092436c435003649641828e870ec22fe2435c59f289201ea21ac011245e10d2395c6d902321caa21ac01112a2006c272842f10d60b1c4dd847f20fe1fcc2d081230252494c8e280ed01ca046421a8ecf1bfa0efc4da4129823241fc3f9875f0fe2473c8d3867b1c46499c0bb91cd025121ae08c82c7141a21ac4368f3b0d66494c8e280ed01d23c2c4fb936b13d53cee15989d09e1716e425092b3074e19a434385872765234e4698a1887570eac1f64951803625445a6c2c7138125464a88bc9137525464a889a18db259824a8cc47090a234e5e48a0c82c30af415d89a080230584008919512a20584008801b11a64654ada84ef2eea105431b8b4d085e048c08c8edd0c360b1c4db4b4d969a2dae0b382c71e85234e0b090c70021209606f97d2802320942178c3711a60044159923117ea2c0c0b68951858e26f2427c087011e03bc91c82332e392096427801b12a22dac7858119058a20949188ad30cf6453457c936b15f53c2e159923115e92dae217832516023cec0b3830b1e163454b2b867b229a30448218c1c92a330f49188b0882db04d428184a5033e56ac4a8816d2819213e4279263109e0acc162984916d53e1619283092a8e2bd25a9c6b302722d4a7b5c6ab278d213e42782c7137648c44be4f5b9d4a0ab2427c01b1eb20b1c4dd907f0fe61d7c3f887c7056626bc9299279019a12d442780df136d3d6616389c29e8f02249ed4f4393ee410c4f54b4d93262d0c59c92d116993d0615e89929e7b2d6cab98c7a9e530c2cbf9471b8db21d743b3871a9e170c2c08c97f296ef0b145bb4ea588f61634bcb4e4da39e4c9a615c1191c992fbe217812302323a125ddc3091d4a059c15e93c91415265e15e92a71856265a570c1ad09fa3ccc4a8c135094a1acc8eb97a5313610b408490a0929f48648dd471ba39e20f44a7871a910f1b3c89486d28ec3) (ReplayFast.packedGroup 6 0x4df4631875f090e23ca49cc2b31275234e1598c7a90cb0584206831d10ca1f3458088d3028a1acc3488139092e24e44c5894f160d262e2138305055e2b4c75284bb2a8a525c0e849398272247c35986912c9a023c5ea85bb05e60894111867b0d12110c08d811d03a6077c0ee85452be63c3cae4911f004a42cc1da82350166179c06c8617127246ec59b8b41310a2d2a49ccf8d15f6621457e491f80e213fcae648d3828a2c22348c4970d225c8a432c161081a0c740a287d702c2226c24b8b091f0a234c2dd91bb0cf61b443509477244a121c58647d785662c4a3e6c1450fae1f345ea867b127221948cf82c714152196b2a88648fef0fd498347cd828a1f5c5ea867b0fee247c5839693107647b43e6491f89be264c9c18b668fef0b1c4c547d7934a1fdc74782b30fad219650698171a391fdeb2d86e5302e2cba3e6c7f912f91db604885b926ae247a184caf506122c220a2d243028a1fdc3b69741317a18ac30b86af23a60b141598b7a8edb62f4ba0954d17e662f4844876d0f9a21924a3c5b9123d2196ba086170c7a5a1c5b88c1d26e2304404896028fef0514ba0889a828b62f4313862b121e1abc2808497084e49ec344869123be005c010814508f6474c1b9431d881a058418e87f7128e2c3c4328c3f28ea3102432cb1715c6137c623830b0ed20ca4b5f934310ca3052571c49728ea2b8c6124b1797f251d474d4865890e101c47588650fe604ac3af96dd05e52c3e20687f72486271c24b8bf915c60acc5f6494796062c3c24b894715b22b8c5834947a15e19ec04792a12686043c583904b128d2c3e4e38b07092e2b8c5874ad9858a2b62586c2b316192b8e26f8ae2961f0acc58749a7811e088a4d2c2b315e9251e3f988eb15f11fde0b08947160226943fb8d16934b058418e89471602051c4d289a71d0234724d3c947063a058458089a5215e19ec8cf8c3c934b059cb2d86e509d60acc63d919f107e252614b871b02f5251e92182b317e51b961598c78863b058418e86e5103a24e65a694751eb12076163897c8dcb2c0416386e48fef251c4a485af1a311b965978e8114190c760b0840d063a1b944d2890324ed1b9618e8b070dca0b1c4c646e5a4861b9433d841912f91b964be849709161fe43f9875f0f7246c458b8b5a863b0c7461d4655860a208a18ecb01064a06cc3fb8c3702ce0c7433d8c1d2bb220ec3b2882113750c76b408617063a1abc24b8c1d0bd61b94b2b881d25ca195240ec4eb02ce20743af91b102f60a5caec46e58d5e533c3728f1d064e3c1a3fbcbe1137510360b08011081a1fdc49c89a715fd27ae9be91770ebe11544794939940624e41598c72927351d449c82b318e924e660d86af317a185c31591d3177524de1638a06905f048ca1e8988904f0b1c15989c88fef24dc49c8d09169e18f460785af2486342a2d7c4eb02ce467c1dd829722e91036008816113d6306c26f8b8f081a129409c85af16aa343c202850d0fe61d7c9be82c5021e5f345d445af971e103409c84a51836137c35985af28ea1fdc688831d22fe29ec157828105065e6c413810f02a6049c9be804b0ebe1fcc28683f307ee20bc67f899986ce3c82413cdb702bd1fde26f86b3080a14343f991b1265257622d7cc1b09be2d4420285eb0a1a1fcc3af91b10dea0b1493385af15b5103660d84df171e0c940d9840d103e101428687f30fee1d7cc618a048fef207c3fb8998903f0b1c50047f7ad02185c18e86e70a02059c60d84df080a17ac28687f30fee1d7c8d8881f02fa576432980b50cf6164427986b30da2209c23084a12c2a0b7c26a83e52c9203f2206cc1b16aa2d444c484050bd6122c3fc8111081a476c3f94b8f971e271a607c2b318dd2e3e60d8c33185a2fc457f840520b65782573c111139126d618d8b8e9367068c8df49958cf62f52442c62b26b90d561aa844a82c300440b08885034e431c917948b1e66306c61984e9185e60dc6134885802222141638995026a61240cf9263104a05bc03882b3214e0b144524995981e137c1598ae7135e125c3598503084e050423d8361238a494c07680e901be03347528995136e317cb0189b51366314c96f4c5f937a09cc1ff8ff295cf140c4d786b302820c6c92990f501be2b9a607cc0f24c626ea607cb2f309217f25f7c4c302ca49025f0c2bd17e52f56359916e95cf125c21386b308f64d0c93e8372910b0acc1638bf124c626e20b0c161110a27a60d3948a91c3109c9c090fc910b0044bed8c3482c30044bed888502c10e768e0868f09e2109c28181710dc227a4386870905fe43ec1ce8352910b1bb44428c35084e13c48e094e10096238408d8135033e05bc28181710dc22094bb684d515ce0eda470c68f09e2125ca408e8f0d664aa20b0d7db002205844704bc7ac9a55dc8534161986a05849318e9a82c3125c213850317aa1acc0a091c50636494c91180d701be03b40748bc702c12f564e182b717f5043608d810c978f050428186b308f60c6c2dd92a9055e08941409737226a01341d14b6b83ee3e52470d7db002230d461e8919184a05c424b8b6b026a067c412976d02de534c03888e10042046c95d928f2ee233347964b6b858e2daa571c4050a1a1fcc3af87b923622b8a5b5cb6b14252eee6139885181d2dae202850d0fe61d7c3dc91b113822b8eaec867b0bd6)) (q (ReplayFast.packedGroup 6 0x44ccc3b86e5076a1acc9b686cf0cf60b4457f43b58dca44ccc3b83b507ba19ec8cf8c3287bb1c541ee46e5a26630d43729133081a240c41189b88dcb44cc57f42d1a33e28141688ba887bb1b944e4936705a22e021dacb11057a262218ec14502c20c741da87330ee21f0433d868f07ba467c61f867b233e1a3c7a796bf035a1dba1eec68f07ba311c39983dd0cf6059c7a781ad30be1e8a3b8c161028a0c741da87330f3a1dc433d868f0f9a490c62047cda33e0b1c50843bba39e0eea3cec31d0f3a1f043478b4c8f830c740a2877107691e760b08145063a0ed4399879d0cf6467c9218997233e13ac0b3817b0ece20f4aec8c248f4713ac376817b0ece20f437882c510b51e76275831d028a05841da873302ce13b424e914f2b6e043c0bd875d095e433c72c9481020a5eac182929313851cce3998b0287bb13f4abb964d07b91cce39987710d1e2c1a3b8c6b30edb13b4bba87639bea4122399c4ed21c25dd420a924316122be457e883515f50ed60a2831d0dd20ed238dc1ad2cc51ba62769772876b051418e83b51dfe271c38d8bf902ce1ccc374867b233e3cec6348e8d10411ba68a7959d021e0d1c3744733a54e0af479d471b85661c6c16389ce8e370c9427697752fce0c1485c90e101e61abc6fa956b2092109c20a84fd05d21a24275871b021e4f0cb1690e7001a09a414283032ed51c6e41b89228dd3059c275817b0ec61d9c25787c1107a274463482d10bd62e24b5183f908061f32257c30b0e3620fa22ec2b713190ed60b08b7c863b05140b08011095e0c74ada919509de1034bba841518362bfc40f9243126e0c2c41189e513f20d8c8f1933f0fa211743b893a0863b0514257919500220584374840d076a5c9c18e43b592060c761da8ae706391ba63998988895f00440a286e902c212bc27e81390d6612740d68f4f23ae5e9421681091eb512be57f92432e5230cc3b68167127e24f45008d11095e4a4a3b6c4eb0eda20fc4118a068edb13ac0b382c7140e25248cf46e9802225ea372c2bd17ca2812206c4e918350ed615e89b8863b45ec41b89c8828b05840a2831d076a125c278868f23825384908925d0682012c20686b3215e1a44959938d23dd10368e0810f081a1b9441688652f6a24042fe46e58d1e4d9c44d45fda9c20d0490a440d8d1e4d9c2fe43b5828a0c740b08011076a1acc6168c1b081a1b9425281392c9a42bc9b78f5d23a61a1c9c986e9061627ac08782c523ae057c45680f501de1e8c28c46e9876a1b9437486b326de0b145d546e9a15e5934252958523c11b9620683b5064a06cc0919243126e0c2c78d8f1f1d0a16be16b850b85123c42206c3b50d6616bc9b782c515b50ed6797882714060ed4b9382b313d6043c162898317010ed625286af257e4d7cba797410c46189c03888cd230e49a484c86cb05ae4494385431d828a058400883b5081a4704087882d063a142c37296d113d51b968e0810f0d1e125c35986d109be4df44f5875f06161fcc162850d11d610145d285bf182d142e58191c1021e142c192855f0b5249843728ad88b53125c34786b30da24704a70804b2661142e40e91c12dea53841a0804b1bf6050c34784f1092e520426f882d021e1acc2d4937d0ebe1fcc28584552cea45da2d4cda724ed0c76206882d2382043c580876d063a3464794855f2cb10c76206876d160220b48e0810f0abe0c742af816717d25954b45879d0ebe5af4678455f892e13c434786b30da2157cb2694e10682470437482ff212a47ac2d490868edb1db41638a088edb4704b7a94e10682012c6fd8143064a06cc580882d105e4704a70804b0d1e13c424b84270dd21db2417d1c1021e20bc79482c7135120be1638a0c8edb0d0417f9095274e421c8a696852cae3522206cc2f185a2bfc921840d1836059c26f84050a1a1fcc3af96bd2c9a04e42528325058a4df408791d705e6057c0b99261115a0bfc427440d881a24da2d7c325036620ba1dac161028a00441da85af134a4704087876d10cb0c2c4f547d781b2506a3b6c4df105a4704087876d17ea4df43af87f3058a14344758b8907fe1f3663192b718d91db626f91c1021e45ea372c40511d916be3eb882d11a6596c8e0810f02ce16bc25584e92e1e31922d7d17b17e50ed67978a031836137c1da89c6881b5fac4dc43c9a10e4824b9943b5880a14343f890cf21122fc218ed6591e5105160b0840d063a1f3443286e5028a0ed44979475058a2dd21dac3b50c7a30ec16288af116216ba1dac6b30d2204e448f964d02ce023c5ea85bb044a0bcc1118689021e046c08e941f03be0774af985452166009448c8235076a05ec2f3875d0c2e5bda0a2c7cd028a23cc4978b76810f04e448f964d092e475c3b6815f02e6021c07780e9247208cc1e49346925f137c35986910272247cb268167011e2f542dd822505e6088c344810f02360474a0f81df03ba15140bd80252b92447c11a875d0ebe0ed486787f30166142c066892e91e7051461e46e590ca0584206831d0f9a05144c588f315c611e4179810f0dc923ce49c847911e624ec179498b881a0c74432898b15a62b8e2fe947517f12b4e24b85bb0da219ec8cf8bf893170584206831d028a3a6a49dcc7b1a3a043c275917a8dcb0c2c4f586a10616059c37284eb22ea4baa479c47909be51dc179810f22f6) (q (ReplayFast.packedGroup 6 0x59cc0b8821060a1d9c41e880f0cf63964a40813d2f550ee60ca82c3002224ec1dc8c51022227e21dcc86507720444501c167002227e462b84ef2b6a61dcbba841517ea31246268c4b09d2478cb4d817a8773551cc0b42c3888a0ee41618a0514050b0e1dc8a090586065461e8ad30fb22a2a569c1672f7a2fca545c007023227e45f94a0994121112506c2cd175d28261dc82c31406281450340ad815a49d2503c989187128160d58d9c94070b0c4dd49f982ce239498d875d24cd0ee649f82c3832a0b0cc1683b9060252c4c55893691cb0c34b8743b9b05a13bc27e801107720a6c4fc849d0d66280409c88e5215e55dc34382ff228e361493e9086940313bc0b380110eda5dd44ec838113a6404c4ea49f992460044bfb8c0893cb004460043b992760ee48ca8997ab6a0044c3b89c513ba3dac20a861b13ad0ee61dc899713c927a6bfb8cb893cb127c9454997835a0ee600896d913bd0b0e0ca83b90586265a1c3c49f035e4e2403794eb021e12e41548f4f19f2338c68f8387176d274608c84e50d460ae43418bf507b212e463049978772265cc1649c982721acc9c4979d305247d2161d82d035e0b0a1dcc93b0772248c41a89c702ce00441968c02938f06b48df476389da1d8a1dcc93b124620d436c84eb02ce13ec00886e91a1a1a64441880f1b2e0464419883b0f3222b43b287df02fe10e41dc8c96927b5fdc656492985b60b7c155432d8d0a5f5c93c4197861a24f20cac197032a24a41968b01032e0654494832d088a271c18a8301065d271e180814707de0b3ca624903828e240a196d82d0602051c088832d028e60b41808937059e124cbee8b049253065c0ca8929127d1db6359868f0ed9269631b89b91db924a60088bbf134a5fa449449b9980e186c60049b58d1e048a4d2c111028e0bfc1968865828e0b3c4e6432d9dfe38020d4d0b310c906560cb819503522c041968444931700240e38f46865b0c4417d832c9207240c00341a9931606a44d281b131561e84a1d90d5000e2d7c59b8b41082a4b445a549a5931606a44d286d92cc262ac00349a985f62ba24d2c14715e6265ec5582fb126d06a60a381a9237e265a4c5c1111316051cc5581230d32544476f498b8352051c4c589979f46001a4c5c1a9291506560cb898b127e24a40088147022224ec0ca8123132e32bc799922f194a326465d83f90c364b44645841b0c6e3b2a4cbc93b0db25984484c011180506560ca8834891f123c48448358022302a0cac4ed032a172c359849d002220d47998c00906b050421384fd079a26d20cac93b09da48bc4bf85cb002220d46408f3319060fe40ca48359e66004441a82b7189920d60088835056e312a4c5c94b032d260e35b82832551252e00882cf181124b618083ef8fb224da0cbc19707de24b44a5898293130ae45f94983832e0fbc49f492d832e26ec1f7d82d130624b21c2c6a30c360e141b183ee930752c4008926d15ed0e1635184f90b261f2c1b1838492ff0044603497ba2d62762496c97d12460c044964197832e11124a4c6850d06349244dc685101d06868d098b0832f226c0cb89bb127e06845804197929225ec18782fb032d25ee94b89289293248cbfd897c9137252444d89bb12971c9c5804949913624fe0088c04927b1a0449749379296001a497c4eb246d226e497889b00222bdc49b8922927700446064939a6aa30ac4214937a52a0c140d1801117d6302c6068c0926aa210c61591bf1805226e360889b03620becc558699000e1a0c78c489b8d82004449189290346226a497c2fb125a25f40d78f1a925b06a478d489ba916573c44d492980222bda491c0111361247e35e8e069217050cafd49038246044c75e4901811e0892479c1c904d923b624c886c91d7521c70648d98aca112a46bc07101be0f5448b48d38d02203a466d3a704d922c636c95d087b7186c1ed438d871a1702457c2b912fd1036272840c915b120c33f84369137068cb674865a7f60bd2248c4cb09211ed619287b490bf15247f04659849a196242dd27310bd20fe12b921a906f00ac7b8482f87863e92415c2591055209e016892c903f1534494481d800e2a2a3fbc04725a51f4631386230c5601c42a247cda6be188c313974f00e2461a3e0d76112150f2e27383ca8f3b5d84b8a477189ce577238ac0b72639124625f8490895f224c88843bb813e3be21dad1ad0e150e3e2b19800863b4b2cc464011859200441da4173823605ca0a2c5ef266900460a28011186205143b8838f063a051438a8c43160a235c46c84eb02ce467c33d914f021e05ec3ae84af07751c564f4831c871f1c543e0838f028a26fc5828c451842440c2748654871f1c540a287c1071e26fc5828c2102ce4a4c274876b0ebe05ec08889be8e2b4a1c18e4569a5b61cca198c625046a0cc21e9c4ff0d7a5c2218ec31d0fa205143e68569076a04e438a84990f3a0e3ca3a89eb07a6043c16284f102be023c5db47d1828a1f3458243d3893227ac08783d31e251f361da87c1a4c615a23d1d469292e09a23cec3b5028a1dc69218c448edf0eb43fb4733826a067c0b78dc28e2b05140088c308ad305142b446e5942a49dc5b143dd8dce0c821dac145112d0c760a28c3885a34d3436841618d5e1a4434483b4828b00440b08145063a606416843b58d5e1b9cb3342d1893a) (ReplayFast.packedGroup 6 0x4ec09e812f127e08ec1818111028e252c24e91b72b6a1acc77f86cf02461c0c76d80f31bfa0934757412f827a04ec49f823b06061bb4088801110ca56d48638415083e106c0c0812f028a280c3558b2516362c742478b1e828b00445958c9b194e32f46468167028906060088c5914062c2a0bfd813039601240ac413b834204f40c081a3035604ec4ac84a5035608ec0bf97f1011e4d6c9a6813705524f6a0bfc4a5047605fca579813241e0b420bfd1e51ee60a5414990412c6e3af209dc1810342068c0d5813b02fe04f49428196838755147524197894a06ac11d81972fe2023c9a681c3055327fc38941c3832e12941e541978e4e06ac11d8e03032e0bf419a82d70eae19ec1548b8303862152154c2b5175e57dc407419796260ad456e4181834204ec0c082fd140e0c3ca6181a2832b08ec0ca41818342065c689813b02fe04f40d182a902ce378c48c8181000e046416188ad214a33ba0c0c13903561264924935b021e0b9468d8ced0db20604925942e85cb0b940c08767107a234c50642e5859a2e7a161cd1b0e56336a154cde316b22d5c598848d27ba0b3400387c515b9065e0d0813b02fe04f44dd872705520b0c003819705ca126411d83b9054a13042618e4925964ee48c294410a5a594c22543b984763dcc7248295050e3a448208f6520090b9609e81a102fe04ec4dd872705520b0c003849905ca606a1c3c52d2ffd0b9611d82d905ae0b9470197f121ee4d6c38981372bdd0b9611d94ad0eae0e3c75a8eb71ed10b0e272811905860ae418689391a350b0e63c88ad18ed065e0bf813b034226ec39382a9027a02e46778c65032e33b2154c13b16010a9624c92cb305e397a0d7c11f1c19068e09d89ba834324fc09dc17f027a068415281a30586127c0d782e5237e27240d791bf000e08ec25c82a9306218441c38637187e04ec83785ef18450e1e08c816727ba226c24088331076473c3b292170302316a172c1672b5e001c206811909720aa417283b907b233e41c38ce3017231f4201834928160c3435583c687b30aa425c81190d46274434190a507b23d3c5cd43b982325c649ee88ad107612043b28181198d0b961dc8cf5214a347a161c2c3047662ac3d080070246184419681191db50b0ec5582e48347068c152d4b11041068e0d195af000e08ec08c82a50c7a18441618727168202e42f78e5712aa3b6a161c23b0c7a1844003811909ca06bc24f86850bda22b416189c91db641c4a0f963724523dfa161c23b0d323b644aa8727168a3952152c2a50e4e0aa45af42a5ab5e001c08c84e5035e1b649ee889b115a114c24088331076473c3b28719060a10e486a82a507e61e8459e80b90be20b0a21cc1af054a2d74a198b348773046427293dd115a120466f41a38476068c17287a10c2206c479c832d865a28442f889f0865b17b42f789f485cb001c34c812302323b7c34293f91429068e24984ed30ca25f20d0c17f027a06840d182e5232a28044cb42e5834613bc0b3801105ca0cb444183b9093e4a0cbfb81ad13d2322464b8517023217bc20188ef082a0eb465143b98022277c85289d4865b0b942778011065a1c6c94197f713d2325c6448ca30bde13a405c8403075a42ec8f1432d8476124c17284ef09fa00444ee89d50bde02e437088f91c92124c27797752196395c381904885cb13bc0b3801122665dcc4bd89de8347059c11d80110606068c196861112060ee421c823b060600443b882e5195e326408c80b91d72255472242e5881a059c36c86f505ca20ec3b287168ee306b47a792c123ae5e94c0981091ede0a1c80147178022313c6258119030110e6008812307023ae21dcc9c70476059c181832d0c220044481831d1ede27844ea80b907720a4c0c0432d8022606489989e1065a27621f7c1092941068e11d83030022248cbfb81ad197e325ca4580b91a1a1a6449e8e4712aa4e620d0c17f027a068c49191950ee200440d08b29164213ac36c93dd0d0a226c08c8453090220cc41d8b1b239e1f7c38b8439068e6064592861b163e0244b3741a184760c0c24e801115c260644898f330c22240c0d080b907de39120d0c0111932306c64a8c8f18961b640d0889a9207240c2f685ef1931240e65d85f119291dc600889b315ed068e09e8923250e1ba411d80110606343434c81a31e310fbe00e8e9112aa1cca0d1c01103462c9c59495b31641065670994252702438a0bfc13d032a05fc61e43cba6b6023cb61417f82ce24ec0bf83cb035e43541f991bf000e52c408c87a1097260c41f78d2319fa339468185ef226d0fbe08c83ef017206042f8877087df1a1467b959f19910f2ea5895af000e059c08c894905520f2c85281811a4a1d9c41e95e6879733f467d8cf724ca4a94b8c417f92760f2c0bf8a1905fa0fba0bfc93b2d76059c2758903000e3a7c342817f0ece20f4af389f6920762ac49d43cb92760f2c410d8ab0edb0bf449b43cb942e24ec50c868131561a6474f81231dbd0ee62f883ca85871f0c0c041959276270c3938b08827b11140ca82c3027a0ee40a3876d125a30ea3b6c2c3027a0ee47494195832a0b0c09e981705f64f3a1dcd8ab05f6240a09ec195058624ec1dc893f1296051c09e81230eda044400888352b6a61dc20a89a48edb00442428c02827b252c008876d1816051c4a584ed093a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2aa46ac63f2a51234e13c87950f22202c3c3822f0a42148c2ce48bd804e1d2c45e48cb804e44bcb3587aa917b1d0405d800500ed22b67249039115a08ec0b5955b1e6240ec3348359261e026c73448ad877e00cc40680c50a42152c3a2903b0f0e5e1ca788fbe9137207c43ec7790e9644bc43dc0eb1cd1203601983bf27620312404c21110161cfca9580770f5640fc02a8e6923fe3e523e9c3750e7640f4019834720720e8c1df80c50e921d143d48787069a1484a788fbf1e6216f4a65473b806609341e1882f21b603122e8ce491fc600cc7b98db904060714a838779000a54ca05ec3bf017913e6019807309f21d243a287a90f0e174481d854b06ee0d322e8c65b2f0e40fc7df809d2a5916c67b982010389144604e803309f20d643a2903b0f0e102ca96903e89f301cc062441381ea3c6a205c57d04364a8a1ebd039004e00d4282824d0aa20f0c06287490e8a1d343d4874f0e6e2f14471903b207e197c21083cd07c239a4029809b01a90ee61088d2d1f7e17741bd854b2a56202440687750e82207cba98f731cd209548a4435986ee0efc2a580bc863b08ec41b426fa07240f433583bd04dd0c1e2b2933c85ef0df41bc903b04df3bd481840ab9cd2039478d407387820efc81e9807206100d653483070c7a107c15f90e1207201ccbba943b0982130c05580ef01ca3f8c6ed8e6900a609bc43791f91d7a00d47df947d05ee3bc481f88d51f2a07dc39d8ec92076196c81e403580e650ec05580ef1bb60c1c20f90e1057e09bc8fc8ebd005203947348fe306ea0294a2080cb1ee6011c10190311e1e1eac4ae80350e7909be039943b0156039418383d501de376c7f197750982130c45e841f207243842d880c906be40c478783a306b20ee444a40ab80e650ec0d88375060e107c81c90e10c7a3924055809301d2226c7f18e6908162a1c51d809b0fa609bc3a380c081573924183841f1bb6009c18e8fe301f602ac7df833309f102ae055946c863b39246ed802700e65dd425f977b06ea0c1c20f903921c218f411d85b101f60c7481883bf081603143a387d2863b126c9a7835f04da0384b5798151c1e4fca039c0731bb60dac18e435984b6298c1de903c863b0c1c20f831c80e73f8c183841f2072438415f80731c920d64818837910f621f454b8967077a40f41dc91f902923af21dcc41f20720de4016863d04760324302825b04c23efc7b9820311a6541c7348051000a0154072911f29fe3e5428d903f0b1251f446a90b480e70c1c20f903921c201cc1eb8a9706fa0de481d90310b660d5a18ec8f71c910c1e7f18307063a5dd4a1d841b012613b40d880ef2072392444d8aab150e09cc51d431d860e0c74724836b81de3c6a18ec3071fc60c7407a948b260a22b218ed03907ae232c555903d0ca2192481d8511207d0c1e7f18ddb060e0dd424d97752876106cc2c84c1098613b40d69039077208ec18e80e5019239a484e95c100a60da41b585d11f7e51f417b94031de2104c3c5903f1d7a1cfc46a802916d61eaa2e8c25b216e40f481f864f07a22ad218ed0391bb63f8c7248027119640f42e8831d046a09922e8c60b2f7e1742465c3c10c9e2aaa183cddb060e39247f188cb120703cc78d48cba1c240e41ac903106f22a7432886490c9e40ec81f903d0a23156c2be965d0bae56d43054307816a0c1c1dc84ef0dc21c34387982d0ac6438c0b543079bb6009c7f1823b060e3efc27cc09d0176232c3a2430791ee02d418380ed2916298c454967f11590c1e20a8d851b1203dc0d381b10a220ba48158a6b143a297c27c830711f3490c52e48f787ae298a039d78f07ae2a5c4b480731475226e44d83bf207a230481848d38f56557ca0148adb0a240c2454c0b5207a09b41e1882091370f041e19039072640c2432c3c114c50f5e87083d7207108a68808787280608a41158e69000a148c2ea81d9207e544c7ca4855912217940904821a1ce40c22bdce69045a3e5202dc57b00b6076222fc48108bd0f5e1e083bf07ad1ebe1f090b68ee3595c602472b8d62579238cd6ff15291c5ebb4903a89f318dc81f84e5aa9629c2247ccc31996100c6734439952219fc40e43d98c3e2ada1dcc611077240f21ebd03d2cfe40c21e5c4e719210f1e58e85eb16510ee61dc8a57155617c456443b9877260b42f78aae877317b49d741818302345c4548cee863b184411d8f310ace3efca74809d207e02ec874952c830306045f385eb17b50b9600884e909d63262161d55316390aa61d6861b07f213e43d787c910865eb41eb41a389d65a8209ec2491dc904ee09e813b028e04bc0888ebd0476068c8fd8db8834737ec11d963120f208e4c4841a184760c7424984ed21c2522c20f80f3032906062f685f119d5051611c834e825f04bc17e812f027605140c08007090a30ea0c0c13d027604bc0c081450222051c16582c30d66125c367867b1a260b949b6823b034647ec0d0861105510b965d78add1762059c8d541a3892e1acc367823b1d5e068c42d918526da37f430888f6834738340d18e9485a3110487d42c3827604bc0a28e9302750aa611d824f1f4e0b74a5641a3847a0b747504181825e0bf409e813b025e05140c082b718f631e458986d902ce5b5463241a1ae26507c366419783ee3d220c0c84d025d051608881473156048c0d88e84825f) (ReplayFast.packedGroup 6 0xef41b58e69006a615432f9039207a15f4bbb9031077a00445c6487ba07a3f8c4e3863d006a0044333903f2f2a21ea062c9c716d218f402a857b207e09fc3ca87910eee1cfc3c384f71ee603141ba84f900ee392400182532aa23efa4e3c23b049a092c72495671ee526ce0fa8fe2934b00fcb004949805a1d6249ed0f90fdd24e602a94d0926f07340e5852b280924ae24b84a121c9244e0088c9491eb2e4c0088a4291a732cc0088ac29197301445ec01114d1170e03485c29177490caa648ad8ac2443244dc009126d2206440902f06fa3752440c37706f2376243ec8b90f6a0b2c4ef48758ae615342cd945d2a09219e2138f2a90bf15cc2cd48538cbe214cbac80fa90131a248b745858afa161436941518a0208749ed8151221d1f4e43a86cc8e87140c97646e3a4861ffa01bc7a9006d03162be85610b8d03060608003018917469a7839121c116c6366935d0d5e1b8c433459d8f0e5dfa2bdd0f91581155e107820d1bb10d6e1ba835a8a9f039419b40c38bea205406145118ba6091c88d40c3813a091c06144f986ea3d4a209c05301a9102e0748f1a87c3094c3be43d78736102a1dcd3ed2f010e2e2c485e303d2490c319436b8c9e35bc13c910b29ed0d061e6863485ef16242f183e100ca490c31d4099af0a2b0442f85510a9e3e5481d90312082085c026960080e73f8c6ff832f177d00d601a83d70132159c01f807305ee024c0e742f781320dac1a083d700e60dd47248fe305ee40ec81c8651047609547df809d041e234a039c36b1c920d0481c82f72076026401a90e700e640c41bb8a968683104c01a42f7813200d41eb97872ab63cdc7df823b04c240c472482f7207222b41ba84f90a210bde1eb8099006a556c1308e491e6e40c4019839b0af502667f1803507ae36146c48f7305ee40e41b58e491b7200c41dc903106823cdc2b288c1300e010481d849506ea0e2c2a68651103e0814a2f87790ef640fc3a587e90bae44bc05d88bb0b3a39a404c8f950ade06f403285450d6e58aa1dccf7300620efc06287490eee16c21b5c36b00690bde7b98fe3006a03c47248db900620bdc1cd889b20750bde7b9803507ae03c472480311b723f8cc03903110fa16c201acddb07ae00d47f182f70e8639241dc903910121f4c81d83a3042219441a0934f092a46d41d38369110217442ab85dd066522064048375047622f444047d38e860ee41eb8fe301f6232c3e9973b06651f4e1dc90391fc60f5c465915f207e19246ed82f70e86392440487d314ae4d2c81848cb9bb60bdc3a18e49077240e44048fe3004e0f5c2b381bb0476095447a87d31f7e1d14818809d0f0e0d049a7952d207e196c2be94e91f12421a404d0e720620efc1bc8a968773376c7f187431c92009c17b83d707720dd4404903b04221074798816b119523de2f08ebc901339241eb86611e623efc0b5809d01761d143c394f12a5a173481f857d22290ee66ed8fe30e86392401383d705ee159c87390310af640ecbb4854b10121d2447a8949207e191c1dc48f58476095405d809d1f7d15ee72483d7006a14143308f3108423efc0b5809d01761d143c3952d207e44941f081eb042e15ea3a1c2f7281e0f5a2e8c567037623d4309455794a20fdc52942f79fc6376c7b9820305ee0dd43a18e491b72174445e90310ef2155ca8247439bb60bdc7f183d712560dd47b98203005624f481887432a12155e2ab887fa082178448947438ef21d0447b42f79bb63f8c7b982030e8640e417b8e491b7203ec43f903b06fa207c45e877890ff36e47248fe31ee6080c01a887f152e22f420288818f2e09e243fc3d70ab6080c015803508020fec203837910fe220451d80c514a22a9455590310e9617fc30380df0b4e16ec8f587972ef22abc5128aad1d7a0a6413f8ab109ba56f217bc7432072376c17b8a608e87376c7f18f7300560f5c01a85050e8639246dc89392076269440f4939806a14141eb87431b7239246ed8fe31ee6080c015855b134a071481891eb12270a4c75e47439bb63f8c7b98203060e039c8188e6900a6244c81d97690e8608eca83491380a60c1c8188fe31ee6080c3308939084208ec12d83cd038a3efc3b9809f1aa921961e190310e770e4487343d79226392481e83d710ca40e21ebc3d70826376a205c65f08150f5e1f989131c9240f47f1824d13660f5c1ba873b20620e4481d8211119724b44658e6887af244c724903d07ae20824d9ce49004e40f47f1824d1ee6080cbd889a58ef21d2c8978e69125b03b478d491386d63f8c81e8ddb122651047df89032072193c496903b04223b24055492d9fc6376c106903d1fc6376c48994411f7e624448190390c9e3b2473489a51e123e5402a892d04f20dd43ca87910e7e1e1c03b80032aa1269681e8fe32072193c3338a6a9227376c7f1903d1ee600ac101824b09ee1de43a0890312260dd447b49978ca21c7a4bdd52d000641ca4acc5d70cd124fe6ed90312ed224fa4a4c65d268124fe016854b0f565124a95493d8406541c02980aa8e873dcc2a68ddb00a63f8c101802b20625da43d595070e8604843f4952b0efa40fa49ccf731fc6156c33087f70c1e4d0481885dd207e15647df81211ac24bfa42ec3bd10b924de29481e4925b439c17b9031005a53d441349198ae616743f49780922740e417b88f78f56)) (q (ReplayFast.packedGroup 6 0x3efc01a8011207a008c055822903d6155c10a8fe33122376c19b85fb1cd20394724809d004e09fc3c98747017e0f0407690388aaf08a40f580ab207a3efc01a801100463dcc12285531fc6170c81f8557044a017c197830f25b1155e01a80111f7e07ac81e82450aa6155c7f145c384ee1e543c887770f0e25ea2bcc1eb0ac300d40088557843214961de8dda89f31e543bb92fe84533efc7f19891006a004427c903b0a4a09dc11487908a4b083c7f144f9804613e42928d891b0a153a292d8911fc613e47df8035002240f401185570a4a09ac7f186650cce160c0788ddb220e08342fd8e688aaf3f8c81e80350022149486c9031207a1994ab388191c91153e2b0805b80b6558227cd03d1f7e008c7b982451fc6099c5b48203040a376cc13903a815700d400884f903d662445df85fb015609aa27ccfbf006a004481e80231fc6624427c8525aa2639a4a9f892489f300d40089891177e09ac01a80111fc6008c27c8b93041e083481d953d1bb513e6481866684df155c7ef82131b9506dea8988bb01f6105ca8c414b861e1ffa081d24300c9034e77e937a80b7160ca9d806b0b85015e2c488bb22d900a6294852b2ac60792011c02903d600d481e8f950022008c7f184f90a9e39241268057207619344e48e6930aa1e9a02bd03d1fc639241268035002207ac02b8e6900b6086c6ed832f04de40fc2be831322da18f42de865f04fe40e4873879520621ea41bc882e80b740f47f18e49049a00d40088f7304da5ec49878775207e1e4c321827680af09340db80350022360c6c381eb00ae026c13a87950f221ddc398873f0e9e5ec4a92805b03aa034c7b985250af2059c098821b1bb6009c4a0829f0e5a052c0a481030e69153e7ca903d0a9e07ac7ca8fe3207619342fb8e6901c6088a2fbc03500221c7a2a7c0a51fc640f40f5854f0c86193c81f90390bc608e41f08fe30fee40c401a80110eb23dca11cc23b0471153e7f185f70a9e39a227ccfe3006a004481e802903d63efcc4885d309f2392404e94fc89f3008c01481eb066e17ec0728e68804700d40088f95207a00a40f58023207615cc2a48fe30c9a13e4724824d29f639a43d3873d04fe1e54047880b13ba0b3c2cd47a7806a004449e8dda89f3008c81d903d1fc6193401a80111f2a00a40f584f901c61c7c734473d81d619aa27cc023044600a2011c035002240f401481eb004616ec2d585bf1fc613e4321864f207e40e439e8e49049a2efc136826b04361ebc6ed8e69004e09d43c9874711525d2a39ed03d1fc613e432790390c8640fc01481eb0fde0f8440385fb9fc600d4008903d1f7e62442e9951489f300a401185bb0189008e01a8011207a00a40f58fe30bf6392412680230f2a09d2011c03500223f8c7ca903d0bf63924126802903d62efc136821b1bb609bc81f857d004e0154b1281c703921cfc27c80752186051c0a4865f1e363af40d9931f023e03ec0c88023021255b22fdcfe3006a004481e802903d617ec31e86430c9e40fc81c857d0fee40c43f7821b1bb6430c1ba8807005a15443d5873d0e821e9c3cb834d0bde09d23f7c7f720623f8c01a8011207a00a40f58f7304961d668ae81c48bf73f8c7ca903d015617de01a801103d617dc7b9821b1bb63b247df827d0f2a1cc456083e1207d17de01a80110496154c13b87950eee54240e28ddb1e6e40c2205c5f70a4217ea1ebd07715810e5e116911683eb0dec9c88bc4839f00acaa784f6818b25fc53540299f2a0314014903b03ea073c7f1903d0c9a53ec2058e68839f3e540628029207607d47f1903d072e00fc11d9891049a073c9db8e48872f3f8c0fc903d0c9a00d40088f7304962da413682770f2a038c39888df1cd107d67f181f9207a193445b803500222e4c45985491bb607d41cb8b6904de40fc1eb8e4904d6009c2f194fb0eb239a41be9769207215b4be2867da46646621ebc1f916d2015481e864d116a15242b981b7008a094cb008fbf0e1641042e99781176619f4c0443979fc640f411d9891049a0dae72493b72ac907d66ed903d0a923f8c32689b280533e540628fe3207a07d40148ddb06d62dcc327864320720f5c81f436b8052376c81e8fe3138e03140fa8b691ee609b41b580f120710dae4e3864f175a0dac1ba839710ba40c21b5c64f173a038c200836b1cd100a606280351fc607d481e89c700221fbc014903904de40fc4568375072240c44108e49127253cc4174821805240e400889c703ea2da41298fbf0ba65454403c0e71cd100a602a81f5138e00443278bad0af609fc81f8795115a1cfc27c837500ee01ec014983d0ff11fbe81e8fe3138e00d40fa80111ee6457427b426f8c8615ea062cfe3207a18f406286c104de40ec33585730a9207e4a8b859b1cd2201c88080eb0fde376a137cfe3207a00d400885b9138e07d45b488211bb621ec32f826f2eb209b2137d0391fc640f40718e6904de0daa410c5b903ea271c31e857b207e197c81c827f0f2a1ddc3d484f7104e20847b940c58c7a3f8c81e80c5207619ac2b981f9129203c4724824d01d635bc73449c9a1f2237a4a4cfe3018a40ec0fc903d0a9218f46ed89c92d3e439c8189769129127266ed903d0a923f8c4d9c03500223dcc12583bd80564b82062cfe3207a00d400889b3138e03146ed887b0afa197cbbb90392062) (q (ReplayFast.packedGroup 6 0x40e41be83d1025a54aa04bcfe3042200d4008864704fa1e543bb80230aca025c18ec5dd1e62183c18e8f72812f3f8c01a80111f7e027ca908097066515e66ed8e690156015c2c480230bae3f8c029903b042200d400886350c660f3427b88910dc61586724823b02d3026c0b4827489ef3f8c01a801100463efc04f80d50e9e1e4413a8333039f503c09040ab9fc6376c10680570b06376c05581cf09ee441c18bc057042e0c5a27bcfe3207e40e432480230ab6160c73483d10aa62e9c84d85c4839f073c27b8e68839f02ac81f80230ab6160c7f180350022154c2e2802d0e821e5c13a823b039e179430785dd0625154e10b8f73065e0c4c17383d7850e4012189cfe3006a00447df81212a3d02ae011832f0626383a02bc0570c7a3e546ed803500223f8c0fb80ab07ae40fa055cf951bb6015c7f18553207615cc0fb863d00aa00d400880230e3e39a405581d88aa707dc01a80110046196c330903f091e40e2129c0d5079a108202bc0571f2a376c01a801100463f8c0fb82530aa640fc2bb8ac1091e1e1481c87e90af240ec323857b0ac2151c2b297692a5515e67f181f700aa00d400880230ab607642b0c0e7039f073c01145539f2a015c1298ddb1fc6008c2a9903b0ae602ac0fb8055006a00440ecd11903b102ae11d930f024202ac19945539fc607dc02a80350022008c2ad912506ea14bc46280778046534403b8e49005617947b942539bb63f8c0fb80350022008c73485532076156c129903f1582123c3c1910120721d043c8802d04ea17142abc23b1ab5073e0b581cf1b71154e7f18ddb03ee00d4008802311be1e0c88087410f2209d442a83e18476376c7248db92ea64364bb442538046175c7348fe31bb6156ca5a91250afa154c31a82530942175c1b383eb268253a41d08c7107c21a3ca7c96248aa707dc01a8011004600b43a0879704ea08ec8af405783d6376c7ca8055006a00440118fe317ba015c81c848f207e14bc2a9903b044219441be80ab04fe39247a987948aa7008c2eb8e0f0a5e3f8c0f58055006a00440c382750f2a1ddc39881d90a3e54247b981bb0cf914be011852584764d0202bc05709ef03b419b40579cd207ac7ca8ddb006a00440118fe317ba015c81c848f207e265c81d8e0f17be53a2247c64907ad015e7348f951fc6376c0118bdd03d600d4008848f00ae13dc81f8ac10f0644043a0879104ea08ec0168d5b2cb900b61ba83910f5600b481844f78bae15f488a85c080af3e547f18187091e376c0f580350022008c2d5821d2ec20cdc27b903f158244043c882750476015c079839680af177402b44f78046175c8cd8632891f3e547f181eb004608840558f31072d015e02b8920872f00d40088fbf06660e5a18bcae92c7101962eb85890c660c5c032434591020d12232c2552e750fa62eb9158877b14a41de43e1a30e31c21dec5330c2501ce039840107ee320a02bc057230e41421dac46508ea53721c5cbff2dca30121b6ccb900222b1a1b5ceb119b233ac1fa8d00868b40cc6eb837b20590d0e660848e863f15341de42f7892e1a24365425386860d1459c41038bba040a114c011193d073e12a85dd149d06de2dd94ca8297355c6b582491a61040e3708ff08157088c2f2409987d214bc1b693be80e732141fa8c9e80af1a1c1da40518ac626b2011c023006a40f400880ab00a23f8c02b81eb042e085481d8ddb0c9a02641f08e49049a09fc3ca87930e7e1d1c0818e69036e2efc0a580728207040c17b866b2e5506de0138fe3207a0934ba9974b06ea22a204cd03d00a2008c02b821720763f8c32680350cca026419b832f060a30dc18881ab039e2c0a04cc0510046015c10b903b207a19947f1864d12fe00d202bc0230156014402b809915d2553204cc051015640f481f81b704a639247f18035002202644089030839f49dc4de41b79fc600d400890d920620dac04cc5510c860934471910b04f5015e04c858900ae23441f081b681333f8c01a8011207a40fc3218c07207a3f8c81f8643006a00443328667138e2efc1298e4904f61e543c987310fd65d646ed8865013101460558023045201440e78589063e57b48b6431f9ee61494136814b065d073e11481eb1ee640f47f1824b0aa600d4011903f0c86073c81d8665063e09b405a85710b9e190c1258553002209dc2f98c370f2a1e443c984eb0eee202c3f387eb09ee071446a86212f0a121c3d9431f80463dcc81e85531fc6092c114903f0c86073c3328bca839f07ac2b08fe280a308a40f58f73207a3f8c12580ab006a00440118bbf04da155c2c4852522da0e2c081831f00a2017c6ed81cf028e3782292c1eb207a3f8c1258553006a004431e85790cd603c42924557806a004481e8fe3207e190c603903d1fc640fc321822903d63dcc12580350022008c33282191bb644c427b42299ee640f47f1824b0156008c2e18b6904da08a47f1824b0aa6155c81f864316e508a681e8fe30aa6092c2ab903f0c8600d400882288b873dcc1008fe28aaf00d4008858900ae550c31e8ddb04060ef2114c6650cce1fdc7169030815740f46c48d85004602ac31e82291fc6193481d854f842e153a114c0ab0c7a3efc01a8011207a008c7b982451fc6099c327864d0c862efc81c903b207e08a40f5832f0bf639a488e83172f8908a61008b688157) (ReplayFast.packedGroup 6 0x2b4455186812d8a138415f8aca815712e400380d5155e138c12a82bf159101ee03d84ef2ee60b24089407b80f602aca4581ad0a0a04b4029c2c700a502ae1648253015501eebf4827f2ef6069ca45848307b21414164843900f5148e60d8a870d3e29da241c1a7251611a40b784ef0a36522c0b886e110ae584ca1685db0e110f661648a9286db0afcc1883d906d90356192881d0cfe120c06a917d10761f7cc2884328157259454a80ab103913e616789f689ef3a14c058f3e89c3048c4bb87dd1dbd01ee09d8a8715262074270940900f5138eafa8aa0895304e46b282ac891f2b340088cbe88cb2ae40088ca4886f32ec0088ac888132ca40088a3087d3141409743e18e322a3a06ac4e301a90df62f5837c87af0c8c17c43cb80220f2c30f82c514790f2e00882c514750d061a08b1c86671b64b3d833287672c840088a28872f2c6c0088a2286fb139ca0588ef0fb612cc41c86f486832c6c59396c516410cce64884e318350c7eb8f89e0863b278c15b8c58862f5a9c4e643138572287a13fc2b9150509f6295946a84f726e4606420b9b5e3c141058ee284ab0b3c4ba4253afee2882118c3b3121507de30d896a81cf127400886d904622894163896901ce06b40fb871b2d52185453b8aa5152e0fcc8e386ab0c360d8c421922d236212a4379867b269a1d8a118c011036e20cc8e794bb14ba0044163896103ef06b496041d9802229c40b481891e66004430f8a6481cf00445588969144a306c185869f09c6039c5f18a76839f0d1c3dc91b12d4506de2f583ca831300445314169802229aa096c13b02270b3c4b240ab981602ac0898a5e81cf1b64b9f40d589ce306a055c4830cfe025e271843680f72a1c0c48a8480ef00445364065802229ba02dc30b1439015e0088a5c80a700444b04035802228d2016c01114c1008e0168fe30056376c01a8011004640ec1088b6c804700b4011855b00a636146c4805a80a7376c7f18f9503ee00ac01a801116da00b602b805320723f8c81d8651005600d40088ddb196600b40328ca107ee3252032d0391fc640ec328803500220df464380df0a7a2c9449a8f1a80af014c01681eb0046156c02b81bd0b06085c7b980650bba447492183e9016e151414183d680cb3dcc7f18035002204848ae81c5052a21fc81840578046156c029903903d63f8c0158ddb006a00447ca8055091e40fc2978bbf00ca015c7df406580aa00d4008802304ea07643ca87910a3e148c3bb878725fe509c7b982611c91014e496802d805a40ec7f18ddb1cd207ac01a80110046014c81f8647127e09f42b287950f221ddc3c380ab1f7e175404f823080a701947f18ddb1cd2014c0f580350022008c03b972b2586224437183cd0ac101de2c480230bae014c0f5834109ed0196016903b1fc6376c734805303d600d400880231f2a2f7438f85730c8e0764292903e805b39a40f58fe30056376c01a801100ca40fc03b8217005a40e43248c06805b008c03d85dd0ab600b412d860e805b3f8c0298035002239246dc827502d21e541e6873f005a108203bcfe31cd240fc011855b1bb6014c01a80111f2a549c24785770f0640e40ec87410ea608ec01690e31f7e027c12940659bb639a402981eb0056008c0328f95042e01dc03d889101f501ee7b98fe3006a00447df81212a2a09d429084f880ef008c7f18035002201dc9618891079a39246dc816880ef3dcc7f180350022587409087f704ea40c4bc1879480cb008c7f18ddb1cd2014c0f5806500463f8c01a80111f7e0e5c0e781d90a465452032d15f00af00d400880230476096c12a81d904ea39247b9851f2d921e52015c0571bb600d400880231fc6019431e807b0056080c1088f73207617942c1865b0cc2392481f903900ee39a42328fbf06661754a9f94f080ef17942b3863d0022014c04d83d101aa1d543a787d50f2209ec19980b9036e10241ba85c6805701ec0328057005639a419b95132f2603b4334402b80f6019431e8fe31bb600d4008802301ce40fc04b827d0f2a1e443bb873f0e9e01dc81d893f025a3dcc01588370f5615e41f0412d84aa436203bc0530046156c330903907a201dc06a837506f2026c818933d1c91039e029863d006a0044011865d0cb640e481d837d063e01da03dc07b207e0c4c0f580650c7a3f8c6ed80350022008c18b903b0cd204b469680e71c9101ee18981eb00ca18f47f18ddb006a0044011865d0cb640e481d837d044a0cdc23280e51c920ccc13f879510161ea439f859f300a01ecbdd9031029223da189c1eb00ca18f47f180571bb600d400880231cd20c4c81d831d207e19a449f827d0f2a1ddc39f85531ee600ac40f87ab1c9215e61ba83068aa71074873431d9cd23f8c189903b03d618f401a80110046197481c837d063a3efc4488e492ea60c7e3a0879704f90c767348fe30046014c0f5863d006a004404f827d0f221d3c06a83cd2bda42f2189c1eb0046196c2a9903e81570c7401140979fc6008c7df83131a5a179472440659fc6376c055903b00ae00d4011809700ca40fc18f903906fa191c2b88211002209f461b87950f22202c3f3952b0a4218841fb8c1e863f24b404b412d9f7e5cec232823b063e3dca032c065065d025e7f18ddb015640ec1088035002239a42bc903f0ae2191c49f827d0f2a1e4440587e7012e)))) (q (q (ReplayFast.packedGroup 6 0x611c0d284df02e20c44689895323ce0664095813f019a033c06682b70ff21fd43ad87f323621fc42458bf502220b2c0a6806f17f601c40d283db18d623c45bf88b107524f6c0e38bd2819f26f44e189b70c360ffc0674579a1ce23322bbce530d86396a2b0c3f9308909ee31e827a83e707cc43a455383f227222a0c1eb10f902f61bc80bc890316ac3e9436b849a120213fc01104fd0c5eadc831686870d0c1b541a180ca068229ec5d121cd0cc6375833089231314248452f80ca0cda1d9c00707650bde35682f68a471ab4404451380ca22aa27dd49f17690346068811e89d34f8c78544e383e61e02270c139178d05b6b26816c897310b46e344b3895a1f0a0b1c6eb02c512c6238906a8903211432c439d8ffa0e72211c49d1a0d10367138e1887d30fdc4fe43d994ee29d4c428a7886530c2c19443cb9466004459543a59f4e489ca54439786fa3242121c2431c3e480a1bec8330f9e20ea1aacb23002228aa1a4c06511950ca6194879b0ed2433c8e784ad095656421a0c1b31e3d0c862458960862713746dd42d5884e125c75241a78bda02e4202933282f7061c9064131830e47f2096c0651179039e24a835481ab0d3c79c407d9ffa3adc7e4407b847e3f22032c07b00ca06c4699407b81aa01f4032807b09de039cada90c7232a5dd420a882d025a1034bf383050022248c4118b2507662c7c9688396825b00444ea8b1d123a306a073c07b250e01f40d3806480f701f403286e701aa00441728303248612c407397e726ba0b6c16c861702625dccc1883cb2f1e13b41f98bff025a300c008817b0bd61a1408c807b17f905ee0088c870dfe3282096c011195e04640964131afce0c14373935d093a204c1728313026224240b3801104a624740bd89c5277a1d72073c4b10022069cbb983cb2f1e13b41f9888301ce5fdc65c8c97091e322408c837c834f490c0088316826300441a0898081cf039c20440d580ca03540d8969908ce466206ac2bf00fa004403280d509d204c489981a705aa27641d986552fcd069e03e81312266069c032801106421274921927b0cf626c4008883106830adc585432180222c9c4ef973510620c146869103139904c603e806502625f6c03241a78d82069c89982d4834f01f4b4b806500fa00443608131059e2602098c6e700220c8418b412d80221194a4c8c8a82272c5415b898e81ab035403e40e786822c9203ec0650dce044c0d898ab00fa13bc18088990d7e46dcbfe96710e1250b431a8529284101f608998ab03620194373807d093a1abc3d0935d21aa10546ee95b70da61a748c88b3a80fb62ac003842309721b9c96a9201025a5dbcc1882bf09ae069c1ec848106920e941f484fb00fa2b3453f8ab70bd6466409886a101cd01f634196c50b2601f455c43e994625b1451743a5945a2fd45638bcd156a1a9409883a487b32a7c15c8a74834f29dc15c8aac825b62ac00384b90dce4b5409681a712d225cc4b893f91052259a0d3c2cf056e29fa096c6e7097262ac0d896af083e5a6423387230c2e069c0968968834f0b3c5568a9f034e2ada089c0650dce044c27797732eea12cc9ae95b50c2e10541f48a8707b22a145449499105a2072259c065022613bcbb9924307d25a9c54843e9822613bc03292432ee609fa089c0650dce12cc1f4811326ba185c53782b3150e2a3c270977330620f2c2768a89150a431440e44e1856e2592189c4fd084e4384276841b082a177c3d18bb5268d044e92184b1062629b41648179035a044a189c313145d12ce92182bf08bf117c15b896089070adc4ad445f94e60b1c4b1443385925a9a1f4c8f900c9095671982551ff9076611281e483270f0c79c412d92e625d44b6896b2c96259a03dd40b11de1f6c25986f680cb0fa453883e90866064c03d80650906138486a948b236e001c53184e30a2604b4531948b000e43548db8975146210540ec8ab915021aac098845e8a270fcc5508a9d082a1b640db98351531138e03284e114c6522c00384e3025a138c03d806509061384531948b000e43548db8ac9082a2ae430d90d089c701ec032843309c2522c00391b713422a82270c1b100c9120e03d87a100c9069e8708007024604540d34433897201920c9c19300c90f8692985128797106cbc7406587d201921e2d1932cfe19aa032c07b00ca56d420a849d232a13bc9449775078a2a1c54283e115124dc43e485a107b2502c77f881c878b01ec0329195086509fe16382b312c50196538806514bd039e1d6836307ea1f843dd83c480cb01ec21981ad057e60c4a45943b00ca0764241852304fe039c0968abc81cf039c04783ca89072abc5648a8114622ae4a6a8aa083b35dcc25e81ad28760afc24e84fd23ea42bc09c8f4f2f9d019615f81d900c910e615b8a8086674c6c2f88833066510ce163896087b3043c8e0838086db150414b940a825b139c096427f95361a7c53a425587863fa2129c42f00220e020d3c3f5069210bca4c8ec10c2e464cb3f866280f701ec282813a81ab00445ff407b80f60354277977312e65dd40d382c731562a420d3ca9f12e62ab455f8123022a0d2476393932cfe604206acaad159a139c56780d5097262ac54f8abf025b0d242408685281210ca06acacd159e2a441b680ab858e25ca03dc07b05fa01ecc55807b000e1a6425c80ab1562) (ReplayFast.packedGroup 6 0x15a424b8f5d03c60bec1d486b88a13069426c801f1132187c24489a90ad2125c7ae81e305f601bc1d486b90d7e0adc56a44d9909a26a40d286150d3d122630a848902760c02244c301003e22642448a0509b2310c00f8899059a18a226cc3010912281417d95ed00de187c582806f0cc5122600f889906020becaf683a9034a136424494c917ed122603782cf091113660d2830100de187ca638b04875306c42974301946a0b3453641a585f6608a089c6832569007e26c81130a12562c0d28301065e1f6400383052e920ea400f89bb2e6a2c02284c1130a124af426c801f0275142608983a9003e30e400f81130752262226cc01f022629a41d4c1b12b15007e3298113003e15a418087d9065e2bb41828625075249dc4df43a982262bb400f83a90ca601bc26c867f12f913669fe82cf135d05d60ba82330a110ea63298113003e15a43ec8bdf188a0b3c4e1401f82260c0432986a1003e0ea4091958b034a136423f83011d7a04544ad8bdf12ee524457689628d43044c57686a10ca6044c3718a7f12e64244c238a2e8dc7044c18093e50d42194c167943f12b51a8632981130d424af44bb82cf159d1a860898bdf0d41194eba481128c03433422545f390a25504103411385f6044a00cc01907b5044e9f281128ac328ec2028a42836f0fe42b0861b1036194a089c1130c0206dc8cd813a836f06dc5838601066e06ac0db8f55138106de30086e30226466c19b81ab0be61b9458187f90fe646c40db8afa8dcb1fe43f9875f091617cc5a18b61080a17ac088890c8dc71804089919b066e06ac37141438bd2050a371c5f312f9180619b81b114d21b8c19b81ab12c226a450e860114e11b8e8cd81128cbf197c104432189ba29c436c86ef107647b419096a48cab4ce44bb40b3922e0094ae4911f016518068488a5c816f2a0c15b897680e31f5c0388411016d122650589cf14322644244950a82270cbc1828337036206ac30086150caa044c3728d1a82270cdc0d5832f0276187c18781128cab2b145678a2f12e642444d48a7e8c030cbc1828337036206ac30a86550dc618041678a0a8c030c3c16786008dc704ec34082cf125e1b8a32ac337035626a432a476392ae253444e861f111518a616786be8c031804314475b89e2577a3acc1331ec91d5694894828ea7126440894972c02397a3a7d49728d209b23a3c96300de272a255c4ab11c91cf643c81e28e6b0a8c7524733892e4db2059c23301651cb629a85ab0d625e6238fc5ab2e351c6e14287198d5a1b3a37fcc5d0da51bde0418944828723cc0a144eb89d60464342981c8deb0b3c4b046f39dfa057a371c5f313251b2e16689728d7f01bc4bc861f133d180630f89c0879318041e446b99fc600ac7ca81ed03f23dccbac903a8d531aa45dc43a9884e125c278868f29c247047c498a30751007e18086ed000e007c213849709e21a3ca7091c11f120ea6386870b28fe5bd40259087098e4e9c08283a88d5701bc09d420bacf230e2101c20b040636ac1088ee889ef048c27b41f1809615e20cbc6b90d5607c40cb46b98d5636fc0f68dc48d57373c0f88f628d4b48cc99541e183c6078429a801505091a8654182b9159d1a7e50e8a7114ba42444b0467f856e2bd233ec13b1589198e92a82cf1325197eaa08d288cb304ec5344203841608141018db28cab0b3c15c89628c5322bc4c7462580de18864be82b7059e2c5230fc5f30c2b0becaf6460fabd219cc3e0414385de09ac1368233046a071c2a28143123d17ce0b389a90b8617ca0ccc6b3033117ee0b385c3138517de48786b88be72c644e145d183564922118c41106ce023411845cf880a43bca6095e0839f10142f595e10fe61d7c8d8937d0de219ec08781cf08950c5620283148b8f122c18945c3a4261fe22e0c30f11324db49b398432c2a158c9154569800e48c42b482fd30461db42b4c007179215a22bdd633134a05622b4c06f160d13a614a8e6e8663378c60b41c99bc62be20b7d5f306620722037c06f2f72056e274806f104a0c6400888c300e201bc2e0806f02b62094037989b063201bc00897d324b2498c0668305181205bc42382b91891056e03788250ad201c4037831900225f4c0ad8091019a15ec6008841180e10749a245698ad2043c18c80110af65c0c5fe456980e20c64037801102b7129409a819f30925f4c92c85690e66056c16b82e7001a038c6f845c1826a067c9c2457b86322422274c319127513863e6927a890b04d49c243e9880a0ffc647416f80225bf20b6c135033e05bc28184e12aee05b21eed4a71e210f6e004801501a10f1631f8fee8427367c1098e5287531ac495c43198e4e01ba0d4c187035107260e48544862b241c0db42d582820c5428184970d664db40ccc2d5055d05363148625033501be0cc814d062e5f6c0374199863201ba0a6c3dd00dd033e067840507d1033e4f883ff13d901be037884d0022066406740738b725a7a037c84d00de1414067817124a60c6c8e288d701da037c0748111029a1b84aba894b00224854359812309d20f147678da91d8e01cc1bc8c80829b252c0088c0b090a10644ca8c02819f004442689b080df0534067806f0022066615b8bea829b01bc062806f019e1fe43f887c70022494c06680df04f627941ff944707b6326a09fc4111331033e00889b100df)) (q (ReplayFast.packedGroup 6 0xa453780291a2606144e087f902221fcc3af937d160d025e14a8f3e811b12640d140298d76023401480070ad241fc3f985a1236219543429692811b378c01480070ad21a1405b81ab005215a4003830f14f61a1423f8097021e4d841804029811a026c01480e7003e1f1416a81a6811b026c014808d01cf007c18c8727034d023600f809b00522da40469747003e04e424c81ab1bc6057408782fb0ebe1fcc5d08bd6811b0b3452c40299a26023435d809b09ba007c01480e7022e4b2c0a18f0f034a5a943f991b1042617c4531421399221bc43408ace822f0c3c01497c3011a026c376801f02864a14197826f0dda0e3c08b82dd0bba43acb0a86131bf62362073c30f0d76026c376801f0286084c073847d2d4a1fcc3af91b119ae0aacb499255052e4df459f421382864a1418780292f86023435d809b0dda007c109826f874a398c07280f3255e0f54333929d0b661df485991fb1dea09bc234983f0d2e46e2137c44b088e1a5c261828305f1084e26e85e904261fcc3fc8803142e263c31889f2842746c466b8c910555050e3e28029813600a40c2831280530c3c35d809b09ba007c94281ab0052216cc0981cb241e11f4b0a80452d4a1fcc8d88cd7055632440a1826f05ba084c12681c9848e3ea20a1cba3059e266a014c30f065e4a140d5830f0d76026c00f8029074a0c548fd81c880531bb41c78029022f090c8fd91b880530b742ee82a70052184a046cd13003e045c52586bb0dda026c0c28331011a11f4b5287f32362045c00f8a6d0d02050a046c08d25090cc608b818501360c4e18982cb0d950c5619a83a501de081a189c95d059e291208bc1850136007c08b82d585aa1fcc3af82fb0222268a17dd37d24ce463c57842d58ff2200c4d54117822e1bb40c2809b250a023423e96a50fe646c466b86bb055622c4b49868119e50aae27c8cfa811b0c3c00f808d01cf4b2c0be84c10986039c2258dfb111241e408496aa81cf5844af4941d280a0be2046c6bb003e0c3cbe186110fc60e9407780f301ca089410e858323f63a4416a85b721660234225886128fe039c1c48365097e032c05283eb0c6e179a046c4272c22246c307925105560e840468473087a451216ac21d044a160c845860082fb4b2c7a54117813606140be86bb022d05f635d9285061e137400f832f05aa119c234847d21be195cb5287f30ebe46c40be81cb113607320bec243016a03bc0be8207096e059cae88ade85ab007c42d809b0dda4a140c28611074a03bc8fd820703931aa492a919d083226720d3ca59059e257a08bc01f022e2bc492a8af2819f3e0c8368fa11f96153427140b9abd25214127409b81360b5406786b3013645bc33d849726da1aec9f480b9034a0c4c36c8977059629220d2c48b090e259a0c2c1ab2509033e359809b22de19ec35d80b9019e17ec20c8992819f4fa436c9693107647b43fc8761062502e618786b3092e4db47ae8139055e06ac7c5409b9a26295400f81a5013602e408b80cf0755045e0b385c31345033e52a81a50172059c04d84dd0bda069c2e180cf192227da067c16709ba13d4419883b219e47b4b9c95e108aa113c22983f3030a033c06682fb13ed02e604d8a55034a007c2448a55003e02e421c409b94aa069400f81c901362f2c18786b3022e19ec5a9810f079e4df208bc117067e1fcc259904a822f1b6418984871bc6304a04dc30f09ba007c198809b0cf62d4c08783150b92045a18ac3151785026e198801f17a21b6404d880f0626186441984531c990cc618784dd0bda1364b598c910cf62d4c087937d0ebe1fcc283833083932c0c00f8ae514aa13742f681c90a0e1fcc8d88c9116110f3e0b3813909ba1d743af8767219e473c3f9883d2e72578419f8c9108aa114c24385f1030a4c9c66283d12bf633a219fd739090e378c67041a3823a5a0a08bc01f0a0e378c5ec409b82ce137427a86d903460c54b498313106620ec22a844f08a6433c8e791ed0eca06143cc93272bc24df404d83cf067e045c70b44d990761d949be84b3821e1742244c98d15de1fe43f98cd7167910e6579831515d502e62f68a5508722d0c0d380b9080a12ca21cc8b1107647b43fc831513090eae0b385c302ce295450986d92daa27c217dd1cf0db24c9c3cc86170755069653581a505f617b453884dd192220ec8f685071bc6298217dc01f14950696535801f149617b453884dd192220ec8f6946312c105de36c85c6828713740a195e72d262ac20a1ca5714b6294436c9668816f2a8c4938ab0803f007c1d482fb2bda196200fc1a50912007c44c80b7028616ec240817713524f4c21c85690a4657cc43482b711fd10e600f8899087225d20a1c01f1132310c00f8899059e270205bc2fb27ca007caf681a5091222640a185bb26ce1204c5a93d30cf60c140bb85e909b202dc2b4861f0a46227caf944d989ba1b641be86ee82ef007c17d83370b7657b4c2192af0cca03d420b826b2a32563205bc9a905f657b40d280b68287137417d93e5003e57b40d284890752226426c861f0a1214bc1879255131e1d8c08884190ff219ec3f988610ebe46c40bb8c91016a050a297c2fb27ca187c310450993260b3c5b244d9834a1bd453644898c2a122409d83a914d11226284801f113213644d481a509121afc15b8b868913007c24484d91352) (q (ReplayFast.packedGroup 6 0x10e409c844512020f52222c201041e3df21eac2d7060608ec14d83d5052a1cd40674439823e150401e8225086322e43da8b9487e3437c24c8e25023e00f40ec40619e4601821f4cf63050e3f621edc3d5050e401c81283e91f650186b03806087ab3d5c7ba83e91f01039e0088c1b24622b5a038c065143628e45248a47237a2902030c18700e241d42ad807b0606097c12c807d2c2e42cc07382f9098613240b88757290a5c4436386c905a20474030911f2d121712168c07b00ca06cc1ea4061830e1324266811d223e04dc030812881cf01c483a807b0606097c16d80e684531654168971080e301ec181825f00e20b6c16b80e78eae5214b8886c90882238405ecd5f050e35ea038c18700f60f6c032855b0606097c03e96170c1642cc2ed807109e65c443ab82df016707c426a8d99052a3572038c1870ab6182c2ed807b00fa585c85980652d020c0c12f825904c6109c1f887570502455c05e81b3029e42bc08e91632cba0874b138071054602cc0768229002204bc07384259ef20a548324229884e08a46c78f79072a1092114c22911a62ad41fb8aaa817b1d5c140915705be109c28186ab24a6135421f80ed084a3d5c7c18e1b1eee3de46df809d0aaa02f2212c29520ae396c6f590651f96156404e80bc881b3d8c14a900087e3061c2ad860b0bb601f4b0b90b300ca0cc41f885032fc10fc603283312c1e1b1cb0b807b0ab60c0c12f8259047606cc553814f040e24a487e8d691aea36546c583e9864e1e221edc07b0606097c04b83db2e21025e04b8eee87b70194b0786c906620f5603d830304be354477788e1050e0b7c78843d3894a1b42133cdf9052e099a105c0650415078e0f581e304110f462b4812e8493357c69d82491ae90f3e7e58ea108623f0a1a7cd671ae608fc69c432d87e20b52133cea30c390736a2982d725b5072e0c38f5d2be50516127870304ce0a5414b860280f70cb403d801f05aa0cd416c834e80b3007c03d80590396002c0e6852b065a051416a436b879e0f44144836b1d2d0f4674c8e20879f37cc1208247051238aa1e2c3ab05120cfa189c313052e0a2481043ab9fa638e411f8fae865b01ecc2d8f3880f70164c2d8065003e0cb47fe807b1db6507c389971320e214b483486cd05161b0c811907524860dc6014867c80f7007c16a8297051241c4811918505ba01ec72b432d85fa007c032818105aa00a41b881ab056e0cb219fcdf31d390c4e76c828b1d65016619f985b003e0b5418981ab109220fc02c815886e32fd42f785ed18cd0cfec2d8227803e0b541d291fb1c1a0b7491a8293044d0cc622084f28627616c18940398072162a197c06523d1099e2068e311ec106f630382d4835f3bbc788828f1e7d01f6007801110e1003e00788c28043099c21282d4801f0cbc17e807d003e06ec010800f037a070487b81ae80fb01f415a88a080fb01f40dd81bd066221444524331861e22fa03ec8bf061e06ec0de821f003e0b5429f8531066216ec306807c866323f42a185310d2e23ec0df81bb0d0240047e5823d1f0501f60df81bb11fa2fd42f6807c865f007c16a81bf0376048203fc5292925005ea5181cb008a09aa009c01700fe004c0ac43198356007cbf8808f00260c649ed95ef0e25004e0c3801307b50c66111971304390c5600f816b05a90c4e00f83a505a90c0625291552a1d09ae390826b05a9096e12d92ce85f71074b83428d851a3bba16ac445149601bc5728a4b00222efc0148bbd1496059c0088bbf05aa15a43ec8bcf2336481c5e842d5949660b40089281177d0016002807883fb07f442f422985aa0bec1fc822915650bee649801115510b561ff83e9080a0aae0088aa484df0ffc2028c1884af2e2c51c8ad717222e542038c9c842713c4b2841a7837e4fea0d2c25727ad000e0018139093213c421381a50b1a16240ef85830ea654340d381f0840b00d45b641f19b360a546af41a78e061994b1441a5800604e40d1c6bd02bb0abc16b82ac80071af404681390932109c0018e0902ba0abc15681a32d0a15fc23d88db06e20b9c29c8537093213c42139425084a0c1c72f84470df6046c90e41a38d7a04e4213849902ba0ab41578d5303462da4047821c83470b9c6ac415d9b121632001c00309e20574263870e82bb0234213849902721af423d8371000614e429b815d04da099c0528173004905762138499027216342bf84f1134e1d4a071c06f119502c60588feb1fea19047fb40b18162192c3228ffa81630f147f64079a0b219243279066800b191c328905e8007126421381390ade13c430380030ea63cc413081df000a15fc4d3400583d608ec14d8d3b1ad2358c04e975a800702c430386bd0a7214dc04681390932051c278842700065a1423d934706e2046cae4400384b608ec2b7829b1abe35d46b4952f1b2a17540ae85831ac607b40eb911b0efe1e0c69e877521da1d0407181c5045e34bc6c68003000a4aac1ba807882bb365423793371b2208145b740b184ca02c409c849909e2109c2248e5f03e25a14263870c8163023427886fb1b121264213813907a602c435e85390a6e5a1423d84d5268e0dc4057924e811b13c409c808c828714cc1e983b6822f4e3cb5e40e798020fdc5ff40b79dde3c3411e8f0080532bb4014409b861e0cd49b685bb092e089407a85c08053) (ReplayFast.packedGroup 6 0x31427c815b00522fd4186805908b90c3606284f900522fd415b830d070e0adc953805914210c3606284f900522fd415b830d0ad2470427a93fd00b2283a27ac0c509f215a48e0802917ea0ae4690430d818a13e40148bf5021e0adc0ad830d00b22632186c0c509f200a45fa82b713d60c341c3c059142508ee11d84f4802f08ec00b42d584760e1a0e5c1cb05a905d60ba82d48427084c16a46538e9e0b52322c98b05a9061e0c382d4834f069c16a417d847605f20b7c16f05a9007e00f82d48af315e416a43bd84760ef2081c23b0205190611d9558830308ec0c0463184761c4a152c23b054918a611d8e08835306a416a4087810e0b52312c7a305a9122624482d48abf157c16a4435886a0b5223fc47f05a9188611d90ea8c3f225416a4619930e0b52050c23b0141185611d89548c2708ec748401d84760072308c23b10dd183e11d91408c1b08ec7eb460b84765c4a304c23b2309181e11d8ff08c0b08ec75646038476250a224c44905a9180611d920e8bff08ecb9d45fb847644f21c7c23b071d17c611d915a8bdf08eca5745ed84764ee22f3d14705a9174611d93ba8b8f08eca0e45138a260b522e0c23b26d116de11d9630881b103416a45b38476556a2cec23b2acd162e11d930e8b0308ec86b4561847652b22aac23b2945151611d941e8a8750ac16a4539847647ea29bc23b229114ce11d91668a6308ec8794185830a0b52297c23b20f1097e12f82d484c3098416a41c7838e0b520e9c23b03a5098e13182d484bb097416a42ff85fe0b5212cc25905a9094612882d4846b08d416a45238bfe0b52284c23b0c21116e11d8612819708ec065426d84da0b52134c26905a90f2630482d486a7181416a426584ca0b52181c23b0605031e06382d48193032416a423384660b52197c4ed092601948e0868f29c23e2422d832f0e16012c36f93a707920d4a25bc4b705a9116e0328dc10d2656720cac19508b60b52283cabd002232aa27cc3a9186d13d60e98285007e4a82274c4ef0e21138e44c807a89b344042ce4017926e005a266cf171dca092c781422780b2089a0c3c1870eb512de0c38754834f061c0d34485830e12121e4c187079105be0c3816e8967061c3524231830e08c20a6c187029902660c380988963061ca4e448b830e3352244c1872d1905860c38160886b061c21a447f830e213a0cdc187033511f60c391f688cf061c8ea4455830e4822229c187096111460c3845081a3061c0684449830e57ca223c187278903660c380d8888b061cbd9443d830e1e7221cc187243d10360c395c887e3061c37c43db830e447a1b2c18706c90f560c3937487a3061c9484383830e48e21bfc187230d0cce0c390b08643061c8c64319830e48ca187c187216506ae0c390b4830b061c843417f830e151202cc059011e5d840c2831880b305fc02c982282ff06ac19a817f1132007c19082d50e4e2454187982307a2291c51d8a1b14920ccc51b437385b20b5c214417f86fe0dcc0d5801f02fd0dce0d5801f05aa3bac34a837322ce1a9a1bfc1ab003e48fc24c889906fe1a9c0ac93a70896158caac801f0ac6184c2ee80b705a90dfe00f927303560b54c0d80b705b2608a1b9c01f05aa3bac0658694865b00a409d8a40864307ac00f8e03030a17ca168c01f06590b3683a91b884af0ad41668c5484532fd462b85eb1895055e47482b5058a0b2c4e240cf963a0044512406386ea1712012c18708e611b4031911f217e0092030c383190a327c1fe8cb2809f033c0308497009d01860ab806100f60c0c12f88ea809f061c0ab8563019e01ec181825f00fa1a2402785d70a8a15f42c481e38412067610f8204809f018403d830304be21dcb04807b019e055c3448563084e0184181825f04b2098c2f496170c16176c11495790976019470682df0cf6095c16886ab03c6246c033804f039a47147b2404f81d2013a033d08d24a63d92027c07d00ca013c103832108ee067406f806701da0dcc8d294e30ac22902190c18708f61d0c0c690a883c71b4c23c86b3210a06740f180e92c7229a41908a4684af383403282570da60c04991937706fe03d4a73834329c50b460d994e484af2a9c0af813302723d92114d61700f60184181825f1c1a0b7c0ab8563019e109c21e96210a0611cc23882d102be2a9c369411382260a4c776415780c201ec181825f2371044e2748e82819f018403d830304be46e470680b38ac65cc2030c07b0606097c032810f00c208a409180b308ce12940ab815509461a6411282070eae23d416b932b22e6095c0088071022628fa059c22900c201ec181825f04b202cc06780510dfd033e181823b0d321d5c20681090cee049c83a803d05360a8c1128207019e343408980112d6d0b0683a875681cf019400880e7172102ce03d830304be018411483d502461b4c34c875705be0b84160853520ea04e40d1858d097a132c05942c180f60c0c12f822900c21b4c34c875705ae581c12f86d30d321d5c0848127007a08940918efd20ea04e416043d588e21b4c34c81f085ef07ac32f4229830e0f5424b806100f60c0c12f8259047601f436682f700a21b4c23886b3241241d42eb822907d20b6c22283da87ab018403d830304be0964b0b96072c1e1d5c83a924307aa1604a7443d58eae0a0416b83f103e21d5c140840d084e))))) (q (q (q (ReplayFast.packedGroup 6 0x46e40f18283027207120f1d0750a6a57920f0c0570397303457b8c0b17d64a9c52f41b9803e01940dc81b304be025a0dcc12507f60d4c03e81b90bee1aaa0dcc19d024a00c41fd8353037a17a403e801f0bee068c0dc82830282071648f8448837349640dc856909ba06d4b7387f32362324453841b980ca0acc53e41b580ca0acc3a3419d824a01a401883fb06a6097c03e801f0bee06740d181b503c21aac10482b3146d06d600f819d04be471492980e9040e08120d1c6ab14bd067603e83fb06a604942fb8069006206f412f801f040a08240f082a30316303403288cb18164954ba28c0907a606ca0c5c011080d04c64fd89ef07ea279a092c2d7006101a612f83fb006201f40348449003e098c33086732372042421282d7050607bc10285bd024a079c88e80fa824b019410e838b007a455c0088035023e45cc50e406987f600c41a981bd04be007c29a85830b4e168c2d28697237241d40d194bd08c900c61fd83530a4601f40c58069063200c432d858302621c8a018c06904be0fec0de83530a4600c41928756806301a412f83fb0062062c6af869506a601f423385950cde490c96c406987f6062c03481b50b12196c131825f0c7a00c432e85230c760f3434a87570bc23df470d8f791eee0ddc019854b033901a612f83fb037a00c40c581b90d2a0d4c29181eb00d20844092805f03961d5a092c20f1b7901a60f5807d2a6a54ecab0842b00d211444308125038506d612f8259036a00c47ab41b58062097c7c0803104be098c70d81b907f618f4696419d877e0bc20c5c18b0369063e18c8d6c8317007c12f86950316053c0ce8153043a17cc102418b87f6007c34a835304b2098c03e8065024606cc0b881c5031611dc082818f031a455c17c80fb061e1974330858e838b0fec12f83970ead062e12c8503031600c41fd825f04c6007c0e2831706a6148c03e845503c61124344867883c718f42d185871ebe38547a882091a5a3dea0e2c31b056106d612f80311ddd06761fd807d055a068c35b84488317164412f801f03c500c612f8757033a07b41fd86950bc200c42a681b5037a096413181c503161dcc3bd87e9051e521433682951f523fa47ff85d50676149a14ac3fb037a153413185e103161dec3f4828f0d3210bc32e829512663fa214acfe906ee3fca147c59107f6148c31e86c10b3615bc2b88295051e35c427f863a852b0fec03e84490d120e5c2ca825f0a020a549b78122838b0fec0e281ed0d2a1784018854d0c7a0964131843508ae415221acfc31c9e0274a8291432a5907160f683fb006215340da81bd04b20cec0e2877b0fd210d42b891130d82521433688050baa0a1c7d9443583da0fec34a85e10c7a098c21a84578cba156221ac28720490a3e1fd83970b2a164412f829526de0a3a14ac66f03c9067612f80310b22087c0ce428f8d820fec31e807d0b3615bc2248689024506760f6860683170714a828e2e80631a541fd825f033a062c01881eb052a1654aa2866f0396115c1008dcc839706f403e803d2a8614d49ca9423039500c60ce818b006210d4147906c886b06740c5901c852b0a1c14a901a806306740c5869507f618f412c82630bc20a1c71b90091f5a00c404e81c50cba1dcc9f590188063404471b900900623f421cbc1bd00fa10d41cb466f837a01f4034805f044a04942c68ea50cde1122092c015001210ec34c84a50249062e12f83e90b061a840f5954303151a8612f875707f6198434a863d04c617842acc559050e40520cec69507f618f412f8263033a06e40f687570bc215661438e3d0062403a0f6c2010373097c1f44031806215641df81c525c21de4008874b018106760ce83fb0cc23fcc7cc83fb0cb6198434a825904be07b4a1890631f8a178426c904d0ee606e20cec3fb0bd20674ae28fea833b3e6c12f801f03da067234fc3770a96203234ac25f1c191a4e03594788cf30d4c224830f0cf11a0e3818e8a8cb33d5c75082991f9516c67b18eaf05324002232c1970409101e01a8a1c87ff286c01a8a3887f70bfc02743978cde5212194c6af0a02019427986e72fce0b6c9798d6c864b01f418c87230b6219c2185c30f05f10846108845686133de483282991d9d09c623282710022329c58f92a7189909c65448035144d04b69188c1a80c301940308035025a30dc59983fb169104b60328271025a0ff45984271880e0ffc596412d80ca2d1c01a8c9e80af0c2401ac12d00ae490c185801114de1a4402b8053006a129400882ff26da056c138832914e100d616280348617015c00883250d06490c0ad82c9159e0c2c1cb86d90cb21e7a341c68300ae014c90c91bc8d071a0c02b432580a6015c00883250d22129492185bb231219ec8de8a708d230b2403b46838022490c5384325864a1bb402b80530306004416482c5148a490c359987900e1015e1598056872f137418583968cff034c0f4467d8b76269a331c11b12a1197e008897686c30d8496f4659a3e2190cb7b43218d5e01f434886890fa20c842d84607803e08120b1c19f269102c60b1860680f300fc011400581620014326807888ab11544334655857a29722b4ca81057a25d227cc5a72c7d13d671e8dfd0522396a22eceaf1fb20a448004387a702116a07ec0fd2aae03ea186c49711c1061635686b107a20614388415b94d6) (ReplayFast.packedGroup 6 0x9a44498ea480bf03bc1344057806201f42068268804b0b5c359813902ba007c00a84a52712475c2bd88730372017c0f28015802a009402b811101fa47d40b7cf652c6e5f2a088c18b0cf6019400f817702220d544ed883119521a3c65b9817060a5f9c0974111803e26c40bb801f002a19ec088816f136a3a120bbc01f00ae2a3c012801500623cd479c864d1e1905be20c81110ff21724204415980ca25945468a9502ee2a4a059c065002200d41aa895b079605dc518405782b20974128801f016618f401280150cf600c433583f300ae4db424b892b024605bc1c08de71cfd05be0328011006a0d544ad97210765015e0ac81c70ad60974128801f016618f400a803100fa015c0b08123038a0e040b78e72838b004401a8483143d05be73f8ded10320d7c73d405782b20054059825d04a207ac00f832300ca00c479c8e0b1e023c341a0809d0ba6015ca7e4159804a05bc10f82250062610c369866501e211a42c4815882df1acc3954159806209a432b95e48287351c1438d4a816702cc00a81332ff102ce00a84a50dee01f42068015094a1bdc012803100fa02cc1128269011608cc4a840b3802a129405986b302724e2410a815c81673d9407e9741003e19f4059810b8316072a07ec025002a00c400f80fd0ad6071c08584a50dee36b40a18399317a056a0a1c4a500fa0bfc1ed950f0dfe1104229410b8cf601940a1810b238205640c58a5f022226c20acce7d1cfe39d43268c37137a10dc20c82c7151d042e08583811cfa39fc73a864d137a141c54788311649050e03e8123263e1a3c220814302b612041cc8d510665050e24b936481fb00541ee40258b7616ac36485b5002a00c403e801f004a03f4093814302b20c3c16b828124b6056c79c827f063a117c1e38229254e0c7a0acc67b1dfe06720a1c1eb00623d9416e829b29ca3c0479c9759042e36d40a18ef2824f00c403e81231bf6389416e8109088218944a840fd8d8e1b2407e963702724e2410c815c81fb1b248ee918b0eb1009607e8015004a0564bac8e0c804b01f42d585b5061e03f43648015004a11041ee81c72eb2049c0829092804b1bdc03e97f9011e56fc09984890c8a009207ec0fd0b7616ac36485b5002a00c403e816f02461a24220817b061e069c312931f038a056c7868d511e72177cbc441c58a02177c9ae416f802a07ac018828d04a25d6410b850b1cfe39dc6d08e7102de39ca0cec10b07023a12085c065002200d4515895b23960eca07ec5b505fe460200ac065003e06cc25280150d6604e443680fd033a224c085419d803e01940d984a5002a21b407e85bf0b7616ac2da81390d6600c403e806108de067417f892902ba0c3c921810b03ba085cb9b840d0662042426a83e907c6056c0e1c1c30c92193c83741c3a0c2190c831419d803e01940d980150d6603f409c80f3021700c432b815d042e09a2030c065036604e423d84ff00c210846c740fd803e01940d991f50029034e06980fd1fa60a2475440fd81fa0a24755863f1d4d03f67ea863f1fa1034e06986430c9a3b4c144901881a7034c1448ed10c8e3b5a069d0170c8e407a034c4a501a601a200ac01f05fe01940d98645002a023c0ce80fd0216094416e843d1c1a4f6c344881681fb067417f801f00ca06cc2408015011e129403e85012fce1b9c357935d05b61b4c31a817b11ba1a240a8825d06520f9407e419d85fe007c03281b30902005404784a503d600c403e852b0dd608d48c0810b0a025f9c24586af05ae18b436997b702a201842a784211bca3f148308f99202a05be14f814380aa1162085c01f00ca06cc047814703d600c40ad832303c2042a08fcc0d17d62bdc9538c0a8217411c7e08fe51bbe193c82280f301da392c73594032abe250200ac01f00ca06cc04784a50b765d0433e822504a215ac059801508ee04cc0a78137128e3d9403e85bb044a071c1ed801f064607a417c872d09824d1a059c4a500fa0f547ae867e802b007c03281b3011e16ec11281c726a2527cb1b810f0ad60974128867d2e8218f4252814703d61b04018807d002a449c09382fb0d1202cc2c6817f02de173433298430c2e0fcc191810b119609c408f90691f8e2064827411f823e09e46e78fe9024b0dec435411f8f2a1e4440587870b3e08acc428dc903ea3f0a085c8cb1c7a392c75d829d07b102ce26384c907ad005604785bb044a4d442b5867d094a005408d80698e5a07a2018c065003e0fec0de8031033a521c08f8143024a3d9408581c300d20bcc0d94069806206740928f65021601f41fd81bd290e1b0433984490166125c2ca80690c7a097c1318e0b1e6a3bbc6a881f30b1a3bca0e1c031033a04941fd81bd290e02cc24b859500d2097c00f819985ee0812092c14300fa0fec09281bd00620674a438673089202cc24b83970b2a01a412f8065003e3bec0dc820503665d120a1c11f07f606f4018819d0ce601f40929487089202cc2ca806904be007c28184970ce60f840a18f65021607342c680e903fe088410241438a063bec0a08198823f0fec0de8031033a19cc03e8125290e0b8422480b3092e0e5c16f859500d2097c00f96370212110408f850307c2050426a80d70285047e77d8065037208140d9811f007a080a0dcc139055e247c0e18204833b01f41fd8125033a01a4018825f0372)) (q (ReplayFast.packedGroup 6 0x9e40f085d708b60bf40b541e184e2007c13c828f03a60034098828d050600249b382fd05aa0cac13f8ecd00ca08a404d81e10aee082c1b882848417099c30e82891c750786138801f04f20a3c0e9800d051a0bf416a8ecd0136085c105828503c1082e098828f051a0a0c00f827100124d9c13c82fd08b61eb4766832b00ca026c01490df054e112c16f820b09e634d469b90fa851f026c1148314851b09c42aa801e8507007c04d822900f605aa13fc7e5096214fc22d42798ace09c6114809b04db090c00f42659aba357c26a42298bba08a400f978d1132116a114c09b0ac6159c00f8db903ef0b743ab41718a1e0424a0841318262177400f81f708b6158c2b3817105ba06ba0b8c1310bba007c0fb845b0136159c0b841f7803e04c42ee88992f1a158c2b281f709e2001c02c84f683ef04c444c801f0bba5e342b1920482e302e400f41318262026c16841318262026c00f85c1007e05c4080860f082e03820b8c1311132007c2e0800d0ace0b5422d85d9062205c48e298ac8263007c03d816b013704c4077809b066d04c604d813083df07dc4bb4131875200aa04dd40f0062016429c809b05ba20ac745409b8062016429c940f237201ec01884e305aa016429c940f03de58442b185d90bae08a418395790986026c17c832b0519026e01884e305aa016403d861303de58442eb82292e22125c2ed8321281e0b5c142833501361acc07986d300ca14e43098131237238341968f648263184429c8065056a0b2c132833501ca0fb4a9d8f45026200a44d7426586560b5c146412f80ca04bc53441ed8bba07b212cc2590241098e310800b1781097e330818084b36244a07816a849f06f43d8423b86fa0d2a04cc885099e18ac20b93210e2a0ed404c4229883a470a10fd35f24f61614316837e8433136cbd34211a4a603a48e2405b80b6297a104c2c9112d080e1fa913683f3067c24241f580ca13a20bac2ff02e907ce127826883df17c401841ed8472007a0e0c1c10ce605fa0f4c1f91231079e03e847e81a301f40684099813212c20d4c2ef0351078e272815a838f05ac13241c5857e014a0c0ce1304d905a6187917102fd05762bf913e827b130419e412589da01949e1888f2c5a439c709865281a713e431d405b8022016c53840b99e0604f4702406180de28e2004c5450b8e00fc05c80d300c200246d240618a8a02e4002806130ae474429d85c700161824092860302b90496069800500c2474429d985702821b0405c85ef03d61eb430485450c7a16ec16a83c51d863b4429b84a71cb9034e002806123a214ecc2b80b90b8e002c304828901a6180c11c83aa81a717bc3d680b902820014030985723a20a2406981490d8207ac31e85bb05aa405c092900a81a7034c030c005060601ec0a085450012125c05c85c7007e002c30485ef0b76088c9b6853100c20f12069c0050172171c01f985700123742030c2170b020c0433280d317ea0adc4de4005817218242a28703030200142e883c4800b060426884c509960bf40a086870d1e1c1438180b90b8e00fc00586090bde01942a2856b037614c416e806126860cfc10b81df060205fc1c0884b0762071c0b48421000906060a087050dfa1c0c05c86090bde15140c0853105be01843598857042e1b4a0c0c3c503020b8c26a8d79051235020c0cd77051234fa0a0c0b90c12171c2a281412bd258441c7800b02bb08e41e241418172182403285450cf61c0c0c083c502ba050417e8897062e32d40f28a91164e18a40b394b31959060638286fd0e0602e42e3800b0bde01942a2856b037619cc29882df05ae432430296b108d2437c42b891f042e05fc1d881c70686622205cc5c70c1217bc03285450ad606ec2f481e306d602e4339853105be0b8410b81df02fe060418181e70e0a432421386052d6207120f3c1810ad617a42a2860903c60dac33981bb017217bc29881df02fe085c2e382e105460b7c01f87ad00ca0c0c38293250da611840e2c46310ae212c1d8866508420014062418183c615ac2f485450c120dac29885ef00ca0bf401495e92e621ccc0c0415d8b8e002c16e82d92c2a08e4302942c8283171c00582dd0bde151415c8141042e1604069866517ea490c0ad414185ba0b6416482b900ca0a9c17e8433038a29cc3148b0b2d2e313a05cc5e90c1215142b5836b0ce614c416b90df00c202e430290c880c31514339856b0b8e003416b853121be08ec2f7803f044619ec36385bb0b7e05742368477028201840cec07b0605018617e860500c206720f2ca9100de32d20f1c2dd0c1215142b0824d03c338f41448dfc839b38a41208e568397382c79c824d1e19071e33584910cc900260e585c7007e00240e385ee83971c0c28441c78e060e3c16a83bd2b1a5c4439981e8828b03bc0a240fd81fa18320e2cc5100de29ca055c011059202aa0dcc541086102c617180b082ef17fc07d41438e1203f6278861480e3007c07e814300e230245e4801f24aa2e8434082cf1962278c3f9904b021e23b4b4841439522495454a40fda48601c600f8c0905722faa01ec07100222e5c56b8b79254e2e62012c015094a04e408886b302ba03f49c491d7004a00f4a4f81431d4903f601881390d66195c00a84a50222007c02f80fd1a4e0812088d633134a057a07ec13902ba195c018805f02be) (q (ReplayFast.packedGroup 6 0x142529351254204d409980151eca00247064005894a01a4027808f00721b1c112800502fd00e602780690d5a1acc83a81b100fa1b342df85b502f60f4448280830986041c38494a100623b342ee803881071b342df807d00d21ab40d8804f0b6a0f440bd86af26ce023c9a682fd0d6641d423a847108d60194c24808b010603b421097650bc60f5a041c15b00ca020c0a480352dd20d22045c70721f5020e7e781c30bc60bfc31881430071013e03486ad0d6641d4238846b036201f402781530116020c1ed80dd0d8e57948e8856b088205a40da40dd8d9a086c3ab404f80d21ab435990750d5e06c4252807d269a074c9b386cd033a056c02785b5003e069c3ab8049042e058c0f081f901da070c31b832301ba063a0fcc01f0d9a16d435681b1034e01f423a95c305d6063a0f0cfd9051640020e9c069094a1b1c112854502fd01a6252936f0d9e074c034819d02ff058c00a406980d24dbc0e9804f094a1b3c03e81530116020c09283db03e60b649638335025b0c0c00a4069811e543c2da807d0362074c25286cf26de04b40bf8689033a097400a821d130601a2096c1d3094a1b3c9b787fb033a04b400a41d3af6e1294367935329c23d340e998490a6600520e9c08f2f6e1294367935329c23bf40e9814f05fe1c0c00281f30cae4f6a0e9cefd094a4b049a48015000a4f6a0dac10509321bda0c7c3db061504f657f8035180504de3558a5f0caa06d2096c07d03f104a6096840a822f004409d81d3022e078208ac3810022045208ec2391bf618a47a64115806a256c08a83b281ff129409a811080d75c9425684aa80bb259403789da805f0bfc009401b980a01bc52f4013841200c4009875705ba006c1f782688037004c3ab82dd03e20824018802f20ea19dc213810900fa09a489d80c7081a12641c18137225611ec00d84d2805f004c3ab8209021200bc1518097003e455c0cb821d040900be3ab82d705ba082408481f1006200bc04b8427003e01940d98139093258d423d806b00ad00be93182568027004c104867b0aba46043388699123643c434b8441087602f402e80ff255200c403e80af005e04e408282ad2c4e3a92017c01f01665bc40174105823a198a07fc0bd041200c400f807d01fe134c0578317023a046c4a88383026e04a207fc01f0b7a04f202ec0130aba43c410486990876110448d9611272a46049cb916102b602f4104803100fa18cc02e823107d2070c1c684a901fe041489c826880bb02f400f8317012a5a249ed4013841201f428086e72486464410680130eae15748b286992c22246c9cb8697088210ec259818f265e341416d95fb06ce10e402e83df0741004e10486e7041a490c018801f00fa0194133855d2302246c2fb8697265e0b6416d8269002609e60d983dc84cf08243738757041b042416b95bb0e4908268dc855d0062383487887050bcd04b640a80c0822f04b40b3811683a72a440e98cac815f41ec057826880271a64280830300fa1264086840d002603bc09b968904120874269401380fa004c20642098d2611ea0a4c355080a033a03ac2092e1a2a4202ac0330aa20f0c86e402f80ca32d4038848e804f0974018825109ea0c4c6fc809d2aa21e2c3c687870e7e1d2c0178031062609446fc85d304ba13d404e975908ba01541458da3041a009c13340558d36009c05f83c107861efc39d8ec4805f09446fc825d09ea027401883132eb21e94017845d052e0a246e9900d041a05244088075042e01547c8426781760044a7e41e5862613d4126845c83a7004403281e503a62c9a12bc2dd227607ca114c0650316301452f89eb15ed07367d38253039a08a47244253849a40f40049071047e3f2416e828b204506de36c85eb036d08a600482dd1cb60a2c71e420b89aa099414c8d4283c301945918b2714424f841d940af815e43020e9d231196906fe3d4880081631b8416c82dd016106c6252871e834306ec0df802082af59cc26a4151a12e1c942eb8318827b04f416282c905662e1209ec2572e162e52030c061172104c681182911db5029605280ca824b5d64369407f824a0ea403f4125893a04c40ab881300ca140427690e12eea5dcc09e84150dce0684092826b26ba194c2f184fa80ff5f6c03f413d893a42e4079851480ff490c03f849d082a1454260935d0c5e56dc25e90d50262055c40986af00ca3774b98813d0362060407780e502a2427444341b180fe127420a851509824d7435786d3306212f4280934f28825d64b3780fb07ce11ec095845f00fe60c424e812303620c140988157102600440e98b2507660f1c16182531d85074e008815727421dac2d081d30e52605c65741d38022001c4e984eb13c101fe373813102ae56dc9ae8d0500fe1a720d8c07d07e1055e24e95b700fa04c435780650db613bc211935f0d0e57f42928585096d04c68cd86af057e60e49218156825f178c332409b8cc23cc203cca6b04e6297a003c00713b200444b640298452026c00f824302620a3c195809b0452078403c801f05aa082ca428509077a01f42b381d30b6e1eb418785f700524f340038639047e0f3a014c00d09860be41428029025d01e60d8801f05fa22640e3856700f2074a105c229003e082c17e8258841708a404d801f0a12082c121855500124d9a105c259003d0786114809b003e) (ReplayFast.packedGroup 6 0x2bc00080b30c9a194483082750f2208b405840b3847e00c404e90690ba653f2000c23f006202740088035056602cc83498530f161e34398874b03aa000405d40b38c9a15cc32883bb20c202c60758e6c815f029411f8031013a02d40f59759015e41a4a7d85731cda02f41178521016602c40758518817b1e2c3c387310f22075c1598276816715cc059827706721e5415c880b03f902ce00882c90566076c0fe40b18126439a057c0a5047e08540f59759012e614c3c5878f0f0e1cc439b879104ee0acc0eb851f013253da052c23f0062027410a97591f363e7432685490ba6025c86980998ba6091c1e090e72a020dd482e8f9903d23fca04bd759048e07ac10a88191fd2413c7cb854930a61e2c3c3880b0f2207f4164827681070a5c6fe4049801248d475b8a4c803300240e68ffd039238ca009cdf909ea08fc22e400980120bfc004825105ba3834004801f00920b640128083003238949ca82dd04a2004c04b821103b20a9a04bc00905b2007c0128019062d020e00c8009003e0b74128806504f1006604182d9012e01f4004801f0092009434c823300320412041c2dd05b2020c04b807d0012007c02480250d3208cc08282e3021a09448ab82072c4e081204bc00905ba0944706408385b2002400f802500921a6424c8009003e012416c80250d32109c9ca8251002657940cc40798066200486d80ba80bb366c13282991a890026041805d0bf6020c00480790749020e02e804880f30174024807900ba0b64012942d034901e621380790e0a0294a348463016101e6181805d805201e402e8009044d01e603c8141074a01e417e9611034901e60fb8049003e0bf416e82d9066a067401381e50c16199400f80591bf6160202ec04903ee017400f82dd0d9a182c0f2405d803e3b84366404983ee0944024852f023a0c0a024c1f704a2098c02482dd04a61172024c1f705ba510427a4025afce00560248011004a005403e8005073a0c0c018805d00f203b40c8818d01ca035c06d81372f560b7414081f312a201347924079802a00148e2813680bb00540029253026d01260d18014804b0174024800500ca009400a86ab08be0b1c9a1896f12da259c9b5896880bb012400a86ab000a218a024c025002a1aac002806500ba207402482cb00c1012600a86ab00ca001402e8a8d056e29cc9a18a8526d62a1a012c005002a1aac4b086ab0f6d005600280650366005409181151d09005603c801500ca00140d980830606009477780971d0a0a640598158804b00c479c8811221209447938e0b11923c0200ac065000a06cc012804923823a141818015052e3cfa012c065000a06cc01291c1025a044a012c065000a06cc77781eb092e10bc0128f2729c20c0c018801501f23ce40d783c32276382a03cc497085e019400281b300f2043c04c81eb0276012477780251e4e5384181803101f224cc79c840107863aea024c065000a06cc444804902123c4405785c7002902be1458f3e813301e404b8ccf2c661b3204bc065000a06cc0418303092e025c13c8005024d025e03280050366025a041c497000a1a3c27894e1290220440d7407980ca00140d9943d000a248a02fc50500fe04ea02bc12f04d500f60e68fe2804f503c77092ae804b110c21f9481035d001602f8005004e015c0128059060500162528005004e017c09c8111007a1a3c38182dd05ae07cc53d83ef2aa9017e01e8027000a3d9416e800d2c02017c38182ff0c2607ca02fc03d05ae5f9c02b80590215015e01e802702da067c0b7403d804e0014252807d007a1404357950f0aba111c3738d6d05b60b648c880570d1e1c14381821f05fe1f3496b85ef085a07cca50837280af00f4357950f00fa009c2ae844705b635b4373850100b200140328303230200c402b809902c2188c27983e509aa214c05783b680af00f402c83030062009c357950f0aba46046b68617000a01f422386e723220b6416d932f060a164428084a500ca1714553805722122044088813f025611dc96b83a109ae0fcc01c87710a1a1fc4867805f00f20ffa02fc0112742102406785cf1649015e01e86af2a1e009c2ae86e7232200142e28059060600c403e844705b235b40f980c900ae1fec453863480af00f4357950f00fa009c2ae844705b20b6c280810d2d12015a01ec08300b2009c33d80050e7a02f401e805f01ba03fc26084c307ad00f617f805904a20b6492c88510079037605e82ff000a020c39e8059004e19ec02f80ff2c6626943a9803d0316297c06e811902790376c418da880bf00c402c8205032e017c1ee40bd80b2009c00284a50bde0c0c34787050e06037405e81070c2a10a2083c07d034a02c411b846d085a224c1c1815e817b009c00285ef017903760028059004e17bc18187030749020e02c8027000a129435991f502da04e415680250b060c0caa1953b0d1e1bca013c027003e0014366860124fe1ab485782cd003e1b343008756804f020c0138756810742bc2528083004e46e2041c71920e9009e01390af000a12943669757001a1c6a034ce570c9a394a027d0530c9a413a01ccffd1c663fa44648fa8804f00e418180050d9a333c0134039800a42bc252927f0d9a497c3568039199e0b0201cd37702be5d6474582dd028a0bfa002c4a5000a00e4366925f02be086c8dc4039811e)))) (q (q (ReplayFast.packedGroup 6 0x62f4bf386270c46474c9b286cf0b76111432d804f11ba058407081231c1a005c08984f305d10386367804f0972038470694a101f9038636780ff2c8a580409280e101f50546bed84a500fe051600f8144818b007c5f540b3827204cc1424065803e232a02ac01f002a24d402a801f05a6081202ac08f004500f600f8a5e8057031400fc01f007a019407783a90055007e1388055003d01a602e805580aa01a4059414d8b3a00120a5c1552d96053c2c6400180020d1202bc00100ad05160008de0828700040d04141800205c209fc001029504f600081568173000405c41378002097a09ac0010e2d04c60008542825f00040c240178002005a096c001042504ae0008186825300042bc412780020532090c0012f75047600081a8822f00040f34115800205aa089c0010c3d04460008618821b00047c4410b8002066a084c0010329041e000826a81fb00040c040f980023db2075c001038d039e00081aa81c7000472140dd8002360206dc0010e19035e0008e3e81a3000481840c780023f6a061c001205903060008d7c817f000438840bd80021c3a05bc001206902ce0008f728043000401040b1800235fa057c001205102960008d2a813f000417a409980023f7a04bc0011fb9022e0008f9281070004720407b8002372a03cc0011f6d01c60009040807b000400f803d0b82002c0f6825880db093402140698496010a032c001066d00f6000803d003d01860008f1480470004011405d800224c2015c00100550166000903e80ab00047f1404f8aba0702024cc2907f23072021c001207900fe0008685206d00e60008db8806f0004278927510ae05f46ac403580023612018c001207100be000812080530004a6d4027800236c2012c00131210066000870a802b000478d401380021332004c0011bb5001601e8001800a000400f80092fb60052004c0090002007c01840098002007c03280e3000b000400f8009004a0c141148001003e01940048005036616bc012400980122874000801f001200d452f40098002007c03288cb00220004038801f05fe20d2000c001001200642db80388013009c00982d7004a0b7c00083030dc2002403e80190e0e1c0c1a7955d04863d9c04592fd015e159cb75800b001a0544bc6947100da045c02d401980020062009c001004e0c0c00c8703002500060008029005e182401b803f08ba01841208130807f00a40138303005e18243d6844d008a02842f6852d0c26002416b8285004a0f84921811700b63d9a01bc029005e18240048fcb052e3a82017c001009100a60008611004e0c0c370800900fa224c02180fd0c2a14e41ed84bb098a35a46c982a5048a0992000c0270606503c381800103e212ba000c02706061c0c383940f0dc2002434180010cb247cc16f94f90052029ca3883cd005e00fc07280f3061216c411e8e611eee3a5404f841306f200dc3a8403f804e0c0ca078703022500be0138303281e1c0c00486591f0608f42d8402980ba13541058d9880270024009402780b201ec0148227003214e4013802e80635b345364001800236fc6d482991bd500be00f800901aa503ca724001800200bc077804f007e00ec06380d102120f72017c04f006200fc0178f7f05263b6a017c03f1c1a013c02a800900d23d5c7b182d71eea0094193802f0fda3df43c3820f0da901a602782931d5e08040048ea1007e383402a82d71d7e0094193802f0fda3b543c386d4809f00fc00080ef009d00fe000807904b9000602a8001001238a404b803f2eb238cc0578e530062395c03480991c3a0854b008e5b0d9a020c0dc81531c1502662e9820f0ae602f411540978002386c14982871bfa38f408491571c150156004805504da015400f803f015d015602a801f00f3503c00480ef01a901860048fcb20e2090480040558052089a024c009246a012492b404f801202da01cc009048600e2000c001016a00241218001016a002401cc03104d1000605a803f2eb202bc018800103a258044088547012e027401c80790ba6015402780610a3101e604e906920a60d64830806181ea018202ad0011fd201543428078809f174c01880c10e921d343d487370bea029402740619e1a3ce479a8f270ba6193401983c3018500e604b803f000207442a388112c0202d405780312eb2026401c82550a32013c07a81928073004404e8031003e019401c804f006602fc3a4874d0f521cdc1a68351085e0294834859700c2039a052c5d30c9a17e48364039806202d40048038813302d4bac803f015e007c01880011022004405280f51e1a026479340a58cd6146464a40998022025c01f8001102202d40578031006602641e1851901ea3ce204cc09d220a02fa04bc03f0002074429488112c0202d405780312eb200247e38fc91f52025c7e58fc30c9a0264052801101d639942a988d11f0d029606081290e921a140df409980123ea47e380311f9219347e1801f1f8a19ac489869e800302d401f80af00625d64004821500023f1c7e48fa91f0e1934a7d8e6501d23c0204bc009016a00fc05780311f920f041e18fc52a023f0a000c0b5042a07ac01f80af00625d6400080a51ff23e3c7fe85730ba6025c2a48099077102be2e08018814b08540008f8f2eb23fe42b981eb00623ff4288864b1cce03ac7f9400183d65d6411f8031014a) (ReplayFast.packedGroup 6 0x4492181590db25b540b6400380020044001855f0b5205a4165807a8007004400780010dc204b403b82cf000605a201cc01102c500d62e5802c805f16fc016401f8d460d8c2c9848d0f9648b439c87bd0dae038200cc0010a25004e009856d21ce4d3c0dd8001102216b40954013a1ce15b49a781bb000204ac02694bf092a006400980051022088c0ef819280330004347812f0da10026004815a80270014026934f21ce15b4a5f80132dd61a2c24a81bb0002057c0428133016605d44a84013a69e01342b694bf0ea6439c48881bb0bc2004c00c801f017d00660a784c70dbe013c00c401f8026053c2f0934f009a15b4a5f875321ce125448881bb0002007c1c896cb0256036c263858c803f4d3c0dd856d0002007c0de82610026053c08d804d21ce2444002802b01f603640248d8f000212540ae812a803f06b4009401982960f42009d34f009a15b4a5f875321ce125437b81bb269e04142f0804d0ada52fc3a990e7000a42b42398013003203dc05480ac80334d348a5807703761b7c36e83652d71004e026856d297e17840008261302100160028041002602449714013800a00640489806800b001479b801f00f6004c07797448027001400980fc803f01f400280410002024c04092e3025205042064013b00e010400083c9297e230400280130d1e024c0ca4013892a52043ab4005a1ce024c4084001802600140778000800b00bc002813f003d00be000802f09fa007c009800501ea14542308044805f00bc00f8013030a140c01a402f803e159c01c8000802700bc06a802f00d25104009402f80d20004078803b04b600bc2b385e5012616cca81812480d3072c05280b8806b001401a80458206045201cc08f0c810096155817e803f02f4002c03909e201a49a78005003e0094022802d00e60ddc06b806d018d01ce04c806d01c501160028039003e000425f84ef004a072c07483f326160124335802a804b00e4012401f800a13bc00f81350059007e03485b3007213c49a7800507e613bc25f80451e1e4694015807700924e1c98591690b1601cc00f404580d2053401cc0690e02001401c81151e62009c03b809b022a0fcc0bb403980d2159c380800509de12fc02280a10072009c03b8001013716cc090403987e600ac29283ed0091001604d8039016a001201cc09b016a1c0400080390ace16cc08a86411e624d9c069409b81360004078803081373944002811500721c0404d8f31004e15dc03b407381ca041a02bc19714dd009e0658057014e03043478073005a4dcc05185bb30864abc07880268147015c05181108197029c06080690c120012060c019014f06f403480a5a81e098c08a40a38286034400b80190d0e1a3411a9441034e11f494e866501e254640ab405d894600b202cc22502a9007e0158113003d013e1b28675072900de53280110215007620d802c8013078c0088190800303040d58001008e0c1c2b294f9092a0074065825b0146029c01b8009009e11bc1b4838901ba49d40d240378a12155c1e88036809f03040d58001060e53e424a800911ce21642ce805c801303040d58001083a0c1a000c0090002008a024c26f0091000600481ab0a1200240d58557009e56d40d5800903520004bba965c809f013c004802b03560304079841b0a1246dc2ab802d00ee59742c9889101f1013e27e8009035603040dd80450ace013c079841b0a1246dc2ab978d019600b40d483d104fa029483d404f818206ac2f28009005600040d785ad0afa00b402c804e835f000400481ab035e126c24e965c835f06ac00498590a1100260d580c1001200b420e806900023c3c2ce41ab818200960349441004903060608004835313bc01141a592b2116a06ec4c10bb20f441c340c1834a0452052c0a501820dec06e41a5834a3cc401c41a5834a06a420e802d00d2439c00441a981f6162c33441a58ab617742ff80fb0cc25e3202cc0310c9201620d1d66d0059009e4468026834343849a74135829210040324009801204d2000c3a30001067620e802c827f03ac124813f0205066e07e961b01d506661b3802c80e31a6403840e18d8a17a40704189893600b2091c3f30806048a0bdcabb002205ea0a4c18902d90006000802c803f007c0a44075803e01d20cbc01f1069065600f81b8819f007c067405b803e016a0c9c01f062d064600f827a831f007c467418d803e0b920c5c01f05d5061e00f8d0c830b007c0d94181803e326a0bfc01f191d05f600f8c4a82f7007c6534179803e275a0b8c01f138905be00f89e282db007c5ff416b803e30120b4c01f1361058e00f8af682c3007c1914159803e30320abc1ff044201ea092c125005905562ba807a8217007c60040d3824201da02bc1bd003203f402b89a5308603d400a4057837a01f40688017021616ec127805701a5042e0de810700fa0064346868700f6042c2d181a68217015c33281fb0b12042a0a9c0910059054610194990c7e3842093c3a30059047e00f811e824b3cd479683771e4d025604a802c8007000c095407780ee03fa091d387005902f637080bc8227007c0bc40ff803e3022070c67b03e900b6016801f17f9034620b81bd024e199a03dc01f040900263308008809f025c03d8379018d006e00f801a8013034400483790061005e03e815109c21abc03f850106de)) (q (ReplayFast.packedGroup 6 0x524014802d014630a2019c0b700f2030c041808b013a00cc26c8745010100f60a480630092010c37680510076177400c802301e201b4075821b0079018e0a480890d9a19ec047883b23da018a028c149011201240288042814f029c00ac19f0029029e0298010813302640a440a580ae46dc03b408980ca00a427380771f621fcc8d8808880c7026403240598332018a00fc4fd093a0164b8891888003000401380568017007c005403d807a002a00dc01b00150026004800a80e701cc00540a38246002a034c0690015015602a800a81430544005409b836e002a049c0930015026610c800a80b30164005404d809a002a04ac2a90015008e011800a808f011c005400f801e002a048d4d50015023eaec800a811b5b1400540218042002a00cc01900150226aed800a8027004c005406b918e002a033d51d0015013e8f1800a809709cc00540498bd6002a01dd12d001500b61fc800a8057100c0054029880a002a013c00b009600a2006c00d0017002c00a402582a60512005c01100161a4200bd24300f9002e016807100d6019c0138057033e005c02d81610112002c01d817b018e00ac20080ae8017067c02e8067002e067c02d802700ae01ac0448025047601f4033802700ae1374a488487001500960cf8067004e015c26e8049019e0094027949081131374037814907ee143402e93d500f901ae921806f2486019c0168071033e016c013894f00ad002e0a980c1001601aa027c4870057054c015402d8292019c2828147030a5f6c016804f00ce14140a3818524a6037c01b404f804e015cb7387f1239e013a016c0670a0a009c02b96e70fe2473c3e38147030a5f6c016876f019a494c027c07d297601ba016c0670a0a009c02b96e70fe21f1c0a38185017a013c060802d057a01f2016d253042203341b0802c810b01fc03740678022019c032406b818201aa031c189013500f631e8062805700f401540098c7a0022039c63d25dd01ae05f802a802f005c0154027804e00aa034c63d0335015631e805480cf071401540598c7a0c32026c63d1145012e31e80a4804718f401140478c7a153a010c63d2f7d006631e9616802718f4b03400d8c7a18ca005c00300b10016002800b0122023c001815480170014047800301220892002c003002a03cc07e800b0096159405180eb01da001400c80130dc213c4006810d01b6383414282e700ce02340c240198006005407980f5026e0162005c56506b50016001801900d200ac002800b01fa008420a80c925a603cc026400b8032000c27784fd0aca0d6c051800b008e012c21380eb229e1bec70682ed05ce105409e40698e5e006600c841f005501360ab92c30731006631e8057000600641ad80a3008e13b424981088033159402185eb0291004e07980fd0aca066a001c56d009a0d6c009801d0005004e0d080039022000c026856d03764d3c1ad806b00e6004c01180850cd619a4016806904c2148c0cc80fb011218ec0c785f6802706740114003802614f4408856d009a0d6c00c80030bc202543668076812b20442b6804d00320d6c00185e10241000e04a92a102be11e43698002802720442b6804d06b602540098077005e1b342f0830080270b2400980570d0220442b6804d06b6025400c81bb00ca05b415c80c525421784430807504460214048802b080a419203ac1dd03be0f6c0d380e705420472001c00300e9024e00181ee80b7000c02d4081800602ea03ec00314b901c6001896080df000c538405f8006299a02ec003143900f604080930169006602e84990141004601e80038006006403e805f015201dc008806f00061ba400c405f80060064276849309fa015c0c6814900e200ac2f5805f00ee576c021883b11c2583c3b28bee80bf017c0014071800644cc00cc01900e200ac001801100be01dc44192650fb620e4aed816c80e3000c282813b00ae000c03f807709de0044bb9806f859e05a200cc0030a0a004402f813b0dce00640c380708037186c00f4003802205b4037801102d205ac00d83f3080a10041fb81530056017401b8199013200b41a3808101fe000c35a80b3269e0ebc02380a700ad006e008816b0036000c35a401b802205ac00d816309be14343f9875f02324df2037c06500de051c0a2406980d200b2044c10100e602241ad40c7882e00aa060c081005502e60c480b8817f067409340bd833a00aa05cc01d0a2d02d60278199005902ce01691a9013102b60cc83ea800701bc00140a98bfa0cba053c00102610296000850881470dd41ab40a186ea0d72016c3a70059026e1cf802c81330e840164093881e00b2048c3910059023e1c9802c810f104401640858b7a00b2040c5b9005901ce049802c80db0e6c016406b892a00b2034c3690059013e250802c809305f40088a76808b05c40088962808305e4008896a807706040088ab08073197c0b7400f87fa0e12001c0030022031400782b900ed003e008816300060314007811f02b2009c035802b080a0522007c011056e05a424c882d002e015c01581cf02d9000e0018057001e01dc008925524860562007c0390006003c008805702ce00ec92181590db2170c0b4816d0272125c3598167084e021c087859926fa113c243875d26f200b49568036807700e4001800f0a0a008c0a2801502e6045a007c05702ce) (q (ReplayFast.packedGroup 4 0x4c03b4033882a0032001c0030149004602a80108063000c02b402d86da0522015c091029100a61638010804f0aec0084025924e0522011c04f029100869b58148803f0eb40a4401d8056052200cd081002100360a480190019004e1648010801b052400e80ad097e003401a801300610036006805c803b003406f805c801b00340a48019805600c2006c183001a0094011401380520192006c00300ae13bc0d1814900563cb40d680030022015cada80aa80070524010800307e600ac0c480130a39000e0a4804900861bb400c80210006019c2eb804d001a158c2b2855b082a0084ace805f00b20524010807f011a01da001c0210006159c2b185652b3a46e402f810f007e052420a801d014200da001c1490022000c0b284c30042139c00982c900ee01fc28d806f082a1b6401b80091a9a0252009c011003e0082001c0030dda004c01d401f835a014a009c011014e1bb42ee85d900260084164807700fe127404f818b02c2007c36884ed0ff5000e3768019000605242c88021082a007401b807301360212001c0110dda00ec2ee853f0026008427e80270162025c025802d000601ac0238032805b00440258021004e1bb403480c90c0e01840d680ef00e2087415e807500f900860a480490dda010c01e80630ab6008403385db0062) (ReplayFast.packedGroup 3 0xa40388001002a0172000c003000201c40328005002201da002c00501321fc40c1806f00b6002438e4005802e00c49af8617094a02643f887c7219e006401384b500f600dcad6802f26c90006001800100620034002800700ee5384032805f001a021c01082970049001e00880648007000c24f8033000d000e01a80130036105400381ad000600dc007806e800f00c401a801d002600e40498041003e00ac011800b008a1f2403b972f0b4200b4003401b8062007400984ef001a145cada81ad00ee00e4020801f003500d601884ef017206b4038401380fe)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34570 : (runProg 6 (evenMask 217) (s34570,get4 s34570 0) p34570).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1.H2 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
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
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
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
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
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
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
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
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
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
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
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
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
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
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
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
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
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
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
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
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z1999 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2075 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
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
  have Z2180 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2198 := (m.upC 41 1 [45, 33, 57] (by decide))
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
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2227 := (m.upC 42 1 [43, 46] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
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
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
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
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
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
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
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
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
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
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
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
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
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
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3910 := (m.poolC true [19] [16, 32] 0 1 (by decide))
  have Z3918 := (m.poolC true [22] [16, 32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4161 := (m.poolC true [13, 38] [16] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4409 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4673 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4675 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4677 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4679 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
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
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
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
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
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
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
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
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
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
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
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
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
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
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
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
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6281 := (m.poolC false [15, 54] [40] 0 0 (by decide))
  have Z6285 := (m.poolC false [15, 57] [40] 0 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [33, 63] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6709 := (m.poolC false [57, 63] [40] 0 0 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 30, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 24, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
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
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 33, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 54, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [30, 33, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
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
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h16 h23 h26 h28 h30 h64 h72 h78 h87 h88 h92 h93 h102 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u90 := (R u26 Z1307 26)
  have u29 := (R u93 Z1466 93)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s34570 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3767,(R (R (R Z7687 u64 64) u88 88) u128 128),(R u1 Z3 1)⟩,⟨(R u28 Z1000 28),Z5043,(R u28 Z1000 28),(R u28 Z1000 28)⟩,⟨Z2060,(R (R Z5544 u23 23) u87 87),Z2060,Z2060⟩,⟨Z2769,(R Z6919 u16 16),Z2769,Z2769⟩⟩,⟨⟨(R u72 Z173 72),(R (R Z4160 u78 78) u102 102),(R u72 Z173 72),(R u72 Z173 72)⟩,⟨(R u93 Z1292 93),(R Z5136 u78 78),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u43 Z2244 43),(R Z5753 u102 102),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u26 Z2959 26),(R Z7185 u16 16),(R u26 Z2959 26),(R u26 Z2959 26)⟩⟩,⟨⟨(R (R u72 Z405 72) u88 88),Z4510,(R (R u72 Z405 72) u88 88),(R (R u72 Z405 72) u88 88)⟩,⟨Z1560,(R (R Z5230 u23 23) u87 87),Z1560,Z1560⟩,⟨(R u109 (R u107 Z2420 107) 109),Z5843,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3201,(R (R (R Z7331 u16 16) u64 64) u128 128),Z3201,Z3201⟩⟩,⟨⟨(R (R Z697 u16 16) u30 30),Z4927,(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨Z1859,Z5357,Z1859,Z1859⟩,⟨(R u113 Z2604 113),(R Z6582 u30 30),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3501,(R (R Z7487 u64 64) u128 128),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3830,Z7728,(R u65 Z31 65)⟩,⟨(R Z1038 u88 88),(R Z5063 u78 78),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R Z2096 u102 102),(R (R (R Z5563 u23 23) u87 87) u102 102),(R Z2096 u102 102),(R Z2096 u102 102)⟩,⟨(R Z2810 u23 23),Z6960,(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z4258 u23 23) u87 87),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1397,(R Z5163 u78 78),Z1397,Z1397⟩,⟨(R u107 Z2276 107),Z5770,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z2999,(R (R Z7226 u64 64) u128 128),Z2999,Z2999⟩⟩,⟨⟨(R Z507 u78 78),Z4604,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1617,Z5271,Z1617,Z1617⟩,⟨(R u49 Z2491 49),Z5870,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3255,(R Z7377 u16 16),Z3255,Z3255⟩⟩,⟨⟨Z809,Z4951,Z809,Z809⟩,⟨Z1885,(R Z5393 u102 102),Z1885,Z1885⟩,⟨Z2654,(R Z6748 u16 16),Z2654,Z2654⟩,⟨Z3619,(R (R Z7566 u64 64) u128 128),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3881,(R (R (R Z7796 u30 30) u64 64) u128 128),(R u65 Z65 65)⟩,⟨Z1099,(R Z5083 u78 78),Z1099,Z1099⟩,⟨Z2200,(R (R Z5583 u23 23) u87 87),Z2200,Z2200⟩,⟨Z2843,(R Z7003 u30 30),Z2843,Z2843⟩⟩,⟨⟨(R Z271 u8 8),(R (R Z4376 u23 23) u87 87),(R Z271 u8 8),(R Z271 u8 8)⟩,⟨(R u28 Z1421 28),(R Z5182 u78 78),(R u28 Z1421 28),(R u28 Z1421 28)⟩,⟨(R u109 Z2316 109),(R Z5789 u102 102),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3052,Z7272,Z3052,Z3052⟩⟩,⟨⟨(R u107 Z557 107),Z4680,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5290 u102 102),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2518 113),Z6220,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3357,(R Z7399 u88 88),Z3357,Z3357⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4977 u23 23) u87 87),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1959,(R (R Z5422 u23 23) u87 87),Z1959,Z1959⟩,⟨Z2675,(R Z6794 u88 88),Z2675,Z2675⟩,⟨Z3675,(R (R Z7611 u64 64) u128 128),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4100,(R (R Z7839 u64 64) u128 128),(R u65 Z118 65)⟩,⟨Z1140,(R (R (R Z5106 u23 23) u78 78) u87 87),Z1140,Z1140⟩,⟨(R u107 Z2226 107),Z5678,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z2878,(R (R Z7081 u64 64) u128 128),Z2878,Z2878⟩⟩,⟨⟨(R Z352 u87 87),(R (R Z4418 u23 23) u87 87),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨(R u93 Z1499 93),Z5206,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2334 45),Z5813,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z7294 u16 16),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R Z616 u92 92),(R (R (R Z4907 u23 23) u78 78) u87 87),(R Z616 u92 92),(R Z616 u92 92)⟩,⟨Z1784,Z5309,Z1784,Z1784⟩,⟨(R u113 Z2552 113),(R Z6356 u88 88),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3454,(R Z7432 u88 88),Z3454,Z3454⟩⟩,⟨⟨(R Z983 u87 87),Z5019,(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z2032,Z5495,Z2032,Z2032⟩,⟨(R u113 Z2719 113),Z6863,(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3716,(R (R Z7656 u30 30) u88 88),Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3794,Z7713,(R u65 Z19 65)⟩,⟨(R u28 Z1004 28),Z5047,(R u28 Z1004 28),(R u28 Z1004 28)⟩,⟨(R Z2072 u8 8),(R (R Z5548 u23 23) u87 87),(R Z2072 u8 8),(R Z2072 u8 8)⟩,⟨Z2778,(R Z6928 u16 16),Z2778,Z2778⟩⟩,⟨⟨(R u72 Z179 72),(R Z4176 u78 78),(R u72 Z179 72),(R u72 Z179 72)⟩,⟨(R u28 (R u26 Z1310 26) 28),(R Z5150 u78 78),(R u28 (R u26 Z1310 26) 28),(R u28 (R u26 Z1310 26) 28)⟩,⟨(R u43 Z2248 43),Z5758,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z2975,(R Z7190 u88 88),Z2975,Z2975⟩⟩,⟨⟨(R u65 Z440 65),(R Z4560 u102 102),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1579,(R (R Z5234 u23 23) u87 87),Z1579,Z1579⟩,⟨(R Z2457 u16 16),Z5855,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨(R Z3205 u128 128),(R (R Z7340 u16 16) u88 88),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R Z748 u16 16),Z4931,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1866,Z5362,Z1866,Z1866⟩,⟨(R u113 Z2614 113),(R (R (R Z6600 u30 30) u64 64) u128 128),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3519,(R (R Z7503 u30 30) u88 88),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3859,(R Z7770 u30 30),(R u1 Z37 1)⟩,⟨(R (R Z1063 u23 23) u29 29),(R Z5067 u78 78),(R (R Z1063 u23 23) u29 29),(R (R Z1063 u23 23) u29 29)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R Z5567 u23 23) u87 87),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2819,(R (R Z6970 u64 64) u128 128),Z2819,Z2819⟩⟩,⟨⟨(R u65 Z231 65),Z4280,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R Z1408 u92 92),(R (R Z5167 u78 78) u102 102),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u45 Z2299 45),Z5774,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u43 Z3016 43),(R Z7234 u88 88),(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨(R (R Z511 u78 78) u90 90),(R Z4624 u102 102),(R (R Z511 u78 78) u90 90),(R (R Z511 u78 78) u90 90)⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),Z5275,(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨(R u113 Z2506 113),(R Z5984 u88 88),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R Z3262 u128 128),(R Z7383 u16 16),(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩,⟨⟨Z813,Z4961,Z813,Z813⟩,⟨Z1889,Z5406,Z1889,Z1889⟩,⟨Z2662,(R (R Z6763 u64 64) u128 128),Z2662,Z2662⟩,⟨Z3635,(R (R (R Z7577 u64 64) u88 88) u128 128),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3885,(R (R Z7816 u64 64) u128 128),(R u65 Z69 65)⟩,⟨Z1107,(R Z5087 u78 78),Z1107,Z1107⟩,⟨Z2204,Z5663,Z2204,Z2204⟩,⟨Z2850,(R (R (R Z7008 u30 30) u64 64) u128 128),Z2850,Z2850⟩⟩,⟨⟨(R u72 Z285 72),(R (R (R Z4392 u23 23) u87 87) u102 102),(R u72 Z285 72),(R u72 Z285 72)⟩,⟨(R u28 (R u26 Z1426 26) 28),(R Z5188 u78 78),(R u28 (R u26 Z1426 26) 28),(R u28 (R u26 Z1426 26) 28)⟩,⟨(R u109 Z2321 109),(R Z5795 u102 102),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3092,Z7279,Z3092,Z3092⟩⟩,⟨⟨(R u28 Z579 28),Z4695,(R u28 Z579 28),(R u28 Z579 28)⟩,⟨Z1742,Z5294,Z1742,Z1742⟩,⟨(R u49 Z2523 49),(R (R Z6248 u16 16) u88 88),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3375,(R (R Z7410 u64 64) u128 128),Z3375,Z3375⟩⟩,⟨⟨Z922,Z4996,Z922,Z922⟩,⟨Z1967,(R (R Z5426 u23 23) u87 87),Z1967,Z1967⟩,⟨Z2679,(R (R Z6817 u64 64) u128 128),Z2679,Z2679⟩,⟨Z3682,(R (R Z7629 u64 64) u128 128),Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4116,(R (R Z7845 u64 64) u128 128),(R u65 Z128 65)⟩,⟨(R Z1144 u88 88),(R (R (R Z5110 u23 23) u78 78) u87 87),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u107 Z2230 107),(R Z5686 u102 102),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R (R Z2891 u88 88) u128 128),(R (R (R Z7144 u30 30) u64 64) u128 128),(R (R Z2891 u88 88) u128 128),(R (R Z2891 u88 88) u128 128)⟩⟩,⟨⟨(R u72 Z384 72),Z4478,(R u72 Z384 72),(R u72 Z384 72)⟩,⟨(R u93 Z1506 93),Z5213,(R u93 Z1506 93),(R u93 Z1506 93)⟩,⟨(R u45 Z2338 45),(R Z5819 u102 102),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7302 u16 16),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u45 Z631 45),(R (R Z4913 u78 78) u102 102),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨(R u107 Z1818 107),(R (R Z5313 u23 23) u87 87),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2556 113),(R (R Z6448 u64 64) u128 128),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3460,Z7442,Z3460,Z3460⟩⟩,⟨⟨(R Z988 u87 87),Z5027,(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z2043,Z5502,Z2043,Z2043⟩,⟨Z2734,(R (R Z6880 u64 64) u128 128),Z2734,Z2734⟩,⟨Z3733,(R (R (R Z7672 u64 64) u88 88) u128 128),Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3810,Z7718,(R u65 Z23 65)⟩,⟨Z1008,Z5052,Z1008,Z1008⟩,⟨(R u72 Z2082 72),(R (R Z5554 u23 23) u87 87),(R u72 Z2082 72),(R u72 Z2082 72)⟩,⟨(R Z2784 u102 102),Z6935,(R Z2784 u102 102),(R Z2784 u102 102)⟩⟩,⟨⟨(R u72 Z185 72),Z4196,(R u72 Z185 72),(R u72 Z185 72)⟩,⟨(R u26 Z1317 26),(R Z5154 u78 78),(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨(R u43 Z2252 43),(R Z5762 u102 102),(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨Z2986,Z7198,Z2986,Z2986⟩⟩,⟨⟨(R u26 Z471 26),Z4576,(R u26 Z471 26),(R u26 Z471 26)⟩,⟨(R u93 Z1601 93),Z5252,(R u93 Z1601 93),(R u93 Z1601 93)⟩,⟨Z2476,Z5859,Z2476,Z2476⟩,⟨Z3209,(R (R (R Z7352 u16 16) u64 64) u128 128),Z3209,Z3209⟩⟩,⟨⟨Z758,Z4935,Z758,Z758⟩,⟨Z1875,Z5377,Z1875,Z1875⟩,⟨Z2628,(R (R Z6688 u64 64) u128 128),Z2628,Z2628⟩,⟨Z3545,Z7520,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3868,(R (R (R Z7781 u30 30) u64 64) u128 128),(R u1 Z41 1)⟩,⟨(R (R Z1068 u23 23) u29 29),(R Z5071 u78 78),(R (R Z1068 u23 23) u29 29),(R (R Z1068 u23 23) u29 29)⟩,⟨Z2175,(R (R Z5574 u23 23) u87 87),Z2175,Z2175⟩,⟨Z2834,(R Z6980 u88 88),Z2834,Z2834⟩⟩,⟨⟨(R u65 Z239 65),Z4295,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1412,(R (R Z5171 u78 78) u102 102),Z1412,Z1412⟩,⟨(R u45 Z2307 45),Z5778,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R u107 Z3033 107),Z7242,(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨(R u43 Z531 43),(R Z4642 u102 102),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R (R Z1674 u92 92) u128 128),Z5280,(R (R Z1674 u92 92) u128 128),(R (R Z1674 u92 92) u128 128)⟩,⟨(R u113 Z2510 113),(R Z6066 u30 30),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3322,(R Z7389 u16 16),Z3322,Z3322⟩⟩,⟨⟨(R u72 Z823 72),(R (R Z4969 u23 23) u87 87),(R u72 Z823 72),(R u72 Z823 72)⟩,⟨(R u109 Z1930 109),Z5411,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2666,(R (R Z6770 u16 16) u30 30),Z2666,Z2666⟩,⟨Z3652,Z7586,Z3652,Z3652⟩⟩⟩,⟨⟨⟨Z88,(R Z4050 u78 78),Z7827,Z88⟩,⟨Z1126,(R (R Z5094 u78 78) u102 102),Z1126,Z1126⟩,⟨(R u43 Z2212 43),Z5667,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2859,(R (R Z7026 u64 64) u128 128),Z2859,Z2859⟩⟩,⟨⟨Z318,(R (R Z4404 u23 23) u87 87),Z318,Z318⟩,⟨(R u28 Z1430 28),(R Z5192 u78 78),(R u28 Z1430 28),(R u28 Z1430 28)⟩,⟨(R u109 Z2326 109),Z5803,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R Z3102 u92 92),Z7283,(R Z3102 u92 92),(R Z3102 u92 92)⟩⟩,⟨⟨Z593,Z4708,Z593,Z593⟩,⟨Z1756,Z5299,Z1756,Z1756⟩,⟨(R u49 Z2528 49),(R (R (R Z6292 u16 16) u64 64) u128 128),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3385,Z7418,Z3385,Z3385⟩⟩,⟨⟨(R Z933 u90 90),Z5001,(R Z933 u90 90),(R Z933 u90 90)⟩,⟨Z2006,(R (R Z5430 u23 23) u87 87),Z2006,Z2006⟩,⟨(R u49 Z2687 49),Z6835,(R u49 Z2687 49),(R u49 Z2687 49)⟩,⟨Z3688,(R Z7638 u88 88),Z3688,Z3688⟩⟩⟩,⟨⟨⟨Z156,(R (R (R Z4134 u23 23) u78 78) u87 87),(R (R Z7851 u64 64) u128 128),Z156⟩,⟨Z1216,(R (R (R Z5114 u23 23) u78 78) u87 87),Z1216,Z1216⟩,⟨(R u107 Z2236 107),Z5695,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u113 Z2924 113),(R Z7174 u16 16),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u72 Z392 72),Z4486,(R u72 Z392 72),(R u72 Z392 72)⟩,⟨(R u93 Z1514 93),Z5219,(R u93 Z1514 93),(R u93 Z1514 93)⟩,⟨(R u109 Z2361 109),(R Z5831 u102 102),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R (R Z3180 u30 30) u64 64),(R Z7307 u16 16),(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z4917 u78 78),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u107 Z1830 107),(R (R Z5335 u23 23) u87 87),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u49 Z2576 49),(R Z6484 u88 88),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3467,(R Z7459 u30 30),Z3467,Z3467⟩⟩,⟨⟨Z992,(R Z5032 u102 102),Z992,Z992⟩,⟨Z2048,(R (R Z5526 u23 23) u87 87),Z2048,Z2048⟩,⟨Z2754,Z6904,Z2754,Z2754⟩,⟨Z3758,(R Z7676 u88 88),Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3818,Z7724,(R u65 Z27 65)⟩,⟨Z1025,Z5056,Z1025,Z1025⟩,⟨Z2092,(R (R (R Z5559 u23 23) u87 87) u102 102),Z2092,Z2092⟩,⟨Z2789,Z6944,Z2789,Z2789⟩⟩,⟨⟨Z194,Z4232,Z194,Z194⟩,⟨(R u26 Z1327 26),(R Z5158 u78 78),(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨(R u107 Z2272 107),(R Z5766 u102 102),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R Z2995 u90 90),Z7216,(R Z2995 u90 90),(R Z2995 u90 90)⟩⟩,⟨⟨(R u26 Z478 26),(R Z4592 u102 102),(R u26 Z478 26),(R u26 Z478 26)⟩,⟨Z1608,Z5257,Z1608,Z1608⟩,⟨(R Z2484 u128 128),Z5865,(R Z2484 u128 128),(R Z2484 u128 128)⟩,⟨(R Z3234 u64 64),(R (R Z7368 u16 16) u30 30),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z774,Z4942,Z774,Z774⟩,⟨Z1880,Z5381,Z1880,Z1880⟩,⟨Z2648,(R (R Z6710 u64 64) u128 128),Z2648,Z2648⟩,⟨Z3613,(R (R Z7556 u64 64) u128 128),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3876,(R (R (R Z7786 u30 30) u64 64) u128 128),(R u1 Z45 1)⟩,⟨(R Z1091 u87 87),(R Z5078 u78 78),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z2180,(R (R Z5578 u23 23) u87 87),Z2180,Z2180⟩,⟨(R Z2838 u87 87),Z6988,(R Z2838 u87 87),(R Z2838 u87 87)⟩⟩,⟨⟨Z267,Z4312,Z267,Z267⟩,⟨(R u28 (R u26 Z1417 26) 28),(R Z5176 u78 78),(R u28 (R u26 Z1417 26) 28),(R u28 (R u26 Z1417 26) 28)⟩,⟨(R u45 Z2312 45),Z5783,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u107 Z3042 107),(R Z7261 u30 30),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R u107 Z548 107),Z4675,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1678,Z5284,Z1678,Z1678⟩,⟨(R u113 Z2514 113),(R (R Z6098 u64 64) u128 128),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3337,(R (R (R Z7394 u16 16) u64 64) u128 128),Z3337,Z3337⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4973 u23 23) u87 87),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1950,Z5416,Z1950,Z1950⟩,⟨Z2671,(R Z6781 u88 88),Z2671,Z2671⟩,⟨Z3661,(R Z7600 u30 30),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4076,Z7833,(R u1 Z101 1)⟩,⟨Z1130,(R Z5099 u78 78),Z1130,Z1130⟩,⟨(R u43 Z2221 43),Z5671,(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨(R Z2865 u64 64),(R (R Z7035 u64 64) u128 128),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R u72 Z330 72),(R (R Z4411 u23 23) u87 87),(R u72 Z330 72),(R u72 Z330 72)⟩,⟨(R u93 Z1494 93),(R Z5200 u102 102),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2330 45),Z5807,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u45 Z3108 45),Z7288,(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨(R Z612 u92 92),Z4732,(R Z612 u92 92),(R Z612 u92 92)⟩,⟨(R Z1779 u102 102),Z5305,(R Z1779 u102 102),(R Z1779 u102 102)⟩,⟨(R u49 Z2532 49),(R Z6316 u30 30),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3433,(R Z7423 u88 88),Z3433,Z3433⟩⟩,⟨⟨(R Z959 u23 23),Z5015,(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z2018,Z5480,Z2018,Z2018⟩,⟨(R u113 Z2712 113),(R Z6851 u30 30),(R u113 Z2712 113),(R u113 Z2712 113)⟩,⟨Z3708,(R (R (R Z7642 u64 64) u88 88) u128 128),Z3708,Z3708⟩⟩⟩,⟨⟨⟨Z165,(R Z4152 u78 78),Z165,Z165⟩,⟨(R (R Z1224 u8 8) u23 23),(R Z5131 u78 78),(R (R Z1224 u8 8) u23 23),(R (R Z1224 u8 8) u23 23)⟩,⟨(R u107 Z2240 107),Z5700,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z2942,(R (R Z7179 u16 16) u30 30),Z2942,Z2942⟩⟩,⟨⟨(R u72 Z401 72),Z4500,(R u72 Z401 72),(R u72 Z401 72)⟩,⟨(R u93 Z1518 93),(R (R Z5226 u23 23) u87 87),(R u93 Z1518 93),(R u93 Z1518 93)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z5835 u102 102),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨(R (R Z3184 u30 30) u64 64),(R Z7325 u16 16),(R (R Z3184 u30 30) u64 64),(R (R Z3184 u30 30) u64 64)⟩⟩,⟨⟨(R Z693 u16 16),Z4921,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1850,Z5353,Z1850,Z1850⟩,⟨(R u49 Z2590 49),Z6520,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3495,(R (R Z7478 u64 64) u128 128),Z3495,Z3495⟩⟩,⟨⟨Z996,Z5036,Z996,Z996⟩,⟨Z2052,(R (R Z5530 u23 23) u87 87),Z2052,Z2052⟩,⟨Z2759,Z6913,Z2759,Z2759⟩,⟨Z3762,(R (R (R Z7681 u64 64) u88 88) u128 128),Z3762,Z3762⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3773,(R Z7701 u30 30),(R u1 Z4 1)⟩,⟨Z1001,Z5044,Z1001,Z1001⟩,⟨Z2061,(R (R Z5545 u23 23) u87 87),Z2061,Z2061⟩,⟨Z2771,(R (R Z6920 u16 16) u88 88),Z2771,Z2771⟩⟩,⟨⟨Z175,(R Z4161 u78 78),Z175,Z175⟩,⟨(R u93 Z1293 93),(R Z5137 u78 78),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u43 Z2245 43),Z5754,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R u26 Z2962 26),(R Z7186 u16 16),(R u26 Z2962 26),(R u26 Z2962 26)⟩⟩,⟨⟨Z429,Z4554,Z429,Z429⟩,⟨(R (R Z1571 u78 78) u90 90),(R (R Z5231 u23 23) u87 87),(R (R Z1571 u78 78) u90 90),(R (R Z1571 u78 78) u90 90)⟩,⟨(R u109 (R u107 Z2421 107) 109),Z5852,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3202,(R (R (R Z7334 u16 16) u30 30) u88 88),Z3202,Z3202⟩⟩,⟨⟨Z724,Z4928,Z724,Z724⟩,⟨Z1861,Z5358,Z1861,Z1861⟩,⟨(R u113 Z2605 113),(R (R (R Z6597 u30 30) u64 64) u128 128),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3505,(R (R Z7488 u64 64) u128 128),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3831,(R (R Z7729 u64 64) u128 128),(R u65 Z32 65)⟩,⟨(R (R Z1040 u88 88) u92 92),(R Z5064 u78 78),(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R (R Z5564 u23 23) u87 87) u102 102),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2815,(R Z6962 u30 30),Z2815,Z2815⟩⟩,⟨⟨(R u65 Z225 65),(R (R Z4260 u23 23) u87 87),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1401,(R Z5164 u78 78),Z1401,Z1401⟩,⟨(R u107 Z2277 107),Z5771,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R u43 Z3005 43),(R Z7227 u88 88),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨(R (R Z508 u78 78) u90 90),Z4614,(R (R Z508 u78 78) u90 90),(R (R Z508 u78 78) u90 90)⟩,⟨(R Z1623 u87 87),Z5272,(R Z1623 u87 87),(R Z1623 u87 87)⟩,⟨(R u49 Z2495 49),Z5871,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨(R Z3258 u128 128),(R Z7379 u16 16),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨Z810,(R (R Z4952 u23 23) u87 87),Z810,Z810⟩,⟨Z1886,(R Z5394 u102 102),Z1886,Z1886⟩,⟨Z2659,Z6753,Z2659,Z2659⟩,⟨Z3620,(R Z7567 u88 88),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3882,Z7799,(R u65 Z66 65)⟩,⟨Z1101,(R Z5084 u78 78),Z1101,Z1101⟩,⟨Z2201,(R (R Z5584 u23 23) u87 87),Z2201,Z2201⟩,⟨Z2844,(R Z7004 u30 30),Z2844,Z2844⟩⟩,⟨⟨Z272,(R (R Z4382 u23 23) u87 87),Z272,Z272⟩,⟨(R u28 Z1423 28),(R Z5183 u78 78),(R u28 Z1423 28),(R u28 Z1423 28)⟩,⟨(R u109 Z2317 109),(R Z5791 u102 102),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u28 Z3067 28),Z7274,(R u28 Z3067 28),(R u28 Z3067 28)⟩⟩,⟨⟨(R u107 Z558 107),Z4688,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5291 u102 102),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2519 113),(R (R Z6230 u64 64) u128 128),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3359,(R Z7402 u30 30),Z3359,Z3359⟩⟩,⟨⟨(R u26 Z894 26),(R (R Z4978 u23 23) u87 87),(R u26 Z894 26),(R u26 Z894 26)⟩,⟨Z1962,(R (R (R Z5423 u23 23) u87 87) u102 102),Z1962,Z1962⟩,⟨Z2676,Z6801,Z2676,Z2676⟩,⟨Z3677,(R (R Z7617 u64 64) u128 128),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4102,(R (R Z7841 u64 64) u128 128),(R u65 Z125 65)⟩,⟨Z1141,(R (R (R (R Z5107 u23 23) u78 78) u87 87) u102 102),Z1141,Z1141⟩,⟨(R u107 Z2227 107),Z5679,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R Z2887 u128 128),(R Z7098 u30 30),(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨(R u72 Z380 72),(R (R Z4420 u23 23) u87 87),(R u72 Z380 72),(R u72 Z380 72)⟩,⟨(R u93 Z1500 93),Z5207,(R u93 Z1500 93),(R u93 Z1500 93)⟩,⟨(R u45 Z2335 45),Z5814,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u109 Z3143 109),(R (R Z7295 u16 16) u88 88),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R Z617 u92 92),(R Z4909 u78 78),(R Z617 u92 92),(R Z617 u92 92)⟩,⟨(R u43 Z1789 43),Z5310,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2553 113),(R (R Z6400 u64 64) u128 128),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3455,(R (R (R Z7433 u64 64) u88 88) u128 128),Z3455,Z3455⟩⟩,⟨⟨(R Z984 u87 87),Z5020,(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z2034,Z5496,Z2034,Z2034⟩,⟨(R u113 Z2720 113),Z6870,(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3718,(R (R (R (R Z7659 u30 30) u64 64) u88 88) u128 128),Z3718,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3795,Z7714,(R u65 Z20 65)⟩,⟨Z1005,Z5049,Z1005,Z1005⟩,⟨(R Z2075 u8 8),(R (R Z5549 u23 23) u87 87),(R Z2075 u8 8),(R Z2075 u8 8)⟩,⟨(R Z2781 u102 102),(R (R (R Z6931 u16 16) u64 64) u128 128),(R Z2781 u102 102),(R Z2781 u102 102)⟩⟩,⟨⟨Z181,(R Z4180 u78 78),Z181,Z181⟩,⟨(R u28 (R u26 Z1311 26) 28),(R Z5151 u78 78),(R u28 (R u26 Z1311 26) 28),(R u28 (R u26 Z1311 26) 28)⟩,⟨(R u43 Z2249 43),Z5759,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z2978,Z7191,Z2978,Z2978⟩⟩,⟨⟨(R u65 Z446 65),Z4568,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1582,Z5248,Z1582,Z1582⟩,⟨(R (R Z2458 u16 16) u64 64),Z5856,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨(R Z3206 u128 128),(R (R Z7341 u16 16) u88 88),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R Z749 u16 16),Z4932,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1867,Z5373,Z1867,Z1867⟩,⟨(R u113 Z2616 113),(R (R Z6628 u64 64) u128 128),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3521,(R Z7506 u88 88),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3860,(R (R (R Z7775 u30 30) u64 64) u128 128),(R u1 Z38 1)⟩,⟨(R (R Z1064 u23 23) u29 29),(R Z5068 u78 78),(R (R Z1064 u23 23) u29 29),(R (R Z1064 u23 23) u29 29)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R Z5570 u23 23) u87 87),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2821,(R Z6971 u88 88),Z2821,Z2821⟩⟩,⟨⟨(R u65 Z232 65),(R Z4284 u102 102),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1409 u92 92),(R (R Z5168 u78 78) u102 102),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u45 Z2300 45),Z5775,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u43 Z3018 43),(R Z7235 u88 88),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨Z512,(R Z4626 u102 102),Z512,Z512⟩,⟨Z1654,Z5276,Z1654,Z1654⟩,⟨(R u113 Z2507 113),(R Z5994 u30 30),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3263,(R Z7384 u16 16),Z3263,Z3263⟩⟩,⟨⟨(R u72 Z820 72),Z4963,(R u72 Z820 72),(R u72 Z820 72)⟩,⟨Z1890,Z5407,Z1890,Z1890⟩,⟨Z2663,(R Z6764 u16 16),Z2663,Z2663⟩,⟨Z3639,(R Z7579 u30 30),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3886,Z7819,(R u65 Z70 65)⟩,⟨Z1108,(R (R (R Z5088 u23 23) u78 78) u87 87),Z1108,Z1108⟩,⟨Z2205,(R Z5664 u102 102),Z2205,Z2205⟩,⟨Z2852,(R (R Z7015 u64 64) u128 128),Z2852,Z2852⟩⟩,⟨⟨(R (R Z298 u78 78) u102 102),(R (R Z4396 u23 23) u87 87),(R (R Z298 u78 78) u102 102),(R (R Z298 u78 78) u102 102)⟩,⟨(R u28 (R u26 Z1427 26) 28),(R Z5189 u78 78),(R u28 (R u26 Z1427 26) 28),(R u28 (R u26 Z1427 26) 28)⟩,⟨(R u109 Z2322 109),Z5797,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R Z3099 u128 128),Z7280,(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R u28 Z585 28),Z4696,(R u28 Z585 28),(R u28 Z585 28)⟩,⟨Z1743,Z5296,Z1743,Z1743⟩,⟨(R u49 Z2525 49),(R Z6252 u16 16),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3378,(R Z7411 u88 88),Z3378,Z3378⟩⟩,⟨⟨(R Z930 u90 90),Z4997,(R Z930 u90 90),(R Z930 u90 90)⟩,⟨Z1968,(R (R Z5427 u23 23) u87 87),Z1968,Z1968⟩,⟨Z2680,(R (R Z6820 u30 30) u88 88),Z2680,Z2680⟩,⟨Z3683,(R (R Z7632 u64 64) u128 128),Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4118,(R (R Z7847 u64 64) u128 128),(R u65 Z130 65)⟩,⟨(R Z1145 u88 88),(R (R (R Z5111 u23 23) u78 78) u87 87),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u107 Z2233 107),Z5691,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R (R Z2892 u88 88) u128 128),(R (R Z7151 u64 64) u128 128),(R (R Z2892 u88 88) u128 128),(R (R Z2892 u88 88) u128 128)⟩⟩,⟨⟨(R u72 Z386 72),Z4480,(R u72 Z386 72),(R u72 Z386 72)⟩,⟨(R u93 Z1507 93),(R Z5214 u102 102),(R u93 Z1507 93),(R u93 Z1507 93)⟩,⟨(R u45 Z2339 45),(R Z5828 u102 102),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7303 u16 16),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u45 Z633 45),(R Z4914 u78 78),(R u45 Z633 45),(R u45 Z633 45)⟩,⟨(R u107 Z1819 107),(R (R Z5328 u23 23) u87 87),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2557 113),(R (R Z6458 u30 30) u88 88),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3462,(R (R Z7443 u64 64) u128 128),Z3462,Z3462⟩⟩,⟨⟨Z989,Z5028,Z989,Z989⟩,⟨Z2044,(R (R Z5522 u23 23) u87 87),Z2044,Z2044⟩,⟨Z2748,(R (R Z6883 u64 64) u128 128),Z2748,Z2748⟩,⟨Z3735,(R Z7673 u88 88),Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3811,Z7721,(R u65 Z24 65)⟩,⟨(R u28 Z1009 28),Z5053,(R u28 Z1009 28),(R u28 Z1009 28)⟩,⟨Z2083,(R (R Z5555 u23 23) u87 87),Z2083,Z2083⟩,⟨(R Z2785 u102 102),(R Z6937 u30 30),(R Z2785 u102 102),(R Z2785 u102 102)⟩⟩,⟨⟨(R u72 Z186 72),(R (R Z4200 u23 23) u87 87),(R u72 Z186 72),(R u72 Z186 72)⟩,⟨(R u28 (R u26 Z1321 26) 28),(R Z5155 u78 78),(R u28 (R u26 Z1321 26) 28),(R u28 (R u26 Z1321 26) 28)⟩,⟨(R u107 Z2269 107),(R Z5763 u102 102),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z2989,Z7200,Z2989,Z2989⟩⟩,⟨⟨Z472,Z4584,Z472,Z472⟩,⟨(R u93 Z1602 93),Z5253,(R u93 Z1602 93),(R u93 Z1602 93)⟩,⟨Z2479,Z5861,Z2479,Z2479⟩,⟨(R Z3210 u128 128),(R (R Z7362 u16 16) u30 30),(R Z3210 u128 128),(R Z3210 u128 128)⟩⟩,⟨⟨Z767,Z4936,Z767,Z767⟩,⟨Z1876,Z5378,Z1876,Z1876⟩,⟨Z2645,(R (R Z6700 u64 64) u128 128),Z2645,Z2645⟩,⟨Z3546,(R Z7533 u30 30),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3873,(R Z7782 u30 30),(R u1 Z42 1)⟩,⟨(R u93 Z1076 93),(R Z5072 u78 78),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z2176,(R (R Z5575 u23 23) u87 87),Z2176,Z2176⟩,⟨(R Z2835 u87 87),(R (R (R Z6981 u64 64) u88 88) u128 128),(R Z2835 u87 87),(R Z2835 u87 87)⟩⟩,⟨⟨Z244,Z4298,Z244,Z244⟩,⟨(R u28 (R u26 Z1414 26) 28),(R Z5173 u78 78),(R u28 (R u26 Z1414 26) 28),(R u28 (R u26 Z1414 26) 28)⟩,⟨(R u45 Z2309 45),Z5779,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u107 Z3035 107),Z7244,(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨(R u107 Z542 107),(R Z4644 u102 102),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R (R Z1675 u88 88) u128 128),Z5281,(R (R Z1675 u88 88) u128 128),(R (R Z1675 u88 88) u128 128)⟩,⟨(R u113 Z2511 113),(R Z6068 u30 30),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3325,(R Z7390 u16 16),Z3325,Z3325⟩⟩,⟨⟨(R Z826 u78 78),(R (R Z4970 u23 23) u87 87),(R Z826 u78 78),(R Z826 u78 78)⟩,⟨(R u109 Z1931 109),Z5413,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2667,(R Z6774 u16 16),Z2667,Z2667⟩,⟨Z3653,(R (R Z7587 u64 64) u128 128),Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4062,(R (R Z7829 u64 64) u128 128),(R u1 Z89 1)⟩,⟨Z1127,(R Z5095 u78 78),Z1127,Z1127⟩,⟨(R u43 Z2213 43),Z5668,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R Z2861 u64 64),(R (R Z7030 u64 64) u128 128),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R (R Z321 u8 8) u23 23),(R (R Z4406 u23 23) u87 87),(R (R Z321 u8 8) u23 23),(R (R Z321 u8 8) u23 23)⟩,⟨(R u28 Z1431 28),(R (R Z5194 u23 23) u87 87),(R u28 Z1431 28),(R u28 Z1431 28)⟩,⟨(R u109 Z2327 109),Z5804,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R (R Z3103 u92 92) u128 128),Z7284,(R (R Z3103 u92 92) u128 128),(R (R Z3103 u92 92) u128 128)⟩⟩,⟨⟨Z602,Z4716,Z602,Z602⟩,⟨Z1771,Z5300,Z1771,Z1771⟩,⟨(R u49 Z2529 49),Z6296,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3388,Z7419,Z3388,Z3388⟩⟩,⟨⟨(R Z934 u90 90),Z5012,(R Z934 u90 90),(R Z934 u90 90)⟩,⟨Z2012,Z5447,Z2012,Z2012⟩,⟨(R u49 Z2688 49),Z6837,(R u49 Z2688 49),(R u49 Z2688 49)⟩,⟨Z3690,(R Z7639 u88 88),Z3690,Z3690⟩⟩⟩,⟨⟨⟨Z161,(R (R (R Z4136 u23 23) u78 78) u87 87),Z161,Z161⟩,⟨Z1219,(R Z5128 u78 78),Z1219,Z1219⟩,⟨(R u107 Z2237 107),Z5696,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u113 Z2928 113),(R Z7175 u16 16),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u72 Z394 72),Z4490,(R u72 Z394 72),(R u72 Z394 72)⟩,⟨(R u93 Z1515 93),Z5221,(R u93 Z1515 93),(R u93 Z1515 93)⟩,⟨(R (R Z2381 u78 78) u102 102),(R Z5832 u102 102),(R (R Z2381 u78 78) u102 102),(R (R Z2381 u78 78) u102 102)⟩,⟨(R (R Z3181 u30 30) u64 64),(R (R (R Z7319 u16 16) u64 64) u128 128),(R (R Z3181 u30 30) u64 64),(R (R Z3181 u30 30) u64 64)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4918 u78 78),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1833,(R (R Z5336 u23 23) u87 87),Z1833,Z1833⟩,⟨(R u49 Z2579 49),(R (R (R Z6490 u64 64) u88 88) u128 128),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3488,(R (R (R Z7460 u30 30) u64 64) u128 128),Z3488,Z3488⟩⟩,⟨⟨Z993,(R Z5033 u102 102),Z993,Z993⟩,⟨Z2049,(R (R Z5527 u23 23) u87 87),Z2049,Z2049⟩,⟨Z2756,(R Z6905 u88 88),Z2756,Z2756⟩,⟨Z3759,(R (R (R Z7677 u64 64) u88 88) u128 128),Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3826,Z7725,(R u65 Z28 65)⟩,⟨Z1031,(R Z5057 u78 78),Z1031,Z1031⟩,⟨(R u72 Z2093 72),(R (R (R Z5560 u23 23) u87 87) u102 102),(R u72 Z2093 72),(R u72 Z2093 72)⟩,⟨Z2795,(R (R Z6945 u64 64) u128 128),Z2795,Z2795⟩⟩,⟨⟨(R u1 Z195 1),Z4234,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1360,(R Z5159 u78 78),Z1360,Z1360⟩,⟨(R u107 Z2273 107),(R Z5767 u102 102),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R Z2996 u90 90),(R Z7218 u30 30),(R Z2996 u90 90),(R Z2996 u90 90)⟩⟩,⟨⟨Z489,Z4596,Z489,Z489⟩,⟨(R u93 Z1610 93),Z5268,(R u93 Z1610 93),(R u93 Z1610 93)⟩,⟨(R Z2485 u128 128),Z5866,(R Z2485 u128 128),(R Z2485 u128 128)⟩,⟨(R Z3235 u64 64),(R (R (R (R Z7369 u16 16) u30 30) u64 64) u128 128),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z775,(R Z4944 u102 102),Z775,Z775⟩,⟨Z1882,(R Z5382 u102 102),Z1882,Z1882⟩,⟨Z2650,(R (R Z6712 u64 64) u128 128),Z2650,Z2650⟩,⟨Z3614,(R (R Z7560 u64 64) u128 128),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3878,(R (R (R Z7790 u30 30) u64 64) u128 128),(R u65 Z62 65)⟩,⟨Z1095,(R (R Z5080 u78 78) u102 102),Z1095,Z1095⟩,⟨Z2197,(R (R Z5579 u23 23) u87 87),Z2197,Z2197⟩,⟨(R Z2839 u87 87),Z6990,(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨(R Z268 u8 8),(R (R Z4316 u23 23) u87 87),(R Z268 u8 8),(R Z268 u8 8)⟩,⟨(R u28 Z1418 28),(R Z5177 u78 78),(R u28 Z1418 28),(R u28 Z1418 28)⟩,⟨(R u109 Z2313 109),Z5784,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u107 Z3044 107),(R Z7263 u30 30),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R u107 Z551 107),Z4676,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5286 u102 102),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2515 113),(R (R Z6100 u64 64) u128 128),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3351,(R Z7395 u16 16),Z3351,Z3351⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4974 u23 23) u87 87),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1953,Z5417,Z1953,Z1953⟩,⟨Z2672,(R Z6784 u30 30),Z2672,Z2672⟩,⟨Z3671,(R Z7601 u30 30),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4084,Z7834,(R u1 Z104 1)⟩,⟨Z1131,(R Z5101 u78 78),Z1131,Z1131⟩,⟨(R u43 Z2222 43),(R Z5672 u102 102),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2867,(R (R Z7036 u64 64) u128 128),Z2867,Z2867⟩⟩,⟨⟨(R u72 Z331 72),(R (R Z4412 u23 23) u87 87),(R u72 Z331 72),(R u72 Z331 72)⟩,⟨(R u93 Z1495 93),Z5202,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2331 45),Z5808,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u109 Z3134 109),(R (R Z7289 u64 64) u128 128),(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩,⟨⟨Z613,(R Z4904 u78 78),Z613,Z613⟩,⟨(R Z1780 u102 102),Z5306,(R Z1780 u102 102),(R Z1780 u102 102)⟩,⟨(R u113 Z2549 113),Z6332,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3434,(R (R Z7425 u30 30) u88 88),Z3434,Z3434⟩⟩,⟨⟨Z960,Z5016,Z960,Z960⟩,⟨Z2020,(R Z5483 u102 102),Z2020,Z2020⟩,⟨(R u113 Z2713 113),(R (R (R Z6855 u30 30) u64 64) u128 128),(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3710,(R (R Z7653 u30 30) u88 88),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R Z166 u8 8),(R Z4154 u78 78),(R Z166 u8 8),(R Z166 u8 8)⟩,⟨(R (R Z1225 u8 8) u23 23),(R Z5132 u78 78),(R (R Z1225 u8 8) u23 23),(R (R Z1225 u8 8) u23 23)⟩,⟨(R u107 Z2241 107),Z5701,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z2946,(R Z7181 u16 16),Z2946,Z2946⟩⟩,⟨⟨(R (R u72 Z402 72) u88 88),Z4502,(R (R u72 Z402 72) u88 88),(R (R u72 Z402 72) u88 88)⟩,⟨(R u93 Z1547 93),(R (R (R Z5227 u23 23) u87 87) u102 102),(R u93 Z1547 93),(R u93 Z1547 93)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z5836 u102 102),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3189,(R Z7327 u16 16),Z3189,Z3189⟩⟩,⟨⟨(R (R Z694 u16 16) u30 30),Z4922,(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨Z1853,Z5354,Z1853,Z1853⟩,⟨(R u49 Z2591 49),(R (R Z6532 u64 64) u128 128),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3496,Z7480,Z3496,Z3496⟩⟩,⟨⟨(R u28 Z997 28),Z5037,(R u28 Z997 28),(R u28 Z997 28)⟩,⟨Z2054,(R (R Z5531 u23 23) u87 87),Z2054,Z2054⟩,⟨Z2760,Z6915,Z2760,Z2760⟩,⟨Z3763,(R Z7682 u88 88),Z3763,Z3763⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3774,(R (R (R Z7704 u30 30) u64 64) u128 128),(R u1 Z8 1)⟩,⟨Z1002,Z5045,Z1002,Z1002⟩,⟨Z2063,(R (R Z5546 u23 23) u87 87),Z2063,Z2063⟩,⟨Z2773,(R (R Z6923 u16 16) u30 30),Z2773,Z2773⟩⟩,⟨⟨Z176,(R Z4166 u78 78),Z176,Z176⟩,⟨(R Z1304 u90 90),(R Z5148 u78 78),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨(R u43 Z2246 43),Z5756,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u26 Z2965 26),(R (R (R Z7187 u16 16) u64 64) u128 128),(R u26 Z2965 26),(R u26 Z2965 26)⟩⟩,⟨⟨(R u65 Z434 65),Z4556,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1572,(R (R Z5232 u23 23) u87 87),Z1572,Z1572⟩,⟨Z2435,Z5853,Z2435,Z2435⟩,⟨Z3203,(R (R Z7338 u16 16) u88 88),Z3203,Z3203⟩⟩,⟨⟨(R Z746 u16 16),(R Z4929 u102 102),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1862,Z5360,Z1862,Z1862⟩,⟨(R u113 Z2612 113),(R (R (R Z6598 u30 30) u64 64) u128 128),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3506,(R Z7492 u30 30),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3854,(R (R Z7731 u64 64) u128 128),(R u65 Z34 65)⟩,⟨(R (R Z1041 u88 88) u92 92),(R (R Z5065 u78 78) u102 102),(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,⟨(R u45 (R u43 Z2115 43) 45),(R (R (R Z5565 u23 23) u87 87) u102 102),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨Z2816,Z6967,Z2816,Z2816⟩⟩,⟨⟨(R u65 Z226 65),Z4266,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1403,(R (R Z5165 u78 78) u102 102),Z1403,Z1403⟩,⟨(R u107 Z2278 107),Z5772,(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨(R u43 Z3009 43),(R (R Z7229 u30 30) u88 88),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R Z509 u90 90),Z4616,(R Z509 u90 90),(R Z509 u90 90)⟩,⟨Z1625,Z5273,Z1625,Z1625⟩,⟨(R u49 Z2497 49),Z5872,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨(R Z3260 u128 128),(R Z7381 u16 16),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R u72 Z811 72),Z4954,(R u72 Z811 72),(R u72 Z811 72)⟩,⟨Z1887,(R Z5396 u102 102),Z1887,Z1887⟩,⟨Z2660,Z6760,Z2660,Z2660⟩,⟨Z3632,(R (R Z7569 u30 30) u88 88),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3883,(R (R Z7807 u64 64) u128 128),(R u65 Z67 65)⟩,⟨Z1102,(R Z5085 u78 78),Z1102,Z1102⟩,⟨Z2202,(R (R Z5585 u23 23) u87 87),Z2202,Z2202⟩,⟨Z2846,(R Z7005 u30 30),Z2846,Z2846⟩⟩,⟨⟨(R Z273 u8 8),(R (R Z4384 u23 23) u87 87),(R Z273 u8 8),(R Z273 u8 8)⟩,⟨(R u28 (R u26 Z1424 26) 28),(R Z5184 u78 78),(R u28 (R u26 Z1424 26) 28),(R u28 (R u26 Z1424 26) 28)⟩,⟨(R u109 Z2319 109),(R Z5792 u102 102),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R Z3073 u64 64),Z7276,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z559,Z4692,Z559,Z559⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5292,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2521 113),(R (R Z6232 u64 64) u128 128),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3372,Z7405,Z3372,Z3372⟩⟩,⟨⟨Z906,Z4992,Z906,Z906⟩,⟨Z1964,(R (R Z5424 u23 23) u87 87),Z1964,Z1964⟩,⟨Z2677,(R (R Z6805 u64 64) u128 128),Z2677,Z2677⟩,⟨Z3679,(R (R Z7622 u64 64) u128 128),Z3679,Z3679⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4104,(R (R Z7842 u64 64) u128 128),(R u65 Z126 65)⟩,⟨(R Z1142 u88 88),(R (R (R Z5108 u23 23) u78 78) u87 87),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u107 Z2228 107),(R Z5682 u102 102),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R (R Z2888 u88 88) u128 128),(R (R Z7106 u64 64) u128 128),(R (R Z2888 u88 88) u128 128),(R (R Z2888 u88 88) u128 128)⟩⟩,⟨⟨(R u72 Z381 72),Z4474,(R u72 Z381 72),(R u72 Z381 72)⟩,⟨(R u93 Z1501 93),(R (R Z5208 u23 23) u87 87),(R u93 Z1501 93),(R u93 Z1501 93)⟩,⟨(R u45 Z2336 45),Z5816,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R u109 Z3145 109),(R (R Z7298 u16 16) u30 30),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨Z618,(R Z4911 u78 78),Z618,Z618⟩,⟨Z1807,Z5311,Z1807,Z1807⟩,⟨(R u113 Z2554 113),(R Z6416 u30 30),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3456,Z7438,Z3456,Z3456⟩⟩,⟨⟨(R Z985 u87 87),Z5023,(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z2038,Z5498,Z2038,Z2038⟩,⟨(R u113 Z2726 113),(R (R Z6873 u64 64) u128 128),(R u113 Z2726 113),(R u113 Z2726 113)⟩,⟨Z3719,(R (R (R Z7666 u64 64) u88 88) u128 128),Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3799,Z7716,(R u65 Z21 65)⟩,⟨(R u28 Z1006 28),Z5050,(R u28 Z1006 28),(R u28 Z1006 28)⟩,⟨Z2080,(R (R Z5550 u23 23) u87 87),Z2080,Z2080⟩,⟨Z2782,Z6933,Z2782,Z2782⟩⟩,⟨⟨Z183,(R Z4184 u78 78),Z183,Z183⟩,⟨(R u26 Z1315 26),(R Z5152 u78 78),(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨(R u43 Z2250 43),Z5760,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z2983,(R Z7193 u30 30),Z2983,Z2983⟩⟩,⟨⟨Z455,Z4570,Z455,Z455⟩,⟨Z1591,Z5249,Z1591,Z1591⟩,⟨(R (R Z2459 u16 16) u64 64),Z5857,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨(R Z3207 u128 128),(R (R (R (R Z7342 u16 16) u64 64) u88 88) u128 128),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨Z755,Z4933,Z755,Z755⟩,⟨Z1869,(R Z5374 u102 102),Z1869,Z1869⟩,⟨(R u113 Z2617 113),(R (R Z6652 u64 64) u128 128),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3524,(R Z7507 u88 88),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3861,(R Z7776 u30 30),(R u1 Z39 1)⟩,⟨(R Z1065 u23 23),(R Z5069 u78 78),(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R Z5572 u23 23) u87 87),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2827,(R (R Z6973 u30 30) u88 88),Z2827,Z2827⟩⟩,⟨⟨(R u65 Z233 65),Z4292,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1410 u92 92),(R (R Z5169 u78 78) u102 102),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u45 Z2301 45),Z5776,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u107 Z3028 107),(R Z7236 u88 88),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨(R u43 Z519 43),(R Z4628 u102 102),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R (R Z1672 u88 88) u92 92),Z5278,(R (R Z1672 u88 88) u92 92),(R (R Z1672 u88 88) u92 92)⟩,⟨(R u113 Z2508 113),Z6012,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3317,(R (R (R Z7387 u16 16) u64 64) u128 128),Z3317,Z3317⟩⟩,⟨⟨(R u72 Z821 72),Z4965,(R u72 Z821 72),(R u72 Z821 72)⟩,⟨(R u45 Z1892 45),Z5408,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2664,(R Z6766 u16 16),Z2664,Z2664⟩,⟨Z3641,Z7583,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3910,(R (R Z7822 u64 64) u128 128),(R u65 Z71 65)⟩,⟨Z1111,(R Z5090 u78 78),Z1111,Z1111⟩,⟨Z2206,Z5665,Z2206,Z2206⟩,⟨Z2853,Z7016,Z2853,Z2853⟩⟩,⟨⟨Z300,(R (R Z4398 u23 23) u87 87),Z300,Z300⟩,⟨(R u28 (R u26 Z1428 26) 28),(R Z5190 u78 78),(R u28 (R u26 Z1428 26) 28),(R u28 (R u26 Z1428 26) 28)⟩,⟨(R u109 Z2324 109),Z5798,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R (R Z3100 u92 92) u128 128),Z7281,(R (R Z3100 u92 92) u128 128),(R (R Z3100 u92 92) u128 128)⟩⟩,⟨⟨(R Z587 u16 16),Z4700,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1754,Z5297,Z1754,Z1754⟩,⟨(R u49 Z2526 49),(R Z6281 u16 16),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3380,Z7412,Z3380,Z3380⟩⟩,⟨⟨(R Z931 u90 90),Z4999,(R Z931 u90 90),(R Z931 u90 90)⟩,⟨Z1996,(R (R Z5428 u23 23) u87 87),Z1996,Z1996⟩,⟨Z2681,(R Z6824 u88 88),Z2681,Z2681⟩,⟨Z3684,(R (R Z7634 u30 30) u88 88),Z3684,Z3684⟩⟩⟩,⟨⟨⟨Z139,Z4120,(R (R Z7848 u64 64) u128 128),Z139⟩,⟨(R Z1147 u88 88),(R (R (R Z5112 u23 23) u78 78) u87 87),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u107 Z2234 107),Z5692,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z2893,(R (R Z7169 u64 64) u128 128),Z2893,Z2893⟩⟩,⟨⟨(R u72 Z388 72),(R Z4482 u102 102),(R u72 Z388 72),(R u72 Z388 72)⟩,⟨(R u93 Z1509 93),Z5217,(R u93 Z1509 93),(R u93 Z1509 93)⟩,⟨(R u109 Z2356 109),(R Z5829 u102 102),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3158,(R Z7305 u16 16),Z3158,Z3158⟩⟩,⟨⟨(R u109 Z657 109),(R Z4915 u78 78),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u107 Z1827 107),(R (R Z5330 u23 23) u87 87),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2558 113),(R (R Z6460 u30 30) u88 88),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3464,(R Z7456 u30 30),Z3464,Z3464⟩⟩,⟨⟨Z990,(R Z5029 u102 102),Z990,Z990⟩,⟨Z2046,(R (R (R Z5524 u23 23) u87 87) u102 102),Z2046,Z2046⟩,⟨Z2749,(R Z6901 u16 16),Z2749,Z2749⟩,⟨Z3737,(R Z7674 u88 88),Z3737,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3816,(R (R Z7722 u64 64) u128 128),(R u65 Z25 65)⟩,⟨Z1018,Z5054,Z1018,Z1018⟩,⟨(R u72 Z2084 72),(R (R Z5557 u23 23) u87 87),(R u72 Z2084 72),(R u72 Z2084 72)⟩,⟨(R Z2786 u102 102),Z6941,(R Z2786 u102 102),(R Z2786 u102 102)⟩⟩,⟨⟨Z187,Z4218,Z187,Z187⟩,⟨(R u28 (R u26 Z1322 26) 28),(R Z5156 u78 78),(R u28 (R u26 Z1322 26) 28),(R u28 (R u26 Z1322 26) 28)⟩,⟨(R u107 Z2270 107),(R Z5764 u102 102),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z2993,(R (R Z7201 u64 64) u128 128),Z2993,Z2993⟩⟩,⟨⟨(R u26 Z475 26),Z4586,(R u26 Z475 26),(R u26 Z475 26)⟩,⟨Z1604,Z5255,Z1604,Z1604⟩,⟨(R Z2482 u128 128),Z5862,(R Z2482 u128 128),(R Z2482 u128 128)⟩,⟨Z3211,(R (R Z7364 u16 16) u30 30),Z3211,Z3211⟩⟩,⟨⟨Z772,(R (R Z4938 u23 23) u87 87),Z772,Z772⟩,⟨Z1877,Z5379,Z1877,Z1877⟩,⟨Z2646,(R (R Z6708 u64 64) u128 128),Z2646,Z2646⟩,⟨Z3547,(R (R (R Z7538 u30 30) u64 64) u128 128),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3874,(R Z7784 u30 30),(R u1 Z43 1)⟩,⟨(R u93 Z1077 93),(R (R (R Z5074 u23 23) u78 78) u87 87),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z2177,(R (R Z5576 u23 23) u87 87),Z2177,Z2177⟩,⟨(R Z2836 u87 87),(R Z6983 u30 30),(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨Z247,Z4299,Z247,Z247⟩,⟨(R u28 (R u26 Z1415 26) 28),(R Z5174 u78 78),(R u28 (R u26 Z1415 26) 28),(R u28 (R u26 Z1415 26) 28)⟩,⟨(R u45 Z2310 45),Z5780,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u107 Z3037 107),Z7246,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R u107 Z545 107),(R Z4648 u102 102),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R (R (R Z1676 u88 88) u92 92) u128 128),Z5282,(R (R (R Z1676 u88 88) u92 92) u128 128),(R (R (R Z1676 u88 88) u92 92) u128 128)⟩,⟨(R u113 Z2512 113),Z6094,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3327,(R (R (R Z7391 u16 16) u64 64) u128 128),Z3327,Z3327⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R (R Z4971 u23 23) u87 87) u102 102),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u109 Z1936 109),Z5414,(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨Z2669,(R (R (R Z6778 u16 16) u64 64) u128 128),Z2669,Z2669⟩,⟨Z3654,(R Z7598 u30 30),Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4064,(R (R Z7831 u64 64) u128 128),(R u1 Z91 1)⟩,⟨Z1128,(R Z5096 u78 78),Z1128,Z1128⟩,⟨(R u43 Z2214 43),Z5669,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R Z2862 u64 64),Z7032,(R Z2862 u64 64),(R Z2862 u64 64)⟩⟩,⟨⟨(R (R Z323 u8 8) u23 23),(R (R Z4408 u23 23) u87 87),(R (R Z323 u8 8) u23 23),(R (R Z323 u8 8) u23 23)⟩,⟨(R u28 Z1432 28),Z5196,(R u28 Z1432 28),(R u28 Z1432 28)⟩,⟨(R u109 Z2328 109),Z5805,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R (R Z3104 u92 92) u128 128),(R (R Z7286 u64 64) u128 128),(R (R Z3104 u92 92) u128 128),(R (R Z3104 u92 92) u128 128)⟩⟩,⟨⟨Z604,Z4720,Z604,Z604⟩,⟨Z1772,Z5301,Z1772,Z1772⟩,⟨(R u49 Z2530 49),(R Z6304 u88 88),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3390,Z7421,Z3390,Z3390⟩⟩,⟨⟨(R Z957 u23 23),(R Z5013 u102 102),(R Z957 u23 23),(R Z957 u23 23)⟩,⟨Z2015,Z5449,Z2015,Z2015⟩,⟨(R u49 Z2694 49),(R Z6849 u30 30),(R u49 Z2694 49),(R u49 Z2694 49)⟩,⟨Z3696,(R Z7640 u88 88),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),(R Z4144 u78 78),(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R (R Z1222 u8 8) u23 23),(R Z5129 u78 78),(R (R Z1222 u8 8) u23 23),(R (R Z1222 u8 8) u23 23)⟩,⟨(R u107 Z2238 107),Z5697,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u113 Z2930 113),(R (R Z7176 u16 16) u88 88),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨(R u72 Z397 72),Z4492,(R u72 Z397 72),(R u72 Z397 72)⟩,⟨(R u93 Z1516 93),(R (R Z5223 u23 23) u87 87),(R u93 Z1516 93),(R u93 Z1516 93)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z5833 u102 102),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨(R (R Z3182 u30 30) u64 64),(R (R Z7320 u16 16) u88 88),(R (R Z3182 u30 30) u64 64),(R (R Z3182 u30 30) u64 64)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4919 u78 78),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1837,(R (R Z5338 u23 23) u87 87),Z1837,Z1837⟩,⟨(R u49 Z2587 49),(R (R (R Z6492 u64 64) u88 88) u128 128),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3489,(R (R Z7467 u64 64) u128 128),Z3489,Z3489⟩⟩,⟨⟨(R u28 Z994 28),(R Z5034 u102 102),(R u28 Z994 28),(R u28 Z994 28)⟩,⟨Z2050,(R (R Z5528 u23 23) u87 87),Z2050,Z2050⟩,⟨Z2757,Z6906,Z2757,Z2757⟩,⟨Z3760,(R Z7678 u88 88),Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3827,(R (R Z7726 u64 64) u128 128),(R u65 Z29 65)⟩,⟨(R (R Z1036 u88 88) u92 92),(R (R (R Z5059 u23 23) u78 78) u87 87),(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨(R u72 Z2094 72),(R (R (R Z5561 u23 23) u87 87) u102 102),(R u72 Z2094 72),(R u72 Z2094 72)⟩,⟨Z2801,(R (R Z6958 u64 64) u128 128),Z2801,Z2801⟩⟩,⟨⟨(R u1 Z200 1),Z4244,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u28 Z1361 28),(R Z5161 u78 78),(R u28 Z1361 28),(R u28 Z1361 28)⟩,⟨(R u107 Z2274 107),Z5768,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨(R Z2997 u90 90),Z7223,(R Z2997 u90 90),(R Z2997 u90 90)⟩⟩,⟨⟨Z500,Z4598,Z500,Z500⟩,⟨(R u93 Z1611 93),(R Z5269 u102 102),(R u93 Z1611 93),(R u93 Z1611 93)⟩,⟨(R Z2486 u128 128),Z5868,(R Z2486 u128 128),(R Z2486 u128 128)⟩,⟨(R Z3236 u64 64),(R Z7373 u16 16),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩,⟨⟨Z776,Z4949,Z776,Z776⟩,⟨Z1883,Z5386,Z1883,Z1883⟩,⟨Z2651,(R Z6722 u30 30),Z2651,Z2651⟩,⟨Z3615,(R (R Z7563 u64 64) u128 128),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3879,(R (R (R Z7793 u30 30) u64 64) u128 128),(R u65 Z63 65)⟩,⟨Z1096,(R Z5081 u78 78),Z1096,Z1096⟩,⟨Z2198,(R (R Z5580 u23 23) u87 87),Z2198,Z2198⟩,⟨Z2840,(R (R Z6991 u64 64) u128 128),Z2840,Z2840⟩⟩,⟨⟨(R Z269 u8 8),Z4352,(R Z269 u8 8),(R Z269 u8 8)⟩,⟨(R u28 Z1419 28),(R Z5179 u78 78),(R u28 Z1419 28),(R u28 Z1419 28)⟩,⟨(R u109 Z2314 109),Z5785,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u107 Z3045 107),(R (R (R Z7264 u30 30) u64 64) u128 128),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R u107 Z554 107),Z4677,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R u49 (R u1 Z1694 1) 49),(R Z5288 u102 102),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u113 Z2516 113),(R (R Z6168 u64 64) u128 128),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3352,(R (R (R Z7396 u16 16) u64 64) u128 128),Z3352,Z3352⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4975 u23 23) u87 87),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1955,(R (R Z5419 u23 23) u87 87),Z1955,Z1955⟩,⟨Z2673,Z6788,Z2673,Z2673⟩,⟨Z3672,(R Z7603 u30 30),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4088,(R (R Z7836 u64 64) u128 128),(R u65 Z116 65)⟩,⟨Z1138,(R (R (R Z5103 u23 23) u78 78) u87 87),Z1138,Z1138⟩,⟨(R u43 Z2224 43),Z5674,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z2869,Z7049,Z2869,Z2869⟩⟩,⟨⟨(R u72 Z333 72),(R (R Z4414 u23 23) u87 87),(R u72 Z333 72),(R u72 Z333 72)⟩,⟨(R u93 Z1497 93),Z5203,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2332 45),Z5810,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u109 Z3137 109),(R (R Z7291 u64 64) u128 128),(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨(R Z614 u92 92),(R Z4905 u78 78),(R Z614 u92 92),(R Z614 u92 92)⟩,⟨Z1781,Z5307,Z1781,Z1781⟩,⟨(R u113 Z2550 113),(R (R Z6346 u64 64) u128 128),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3451,(R Z7428 u88 88),Z3451,Z3451⟩⟩,⟨⟨Z970,Z5017,Z970,Z970⟩,⟨Z2021,Z5488,Z2021,Z2021⟩,⟨(R u113 Z2714 113),Z6859,(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3712,(R (R Z7654 u30 30) u88 88),Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R Z167 u8 8),(R Z4156 u78 78),(R Z167 u8 8),(R Z167 u8 8)⟩,⟨(R (R Z1226 u8 8) u23 23),(R Z5133 u78 78),(R (R Z1226 u8 8) u23 23),(R (R Z1226 u8 8) u23 23)⟩,⟨Z2242,Z5705,Z2242,Z2242⟩,⟨Z2947,(R Z7183 u16 16),Z2947,Z2947⟩⟩,⟨⟨(R (R u72 Z403 72) u88 88),Z4506,(R (R u72 Z403 72) u88 88),(R (R u72 Z403 72) u88 88)⟩,⟨(R u93 Z1549 93),(R (R Z5228 u23 23) u87 87),(R u93 Z1549 93),(R u93 Z1549 93)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z5837 u102 102),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3191,(R Z7328 u16 16),Z3191,Z3191⟩⟩,⟨⟨(R (R Z695 u16 16) u30 30),(R (R Z4923 u23 23) u87 87),(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨Z1856,(R Z5355 u102 102),Z1856,Z1856⟩,⟨(R u113 Z2602 113),(R Z6574 u30 30),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3498,(R (R Z7482 u64 64) u128 128),Z3498,Z3498⟩⟩,⟨⟨(R u28 Z998 28),Z5038,(R u28 Z998 28),(R u28 Z998 28)⟩,⟨Z2055,(R (R Z5542 u23 23) u87 87),Z2055,Z2055⟩,⟨Z2762,(R (R Z6916 u64 64) u128 128),Z2762,Z2762⟩,⟨Z3764,(R (R (R Z7684 u64 64) u88 88) u128 128),Z3764,Z3764⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3793,(R (R Z7711 u64 64) u128 128),(R u1 Z18 1)⟩,⟨(R u28 Z1003 28),Z5046,(R u28 Z1003 28),(R u28 Z1003 28)⟩,⟨Z2066,(R (R Z5547 u23 23) u87 87),Z2066,Z2066⟩,⟨Z2775,(R Z6925 u16 16),Z2775,Z2775⟩⟩,⟨⟨(R u72 Z178 72),(R Z4168 u78 78),(R u72 Z178 72),(R u72 Z178 72)⟩,⟨(R u28 (R u26 Z1309 26) 28),(R (R Z5149 u78 78) u102 102),(R u28 (R u26 Z1309 26) 28),(R u28 (R u26 Z1309 26) 28)⟩,⟨(R u43 Z2247 43),Z5757,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z2973,Z7189,Z2973,Z2973⟩⟩,⟨⟨(R u65 Z437 65),(R Z4558 u102 102),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1578,(R (R Z5233 u23 23) u87 87),Z1578,Z1578⟩,⟨(R Z2456 u64 64),Z5854,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3204,(R (R Z7339 u16 16) u88 88),Z3204,Z3204⟩⟩,⟨⟨(R Z747 u16 16),Z4930,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1863,Z5361,Z1863,Z1863⟩,⟨(R u113 Z2613 113),(R (R (R Z6599 u30 30) u64 64) u128 128),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3517,(R (R Z7500 u64 64) u128 128),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3858,(R (R Z7732 u64 64) u128 128),(R u1 Z36 1)⟩,⟨Z1042,(R Z5066 u78 78),Z1042,Z1042⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R Z5566 u23 23) u87 87),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2818,Z6969,Z2818,Z2818⟩⟩,⟨⟨(R u65 Z227 65),Z4274,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1407 u92 92),(R (R Z5166 u78 78) u102 102),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨Z2294,Z5773,Z2294,Z2294⟩,⟨(R u43 Z3011 43),(R Z7233 u88 88),(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨(R (R Z510 u78 78) u90 90),Z4620,(R (R Z510 u78 78) u90 90),(R (R Z510 u78 78) u90 90)⟩,⟨(R u28 Z1630 28),Z5274,(R u28 Z1630 28),(R u28 Z1630 28)⟩,⟨(R u49 Z2505 49),Z5972,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R Z3261 u128 128),(R (R (R Z7382 u16 16) u64 64) u128 128),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨(R u72 Z812 72),Z4960,(R u72 Z812 72),(R u72 Z812 72)⟩,⟨Z1888,Z5399,Z1888,Z1888⟩,⟨Z2661,Z6762,Z2661,Z2661⟩,⟨Z3633,(R Z7576 u88 88),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3884,(R (R Z7814 u64 64) u128 128),(R u65 Z68 65)⟩,⟨Z1105,(R Z5086 u78 78),Z1105,Z1105⟩,⟨Z2203,(R (R Z5586 u23 23) u87 87),Z2203,Z2203⟩,⟨Z2847,(R Z7007 u30 30),Z2847,Z2847⟩⟩,⟨⟨(R u72 Z276 72),(R (R Z4388 u23 23) u87 87),(R u72 Z276 72),(R u72 Z276 72)⟩,⟨(R u28 (R u26 Z1425 26) 28),(R Z5187 u78 78),(R u28 (R u26 Z1425 26) 28),(R u28 (R u26 Z1425 26) 28)⟩,⟨(R u109 Z2320 109),(R Z5793 u102 102),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3080,(R (R Z7277 u64 64) u128 128),Z3080,Z3080⟩⟩,⟨⟨Z565,Z4693,Z565,Z565⟩,⟨Z1731,Z5293,Z1731,Z1731⟩,⟨Z2522,(R Z6236 u16 16),Z2522,Z2522⟩,⟨Z3373,Z7406,Z3373,Z3373⟩⟩,⟨⟨Z921,(R Z4994 u102 102),Z921,Z921⟩,⟨Z1965,(R (R Z5425 u23 23) u87 87),Z1965,Z1965⟩,⟨Z2678,(R Z6809 u30 30),Z2678,Z2678⟩,⟨Z3680,(R (R Z7626 u64 64) u128 128),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4108,Z7843,(R u65 Z127 65)⟩,⟨(R Z1143 u88 88),(R (R (R Z5109 u23 23) u78 78) u87 87),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u107 Z2229 107),(R Z5685 u102 102),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R (R Z2890 u88 88) u128 128),(R (R (R Z7117 u64 64) u88 88) u128 128),(R (R Z2890 u88 88) u128 128),(R (R Z2890 u88 88) u128 128)⟩⟩,⟨⟨(R u72 Z383 72),Z4476,(R u72 Z383 72),(R u72 Z383 72)⟩,⟨(R u93 Z1503 93),Z5210,(R u93 Z1503 93),(R u93 Z1503 93)⟩,⟨(R u45 Z2337 45),(R Z5818 u102 102),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z7300 u16 16),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u45 Z622 45),(R Z4912 u78 78),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R u107 Z1815 107),Z5312,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2555 113),(R (R Z6446 u64 64) u128 128),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3458,Z7440,Z3458,Z3458⟩⟩,⟨⟨Z986,Z5024,Z986,Z986⟩,⟨Z2041,Z5499,Z2041,Z2041⟩,⟨Z2731,(R (R Z6877 u64 64) u128 128),Z2731,Z2731⟩,⟨Z3721,(R Z7667 u88 88),Z3721,Z3721⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3800,(R (R Z7717 u64 64) u128 128),(R u65 Z22 65)⟩,⟨(R u28 Z1007 28),Z5051,(R u28 Z1007 28),(R u28 Z1007 28)⟩,⟨Z2081,(R (R Z5553 u23 23) u87 87),Z2081,Z2081⟩,⟨(R Z2783 u102 102),(R Z6934 u88 88),(R Z2783 u102 102),(R Z2783 u102 102)⟩⟩,⟨⟨(R u72 Z184 72),(R Z4188 u78 78),(R u72 Z184 72),(R u72 Z184 72)⟩,⟨(R u26 Z1316 26),(R Z5153 u78 78),(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨(R u43 Z2251 43),(R Z5761 u102 102),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z2984,Z7196,Z2984,Z2984⟩⟩,⟨⟨Z459,Z4572,Z459,Z459⟩,⟨(R u93 Z1599 93),(R Z5250 u102 102),(R u93 Z1599 93),(R u93 Z1599 93)⟩,⟨(R (R Z2460 u16 16) u64 64),Z5858,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨(R Z3208 u128 128),(R (R Z7344 u16 16) u30 30),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨Z756,Z4934,Z756,Z756⟩,⟨Z1873,Z5376,Z1873,Z1873⟩,⟨Z2626,(R (R Z6672 u64 64) u128 128),Z2626,Z2626⟩,⟨Z3525,(R (R (R Z7511 u64 64) u88 88) u128 128),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3866,(R Z7777 u30 30),(R u1 Z40 1)⟩,⟨(R Z1067 u29 29),(R Z5070 u78 78),(R Z1067 u29 29),(R Z1067 u29 29)⟩,⟨Z2155,(R (R Z5573 u23 23) u87 87),Z2155,Z2155⟩,⟨Z2830,(R Z6975 u88 88),Z2830,Z2830⟩⟩,⟨⟨(R u65 Z237 65),Z4293,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z1411 u92 92),(R (R Z5170 u78 78) u102 102),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u45 Z2306 45),Z5777,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u107 Z3031 107),(R (R (R Z7237 u64 64) u88 88) u128 128),(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨(R u43 Z522 43),(R Z4632 u102 102),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R (R (R Z1673 u88 88) u92 92) u128 128),Z5279,(R (R (R Z1673 u88 88) u92 92) u128 128),(R (R (R Z1673 u88 88) u92 92) u128 128)⟩,⟨(R u113 Z2509 113),(R (R Z6028 u64 64) u128 128),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3321,(R Z7388 u16 16),Z3321,Z3321⟩⟩,⟨⟨Z822,(R (R Z4967 u23 23) u87 87),Z822,Z822⟩,⟨Z1913,Z5410,Z1913,Z1913⟩,⟨Z2665,(R (R Z6767 u16 16) u88 88),Z2665,Z2665⟩,⟨Z3651,Z7584,Z3651,Z3651⟩⟩⟩,⟨⟨⟨Z87,(R (R Z3918 u23 23) u87 87),(R (R Z7826 u64 64) u128 128),Z87⟩,⟨Z1114,(R Z5093 u78 78),Z1114,Z1114⟩,⟨(R u43 Z2210 43),Z5666,(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨Z2856,(R (R Z7021 u64 64) u128 128),Z2856,Z2856⟩⟩,⟨⟨Z315,(R (R Z4400 u23 23) u87 87),Z315,Z315⟩,⟨(R u28 (R u26 Z1429 26) 28),(R Z5191 u78 78),(R u28 (R u26 Z1429 26) 28),(R u28 (R u26 Z1429 26) 28)⟩,⟨(R u109 Z2325 109),Z5802,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R (R Z3101 u92 92) u128 128),(R (R Z7282 u64 64) u128 128),(R (R Z3101 u92 92) u128 128),(R (R Z3101 u92 92) u128 128)⟩⟩,⟨⟨Z592,Z4704,Z592,Z592⟩,⟨Z1755,Z5298,Z1755,Z1755⟩,⟨(R u49 Z2527 49),(R Z6285 u16 16),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3382,(R Z7414 u30 30),Z3382,Z3382⟩⟩,⟨⟨Z932,Z5000,Z932,Z932⟩,⟨Z1999,(R (R Z5429 u23 23) u87 87),Z1999,Z1999⟩,⟨(R u49 Z2682 49),(R (R (R Z6828 u64 64) u88 88) u128 128),(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3686,(R Z7637 u88 88),Z3686,Z3686⟩⟩⟩,⟨⟨⟨Z141,(R Z4132 u78 78),(R (R Z7850 u64 64) u128 128),Z141⟩,⟨Z1212,(R (R (R Z5113 u23 23) u78 78) u87 87),Z1212,Z1212⟩,⟨(R u107 Z2235 107),Z5693,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u113 Z2921 113),(R Z7173 u16 16),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u72 Z390 72),(R Z4484 u102 102),(R u72 Z390 72),(R u72 Z390 72)⟩,⟨(R u93 Z1513 93),Z5218,(R u93 Z1513 93),(R u93 Z1513 93)⟩,⟨(R u109 Z2358 109),(R Z5830 u102 102),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R Z3179 u64 64),(R (R (R Z7306 u16 16) u64 64) u128 128),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u109 Z659 109),(R Z4916 u78 78),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u107 Z1828 107),(R (R Z5333 u23 23) u87 87),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2575,(R Z6476 u88 88),Z2575,Z2575⟩,⟨Z3465,(R Z7457 u30 30),Z3465,Z3465⟩⟩,⟨⟨(R u28 Z991 28),(R Z5031 u102 102),(R u28 Z991 28),(R u28 Z991 28)⟩,⟨Z2047,(R (R Z5525 u23 23) u87 87),Z2047,Z2047⟩,⟨Z2750,Z6902,Z2750,Z2750⟩,⟨Z3756,(R Z7675 u88 88),Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3817,Z7723,(R u65 Z26 65)⟩,⟨Z1019,Z5055,Z1019,Z1019⟩,⟨(R u72 Z2085 72),(R (R Z5558 u23 23) u87 87),(R u72 Z2085 72),(R u72 Z2085 72)⟩,⟨Z2787,Z6942,Z2787,Z2787⟩⟩,⟨⟨Z191,Z4226,Z191,Z191⟩,⟨(R u28 (R u26 Z1323 26) 28),(R (R Z5157 u78 78) u102 102),(R u28 (R u26 Z1323 26) 28),(R u28 (R u26 Z1323 26) 28)⟩,⟨(R u107 Z2271 107),(R Z5765 u102 102),(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨(R Z2994 u90 90),(R Z7215 u88 88),(R Z2994 u90 90),(R Z2994 u90 90)⟩⟩,⟨⟨(R u26 Z476 26),Z4588,(R u26 Z476 26),(R u26 Z476 26)⟩,⟨Z1605,Z5256,Z1605,Z1605⟩,⟨Z2483,Z5864,Z2483,Z2483⟩,⟨(R Z3232 u64 64),(R (R Z7366 u16 16) u30 30),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z773,Z4940,Z773,Z773⟩,⟨Z1879,Z5380,Z1879,Z1879⟩,⟨Z2647,(R (R Z6709 u64 64) u128 128),Z2647,Z2647⟩,⟨Z3550,(R (R Z7551 u64 64) u128 128),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3875,(R Z7785 u30 30),(R u1 Z44 1)⟩,⟨(R u93 Z1088 93),(R Z5076 u78 78),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z2178,(R (R Z5577 u23 23) u87 87),Z2178,Z2178⟩,⟨(R Z2837 u87 87),Z6987,(R Z2837 u87 87),(R Z2837 u87 87)⟩⟩,⟨⟨Z266,Z4300,Z266,Z266⟩,⟨(R u28 (R u26 Z1416 26) 28),(R Z5175 u78 78),(R u28 (R u26 Z1416 26) 28),(R u28 (R u26 Z1416 26) 28)⟩,⟨(R u45 Z2311 45),Z5781,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R u107 Z3041 107),(R (R Z7247 u64 64) u128 128),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R u107 Z547 107),Z4673,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R (R (R Z1677 u88 88) u92 92) u128 128),Z5283,(R (R (R Z1677 u88 88) u92 92) u128 128),(R (R (R Z1677 u88 88) u92 92) u128 128)⟩,⟨(R u113 Z2513 113),Z6096,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3328,(R Z7392 u16 16),Z3328,Z3328⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4972 u23 23) u87 87),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1939 u102 102),Z5415,(R Z1939 u102 102),(R Z1939 u102 102)⟩,⟨Z2670,Z6779,Z2670,Z2670⟩,⟨Z3656,(R Z7599 u30 30),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4068 u23 23) u87 87),(R (R Z7832 u64 64) u128 128),(R u1 Z100 1)⟩,⟨Z1129,(R Z5098 u78 78),Z1129,Z1129⟩,⟨(R u43 Z2217 43),Z5670,(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨(R Z2864 u64 64),(R (R Z7033 u64 64) u128 128),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R u72 Z328 72),(R (R Z4409 u23 23) u87 87),(R u72 Z328 72),(R u72 Z328 72)⟩,⟨(R u93 Z1493 93),Z5198,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2329,Z5806,Z2329,Z2329⟩,⟨Z3105,Z7287,Z3105,Z3105⟩⟩,⟨⟨Z606,Z4724,Z606,Z606⟩,⟨(R Z1778 u102 102),Z5304,(R Z1778 u102 102),(R Z1778 u102 102)⟩,⟨(R u49 Z2531 49),(R Z6314 u30 30),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3403,(R (R Z7422 u64 64) u128 128),Z3403,Z3403⟩⟩,⟨⟨(R Z958 u23 23),Z5014,(R Z958 u23 23),(R Z958 u23 23)⟩,⟨Z2017,Z5478,Z2017,Z2017⟩,⟨(R u113 Z2708 113),(R Z6850 u30 30),(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3707,(R Z7641 u88 88),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),(R Z4150 u78 78),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R Z1223 u23 23),(R (R Z5130 u78 78) u102 102),(R Z1223 u23 23),(R Z1223 u23 23)⟩,⟨(R u107 Z2239 107),Z5699,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u113 Z2934 113),(R Z7177 u16 16),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R (R u72 Z400 72) u88 88),Z4494,(R (R u72 Z400 72) u88 88),(R (R u72 Z400 72) u88 88)⟩,⟨(R u93 Z1517 93),(R (R Z5225 u23 23) u87 87),(R u93 Z1517 93),(R u93 Z1517 93)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z5834 u102 102),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨(R Z3183 u30 30),(R (R Z7323 u16 16) u30 30),(R Z3183 u30 30),(R Z3183 u30 30)⟩⟩,⟨⟨(R (R Z692 u16 16) u30 30),(R Z4920 u78 78),(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨Z1849,(R (R Z5339 u23 23) u87 87),Z1849,Z1849⟩,⟨(R u49 Z2588 49),Z6518,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3491,(R (R Z7473 u64 64) u128 128),Z3491,Z3491⟩⟩,⟨⟨Z995,(R Z5035 u102 102),Z995,Z995⟩,⟨Z2051,(R (R Z5529 u23 23) u87 87),Z2051,Z2051⟩,⟨Z2758,(R Z6908 u30 30),Z2758,Z2758⟩,⟨Z3761,(R Z7679 u88 88),Z3761,Z3761⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3829,Z7727,(R u65 Z30 65)⟩,⟨(R (R Z1037 u88 88) u92 92),(R Z5061 u78 78),(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨(R u72 Z2095 72),(R (R (R Z5562 u23 23) u87 87) u102 102),(R u72 Z2095 72),(R u72 Z2095 72)⟩,⟨Z2804,(R Z6959 u88 88),Z2804,Z2804⟩⟩,⟨⟨(R u1 Z206 1),Z4252,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u28 Z1362 28),(R Z5162 u78 78),(R u28 Z1362 28),(R u28 Z1362 28)⟩,⟨(R u107 Z2275 107),Z5769,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R Z2998 u90 90),Z7225,(R Z2998 u90 90),(R Z2998 u90 90)⟩⟩,⟨⟨(R (R Z506 u78 78) u90 90),Z4600,(R (R Z506 u78 78) u90 90),(R (R Z506 u78 78) u90 90)⟩,⟨(R u93 Z1614 93),Z5270,(R u93 Z1614 93),(R u93 Z1614 93)⟩,⟨(R u49 Z2490 49),Z5869,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3237,(R (R (R Z7376 u16 16) u64 64) u128 128),Z3237,Z3237⟩⟩,⟨⟨(R u72 Z808 72),Z4950,(R u72 Z808 72),(R u72 Z808 72)⟩,⟨Z1884,(R Z5392 u102 102),Z1884,Z1884⟩,⟨Z2653,(R (R Z6730 u64 64) u128 128),Z2653,Z2653⟩,⟨Z3618,(R (R Z7565 u64 64) u128 128),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3880,(R (R (R Z7795 u30 30) u64 64) u128 128),(R u65 Z64 65)⟩,⟨Z1098,(R Z5082 u78 78),Z1098,Z1098⟩,⟨Z2199,(R (R Z5582 u23 23) u87 87),Z2199,Z2199⟩,⟨Z2841,(R Z7002 u30 30),Z2841,Z2841⟩⟩,⟨⟨(R Z270 u8 8),(R (R Z4374 u23 23) u87 87),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R u28 Z1420 28),(R Z5180 u78 78),(R u28 Z1420 28),(R u28 Z1420 28)⟩,⟨(R u109 Z2315 109),Z5786,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3047,(R (R Z7271 u64 64) u128 128),Z3047,Z3047⟩⟩,⟨⟨(R u107 Z556 107),Z4679,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u49 (R u1 Z1697 1) 49),(R Z5289 u102 102),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u113 Z2517 113),Z6218,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3353,(R (R (R Z7397 u16 16) u64 64) u128 128),Z3353,Z3353⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4976 u23 23) u87 87),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1956,(R (R Z5421 u23 23) u87 87),Z1956,Z1956⟩,⟨Z2674,(R (R Z6792 u64 64) u128 128),Z2674,Z2674⟩,⟨Z3674,(R (R (R Z7604 u30 30) u64 64) u128 128),Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4092 u102 102),Z7837,(R u65 Z117 65)⟩,⟨Z1139,(R (R (R Z5105 u23 23) u78 78) u87 87),Z1139,Z1139⟩,⟨(R u43 Z2225 43),Z5675,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z2872,(R Z7055 u16 16),Z2872,Z2872⟩⟩,⟨⟨(R u72 Z335 72),(R (R Z4416 u23 23) u87 87),(R u72 Z335 72),(R u72 Z335 72)⟩,⟨(R u93 Z1498 93),Z5204,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2333 45),Z5811,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R u109 Z3139 109),(R (R Z7292 u64 64) u128 128),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨(R Z615 u92 92),(R Z4906 u78 78),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨(R Z1782 u102 102),Z5308,(R Z1782 u102 102),(R Z1782 u102 102)⟩,⟨(R u113 Z2551 113),(R (R Z6348 u64 64) u128 128),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3452,(R Z7429 u88 88),Z3452,Z3452⟩⟩,⟨⟨Z971,Z5018,Z971,Z971⟩,⟨Z2025,Z5494,Z2025,Z2025⟩,⟨(R u113 Z2718 113),(R (R Z6862 u64 64) u128 128),(R u113 Z2718 113),(R u113 Z2718 113)⟩,⟨Z3713,(R (R Z7655 u30 30) u88 88),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u72 Z172 72),(R (R Z4158 u78 78) u102 102),(R u72 Z172 72),(R u72 Z172 72)⟩,⟨(R Z1227 u8 8),(R Z5135 u78 78),(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨(R u43 Z2243 43),Z5707,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z2958,(R Z7184 u16 16),Z2958,Z2958⟩⟩,⟨⟨(R (R u72 Z404 72) u88 88),Z4508,(R (R u72 Z404 72) u88 88),(R (R u72 Z404 72) u88 88)⟩,⟨(R u93 Z1554 93),(R (R Z5229 u23 23) u87 87),(R u93 Z1554 93),(R u93 Z1554 93)⟩,⟨(R u109 (R u107 Z2419 107) 109),Z5839,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3193,(R Z7330 u16 16),Z3193,Z3193⟩⟩,⟨⟨(R Z696 u30 30),Z4925,(R Z696 u30 30),(R Z696 u30 30)⟩,⟨Z1858,Z5356,Z1858,Z1858⟩,⟨(R u113 Z2603 113),(R Z6578 u30 30),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3500,(R (R Z7485 u64 64) u128 128),Z3500,Z3500⟩⟩,⟨⟨Z999,Z5042,Z999,Z999⟩,⟨Z2057,(R (R (R Z5543 u23 23) u87 87) u102 102),Z2057,Z2057⟩,⟨Z2764,(R Z6917 u16 16),Z2764,Z2764⟩,⟨Z3765,(R (R (R Z7686 u64 64) u88 88) u128 128),Z3765,Z3765⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34570 ok34570)
