import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1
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
private def s33603 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3408225) (lf 57349) (lf 57349)) (node (lf 15944730714125) (lf 123155503644696) (lf 15944730714125) (lf 15944730714125)) (node (lf 864792845495992472) (lf 1004403881369075724) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 6510321693) (lf 93469226663978) (lf 6510321693) (lf 6510321693))) (node (node (lf 79791760605864921497911300) (lf 107215269134364) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 6912663591) (lf 1135020364117164060) (lf 6912663591) (lf 6912663591)) (node (lf 46734412128261) (lf 1826924) (lf 46734412128261) (lf 46734412128261)) (node (lf 15503777959) (lf 828753597881057318) (lf 15503777959) (lf 15503777959))) (node (node (lf 2080514063) (lf 1008922877850550356) (lf 2080514063) (lf 2080514063)) (node (lf 7449600039) (lf 7527172394363048755240) (lf 7449600039) (lf 7449600039)) (node (lf 59928820162573) (lf 9127657480) (lf 59928820162573) (lf 59928820162573)) (node (lf 1693417238545760312) (lf 16375513196) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 810731505810817156) (lf 9298077826646756917264) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1098979476296204436) (lf 109963377180726) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 974919) (lf 747685508603494414) (lf 974919) (lf 974919)) (lf 3178789))) (node (node (node (lf 1335443) (lf 3244397) (lf 1335443) (lf 1335443)) (node (lf 105014166282383) (lf 900812289282998300) (lf 105014166282383) (lf 105014166282383)) (node (lf 138001260109995) (lf 950360685974847502) (lf 138001260109995) (lf 138001260109995)) (node (lf 778271) (lf 16375873652) (lf 778271) (lf 778271))) (node (node (lf 6198790635083801870468) (lf 10940039198) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 57727112241161) (lf 7600833264370896437278) (lf 57727112241161) (lf 57727112241161)) (node (lf 8412670170696942895236) (lf 630578721601978376) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 13429788191944845590572) (lf 101166478721066) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 927828394254614662) (lf 7084234350616960499728) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 32439284441139) (lf 7600959372857044434988) (lf 32439284441139) (lf 32439284441139)) (node (lf 61028331806735) (lf 720654015100207116) (lf 61028331806735) (lf 61028331806735)) (lf 1711436586065690716)) (node (node (lf 10268893319) (lf 6346391613663047041048) (lf 10268893319) (lf 10268893319)) (node (lf 105015777091735) (lf 123157785346106) (lf 105015777091735) (lf 105015777091735)) (node (lf 1630359) (lf 101164599672846) (lf 1630359) (lf 1630359)) (lf 3506485))) (node (node (node (lf 11074084997) (lf 3539321) (lf 11074084997) (lf 11074084997)) (node (lf 1008894837821472912) (lf 1008905279020367900) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 4228341791) (lf 14966587500) (lf 4228341791) (lf 4228341791)) (node (lf 1990885) (lf 747687703466000420) (lf 1990885) (lf 1990885))) (node (node (lf 10403045515) (lf 13087703092) (lf 10403045515) (lf 10403045515)) (node (lf 1400875) (lf 9297996769550045495326) (lf 1400875) (lf 1400875)) (node (lf 44535120437257) (lf 1098966279136378888) (lf 44535120437257) (lf 44535120437257)) (node (lf 8389566565) (lf 11946033202) (lf 8389566565) (lf 8389566565))) (node (node (lf 10805715087) (lf 86871082516496) (lf 10805715087) (lf 10805715087)) (node (lf 8929061901273753084066) (lf 7379562419573154644020) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 53331750395977) (lf 90169349013516) (lf 53331750395977) (lf 53331750395977)) (lf 3358983)) (node (node (lf 84122774184073) (lf 7527046284777389129752) (lf 84122774184073) (lf 84122774184073)) (node (lf 1515577) (lf 8265096213702441074752) (lf 1515577) (lf 1515577)) (node (lf 15101272265) (lf 87970863218708) (lf 15101272265) (lf 15101272265)) (lf 3473729))) (node (node (node (lf 11208302727) (lf 900827137522073616) (lf 11208302727) (lf 11208302727)) (node (lf 88255274378863047984037892) (lf 927847081589604380) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 21475369016) (lf 122606955905066) (lf 21475369016) (lf 21475369016)) (node (lf 7047258181) (lf 11006754852) (lf 7047258181) (lf 7047258181))) (node (node (lf 81000834017453136398098442) (lf 954870336271843392) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 59926403964941) (lf 7084360464600666636328) (lf 59926403964941) (lf 59926403964941)) (node (lf 1663051) (lf 6789167505832317108232) (lf 1663051) (lf 1663051)) (node (lf 1135041812513980596) (lf 1098979471933440056) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 15944596496389) (lf 7084369458605781860368) (lf 15944596496389) (lf 15944596496389)) (node (lf 11363716797751741530132) (lf 9298113875234985246772) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 102762089264516544363790356) (lf 828739304632549388) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 3408153)) (node (node (lf 7969822186296669536392) (lf 102264782405656) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 3825639449) (lf 138552290541646) (lf 3825639449) (lf 3825639449)) (node (lf 2056413) (lf 11007164452) (lf 2056413) (lf 2056413)) (lf 3457359)))) (node (node (node (node (lf 1106053) (lf 3514795) (lf 1106053) (lf 1106053)) (node (lf 1279072873654468620) (lf 819741997224149020) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 34638576115755) (lf 1004407179904008204) (lf 34638576115755) (lf 34638576115755)) (node (lf 8389369933) (lf 882806692772347960) (lf 8389369933) (lf 8389369933))) (node (node (lf 84122371432583) (lf 123156241842204) (lf 84122371432583) (lf 84122371432583)) (node (lf 127004935774343) (lf 14227767324) (lf 127004935774343) (lf 127004935774343)) (node (lf 117111747322053) (lf 122608298033214) (lf 117111747322053) (lf 117111747322053)) (node (lf 7047258185) (lf 11140726822) (lf 7047258185) (lf 7047258185))) (node (node (lf 87420906365067) (lf 14227767363) (lf 87420906365067) (lf 87420906365067)) (node (lf 12953428137) (lf 8265069178910537269288) (lf 12953428137) (lf 12953428137)) (node (lf 100344237589254090412032012) (lf 7231979435594699227144) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 8389615675) (lf 1098986069003452484) (lf 8389615675) (lf 8389615675))) (node (node (lf 954862087250813060) (lf 138548129792016) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 31339772796951) (lf 116560447045686) (lf 31339772796951) (lf 31339772796951)) (node (lf 1777875) (lf 855771899660582926) (lf 1777875) (lf 1777875)) (lf 3326245))) (node (node (node (lf 872488965) (lf 3482023) (lf 872488965) (lf 872488965)) (node (lf 8191210140627843104910) (lf 1008898681950502940) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1126004372998013082) (lf 1004407180038225934) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1843297) (lf 1098986071956291652) (lf 1843297) (lf 1843297))) (node (node (lf 7379454317793767399558) (lf 864783498371137576) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 57728185999369) (lf 7379508364282998194206) (lf 57728185999369) (lf 57728185999369)) (node (lf 5302181895) (lf 6124958618387998687240) (lf 5302181895) (lf 5302181895)) (node (lf 7852679219) (lf 11409162282) (lf 7852679219) (lf 7852679219))) (node (node (lf 44531361898505) (lf 774698303697944592) (lf 44531361898505) (lf 44531361898505)) (node (lf 92487031301390908245950482) (lf 112161729380396) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 113813078204559) (lf 639588118269378572) (lf 113813078204559) (lf 113813078204559)) (lf 139105000128732)) (node (node (lf 10671546503) (lf 7526983234382605828120) (lf 10671546503) (lf 10671546503)) (node (lf 105015642841255) (lf 7822320312737077985344) (lf 105015642841255) (lf 105015642841255)) (node (lf 5973385289) (lf 104463134605326) (lf 5973385289) (lf 5973385289)) (lf 3424567))) (node (node (node (lf 13221601413) (lf 3391869) (lf 13221601413) (lf 13221601413)) (node (lf 303139) (lf 864791188308672540) (lf 303139) (lf 303139)) (node (lf 106115691372703) (lf 14161313828) (lf 106115691372703) (lf 106115691372703)) (node (lf 1990887) (lf 93469494558756) (lf 1990887) (lf 1990887))) (node (node (lf 13624500363) (lf 1008906378532012067) (lf 13624500363) (lf 13624500363)) (node (lf 90068884532266470469812234) (lf 7600923336363444011038) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 99135164195684672269221896) (lf 7010501413119470108680) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 7852564533) (lf 107764488110136) (lf 7852564533) (lf 7852564533))) (node (node (lf 10805715081) (lf 7600815242275805528080) (lf 10805715081) (lf 10805715081)) (node (lf 1482805) (lf 8265006135112823734324) (lf 1482805) (lf 1482805)) (node (lf 12396576851988690042896) (lf 91268860657676) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 3326217)) (node (node (lf 88520954912905) (lf 7084360455804573614104) (lf 88520954912905) (lf 88520954912905)) (node (lf 3825655861) (lf 138551351017536) (lf 3825655861) (lf 3825655861)) (node (lf 761931) (lf 97866467393556) (lf 761931) (lf 761931)) (lf 3178821))) (node (node (node (lf 13355835527) (lf 9664225296) (lf 13355835527) (lf 13355835527)) (node (lf 99517145063557) (lf 12885426204) (lf 99517145063557) (lf 99517145063557)) (node (lf 1581241) (lf 14966784056) (lf 1581241) (lf 1581241)) (node (lf 7315693605) (lf 1098968476817162276) (lf 7315693605) (lf 7315693605))) (node (node (lf 112711552835723) (lf 1135014321366990912) (lf 112711552835723) (lf 112711552835723)) (node (lf 11611234469) (lf 7084369471799921393704) (lf 11611234469) (lf 11611234469)) (node (lf 99740291179273090748661770) (lf 97865662087176) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1135041811574325428) (lf 1098979471933669432) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 46731190509573) (lf 7084387473004291375120) (lf 46731190509573) (lf 46731190509573)) (node (lf 134702591025331) (lf 138550545711156) (lf 134702591025331) (lf 134702591025331)) (node (lf 134705007206549) (lf 9396092940) (lf 134705007206549) (lf 134705007206549)) (lf 3375389)) (node (node (lf 2080612379) (lf 7822284261949826400280) (lf 2080612379) (lf 2080612379)) (node (lf 3825541145) (lf 138553498501216) (lf 3825541145) (lf 3825541145)) (node (lf 1826971) (lf 90170691780644) (lf 1826971) (lf 1826971)) (lf 3391829)))) (node (node (node (node (lf 1597573) (lf 3260771) (lf 1597573) (lf 1597573)) (node (lf 10551960965571011592206) (lf 927828389891653660) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 11585104751532957843482) (lf 122604942393356) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 15101305037) (lf 101165808074808) (lf 15101305037) (lf 15101305037))) (node (node (lf 110512261111943) (lf 810737553727979550) (lf 110512261111943) (lf 110512261111943)) (node (lf 1035920284480454790) (lf 6862945487022662680606) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 117111478853765) (lf 116011630952516) (lf 117111478853765) (lf 117111478853765)) (node (lf 1925227) (lf 855775195645329446) (lf 1925227) (lf 1925227))) (node (node (lf 113810124972175) (lf 15033720928) (lf 113810124972175) (lf 113810124972175)) (node (lf 1581229) (lf 123156577386536) (lf 1581229) (lf 1581229)) (node (lf 121509793800333) (lf 882780300735184904) (lf 121509793800333) (lf 121509793800333)) (node (lf 16980599019) (lf 134148204118096) (lf 16980599019) (lf 16980599019))) (node (node (lf 1677910023) (lf 819738698689249304) (lf 1677910023) (lf 1677910023)) (node (lf 93696104730989123407855638) (lf 7379562422871689527354) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1777815) (lf 6125057700878335901710) (lf 1777815) (lf 1777815)) (lf 3391789))) (node (node (node (lf 1409392645) (lf 3309941) (lf 1409392645) (lf 1409392645)) (node (lf 106113677910169) (lf 900814488306286620) (lf 106113677910169) (lf 106113677910169)) (node (lf 35738356244535) (lf 122606553661476) (lf 35738356244535) (lf 35738356244535)) (node (lf 1585320401457348688) (lf 10738303080) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 2885787659) (lf 954870334929666092) (lf 2885787659) (lf 2885787659)) (node (lf 101716168335525) (lf 98966650126366) (lf 101716168335525) (lf 101716168335525)) (node (lf 15503843527) (lf 81372987424776) (lf 15503843527) (lf 15503843527)) (node (lf 16443662515) (lf 9002893906963499352106) (lf 16443662515) (lf 16443662515))) (node (node (lf 1225023080250851340) (lf 900799095143366672) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 100617462112403) (lf 123156845821996) (lf 100617462112403) (lf 100617462112403)) (node (lf 122059683840142) (lf 801728703997820940) (lf 122059683840142) (lf 122059683840142)) (lf 16913268928)) (node (node (lf 31337759301641) (lf 6715371531134182948888) (lf 31337759301641) (lf 31337759301641)) (node (lf 105015642742935) (lf 7600977398250670227520) (lf 105015642742935) (lf 105015642742935)) (node (lf 794713) (lf 9530359822) (lf 794713) (lf 794713)) (lf 3359035))) (node (node (node (lf 7231862348606289805445) (lf 3539325) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1351843) (lf 12214255644) (lf 1351843) (lf 1351843)) (node (lf 105565935583390) (lf 122606553235492) (lf 105565935583390) (lf 105565935583390)) (node (lf 1925315) (lf 7010591500505180471332) (lf 1925315) (lf 1925315))) (node (node (lf 24740957888523) (lf 12483584058) (lf 24740957888523) (lf 24740957888523)) (node (lf 837764100167843978) (lf 105563719991326) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 110514274869385) (lf 6272640657369000624136) (lf 110514274869385) (lf 110514274869385)) (node (lf 139104664576213) (lf 12348932152) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 10134659219) (lf 7600833256674315042832) (lf 10134659219) (lf 10134659219)) (node (lf 29140480991253) (lf 8265042163909842763828) (lf 29140480991253) (lf 29140480991253)) (node (lf 942163) (lf 93467883945996) (lf 942163) (lf 942163)) (lf 3408145)) (node (node (lf 119307280490633) (lf 98966247473176) (lf 119307280490633) (lf 119307280490633)) (node (lf 31339772715033) (lf 123158724870216) (lf 31339772715033) (lf 31339772715033)) (node (lf 1007699) (lf 9002839851673342902292) (lf 1007699) (lf 1007699)) (lf 3424585))) (node (node (node (lf 1122313) (lf 10200834072) (lf 1122313) (lf 1122313)) (node (lf 6641602578041397330052) (lf 1135017065582231580) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 565315) (lf 122607895412792) (lf 565315) (lf 565315)) (node (lf 15369543845) (lf 6789167522324991524902) (lf 15369543845) (lf 15369543845))) (node (node (lf 112711552835717) (lf 13087801408) (lf 112711552835717) (lf 112711552835717)) (node (lf 95119165653132) (lf 102265856147496) (lf 95119165653132) (lf 95119165653132)) (node (lf 15772278987) (lf 828737103596027912) (lf 15772278987) (lf 15772278987)) (node (lf 16577781943) (lf 13153992772) (lf 16577781943) (lf 16577781943))) (node (node (lf 83418980840616371454885892) (lf 7527136352371890192400) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 101716973625493) (lf 7379562420672666271798) (lf 101716973625493) (lf 101716973625493)) (node (lf 9003002018649834406036) (lf 76972793921548) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 3490077)) (node (node (lf 2080595979) (lf 8265042148516679974936) (lf 2080595979) (lf 2080595979)) (node (lf 101717107974297) (lf 1004403881100640264) (lf 101717107974297) (lf 101717107974297)) (node (lf 2056395) (lf 855775199403425830) (lf 2056395) (lf 2056395)) (lf 3539285)))) (node (node (node (node (lf 1597575) (lf 3228009) (lf 1597575) (lf 1597575)) (node (lf 88521357615247) (lf 10603446300) (lf 88521357615247) (lf 88521357615247)) (node (lf 138001528610995) (lf 122604942639116) (lf 138001528610995) (lf 138001528610995)) (node (lf 16980353229) (lf 1310800) (lf 16980353229) (lf 16980353229))) (node (node (lf 92919001391241) (lf 954870333990141982) (lf 92919001391241) (lf 92919001391241)) (node (lf 22542605918217) (lf 92369580261406) (lf 22542605918217) (lf 22542605918217)) (node (lf 125908377182341) (lf 720652915320127496) (lf 125908377182341) (lf 125908377182341)) (node (lf 15772246187) (lf 91266847932454) (lf 15772246187) (lf 15772246187))) (node (node (lf 7600770206283894702214) (lf 16912769148) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 1384593) (lf 100067101294636) (lf 1384593) (lf 1384593)) (node (lf 120960038027404) (lf 74774039298056) (lf 120960038027404) (lf 120960038027404)) (lf 1135045111048913082)) (node (node (lf 3691241495) (lf 927825091356753944) (lf 3691241495) (lf 3691241495)) (node (lf 101717107957927) (lf 109963645616186) (lf 101717107957927) (lf 101717107957927)) (node (lf 1827015) (lf 91268994875406) (lf 1827015) (lf 1827015)) (lf 3277107))) (node (node (node (lf 4630683653) (lf 3424633) (lf 4630683653) (lf 4630683653)) (node (lf 123708011454623) (lf 11543085084) (lf 123708011454623) (lf 123708011454623)) (node (lf 35738356211743) (lf 116011228725310) (lf 35738356211743) (lf 35738356211743)) (node (lf 1013431976714764448) (lf 6272640672762163413028) (lf 1013431976714764448) (lf 1013431976714764448))) (node (node (lf 9597722763) (lf 864790095440904244) (lf 9597722763) (lf 9597722763)) (node (lf 12416524453) (lf 9297978755151535980574) (lf 12416524453) (lf 12416524453)) (node (lf 1646665) (lf 10738532360) (lf 1646665) (lf 1646665)) (node (lf 2007157) (lf 1098971775352291370) (lf 2007157) (lf 2007157))) (node (node (lf 88520417992845) (lf 9663905808) (lf 88520417992845) (lf 88520417992845)) (node (lf 133602810945683) (lf 8264961099116549947444) (lf 133602810945683) (lf 133602810945683)) (node (lf 44535523155985) (lf 87970326118412) (lf 44535523155985) (lf 44535523155985)) (lf 3293443)) (node (node (lf 10330573028832560988180) (lf 8264898033328603856920) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 9076653869361651925142) (lf 112163071557696) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 729113) (lf 78072708202510) (lf 729113) (lf 729113)) (lf 3350935))) (node (node (node (lf 4764852231) (lf 878288798419763216) (lf 4764852231) (lf 4764852231)) (node (lf 1351717) (lf 1008908577555300380) (lf 1351717) (lf 1351717)) (node (lf 175926223028280) (lf 122606687469606) (lf 175926223028280) (lf 175926223028280)) (node (lf 8929278100447367282850) (lf 104464611000356) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 42334217707533) (lf 918839888039215168) (lf 42334217707533) (lf 42334217707533)) (node (lf 1053944578863022218) (lf 116558836432926) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 110514207752328) (lf 7010510420318724866056) (lf 110514207752328) (lf 110514207752328)) (node (lf 139104664461493) (lf 882806689014251576) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1220629) (lf 8264952072126085890064) (lf 1220629) (lf 1220629)) (node (lf 64325255864357) (lf 112162266251316) (lf 64325255864357) (lf 64325255864357)) (node (lf 1728659) (lf 7231952416195958210572) (lf 1728659) (lf 1728659)) (lf 3522833)) (node (node (lf 119309428007049) (lf 100065759117336) (lf 119309428007049) (lf 119309428007049)) (node (lf 35737953542169) (lf 123158993305676) (lf 35737953542169) (lf 35737953542169)) (node (lf 104576584825608356753915930) (lf 134150351650836) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3457357))) (node (node (node (lf 22541666230281) (lf 89620801110044) (lf 22541666230281) (lf 22541666230281)) (node (lf 8412526040113556504708) (lf 1135019264605519900) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1663171) (lf 14161576004) (lf 1663171) (lf 1663171)) (node (lf 7047274535) (lf 801732000116785190) (lf 7047274535) (lf 7047274535))) (node (node (lf 918828891648401546) (lf 13690830883) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 4228210703) (lf 7822284270745919422504) (lf 4228210703) (lf 4228210703)) (node (lf 1679437) (lf 9002839845076273135624) (lf 1679437) (lf 1679437)) (node (lf 1693418338862825528) (lf 884816) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 99516071190661) (lf 105562780467216) (lf 99516071190661) (lf 99516071190661)) (node (lf 828761849185206420) (lf 8265006136212335362102) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 974937) (lf 76973196771340) (lf 974937) (lf 974937)) (lf 3440927)) (node (node (lf 12550660251) (lf 113259898847256) (lf 12550660251) (lf 12550660251)) (node (lf 106115288703129) (lf 87970326142988) (lf 106115288703129) (lf 106115288703129)) (node (lf 1810525) (lf 91270203408422) (lf 1810525) (lf 1810525)) (lf 3490139))))) (node (node (node (node (node (lf 90117) (lf 3440993) (lf 90117) (lf 90117)) (node (lf 1279038238836817932) (lf 138548666662936) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 864792845495894168) (lf 14161117196) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 6241820749) (lf 11946688562) (lf 6241820749) (lf 6241820749))) (node (node (lf 79791760605869319544422404) (lf 109964249595932) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 88859811120682653817520134) (lf 13825064988) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 97926681079912863791333380) (lf 1826926) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 135255433986214) (lf 828753598149492774) (lf 135255433986214) (lf 135255433986214))) (node (node (lf 43432789811215) (lf 1135023667417153620) (lf 43432789811215) (lf 43432789811215)) (node (lf 7449403407) (lf 7600959370658021179432) (lf 7449403407) (lf 7449403407)) (node (lf 51132458639373) (lf 9127690248) (lf 51132458639373) (lf 51132458639373)) (node (lf 2056315) (lf 882809985938522174) (lf 2056315) (lf 2056315))) (node (node (lf 954846693886673028) (lf 112159850332176) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 1499191) (lf 9298077847537477845046) (lf 1499191) (lf 1499191)) (node (lf 581655) (lf 765699907113009166) (lf 581655) (lf 581655)) (lf 3195173))) (node (node (node (lf 1597587) (lf 3309933) (lf 1597587) (lf 1597587)) (node (lf 105014032031887) (lf 918826688060915740) (lf 105014032031887) (lf 105014032031887)) (node (lf 855786745484361882) (lf 1004403881503293454) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1843423) (lf 104464342941758) (lf 1843423) (lf 1843423))) (node (node (lf 7379382255801213173892) (lf 10603749406) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 31338833158153) (lf 94568603549726) (lf 31338833158153) (lf 31338833158153)) (node (lf 8412670172895966150788) (lf 9002641686692668473352) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 13429720636300764741676) (lf 828755797172748330) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 1187857) (lf 9297843639466133225488) (lf 1187857) (lf 1187857)) (node (lf 63225878470707) (lf 8265042159511796252716) (lf 63225878470707) (lf 63225878470707)) (node (lf 100949364644900102929465414) (lf 6051171644292049518604) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 1711436585663037532)) (node (node (lf 12282175639) (lf 6641539518842936737816) (lf 12282175639) (lf 12282175639)) (node (lf 135802505339063) (lf 138550948364346) (lf 135802505339063) (lf 135802505339063)) (node (lf 2023575) (lf 7010591488410552565774) (lf 2023575) (lf 2023575)) (lf 3522869))) (node (node (node (lf 13221568645) (lf 3187075) (lf 13221568645) (lf 13221568645)) (node (lf 1008911880453079192) (lf 1135006070465789980) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 4228309023) (lf 14966587502) (lf 4228309023) (lf 4228309023)) (node (lf 1876163) (lf 747687705076613156) (lf 1876163) (lf 1876163))) (node (node (lf 11476787339) (lf 837769597188259894) (lf 11476787339) (lf 11476787339)) (node (lf 3959791659) (lf 102265185058846) (lf 3959791659) (lf 3959791659)) (node (lf 57729259970569) (lf 6125057697579801018376) (lf 57729259970569) (lf 57729259970569)) (node (lf 8389566549) (lf 11946262578) (lf 8389566549) (lf 8389566549))) (node (node (lf 88520417976457) (lf 7084306408210998558736) (lf 88520417976457) (lf 88520417976457)) (node (lf 8929043885775664726162) (lf 7527136372163099492404) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 44535388905489) (lf 738667311682322444) (lf 44535388905489) (lf 44535388905489)) (lf 3178761)) (node (node (lf 88520954929289) (lf 8264916047727113371672) (lf 88520954929289) (lf 88520954929289)) (node (lf 35737953558581) (lf 9298113881832055013440) (lf 35737953558581) (lf 35737953558581)) (node (lf 15101272217) (lf 1098966279941685268) (lf 15101272217) (lf 15101272217)) (lf 3506497))) (node (node (node (lf 13355786375) (lf 1008913528579162128) (lf 13355786375) (lf 13355786375)) (node (lf 88255274414891845003001860) (lf 954868679756480540) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 12953575585) (lf 14161428530) (lf 12953575585) (lf 12953575585)) (node (lf 7047258149) (lf 134151425392676) (lf 7047258149) (lf 7047258149))) (node (node (lf 81000834017453136398098436) (lf 1008911880586788928) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 59926403915789) (lf 7379508369780556333096) (lf 59926403915789) (lf 59926403915789)) (node (lf 5302231115) (lf 93467615510536) (lf 5302231115) (lf 5302231115)) (node (lf 1135041812513849524) (lf 101162318364728) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 29139004497941) (lf 8264961079325340647440) (lf 29139004497941) (lf 29139004497941)) (node (lf 11363716797751741415444) (lf 116560312827956) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 102762974726248130400632852) (lf 9002839847275296391180) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 3424537)) (node (node (lf 7969822190145161576584) (lf 7379562404179991855128) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 35737953443865) (lf 9298167936022699835476) (lf 35737953443865) (lf 35737953443865)) (node (lf 1810587) (lf 855774099891798052) (lf 1810587) (lf 1810587)) (lf 3211601)))) (node (node (node (node (lf 1138821) (lf 3539297) (lf 1138821) (lf 1138821)) (node (lf 10478164980977407000588) (lf 864777994168942620) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 11584834533905444192282) (lf 950367282910494732) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 6241755165) (lf 101165807829048) (lf 6241755165) (lf 6241755165))) (node (node (lf 110510650499207) (lf 123158389325852) (lf 110510650499207) (lf 110510650499207)) (node (lf 127005875298439) (lf 15033171996) (lf 127005875298439) (lf 127005875298439)) (node (lf 125907840344261) (lf 122608298065982) (lf 125907840344261) (lf 125907840344261)) (node (lf 7047258153) (lf 11140923430) (lf 7047258153) (lf 7047258153))) (node (node (lf 113809185431691) (lf 14228676692) (lf 113809185431691) (lf 113809185431691)) (node (lf 11611218065) (lf 113260972589096) (lf 11611218065) (lf 11611218065)) (node (lf 100344827939109294114947084) (lf 855758701360300040) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 8255332411) (lf 7248609360) (lf 8255332411) (lf 8255332411))) (node (node (lf 1237015) (lf 756688302966538264) (lf 1237015) (lf 1237015)) (node (lf 34638307680295) (lf 9298167919530025418806) (lf 34638307680295) (lf 34638307680295)) (node (lf 1827033) (lf 87970460336142) (lf 1827033) (lf 1827033)) (lf 3162407))) (node (node (node (lf 1409359877) (lf 3391859) (lf 1409359877) (lf 1409359877)) (node (lf 8191210140627843072142) (lf 11274616860) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 1126002723126591642) (lf 122605076807694) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 12986944728738600517712) (lf 10738270288) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 7379454317793767399556) (lf 878307491728326696) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 10920940896786378440712) (lf 7600869293167915466782) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 13893181639) (lf 78074452492296) (lf 13893181639) (lf 13893181639)) (node (lf 111830139851395719213236274) (lf 11409358890) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 44531361882121) (lf 810727101253779472) (lf 44531361882121) (lf 44531361882121)) (node (lf 92487031319405306755432466) (lf 8265069181109560524844) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 122059683872966) (lf 639588120282644492) (lf 122059683872966) (lf 122059683872966)) (lf 2072801)) (node (node (lf 12282224791) (lf 9297870665461944008728) (lf 12282224791) (lf 12282224791)) (node (lf 105015642841239) (lf 8265042170506912530496) (lf 105015642841239) (lf 105015642841239)) (node (lf 729173) (lf 9530114062) (lf 729173) (lf 729173)) (lf 3506487))) (node (node (node (lf 11074183301) (lf 3416479) (lf 11074183301) (lf 11074183301)) (node (lf 319523) (lf 918834384642424860) (lf 319523) (lf 319523)) (node (lf 105015911309471) (lf 14966620196) (lf 105015911309471) (lf 105015911309471)) (node (lf 1892547) (lf 97867541135396) (lf 1892547) (lf 1892547))) (node (node (lf 7453250302387237781643) (lf 1008906378532118582) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 102815948431499) (lf 7822284265248361283614) (lf 102815948431499) (lf 102815948431499)) (node (lf 99135754527523827993837576) (lf 738665112659066888) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 7852433461) (lf 12348686392) (lf 7852433461) (lf 7852433461))) (node (node (lf 720655664502898824) (lf 8264898028930557345808) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 31339638579237) (lf 9298023803242437673012) (lf 31339638579237) (lf 31339638579237)) (node (lf 12396644407632368042000) (lf 747674510937079820) (lf 12396644407632368042000) (lf 12396644407632368042000)) (lf 3195149)) (node (node (lf 101715631349909) (lf 7379508360984463310872) (lf 101715631349909) (lf 101715631349909)) (node (lf 35737953558569) (lf 9298077857433082495048) (lf 35737953558569) (lf 35737953558569)) (node (lf 1007709) (lf 801722102901522452) (lf 1007709) (lf 1007709)) (lf 3195205))) (node (node (node (lf 11208417415) (lf 13087408144) (lf 11208417415) (lf 11208417415)) (node (lf 125906229469349) (lf 918844280247222300) (lf 125906229469349) (lf 125906229469349)) (node (lf 12953526433) (lf 1004407182856798264) (lf 12953526433) (lf 12953526433)) (node (lf 6778560549) (lf 90167202086948) (lf 6778560549) (lf 6778560549))) (node (node (lf 95117487743109) (lf 12885426211) (lf 95117487743109) (lf 95117487743109)) (node (lf 11611234445) (lf 8264961092519480180776) (lf 11611234445) (lf 11611234445)) (node (lf 13893214411) (lf 801715507442368520) (lf 13893214411) (lf 13893214411)) (node (lf 2023543) (lf 12751339582) (lf 2023543) (lf 2023543))) (node (node (lf 46732801187861) (lf 9297996761853464100880) (lf 46732801187861) (lf 46732801187861)) (node (lf 99517816152213) (lf 7084387493895012302902) (lf 99517816152213) (lf 99517816152213)) (node (lf 134704470204565) (lf 9396125708) (lf 134704470204565) (lf 134704470204565)) (lf 3391773)) (node (node (lf 1946378251) (lf 8265006119719660945432) (lf 1946378251) (lf 1946378251)) (node (lf 94298575369917379513745432) (lf 1004379691844468744) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 1728715) (lf 90170691797028) (lf 1728715) (lf 1728715)) (lf 3424597)))) (node (node (node (node (lf 1138823) (lf 3309923) (lf 1138823) (lf 1138823)) (node (lf 10551960982613777399830) (lf 954849988058529820) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 11585104749883086422042) (lf 122604942589964) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 16980386013) (lf 1098979474886524984) (lf 16980386013) (lf 16980386013))) (node (node (lf 84122371432581) (lf 900827138461597726) (lf 84122371432581) (lf 84122371432581)) (node (lf 1035927981061849222) (lf 7084306415907579953182) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 125908377247941) (lf 14160855120) (lf 125908377247941) (lf 125908377247941)) (node (lf 7449976939) (lf 9002893904764476096550) (lf 7449976939) (lf 7449976939))) (node (node (lf 113810124955787) (lf 15033172035) (lf 113810124955787) (lf 113810124955787)) (node (lf 1417361) (lf 138549740404776) (lf 1417361) (lf 1417361)) (node (lf 120960038027460) (lf 74773770665992) (lf 120960038027460) (lf 120960038027460)) (node (lf 16980598971) (lf 134148204101736) (lf 16980598971) (lf 16980598971))) (node (node (lf 3691192343) (lf 864774695634042904) (lf 3691192343) (lf 3691192343)) (node (lf 93696104703966975552176150) (lf 7600923351756606799930) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1728711) (lf 6272631653468280750094) (lf 1728711) (lf 1728711)) (lf 3457325))) (node (node (node (lf 2483134469) (lf 3252619) (lf 2483134469) (lf 2483134469)) (node (lf 123705863954585) (lf 918828887084204060) (lf 123705863954585) (lf 123705863954585)) (node (lf 4362592315) (lf 122606687879206) (lf 4362592315) (lf 4362592315)) (node (lf 1585320401457315920) (lf 134151156957288) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 2885804043) (lf 13087637548) (lf 2885804043) (lf 2885804043)) (node (lf 92919941079177) (lf 7084369466302363254814) (lf 92919941079177) (lf 92919941079177)) (node (lf 13893165191) (lf 738678308946083848) (lf 13893165191) (lf 13893165191)) (node (lf 16577880243) (lf 93465468338218) (lf 16577880243) (lf 16577880243))) (node (node (lf 1225023080250851336) (lf 927820693310242832) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 133602945179827) (lf 138550008840236) (lf 133602945179827) (lf 133602945179827)) (node (lf 999912930287337614) (lf 828750301762093068) (lf 999912930287337614) (lf 999912930287337614)) (lf 3162371)) (node (node (lf 31337759285257) (lf 7084306412609045069848) (lf 31337759285257) (lf 31337759285257)) (node (lf 135802505322663) (lf 7822338327135587500096) (lf 135802505322663) (lf 135802505322663)) (node (lf 6510288921) (lf 134149948997646) (lf 6510288921) (lf 6510288921)) (lf 3391803))) (node (node (node (lf 1006706695) (lf 3383707) (lf 1006706695) (lf 1006706695)) (node (lf 1368227) (lf 864793387331960860) (lf 1368227) (lf 1368227)) (node (lf 105565935550622) (lf 122606553251876) (lf 105565935550622) (lf 105565935550622)) (node (lf 1925283) (lf 828752496758816804) (lf 1925283) (lf 1925283))) (node (node (lf 15944059559941) (lf 13087752250) (lf 15944059559941) (lf 15944059559941)) (node (lf 1053944578930204834) (lf 109961766567966) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 119310502109321) (lf 6567788562548890320904) (lf 119310502109321) (lf 119310502109321)) (node (lf 139104664576181) (lf 134152767569976) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 10403094675) (lf 94567664025616) (lf 10403094675) (lf 10403094675)) (node (lf 64324987412517) (lf 9298059832039456702516) (lf 64324987412517) (lf 64324987412517)) (node (lf 1745107) (lf 9002776796880513089548) (lf 1745107) (lf 1745107)) (lf 3440913)) (node (node (lf 101715631349897) (lf 7084369463003828371480) (lf 101715631349897) (lf 101715631349897)) (node (lf 3825655849) (lf 138551887888456) (lf 3825655849) (lf 3825655849)) (node (lf 1007691) (lf 104463537258516) (lf 1007691) (lf 1007691)) (lf 3457353))) (node (node (node (lf 13745036271623) (lf 10939990040) (lf 13745036271623) (lf 13745036271623)) (node (lf 8412526040113757855906) (lf 13422362652) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 614467) (lf 122607895429176) (lf 614467) (lf 614467)) (node (lf 134155788124324) (lf 93469628776486) (lf 134155788124324) (lf 134155788124324))) (node (node (lf 774698310208405636) (lf 13423370312) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 4228210727) (lf 7379562412976084877352) (lf 4228210727) (lf 4228210727)) (node (lf 13893197963) (lf 828737105206640648) (lf 13893197963) (lf 13893197963)) (node (lf 135805928259766) (lf 13154189380) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 99516071190675) (lf 7600923328666862616592) (lf 99516071190675) (lf 99516071190675)) (node (lf 134702591025317) (lf 7527136373262611120182) (lf 134702591025317) (lf 134702591025317)) (node (lf 9002984002601856041108) (lf 76973196574732) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3522845)) (node (node (lf 3959676955) (lf 9298059816646293913624) (lf 3959676955) (lf 3959676955)) (node (lf 106115288719529) (lf 14161084424) (lf 106115288719529) (lf 106115288719529)) (node (lf 1663131) (lf 882796797167697958) (lf 1663131) (lf 1663131)) (lf 3359063)))) (node (node (node (node (lf 1204363) (lf 3309929) (lf 1204363) (lf 1204363)) (node (lf 105014166282395) (lf 810740295393411100) (lf 105014166282395) (lf 105014166282395)) (node (lf 105015911211163) (lf 122606285078542) (lf 105015911211163) (lf 105015911211163)) (node (lf 1135030266232471756) (lf 1310824) (lf 1135030266232471756) (lf 1135030266232471756))) (node (node (lf 110511187435657) (lf 1008913529518686238) (lf 110511187435657) (lf 110511187435657)) (node (lf 57727112241189) (lf 6641602572536254922782) (lf 57727112241189) (lf 57727112241189)) (node (lf 8412670172896167502018) (lf 6789032397843495747592) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 137454725709994) (lf 1098969576329019430) (lf 137454725709994) (lf 137454725709994))) (node (node (lf 927820697673220230) (lf 16913031292) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 1581201) (lf 102266124582956) (lf 1581201) (lf 1581201)) (node (lf 990904631520952460) (lf 74774173515784) (lf 990904631520952460) (lf 990904631520952460)) (lf 2072701)) (node (node (lf 3691175943) (lf 954846689523630104) (lf 3691175943) (lf 3691175943)) (node (lf 101717107957911) (lf 112162668904506) (lf 101717107957911) (lf 101717107957911)) (node (lf 2023647) (lf 747675610448707598) (lf 2023647) (lf 2023647)) (lf 3309875))) (node (node (node (lf 4630814725) (lf 3449251) (lf 4630814725) (lf 4630814725)) (node (lf 106113677861009) (lf 864790088797028380) (lf 106113677861009) (lf 106113677861009)) (node (lf 4362592287) (lf 122608298491966) (lf 4362592287) (lf 4362592287)) (node (lf 106994141370981130044981282) (lf 6789149506826970382372) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 10403029131) (lf 12080021539) (lf 10403029131) (lf 10403029131)) (node (lf 11342749833) (lf 100066161770526) (lf 11342749833) (lf 11342749833)) (node (lf 40136939708425) (lf 855771899257929736) (lf 40136939708425) (lf 40136939708425)) (node (lf 8389566579) (lf 101167015591986) (lf 8389566579) (lf 8389566579))) (node (node (lf 9731956877) (lf 6346391609265000529936) (lf 9731956877) (lf 9731956877)) (node (lf 102816619585683) (lf 100067638165556) (lf 102816619585683) (lf 102816619585683)) (node (lf 53331750412361) (lf 87970326347788) (lf 53331750412361) (lf 53331750412361)) (lf 3318163)) (node (node (lf 84628054252196339615170568) (lf 92369177608216) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 9076626847213796245654) (lf 8265069192104676802624) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 15101272277) (lf 1098956382189256718) (lf 15101272277) (lf 15101272277)) (lf 3375425))) (node (node (node (lf 79187223900077411688054791) (lf 810737552788455440) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 29140078370853) (lf 12482723868) (lf 29140078370853) (lf 29140078370853)) (node (lf 175926223028280) (lf 14161362986) (lf 175926223028280) (lf 175926223028280)) (node (lf 1876069) (lf 11006509092) (lf 1876069) (lf 1876069))) (node (node (lf 42334217805837) (lf 918841539252813888) (lf 42334217805837) (lf 42334217805837)) (node (lf 1417261) (lf 123155906297886) (lf 1417261) (lf 1417261)) (node (lf 972888033719779464) (lf 747672310303211528) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 139104664330421) (lf 101162049732664) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 15944596496403) (lf 9297969740255699828752) (lf 15944596496403) (lf 15944596496403)) (node (lf 64325255864341) (lf 9298086853637220974644) (lf 64325255864341) (lf 64325255864341)) (node (lf 1744981) (lf 828739302619283468) (lf 1744981) (lf 1744981)) (lf 3277077)) (node (node (lf 6789122479188201341064) (lf 7084387477402337886232) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 4362543157) (lf 138552156323916) (lf 4362543157) (lf 4362543157)) (node (lf 1827037) (lf 747687708834709540) (lf 1827037) (lf 1827037)) (lf 3490125))) (node (node (node (lf 40133852274697) (lf 107212987154460) (lf 40133852274697) (lf 40133852274697)) (node (lf 1368103) (lf 13690830876) (lf 1368103) (lf 1368103)) (node (lf 1613893) (lf 680016) (lf 1613893) (lf 1613893)) (node (lf 7449927751) (lf 101166210285606) (lf 7449927751) (lf 7449927751))) (node (node (lf 918828891447050372) (lf 13690830915) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 7449600043) (lf 8265006128515753967656) (lf 7449600043) (lf 7449600043)) (node (lf 59928551710733) (lf 104462731952136) (lf 59928551710733) (lf 59928551710733)) (node (lf 1693418338862694456) (lf 901200) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 117108257235077) (lf 7527172381168909221904) (lf 117108257235077) (lf 117108257235077)) (node (lf 1098979476296319140) (lf 9298023804341949300790) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 729111) (lf 1098955282677825548) (lf 729111) (lf 729111)) (lf 3473695)) (node (node (lf 12550627475) (lf 8265096191712208519192) (lf 12550627475) (lf 12550627475)) (node (lf 101716973658265) (lf 116009215295500) (lf 101716973658265) (lf 101716973658265)) (node (lf 6510321749) (lf 828755800662409258) (lf 6510321749) (lf 6510321749)) (lf 3539291))))) (node (node (node (node (node (lf 155659) (lf 3473761) (lf 155659) (lf 155659)) (node (lf 10478164980977407000588) (lf 756691601501437980) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 864792845361676440) (lf 14966423564) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 8389369941) (lf 12349341752) (lf 8389369941) (lf 8389369941))) (node (node (lf 79791760605869320014209030) (lf 116559171977244) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 100616656707719) (lf 1008922871206674460) (lf 100616656707719) (lf 100616656707719)) (node (lf 97926681115941660810297348) (lf 16376291444) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7047274569) (lf 828753598283710502) (lf 7047274569) (lf 7047274569))) (node (node (lf 5301739535) (lf 14227767331) (lf 5301739535) (lf 5301739535)) (node (lf 7449600015) (lf 109962437656616) (lf 7449600015) (lf 7449600015)) (node (lf 59928551661581) (lf 9127706632) (lf 59928551661581) (lf 59928551661581)) (node (lf 8389615731) (lf 882809987549134910) (lf 8389615731) (lf 8389615731))) (node (node (lf 954862087250813074) (lf 116557896908816) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 34638441930803) (lf 112162400469046) (lf 34638441930803) (lf 34638441930803)) (node (lf 974871) (lf 828750301896310798) (lf 974871) (lf 974871)) (lf 3227941))) (node (node (node (lf 7158066364012550996100) (lf 3342701) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8191075032088930599054) (lf 927833887449874460) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 1126004372998078634) (lf 14161133582) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1827023) (lf 104464342958142) (lf 1827023) (lf 1827023))) (node (node (lf 7379454313395251101828) (lf 13087522846) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 57728185999397) (lf 6715425577628246376478) (lf 57728185999397) (lf 57728185999397)) (node (lf 1630279) (lf 720654014831771656) (lf 1630279) (lf 1630279)) (node (lf 110016824868412175078228012) (lf 104465013653546) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 9346855575561) (lf 83572547584016) (lf 9346855575561) (lf 9346855575561)) (node (lf 92484965266054652776169490) (lf 7600977387255553949740) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 100948774286038799349235726) (lf 6124958620587021942796) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 16980599029)) (node (node (lf 10671546515) (lf 6862900447727854010392) (lf 10671546515) (lf 10671546515)) (node (lf 101717107859607) (lf 7527172407557188288576) (lf 101717107859607) (lf 101717107859607)) (node (lf 9076798002143725928598) (lf 828740402130911246) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 3359031))) (node (node (node (lf 10000375941) (lf 3219847) (lf 10000375941) (lf 10000375941)) (node (lf 1008911880453079184) (lf 12080021532) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 106115691405495) (lf 1004400584444756004) (lf 106115691405495) (lf 106115691405495)) (node (lf 1876131) (lf 747687705479266340) (lf 1876131) (lf 1876131))) (node (node (lf 13624270987) (lf 864791194952532022) (lf 13624270987) (lf 13624270987)) (node (lf 3959775243) (lf 7379562407478526738462) (lf 3959775243) (lf 3959775243)) (node (lf 57729796874249) (lf 6789140484234552836104) (lf 57729796874249) (lf 57729796874249)) (node (lf 8389566517) (lf 134152364916786) (lf 8389566517) (lf 8389566517))) (node (node (lf 9731940489) (lf 7379454313390888255504) (lf 9731940489) (lf 9731940489)) (node (lf 8929061900174174208146) (lf 7600923348458071916596) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 53331750395921) (lf 9002749775282748817420) (lf 53331750395921) (lf 53331750395921)) (lf 3211529)) (node (node (lf 101715631349911) (lf 94568200896536) (lf 101715631349911) (lf 101715631349911)) (node (lf 31339772813353) (lf 116561118134336) (lf 31339772813353) (lf 31339772813353)) (node (lf 14564270233) (lf 90169885884436) (lf 14564270233) (lf 14564270233)) (lf 3522881))) (node (node (node (lf 10134610055) (lf 9663963152) (lf 10134610055) (lf 10134610055)) (node (lf 88255274414894044026257412) (lf 1008911876090232860) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1581247) (lf 122607492726834) (lf 1581247) (lf 1581247)) (node (lf 7852630117) (lf 855774096133701668) (lf 7852630117) (lf 7852630117))) (node (node (lf 95117487743115) (lf 1008913531800387648) (lf 95117487743115) (lf 95117487743115)) (node (lf 1351104630041640972) (lf 8264952085320225423400) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 7181295691) (lf 765686710423339016) (lf 7181295691) (lf 7181295691)) (node (lf 1103514964915290292) (lf 1098979471933636664) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 46731190542357) (lf 9297978747454954586128) (lf 46731190542357) (lf 46731190542357)) (node (lf 101716973740197) (lf 9298167918430513791028) (lf 101716973740197) (lf 101716973740197)) (node (lf 119311307415701) (lf 104463000387596) (lf 119311307415701) (lf 119311307415701)) (lf 3473689)) (node (node (lf 7969822190145161560200) (lf 7527136356769936703512) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 4362543145) (lf 123159530176596) (lf 4362543145) (lf 4362543145)) (node (lf 1827019) (lf 90170691551268) (lf 1827019) (lf 1827019)) (lf 3293521)))) (node (node (node (node (lf 1204357) (lf 3162467) (lf 1204357) (lf 1204357)) (node (lf 1279072873654419468) (lf 900806791724777500) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 11585104751532957909034) (lf 1004410478438940684) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 8389369885) (lf 101165808025656) (lf 8389369885) (lf 8389369885))) (node (node (lf 92919001325703) (lf 1335324) (lf 92919001325703) (lf 92919001325703)) (node (lf 819747502366670982) (lf 16912449564) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 112713432342661) (lf 122608298082366) (lf 112713432342661) (lf 112713432342661)) (node (lf 7047028777) (lf 11140956198) (lf 7047028777) (lf 7047028777))) (node (node (lf 87420906365063) (lf 1135030264486920288) (lf 87420906365063) (lf 87420906365063)) (node (lf 1417385) (lf 116559507521576) (lf 1417385) (lf 1417385)) (node (lf 100344827939107644646129676) (lf 855758702970912776) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 8255266875) (lf 7382827088) (lf 8255266875) (lf 8255266875))) (node (node (lf 1677910035) (lf 774702701744455704) (lf 1677910035) (lf 1677910035)) (node (lf 93694038668630720082395158) (lf 123157516910646) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1777863) (lf 87970460565518) (lf 1777863) (lf 1777863)) (lf 3457321))) (node (node (node (lf 2483101701) (lf 3228021) (lf 2483101701) (lf 2483101701)) (node (lf 8191210140077751713934) (lf 810742494416699420) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 9224227823600260169882) (lf 122605076856846) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 12986944728738600517712) (lf 10738303056) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 1138699) (lf 1008898681950724136) (lf 1138699) (lf 1138699)) (node (lf 10920940896786378424328) (lf 7822230222052832739358) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 15503794375) (lf 639585919246123016) (lf 15503794375) (lf 15503794375)) (node (lf 16577896691) (lf 11409391658) (lf 16577896691) (lf 16577896691))) (node (node (lf 1224988445433233416) (lf 837748699420655632) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 92487031319406406267060242) (lf 113261241024556) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 999912930287337614) (lf 81373255860236) (lf 999912930287337614) (lf 999912930287337614)) (lf 2072769)) (node (node (lf 12282159239) (lf 86871619387416) (lf 12282159239) (lf 12282159239)) (node (lf 135802505322675) (lf 9298059838636526469184) (lf 135802505322675) (lf 135802505322675)) (node (lf 5973385241) (lf 9530310670) (lf 5973385241) (lf 5973385241)) (lf 3178809))) (node (node (node (lf 13221666949) (lf 3441021) (lf 13221666949) (lf 13221666949)) (node (lf 352291) (lf 954863182198259740) (lf 352291) (lf 352291)) (node (lf 864796144299327646) (lf 1004407181514620964) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 1892515) (lf 801730898994544676) (lf 1892515) (lf 1892515))) (node (node (lf 1155085) (lf 12215148598) (lf 1155085) (lf 1155085)) (node (lf 129205167038635) (lf 8265006123018195828766) (lf 129205167038635) (lf 129205167038635)) (node (lf 99135754527527676485877768) (lf 738665113061720072) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 68727329169461) (lf 12348883000) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1204243) (lf 92368640737296) (lf 1204243) (lf 1204243)) (node (lf 31339638579221) (lf 105565196386356) (lf 31339638579221) (lf 31339638579221)) (node (lf 696403) (lf 9002758782482003574796) (lf 696403) (lf 696403)) (lf 3293453)) (node (node (lf 119307817394325) (lf 7822230218754297856024) (lf 119307817394325) (lf 119307817394325)) (node (lf 35737953558553) (lf 112163608428616) (lf 35737953558553) (lf 35737953558553)) (node (lf 761883) (lf 101165002326036) (lf 761883) (lf 761883)) (lf 3260741))) (node (node (node (lf 13356032135) (lf 878307490654584856) (lf 13356032135) (lf 13356032135)) (node (lf 99517413499013) (lf 954873077803057180) (lf 99517413499013) (lf 99517413499013)) (node (lf 1581217) (lf 101160640446520) (lf 1581217) (lf 1581217)) (node (lf 16443547845) (lf 90167336304676) (lf 16443547845) (lf 16443547845))) (node (node (lf 112709673787525) (lf 12886237248) (lf 112709673787525) (lf 112709673787525)) (node (lf 95119232770189) (lf 100066832859176) (lf 95119232770189) (lf 95119232770189)) (node (lf 15772262603) (lf 101164197019656) (lf 15772262603) (lf 15772262603)) (node (lf 974903) (lf 12751568958) (lf 974903) (lf 974903))) (node (node (lf 83417800140907063963435012) (lf 102264245534736) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 134702322573477) (lf 7527109351664846848054) (lf 134702322573477) (lf 134702322573477)) (node (lf 9003002018649834406084) (lf 134149814779916) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3440925)) (node (node (lf 3959660571) (lf 105563317338136) (lf 3959660571) (lf 3959660571)) (node (lf 106115288719541) (lf 122606285029384) (lf 106115288719541) (lf 106115288719541)) (node (lf 2056403) (lf 828753601639153702) (lf 2056403) (lf 2056403)) (lf 3473749)))) (node (node (node (node (lf 1204359) (lf 3178857) (lf 1204359) (lf 1204359)) (node (lf 10551960982613777399822) (lf 1008893184392282140) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 105015911276715) (lf 116007872856076) (lf 105015911276715) (lf 105015911276715)) (node (lf 14832804045) (lf 12751994942) (lf 14832804045) (lf 14832804045))) (node (node (lf 92919001325701) (lf 918821190502735902) (lf 92919001325701) (lf 92919001325701)) (node (lf 1384489) (lf 7600815249972386922526) (lf 1384489) (lf 1384489)) (node (lf 117111747289221) (lf 14966161512) (lf 117111747289221) (lf 117111747289221)) (node (lf 7315742763) (lf 91266445082662) (lf 7315742763) (lf 7315742763))) (node (node (lf 113810124955783) (lf 15033983072) (lf 113810124955783) (lf 113810124955783)) (node (lf 12953395345) (lf 7527082324569524437036) (lf 12953395345) (lf 12953395345)) (node (lf 990904631520952460) (lf 74774173319176) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 16846315707) (lf 134148204118124) (lf 16846315707) (lf 16846315707))) (node (node (lf 2080563219) (lf 900803493189877784) (lf 2080563219) (lf 2080563219)) (node (lf 93696104730989123407757334) (lf 8265006138411358617658) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 2023635) (lf 90169483231246) (lf 2023635) (lf 2023635)) (lf 3359023))) (node (node (node (lf 4630618117) (lf 3375481) (lf 4630618117) (lf 4630618117)) (node (lf 106113677910161) (lf 927836086473162780) (lf 106113677910161) (lf 106113677910161)) (node (lf 35738356244511) (lf 1728672) (lf 35738356244511) (lf 35738356244511)) (node (lf 15101304993) (lf 10738319468) (lf 15101304993) (lf 15101304993))) (node (node (lf 5033287691) (lf 819754099167117364) (lf 5033287691) (lf 5033287691)) (node (lf 12416524455) (lf 7527091324072197799966) (lf 12416524455) (lf 12416524455)) (node (lf 15503777927) (lf 801728703729385480) (lf 15503777927) (lf 15503777927)) (node (lf 16846315699) (lf 1098971775352045610) (lf 16846315699) (lf 16846315699))) (node (node (lf 1225023080250834952) (lf 1008885487810871312) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 102816485367955) (lf 6863008549512073887796) (lf 102816485367955) (lf 102816485367955)) (node (lf 44535523156041) (lf 10738565132) (lf 44535523156041) (lf 44535523156041)) (lf 3260675)) (node (node (lf 10330428896601853558792) (lf 7379454317788934766616) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 7010591510958326464662) (lf 8265060184905422045248) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 729161) (lf 855761999895183374) (lf 729161) (lf 729161)) (lf 3440955))) (node (node (node (lf 2617319431) (lf 1597475) (lf 2617319431) (lf 2617319431)) (node (lf 1400995) (lf 927843783054671900) (lf 1400995) (lf 1400995)) (node (lf 1581121) (lf 14161330214) (lf 1581121) (lf 1581121)) (node (lf 1990851) (lf 828752498369429540) (lf 1990851) (lf 1990851))) (node (node (lf 24740957921293) (lf 900825489529700416) (lf 24740957921293) (lf 24740957921293)) (node (lf 1053936882281627786) (lf 112160789856286) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 118760746303684) (lf 6789149491433807593480) (lf 118760746303684) (lf 118760746303684)) (node (lf 134706483601589) (lf 855785091249979448) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 12013707411) (lf 7084360451406527102992) (lf 12013707411) (lf 12013707411)) (node (lf 64324987412501) (lf 109963242962996) (lf 64324987412501) (lf 64324987412501)) (node (lf 1728707) (lf 801717706465624076) (lf 1728707) (lf 1728707)) (lf 3457297)) (node (node (lf 119307817394313) (lf 7379517368183718068248) (lf 119307817394313) (lf 119307817394313)) (node (lf 3825655833) (lf 9298086866831360507980) (lf 3825655833) (lf 3825655833)) (node (lf 614427) (lf 9932767252) (lf 614427) (lf 614427)) (lf 3162443))) (node (node (node (lf 22541666164743) (lf 10201096216) (lf 22541666164743) (lf 22541666164743)) (node (lf 8412490009117514285188) (lf 927853678659469340) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1614019) (lf 14161526846) (lf 1614019) (lf 1614019)) (node (lf 1892455) (lf 765703203097755686) (lf 1892455) (lf 1892455))) (node (node (lf 918813498284261508) (lf 954875284275494988) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 2886000655) (lf 7527136365566029725736) (lf 2886000655) (lf 2886000655)) (node (lf 15772246155) (lf 828737105475076104) (lf 15772246155) (lf 15772246155)) (node (lf 7852597305) (lf 13154222148) (lf 7852597305) (lf 7852597305))) (node (node (lf 117108257235091) (lf 8265006115321614434320) (lf 117108257235091) (lf 117108257235091)) (node (lf 134702591025301) (lf 7600923349557583544374) (lf 134702591025301) (lf 134702591025301)) (node (lf 9003002017000365523092) (lf 1098955282677628940) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3359007)) (node (node (lf 10671579283) (lf 109961363914776) (lf 10671579283) (lf 10671579283)) (node (lf 106115288719513) (lf 122604674154504) (lf 106115288719513) (lf 106115288719513)) (node (lf 2056347) (lf 91270203179046) (lf 2056347) (lf 2056347)) (lf 3359067)))) (node (node (node (node (lf 1335435) (lf 3342697) (lf 1335435) (lf 1335435)) (node (lf 88521357582479) (lf 819747494782369820) (lf 88521357582479) (lf 88521357582479)) (node (lf 138001528610987) (lf 1004392886386851854) (lf 138001528610987) (lf 138001528610987)) (node (lf 794719) (lf 1310828) (lf 794719) (lf 794719))) (node (node (lf 110512261177481) (lf 1135014319085289502) (lf 110512261177481) (lf 110512261177481)) (node (lf 31338833174537) (lf 6715389548831227346974) (lf 31338833174537) (lf 31338833174537)) (node (lf 7822338331541218279556) (lf 76974940848136) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 68726792233005) (lf 6789203553321033809962) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 927828394321764490) (lf 684626310076760080) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 105564660367504) (lf 105564659515436) (lf 105564660367504) (lf 105564660367504)) (node (lf 120960037978252) (lf 1098953083654569992) (lf 120960037978252) (lf 120960037978252)) (lf 1711436586065756268)) (node (node (lf 10268893331) (lf 1134990677302804504) (lf 10268893331) (lf 10268893331)) (node (lf 135802102669491) (lf 113262180548666) (lf 135802102669491) (lf 135802102669491)) (node (lf 1826967) (lf 93468018163726) (lf 1826967) (lf 1826967)) (lf 3326259))) (node (node (node (lf 9463472261) (lf 3473785) (lf 9463472261) (lf 9463472261)) (node (lf 123705863905425) (lf 927840484519739420) (lf 123705863905425) (lf 123705863905425)) (node (lf 4228341815) (lf 10738098256) (lf 4228341815) (lf 4228341815)) (node (lf 1892581) (lf 91270471270436) (lf 1892581) (lf 1892581))) (node (node (lf 11476770955) (lf 12080930868) (lf 11476770955) (lf 11476770955)) (node (lf 12416524425) (lf 7084387480700872769566) (lf 12416524425) (lf 12416524425)) (node (lf 57729259986953) (lf 87970057682952) (lf 57729259986953) (lf 57729259986953)) (node (lf 7852679253) (lf 828760193340211250) (lf 7852679253) (lf 7852679253))) (node (node (lf 88520417992841) (lf 6641539514444890226704) (lf 88520417992841) (lf 88520417992841)) (node (lf 133603213631667) (lf 7527109350565335220276) (lf 133603213631667) (lf 133603213631667)) (node (lf 44535523123217) (lf 1098966279404814348) (lf 44535523123217) (lf 44535523123217)) (lf 3326211)) (node (node (lf 10330573028832560988168) (lf 6641602569237720039448) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 9076653869361651826838) (lf 9298086860234290741312) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14564368585) (lf 828750302298963988) (lf 14564368585) (lf 14564368585)) (lf 3408193))) (node (node (node (lf 9597689991) (lf 864780748316999696) (lf 9597689991) (lf 9597689991)) (node (lf 88253503491431971867082756) (lf 900825483422728220) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 21475369022) (lf 14966669354) (lf 21475369022) (lf 21475369022)) (node (lf 7315726437) (lf 11006705700) (lf 7315726437) (lf 7315726437))) (node (node (lf 81000833945388945089052676) (lf 927847087293972544) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 24741897609229) (lf 138549069316126) (lf 24741897609229) (lf 24741897609229)) (node (lf 118760746303624) (lf 747672311913824264) (lf 118760746303624) (lf 118760746303624)) (node (lf 134705544077493) (lf 101162318168120) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 29139004465171) (lf 98965710602256) (lf 29139004465171) (lf 29139004465171)) (node (lf 64324987297813) (lf 113261777895476) (lf 64324987297813) (lf 64324987297813)) (node (lf 64327135043605) (lf 828739304229896204) (lf 64327135043605) (lf 64327135043605)) (lf 3293461)) (node (node (lf 7969714099905612644488) (lf 7379535382582227583000) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 31339638497305) (lf 116562057658446) (lf 31339638497305) (lf 31339638497305)) (node (lf 1810643) (lf 765702107344224292) (lf 1810643) (lf 1810643)) (lf 3359055))) (node (node (node (lf 40134926016521) (lf 92369915805724) (lf 40134926016521) (lf 40134926016521)) (node (lf 3691323431) (lf 954876376337989660) (lf 3691323431) (lf 3691323431)) (node (lf 46734412161093) (lf 1728616) (lf 46734412161093) (lf 46734412161093)) (node (lf 7449927719) (lf 7010591501604692099110) (lf 7449927719) (lf 7449927719))) (node (node (lf 918828891648401540) (lf 13691805772) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 7449436175) (lf 9298023796645367906344) (lf 7449436175) (lf 7449436175)) (node (lf 59928820162629) (lf 107761266884616) (lf 59928820162629) (lf 59928820162629)) (node (lf 13872483031964266987576) (lf 884840) (lf 13872483031964266987576) (lf 13872483031964266987576))) (node (node (lf 117110136316053) (lf 9298059812248247402512) (lf 117110136316053) (lf 117110136316053)) (node (lf 1098979476296319124) (lf 105565330604086) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 680007) (lf 1098955282677874700) (lf 680007) (lf 680007)) (lf 3490079)) (node (node (lf 12550627467) (lf 9298113859841822457880) (lf 12550627467) (lf 12550627467)) (node (lf 106115288604825) (lf 1004392886252634124) (lf 106115288604825) (lf 106115288604825)) (node (lf 6510321741) (lf 11409817642) (lf 6510321741) (lf 6510321741)) (lf 3318163))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3490145) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1279072873654468628) (lf 774706000279355420) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 1531963) (lf 950363984375562252) (lf 1531963) (lf 1531963)) (node (lf 6241820701) (lf 855785095008075832) (lf 6241820701) (lf 6241820701))) (node (node (lf 79791760605869320014209028) (lf 116561319460892) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 127005875314855) (lf 1135023662652096540) (lf 127005875314855) (lf 127005875314855)) (node (lf 97926681115943859833552900) (lf 122608297836606) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7047274537) (lf 104464745218086) (lf 7047274537) (lf 7047274537))) (node (node (lf 5301854223) (lf 14228414548) (lf 5301854223) (lf 5301854223)) (node (lf 1360147564766511142) (lf 112161460944936) (lf 1360147564766511142) (lf 1360147564766511142)) (node (lf 100344827939109294114947140) (lf 134149546344456) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 8389615723) (lf 104460584615998) (lf 8389615723) (lf 8389615723))) (node (node (lf 954862087049461892) (lf 123154966773776) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 31339772796967) (lf 113261912113206) (lf 31339772796967) (lf 31339772796967)) (node (lf 103367511432038938879508502) (lf 10738581518) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 3260709))) (node (node (node (lf 1089541) (lf 3285391) (lf 1089541) (lf 1089541)) (node (lf 8191210140627843104918) (lf 954855485616750620) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1126004372998078618) (lf 14966439950) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1826975) (lf 107762877595716) (lf 1826975) (lf 1826975))) (node (node (lf 7379454317793297612932) (lf 810740302842593320) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 57727112224777) (lf 7084360459103108497438) (lf 57727112224777) (lf 57727112224777)) (node (lf 5302198343) (lf 6051171642093026263048) (lf 5302198343) (lf 5302198343)) (node (lf 13429788191944442740780) (lf 107763548586026) (lf 13429788191944442740780) (lf 13429788191944442740780))) (node (node (lf 44531361898509) (lf 756683904920027152) (lf 44531361898509) (lf 44531361898509)) (node (lf 92487031319406406334308386) (lf 8265060173910305767468) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 100949364644900102929465358) (lf 78074720927756) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 16980549853)) (node (node (lf 12282159251) (lf 7084261376612771282968) (lf 12282159251) (lf 12282159251)) (node (lf 135802102669479) (lf 7600959383852160712768) (lf 135802102669479) (lf 135802102669479)) (node (lf 6510288981) (lf 9002839848374808018958) (lf 6510288981) (lf 6510288981)) (lf 3408183))) (node (node (node (lf 11074117765) (lf 3375485) (lf 11074117765) (lf 11074117765)) (node (lf 1008911880453030032) (lf 837769590141796380) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 106115691405471) (lf 1004403882979688484) (lf 106115691405471) (lf 106115691405471)) (node (lf 1925351) (lf 6789167521225479897124) (lf 1925351) (lf 1925351))) (node (node (lf 11476885643) (lf 878307492667850806) (lf 11476885643) (lf 11476885643)) (node (lf 7181131819) (lf 7527136360068471586846) (lf 7181131819) (lf 7181131819)) (node (lf 99135754527527676485877828) (lf 90169080578056) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 7852564565) (lf 104465953177656) (lf 7852564565) (lf 7852564565))) (node (node (lf 10805715085) (lf 7527028265980833103888) (lf 10805715085) (lf 10805715085)) (node (lf 8929061901273685835922) (lf 7822284277342989189172) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 53331750363153) (lf 6789149493632830849036) (lf 53331750363153) (lf 53331750363153)) (lf 3293449)) (node (node (lf 101715094462601) (lf 6715425574329711493144) (lf 101715094462601) (lf 101715094462601)) (node (lf 31339772813337) (lf 123158187999296) (lf 31339772813337) (lf 31339772813337)) (node (lf 1008925627771322520) (lf 738671708118220820) (lf 1008925627771322520) (lf 1008925627771322520)) (lf 3547567))) (node (node (node (lf 11208351879) (lf 10939924496) (lf 11208351879) (lf 11208351879)) (node (lf 99517413531813) (lf 1135012667535654940) (lf 99517413531813) (lf 99517413531813)) (node (lf 12953575585) (lf 14161477688) (lf 12953575585) (lf 12953575585)) (node (lf 7315693637) (lf 90166933454884) (lf 7315693637) (lf 7315693637))) (node (node (lf 112709673787531) (lf 1135012670153392192) (lf 112709673787531) (lf 112709673787531)) (node (lf 1351139264859242508) (lf 98967321215016) (lf 1351139264859242508) (lf 1351139264859242508)) (node (lf 5302214667) (lf 9002776794681489833992) (lf 5302214667) (lf 5302214667)) (node (lf 9298262528114529304756) (lf 101162452615224) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 46732801155093) (lf 100065222246416) (lf 46732801155093) (lf 46732801155093)) (node (lf 101716973740181) (lf 123157382692916) (lf 101716973740181) (lf 101716973740181)) (node (lf 134705007206597) (lf 9395896332) (lf 134705007206597) (lf 134705007206597)) (lf 3490073)) (node (node (lf 1269787) (lf 7600923333064909127704) (lf 1269787) (lf 1269787)) (node (lf 4362543129) (lf 138552693194836) (lf 4362543129) (lf 4362543129)) (node (lf 2056415) (lf 90170691747876) (lf 2056415) (lf 2056415)) (lf 3375445)))) (node (node (node (node (lf 1335429) (lf 3195235) (lf 1335429) (lf 1335429)) (node (lf 1302559) (lf 918821190502694940) (lf 1302559) (lf 1302559)) (node (lf 11585104751532957909018) (lf 116007872626700) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 15101305045) (lf 101165808058424) (lf 15101305045) (lf 15101305045))) (node (node (lf 110511187370119) (lf 1597468) (lf 110511187370119) (lf 110511187370119)) (node (lf 1035927981128999074) (lf 6641584558137745408030) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 125908377215173) (lf 116011630723140) (lf 125908377215173) (lf 125908377215173)) (node (lf 13282128667113555558440) (lf 11140972582) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 113809185431687) (lf 15033172003) (lf 113809185431687) (lf 113809185431687)) (node (lf 12953428113) (lf 9298167911833444024360) (lf 12953428113) (lf 12953428113)) (node (lf 112713566560397) (lf 882780299124572168) (lf 112713566560397) (lf 112713566560397)) (node (lf 16980599027) (lf 134148204101712) (lf 16980599027) (lf 16980599027))) (node (node (lf 2080579607) (lf 810731499300290584) (lf 2080579607) (lf 2080579607)) (node (lf 93696104730989123407855654) (lf 138550679928886) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 2023641) (lf 87970460581902) (lf 2023641) (lf 2023641)) (lf 3162411))) (node (node (node (lf 4630585349) (lf 3277173) (lf 4630585349) (lf 4630585349)) (node (lf 88521357598865) (lf 837764092583575580) (lf 88521357598865) (lf 88521357598865)) (node (lf 1564735) (lf 14161182740) (lf 1564735) (lf 1564735)) (node (lf 1585320401457348696) (lf 134151156957264) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 1006739467) (lf 13087604776) (lf 1006739467) (lf 1006739467)) (node (lf 11342766245) (lf 9297969747952281223198) (lf 11342766245) (lf 11342766245)) (node (lf 13490512007) (lf 639585920856735752) (lf 13490512007) (lf 13490512007)) (node (lf 16846332147) (lf 11409408042) (lf 16846332147) (lf 16846332147))) (node (node (lf 10035389073414974177288) (lf 864770297587531792) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 102816619602099) (lf 116559775957036) (lf 102816619602099) (lf 102816619602099)) (node (lf 122059683872910) (lf 738678309214519308) (lf 122059683872910) (lf 122059683872910)) (lf 1843393)) (node (node (lf 1253401) (lf 6641584554839210524696) (lf 1253401) (lf 1253401)) (node (lf 100617327796375) (lf 109964048269376) (lf 100617327796375) (lf 100617327796375)) (node (lf 6510288969) (lf 9530343438) (lf 6510288969) (lf 6510288969)) (lf 3277113))) (node (node (node (lf 13221798021) (lf 3506557) (lf 13221798021) (lf 13221798021)) (node (lf 417827) (lf 1008906378532012060) (lf 417827) (lf 417827)) (node (lf 105565935583414) (lf 122606553202724) (lf 105565935583414) (lf 105565935583414)) (node (lf 1990891) (lf 101166076067876) (lf 1990891) (lf 1990891))) (node (node (lf 15944059559947) (lf 13087719478) (lf 15944059559947) (lf 15944059559947)) (node (lf 129205167022219) (lf 9298023791147809767454) (lf 129205167022219) (lf 129205167022219)) (node (lf 99135754527527676485861384) (lf 9002749773083725561864) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 112434676543674628493180980) (lf 12348915768) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 3422724115) (lf 6641602564839673528336) (lf 3422724115) (lf 3422724115)) (node (lf 64325255864371) (lf 7527172400960118521908) (lf 64325255864371) (lf 64325255864371)) (node (lf 680003) (lf 6789167508031340363788) (lf 680003) (lf 680003)) (lf 3375377)) (node (node (lf 101715094446217) (lf 9297969744653746339864) (lf 101715094446217) (lf 101715094446217)) (node (lf 4362543159) (lf 116561655005256) (lf 4362543159) (lf 4362543159)) (node (lf 1007711) (lf 828743700665794580) (lf 1007711) (lf 1007711)) (lf 3342661))) (node (node (node (lf 7305658333200028598407) (lf 1135014318682636312) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 125906229502117) (lf 1008916274136809500) (lf 125906229502117) (lf 125906229502117)) (node (lf 1597507) (lf 122607895380024) (lf 1597507) (lf 1597507)) (node (lf 16443547813) (lf 1098968476817391652) (lf 16443547813) (lf 16443547813))) (node (node (lf 112711552868493) (lf 12885450816) (lf 112711552868493) (lf 112711552868493)) (node (lf 11611185293) (lf 7084387486198430908456) (lf 11611185293) (lf 11611185293)) (node (lf 13758980235) (lf 7010591485112017682440) (lf 13758980235) (lf 13758980235)) (node (lf 16577880247) (lf 134153170223166) (lf 16577880247) (lf 16577880247))) (node (node (lf 83418980840614172431630340) (lf 7379562399781945344016) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 134702322573461) (lf 102266795671606) (lf 134702322573461) (lf 134702322573461)) (node (lf 8117540287063797563540) (lf 882782498147827724) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 3473693)) (node (node (lf 2080595987) (lf 7822320290746845429784) (lf 2080595987) (lf 2080595987)) (node (lf 101717107974313) (lf 1004392885984198664) (lf 101717107974313) (lf 101717107974313)) (node (lf 1728667) (lf 11141382182) (lf 1728667) (lf 1728667)) (lf 3490133)))) (node (node (node (node (lf 1335431) (lf 3211625) (lf 1335431) (lf 1335431)) (node (lf 10551960982613777367054) (lf 1134993975837704220) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 105015911276699) (lf 122604942622732) (lf 105015911276699) (lf 105015911276699)) (node (lf 16980353237) (lf 13154648132) (lf 16980353237) (lf 16980353237))) (node (node (lf 110511187370117) (lf 918841536971112478) (lf 110511187370117) (lf 110511187370117)) (node (lf 31338833174565) (lf 8264898036627138740254) (lf 31338833174565) (lf 31338833174565)) (node (lf 125907840311429) (lf 14966177896) (lf 125907840311429) (lf 125907840311429)) (node (lf 16846250155) (lf 1098969576328790054) (lf 16846250155) (lf 16846250155))) (node (node (lf 711647915559436422) (lf 16912449571) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 1581225) (lf 98967589650476) (lf 1581225) (lf 1581225)) (node (lf 112713499443340) (lf 1098953083654373384) (lf 112713499443340) (lf 112713499443340)) (lf 16846250171)) (node (node (lf 2080563207) (lf 918817891967795224) (lf 2080563207) (lf 2080563207)) (node (lf 105015777091763) (lf 105565599039546) (lf 105015777091763) (lf 105015777091763)) (node (lf 1728663) (lf 6789149494732342476814) (lf 1728663) (lf 1728663)) (lf 3162419))) (node (node (node (lf 2483200005) (lf 3408249) (lf 2483200005) (lf 2483200005)) (node (lf 123705863954577) (lf 1008900880973791260) (lf 123705863954577) (lf 123705863954577)) (node (lf 4362592311) (lf 1826976) (lf 4362592311) (lf 4362592311)) (node (lf 15101272225) (lf 134151156957292) (lf 15101272225) (lf 15101272225))) (node (node (lf 5033517067) (lf 837768497676632116) (lf 5033517067) (lf 5033517067)) (node (lf 11342766217) (lf 8264961087021922041886) (lf 11342766217) (lf 11342766217)) (node (lf 8486430125394151096454) (lf 828750301493657608) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 9224480056519836713138) (lf 1098971775352274986) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 79724190736521) (lf 1134986279256293392) (lf 79724190736521) (lf 79724190736521)) (node (lf 133603213615283) (lf 7084369478396991160372) (lf 133603213615283) (lf 133603213615283)) (node (lf 53331750412365) (lf 855771899526365196) (lf 53331750412365) (lf 53331750412365)) (lf 3285391)) (node (node (lf 10330573011789929414664) (lf 7527028270378879615000) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 9076653869361651925158) (lf 9298077853035035983936) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 5973286937) (lf 882783597659455502) (lf 5973286937) (lf 5973286937)) (lf 3522875))) (node (node (node (lf 4764803079) (lf 107212047613968) (lf 4764803079) (lf 4764803079)) (node (lf 1466531) (lf 954865381221548060) (lf 1466531) (lf 1466531)) (node (lf 175926223028280) (lf 14966636582) (lf 175926223028280) (lf 175926223028280)) (node (lf 1990819) (lf 828752498637864996) (lf 1990819) (lf 1990819))) (node (node (lf 42333143965709) (lf 900827140743299136) (lf 42333143965709) (lf 42333143965709)) (node (lf 8633913990596238000266) (lf 9298113863140357341214) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 972888033719779464) (lf 91268592222216) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 139104664461525) (lf 882806687403638840) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 7748434236364146507923) (lf 7379508356586416799760) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 31339638464533) (lf 9298077846437966217268) (lf 31339638464533) (lf 31339638464533)) (node (lf 1990867) (lf 101164465455116) (lf 1990867) (lf 1990867)) (lf 3490065)) (node (node (lf 119309428072601) (lf 7527091320773662916632) (lf 119309428072601) (lf 119309428072601)) (node (lf 35737953542185) (lf 116561923440716) (lf 35737953542185) (lf 35737953542185)) (node (lf 1007643) (lf 9932996628) (lf 1007643) (lf 1007643)) (lf 3391821))) (node (node (node (lf 40133852209159) (lf 13087473688) (lf 40133852209159) (lf 40133852209159)) (node (lf 8412526037914533249156) (lf 1008918473160097820) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1630403) (lf 14966833214) (lf 1630403) (lf 1630403)) (node (lf 7449944167) (lf 97867675353126) (lf 7449944167) (lf 7449944167))) (node (node (lf 7527046280383705464964) (lf 1135019269370642508) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 7449436199) (lf 7600923341861002149928) (lf 7449436199) (lf 7449436199)) (node (lf 8634004080183119200394) (lf 828737105609293832) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1693418338862825560) (lf 852048) (lf 1693418338862825560) (lf 1693418338862825560))) (node (node (lf 117110136283283) (lf 9298023783451228373008) (lf 117110136283283) (lf 117110136283283)) (node (lf 134702322458773) (lf 7822284278442500816950) (lf 134702322458773) (lf 134702322458773)) (node (lf 729159) (lf 76973062553612) (lf 729159) (lf 729159)) (lf 3408159)) (node (node (lf 10671579275) (lf 112160387203096) (lf 10671579275) (lf 10671579275)) (node (lf 101717107875993) (lf 1004380791624548364) (lf 101717107875993) (lf 101717107875993)) (node (lf 9224371956932425629850) (lf 91270203375654) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3391835)))) (node (node (node (node (lf 1597579) (lf 3178861) (lf 1597579) (lf 1597579)) (node (lf 105014166282391) (lf 864783491727163420) (lf 105014166282391) (lf 105014166282391)) (node (lf 102816351084699) (lf 1004396184921784334) (lf 102816351084699) (lf 102816351084699)) (node (lf 778319) (lf 1310830) (lf 778319) (lf 778319))) (node (node (lf 110512261243017) (lf 10603487262) (lf 110512261243017) (lf 110512261243017)) (node (lf 57728185999399) (lf 7527046288075924013086) (lf 57728185999399) (lf 57728185999399)) (node (lf 8412634141899923931268) (lf 630578719991365640) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 13429788191944845590604) (lf 97867943788586) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 927828394321764486) (lf 6346364587667236257808) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 1466419) (lf 7527172396562072010796) (lf 1466419) (lf 1466419)) (node (lf 1695823) (lf 1098953083654602760) (lf 1695823) (lf 1695823)) (lf 1711436586065756252)) (node (node (lf 10671562903) (lf 10200776728) (lf 10671562903) (lf 10671562903)) (node (lf 105015777091751) (lf 116560715481146) (lf 105015777091751) (lf 105015777091751)) (node (lf 2023623) (lf 765690008958222350) (lf 2023623) (lf 2023623)) (lf 3391797))) (node (node (node (lf 10000343173) (lf 3506553) (lf 10000343173) (lf 10000343173)) (node (lf 864779649745617040) (lf 954862082686615580) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 34638576148511) (lf 14966587472) (lf 34638576148511) (lf 34638576148511)) (node (lf 1925349) (lf 7010510435711887654948) (lf 1925349) (lf 1925349))) (node (node (lf 13624254603) (lf 12080144436) (lf 13624254603) (lf 13624254603)) (node (lf 828755251310133384) (lf 7379535385880762466334) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 57729796874309) (lf 87970057879560) (lf 57729796874309) (lf 57729796874309)) (node (lf 7852679221) (lf 104465550524466) (lf 7852679221) (lf 7852679221))) (node (node (lf 9731956873) (lf 7084261372214724771856) (lf 9731956873) (lf 9731956873)) (node (lf 6863008549520194945170) (lf 102266661453876) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 53331750412305) (lf 6789140486433576091660) (lf 53331750412305) (lf 53331750412305)) (lf 3350935)) (node (node (lf 10330573028832560971784) (lf 7379472332187444281368) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 9076653868811560468630) (lf 113262583201856) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14564368537) (lf 10738630676) (lf 14564368537) (lf 14564368537)) (lf 3440961))) (node (node (node (lf 10134560903) (lf 878307490117713936) (lf 10134560903) (lf 10134560903)) (node (lf 88255274414894044227608610) (lf 918839882200645660) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 175926223028280) (lf 1004407181917274154) (lf 175926223028280) (lf 175926223028280)) (node (lf 7852597349) (lf 11006738468) (lf 7852597349) (lf 7852597349))) (node (node (lf 81000834017446539126980612) (lf 954868685058244672) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 59926403964965) (lf 94569274638376) (lf 59926403964965) (lf 59926403964965)) (node (lf 118760746287240) (lf 747672312316477448) (lf 118760746287240) (lf 118760746287240)) (node (lf 1135041812513980628) (lf 101162452385848) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 46731190509587) (lf 6863008529720864587792) (lf 46731190509587) (lf 46731190509587)) (node (lf 11363716797751741530148) (lf 8265096207105371308084) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 102762974726248130400632900) (lf 828739304498331660) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 3375385)) (node (node (lf 7969822190145161576596) (lf 9297996766251510611992) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 3825639465) (lf 123159127523406) (lf 3825639465) (lf 3825639465)) (node (lf 1810635) (lf 828752502127525924) (lf 1810635) (lf 1810635)) (lf 3408207))) (node (node (node (lf 40134926082057) (lf 105564055535644) (lf 40134926082057) (lf 40134926082057)) (node (lf 3691307015) (lf 1008919572671741980) (lf 3691307015) (lf 3691307015)) (node (lf 46734143692805) (lf 1728620) (lf 46734143692805) (lf 46734143692805)) (node (lf 16577781927) (lf 828753596270444582) (lf 16577781927) (lf 16577781927))) (node (node (lf 1171471) (lf 13826023502) (lf 1171471) (lf 1171471)) (node (lf 4228177935) (lf 105564391079976) (lf 4228177935) (lf 4228177935)) (node (lf 44535388872717) (lf 9127460872) (lf 44535388872717) (lf 44535388872717)) (node (lf 1693418338057388088) (lf 901228) (lf 1693418338057388088) (lf 1693418338057388088))) (node (node (lf 117110136283269) (lf 109960827043856) (lf 117110136283269) (lf 117110136283269)) (node (lf 1098977826827436180) (lf 7527172402059630149686) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 679959) (lf 738678309348737038) (lf 679959) (lf 679959)) (lf 3522847)) (node (node (lf 837756402512576650) (lf 116558433779736) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 864792845495992488) (lf 1004393985764278284) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 8389402717) (lf 855777398426681386) (lf 8389402717) (lf 8389402717)) (lf 3375457))))))
set_option maxRecDepth 524288 in
private def p33603 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x822853c09b1ebd42967ad8836a0ef024c0448024a01f0fd40f181df007e41da3d9c61d0b6217fc80747a78722103c3d3884b0f65428e2a6847d0abd1e9642987a4a14320dc37d47f3894e161e42987f30b0d15c62df8570a13f1ae437d47c58f8e1f123f0c8290fc142760b286c32029426e03d81bca133056435c837ca12f035c03d8c9aa12b10dc22d508f83d21884847509382ca06e2848c1e90c4216c4847c6010c5e1ffc42987751e3b110c78e508d87f2076a795c6ed07923caa845c3cf1ff942262d886010c5d421e218845aa10b0c8479a508382fa15c2840c5570bed41fe05f8024a0fb1604266507b82c6081a83cc47d1c4d41ce3139072a0ef189c224907700ba08aa83bc627089240e47f981f5004941d62d785470c5941ce2238f2ca0e3180481450458f761f0c42988090eea201c82282129fb7154c7ed477fa052063c40582130f8e1dfa837ce051c420d646f0506d8c2218e2835c83b0f5141a630085b3205206e4833c80320cb20ec3b150639ff6084a419c7bb0f86214c4048775100e084c2e6862e905b20cc416503ba0761dd2818c61d0a8218b23bec77d20621172296c1110a5941862a986150ae1417e2a98570a0bb12242b6505b8f86401c10a5059819a082282bc5530ad941564048806a0a7055419f505183da081a827c207209b400c3b0504b9e7206e2055c1a9095e1692054c0a9001202aa824c3cd08bd411e3108101042d41162bd862ea0870594808c54d202141061978422a07f1c2438f503d865e109a81dc8530ffd40e631384490356089a81bc1f70212089280ac5ad0a9a405281ac45b2067201c818c8090f8540be19783b8a05b0494102501982d64062815c44b03563cb2814c5b30c5d409e25584dca04b212c42450238c4210d40f98212a04321343f58562a03f200478f501d8fde2024427871ea037035c03d8c988fd720ec3f550198c0e405e2a685a70ac63d7478f50158ac606e4809c7e910961d82808c5630fd620ec3b68206a01f1c7c3178f4f9e9e2122806c1a303bd402e2eb871ea0131ae438f500790121df2802c42f0425400e425876aa0031bec7ffc807101220fa7fec4391e5e3fee22d8ff98eea214c3dd4ff78eea214c3b44ff5833e3cb227ac4f50bed3e0e3118f829fe707dc1134ff18c2a12242b74fef87ce16e40de4f4189e63d023c5c0810f16210c3a14fed8d0219fc2d24fd784a60ffc1d385a50d023f5a7f5c6530c8e01841484fe9907e3f9e40487669fcb1e5c3c04d158cda15ac3744cdb827603ca656ccad1a2a0c0c66d40fd818e17da07cc0f9001603f27efc2571fbd3f8e33686e09fc30314294811700cb01942d24fdf82aa0dbc7c74fdd84ae0ea41474fdb8c1e15c27ecccdb1a2a0c046854fd780da0a423c2c785106620843504fd581860b527e9c009022d3f4612b83690d620d0a7e7cfab0f013f3625684dc9f9701140c04fc98a1e17da352c6950d493f1e25780249f8b11c42ae84849f87095c323864f052600541a34fc184ae004c00d82930c920d1a7dfc6930d413ef62de85a49f7701342b581869ec701347b14819906620627dcc1fd03f600923a5c8450e951cce39980069f6f07ec2134fb58d2e17da7d9c5bd0ae11e5e4218796906317c428c473b8e7620c27d8c6930cee1a8431d881f108620327d7c68d1681128e23a84a29f5b01b42d2482f904e20ba412c06705211cfe39f88249f57210c3c54f87816214147c382c89f530944027867104ed3e9e32c80250516196401286f1035a0ef27d2c4b500493e8e00d82cb06893e8635886e09f330abc1288f9f04ea18f431f8f989f3f002400582910c8e0b523ccc14f06491cde39b87989f3b11d40278671093d3e6e23a804f0ce212823aec16f0e771cec3ae478f90861e3a7ccc29100260b5228ec5910779145e28e85df0a2d3e5e27785189f2b171426e4f9390461d363fe874c9f23207c3514f8f8d620d127c6c251009e19c413a4f8b904220cc3c24f898cd200dc1324f878d463e163c78843103d3e0e30785bb0c713e063a7811f90a61dd208ec11d0026047a7bfc369072e10024d8c3e5079e0f9c4d84bcb87a60fa44e94b4f97961b145a74f7d819217da7bdc45f1ef320e441d87be9eef20f47bac8290fa53dce31185c10c713dc600c80090cda12827b7c6230aa616ec2d24f478c463d1a7a1c6251e853db605e82eb01e5301e6038c090b493dae34b82d49ed310ac7b3c7170e2a19627b2cf33045a137e0fb802489b3137c2c684d89ec711d42b5866d09453d862e281e09ebf17140f14f5d90023d6e42587e89eb3181c2b08f57840a3d563f5883b0ed93d4e30082050c5a3d463b58f4f909620027a6c4e30a113d2e1fd817d03c13d2631284ab1e8f13ac2964f458c463d0e25585309e8312ac311852c9e7f1c4c3944f3d89d6144a79dc6210b72063c1f38217037a3ce63ba88530ebd3cde37886589e6b07b420741e58d3217da0edc1e50b22076a3f1c4c10906152c212c7cb108a1f8a211c4250bea108a799c1a503ea08b2798c3db08b53cbe31081e91e493cb60fc82269e570c841c84f29813e136a793c5b907aa1bea792c4391e393c8e0ee81df01320ffa790c3fb03c13c7e30e85a70bf618ba78ec19904253c6e2fe85450a1118ae2d9862a817f02ec05f85f69e3305541a142618492098278bc04501e9) (ReplayFast.packedGroup 6 0x1ec23cac8530f291ee63dc881c8f9f1ee43e747e58ffa1f923a3c7fd0e8d1ebe41387ae8eb7209c3ad47f990861fe2274c84309d11cce42187328d5720ac355463b902218ea3fcc80d0c751fde409863a8feb203c31d45d98ff617623eac7f90bb11d063fa85d88e7b1fdc2ec44e98faa13a202dc74100b5001e39e80068e6b1cd4003428384960a0a8cec19904271884109519b8b6618b630e862ca3331054169864f05a2006c1a2505d8b7a185482e5197833e089a793c6ed1e4d3c963108f24a203185c88051558b8a45527f9c6271fe5414e12b90529feb189c7fa4fd584aa3f52412c25310493e3e12b8f8e9ed709547b5427984a209e213bc25104ed126e23a849a894311d425046b78aae1ada0abc55902ad09ce128827284eb094413a427184a209c2149c25305250b4612a82d08c73188c31c429184a60a42147c253051d0a36129828c8aeb154c2ba456f8aa615ba2b9c5530ae513de23c84f6893b11d424e449f88ea127a25bc477096d0b6612a82d885a7095416942d784aa0b5a16ac25505a914be312852e8a57189429545318c4a14c2299c6250a650d1612b8344868f095c1a3434384ae0d0a19fc257067d0d0612b83409e33095c78c422b8c4e08aa112c62704493cb63138f2c844f189c11342298c4e08a28cac5c12041434622590d09f330ba47cc4f338c4e3cca8c9c19d03b9450e2a19142a323010c050422d8c4e08b28c7c4ad0b4918ae0c985b30c3a06f4833862aa31b13ac28c518ba06e00928c4c03d0141461e0c98394a203154c36b9100a277059c89d456d8d1a15b28bcc62509561692838c35b06ba393a836c1df03c605d483b50378c4e40da814c44b03560ee23b3c6cd0ecd4086311906c900f183482847e98d9a461a3edc8090fb51d9e2a6860d0ecd1f4e3f7884e8ecf1c7c0b590208ec7187481488071006202441d883f0ec6455a3b2c61d20e106ee03f868d037515b62a9807f0b720fa48bc85850b0206f43b28767105220243e9883f09961c0423d86b90ad906ee2dc8165215e46243f4858510961d840dd51898b721b0c85790a50df90426084810d004942be2dc860d215d455e2dc83e900fe1a348ab477590a61dd478e51878c1a44b2317c61d0c5d46160f48f1ca307026c0ee91818b4213728bfc3d30dda1bea8bec7090f6545ee82781b4a2f3154c2dc83e90d1a45e437f8583107a20fc41488090fa61d9c26581b508f605642b751798b720fa403f868d037a3fa437f51778466077a8bac233205545ce31182331fe9212642588490e3d45c63148730a2df0fc40be90b6a2db18840c78212a2d7181c0b29050a2d310cc22e516782b2417a8b2c15903bd458e2da868d0dfd4586388870f0cb1457e2f185f50e511f4641d87d08ac315340b290511eaa15828aed0670369456e3b1883b0f7e116a8acd13508ad3cee0838f3a8ee71f1c3b95157a26e06f28aac19f045e454e04d81dc964f14d45935151879642528a7cfff0dfd453683281b4a297035c69c514983ea137a899c07d226514b631384ab0a59451e1e991458dda1bfa8a1c68d00fa11f426750838b7e420a8a0c0ed004944fe2a68560a21b4434230513d82c6181c89dc6cb202944e6310845f0f761efc429883b0eea20e410991378b0a1bfa89ad0030f791ea63bc883b0f5243c2899d10502661f4441d8752a2631f743a750c78c16431a808c607202144be128837aa25b05ac808512b8096060a894c355040d449e3cd8739800e1ff439c51258c0207a43bfc6210efd420e36d9082a247063c0dc45718aa6185c2b850058c424012890c1fd09de17da802c6eb0b0a40141dc511f87ca447621d90eea23701e40de51198a9a05642b1476b9002212c3b58208a22f42ac0ee511583b607740d183fe9e3b188478e50fd8b42077266fc72b21f91fbe40487ee8eb31f1c3ac43d787c60f5c4de4ccd9a36333414d8cde8fbb214c3ee51138e2640f24dfc07900fa26fa0dfc03d01e506d60df857b036944463d287baa21f175c2e58206a21b06e4885d0650f7d44262bd85790729441e2a685ab02d61b2c3038562a0bb154c82e4ff18aa63fc2882c68d0b6a01f4253853d0999440e3e28460a067187484490331e6143be30e90eea203123c2b64497892e01427d9c5530c2e1b6c7d950938b5a424a841c5530c2e420a87fc19f0c4e08bc11281e303be04240b99076a1fb2b7c58e8b3121f70f9487cc61d211243de403880921eb1f0c23050f387ca117a878c27d072943be81a9088a1db064c1c982a1037943ae30c8728a1d3059410350e7831e439621d90638c42418a871c5532105438637d83b7876e21227fcc435031e116c7fc9022a0b71884080905b08b9437e79890bb21bb40943de50db8c1a058c83d904d037143062dc90c0a1b316e4306854d02ca1b0c2b190d7a14a1bea857c54d02ca42ba86ad0d306fa1b5436e8658a1a705fc0bb8024a1a3189c0d581f90459433e36287b2a19b07b483d50cb8b42167c1dc50c98c2e1ca2863c0d70409431627585f6a18705d401250018b623c7c3659000a18306e47f486faa17f05ac30386cb20210ede4258836876b0ed42d183b6a17b1dc4404884ea1771c2485cc6c50e3d41f683e86f6a16f068c85ac5bf03bd42ce2f085e3084d42c62a690af8d86158a815c627205542b6219845aa157056410350a981ae)) (q (ReplayFast.packedGroup 6 0x4b561668658a5a716ac361860524494b460c990c08f431fbc3d050e1a1c242ea967c1ed0c1a082241dc5b110754b3621c8199259720cc22d52c98c0220447a89250a58f027c1fb81a31ebd4a7e94f84d4a58b058c5e552c38f3a1cfc35152a582c64a92960c445065e42ca823c199208d3d767ae9106a57f0fa495ec0790369407e801901e831318642894185831200340c252bb8a8a035c41d52b982ca2f2a95bc6c30df54ad6361871e83d707ac39c502d8016028a809c18f03d216b40b286072026158c3f387f1023e1dcc8168210a567058c1f08bca800f035c06784830f9e001a958c04701e54abe0618024a55b11248f652a982ca4aa2955cf1f10023d6c85747758eea1ffa954c3d521414a9e7a88764a54b0f1c0dc511b87d2446a951c0bd05a94a860309188a53f010c251529d88f217da94dc66f0dbd4a660838210a52f01f409952958abe4a4e23d8514a52317ec31650478886411a947c69901920b52817c5910b1e1114817528d83e64a2e2208214a51307e4889512b865e444c1be837b02a644aa943c04704f14a160f9844122d918ae03c862aa50707dc0898224a50307a4109527f896e16928e2c6031e9a47142af527d8abe429437b527b8e121d0292cc3c124b149e62c286f6a4ef1b340b58dd8a4eb1da408f87dd24e748c4108527182020852937c6490dc1126e336849a8f6f103c3db8850a4db4944935cf510c5d49a682a862ea4cf1abc370526583420292931c1031b15498605c80f2a4bf0f2437d525d8ff61bea92dc59f09b9496603881e2a4af068c0f15255895614aa8dcd003204a46e2929c5d30a15450e3fd87d1228549460f48206a49f138c3a0524d80921272925c5a303bd49262f98518a48f0124922c66d0941148e2538522a38317ec2d3854108fa47028e3d1c70ac5490e37a8e0ea4831a348a3523f820a149290bd2170e513e463fc8f90a0fb01f4346907ca47b12fc2618cfea47740ec31652398132076a91bc09903c548d619e86b6a46716342d081e09c5719c42514df59c5637d414d8de4900b168c0f147e18fc22012918c5830a4948be21f81f3233948b623d86b920ad48ae0c983d5212548a628992278be21ca2912d0d70ac5488e25a8f6ea44302e407b521f9eb6158a809d0130ac548763e884c8a437040409752198d72157a8f0c5b70d7215d423d84cf23c2132290bc5f10a35485602180a2a42703fc11652118fb21dba907c05d01454836051920b802a06023bdc7e10ef548268b085f6a2331ae488c520787c206e4902c5850df5480e021803d0a2d48062898049094147fe2ea8508a3fb011407951fb89da19628fcd1070d96435a8fbc6ef06661ada8fac0bf01ed47ce35c905ea3e319648f7c4f10a5547b60fc832f21a2109c21187171fa947ae0fc822ca3d3006c0c051e7807a14528f2c6490dbd46d60d391b4a3c7476c7f48f26a3c3160c37a81bca2cf1ae48b3514587aa45128efc4ab0a6547762778514a3b7064c1ea81bca3b3129c29247f58fea205a8ebc0430939475623d855ea3a713b42fb4f89835a3e228e8c18f03d208428e7c11f0ffe18ba8e6c5fb0d863c7c8e5cf5d0abd4726300862f03d21ffc08f8210a38f3d6c400862ea38b1f643f651c38f4a3caa8d3c5fb0d96469a8e0d13f1eb646fe400862ca37b069401251bb844a07e422751b9a21e1c7a8dbc84d0e3d46d61988156a36719b424f51b1819a03fc0a551afa14a157a374c4eb0a551b8e37486410dc542862d686c30c0a158c80a8f5b0b0a428225dc6ed0b5a153436186051e4e20d441b85871eb612ec2af51ad89c614928d5c5d50a4946a63318260a34f18b47ae8562a34b06940ab51a3885e08b28d0cf9d070141b63058165212611f483647f78e721fda25ec4bd0b0d44de83287fb0b7244dc849519f8c1a40fa8cdc5b902ca42bc809d013036d450e8a186f6a26744cc0de5183809e19c413c5133a0ca44ca8a1c581098d44ce4018632a25b047c3ff86328a47138c29150eda006209a844c601233541ee19783b4a0eb13ac299506da02644fa834c4ef0049411625584d4a0870564830462b87a218aa80bc03f008615ba7dfc0630b493e8e0ac85729f3f012c2b94f89834e00927c3c3d121d93d962df906c9eb3199c7c347e388e21f8a7a9c53d22653d2e303912c9797187483448338c3a20ca429c6072085212e30e9044908b189c7b248438a9a3d6241dc61d1ea520e62e29182905716a48a148298bf6405a413c60d20f5207623284529027187483a48118c3a4222055c6270155203e32e8fbe901b0f945e54809803a3e8a3ccc24f0f311ff612a8f9e849309247c447c78b7e3d2a10ac621042918ce30e8632865b093c1964329849e0ca2193c24f064d0cae127832a864b093c19242c9849a0b22241c471090512162388484890f11c4243425f8492097a132c24904c9149630f85248ac715342b1455f8a9a157a318c61d0c6108463108210842f188410b45238c3e148a293c61f0a4d098e124826284bb092412e47b78f8e1eda3d1c7c70f451f5640487d48eaf20243ab477190121dc23fac8450fe91f2e42287ca8f0721143c147d990521f623c9c8290f251d5641487548f1b20a43c647fb907620e2355c84b0d551cf6425873c8faf212c3eb479f90961e7a3c8c84b0f211d06429874080b7214c02d47b190a6) (ReplayFast.packedGroup 6 0x11949dd4bef97de0aa41518c4e97df2fd41528beea7d300fc05253bb8e364eea9f3c06105214f56146806117e94ec6030828c98c32a642218aec98874ec42208af0952b04140808a9497ef0c445fb4c1f9886307c1828c6098870bec17c8c2c9883189c20a8450987f0c4c9f24bf797ee0c4c9f04bf7a7aa2fdc16d8c31188631043498c3ea7cb4f8461d53e38b5e2ea29f0c6230c4e091261fd3a70a0230fa9efc7290e614f6e2f485e70b36167431384270776114a9eac5e70bb64f549ed53dd8522006432c53db8e524eea9ead3d50bd2179c1b682e908554f6601293d785160eea9eac26727aa4f2463b53d595e22bfc313843515314f4e22883b8a7a318fc16c53cf88822b429e6c6250c4e04fc08e53c98c4e11429e3c627087610cc56153c580aa0a0a9dbc4c50d1d305e21d8a98981b4f0c2294bff824604725fec6770d1d2fde5fe93b705b60d242cc859b0b3a189c2c593c9278e1e2439f93c505d6305c603866917ee2ffc60c869308ca114c1d4839f06f20dec60b85e50bb61a8c608851909fa3d8c6064bf785d64f345fb830318314f363128627062604729e2d3c90c4a189c9e58c0918be323417e93c518514f2e23293b38c4e4ecc22953c98bd2179c21793cb084e0cbc9e493cd08762bb41848b7ca79b4f243138abaa793189c221843727922a629e5d3cb279a2bc421d8309172d4f369e5862715854f2e2208627153210cc9e4c30915a14f1e16d825f0cc619a464a53c5827604729e1c3f104854f061f881e2a7674ecc2284bfda76e2ff49e0846d18614f06311862718624efe0a38244a77b0fb41de53bb8c461cc29dcc1e90c0208129dbc2ef18094ed60f08242a76717a42f393b2a523169c94853b3865e10aa9d8c62715314ebe57d8af70a6e2bd29d6c6250c4e030c0338120871f0d5c731438d871e16141c653ab86f615ac1bc53a9805a09829d3c66927424e967c586a2a74719dc331932b274300cc130539f8f9e1d229acc5c3047a4082896c1030a7e44b410a4e4d894e14ec2924dcf8d620d0a6e3cdc71b9e394c1a88ebc9b9700f409b93589b8f371c6e583571c99371e1a5834d1b8d4e76258852aa737185427593998926144a904c61924114e5e2b18f55218d4e562d7853b0c594e4e0a980c100494e462d786329f6319747d8538f8aee160c316903b04251bf6376868d0df94e362df809302f60772721c601206a18ba14ed38d1caa390c14e8ccaa71b4e3414b82a319b94e3667982991d014e2e0818f52a713185c30c84a2a653003c00e80f29fa715049944e799fa603d2675ccbf1bee0a646f34cd399d60a9c14d8cd299d739e414c8cea9cef3a7c75f82f31ced4e1e72d82dd1acd4e161c08155068d4dbe9c2936f1aa20b7c6a0536f85c24dba9c2cd6b1cbe0b74756538385c23be29c0c00b0036060a9bfc009002a060a9bec5f726f7086406081169acb3bb475282e11ac94de60e480a0a6ef1d64405537581ae04d29b9c66f04e54dc612d83638d960d8a9b7c2e31c914db60238270a6d748ec10851bf8ec2400c10147a3a00646fa1b1d10702d61fc43d18362a6d34a9c86643c5878a09f46f65367817e4cbc07950bf8b5642fa9b2c045030d083630580db0415080e10185cd04194d8e0ac9330a6c317f4316535f8bfa40c29aec115022600929adc04926b302e407a53578d724172833c5b30a8e01ec319906723b51fd63fa868ea6ab012c027856ea29f453c31653538c8a003c32b81810dc2417a9a5c6b91ffd4c863a492d18f721a3a7f8c48926410e4e3fd90652695093e2de905d1fe21ae40ac92d08497092c12783928a17142c40053518b7a409a9a7c25704aa108c45b534d8b7206e29a5c5b91e4e459c0dc53498b76183c9a186b11e324d12968c6ed25a14d1e2dd860f2683415c9a0905ea68b1b84336856ea687417c82b8155268301340c0533f8bc2178c214533da2c2499a99dc00901e94ce67f68292a66f3ccc99b822d108a17cc2598532a66f16840d48533266b13cc01253338a6214bc2d085f304594cc62de8ff0a65f0114024856e82134c7408484dfa63a08ac11481a909bd4cb605c811aa6571a3c3dc8788a65311f42fd8f4d0fae46fa993c5f10a254c960fc82289fff3c9c7ff8764821f12cc0878532a64719b426d5321813a136298fce031b7e0d446f0531d83ea0694113531b8d9a20a28e3c5fb238d46960fa91a4a633111c114400781a6001a98bc68f262b0204989c74710354c460c98bcaa61f02f48fcc03d01e9149e29b84e30a4d430635c90c08f5716ac8fc443f887e1eac917530d8d6a0d0a8dec1a923794c2e03d81b4a61316ac2da89eea60f1bb452853058b8213723f9c61f0fe5401e3619006a1af16e403d91daa00f435c2af443f833210fa3d5d0070f551e86362917c887f10fc79543618ac61e841b053038d3a1c82980c6ed171d438636290e0a5ff1b143618b5ea5fb192437252fb80964be63378278a5ef110c21e8ac2a5e716c4979504b831e412c8b652f5809a128a979c5ab0b7227ea978c6030ac54bbe2fd85628a171f5c28552d7a5ae3882976c19303714bae365860324494ba623e913ea5cf1b2c4ad52e58dda2e22971c6fb1ffe18b2970c6ed13b14b7e3768b8ca5bb16e43fd90650dfe16140dc52db884e3dac21152d980160b528e2c47d23894b5e70183531bc1))) (q (q (ReplayFast.packedGroup 6 0x1692072c0e501d600928c9c5bf02ea464a8d7c5ab235d500e19a9401833a055a9ffc5890b2e077a925c58f24954ff612b825307753ca60d18f2903c543f62c690fca7f712bc03753cb886a4f2a9fcc05d007a02929e0c5c503ba077c04f83fe910b1534301873c810f22144438024810b05f49fa4001810a000404346f983464f022bcc6f90af21c028d7d1af0e0149ee0f9927aa7ef068c04c83f703c54fd61fd9238a7e70e041bc86b1068d4fc60d0808f03b94fae304847d200d4bae2dc816725d54f9611582290b224f762f18638a7b7163431c53d58c7216342c885330be60892974c60325d14f2e2188abaa74f094c9ee537985c64e9a37ec3d30df942a630590a8a54b064c952511b8b72446a8f1c5b923c548a630c9228a34f16c48d3505b8876416a928c03f26f10e3e1ad838ea39b169c8e651458b7245128edc5b923b51aae30092508aa3154435544e988e613a29e3c3b310391036336840c989b0adc62653098b724c229e1c0c305a140be1f6902ea513112c94453bd833e4ef262cc5bb18b14bee1bb92faa20316f4880509d8c1a427299ac5ab0ecd1df63be821498bf14c429784b3266909ae197826b04d2317a9dec23120e53ef62a98fbca76b047c3108709204607cc2bf8740a767068c04f87c6a70f018c26884b69887310c1c047678fd2175c3b352f783f2189c38986190bed4a860fc82249fcb08bc0cf81e3206e41da7e9c5a724d93ca62c783ba9c8b16ec3079056999b11d423c86110a25325664a8ccd05420a9c7224e9988ea195432185bf0ade415c0be86e09cdb1c642fb4c97857609d264acd1b1d320a647364c8da70e3aa220dc41b0bed322e2e2847508ee3ca2644c7130bed31ce23a84790311142e2fe853709c6142c9484c7188ea11dc04d85c509ad31be30c851a98d709e4184827698d323f4479847d121531961f3934c98bf0ed414282871f723d9c2134c5d84ce0dea085c10b09e614ca62cc60f0add2a8606a80d7153d10362b584a0881710342eb840a90a700240c047238b5a214a38ec71d0b961c8a4a8c6250c4e2544550810512752546083810112a1310e1bc86b10dbd308e4ba8bb50a862eaa60fc65105a92fde574868d16e12fbe57c86c315f91e1661185e90bce2fdc21784290f0a301c62c83ed277a307c3128627279a047418a8c4318ba209431e827517dd31663138c5925ee11045b74c5d8c4a189c004800b0241308e6118bf7279618943138c29023a050461d4c2397ee322c9e58bf798462fda62cc62725ee2aea62bc44115452fde61b93e1101e2fdc602c31915fd2fde3c2880f163a30142f485e7052a0c740a3814918023104213836506d62fda620c2d105a6002c6184c058c46189c61b846308a2114c6208c0527864f6a602cc3708c61e144078b1d1f324f840a38c0198023012407c80f186d30ce12b82550855203e40781471865314e62e82df1901314634d8658989f444c3984c4d828a4a82623c0610141311632382d4987f17a42f3862717da109a619c45527c130c631f8274985b02f41684c2b808e09d2613c45527c9203e61b880f08aa4f840a08c26981b050408e4bed873e114a195c6a90655203e22a86230e62203c61b8455181a17a42f386230c4e176c12183f117da109c1b4872897db2fb463b4c0d8c46189c6064c1980260b52609c1f322d930462da8fd2901f203c61b4bf78c461674313858b27692fae0208274901f2fdc22a87850bd2179c5f593e10292203c9e4842b27b63e6418c8bef15be300662582e319012fc6197845297df2fbc5f88c4697d718942cc858b1802304460c8c130a424f840a4831917d6137415484c516052fc65f882a718dd2fde22a93eb18ed2fd6074802497db189c97b93c716f9203e62093b28f0b2fd416d834918462fb461593b3101e31cc17482eb188e31c460086690d2600cc3c28264901f308c61593b305d230c46118c2b276630b42ce859b17da31041dd82550c4e1144165840707062fd45fb82db06920de46228c5318a230cc325828b17de313c01f880f004a207c0a68797064930ce14a829100c22fba618cc2d0b3a166c5f68c2318564ecc62083bb04aa189c22882cb080e0e0c5fb829505b60d2412c82a506f20bac5f78061007e0a443258025192a304c632814d0cd200cc1928fe504c930ae6168bed18462fdc9dd8c2b180e31ac62682a5191130b65f68c2317ee189c2298c2b052a31a46258297054a0a8c9ea8c569857308c2f485e705d210a46038c3e97db308c3128627062604745f68c2d18564fac6464c2b97da325c5fb862708a64ecc1cf82e918b20a6c6294bed8c4e1894189811d17ee0a542f385990b36188c2ed8c5f04aa0ba49f08c2b08a611441cf83f1059a1cc434187290db21b4c32c8019002202846198c3105322fb2615d3e10c4e18946154c5f8bd2179c9d98429180e317c17e8c28980f189c9e393cf180d30ae08e8c1b060a30ea611c46d186d30766118c1d054a30aa9dec59b0b3a4ef29f6c0670519301e9e38b9697eb2fd431386250626047418893e118352fd65fa93ed180e322e62f82fd1919301e16d83490b32166c2ce858b05d20bac6268c8b180e19a401982650f12321c646873f0a024fbe34986a2a7db2fd418893eb8c4e4fac56893c7086e4eec55d53eb8c4a10ec0838bbea77717a42f3903c97eb) (ReplayFast.packedGroup 6 0x4fdaa76c5c30c714e662498e44a43b48744014f7b9ef652a2933c6e30be217849cc9266a9d7183410354e98bfe18ba971c5b125c5539e3658578a9c710eca0b5103a2062102a59c1672141505e36283db08b61efc3fd9205282e173483152058af64812836d06d20c53f8e2b78fe320bd494e34e80d924a64c0a4cdc455133652c67c18730a94310ec22e54978876085293ad0bd0411454e08184e324ea0822836c7bf206715eca594f4b887640ca719d13508c138be0f4905a9c5310d422e4dc38d863882521c1e9133b10ec109499b933a2d8c371899b133a290c544908b07b61b145c48e29030a27fc0b18dc29c532f3c70983f7161a1a347194a4397ce26764cd86e3148606142d5899d0d86370c714876729c538a68a98a44933b16ac546899d16a6273c1f3818f20d92d862d58a51296229ca521c5ab13361b8ca6f86c3148607a43b3908b20220564a7085c309f22d5459d847d034638a48eb81dc94871b8ca6f899b148a1b0c1ed94a11c26294453983f7287628aa4e6c5ab0d963d2a4cdce2f1486266c51f89cd13fb07a41f390e6933738bc52189fd030a1b8c3628dc31336058c4ff499b87b618244cd843b292d27f64fe8b61150e53960c7816303d2182ca64d04f18c9290e717818514861b0c3718dc329922914a71c16513a153262d5876722a744ec4cf4a438c0611544ce8a43139e05940f483e7031e31946de875f0ec2101408f90030422431c10280ff12b6033404e814a933b16ac89d86cb1e962672717ce2f16c6454c37186c51c41454e5f38e2fa9be38bc8a98a4521162cea8a9c1a30d8616ac2e28a4503d2404482d815922a62572717d4df0dc638baa50c3db299138be3618e2f08760f6c36186030b565284a52d4a50b0a13f480354e188aa1cc2a6fd4df0d962da2a6fcb690b562a347a5c1e91e95271e1e783db07ce271aa6ec3ff214d46b629b91aca9b716c41e792cca9b30f245be54d7969a53561ef8afea5ff11f497f54d396e20f4c579450d89c61432a3ec3fb28f94bfe2d586030abd2f8e04f902696cb2f8c97f8b64a31f1bc48c754d197ca420c5b353238b8a027c1fd82672466310c9918380a4bb0f0492e54cfa02e0782a66c6c32875532e0d183f703c12ce60d18b38a99310e40cc94a0a98f43f429554c58346027c1fb8f60a9870fdc91c53038c124c0a5f1c34925fe1b2c5f154c18db21b4c32c527d8b5649f27fdcffb042952fe7bd86faa97b10d481f90dda1ba116aa5dc69909ed3d3629c8f4ca9733d9c2fb54b7879e0664a0754b5865e3172a59c7fb2409143629c852483df07bc28647938f261f02a58c6ed27d50e6e1cd85a49fb716ec7ed54af8b8212ac26b54ad87ce063ca0754ab84ce100aa46cfc709a94bae34e92eb08c13f1e23b8fc6a53f1b14a46522d87c20f5459b4fe98b764cbca35474b8956170494f94108e8b1d2c3a24f818ff61f44380922d098d1cd63808fe91fdd07c67c0813083df11ec35c8e4480b301640f781f102db1cd43ad816ca9531bb41e786fa910b138c44254338c1250caa53c43917195296975845a97e310ac5f88428a94712d434154a18c12505aa4fc6d70e51527637685b90f761efc3d287fb20ca0e44793835503711b8632286570dc1526e21d8441172952667c783bea4df18f49375497831e505aa4ac3e71ff1524e7278ebb06a237323dbc7b7207d524632186550dc1523e2f785a481d7192c32a86f301d539b632a865108f239b2a46c6c316c53b667718d5d0a0a3b62912c5ab2449522e00480f6a9130aeca2a548780ba045aa42c3bd076a1bbc1a24d1180fa3442715c04f1c55520e1b89481809609daa3fc4b3004951f61338380a70b4e141bd547b8172045aa3cc63f0c821c62a3bc155068951d637883baa8e74bec7ce8e44a8e31ab4370946f8c7a1bcaa36c28d051e01ac7f6546b8b763f6c8d98c58a8d30a4403583b8a8cf3e242d2546581920b627dec4af1f79518e2d590b0937b0fa44de54618b1e16441dc54398b22163c1dd93fd2871517e3578718a8bb18fc32786e0a8b7040c292545980ba0282a2bc63f0c9e1b7aa2ac66f05de30aaa29cee31cae0a9c67a544785d6511a1d5c3ad075616922c5c58b0bed5146358942ca4f7188493d544fa7fa41daa26c4af09b94bc635c92f0a8971b14a1854498a6e4d82a23c0bd01ed51161658428a88719bc13b544188822e82a1fc3d50dda1fec8358f2707221ae418f837ca87b18942558fbca8771a34301847d235d50e61428024a86f16c42fe86cb239550d67a7903ea8671c24981451d8b1e1472a18c5b10c5e200c3fd9065240d497e376925ea85f018405251cb8a8211f48e5862ca85b19bc370542b8d3a1c7289dc3e1227550a693386e1067a109aa13c54526c150961288378a0031bb41e49000a8471b2c2b1542185861042a0fd01703b950761db857893970f6c1f389caa83710e421a8b6ea7974f2c561541983e6416aa0bc45b20c61ef42eb902521714bae86e871ca2774bac2c2913aa82b437422e54138012002c08b54118b82409aa07c10108763fec10b540d8ef61492888c45f22220e42a05c31f06fd494e2e59252a277180c89d4f398de212c47b74c13886a063c6098f391fdd50262dc83e70dfd501e3768b7c96972d2c36286c3168d2d2e5a586cb178550167768ead08123b0a075c4770aaa)) (q (ReplayFast.packedGroup 6 0x185c36d8f3f14e62d8438089dc9487063c52146218dda18847fe410b8216542288bc60103d2026c88b4c0582b2076a085c10b180a503a878c7090c0a2122858c3c10dfd30169ac87308c4320d41e98620821701640858bb89157451c41a86218f4a43c2085c731281e1824a5880590216501c5e286c30c422ebc23e927d0d1a3012310c5ab0d86501c2e18609013629a445588371eb642c40ac862127ea535e8838b4c9157026c37d83c1214e168498246218b561b0c2a694070c422bfc5be917f07a6066441a9515200d042e398940f0b8618e42ef94b100b2068c9fb9519021622ac5d78bc529ae50ec57f48ab8c12026c0ee8159178a16ac85887eb109a50ac9f5410ba7ee068c304820f0df21d741f880710126022404d815902e62ebc2da8bc5216211f43f68f752a362efc085951d0d1a22ac4548024aa3b16d493e85810995546e253853509915466a5880590d862f12085c10b273a167c14883bb077a545e1978450a81f0164a0789ecaa2b11ec2c384a509ad544e8c98024a1e3066422190f0aa2342dca87c1590d5554365a08ae11ffa2cdaa85c6c524bd1ea60cc84430f523c72a07d40f2a1301645e45507808a060aa7fc60b03d21d84801820529df036c9f554eb900e52f68269122a89f1834a2754a5a6620dd482e546389de13ac0905163a2c61cf2a07d40f00b2518c7c194a507d23012a52c18f213a2f12a31c05922e22f1aa27c69d1e4a42f4390540f80b229a2a01c6b90ae54a9e95392cea5a74b4c41f53eb86262c729dac3df29fd4c261f881a303b6492ca2752d3a0aa540a95bc4950a2949ee361917ca483122428a406580d201928b2c6d523ed1dfe2ff877ea2c7138428c506d8b564ada50ec3e5079e2872806c5b527d53ff62da92409337117489a82089087035c23e884290eb07eca01405980b221d41e7899b171d383e04a817903b5266e43a83e707ca538402c8a8d03d22c4c50185c327ee416c4c4487580b221d44cd8ffd171d266e43a81e929c201644cd900d0b8645bc1f8875d02b22f9c303902117b610ec22f87bd2006382c70785010409403643a81e929c2016421d8a030b72412c0b28f8317cd3c9630580db0411382602380bd05da30c416a4b61886a390a43ac059151907c60f8821490e31814361903e907341b422d40df81be3e4c35147998f3206560a781948e0310ec892449b8dba10e62498574816b1b5435b4059a9c202d42e1805908721c0424d8a5a8e0310e405a899b0e0245bc544449b8d86181481f94bd108e213c1e0811f0fde408c8b294628873016405a85c3133607a4845849b0b561b0c80881590eba2dbc30684388937016405a899b09361c067c195068937170c8b7875d02b253ac5cf90030f7a38a221cc435207e52f4423884f0782047c3b894ee80b302d42e181af13360d24380883900b2294481086c30c0a170c37c875d02b2518c7ad883708724b1c04d8a2b12720f94902940e88731d740bc8a7b0ab6126c539849d07ca11f45158e2727ee150c49c40598d8618142d5854d0c421bb41e78439033252a480392d3106a11c401c811f0f4a161c79282170496016241cc0b50b8640844cd80b50b861c042d586c303d240440ac875d211618145c2883912ce035c104876d0ee61fac428855f0e3a13f470c48398eba4fd457683e5287620e45c0475d87e24032380cf8315123e0c05a85c3133607a48458b890df20fc40d1832f03be0564a7587690eda047c3fd90050e0238bc4c24701a7ee026c5868bcf07ca458a23fc2cb085506563ae879a82db14144cb40b593360d245b091950c223e0c38080b507ce063c7fc8b9f213a296a05ad30910ea21c44ff89f513c2181436181f3086a40fc93d8847109e033408f93b50ee21fbc8118215016a0824a31855f032a065c23f816c8e033e0c38094a5031e0f9ca84909d1c1154260c783e7281e2612a52c9251c5e267a380cb61232a3e0c98494a50e01541e5c4908b151152960c783e7294a1b0c84e8a730e6a0c64515473587ce01fc3468734a94b063c1f390e515111c064cd8b610c2218e42c891951f064c244ff89f5133e422c4ec832f1c321c048d7c3e5063226ea380c1e90d861814380868d097e26ec2af900707de1f9c08f90048e031b0c30291af0e0211ec41b90030412033428b52eb8cd60992709c0d504112d865b089f707ce063c7c18bd7213a29ea5b0cf83294a0f9c0c789fd15121b0c5b08e09a81e24e25b0c31325d628e224dca890d8629cc5b0847d287628ac1f78e1309363822872c1e921c952964cf81e913fe52941f289bb0632416c49254a5933e07a436185ab0c1210ec70c94a520c554160338116a52b4cbc07a40518922405c997935500a1439e0f490e68a4714d4291521189c64844284499ba52a266c5b455038b6253a2a75c1e929d554060ac94ad8c0a518a4cdc4550e624a54a80895d13362d6430886390b8652b44e8550188aa1cc44cd929516b24d647c189d116c60f9c0c7909d14894a5622a92950e6153fe3468578a9fb122404d84d8a52b3e0ca718be7139a2a3293dc6050a9a40fc423884f24f61fbc2709294a9f7164c2fb54f981de145aa7bc4890b7a3f1c04584d6a9eb122426c54f38c0a40faa78c3e72095505638494150e3d4f6e30893db0dd153be0f48213040e45960c5916492af2b8c4ab89cb0b7e) (q (ReplayFast.packedGroup 6 0x20048018a6915fe07a4346835b0b023e0292cc70116993e062d885410bfa18b440187d10b7e3e0492c84cca5e31c045e391b125e249f418c8763013617141ff918103c54bc63b185c50b621c040d192f114be445e300862f1002400c88b52f18bfa1d8c04d85c5034607740ac85b10e0249a4317880120064bc29e9d50f20bd49f6380927d178d4ae683b833110ea4f4a93ed27d0e022ee43b1810b210612e495c8093093a1c042a08e2708fa2f1295cc701177216d43b1810b21061c042a085fd0c5a200c3fd92b91ffa2bfc9fa815923822f1295cc5b50bfa150431688030ff6200480187630216420c38092b9238205640ed83c107e2501c37f868d27ea2ba295ccb7707e2076c0ac92b925e353bc9dc48058b1e2012858c0710b0242c40ed52b982b2297c8e08a62a4fb1c045e3926903d216c4300862f0ffe047c78e91b10e021d8c04d85c50df22df290fc5b10c0218bc3ff811f16fa48bc5cb51b18e022eba895c19d02e6077257cc47b02b244fa1adc6ff0dee0d6c10347638e0227b4085872b0e022f1c93487630ec9158e0b285628ec7200c832876324d216e40c78701178a05940db807122551d8e93487010ec62f1c0c792b316991d8e57c870102161b6c82e8baf178e1c04934860106321d8a89ec18f227945b62208b6aa27b0f8489e512b82ca181c0c781e90ffe200408f9003042246c4102509f8882449257cc10b0e561c044f6831915f12f2e05f80fa95f349a43808af91772182c5e387010ec71d8c57f4af982161c04934921f0b722f2c8b68af915f62ed45e083e902ca529a57cc42f0b7249a4380810b0eca20047ad92b90782427c93e83e915ea2be4895816525e14ae60c792b917892f2e085870124d2487c2dc949b17962ed45d594a702b2058c7d98b48a94f53fc891549b8c2e1c4c93e86db0e512f2e085818f0e024b145e58159175e3ecc5a6521f8b72487ca538baf169a526c0ac81651f662f12a4dc18f03d22f2ca4d904aa94f16e40c783e102c64b148918bb5172a1d843059003219945b60c781e922da44943bc8afb178241941f49092a81f417c2ba85bd1f394c262fd81670d9650c2965d27d13660f7c4e4527d87c20fa457052698e0229a290fc3e915fd447e29b8bbea23b0b7c6fe509f901a26cc84cc3d515d137c6025818699770f3c1f389d8982719a412f4c059022202c3e2845c881b013420649dd87b60f9c4c7470186321c024dac6191e7d20ce1f3899e8e6b056482847018e02042c395873516211c064da873510221ffc08f8f2f15da042c41987010e6a26d44ee881110023d6c60283db0c0216d46098c730c322b9c84188751e7e2c3435c855f0ac611ec0ac851309de4c22609c701021620cc39a89b513ba30141ed83c10c0216d45738b0721060cbc58691c12132472a602c9b510221ffc08f8f2f0e6a2bb408588330e021cd44da89dd102207a42da8c050c32304c7a58ae69827068c40187fb0ffe047c1f8832f1e7e401484f4c058e02068c08588330e6a26d425c8c0515ce0fc47024c05939a4b2458681590c2e16fc9c68b398ade46cc82f49dd82161cac39a8b11136a204440587c51c521cd457849b594561cd64da81e907ca20cc34685b50e6926d608588330e562a2c21d83e50d1a16d489c927d08bd26be93487c2933b012c138470182161cac3804735887644e2380c70113761c04500911f0e691c0639a8701162220cc39a83e7031e07a42da807f037a1d7c08f899c8e6b267c419810b145601fc6098a5b151616d40c787350d721d8c2fc8f3e92af0f6c1f283e7135d20ce085872b136a255c419831913ba2a2c59c8b67139a2f925b0c7bd08c12ce60f48b3916c2529c1ff90a70316418a5b0c10b2202185c8558277013617140d190a7162210ec2a98cbb074645e421d81e917be041c3be49dd8b8a026c10786f9294e114c70a487582e621d2419c957136a301488e8833148a2d845284833a23a171404d81a303ba056441985b113ba291454488010bf61b2c90f48338346429c1e0843b08be16c43df87c310661fec82a85850df618bc35c85fd259532ee61d8df11975447604d85c50df2536c5284c05a23a026c60250ab8b8a05ec0284df19bc63f5c14c8df092af255c5e84ae3a156417a4abd4b1136a503c04c810b0246255c53995152a122b8c88e5515936a503c04c83f11c0a0f945824957a10629cc88e83db07ca255a571c3e515c5503ea0794b194e620443ff811f1e5e2e02a07d4b1281e29cc5aa9509939a2f3aa07c9b5034616fca0781dca96326d41f881db281f05649648a72a59b1ef4801910e980b0f0460292c8a597417453d4b3987820f3c1ed8b39214d49f63e185cd24d126d6085872b1369451e36d8fda94df1ae47ed49b5936a28044da83e7031e10ec5379062a1931b4491a4a6f83d22a2a4dac9b514de10ec86491af08bd43263dd87c3228e432482a80ff020e20447a48998a28f16c43e190550c5e17f44fb50c9823e08540f4899e96c30f6c2d892cc94df16c40c783e708764b2a4f8c25704aa108a4eec8111e3e2a224e5c6db219126d64ee89b5139627c453783e703d2059421d904a939727d478f880320ca063c1f3909314e526d64da8bd114e6272c4fa818f258a2d524dac9dd063226d24eec5b10b7227c24dacbcf136a27745e849b587ca0f9c4da49dd8216) (ReplayFast.packedGroup 6 0xf440de51ab8e2e52e210bc7dd023e040c10b82150b0646aaa5cc62509d653ec374526d8b6249b2916d22d13920f244e954b187b60f9c4e8521d87f64872a53c591077d526e1338378a8c710ec87954378bfa473e8e781d0a84b13bc06554238a32145c276946505e20c347d453d38e521b4c32c86d90e514a762aa929ca5374a6c1bc53b997325314578537192de4d8e29f8ba6a5e3151c29d8972a5730234a65528b8aae1b9293ec33b280115462a887f6a4e7095ca124f61811e3d82936c5fb284549ae28b85190ad6489a934cf4f0e4149761ed90f6a4b31d6c3e6521f8bf6157a90ec09f1ec1475603881e0a36313ac2974b478aa61894275939d168d431631290c4a30314fc08187dd023e175c2e99272a26712542b75117a6c62f4a860d04716dd42c62a3807b226542960ac90c0a103167c037507f8d1e120c3e5881683a307cc0e8505980fa13327b8c4eb24a93cde03d81329b8f18949ce8a64900b14fc2fe862d0ffe047c3ee880497ab475428b4b47a73652e25a2c4eb273a189425591ef14ca122c79e4a658cb23d9c840480589c61c06081927286b7260429f8bd483a30404945410b82161c043b1835b26b218645a38089168a01c404c880511ca238c5a48afb0d1a0f7c0e88dc70382073c5328f371eca13bc8004dc7a6b22bec1ef868d14ca371c79bcbc10d96441c85285789b8f4d6457d868d0c3216fc830856f0d7211ec7b884a7177613ac80041d181324d6457d83df0d1a238c472807101de039c09b8a65163a41dc12d8363178216fc0ba90610ade1ae423d850f1ee2129425381d090ff180493648059e6e20143b18b45168e12e4085835b0126186480085170be212843368728900b1d8c5a2809901122d1c2da810b06b61864380880507fe21fc6e381c120b1371e380876306b6042c30c8b470b6a02245a2880501320ffc43f85bf0126077c830856f033a510c6e78475200213ac2778dc690ff41fc0ac81c110fd41fe049809901de09c409b80e70b7e077c830856f0b4206746e784750a1e14cc6e3d0771172237429d8dc6900b1d8c5a2809901122d1c2da810b06b61c040d1880502b2073c43f9059a00231cc27584ef1eca22e445488dd0d1a0f7c29d8eda90ff03340738f5d110221fc7b2480582161c043b1835b168e2d1404c85bf00e2186485b90610ade0f0435c88051e6e400630c8518900b11ec2da84eb100a3dc43468a1f15ee18047e9c53b243a4e527b8c5b50af23ddc265480589da13ac2f284750aa6129425388dd10092d161ad876326b21c045a28bc68eeb1dd43164b458632042c1ad8089168e16d430c870124d207a4300862f0ffe200c08f87dd0ff63cdc0a5851901fe138427582111c9a16145a284cf15ed3cde9348601168e16d47e948ab9a26399c14c8e94900b068c2df84930b4a1bbc79b4089968e16d43b1835b26b21c04044880501323dc45bc8afb0dda1a341e988aa9ee31d8c402808902160d6c5a387010126420c25c86191ee2145c2508a690db23cfc90f4f7198e602642da861901ce29a4300862f10061fec90f88751e7e41dc35c88a90dfa2312402c7010ec60d6c9ac8bc70112042c3b1835b21062d1c25c86190e02083c402814b0a2e146427584ef02423dc479f921f24d12016380808902161d8c1ad9407168e16d430c80cd24d2180490f8f5d0c5e3cfc0ac88030d7249740ed408982161d8c1ad93590e02083c402900111ca238c04441d18a662eea044c3f1034618640e8808901ce163c95c50018ec620140858b470b6a12e41ad900124d1074628c84790be613bc0e850018126420c30c8c732002146428b85f309de128432281d1811241dc0e891b4a00318047e9c62f1002400c0f49058900b49a43b183f103b605640858b470b6a0d6c30c93590e02083c40280cd178e3d76300926b277120160a5851928c60fc440281a300ce0ef4a8b8f28968f1d8c8d88b4706b64d643809269178e1c04a0387630b8a026c085835b0c3216c4300921f0c5e3cfc40186b90ff61bec1e09181214d383e1fd8e0e968f3d743b1835b26b21c040d191b1258e429c1e08b4706262c745348fd315f64dc45e04fd38ec617142d89116968f1d8c2e281a3013607740ac86f906b64d643808b49168e17ec7e98a3a81131be43ae8093011205cc0128f8189de039c28c4f5d8ec616fc085908306b63d748d8809b0912135c2d08ff129b93d76380876306b6042c30c81a3271a16fc4768baf013612248c984d70a2613bc7e34bb38b2e068483f4581896216921adc10b0e020d6c263c72b178d0d6e380835b098e16047ae8b7320022eca7aec581098e0d6c31492f10e0215042fe943716ee16c431687ff023e46145314581898e18a497884b924fa16c43808b430a8217f431688030ff60c64a8644c786b618a4978927d0ec61c0426385811766297c59bcf5d1e3d160638087630c5249f4978835b098e50dc5e244cf8d1a0f7c37f44c78b622d0c5a385410bfa470423e862d02b2200ca6187fb0fa22b8434684c72162133a1adc70117720d6c31492f10b621c042a085fd0c5a200440190030ff61604534810b0e021d8c2df85b1166e1ae492f8b7c966f185c9e945818e0218a493e835b0ffe047c59b918514750d6e3808bb90e021d8c31492f10216185c0d185bf27ee49f492c85b10bfa150431688030ff6))))) (q (q (q (ReplayFast.packedGroup 6 0x28caecc01301e9575e30381650409478629e91d8836f182c06b8f4c836347840ac81b5036e1bd40d855d58c2e17daae9c1f9033e08bc1135523847a548aae8c19f045e4a82ae7c4b908fa150c69c924d1c4d47162da86c32389025604a81e0ab9b108c21481fb1b9d572eaae8630ab93118409983c123a9571e217845c8fab1c242a686c30faa213ca79515383d2035c29c9152ab8b07447fb92cea47707442a2923aab87062c90283c103bd549e0f486011096117209ac0d5026949c621d92708eaf1d5c3e154f783e61dfa8eed5c30be6178c998924123ba054ca9380e729ee434aae1c5f30bc612340768514a42f186490b55c195e2110454c5519833e5462a40c66f2901545e12b82530769390633095169157570472082a11155570612c82a7115556fe30a84890a2556f6306870903da10c484387bb0f7a1ec4801841105c208227afc3fb013e3d7a8aed15d0c5d56ee197844520f6108c7cc837aab7340d43b255b7824a06daadac1591fb52b5e00b801d02352ab656b8aacab67095c12a842ca7d3068c1de81e303be470e03093e89eef3ddc88250e1833e0892557c7090d8a0f6c19086ed155e173485c90e1108e15ec8e14aaf8dda103c3d390330f692ab65568aaeab63031408d4ad78d8a1b2c56b55af8c9e0d1a556c6c3155956b60d08fbea5cf4b9c4c24bb3833a2eca973c6c325cd56ae06b95a980f6150c64f55a7828e04ec11247d38d86467c3e994acab4b07dc11255a381f2186405f5071801a0d1a769cdcd20e23b4aad0d5a1069e0d6472555a19c9e0d4c75d4f1982aa3c642228344ab3f023c04b9445804a3ee4a224c0d84423032acec1cf2b393f3e01693c51f9e0982acec03f057a04fca2c4fd79fae51b298cc2392631566e0cf8233254156661e987a8ab2f0b2c01253938b1e4e4aacac68d0a76453aac9c1ed2841563e38494209e6b1c2479a49af935e117284ac3cf2129474e8e98658aa3308cc2e1958f2a3156460368290ab1f4e4c113558d879e421a3dbc7090f6d562e0d0808f1ebd06e60c983d503713c862cb85891e413f4e2d784a71fa5562680b8b38ab0f183c80b946aaa5303a40788024a6c314dc9b095290ffd31462aa85570bd617b46284c3b8a42152261ccc3b18721692ac2ce15081237f27ebc3a51fad560e0d185c5231d560634a82c8aaff3e2c13251bba376114a6c6c3031b1955f65d5853d177555ee009800b0149398e7628dc51cc60d547254ec59d8a37241a98dd89d8b0d741a88ec4aaf3004c00580a08d671ab4359837eaaef1aa419455758cc6098aab9d35b1b96135a976c3cd25d9426e2db909aaae317147e38025011e135aab7c04d0a2955b602e932ca81b07d4112467f87da0cbc83d83b90cfe2092908c60b1fb639140ac847b2422080a9c7c107087608549c7940caad70684117810d0449477604d85c50c2a122499890ab09ae05d47e380e723b949960ef926503b51a9616f86a48e77053c2ae86a902de1cec367525982de4964243405780ae020aab4c36f1e31559e00a801b0235453e2d8914eaacb400c4008630a6d707a42d8860126d5558e2d891c8a11b08ec04d908c9ee708dc7b955618a8a0364aafd52b2abb4ddc098555ba0123f6a9cfc661098600049cf8482aab31bb459d55579ea2201a9c9c1e303be017401f9392aaab15642a98186a83f16fc0bd941e8f47182406b87a3259d52061bb9480aaa7014c014812501014ede32e8679276d554615e81d30141553e06182d8aa9b434c7ed554ba20e05ac3f887730405552602e80a32a8f002c08d44cd80fa150c67f41b18b6e160c0d884cca1c716fc87140518b7a0142167c4452a8a0cbc21183b506f20dec143828521a61b7436a82cf0cb15516222826aaa8704dc05c80a1004a521c0fa9400aa833b14731834b1da554fe1908ec0aa7b3b3c1c38ec2aa7716e41f386faaa7318348019025100e54d481f55378ed2211c403919f2a6b056453753458b7e18549a290609e9f3c7c7a7919eaa6714ac29784b3022d54c61b994428567018415980a6aa5f3fb493f552d8d2e0b4a380c7dd023e1c02a95c5fd0a8a18c2a94c61f0bfa493aa93c15303015496119819f2376546279bc5471e6d548e22a810a9c8710cc72155218a8a48ec823551f891a144a9eac11127aa08dc2ef85e30a6654762d08224aa370fd48535519833e08cc11542b1873e0ac2a8bc4c309050ac6158828caa2b0cfc1a080150c920a4a87fd0ff03ea3f92825c165209553fe9179469a076540a94dd29b06f95196300862ea8370ed432486ef28d10f0e1e184568ef714fc10b87ff0ef53fe61ec8ff8a797506c9e553d5846e4f5237ec5b50df94bbe2d392eea4fb07ec93e521f8b4e487a91ac6ef24694ba62d492e8a7f304dc9fc53f18b8a4fc27e1c69928c93f061d484151f823f0c16c439387aa0e4a135c25104d54e5e3039396a6cf154c9b3535380424d4a83ec5b520f9481e2dc92068977064c25d424f87aa093a8a1c5b522853d661268f588fc700bc3f1545b89da1a6aa1ac5ff286a53a28d5c4eb0e2630cc8d58f3d0e5219b46e3477b820614fca7f86330b9a17242bb82150ef6516aa86c0c32a0954260ac8828a723151c9c854ff8a7e18c410b87fe9093175c42487bc88734be421c8278a9f711e423a851aa9df1c0c38f54dd8ab2155c1a154db80f2) (ReplayFast.packedGroup 6 0x58caf1556989ba13642468fc6aa5f1b4cafa55278e562ccaa90c5f30a2512f60c986ed228a12f48ed54f18dde0cf41dc54dba1f254aa7a8c0d72a563d4410153c581fe572a9dbc17d0ae54b261fa9256a4db170c1199020a4b304048e452438e5e2c7291bc19f089e089a906c3e71c6547d61f695ba95ab10ec56a51478b3e14aa550c0d7238924ee550893aa23b4d5497c4fad9f5a54ba7fbc1e90d563fdc10950f99ea242a20f2c1e50859436e05c9532a1630314a43504d89e614ba825c6191e7937de35895689bb737dc1528dda9f931924378834507713f1601f920c9f5702e478b4e418bfa54823bac60103d21dd264cc3cd032645ac8269092968f08ec91b4b278132091258fc04d09392b560f485ad209526fe2d9882f8326536a40dc615168d07fe00f802303fe4a723f4c1e90fd1205606b89bf193118ae2a2862a8f9f059c93647478a024de2141c60b22a5088e0f4818f21b503de07b853b164d03de5918537163d030611180c1010754cc08e402ba23a37843e780f705b624dc70b8e050ce23e3464b9287052a0abc65c8e1b1bde19e402a8e19098a4edc40a881b1f561d1c14183871c060dac6df81b30056020a3e7c0f7223a0b6c6f08e1705723e323e6c0491f9247d239dc24d0166014c39946678aba199c0a7873b0d3a49620b8c5bf20ad03de6fe911d05b6378449b804702e20a5415c82bb055e381465c8e1b1bde00bc26180550cf20bd46c380b9027603dc27c8e410f921f3c7d58749278a0f540414171a23a378449b80471bfa199c34a824d05b609c4a2a83491c3638848588dbf15aa38141b28e0302e212e47e287c90f2e0b0c19541718d52053c70280390aba199c238846921f23f143e487cd0f2e1fe43ad882f065655dc34381710d9e56f457950f9897e3862858d4551c420b6c0238e1b04e20dc437a8e049f8b00e47e2500580aa19e415082829f0b017c0e380a09e5f028c71bc01301e50cae0a7832a99b702e466d4937926e34d2718d11d1c39325e0208c969c5313fc5c2c12b12f52b5637a8e20955f38dc9218e30926f38741708dfc925724ac362893687270b6c07c42c9859219a47c286a484d729ec044c08913ee43e456a81e911fa0e4c5eb85ab139a2d645578bd910221ffc401880b023e1fec3e28f2f170a068c1f892c902b238a45cd832f200a0de41be86b90df60f94583826b085e549a1c9c08913ee0e4c22a90f915aa2f347178982979b08f40854393811227dc87c8ad507262f6c8418b591e962f62044d0f915aa07a42dc949d29e22f3487c8ad5031e16e41f381af07262f6c22a8163228e2d645ec8243216202244c154f187262f6ca78815902c60594b0154f18b7243e456a81e9293b10eca78514782ca451a92ec193293943e653d8aaf17b2204440587c508ba43e45ac8aaf17b20e4c5ed95ef086658045c250f9955e2f64872d25d102143761ed8460a0b708bc81b956b1c1e0092557c3930e562f6a1c9ca7b0e36115455789f707ce38cc5eb83930e6138ce0b290a087270e4c7c14aaf8e362abc5ac83db0d8a57f486e8b9a955f1c6c22a87310e360e4c02c8ad50b86416c5c283cf1c662aba82dd02b22de1d745cd8bd702b21f4a1c9c39320b627da1c9c60d07262d6487c81632006409488790b88727581c5ec83e721ca2e140c9909d17ae16ec30783932c171efc84a560788aa581a872c45521ca581c5ec50e5a1ca2b5411b89832c16439456a81ab07ce18348018f5b204a42bc5eb9539173607e4225832f2c1a2c1c1f7846120120ee43df8b290dd61fec06a953b2a6a080ab06c3e700f211843df87fb20ca446c0da9535240938ce35c86c31c662f5a82dc71b08aa416c56a823322e22f62b05c7770f7a20044088bd92c1227dc119823d15aa260c0f49270ac130f9c23050f98ec220dc1ed86c521f248144fb816318c94026133832f07de109c1bd8703201157f65ed86c507b643e455780592bf943e61ed90f8ac0f2ee453d83e7177243dc3b256059f1a15cab01cb591f662f5ab00d289173557fe9448730abfb2e148158ad4a1df08dc81550dda33e21443e290ac955f1c6c87c805915aa0e0c86e8b07155e57f45cd8bd91fea40d6408842f2069437638d90f900b22b5486e8b9b1fea57fc21790ef17b143768cf843121b957fe3769173085e09f422c87bb0f7e1e943fd9205072957f65c286ed0e3643e402c8ad5155e2e6c8b9842f2bfa2f342da8f7aabfb170c38d90f900b22b540cf860d013e07740ac92251f062f5a557c6ed0e3643e402c8ad5033e467c218884d155e1fec5ac86fb1ebe16d45e650f9a1f208cc82d8ad4a1f343e45ec50bda17a201a719ce330e5e2ee2719ca7b1fb638cc56a82331f0538ce306815903d238cc10355fb82fa3f6a82dc71b21ca27dc0f4805929c208f482d8982a1cb063c1f390e514f5451e5eb815902c6451c5ac55f983260e4aafbc07b0a7a04ba94bd377252d550e02e803d2a8557d638791f6abe71804af8c0d52b9557be1e7843721dd57b60b2913e8ec7090c3b155eb8d86471a0f7c76f0ee61f6442887210e3a174c0f753039e4a175c981544b8c1a058ca2555e987ce390a2b1c6070ac557961f3920518c946de3f585d7236d0f660b183d92bca579e7198202abcb04acaf1c461221606d2af0c8410f8a577e1ec8460abbb05fc02855db807a)) (q (ReplayFast.packedGroup 6 0x23fc48a888f0a0631cc13545038c0207a42718537271d11be0c78239820e558a075c50311a611bc452801f003203ac815861b21a103ae42a88a50aaa03ac397886d118e2204a0383d521b103ae452855503f203ac2c8823910aa408400f80192c36220c08d93189107004400c80a3003e03d443688db1102217c80d88d690ab22942aa80eb031607e44418455112508e60c581f9110608e442a889390ee11d41f38897119e316472286ed2149215611c81f9110611d443688e9118e220437683d5213a238462c90a51c89186e11b811a81d722940fc88830aaa189c07585c10b76186c42a907311e1215611b823910be21b447488c711c2235c440807b0326466a30dc8a50c4e03ac2dd855508aa07e444188968aab2294313819f0a4611bc2e1917501d511be48a88a508de140c2aa88d28bf31bb40c985868aab11b42aa4573a0ae0ddc2b74555888e007c00c93250636046a011c4750022008c0c094910ae5148e28188d28a0f05948e3446f914a140c469862908de1cc430b929c88df11bc94e917088df18a439888f10c3617e447f84790aaa4bdc38d85b108de215448588fd111e138c29b94490ffe200440187dd0fae3d6c3fd9065220e230494488cf0dda0f3ca54922b0dfe1af443b85c518d223cc28485070a46036c7d8461b8b6218a431388ff1126242c47e94491002200c7ad90650c36223c88388c1251203ac467819f245621da44bc8f11216246c447920d10ed224e23c855525ee45c2445c7c52129221e19783ed2535220e31184790aaa184c644487b83d20852431c0711fa521860f4882690b3202c3ac812e90af10dc824483b82b24752402c16525d91da687688008e03063c0f492988c070f3421b95b88bb31804874456182b21ae485e4503991624542b0831b10d6223c281856111fe176443b86010b6214fc31688011eb6400c23a84790c061cb448d90af0f464b3c47a80cd0a35180e30085b10c5a200480181ed0c06186447e890b01ae575a301c601211216c431688011eb6246c85783111161176630085b10a7e18b4400900308ea1cb448d917d0f46201c35c81590aea185447e45038ac20c6c64589150a06158447f886b0bb21c04301844110f5180e29f85b10c0218b43ff811f03a21cb430147018a7e16c438086010c5a1ffc10b88a48e032fe42d8912d10f5180e44b889d2c4e49ec44c45d990d617642b08231080e23fc328801f0c960064224810505260b6408d85db9b02360c17b8d8e8bb358642b04503991623fc28181f30bb216c4402886a8bb3222c14188628a07140c2e285d92bd221622ecc5030b8a322c2ec95e91135176647f85b1289220048019625111d140e645856111fe007c00c85d904622fe408c850310f62164449889b01ae14e42da87a31822227441d88988a07004400f84f901ea138c23a886b0a72040c3808d291b6e1ffc28180d71106204c44545d9991623fc23a801f0032176c2ec820f0232240443188610a6e41e22ecc8ff0ac2322c2ed85ab0a9a1cb4b0b85d910ae218c0f693608bb3585c2ad84f90c36180c2d5854d09c6101c30f85550a7222bc3138e6d03ce17649b087731116243406b92ce8bb7322c2b088ff0022007c44385bf22961cb474c96170bb6178c5508bf910f61da442c514b91fe007c00c820f023221ac480c53924c5221e008801f09f203d44808887130a14dc8a5483b991623fc23a85bf0c2e15bc0ac95e910b214e441d55e98ac2189c0cf80eb0892586241dcbf910f6226c06b883a99171cbc2b04aa1a072588a457c87b10b2224c550889c8b6f0f3c22f45618ac223c447f85b7115e223c2d895e910ed22beb0d89148b6f223c0f68c8b115e187c48a872b199a584448d826b0b6e242a457c88f21f622bab17c22f033e429ab16c431133542f685e919eac5358a440847d58db60602319c10310d5158647888ff0c6623cc2b0888e8b6f180c27187d48ac3158466688fc8ac358b4b1785b70ac252547c18237114958be395860b09c607b430f88772c22242c3ea891a8ac3242c305847d0ac158b666688fd199a21ac30581ed08ea42a43b787d9036e31a462c81592c5621dc3959610ac570f9c03d917a8c6723cc47f88f1122a14ec2d786332c53202c3e29168ac4f185474c523f8a6a138c253923eac4b07b485443b78d8641b41db919ea1b308dc3958f8311d243644705623833e03aab10c1650fa5587e11b8f82ac3b316497d8e44ac3711d423b85c109a942260f6860121121dae06a876aa397169c8e555a185ee3602aa0d5a12a81586600f80190462067c08d822a97f307cc0f6887a8ed3048c30f84f909c6182c85480d701ea1da45fc8740ac2f1c2448d510b8b72563488592eca24707a48279122a53b1c4c94e561584860162878d06d0d8643c441b56138b7e15ba94ec62703f24a72af5c5b12bd558463078e98a76f16fc9db4e319c623782b07c5ed0bce16927c5c6930cd21a847c593a8ac1b34fc6a782df1abd5576aae862ca6ef10cc5d04f37a6ee3cda909c1e72425088e2dc83e1044552f6a5e8202ac0f185c82b560385d2325a99dc0b926764cb2a37c6ad28de1b7aaa3c0092a8d522e05c948b265958063ec8508a16b05f485a52dba5b60b543278342abfb186486255f58e5a2c72296c2250be614b2af1c19300f616dc1e6915b037956f61f38ad4ab77) (q (ReplayFast.packedGroup 6 0x2b72495c7bd204a400c3dd811f1b06182438f85d7221e085450c40c1919e463435c80190c4a10bca9980c119ce106c00e8dc70e0619bc1788b33163a11743de90250e3e18343048a32919f504c05c953309d603d220ec46302820884122872b08a608fc0d18c0d08a2101c0f88f391aa618d40d78fdb1c8a438c0e481cb083a02e49ad84eb2a6510768c68451080e114ca09849f1f3a196c20e878f8f1e35846ad8c9b1a7e35743d7c677005a0a9c262932b04c11e3e3d7878f1ca6331472a8db7098a2d3a3d7ccf91dca3b8446784c517091e3e3c78cf719ea33c467985010d262d3c34693788f1f1e3c6db812b13051e3e76e8edf1db619dc1538fcf27423e2c73f87810d761b141d48797064f0c9c75e441d88a2101c229842f01fe333c65186f506b2328401982650f021e3c3d78e2d1e1a3c2c689841d2b023a54a868eb28f5f0d6401982650f121cfc3c387af0dea24f4151812b12560faa49ecd190a024fbc68d492b92561df449e4ca186b21bd46508d771af20a8c9d48f8b083a1e0435d8d4b0f2e0c9c1d48d549947360c68b8d1f1afa328c6bd867705464ea4262932a9a3f140478a8d1f1e260a8c6b14d179c5a3c4468b8d751e1e4e8420e87811d2e1e3ca82958101863ad2667cd430dea333c6a28e691cde04ac262850112f5350e6a18e67199639ac0958501130538b614a8825115722ac67f4db78a02514c7738cf51dc6395c6b1c4c52745233e6b18ee90a023b820f8c22108c6114c2288141181a08fc1228d530c6a170c00c941303e21cac33e839f07460fc40e98d4d2a664e74673801d0172030c7b385190cb6127431488cf253e2ab4a6f8be68cfb068c6db831d0cfa35349ce8ce7104a10641dd467d90da068c00c867d2826167c37883ad23de14ac2799487022e078400b81870cb238a6137837a9b6f068c6a99413061a336c6db859f075a47bc2958fd50be217cc2154db78032504c6a693fd273a14646738f67093a106433982af077507c611084630282091439582210282504c6068463047e354c92286b908a610bc07f8e290dc60fc471681f1178a1df456c41f19b6e2ebc568897903d2035c2a181f09b6f182c7368db70fce38ec08f830d10f62a8a736c77d15a538ee3f387f1023e1f1443d845f07ca2a62716c93914d229cc5448a390a8611f41868ed707ca28aa714c2210282504c6068463047e09146a992450c6a3cf46c1c26b1771354e2e28d829a9b18942f58fe0991f14146474ce78a56030468748cf9c52339c4678e9b05ee3ada467c8cf1d620bdc7494ce79a9a0bdc6a948cf8a0a233c6738eb502561f8a714cf091d7235f44678f14992314046484e278282019ca82937b018a343c2954dbb8a863bc200cc019003e045a6dbc5a92145363e1d083a32c1d362e81d81d09b07495481384f3290d1df60f4877c9b03177c2954d5f92ba35667178ab09a5313047144d0f8c4a164c29485f6991718941d585eb0a553226061811698d31fec83291569823150c6874b479ab62d1c6af4bf98692398c1c7839707fd0e3e769838f1b8a0d646ec4bc3975a11f45e14b4789fa356233ec0150036045a20ec67d1f9d106e20e841a95ab0ea4a8a4acf82aa060a550c6c325fd1216261848492af00bc9cf47a38a8a1e8a470c61911c1235e30288d68a0f169c28341b98b7206e2315c5fd0c5524362d695ec920716ecac3490182925542352c6690d4923fe2fe91ca919f0b8446744878cd6121a195c3550655158e2d6856291fb13c492a42b380820aca463c715118d016638d805881930324a5d48f7904a191c7ea48f58c324f4a479c193287d23a6a8b8fa6800f11c400348e58c2e49aa470cc732355236e1e4925c91af16ac80344398c2a10e2267c5b5099d233e34a8f58813b027426e48c78dde4322458c957259522be30a9240913b183c7f4489b8c2e527a243c03b090d22662a2955e912f035c449c6092006409485482030bae0564aad488fa52e204a441c1e91c2522060cf938d021121be01e926090db1c5491a485f80960dc413846559caa0a8471d46438c2a44ca2aac2550016007c06184de8a4738b42828e268a0706aca42446f959e1b0c56540eb8c0e034c0b48204811323fc075888f08de022440887ff023e23c40f48119820e525a044c0eb0a06223c23781e90112046429188e910de0f9c2aa8ad51205155643785b908ea31640ac949c8a47148c23788f08a47140c2378089112e03ac447860d0a0611bc044811903d211d462c8e4502b21ae4103876d0ff64194af288768233083cb0a88e48113245447f80eb0a06223c237820f0caa007c32180192c221b7c5e68119011223a4470885f0d86040c6dd8539199a236a044cbcd10d62f34291860d22a633340444523999a040c008801f01ea23dc29c80d71a5111be44785030e5e11bc29185548c670fd40d185bf168d155648d8915292223044088801200611d459b90cf221e155448545238e5e03ac44788ff0a46066418d89150c66558a291c5230a0611bc467865187f2194432a801f0c96190c222907b25820cbc74c84230dbe4e9c42ac32f18ba0b522aac5bf1f4511be47f80eb111e1cbc43b846f122908e60cc82388a07140c2aa872b0a0603ac47f872d18e6239446d85b109c614dca2487ff0fba041c918936a8c3714fc6c545558e5a2202281c72b01d6) (ReplayFast.packedGroup 6 0x2c344df911186362612876cbd7151227fc5c48b9f0c324d2c79f50e986222cba86cc0d5040543269568445065e3cdc9dd902f20f606ac8688fed06122092852c43303293ade3848ed2900f026c75b419583da3cd4306919f100e4b3c8948194927b2c8c49e509d9dfa39741718d689d470a6c66a4d0f8192106a1d8c3b107663eb2591cf9d0ae5140e8158502927b4d5449e9443281d27a62e18233033e07724e1c6112189263603485930bee343cad843d7863242747518313046a051c08893d523624ccc2978f43085e177c2f8928f07ae263458e416793d2059c4c943d787ae26369b7937327bd0f5e56f83d7162e117c3e19055131a42944e18b2300fe56ea852d5b9138926364c68a37146628c42d9935ea1473a8417a8da09d4708bc84e4e578b664572723ce471d46583416e8e56a13b044429785310be6547284cc5e30855422613e838ca10b16fc0e79588a0f31ab4379507384760ff491c41ff81123edc312811103fd415e004801301f5412602a8679262d40ee2c6858f0d05401e21585f3200e3ee280dc71308553ede23c900696570cd47db447788ee11e42958088964b1c4ca9642d7817a0b5a590c47b09b11ace38983370da61acc35b40f781ee2cac59285411641401e23b853301113fa6a208ada910b187c4424fe78be24e748b04fe38aa657527f0c00f0042061a7abc16b0c0e3d5c8834fcfaa2e23327e4c5bf1f2138060158e009f4f0b449e180c704493e8e275939c9f23185c8c1911d2c0d3d8630b857498df046c99684ef18dd3d6600d800d01e53cde2cb859507713c560208270867f0d0419f864f00360b5a789c3e102c616e4a5e4f118c7a47926f6d5031cda20026edcf111bb637b2788cf111c1a0a5c6f34f1185360a7c6ef4f0f99d60a6c1508cb29e13381465c82a91c353bbe03c89949dd3077c0ce93f29dcf05f40ed4ee59fda4f9a1a7ce051c060d2c1a7834d1c423784a408dbe9d7f108c98684289cb338146f083571b7d374e2d8925e86b33b1c72c8ebf06b20d5c7778fdf1ba53afe7638e5906963afa3dbc1ed0f6d140e98e81ab0456140c7e488249dc72b9c54c89bb04462c4a770c6171e7d3b7e578843d15d9024e11d809303b53b760d08f609db70cdc35b4ed78cca3e42769c431210a2b841e14ebd80aa3ae633c87f69d6f17148134eb38c02384c22e95f303ce3aca75ac8030ff620047ad85af243e130c37b4eb381fe468a42cc85925213ac60f081db033e091274dc60d29911f6e06b87710fb647fc8544e99886e4442479d06511e605640dc4e979f5a0eea74ad1591c253a4e1e791030dfd3a3e16a928f05a607f42fb4e6fa79639bc21e8443157939be8b68ab29c8f583417082e31c8d02561fd80949cdb18348dc4e6b86da510a734c0c3023526c673489b1136539a64d890989cab10ec56942618cc60a9c1304de982764cb219cc3390d6d34ee0158d3b1c020b746f44e538c2a4312291c5231a7138ee3009565040538b636e905e9c4f10f42208aa49b6f07b43069275233d35f62dd93409af756147014d79a4c200249964d778012482a6b1d41d233d2a3e5478cd69ac30a1c1de4d5da03e17624f4c16b02c627a26adc00b23d135560d18d539f5a0efa6a6d56b2315352e7f683be8f1f1e3caa04d4584a219c47cd918f0cb1350e0828e4c966b3c7459a4d3f8b621b14969925e8f1f072c73143c7878e1e3a0b3c16714c5347e1f081670d9637425a3cb47077d345e1f0934c99f318049b44cf19e6e204a673c00d0149333e11d81a32a35204e300881299470f9c4e74195829e00c40ca9576951f2a3c7454ca1a0ee0772649c6c52172213c4268fe70ff6481a648c5bb1fc5323e2028dcc991728141198a2898af16fc7f14c0d833e08cc1134b858c1a1c0c2f09003204a081c8b3871e969f0bd417e8e8e968f0fdc7eb4b418f7a1172570c7b10f752a3e1538e3c925710d4a0a48cf89d648048c6478f86423aea241c483191e324a334c6692afe1a8a124c669274a09223c0cc5716351df61f881e08cfb0e5c1a3458b98fa319c37a8c848a931bd463e448389fe324206fc69501bd107609e9458864b164c2c484dc83e3198c14d81f084cb12e405441f18cf21a3a0d9c5530ab2541a060cc2f03662fca056c5890b15006624184250a9100161108141181a118ca09823f048a170c31a8d5308a2114c0d18383000a0b6c18e8cdb0e560fdc8c680190cfa1b8ca2b832f1faa02b40f09487056e03148a383ba815b0b6c97d936e80330b6c66d8141048a08fca3581c9083a51cca8280c326dd0016110846308a2101c0a0823f08a6068c60682451aa618d42e18019282610bc0f88f390e56030446780ad000600148c694872a0a045ca99946b002e01a42788d4d039605f464586ef0cb2196c20e893d04ca1ae48d9892a84cb504ca35841d08a2101c229842f01fe1e3c667826507b65352132c2650f021e5c1928cd3151e2b843be8a1a927b3e74a409056883b0c34a3982be818308842318453028208fc0d18c0d048a114420381f11e72154c6a986350b86504c217872b083a1ae4467918d236651ac0e5817d28ba03042f88d4d1c4e1ab4a1681c912570afca09946b02b203fc495893d16862d045708b4712a924f65dc94d512792d1e2a18e2c927b2d1c6db8ed70a0a3b72495c45d0f76047c4958a8d10f6)))) (q (q (ReplayFast.packedGroup 6 0x44d6308851897bb2f7489a845c90ab0fbc42a523187e2113a905c10d23f708f40cf903727aa02248fd520187de52d28ffc61f249d47ee83b802502f227a28f4c6192971385e70b837aa3cb0b341658659004a1bc49eb4e298db238a28e5c6f110492f8e2e28be2964f2c9ca6551c782f209b41bc51b9886e10cc5b751b785c634d2366c6cd16c146ae21b896680034c4c0005163971a09f458850f58a8601f49ba47db8fb643d28add15920a145060389026a2530444ae85119887610dc55d511199260eea873c1590eb9437e7178ac2a07b145c28c848b23f5233e30888cea01345b4a934f0f84ce317470bd11906f1324e2d28fed2b2130f67178aa28e47181c3914bdda1b2549a421c0cd13351c8e39191b70ac51b360b586cc900b113c084447f835a3e247dc847e8b5b16b440246cd8d9a39b23fcc03b0cd116a62d48842812b05e404a47438ff21d0a5e7c1650b5a10dc1004b459b7e385c2ae8e2081eb00f4abd80f493ff4444ad349059e1e37ba413c015033a49fa1c5cebb1cf60e2c763479d9fda20923abc5ef0449161e2f182248aff0564a6543cd82d64c6a100c3cd22b64bb20dec9ff226606f41f390e715b106f64ff8201226624140de857f17ca2e2494491288aff180c5f244a784ce502a100d133120a06f43158730837b1cac1f38407094e261414081bd17ae2f9c23087bd204a400c06b860b03f237641018b89165e058c22590d116c603fc8048757161906f620384a7130a0a041f381f90c223334100842f120e2f9c5c4846121a21ef43e080ff20061d540de4201894e26145f383e708be1f043aa87bd20061844203828103f2241c5c4844b21a203fc0dec201037a2f748c68b45019a2f3c03d812c8403175c3818827207a2d8a0dec7c10eaa324c5e7861f0c1a18442dc83e712122d8c19781bd00e201e458683ef21964c120dec7c10eaa1efc83287bd037a06d4096857f019a08048b142818b720f9c21b81930dda578c22f8e99297e1eec3df87a50ff641941ca940925da20bc140865f0f3a0caa253c123046e4f5487792e517122f9c0c984370b720f9c253845b09721eec3df87a50ff641941ca94090df64bb48ed827d0d82058482444a7832616e41f3845b17ba2f3c3dd87bf0c3e129c2c387fb20ca30f4a0484c523b524164829132992701ec29e8132920b27fc1f38c93120a56e45f249058e56324c1f38be7120a116c3de90031bb22cbc5cf81ed21520c4c4c24c9388662e7a482cbe70c1a24141c183e708b61eec3de87b1200640945cf9141233e437c8288c930e4144ce3158bc48f3b4b443ce4c9382b644ca3abc3e300f211843ab812c921318340b18c92920b2e244828909173e1e9c5f351a387e243fa888c1f526c9383e11793f70b1a530c1fb8099034640dc7078173021250e401283a900df0434037508783da58b275cc1ed04111e9e37681930c1a0f9c0f68709210e10c488587a70f761ef43df816102b60c8c3d287b1200640943fd9065072a1044967919f0e4245148ed805501621b0434a8eb8a19326342d24b5f841e08fc02c469b89e21a6a542c5fd0b6248ea315ca890c562d7c9de8ad9150a2f5c86481e92221466e222832f110e462e37783b8812705e404951118636536c4c250c98e5e2f925afc72d173e1cbc18d8985150a2f5c5f38be50b621e8a315c72f0c55290e00495d893f73c94295462b8c562a2244cc3dd257918ae396862a90c3035c44c462b93fe2f9c5428bd717ca1d944008dd910c20c6c4c28b2f171218ac1848b0c90c32d7c43090c914862d7c43089fb21930fb4864486193fe21845f287650ffe047c56c9185171121865f287651002400c4308ad916be11141978f2507da432c5f287650ffe047c2d9818f239203fc299870117b93c962f885f3084d3766812900326052d7e5af872d17cd2d960f68f2496bf2a245cf8be5150a2f5c97987a322212a1639784f923162f924fdca8513f606143718b6516be058c6ec518b90962a22874cae12841212e425962921d22f128b6c0d51335459e801915d8f7a45a2874c84b0636261430088111002400c8a990e89b17362c408515780f63f4a8a9c1ed1c25452e4089147888206563ff88010f62400c8128194a2831c245f351338cca1c240f6958f1e6a1044abb82c7258544b62198bc496ef563c570916894872ddc4ff484b90962a2242bc22f2055212e5cf88571096290c3148731178a44b49448ad8a25b43945b14a43978a57bc5c4484b90ae07a43008bc50876204442590f30ffe2c3408f92710632261242bc85714864ef456c4a438636261430088111002400c44190e8937f0404ab1485795122e7c4df86290e6226fc4ff885714864a245e291298eca202c3e295df16c5290e4df89ff0eca1ffc08f8bc514862b624dfc9bf173d43b64009464937f1cb44ff885717ae11144df81ab2056434411a8b77065e4b041f692ad2052108c1da82cd0cfe1bbc061806710aa046c36f866d1e792dde5b1944b17cd26fe42b89ff17ae1d943ff811f137e2b648e883ed088a0cbc86580ff0e0241d45ee49bf93fe1cb43b28801200621865f38ad910c22d8a42bd0ed13fe26fc42b8a4d0eca202c3e2960916ed215e8948a8714c616cca74880b0f8a215a073c0e7228144a63018bc4937f26fc5c4511daaf206fa4dfca8913fe0c5c3b2880320ca) (ReplayFast.packedGroup 6 0x3f140fa89c30356248c92e8eeb19f643142b583c10a2a2622445c425043e056424386b91116248e2198ba29117222c49149c3885e248c3de900304060334a118bdd1311248e22d8f311945222e3df87fb20ca579450144878b76109411b821f02b20f1c24381ab08aa183c9a980230aa6152c35c93431afa4e640fa925d218a3ce42b584050c860ad41df46438b3e1bbc8f8456ba1960ee48f786ef0e31152e85e8e6d106e1d84af289e0890f10bca588486878f087c6bb8d5b02b208dc22a84250b76183c9a9802308024d244e38ecb0ad627cc1e3842f0a9515ae2dd89c708aa10047658d771ab605643078487085e3adc2a5c51519da405c7e291bd108a122482288528a2b04acaf3448788b61ef4a9c8e6d0d8a2cfa10fc4250c1e16ec9a980230c46154c62c8fdb1922190c99892670d621ab48d2821f03563dbc28a821b090e17dc7e1850f2846549c21c936e8a2b06ac1df806d1f5a00940898844890f06ac99885bb0c86316430786230aa610bc10d85f713863f0c2878fad28460eec21c83c126de116c3de95391635087e7ed860f19221ab4933926f0d724cc462c8425138e087c98091030a95087e4e384550802087c8dc8ec6843f3b2c11b8553085e087c110821b08b63dbc6d089c30f7a4e1ca9c8ced025225b2212c4f90c52156c22a888b047e048c24384b926621224212905c890f1154445823f0b76008c30793532472121c9bc85150ad6183c2dd86230aa64d0c6be886d273207ec0d381e48ad715ac49145159aee356c11f85bb0046183c9a992390c46154c1d881210a2a35f4436939903f618c43788a6524fd145630785bb0c46154c937945d0ad6499c25b94f907560b5421590070be61452243c88b090e27cc21d8adc911711542dd80230c1e4d4c91c823711164cc49cf8d4a911708dc22a85bb0046183c9a992391a96112c44590d09a9707e411b848708aa16ec011860f26a648e49a48d4b1fe249746be4ff1a4ce109a6a5c42f13e7271c22d8b691406236c5c7454baa761bec2da89f2890f11542dd80230c1e4d4c91c84f90c52156c6a584b92662122482e92b7047e048c212cff111621014a408e4f1d963b242a58425090d4ade22a85bb0046183c9a992391a964cc411b92b7273f112c42990d0a56f11542dd80230c1e4d4c91c8d4b27464cc291cc81b0bea07e495b823e9a97352c9cf92392747056411b84070b76183c9d1842f24ba35f40c0856b265e145a9d1c9c70c1a116c3de9003204a443c85c895d16760a044e85239a73e352c4e3934908aa10042dd860f26a6008c311855318b23f6c32191a5092649bca2e947112d648e48de80251ede01a473d8ed1060636829cfcd4b138e4e7c0ac91192743183422d8d530f7a1b14801820703d22ac228ad32f0a294e7e6a589c71fb61ae488c8d5388b61eec3de87bf023e39b43fd920525024a5a6a5c60f0b764d4c0118d4b046e07e422590d11036222e44588539ab64974429811a9117183c3118c591fb6222c249926f28ba25aa6a5c60f0b764d4c0118455047e352c95b85f51035352e22a823f0b76183c9a980230c46154c9bc939f268635f4436939903f6069c0f283b10c621bc46a941e583ca1bc46a5539f82b21ae42b58e6d0f7a248c217938fa962116a9bcc5bb0c1e4d4c01186230aa6115462c8fdb1922190c249926f28ba1bbc358896b11163e241d88d538776299618c840492d707f42778a649247183c2dd85170a264cbc792833b0301222e30785bb0c46154c7ed8c910c861bbc3588f891aa50f1e491896512b60f1c4b5477d83461df2420d4a9111621029b5c9412116259a9b4d19f15854d86a71895c9127035c23088930f794d7ea9c87bd21594d2e3fd92dd2a6a15e2999c60f0b764caeafc960a9d374cc482e81590d7239b2484c3e70d8a24240b185d71cda3a6c41b9204a6371b742478e44a6331b749cc5317866a4692986c23d1f054c0e0bf8642a5ff154c9988c570d623552979c5532662190c25b9466a26344c4afb52ed82ea49f2972c6b92b6a081a5a0c4352a722d02969c9c309663ee295bc60f0aa613ac4e1810f03f6039c95b8fb8a5a303348c652358c1a400c81292352ab54b3695e95be9943469465052cb845e067c81b8f650b7e05f48718ca106d2469234dc2cd0d35160631286f10b014b0e30580db13354af62779331091205d4ab8526b89c649aa650c19f045e40dc650529fa1061cc2874c1ed21d2117a570d16915c2564a5a3c1a3168e0ee2791c19f045e3c8a94eced11d420bf46d04ed382c63b4a94cc4890a2d3fe67fc8ba28f6f18343db41e59ece079432c5297935a058c558527f8c1e3f6c6be934302a20eea93ad2751309410e35c9042a4eb536c425526b8a6a4762931c17b0c853fde3558ff7200615ec8764eb792da259c75b895ca2bb54e48ae525daace3cca908c0d72421402e8019025201642a2769c4311da64b341e14f51aa563d44a6d925d100205642eb847b204a500c38f525d81ae54aca6d88010baa1f5c78d51d399f22da25c2c433282918c67b391d28a4f14dc318852695c7154c2ea84e1170a17da0f3c5e303ce2b8a3f0c3e308c118c63f08630a49f013c26c4f9fa3063e7a920cba105862cc22b0d3310ac2417291dcb3f233e2da291cc0890c4e094c8de8fac8b0f161c31c483b907604b291ac1590405)) (q (ReplayFast.packedGroup 6 0x79c4a040d38c1e438c35c832f07e20e0c0d7855b16c20d24203860d20064094736871f0bae082406987991d7505760118233261a05741ed8d5e82bb008c119930d03de35640ae90dc83df4d844a0415d8f7e1fec3de90250f3e400c01181e503460e0c203860d0466584430785bb0c46154c22a8d59112e1b1485c826b1cda1c742bc85d70e0a1c1c0ac815d0cba384c10486a318b23f6c62b9331019a207c24986e124de517435886ad231a1e5c4b58b4725e63eb4196842f2b5a4ae41af941719a62a620f2c02304664c34307936b03de438c0be86b903ca0f3c7178aba83cb4dac21a86ed211610dc84a94bf0f7a16d444b81e515a507be0f783cf07b62cea0f7c023261a08cc9b584351ab21bb484586c5086e4254a5f87bd0b6a39b444b8ad302b20796998826a8047008c0f28a03174607bca4a8adc83df08dc0f280231746280c4c481ed07ce248c22d87bd0f7e400c83290a917b607bc589830d2a4e40242e58ae083df183c2dd856d222e4afa011c1e503de008c4fe8adc804707940118b8f046e26240f784070501008e0f282371312246c0f780230c1e16ec22a90d1084a1b7471693191c8a05fc6c1935b091e035c5e9920f2b5107be50181e583ca07bc10f83e726be079c561421f846e0f9c23083e70f7a1efca9c87fb20ca25b444b826b043e1ae47ed905d02b24c2c5cc421f87ce39b4902815921364cc45cc41ef83ca45744f041e5804611540f783c7047e0f9c30785bb08aa4ccc21a848703ca360c10f842f13e218ec2b5854b2082391443682cd0596215460b856d1caa123c28a86588c770f9c6ec8b608ad710ec551454b8daa1b7421789f1065e183c2dd9041059a0b2c32c85151caa15b460b83ef050e0ed228ac5bb0c46154c25684d5231e12447c4421f87ce116c10f87bd1bb20c4c5514487914a079e21d821e83cb4c642dd930307ce4ccc21a832f0c1e188c2a981e7085e27c428a86d5090e0c9c2f885f5182e07942b681ad034e395407388ae8a2b10bc4f893190b764c0c30786230aa641744368e55064e15b460b4487885e27c498c85bb26060cbc30786230aa61b541938c170ada39548ee8426864f0cbc1f783b5050e0a147dc863083cf4c6419783e7080e183430785bb0c46154c22d821f0f7a1efc4509003204a4194193955b246a1c7c0ac80cd0d72319443681e71f2e062c318954d0de2488a193c3e708b61efc9a590650ff61ef4801821f113e228c1a4860f0b761c14383910f02b23f6c99886b915a648142b686890d0a3fbc54c863b098a0fbc39b8326886b2aec88c821e878f08dc01181ef078e11546c183e70c1e16ec21a90d1090e21ac212863f0dba3914247935b0ce225fc2b6894d07de52d47ea8e4712a5121e1f38892886b0f9c21a889312cd10d61f3860f0b7657e43df876d08b646ac06b8897040620dc0ac8a6f1e4d0f1e0119319199a0f1c212c1f90c1e16ec3118553065e06ac22589f103ca0f6638a9164878f08dc66681f900460f1c21791ab03de0f9c203845513e248e41408b87084a2e04998905d2b7e0dbc79243c7846e33340fc802303de0f9c30785bb08aa116c3de87bf2bf2259c4669239170e109474d8b8083df11540f7823f235e26b41e3821f83d2183422d90630f7a1efc2bd858520061fec97286fa83df08dc10f860d0c1e16ec311855308aa360c492887701ae225c3de846107820f3c1f283d913b226ec36e8e2d065e31740ac89c504061a740f7421f846e333498c85bb03f2183c311855308aa2494439923913f20f6410f86b920ba27d4212c53d0c1e16ec311810508c21eec3de87dd15c647621ecc87303f20f041e789d9065e06ac22590290dde079210fc1f90c1e16ec311810508c21eec3de87dd1cda2b8c0ac933123c227d2011c21f00461094501856b046e087c0118455084a121c50185bb16d226245d18d830a2a058c0f6860b0d7258ac8bd83d922822f4a212c425086a242459f9495156110d6a5889d10d8a354c4f0843513591096212890922ba2cfa212c23708aa27846c189d1124a035c3628db68047087c01184250a9615ae22a8b6915ba53946c144258046121c10f8237084a1ae4722856b0a950f6622a8b691312360c5f083d9242115ae23d845516d226246c183d90c161f6a2a5c0231405109601184248a2b11545b489891b06058caf0920701ae46fa212c487140616e45b481632bc248148864023804652c421286b90d8a3f6c0ac85152741109601194b11aa61094484851588762ac2212c0232962354c1e3c43b1359008ea58860f0a9635f410f8237078e056428a86c5084a10bc7998e450ad6123c2dd934303f208dc30785bb26a6008c42988fd1e4a371a2b5c5150d8a183c1e385bb043e08dc6ad92950ad63f1422a8d8316aa56ac4ae456b8a2a1b144e8442588aa109480182031b06035c4ae454ba9621ae428ac3c702b239b45b044258f7a4e3a1e3c1f9046e087c3078fdb19221ae438a86b10d5a10941e3842f084d0f1e1e3845a884b0f0481489c6878f183422a87bd2006409438f8d830bae42a4492890912b9087e212821f078e2da45018ff915b9121e1ed8ca2878f087c21294b1078e05642a586c513a22cfc55885b929d50f1e10f94b1084a3f6c35c854b1aa610ec94b421f884a16ec3078553046e087c0ac83c7090e222c9a18d7d20ba) (q (ReplayFast.packedGroup 6 0x2136424884d10cf58a44f0484d909226b40118455109a40ac8688141048d2136408880b0f8a27648a8830d137521260118a00908f1eec3de87b12006409443890a49087066c1ca483980462804af789d88fe3008ca70477193aa11f44eb4361a3ae2c7c4f441e78c0e1dc2011c72b004504660f18dcb1a65008e0f3811906c2210c011436180461fc408c81e706c211542e18989047a18e456e891912362da42f190ff24623032011c7f10232008c5018ba312460f9c8ac916a8fe3079c08c87f11072210ea918988907304643f8883922ea2b7241cc7f10232079c1b0845513122b7448c8b6910de54923f8c7f10232008cade8a028fe3079c08c87f1131243bc56e47f18232008c5018bcf171d0466423802303ce16ac0f486c320220564303845502322f343f8892b12d91fc68458455179a259c2e181e9087620e41f2894d25720d844ae81a3012a0fc4433886b065e49f47dc949b004a254c9618849130618447cb4119a41a1b0c303843b023224ac4f04119a41a07a4361883907ca26ec1e0908b13b20d844e885ab20220564197949b138a4b0c13581e90c0e16ac08c855f08f6210c28b41198c2207a43f387f1023e1dcc08c820925a227e2423c1e700460d844268877108e170c440823d11062ac44398ac291074d64135823d0b86008c1b093d50112220c42787ef295a2a840ac875d22aa2d52441c6c329e648ec46891a29103170c4a0895d12da08cc439d0e70fa5211e4268023241a1b0c0f386070b561534492887313c24f540f6870910e210cc4fc8847109e187c3d891ff0e821fbcac7826b09c2157c4e2861101de4a4a43bc6c30b560d8422a88772372113c436896715762cec466823d2a4a4c74905486d879e3dea426c02303ce21341b085ab0d864834436484d8046483436181e706c20e0c44085c322ea068c4a08ab126b208f442683f104d60f94a1d90a715a522060f38023124a43bc439486d90da21044b38abb16762334ae8886f90ea482a0f3ce2f03cd212606680bd133608242178773085a2144a77477182ca0f9c80a85852449079e43785c303ce2b74119877101ae408413547718046181c3b88ba322ce3ae23b8d1752b362e3c07f90950f7a1f048018755040604b40ac807113d1079e43780230d86181c2d5888303ce2b0c440936883cf0d842d586070d86220c558888b1576068c424826b01ae402c3de846107ca079c1868c3d2856213c3b887ef04062a840ac921d15a521262d586070d86220c1b08ab111162aec19783f1034621d445288a10b86188c3088849085e41ec1dc8f370dd6223c1f281e7012a0a147dc802509de144c2fb847b0e0640742af488fa2061bea424c6c30c0e16ac424845d019a1ef47ad8bd491171b0c2d588409107170c1b08233204209ac06b8db720161ef441b94a911062dbc59f88d111a60fc4ae39518910745cc21788499336212422e486f804621cc011886f1106181c2d586c3241a278443888819b6e213c06680d70fde2f54135486f90de06ac011844b03f2434407f88811107245c50183e702ca181c2d5910d08c216140c681910f7a1efc91290031eb6419489b86c7040614540da84c3000d220630385ab06c21b0c90689d1065e22043de88370ea2222c23083c121960ee437588830ded222e06680d704d63c9489a4883826204b42628071260a27d2440d0250e3e1c0c213486f804621bc43b8a03171e32645d14877a41a4b844ec89e1079e43c2439c9ad241a2b72437c023080e21bc5018281171d21be2d586c3241a21b697089d9079e10dca5f402386c2008c22a81bd0b8621b44c2823d179a241c4858ad916c618e487f85e307e23034ab5844f10ea47ea436ce2f004606f44368bd701ae182c22a8ad910de2e248ba8b9f03da44b44cd486f81ae21bc0ac820320061ef484a486f804606f4119819f06c22d8c06b860b0b8627a40ef807107f62c348a887c1210e1d545cf812d01fe566a1b0c02306c2273422a81bd179a26147178360909b2a649fb8aba86c31cac011836110de0d24371884d04663882437c6cb10dd21360118ad90c0e441c85f87eb0bae213485c8adc90df1b145f3486d8b8640841198ad886c30f6c01181bd0b56181c0b586cb06c60d8418f872b069206143718ec490ab45844e54853a5aa10a23edc6590de24322011c72b00451e7e22d8f792a751e667e289028f2f01ec03e89ba8e6f08bc44046e18a8e223a34ec46d1c291a261f795448cff11dc62f463b8cba4fba242c6610909024e1fc809284c300b413045f98e2a3b6a2b5c13710dd152e1b694508a2b181c48642b180ce0ac225ec62b14c5121e2df9262886b16e425e41b18b6a06c21e3c9f12b3d0ec62ad95ce859f0fbc167435f8b3a2eca196c4450cfd0c9e2dc85f8846f14d48e2421f8c1a220a0f7c0bd2529008e0118f8283cb0f3c59d415d8de2190a069cfc709b9008e069802304662b749868e2f1311034e0118233261a034c0ae896d168225020aec0230466034c0ae8b4121bd05768ae8ac281a7008c119930d2c22183c2dd81e503460574871817d07e21b7436a877d202e034c1f2821f10ce25349d992b903de51aa10fc1a307e2183c87186dd0daa16ec0be877d202e079c9d992b928d607bc71788a083df0cbc30785bb0c46154c7dc8327103618c41d8947483cf38bc54c40d381a6) (ReplayFast.packedGroup 6 0x115e22b857a8ccf0fdc2df8b27216d15ee0628ab121ca084a22bcf4b042510b62df861723e6570a19ecb8d25be1ea2109c33d0046261c41c842d0632008c58883e50046261c0f4843b1ff6115c08387bb17be047c109857b22721a344038bd08aff026c26e442d8046031456d433d818a008c7178ada83d718648258f71231a491c39441e5811204447db411382e60cc48d240c59072044c0f581e5045e03140cf82db1f4e0c1e0158e1c83cb0794062881110161f14183916912d90c1e408880b0f8a200480190fb0c02067c06a8eb322a6080c2a381592771079619e80c59022202c3e280c52b8e574a062c57f03ca0fec43a81f91022202c3ac87c51002409480186010b620b6c0cf89af08c210bc1e791eb1f9e03fc1839289065e41eca308287050a02549308667131221ac6ec802504d60314061842d0bc21c0c7b3851b256a124c4c2466781aa20ec10143079022202c3e28461079e15fc4009003033e0c1c06a8eb30406151c0ac921d170107962bf881110161f144009003033e43740f2895d01aa3acc101854702b253145aa457f833e204440587c51002400c87d894d1d66151429f854704d62c2c7b88b04878700e43334363a71a544a195c43316ed09fe07c861526cd07ae0898023122a244441c81eb17424ddc0f6827f07b60f941e78b6716222e343ca8e0f29a2261c303916c84ff0b6c01181eb24824ddc5d0819f08be43a43de85cb2006454c4c3822f1f4e38020f5c023122a24440cf81f903d60cac43a905b07f6008c22a836317ca57fc011898701aa07e416d92df171a0f3c21b845f0f7e1fec13f871318ce15fc6ab810501f257f45ef436388aa4a7a195c1f90046245419588572ad61c1a195c02316ce0f6c0f581f905b6189c4c380d52a962f942a985bf06561b341fb87130c2e3e449b385f7251e391a195c02316ce261c06a954b17ca16fc2a981eb052a07e416d862725be2e3421b83c30f7a1efc80187fb0406056419587130c2e17dc82f928f0d720f6c9028e99063e406a195c3db0046244c487867917d107ae01181eb045e574442b93ed22c637ba13fd06d17d107ae1b18023080e11544c395ff01aa008c58883e508c21ef480182030f761e94489890f08aa4b7c5c69163086e09fc1c6929f2212053c5f288410c0e05a41958e9503d61e6a1b1c02316220f9448a8911033e11545b3825b06c62f943aa822f10ae40dc1ff8f648eab0b6c22a831c8b9345540ba8fc682671a3403e82aa8227044c099881110161f142e4916916351b860e48dda8b93204440587c522d243ec1868af0867b46e46024113826620e42e481130896215c8688811100218042d8819f12a643944ae9289065e0fc437083b923960ed2089d0d101fe112c1c181f91022202c3ac87c51002409430085b1033e189c19e9289065e21d41f894611e6e41ec7e78fed00ce209404a86e111662ccc012811301862cb4216853f0e06572495a817d165d1b861f8832f1eb64804a4d8f0f0d7205640be8e6d17cd0cf6408880b0f8a0cf486e8b16867b1fc422581f921a21c4c2148427067a202419d95b301fe204440587c50c02218486e826b11821d545aa86e1061a2b9a3aac5c5078e55a2382c61521c51726099881110161f1487d8461079e2c641868aec860f42544b341e5a1ba0794230413390720c1c3ed870500462cc45d0937700462454488813306920fc4a6885c9130e08bc7078e0507ca2c422e4c60703da266c01180cd01ae09ac30c918d17be04142bf83e5061a2c422bfcec71c0a08846d0413380462d9c79881330626261a099c7bd2006008c0f690bf17ca185c2df8553122a24440cf8627215209ac24392cd17a204cc5ef858109d64e6c8c692090c8603a40fa947f0b4904ce3e087550f7e1f443dd87dd004607b485f8be50b7e0f6c08291050a7a478458881330b9201c42bf915a8fb720e418387050f2b0e0c0118ba117d2211c8b4470583f2112c38287132b66444c42b90d1033e189c0118b31122a2d9c1ed84270852118419e82cd0f7a3d6c8838be50aa616fc30b889b0fb51c1601186cd089643440cf832f10ea0fc45988911122a51841dc907b0de220940339041012a565a366c44b10ae07e43138023130e2d9c5f483db0d8a1b34306846117ca1ef42a985bf204a402c736871f04d60564381861520c243149a286ef25fd0c1e183870510711c3638682c708211c7630690ba8e0b189c0118455089e2e349bb83cf08ae1efc3fd80230e0a2e3458891631ffa2f442e28c7528da3a1a383c023171a0f3c48892df033e08bc81b845516ce1eac5f285bf271a430c791430780460c1c23083cf17190c1e01183070e0b0c3459846798c1a1efc3fd87bd204a1eec3d286c52172542c38e85790e0e1c142da91090cba19e43fa43079072008c5c681f90c4e10dc5c683cf1226243c96f87bf0ff61eec3d2879508aa2c448b18ffd072a0e348848bd1240a0c7c3548e930b8a1ae4398871b0e26406c39482c10bba0c1ca368fb11d1920e641c884908aa008c121810b135920e60118a0110ce008c41c8a0129c24a24408880b0f8a43744e8427f84fe210a424c8491022202c3e2884d294226b2426c8390046280430088111002400c492802308aa091c815884d138a454c4f0484d909a212440887ff023e1154011820f0486042c0f492711249)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4d345e480cd0ebe1d84309811f2006081c3058bb9231a1c045df42118422092c59843298e5a2cca125c24b012a0844194833d07ea2d9c23383091621119e1ef846d1c090cf65b38b8d079207a45c68443067a2c441fe8e0508ce3b1a194c2111401092e12582118e560254397839500462c74263802313da008c47888ed17921b1499a8bc504220f041fb8aff0a122ee42438329259a2e5c5d7857b8d1a358a284c023179a25e499a8bc50d8a170c306828320162efc41b93b51f062ebc0e990268423008c5e48bcd12f24cd45e2860f0aa61b140d185c30c4608445cb90bd1b6e056406680d718ae3f6c62c8bb90d5a1ac4244918d1d2d08460118bc9179a25e499a8bc50d8a068c2e1860d11e223b40f483291b060a0c06b900b21522efc3bb88370ede1dcc79c87d910a21c7c2e98211175e0a1424790448653154c0d185c311e223b4311848706523ce49cd86431ece4b4c2d242119f062f344bc8bc90d8a16d42a1850908f631640e48101247a49e4108432991e223b424392cd175e2f344bc8bc90d8a2efc1948503861a2bfa263c02329b207a40118bc913da2df40f386c5179a501c4bc8f1d00461ddc3bc8e6d112e1fec0ac8bb90df64cc42da8bae812b02543968023098e025222dc45b128601fc4b7445b80f601e4579440f8de20efa04ac40f0e5e02545b344579ece214a04ac095081e1cbc218c39117d1103e04a83cf80462d345e483918d8a058c73688370ec2481a04ac0950e5a0254395824a86533ddc9da42858c8650f204ac095166202540119242812b02541428a0104962b6c1fa823108920c24281428586520a141c883c58e5e0e560118b4c87231cbc0118ad100460cae5cb8023179208cc38e884f0fde441c7c18bc486530a14397917503190a163978074812b025414282c797d22e845b38b8d064210f436287b6850b0a1404a8a01277a2b6a142c0950497008c5e34095812a1cbc011807515a2113c60685c304664f720f3c023280e2d345be8bc507921eaa04ac72f012a01d40c6823300464c340c9cb4b0dc6388204ac72f00ea02540c6c02315a102560118b7d0046046404a83c9169904660118978812b08cc0cf959b24da170c186809481a3008c5e2409580460ffc04a811901ae2d0a04ac02307fe4fb408c83c501ae2bd203ac9ed004702544fe824b00462b6c125807480ef1bc46b04075831a0d2404a83e7035e008c03a828526ee116c3dd87bd0f7e1ec48019065058e0e0c0c981ed03ce0b0c8b58b650656243c489826b0b961c2c887840b037a2fa475c815b02c20ca436d905d01a21e6c5e88739032201dc7f742c780464ddc011809507ce116c3df90650ff61ef480187bb050a06bc0c981e722d62d945c6826b0b9e17440de824f086a2f420c9c023174101d6011845503f257fc04a83e708c2008c96f880f0f761efc3d290650fe22e343898075012a0f9c0d781930b5a10dc0de83911fc60c7c947842a831b092c0c6428580ea008c59841e7886643a20c6c02315b602540d78023031a06f40f386cb16cd0636142818d0fe21c4c22581f900ea189c7f1928f0851084e88085bd231e215203ac24b00ea10ec03a8095031e07a41f3906280eb01d40118ada80eb1fc410982c70af6457c03a81ab062602541f381af004611541239035044d0b1e3f8807504264a2401193770fe202541f381af00462e840f6845b0f761ef43d8900322d606f44e58703081e0c4c3f88095035e06f436d83490e360b6c0118455048e261c70e8e212152199435386a9104220b436742138426092e408880b0f8a582404a421388aa008c04a81af00ea084c0c6c02326ee02541f381af08b61eec3de87bf0f62400c3fd906517422d9c487891303da45ac0b190cd1a2e481c0de92dd036a080c887860b031a064435c86c90d7e00a42088bd9058a0b1c82e87f70d0a2f42109d02b0626091a03ac095079e16e41f38e43004601d45c683cf012a16e41f381af00461bb4769819322163264ac684310f3e05640de87bb0f7e1ae430b87a50ff6419482f83950426476c2de82a108ae2b945a8807b0616256203ac3cf03da02541f3802304962e2c46488cb086618344848709215a1eec3de87bf0f62400c81290651e6a1044103919f029e55dc16281610f361ce40c88fef00ea0c34575424b812a16e41f386ed0326563421887bb0f7e1e943fd9065072a092c10991db05420c3404a8023115a1e9c587457b812a06bc35c86db0a0e06f2253c6db1dc10f3e3f883cf094e57bc5b787132bde025440888011eb6200c30083e7035e272c0de8165226e145472b847b098601c426c8b80894f1fc41e78023171a008c5d08713012a06bc4e58bcf0379115e2dc83e7035e11540c99095086e1eec3df879f04021e9447986b902b20e442538402879f02540d787f107ce0a1440895b90c06200c8dc8b3b0ff6419498481632bca06f435c8ee0850b02540118b8d212a10dc46d8b6684271bb41e786fe818b0cbc78740958426204440587c5294202542198c05042502562bd80c51586115c41c83fb0426204440587c5018a008c22a85b703460cbc45288a108ba10bc83d9461050a02547dc8c4e8b6f031488c82131022202c3e285b7018a2aea2bdc213018a43ec54c4457842615ec22b867910221ffc08f81e924e20c644ae46799022202c3e2946315cd) (ReplayFast.packedGroup 6 0x540c6ec88008937185424d496baa0645f42a3807b10061f4483281b092b318f497e47ed87e2068c0bc809703c11d0638487408bab1fb42ea96008e8307b43a0413192b21b2403e89948207040c10b874f01b204c24acc1af00f21b220b3c55b004605940b34947839256220f9c1f314a5250e5408023177924fe90a91e6927b018c7a349158c0a2452496c023147e505c496493182e65002496cacb0046284a495c969004624b2493cac500462832491c96f004624c2073c0e70a2d125e0788496921b07a455e45098a122432490d28f0bed246e0c781e90c0e0594827909292331bb48c34679804619e2142c48f0509245e27780e9226924563048bd69227008c50c8a8d1223538c522490f80462a32406c80d136112f60de84bc921b181495a428192120a04485c02314a12426011899e8007049c00149078a8629ca471c8e30a61240e011893891e732bc654829b194d238e297858d0bbe18e246dc02314e5234e0118a3891a3008c0858a188f2f1e5c58248cd804628aa465c68d175d23264648d2b025636e2464c129024a35ca459c18f0b664722451c2ff114522be1fa80a08d9b0e9436648ad8a6a2ed229bc2fd1d4d0b7616e8c9c8a6b14d42a08537174d12160178484914314e42a28bba9113228444448a586ae3b2a09bc1372ad9228e77b8cff09863bc216ecce305ba331a450c02311c5227e0d2940c912f004c8164535975614d45dd48938b2e0782445c63d0c7e306414842438486387239cc04100c21ce4ac180a49107002471b42d585b60b522d1c5a3210110e60238f59030210e2176c0bd05da4ac2440c07b197121de75493831acd21ce17792b090df017c7df414382863872435c2db01e5219e4bb807d1759214e2f1952090a30a7c6f7484f997234d40958e18909b3ea436d8e2a909309cc138863f25b120c62f0883082cf059c4e448478bc64922421c27d16e521060cf822c907709141834839848a38c2060c0c118cd20de0a2803d285d20b6257932c901f3a2475482f71df50d069c283409013051c71842798ce2013c13b830d04f11e6e3cd87c11d9a0a5c72e48079cc20b7c75747f7928e2c0403d89b68feb019c6f442ff8fea3bcc2628cfc85eb0bfc17a47f5897e130468047f1a14639ea3d4c7a91df91fbe0a280a885ff0bfc6cc82f31b390bfe17f82f91ce51f6e31e86e48fb3331c68182df19c50d363ec8e4b069a37123ecc34b06ae372217acda91d0e0bd475247c18f821e6a3b9c7731df11f163e28e5d198e0aa472747c58f8a0a8c1528d008f8b3b341538cec8f830a7c14d8e4e8f6f3f54a098c308f3f1e7c54747b59b5e349c1718d948f570a34147801318891ea672e82df1d551e7e3cf829b0542331a3d3cd9505be36723cfce5d1a020a64745479b9d1638f41528e7a8f2b3be472d82e31acd1dce75482df1cb51dbe2dd893c8ec3267c03d8a7283ab07540e185a48d6f0d9435b475f8026002c05345b78192343c2db47198e32517ca3c86b506fa4a1a3aac2db05a50d467608e5b06a237523a6d1bd04591d166308e148e730104623471f8a0a279231dcd671df2141477840e3990a31e42ae8c2e81c312e424f40dd85d64a8a001c65d0c76038c41180030e9a0382057c029015e554c3a280dc8e3b074c123470b80ce39a2383c9270a8a288a367d31317f91b361d385a48d974c84aa940e381c63e4c9f746c9924e262c03d8a208d7f2de413e8afa8d5304145304437886e294c21e8a488d4f29a433cc43314b510de2198437148d190e49089e300fa26ca301c6030202041c4b94603927e041456445d194f629cc29a8a828b9f040408389328b9729ec23e8a728b6f03f416c45ad9272036453d45098d865072263cfc31f69119e06a80db13010f760158e348723008c305860d176d08462e1819f22ed079e011893f01ae2b1a04ac211012a079c1e283910e560f74011872d035e0b6c1f0831915f6101412d899d1c9d0f760f383c502c60e44395846708d20c546e683dd1621119e0d783e10632323a1c8c09503ce0f1439581af02c60e44234846d07c23812218ce1d236e3782216cd571c9e0b8c767440b807a3cba1e2c1e7078a2d9c0f383c508610e4616d802312ea091c06a8dbf072234d21e7ce8f26dd0f1639783ce8723356c8fe438d9e2a09c402581da867b4dcc7cf8270865708d481543219cbe0d2c761424b8046035406d897083cf02540f3824b1402008c5e3872d16ce008c5e3809517d20c8418d898686431b1430689151222008c5e381e91c2642fc3b687730c561fec428942b17b20b1c5e893b5062e2c42163c4872599092e397802313da1cac01181e9169a2f344bc90bf178a183c06a85c311e223b431182db17921834362821f0ee6214438f942b0e062ee413f8487231a359c9668bbf0a7a2eba0f3c1e704230f145b341e783ce008c5e38adb14024ef45d082110c5605ac3e9872d17d1084604a81e71402008c5e38adb122a244416d85bf0496084448889150b7e092c5c683c9277a2e841908231033e49047d3843d08161ed43fd906b1e560e34216916320a60ff474e424b8462067c807421180462f1c56d8a01277a0b1a0f3c72f004627b40118ad10e56008c195917504663e0c0f34095812a08441258b31162e088ca93424b8622084404a8023178e2d340b1818f03d2008c1f083911e26)) (q (ReplayFast.packedGroup 6 0x2e3a126c62727da1d5ca36422984ae191412886570dbe0dea0c5c0750636056e11890390be6067c2248ff304560fd418b84771386266c9ce882480eb056c1268229138e0be418481630c5201d40118247080236f46ad8d77030a180467c9311258a395c4b08b6b031601c403d92a116e24d4408d422982b609343148075048e0c2481582288613008c12689ec85f30934011815b16990936396824d0eca200c83288012006056c17c83cd16d2058c86c889916660c2458943cd85f201d44c442f9849a512c0ad82f916b225bc25442f9849a1d944008f5b02b60f3425390af0c5622f446081f910362d7417c84a986222c5a253c24d00ea056ca25895c879b09340ad83cd23a62e8a1e6c24d00ea056c1e6944b0eca200481290030b66180459f92ab0f46261c967919f0c562d640ac80cd0d7218542b08575231a2d5423d915716b90f364b68cf912b90cb62a98e52849b1cb4196824d140634fc4ec424d865a09340fc807521a203fc4928a03079a204486786c50c561ffc40085d70ba61c0c73685530fba536c0ac89f70c2a4cc486289f523c227e2126c9e10e5a0cb43d08a0280eb129c18d815b00ea16cc3b2880320ca0932253c31b02b6189c300802300ea1d943ff88010fba3d6c25381f921a203fc088839502c612a43898bbf25661f3ca188583178a1ae48d68fe31772138482e8e4d175d12a6011944b1791129e03a831b02b608a203ac31b00e90cb60ad89d0849b008c5a692a516f908a60118b4d19f22e5a109d2db1d7d056e196815b0426129c0de824d251215f2109c4a902b6008c109822913b62dac2d987650dda0f547ff87ff10064c4435c87a50ff641940ac91450cca0c7c7c3830d15dd19961bf94ab06f908a6196821302b618a4227824d0d46091c332931d037a1b6c4e5915f0e1e1c4411483472a9e35ea109c15b04261c860118b9684270cb40d5815b0c4e18a4011824d0d46091c33281bd0db6457c11280ff11da23c44bc821319e22eba332c76510023d6c80181ed0046141c0b295d70a2a1ae4066847b242e19946c146a3862612a2332d0c712f117660118bc8895312a40ad84e9049a45c4389857d139606f22bec76510064194011922b16f913a622591ec89530cb4126815b00461d945cb88012006008c58e860103da2d942ec82090db6185c0668d8307a320c4394432d82b645c2126c02313da056e18b815a846b0ccc8c5415b862211a40ad832d088e4ab451083290e5a280c5898b8f049a09f470282351312035403c8d47223a3352196c15b0652056c396831b1746180440888012006454c4c4424d971e0f44589415b862e13a40ad844700460cb4510831b06221d9440088031eb61fec83290af0c5609341ea914523b612a4564894d1bb21e5c1278b0689530a84254424d900641945768967163201e488d818b049913a60ad8447062e0cb451089bb13b20f4c13e84a988d239ea17cc1050a7e57ca134c2690701093640587591002400c06a8a47242604b20adc469062e056a0c8c8012a05058618d896c82b72b6418d8adb00b61d94400880310163d6c3fd90650eb22bc41f48079223631a48578073240a2e643159357173501ce2a2937480b716cc300861d03da1c243d194350eca261c95386b90ffe20040ac816102b60354067837d0f6211cc812831f0e423cd42098665049a1a54351881f0e660be40c8807305e6016c2be84a909d21d0256dc96d0eca200481287ff0f6216cc30081ed0e12261c953919f0e42056435c837d063e104c170831112a52b6618d892506221c164f095031002400c2d886010e121e8c8a9870494cb05641c047418c1a1d024b8c5ff12e1251e2df8946820714e408143e18c224632092c3e1296502be09280ae88f311e453243c398e60b1a1aac35507852b4e7db9336938f271c916476f8c1e1dba38bc65d17f91a6e38b869a8aff17142bf4acd8e5e2f3224cc6d7093120de15b88369597420c7e44ac995be0c5c58e4ac584aa4792547c4751a892a06a7d903c94df1d747744a65890e4af2413c559104d17f61509048876313e41d845278bfa149a531c45516bd26362cc898c949f183c6484a478c1a384a50ec023143928fe1e990888427154c1094007800e04b2196c1ab065a4342510d3ed051a06a48f5469d88ca1a723f6c5c50fd9126624c8f60942f25e42a28bb88bb32d942ec4a15942e05944d54a1396f2008c527418d831a2862506c02314b502de22080b694031e0489249fd8a7e2ec24f9c94d0ed628aa4e6c76b12cd270e044811b00ce266a4dbc023151526be56680231429266ea8b9393077926564878bc8931708ec8b74987aaae53a239ec19f21691c164e2870516510b160ad82c4816f07b4384861d1fee5194a1a87ff1002065408f87b10e7a05a40af928108223cd405b9577032e449a4c1c5a727c51c3612a92af10890c8e21e81ed0e121ffc40087b1204a3cd4386903f0e420c8c76b45d9909607b42ec49198b7a324a2a7c3d31ffa1a3403e883d0f1a0aaa162c43d0ffe200c3d287b10ff641943868411058a45148ed83d51d7a2462239c4730a9e1d0239ec54d0c0a1cf23d9c5470a8a2e9224dc17d09351d8e10787628e0b1ecc35c86c30e0926060ac817d0d56407c31547058e0a18aa3b5c60d0ed6540a0d8c07b0a8e06c24bfd4ff228d25c6934950292df) (q (ReplayFast.packedGroup 6 0x44c08881ed29b6360a089c4792b7d043684180ed82d645c2039c16b004623b4039806f02d6008c0a58b4c80e70444076807501a217140b580231772035c011881110161d64300810d00e645045df40ed82d6044430088111002400c7ad811301da16c406881ed00ea067c27c884b031603341028159243a008c300881110061fec5be8aff18e616c48bf86b9021a48a48758bbf09163f9a0c5c517106211ec90c90ea822703b42d8807501a2171403781ed02d6180401183f102261fb44bc88111002202c8018f5b0eb2454c58e818b1b06151486381590efa01c49ba418b8c0213e4639884b0316004c76e8af92ae1062e6398bf518e641a4800410d8a7e0414ae540ed80de07b40b5927524f61762068c075031616fc011816b0222180440888012006200c3fd810d0b6203440f6819f280e03b45a687a120a2536c10485d902b22ee406686170ae215bc8c686b908f6497c37d8b75078247547e9410d804605ac08886011022200480188030fa21fec03a818b0b7e07b40f28547021a1e8482894db0412056406685d90c2e15c42b786b908f641f40fa918d2b12532c57a41f582b22bfc5df886329950796011816b175d062e037810d029720444008f5b03da441c93a410d82d60e54068c06f02d601d4300802301a2095c128885d11aa16bc409880110063d6c3fd810d24e6385c0be88de821b0fc41fd88c51ffa22a2068c0d102d601bc03a85bf210605f430080230296501c08686b9276e41847ce8119070203b42a3809c821b05ac086414b80ea05f42df83f102961ae49db90612341052e0b58075210604368be85d881a305ac0688111004605ac30089830c5e20048019153163a200c3e8807503da043495d8159175e23fc41586b928fa2bfa086c02302d604345dc4111804605ac0378978821b05ac01189830c0213e4425806f080e04444bc927b01da151c2ec8619021a412c8c680cd0092113c9e28ad2822305ac01189830c0218bc4008f5b09f2212c03a83f124f6043427585d92096400423d8f9b248e299489f410d82d601bc01186010c5e200c3e88801200625e48a98b1d175e2efc882850281db008c5d7409d87820fec8a7868d15fd0216978937080df07b40b58075033e008c11785b1013a02148aa818b02b201bc46e94fd11b251244009003041a4faa037d15502ea026cb178c71033e08bc9c685bf206e01ba042c075045e02141eb809d0b7e154c0b5819f0c4e180401180ed002e095c32688b911aa237425b93950a76169440186eb0ff6133c45493f72a7e2312076c075013a08bc04283d701121cdc0cf90371eca16fc2d881ed080e05ac3008023089e0e5c6508159039e0d8c086814b019a082c80188010c5a2ebc29d8bbe810b01d40cf822f013a4e342df840702d645bc0be80851672178c1034085845e1cf41e0817d210602142df80230c2a589c83092cb0d722354454857b11cd027603a822f02d6067c04e91550316056408880ed00462f1401181e5169a447c8d341e580462ee2076c09d00ea04440b58629080e08bc8aa819f06263e9c0118b1d18e21cc41e692c713fe03b2088c075013a067c117809b22aa171481b912b02f2044426e8fc70c8a128c26c411180ea02748aa962f06ea171404d822f0df20564203816b004613e442587d30212239c8af8206821331c4191409d821202740b580d107ae05ac0118bb90b62180431480230a6a18b44008f5b29ad04262038075045e067c1898fa702d6008c58e84f9109602740f686290e6204247ab80cd063203b2084c16b072903b630c83d126e64dba04ec16b013a008c476409d81da027403a819f045e40dc203816b040e178c2fa81f503fe41dc08481791009042603a816b080e027410385f3004608bc9fa81db21fa0f040888bb9178a18a40118535280e180497186b922be0422088c1110a6503b604e8075080e05ac07641098c02008c0848b7b175a2bf45de86ed2b2904260118709076e14243768bf681db08bc3148207089e07942f9810901da09368008730813b05ac01188ed00ea0c240ac816b01a21f4c0bc81e502260fc40cf822f206e18a40118fe5004a1634086956b0bc617cc2fa8533013a093439486b925de3d6c4008bb90a6a4a42126cbb723822eb204ec07503ca044c1848179033e08bc81b80252ad617d42f985e302b207b40b5860109f2146442580cd0fa6082c3b687eb0bb24bbc35c90ea80df1cdc2e4806f013a0e7c1264323813658bc8aa85c5033e08bc81b8f5f02f205cc1f88322879b3f841178207089e178c2f981f502124d94ab74323849a01ba184c19f045e40dc1f8811303ca076c939907685f317bc055423184ae44ba037c0251f8e01ba103c22f246d062e088852c82d71cb4103872d0c02062c224807502d607b4408880120060ff41e0831b04621e844c48e13079908c640888030ff6200480185b103da1804aac895d0dfe536c8a982f916d222fc45d8ae70d0e0c8a0b5c72d02d6081e224818b00ea4ef4184416b83da01d42248231033e180440888012006081c0ac81df0b7e18ac0b5927b16d111263968075031608c40cf83f9216a18ac78f844910061fec9de8b6f17461bb483683d3062e2bc2224c72d00ea08c40cf83f9216a18ac78f880120060c6c300927b1312454c1e6c31116650c2659f8b6f1a7e2e8a17ccb3b0f42) (ReplayFast.packedGroup 6 0x2e8c0af80cf016225b42d8946510061fec40090030ffe07a40cd81d1021a542c5b741d1847601d41fa9510833708ec03a84870b7e126c1fc817d062a29bc0cbc30f04e9057e07680cf80ea02c42df85b10c02057ca3280cf0ffe200408f9003245e26245c7816184760fd439a90b682bf015c56e80750162037e2df85b1019d02c60b080df0eca1ffc08f928502d2037c3b287ff023e4a1403a85b101be261c0ac861522fa1ae495380cd231a18743b287ff0ac2200c83287fb19f213e402b80b1063e057c0cb846906fa2a9455583d5086a14ec6364197955211a41be415f863e2ac4075c3ed06f9037e50185b100ea156c06f897f28c9037e02b89ac816316c44c381ed0c0220444009003041200c43ff87b122fa1b043848971082602c417080de819f261c8219434818b427c501409d8ed21d9203ac72d000d01be00a8ce6800f18ac59b8006803f1dd472085470a7e2d5c5a98f7116b5001e00f8b690c56169c300809d0c5e01d43ff811f003e01bc00390471675001e2d386010c5e200480181e901d6202c3ac88030ff606bc0118383117622fc08095eb0d8647348e4815902be48142c281970dee001c57383eb298a1eb45aa87330a8e3ad4067885880eb031400fc62b0b4e027400f807500ae180456e862f0ffe047c8238b8e80eb007c03783f900ea0cbc22281a3046a4a6c0ac8445208202740918057065e3c94960862b0b4e1804317882910021ae47ad837b227e0bb423d851b15ba07a495d8bda803f066c04e862b0b4e180431787ff023e411c300862b013a066c2d3862f1002400c10f801f06222c6200fc62b0b4e180431788011eb601bc1fc8075065e111400f941b1302221a0cdc06f00ea18ac2d380570c0218bc40187fb03360744361917f062e2a620e8c0571575066e2d3862f10023d6c1fc832f088a007ca0d819a82670f4c13e813280eb08145d181d100e9081604e862b0b4e1804317880100ea400c10f820506222c6a102c5a70c02473a0ffc46d03b5001e345868d0552001a0f2c62f0ffe047c86041d18c56169c30091cf013901d603a816980ae2b7203ac62b00ae49ec561406f8c56169c04e806f1e3e01d40e88169139e18a402b812304821b8c6e141d180de18ac2d3809d1e3e01d43ff811f03a2278203ac80320ca200480187ff023e07a40b2818f23a256dcaeb406f80de015c315807513462ab4283406f8c56169c02b86010c5e20047ad902503ca52b40378ac083cb015c50a816510e2269204ec72d0636027431592e7203202740dbc31b12b9031602b8ab0813b18ac04e831b018a06dc0f48f1f0ffe047c09a83f9088a068c11a872d110e0564af58988836f0c6c02b89408337540444340c5818a259c78f880320ca48ac49241698c563c7c401906510023d6c3ff811f03d218040b4818b02ca42bc0dc8b8e83173c744ec4169888a05a203ac62b00ae062c2228074831718ac02b860102d201d603a86c30a0e26b20b4c62b0b4e0cbc81783ed20f64eec79b862f10023d6c00f8e172836221c9bf804b0522060c0d38fec818b169c30080c51eb643b2062c32f088a0fb483d90411f32385a00fc3ed065e385c2229041018a1a2400f8c1e80eb015c03a41359e3a259a088cacf0701043608f8b34813b02740b040ed80ae2b0a04ec72d0c560c6c04e86c3131101be03789aa813b3d3c4c440899e3a257a03aca1513562ae41ea931080df07b46ae4057804601d40b5805700de0d8c04481f90b7e154c0cf862711e223b40768b4d0b6220443898fe3100613c477087fb0d721b5c368925f0cb216045be408981120d8c0fc807500ae16fc0b58627004623b40768bbf1022185c3898fe30a7e1ffc40084e10fba1f5c6a18baf02262ee406b81b708f615bc0ac8e3a811302241b1807500ae05ac01188ed03c901be03a810d00af015c0b58023178a2cdc5a64057804605ac03780ed013a2044405875910021f5c0918075172e2f140fc8057177e23845dc8a1701ae05a407f811107f62f8c1868baf163a11f48e081351e36056403884e1246614ca088c06f02d6008c5cb8057177e07e4470816901fe2ee4408880b0eb204441028bae82d305ac0118123142e062c281820a80af041429f802302d601bc5cb9289280e2df447788eb1022202c3ac88010fae1ffc3ee8075035e062c57f81690d721af436389b51772035c0db8527235a49ac097850b09021a4c33d874300ad05a62a6802302d623bc475881110061fec4008f5b0ffe1f742d88075033e20a437d86f7243e05640b4815f0cc248745d787f30d0a066c1c483b6831705ac011806f172e4a245be881110061fec2d8917f10c21ae44da8bb8813b03b4011860100ea05ac037819f11e223b45cb8979031607e443a9289045e40dc1918bbf03fe41dca03809d175d0ede72685d309ca139c2a8436380de05ac390432d86de0da476e426982f209a2184c32d09664522106d203092d082e30080232be22c72102c86101fe3d0a0ffc19f045e35320fac3f1065e08d494d41e592f207e40cf822f206e215c9c68f652ad60d8c012809910ea0ffa04ec53b02f202740ed418b972e44a44bc414b8c023d42088c02315fe43d48d88bb881a343e4a1340738a7e0414aae406f83da05ac300802300de0344039811110ba2044a6d880111b2400c39a9330822301cc068816b00ea)))) (q (q (ReplayFast.packedGroup 6 0x4be1bd83790d7205646f6409d84823db421840938e360c440978093003e28bc3d08a2c8127088c09783830622024c319809d1471024e09783111472088c1f9812f070611141888093013b204440090030712027458b81631341088e097838306222b7c1919183067a3c54138899d26e615d42df85bd008e185451c8223063618a4120881506f90e0e188832b82d628e2191c12f0c5211a418d831115be0c8c12083831c090c8e2a985bf08da068c18d831115be495c6ed8ee512a24f3460d4093834653c42df871b06464d140ac8093071109ce21c80f8825f1c6c097838d06560c5c188902b088a0cf41388273001218f4148846b0a390cae1c690d101fe05ac195893903f2189c2a983112ac229ec30a83d726de336c441932d092a3cf21ebc0c3251e3dac2fb438d862e11a418d846d071a063c1f583d6831f18a41208a2b031e267a1f5c46d0e360b1a1c6c3110c520e3407c83eb04820fe6188843110920c1a1f5c38d08da0f5e18885bf067a03e4218438d88da0e321dac48909ad0e3638d82c706220e349988d5b23fa4a621c6c71b058e02a47848ee2858f185422295170aa60c440d185bf071a507cb1382c7088a068c92b81df06224fa4a17957b0b360ed48fe83d19a76108420f8920879b3e342b943b780562aba1c4c6ab221e433c54d438387be26f2111ca9f162a088c4e0437d923e512c4a743638d2619a21add1c307750c8e594814b12a502760f48b17013a2712187c17b299d0a36187828c862b28ac50c8a510c4229ca097c01f025d0c3e50c844114b507f60fe82cb20350b1630a8170851b296c4cf94f7143108ee0808105142108d6522805716cd082e2df8fa926aa510c0b84209834653c4197904110ea38a48e38ac4840b025449a41e587d2481488d41d184fa04146cb419b898e0b620cbc0912899055e0ba8156825f04bc52d4195870205541bd4051815210749288050832339ec76383011da1063e1f48e0483171bb4acc41699e8247e20b0c58d0b42078a099c6fd107a1e340994135803e0252097c7a1148904361b8940e81db18ac5158075152e2b9489e89b881d70a3c1468649002a0d0a06fc35b0a8a15044be40d180f204ba062c4ab13f502de1a195408127400c0c8405b83d2007c03a805b02fa0c44067809320e6540c3ff811f018a467409a876b016d024e03a805b07f20c4400f80cf0636024a067c3f902fa49cc2df832f258219443be83791c5a0b3c5f5409382fa16fc0f480890d7216c4a8188030ff6024c062c1e9139a2c62049d17f13e62b7a044c38101120df202dc0c500b607a404940c588d2016c0f480570c521dfc18d8317048238141f48c60816f110c58c40b193e25112049d469031502261b5960480b7007c222832f07da41041da95031002400c7cc950f06f100c623b82ce803f00c40b480890062016c04980b10b6202dc18d80c5087e007c4ad40b796ae10fc5c140b1811207b4018805b0b622f6c05880d1131102c6018805b011218045ed85b1016201d40b08ccf20062f4c4009030812702dc05880890062016c2d8881101261ffc08f922f17060316a1b8964816f02c403a916f04760224018805b17b62a144c440b1811200c4062409387f201d40be85bf012608ec839908d14de3e749db86dd032d02265d18031806202c404480570f422ac2018c0b10e1207b4044805b00ea015c2d8917d12e2540c4c386b90ffe20040ac87b120064b3c05b803107f24edc1c0837d1f3a0c7c846841305c20c4449d40318b62261ca81880120064b3c018861d0c021ffc239917d0d761b043848971019e13ec2808c7b0e81033e0f68057112a26a41628ab4816f02c438489712a06200480192cf03da1ffc3d8917d0d7216c44c3815901d60c7c20982e11e6a015c06740b181da022606f81af0162022403a855b00ae02dca8187a129fe389c0ca40b780ea06bc2ad8383229502c603a80b10b7e02240f4805b016e540c0c787ff021a34fc18d814b12bd02de03a80b10b7e016c1fa95031002400c3558b9b016e056411d90b6831f2cf469f8b6c816f052c4b6408981be02240d780750ab625fca814089816e07a430085b12a061ffc08f831b03ca022205bc0df035e0d240f4805b00ea0e0c8b7823b031e066ca6d886910ca02da0cdc383035e0d2447c88fb016d063e03a80df02fa16fc3be807122de08ec02d8b9b2a06202c3ac896d0a8a035c90d40b78b6202da06fc0b10e1207a402d80df289e427c18889c481bf427c4fb40b1816220444008dd900ae278489280cf86221e02058cb9b00b7037c5d180df019e02c403a861500b607a43008811219e1ffc400918120062e74968820880b7037c02d8b3e81bf063c067c0571586015c56e80cf01be01d2067c05b016201d430a80570ac21e84554896b1345016e02d8ba3019e063e6c580b0819f05a402dc05b00ea185487186b9016218040c7917d019e02c402d80751022200c3e8818f0b6216fc30a817d0ade11ec3be80710336151c2648583137d066e02d807502fa185487186b9266245f45cc418f80ea05f430a85bf0ade11ec99890e30d72015c8be8abf1022151c40191430d1a0c5c548405b8162016c0c780c502be277a0c7c16900b702c402d81e900ae0c443b58a010e09016e05880ed08d2015c02d89ac82bf16cc0c79258819f16c40f240b1819e) (ReplayFast.packedGroup 6 0x188c31385810c9a191c008908307860b4c08e8fe901f2032c04990b708c6321c1028c29024e3022049c6f10c9a192c32481a302ea51dc9ec408d806212b42bf85530b7e068c8c785810c4e114408e8c071852309c30140318c92420c018808d013a024c07b8157068a01bc097919282af055c04990830c2e023410586f10c9a192c00881a30b7e154c38992ed02b60ea420a808905e2169405f8fa482b71c4c378864b01620a2c25a80890b4903de0ab86f10c9600440d185bf0aa6189c2d284b501ee1c4c976844b016103de00881a30aa616fc37886270b4a12d4018808d014a024c84185810c9251dc1a280f703c1055e04e808d00620c7207bc39724b9024e018809d03461bc404983bf0aa616fc2c08d550b32189c1dc8c3f180e04bc61c4093813a0234018831d01ee0e7c04e86f10c9a192c00881a30b7e154c04485a5096a024c7dc914908a1024e00881a30aa616fc37880f7073e027404485a5096a19343258157004a07f4228864d0c9600440d185530b7e1bc42d284b5004a02348418617041618f40ad82f1017e54a4392809282b7191c00881a30b7e185c175954f1f86400411281cb167103de04e808d00621bc432586490c7a00440d185bf0aa60eec7f685e927920c740ab80cf958a406a04ec08d00621bc43248011034616fc84183f5019e118c04e92c906b64992067c3f5011a00c42df86f108da4fa204ec4631e324992046c30d0e5600c41fb86f103460a1c1dd80772106466414a808d011215c456585bf0e4a09fc9b788d315910236018864b0c9a0a1c56583f7057e023437881a3077601dc8419199052a16fc2a985810c9218f4008861702ea51dc0e480250e26105c04495a30bee13bc24f8d3b159203dc0118523146502262cc868280630c6439690830c2e082c0d185bf0aa616043788647002200c42b88b3926b20224392809d0b321a0430b855306263a3c9b78cdf146a28dc518853b101d02760d185a50bca4002044c147028a4452018c1752106185c10586470c7a00442a983130112127c01881710e4a027460080dd18a6312a04ecbcb079d024e24f817081131bc4326864b1f02009414594a2810b021471c82fd1b21021618182f71b25007e54980231409004604281a30aa616fc04986f10b02191c841800f0022185c044932f26aa05ec24c83f507ee15c436880cf1fae002c243801f0c2e154c178872505b217dc2db809c810b154c2df81a30016003c00884870c2e4cbc9aa817b093215c436880cf003e024ca0f800922c217dc042852f02824dea042c5530b7e002430b817b0ae2420c067800f09321b44008865926aa1a4404281a301120fd41fb80931fae002c24382db202e507c38d83130e56046c0b193af0046056c10787071915058e0b18d131e16399c7c58f0c82c732b472d866304c21e2439f86a11df102162a990830b7e068c30b808926aa0fd41fb80931fae405c45585530b7e068c005800f0022121c30b932f26aa05ec24c85710da2033c00f90ab01120fdc04983f5283e00348418163046608bc7eb816b010a008c2e8416b8c2e154c7f3815d0bee07e410d9498810b021445641638c2e068c04483f5283e04bc18980ce803f007c32c869905e1056e30b81a301120fd4a0f812f8e56091206fc5b1111d033e30b90ab034616fc04483f707ea4d549979017090e420c3958031213a033c4668a1f15f62bd457980db0a82359a067c0df00463ebc011825b198e396c06784c51749037e522825b198e396c06784c514d5033e6a08e5f0a02396a049c617034602241fb83f5283e188c31386170b7e4d54997824506263004018ccdf1471007e323858109ed001e3968007003e04ba003c31b088a024c1f6832f208241ec00391f50d721b6c7cc862b2a120de2003c44501260fb419790cb20820c4483d92ad2a1a3c9429992c1205e00c43148b33000e09048fa86b91f320de40ac88290c564eac0bf8a8d1eda146426a846701be34e2003c311012600c406780071519024e3968093025f00c4546409380620c44194872d00ae18a4097824100ea00c4188831716d211a470283f904e6024a097c03106220ca4396831700ea11b418883f5058e03e41fc409d883e0efa049cc370aa641bc72c8de11ab615a41a591fd07a2380a044c5bf061d00c618d8089006218ac78f880320ca1fec38d80071272267c18b86c303ca28aa044c1a3006218ac36180310c5602242d3871b000e20a40ac809d07da466a044c0310c561c6c78f88011eb61b8c3618829243e056423d846d168900c618d831700620c44195803101261c6c1888629025e40bc96083cd011104be2ff871b0622007c5178a07125216c48e7408986222b7c1f68445205e033c83d9041065e4b0412087fd1eda4a3c47b93ab219614cc28d84d5015203dc6f28e0b054632f2018c31b012600c418892ad02d6056c4cf9503100641943e88801204a16c404e8a5b286629ec35c861520ba24e40d88a728063024c044812f0062262c1464089862e024c1f68311031e068c2df817d02c6078404486dd17d5063e049812f07da063a0b1c093025e00c41f6817d070216c435c809da86a296a018c44513e200c4960832f07da1c6c18880cf205e0f341bc817f063611148208629013904be04983ed0e360c4400f8445205e0cbc96089f1025e15cc1e68475059d)) (q (ReplayFast.packedGroup 6 0x80601193071976267c5288a5b0b7221b487886b9040256d4544405b921e101c140802304aa43440d580c3022a016c2a985bb024a2774011899f148a16e4362888f08c21bac2c287bf22f241943b08fee824b0e0c36e83c280b7174c2eb86c321a2045422581f9004609544cf8125214229140ac84e9065e4c5c02d82cd21663c940ba8a2b06b64e74136820d104a0dfc13585990cda50ec8228a728baf008c41945d380462a222e8c405065e100a2e4c6d52bf516de2e190210c72372c78b85df298d16ce02b8a1e8b4f02e403380248b370cf421545998b1e529a2c0c5891125016e197805a8aff11540c6457d865e0fc41bc457b96f2015c524457592ea015c4974035806a24fc051403580ba24f200cc4bf006a198400c41c98392091a00cc4ff00310efe22583be886704bc21993ce8ac705942b18f5521b115ce5ca802314b110f621e8b948adf406c214844b1b9d15ae53e89991a3e28f22b4c38d04490d2e98b91b5089d06a632384ed0695039e1898319088e039c0d488532b4d06a618c81a5888e145a073c319088e09440d481a501cd0ce6a2d833904fd152e02b8bc686ef0ddc2a591a48827198425f867720fd0b6e33084c30bf903ce16d80f287f30b6c20942d785b60b5a02dc3f900b5158616d8b248aa30b6c9b643d785b60f5a018c03100b50826104805a841b083402d43f587ea016a058c0b100b50c46188805a89d30b6c274454185b64882109c2db0425102e16d840a837f0b6c0df453f922e016a29dc2db109114d616d888a8a5b0b6c3db452785b64ca228ec2db1105142e16d8bea8a130b6c615450785b61eaa281c2db23f913ee16d871889ef1a6c02d43cf879e016a278d1c700b50ef61de805a89cf0b6c5e544e585b6415a270c2db2c39137e16d8e8e89af0b6c2b544cf85b63d6219fc2db067d132616d8c2c898f0b6c6bc44b785b623da254c2db10bd129e16d948a89370b6c66d449985b6325a24bc2db0f99121e16d918289030b6c943438b8716016a23fc2db2a5911e616d928e88ef0b6c97c4475a646016a072c0e500b511ce16d8c4088d70b6c930446785b64f0a231c2db25f5115e16d919888930b6c7ea444785b63e32222c2db0ff9110616d8f6a84db09b402d42ef85de016a078c0f100b50ba6174805a85d70bac02d42cd859a016a074c0e900b5099e133805a84eb0b6c13a427185b609c218ec2db06390b4616d82d086270c4c02d430d861a016a07dc2db01f509be137805a86170c2c02d42cb8596016a21cc1ab231d03be077805a886b10bc34e40f3910603cc19e80bd08511096ad28024882705140df43d393720f545754075927201d44a583d312c50ede188805b05ae0eda204cecf0dea3bf21fec58d0b42167c88843ed888a0fb48208f9920f50fe613383ef06f100c623b8030841311dc104430988ee0c221fac4772a510fce23b935c816311dc05843eb88ee1c32142c47705090f4623b874c879f11dc22b43cd88ee18c20aec47702b90f1e23b8854878711dc21243bd88ee11fa1dcc47729810e3623b91bc871711dc1e3435f88ee0d7a1c4c4772a850e1623b9570870711dcaa6437d88ee23d21adc4771b8d0d6623b881a81cb11dc072434f88ee3e221a5c47724110cf623b8fb8865711dc99e432988ee137a191c47722c10c3e23b907685e311dc86942d388ee4352167c47711d10b1e23b8f66858711dc422428d88ee3da213fc4770cb1009623b802484e70bfc67f4261869e41bc6fb8e5884470a9c6ef40e788ee039a102cac70046283a0fec2ef1f19079617782af1855063e12a8257031d06c60118878831f07e480d401d803a23b4011888c803b0c4402d818f04aa095c2328251003a06c40f28e4b05be501200ec47704aa095c21186570ca60944010800f003a094c32281fd08d20d6447488c3070a0e2a0fec25504ae094c73b41e58362063c12a825708460944204846906b106c60c7825504a2095c74f8e49069611a4750418f8636007400b885b031e22dc9a78445088e22d44488117020206c413e8317114d06c61298d98831f0c4402d825504a2003c1298017058639cc7248317114e09f414b8299116a3a844578ce282f71784993417588ee095495741719fbe51dc35a872882d711b47184163897e34320abc2f126de016a097cac308762e5a02dc1631472016c1e2805b1472008c58e8057025e2a6c3968a3900462c740038057153a34fc599412f9472008c58e80071632424451c405b825e2cc451c805702ae2a8c0118b1d00b62cca0b1c1571471056e901956882af008cafa412f91a6490a07cc4d109a6169207bcda11b5a1bd46d9409d976a008c53b4093804629d2046c6d7092619ca044c3a3073a108a03bc8a9004621f2018c25525a9004600881a30b7e154c325864d0de200c48c785e70bd20234976809300ee0fdc04e80cf059600941458088819f10a41cb901a813b12b404e4077812600c4256807715960274143809f057d01de04680110062154c2df81a3231e179c976809300ee17a4378864b0c9218f406783a9011101de25686f10c96068c03b83bd051602c404ec57f0639024e04685530b7e068c018918f0bd2179c31186f10c7a004484183f518d6001c222807708520ef49d68c8318ee2c441828c1c811b00c40468ccf000e0fd418885530b7e068c8c785e90bca) (q (ReplayFast.packedGroup 6 0x2ebc39781230c062efc08e853d1b550bc6091872f047e3e0c178830d061212f44f686c30ac629a2178c23f232a093c054811d0c06085465242939b3a36c46d782df1b2a0abc17b8d98850336741408daf05be3652140c2bb04f2136212dca7d0a7a29b2127c023016a1cac5158a8d133e16e412d8281049e2a2436186050fc21ef47ad8b210abd093e2e086230aa6529412783b52662417452885a10b3e0dbc88842818046096c515899f14e601fc3468d0084b70a04054825b06250a060388023133e28ac30891950526480c20e8f4915060a042bf81b51e750a060118a5b1ee6434414089388527008c3958a8d080e267c05a825b05e20a4a184ca630afd0bc633c802314b643cc3de9025062621c405494a515110a4e12d88cd07c63b2c90180230626516476891b105e2368212dc61104b60a4c0a2957907f10bc62908a8284b7184422385170a2613bc1fc40b585e202d41d8825b131e286c1f4872f080a393c3e28ecd1d9e1f041718c4d1aad096e1d880b505e21cbc45884051c9e096c51540b585e21cac18888b1080a02d428b8309062b0e545224309861234543368fa129250c261c79541030a05549a340b58e560bc4188840506120c5424481850dc60e3c52286e3030a008c0de8b4b01690c56189831107620c541ad86c9123a01fc49143b18c5202521adc31302620c5618980a9062210144588cec86130bc4189830901520c4420288b109f218a404a8ecb1c9e3b24676866b0fc61b242608eee8613184428985eb0626188c2e081f485e33ea4169853f062621cc28b42d39f52154428b422984520072001ce811a8e365c73f8e8300063a12149c51908f24dba10ac45b0c85083662d8c7f05be31220fac4d909aa46242cf886e83cf184423c851303ce02f40f7c04910d5079e23c91348233046449c4193862a2ee2092c72b024905fe5eb85431751059e5db85431759049602886e300b61cbc092815d0466061420840b5880a22c405a412580b601443978192816b37441c78167147501460ae805b0c4618a42a9860f0b761cac7c1872f0466079c0f780b523de04940fa81ab0b4a1bbc5278d5b1aee0b5416c90d102fe0c349a180511a2a5044458839d078a297c52e8a1f0d1a3b620fac72b02ba049405a91ef1f0608cc9a485312a9e05fe295853104423c92092c0b523de16ec307815d03ce07bc7c182330e5e154c02d862304aa05fc29880c3022a4decaa783d7043a0884178838306b60494792931718b24ce41b68fd107e61244021830d12f207d4465829c83eb287c5798af5136626c484b417f8b76183c12a8e2d02ee05fc1f98530816b16ec307815d03ce3e0c119872f0e56016c12a85a10b3e12cc25584b103ea17c423c86990a5213cc7e191eb21a21054149820d05e202d4716827e841b1e64200830d0c5208543b78309078a287a0fac4b1095612cc2cf85a10c1e05747c182330e5e1cac2a9805b0c4618a412a81f5041a07e420d85f7045a1a5c220842105d20c3441280a9077e100c169821515fe0c26346829c842b0f1452e420d85b21a5c9be852e83eb0954005801b018619fa0f3c60f04aa13ac289939b273a125437483090d2e0b1c3aa853f05b105760ae84eb03ce004ca9941e789d63224297415d80b61cbc0fa8bc500b61cbc534872f031a1cbc02d89790e5e08342e1860f03de016c5dc80d70202057418a8d6682bb016c397820d03ce0ec42a985c30c460954a088be3208a123c8bc930f011e3b9457f815d1912349413e8b7c83eb1cbc395805b179216ac2ad81e7041a170c397872b00b62454361818d14d22ee44bc81010fd207a406b8b4d272e57140ac8b97076210ec3f3811f230a08545be842f03e910ee36185ab0abe2a8423d9045175d0ec60c6897902022ee40d181c30342114c5be94111912110c18a8db483cf1cbc02d89791f061cbc02d8bc50e5e1cac02d8bc90e5e016c5dc86c30b5608342e186390bbe1cbc02d843b1416079c3b383b11b6e2a9c4938abd10ea504404b91df08ab01740ba443b8d8616ac53481e901ae4e5c1d88159175e4fc464491de841b10ec02d872f047e1cac18688e3047e3e0c25e89790186504c73c94872822127410686c308aa2b1c52f901313c9115618a852288771cbc11f843b0186238a21dc4792a6510465e48a69178a49dc5a643158a862eba106cbad176e2f0c4bb8afd10ce3042100cf4300de19fa02dc20d0186016c18a8201290e504408b806923de0b54a86830d05d211540118a731b0624e4515854311550c5618a83e08403016c106814104010f0e0118a4486c3177c92a4315841a016c061831509d654cc09c93da862b083402d80c31cf204e410042cd804611544968a8685831a4c27e87f8841b0834142c4790a5d08361068fc30a5d083629886230b260c3418984ab0e56016c22a852f11c608fc1068285082a0ff41f88912850b0834792832f122509ae011845512220632106c0230629080622a88d0836b115421d818c80b71cac9ea802300b6170c119819f24da161c31c8f832506177c92a85b706c206d449c826b14e6172c6dd41b5804626145eb8a6d0a8618ea02dd3d5004624e4487805b0cf208040d5867904023f0c9ce8023058209544cf8a5b07ce1c2485687bb0f7a1efc3d8902520ca104443885cd151240fcaad86b902b239140da82850ec1) (ReplayFast.packedGroup 6 0x144c05a80a9119a21cca838049094249141bf87c50c8219f2010c5f3061a211c007c1ef0a25000e089926d0006003c0118761022649b407f80030042048c03c830d03ce36bc6558d9d0576102c17082df1a4501e6007811324da093a010c00f01fe46c401181051505003e07f91b10006044c397926d0042003c67f8079020a36aa03ccba700f6279a007c02102261cbc936800301fe048c007813102520c340f382928043044c9368003024602a490180a305760c3428e81e702ad003e07f8123001e0c340f387d91a0a32ac157830319ad003e089872f01fe46c4001863724da1844007835b175e14f42b689e6801f068c1ad40038b82000c005800e8007044c07f80030e5e048c18e85c1032e1844010808500f2149c7a4872b24da188c43584ef03ee144cadf848b270202ac106849701a61b8c140877302521f6415e81050ad5034e397872b18860af41f793050b4212b416182c7089d02ae089872b0e5e49b4001812301fe0c742e081970c220084042886b09de56fc9c08513091607dc03c8527019a3d243118259057212640f29305064a1684256849705860b1c27d842f28ae03dc354845d0f7a1e445a782e4810b1cac42385171062055ca12848b091a094424c8279004a4c141bb859f095a0ce203cc0030b82048c03c84ef001e21aa03cc0230006044c397926d0c22144cadf847b037a27b40b280d4804311e428c951f1ed9000e395811324da0c3405a853f0b8203fc0918623001e000c86881ab00f2034c01082ef0782056a03cc553253212240fa40218226000c0d580ff21a2170429f800f0e561cbc936830d016a048c31180d305de3db40ad8177010a07d403c848b0042195c36f818306fd02162c98557036613541bf848b0dbd01e60d58f49024610e40fa848b015602841618291004a10bc8d28159010a008c466845f133e1efc03c914c810b12f404289932142299a042c4bd040622ac64a836303a2148417b808511e60a9c6cf420397de2bf439189b283a322ac64a83630a42021465482a71b3502ae9bf80ab06fe1bbc36f41778356095c1cb839d07a20be4161415b8452056c621837909160cc4a46415b83664dfc567925107fa1372069c623226a145c41885eb09da3f0c0ab8a8f23ee0ccc37783732221000e2e0853f001e1cac089872f24da0c3405a80ff1e92048c27c8403101a05dc00a8017095e034c26a93b10912122c9bf8c4310e644d42f580ab28de093c25e800316fa056c0e8836282b703fc7a481130e5e1cac1848bef020a369a001ca1f149209f4001400f801e00340ad4177861a044c397872b24da203420180b50a7e03fc2e081230c22188c05084d909ba53d423d848b0b42167c2c984ad04520b0c012821b089e0d2c19a83cd02b20a342fc82eb05d21ae416e81770046233403c899e82ef12f4a0388d7244a181c533412d837a295a07fc203061a080c29f81130442086410e872f24da048c31180b504de09ac07882ef1eda18dc096813101fe154c3ce8fd905e601dc1ad83f3022a0d640bb8383234a46d41b4880d1dbe33ba179cc9505e6332468683b185363362179c30105f63342096cf71105a137207fc11302461cac397926d040609bc13580f11eda0bbc06680b50442086407f8131025a0bcc1d887f5034622aa1d8c6110e56233ca5c94790c8a108c19a83f286b7044c184853d16090c26397926d049e2bda0d1c1130e561cbc93681a30a7a093c1ad83630979068e089872b0e5e49b40d1824f06b612f418489e286c7250c4f3830987d238ca179c7511eb628ac01181bd15fa42bc4d9426fa4061072135c83102260864091861104d617044c684dc84d7080c089872f24da08841358517043208740988f9b226a16ec089872f24da02d4137825109da17ac41881230c22188c174879d131a3dbc17991650de209fa179c403101a338466a82f319dd09ae89a84ed0c224634089872f24da02d429f812302ae0954ab382d91e4a0cbc2e8826b02620b76397926d016a0d2427c880d19ee326c6628cf500660d8a135c5c12ad1080e089872f24da048c30883b108d6080c20e81a504d6055c16e82550c8e193c54042dd88d611240ab426b824611ac28c8f9709da09ac098c123042a008c098426b85aa0b72101c12302260ec4235821904420c2413586110c6e145c28c84ef08f2046c0ab81971f35035606a82031eaa14521d8c26b072b048caa3435b94c214f452e430984d6048caa385530e5e048c308862308d60c242fb84ed06b610a40ab84e1088e359415786a701aa35241798d5086b7154c31184de8613048c235883084d713ac091861104d60f84178c0490a2509ae275861108d61462089c113024618448c684eb21b646c201ac4eb0c2200d2124c3490789068e53880231759044e0d181130e561cbc5e441a38e56243c089c123023a1cbc1788113004608ec135818d15065064a5b8a5b14a221d4197835b00461cbc0c694b714a20fc40d1888d036a170c311853f09e200941868a2b07ca3d4c6108da314e6444413693c727f5044e091872f0c060bc408e8309031a29a4397872b03d223b40898bc50b561b0c3b383950a7e0922136c08f24060092124cb4d178a23b427c8db3202236bc0ac84751b621a4c1248d9504da54c4a2a836d1dba211ca008024872b1cbc091835b83ce0a4c18e43098e5e))))) (q (q (q (ReplayFast.packedGroup 6 0x9ac73a829919c909ae153829b19a109a61348e9105323432134c2a70761096e12d8e6483df09a467e81ef1de909a669484ff1a0e32c42ae8bd684b738fc1508cc8849f201c77f4241848a10c2118c247086108a61bd800684130f6c1ef83c915d1081e65982a91bcd080e12281ff8b662bea0f2c7b3184506ceabe854726c505b612d8984829f0a7c1548cc281c73b3c07182e11d41038e1018d4e81b70d34a4940c18c06008c2e7404b80ba009201cc1f701b600e415d81452af621ca01cc0db05de00e4025858108c6162a025c0db0366012c01c855303ee3e6c63c8bf3018231f426189ee81b7012c2a981f71f36154c2f585dd0a36081a025c5530ab2036c02580db0aa607dc7cd814f06da038a0a7c55303ee3e6c071866f2515012e025836b030d036e63f85eb0bba154c0fb8f9b029e146c2f680db055e3e6462d824102da52043948c0318f20abca4083110a0a08c43618c8482db3e6462d82410bd617742a981f71f36146c01c81e502da300a0f2cf99055e00e40fb81b7056605249ff416d8622154c0fb8f9b0b02079463c80c102d907962a981f71f36008c2c08c7901821c7a06dc0db0b2a165c01c83bb0bd617742a981f71f36053c28d8c5518c6319c1c38c0318f22fcc2828b7f098631f206dc0db00720aeca40858a81b717ac2ee855303ee3e6c0a7851b0072036c15d82090cde142c63c83110b2a165c1dd8c030a0a319c6318c5503ca0e1c11441e59446297c1e58a4a81b7053c601814f0bd617742a981f71f36146c06d80390182177418885810bd6154c0fb8f9b0a3631e428289970046279206dc0390b0216542cb83bb18aa318c63383870182154c0fb8f9b1322275c3b880db1815053e177814f08c6321401c854918cd053e17780470072154c0fb8f9b0b2a165c63380e318f2318c63e866f28aa522423b81e51e422fcc06083bb18aa130c1c389d4807307fc1778047093631fc0ff82ef0572011c13a863f0aa20d9412782d718b612a4a2a855303ee3e6c0718c8518c630bc63e8c25029e31e41aa8039035e1fbc5f9403988e200e4242873b0f91093e2f785ed01ba10aa0ffc24f0aa615640ff8df1041107fe2ab855303fd093e1b88373041317742a981f71f3617ac28d820883ef093c0fb85531c5617ac2ee81fd0a31086e2c985950435093e2c9858905761372120cc7f05c2300a11ac003048d08c65db802314f108a60118b7284371a0c62842098aa6038c103cbd7040e120c60a42079806141463c41ff8cde1b920fbc5930b1213520fac3c313910656076819502aa550400341919a7a34bc1a98d3082734b5c00340f386fe398c00340ed87020e3c003404586360114079846508da0c441c9851d01da04e4a3d91b08273132409c932481db11b40ff40759bfe389417e8d88808b1cb439780f300ea1194236846906220c5c2638e3106220e4c23c80bd099203747b68503264a18fc0248045088a144c6ed8615188603b20b0d52f059d04e623c825508ce030c04181f51e5a00242d0852b1cd103ce03a846d08620c4203ac46508da11a439783170636064403a8311088e07dc284804728aa03cc31f83b680eb0c4418b844700e2136418d8e0908e614ec28b83ed040e381403a83d30fee1b2406d805718c234da03ac31706360c44239853b07da11e40b08ee71fea14ac03a813918c22a546c4420780e23c220f7c0710a0204ac17f897a832307fc0c883111c123e64223820709b2213c13981ef1289081e188853b08e60fb47cc8251008207d470d88510e8906467cc819084073b3c1708d5683ff0c1c18840f384a20c44079817b072507de49b831083eb3cb42aa838c83df3404676829f19ad079e43780a083a31e9c6d741bb9dfa340c1548ece836f20dca17804102ad04d637194290c82293a07ec479083603ae23c847f01fa0b4204ac3c31475001e18a872f026a025411a8007062a06dc0918317086a0c4421180eb05ea504c138846b02ad04d618a872d0269025618a8469062a11b40dd8094808b00f402281da83770c540dd81b702463db401e804503fd04d618a8135148906ee11a81b70246090418a8311000e025405e82d50c7e120418b8507062a0c5c2348ddb15cd025618a831108620c5c29d4007862a1cbc18a8007012906de0db8314812b025452041a980060e4a0d1c63f035105de1f88208819f1c4c067415b8636081a09cc52d05d1044e01782da81ff007419540f782723eaa01dc03b25d5035612985a681a70fec13440b584620072055d2730039028e12b86b104fd0216143873880f727c41e7407982fa172430785c31646251ca3583790efa41c201ac2c709ea09fa010c5e12131000e001872b0e5e2652001c035004206bc308807b00061cbc5348aff0c1a0fa403c8ad11ee6587c5d781bb097901e61f48a690b7206bc30891231236056425e93310b7615b45d74003806a000c03c407b806a000c18c80798e5e25e201ac021035e00d418c824e806b008c001893880431cbc0108023000600d49ac8938806b1cbc4848021800627b49ac89788007044c397926d004227b40108003232a044c397926d175e4654091807b1c3232e429e8035177d0086089926d000600848ca812311b601e4440890880f300d4aa440218226000c8108591044a07dc2f993e52542227c8ca8f8324da048c3088021108e) (ReplayFast.packedGroup 6 0x198c33b80330f121ee4347840900da3c02019ce5f04be098c01984d71ad5020602e8e5f06920c841ab801d1bae00fc0aa81750096055a036c4b9097e103477a402d9cbe00b477c8efd0cc61eba017ce8d05ee3ab2016ce5f005a3be400c80011dfa198c33b82a7098a1a3c40b87830f9655d41a48045063a01b4756815705ee02e474682b5005e3b3a036cefd000231fc64080c30892119c23c863f0c9e003404181f907ae1c9c373855b0ace121477a402f86ae140c6eb4019805e36bc0368018805f020468180191b5e01141b182b7005d020600c8daf0002011403683931b5e000477c91b1025214844b98023126501b617580ae8033397c00c815680cf12e4206401984aa36bc6b580011df2049c29080671a063bf400c8ef5008601b476782a506063a3415b8201129101b6021800118fe320415e8f850402252414d8e8d1dca134ca1740679b5e3be46b58efd0cc619dc15384c50d95014e1818dae805f0c0c74640018002039c68180531dea3be4260831b09b200bc09d8d6b09fe2e940118a6a805f00bc18c80671dfe0a4432380531dfa3bd477c81231b5e148400c8d6b05fa0374756406781ce340c0298ef51df2130401780671b5e01b418c812306360c4c77e84d91dfe14c4290801916062e9c15382a9060a0b9a029c0e71a0600bc18c80010246026477e831303fa04ec72f8daf1df200b4153866300a6131404087490f721a3c33a84e5052102be17e8eac81333bf40178319013236bc1898447096e055a04cc0e71a063be42628d6b00520c6409180530626111c72f82a70cc602043678efe805f3a340178d03027e36bc1818efe805f00bc1508efc805f0c6401780991dfa131477c402f805e00b40148ef51cbe07f46b5409980aa0c6409180810e921ee477e811303e217f417c8ef51cbe197c0278fa91e020dcc735953c800302bc0738d030132397c77c800302463bfc77e8677098a0a9c33182310d1e06bc00040af8132397c0738d03005a0c4c77c800309f2048c02281431ad6055c18c8efd098a0a9c33185fd03fe3a3401184b7015e36ba0a1c0e71a06026472f8ef900060c6409d8eff236236bc77e8521054e2c2402b8a2481cf052470e40998626039c77c800309f2048c04c8d0306320b4c2238ef50a2e00bc260850904623bf431e865b035e17f44ab8e8d03760fc4147409981ce000c0a180990461050e0a181a48463011412141ef9052289a0c8c0450639034e0d0886f03c100360e58e31001a0e4c0018045039620e4123819f0c4e0c7410684cf03220124288886b08d602ec05f822d03de03cc20c80d283df00340c880490726000c02281cb107211ac0e8877303921f6409482e4832300341c9817b001a06441c941e580061cc20e5c00d072602f42208191a1d603f6001821281a703cc07686b504e60d12006c04502ae00343ca80c7800611e4026805b24aa064c4bc404d80060a04143400d82ae11e46008045001a03f402682d108ce11fc06387311fc64e044208240809b003402280fd032201341b38157083e055423c831d046209040cf80d310820dc41f5870b00ba0afa026c157008a03f40c8841f084200340aa84791802001c39890eb1fc608c412081870f2a3fd4026803f09b2072c21683db03ca25e20c8d0b31e7e1cc207ec045063a055c0f782d1082a08a484e82ff05aa18fc220800d180208c419483fb000e1cc413490eb01fa4bd43ca84d90322131449141ef801a011418e8157018e030c0f7833f04523f04118824121c2072415f433f87de0fdc6ad41ef8036002c0068045063a30040ab81ef0452084c07e823107f6061a109c0450e6107be20a95af0ea9003602280ed05fe0c74079815708f230041188241033e0fec1fb800708ae0cfca6e8421083e47ac2fb80c30892084c31f800d24ba23f43ca873123d24e242b881ee845355041144355810613ac08e41ef83de0d546b6437184aa14ac33f84b302e90d7e2df932f06bd0ca60e58246853b0ca411283a1089d09ae1358ddc829f053c14e42c59ca239f414d8ed4853b0a741628ea319890b161538654844738341118cb6840f081c6ef418183020b140c3404b807a02e40254363828a0c721aec6490c820c8c875435b8b1e496a1acd2f7047d0d566a0835d1a590d4e50e94d2869b39bc19cc4370046015c21e857a8667058c6858f0309863c1a0b1c1631a12131478241638982058a195c33500490c9636886d704fd03f62a9861701f90c5e71591951f350c561868404832306440958cb519660d4c660414f853a0a940a74309a6ee2f1a173c2e70f26116217fc2bd06390be602a878b200909f64c9805713d507ce0ff86bf00ae09f20f6c1f303da24320f9c1f314150bd60da8bc485e72924529843f14150b96481857484fb09f452442e190862bd216fd0790d5a1f6a16ec025018e3df216dc6d70da2004413f42d795f6008c51442c381ae182c2d492e908fa1752159c4b5075509ce1f7834684d3331c67483531a0d096e79f8170849709a412d42158082493a098c24b04e501fe0988215124a248c011807f0d910a7e55e8aef12d22e449c58b928533036c1bc800681ff1abc07f829380221b92146c8a101390a1e5df89790a722ee2140c00300462a0c49c853914f509ce49780d914bd09be1f8837a816f0ffc0ca80b7000d06ce0d9857484d7)) (q (ReplayFast.packedGroup 6 0x4ffc0ef81db079a018481d40158e26014c0ab80f1003a01bc00a859b067602040438311061a0ffa040c08d00de1c4c00e815701e200542cd833b136a1ac430c855903f6431402980ef06224f842fb850f2c2602040eb89010dca136431e82df104d02060ab806f03f61c4c1888429003a03c400a859b0676114c046861900a6055c03781fb0e261564077831127c217dc28796130852001400e80f1002a166c19d89b504220c44040842f0d620c7c372863d061a3f7410480b900ae03140f9845f0f761f0c3d290551e3e289c51f8a4c818b3a1473882fd1b2d02e63cd82d6811b1c4c03781fb085200740ab80f1002a166c4da805301de0c447bf8235010d01be4da86b900a6055c077831100de023405c823f019e396406240cf86220c52062c09503ea0f0c4aa81bd20262a9a05cc08d136a01bc0ab801d07ea014c07880e901de0c4405c80c5248a037c2e1824510a6033c04340df8342214c06781df00064efa062c1a11dba4fc42e28fc7019e02249f0948e817326d40378713017102364da806f0e26023405cd5cd0622114a046c157003a26d4029806f0e260234a2d82da815f229472d408d81de0c4411f8007062a3962043ce59000d01be38981f90add014e0ab80f100de02bc3138053003a061c7e59555010e26d40fc81a320360b6c6fb4087862202bc029815700de000c04080f1030e3f2c2df808d003a555418680b9010e07fc1ef80c50c4e0ce4a3683ff089e0b1205cc08d003a0c44875835d016e00440194087861a0c44392867901020f6c00e945b05b60ffc2278ec680a7000c057806f02ae0c4402980871112015c4464087a1d605ec8af89b501e203a40778311071a0fd40438329053a0d9c1138069089e09bc6c785650305021e1fa80b901d203c41c690eb02f61c3c38885ed22be26d4186862701de0c441149385010e124c2b283c705660b3a043d507010e02ce16b80571455021e06f90e1045a07241d4814e80a71b6c35c830d015e056418880b300ae07bc057831102ae03a4078815900de1ae436d8087015e055c03783f5017203c4029819f06de0dd407480ef06221c94a2d83b901be039c0e4826d044a103442940e7896a02bc0ab80f100de014c0cf8311029e3e54145840d10a6406c227822c81bf1fd409b814e817313ac25981150a6502ce4db8bc6810f005c44480571052021a057c15700de02bc1fa831101de000c12280f10c3202cc05c80df00a60dd4ac5840c81bf1864037815701de0c440018245016602e4287830d015e03a487589b506ba1c4422880830a5e007c06f8d7b025e01d206fc15701de143c07480830a5e03c4188836706820214167848b01ba06dc10382a3054a32fa00fc451003e57040608d8881bb376c00f80c10bb502e60038fbb04b64b5a059c30d015e0c440ab80ef0006091403780f101d202cc0c38fcb000e060404680b9018b0b6c07f945a81730ffc13040b3a09604741868311048a18640bd851310a643ac2768bf108a2014c7ef83750db21b4c6bd82cf070a021450e829e815f02bc12980170622055c0778003048a0c3403b9189039e376a057c01d04a6095c00b831102ae03bc001824500de03c407484f90e3601b44da89f100a60dd479484528133180c06081b080df000c03740859c2237ec17e8d84810302541e18057169101be0a98155203605442ac801502ae03a4077831109f21c6c0368627061a01bc040811b24ba227c2278329048e0734888819502e61bac1d986b9000e053c16b81ff07b6037a040c6190622055c077871b09f203a400a815502a6406c0368559061a01bc862872504523dc4194808102e604e2040c07f197101be00a81c900de227c7b8932c80db0c44122811708a235ec0978dff1bc6388c6c4869501660b22029c7d50305012e43a830e807b1cbc08c403386461cc2017cd0519fe32743498746803304dc02e8e6902ad000677f802f0066006400082af032100be7468033000206440298ef9007a340c00c8efd098a0ae4767804b006600bc0408d6b00520bdc17c83011d5a0e1c036408180660064025803d1a063bf40898ef5009e126a025c03d1a0600cc77c8019025604a46b58daf008e126a01ec0330032000401e40338032012c70e82e9000a00ca025c0191b5e0bf4025406d9dda3b0c20a8466807b0aec0c8402f803200f4017804b85d23ab201ec29500020642017c02f05fa36ba017c02f1a06006477e81bb05423a347cc82b100673ab417d8eec805f0a5400c800118fe3204019802f003100ce412808527d900be14a8001008a0c74174802e805b01242a040198032397c0008ef9005a340c02e8033007a0114ace82bd05fe375c77e80370cc619dc8d487890f721a3c25c84bf014a010c77a403d852a397c0008c7f1902567477e829b1d1a094c41293ed1fd61a041cf83990d9a0e240ec815701521c2c062954e8067397c7678033054a3bf2019c03d1cbe00cc6eb8037003200b46818ecf0102017477c80011dfa198c33b9575000e1e1c3c483810eb61ee434784b9097e3bd4021866d094248540ba855b035e05340b7403d9cbe00cc6eb8037015600640168d031d9e020477c800102ae00f4025814d1dfa198c33b9575000e1e1c3c483810eb61ee434784b9097e483c77a81af0cda12842ad816e80673bf400c802d1a063b3c0408ef91cbe) (q (ReplayFast.packedGroup 6 0x13bc7cd91a5071a009490e8091051202cc1ad83ba8167011412380b31c09036e2238053801e0114001815708f20932015c1490861003e2888053001e3e040158447028e110471840ad84a651b41a78c9280671f643b984c50f5100ae18c800f80a6000c00782510ce200ac1918212805701140078447000619c41768033090e012415c82af09323f347cd846b005605f4758402b808a091c01583dd1b1a37e2019c00f088e19c4128805300060abc022903b0065003e0248f6d008a003c0f24053808a143c0248511015a014c2c985590aa6037410680db04aa02f4006831d004a491c04884dc81b7036c02940dd8aa607dc7cd40db828e30d2029c50f0a2217dc0298785090e01246258f6d18a50356012833d01ca0b2c06540cf808a152c53440c79146136405540c5a00605948878884817f0414898923e8173011408540b3808a32ec2bd83d504f902c603e80848157236c0228bae8133043c19e408d86320212044c045048d021e0b282c2810b0114042802315fd021602288cd143d020e30794ec81030114389873080ef0114146854513f901660228b8b156e01645bc4075a62a1c5a037c00300de008c2d68d6680df01140988d66809b0134022803d000601d40ab831d05765044037819280eb0114063406f8046241c035406d808a059c361817e809b0114026406b8046000c53d4053828e30da01bc19d02e60782013c04504a20954007401f808a113200ac01f001f005410681570006009c3c2861909f21c6c3b9824f0f52000432e86930d3e208441188190fca00dc0068839063a1c940078295017e143c38b83f9114500de0ab8123028a04ec3ec81d1098a30ea013c027002a20240ab4027802a1ea400f8015000620e400e8015001a1c94a2d8037049e007c18e82950ee608340ab861909f2003c28780530012009c63784130a6e0742029c1570c320054106800d0e4a189c05f886a801f189c05f800e806f13ac9ce832503d5007e0b58015861a007c87585e70bda457c01b801500a6055c07880e901de0c4400180f301da095c03593bf048e07140eb871d07a21e74059824b0d4e015c184406b80d60e34113406b862210cc1aa8074803f0c343928037002a014c0ab80f101d203bc188800328b6007c0368627033e01bc0418f33045a46c403585ef10a60a6438e81d700ee00747eb9569010101de31386db07e2491c19c946d2ad2092c03b40838006186410c898d297204dc56b925d0fea3e54035829900e6491c04083f106720ccc1258b048103001c1a881b3004619e41258a2a80e7420c16d83fe80df067c8cb822b10a601bc9fc92450b7e0772037c5c51ee204dc0ee406d800600dc00a815701d203bc188824506aa01b403a8679279d01b6188812f1c2901ae358806a803f1c94a2d8003006e00540ab80f101d203bc188824700e60d5403691b1189a028400f80dd00de005c02f84030102103c1dc40738006055c0778311048e1c94a2d8037002a014c07880e9019a4c7404182991af6101449585730db6015c2d881eb025a29542fd807281071ac404083471f1e1b640b0406d8006055c0778311048e1c94a2d8037002a014c07880e909f20d548d8801f00da1ac404080851162203436c8331059d02061b4840480db0c44123871b053201b46bd84050806005c09786d90da609fc145824a80ff18f4324829280df101411f8dda80d70d1c7c786d906d2058201dc39f07520a6201bc01500a6055c1888003061a114401b800717f21c94a2d803b01b62b5405c80570f3628aa01dc311061a001c5fc801d089e06ac001842f01de0f041cb839f080a46941a882db07ea07ac98f80050e3a4fec0d9802308be2a2c3e190551e3e05b201bc311002a113c9e48451061a000c029815701e203bc01d837901e646941f883a3073e1c9436c8247006e0fd4050890500ed00dea2d8017006d00ee1888015089e4f24029815704ae0cc41cb83a9075a0fd407687250db2516c01bc37d043640ec035401580a6055c0778311136a1ae400a803700760014001830d048a091c0fc818f06964a2480d83f51fa20cb4037827b253a0d4c50e85750406153c2bd406f862209143f88353143a15d410181330af500ee4da86db0e2603c407783111656108c05884290bde17cc1ac832d248a214a01bc015136a014c188803706d2406c21181f9007615f4229403b8e260c4400a89b5006e0da4211800328b6406c0fc815701de17cc2f786d90db6014c35987850076163c2c885c71ee20c340c48bed023a40ec07c827f00ee026464a95a104d500ee4da80150db600dc1b4901b03f2055c07783110be617bc21187850e2603c4074945b061a100c044839f03d600ec0f38083013201dc67588f3054e35fa01dd01b0bde1c4c2cd806b077100de4da80150db6014c0ab80f109f21c6c0558379066a0cbc1fa806f06f2381401b8ddd1bd60bec6f1403786920c4403f803b006e0a5414b880d03b60cb403092451be501fe3c4873f00021a946fe403784ba304c01b8dc080df30d430c815701de014c4da80150f0a1acc36c837901560cd41fa806f082e0cbc38985f7079a143c0408311096a135418680a900fe203465b406b896a169403586828103055c00a87850c32014c1bc84170d6626d436c80ab079a0cd419780f1062240ec2c880d5237501be20b80ab0342) (ReplayFast.packedGroup 6 0x111429a83a7074a246424f4049888a14d4251402d89b602aa006c115004629fa005c373021900260468085018e0c34007800901563e74005804900021e5484e84c5010d002e7ce91b300190026063830d001e00a4026806f005a213c002800926a216f4248811d2ace065c10e83eb02ae0ae4071400981220024005811b00662f8c04440919c56128c336800c80df031c186800f005201bc1c98e2b0f2a1ed40948127193901be9a885bd032e02cc063830d001e00a4063809100de02c446440b3818e0c340078392809b0f04026808d0052031c0398191001e0afc2438e2b1f3a4d442de84dd032e16843e3806f0166129c04880b1025236c2059c0290112213a037ce891df60bdc75483031cd236aa026c08d000602141868393009a01ba058c029025204ac6cc8d2705ee0124a238d9c8123335c68283031955021e0178cc680b7016c1c0406d828e05141898307018e02f4024800f01f501560cf805480b70e741bf4055913e1092029cf83062d014626180aa808f12ac055403f8b8202aa01ec12b1a4d00e65418023023100ce01f803d062600fc01e80390066010423c813f0a5d01060a28156807f00fc05584ab024600cc01c8003008e055c0ae80411b02075a023c5c1095655cc0b44041824600cc028804104aa00fc05585c10956135402194590401010601f80ab0b8212ac0918039000613543a5866d001a0c3201fc1230972010402d803e808300cc01c800302ae06a4029403f8972048c01f81af006602a4023830c807f16d425c8123006601c401c80030082170c023830d01ea02140ab868d04aa04940ae823303ae177c048852b007e12943ae821102860f0437f883d0f1a3dd415590590a860692023c039035201343ca40418972048caed80a9021e150c02a40338066504405540338066021c020805b008e05740eb84bd007a000c03640878066011c0ae8125007a010402d82550006177c295852f24aa163425980c3015618d404380a793d244ac0bc8024810f01b425e4073861a0212036c0f101e6021c0aa40558f2a0c32023c0470c6a0722023c033008e11e418940478a5614bc2c681410c7101067c1803300a20c4c0a08284806700e4001815700663e0c0a39411113a03dc8268f16806700e40ab8003006650449264033807252bc055872b00821b8c7888033069252bc055803902ae000c189830d007a0154521808505221a3405988ab192a332c1608d1880831caca5780ab00060104189830d007a015404280470d1a34740368d1280ab00f405880aa808300e40ab800d0276051c471403980e602ac01c80410006183c71588a2808300e42ef852f00ba0aec0208073014e0294566805480e70d8401cc1cd00720744039941121624952039c039039a00f4039830d03a2504c0428251000602ac04884cd02a90746039830d03a2075e11994ec83a3073401c81d128220854a2c41d1839a000c0558f9d0152228a0e6c073062507269ea81c5817205ba039c1c500720c6409f8447282201ca0e2c19105765044001819105763e74039c8a30155011602280728377011421941b7808a0d320d9c045061106c602282f2835701140f641a5808a0b820d1c045050d02de02280b6818301140604095808a02520c9c0451329063e022880c831b01140e44183808a08120c0c045135d0276022809c82ff01149f0417b808a284a0b7c045031905b6022876282d701145684167808a0e420b2c0450c05058e022846e82c301143334155808a360a0a9c045237505460229524829f01145f8414d808a4f020a1c045280d04e602283fe826f01141224133808a08fa098c04516f904be0228bb0825b01145b94119808a2efa08bc04516e904560228bba822701145e0410f808a2792085c04513d503fe02289d281e701144f640f1808a29a2076c045080903ae0228b4881d3011447640e7808a1142072c0451565037e02289a681b7011420140bb808a2f1a04cc045172d011e022872b004601ac1f28995299a2a2201cc045017609640018f450156036c395803906260ba4186803d0ede0214346807d008e02645f885f30a5d0266022959b21a202a4201880d19e5011e02280ab007a021403e868d000e0f7c156878d107a011cacd80a9080a33ca023c0450af2539c5a582f5059900e601c80470a5e013423c8876807302ec06d80031e8a3e7405580390c464f5418c80990082228a04cc04504a209d4138863f09be2fc42f98098808f036c01c80030c46011c27382ee81b717c429740bb80063d140558f9d01760bbc0d48145114502ee0018f451f3a00e405d862301d621dc7a280ab11c6013402293d502921144219816281773d14055803904a2188c189830d007a0214346807d0a6216342d0859f192602ec02082008177346c657830319b9021e2a1808681671a346884091814a01741004075808a2ee202ac04527aa0632029c30d01e900a60228118801f003c029804901760154014844680ab003c02980bb009221ac022800f00a617a42f785e30006051c109801501d6042c0fc818c80a7211c0074029863221aa007c0db0632011400080530ce2036c14a800f00060244122883b1c3234d47cc96031bde32e44278e1b1c3e015401484c500e90246007883100a6121c3c280dd009e094406d800301fa43ac80081a30772272c1b9846306da)))) (q (q (ReplayFast.packedGroup 6 0x11427c851f0052041406b85391b564cec6b340458046000c03a401980aa000c011807500aa000c00c85c300b208cc3958167008a147c02581512676067c014802301ae020c899807700b61f7a03bc5390e56064c08286230a1a129460785a50d8651bc6ba405b8a72035c3eb8f4d08f6148a02cc16f0032011428f80550096047440e80290006008c02c844300ea041429c8db48097170c314823d0e5618e42f085e30492001c0e2823d0b86067cab5815b206e30cc02580a680ab016c02a406f804602ea02dc02300b202ec11c804480b3008c09840518ef602ea022c0450156014401c8019004601540f4813117c6062c0424055808205ba022c04500a300cc01c40458082008c05d813102de16bc847402b81ae02fa00cc0450066000c00c802b00520144011813101e601d40d1803901ae0414271807301a21d3c3a987dd20ca14942bb882e8057008c395813101e600ac0c94051808a0064011800f03260144098802b01e501460008023000600cc1c981910576068c3ca40458032010601180ce8057587c95481bc8033008c015804102de05b40148101003203fc459817a803305b40148101004606648c295630ef2042c832801921ae02aa020c72b005700240998029004601140018033023a059440e8d89008200ac0968283022d011600481330052008c022810100a203fc459805880a30024014804503d2064c8c2818b0eee0214801821f061901160148193004600ac0c080df1ffe419c35c8163015641742de814b03050106221816e8033008c2dc81b924564a940ac81131f6603aa00ac2eb05de0052008c023085e003c314801102ee110c0984011800e084c00880f10032204459b880322661fec30b8f3f0d72374c0984019841e06ac0db81b110221ffc08f919d02610046003801101e22cdc89940118426003c003801d0b62083c30b801100321c4c4638f3f113600c413f86b909ee03c440888030082058404283df0012030481995628083003c0ac8f5d019a055c18694808033084c00885bf0c2e001c00e804100321ae4b0385710e5205c419186710f1e4b5a020c83f20aa20440784019800e03c42d8820f102221fc3ff8159023e058404283df240a06ec94040179c563e742de804f0ce24e241288017008221343948fcd0645005e0218017003219c47158f9d2712420c04f820a803f02bc6ea4019802e010c00f8f630cda46cc9c484a309a61344392809b2106007404f80850052154c047872b00a2016c0ef814d008a01fc8f7800700324f9c02a8df5263e01dc1cb8087036a309a02dc5530b3a0d7c0ce82dd02ad014604d809f010a154c0e181d302fe3b943cd401f803e17742f68728803f005c00f8051038e07041c04051802e010c00f9083093a027c04284a30c8218f43c280f90de64f9c1f886e100b5007e00e80170086007c028809b011e47e401281570ab201bc3949389013e19049e880b7032a073c93e406fa2be17842f387130335014600b91d70c2e42140288570803f0024007801f061a55ea00fc0430036005c00f8187039e185c028c25b0451007e00780430036005c2b884a30c82001c1c78e63068a0d0c1cb87130715005e0048041010a005c00f919100c203b43cd4041801e0c3200bc01f0086003c3c28017093e46cc8eb889b22be154c30b871300820c2caed88970336055a020c043093e18fc3af80a905b2010200bc785003e010c26984d1002e177430b93890db2014415e80db010e0dfc9bf80090141005e00f8043002e128c037808d057a036a046c043003e134c2688017094601bc36c87290bda1e141f7808706fe00249bf9190810f0e741cd406f8db20146088837a802f13442698785003e154c88089cb0db61c4c3878017016a4eac9c28323231e1bc41d78682802f272c880855309a61e1415e80090086005c0f380db0de20c8a00bc017057a464200fcf9d1c5616f402186712712037412882bb109a09dc394915f1e7e503c3c2800b06460024abc945903ce1bc40c7801f0e56063200fc25100a615a40db801f1c0d01361f483e501e5003e0288009001e01bc3ca8479001201347b682f1072501be00a8393191901b60a18023260d003e037800300de01b40558009005214f42a3804d001e3cf4006406f80da02ac004802900de01b40558009005214f42a18033012604ba036c00900da003c0c4851709b213bc0df406d8e5600240c8839302aa00a402680d90a721514006862517c623f40448bfb126e158426f404d8012185c30c806d1c560134309802900de02ac0c882bb09b101be2a38543013901b630c80090726055c39381ca809b0134066879500a3000415d80090321013630c800907261e5400481910c320e4c30b8e2b057635bc64f8d7109b20142024c629042500f611e8028805f1714055402b9412008c0724009862601b40158009018e052449b4009862600247cc8001029204fc70f8def0606361a004c31300da0022015c31300da0c64223800980560006063804d00920644000800902ad0006026804903220a54014800108f200243ca806f05c600f4017406f9a8204ac6634009852a0abc004403d805200246b48d67098a00f405592550e1500f6094803c809b003c1c9804980da0c64223800f02ae0134024879f0011013618c80850aa60c642238c0102ae003c3cf87c50a0e) (ReplayFast.packedGroup 6 0x1cac0c9860900b21b0c89d800521422e140038021007a05640128099072a015422a809702e900360018009001e0f9404281550a8a54ac40087d7204a0034186400f800600240aa90f72a550036004800f24a6064a002c00302aa00ac036900d007e024a001c003042600740138619002a146427780a109da0ee4007800502ae00a40068011061a000c4238009010a021c0268023120a088c1b4837501b600ec00f40238012000c00e80270c32005428c84ef014213b41dc800f000a055c014800d0022021c18680850a2e016c2f5878500a20184047809d1bb61bc406d4011805e011c0248040801b003c18680030c32005428c80a1231a145c004800d0086004404240198032008a00fc01f0045017609a802280ab4c5c0114053880e19e2027c07b0045011e43a8022807b434401140378e2a008a014c40705b1009619780228043112c0114013a082008a002c0050a2d0036336809101c21b6c00e400b81860174046400584f200340028e2b002605f4133860f001602147c18211007a012c1f28033002e05bc0808bff1b490036002800c802700147158267001202140268013010e183c0058ecb002f00cc00b806b0a7200e200bc0750a720462009c005002e014c109400d802e084a002c003001200341778005010e213a008c07d00aa33fa002c267001a022c027808f00ba011c009800504a2211c0438569002206ec0738d88801b0bbc012800d0006017c12888310a32211c277804912620db48758212801b017c338804f00ee438c35c8267014a01fc0be908300060094038800500461e1406e847b010a064c346800d005200dc0318f970041018e34685b500e2075425284cb0fa23dd4401883d2a0615e41f280ba806f16d4375924b0dee020c41a883d107e047c7ba90550996540c2c180bb20460602006c0850ce2013c34685b5014a1e1406e807910de017403186eb0dee20f441f8f7520aa44149c89075001900960018671009e0294133802500ee05f403f81db03c2067c0448008804b00dc133804f00be19c405282ef05d21464a2d84ef004900de1778830804b094403780410b3e011413f8025006e54c435b405f8c22186410940218ce2013c052809b01010016133804f0ce20374128806700be029417782e9012a177c2f180210c2a4cfc1b2836b065e01dc43a878528da001406580690092168c0694005800a077c0cf814e812b0ba402f88750ce2013c052800900ce099c3c280dd04a2448401280810342000c04481f908560d941b6836b21c6078403b8048810319c402780a504a200940d08081009201dc03f90b481030774a4181e280bf017c004806704ce0bbc1748003009e19c4043808100ee18548c68055014d0206a2d8251108e38642158337065e09fc0208cb9207604a409593ed1a41017e004806704ce013c047805f00ba0bbc1748847085210ac1978003010e054a03fd53129064182034c59b284a0caa033c71301f90186030808e8023004411d405980222a2201ac0111515007e0408426803b002400a8003003a4004050895911ca145c0348fa3000e003c02a80a700fe0c3413c8139003d007600e90eb002a20c200ec003000e186400e8035002a145c800918d0cda019c27680a3064a024402783510012015629e809e806b000c007830d002a002428b900104f201a402d80550bd6179427684ef014600d4356801d010a025401780ad013a00940ce80590f3d00560078014814f021c70c4095802202540c28087263d029601785bf00ed012e00880f08093012402580248143177c913409f8a8e0032020c04100dd0276022886f00dd026e0b9819d03bd02662118022812f0114037404789d6011a049c6c30a9a1bb479391e311ae20d403884bb08f60c9c252802c80b321bc2d2807900b102463368076808f011c2994079824601e2047c12301410236091811a8117048c1324089824604da043c123011100a60778028810708bc014407f80fe49ba03cc4b9014901de25c84a080df13740554069891202aa02dc48d0155016626880aa80af123c0554055891602aa028c4d30155012e04780aa8093025c0554045895e02aa020c4ad015500d600e827e80632424079402b921604c2011ca0d013100662f885f3019210a2008c02b02de006401180bb0032084c008810100130024014401190221ffc08f802300220064011816d005200c40af80f2806301bc00cc033003200e2015c019007200cc02040198056008c0678019085e011200cc031005200ac0118049003204dc01a4019809200c401481050056006402b90d1036636a2024c02b004600c428f80cf0239011601880290056008c028816a806b041430d80ba806300d40188048806b00ac03740318056008c06780bb02de16c4083816d28ca1ffc08f8011a51a21ec008809880570114395819309f218a400c80230492001c01880ab001200a406b802b046e03cc89985c322de0fc40be860f164615f403c4031808a1cac0c986290492001c311851f0032008c2e0804b01d201540b781e9159a02e407986350e021ddc08f80c51bb244cc2a995dd263654dc04c83d9006204f426e8069095a048419e803480630cbc01881ad034e0ef42f880d480630f641978553231e0b1c018859b2082022c7de83b327f5015601180e9003243bcb0f809922660424b1080f28097)) (q (ReplayFast.packedGroup 2 0x4143958017007e3864119863500620014995802b1b560e54000800b083a372c15d81568003000411982210432001c0298eea800f000c2a9803f0c4600642fb8037000e023400d80c300264d046ad805c800f154c03280450de200b402b804e800b000c00480171c3208cc01883e7007e00cc01c861f00d6) (q (ReplayFast.packedGroup 1 0x40da816f0206085c3dd90f300e500060018009006600e4082872b0326005c0358001247e3d4c3ef80850fae4094929830c8003000c00480330072) (ReplayFast.packedGroup 0 0x96003401a80030066002403580170072)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33603 : (runProg 6 (evenMask 217) (s33603,get4 s33603 0) p33603).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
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
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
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
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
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
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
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
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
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
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1961 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2075 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 0 [42, 44, 32] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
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
  have Z2235 := (m.upC 42 1 [46, 34] (by decide))
  have Z2236 := (m.upC 42 1 [46, 58] (by decide))
  have Z2237 := (m.upC 42 1 [46, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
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
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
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
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2643 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3970 := (m.poolC true [62] [16, 32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4045 := (m.poolC true [7, 62] [16] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4221 := (m.poolC true [14, 37] [16] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4249 := (m.poolC true [14, 62] [16] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4465 := (m.poolC true [25, 62] [16] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4645 := (m.poolC true [37, 62] [16] 0 0 (by decide))
  have Z4647 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4689 := (m.poolC true [41, 62] [16] 0 0 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4705 := (m.poolC true [47, 62] [16] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [16] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6037 := (m.poolC false [5, 15] [40] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6269 := (m.poolC false [15, 39] [40] 0 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6545 := (m.poolC false [27, 39] [40] 0 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6577 := (m.poolC false [29, 39] [40] 0 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6608 := (m.poolC false [30, 39] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 54, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  intro h16 h23 h30 h60 h63 h64 h78 h87 h88 h94 h120 h124 h127 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u24 := (R u88 Z1201 88)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u119 := (R u128 (R u120 (R u88 Z2875 88) 120) 128)
  have u118 := (R u128 (R u120 (R u88 Z2881 88) 120) 128)
  have u116 := (R u128 (R u120 (R u88 Z2884 88) 120) 128)
  have u104 := (R u128 (R u120 (R u88 Z2886 88) 120) 128)
  have good : Claims4 f s33603 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3759,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z676,(R (R Z5050 u63 63) u127 127),Z676,Z676⟩,⟨(R Z1462 u124 124),Z6064,(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u45 Z2333 45),(R (R Z7328 u16 16) u118 118),(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨Z164,(R Z4152 u78 78),Z164,Z164⟩,⟨(R u23 Z954 23),(R Z5176 u78 78),(R u23 Z954 23),(R u23 Z954 23)⟩,⟨Z1749,(R (R (R Z6588 u30 30) u94 94) u118 118),Z1749,Z1749⟩,⟨(R u113 Z2617 113),(R Z7526 u116 116),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u23 Z308 23),Z4676,(R u23 Z308 23),(R u23 Z308 23)⟩,⟨(R u23 Z1166 23),Z5382,(R u23 Z1166 23),(R u23 Z1166 23)⟩,⟨Z1959,(R (R (R Z6851 u30 30) u94 94) u116 116),Z1959,Z1959⟩,⟨(R (R u60 Z3078 60) u64 64),(R (R (R Z7792 u30 30) u94 94) u118 118),(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨(R Z506 u78 78),Z4881,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R Z1359 u94 94),(R (R Z5679 u63 63) u127 127),(R Z1359 u94 94),(R Z1359 u94 94)⟩,⟨(R u43 Z2222 43),(R Z7054 u16 16),(R u43 Z2222 43),(R u43 Z2222 43)⟩,Z3488⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3813,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z758,(R Z5079 u78 78),Z758,Z758⟩,⟨Z1510,Z6130,Z1510,Z1510⟩,⟨(R u45 (R u43 Z2395 43) 45),(R (R (R Z7368 u16 16) u30 30) u94 94),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨Z188,(R (R Z4250 u63 63) u127 127),Z188,Z188⟩,⟨Z999,Z5215,Z999,Z999⟩,⟨Z1781,(R Z6726 u116 116),Z1781,Z1781⟩,⟨(R Z2756 u56 56),(R (R Z7588 u30 30) u94 94),(R Z2756 u56 56),(R Z2756 u56 56)⟩⟩,⟨⟨(R Z352 u87 87),Z4741,(R Z352 u87 87),(R Z352 u87 87)⟩,⟨Z1255,Z5474,Z1255,Z1255⟩,⟨Z2006,(R Z6885 u16 16),Z2006,Z2006⟩,(R (R Z3182 u30 30) u64 64)⟩,⟨⟨(R u107 Z547 107),Z4922,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1392,(R (R Z5746 u63 63) u127 127),Z1392,Z1392⟩,⟨(R u107 Z2239 107),(R (R Z7128 u30 30) u94 94),(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z3569⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3864,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z825 u78 78),(R Z5122 u78 78),(R Z825 u78 78),(R Z825 u78 78)⟩,⟨(R u23 Z1586 23),(R (R Z6280 u16 16) u118 118),(R u23 Z1586 23),(R u23 Z1586 23)⟩,⟨(R u113 Z2508 113),(R Z7405 u104 104),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u65 Z231 65),(R (R Z4468 u63 63) u127 127),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1042,Z5266,Z1042,Z1042⟩,⟨Z1850,(R Z6777 u16 16),Z1850,Z1850⟩,⟨(R u60 Z2957 60),(R (R (R Z7699 u30 30) u94 94) u104 104),(R u60 Z2957 60),(R u60 Z2957 60)⟩⟩,⟨⟨(R u88 Z387 88),(R (R Z4783 u63 63) u127 127),(R u88 Z387 88),(R u88 Z387 88)⟩,⟨Z1302,Z5608,Z1302,Z1302⟩,⟨Z2060,(R (R Z6937 u30 30) u94 94),Z2060,Z2060⟩,Z3340⟩,⟨⟨Z593,Z4958,Z593,Z593⟩,⟨Z1413,Z5774,Z1413,Z1413⟩,⟨(R u107 Z2273 107),(R (R Z7184 u16 16) u118 118),(R u107 Z2273 107),(R u107 Z2273 107)⟩,Z3617⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4016,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z906,(R Z5150 u78 78),Z906,Z906⟩,⟨(R (R (R (R Z1651 u16 16) u24 24) u30 30) u64 64),(R Z6440 u119 119),(R (R (R (R Z1651 u16 16) u24 24) u30 30) u64 64),(R (R (R (R Z1651 u16 16) u24 24) u30 30) u64 64)⟩,⟨(R u49 Z2525 49),(R (R (R Z7458 u30 30) u94 94) u119 119),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z271,Z4568,Z271,Z271⟩,⟨Z1105,Z5342,Z1105,Z1105⟩,⟨Z1890,Z6808,Z1890,Z1890⟩,⟨(R Z2994 u124 124),(R Z7757 u104 104),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z470,Z4839,Z470,Z470⟩,⟨(R Z1330 u30 30),Z5641,(R Z1330 u30 30),(R Z1330 u30 30)⟩,⟨Z2177,(R Z6998 u119 119),Z2177,Z2177⟩,Z3433⟩,⟨⟨Z615,(R (R Z5011 u63 63) u127 127),Z615,Z615⟩,⟨(R u60 Z1429 60),(R (R Z5852 u63 63) u127 127),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u109 Z2316 109),(R (R (R Z7298 u16 16) u30 30) u94 94),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3684⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3763,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z695 u16 16) u30 30),(R Z5061 u78 78),(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨Z1477,Z6072,Z1477,Z1477⟩,⟨(R u45 Z2337 45),(R Z7355 u16 16),(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨Z172,(R Z4170 u78 78),Z172,Z172⟩,⟨Z972,(R (R (R Z5182 u63 63) u78 78) u127 127),Z972,Z972⟩,⟨Z1768,(R Z6612 u116 116),Z1768,Z1768⟩,⟨(R u60 Z2642 60),(R (R (R Z7533 u30 30) u94 94) u104 104),(R u60 Z2642 60),(R u60 Z2642 60)⟩⟩,⟨⟨Z328,(R (R Z4691 u63 63) u127 127),Z328,Z328⟩,⟨(R u88 Z1238 88),Z5398,(R u88 Z1238 88),(R u88 Z1238 88)⟩,⟨Z1965,Z6856,Z1965,Z1965⟩,⟨(R u45 Z3115 45),(R Z7830 u119 119),(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩,⟨⟨(R Z511 u78 78),(R (R Z4903 u63 63) u127 127),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1363,(R (R Z5697 u63 63) u127 127),Z1363,Z1363⟩,⟨(R u107 Z2226 107),(R Z7060 u16 16),(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z3496⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3830,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z774,(R Z5083 u78 78),Z774,Z774⟩,⟨(R Z1516 u94 94),Z6140,(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨Z2435,(R Z7381 u16 16),Z2435,Z2435⟩⟩,⟨⟨Z192,Z4274,Z192,Z192⟩,⟨Z1009,Z5238,Z1009,Z1009⟩,⟨(R u43 Z1802 43),Z6734,(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u49 Z2902 49),(R (R (R Z7599 u30 30) u94 94) u104 104),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z360,(R Z4753 u78 78),Z360,Z360⟩,⟨Z1278,(R (R Z5487 u63 63) u127 127),Z1278,Z1278⟩,⟨Z2035,(R Z6895 u104 104),Z2035,Z2035⟩,(R (R Z3209 u94 94) u118 118)⟩,⟨⟨(R u107 Z556 107),Z4929,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1397,Z5755,Z1397,Z1397⟩,⟨(R u43 Z2244 43),(R (R Z7137 u30 30) u94 94),(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3874,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z5128 u78 78),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1604,(R (R Z6314 u30 30) u94 94),Z1604,Z1604⟩,⟨(R u113 Z2512 113),(R (R Z7414 u30 30) u94 94),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u65 Z239 65),Z4493,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1067,Z5270,Z1067,Z1067⟩,⟨Z1859,Z6785,Z1859,Z1859⟩,⟨(R u60 Z2961 60),(R (R Z7734 u30 30) u94 94),(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩,⟨⟨(R u88 Z396 88),Z4792,(R u88 Z396 88),(R u88 Z396 88)⟩,⟨Z1307,Z5612,Z1307,Z1307⟩,⟨(R Z2072 u56 56),(R (R Z6950 u30 30) u94 94),(R Z2072 u56 56),(R Z2072 u56 56)⟩,Z3359⟩,⟨⟨Z602,Z4981,Z602,Z602⟩,⟨(R u60 Z1417 60),(R (R Z5788 u63 63) u127 127),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u45 Z2299 45),(R (R Z7239 u30 30) u94 94),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4047 u63 63) u127 127),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z923,(R (R (R Z5156 u63 63) u78 78) u127 127),Z923,Z923⟩,⟨(R u128 (R u88 Z1669 88) 128),(R (R Z6536 u30 30) u94 94),(R u128 (R u88 Z1669 88) 128),(R u128 (R u88 Z1669 88) 128)⟩,⟨(R u49 Z2529 49),(R Z7477 u104 104),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z283,Z4584,Z283,Z283⟩,⟨(R u88 Z1122 88),Z5353,(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨Z1913,(R (R Z6830 u30 30) u94 94),Z1913,Z1913⟩,⟨(R Z2998 u124 124),(R Z7764 u118 118),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨Z477,Z4849,Z477,Z477⟩,⟨Z1337,(R (R Z5652 u63 63) u127 127),Z1337,Z1337⟩,⟨Z2200,(R (R (R Z7004 u30 30) u94 94) u116 116),Z2200,Z2200⟩,Z3451⟩,⟨⟨(R u45 Z622 45),Z5015,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R u60 Z1433 60),(R (R Z5868 u63 63) u127 127),(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨(R u109 Z2321 109),(R (R Z7303 u16 16) u118 118),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3708⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3771,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z746 u16 16),(R Z5066 u78 78),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R Z1490 u30 30),(R Z6080 u104 104),(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨(R u109 Z2357 109),(R (R Z7359 u16 16) u119 119),(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z177,Z4202,Z177,Z177⟩,⟨(R Z985 u87 87),Z5197,(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1772,(R Z6638 u118 118),Z1772,Z1772⟩,⟨Z2681,(R Z7541 u116 116),Z2681,Z2681⟩⟩,⟨⟨Z335,(R (R Z4706 u63 63) u127 127),Z335,Z335⟩,⟨(R u120 (R u88 Z1242 88) 120),(R (R Z5411 u63 63) u127 127),(R u120 (R u88 Z1242 88) 120),(R u120 (R u88 Z1242 88) 120)⟩,⟨Z1987,(R Z6864 u116 116),Z1987,Z1987⟩,⟨(R u109 Z3139 109),(R (R Z7840 u104 104) u119 119),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨(R u43 Z521 43),(R Z4909 u78 78),(R u43 Z521 43),(R u43 Z521 43)⟩,⟨Z1383,Z5708,Z1383,Z1383⟩,⟨(R u107 Z2230 107),Z7068,(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z3528⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3848,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z809,(R Z5093 u78 78),Z809,Z809⟩,⟨Z1573,(R Z6236 u16 16),Z1573,Z1573⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R (R Z7388 u16 16) u116 116) u118 118),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨(R u1 Z200 1),Z4348,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1017,(R (R Z5246 u63 63) u127 127),Z1017,Z1017⟩,⟨(R u107 Z1827 107),(R (R Z6755 u30 30) u94 94),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2928 113),Z7616,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),(R Z4759 u78 78),(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨Z1283,(R (R Z5502 u63 63) u127 127),Z1283,Z1283⟩,⟨(R (R Z2047 u104 104) u119 119),(R Z6921 u16 16),(R (R Z2047 u104 104) u119 119),(R (R Z2047 u104 104) u119 119)⟩,(R u128 (R (R Z3313 u124 124) u127 127) 128)⟩,⟨⟨Z573,Z4940,Z573,Z573⟩,⟨Z1403,Z5761,Z1403,Z1403⟩,⟨(R u60 (R u43 Z2248 43) 60),(R (R (R Z7142 u30 30) u94 94) u119 119),(R u60 (R u43 Z2248 43) 60),(R u60 (R u43 Z2248 43) 60)⟩,Z3589⟩⟩,⟨⟨⟨Z87,Z3879,Z87,Z87⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R (R Z5137 u63 63) u78 78) u127 127),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R Z1622 u87 87) u127 127),(R Z6336 u118 118),(R (R Z1622 u87 87) u127 127),(R (R Z1622 u87 87) u127 127)⟩,⟨(R u113 Z2516 113),Z7445,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z255,(R (R Z4550 u63 63) u127 127),Z255,Z255⟩,⟨(R Z1089 u87 87),(R (R Z5276 u63 63) u127 127),(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨Z1867,Z6793,Z1867,Z1867⟩,⟨Z2978,(R (R (R Z7738 u30 30) u94 94) u119 119),Z2978,Z2978⟩⟩,⟨⟨(R u65 Z434 65),Z4806,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1315,Z5620,Z1315,Z1315⟩,⟨(R u45 (R u43 Z2114 43) 45),(R (R Z6962 u30 30) u94 94),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,Z3393⟩,⟨⟨Z606,(R (R Z4990 u63 63) u127 127),Z606,Z606⟩,⟨Z1421,(R (R Z5810 u63 63) u127 127),Z1421,Z1421⟩,⟨(R u45 Z2307 45),Z7255,(R u45 Z2307 45),(R u45 Z2307 45)⟩,Z3654⟩⟩,⟨⟨⟨Z141,(R (R Z4117 u63 63) u127 127),Z141,Z141⟩,⟨Z930,(R Z5163 u78 78),Z930,Z930⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z6556 u118 118),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2558 113),Z7491,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z292,(R (R Z4588 u63 63) u127 127),Z292,Z292⟩,⟨(R (R Z1146 u94 94) u118 118),(R (R Z5372 u63 63) u127 127),(R (R Z1146 u94 94) u118 118),(R (R Z1146 u94 94) u118 118)⟩,⟨(R u109 Z1930 109),(R Z6842 u104 104),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u107 Z3045 107),(R (R (R Z7776 u30 30) u94 94) u104 104),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨Z484,Z4860,Z484,Z484⟩,⟨Z1347,Z5663,Z1347,Z1347⟩,⟨Z2204,(R (R Z7022 u104 104) u116 116),Z2204,Z2204⟩,Z3456⟩,⟨⟨(R u45 Z633 45),Z5024,(R u45 Z633 45),(R u45 Z633 45)⟩,⟨Z1442,Z5992,Z1442,Z1442⟩,⟨(R u109 Z2325 109),(R Z7312 u16 16),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3715⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3795,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z752,(R (R (R Z5072 u63 63) u78 78) u127 127),Z752,Z752⟩,⟨Z1505,(R Z6092 u119 119),Z1505,Z1505⟩,⟨(R u109 Z2363 109),(R (R (R (R Z7364 u16 16) u30 30) u94 94) u104 104),(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨Z184,Z4232,Z184,Z184⟩,⟨Z992,(R (R Z5207 u63 63) u127 127),Z992,Z992⟩,⟨Z1777,(R Z6715 u16 16),Z1777,Z1777⟩,⟨(R u113 Z2726 113),(R (R Z7558 u116 116) u119 119),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z348,(R (R Z4730 u63 63) u127 127),Z348,Z348⟩,⟨(R u120 (R u88 Z1246 88) 120),(R (R Z5453 u63 63) u127 127),(R u120 (R u88 Z1246 88) 120),(R u120 (R u88 Z1246 88) 120)⟩,⟨(R (R Z1993 u104 104) u118 118),(R (R Z6874 u116 116) u118 118),(R (R Z1993 u104 104) u118 118),(R (R Z1993 u104 104) u118 118)⟩,(R Z3153 u127 127)⟩,⟨⟨(R u43 Z531 43),(R Z4914 u78 78),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1388,(R (R Z5724 u63 63) u127 127),Z1388,Z1388⟩,⟨(R u107 Z2235 107),(R (R Z7086 u30 30) u94 94),(R u107 Z2235 107),(R u107 Z2235 107)⟩,Z3559⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3860,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z813,(R (R (R Z5101 u63 63) u78 78) u127 127),Z813,Z813⟩,⟨Z1578,(R Z6262 u16 16),Z1578,Z1578⟩,⟨(R Z2483 u104 104),Z7398,(R Z2483 u104 104),(R Z2483 u104 104)⟩⟩,⟨⟨(R u65 Z221 65),Z4430,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u88 Z1026 88),Z5256,(R u88 Z1026 88),(R u88 Z1026 88)⟩,⟨Z1837,(R (R (R Z6770 u16 16) u30 30) u94 94),Z1837,Z1837⟩,⟨Z2946,(R Z7630 u119 119),Z2946,Z2946⟩⟩,⟨⟨Z381,(R (R (R Z4767 u63 63) u78 78) u127 127),Z381,Z381⟩,⟨Z1290,Z5593,Z1290,Z1290⟩,⟨Z2053,(R (R Z6926 u16 16) u104 104),Z2053,Z2053⟩,Z3325⟩,⟨⟨(R Z588 u16 16),Z4947,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1409,(R (R Z5767 u63 63) u127 127),Z1409,Z1409⟩,⟨(R u60 (R u43 Z2252 43) 60),(R (R Z7160 u104 104) u119 119),(R u60 (R u43 Z2252 43) 60),(R u60 (R u43 Z2252 43) 60)⟩,Z3613⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3984,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z883,(R Z5143 u78 78),Z883,Z883⟩,⟨(R (R (R Z1647 u24 24) u30 30) u64 64),(R Z6392 u119 119),(R (R (R Z1647 u24 24) u30 30) u64 64),(R (R (R Z1647 u24 24) u30 30) u64 64)⟩,⟨(R u113 Z2521 113),(R (R Z7453 u30 30) u94 94),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z263,Z4558,Z263,Z263⟩,⟨(R Z1094 u87 87),(R (R Z5302 u63 63) u127 127),(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨(R (R Z1886 u104 104) u116 116),Z6798,(R (R Z1886 u104 104) u116 116),(R (R Z1886 u104 104) u116 116)⟩,⟨Z2990,(R Z7749 u116 116),Z2990,Z2990⟩⟩,⟨⟨Z459,Z4833,Z459,Z459⟩,⟨Z1322,(R (R Z5631 u63 63) u127 127),Z1322,Z1322⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6994,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,Z3399⟩,⟨⟨Z611,(R (R Z5001 u63 63) u127 127),Z611,Z611⟩,⟨Z1425,(R (R Z5831 u63 63) u127 127),Z1425,Z1425⟩,⟨(R u45 Z2312 45),(R (R Z7263 u30 30) u94 94),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3675⟩⟩,⟨⟨⟨Z158,(R Z4122 u78 78),Z158,Z158⟩,⟨Z934,(R Z5170 u78 78),Z934,Z934⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z6574 u30 30) u94 94),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2579 49),(R Z7517 u116 116),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R Z297 u78 78),(R (R Z4645 u63 63) u127 127),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u23 Z1162 23),Z5376,(R u23 Z1162 23),(R u23 Z1162 23)⟩,⟨Z1943,Z6846,Z1943,Z1943⟩,⟨(R (R u60 Z3074 60) u64 64),(R (R (R (R Z7783 u30 30) u94 94) u104 104) u118 118),(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨Z499,(R (R Z4867 u63 63) u127 127),Z499,Z499⟩,⟨(R Z1354 u94 94),Z5667,(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨(R u43 Z2213 43),(R (R Z7028 u116 116) u119 119),(R u43 Z2213 43),(R u43 Z2213 43)⟩,Z3463⟩,⟨⟨(R u109 Z660 109),(R (R Z5041 u63 63) u127 127),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1451,(R Z6037 u16 16),Z1451,Z1451⟩,⟨Z2329,(R (R Z7316 u16 16) u118 118),Z2329,Z2329⟩,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3760,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R Z692 u16 16) u30 30),(R (R Z5056 u63 63) u127 127),(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨(R Z1464 u124 124),(R (R Z6066 u30 30) u94 94),(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨(R u45 Z2334 45),(R (R (R Z7344 u16 16) u30 30) u94 94),(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨Z165,(R Z4156 u78 78),Z165,Z165⟩,⟨Z960,(R (R (R Z5177 u63 63) u78 78) u127 127),Z960,Z960⟩,⟨Z1754,(R (R (R Z6592 u30 30) u94 94) u119 119),Z1754,Z1754⟩,⟨(R (R Z2626 u116 116) u119 119),(R Z7527 u118 118),(R (R Z2626 u116 116) u119 119),(R (R Z2626 u116 116) u119 119)⟩⟩,⟨⟨Z309,Z4688,Z309,Z309⟩,⟨(R u23 Z1167 23),Z5383,(R u23 Z1167 23),(R u23 Z1167 23)⟩,⟨Z1961,(R (R (R Z6852 u30 30) u94 94) u118 118),Z1961,Z1961⟩,⟨Z3105,(R Z7797 u104 104),Z3105,Z3105⟩⟩,⟨⟨(R Z507 u78 78),(R (R Z4882 u63 63) u127 127),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1360,Z5685,Z1360,Z1360⟩,⟨(R u43 Z2223 43),(R Z7055 u16 16),(R u43 Z2223 43),(R u43 Z2223 43)⟩,Z3489⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3816,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z764,(R Z5080 u78 78),Z764,Z764⟩,⟨(R Z1513 u94 94),Z6132,(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R (R Z7373 u16 16) u118 118),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩⟩,⟨⟨Z189,(R (R Z4251 u63 63) u127 127),Z189,Z189⟩,⟨Z1003,(R (R Z5221 u63 63) u127 127),Z1003,Z1003⟩,⟨Z1782,Z6729,Z1782,Z1782⟩,⟨(R Z2757 u56 56),(R Z7593 u118 118),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z353,Z4749,Z353,Z353⟩,⟨Z1267,Z5476,Z1267,Z1267⟩,⟨Z2017,Z6886,Z2017,Z2017⟩,(R (R Z3184 u30 30) u64 64)⟩,⟨⟨(R u107 Z548 107),Z4924,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1393,(R (R Z5752 u63 63) u127 127),Z1393,Z1393⟩,⟨(R u107 Z2240 107),Z7129,(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z3570⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3866,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z826 u78 78),(R Z5125 u78 78),(R Z826 u78 78),(R Z826 u78 78)⟩,⟨(R u23 Z1589 23),(R (R Z6284 u16 16) u119 119),(R u23 Z1589 23),(R u23 Z1589 23)⟩,⟨(R u113 Z2509 113),(R Z7406 u116 116),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u65 Z232 65),Z4470,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u23 Z1044 23),(R (R Z5267 u63 63) u127 127),(R u23 Z1044 23),(R u23 Z1044 23)⟩,⟨Z1853,Z6779,Z1853,Z1853⟩,⟨(R u60 Z2958 60),(R (R (R Z7701 u30 30) u94 94) u118 118),(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨Z390,Z4789,Z390,Z390⟩,⟨Z1304,Z5609,Z1304,Z1304⟩,⟨Z2062,(R Z6941 u116 116),Z2062,Z2062⟩,Z3351⟩,⟨⟨Z596,Z4961,Z596,Z596⟩,⟨Z1414,Z5777,Z1414,Z1414⟩,⟨(R u107 Z2275 107),(R Z7186 u16 16),(R u107 Z2275 107),(R u107 Z2275 107)⟩,Z3618⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4032,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z907,(R Z5151 u78 78),Z907,Z907⟩,⟨(R u88 Z1659 88),(R (R Z6498 u30 30) u94 94),(R u88 Z1659 88),(R u88 Z1659 88)⟩,⟨(R u49 Z2526 49),(R (R Z7459 u30 30) u94 94),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z273,Z4570,Z273,Z273⟩,⟨Z1114,Z5343,Z1114,Z1114⟩,⟨(R u45 Z1892 45),(R (R Z6809 u30 30) u94 94),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R Z2995 u124 124),(R (R Z7759 u116 116) u118 118),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨Z471,Z4844,Z471,Z471⟩,⟨(R Z1333 u30 30),(R (R Z5642 u63 63) u127 127),(R Z1333 u30 30),(R Z1333 u30 30)⟩,⟨Z2178,Z6999,Z2178,Z2178⟩,Z3434⟩,⟨⟨Z616,Z5012,Z616,Z616⟩,⟨Z1430,Z5855,Z1430,Z1430⟩,⟨(R u109 Z2317 109),(R Z7299 u16 16),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3690⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3764,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z696 u30 30),(R Z5063 u78 78),(R Z696 u30 30),(R Z696 u30 30)⟩,⟨(R Z1487 u30 30),Z6074,(R Z1487 u30 30),(R Z1487 u30 30)⟩,⟨(R u45 Z2338 45),(R (R Z7356 u16 16) u104 104),(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨Z174,(R Z4172 u78 78),Z174,Z174⟩,⟨Z982,(R (R (R Z5186 u63 63) u78 78) u127 127),Z982,Z982⟩,⟨Z1769,(R Z6616 u118 118),Z1769,Z1769⟩,⟨(R u60 Z2643 60),(R (R (R Z7534 u30 30) u94 94) u116 116),(R u60 Z2643 60),(R u60 Z2643 60)⟩⟩,⟨⟨Z330,(R (R Z4692 u63 63) u127 127),Z330,Z330⟩,⟨(R u88 Z1239 88),(R (R Z5402 u63 63) u127 127),(R u88 Z1239 88),(R u88 Z1239 88)⟩,⟨Z1967,(R Z6857 u104 104),Z1967,Z1967⟩,⟨(R u45 Z3124 45),(R (R (R Z7833 u104 104) u116 116) u118 118),(R u45 Z3124 45),(R u45 Z3124 45)⟩⟩,⟨⟨Z512,(R Z4905 u78 78),Z512,Z512⟩,⟨Z1371,Z5700,Z1371,Z1371⟩,⟨(R u107 Z2227 107),(R (R Z7062 u16 16) u104 104),(R u107 Z2227 107),(R u107 Z2227 107)⟩,Z3498⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3835,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z775,(R (R (R Z5087 u63 63) u78 78) u127 127),Z775,Z775⟩,⟨(R Z1517 u94 94),(R Z6152 u116 116),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R Z2456 u64 64),(R (R (R Z7383 u16 16) u104 104) u116 116),(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨Z193,Z4276,Z193,Z193⟩,⟨(R Z1014 u24 24),Z5240,(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨(R u107 Z1815 107),(R (R Z6739 u30 30) u94 94),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2916,(R (R (R Z7600 u30 30) u94 94) u116 116),Z2916,Z2916⟩⟩,⟨⟨Z366,(R Z4755 u78 78),Z366,Z366⟩,⟨Z1279,Z5489,Z1279,Z1279⟩,⟨(R (R Z2043 u104 104) u119 119),(R Z6898 u119 119),(R (R Z2043 u104 104) u119 119),(R (R Z2043 u104 104) u119 119)⟩,(R u128 (R u120 Z3304 120) 128)⟩,⟨⟨(R u107 Z557 107),Z4935,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1398,Z5756,Z1398,Z1398⟩,⟨(R u60 (R u43 Z2245 43) 60),(R (R (R Z7139 u30 30) u94 94) u104 104),(R u60 (R u43 Z2245 43) 60),(R u60 (R u43 Z2245 43) 60)⟩,Z3578⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3875,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z5130 u78 78),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1610,(R (R Z6316 u30 30) u94 94),Z1610,Z1610⟩,⟨(R u113 Z2513 113),(R (R Z7435 u30 30) u94 94),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z244,Z4495,Z244,Z244⟩,⟨Z1076,Z5271,Z1076,Z1076⟩,⟨Z1861,(R Z6788 u116 116),Z1861,Z1861⟩,⟨(R u60 Z2962 60),(R (R (R Z7735 u30 30) u94 94) u104 104),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨(R Z401 u104 104),Z4794,(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1309,Z5615,Z1309,Z1309⟩,⟨(R Z2075 u56 56),(R Z6954 u116 116),(R Z2075 u56 56),(R Z2075 u56 56)⟩,Z3373⟩,⟨⟨Z603,Z4982,Z603,Z603⟩,⟨Z1418,Z5794,Z1418,Z1418⟩,⟨(R u45 Z2300 45),(R Z7242 u104 104),(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4048 u63 63) u127 127),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z924,(R Z5157 u78 78),Z924,Z924⟩,⟨(R u128 Z1670 128),Z6540,(R u128 Z1670 128),(R u128 Z1670 128)⟩,⟨(R u49 Z2532 49),(R (R Z7479 u116 116) u118 118),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z285,(R (R Z4585 u63 63) u127 127),Z285,Z285⟩,⟨(R u88 Z1124 88),Z5358,(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨(R u109 Z1918 109),(R Z6834 u116 116),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2999,(R (R (R Z7770 u30 30) u94 94) u104 104),Z2999,Z2999⟩⟩,⟨⟨Z478,Z4857,Z478,Z478⟩,⟨Z1341,Z5653,Z1341,Z1341⟩,⟨Z2201,(R (R (R Z7005 u30 30) u94 94) u118 118),Z2201,Z2201⟩,Z3452⟩,⟨⟨(R u45 Z627 45),Z5016,(R u45 Z627 45),(R u45 Z627 45)⟩,⟨Z1434,Z5956,Z1434,Z1434⟩,⟨(R u109 Z2322 109),(R (R Z7304 u16 16) u119 119),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3710⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3773,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z747 u16 16),(R Z5067 u78 78),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R Z1491 u30 30),(R Z6084 u116 116),(R Z1491 u30 30),(R Z1491 u30 30)⟩,⟨(R u109 Z2358 109),(R Z7360 u16 16),(R u109 Z2358 109),(R u109 Z2358 109)⟩⟩,⟨⟨Z178,Z4220,Z178,Z178⟩,⟨(R Z988 u87 87),Z5198,(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1774,(R (R Z6658 u104 104) u118 118),Z1774,Z1774⟩,⟨(R u49 Z2682 49),Z7550,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z341,(R (R Z4707 u63 63) u127 127),Z341,Z341⟩,⟨(R u120 (R u88 Z1243 88) 120),(R (R Z5417 u63 63) u127 127),(R u120 (R u88 Z1243 88) 120),(R u120 (R u88 Z1243 88) 120)⟩,⟨(R (R Z1990 u104 104) u118 118),(R (R Z6869 u104 104) u116 116),(R (R Z1990 u104 104) u118 118),(R (R Z1990 u104 104) u118 118)⟩,⟨(R u109 Z3141 109),(R (R Z7844 u116 116) u118 118),(R u109 Z3141 109),(R u109 Z3141 109)⟩⟩,⟨⟨(R u43 Z522 43),(R Z4911 u78 78),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1384,Z5710,Z1384,Z1384⟩,⟨(R u107 Z2232 107),Z7069,(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z3531⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3854,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z810,(R Z5094 u78 78),Z810,Z810⟩,⟨(R u23 Z1574 23),(R Z6240 u16 16),(R u23 Z1574 23),(R u23 Z1574 23)⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R Z7390 u16 16) u116 116),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩⟩,⟨⟨(R u1 Z206 1),(R (R Z4368 u63 63) u127 127),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1018,Z5248,Z1018,Z1018⟩,⟨(R u107 Z1828 107),(R Z6764 u16 16),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2934 113),(R (R Z7618 u104 104) u116 116),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),(R Z4761 u78 78),(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨Z1284,(R (R Z5508 u63 63) u127 127),Z1284,Z1284⟩,⟨(R Z2048 u119 119),(R Z6922 u16 16),(R Z2048 u119 119),(R Z2048 u119 119)⟩,Z3317⟩,⟨⟨Z579,Z4942,Z579,Z579⟩,⟨Z1404,Z5762,Z1404,Z1404⟩,⟨(R u43 Z2249 43),(R (R Z7143 u30 30) u94 94),(R u43 Z2249 43),(R u43 Z2249 43)⟩,Z3591⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3881,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z5138 u78 78),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R Z1623 u87 87) u127 127),(R Z6340 u119 119),(R (R Z1623 u87 87) u127 127),(R (R Z1623 u87 87) u127 127)⟩,⟨(R u113 Z2517 113),(R Z7447 u104 104),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z258,(R (R Z4552 u63 63) u127 127),Z258,Z258⟩,⟨(R Z1090 u87 87),(R (R Z5284 u63 63) u127 127),(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨Z1878,Z6795,Z1878,Z1878⟩,⟨Z2979,(R (R Z7739 u30 30) u94 94),Z2979,Z2979⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4812 u63 63) u127 127),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1316,Z5623,Z1316,Z1316⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6969,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,Z3394⟩,⟨⟨Z608,Z4992,Z608,Z608⟩,⟨(R u60 Z1422 60),(R (R Z5816 u63 63) u127 127),(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨(R u45 Z2309 45),(R (R Z7257 u30 30) u94 94),(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3656⟩⟩,⟨⟨⟨Z146,(R (R Z4118 u63 63) u127 127),Z146,Z146⟩,⟨Z931,(R (R (R Z5164 u63 63) u78 78) u127 127),Z931,Z931⟩,⟨(R u49 (R u1 Z1697 1) 49),(R Z6560 u119 119),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R (R Z2574 u116 116) u118 118),(R (R Z7492 u30 30) u94 94),(R (R Z2574 u116 116) u118 118),(R (R Z2574 u116 116) u118 118)⟩⟩,⟨⟨(R Z294 u78 78),(R (R Z4620 u63 63) u127 127),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u23 Z1159 23),Z5373,(R u23 Z1159 23),(R u23 Z1159 23)⟩,⟨(R u109 Z1931 109),(R Z6843 u116 116),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R (R Z3047 u124 124) u127 127),(R (R (R Z7777 u30 30) u94 94) u116 116),(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨Z488,Z4861,Z488,Z488⟩,⟨Z1348,Z5664,Z1348,Z1348⟩,⟨Z2205,(R (R Z7024 u104 104) u119 119),Z2205,Z2205⟩,Z3458⟩,⟨⟨(R u45 Z634 45),Z5027,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1444,(R (R Z5994 u30 30) u94 94),Z1444,Z1444⟩,⟨(R u109 Z2326 109),(R Z7313 u16 16),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3716⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3799,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z753,(R Z5075 u78 78),Z753,Z753⟩,⟨Z1506,(R Z6108 u16 16),Z1506,Z1506⟩,⟨(R Z2381 u78 78),(R (R (R (R Z7365 u16 16) u30 30) u94 94) u116 116),(R Z2381 u78 78),(R Z2381 u78 78)⟩⟩,⟨⟨Z185,Z4236,Z185,Z185⟩,⟨Z993,Z5209,Z993,Z993⟩,⟨Z1778,Z6721,Z1778,Z1778⟩,⟨(R (R Z2731 u118 118) u119 119),(R Z7562 u118 118),(R (R Z2731 u118 118) u119 119),(R (R Z2731 u118 118) u119 119)⟩⟩,⟨⟨(R Z349 u87 87),(R (R Z4732 u63 63) u127 127),(R Z349 u87 87),(R Z349 u87 87)⟩,⟨(R u120 (R u88 Z1247 88) 120),(R (R Z5463 u63 63) u127 127),(R u120 (R u88 Z1247 88) 120),(R u120 (R u88 Z1247 88) 120)⟩,⟨(R Z1994 u118 118),(R (R Z6875 u116 116) u119 119),(R Z1994 u118 118),(R Z1994 u118 118)⟩,Z3158⟩,⟨⟨(R u43 Z532 43),(R Z4915 u78 78),(R u43 Z532 43),(R u43 Z532 43)⟩,⟨Z1389,(R (R Z5731 u63 63) u127 127),Z1389,Z1389⟩,⟨(R u107 Z2236 107),(R Z7090 u116 116),(R u107 Z2236 107),(R u107 Z2236 107)⟩,Z3560⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3861,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z820,(R Z5117 u78 78),Z820,Z820⟩,⟨(R u23 Z1580 23),(R Z6264 u16 16),(R u23 Z1580 23),(R u23 Z1580 23)⟩,⟨(R u49 Z2505 49),Z7401,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u65 Z225 65),(R (R Z4465 u63 63) u127 127),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u88 Z1027 88),(R (R Z5257 u63 63) u127 127),(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨Z1841,(R Z6771 u16 16),Z1841,Z1841⟩,⟨(R u60 Z2947 60),(R (R Z7688 u30 30) u94 94),(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨(R u88 Z382 88),Z4769,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1292,(R (R Z5597 u63 63) u127 127),Z1292,Z1292⟩,⟨Z2054,(R (R Z6928 u16 16) u118 118),Z2054,Z2054⟩,Z3326⟩,⟨⟨Z589,(R (R Z4951 u63 63) u127 127),Z589,Z589⟩,⟨Z1410,Z5769,Z1410,Z1410⟩,⟨(R u107 Z2269 107),(R Z7161 u104 104),(R u107 Z2269 107),(R u107 Z2269 107)⟩,Z3614⟩⟩,⟨⟨⟨Z113,Z3998,Z113,Z113⟩,⟨Z894,(R (R (R Z5147 u63 63) u78 78) u127 127),Z894,Z894⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R Z6414 u30 30) u94 94),(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,⟨Z2522,(R (R (R Z7455 u30 30) u94 94) u104 104),Z2522,Z2522⟩⟩,⟨⟨Z267,Z4560,Z267,Z267⟩,⟨Z1095,(R (R Z5306 u63 63) u127 127),Z1095,Z1095⟩,⟨(R Z1887 u116 116),(R Z6800 u104 104),(R Z1887 u116 116),(R Z1887 u116 116)⟩,⟨Z2991,(R (R Z7754 u104 104) u116 116),Z2991,Z2991⟩⟩,⟨⟨Z460,Z4836,Z460,Z460⟩,⟨Z1323,Z5636,Z1323,Z1323⟩,⟨Z2155,(R Z6995 u104 104),Z2155,Z2155⟩,Z3417⟩,⟨⟨Z612,Z5002,Z612,Z612⟩,⟨(R u60 Z1426 60),(R (R Z5837 u63 63) u127 127),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u109 Z2313 109),(R Z7293 u16 16),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3677⟩⟩,⟨⟨⟨Z159,(R Z4124 u78 78),Z159,Z159⟩,⟨Z936,(R (R (R Z5171 u63 63) u78 78) u127 127),Z936,Z936⟩,⟨Z1731,(R (R (R Z6577 u30 30) u94 94) u104 104),Z1731,Z1731⟩,⟨(R u49 Z2587 49),(R (R Z7522 u30 30) u94 94),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R Z298 u78 78),(R (R Z4647 u63 63) u127 127),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u23 Z1163 23),Z5377,(R u23 Z1163 23),(R u23 Z1163 23)⟩,⟨Z1953,(R (R Z6848 u30 30) u94 94),Z1953,Z1953⟩,⟨(R (R u60 Z3075 60) u64 64),(R (R (R (R Z7784 u30 30) u94 94) u104 104) u119 119),(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨Z500,Z4868,Z500,Z500⟩,⟨(R Z1355 u94 94),Z5670,(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨(R u43 Z2214 43),(R Z7029 u116 116),(R u43 Z2214 43),(R u43 Z2214 43)⟩,Z3464⟩,⟨⟨(R u109 Z663 109),Z5042,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1453,(R Z6038 u16 16),Z1453,Z1453⟩,⟨(R u45 Z2330 45),(R Z7322 u16 16),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3761,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z693 u16 16),(R Z5057 u78 78),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R Z1465 u124 124),(R (R Z6068 u30 30) u94 94),(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨(R u45 Z2335 45),(R (R (R Z7353 u16 16) u30 30) u94 94),(R u45 Z2335 45),(R u45 Z2335 45)⟩⟩,⟨⟨Z166,(R Z4166 u78 78),Z166,Z166⟩,⟨Z970,(R Z5178 u78 78),Z970,Z970⟩,⟨Z1755,(R (R Z6594 u30 30) u94 94),Z1755,Z1755⟩,⟨(R u60 Z2636 60),(R Z7528 u119 119),(R u60 Z2636 60),(R u60 Z2636 60)⟩⟩,⟨⟨(R u23 Z310 23),(R (R Z4689 u63 63) u127 127),(R u23 Z310 23),(R u23 Z310 23)⟩,⟨(R u23 Z1168 23),(R (R Z5389 u63 63) u127 127),(R u23 Z1168 23),(R u23 Z1168 23)⟩,⟨Z1962,(R (R (R Z6853 u30 30) u94 94) u119 119),Z1962,Z1962⟩,⟨(R u45 Z3111 45),(R Z7798 u116 116),(R u45 Z3111 45),(R u45 Z3111 45)⟩⟩,⟨⟨(R Z508 u78 78),(R (R Z4893 u63 63) u127 127),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1361,(R (R Z5686 u63 63) u127 127),Z1361,Z1361⟩,⟨(R u43 Z2224 43),(R Z7058 u16 16),(R u43 Z2224 43),(R u43 Z2224 43)⟩,Z3491⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3817,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z772,(R Z5081 u78 78),Z772,Z772⟩,⟨(R Z1514 u94 94),(R (R Z6134 u30 30) u94 94),(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R (R Z7374 u16 16) u119 119),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩⟩,⟨⟨Z190,(R (R Z4252 u63 63) u127 127),Z190,Z190⟩,⟨Z1004,Z5235,Z1004,Z1004⟩,⟨Z1784,(R Z6732 u16 16),Z1784,Z1784⟩,⟨Z2759,(R (R Z7597 u30 30) u94 94),Z2759,Z2759⟩⟩,⟨⟨Z354,(R (R Z4750 u63 63) u127 127),Z354,Z354⟩,⟨Z1275,Z5481,Z1275,Z1275⟩,⟨Z2018,Z6887,Z2018,Z2018⟩,(R u128 Z3185 128)⟩,⟨⟨(R u107 Z551 107),Z4926,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1394,Z5753,Z1394,Z1394⟩,⟨(R u107 Z2241 107),(R Z7131 u104 104),(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3868,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z827 u78 78),(R (R (R Z5126 u63 63) u78 78) u127 127),(R Z827 u78 78),(R Z827 u78 78)⟩,⟨Z1599,Z6308,Z1599,Z1599⟩,⟨(R u113 Z2510 113),(R Z7408 u119 119),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u65 Z233 65),Z4474,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u23 Z1056 23),Z5268,(R u23 Z1056 23),(R u23 Z1056 23)⟩,⟨Z1856,Z6783,Z1856,Z1856⟩,⟨(R u60 Z2959 60),(R (R Z7703 u30 30) u94 94),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨(R u88 Z391 88),Z4790,(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1305,Z5610,Z1305,Z1305⟩,⟨Z2064,Z6944,Z2064,Z2064⟩,Z3352⟩,⟨⟨Z597,(R (R Z4965 u63 63) u127 127),Z597,Z597⟩,⟨Z1415,(R (R Z5778 u63 63) u127 127),Z1415,Z1415⟩,⟨(R u107 Z2277 107),(R (R Z7193 u30 30) u94 94),(R u107 Z2277 107),(R u107 Z2277 107)⟩,Z3619⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4045 u63 63) u127 127),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z908,(R Z5152 u78 78),Z908,Z908⟩,⟨(R u128 (R u88 Z1660 88) 128),(R Z6516 u116 116),(R u128 (R u88 Z1660 88) 128),(R u128 (R u88 Z1660 88) 128)⟩,⟨(R u49 Z2527 49),(R Z7463 u116 116),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z276,Z4572,Z276,Z276⟩,⟨(R (R Z1116 u24 24) u30 30),Z5347,(R (R Z1116 u24 24) u30 30),(R (R Z1116 u24 24) u30 30)⟩,⟨(R u45 Z1904 45),(R Z6813 u116 116),(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨(R Z2996 u124 124),(R Z7761 u116 116),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨Z472,Z4847,Z472,Z472⟩,⟨Z1335,Z5645,Z1335,Z1335⟩,⟨Z2196,(R (R Z7001 u30 30) u94 94),Z2196,Z2196⟩,Z3436⟩,⟨⟨Z617,Z5013,Z617,Z617⟩,⟨(R u60 Z1431 60),(R (R Z5856 u63 63) u127 127),(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u109 Z2319 109),(R (R Z7301 u16 16) u104 104),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3694⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3765,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z697 u16 16) u30 30),(R Z5064 u78 78),(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨(R Z1488 u30 30),Z6076,(R Z1488 u30 30),(R Z1488 u30 30)⟩,⟨(R u45 Z2339 45),(R (R Z7357 u16 16) u116 116),(R u45 Z2339 45),(R u45 Z2339 45)⟩⟩,⟨⟨Z175,(R (R (R Z4186 u63 63) u78 78) u127 127),Z175,Z175⟩,⟨(R Z983 u87 87),(R (R (R Z5192 u63 63) u78 78) u127 127),(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z1770,(R Z6620 u119 119),Z1770,Z1770⟩,⟨(R u60 Z2648 60),(R (R (R Z7535 u30 30) u94 94) u118 118),(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨Z331,Z4704,Z331,Z331⟩,⟨(R u120 (R u88 Z1240 88) 120),(R (R Z5407 u63 63) u127 127),(R u120 (R u88 Z1240 88) 120),(R u120 (R u88 Z1240 88) 120)⟩,⟨Z1968,(R Z6858 u116 116),Z1968,Z1968⟩,⟨(R u45 Z3125 45),(R (R (R Z7834 u104 104) u116 116) u119 119),(R u45 Z3125 45),(R u45 Z3125 45)⟩⟩,⟨⟨(R u43 Z516 43),(R Z4906 u78 78),(R u43 Z516 43),(R u43 Z516 43)⟩,⟨Z1381,(R (R Z5701 u63 63) u127 127),Z1381,Z1381⟩,⟨(R u107 Z2228 107),(R (R Z7064 u16 16) u118 118),(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z3512⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3845,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z776,(R Z5089 u78 78),Z776,Z776⟩,⟨Z1518,(R Z6160 u119 119),Z1518,Z1518⟩,⟨(R Z2457 u16 16),(R (R (R Z7384 u16 16) u104 104) u118 118),(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨Z194,Z4295,Z194,Z194⟩,⟨(R Z1015 u24 24),Z5241,(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨(R u107 Z1818 107),(R Z6742 u104 104),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2921 113),(R (R (R Z7601 u30 30) u94 94) u118 118),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),(R Z4757 u78 78),(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨Z1280,(R (R Z5493 u63 63) u127 127),Z1280,Z1280⟩,⟨(R Z2044 u104 104),(R (R Z6908 u30 30) u94 94),(R Z2044 u104 104),(R Z2044 u104 104)⟩,(R u128 (R u120 Z3305 120) 128)⟩,⟨⟨(R u107 Z558 107),(R (R Z4936 u63 63) u127 127),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1399,Z5759,Z1399,Z1399⟩,⟨(R u43 Z2246 43),(R (R (R Z7140 u30 30) u94 94) u116 116),(R u43 Z2246 43),(R u43 Z2246 43)⟩,Z3581⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3876,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u49 (R u1 Z849 1) 49),(R Z5132 u78 78),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R Z1619 u87 87),Z6320,(R Z1619 u87 87),(R Z1619 u87 87)⟩,⟨(R u113 Z2514 113),(R Z7438 u104 104),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z247,(R (R Z4510 u63 63) u127 127),Z247,Z247⟩,⟨Z1077,Z5272,Z1077,Z1077⟩,⟨Z1862,(R Z6790 u119 119),Z1862,Z1862⟩,⟨Z2965,(R (R (R Z7736 u30 30) u94 94) u116 116),Z2965,Z2965⟩⟩,⟨⟨Z406,(R (R Z4798 u63 63) u127 127),Z406,Z406⟩,⟨Z1310,(R (R Z5616 u63 63) u127 127),Z1310,Z1310⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6957,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,Z3378⟩,⟨⟨Z604,Z4985,Z604,Z604⟩,⟨Z1419,(R (R Z5795 u63 63) u127 127),Z1419,Z1419⟩,⟨(R u45 Z2301 45),(R (R Z7248 u30 30) u94 94),(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3637⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4084,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z926,(R Z5159 u78 78),Z926,Z926⟩,⟨(R u128 (R u88 Z1671 88) 128),(R Z6545 u104 104),(R u128 (R u88 Z1671 88) 128),(R u128 (R u88 Z1671 88) 128)⟩,⟨(R u113 Z2556 113),(R (R Z7480 u116 116) u119 119),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z286,(R (R Z4586 u63 63) u127 127),Z286,Z286⟩,⟨Z1127,(R (R Z5362 u63 63) u127 127),Z1127,Z1127⟩,⟨(R u109 Z1924 109),(R (R Z6839 u30 30) u94 94),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u60 (R u43 Z3009 43) 60),(R (R (R Z7772 u30 30) u94 94) u118 118),(R u60 (R u43 Z3009 43) 60),(R u60 (R u43 Z3009 43) 60)⟩⟩,⟨⟨Z480,(R (R Z4858 u63 63) u127 127),Z480,Z480⟩,⟨Z1342,Z5655,Z1342,Z1342⟩,⟨Z2202,(R (R Z7007 u30 30) u94 94),Z2202,Z2202⟩,Z3454⟩,⟨⟨(R u45 Z628 45),(R (R Z5020 u63 63) u127 127),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1440,(R Z5968 u16 16),Z1440,Z1440⟩,⟨(R u109 Z2323 109),(R Z7310 u16 16),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3712⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3793,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z748 u16 16),(R Z5068 u78 78),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1503,(R Z6086 u118 118),Z1503,Z1503⟩,⟨(R u109 Z2360 109),(R (R (R Z7362 u16 16) u30 30) u94 94),(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨Z181,Z4221,Z181,Z181⟩,⟨Z989,Z5201,Z989,Z989⟩,⟨Z1775,(R (R Z6676 u116 116) u118 118),Z1775,Z1775⟩,⟨(R u49 Z2688 49),(R (R Z7552 u104 104) u116 116),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z344,(R (R Z4708 u63 63) u127 127),Z344,Z344⟩,⟨(R u88 Z1244 88),Z5435,(R u88 Z1244 88),(R u88 Z1244 88)⟩,⟨(R Z1991 u104 104),(R (R Z6871 u104 104) u119 119),(R Z1991 u104 104),(R Z1991 u104 104)⟩,⟨(R u109 Z3150 109),(R (R Z7849 u118 118) u119 119),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨(R u43 Z525 43),(R Z4912 u78 78),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1385,Z5712,Z1385,Z1385⟩,⟨(R u107 Z2233 107),(R (R Z7073 u30 30) u94 94),(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3536⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3858,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z811,(R Z5095 u78 78),Z811,Z811⟩,⟨Z1575,(R (R (R Z6258 u16 16) u30 30) u94 94),Z1575,Z1575⟩,⟨(R u128 Z2477 128),(R (R (R Z7392 u16 16) u118 118) u119 119),(R u128 Z2477 128),(R u128 Z2477 128)⟩⟩,⟨⟨(R u1 Z207 1),Z4422,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u88 Z1020 88),Z5250,(R u88 Z1020 88),(R u88 Z1020 88)⟩,⟨(R u107 Z1830 107),(R Z6768 u16 16),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2937 113),(R Z7621 u104 104),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),(R Z4763 u78 78),(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨Z1286,Z5587,Z1286,Z1286⟩,⟨Z2050,(R (R (R Z6923 u16 16) u30 30) u94 94),Z2050,Z2050⟩,Z3323⟩,⟨⟨(R Z586 u16 16),Z4943,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1407,Z5763,Z1407,Z1407⟩,⟨(R u60 (R u43 Z2250 43) 60),(R Z7146 u104 104),(R u60 (R u43 Z2250 43) 60),(R u60 (R u43 Z2250 43) 60)⟩,Z3593⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z3970 u63 63) u127 127),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z5141 u78 78),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1625,(R (R Z6366 u30 30) u94 94),Z1625,Z1625⟩,⟨(R u113 Z2518 113),(R Z7448 u116 116),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z261,Z4554,Z261,Z261⟩,⟨(R Z1091 u87 87),(R (R Z5291 u63 63) u127 127),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨(R (R Z1884 u104 104) u116 116),Z6796,(R (R Z1884 u104 104) u116 116),(R (R Z1884 u104 104) u116 116)⟩,⟨Z2982,(R Z7743 u116 116),Z2982,Z2982⟩⟩,⟨⟨(R u65 Z440 65),Z4828,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1317,(R (R Z5624 u63 63) u127 127),Z1317,Z1317⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z6987 u116 116),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,Z3395⟩,⟨⟨Z609,Z4993,Z609,Z609⟩,⟨(R u60 Z1423 60),Z5821,(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u45 Z2310 45),(R (R (R Z7259 u30 30) u94 94) u104 104),(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3661⟩⟩,⟨⟨⟨Z149,(R (R Z4119 u63 63) u127 127),Z149,Z149⟩,⟨Z932,(R Z5165 u78 78),Z932,Z932⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z6570 u30 30) u94 94),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨Z2575,(R Z7496 u116 116),Z2575,Z2575⟩⟩,⟨⟨(R Z295 u78 78),Z4628,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u23 Z1160 23),Z5374,(R u23 Z1160 23),(R u23 Z1160 23)⟩,⟨(R u109 Z1936 109),(R Z6844 u118 118),(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨(R u60 Z3067 60),(R (R (R Z7778 u30 30) u94 94) u118 118),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨Z489,Z4863,Z489,Z489⟩,⟨Z1349,Z5665,Z1349,Z1349⟩,⟨Z2206,(R Z7025 u104 104),Z2206,Z2206⟩,Z3460⟩,⟨⟨(R u109 Z657 109),(R (R Z5028 u63 63) u127 127),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1445,(R Z6012 u116 116),Z1445,Z1445⟩,⟨(R u109 Z2327 109),(R (R Z7314 u16 16) u104 104),(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3800,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z755,(R Z5076 u78 78),Z755,Z755⟩,⟨Z1507,Z6112,Z1507,Z1507⟩,⟨(R u45 (R u43 Z2383 43) 45),(R (R (R (R Z7366 u16 16) u30 30) u94 94) u118 118),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩⟩,⟨⟨Z186,Z4248,Z186,Z186⟩,⟨Z997,Z5210,Z997,Z997⟩,⟨Z1779,(R (R Z6722 u30 30) u94 94),Z1779,Z1779⟩,⟨Z2754,Z7578,Z2754,Z2754⟩⟩,⟨⟨(R Z350 u87 87),(R Z4733 u78 78),(R Z350 u87 87),(R Z350 u87 87)⟩,⟨(R u88 (R Z1248 u87 87) 88),(R (R Z5472 u63 63) u127 127),(R u88 (R Z1248 u87 87) 88),(R u88 (R Z1248 u87 87) 88)⟩,⟨(R (R Z1995 u104 104) u118 118),(R Z6876 u116 116),(R (R Z1995 u104 104) u118 118),(R (R Z1995 u104 104) u118 118)⟩,(R (R Z3180 u30 30) u64 64)⟩,⟨⟨(R u107 Z542 107),(R Z4919 u78 78),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1390,(R (R Z5737 u63 63) u127 127),Z1390,Z1390⟩,⟨(R u107 Z2237 107),(R (R Z7098 u30 30) u94 94),(R u107 Z2237 107),(R u107 Z2237 107)⟩,Z3561⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3862,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z821,(R Z5120 u78 78),Z821,Z821⟩,⟨(R u23 Z1583 23),(R (R Z6269 u16 16) u104 104),(R u23 Z1583 23),(R u23 Z1583 23)⟩,⟨(R u113 Z2506 113),(R (R Z7402 u30 30) u94 94),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z4466 u63 63) u127 127),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u88 Z1032 88),Z5258,(R u88 Z1032 88),(R u88 Z1032 88)⟩,⟨Z1847,(R (R Z6773 u16 16) u104 104),Z1847,Z1847⟩,⟨(R u60 Z2949 60),(R Z7691 u104 104),(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩,⟨⟨Z384,Z4771,Z384,Z384⟩,⟨Z1293,Z5600,Z1293,Z1293⟩,⟨Z2056,(R Z6930 u16 16),Z2056,Z2056⟩,Z3327⟩,⟨⟨(R Z590 u16 16),Z4953,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1411,Z5772,Z1411,Z1411⟩,⟨(R u107 Z2270 107),(R Z7178 u16 16),(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z3615⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4010,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z904,(R Z5148 u78 78),Z904,Z904⟩,⟨(R (R (R (R Z1649 u16 16) u24 24) u30 30) u64 64),(R (R Z6416 u30 30) u94 94),(R (R (R (R Z1649 u16 16) u24 24) u30 30) u64 64),(R (R (R (R Z1649 u16 16) u24 24) u30 30) u64 64)⟩,⟨(R u49 Z2523 49),(R (R (R Z7456 u30 30) u94 94) u116 116),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z269,Z4562,Z269,Z269⟩,⟨Z1101,(R (R Z5312 u63 63) u127 127),Z1101,Z1101⟩,⟨(R (R Z1888 u104 104) u116 116),(R Z6801 u116 116),(R (R Z1888 u104 104) u116 116),(R (R Z1888 u104 104) u116 116)⟩,⟨Z2992,(R (R Z7755 u104 104) u118 118),Z2992,Z2992⟩⟩,⟨⟨Z465,(R (R Z4837 u63 63) u127 127),Z465,Z465⟩,⟨Z1327,(R (R Z5637 u63 63) u127 127),Z1327,Z1327⟩,⟨Z2175,(R Z6996 u116 116),Z2175,Z2175⟩,Z3418⟩,⟨⟨Z613,Z5003,Z613,Z613⟩,⟨Z1427,(R (R Z5842 u63 63) u127 127),Z1427,Z1427⟩,⟨(R u109 Z2314 109),(R Z7294 u16 16),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3680⟩⟩,⟨⟨⟨Z160,(R Z4126 u78 78),Z160,Z160⟩,⟨(R u23 Z941 23),(R Z5172 u78 78),(R u23 Z941 23),(R u23 Z941 23)⟩,⟨Z1742,(R (R (R Z6582 u30 30) u94 94) u116 116),Z1742,Z1742⟩,⟨(R u49 Z2588 49),Z7523,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R Z299 u78 78),(R (R Z4648 u63 63) u127 127),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R u23 Z1164 23),Z5380,(R u23 Z1164 23),(R u23 Z1164 23)⟩,⟨Z1955,(R (R Z6849 u30 30) u94 94),Z1955,Z1955⟩,⟨(R u60 Z3076 60),(R (R (R (R Z7787 u30 30) u94 94) u116 116) u118 118),(R u60 Z3076 60),(R u60 Z3076 60)⟩⟩,⟨⟨Z501,Z4874,Z501,Z501⟩,⟨(R Z1356 u94 94),(R (R Z5671 u63 63) u127 127),(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨(R u43 Z2216 43),(R Z7034 u119 119),(R u43 Z2216 43),(R u43 Z2216 43)⟩,Z3465⟩,⟨⟨(R u109 Z664 109),Z5045,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1456,Z6044,Z1456,Z1456⟩,⟨(R u45 Z2331 45),(R (R (R Z7323 u16 16) u30 30) u94 94),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3762,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z694 u16 16) u30 30),(R Z5058 u78 78),(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨Z1466,Z6070,Z1466,Z1466⟩,⟨(R u45 Z2336 45),(R Z7354 u16 16),(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨Z167,(R Z4168 u78 78),Z167,Z167⟩,⟨Z971,(R Z5181 u78 78),Z971,Z971⟩,⟨Z1756,(R Z6608 u104 104),Z1756,Z1756⟩,⟨(R u60 Z2637 60),(R (R Z7531 u30 30) u94 94),(R u60 Z2637 60),(R u60 Z2637 60)⟩⟩,⟨⟨(R u23 Z320 23),(R (R Z4690 u63 63) u127 127),(R u23 Z320 23),(R u23 Z320 23)⟩,⟨(R (R u23 Z1170 23) u24 24),(R (R Z5396 u63 63) u127 127),(R (R u23 Z1170 23) u24 24),(R (R u23 Z1170 23) u24 24)⟩,⟨Z1964,(R (R Z6854 u30 30) u94 94),Z1964,Z1964⟩,⟨(R u45 Z3113 45),(R (R Z7803 u104 104) u116 116),(R u45 Z3113 45),(R u45 Z3113 45)⟩⟩,⟨⟨(R Z510 u78 78),(R (R Z4897 u63 63) u127 127),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1362,(R (R Z5692 u63 63) u127 127),Z1362,Z1362⟩,⟨(R u43 Z2225 43),(R (R (R Z7059 u16 16) u30 30) u94 94),(R u43 Z2225 43),(R u43 Z2225 43)⟩,Z3493⟩⟩,⟨⟨⟨Z35,Z3823,Z35,Z35⟩,⟨Z773,(R Z5082 u78 78),Z773,Z773⟩,⟨(R Z1515 u94 94),(R (R Z6136 u30 30) u94 94),(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R (R Z7377 u16 16) u104 104),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩⟩,⟨⟨Z191,Z4262,Z191,Z191⟩,⟨Z1005,Z5237,Z1005,Z1005⟩,⟨(R u43 Z1789 43),Z6733,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R Z2760 u56 56),(R (R Z7598 u30 30) u94 94),(R Z2760 u56 56),(R Z2760 u56 56)⟩⟩,⟨⟨Z357,(R Z4752 u78 78),Z357,Z357⟩,⟨Z1276,Z5483,Z1276,Z1276⟩,⟨Z2020,(R (R Z6892 u30 30) u94 94),Z2020,Z2020⟩,(R u128 Z3196 128)⟩,⟨⟨(R u107 Z554 107),Z4927,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1395,Z5754,Z1395,Z1395⟩,⟨(R u43 Z2243 43),Z7135,(R u43 Z2243 43),(R u43 Z2243 43)⟩,Z3574⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3873,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z829 u78 78),(R Z5127 u78 78),(R Z829 u78 78),(R Z829 u78 78)⟩,⟨Z1601,Z6312,Z1601,Z1601⟩,⟨(R u113 Z2511 113),Z7413,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u65 Z237 65),Z4476,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u23 Z1057 23),Z5269,(R u23 Z1057 23),(R u23 Z1057 23)⟩,⟨Z1858,(R (R Z6784 u30 30) u94 94),Z1858,Z1858⟩,⟨(R u60 Z2960 60),(R (R Z7733 u30 30) u94 94),(R u60 Z2960 60),(R u60 Z2960 60)⟩⟩,⟨⟨(R u88 Z393 88),Z4791,(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1306,Z5611,Z1306,Z1306⟩,⟨Z2067,Z6949,Z2067,Z2067⟩,Z3357⟩,⟨⟨Z599,Z4979,Z599,Z599⟩,⟨Z1416,(R (R Z5782 u63 63) u127 127),Z1416,Z1416⟩,⟨(R Z2294 u124 124),(R Z7196 u104 104),(R Z2294 u124 124),(R Z2294 u124 124)⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4046 u63 63) u127 127),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z920,(R Z5155 u78 78),Z920,Z920⟩,⟨(R u128 Z1661 128),(R (R Z6534 u30 30) u94 94),(R u128 Z1661 128),(R u128 Z1661 128)⟩,⟨(R u49 Z2528 49),(R (R Z7474 u104 104) u116 116),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z277,Z4582,Z277,Z277⟩,⟨(R (R Z1121 u24 24) u30 30),(R (R Z5351 u63 63) u127 127),(R (R Z1121 u24 24) u30 30),(R (R Z1121 u24 24) u30 30)⟩,⟨(R u45 Z1905 45),Z6816,(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨Z2997,(R (R Z7763 u118 118) u119 119),Z2997,Z2997⟩⟩,⟨⟨Z475,(R (R Z4848 u63 63) u127 127),Z475,Z475⟩,⟨Z1336,(R (R Z5646 u63 63) u127 127),Z1336,Z1336⟩,⟨Z2198,(R (R (R Z7003 u30 30) u94 94) u104 104),Z2198,Z2198⟩,Z3437⟩,⟨⟨Z618,Z5014,Z618,Z618⟩,⟨(R u60 Z1432 60),(R (R Z5862 u63 63) u127 127),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u109 Z2320 109),(R (R Z7302 u16 16) u116 116),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3707⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3767,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z724,(R Z5065 u78 78),Z724,Z724⟩,⟨(R Z1489 u30 30),(R Z6078 u104 104),(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u109 Z2356 109),(R (R Z7358 u16 16) u118 118),(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨Z176,(R (R (R Z4188 u63 63) u78 78) u127 127),Z176,Z176⟩,⟨(R Z984 u87 87),Z5195,(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z1771,(R Z6630 u104 104),Z1771,Z1771⟩,⟨(R Z2651 u56 56),(R (R (R Z7536 u30 30) u94 94) u119 119),(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨Z333,(R (R Z4705 u63 63) u127 127),Z333,Z333⟩,⟨(R u88 Z1241 88),Z5410,(R u88 Z1241 88),(R u88 Z1241 88)⟩,⟨Z1976,(R Z6863 u104 104),Z1976,Z1976⟩,⟨(R u109 Z3137 109),(R (R Z7838 u104 104) u118 118),(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨(R u43 Z519 43),(R Z4908 u78 78),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1382,(R (R Z5707 u63 63) u127 127),Z1382,Z1382⟩,⟨(R u107 Z2229 107),(R (R Z7065 u16 16) u119 119),(R u107 Z2229 107),(R u107 Z2229 107)⟩,Z3517⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3847,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z808,(R Z5091 u78 78),Z808,Z808⟩,⟨Z1572,(R (R Z6198 u30 30) u94 94),Z1572,Z1572⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z7386 u16 16) u104 104),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨(R u1 Z195 1),(R (R Z4312 u63 63) u127 127),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u88 Z1016 88),Z5245,(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨(R u107 Z1819 107),(R Z6743 u116 116),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2924 113),(R (R (R Z7602 u30 30) u94 94) u119 119),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R Z375 u16 16),(R Z4758 u78 78),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1281,(R (R Z5498 u63 63) u127 127),Z1281,Z1281⟩,⟨(R (R Z2046 u104 104) u119 119),(R Z6917 u16 16),(R (R Z2046 u104 104) u119 119),(R (R Z2046 u104 104) u119 119)⟩,(R u128 (R u120 Z3310 120) 128)⟩,⟨⟨Z565,Z4939,Z565,Z565⟩,⟨Z1400,(R (R Z5760 u63 63) u127 127),Z1400,Z1400⟩,⟨(R u43 Z2247 43),(R (R (R Z7141 u30 30) u94 94) u118 118),(R u43 Z2247 43),(R u43 Z2247 43)⟩,Z3585⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3878,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u49 (R u1 Z850 1) 49),(R Z5133 u78 78),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R (R Z1620 u87 87) u127 127),(R Z6332 u116 116),(R (R Z1620 u87 87) u127 127),(R (R Z1620 u87 87) u127 127)⟩,⟨(R u113 Z2515 113),(R (R Z7444 u30 30) u94 94),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z249,(R (R Z4512 u63 63) u127 127),Z249,Z249⟩,⟨Z1088,Z5275,Z1088,Z1088⟩,⟨Z1863,Z6791,Z1863,Z1863⟩,⟨Z2971,(R (R (R Z7737 u30 30) u94 94) u118 118),Z2971,Z2971⟩⟩,⟨⟨(R u1 Z414 1),Z4800,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1311,Z5617,Z1311,Z1311⟩,⟨(R u45 (R u43 Z2113 43) 45),Z6961,(R u45 (R u43 Z2113 43) 45),(R u45 (R u43 Z2113 43) 45)⟩,Z3392⟩,⟨⟨Z605,Z4989,Z605,Z605⟩,⟨(R u60 Z1420 60),(R (R Z5806 u63 63) u127 127),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u45 Z2304 45),(R Z7251 u104 104),(R u45 Z2304 45),(R u45 Z2304 45)⟩,Z3641⟩⟩,⟨⟨⟨Z139,Z4116,Z139,Z139⟩,⟨Z927,(R Z5160 u78 78),Z927,Z927⟩,⟨Z1678,(R Z6552 u116 116),Z1678,Z1678⟩,⟨(R u113 Z2557 113),(R Z7484 u118 118),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z289,(R (R Z4587 u63 63) u127 127),Z289,Z289⟩,⟨(R u88 Z1133 88),Z5363,(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨(R u109 Z1925 109),Z6840,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u107 Z3041 107),(R (R Z7774 u30 30) u94 94),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨Z483,Z4859,Z483,Z483⟩,⟨Z1343,(R (R Z5662 u63 63) u127 127),Z1343,Z1343⟩,⟨Z2203,(R Z7016 u104 104),Z2203,Z2203⟩,Z3455⟩,⟨⟨(R u45 Z631 45),Z5023,(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1441,Z5972,Z1441,Z1441⟩,⟨(R u109 Z2324 109),(R (R (R Z7311 u16 16) u30 30) u94 94),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3713⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3794,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z749 u16 16),(R Z5071 u78 78),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1504,(R Z6088 u118 118),Z1504,Z1504⟩,⟨(R u109 Z2361 109),(R (R (R Z7363 u16 16) u30 30) u94 94),(R u109 Z2361 109),(R u109 Z2361 109)⟩⟩,⟨⟨Z182,Z4224,Z182,Z182⟩,⟨Z991,Z5203,Z991,Z991⟩,⟨Z1776,(R (R Z6680 u116 116) u119 119),Z1776,Z1776⟩,⟨(R u113 Z2725 113),(R Z7555 u104 104),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R Z347 u87 87),(R (R Z4729 u63 63) u127 127),(R Z347 u87 87),(R Z347 u87 87)⟩,⟨(R u120 (R u88 Z1245 88) 120),(R (R Z5442 u63 63) u127 127),(R u120 (R u88 Z1245 88) 120),(R u120 (R u88 Z1245 88) 120)⟩,⟨(R (R Z1992 u104 104) u118 118),(R Z6872 u104 104),(R (R Z1992 u104 104) u118 118),(R (R Z1992 u104 104) u118 118)⟩,(R u109 Z3151 109)⟩,⟨⟨(R u43 Z530 43),(R Z4913 u78 78),(R u43 Z530 43),(R u43 Z530 43)⟩,⟨Z1387,(R (R Z5716 u63 63) u127 127),Z1387,Z1387⟩,⟨(R u107 Z2234 107),Z7085,(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z3553⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3859,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z812,(R Z5097 u78 78),Z812,Z812⟩,⟨(R u23 Z1577 23),(R (R (R Z6260 u16 16) u30 30) u94 94),(R u23 Z1577 23),(R u23 Z1577 23)⟩,⟨(R u128 Z2480 128),(R (R Z7393 u16 16) u118 118),(R u128 Z2480 128),(R u128 Z2480 128)⟩⟩,⟨⟨(R u1 Z213 1),Z4426,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u88 Z1021 88),Z5253,(R u88 Z1021 88),(R u88 Z1021 88)⟩,⟨Z1833,(R Z6769 u16 16),Z1833,Z1833⟩,⟨Z2942,(R Z7628 u118 118),Z2942,Z2942⟩⟩,⟨⟨Z380,(R Z4766 u78 78),Z380,Z380⟩,⟨Z1287,Z5588,Z1287,Z1287⟩,⟨Z2051,(R Z6924 u16 16),Z2051,Z2051⟩,Z3324⟩,⟨⟨(R Z587 u16 16),Z4944,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1408,Z5766,Z1408,Z1408⟩,⟨(R u43 Z2251 43),(R Z7152 u104 104),(R u43 Z2251 43),(R u43 Z2251 43)⟩,Z3596⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z3980 u78 78),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z5142 u78 78),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R (R Z1646 u16 16) u24 24) u30 30),(R (R Z6368 u30 30) u94 94),(R (R (R Z1646 u16 16) u24 24) u30 30),(R (R (R Z1646 u16 16) u24 24) u30 30)⟩,⟨(R u113 Z2519 113),(R Z7449 u118 118),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z262,Z4556,Z262,Z262⟩,⟨Z1093,Z5301,Z1093,Z1093⟩,⟨(R Z1885 u104 104),(R (R Z6797 u30 30) u94 94),(R Z1885 u104 104),(R Z1885 u104 104)⟩,⟨Z2989,(R Z7748 u104 104),Z2989,Z2989⟩⟩,⟨⟨Z455,Z4829,Z455,Z455⟩,⟨Z1321,Z5630,Z1321,Z1321⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R Z6992 u30 30) u94 94),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,Z3397⟩,⟨⟨Z610,Z4994,Z610,Z610⟩,⟨Z1424,(R (R Z5827 u63 63) u127 127),Z1424,Z1424⟩,⟨(R u45 Z2311 45),(R (R (R Z7261 u30 30) u94 94) u118 118),(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z3672⟩⟩,⟨⟨⟨Z150,(R (R Z4120 u63 63) u127 127),Z150,Z150⟩,⟨Z933,(R Z5167 u78 78),Z933,Z933⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z6572 u30 30) u94 94),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2576 49),(R (R Z7513 u30 30) u94 94),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z296,Z4644,Z296,Z296⟩,⟨(R u23 Z1161 23),Z5375,(R u23 Z1161 23),(R u23 Z1161 23)⟩,⟨Z1939,(R Z6845 u119 119),Z1939,Z1939⟩,⟨(R (R u60 Z3073 60) u64 64),(R (R (R (R Z7782 u30 30) u94 94) u104 104) u116 116),(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩,⟨⟨Z495,Z4866,Z495,Z495⟩,⟨Z1353,Z5666,Z1353,Z1353⟩,⟨(R u43 Z2212 43),(R (R Z7027 u116 116) u118 118),(R u43 Z2212 43),(R u43 Z2212 43)⟩,Z3462⟩,⟨⟨(R u109 Z659 109),(R (R Z5035 u63 63) u127 127),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1447,Z6032,Z1447,Z1447⟩,⟨(R u109 Z2328 109),(R (R Z7315 u16 16) u116 116),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3810,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z756,(R Z5078 u78 78),Z756,Z756⟩,⟨Z1509,Z6120,Z1509,Z1509⟩,⟨(R u45 (R u43 Z2393 43) 45),(R (R (R (R Z7367 u16 16) u30 30) u94 94) u119 119),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩⟩,⟨⟨Z187,(R (R Z4249 u63 63) u127 127),Z187,Z187⟩,⟨Z998,Z5214,Z998,Z998⟩,⟨Z1780,(R Z6725 u104 104),Z1780,Z1780⟩,⟨(R Z2755 u56 56),(R (R Z7579 u30 30) u94 94),(R Z2755 u56 56),(R Z2755 u56 56)⟩⟩,⟨⟨(R Z351 u87 87),Z4736,(R Z351 u87 87),(R Z351 u87 87)⟩,⟨Z1254,Z5473,Z1254,Z1254⟩,⟨Z1996,(R Z6879 u118 118),Z1996,Z1996⟩,(R (R Z3181 u30 30) u64 64)⟩,⟨⟨(R u107 Z545 107),(R (R (R Z4920 u63 63) u78 78) u127 127),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1391,(R (R Z5742 u63 63) u127 127),Z1391,Z1391⟩,⟨(R u107 Z2238 107),(R Z7102 u116 116),(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z3564⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3863,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z824 u78 78),(R Z5121 u78 78),(R Z824 u78 78),(R Z824 u78 78)⟩,⟨Z1584,(R (R Z6272 u16 16) u104 104),Z1584,Z1584⟩,⟨(R u113 Z2507 113),Z7403,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z4467 u63 63) u127 127),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1039 u116 116),Z5259,(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨Z1849,(R (R Z6774 u16 16) u116 116),Z1849,Z1849⟩,⟨(R u60 Z2950 60),(R (R Z7697 u30 30) u94 94),(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩,⟨⟨(R u88 Z385 88),Z4774,(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1301,(R (R Z5607 u63 63) u127 127),Z1301,Z1301⟩,⟨Z2058,Z6936,Z2058,Z2058⟩,Z3328⟩,⟨⟨(R Z591 u16 16),Z4957,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1412,(R (R Z5773 u63 63) u127 127),Z1412,Z1412⟩,⟨(R u107 Z2272 107),(R (R (R Z7179 u16 16) u30 30) u94 94),(R u107 Z2272 107),(R u107 Z2272 107)⟩,Z3616⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4012,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z905,(R Z5149 u78 78),Z905,Z905⟩,⟨(R (R (R Z1650 u16 16) u24 24) u64 64),Z6420,(R (R (R Z1650 u16 16) u24 24) u64 64),(R (R (R Z1650 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2524 49),(R (R (R Z7457 u30 30) u94 94) u118 118),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z270,Z4566,Z270,Z270⟩,⟨Z1102,(R (R Z5326 u63 63) u127 127),Z1102,Z1102⟩,⟨(R (R Z1889 u104 104) u116 116),(R Z6803 u119 119),(R (R Z1889 u104 104) u116 116),(R (R Z1889 u104 104) u116 116)⟩,⟨(R Z2993 u124 124),(R (R Z7756 u104 104) u119 119),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨Z466,Z4838,Z466,Z466⟩,⟨(R Z1329 u30 30),Z5638,(R Z1329 u30 30),(R Z1329 u30 30)⟩,⟨Z2176,(R Z6997 u118 118),Z2176,Z2176⟩,Z3432⟩,⟨⟨Z614,Z5010,Z614,Z614⟩,⟨(R u60 Z1428 60),(R (R Z5846 u63 63) u127 127),(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u109 Z2315 109),(R Z7297 u16 16),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3682⟩⟩,⟨⟨⟨Z161,(R Z4150 u78 78),Z161,Z161⟩,⟨(R u23 Z953 23),(R Z5173 u78 78),(R u23 Z953 23),(R u23 Z953 23)⟩,⟨Z1746,(R (R (R Z6586 u30 30) u94 94) u118 118),Z1746,Z1746⟩,⟨(R u113 Z2616 113),(R Z7525 u104 104),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z300,(R (R Z4672 u63 63) u127 127),Z300,Z300⟩,⟨(R u23 Z1165 23),(R (R Z5381 u63 63) u127 127),(R u23 Z1165 23),(R u23 Z1165 23)⟩,⟨Z1956,(R (R (R Z6850 u30 30) u94 94) u104 104),Z1956,Z1956⟩,⟨(R (R u60 Z3077 60) u64 64),(R (R (R (R Z7791 u30 30) u94 94) u118 118) u119 119),(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩,⟨⟨Z505,(R (R Z4875 u63 63) u127 127),Z505,Z505⟩,⟨(R Z1358 u94 94),Z5672,(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨(R u43 Z2218 43),(R Z7053 u16 16),(R u43 Z2218 43),(R u43 Z2218 43)⟩,Z3467⟩,⟨⟨(R Z665 u78 78),(R (R Z5046 u63 63) u127 127),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R Z1461 u124 124),Z6048,(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨(R u45 Z2332 45),(R Z7324 u16 16),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3758⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33603 ok33603)
