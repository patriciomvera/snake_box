import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1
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
private def s27962 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3539297) (lf 57349) (lf 57349)) (node (lf 106113677910169) (lf 1080950782188306456) (lf 106113677910169) (lf 106113677910169)) (node (lf 117111478853765) (lf 7822284278442500816950) (lf 117111478853765) (lf 117111478853765)) (node (lf 1990819) (lf 9002947931467330224136) (lf 1990819) (lf 1990819))) (node (node (lf 79791760605869319544422404) (lf 10939072540) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 8633913990596238000266) (lf 116553870016540) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 112713566560397) (lf 116009215262728) (lf 112713566560397) (lf 112713566560397)) (node (lf 130307900154029) (lf 8560054940210190172174) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 113810124972175) (lf 864791194952532022) (lf 113810124972175) (lf 113810124972175)) (node (lf 3825639461) (lf 131956428505116) (lf 3825639461) (lf 3825639461)) (node (lf 8855446076609772716176) (lf 116009483894820) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 2023667) (lf 127554087092280) (lf 2023667) (lf 2023667))) (node (node (lf 1677910035) (lf 918813493921284112) (lf 1677910035) (lf 1677910035)) (node (lf 483381) (lf 927847081589604392) (lf 483381) (lf 483381)) (node (lf 614427) (lf 1062965524495695952) (lf 614427) (lf 614427)) (node (lf 3490079) (lf 1098976173398360114) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1335435) (lf 3359091) (lf 1335435) (lf 1335435)) (node (lf 352291) (lf 7084369463003828371480) (lf 352291) (lf 352291)) (node (lf 15503777927) (lf 7600923351756606799930) (lf 15503777927) (lf 15503777927)) (node (lf 16443613413) (lf 6125057699778824273932) (lf 16443613413) (lf 16443613413))) (node (node (lf 2885787659) (lf 116561319460892) (lf 2885787659) (lf 2885787659)) (node (lf 11611185293) (lf 837768490630152220) (lf 11611185293) (lf 11611185293)) (node (lf 44535523139599) (lf 1004380791624548364) (lf 44535523139599) (lf 44535523139599)) (node (lf 132507192090831) (lf 8781713106670514438158) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 1225023080250851340) (lf 900827140340645946) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 1499191) (lf 1080958479172468766) (lf 1499191) (lf 1499191)) (node (lf 9003002018649834406084) (lf 129757338665068) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 958573) (lf 1071986464424575084) (lf 958573) (lf 958573))) (node (node (lf 6715326495144419672198) (lf 131951059337232) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 35738356244511) (lf 7527091331768779194412) (lf 35738356244511) (lf 35738356244511)) (node (lf 2056347) (lf 8781289765007005958152) (lf 2056347) (lf 2056347)) (lf 3227955))) (node (node (node (lf 10000343173) (lf 107215269134371) (lf 10000343173) (lf 10000343173)) (node (lf 1026915284114751620) (lf 8265006119719660945432) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 128107132035269) (lf 900825487046672448) (lf 128107132035269) (lf 128107132035269)) (node (lf 16577781927) (lf 8560145011103226118156) (lf 16577781927) (lf 16577781927))) (node (node (lf 15944059559941) (lf 954870333990141982) (lf 15944059559941) (lf 15944059559941)) (node (lf 11142328850567259275278) (lf 100064014286876) (lf 11142328850567259275278) (lf 11142328850567259275278)) (node (lf 44535523156041) (lf 950367282910494732) (lf 44535523156041) (lf 44535523156041)) (node (lf 16175177937) (lf 747687708834709540) (lf 16175177937) (lf 16175177937))) (node (node (lf 14026940553) (lf 1008913531800387648) (lf 14026940553) (lf 14026940553)) (node (lf 1107989974220161174) (lf 7527136360068471586846) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 2023641) (lf 950357389318963242) (lf 2023641) (lf 2023641)) (node (lf 3293443) (lf 1098968476816965668) (lf 3293443) (lf 3293443))) (node (node (lf 7969714099905612644488) (lf 7527136352371890192400) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 8523341855) (lf 918828890439909420) (lf 8523341855) (lf 8523341855)) (node (lf 778319) (lf 738665109437841416) (lf 778319) (lf 778319)) (lf 3178821))) (node (node (node (lf 10134560903) (lf 107212048416784) (lf 10134560903) (lf 10134560903)) (node (lf 57728185999399) (lf 864777994168942620) (lf 57728185999399) (lf 57728185999399)) (node (lf 13893214411) (lf 1080976074177347656) (lf 13893214411) (lf 13893214411)) (node (lf 7449976939) (lf 855771899660582926) (lf 7449976939) (lf 7449976939))) (node (node (lf 918813498284261508) (lf 864785690951942188) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 133602945179827) (lf 927851479636181020) (lf 133602945179827) (lf 133602945179827)) (node (lf 132505178595529) (lf 1044951121556996110) (lf 132505178595529) (lf 132505178595529)) (node (lf 7852679253) (lf 801734202898137130) (lf 7852679253) (lf 7852679253))) (node (node (lf 46732801187861) (lf 131956429316192) (lf 46732801187861) (lf 46732801187861)) (node (lf 4228341803) (lf 918828887084204072) (lf 4228341803) (lf 4228341803)) (node (lf 6510288921) (lf 1062965522482430002) (lf 6510288921) (lf 6510288921)) (node (lf 3522833) (lf 1062940778772758566) (lf 3522833) (lf 3522833))) (node (node (lf 1946329101) (lf 810731499300290584) (lf 1946329101) (lf 1946329101)) (node (lf 565315) (lf 1080977172346814516) (lf 565315) (lf 565315)) (node (lf 942187) (lf 801715504221143048) (lf 942187) (lf 942187)) (lf 3375445)))) (node (node (node (node (lf 155659) (lf 3342691) (lf 155659) (lf 155659)) (node (lf 123708011454623) (lf 954846689523728408) (lf 123708011454623) (lf 123708011454623)) (node (lf 8412634141899923931268) (lf 1080973873946099766) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7852597349) (lf 8559928838321111941132) (lf 7852597349) (lf 7852597349))) (node (node (lf 84122371432581) (lf 107214463729692) (lf 84122371432581) (lf 84122371432581)) (node (lf 24741897609229) (lf 810742494416699420) (lf 24741897609229) (lf 24741897609229)) (node (lf 114912724033677) (lf 950352988990685192) (lf 114912724033677) (lf 114912724033677)) (node (lf 1080994218402152652) (lf 8781451897892126474254) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 7600770206283894702214) (lf 918841538581725238) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 64325255864357) (lf 837756396002148382) (lf 64325255864357) (lf 64325255864357)) (node (lf 1745107) (lf 122606956314666) (lf 1745107) (lf 1745107)) (node (lf 16577781943) (lf 882809991307231294) (lf 16577781943) (lf 16577781943))) (node (node (lf 3691175955) (lf 131951059238928) (lf 3691175955) (lf 3691175955)) (node (lf 4362510381) (lf 1008919572671741992) (lf 4362510381) (lf 4362510381)) (node (lf 1810643) (lf 1099008066416705644) (lf 1810643) (lf 1810643)) (node (lf 3227941) (lf 1062963868517138488) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1089541) (lf 3449251) (lf 1089541) (lf 1089541)) (node (lf 1400995) (lf 819738703521300504) (lf 1400995) (lf 1400995)) (node (lf 57729796874309) (lf 864793391492759610) (lf 57729796874309) (lf 57729796874309)) (node (lf 16443547813) (lf 8560027917512914272268) (lf 16443547813) (lf 16443547813))) (node (node (lf 5033517067) (lf 16107724828) (lf 5033517067) (lf 5033517067)) (node (lf 1062944631225090188) (lf 954862082686615580) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 100949364644900102929465358) (lf 122606285062156) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1080995317913796814) (lf 87970862792724) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 9731956877) (lf 131953878056995) (lf 9731956877) (lf 9731956877)) (node (lf 34638441930775) (lf 1080962877219045406) (lf 34638441930775) (lf 34638441930775)) (node (lf 729159) (lf 950352990869733412) (lf 729159) (lf 729159)) (node (lf 14093884496544902398014) (lf 7674593222366639472676) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 48932092846089) (lf 7084360451406527102992) (lf 48932092846089) (lf 48932092846089)) (node (lf 4362592287) (lf 1080966176693501996) (lf 4362592287) (lf 4362592287)) (node (lf 794717) (lf 738678308946083848) (lf 794717) (lf 794717)) (lf 3277113))) (node (node (node (lf 11074117765) (lf 878288798419763216) (lf 11074117765) (lf 11074117765)) (node (lf 3691323431) (lf 1080973871932833816) (lf 3691323431) (lf 3691323431)) (node (lf 128106595131529) (lf 1080976073640476736) (lf 128106595131529) (lf 128106595131529)) (node (lf 1621353597059760200) (lf 8707800028486463782924) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 42334217805837) (lf 107212987940894) (lf 42334217805837) (lf 42334217805837)) (node (lf 16174817425) (lf 927843783054671900) (lf 16174817425) (lf 16174817425)) (node (lf 44535523123217) (lf 1044957718492545036) (lf 44535523123217) (lf 44535523123217)) (node (lf 1974505) (lf 855774099891798052) (lf 1974505) (lf 1974505))) (node (node (lf 3422724115) (lf 107215269642304) (lf 3422724115) (lf 3422724115)) (node (lf 35737953558569) (lf 1080969474288910366) (lf 35737953558569) (lf 35737953558569)) (node (lf 1728663) (lf 1004407181917274154) (lf 1728663) (lf 1728663)) (node (lf 3178761) (lf 8560226089090658467876) (lf 3178761) (lf 3178761))) (node (node (lf 972865490711117960) (lf 1080969473349386256) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 105015911309471) (lf 1080963978207084596) (lf 105015911309471) (lf 105015911309471)) (node (lf 1827023) (lf 8560027915313891016712) (lf 1827023) (lf 1827023)) (lf 3342661))) (node (node (node (lf 11208351879) (lf 878296495538143256) (lf 11208351879) (lf 11208351879)) (node (lf 57727112224777) (lf 954849988058529820) (lf 57727112224777) (lf 57727112224777)) (node (lf 13893197963) (lf 1080980472492359756) (lf 13893197963) (lf 13893197963)) (node (lf 16040960235) (lf 1071944681774759950) (lf 16040960235) (lf 16040960235))) (node (node (lf 918828891648401540) (lf 819754099167117364) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 133603213631667) (lf 109959619084316) (lf 133603213631667) (lf 133603213631667)) (node (lf 123709085556937) (lf 1071972719321268238) (lf 123709085556937) (lf 123709085556937)) (node (lf 16443662549) (lf 1044928582776586282) (lf 16443662549) (lf 16443662549))) (node (node (lf 117108257235091) (lf 5829855753602429288464) (lf 117108257235091) (lf 117108257235091)) (node (lf 138001528610995) (lf 837769590141796392) (lf 138001528610995) (lf 138001528610995)) (node (lf 1777877) (lf 127558314950712) (lf 1777877) (lf 1777877)) (node (lf 3375385) (lf 9002866883166711824422) (lf 3375385) (lf 3375385))) (node (node (lf 10551960982613777399830) (lf 900803493189877784) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1630403) (lf 1080987067951611956) (lf 1630403) (lf 1630403)) (node (lf 1925349) (lf 936823494652919816) (lf 1925349) (lf 1925349)) (lf 3408215)))) (node (node (node (node (lf 1204357) (lf 3342697) (lf 1204357) (lf 1204357)) (node (lf 864779649745617040) (lf 7084324427007554584600) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 5302198343) (lf 8265096208204882935862) (lf 5302198343) (lf 5302198343)) (node (lf 7315693605) (lf 765699906978791436) (lf 7315693605) (lf 7315693605))) (node (node (lf 7379382255801213173892) (lf 102265520603164) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 3020201997) (lf 900814488306286620) (lf 3020201997) (lf 3020201997)) (node (lf 130306960629901) (lf 74773166489608) (lf 130306960629901) (lf 130306960629901)) (node (lf 1080994217999302828) (lf 1062927584633225230) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 927828394254614662) (lf 131953610481718) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 99517816152213) (lf 954849988058611742) (lf 99517816152213) (lf 99517816152213)) (node (lf 1744981) (lf 104464342835262) (lf 1744981) (lf 1744981)) (node (lf 2007257) (lf 1098982773421408318) (lf 2007257) (lf 2007257))) (node (node (lf 10671562903) (lf 6715326490739862650896) (lf 10671562903) (lf 10671562903)) (node (lf 532509) (lf 116556688949288) (lf 532509) (lf 532509)) (node (lf 1827019) (lf 630578718380752904) (lf 1827019) (lf 1827019)) (node (lf 3162407) (lf 8707800059272789360708) (lf 3162407) (lf 3162407)))) (node (node (node (lf 4630585349) (lf 3416479) (lf 4630585349) (lf 4630585349)) (node (lf 88255274414894044227608610) (lf 7822257240352062128152) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 57729796874249) (lf 954865384040333370) (lf 57729796874249) (lf 57729796874249)) (node (lf 7047274535) (lf 8560036924712169029644) (lf 7047274535) (lf 7047274535))) (node (node (lf 11476770955) (lf 878300893987373086) (lf 11476770955) (lf 11476770955)) (node (lf 4228210703) (lf 837769590141796380) (lf 4228210703) (lf 4228210703)) (node (lf 131405666967695) (lf 950352989259120652) (lf 131405666967695) (lf 131405666967695)) (node (lf 16175194349) (lf 1098966279941685268) (lf 16175194349) (lf 16175194349))) (node (node (lf 114909770817679) (lf 900827140743299136) (lf 114909770817679) (lf 114909770817679)) (node (lf 93696104730989123407757334) (lf 7822239229252087496734) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 778263) (lf 1044957720103157796) (lf 778263) (lf 778263)) (node (lf 1974497) (lf 7674611236765148987428) (lf 1974497) (lf 1974497))) (node (node (lf 10330573028832560988168) (lf 7084369458605781860368) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 34638576148511) (lf 7600923344060025405484) (lf 34638576148511) (lf 34638576148511)) (node (lf 6241820701) (lf 87970057486344) (lf 6241820701) (lf 6241820701)) (lf 3277117))) (node (node (node (lf 13221798021) (lf 878301992559493136) (lf 13221798021) (lf 13221798021)) (node (lf 126456052375714) (lf 954846692342661144) (lf 126456052375714) (lf 126456052375714)) (node (lf 8560226109437932765320) (lf 1080977173152120896) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 132506789404873) (lf 8781695091172493295628) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 95117487743115) (lf 105564055535656) (lf 95117487743115) (lf 95117487743115)) (node (lf 131954281644176) (lf 102263037575196) (lf 131954281644176) (lf 131954281644176)) (node (lf 53331750395921) (lf 1098994316951322636) (lf 53331750395921) (lf 53331750395921)) (node (lf 7852679219) (lf 1071946882005975076) (lf 7852679219) (lf 7852679219))) (node (node (lf 12013723795) (lf 131954818703432) (lf 12013723795) (lf 12013723795)) (node (lf 31339638497305) (lf 8265096195010743402526) (lf 31339638497305) (lf 31339638497305)) (node (lf 2023623) (lf 1044957720505810986) (lf 2023623) (lf 2023623)) (node (lf 3178765) (lf 8781713118765142343716) (lf 3178765) (lf 3178765))) (node (node (lf 3959660571) (lf 1080977169930895376) (lf 3959660571) (lf 3959660571)) (node (lf 1581121) (lf 1080966177230372916) (lf 1581121) (lf 1581121)) (node (lf 12986944728738600517712) (lf 7674593206973476683784) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3293515))) (node (node (node (lf 7305658333200028598407) (lf 864780748853870616) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 90068884532266470469812234) (lf 94560953106460) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 59928820162629) (lf 1080987070099095636) (lf 59928820162629) (lf 59928820162629)) (node (lf 16846250155) (lf 8707601871202370748430) (lf 16846250155) (lf 16846250155))) (node (node (lf 2080514063) (lf 900827139937992756) (lf 2080514063) (lf 2080514063)) (node (lf 8929061900174174208146) (lf 131955086163996) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 123709085556881) (lf 950352989795991572) (lf 123709085556881) (lf 123709085556881)) (node (lf 16443547829) (lf 97867272749106) (lf 16443547829) (lf 16443547829))) (node (node (lf 117110136316053) (lf 711647907975233552) (lf 117110136316053) (lf 117110136316053)) (node (lf 1126004372998078634) (lf 864793387331960872) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 15101272217) (lf 1044957721847988286) (lf 15101272217) (lf 15101272217)) (node (lf 3375389) (lf 8781451913285289263146) (lf 3375389) (lf 3375389))) (node (node (lf 88521357615247) (lf 131951596109848) (lf 88521357615247) (lf 88521357615247)) (node (lf 55531042054213) (lf 7527109351664846848054) (lf 55531042054213) (lf 55531042054213)) (node (lf 1925351) (lf 1098953083654176776) (lf 1925351) (lf 1925351)) (lf 3473755)))) (node (node (node (node (lf 1204359) (lf 3309933) (lf 1204359) (lf 1204359)) (node (lf 8265006124671624741008) (lf 7084360455804573614104) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 15503794375) (lf 1008906380545622070) (lf 15503794375) (lf 15503794375)) (node (lf 15906709733) (lf 936836692819181580) (lf 15906709733) (lf 15906709733))) (node (node (lf 900803498022609028) (lf 109962102112284) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 11611234469) (lf 1008900880973791260) (lf 11611234469) (lf 11611234469)) (node (lf 8707854109071898132620) (lf 1004417075240370184) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 69826438291535) (lf 8560172033800502018062) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 44531361898505) (lf 864793387331960867) (lf 44531361898505) (lf 44531361898505)) (node (lf 99517749035156) (lf 6715389548831227346974) (lf 99517749035156) (lf 99517749035156)) (node (lf 102762974726248130400632852) (lf 116012436684880) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 8523833403) (lf 1044949473497514064) (lf 8523833403) (lf 8523833403))) (node (node (lf 12282159251) (lf 711647914417700880) (lf 12282159251) (lf 12282159251)) (node (lf 368669) (lf 7527082324569524437036) (lf 368669) (lf 368669)) (node (lf 2056403) (lf 8707493781512778776584) (lf 2056403) (lf 2056403)) (lf 3309867))) (node (node (node (lf 2483200005) (lf 3441023) (lf 2483200005) (lf 2483200005)) (node (lf 99517413499013) (lf 7379562404179991855128) (lf 99517413499013) (lf 99517413499013)) (node (lf 99135754527527676485861384) (lf 7600959383852160712768) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 16577798375) (lf 8707628891700623392780) (lf 16577798375) (lf 16577798375))) (node (node (lf 13624500363) (lf 864780749256523806) (lf 13624500363) (lf 13624500363)) (node (lf 7449600039) (lf 927841584031383580) (lf 7449600039) (lf 7449600039)) (node (lf 8781650092566125297806) (lf 116007872430092) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1974511) (lf 801722101290909716) (lf 1974511) (lf 1974511))) (node (node (lf 10805715085) (lf 927848738507571264) (lf 10805715085) (lf 10805715085)) (node (lf 100617327796375) (lf 8264979101420431556638) (lf 100617327796375) (lf 100617327796375)) (node (lf 103367511432038938879508502) (lf 1004407181648838694) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 3162371) (lf 801730897383931940) (lf 3162371) (lf 3162371))) (node (node (lf 88520954912905) (lf 8264979093723850162192) (lf 88520954912905) (lf 88520954912905)) (node (lf 69823216705567) (lf 864785694911365164) (lf 69823216705567) (lf 69823216705567)) (node (lf 15101305045) (lf 1062937482117349384) (lf 15101305045) (lf 15101305045)) (lf 3473729))) (node (node (node (lf 2617319431) (lf 900827137522073616) (lf 2617319431) (lf 2617319431)) (node (lf 31338833174565) (lf 86864103194652) (lf 31338833174565) (lf 31338833174565)) (node (lf 1663051) (lf 954868682575216704) (lf 1663051) (lf 1663051)) (node (lf 15638241481) (lf 747685508603494414) (lf 15638241481) (lf 15638241481))) (node (node (lf 112709673787525) (lf 13087260712) (lf 112709673787525) (lf 112709673787525)) (node (lf 92487031319406406334308386) (lf 954868679756480540) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 123709085573325) (lf 950352989393338382) (lf 123709085573325) (lf 123709085573325)) (node (lf 16577880243) (lf 855775199403425830) (lf 16577880243) (lf 16577880243))) (node (node (lf 29139004497941) (lf 112163273293900) (lf 29139004497941) (lf 29139004497941)) (node (lf 11511056563710617616408) (lf 1008893186406088734) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 6510288981) (lf 1071979318270083114) (lf 6510288981) (lf 6510288981)) (node (lf 3326221) (lf 8781451911086266007590) (lf 3326221) (lf 3326221))) (node (node (lf 12550660251) (lf 131951060041744) (lf 12550660251) (lf 12550660251)) (node (lf 1581247) (lf 7822284277342989189172) (lf 1581247) (lf 1581247)) (node (lf 15101206689) (lf 765686707202113544) (lf 15101206689) (lf 15101206689)) (lf 3359055))) (node (node (node (lf 40134926016521) (lf 1008913529116033048) (lf 40134926016521) (lf 40134926016521)) (node (lf 129205167022219) (lf 105557411561500) (lf 129205167022219) (lf 129205167022219)) (node (lf 100344237589254090412032012) (lf 116007872749580) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 7315497005) (lf 8560036925811680657422) (lf 7315497005) (lf 7315497005))) (node (node (lf 87420906365067) (lf 131954483036212) (lf 87420906365067) (lf 87420906365067)) (node (lf 31339638579237) (lf 131955220398108) (lf 31339638579237) (lf 31339638579237)) (node (lf 132505178546321) (lf 950367283447365652) (lf 132505178546321) (lf 132505178546321)) (node (lf 2023543) (lf 1098976176351641650) (lf 2023543) (lf 2023543))) (node (node (lf 954862087250813074) (lf 819734300642738192) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 4362559533) (lf 1008908577555300392) (lf 4362559533) (lf 4362559533)) (node (lf 761931) (lf 950373883738456132) (lf 761931) (lf 761931)) (node (lf 3359007) (lf 8707800044979138199594) (lf 3359007) (lf 3359007))) (node (node (lf 8191210140627843104910) (lf 6641539518842936737816) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 117111747322053) (lf 837769594705231926) (lf 117111747322053) (lf 117111747322053)) (node (lf 1990891) (lf 8707745983091911983112) (lf 1990891) (lf 1990891)) (lf 3440993))))) (node (node (node (node (node (lf 90117) (lf 3162467) (lf 90117) (lf 90117)) (node (lf 123705863954585) (lf 711652312464211992) (lf 123705863954585) (lf 123705863954585)) (node (lf 125908377247941) (lf 8265006136212335362102) (lf 125908377247941) (lf 125908377247941)) (node (lf 8929278100447367282850) (lf 8707908112678497615880) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 84122371432583) (lf 94568939094044) (lf 84122371432583) (lf 84122371432583)) (node (lf 1053944578863022218) (lf 123151745089564) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 130305886871693) (lf 122606285029384) (lf 130305886871693) (lf 130305886871693)) (node (lf 132507057823949) (lf 8707628892800135020558) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 113810124955787) (lf 864791188510081078) (lf 113810124955787) (lf 113810124955787)) (node (lf 3825639445) (lf 123153758814236) (lf 3825639445) (lf 3825639445)) (node (lf 1728595) (lf 122606553661476) (lf 1728595) (lf 1728595)) (node (lf 2023655) (lf 129753110380600) (lf 2023655) (lf 2023655))) (node (node (lf 2080579607) (lf 927820693310242832) (lf 2080579607) (lf 2080579607)) (node (lf 3959791645) (lf 1008911876090232872) (lf 3959791645) (lf 3959791645)) (node (lf 1007643) (lf 1062977069569114216) (lf 1007643) (lf 1007643)) (node (lf 3522847) (lf 882809985133166648) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1597579) (lf 3424627) (lf 1597579) (lf 1597579)) (node (lf 417827) (lf 7379517368183718068248) (lf 417827) (lf 417827)) (node (lf 8486430125394151096454) (lf 7822284280641524072506) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15906676933) (lf 6272631652368769122316) (lf 15906676933) (lf 15906676933))) (node (node (lf 5033271307) (lf 123156241842204) (lf 5033271307) (lf 5033271307)) (node (lf 15906218149) (lf 864790088797028380) (lf 15906218149) (lf 15906218149)) (node (lf 61028331806735) (lf 950340894631034892) (lf 61028331806735) (lf 61028331806735)) (node (lf 132507192058063) (lf 738678309751390228) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 1225023080250851336) (lf 918841538850160698) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 34638441930803) (lf 774706005782396958) (lf 34638441930803) (lf 34638441930803)) (node (lf 8117540287063797563540) (lf 130856850292846) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 893021) (lf 6272640672762163413028) (lf 893021) (lf 893021))) (node (node (lf 1253401) (lf 6715389541134645952528) (lf 1253401) (lf 1253401)) (node (lf 69823350956091) (lf 1080963977670213676) (lf 69823350956091) (lf 69823350956091)) (node (lf 9224371956932425629850) (lf 720657313366704136) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3359031))) (node (node (node (lf 11074084997) (lf 878285499884830736) (lf 11074084997) (lf 11074084997)) (node (lf 1026919682161262724) (lf 1080969473886257176) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 114912455598217) (lf 7600977398250670227520) (lf 114912455598217) (lf 114912455598217)) (node (lf 15503777959) (lf 7674728317161321299980) (lf 15503777959) (lf 15503777959))) (node (node (lf 24740957921293) (lf 1008913529518686238) (lf 24740957921293) (lf 24740957921293)) (node (lf 12953428113) (lf 864793387331960860) (lf 12953428113) (lf 12953428113)) (node (lf 53331750412365) (lf 1004410478438940684) (lf 53331750412365) (lf 53331750412365)) (node (lf 1974509) (lf 765702107344224292) (lf 1974509) (lf 1974509))) (node (node (lf 14027071633) (lf 131954281570368) (lf 14027071633) (lf 14027071633)) (node (lf 1107986125593821334) (lf 7600923336363444011038) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1777815) (lf 116009885696042) (lf 1777815) (lf 1777815)) (node (lf 3326211) (lf 8560145024297365651492) (lf 3326211) (lf 3326211))) (node (node (lf 972865490711134356) (lf 7600923328666862616592) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 106115691405495) (lf 1080987067414741036) (lf 106115691405495) (lf 106115691405495)) (node (lf 1040479) (lf 7010501413119470108680) (lf 1040479) (lf 1040479)) (lf 3227973))) (node (node (node (lf 11208302727) (lf 107212584484888) (lf 11208302727) (lf 11208302727)) (node (lf 57727112241161) (lf 900806791724777500) (lf 57727112241161) (lf 57727112241161)) (node (lf 15772262603) (lf 1080977173688991816) (lf 15772262603) (lf 15772262603)) (node (lf 7315742795) (lf 936836692953399310) (lf 7315742795) (lf 7315742795))) (node (node (lf 7527046280383705464964) (lf 878307491996762156) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 102816485367955) (lf 954873077803057180) (lf 102816485367955) (lf 102816485367955)) (node (lf 114912858284177) (lf 1044957718626762766) (lf 114912858284177) (lf 114912858284177)) (node (lf 7852564565) (lf 93469226237994) (lf 7852564565) (lf 7852564565))) (node (node (lf 83417800140907063963435012) (lf 123158389571680) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 3959840811) (lf 131952938418216) (lf 3959840811) (lf 3959840811)) (node (lf 5973286937) (lf 1098994319501459506) (lf 5973286937) (lf 5973286937)) (node (lf 3178773) (lf 1098969576328593446) (lf 3178773) (lf 3178773))) (node (node (lf 10478164980977407000588) (lf 819738698689249304) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 581699) (lf 8265096207105371308084) (lf 581699) (lf 581699)) (node (lf 942147) (lf 7674647250169005228040) (lf 942147) (lf 942147)) (lf 3391829)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3211625) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 106113677861009) (lf 131951596208152) (lf 106113677861009) (lf 106113677861009)) (node (lf 8412670170696942895236) (lf 900819989488533558) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7047258181) (lf 8559955859918876213260) (lf 7047258181) (lf 7047258181))) (node (node (lf 110511187370117) (lf 100066497314844) (lf 110511187370117) (lf 110511187370117)) (node (lf 3020251149) (lf 819749693805658140) (lf 3020251149) (lf 3020251149)) (node (lf 130306960629957) (lf 1004396184519131144) (lf 130306960629957) (lf 130306960629957)) (node (lf 1080994218402152620) (lf 882783596854050830) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 927820697673220230) (lf 954870335600754742) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 3557072917) (lf 864777994169024542) (lf 3557072917) (lf 3557072917)) (node (lf 1728707) (lf 14966587448) (lf 1728707) (lf 1728707)) (node (lf 2023669) (lf 936853186835775550) (lf 2023669) (lf 2023669))) (node (node (lf 3691241495) (lf 79173293146128) (lf 3691241495) (lf 3691241495)) (node (lf 4362510365) (lf 131955220398120) (lf 4362510365) (lf 4362510365)) (node (lf 1810635) (lf 720652915320127496) (lf 1810635) (lf 1810635)) (node (lf 3260709) (lf 1098992666072973368) (lf 3260709) (lf 3260709)))) (node (node (node (lf 872488965) (lf 3187075) (lf 872488965) (lf 872488965)) (node (lf 1466531) (lf 7084387477402337886232) (lf 1466531) (lf 1466531)) (node (lf 44535120437257) (lf 7527172404258653405242) (lf 44535120437257) (lf 44535120437257)) (node (lf 15369543845) (lf 8707601870102859120652) (lf 15369543845) (lf 15369543845))) (node (node (lf 80396297311661228071944203) (lf 13087260700) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 4228210727) (lf 1008905279020367900) (lf 4228210727) (lf 4228210727)) (node (lf 100949364644900102929432590) (lf 1004392886252634124) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 131957436268750) (lf 855771900063236116) (lf 131957436268750) (lf 131957436268750))) (node (node (lf 88520417992841) (lf 131954483085370) (lf 88520417992841) (lf 88520417992841)) (node (lf 65424767508519) (lf 810734802801426462) (lf 65424767508519) (lf 65424767508519)) (node (lf 974937) (lf 1004396186398179364) (lf 974937) (lf 974937)) (node (lf 14093884496544365527102) (lf 8560036937906308562980) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 10330428896601853558792) (lf 1080962876279521296) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 8523358271) (lf 837764097147093036) (lf 8523358271) (lf 8523358271)) (node (lf 6510321693) (lf 747685508200841224) (lf 6510321693) (lf 6510321693)) (lf 3178813))) (node (node (node (lf 13221601413) (lf 107212047712272) (lf 13221601413) (lf 13221601413)) (node (lf 88859811120682653817520134) (lf 1080976070956122136) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 128107132035209) (lf 918839885556187200) (lf 128107132035209) (lf 128107132035209)) (node (lf 1621353597059760168) (lf 8781587004781436207116) (lf 1621353597059760168) (lf 1621353597059760168))) (node (node (lf 80999653353768227677749252) (lf 98966985670696) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12886311056) (lf 954865381221548060) (lf 12886311056) (lf 12886311056)) (node (lf 53331750412305) (lf 1062965519932293132) (lf 53331750412305) (lf 53331750412305)) (node (lf 16175145169) (lf 936838893184614436) (lf 16175145169) (lf 16175145169))) (node (node (lf 10134659219) (lf 918844288233209928) (lf 10134659219) (lf 10134659219)) (node (lf 35737953558553) (lf 864777998329970718) (lf 35737953558553) (lf 35737953558553)) (node (lf 1827015) (lf 950367284923760682) (lf 1827015) (lf 1827015)) (node (lf 3293449) (lf 8707800041680603316260) (lf 3293449) (lf 3293449))) (node (node (lf 1269787) (lf 864770301748576272) (lf 1269787) (lf 1269787)) (node (lf 105565935583414) (lf 819754096684089396) (lf 105565935583414) (lf 105565935583414)) (node (lf 1826975) (lf 8707601867903835865096) (lf 1826975) (lf 1826975)) (lf 3162439))) (node (node (node (lf 13355835527) (lf 878300893584719896) (lf 13355835527) (lf 13355835527)) (node (lf 57728185999369) (lf 1008893184392282140) (lf 57728185999369) (lf 57728185999369)) (node (lf 1679437) (lf 1080987069562224716) (lf 1679437) (lf 1679437)) (node (lf 15906726091) (lf 6125057700878335901710) (lf 15906726091) (lf 15906726091))) (node (node (lf 1171471) (lf 837768497676632116) (lf 1171471) (lf 1171471)) (node (lf 6863008549520194945170) (lf 927853678659469340) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 132505178579145) (lf 1071979316391034894) (lf 132505178579145) (lf 132505178579145)) (node (lf 16443662517) (lf 1062942981286101034) (lf 16443662517) (lf 16443662517))) (node (node (lf 117110136283283) (lf 7084234350616960499728) (lf 117110136283283) (lf 117110136283283)) (node (lf 102816351084699) (lf 864791188308672552) (lf 102816351084699) (lf 102816351084699)) (node (lf 14564368537) (lf 129756532932664) (lf 14564368537) (lf 14564368537)) (node (lf 3408153) (lf 8560226090190170095654) (lf 3408153) (lf 3408153))) (node (node (lf 10551960982613777399822) (lf 918817891967795224) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1663171) (lf 1008905281033994292) (lf 1663171) (lf 1663171)) (node (lf 1990885) (lf 1044909887320424456) (lf 1990885) (lf 1990885)) (lf 3359067)))) (node (node (node (node (lf 1335429) (lf 3178861) (lf 1335429) (lf 1335429)) (node (lf 1008894837821472912) (lf 7600833261072361553944) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 6912811079) (lf 1080980471015964726) (lf 6912811079) (lf 6912811079)) (node (lf 7852564549) (lf 801728703997820940) (lf 7852564549) (lf 7852564549))) (node (node (lf 900799099506311300) (lf 107214866432028) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 7315234853) (lf 918828887084204060) (lf 7315234853) (lf 7315234853)) (node (lf 8707854109071898132676) (lf 122604673761288) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1957999) (lf 1071934784022183950) (lf 1957999) (lf 1957999))) (node (node (lf 1187857) (lf 131953609695286) (lf 1187857) (lf 1187857)) (node (lf 134702322573477) (lf 131951998861342) (lf 134702322573477) (lf 134702322573477)) (node (lf 64327135043605) (lf 122608298491966) (lf 64327135043605) (lf 64327135043605)) (node (lf 135256306680024) (lf 936856485370658884) (lf 135256306680024) (lf 135256306680024))) (node (node (lf 10268893319) (lf 7084261372214724771856) (lf 10268893319) (lf 10268893319)) (node (lf 3557138461) (lf 16107159592) (lf 3557138461) (lf 3557138461)) (node (lf 2056415) (lf 7231754255613330292744) (lf 2056415) (lf 2056415)) (node (lf 3211559) (lf 8707908145663846449220) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1409392645) (lf 3359103) (lf 1409392645) (lf 1409392645)) (node (lf 88255274378863047984037892) (lf 8264979098121896673304) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 99135754527527676485877828) (lf 1080987068354265146) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 7449927751) (lf 765688906225369100) (lf 7449927751) (lf 7449927751))) (node (node (lf 13624254603) (lf 819744752982736926) (lf 13624254603) (lf 13624254603)) (node (lf 7449600043) (lf 864791188308672540) (lf 7449600043) (lf 7449600043)) (node (lf 131405532717199) (lf 1004396184787566604) (lf 131405532717199) (lf 131405532717199)) (node (lf 16175194345) (lf 6567779561946705330196) (lf 16175194345) (lf 16175194345))) (node (node (lf 14026940559) (lf 918839888039215168) (lf 14026940559) (lf 14026940559)) (node (lf 105015642841255) (lf 1080963976730689566) (lf 105015642841255) (lf 105015642841255)) (node (lf 974919) (lf 1062972118612672548) (lf 974919) (lf 974919)) (node (lf 1974465) (lf 8560054952304818077732) (lf 1974465) (lf 1974465))) (node (node (lf 10330573028832560971784) (lf 1080963975791165456) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 69823216705591) (lf 7822284272944942678060) (lf 69823216705591) (lf 69823216705591)) (node (lf 761933) (lf 855771899257929736) (lf 761933) (lf 761933)) (lf 3350935))) (node (node (node (lf 7231862348606289805445) (lf 878304191582781456) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 126455045701766) (lf 1080987066072563736) (lf 126455045701766) (lf 126455045701766)) (node (lf 8560262138234951729288) (lf 927847084810944576) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 15638257865) (lf 9003056020057410568204) (lf 15638257865) (lf 15638257865))) (node (node (lf 112709673787531) (lf 107215269134376) (lf 112709673787531) (lf 112709673787531)) (node (lf 16107700368) (lf 900825483422728220) (lf 16107700368) (lf 16107700368)) (node (lf 53331750363153) (lf 1099000914021089292) (lf 53331750363153) (lf 53331750363153)) (node (lf 8255332403) (lf 1098968479770247204) (lf 8255332403) (lf 8255332403))) (node (node (lf 7748434236364146507923) (lf 109964250038344) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 35737953443865) (lf 1080980469405351966) (lf 35737953443865) (lf 35737953443865)) (node (lf 1630359) (lf 1062965521945559082) (lf 1630359) (lf 1630359)) (node (lf 3244301) (lf 7010528451209908797478) (lf 3244301) (lf 3244301))) (node (node (lf 3959676955) (lf 1080980468465827856) (lf 3959676955) (lf 3959676955)) (node (lf 4362592313) (lf 7379562419573154644020) (lf 4362592313) (lf 4362592313)) (node (lf 1585320401457348696) (lf 8560036922513145774088) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3342667))) (node (node (node (lf 1122313) (lf 878307490654584856) (lf 1122313) (lf 1122313)) (node (lf 102815948431499) (lf 98959536488476) (lf 102815948431499) (lf 102815948431499)) (node (lf 44535388872717) (lf 1008922873220038740) (lf 44535388872717) (lf 44535388872717)) (node (lf 15772246187) (lf 8781388847497343172622) (lf 15772246187) (lf 15772246187))) (node (node (lf 43432789811215) (lf 1008913530995081268) (lf 43432789811215) (lf 43432789811215)) (node (lf 8929061901273685835922) (lf 112158642372636) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 132505178579089) (lf 950357387842568212) (lf 132505178579089) (lf 132505178579089)) (node (lf 16443416757) (lf 855781796473192498) (lf 16443416757) (lf 16443416757))) (node (node (lf 117110136283269) (lf 79167521783824) (lf 117110136283269) (lf 117110136283269)) (node (lf 1126004372998078618) (lf 900822184887795752) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1777865) (lf 1062972120357503038) (lf 1777865) (lf 1777865)) (node (lf 3391773) (lf 1071950177184972842) (lf 3391773) (lf 3391773))) (node (node (lf 105014166282383) (lf 83571339657240) (lf 105014166282383) (lf 105014166282383)) (node (lf 46734143692805) (lf 7822257256844736544822) (lf 46734143692805) (lf 46734143692805)) (node (lf 1990887) (lf 7674701293364533772296) (lf 1990887) (lf 1990887)) (lf 3318163)))) (node (node (node (node (lf 1335431) (lf 3342701) (lf 1335431) (lf 1335431)) (node (lf 1008911880453030032) (lf 7822230218754297856024) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 13490512007) (lf 131953610178614) (lf 13490512007) (lf 13490512007)) (node (lf 16443580645) (lf 1044923083876270092) (lf 16443580645) (lf 16443580645))) (node (node (lf 1138699) (lf 109964249595932) (lf 1138699) (lf 1138699)) (node (lf 11611234445) (lf 131952938418204) (lf 11611234445) (lf 11611234445)) (node (lf 8707854107422429315212) (lf 1044957718224109576) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 8523735143) (lf 8781587005880947834894) (lf 8523735143) (lf 8523735143))) (node (node (lf 44531361882121) (lf 864793393975787578) (lf 44531361882121) (lf 44531361882121)) (node (lf 134152566751396) (lf 6862963501421172195358) (lf 134152566751396) (lf 134152566751396)) (node (lf 134704738771141) (lf 122609506451536) (lf 134704738771141) (lf 134704738771141)) (node (lf 16846315707) (lf 1062963872007028816) (lf 16846315707) (lf 16846315707))) (node (node (lf 10671546503) (lf 918813493921382416) (lf 10671546503) (lf 10671546503)) (node (lf 11658630516849915559964) (lf 810742499382820908) (lf 11658630516849915559964) (lf 11658630516849915559964)) (node (lf 1728667) (lf 639585917635510280) (lf 1728667) (lf 1728667)) (lf 3326251))) (node (node (node (lf 4630683653) (lf 3473791) (lf 4630683653) (lf 4630683653)) (node (lf 125906229502117) (lf 7527136356769936703512) (lf 125906229502117) (lf 125906229502117)) (node (lf 128106595147973) (lf 7822320312737077985344) (lf 128106595147973) (lf 128106595147973)) (node (lf 15638257863) (lf 8560090967907697573900) (lf 15638257863) (lf 15638257863))) (node (node (lf 7453250302387237781643) (lf 878307491057238046) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 7449403407) (lf 954863182198259740) (lf 7449403407) (lf 7449403407)) (node (lf 8781650092566125265038) (lf 122604942196748) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16175194321) (lf 1098959680723943444) (lf 16175194321) (lf 16175194321))) (node (node (lf 14026940557) (lf 954868685058244672) (lf 14026940557) (lf 14026940557)) (node (lf 135801968418983) (lf 1080966175753977886) (lf 135801968418983) (lf 135801968418983)) (node (lf 1777875) (lf 950367284655325222) (lf 1777875) (lf 1777875)) (node (lf 3187075) (lf 9002812838871671652388) (lf 3187075) (lf 3187075))) (node (node (lf 119307280490633) (lf 1080966174814453776) (lf 119307280490633) (lf 119307280490633)) (node (lf 4228309023) (lf 7527172396562072010796) (lf 4228309023) (lf 4228309023)) (node (lf 15101305037) (lf 1098966279136378888) (lf 15101305037) (lf 15101305037)) (lf 3506497))) (node (node (node (lf 4764803079) (lf 918841536031588368) (lf 4764803079) (lf 4764803079)) (node (lf 22542605918217) (lf 774706000279355420) (lf 22542605918217) (lf 22542605918217)) (node (lf 5302231115) (lf 1080987068756918336) (lf 5302231115) (lf 5302231115)) (node (lf 16175145161) (lf 765699907113009166) (lf 16175145161) (lf 16175145161))) (node (node (lf 112711552868493) (lf 878304193461829676) (lf 112711552868493) (lf 112711552868493)) (node (lf 92487031319405306755432466) (lf 1008911876090232860) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 132505178595533) (lf 1004396184921784334) (lf 132505178595533) (lf 132505178595533)) (node (lf 16846315699) (lf 936839992696242214) (lf 16846315699) (lf 16846315699))) (node (node (lf 46731190542357) (lf 131955221356622) (lf 46731190542357) (lf 46731190542357)) (node (lf 11511056563710483300376) (lf 131951999565854) (lf 11511056563710483300376) (lf 11511056563710483300376)) (node (lf 5973385289) (lf 1098994318964588586) (lf 5973385289) (lf 5973385289)) (node (lf 3375377) (lf 855775192826708006) (lf 3375377) (lf 3375377))) (node (node (lf 12550627475) (lf 711652306021744664) (lf 12550627475) (lf 12550627475)) (node (lf 12953575585) (lf 8265006135112823734324) (lf 12953575585) (lf 12953575585)) (node (lf 8302034753247350751392) (lf 7231889363602151653384) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 3457359))) (node (node (node (lf 40134926082057) (lf 131954482806808) (lf 40134926082057) (lf 40134926082057)) (node (lf 837764100167843978) (lf 109955994943516) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 100344827885064449117683724) (lf 950336496316022792) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 13429720636300764741676) (lf 8707610878401625505806) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 113809185431691) (lf 107214464335924) (lf 113809185431691) (lf 113809185431691)) (node (lf 3557187621) (lf 113258154016796) (lf 3557187621) (lf 3557187621)) (node (lf 132506252353681) (lf 1062965520469164052) (lf 132506252353681) (lf 132506252353681)) (node (lf 8523800691) (lf 104464342564920) (lf 8523800691) (lf 8523800691))) (node (node (lf 7822230218758660702340) (lf 837748699420655632) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 4362559517) (lf 131953878057000) (lf 4362559517) (lf 4362559517)) (node (lf 1007709) (lf 1062965523690389572) (lf 1007709) (lf 1007709)) (node (lf 3408159) (lf 8707908131370195288106) (lf 3408159) (lf 3408159))) (node (node (lf 8191210140627843072142) (lf 7084261376612771282968) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 125907840344261) (lf 7379562420672666271798) (lf 125907840344261) (lf 125907840344261)) (node (lf 1925315) (lf 8560226073697495678984) (lf 1925315) (lf 1925315)) (lf 3473761))))) (node (node (node (node (node (lf 90119) (lf 3195235) (lf 90119) (lf 90119)) (node (lf 106113677910161) (lf 819738698689347608) (lf 106113677910161) (lf 106113677910161)) (node (lf 117111747289221) (lf 1080969475899523126) (lf 117111747289221) (lf 117111747289221)) (node (lf 1876069) (lf 720654015100207116) (lf 1876069) (lf 1876069))) (node (node (lf 110510650499207) (lf 107213926793244) (lf 110510650499207) (lf 110510650499207)) (node (lf 1417261) (lf 16106455068) (lf 1417261) (lf 1417261)) (node (lf 121510062301381) (lf 1004392885984198664) (lf 121510062301381) (lf 121510062301381)) (node (lf 132507057823917) (lf 8781415869095107444750) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 113810124955783) (lf 878307492667850806) (lf 113810124955783) (lf 113810124955783)) (node (lf 7852204085) (lf 16107159580) (lf 7852204085) (lf 7852204085)) (node (lf 696403) (lf 122606687879206) (lf 696403) (lf 696403)) (node (lf 2023607) (lf 130852622024760) (lf 2023607) (lf 2023607))) (node (node (lf 1677910023) (lf 954842291477118992) (lf 1677910023) (lf 1677910023)) (node (lf 483373) (lf 131954280759336) (lf 483373) (lf 483373)) (node (lf 104576584825608356753915930) (lf 1062977070374420584) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3178789) (lf 936853181466918968) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1597587) (lf 3178869) (lf 1597587) (lf 1597587)) (node (lf 1351843) (lf 7527091320773662916632) (lf 1351843) (lf 1351843)) (node (lf 1646665) (lf 8265006138411358617658) (lf 1646665) (lf 1646665)) (node (lf 15906676901) (lf 738667308461096972) (lf 15906676901) (lf 15906676901))) (node (node (lf 2885804043) (lf 123158389325852) (lf 2885804043) (lf 2885804043)) (node (lf 15906218125) (lf 900818886352863260) (lf 15906218125) (lf 15906218125)) (node (lf 100949364644900102929465414) (lf 1004384090159480844) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1080995317913796814) (lf 765699907515662356) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 1225023080250834952) (lf 954870335869190202) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 31339772796967) (lf 6715425577628246376478) (lf 31339772796967) (lf 31339772796967)) (node (lf 9003002018649834406036) (lf 134154579869812) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1711434936395595868) (lf 747687701855387684) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 31337759301641) (lf 7084324422609508073488) (lf 31337759301641) (lf 31337759301641)) (node (lf 4362592311) (lf 819749698637578284) (lf 4362592311) (lf 4362592311)) (node (lf 6510321749) (lf 666607515399782408) (lf 6510321749) (lf 6510321749)) (lf 3424567))) (node (node (node (lf 13221568645) (lf 89619861569552) (lf 13221568645) (lf 13221568645)) (node (lf 8412526040113556504708) (lf 864774699795087384) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 128107668906181) (lf 7822338327135587500096) (lf 128107668906181) (lf 128107668906181)) (node (lf 9076870068535266164902) (lf 8560172032700990390284) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 42333143965709) (lf 131951998820382) (lf 42333143965709) (lf 42333143965709)) (node (lf 16174817453) (lf 900822184887795740) (lf 16174817453) (lf 16174817453)) (node (lf 44535523155985) (lf 950373879980359692) (lf 44535523155985) (lf 44535523155985)) (node (lf 16175177937) (lf 801730904363253796) (lf 16175177937) (lf 16175177937))) (node (node (lf 7674566190327676371080) (lf 131954483134528) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 1107989974220062870) (lf 7822284265248361283614) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1728711) (lf 122606955462698) (lf 1728711) (lf 1728711)) (node (lf 3350935) (lf 7674728330355460833316) (lf 3350935) (lf 3350935))) (node (node (lf 972861642219094152) (lf 7822284257551779889168) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 106115691405471) (lf 131952939089964) (lf 106115691405471) (lf 106115691405471)) (node (lf 778271) (lf 7231862342004387381256) (lf 778271) (lf 778271)) (lf 3260741))) (node (node (node (lf 13355786375) (lf 878288798956634136) (lf 13355786375) (lf 13355786375)) (node (lf 31338833158153) (lf 918821190502694940) (lf 31338833158153) (lf 31338833158153)) (node (lf 13758980235) (lf 1080987069293789256) (lf 13758980235) (lf 13758980235)) (node (lf 7315742763) (lf 1044923084010487822) (lf 7315742763) (lf 7315742763))) (node (node (lf 918828891648401546) (lf 918828892922937388) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 133603213615283) (lf 1008916274136809500) (lf 133603213615283) (lf 133603213615283)) (node (lf 123709085573265) (lf 1062965520066510862) (lf 123709085573265) (lf 123709085573265)) (node (lf 7852433461) (lf 855777398426681386) (lf 7852433461) (lf 7852433461))) (node (node (lf 83418980840616371454885892) (lf 16107724926) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 105015911276715) (lf 864790088797028392) (lf 105015911276715) (lf 105015911276715)) (node (lf 15101272277) (lf 122608297689144) (lf 15101272277) (lf 15101272277)) (node (lf 3227925) (lf 8560145025396877279270) (lf 3227925) (lf 3227925))) (node (node (lf 1302559) (lf 837753097467166744) (lf 1302559) (lf 1302559)) (node (lf 614467) (lf 1080980470881746996) (lf 614467) (lf 614467)) (node (lf 106994141370981130044981282) (lf 855758700152291336) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3424597)))) (node (node (node (node (lf 1106053) (lf 3228009) (lf 1106053) (lf 1106053)) (node (lf 123705863905425) (lf 83571339755544) (lf 123705863905425) (lf 123705863905425)) (node (lf 8412670172895966150788) (lf 1080976072969388086) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7047258149) (lf 738678309214519308) (lf 7047258149) (lf 7047258149))) (node (node (lf 110511187435657) (lf 100060054863900) (lf 110511187435657) (lf 110511187435657)) (node (lf 7315234859) (lf 837764092583575580) (lf 7315234859) (lf 7315234859)) (node (lf 121509793800333) (lf 74772361183240) (lf 121509793800333) (lf 121509793800333)) (node (lf 8855504637150434525356) (lf 936826793187803150) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 927828394321764490) (lf 1008913531129298998) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 7852171301) (lf 900806791724859422) (lf 7852171301) (lf 7852171301)) (node (lf 1990867) (lf 104464342736958) (lf 1990867) (lf 1990867)) (node (lf 2023657) (lf 1062953976402378814) (lf 2023657) (lf 2023657))) (node (node (lf 3691175943) (lf 711647908646338576) (lf 3691175943) (lf 3691175943)) (node (lf 532533) (lf 113258154016808) (lf 532533) (lf 532533)) (node (lf 2056413) (lf 6051162634893771505672) (lf 2056413) (lf 2056413)) (node (lf 3309861) (lf 1099009158747635768) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1409359877) (lf 3219847) (lf 1409359877) (lf 1409359877)) (node (lf 1351717) (lf 7379535382582227583000) (lf 1351717) (lf 1351717)) (node (lf 57729259970569) (lf 1080976073237823546) (lf 57729259970569) (lf 57729259970569)) (node (lf 1892455) (lf 747674507715854348) (lf 1892455) (lf 1892455))) (node (node (lf 9597722763) (lf 878296495940796446) (lf 9597722763) (lf 9597722763)) (node (lf 2886000655) (lf 131953475354652) (lf 2886000655) (lf 2886000655)) (node (lf 100949364644899552838074382) (lf 950350790235832332) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 131957436235982) (lf 936836693356052500) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 9731956873) (lf 107214866989114) (lf 9731956873) (lf 9731956873)) (node (lf 34638307680279) (lf 6863008537417445982238) (lf 34638307680279) (lf 34638307680279)) (node (lf 729111) (lf 122606552809508) (lf 729111) (lf 729111)) (node (lf 14093884494345342271550) (lf 8707610890496253411364) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 10330573011789929414664) (lf 810727106220032016) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 69823350956063) (lf 7379562415175108132908) (lf 69823350956063) (lf 69823350956063)) (node (lf 6241820749) (lf 765699906710355976) (lf 6241820749) (lf 6241820749)) (lf 3195197))) (node (node (node (lf 11074183301) (lf 810737552788455440) (lf 11074183301) (lf 11074183301)) (node (lf 127005875298439) (lf 8265096191712208519192) (lf 127005875298439) (lf 127005875298439)) (node (lf 8560262142083443769540) (lf 7822347334334842257472) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 13282128667113555558440) (lf 9002947933666353479692) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 81000834017446539126980612) (lf 107214463729704) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 16107700396) (lf 1008908577555300380) (lf 16107700396) (lf 16107700396)) (node (lf 53331750395977) (lf 1062972117002059788) (lf 53331750395977) (lf 53331750395977)) (node (lf 1974481) (lf 1044925284241702948) (lf 1974481) (lf 1974481))) (node (node (lf 10403094675) (lf 927851487487967304) (lf 10403094675) (lf 10403094675)) (node (lf 31339772715033) (lf 7822320294045380313118) (lf 31339772715033) (lf 31339772715033)) (node (lf 2023647) (lf 950373881993625642) (lf 2023647) (lf 2023647)) (node (lf 3326217) (lf 8707908128071660404772) (lf 3326217) (lf 3326217))) (node (node (lf 2080612379) (lf 1080973871395962896) (lf 2080612379) (lf 2080612379)) (node (lf 105565935583390) (lf 7084387492795500675124) (lf 105565935583390) (lf 105565935583390)) (node (lf 1843297) (lf 747672308692598792) (lf 1843297) (lf 1843297)) (lf 3408201))) (node (node (node (lf 11208417415) (lf 878301993096364056) (lf 11208417415) (lf 11208417415)) (node (lf 1400875) (lf 131951998779420) (lf 1400875) (lf 1400875)) (node (lf 59928551710789) (lf 954876379156611150) (lf 59928551710789) (lf 59928551710789)) (node (lf 15906726059) (lf 6272631653468280750094) (lf 15906726059) (lf 15906726059))) (node (node (lf 1140973579) (lf 864790095440904244) (lf 1140973579) (lf 1140973579)) (node (lf 8929061901273753084066) (lf 954875276826345500) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 114912724066449) (lf 116009215361044) (lf 114912724066449) (lf 114912724066449)) (node (lf 134706483601589) (lf 1071950180540858410) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 99516071190661) (lf 8264825971336519286800) (lf 99516071190661) (lf 99516071190661)) (node (lf 138001260109995) (lf 131953609588776) (lf 138001260109995) (lf 138001260109995)) (node (lf 15101272265) (lf 134154579509304) (lf 15101272265) (lf 15101272265)) (node (lf 3424537) (lf 8707800042780114944038) (lf 3424537) (lf 3424537))) (node (node (lf 10551960982613777367054) (lf 954846689523630104) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 1613893) (lf 131953475960884) (lf 1613893) (lf 1613893)) (node (lf 1876163) (lf 1062924286098341896) (lf 1876163) (lf 1876163)) (lf 3391835)))) (node (node (node (node (lf 1597573) (lf 3195245) (lf 1597573) (lf 1597573)) (node (lf 1008911880453079192) (lf 1080958478769815576) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 98531217785703672605851654) (lf 954863185017077814) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7852564517) (lf 87970325921804) (lf 7852564517) (lf 7852564517))) (node (node (lf 900803497552822404) (lf 105564055535644) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 59926403915789) (lf 927836086473162780) (lf 59926403915789) (lf 59926403915789)) (node (lf 8117504253868195217548) (lf 950367282642059272) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 69826438324303) (lf 1098956382189060110) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 9346855575561) (lf 131954483052598) (lf 9346855575561) (lf 9346855575561)) (node (lf 134702322573461) (lf 86869874638878) (lf 134702322573461) (lf 134702322573461)) (node (lf 102762974726248130400632900) (lf 116011631378500) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 2056315) (lf 1044942876427747396) (lf 2056315) (lf 2056315))) (node (node (lf 12282175639) (lf 8264852992934283558928) (lf 12282175639) (lf 12282175639)) (node (lf 434221) (lf 6715425585324827770924) (lf 434221) (lf 434221)) (node (lf 1826971) (lf 7674476113383164837896) (lf 1826971) (lf 1826971)) (node (lf 3162411) (lf 8707908152260916215888) (lf 3162411) (lf 3162411)))) (node (node (node (lf 2483134469) (lf 3383707) (lf 2483134469) (lf 2483134469)) (node (lf 88255274414891845003001860) (lf 1080966175351324696) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 99135164195684672269221896) (lf 1008908579568877626) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 7449927719) (lf 7674611223571009454092) (lf 7449927719) (lf 7449927719))) (node (node (lf 10403045515) (lf 878301993499017246) (lf 10403045515) (lf 10403045515)) (node (lf 7449436175) (lf 900819985864507420) (lf 7449436175) (lf 7449436175)) (node (lf 8781650092566125297862) (lf 950357387305697292) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16175194345) (lf 738671706507608084) (lf 16175194345) (lf 16175194345))) (node (node (lf 88520417976457) (lf 918841539252813888) (lf 88520417976457) (lf 88520417976457)) (node (lf 105015642841239) (lf 819742002056183838) (lf 105015642841239) (lf 105015642841239)) (node (lf 581655) (lf 950352991003951142) (lf 581655) (lf 581655)) (node (lf 1843393) (lf 8707628904894762926116) (lf 1843393) (lf 1843393))) (node (node (lf 84122774184073) (lf 819734305474789392) (lf 84122774184073) (lf 84122774184073)) (node (lf 4228341791) (lf 8265006130714777223212) (lf 4228341791) (lf 4228341791)) (node (lf 6241755165) (lf 936836692550746120) (lf 6241755165) (lf 6241755165)) (lf 3375425))) (node (node (node (lf 1105927) (lf 864780748316999696) (lf 1105927) (lf 1105927)) (node (lf 1035927981061849222) (lf 1008889887871205400) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 8560262142083443769480) (lf 8265096213702441074752) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16175145189) (lf 720657313769357326) (lf 16175145189) (lf 16175145189))) (node (node (lf 112711552835723) (lf 113260637044776) (lf 112711552835723) (lf 112711552835723)) (node (lf 1466419) (lf 918839882200645660) (lf 1466419) (lf 1466419)) (node (lf 12396576851988690042896) (lf 122606285078542) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 111830139851395719213236274) (lf 765703206855852070) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 1220629) (lf 927853686511222860) (lf 1220629) (lf 1220629)) (node (lf 94298575369917379513745432) (lf 954849990877544478) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 2023575) (lf 1062972119015325738) (lf 2023575) (lf 2023575)) (node (lf 3260685) (lf 8781415882289246978086) (lf 3260685) (lf 3260685))) (node (node (lf 10671579283) (lf 1080987065535692816) (lf 10671579283) (lf 10671579283)) (node (lf 175926223028280) (lf 7527136372163099492404) (lf 175926223028280) (lf 175926223028280)) (node (lf 1585320401457348688) (lf 8707610875103090622472) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3391821))) (node (node (node (lf 22541666230281) (lf 900827138058944536) (lf 22541666230281) (lf 22541666230281)) (node (lf 129205167038635) (lf 100059182333980) (lf 129205167038635) (lf 129205167038635)) (node (lf 59928820162573) (lf 131955623444564) (lf 59928820162573) (lf 59928820162573)) (node (lf 9224444023324234301610) (lf 6272640660667535507470) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 5301739535) (lf 131953475354659) (lf 5301739535) (lf 5301739535)) (node (lf 1482805) (lf 954876376337989660) (lf 1482805) (lf 1482805)) (node (lf 132506252353737) (lf 116008409301012) (lf 132506252353737) (lf 132506252353737)) (node (lf 134705544077493) (lf 936846589766008882) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 810731505810817156) (lf 774698303697944592) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1126004372998013082) (lf 927843783054671912) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 14564270233) (lf 1071979319612260414) (lf 14564270233) (lf 14564270233)) (node (lf 3440925) (lf 8781505956480817807402) (lf 3440925) (lf 3440925))) (node (node (lf 8191075032088930599054) (lf 711652306692849688) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 97926681079912863791333380) (lf 8264979114614571089974) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1892547) (lf 8560145008904202862600) (lf 1892547) (lf 1892547)) (lf 3375457)))) (node (node (node (node (lf 1597575) (lf 3285391) (lf 1597575) (lf 1597575)) (node (lf 303139) (lf 1080962876816392216) (lf 303139) (lf 303139)) (node (lf 15503843527) (lf 7379562422871689527354) (lf 15503843527) (lf 15503843527)) (node (lf 15638241477) (lf 1062937482385784844) (lf 15638241477) (lf 15638241477))) (node (node (lf 1006739467) (lf 113262784528412) (lf 1006739467) (lf 1006739467)) (node (lf 15906218155) (lf 94566456066076) (lf 15906218155) (lf 15906218155)) (node (lf 8707854109071898083468) (lf 1062965519663857672) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7449927759) (lf 8707908115977032499214) (lf 7449927759) (lf 7449927759))) (node (node (lf 1224988445433233416) (lf 864793387533336634) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 134152566751380) (lf 7084324430306089467934) (lf 134152566751380) (lf 134152566751380)) (node (lf 134704738771093) (lf 127558315409512) (lf 134704738771093) (lf 134704738771093)) (node (lf 16846250171) (lf 1071971071261786192) (lf 16846250171) (lf 16846250171))) (node (node (lf 12282224791) (lf 927820693310341136) (lf 12282224791) (lf 12282224791)) (node (lf 1564735) (lf 7084369473998944649260) (lf 1564735) (lf 1564735)) (node (lf 2056395) (lf 7674485120582419595272) (lf 2056395) (lf 2056395)) (lf 3457327))) (node (node (node (lf 4630814725) (lf 3506559) (lf 4630814725) (lf 4630814725)) (node (lf 810742502000967812) (lf 7600923333064909127704) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 110514274869385) (lf 8265042170506912530496) (lf 110514274869385) (lf 110514274869385)) (node (lf 15638257831) (lf 1044912086343680012) (lf 15638257831) (lf 15638257831))) (node (node (lf 1155085) (lf 900827138461597726) (lf 1155085) (lf 1155085)) (node (lf 7449600015) (lf 1008906378532012060) (lf 7449600015) (lf 7449600015)) (node (lf 8781650092016033906830) (lf 950363984375562252) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16175177961) (lf 8781505944386189901844) (lf 16175177961) (lf 16175177961))) (node (node (lf 10805715081) (lf 954870336271843392) (lf 10805715081) (lf 10805715081)) (node (lf 855784546461073558) (lf 837756400565698590) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1827033) (lf 1044957720237375526) (lf 1827033) (lf 1827033)) (node (lf 3227907) (lf 1044925280483213348) (lf 3227907) (lf 3227907))) (node (node (lf 119307817394313) (lf 837748703984304144) (lf 119307817394313) (lf 119307817394313)) (node (lf 8523341879) (lf 900814491930394668) (lf 8523341879) (lf 8523341879)) (node (lf 14832804045) (lf 6125057697579801018376) (lf 14832804045) (lf 14832804045)) (lf 3522881))) (node (node (node (lf 2617368583) (lf 1008913528579162128) (lf 2617368583) (lf 2617368583)) (node (lf 57727112241189) (lf 810734797835190300) (lf 57727112241189) (lf 57727112241189)) (node (lf 5302214667) (lf 1008911878103760960) (lf 5302214667) (lf 5302214667)) (node (lf 1080992019110461640) (lf 801728704132038670) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 112711552835717) (lf 864785690750451747) (lf 112711552835717) (lf 112711552835717)) (node (lf 102816619602099) (lf 131954280759324) (lf 102816619602099) (lf 102816619602099)) (node (lf 114912858316945) (lf 122605076414478) (lf 114912858316945) (lf 114912858316945)) (node (lf 9224480056519836713138) (lf 1044926383753330726) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 46732801155093) (lf 131955624009812) (lf 46732801155093) (lf 46732801155093)) (node (lf 1531963) (lf 837764092583575592) (lf 1531963) (lf 1531963)) (node (lf 5973385241) (lf 116010422566962) (lf 5973385241) (lf 5973385241)) (node (lf 3408145) (lf 936839987327336486) (lf 3408145) (lf 3408145))) (node (node (lf 12550627467) (lf 83565568294936) (lf 12550627467) (lf 12550627467)) (node (lf 1581217) (lf 1080969475765305396) (lf 1581217) (lf 1581217)) (node (lf 843877) (lf 7674611221371986198536) (lf 843877) (lf 843877)) (lf 3539279))) (node (node (node (lf 79790579942186610048679940) (lf 107212585287704) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 1053944578930204834) (lf 112155286634524) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 100344827939109294114947084) (lf 1004379691844468744) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 132507057873101) (lf 8781397854696597929998) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 87420906365063) (lf 878304194132918326) (lf 87420906365063) (lf 87420906365063)) (node (lf 3557187605) (lf 131955623100444) (lf 3557187605) (lf 3557187605)) (node (lf 8855446076609906966672) (lf 1062972117538930708) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 8523800679) (lf 107762877497400) (lf 8523800679) (lf 8523800679))) (node (node (lf 954862087049461892) (lf 864770297587531792) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 532539) (lf 102263037575208) (lf 532539) (lf 532539)) (node (lf 761883) (lf 1062972120760156228) (lf 761883) (lf 761883)) (node (lf 3440927) (lf 8781713122063677227050) (lf 3440927) (lf 3440927))) (node (node (lf 8191210140077751713934) (lf 7822131139562495524888) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 112713432342661) (lf 7527136373262611120182) (lf 112713432342661) (lf 112713432342661)) (node (lf 1925283) (lf 8707800026287440527368) (lf 1925283) (lf 1925283)) (lf 3490145))))) (node (node (node (node (node (lf 155655) (lf 3309923) (lf 155655) (lf 155655)) (node (lf 123705863954577) (lf 837753097467265048) (lf 123705863954577) (lf 123705863954577)) (node (lf 125907840311429) (lf 864791192469504054) (lf 125907840311429) (lf 125907840311429)) (node (lf 7315726437) (lf 6272532573176966791180) (lf 7315726437) (lf 7315726437))) (node (node (lf 110511187370119) (lf 98966985670684) (lf 110511187370119) (lf 110511187370119)) (node (lf 3020251173) (lf 8456044572) (lf 3020251173) (lf 3020251173)) (node (lf 130306155323589) (lf 1004393985495842824) (lf 130306155323589) (lf 130306155323589)) (node (lf 132507057627309) (lf 801718802756026382) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 711647915559436422) (lf 900827140072210486) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 31339638464533) (lf 819741997224230942) (lf 31339638464533) (lf 31339638464533)) (node (lf 942163) (lf 116009886548010) (lf 942163) (lf 942163)) (node (lf 16577880247) (lf 134151156957240) (lf 16577880247) (lf 16577880247))) (node (node (lf 3691192343) (lf 1008885487810871312) (lf 3691192343) (lf 3691192343)) (node (lf 483357) (lf 105561572507688) (lf 483357) (lf 483357)) (node (lf 1827037) (lf 1099008065611399276) (lf 1827037) (lf 1827037)) (node (lf 3195173) (lf 1098982770468175928) (lf 3195173) (lf 3195173)))) (node (node (node (lf 7158066364012550996100) (lf 3252619) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1368227) (lf 1080963976328036376) (lf 1368227) (lf 1368227)) (node (lf 40136939708425) (lf 1080969476167958586) (lf 40136939708425) (lf 40136939708425)) (node (lf 16443547845) (lf 7674584201973245181964) (lf 16443547845) (lf 16443547845))) (node (node (lf 2885902347) (lf 16107462684) (lf 2885902347) (lf 2885902347)) (node (lf 130303739076749) (lf 927840484519739420) (lf 130303739076749) (lf 130303739076749)) (node (lf 100948774286038799349235726) (lf 116009215295500) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 131957436268774) (lf 801728704534691860) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 79724190736521) (lf 1008913531397734458) (lf 79724190736521) (lf 79724190736521)) (node (lf 34638441930791) (lf 7084360459103108497438) (lf 34638441930791) (lf 34638441930791)) (node (lf 9002984002601856041108) (lf 1004393987374891044) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 14093884496544902529118) (lf 7010510435711887654948) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 31337759285257) (lf 6862999522521609830416) (lf 31337759285257) (lf 31337759285257)) (node (lf 69823350956087) (lf 7084387488397454164012) (lf 69823350956087) (lf 69823350956087)) (node (lf 6510321741) (lf 7674512142180183867400) (lf 6510321741) (lf 6510321741)) (lf 3211577))) (node (node (node (lf 10000375941) (lf 107212047613968) (lf 10000375941) (lf 10000375941)) (node (lf 1368103) (lf 7822320290746845429784) (lf 1368103) (lf 1368103)) (node (lf 119310502109321) (lf 8265060184905422045248) (lf 119310502109321) (lf 119310502109321)) (node (lf 1908841) (lf 8560226075896518934540) (lf 1908841) (lf 1908841))) (node (node (lf 42334217707533) (lf 131954482855966) (lf 42334217707533) (lf 42334217707533)) (node (lf 16174653585) (lf 918836583665713180) (lf 16174653585) (lf 16174653585)) (node (lf 53331750412361) (lf 1004417075508805644) (lf 53331750412361) (lf 53331750412361)) (node (lf 16175145169) (lf 90170691354660) (lf 16175145169) (lf 16175145169))) (node (node (lf 1204243) (lf 105564056043584) (lf 1204243) (lf 1204243)) (node (lf 31339772813353) (lf 8265006123018195828766) (lf 31339772813353) (lf 31339772813353)) (node (lf 2023635) (lf 950363986388828202) (lf 2023635) (lf 2023635)) (node (lf 3547567) (lf 8560172045895129923620) (lf 3547567) (lf 3547567))) (node (node (lf 972865490711134344) (lf 8265006115321614434320) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 106115691372703) (lf 7084369478396991160372) (lf 106115691372703) (lf 106115691372703)) (node (lf 1843423) (lf 7674584199774221926408) (lf 1843423) (lf 1843423)) (lf 3293509))) (node (node (node (lf 10134610055) (lf 107212584583192) (lf 10134610055) (lf 10134610055)) (node (lf 57728185999397) (lf 927828389891653660) (lf 57728185999397) (lf 57728185999397)) (node (lf 15772278987) (lf 1080977173957427276) (lf 15772278987) (lf 15772278987)) (node (lf 7449960491) (lf 1062937482520002574) (lf 7449960491) (lf 7449960491))) (node (node (lf 918828891447050372) (lf 131954482970668) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 102816619585683) (lf 131954817695772) (lf 102816619585683) (lf 102816619585683)) (node (lf 132505178595473) (lf 1062972117136277518) (lf 132505178595473) (lf 132505178595473)) (node (lf 13724904574675183108148) (lf 936842191719497770) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 99516071190675) (lf 684626310076760080) (lf 99516071190675) (lf 99516071190675)) (node (lf 105015911276699) (lf 131953475354664) (lf 105015911276699) (lf 105015911276699)) (node (lf 14564368585) (lf 116011630624824) (lf 14564368585) (lf 14564368585)) (node (lf 3277077) (lf 8707718977986822127654) (lf 3277077) (lf 3277077))) (node (node (lf 10551960965571011592206) (lf 864774695634042904) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1614019) (lf 954862085505450036) (lf 1614019) (lf 1614019)) (node (lf 1892581) (lf 882780298319167496) (lf 1892581) (lf 1892581)) (lf 3359063)))) (node (node (node (node (lf 1138821) (lf 3309929) (lf 1138821) (lf 1138821)) (node (lf 123708011454617) (lf 6641602569237720039448) (lf 123708011454617) (lf 123708011454617)) (node (lf 1630279) (lf 1080977172481032246) (lf 1630279) (lf 1630279)) (node (lf 7315693637) (lf 747685508469276684) (lf 7315693637) (lf 7315693637))) (node (node (lf 684626317392527492) (lf 107214597963804) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 59926403964941) (lf 864785690750451740) (lf 59926403964941) (lf 59926403964941)) (node (lf 130305886822541) (lf 116007603994632) (lf 130305886822541) (lf 130305886822541)) (node (lf 1080994218401956012) (lf 1044913185855307790) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 927828394321764486) (lf 131953609588771) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 7852171285) (lf 927828389891735582) (lf 7852171285) (lf 7852171285)) (node (lf 1728659) (lf 116011228725310) (lf 1728659) (lf 1728659)) (node (lf 2007273) (lf 1071961175657136190) (lf 2007273) (lf 2007273))) (node (node (lf 10268893331) (lf 6641539514444890226704) (lf 10268893331) (lf 10268893331)) (node (lf 532525) (lf 1008922871206674472) (lf 532525) (lf 532525)) (node (lf 1810587) (lf 6272523563778688778248) (lf 1810587) (lf 1810587)) (node (lf 3326245) (lf 8781587032269226901566) (lf 3326245) (lf 3326245)))) (node (node (node (lf 2483101701) (lf 3391869) (lf 2483101701) (lf 2483101701)) (node (lf 88253503491431971867082756) (lf 7527109335172172431384) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 57730333810761) (lf 1080980471284400186) (lf 57730333810761) (lf 57730333810761)) (node (lf 7449944167) (lf 7674593209172499939340) (lf 7449944167) (lf 7449944167))) (node (node (lf 10403029131) (lf 810737553727979550) (lf 10403029131) (lf 10403029131)) (node (lf 7449436199) (lf 98964502642716) (lf 7449436199) (lf 7449436199)) (node (lf 131405666967751) (lf 1004393985764278284) (lf 131405666967751) (lf 131405666967751)) (node (lf 131407344877774) (lf 1062937482922655764) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 10805715087) (lf 900825489529700416) (lf 10805715087) (lf 10805715087)) (node (lf 93696104730989123407855638) (lf 7084369466302363254814) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 974931) (lf 1004407181514620964) (lf 974931) (lf 974931)) (node (lf 115457101795695841518534718) (lf 765702100364902436) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 10330573028832560988180) (lf 6863008529720864587792) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 4228341815) (lf 7527136367765052981292) (lf 4228341815) (lf 4228341815)) (node (lf 761941) (lf 801728703729385480) (lf 761941) (lf 761941)) (lf 3244349))) (node (node (node (lf 13221666949) (lf 878300893047848976) (lf 13221666949) (lf 13221666949)) (node (lf 100066766635142) (lf 1080980469002698776) (lf 100066766635142) (lf 100066766635142)) (node (lf 7969930299079227113608) (lf 8265069192104676802624) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16175145191) (lf 8707908114877520871436) (lf 16175145191) (lf 16175145191))) (node (node (lf 81000834017453136196747268) (lf 107214866432040) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 16107536528) (lf 131953878056988) (lf 16107536528) (lf 16107536528)) (node (lf 44535388905489) (lf 1071979316256817164) (lf 44535388905489) (lf 44535388905489)) (node (lf 1990771) (lf 1062939682751217700) (lf 1990771) (lf 1990771))) (node (node (lf 12013707411) (lf 954873085252239432) (lf 12013707411) (lf 12013707411)) (node (lf 35737953542185) (lf 1080976071358775326) (lf 35737953542185) (lf 35737953542185)) (node (lf 1826967) (lf 1044951123436044330) (lf 1826967) (lf 1826967)) (node (lf 3358987) (lf 8781695104366632828964) (lf 3358987) (lf 3358987))) (node (node (lf 1946378251) (lf 1080976070419251216) (lf 1946378251) (lf 1946378251)) (node (lf 105565935550622) (lf 8264979113515059462196) (lf 105565935550622) (lf 105565935550622)) (node (lf 12986944728738600517712) (lf 7010510420318724866056) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3424585))) (node (node (node (lf 13356032135) (lf 878304192119652376) (lf 13356032135) (lf 13356032135)) (node (lf 3959791659) (lf 86869874556956) (lf 3959791659) (lf 3959791659)) (node (lf 42336231399437) (lf 1080987069696442446) (lf 42336231399437) (lf 42336231399437)) (node (lf 16040943787) (lf 8560027918612425900046) (lf 16040943787) (lf 16040943787))) (node (node (lf 1140973575) (lf 878307492533633076) (lf 1140973575) (lf 1140973575)) (node (lf 8929043885775664726162) (lf 1008918473160097820) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 132506252353741) (lf 950350790772703252) (lf 132506252353741) (lf 132506252353741)) (node (lf 16443547861) (lf 1098971778305130538) (lf 16443547861) (lf 16443547861))) (node (node (lf 117108257235077) (lf 1080947483116503056) (lf 117108257235077) (lf 117108257235077)) (node (lf 855786745484361882) (lf 100064014286888) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1843417) (lf 1004417078864248894) (lf 1843417) (lf 1843417)) (node (lf 3522841) (lf 8707908129171172032550) (lf 3522841) (lf 3522841))) (node (node (lf 86441664369572064459407374) (lf 1008889885857382424) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 46734412161093) (lf 7084387493895012302902) (lf 46734412161093) (lf 46734412161093)) (node (lf 1876131) (lf 1071931485487300616) (lf 1876131) (lf 1876131)) (lf 3440987)))) (node (node (node (node (lf 1138823) (lf 3244397) (lf 1138823) (lf 1138823)) (node (lf 1008911880453079184) (lf 6715425574329711493144) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 13893181639) (lf 1080987068085829686) (lf 13893181639) (lf 13893181639)) (node (lf 6778560549) (lf 855771899526365196) (lf 6778560549) (lf 6778560549))) (node (node (lf 900803498022609030) (lf 107215269134364) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 7315234829) (lf 954857684640038940) (lf 7315234829) (lf 7315234829)) (node (lf 8707800064226900869260) (lf 950373879711924232) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 8523735147) (lf 8781505941087655018510) (lf 8523735147) (lf 8523735147))) (node (node (lf 44531361898509) (lf 107214598553654) (lf 44531361898509) (lf 44531361898509)) (node (lf 134702322458773) (lf 6641602572536254922782) (lf 134702322458773) (lf 134702322458773)) (node (lf 102762089264516544363790356) (lf 122608701145156) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 1040507) (lf 1062957274937262148) (lf 1040507) (lf 1040507))) (node (node (lf 10671546515) (lf 1080950781651435536) (lf 10671546515) (lf 10671546515)) (node (lf 434205) (lf 7084360466799689891884) (lf 434205) (lf 434205)) (node (lf 1728715) (lf 8559919828922833928200) (lf 1728715) (lf 1728715)) (node (lf 3244331) (lf 8781713156148537688168) (lf 3244331) (lf 3244331)))) (node (node (node (lf 4630618117) (lf 3408255) (lf 4630618117) (lf 4630618117)) (node (lf 88255274414894044026257412) (lf 837753102030815256) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 99135754527527676485877768) (lf 131953878614074) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 16040927463) (lf 8560054939110678544396) (lf 16040927463) (lf 16040927463))) (node (node (lf 11476787339) (lf 878304192522305566) (lf 11476787339) (lf 11476787339)) (node (lf 4228177935) (lf 918834384642424860) (lf 4228177935) (lf 4228177935)) (node (lf 8191291231262545068174) (lf 1004400582834143244) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16175194321) (lf 9002749779680795328532) (lf 16175194321) (lf 16175194321))) (node (node (lf 9731940489) (lf 927847087293972544) (lf 9731940489) (lf 9731940489)) (node (lf 135802505322675) (lf 7084387480700872769566) (lf 135802505322675) (lf 135802505322675)) (node (lf 974871) (lf 122606687027238) (lf 974871) (lf 974871)) (node (lf 16107962560) (lf 8781415881189735350308) (lf 16107962560) (lf 16107962560))) (node (node (lf 88520954929289) (lf 7084387473004291375120) (lf 88520954929289) (lf 88520954929289)) (node (lf 8523341883) (lf 1080969475228434476) (lf 8523341883) (lf 8523341883)) (node (lf 761885) (lf 1044923083607834632) (lf 761885) (lf 761885)) (lf 3440961))) (node (node (node (lf 1006706695) (lf 878307490117713936) (lf 1006706695) (lf 1006706695)) (node (lf 1035927981061849222) (lf 131951596912664) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 8560262142083443753096) (lf 1080980471687053376) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 132506789388489) (lf 738678309348737038) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 95117487743109) (lf 16107724840) (lf 95117487743109) (lf 95117487743109)) (node (lf 92484965266054652776169490) (lf 927847081589604380) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 114912858317001) (lf 1004392886386851854) (lf 114912858317001) (lf 114912858317001)) (node (lf 16443662515) (lf 91270202982438) (lf 16443662515) (lf 16443662515))) (node (node (lf 46731190509587) (lf 131955087138892) (lf 46731190509587) (lf 46731190509587)) (node (lf 11511056563710617616424) (lf 1080987066475216926) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 9076798002143725928598) (lf 1071972721200316458) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 3293453) (lf 7010564480006927826982) (lf 3293453) (lf 3293453))) (node (node (lf 10671579275) (lf 1008885489824694288) (lf 10671579275) (lf 10671579275)) (node (lf 12953575585) (lf 7600923348458071916596) (lf 12953575585) (lf 12953575585)) (node (lf 1585320401457315920) (lf 9002758780282980319240) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3457357))) (node (node (node (lf 40133852274697) (lf 954870333587488792) (lf 40133852274697) (lf 40133852274697)) (node (lf 129204227498123) (lf 102258474024988) (lf 129204227498123) (lf 129204227498123)) (node (lf 59928551661581) (lf 131956428750944) (lf 59928551661581) (lf 59928551661581)) (node (lf 1941613) (lf 747675607227482126) (lf 1941613) (lf 1941613))) (node (node (lf 5301854223) (lf 131953476263988) (lf 5301854223) (lf 5301854223)) (node (lf 3825639475) (lf 1008919572671741980) (lf 3825639475) (lf 3825639475)) (node (lf 123709085524113) (lf 1004407180440879124) (lf 123709085524113) (lf 123709085524113)) (node (lf 1103514964915290292) (lf 1071954578587369522) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 954846693886673028) (lf 810727101253779472) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 1126002723126591642) (lf 954865381221548072) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1777817) (lf 1099000917376532542) (lf 1777817) (lf 1777817)) (node (lf 3473693) (lf 7674728333653995716650) (lf 3473693) (lf 3473693))) (node (node (lf 8191210140627843104918) (lf 6346391613663047041048) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 97926681115943859833552900) (lf 1080966177364590646) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1892515) (lf 7674728314962298044424) (lf 1892515) (lf 1892515)) (lf 3408225)))) (node (node (node (node (lf 1204363) (lf 3482023) (lf 1204363) (lf 1204363)) (node (lf 319523) (lf 810731504266543128) (lf 319523) (lf 319523)) (node (lf 13893165191) (lf 7527136375461634375738) (lf 13893165191) (lf 13893165191)) (node (lf 15638241445) (lf 1071944681640542220) (lf 15638241445) (lf 15638241445))) (node (node (lf 1812045835) (lf 116559171977244) (lf 1812045835) (lf 1812045835)) (node (lf 95119232770189) (lf 819754091852234780) (lf 95119232770189) (lf 95119232770189)) (node (lf 1695823) (lf 1062972116733624328) (lf 1695823) (lf 1695823)) (node (lf 8523735119) (lf 8781695092272004923406) (lf 8523735119) (lf 8523735119))) (node (node (lf 10035389073414974177288) (lf 878307492936286266) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 134152566636692) (lf 7822194193255813709854) (lf 134152566636692) (lf 134152566636692)) (node (lf 134704470204565) (lf 129756533358700) (lf 134704470204565) (lf 134704470204565)) (node (lf 1007725) (lf 1071984265401319528) (lf 1007725) (lf 1007725))) (node (node (lf 12282159239) (lf 1008885487810969616) (lf 12282159239) (lf 12282159239)) (node (lf 4362592315) (lf 7379517379178834346028) (lf 4362592315) (lf 4362592315)) (node (lf 1663131) (lf 8559928836122088685576) (lf 1663131) (lf 1663131)) (lf 3162419))) (node (node (node (lf 9463472261) (lf 3539327) (lf 9463472261) (lf 9463472261)) (node (lf 1026919682631049378) (lf 7822284261949826400280) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 128106595147913) (lf 1080973874617188416) (lf 128106595147913) (lf 128106595147913)) (node (lf 16040911015) (lf 1062926485121597452) (lf 16040911015) (lf 16040911015))) (node (node (lf 15944059559947) (lf 918841536971112478) (lf 15944059559947) (lf 15944059559947)) (node (lf 1360147564766478350) (lf 131953609588764) (lf 1360147564766478350) (lf 1360147564766478350)) (node (lf 1712209) (lf 1004407179904008204) (lf 1712209) (lf 1712209)) (node (lf 16175177961) (lf 7674728321559367811092) (lf 16175177961) (lf 16175177961))) (node (node (lf 114909770817673) (lf 1008911880586788928) (lf 114909770817673) (lf 114909770817673)) (node (lf 1107989974220161190) (lf 7379562407478526738462) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1777863) (lf 1062965521677123622) (lf 1777863) (lf 1777863)) (node (lf 3252619) (lf 1062939679261130788) (lf 3252619) (lf 3252619))) (node (node (lf 720660063086346376) (lf 7379562399781945344016) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 69823216672799) (lf 7600977387255553949740) (lf 69823216672799) (lf 69823216672799)) (node (lf 794719) (lf 6272631650169745866760) (lf 794719) (lf 794719)) (lf 3547567))) (node (node (node (lf 9597689991) (lf 131954482741264) (lf 9597689991) (lf 9597689991)) (node (lf 31338833174537) (lf 819741997224149020) (lf 31338833174537) (lf 31338833174537)) (node (lf 99740291179273090748661770) (lf 131954281267264) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1925227) (lf 87970460139534) (lf 1925227) (lf 1925227))) (node (node (lf 774698310208405636) (lf 864785697394393132) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 100617462112403) (lf 105561572507676) (lf 100617462112403) (lf 100617462112403)) (node (lf 123709085573321) (lf 1004407180038225934) (lf 123709085573321) (lf 123709085573321)) (node (lf 2007157) (lf 1071947981517602854) (lf 2007157) (lf 2007157))) (node (node (lf 46731190509573) (lf 116561319805012) (lf 46731190509573) (lf 46731190509573)) (node (lf 4228341811) (lf 864785690750451752) (lf 4228341811) (lf 4228341811)) (node (lf 6510288969) (lf 950367285460631602) (lf 6510288969) (lf 6510288969)) (node (lf 3457297) (lf 1044926379994841126) (lf 3457297) (lf 3457297))) (node (node (lf 1946378261) (lf 774702701744455704) (lf 1946378261) (lf 1946378261)) (node (lf 1597507) (lf 864790092957876276) (lf 1597507) (lf 1597507)) (node (lf 942183) (lf 8707628889501600137224) (lf 942183) (lf 942183)) (lf 3244369))) (node (node (node (lf 79791760605864921497911300) (lf 107212987154460) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1053936882281627786) (lf 113254932480028) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 100344827939109294114897932) (lf 1004380791356112904) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 132507057873069) (lf 7674611224670521081870) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 113809185431687) (lf 864791188308672547) (lf 113809185431687) (lf 113809185431687)) (node (lf 7852171315) (lf 116556688949276) (lf 7852171315) (lf 7852171315)) (node (lf 8855446076609906933904) (lf 1098994317488193556) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 8523800631) (lf 114359947362360) (lf 8523800631) (lf 8523800631))) (node (node (lf 1237015) (lf 900799095143366672) (lf 1237015) (lf 1237015)) (node (lf 3959857181) (lf 918839882200645672) (lf 3959857181) (lf 3959857181)) (node (lf 1007691) (lf 1098994320709419076) (lf 1007691) (lf 1007691)) (node (lf 3473695) (lf 855781789896474674) (lf 3473695) (lf 3473695))) (node (node (lf 88521357598865) (lf 8264852997332330070040) (lf 88521357598865) (lf 88521357598865)) (node (lf 125908377215173) (lf 7600923349557583544374) (lf 125908377215173) (lf 125908377215173)) (node (lf 1990851) (lf 8781587002582412951560) (lf 1990851) (lf 1990851)) (lf 3514795))))))
set_option maxRecDepth 524288 in
private def p27962 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xe401a8df71b4e36541f3851f0f3d405610e8615061a08c2808c5670aad4036027851f02f909560378254a00f190c2ab4fc7809e3f1a406c827101940060ee81db004d3fe62fc86a69fe32efc6fe4fed83e636d27edc827102d23961f3879f891e10323b7c82b0f3d1d1e0d887470edd206e2ce8498901310346fb47ab87ce10323a2c06f0aad1cfe1278251002e17c4141473b8e8a206a39cc82b0f211b9e11280510c56090a368c70f1bf51a462f287451011184e33486a68c0b180c013824d0c06009c384819f0689127600f827305e108f66f4849d1b4e0c0c7f6822511ca3f8c6ee823d1be61814120800d049e0ccc6f183631fda23947f18ddd047a37cc112860504820034129863f1bfe199c12783331bc601246ca80a106423f6c24e8da717321e8439f828b0f2e09c211ec8e51fb608f43d586128c0b12746d386291c023fb44728bc10c3e114480686050bce3f8c6ee8fdb1bee00ec1f0822504a2094c02a80691b3a029439d83611be60ccc6f181490da2002c37386910e711cee190849d1b4e18a47008fed11ca2f0430f8451201a18147ed823d0c2637cc199873a9fc7089441282410bce17a47f84fdb847a3fb41128221044637746f188250482179c2f4825105ba09f2412c00d001e094c2f8827e8f573fb4112835d06c2377413e827b0bd2003c120423d9fda2f046fb8225047e3f8c11e46139fda1eac70082250c26012412086251fc11a4641588248c2712747f688e5178208943098321200e1894120800d049d184e24e8fed178237dc3d58e010c261a4480346139b4e380428986130e77378c3688b990f3e1cec41286e68f5712746d38fed1bd208943148241047e003c02483131b2a378c0f0814906be0c8c1e982d70f3e1cec3d5839b052e0a2c6fe8ddd177f19b413f4b9982920b5a15bc2ab1bba0ae415b8fda91cb374410f849d1b4e3fb46f490011bfa23946ee828d177e00a402480511b2a37dc24b81e10142183c23b8b991ff2033c6f1875102920c941b1873b0f3e0b5a5dfd0111c0240046fe88e51bba0a3433286291ba2087c24e8da71fda37a411282450626378c0a4832506c60b5c3d0873f0f2e2efc13848e5a022380480086291ba23fb411282411bfa0894007804900a209fc6ca8df7092e19bc23b829711ca37fa800cdd1202238043148fed200140468088dd0a027402c3a850119fda1c846fe86252001403e1f380510c561022806c5110a2637dc804c3e700a218ac20546919b2a18946fb86131fda1b0c80486911bba11ac050828b1ff1401e6ca8da703c2401c6fb500b90561e52804c66d0d15401e6fe849708ee0a5c549449d9fda0894026849d1bfa189412050018d861a2c334866d1bfe0abc6ee4ffb844a08f27f9c1391b693fc6129801704fd12767fd804d1fe1125e24e858b092d3fb611282a305420a646fe8d951bba3fb47f98df70c564004121500588ca1262801c1f3042140067f98df70c560a8c6fe82a11b2a0a646ee8fed0cca0a1417a8ffb1b4e3ff46f183131fdd3ffe40c87578fe61d5a7fec03303c20f9c050822106c6052413887950e761d443b180cf02ca11ac288840c9ff70c5c7f74ff38542365414c8ddd01420a8c6fe866504420a143078477006e3fcc7fc8de306c609c43ca873b0ea2033c0f087211b4e0c5c7004ff9806e0f8418883131b4e38040f08513019e0fdc7fbc7531feb209c3e14ff3854236541518dfd053237747f68ff1844a090c3148fef8e4238027f6c0a10cca08841428225002200a40288239009a37dc6d383e10c1e11dc0f080cf0ea21d4c39d873f0f2a1f0c13883f706ba0d8c2898de31c023f9e36b82f09fc701346d380491b2a00a400783e1044a17a430286250c5237f470084770a260fdc3e1873f0ea609fc6ee80a1051e07840674fe18e4237f25e0c22500a218ac1204bbf855e37fc35c82ab1be602846ca82a1014a36740948ba185a22d861eb8db491cb239415782bb1bba36745b080b704f52d863378dff0ce6326413c8fe11fce374415c8df316c22e847f18bc100d61a7c25a8bbe96c309245b04feb902e3fa641387889fc70f247f181069fcf19bc3398fe10be223947f2c06904a53f8e0978db49fc337fc64c84b9177e1a7c5e04fdf8c2200e411b4fdd855a36727edcd9d1bfe02dc7ecc66f04fd3f5e2dc85650bb51a3e34785e90d21043e41a8778821b043400b810e93a33f647eb89cf098227427ecc9cd18c213146314fd7899e13246334fd58b8e15b427b85da9fa71b341694fb38b923eca222c4450876155a7e8c66f0d5132f665e8cbf0aad3f3e1b282f30bf20a0a338c67104fd3f361bb8fcb8e3a1c6c3014fc99f4e07f422bc1d7004d114622b853f08a13f1e1f3851f0c4e10327e2c57503893f0e2ba81c69f831fdc7dfc8310fc53ef60eb80ba9f7716c428b81e30fca20a43ba4fb98ee620c43fb4fb788b611e2298c5370a621ca27dac5c9082e118426b84b69f67105c25d4fb1882e3ebe2e384df096d3eb623084928d5b19bc14146ab8d5a17c43554fab8aee071a7d4c5c503a61c640f583718e5207263c087ff107906fe0e48543037d0dbe1b885a106dd3e9e0cb81d503f93e960ec81f69f4716fc2ac85a50ba53e860c581e89f3f169c26884789f3b169c2df84d10b9f15842e740b3815e02cc2d14f9b829e0bba7ccc21d0465) (q (ReplayFast.packedGroup 6 0x17c4031825282f3011c07341478252037a074c32106ad00166f4823d1b8e0c0411e8dc702f2365401a814701d2001410e82b706ba0d948148ddd045e02843c287891056209c3ca875304e2197c33286671bfa37fc358835508d603340898ba086ab409c34642b786aa0adc6ee435581d20014115827b04fa007c05b866f1f9e36746ff82bb1ba10ade07483d9028e08ac1aa879f0f0a20ac3ca81791b2a001411e8dc7043a028415b8fe10d7238046ff849d0cce369c13881e106fa2a3a15bc0e907b200141688db5025e367415682b51ba237fc199901b0c7e1a9a0bcc22b056e0d541158005056e40846ee83671bfa05e42068dff055e400c6e8440d825203a400286b1174105e61b38dfd028e0adc0bc879f0f0a20ac3ca80e9000a08ac64c8d9d014a0ab46e883330a360ad46ff863f0d62095c354801900de0bcc25b85eb09061a321b3c0e904560d9c00b80ad0f8d0d9e002840d01d20d9c07482ad1ba20ccc6fb440d8cca08f46e38611028e0adc0bc879f0f12209c40b8490856f051c07480051bd208f46e3821d06ba0d946ee8301050e1e7c3c287891056209c3ca8817056e37f4308866504e2026c0528d9d081a1246235867a86cf10346ce414781d237a411e8dc704b2099c6e881471bf50ade64c8c9701d20da41b38491000a0ada3e3cd9d056a0ab46ff8dd10c7e0ccc12b440d825240b407142b79fe60392074c2b7047a371c1438ddd056e40a46ca8005045608f46e380b105263fc2072c0e5001e03a215bc40d056d1ebe0d1835a8db315cc2ab42b7856e37cc0028de9047a371c18083d3172e0b745ce83bd17710c26336827c856f37cc15b8de9047a371c13383091bf512ce11586d90676406215bcdf3000a08ac15b8ddd06aa0d845ae42b79be60014115827b04fa0adc00b85f104a63742206c3dd1b690d5611e90231b8d0c2611e8dc7000a37a411582591ba218f47ee8d9d06120ac46ee430984f6005c12941799bd208f46e383070612369c24e8e00828f08ac199863d04a100162068ddd053a37f47f786d7047a371c10e82851bd20c042068ddd053a37f4308829b1b2a00d411b878b103a1d9c0bc81a30456051c1aa83d3072237cc1b28004828f1b5c11e8dc7043a0a146f48301081a377414e8dfd0c220a6c6ca8035046e1e2c40e876702f2068c115835d070e001624e8da7000a058c0a382f2893b08ac3e343558dae12746ff8de9081a377411e8dc7043a0a14180829d1bfa184414d8d95006a08dc3c488270f5e1e1c41687a702f2068c115839b03c236d46d383dd029e0c541778bcd06420d941aa8df304b2099c15e8dd11bf63f746ce449d9bd210346ee823d1b8e08741428301053a37f4308829b1b2a00d411b8789104e1ebc3c3882d0f4e05e40d1822b0cde1c8470086d7093a0d741b28df307a60e6c0f08da7029e0c54177832106b1127636b840d1bba08ac141801f093a0bcc18a8004881b08f42068dd120660ab46ce826d192e32641578dff07b21e4425981290cd20aa2206cde9047a371c115840d04ce37ec31e8fdd0da236741588df2881b37a411e8dc7060205e40d182850f3e1e1c41687a7081a37de1158fed04a201a431f8dff056a3672206cde9047a371c180832106660d541e98df282f310346e88df700d205e47f68ddca00701a47f6c22b04a6093c31f8333202d3f7631e8fe49bef10346e881791bba367415882b51be637fc5b0c63f0da11e7e11e8dc7043a1e7a206c1791bba40cc2068fdc8f3f08c480a822f0c2238043cf8dfc89671ae46fb86a70d560f343c885e709660da41b381290b460aa434485bb0e6d10365b0840d1b6937de35c86ab02021e42404c0670aad1ec640e87b08f8f053c18a8fe68f231ae41ec82d28da308ac19982508a37197c11e8dc7043a09c41b08df30666406a206c12f200509de2dc852482f30a146f4822b047a371c10e829d053637f46ca83010c2200d411b87890f16209c40e88170ece05e43e38da703c209dc00282f3003e00440128147050605942f4865f0a2219ec2358477101109de36b8fee800b0a6c6ca8da703c208f46e3821d050a0a746fe8611006a37a418082370f12209c3a9822b192e3264002800f0046026c13b849d019e0c7c23584771bee189c20684090c06146c384841908aa155c31e8637066a37446ff82b91be50016190829b1b2a369c0f08de9047a371c10e8285053a37f43088035060208dc3c2882b0f221e2441387530f0e20b43d3822b0d5a37fc3908e01000a37cc1e98fed04ce1b427f6c3571bd10016190823d1b8e00d46f4821d0666374412c863504960aec02a80051b3a032c0898fec8f8f0a746fe87c7062a3fba7e7c22b06660bcc7e785f3002e095a3e3c14f050a0a746fe829b1b2a05e41158fe71fdd05e611e8dc7043a184401a8de9060208dc3c687f30f8e1e2441387af06ba0d946f983d307361c840f08e011b4e0c540a7817502f2013c8185035816e09fa819c2ab1be540c66fb8511205f0f8423b83f6a05b00347f6cfed020d40ae3f987c6a05308f41488dc6a04f179c3534491890612442d1502584ba3742811c291050e0a4c6ca8ddd1bfa02c43368280a04302c413d428185360a027f0c6c31fc1407e20d8026a03b0284067501b845617c42fc901984ae006417950179bfe0acc6f9479f8c4208f46e38029007a) (ReplayFast.packedGroup 6 0x1cc45db4789872e2e5a1acc1cd209d0ca65d68bb506522edc333807b02b616fc2ad85050b6e237c7f087f70ff220c441487e30eda14640d581ad0dbe0d340bf8183173a2c7438287130c9e41941ac432986521cda209c61f0cb90ca61948359870e2e9a194cbb9176a199c5d68a110ab616dc2df85d310021efc3b087f910521f3c3fb8831105e1f8c3fa8835106620843f587e711ba238438b878906521b7c3728b9706b2401c2df85cb032207640ff89a509a601e483886470e26048c37c80eb0e520e740fe43598e2e16fc46f879f173a406437f8b1d0e52172c87043298e2e156c28285b70a321454392839703be0fc41f785850cc619ec4098815105620b440187a706b21bfc394832306521b5429c84130bc91e2638b8bb5175a156c2db85bf0ba61fe441487cf0fea20d441987890dbe1b945cb90e521ce401e58e81cd1b4e40641ce8b9d0e0a401a873c5bf175a199c2e581ff134a134c03c90710c8e1c4c37c870521aa1ca2838c55b086e10e4207853308220fbc3938bb1175e1a4c26d9070a1cb1c5c2df88df1a161e7c5ce90190dfe2c7439490e1873a1e523cfc19505ba1e7c0e347898e2e2ed4333855b0b6e16fc2e988010f7e1d843fb8831105e1f8c3fa88350fd6141446e88df0a321454392839703be07840aa815f07da0fc41f78677172e16145d786630cf6205c4138789046e438487289a509a642fa872c1ff09e62c7424b9019026a2e74871c195038943867838e15037e3b1c378803f04811ffe2df87fea1bf03e407e80268ef320d43bc9072a1bb16fc2e950db839a41ca86cc2031fd9435e2e382030f29423e0b8908ea1ab0ef45ce50d38b8a060c0f450bd898e42f2834c22520d143463e383d4a19f20a43e750cd906a170c41987288f43209c3d050cb86a22e5a864c7190b860ecc37f8728a18f16ac38c81d10772369e6d390c58a5a14ac1b850b3a1662692824c5cb082e138c82450958e32170c84a50c381b2009a860c5050a2d42fe03c812494e31714538509d8b2e155a3d2c77d10521e9484e50bd882210da848c5b5212142ee112831aa1630c6c858831c8e83002c3f98740a17316ac0e690618b8a418285bc183035d07760ee84650b453e862e283bf1f4142d628281550a3142ce5d780e5018a134470c50b1809a0902839c5c520e542be2a981c0941f1efc3b0434f86a60d3c50747d9906a1f625dfc03f01bd06ce1148bbe835706cc29681aaa15b0ef484e50ab8f461ed2854c4cb0b5616fc22d90a90eb61d7c41a881f0fb21fec25385290ba10cc6296852b066114862848520a153031426281208907142424150a7830e415a852c3ab07a941de2ae9076a14306442e581ff03ea071c0e180f92141428e31e8712a143059c842509f8f7a0f5284ec2490661426e2708fb28f3b207c3ce45258a1214921b8c5c306e142660b9816b004d425e2e5819d03b207f284ac3b70e51424e2a985510681424606281e2a02f11842d1433f8b7e16a438b9016867b0cf42aa833e86e30dc40f4508f832a42362b581c2a11716342c78372a113107c0494fed8b963fb2538c1e914e20f52810c58f0b0e4082843c08d1f8542160448083004d420e28283ef0a291e8e41a87a2a10320d43f38538a0ff160c7f7507d85f63b1a3dec7bf0f7941ee41d87db903e1f6a83cc077036141d60e685c520e941de0ad81aea09f17141df904ea0eb16ac2e987f5106a1de4839c3bb1f4141c623084b4a02f1ca480b85d28a4b05c4292506f85ba0c72836c50d0b4541ae27384baa0bb01dc0d64b638b861bfc82e46678cce1ccc5b150698c3e08fa7d2c5cb1f49419e2e583c720ce017c0fd50678b960f1c811851b03aa009a827c717209e3e8281cc55f09a617427d2c3c51f491ffe2d58fe08ffb1ed43dd88350ffe1de43fe903903d141962e583c903b20d147f281fca0c71c5c7f742778ade142413b50619fc2060c40081e90f071efc3c1505f8b7613c42ed505d877a1ca282dc32f20b320a43d250578b5615847f081af20ab1fe4829c8290ed9414638187010c05413e0e48feea09b1ed43dd88350ffe1de43fe81e90afa174a3e3c7c71065409e8138778a09716fc26685d0a093040425b50478a1216f429250458a121492290c3f90a41410e30c868aa0831424290503f8ffe1ff204cc41b0aad025e04b800d013140f61a583d4a077171407881eca07314b42e9503780ee10d2819c6eb0de2180a818c2dd06dd40b616e8372a05315dc0e14da78b86369a813c8350fe9408e2e583c7204306740fb4da78ba61fd441a87791066369a5aec57716b9406e0eb80f903e937ce2ae85051be5406638b8fa31fde405e3fa9015906a20ca803c1951fe5400e382819d1fe70b741a04ff18b861bfc1d3872896bf1fd47d146678cce2d7a7f7c5c30dfe0efc3944fed879206747d24fe18ac2174a7ecc41708a93f5e418882e9f9f031403b8d8a974315dc5d047e590521f926fbc5050ab214647e08fa29be714640d78dd18fc620c43b54da783d214dc3944ba1840206440e14b5d832a070a3c0c7ff0f011dce418877294e31de43e3c8350f691e7e38283430e26018c31e82528f2b06447d246a98b8e3f5a333c39114e1197e20884348a37075c0fb4233807a08ca241c5bd07f2148a206c0b11fb10d9e33786a684ab089c321825486ab1c0c80342b78bfa))) (q (q (ReplayFast.packedGroup 6 0x1e7c10d44fb94222a3c4198bad0b9e12fc2db84fb176d173e2e78833175a2a3c0af85690d522ed45cb84cd175e16f45ce90410de61e225cec5cf151e057c3548bb510662eb45cb84c7176213345d78461176e199c508807b178210145ce809500be019425b4b9d9b5236c413386c91b6d2e5e2e78a8f02be1aa45da8667142220cc5d6807b0b6e14242b48d1b1b6a20845ce8705176602540208045172e3ab22e7ca1110662eb454785b70b9e12fc6ce84fb89ce13cc27d8bb1175e2ed422d8411206a1fd43ec84a50d3e2ee2410c34d104136762e7881f8bb21cda2e7c5cf176e199c5088833175a01ec547815f0e622ee45da82150e2e1ffc26384cd0fea1fe45d88baf202a414c08085bd08c2238c25c84b7080a1a4c20f881e8b9f2edc5088833175a199c547813d0b9d238e2b4904111c6148a5cbc1590a4e1bcc5cb45cf8ac601ec2db873117722ed42e786c91bf5173e6e382670b9e04bc35c85371b3a37fc15e833e9e3b025402080450a4d37de02080450a452ece0cf8b1d80ca155a46fc403208120ce41984f909ee1cda419c833151e28440af8569176e196c46f80730d522ed433387ff17721fe48298b99175e2c742618bb1025a1ae47d94b1d91be04b435c8f1d1f662c725ccc56909061484471c1550de6432c0d548df8d522ed43338451105e0fe45d88baf098636d45d98f18906720cc27c8bb6906b05542934833951e057c2b48a11176e1cc432d8bb517721ffc3fa87d9027a20ca40fc8df11c61cac393839d0dfe207c0ce8b9c90671154228882f081e0fe45d88baf08b6130c34f84a490630664013482d8ad21c3c224904090570bf47fe48298b8220ca3e7c56b0f9d209e0ce9066904b16fc82b48238b7e41323fec5bf0ff9207e2e58fc8903b14147dd48118dfe42b2403c5a51bed20161dc8fa88fe7172483547f18b7e40e2119c61704650c2611383088e7f08a439f47ef84520c22140c22905011fb6307902e8447088c5cc47eb845220923ebc21d1fbd07ae2e281ea8baf16fc2eb42d984460b6216dc22305b50b5e11182d684e3088413843f587c20fd21fbc3e107ed08c610e8230846f087411b44a78b82129a28cc5050a31145628285148bab16fc2ea47298b861ca20f7c5c503dd079e2e281e683db17140f6472b8b861caa393c5c30e4d1cbe2e1872e895b170425644ab8b8212aa252c5c1094912a62e084a8846b087411a422f843a08ba39ec8270e791d9641387648fa720b43e947ad905a1eb23c3c82d0f0d1f5640f87d68ebf207c3af46d590521b523a7c8310e9d1f2e41887d48f6720d43e540ab906a02aa3a1c7b30e851fa63d988108f931ecc3e4445f8fe6117a3a5c7f30e951ea640e87a88ecf20743b344159056105236ac8230da9179640385e48fa720142f245858fe216123e8c7ef0b091f2e3f585848e9f1fb42c245398fd214e222fc7d108bd1d0e3e9845e882b1f2c20a40ab8e9e02aa005c74300151cf639e800aa0cb18c4125c21f0495417e0c581e98b8a07a281ac5610ba316fc2e845218ace16f4290501b832207da396c5c30e59401e2e3905e8a37172c28d47958b961e52259c64109653f9e11490349fcb089c7f2440d845210327f1c22b1fcd19c611486708d5b08a43564245844a0912121c2250485102e1f3840a8dbb143436e41538a1e054a11fc225047d0906112824084af089c12b427b845209ea2edc5c70bb5094e113825284a3089c128424f844e093a291c5090a45149e284852688130f9c20444b78b9212da211c3e908450a0e114828284fb08a413e427f845209fa25cc5c9097112d62e484b48977172425d44bd8b9212f26e3c23d1b8d378e0028de285e308ac17842f384560bca177c22b05dd0bae11582ea85db08ac1764f9b84563e6a7f0c1951f5507ee2e581fa83eb172c0fa41f78b9607da0fcc5cb03f10ca62b683289fbb0f2484b4fdb844e3f727d3c2991fc537ce2e58fa69767191c134845117823b2a5d3c5730cb61c4a0fec5cb03f92c7634f8bb091c310642ab48dd87de10d2419c1e70b02129a417c41709c61152410c1870b9f15842df81b120aa173a3a3c5611f461d1c4004815807e023a401c5c9082e155a3f3c15f0ad214241cb8b970de605c42938bc1063d1f8e1de833e8f9f070c0e3816921091f0e2e5901a82bf1e7c0af476d887e155a3b0c3c9033a0d0228bc34d030e37ca194c5c70b7613a42ed415f86522ecc3338bb502be284428b865b0e6d174e2df834d214d145e0ad85590b7e15cc28285b71fc21fdc3fc883110521f8c3b685190a2e1b7c1f687130aa21c142298b9d00e60d340d5415f8e6e2ed45d983290ab216dc2df85730ba61fdc418882f0fc61fd441a87eb084a238432d876117721c5c0af86df0e261be438290d5067d057e0af85590b7e14142db85150e4a077c307858508da198c1fa867b0f7f3f6c3e147618cb615642db85bf0ae6174c40087bf0ec21fdc41887e30fea20d4419850511be238c28c85170dbe0fb438985550a9a154437c87051772114c226833f173a418c039808d0116021c25f84eb073a2c744d28fc9175e03ac062811e86532ecc28285b70cce2eb42ad83290a82150c2bb856f14222ed40ad807b0b7e3f843fb87f9106220a43f1876d0a3206ac0d686e5069a060c5cb8b9d163a0e1c5d383c91fe50ca65d983290f3f) (ReplayFast.packedGroup 6 0x461e0da9186a3eb00bc7cc51f380de01a425b51f18cda0a747f351ef8c2247ac8f6cfeb0cf547ae01a8f98a3d3110c8074eb9a3d23ae41858f38a3d30bf417d8eb4904b05641a88824a3cf15c41069006a3cb1a7c39551e38822131c25351ab8dae0bba633c03f024e46aa631cc6318c2131c633433582a20cd41774c638986133463151e18cd21a228efc6a3083a12d2201c5bd08c2136c341840309254776224861d008a102a8e8c57702e2411c8e88526829b157c26385d0816b053405a8026a3b7157c2eb51d99472148451d51d78a5214d42e8902703d147560ce83c7040a07ea8e9c83b107a1f6c81f84a50a5217420e0c56b011205bc0e051d18e0a06547afc713038a3cae022861d0892102209fc135027e12526e9cdd31e7a3cac12f8dc89ba73d7c12c82651ba53d7e6f5825b1ebd473e6db8edd04b63b3279ac31f1c73053c1794e2b9c560a2c1488f349c5738e41438e2aa39b04a409d84b6a397003c00f8176a393003400c8176a38f06e404751c58c4a09028e1ca0f1001470610081f6a37f031409251bd8c5208fa8ddc249075e09bc7a951b984923b5a8dbd04102f946d6023817ca36712a48d8c5790ba146be2d385d0a097169c82551ad820a040c01351ab815a03828d4c04d00a2148a8add15b21b9469e115822906de23aa882d1050ef545162c6858f06e93e861df91451f4146961aa8256a347107c25b51a18aa6066c25b919f88d2009a8cec4bb0972154c2cf81fc8907159c241519b808e012c29150dfa322437c22bd19103f607e40cd8456a33302b408551978ac243728cac59d0925451e0ec81f8a0bf451c82f40ff883e03fc25b5189a32a0bf48c451959d4e0c2c76251938dfe0cfa8c8c1d5032e07da372c6e5100d2a3e2d28a8e865f0bfc1975133a2660fd25dbc1d5176d45960609164901f193403f874b101d463e261918d88b612a27fec19b1ff9462e0e690d2a3130bec751518782960682122c04d0c520912596d18507820edc596518587760ebc1de8b3ca307013c3d551818af6437231dc63b0c72155a8b9c5a50a3145c68b89172a2ff12fc25a517d8dfe433686685d0a2e30bfc8b8517b820207d20d7c187035d45ce8b98ef8a2f30fbc86051778dae3e6a8bac00f04fd45ce17d8ed2a2e30c34762516f81ee33528b6c2750c05416e37f905b107145ae20b84e108a945060c59140a19b43343fa516982b620928b3c5730cb611323d9c7b30ee1459606280bf07ea1f2400551638092037a8b0c3c721d11de63bc87f4a2bf0f046d3515d816209fa8add07f0fe9456626d84b8902b018c40a5157808a1eaa8aac7331535454e07b81e6a2a340fc7d1514f80f2048a8a6c17f0681452e1f68494a0770f0481d51498b4a17428a3d0271f4545160e4872ca28703c409147e38dfe1f8a5b1c71716c545061dd903aa27f19cc05c827ea27b150c2a083c31fe544ee1da81eaa273074c1dc87191b4d44260799109095144de07981e6a26b09040068252904301d441051338f921e3a898c1d7020607d27d0c1cd1f4144be0e681e8a25b108c2ab4d9d83163672895c05f0215443e88781e69f733ee486e5129832a071a893c4170969449681f85d4a2471c0436e51218aaa070a88fc59f093140e62d28559099a0fbc8174fad81fe009a547d0390a311f9e26d8fac82bf057c3f38a8ea23b0ba436e511b8a7e154c0e251198dfe3f7a88bc62b0f5544562aa81c6a2271f6c3fd51118322071a887c535094d44362618a10a2170ec40e9905ea21316040f35107882e13f2882c77303c543d606290f4a207060c0e690faa1cf439c41d50d589c243525cecb9d0a3144068678434a1ff16bc0ae86e50a3143f62ec821aa1f703c40f34d9d83a6367287cc7db0efd02660338098a16b1b7c85a50f7808a00fc24b50f58b6a1dcc3e581e30b0211e2879c70705c21b72878c57f0e4d43be2c18728a0ff043c80a907f1f4143b630190eb88ce1a8425a50e983b20b747ee837306de1c747f350e78fb612a229cc50508aa114420783ed0a723efc28a50e583b207f27d4c1991f5143861df90ad1fdd435620b84b69017119424a47d38c961f4c40546218c421c4a865c6210d1542ce23185a29063067c41850ad907a429e3c081eca12f0f0485c5071830607340f34fc19f821452835c5ab21ba0734833c7f5021e079a82bc7270a6e06b2826d0c120733efc3fb90dca06b12ac83d872aa05f43047df87f70ba13ff60cb80269fbf1c5c3944fc983f63eee0fa81d907953ea616f81529ba3118425a4d9d8e320ec41b84d8b88b6129a5dcc581094d2ede0cb8152976b18fc12b4bb1a01e0c7a5d7c7410bc92eb630e8408973b37440d64b9980a218ac1224b978fea175a508c45b094926962d5903491c70b7419e4833a08241140b984088f131c4c1f686470865173e820804f081113ee23084b689df1c14389415f951e057c2b484fb134a173c27784bf0d522ed426990b309962eb41fc8bb71762196c27ac417089913be2e78667142213ec4d28075151e16dc0af8789176e13d45d6809709de2ebc07280c51b1513be2b185bd09de136c5da8bb1206a10443fc90cf20a610d41f688e289eb269403a84f509d62ed45d790350f3f03144008a0f02491e262e78667142213ec4d28075151e16dc0af86a91b6a2ed404b9035216641545cc45cf89f6)) (q (ReplayFast.packedGroup 6 0x1cda699c5c70a9e172c29e83172411346e14b8d328b23164468bcca907a208bc14b8d210d860b325ddc2911a0516466bb80eb07a208bc2c885c70b0e1cdc68d8d17205a2eec0a284990de21bcc8ab502d8a9a171c29e87370d921c4a68dc5c70d9a1cda68bc5c70d861cda5ddcd17195216442a585870a7a1b2436186cd1a3a1134690849b1a3610a423b8bba9aef08bc1e882ca9ae3340c68282591a1535be31e82569a5f03cc66a4cc3857a3352657c5cb198647f46574d098c7e094267bc3d71a111eb666e8cd704ce099467187ad18fd32f62a6854f068932ce034824e995f330c2e58b37194b0f04614424d8a9a153c2e583cf1b0a2de4659422f845e09342e585c9058e0434162921719a9093611785c70e6e17242e582c3021a0f7466a422f849a329411785c919ee32bc6a482b5241635d2657c28505ea152c2a6854f0a7a0a6414e829b1a5e35cc65e8611006a08dc65786cd0d721e3c6b78d750e7611d46b2c6610cf533de2e482c50d5635d415d82b51a7235247d3829d1a5e35cc3908d771aca1c3c1338d70994b09342e482bd19ee0b143558ca499ef172c67b83ab076e0f041de8b37161e2cba67bc5cb19ee2d2c66183a5161e2cd267bc5c9075203dc6294ca587ba348a587c5950b2640b2126c3d91b0a172c1e683cf05ba329458785cb079e0f3416e854f0a9a0d0c6c2822904ea08bc2c8854b0b0e14f467b831b053a0a6c65782c70d9a1b2437986eb0de212648c19213089a09346ac90a3a14609ac1328d30a147326c1338c849ab301040494cf78452164c2a6853d04760c5c87990a2994b0f649008d0a961f0a6418c498d8c7a484a3e2c06304a51ebe031824e8f5b018c1d1c63d04a508be11783a30b92172c16182c507ae04344d08b0f19a91e9e34f8b8a845f164c2ca898d06e60b7465283a30b8e172c11787c51a2508be142822f07460f444c6835d0b2616541b982dd194a1eb43d38d6505ea1eba5bac11500ae01f23d6c2f50f0e1eb48fc839b1a5e07841888cf6960f2c1c58a83bb16dd2c1e1e083bd160d26361d18c9f0b96356466f8b75161e0b0c4c64b7581ee2dd26acc5c90b960b0c0864b0f8b92172c07a80f1161d336e9018cdb057a3562901c2b3056233aa6cec2b51ae92e2637f8d9c96eb17242e385cb17122c3c5ba920317192de62e5836507990e8e5bc8d85074547be1e98d0a874716542c983750746487490c8d1296f3480414e8b79045e0a142e48d0323de482c69151ef9a4219848f78caea43b485c689521ba3a61caa90cc5c9058e050c09783a30d5635d46b78cdf09462e2a900d201242f171c2e58216a3df1b348f784751a352de65bc85950b260a646c28374a42b16542c9854d0a9e172c1b98343079d428e851921384a600743014b7996f22dc42e38b83170e172c58590c714f12de62e58b7906f629642e38a83150e48462d4913896f30e8c53b8b7d0b962c242e38b79240b16ac67ec1cd0e2e369a1d1c5cb19fa172c1d18b0b07722e1a1d1c5cb07420e8c58a5201858e32ba8fec3b5076e2d2a669c063199f18fc1294cc98b92172c096810c998f172c1e64cc38b960eac1d4839f167932be2e387368d83044c086463582260382117d2010d820a1417a854b0a9a171c2a785cb0a7a334c11787850f1e1ce439d9205053a0a6c6668cbd0c2218d4657866f199e19841ec83cf06660c6418d8737199a16442c386cd0cf6331c24c84711f8e330a31ac29b0b92172c31a8ca100ba0aec66791fd0d563324162906506420f3a31ac29b0b92172c05b810d02220b0c1638055079e1aac1908ccf0c6a092a902ccd30b92172c6c48cbf1a9248346ba82b5240e337a6c4c3d91b0b172c90283ce9afb018c0134cd38b2a164c1ce8c9f06e60b74652cca519a60f045b74cd3994a172c5834ca58b960ef41dd8b14993f327c5be83c1193e172c5844c9f876e0ed42e58b14845f08741428233045e08c401780390c1a18543088d85193e0a946618c7d194a48446694cfd96e22c241d68b7c993f327c67e8d891afa484628f91dca41f172435886aa9b0b36141528cc8a41b1724905c6b90d55481e094810ca40b48141e652018d8232ac90083dd1a0548062e385cb1a0647fe09c8216965b172c596466f8b9219bc8ff51fd8b9219bc31b86ae8d830a643604cbb8d6e1aaa65bc0b70d5932ce8fb83428d8347f42ca85930b960a84659920b00e61b040aa831103720ddc65b920706c62c2450381830ac206b43b5877314ee266e0e685ab03c51b0690591fd0b8e172c90686c10f8b0b0c10946c1a3fa0a849058587241a0f4465282f50b9216442e381a30416266c66386c1058a13f427f844309351b0665d86c10b92171c27e84ff08d6121c212844b1986332401d860b07ea1f141adc7a906b5266e90684bf196617242ca85930b22172c2c382a307ae12640868cbf06ea266c6508361240148362e385cb027a085a905c2a123fa171c2a785cb0a7a0a8c666872119a60f7439b8317058e07141095209838a0852903ccb30b2a164c2e38377196e0d8c5bc52058b2a164c90251d18de647428a4c5592291481616e8376a407431c53f52018b92172c58480f316e947fe31f86ae933f0e1c5b8499b8b92171c4cf899d0986266a8fec2a1195147ee31f8fe4a3f300d411751f78b92172c05b806902212c6e1db83c11635) (ReplayFast.packedGroup 6 0x1a225d6c441175919ae311866b0d11483e2f88688a41b15042a18340a40f03cc25352018bf20a0a8fbc05f011d3abe7578f02a3e318a415085909d5f3abc0d38db8a3df0a8c34751c78bd617e434451c588b6130c34f91d30e59463634f80f523193eb626191ae81c702c407140fb81f63eb28e0c7e50fa1467e1398374a30f18a4121518589ce12e28bcc10f2281459e20f84bca26b172420b8ca8a2431d7c08e51078832191223ec67f0c05031e33c80c708f943fe4888915004d4386229910708a142be20b866e9f8313341f78fc10ba140be25c84bd082e1402816c2250631273626689cca02342dc82a91969b4f160c0f54d9da1f2129a6c4cefb06c23b8a6c2c0b1004d35de73882871d0535d61f4850b0aad35ce6b984c315c1035e06880d7004d35ce26084cd15ed35a61718153831e054a6aac53b0a92070a6a8c541224135260c980709a8b08ac11383429a7314fc8574d3188aa113c30e87aa9a5b017c01f80929a5714142d6874e9a47227c45080269a43223c44580269a3b1cb483d918c916b0c7c18c86d705e522ce45988b5004d346e27285db0a7e150c25b8d138b3e07d2682c5ad22f1052e0cd814b004d33de1139212931b089c4c647438b56456a36ac18b21c11a36336868c8a0f01048e3445f8a0e1b521f2c3e508bd10561f2874287c70f8c20a454f8c4e153a66fc7171fe133760c891c099b701848c34ccd80863fea664c0b704f508ce2ae90fe843b087411947ed806e1fb2661c5590b4a40ba657c191195d091618b8244997f1c5c1d68da6997b12ec25c841f233d32be1008fa49953142480844a5898e10442524ca183b207d264fc1ff0322071c3e190849937116c8f14c8b84a60d0a642c5650b7241025c0c4ed170106d60da855699071a9c25e4bf98d3e25925ddc4f917010ee61dc8bab8e5207a629b81e892ab08b41498e2a929b255426184cd129925564aa84c712952e963ea87fa97030f9c1f4808d0aea113a59ac3e707d2459a596c5690a4523962bb850b07d21c140ca855682bb05740ac88a08d1b0a7434647ad92b2254c1f7895e850302c4140466f81f611a425b44f589c213d22a7c51f081514f62bd858320c110363fa901523c90c26025862311c90ade1178b350b2a164c184839d06ea14f465e8b2d044e15342a7834105c2103464f866f0f5a0ac46a28d2b04ca34c41338c8b1aa20adc90c466f966a16542c98309073a0dd4117853d197a2cb43378cda965b332464f8b811fca3f6c2f38241214514f62e58b2d0a7a46141da8bf8970317242e5800d001e044259ac30917022cd41848ba51b0a0f5c5d58cdd19a92eae5d5828b19512eae1178cd51a163324641866704d6097c68e8fdb1a092e962e485cb19be04340978d129703352467b8d84966b0c2459a8d49241a367259ac3091b112c6e31e861f226919be2e4863f04a61abc0068ca0861308bc3378b1b23e219b4907827d04fe2c3c00b830919be35d415d824f1a710c261848b1b0cde1034117866d04fe003c8e280b107ba2eea58dc30907ba19bc1178d131a4210346818297195202c402487ef994209fa206c22f0b961fbc591840d161e2c6a3f7c22f07820ed41dd8bab161e2e9229ec5cb230a2cb459a440d8b962c8c1de8b18861319bc11783090a7a103466e8d131986348a29ec309045e09340af866f0b2a164c29e837305ca1fbc336827f0046483c5c086bf177619b4114854b0a9a3e9c31286450c052e0611782cc8fdf08bc126815f19560c4c816453d845e09340af8caf04fa32fc33682971ae50c2611782cd242e04e4117824d02be19bc3f7853d1f4e32ac184866d161e09fc5bcc017049d1fbe2e485cb025e2e045858b8701ee0f0466f453d845e09340af866f0b2a164c1658139027a1fbc5bc8373062214f25bcc27b04fa003c65047ef99561afc642466f8b961fbc1eb83cd16f248543f783d7045e09340af91f71f4e19bc90b8139027a32ac1668c9b0d7e428a64dc5c90b962e045858b8701ee1a7c67547ef849a08bc6968fa70fde0f64681815e8fdf34b47d3822f049a1fbc336827f002e02c412783c3193532ae68d8cab05263332696c5cb07b20f345bc921499bb17242e5920699372eec0af424d849a0f44117902d19ba0f44117824d1a5a35dc64d90a299bb012466e4d039a420a4c6814d3d845608a41bb4d31850e0a4c6aa4d278cea180a64dc1370595321e3648c85990e349c69882631909321e69e8c8704ba326a69ec25b04d234f240ac137102934de2f8827e9a5b08bc9004d179a2e34b469882591a7934b613082671a4d345e69b8d6904ba34b266ec6290481331e02491c4994317a41204c7f8c3e16460248240849b31fc126859107a2485c0978ca119ba0f4c1488cdf198e335a63fcd17049b16448f78c7f19aa344c1e8824c98ff0f4490b91ef0b2208bc097813d19be337463f8cc719ae099433351ef8b220f448f79217025e0f4c66e4bbb977632a290fc63d04a1487600b827ea43318f430c9212998f16542c99217027a14f41888cc706ee3e9c90a520983a6434a699c61f2405164669985908a7b171c2a785cb0a7a4822901c0430481346e1488d1aa2af0b741e74d3387a2171c39b902d0d920f441179217027a34cc90090a3a146455c6965201871e199a8c1c78d0e9601f28abcc9304d235a26bbc5c70d92)))) (q (q (q (ReplayFast.packedGroup 6 0x4ba634384969fd73fac11b4fbb9f760f3a973c017001e024a972c017001e023a715ce2b052e0a3471142358c1a08d28ebc259046906be1a581aea0f3158c83c501f8aea407c0138087089d443e0ea81f49b3b1f6408781cd221d346e2728d1a901703dc1d481eb23ae3672029c08d0aea16f41fc848309da014c2278169203e034c40552df8292058a870d2df21c21402971c41908a54b8618a8f9aa5bf15cc2b78500a5bb006400f810aa5b716942d385ab15d9419e0e690670ba935269098d4897932afc1cb8bc89fab081c7ea52d9a5924b5e8e18120a5ab15dc05ac1c70386017c02080b4a5a7143c284817c85db1b5c17652d1862e485a7a0c5630a6a069421b45258ad614920b2c1e102c93cee7a08f3b06023e027a0c2f705f63d02967c7d9202a12a215fc249057d195e80a87d90d3e195c39352cd965a1bda965c03303c2032a066c09d019944b61aa912ca593169c26885d4a58f142428686f6a4d7134c93552b589d60ff424984950d7a00fc22844a9895612a429990f09a37040468d82070b16163c25b91098aa607d23eec4cb22121fd495a87dc895b07b40f585350a6e16042c184ad20f61cba962c7f524d14b0e0c8820303f53aee17582ed003217cc12b4eb59d760c3475a50a1a142075464f52c18f8a071a413c201032a3f0c0458826a57f16ac86e4689867a17cc3838688a5570eb495552bd92024aee0ca87051a8943160e98719218a175a955d015021e4aaa934c1ed03d614b493451098fb2043c88451b38efe46cc3ed852909551f762ea85d70af21f72940c5a90ba943e62658bb997721fd487c48df8dde15a446f4d1b840e346a8b9c55922e549ee0ed9280a23b156493d4d2d8e0e4472682c55b1a0919ce0938d2c817319cc05c482b851620aa65fc5a9197d46860cb91a0973b15745ce51b18abe134c07991b0a573118c33a52b78626481e36b86f6a0771fd46d3c3c11b4d0ee60e99015021e1c641dc4da7821e369c81d50f981e6132c95385d70afa15e429481eb21f2481a3eec52d0fb9369e0788da6a56b15f42ea47dd81e61f7425452b3a0fe4a828d8c41123614ac632a8712a55f4774022840b0c4e1c4a956c4cb17714aae0f581ed0b0614c2954c4d323b549ce3499272a54f132c2ea8bb90fe94a9634384eb093120a626580f30abe1fc420887f523621f6441452a3821e4054395872d0b0607a28c0c6290ded208e1d687b50f76208c80a903f230214c281dd015021e0f04298903aa5431fd42ea529fa0aa06b294ec2e706814a6e1828724a52b0f0494a52998a1e1434177529786920f5294ac71723ca429c41e852d207e490a853d1e5107a03dc85352938e2e1caa253d113094d20461a68810a2cf11848b3528d80ea4a32948d03f0f02465c2be90d286e315840c183bf0dfe456c29e857d06e14a3e2b49046a02315848085125a24a20f28a0d14118354a361a681b0a5171b8437185e4a5130f048f24bb98fb2043c07981ed03d614d45dc5237830607b2857c5612485195e261923689c7138c85746518cae1942071c04901c54a1e03981228ca31944301528588ca02ea941c59b17654a061738152a05b08ac816527f810e3f1293ec461097149ee2d28514a4f3132c607527788c2136c24c527580e60712939c0eb22b311848ac52398a12172423084db23be48e280bc5c9202d10162028522a4e31544038510981e6442429a84aaa277074c89d526f80f210da936c46109ae449a935c077024546c63bf810f0fb61fd48d884a6a473100c91c506d89b611848ef85c9082e43ac836868307f61f9a836c6031f9641b2934c57d0ba1443e22d80f3221d46ce3bf810f0fb61fd48d9526789d6115289dc0f12275440620e87f28aff15fc2524fb9898e44040a647798ef217427b5cdfb1e92096c7b5499b8b563ee44cd5265883a155a931c1c903dd47162d391c4a22b150488a4d2b82b61462237c46f1a554986026817c8a9f013c2a7521987de2ada886c41123b61fd43ec910c945f48645174d6982ce35a2029c57502de014a92fc22b04520dba92ec5c908c2100c8ef8fcb0b4603fc8004d319a62421a3d2c18b07761e94839525b808e05da3eec7dd0f06079a92cd213237113ee26e84faa4af17c43455255831607ba698c5531a61494e2fe868aa4a3101424a480980d62022376c6ed21e541862d49060a02316a4808524f80be009a6b4c1db1ad11fbe02480b1053e1fba926c4d30245492e27984969fff3ffc33d52498e3e1d3a8d4c46109ba12628cdc60d046d37de034810680a710046fb919b2352014a923c3f908a1491680085a2a20344043fc52438b524372257c4af0aad490607b8c9a9b17130c6c5523f8e122382071c29f01c548f66fb81c4a47713147db52399f96168a91bc5331421137e2b6841709be113a80fc3e9203d1d6e3ad8122a06f133c81b52358f6e0f52919c45b1a55455e1bb915706e948c62108644a45f138c7d9522d86163d02915c5970979483e2f3920e990717d41f485fb07d6320a35bc4bd0d6e12da914c3bb1831489e2ba8092a44b0a74347522380be041a910c345067a1c1c178511780a2445a90cc3ef1461485e02682429e6b3cd418d5215829e0bc2909c24f04a201b41aa468984a601b41a040b981720a0a23fc41b195111ee23d857908fd19ae1ec8efa8c4719ac31185a30e3a) (ReplayFast.packedGroup 6 0x4d1c51389b30dbe03045998183039a08241fb807718120dec60b85ab134a1fd43fb810f0ee61f2c89b81e7181e03ac08a8fb50356078c6068c1302aa159c29383ed0e4211ea1bdc9b3268e289c1fb8077181201cc10480c116661b7c23c8c0d06f60ca223ccabf039a4d1c51380c508f2304c0ad855d103a06ac1f6877109be36746074479957e03142da81cd268e289c0c18c8504ee0fb40aa90f521221dec3bb865f03ce1f5460780eb08f211647d843f784122afc0608b33039a4d1c51381830dbe26cc1fb8c13090e30342da80c509b2321413b83ed02aa43d4848877b0f9a1dac3bb865f03ce06b43ea8c0f01d6158c23c8775181211647d744d993662afc2438c0d04124d1c5138c170f3e2692243c9b301822ccc10483f718264d1c51381830dbe1484604856309b206b40aa848689b326cc0608b33157e07349a38a2703061da408790fa87ef2afc0e69347144e060c2d8815b0aba06b43b4876b20a6043c3b98fbf0ff244dc0d590912182269460780bd181a0fb460b84610b76136424a4209957e030459981cd268e289c0c186df136608241fb8c1302b615740d687690ed6043c3b981e7022e06aa1fbc9b30dbe030425f93470242305c2b285b90bb60dee39a821084132afc0e69347144e060c03b811b023230240f3877b0ee606ac60981210a42305c606933f04ed06ae2d8815b03c503064d99347144e4cbc0d580c1182626cc99d8c05268e289c2ae8abf02b61cd460b8c1b0e2e12fc9a38a2709a6134493c92431812303423087f50ff2449c80a90530d26415a0d5c1ab0a86305a0d5c0c118260dec07589b3229220045078123268e4cbc51340c186f603ac36f89b30412305c060812189a6134499940c1a68e289c2b08abf134a1fe440090cf20a6283c0608c0d018a0482060c5110dbe2afc9a38a271226243c2358521090e30240aa8077023e06ac0d680c1017e14d40c081851e82002c21a86090f920fda243c6df251d0826284837b0b961b7c55f8911122a16e46428277009e4cec60282090d52306c1c3872117ee07647d28ffd0d56040c607869f1e42121c3114775a68e289c20784171812158c81b465f8eee1f543ba90cf268e289c55f8b6d181a1484604856300ee132432f4b6d8b6a031491d437b86f6150e39a933c86f726cc60b837b1826150c4d98c1726824d0c5fb8abf268e289c2d585610ba21fe48298c05043632840bf8b6d20ed150e9a08c1326862fdc55f9347144e056c2d585610ba21fe482983c521ca05fc998437b957e0dec1c38bf686f7306c1bd8c05078a43940ec85428caf1c5c32b5333981a14846044637a13241122a1c5550aa605fc2a185090dbe244448a8713269a4d5c31b9355096e4ccc2de901711be3f2a999d347144e140499984410a4d4d569a39355144d4d3660b89b326822afc9a38a270b5615842e887f5269a303a9abd347144e12f49aac58b08c24ccc822437b982e26cc9a08abf268e289c2d585610ba220043de83d104360dec5fb81d903f20e749a38a2707aa2db61a98b6ca6a715dc0e25351832207fc650534f8b9a1cda9a0d34109a630229a6c69f01ea4b3a9a5c57721414d260e68cbea68f2afc1c88c0522be1cd460b53458de614929a0c4d124f23ed4606515f980a2afc2d5934118361c5c9a18bf7195e457c5995343870e2afa9a0cabf039a07445998caf17ed4cfe0aa9090a5af4b5c2ea437b86f62afa99ecc0526770e4455f53398756471299bc56f0bb548d6829923483a7074c83053358ae6200a999cc17181a26cc7ce87f920a615840aa9331835a4cbe03a8b6ca437169c261921aa65b0edc34f87190e5d2c562b984548d5712c43554b0996120ed41db8b1496132c241e08b7ca5a32dec1db8b92a59b18a4968836f228a0c4c36b86e725994b0e0c892c2a65718a4968443f8aae10fc0e353298456089c19e4f7794ee2a1c1e083bd14b23fb453a45df8bbe092a794cf771e52098c7b54f77845a09a47b54ddd9eee10b46ee4f45885a3d12993c5bd07f2124a992c18f02ce40a2991c2dd0786238c1b78fa706354c865e09040a63f04540d6531d9db20abc787531b803600840855319832a0d140e381c300c635627fbcff7019d4c5e0c98b1ca4af179c92b53158d9a0b42989c39102bd400e1e490028c7318e431d8445262315a420546d98cba1c1436c530f827204a40fa43e583c6424405f83e4a45b075c0fa4eb59d6a0c3c9164f39861a3ce2986c2ff1e754c2e0a78f9b07860bc2984c0870116467e0139001233d4c1e3509126a3d7165c40151238c063f2c37582e522450a56308829523d54c160c882031941439e34f80f521ce1c9a981c7d9202a28442998726a6031c141a049d38ac20cfa4e2c1950681208e41189d313894bfe5ae8fe1008205f297ec5e70c7a1bdc38949d38e66274a96ad2d503f5486e34f845b24354be68598602a587080c2b892f925853fce3828ff2a5f701bc12952f9816a07da4c2d2cf0fe9208e1c889848ffb1ed441187fd202a43be29590ee9f87064c0438fc2a18b43141dc87f4a5ef136c3f390eb23be1a0e34186029f73157c2088fb8a5eb035406e80269a4f142c28685970b32349a758d2f51d520c1475852f586060c3c78352f38c3a102a978c47108560fd226ac4a309a91f5e14987d6a5df0d7c1b18ee4a5db0284975c66504e1)) (q (ReplayFast.packedGroup 6 0x74179886d04ae1bfc996883b0f3a0b041ed83631eb10b0616083db8492219a137c5fb06ba008c14185ff004a17d400e91d505e621b412b826f1ee23d541928f72822317d42fd86af06ba008c141837f113a0074432811101ee3a14137c26f058621a21d9c5f50bf61abc011889d0d3e0edc87d801d0766044442e83db07ae3a5a1edc5fb06ba008c14180f709420f6c7ba44a184de128242ec69f076617ec1ae802305063bb4734826f01ee128616188ac87671a7c1db820507660f1c78743b3840a1a7c1ae85ff004a17d400e82f304ae0ecc7828ef7064a3b7a1d9c3b70e3200540128023003a24348f2883d207e1ffc69043b187660ec442443b3a1f621741bf8843076e074a1d8c37f0bea17ec357889d0d3e0edc1d885cb10860054012819d078e256c423882302ee056c75e43b1a1f621741bf8843076e3d04428437fa1f60d7444e85c107ce17ec2ff8025004617d400e857711ce2eec19082f3225a0ec42e581911aea1be472d885d108e21840e8871907663a24397837f106e213c82e88230a0a15643a7825702161abc71584a121993a26430869f1139396e89283b104020d7401285ff17760c8417988e7113a17ec01185f5003a0a0c12b810b0d5e03d47158e5b055e3962715ce891d260c9473e43b1a1f644b45dd88e7113a38ac5dd83b121f6239c896889d1e76217442390c710c13cee8858783107e432495389629c57230c42488c9099634ba3bcc55f098e1de24aac9551c553ce679d8f39060a3cea1d8c3b107662322892c37d113a43ec5dd88e710ae25244a084cb225a34be89290c89777239c2bb90fb06fa2274011801d1776215c48288e520ae22ec08482171a5d2eee39990fb12c20df41ae915f0bfe00942fa801d032a2394382825306860adc17848e78aee0df444e8023003a43d410588e70e6603044729057118e04448b748e786fa43d45dd83210bea007412b835d0bf6008c16482c311ae0a0c8dd88e697770df487a9151073a41dc87d889d225a0e1c4548bbb2362157c44d51b18dfe1c6444d84c7219945463998964a0ef43ec83b512d8b5216dc4525103870e22aa87fc731128943ee1be873521eb0e1c44b50f1840e401a85ec731115142360a6908d0ba942461c38862a11b21d443dc4bf166a21ea83ec4f9166941ee1c3887ea0ef0e1c4524e118de605d24adc5690e0a35d249cc5691c21227644e895b072224e282ec6f31c0315ac70047698bea007412946a98d521da24adc73312b5415e38285cb033a35d267ec3c119f940de2cc85930aad18ee2c385890c7540d62af90bc9f6f0e7c61a4fb1a38649aa23ec68508f93ebe31492b69f4b0a649014f9f809a09026d7cdad06c636ba7abc17121193d4e921852b1fbd3d062b091929227416441c91188fab244c3ea4f218ac24332777c6ff077a4712775d15110793b7691a81b09c9b167c2494e118de6149a21fc43f0e2538060b885269b3b065497f82e7260134ae37f933896bf150c5af4c1b85ba238c1a087092581305e078906a841305c410442778de609da609c73526263022607c37d1519303637f872c98131cc454d45638ac64172602c5510e0243b23a2c74522592fde38285569793136c24b49858b5e26125d1c6d725c12cce2c6867495e73b741338ec0957f03cc8d892ad258920460c38810944f41f477849b38be61c2417883408ef316ac0e68778934703c44d149a5803a00940d08d74930b156c28c491589da1262489c249075e0d8c7a947d584921f52488c561121f061c94648218b7a48e240ec2511966093c2fa800d08ad1f561d78f568f9b138489347cb89a220823cfd055035d1dde0be81750eeb15ac820476b851a1daa3b8c28517811dae3b58ec30cee197c8f887211ddd1dae33b86a8828f02b40a3465f8cbe38441468e1c8ed33b0c1468ece8d530a4c1438eea8cbf0a5c1458eea81cb0a14072462387222bca304cbc10a4d159620b84f5226a43ac1ff90508a870eb495144df8a5606c226cc21b042e064487244ab9ffa155a252c411099212aa243c69f206911ee38c872a88f326148a44435a386453a1bdc14d0d3e1fd43ec901521e21292090c15b2181030655f8121157e03041cc82c31745052e83d8a1082430e4460240c186f603044d99347144e2afc2a18c170b5615843ff87f71f7e34ac609814b02410dee99e8735018f2f240609347144e2afc60b85ab0ac226943fb8fbf1a56304c0638c0d08f20dec21a447981824d1c5138abf182e16ac2b089a50fee3efc69586f3182510d60609347144e2afc60b85ab0ac226943fb8fbf1a56304c0638c0d0b7a1fe482990cf136614846048077035a14d421a83ed07ef15a4820437b82aa0826379928e818f031c0609347144e2afc60b85ab0ac226943fb8fbf1a56304c0a5c6f31791031e4d98abf018a11ac60b80c1268e289c1048b33018e302428080771c9a380401f8091002e0382063c0c1268e289c55f85ab0ac226943fb8fbf1a56304c2b389b3018a1f2c3b98911122a0e1c5fb837b0b023e7c06383ed1746149c8208391179230140b983c5228a09cc0a583dd1f490dee55f80c5070e2fdc0ec856712222454848839902aa0e445e48ba3208a149c602858d07da10041e2837506e63edc13982e3181e3ff487f810521c908264d98abf268e289c60b89a50fea043c88140c1957e) (ReplayFast.packedGroup 6 0x8cc1d882b9122e1f2c46c42b9899609be2d485d50cae1fd2119c1d90b9622742bb81911aea1be407a8232849b256466f89088467064444e8023003a042c0fe839d1fbe42a445541af923e0e444494189874a40f209fc85b10be1ccc09f414d81ee1a7c1e091b3095904fe44e8857027e212426185a708b6211c0e6880a827f0444429889d10c2215c2e6813f1a56214209fc5cb1fda239410d40c7818e16a409f8189109222744308717029a1fd480a9288829b04fc44e814d10b20b0443385d48313093409f81891086158492187f50fee40547df81af109e08cc4ad8822835f21848018b6310a106262e583e7195e2394430885710a21bfc1d3838d067e213c2ac905d1045031e09f85cd018e06240d7821722a209bc44e869f0fb909be0c4889d1192231c16088bd0abe03d434f84a50fb21fd492141af913a062407a801d027e008c08485f519aa239412b8e590bf61abc73484cb0d3e0ae44648965157e0b044a94189849a04fc44e8023003a06440c4810b194106266578189031b22ac1c88948831332bc26585cd225a17543fa90150b9615dc0c88d750df2415c1f387170e520e7426c84ed01d60b040c4818d1fe2225c49e887b02e20e5c477418d802a0094011801d031906262658015004a008c00e8189031b34841c889048313156428287170b9a44b42ea87f5202a1c9c34c86950e521f643fc85770b820f7c7f88841126210448f1908108ba0cb40c4818d035e330c7dc815524e906be1f883f30e822ebc945845e818f0934063895b10c621dc2ac81af10fa0e5c43590030fc621b20d7c89d0996256c43b91490fea043c00a802502ee218c126813f0b9a008c00e810910ca084c07992ad039a39541ce913702c205fc0c5886b1fe621b2063c587027e0074126826f004621a444e895b027e00540128177003a024426585cd004606bc06389071a42242c03b815b1b461ccc10d41af8ac2132c2e6912d0ba21fe482987f50b8200540128023003a061c0d78d231136141420890810dfe22aa0d7c1870ac206bc0ad894f12ba41e41a58733127906be0c38563035e254439989308b0f09bc2b0889d099617342b982c120ae44b42e887f920a603040c3928d11ad13b606089651fe22512137c13f0b9a2274896895b04de0b0446385610996173489685d10fea043c0c19137039a22a2137c561099617443fa810f002a00940bb85cd04260074048826f030644dc41481cd113509be45e887f118201dc137424d822224ac09f8111058224841268892858313ac59a424d90a6173400a8025003a1094399891f049a21bc4ad8091043601dc0bb892504df056c6d1424d8b561fc43fa90150aee24b49a48cdf116e415c47e413f82220f9c09f824d09fe236c1cc8892849b04fc088892a827f173444e82c1225a09341378b81027e22ac44d814d0fea13b444b869f0a8513b60ca870507861da41a2413f858209bc0ca85770e0a17d409f83c3041644a43e28344827f0b04382826f11ca06545c080150bea17b400e825306860b74121813f11a60e2c466413f8b0e0f9c1f585f50bda35c468b813f190e1972137c89d0b9a44b4126826f12be1fd408788ad09d909be2e6824d225a227413788ab0baa1fd4456c69f07824a8a276c8e710f9093627682c1113a0054012887f049a22b4458886512b623040bb815b118e41f427988bd098e3ab2458c3e707d623942c3849509e6231a456c4ed10fe036c1cc88ac849b13b4160824d09da21fc1608015004a082c432895b0ac223040bb839702b62a3c45886df20dd093643f85cd11760854472824d071622c2160c5cd113a00540128023003a44b445982c104de22ac69083bf0dfe1c5c866855f1a5d0b0645985cd225a227494a82c1122e062c07b9066916713b400a80250046007446488b3165a22ec39988c6965b1bfc1d38b2d170222f4708c55f067d2cb643f886512b6061c1a591691181256e1f38015004a15a42de90411c2221ee2de8b2c89db22742fd85f512b61abc7f68e2b09da241443ac733018113b67f68e2b1cb613b44a48caf10fa05642e988d889db1c5c37f85cd225a0ef434f837b23ca20f481f87ff09da2e04657893089db21cc43a83c510f613b47c74e5b8b9a44b400a80250046007444b826f1156348465786ff0e2e0ef479088629c573fb42e6912d002a0094011801d072209bc4558d21074e1bfc38b837b22fa34be44d85611702218a4adc95b040a4d3a4adc3e709fe08144ad889717770e640af495b87ce13fc1c8895a92bf1ffc846495b871e22121d8d08d10da21f43fa901519bd05660ac83b111f524e61de8f4091cf060c0e6915290f3008c00e886982163f72433c4cb10bd21760ff8191210d13fe27980db25d111e62758687264d0dfe07a8122822341dc88185a9227241ec1bf909120ee16a444e81112206132c00a8025004600746978479070e3482250c6df063911e683b889d0222132c87d837f08f2044c00a801d20ae0f1c0ce8573260202441c3889b00ee001439984fe88f30df487a43db8ab23f021d9d2ef1de50446088910287630f9c0aa815b1272257a160c4c712a641f44b2426f898e226c83e88a882230df487a837f21f622742fd85f50d3e1abc1d883b310f204442e5826f01d60b040ce905712b615cc43b8875098e11e2160c69f076e0d742ff80250bea))) (q (q (ReplayFast.packedGroup 6 0x151403e80818102353c317869f0d2e099c306830117161b343618d4d10de354c3338231058e1e3c4ce873b0fd2108c3264081800234d431e86c90f8a322413287a680fb117c25e405d87ba341a01ccd4707a6151c2a48d4106820d7c1918bee800f151c29d871280030c0400082590a12001c3c6874b0072185c30886150c1a352c6a98d5b1a9e0c248ee8cb1191200d402c85dd00fe01f421281a70a9e33c201cc00108be0204658803900ba04d4683405d99b20aec6ab8791000100e600380391a9600f466c82bb1aae0174000808119621e343a58c89019a045c08c8d4d1a0e0f5c35d82d2822f0964183832700f9033612c85090a1e044c183807d19e2068c92d4081800e1e2c3d487850e72000412c822d017a02040668321049503366838081045a045c287850d019a3504177831f0082142443c4117845a0004003878d0eae00e46a5803d01021e2c3b38291019a35043d8850d0a1e091c3168cf106420784179835d07360d2c6838163001221ac96580cf19b2045c2358477057635346a98d570d8a483c309462d845a096400080070f0a1ce4040878b0f5202f4125cd0706ae0f44435813d19b2017415d88770496355c154862d0d62184a123c5090a1e010418a817c819b091c2cd85990a12143c2a3854905aa0c941a18377019a33c402081770372341a066c50f02aa078445a8a9e8103001c01c8d4b007a1e343a587570002096464480590bba01fc6838c89085635342ee803d0a120a440a1886b104633641f780cc80731e343a5808119621e1c3c787e904b214243c98c8923ba00e46a74793806a000412c85090a1e01642ee830700fa33c40d181768bbb04542ee478780020964022804f191233c40d387c10bbb336422fc86b1a0d02063c787e90f1a1d2c12c8509009600e46a791dd25e63224212802f00b2020422f8327834621b467840398c62192a003c039000d000600080398c2a18346ad870f1a9d000600087930f0e151c2a48247068a2274003d1d7005200bc01c8c8919e221ec68340018a8e15241238345113a351c19382590a12001c3b78785000241941258d4f0bba475c01e802f1a964774644400184b21424000805923ae08d464486171a9e47746a5489d85ea0be494c8d408bbf1ea41ab40079a8e0c9c2a38549048e0d1412c859b0b321434287830106ea0bcc6a0835f05ae0b6400385de90fb00fc285850f015a493a43bc87705a121ee284850f10f306e40bb487785761ae46ab486f85260a1c6a9486d8a12143c92d430784b600bc18381a72306475a26ac11908e21352435c3d7025e07cc10b873105a521a6366850090cf11dc6bc48658bce17a4353486188ea35ea42fc4d318c1216e00e8023020d214e2ad9082909f4aac3fa4843a0763e8a420d02722751f1e1ea87c70e5520a600c801f020d202e9868f388fbf3ad41818301060a3ada26ac7ad08563fd43ef84d48ffb0ccc75d47d7829e05da3adcda701e21d6a3e5c42d1bf91f261d687fc82cb00cc0b243a18742431210ec03d04391f060158b7482b315640ac41218aba04823d6c60f25e10f6e2d383da8f3f0c2c3eb475988ce4c1a3a0cc83018d1a961508c7e8caf0a9c66346058b7a237a2e8d3290c09161e1f091648aff17346b944fd89a24b6221ac4350fe113b60c881c121bd136638d8d2c88bf069c040445d8cca02843e087c920161d641388387019d087630b91330439108e267867a880b3cf41318f2487e316f420241f9999207e21efc61123e907e60fc81d704f50ec60ce9220865b1094211426f8aee080488841eba3220bac77941af8782429a0bac015003a024401180e110e624d444b88571f9e24c20acc15b151d04fe26c9146822307340f540c7818e0564088813f02b105761c888aa82b3056406389410e66031c4b041598e621cd44a2413f8e620e4445441318722218a088c391114903ce2b790f0818f22741f38015004a031c079813f0b9606bc261826f02220cb44b2907d02b23fb482b90031fba23942b488fb02ea04c443e87ad02ba3afa0acc5a7098641f44a9855f0bea007448b8257076207fc2e8887d02b222aa1d8c5a7098641f44a9855f0bf6008c88685d10fea1f6464d82b505763b54163827e82b305643cf432d92ca0b06399894882230444496426f818e03cc09f81af113a130c13742b9a59e4a82126c4c30b4e14ac29985d1222628420d7c1af129a41f44ab41af92b20444491889d0bf617d44ab907d1296093449a86af0d3e06ba126d1db0fea1f6480a869f075615fc8f241af840a0f147f68f0f077a242209fc0c7027e255c09f889d0986231c0a68964827f03cc063889d20fa253409f81af0d3e23220d7c89d018e03cc83e894d20fa06bc2af82b91f5a1fd43ec9240827f04fc126910d057305344ac424da0fa06be0a68952827f41f445f910d117903ce063889d027e06bc079824d11921ccc265894907522ee2126c4cb029a1c5c26588bf0d3e08ce2d3845b23a64c0c39387f50a56174208fc801141e047a079c5cd09fa00740118109113a04fc2fd85f50d4a08cc07988c68467132c5fc8e9a835f031c2e681af09fa227409f80150bf6008c2fa86a501c2255c26588a912ca031434f8e4a835f1ccc44e813f0b52132c2ea87f5035e24d432b8948835f2274088813f0e6606bc2d484cb0baa1fd443c9015049a) (ReplayFast.packedGroup 6 0x177e58485df11b21d122efc3b707b22c2446787448657065489e88e32632190496042eb97264b441e0879082a305441ec81eb045e0b0c1628d0f018226845058b9305d615dc382931885d7065446b93290aea209c91f92c11626238c1a280f116f61be4402415187b20c843aa8f0d0bd60cac0a88a0d13ea2e24503415186560f6419087551df60b0c16287651e1e34241758ed9064a3bcc1798e39003200440a885de8ecb3bec0f5832105860b143a587c11db21d943c988b5105320a415d8e608f270a643c947c18f5e09440df85f31c711d2e1908ef3064a3b6439f83b316f50cae1ec83210eaa3bec0f582f5058a0a141958a0b105e0dbc779829905360c947648e171db2184411887af19661e346d98e610e961f02417c1eb07b20b0c6878321045e20bc76c8577242520be15782bb1dca39841399223037e1d9618a85ff8e423c42195c3d906421d5477d82c51e1e342476c832b17262c4c7d08a848bd70c843aa82c514160f648c88efb064232bc0c881fb19663b641928ef304560bcc2ff85ea8eab1d545838caf0ec91fa61aa87c48f270abc77247919fda2c4a3bbc2c3058a26822f5c3d90e890be617f85eb05f23ac400891aa8bd70bfc9858ba30bd6485c1d846f785fe1bdc1d8849d0f0d1bde3c982ff85fe0bdc37b8301060a3b149958ef885ff3bc451382fd05fe3aa49958f0683d70f640f546f79de20c0c75342f99d62461c3c342eb8be63fe20f5c2c516ce07ac17591911fda0be414c836f23561bda175c1eb05d61ddc17c47878f0e3b1c1858ea88f0f0c041818ea28eef0dcc37bceb10762053c14c86e7009a45143bb43b187620c341828ec687633c1c1808ed286e70a6496642f98f0e07ac1ae83971eed0bae0f5908b06de0bac14e8299053646248b882f9160e1a240ed83730b3a126c313854f07f21bda0edc59f03b6403424d42f983d60b14161836f053209cc1d883730b3e45c48c482eb24be2c1c19e8df70e820cf47e382f8876345c48c48fc705d6497c2ce8b07067a37dc3a082f98e6a4c043878711033e20c412980410c7e4b8c870902f13a23b2c77f82f91de907ae1628b670f2207ac1d887938f263ac43d3cfe3002219a23c9c04d242a18562f5824287632c24175cefb05ee3bca0f5c2c516ce1e4414c822523220ec440e82eb07662da43b281ea87670ecc97783611dc107ae77d861503d51e463c38b0907621d923c3cefb06023b221d8d191033a07ec1d889b31fc91d963b283b7075e2dba3b2cb69077a2df23aaca05077a28323a9c19324fd1d1e17286dc87ef16f41fb448781ea121a3a2c20103224b5480d47398aea20ba397c4b5096e1a4c07592630e5d030e06190be823f047c8a446c5837e064410b46b18f6a1eec80a903f1ea51a763a28342816702cc0bc46698626461a326c60f006e0fd2325c0b7021518b61518bc08c1b18341348f988c4304a48cc46178ad2155a30ac3251db1184e03d87468bbf070c91381be8bbb187430d90408a17043c3fa92be8a0f036c865445f9f620d7a211c84106bd0f5e008809286bf16ac3f8432787220df455041e983d23f7a191c3050606201a11ac23510ce3602184c6111fd619ea183ccfb1b0e144c6bd424b83c22a12123c1e1073508d62398860843f0ccc5da41358eca4b7a08bc5470e2502061be8ace8073142428792608003000469481170546354c11a8d43007232240008d29022e0a84658802b050a152429d932b19e2071418181e1034e27844ee831304be09ac6a08d351a9e4b7c7ed876719b21d5408a8080822f00e464480011a52152429d8135048a33c48f88cb103c2350c0e281a7022e277209acd5b026a0004694804d0a8e14ec120861f0e2504d66a1803919e2152429d81c5007232240d380011a5214245e08d4b0a26282408bc25f04d634d458d8d4e8073000469485470a76045c09a805f000234a4021812d011e087c6aa886b1a8e33c4112887d1962350c2cd85990a8e15241ba81e10072461c1898d4106820c8c1af8ab08073000401c8d28843f04d402f812d0a0e341a09ac0011a52151c29d81352656087c6998712843f00046948135265600e209accd91a8600046948043044a166c2cb850b0a12143c2a3854919e204d414282a1054632c405d8d53013a00cc0f0802700aa018c69a821f048e461c18983431a820c940a48a75111a1cf413087531a9e033c8ee84771a95091e6a982358e42356a09ac0011a52151c29d8117a40634cc066c6290e2500e66ad82a300710176306825d00b9020604e92ca80fb109404b405d8c62193201cc7211aa500066a1805d00fa00e46ab85970a8a00041e98d071a8e21ac35c881f096d00060008d350072355c31f82270a1a142c2a3853b010219a430186190c4102062a2859700fa08b4437815f0552473401c8d570d720b4a03ec0392416355a01cc69300fa00e42a28597097a017422f859b0b32351c1ba83d318520ebc066407d807202046448265171a1a745c9807d0d92353a040c039000234d403187c50c7a353c133822d171a2e4c36686c31a9a21bc251866719b20b1c8cc82a880fb0c04644802f046a1e3c3f4860d0c9500e6349859b0b321434287805d00fa351c1ba83d300720bcc1908081019b0c040008d350b2e151425e84b51fb604cc6a793150c1a099c14282310bbe1e2a03ec6930b2e)) (q (ReplayFast.packedGroup 6 0x2f8a341c5cb257623949a5464580be459a2ffc08d0cb913ee11c8830836b0e1c2fc84fb0bfe2b2c57e873315b2191434181b50f6629a20dacad9104617340f283a921f2085c57a846109b6477c1d490f915ea172444f88a10aee1c147f08b5d15fe01cc020875b09a62b8c32d84170eb21c4c81981b48d0719143418a690f2307fc7f6468395fe1ccc56c84f30c8a0654382929515ea11848ef80ff071a2aa416e8c8a8c8b1ccc56c8abb0b521e8c54045ff8bfe19063bb87a88bff13ec2fc86410c8a17fa33ec67d0d0517fe2ff8391168a400c3c845ff8f264d3c1c885fe8f470e9412483490f464a5a2ffc5770b5624ec49e8c01168a07649a58c5910460ef437f9119067e20f42af903f18761754275865b09963134836875909ea0fec2ff47a38f6a1eec3d1903f06624372322c6410c89033630f80cc8f831ab463a464587221ab462c44bd897a031a320c4fb0c821ccc63a46418e6632bc3568b5289f717e432284fb15961ec456c86410f67400c1c68aa88f631ccc57e464195fe27b4534856124861fd408783c1252a4a8c91b8af524e62bf227dc4fb0c821ea61c88c228c8313ec322864120061e4e1c887908c83190427d8793072231623c9c391212e2d123c8c39717b113ee27d87778e6630ba27dc64509f60f747f644fb8c8a19042fc877707864ca416e9093067a0dbc89e87ff0fea043c7f9876516aa41c447380eb01e231b427d88228ecb05fc16e87ff0ff2414c2b0909711820e6458f827504e620c411c831b063240cc0aa804f008218f40d692e30eca01ec5a647778c821d563aa839717cd1d5639987548ecb1ab45884755a12e2d4a320c64514621d2c80186408e9727f452886ad8b5633f2322c6ab0c8a1ab455d839118011ab63568ad90ac2490c40087bd03111cfe06990c28d5b0e442b087e318b11916355864517e615843f18c308c8b21d435586450d561ab449c87ff0ff2414c39cc3c524be2e441a689110492208c102881d1dad1ab635587ff0fea043c49c90db16a91aae35189ed072228fa351c733149d19162b087e315fd19061cb8a1a8c63425c59845ffa0a2162c2c691df20661d1c30140c39002283c06145f995da0e44622873318d117ae3e6857323d5177e32d808d0e71170694e92fe8b5b3fc41a590d08a7314e414982971c5114e672782911e99115e12e8dcc865f1c5c37f818b077e3fbc41b88391fae4164392929b065d0e6e193839a83771b0c0dd434f8d4644020e0cbdf14322f6c49c8bc683771b240e081bb058e081409c810109ce346c35c9159233a12e484d87f3073a44fc29f8551069e057c4aa91bd0e250e6e5e6838715450d3e1c7834e871713348ed434f8cce0d3c1cd83d50f7640fc1c589df15322a4c548856120950e6e1c88a8886b706740fa41c18d720e6a0ddc1010496139c0ff819103ea07ec2cf81bb03820d6c39992bb1f75070604481c1028a46d469c439b8202139c25c87f30b3e44221adc101004e468468980fe86af163c1bb405980b218c440743418a7e1504322424b87d6092a19cc3e907d612d4063432ba2ea0902175c5ad10a50a0e5178a2c84970fa40dd80c6848f17049194231875e30620ddc4e7096d06d60dd92d303690876080918483d711848ef41e3830620920d4c5490a8e0d020d2c63d0f8a3f820d1c1a315e63b5a0d1c1a31e02096476641a384ba098476341519b5209746d540e9858a03a45c982eb077a0302074c15103461ddc1ec81eb045e0bd416182c5050a0f4477d8d0f01d20d740d2829d05320a6c7868ec91c2e0a543c587a90f62091c3908eab1e220d5c18a83211de60c9476c9213049e14748e441a586ba3bec0d182f51dca0dbc16e81a51c2e06a46d987af1db2078c8fb835a83c7010412541a9822a046c7308f0b19661aac98e41a59a2234340d18285017a0a841528ec91e1a184411887850f16402c2ef87b125d636cc1cd81cf0152069c391871f0f66078a074c3d91a223bec0f5815103461ddc11782f505860b1414283d101d23c341418e1705420a6c7648ee50c2208c43c587a90656177c6d98077034a069c0d48eab008e0ce473080ad01c211ac10e87230e420e1c7848f1116fa2dcc28f848906ae1bfc388870f0a722dda19cc61104621e148058ee501d60ad415680a50e823c3c76c92eb044e342431f83b301e2115c12987d706720cec23f8b0c8bbf00fc40a91f71db20d6e1568e6086570bd430882310f161ec43d483d91df6068c1e8839b0e420ecc78883150dae0d5c7558321034e0bcc6d980190022023a141c3d901d23c340f582c5017a0cac14182a90bfe0c4c1d98a7685070f4416282c303d60f640a881a30eee03a47868efb05ea0a6476482950f161ea41ad86ad05063c3c2fc835706421d2c39f82f31db24644414435ba5ca02dc73081151b6503a61ec81eb05ea0b1414282a3054a0a747648e1723f200d43c5878d0f521ec43ab824b01d20cae1c38b7a81d30f6477280a11df60bd41e8839b019e0ecc235814f238e03a4179424b9c2e092c755415187b207ac17a828507a2054415182a506563bec7648e1723f20d6c3c5432b87b207ac3aa85eb065644f4320432b87b24ca42ef415187b207ac16181510eaa4ca42f5832b0aea1904584882711b20edc4674641832a306a2f5ca0d076e0f045038fed13e90cae1ec93290656) (ReplayFast.packedGroup 6 0x2d141c88a6896a326dc1c8897a967f264c1c8897094c72cfc1c88a6292ff26fc1c8897e969b151425a4b358e7e125a088c1cd0222079c1ce914c9663452c0904b2d992e001442945718ae24442033c06703412c7e1df80c0963b0ca461f493589c624d258dc7351691237e1ff88de8bb712ec25c853f0b16176a589cb430d3e2d2a588cb111c6a04647034b11822a046c73f4b0d8cda0a74547868a9613060c2b0906a95ff06846544aed95da13342618c3891472bfc4514b0798c6319463584c118dd2bfe1c8893e95eb065c8874af38cb6024a576cc3d0982313a56cc54903890e8e30f83a3243d2afe30f8241001a01348718d6e8db30edc62e43a38c7a0e8c03786d8951f179c2f4921d04a52946142827e8aab1554938429f81620a7c8b14a4f8542458a526c98907222722518c061163928be0219186944f0a1406f4a238b1e393211fc23f1ff617a48ba481b8b1a206a50dc39113e128462c7911e941b06440fe4a0b970a0e445424a0998b60e4458046af8ae62c547ec86ae8db301b436c4a0582721aa24fec46123e5188603486209367093c12880171a6d185e28486168db711dc4d941bd837a06dc2ab4095802e003c04a427d850a09f2255c5cb09550db61b686db05e527e641883428dbb0c4436e49f58126025c2bb931687bf18448f683de93db109420449d18226041a144c28913a12786050828f019d274601a901c8ce7017c310926d0ce51efe14d915c807b359401e87bf07e9273e54984c315292736034864a934325cc2688a7c90bf2684268885e938b18941519202936700dc7fb83f4934327344e740cba026032a4cecc0304922e0a4b2c4b11fa11eae37887aa92c300fc8fb495f92be2b0c1d78ab292b7256c1cf83ab15a1257e1cf83a5156108c61188c3492bb257407880f7138525764c980f51685256e56183b715bd25464a88bc292b3083404684f71a61254e14282d092a319e4635494f840a3fb24a6c39713f102d605a81fa9247118499348bd9f96248a3b0c3450ec2142445e47618e0e0ba43b048df89c2237c89a494b8d3e131407a8d1c8eab0f1c99485cb0ea924d641891348497031c080824b0e8124b60b382df176d24ae823900e924b288c1f78a248b6b16c42da85f88cfb19f42494923a2da0dd2119c4c3046510d626984348eb70ce465e40d381a61d6a193c38d064d18363038d6489ab00c426a402f805e1832326c4770c991d1e38d8746824316c409047ad80621eb248bc20f15b1231e2b588c68eb313843ac4581a4be4c221f2c58107c9242e2f992fc8c73179c31c490988c24bda47ec703180923ee1d58fb691cf01cc79446ed8e361bb246fc5510e0e43b246dc2e3176d0fc60b983f082d305a493d48d985ba1d823bbc69f0eed1d6e27990048d431a8413a875a8e13172438492648573132c34f82b891431a7c45048d788ca120c1fc84eb02d2407a469c55f248512f61f483eb097923062a9866e8d7b15dc3798171041241740df8d511181173e38286ef0ad213643898ba70c9e1acc35e8fcb0c0609d433a92b90b16173c82246ef8ad21bbc95848cf872e2faa466c50917663c7227cc08d0cb6446c27c48c98cb613e2463c16f07e116b61d385ac8c6f15a43798636836301d41a981b0903b1a7c40e48bf8ad21bcc0b888bf20b923067958712917f08247af48bd86aa22de28486050b7a22ce7e592f88acb13842b2489d89d62272458c70320a23f2c85948a1898622848c744018802149a419c6f31066177427744ed83fe0f2c276424d8d3e093499c4331a1560cc2456d2bb11ca1f3a450d1130ba920d61f68834913f0ffc293489d8cb6491a446c0db01f211941398fbc905320a418d41a985ba40c419e920d035209d41aa8cf690fb1b7c1ed44f9811a13e458a487b8d3a0d1243cc387167120e62c484988f6306442e591310f6220e40134877899e01e48df48758cb613d234cc35321491a5632d857309e91a4634a86990d2121be0ac86df0e25219e08093508d0706442e5857703fe327c34181d522f5218638289c490a71a741a140838326020c0e34841833a07da41cc805262d20be9168026905342d418c469d8aae0d5497d4683832215dc382868316ba4bfc42e850f029e1a72413d1e5048e20da321d001032a0b746b48343004e1f141398643206e0dda0f4c10f202a07a22e0c1950e0a3fcc2e04825807e4b9c070481d81ea0afa407c07326a520162cd81f48faf050424b416182c21b923e0c38718651eee1cb8b288f6716dc92447b1a262041401347a982023f723bbc0f50949083e10787b08eb7119c33a420f8e66083a318c19507863fca107c6310eee083c65787c116a5083e3bb8631041e1cd465787a8841f18c43bb819507863fcc6ce820f0eb51ea63d48b508ecb20f481f92c88eab23943a2474ba0764b2239cc3c123151abe20c86ae8c631cd4399863115f913f606284fc8d474b243fa901516c518c635187330f761d543ff87f920a615843a5863101821f8c39c47558e9629346088c73077a1bfc7ef883920b220445c7474b8f7618c480183970f6518c6318874b0fad18c63aa87d70ffe1fd40878765127218c23b2cb5521b630523aac7330fae1d543eb87bb078644f481888e324be3fcc3b28c748faf1ccc63847bb8f621dde1c387768f671ccc5f247a998220d64639475b872e))))) (q (q (q (q (ReplayFast.packedGroup 6 0x70605f934e825706440ff87c30b9620cc4728682818716ac26980c30fe102fe39983d9000a09bc5d080410aee04ac08980bf195e08040c885cb19ba46440fd858f0b36017c8d2809305ce05f40e0845f105a068c5b342e7800a08040c881fb01d6146c1378073174201040aa8113017e32bc2e585ab1eae060410785591f46201c27e87f710021b7c7df8a0f1e6a43040918225138a293c1f684bf0e8a125c4ab41cf8b9632cc402921283834cac373804d236d04ae00281c1195e04ac1cb8387134d07060958005017e32bc10081911eae083c2ac8387135e1f8c4de41818a1a1c040c089f48257001405f8201032216ac1cb81c11eae04ac10741c184de08040c881c103ea075447b8b74838304b413741858e0623820c0c5770dd61c0421f412b8ab208040c88f57264a2e841378041195e173442e8b75045617bc2fb82250bfa180420588291e6a1a9c7df87f7229212fc09681f50b1e167c25c8b07092a141c24940bf8eaa0012014c4d30996307499a8c20800b0e5c0028029072217340e08029000a04ac2e6821b1fda0e6a014c3970e6600145f686370ac60e5c39984e30ac200a43f180c1078a13fa055c705095100a627185610fc6030427187ff0fee3efc107812107c2056437086e302b6001438b83c50ff2414c3b987f5202a15842d5819d1fba4c0438280eb26520b9c1a282b900d223e447a8be10206009c01486af0a6e06040c2833f0e4e0acc34d86970bca2ebc1f281cf017e02aa357c1ad00ea2d9a31bc3970256001439989aa8ac71ccc1cb8005070e2f4227fc19d0e0a172c25444e3872e1ccc0028a1c895318dc1a2412b872e00142b1812b0b9a0e440e043f1882e13fc86a412b8ac60fc400284e30d5e3f747f680eb020204ac1cb87ff0fea40543ec839117be2f5c34f84a91142131c5ea8bd30d3e1ffc3fa901507221c5c39386f9113a196c2b9886f17b11abe1cb8563000a0e6a271c563000a0e4427145638e660fc227fc5732139138e1cb8a1887e32e449a742e1872e287a0fbc391133d04761c88387183d001600285cd023a0fc410d8fed05c21ffc3fc9053072207dc60389cb12222e1a0fbc929000a173408e83f104360b8449c8fed03b20e444d881f7180222dc5b58075121507de3ff87f920a61fd480a8561072205640ad86df09c607dc1ce8fdf0df214dc2b18ba717f5138e0bf81ad00ea2daa1f8c90f058e24a2170c11d072200148018a2105c225ac52286ff07e228fc37987e3077a157c7ef876523b10fc608e83910ab200148018b7685c304741c8890f000a21c443982e107e228ec8018a211486291443988710fc63bbc2af8a3d14720404273909b0eb2196c357808509c50fc62b486f30a1207642e5888d251e18142de83f10e8e4264458842109550b8608e8391000a400c5108a3f0ab21f8c5224005823a0e444dd8005070e2fbc2b087e318510016494811d072226ec1c3891f033a1c146a287ff0ff2433c2e584ff184614243798569106a1bbc5d386470c9e1acc3638c1d16e22334429807b05c2001481a860309a63084233821d16a113fe4dd8929070e04741c88c290e0a1ffc3fc90530fee3efc3fa90150fb2158448785ab0b9a05640ad90c10dbe0fb45d38c1d2072307c27f8687043626dc3bb8563184214dc3f38fdf073a40824ddc11d07220e1c515496f8496215a3a3c6f30a1216f430288b10e8e22ca4b0c3c921d122de3799003120a240445b8bfc9253173408e8736921f0e4408e8bba92173e748e184d1237d0476399811c915b0fac45648d79a662afa38eccd30ce51a8638e86a08ae3080c2b848c7841e29a2093c12712c122c62a388b085f30bd417c41db8b1e076a1f2c57907c922b646388d69143169c4504833832a22b2341d2bb0d0501661318058834b069490f445d851e117240ec70312151bde1de881c8b0f15a4419445f85ea1bda15ec15502b60c7c379820e823b2e444b785610ffe1fe4829811d13b20af4060890f17250af68018baa823b15845d485cb078e06748018705068a0e1c4dd89290e2e1ffc4008a0f0ff2414c3fb8fbf0fea40542b08b7b0c6e01d4107812102b6056437181ad0a6e06140c089d30e4e0af422f8587023925be52b896f146a03045c687e3223215642af883d041e292481f86f30a424b245254a35a00628d25c8c399172215845cf82c317892eae1c38c36973f2e7c5d4c7e301812e7e10282c31fda0e1c5d44b918586285251ac38714692e3e659824f033643925c6c3bd14ad2e2e36f86f302b2083a5c4d2570cbd109e282815b0242420421381ac89bb118426e91a901fe1cfa2bec3ad0af920be0c89325105d02d60c880b520352e162cb91de970322941c889409697300c1c88abc916f15a428481d90b9616f430288b10e8e1c4c32788b694df29bc1c88b4a96fb0e445684b778fc62882535c4cb18851f265a3839114d515f63da87c9021e40542be857b1755286e50d8a4296eb1f0c12590848c6f14242b4869c89c74124271858b0c6d20d6379856909dd1e2637590f287ef15a43c483f6887310e441a81ac96db05c42b58e01208e0fb45b68c1e8b5f14142d7874e880305cc2b38400913f159c44f4b7393e248245674b6f8e0a06541a14b55977a0d645cf4b4f9a8a35f44fc46798cf22d3a0a9c16702a52d4e2ae815b03592d162dc934494d3) (ReplayFast.packedGroup 6 0x55a0e0c5590b5640ec86e415782ae083c0708387038107fe1ec81950e0a15dc430834503fe127427783dd034907fe1ee8b5c838315642d590dd0fea369c61b407f841e156407081c11f4607fc115807f0fea369c50f407f8b56083c2ac80e11f461fdc7df805b0fea07fc0e6810f1b4e01fa115c20f0ab203840e08fa303fe1fd408786ad227628da0ffc7f920a61fdc3b987f5021e07340ad818320e24c7c0d541c182ae00140e087331651070639985ab041e156486e87f71f7e016c1078559000a06165d48b5a82af1ccc0028387167504fe1cb898e81c31ccc07040c3821e073406140e1841e058407040c3818641cc5e540e181c200a43568bec81c31ccc1078029000a0584594407fa0e628a202dc2dd0786238c8188fa7105100a639985ab041e1564005807f00b63e8c01487f5021e0734070812ba0e626d2070c6ad00b700144cc855900b618c400287e31321016e00289990e2e25a40ac8b8b0dc61b84991805b1321030e3a180c080ff083c0618fa30fea043c0e6800b0ab216ac0149073018100a63fb8fbf00fe1fd408782dd078644f4471870506de04444148ff301d603340cf874104a617c4014832a81870b0c0028399164101fe11582251051016e2ac85ab21ba1fdc7df81210ff2414c0ad8187035a00c42e983e10fea405428280050b7e1bfc2138727210218cc02d807f0e921d341f188c50d2100a613984fa80171ccc1c38c370d5a2cec002c005017e0e444a3800a800b00a408981c10256001406180bf0722002c0108013044a08a409f80e10732057c36182a8827f08941138483113a196c0dc81a311a100a60e0812b018600a405f80050722002c42a879110ce023448089371dde2274499412b817e0e44005893b1f461fdc7df8559017e16ac1c8800b045608941cb882911d9030e00280bf0722002c497855f018503be2fa85fb0d4e0ce2061c7e3257900a61c380bf0722246c005c00b017e0e44077800b038200a4061812b027e0e4400280bf020615dc0c88157030a196c2b2418587220e5c5e38bd30abe1f8a0abc3e7120a1f8c2af8875126104fe05f8792825702fc2888559000a15dc0c8839102c21f8c5e38fdd0e0a0f241a2811f903a3f92061c0c3001616ac15c80bf07220e5c5eb402980160e1c05f80288187002c05f8391018603be1cb8bde8187002c07780c2820706442e58705079212a2077c387017e00141c8802910ce0e5c4d440c3872202fc4b7800b038200142bb83870322172c2d580c301de040c0ff89c310461c5c34f85090466270408f89b10dfe04aa08fc5cb03b216f430288b10aee06441e487608207030c0028577017e06442e585ab07221e547f6839d0206142408f89c313621c5c90d86ff138204ae1bd89bf030a13f208fc1910f861f3a081c391180206d47778c4c81df0e444b78b51184604ac27640c3817e00141c880c303fe05844d440c3817e0e1c0148005032232840758795073a3fb405f83910e2e0e5c5eb8bc70d3e47945b2883b0f3a0afa014c391072e2f32005c5e5000a158c0e0800b000a0e1c05f8391185235a44a48029018a138c6208c5906be470c06140c58aee196c8b5808b010e009c081846921a9030e05f839101863102014c0bf072200142bb85ab18a600a42658c590baa1bcc2718801141e0312061c4d307222e1c03c80c310ee057c625812509b61a1c28340299f46200450780bf0722314c26580ef00523102077c4cb1f46200450787f71f7e02fc00285770322031436f917302aa4d4c039837e818b196c1c884cb0b562e9c2a884ff06fe03140399267189500a65c3807906fd002e0028577017e06442e585ab0722002c2848171117e1bcc82e93450412138c0c29353113e1be4380831f07ce2f042c5858d0b1e11f4221905111fa00a445e8275073a19d4349872d107a40fc9648a6b0ba900a61c380bf000a0e4460f8c2125922e945b6400b8016400c05f83910052300435181b4805316ac15c8717200602fc00281910b9617341c885591f461f8c3fa87f9100223fc4818bff202a433c5078029027e0e747ef872b0df214cc37d86fd0d261a5c1f8915917f62ff426983db07de21dc37187d3086500a680189051ad2064407581050206009c0b6935300e6022c9268bfa80170e1c05f8391184600141c380bf0722247c2ac87e317de16ac15c8c21087e1c144968fa31002283c3fb8fd71f7e141438b8919123a15dc0c885cb0b7e00a428683f1183a047c07780ed0bee13bc36f911d0e4a26141ed81df00761ecc0ab800b0cc610522fbc3910d8e1acc5b8927d10ee307a08fc387017e0e442e585ab0572308400281910ab21f8c5f7870507e230747d187f71f7e15dc36484ef0dbe26140f08155101e047a286c91f032203ac0828103004e05b4943935280531c1448f84bf0052134c26885890a8a14342cb8c1d183e4ad448486b721d62e9c31381f30206174215cc0f5057117961c88005017e0e1c2b181c10b56272c4db900313622d8c42b8191107a40fc775882302e222fc379905d0412138c9a9889f1382110c2ea84c311fa270a2b1c57704964282283c0bd03c2125c1f68cc289ff132c07a92d689fb13ac2de83f90a4222b4374867c89c705c4379905d04122ec221fc92d032215dc8148fe10e0a05b43d843e58a3644ac0fd42e7845642ea100c70d0ed9)) (q (ReplayFast.packedGroup 6 0x2fc16287c080231ccc0c080b3001600441eb838701c22ce4529807507b206b2070c00b068d02ce0088099030203840c285b7016605e403a812b072e01d41e181ad165104ae1e1812b02d63fcc99181a9041e05fc36f82bd173906b61e080f11b660cf47304179878605e44ff807f038225320bcc21314a502ce059807516b60f0c0e68213030603c446781e702d61df4107813fa0a62d4a059ca550166280a070c3c302f206b4070835113aa265c03389aa81c30f0c77d83c1027e26540b580e0835b275c059899883031cd439981cf030202640d68989078e0674382834503f6408c2cf851b160201d42b085a921ba2004507806923f603ac7f2810b024610748bf41ad83fe06b4580420187ee2a820ffc97b12e2261c908898a839f060404c82c513120b1458082c51fda06b62b092430fea2c146d38a6c83030044195417992da084c4b440998e6a03a439980c1030205e404c8011035a0d341ec82311df506b61c38a3283030264008836c82f30264008873314a60d341ec8efb02f22e3c8dc4179877a48a45ac409980220264399800b13e20d3400583db07c619aa04cc0110e66060403f85090ad205e41a6809882f300140bc8a00830306041e28b8f13e20d3476b82e107e106060c082e1160906064b389db06e627ca008c0e90e6a00443998755030a07fc1e181ad0b810046008820105fe06041c38bf48303080400882bf05fe1ccc17c887907b24c94117826f174201040c8818105e615dc0e781fb19ba0f94082859b1ab2200c38582e71e6a1d1414c87d5124d0d1e1c38c3485ff1ccc65780c10e662d5c17cc1cd209e31da15fc733072e2fa2008c20100fe1af400580bf0e660afc17c8011068e1ab417f8b24868f2f2c17fc2ff0f0e45dc1d842f9817e0e741a3920505f22c921a3c2f917950afe05f82bf06b21eea15fc0bf072e2cac15f834717d90806399841508220f641378ba1008206442bb81cf0b9633748c881fb0a360f942cd81051a42024c1d78249100608043858f5b1eca3da413387211e4e0a8c7b344158e6632bc208cb05131229b41b9c71701e21b5406040999a164962008c37301320042204d08908c21ada1b5c00b06d50db61b68a8287ef2abc89c8a5c87e3092456043e3875e0edc56043db93ca25ec55885611222415492143d7870e26e2118c3bd04610ebe1d783bd15a10dfe566838115550db65818abd05c227ba1b5c397070e2f3a1afc4d115e108ae1158a82867b4b9491142ef84a2093c2f9801905dd0cae39989f085d3062c1df905b20c50b8640883bd12250afe0e687a521b614ac285422b950e277452c837114e900462b5822b0dce4cac8c38523002246ac845422b8ad61b9c3ba8527211605bc30a8f9a8427002c03f8179000a0b0c0c281ad8ad60b0c0b4819507ba44a405587050b26160498c418590b61d020bcc733016504ae17486888187187c4c640b38166173400282c3042601fc0058067078603a406181550d5a0b842d5839702f201d44d640c38b9a001410980c306e61e1c3568a1f02c226b2061c7050ad2497c2e684d9208a149c82387130b1e45141f386e71e56187491288bd0342194c42f85011dfe099476540b3872e019c0e680c30ac2285c8278a1e813335a40b8856b0a4a380418f831d0b1a0f9c11c80b30ea6061204bc1710ad61bcc18f82bf0639019e03f806707ba1af2033c73300ce08ac04b80991612073483083990776268a04bc0990b9a0014033821304560734005812b035a01cc03f86f30ad216ac0bc809702aa0af4822889f1f4a45120d6c39d20c104ae0e685ab01d2465c3fa810f035a01d4356812a835b01fc37985ab02f2068415182bc834336ec3908db8830b497c8cf41798ac2060c94f919681670c44495852680cf019c1ce81cd20c202663568a5680cf01fc379856900160b0c195822b00160b0c03f86f30ad20afc18f818502e60b8c1728509056e484c17380050b560f740d186470e1a019c89f836d06d6168c2de8179013217a432c827f0f7e3f9c00b8095028a068425f8617073217542078b550ff2157c19e4099800a15a44d281850a12484c301865d04f202cc04c909882f317c431d827f002e0682059c0050ad226940aa85ab0ca6180c13c909902f2021423f814502fe12fc1cc85d50ff2414c50a8561202206b412f82651d81019e2b48509242606140d1870d000a451482085dd01660d7c32e80670c710d7e284843b01322bfa0c2c3990ccd02ce2b4904107ce055428480050c8e1c3405985210cba495c31c86a909ba05fc66d866716aa157c921899b0ff202f48678145097e06141fb8411142502ce1f384091e562eb432981451f9602ca0c2c5ab0baa1fe482990cf0ac2174c0c286ad18150cf6867843700f62852195d08b26420c6a15fc3110c1108ae399822a82d70b7419e8769206209d413982dd0dda06a418c831b02e605ac37a85d0835340c41398b0f24be08e411d8831035108ae005807f03830f0c16e833d161e1424379883507460c6a0c2c07b087105862b08183182d055e00c83d6818716ac86e80c30fe901fe10781610e66083c2ac85ab01c201fc86e81570fea369c5f6415780fe0014594407f8e66061403f8157038216ac107855901c2437431887f5021e45020e0c185041e0704070418580fe055c002820f0ab218c40c241578e66) (ReplayFast.packedGroup 6 0x31c10c8db509b605d2070c1310ac2063492187f5202a337c4008a0f01be0ce406383eb07d21adc07580e124d60df41c689071242400c478418d8046063219cc0c707ce1a5213fc005112d04fe2b083ad252214f441e872b0d260ce425e84bf01d6213c2eb413180460094098887281bf22a401183911289008e01185ed0022005412040238e6617ec00885ed0d16004400a802301be09fa012c0250e6a009409f82d180220e64033413f804a00440338395070a22244498caf027d0096012838d004a0e5c44b4025818e172447283e7004a241444b88ef20ba24f487f8b81000a22ec80c8948804b0e444238889217a00941c8801d002a008c1f3905d1a46031c2e488e51a422e047d182d10fea45e443f42d1802a008c00e80c70b92239401280051a4222ac1d383e723260e342ac82d120ba348a09fd12d018e172447283e7002a0094011801d20ba083c09f833d00fe1564690915b10fd0cf6461890d06b2229213fc5fb004609fc10e42d191e6001444442a9984630741f78c1e843b0aa44aa80668397072c1d48ca483972cf41d58b3682bf1bc4066831e829b133446e410386a6184a033c1cb00ce0534081406782060e440af807f0016001403341cb9826040c1c8815f0e662f0a033c09700ce27dc5918939163105361c8815f00160e5c0028b1717360d645ca4103a2aa057c08183ab1539040e54d873306da057c607814d153a040c54a81cb0ab2158419e834713bd072e38b840d2485040e54e815f029a040c9a782d123262a2c0e587a914b5072e38b82d124861fd480a872b0d26043c8c98a8b067e14dc25f8885110632fc0f6821d071a072c075833d1512208484d84b90b16161a168c1030ac2157c4ef85df1521087625f810316be4aac34980eb245e49f454884cd1525053654e815f0206221444182d1029a296c10e934b13bd08760818885110615842eb87f5100240543de92930d2640f454589610d3e2a3454a8a9b212a04043f9834f043a1be429f859d08ce1e243019033256105362e6815f03ca0d444ef82150ac24a4429e85d7107a1fd439592ab01d61a4c0818a9b029a0ad454a84e7097244fc773435182be0e8454682d1020616a494092b30fea1fdc545901525464aac7df87050aee474416e81951fbe1a4c0758343067a14ac0a68829152a2a6c46b922f22b21c4c548887d15250b461b5815e8207040c5458a9d077a304c54c82d11522157c8c94103953a304c54c800b02be303c6098a990016057c1688a9112ea4aa440087bd07560f541a88a5b12c23fb4544821b0646040c19e435185a22a444ba8c1315324aa41a887f485a325d42b983730fea0b4452d83519b4e2a72168c57306a2105c1bf85c9110a220c16881910aae143c0628a9a85a315cc8aa815f06e620043de8351082e0dfc2e489df03122a2c0ce85570b2e0b4435c87cc86ff2a743828a8b077a1be46098a9906fe3844548437f953a1c1454583bd0a820dcc3fa901522310dce6098a9906a225d49648fa315260cf41fc887515350dae1c68a8886a32a7454a89750d3e0dac4ef8c1315321f741a841c9a5120724256435186a2296a1b5c0f50d3e0dac1b6cc0915310dae2658561259e2e5a1a8c97506a2057c6578755151a2a7454590c910761e7437b866686a325d46098a99153a0d3626583ab057215ec2bc84870a66439a1a3ca951106132c26389cf12ea014c548433d841e057c1c88a96865710f4223855686030e441c68aac85ff311c1c88aee85ef24fc002889485e7250c1c888a685bf23b41c88886858b23441c88880858708a48b642bf96160e4452c426f82861764434423191ce3dac8128dc6840b098c71041fb95be0f0453041f9851a39b20b7c16f05260a4470e416f9c1a0a5c76740e99dc63a940d38dac8167388c71982671c6d016e2b5816e801702cc164805b0022002c03f8a9a80b71ccc02d83c7033a02cc1028011129e47540fc81290e0a0d145c480e8835b495c30c85fe834b065481485770e0a21841a2849d034a13ba059c00b00fe00448aa8733001601fc05982bc81d33f940fd40b38166002c03f801122c208c2059c00b00fe004402d897514b62a7400580e880b71ccc2d480b30016083c2ac826f1f461fdc7df805b00fe06b2059c73301650af61c28ace8167002c137807f0b5218c4059426f8e66002c03f823084671c5c11940d98a1216f406c924480171ccc00541c18ac2157c4f4400b8382002c13782bd07320044356839717350af6005826f00220e6415e416f82de48f215ec397162d09be0058011153608c61ca8aac8017002c0e0c5cb078e0674055400b8382002c8e881ac845f03041708a8483573efc3b981ab08de0482109c1cd220a462a0d6c5a90426158486e87f5021e06b2109c9e513b644e44f9401185860042100c36b06fe16a45678381040107fe0e6925483cf1f0458041998a1e066416f8852839f044c01492db160a073c10785590e2e433437f80c0839f12fc63180ef0cde421204cc099231506b65368acf076a2dca0d4c4011269061675c830106060bdc759418181e203d453341798c1e1b6a0b5cde105f6370209fc8ab00fe258a095c4d7124503a6421820e81c30fa41f580c710b61ada05fc31f029e0c6a059cb0514da44e4567401187ba00440744099830604fc3be40118e6a060404c80111fda))) (q (q (ReplayFast.packedGroup 6 0x11145a48c5102fe06ba044c08318ae09dc0b986f3106a1424382871715ba0bcc2e380f309e22d241c38183184e0b7418d83a3035e0d0c1ec88c118a1020e56e856f0112081c5a48083189216ec278818302b616dc38b83c1035e462c1098c510ef602f42308fbf1661022638b8add200e31240418b491a363fb46288c2703a20edc413408395ba1c5c2e181cd03561dec39c407780fe15bc06c820d05e601dc56e80c7168a4c942b18c5701062d2406b80c10e0a3f84044839900ce0ec41e681a481af073462f87170b86479c624820d077e1bfc0c59063106e20f412385af0f020e64628845903fe019c272872f01d6035c99b8145083a176c2c7825906ce02ea03bc391160a01dc8f3839115e21c5c179820d0ade2d142b18afd010629b41d6812b02aa05b44ac8ae71a0a1f8480a8cdf0e520e3c06086f900ce3f841d8808082570e44179856314da16cc5ae81bf0182282c0468cdf06922b9c41b82e907de156c7df82d50942145206dc7170b59025e06d806680ff2c041688a0880ef01dc063830115b901de03b81e50022019c0148735012e080c06f82bd0016030403f839313122c140ba90f90b52464c57c832f2566157c33b835f02562b9a04bc01103ca080404b807f0182002c0f342bd87262c02101c0110c62025c060807f841e080c03f85590b4a456c582420385f22c0203bc37f07c6080c15e8b4900222d5c03f8401012e01da200c3e306fe080c15e8b4900220e4c03342bd800a28240088067195e0af2101c3e306fe1004208820303221cd462f8943184e436486b8ca101820e7437f8fdf10761f6c0638d692052158c2b88041149a0f94628894b0eee2c7462440c7872e031a208c37f163510061c383e386fe2b740118a6c86ff0e445828401072229b41c8837f1312229c2b1830086ff0f4439b85770e2e0c041c883ab0226064445383d120524c940e3837f02da104404983e306520f945788af9082b13144a58533090d10460c885cb00be4c140fa8fbb003a4a0a206d22d004d10061c883d114da080c39b43f987421c4a1fbc137177d0fc616e831a87d714fc2a9855110a50fa638283470689036616887351601005600a80d8835300540d442c3802a0b0a1f3c01525e90f9600a91ac818b005406243e3802a20ba05ac01501690f7600a8b4e87b7005446f43d9802a27e21ebc01509550f1e00a88b2878b005433e43c3802a173a1dac0150f610ec600a8642875f005445843a1802a414207dc01501f50dfe00a92c286e700547fe436d802a448a1b5c0150ca10d4600a882081af005406b4347802a20c219cc01520010b7e00a903284b30054842420b802a3f2a0e7c0151f9902ce00a8602804f00540134047802a13cc2de850924b900a61688733150a082c00880670e6600a42bb8fe10106071c88a81bf049e063c19e804704b20b7c00a801100ce0a4414383470e7e073c05990430cda363c1328e3285bf005412c801100ce00a41058577010606fc7f0824f038e063c88a833d008e1ccc1a3873f05be0a2c19c866d2196410c0c643478bde494a19ccdbf1e46097c79742598022019c014820b0aee020c0df8fe1049e071c0c79115067a011c399868e808f09641a3804706720a5c79f8f2d04be372a12cc29306a237b412c8dd486a3099412d8f60868f00541a8836b04be3cfc13f828d068e3cba1b5c0151e5a0a5c14682df068e3c8a1a8c0151b960a5c14682df1b7e0d1e1148d84867b03347cf433985be0a4c6cc82651c7d0b7e6c68e2104be3892164c53b0a92071a10cc2691d8d06b60d68f4d050e3dea0d6c293051a3cca014c20b0e6600a40d689c500220b7a0e7c26704ba38b20d6c0290e6600440d640b39c5238f4143825901662c3471840298e6a004403381370052082c0b74029802a0f640968089011a0504399820b0022019c08982251782480c6668d3321be0b242f386291c021f142bb80cd264a13bc43285510eb62c1c0148339043219e458283c1039d0ce67ca8f6d04c23e22014c0110052254478d42dfa4ae1f140d1413f827e0a4c14b8e26859304dc3eb42c1802a2cd215ec383186509fe14982971c49092e5a0839114c908664a88b0100220e4462d418d8aee1c4a0bacb05160229b40058b1e82bb0a845e0413f9e960a447244131852e3862083c0110d1d040e3b58f1a803b1c141e5401b803600744768397112900761c6801c81df0e4444840e18722222a00ec2df00370044033839501be0b2400880670042006c426801d11d6469c1e183c511d222bc08380f101c2092446540e1845208941138e75050e39aa06fcaad018f0e441688bdc81231edc82987b5202a043c86990ef216d01de5568005165201dc5ee8aad001603041ac8bec80ef0e4455640258b1a4652011ccaf00220af4033401d80220e140334015803a03bc00e801502661d0200ec731002a092c00e80250592008c4a04025803a0b02011c8bb0d5a225a00ec01520fa0e4444d8391115600741c883d1018e005412585c91702157c43188e50b5221fc8ad888e803b0f440ae8b81002a0e44125813f10fd0056011801517021cc406f401581be0ce409880230ac2063438b801510ae216409f924310921fd480a8cdf0756214429890570ad2208c081884a802b008c070827f01be0ce401180e11262134c09880770b9a009400a801d0122) (ReplayFast.packedGroup 6 0xc3c18344798d1a07fc14580008823271420844459996078467d4411829e09cc0088509088a17e42378ccb082208d2237c45b08ee11a63908d7e88b71c846684445860e10941398721061d10460a08fd2861f35fc66880370c9a11dc22e830583560002139c399060a0c1c139829719a10c16284838f122d09ce1838297019b328c2898cc0807314ec01c80430a8e0334121421199fe0784668403984e6004429d854508a61c3c01c82110a120c0c00d841117b108461398011042109ce29d854504e6114a108c53b0a8a114c387803904220ea4181c30519fe0c0c6b64305860a0c3c67a4211807214ec2a2844f0a923f1410885d90401084610a84f7042110fe000881f048b10940bccca71a3e345467680a103c205e20a7c14f09d6002a100c391000a0e5c5ed414f8b2e15142c4853b09261254227844d048a080205fc43b017e053c40581d6820f1ccc083443b863e1f7c0eb441d896e12e420e86b90d4d10e668f82931a0109fe13f853904ce09ac6c682971b9510de399800a886710c42158e44884f1dac75744119a2a33b42898d2488071c8478344019e920a4c7ca439f8a921514287839e83f335dc14981f887f30fe414682931e610fe67bc82871e950fde6df828d1b9507e60fc8d7687d339241458f7882eb1894026817487b70f6c71b82971ef50f6e146828b1c9d0a467be82871ea109fe13f8e3f05223cfa1d4c01b15450de60898a2686d70a3479141ed9c1e381415d8e1e83af006c3998bdf00361ccc0eb873117b5075e00d8733154600143568b268203116c26183a901ee0bcc0f692690a6a129a00dc0df072204041c88aaf003629740eb80f112ee0e3c06d41d780360e4452e83ad255606ee3fa92431ea614b4856401b8722006c54f81bb155616a43d18a7283771cc406f401b81be0e445578391003604063988aaa80370e4400d8aa7069a25dc0808aa11fba04bc7f641018722006c553834d12ee0de406d401b87222abc3988aab072206741f48101003625da080c10103fa37cc0eb81ba8037006c1e8836b01d63f741cd436b87222a949548801141e134c8a78a72803717340ce801b07220f441d5836b15523e8c3fa901507ee2a847ee8fed0202086c38293350a1e03121b5c7590a12159c89a87090e0e0f6c1b584f487ef1c64394872b0df21a4c2f543eb8e62002a1f4c3d107920e6a1f3cbb7004d0f8e0c183ad07aa29c43da87b70b06405482984df0e510e162a583ea86ff4ca41f442e785ce0fe20fdc38503f5008e01880228543089c1bf40e781ce0a82173c2e700350f66816801a8787326459643af8a9a0eba13ac2e704e9072607b869f03910d5e2c68356877f30e41c88ae0876309746e743a38d8608721cfc071004d0e4e1cb8ad282af3ecc0ab875a870b0f441d483ab14dd0b660028a7885af402c3b782d705b200242f0827086ff02b4034802686e30ce41bb436798f631f42d1435f8a762b6219ec2dd06310cbe0ca87050aee21ea195c70503190c06601800515650be64e3800512f90bce08787f50efe1f6c7d685291b150bbe19982ee82f70064006851d0aee05ea119cadf15aa2b6c1198ad68397072c1cf91fc85d327f412b42d58b9212ba168c39115810b3e1c88ab0859b189c95792c706550b0655083911799066e6128391159903060608adb06fa2b32060c391018101de03b800a832f18940ba40ff91b63ea41e5407780ee036a06cc3a10c2d03061c38c2480ef13cc3b8807701824c3c32b8a2281831dc4361924a80ef1dc427982250336065c36182c080b3075c94240478c4a05d406b402987320e3c1c28ac28047182c2168058802b16f420184e708c203fc8ef85c90416011c00a9250801701dc06c82cd0016008c536400b80ee036400580c1059a2c1437f83bf059e27c401489890e2e16a419f92b321f21b542af835f15f203ac7da8ae6859f0b3403b80d9001603041b88b0480472c1401189f10ac2002c5d442cd85a201de9a78076850b0a141fb42c3850a0cf2033c2c300cd0b2e9528066858f0f9c03340118022019a11fc285047d0af61428a8e854f0a1446b42a5850a1642151c28513650a863508066853b0f0c033429b8762019a0d9c28503650a6623c8066828f0a140a3427b850a480a13bc285173109d614290b084e70a148344259850a4c52123c285227d09161428d3284830a14666423b850a332211cc285048908be1428fe684270a143f5420d850a19c2101c68100cd0806153806683ff0a8c03341e78472019a0e8c2a100cd06be152806681bb037403341ab8532019a0d4c29d00cd069614d806682ff09d403340d581aa019a0bac285048105ce14282ca82570a1416640fb850a0b3a079c28504f5039e33f806681b70b1c03340d78d0e019a068c28501cd031e3428066812308ec033408981a2019a041c27300cd01de06c807702260b4a040cafd0722315a03bc07f01b2293403b808306020e445828a4d143602040448a6d040e3fb4117408983060eb438b83910ade171c5058353071e019c06d80c105ba06bc8528af90122055427283190472282c1a98183075a1c5c1c882f305c206bc3e380c115f21a4c382819901f61d6a040c3910101020e03b80d9143601fc62f8add018e020c06082e11415020e38b82f30b8e1c140418c570a1216e441a86f3190a02242c38fd50352)) (q (ReplayFast.packedGroup 6 0x15646b4903f12fe208c94082090e6e260406284c3130500ce1c68007001f400c00d400787220df44bd40018a12003c10780390076000409b92e7149d000601d81d10d4a00041af8239000d0006284803b010204e40e88033007240242cb858901220a3400080e304b2124a048c03b10da1a94019800f0a1200e48048d7b1ad6360c64e8cfb085a069c52340818076074404082c900760744019800f0a121fbc21386aa810308e409a403b8066003c28480392012020428485970b12126c2fc86cd046a33046658471198900ce361812b03fd003e21b8033001e00a40ff400f806607fc048800f009206cc01d803303fe142401c90090b36166400083771f5e0a2c66080c919450246019819703fd00ee019817503fd00ce284850f006600ec04880330a1200e480485970b1203ec189811d093609cc0a7872119a2084408b8d7e829f0044284803920120c4c16e872119a235b41088d7f08ee039208ec091044a01240e8828d00023e9c058811d04f60e7c094829e823b02c47d381d1009208942f4822f050a0e7a07dc50901f63ebc01941078722298c5748b5f15c903ee18180cd83ae037a064c51319a102460198509007240240488faf060d0246284850f00770134188817c806700cc6b08d6b0a1200e48048d7b0b2e162407d849b0a8e152401d80011f4e0d0c69f83250122111490c8ab4812306ac2a3853b058500ee6b08ccb0a1200e48048d7b0b2e162424d859b0b3209b41b183771a3e09bc11a8d81185610a46c186c9185900ce07d80c900664cac01c80070c7a1b2420940339f4e000412285990b360ddc2cb85890a1200e4804849b012200cc01d8cc08067004428480392012033408b8cf91abe359c0198106822f004423b8ad506fa2b1a066c509007240241c881e119f233cc1b182a88123024431482f5258d032606485470b2e16242848039201203ec24d853b058603349958509007240242cd8599035600041bb811707e60fbc22d80a1002204744f0875120164bac1b187211ac5033699585090072402423440c98b2e16242848039201203ec24d859b0b3203240488629145e09ec7d282f500020ddc0668cc119f2357c6b3803302f1041e1b18270819b004401d84770a8e15241a1810719ea35740f080cc820f03941c881e117fa33bc1928cf281cb29f456a8349156d00ee00885091972328c65a803b06c60aa41c882708193165c2c485090072402407d849b0b3616641af80c9035600041bb80e5198232e46518cb506ce0d8c0d3828281cb03ec2cb85890a1200e4804849b0192024436f859b0b3206ac1bb80010a8e15241a1810701ca33e464a81a71acd03960d58001002211dc0728509029e29f456a8ab700f60d24647414f872216d40ad8bfd0a2e2dfa083c58900220d7c2cb85090072402424d810708ee27ac1c88a3a820f357c64a8d3b1ace0d8c12f8a0681930d7c2a385490686166c2cc85970b12041c0a7815d064a032414b8ca3034e0d9a064c509007240244f18a25124a0324660415d852e32e20a7c2971969041e14b8cac81f7041c0e88049044a166c2cc850f0a8a15241bb80fb1f4e02c42f4802704f6051c038410783a21a942a3853b020e08e438941358a8e14ec3528712820f041c00086a50a1200e4804813506be053c6bd8d6b19f635846c18c9d085a069c1b18a2c829f0a340e8413583a247c418e8240820f074402482251f4e02c4140823b0bd209ec1cf40fb8b3616643df8376812316242cd8509007240242cc8597093609cc0d5800106ee024423787210422358c066c363158d024628484451ac20c1c1b18aca807300e43b880110a12445c2cb85890c5a057448a82cb05a500e601c80fb012200440668311062e01340a78425044a166c2cc85470a9207440d581ff00020ddc08381350686045c6b58d61199634fc1b1832517e22da411a825f0896327209ac5090a1e151429d863d1a4e334c35a82d3243e113c0a1912902ed045e3908d7f01ca3342083c5450a761134229814101f600447e940fb8a7600e406683170622045c30f8274819b033431481df054a077c06681350a76151422784530c52053c36580fb12a6050c653829708f2347a07dc53b0a8a04d422784530d96077c0a7810701f50916146828b1995041e08381431a3e0a5c65341df819a47c40d580110a9204d47e2853b0a8a113c00081ff048a050c87e4135938a04d20bcc36303c209c209ac0cd0c5209ec1828039019a0c4c0a791f10b32166c136837700220bd42128135196a32e463c8ca31982332c1b1803b04e20e440ef8c1f02f211c423682d7027a2d4216bc0730a0646fc3d9875c84e3004416b41358b361664136837700220bd4050830f19f235ec6b38d5f03c200cc332836304e22b0c53b879706a604d2187c59b0b3209b41bb801105ea00dc072844519f635ac6b0836305af2b0c53b835306924b7c16b876281cb00dc23b845d0c990336066814f0a8a14ec35281d108a604dc07240cd829e142406685f90a76151420884530c3e113c365830f1afe334423b84791b0d0c3e0668509041e14ec2a28411089e114c365814f061e11f4139843e88fb187c23c430fa3de1c8466540cd8a76151420884530c3e113c0a784250d960c3c066814f0a76151420884530c3e113c365847904e6004421fc1ab087d0c3e668847904e6) (ReplayFast.packedGroup 6 0x3ce21b89fa81a710dc1e740af886e2f7a037c43718b901b621b8c288053024c02f81568043473c134815a800f10dc0d98391000d004e3b880d3004202bc0258a270d92034c010804b002604dc09c8437001e16542cd80e300520ce4036806f1f561c442b491c90875008621b86c301e6034a009c6c3044a08a40098021044e034c2cf821d09121b2435c8147050a12e40cb815f11a903ce0798a1081a710dc06980f389e605ca069c43701a61dc40b986c90d860e8c1238499001e16242de818501e60af40b78178830b003c87b821302f103ce3b881f90816061421b800f0d861b240b980f3011a09fa079c437001e0e8c11486c319561b2435c817304e209e4079827d02de0a8c0bc416f827a05ba0bcc539040a0a4c0bc42058a72034414b82051b1909f638282dd068e214a13cc43704f200a2138c22914a209f41d091cb02ee0b7417282a3220e02ca106c6c3103507e62b9931081a7123424781f904e2034c3b88139041a1aa213bc22724260d1c34e41f9886e05cc0fc82770073142401c900884ef123c09c843883f3123c240848d202e168c15b827703f210dc15b827703ae172c086838912ba339c1498cd68537191c937800e850710dc17b4281886e2b7c0028c5c845710dc7e4421b85be13ba0fbc43702e606aa0e9c4510035072621b8ac90722308205fc70b074218ac05f41c19dfe3e144358e8c82fb0ca400d410788c2449c00d40fb8b764cda00dc01b020e0e44573401b81f6041c398801a81f7041c1c880fa82db10dc1e5416986a601d41f14107886e041c3988c3e820f10dc0b48ad30536298c3568c4080370e440b48ae902fa006c55a86ff074e0cfc2ac81c109c62b8a00dc43702d205f41c88ae90e2e2264382900314c6074c2718d6900662b8c0aa816d020e3e8c40381c90d261fd436f801b2556063407586c70eb5074e21b839115d205f48018a6302d215f44f481bb8d32003a0bec43707220b5c1d44169886e0a0461e40fb86fa2b1202dc9cd11c5006e21b83be802b10dc10d400f850610dc0be80fb07222a1c1d5800f057e00544b98da701e206ea00ac437050605f407d8391150e003c15f83ab058a2a1402d8a81002a277411581d3071a29dc00d838f0de60a7202dc43701f60e44542800f057e0a0c543817d0b4a15645af8fa32272456c349869f0fea29dc1648a7f255603ac16987f3064615141c282dd0035005621b80fb07222a1400782bf05062a1c0be82c5002a29f42d38101227229fc53b84e700b61fd41c585df14f5016e955854320fe03ac34982c9097206540b4858b00b61d6a00ac43701f60e44542800f057e2a1c16281f70fea0ee49558a7701ee005453f41f7886e0a0c0be80fb07220b1402988d314f5003e21b80fb07222a1c00782c90dfe0eac141817d058a1f8c5b189d3071a156441e89dd00362a0481f856304122684940400f81f607dc1c6800e85b315141c240fb886e0a0c07d8b0b14f205f43568b8685071cc421b8a0a83ef10dc14181f706fa29e214dc43705350b5e21b838d07250b4e1d6857d07a90b2621b8a7507222daa161c43715aa001417f41f98272340a0cbc1f907f2128c0cb4185886e06120b3c18f02ce0712154c4370e6d0a9671782971ed90a7e38b81c8853730f40028ad285230e440028c4e85072dc41c88a76800f001c4c3428187222b9213ac4250a9d0046139801105a509ce21b817281030e6c1938080835b064c51881c48257202c095415f82be06b2138c73302e509be01b847713c2183c3328ffe81c7038c6e9826f08ae3702137c2690809086678082191b61098e6f68de708ee3642065c0a10056032c97640ad86e6328201dc03f015a00ea10ac13702e501de10a80770435096e3c480b284b32bb41c8857e848b0fa414b828d1c6909067a28dc684770b8c0134239863e1f7c06642359bb60a3c6c940e39ba6099c071422f95d62bc426580db130108b647d86d9184908461168ac704222b0c56886ff0642257c1d48cdf13a60cfc41e89e50ab2157c81f8acb158a4b240b8897b09f2002a116c22d159615641088ad10642257c8c9422d84222b0c5678ad10dfe0c844af838d13a6075c10489e484231ccc567420f93ce001452041df81f6267400281de83c3005c00c920105e1077e1248ab2830b0e641ca83a881bf0c640c280de82fb2e0c1c88a8280df01bc0368bf72425053e0be814e836706cc4e3897d1396077c356899283930f040e441df85f206ce39889c8834f0f9420e419785220a341498f3682ef061418c81d682bf05dc068815f07ed05f60be8f6504b637d20bec269076105e6134825d1ba905de1498287045a06b41348dde82eb375412e8e0282bf098c1b5414f829e3d0a0aec6c526a5056e1318ec0829f3c9c1318dc2800f001c4c541358b162cca095c31b03ad047626881250ebe1fec96441179b5209ac76640fb85b22e0a071c26104d636f2068cf2d1e9a098c6e540c981620342040c381072e2b0a01dc05f004d001e2d4839107a217340038967042e2cfc89c8b51007625e40408091871a006a040cb5d1fc201040aa908f05ba208c5b7880700c61b7c0058af3065500ee1c6901900361af441140338aee1c140af819526a64aec16e833d16de010c13d80630535001e003803307220f442e6884512f2259c1d3838d19be464c00d883d0abe)))) (q (q (q (ReplayFast.packedGroup 6 0x136c23080d723be0ba46e786b921ee00a209fc13f072a157c01187e3072904fe09f8359071104fe2128391027d083e1c8805705220be42af87430605079e262918c80ab0fac0f3805503ef0e4414041e7872201541f5830103ce083a02ac3eb072207dc169805506b20b220fbc39103ee0e240af835900dd07de1c887ff0fea043c0fb86ad21b60c920fbc56100461f8c1c241ed877a0eec1c241e785c2003a0f1c4e90035065e1c486ad0649063613c84d1050905d626984cf05fd05be22883b082930524069407b80f6003a0adc1950e0a06e43e2803302e60d120a4c2dd02e504fe00d86ad0b52157c86e87f5032e369c09dc003000d04de0f1800e826313ac1e2412983224c947d5902900820f92079c5cd055103463d1800e819315d400d409582ea0342025c2250c3e193c1b6402394be0e440ad401380aa0e444ed400381b61b0c36486cd0026012c0018137027a197a001c0c91f4e036c02580130d9a1b24361811300060a94011813d02623c6a011c4510036008c14b82211f29000e0648fa701b6012c00986cd0d921ae436180030036114409e812d012a03cc70e84731e2d03ce14b81ec812b004c361804b2496036c1c7839904f1000e0648fa701b61b0c02586c90d72025400182971f2e079c7b7812d05763a7204ac42501b6032411f824700261b0c025924b0d9a1b2435c8431085e10a409d813d025a09ec25c85e90c52294404a8e010e6206346a8815502520bfc07985f88253109412c84c100ad032606d80130d86012c36686c902de14e409f8451003610c4214813a80971b0c06d877100261b24007827f0026036c361877102dd004e36686c90d721b0c06d81290292004c0fb804b019107de36180db0d721b24366812902921dc45024149842a02f4228801b044607dc3f781490005088e10a8451003602f411187ef0006377414682208447114400d840104420a4c12042218f963e420fbc1f7086210a46e282931bf107de0f382931e8e3d3c6e484d51cdd079e701842b1f25052621884291bf20a346ed413b9b260a5c6fc4023800604ec6ca80231c8504ee21984291b2504e672b8ed1056a3b0a09bc451046a006a079c5a52099015e17b839115ed015610780f2806313ac00d402d95ea1032001c00304e61dc4016813b026e04e4228801b006201542158f1480ab000c139802d027604e478c4031800609cc0168137027236da016c00304e600b46cb813d1c3500b60168e371f4e0f2c718402d80061dc413683db138a365c0168e4708a20152016c00303ce09ca001c1d1035638dc01680031c1200c46cb80430486179c3e281f6806306ac0e88e3700063824052802d0dce39141f0822103fe393c02b8031044638ec1b192eb0f2e1cf40a48e0b26560ee2111c1d100060bbc70441f7855a38c20f3c1431c35000e01686e703a2088c00881d100061b34723400383a200b4373822303ce38c40ff8e4f1c8a183c0d58e370cca11c433d8813102e402c7fa87ad1b2e010c02f81f701264bac212800307e9088e099812d1c8e11446cb80558866006a016c1d1055638c40f3802d1c1204bc70d402d83a20aac71882f5035638dc11081ff1c9e029417e8e3b06c64bac3cb87a10e42394c9958e0b0292088c16d83210bc61ebc1278d9700aa00b439e42fd83a20bbe1558e31035638dc17786d10c7e0ad472842ab8356074415541f783a206ac71b82ad077e38220f3c27303a207dc71b81e705df0f3c72041e784e607440fb8e3703fe393c112800705de38ec1b1872107a2394c3cb932b25d6382c04d80ed05fa382406680691bee079c1f342ef84e60bbc0f383cc87a31e8411087211ca64cac70582fd0292088c16d83210bc61ebc659824f1b2e382402a802d014a1cf21e7c2b3056239448fd8e08879b09cc0e881ff1c9e19a41dcc7211ca50aae71b82ad1c120aac1dc43cb9c7a097e12f800e877f0d841dcce4110d6386a1d8c42d003506ee0ff84968367105c00d400787d606cc1c889871316001c85788010f7a06ea1d6c56d00350c0e181839114cd0ea60b890e284e3065c06d8270874f010c3e287e90bce0adc121439f8c0e183440b880d0c91091657d8391060908d612283db085210c411a8df8852310dc1484215886e08520e5c43703950e6e21b91fe80ef10dc03b4259886e0962116c4370459077e21b81de841f10dc107415d886e0572072c43701c906ce21b81b2840310dc1004301886e0c02119c437046503fe21b80fe833710dc0cd424b886e092a1cac4370f910b0621b82c0818310dc060401d886e00721c9c43711450bfe21b82fe83f710dc0fd4389886e2d2a1c2c43714dd0e0621b8b1286d710dc4ad4081886e02021b3c4371f750d7e21b9156842f10dc10b4343886e2e0a19ec43711290ca621b88b8864f10dc49f4325886e301a191c43712010c7e21b8c4a863710dc5fe430f886e311a183c43715ad0c1621b8c52860710dc5a142f9886e2ffa17bc437189d0bc621b8c5885bf10dc62a42d7886e2902169c43714410b2621b8a44858b10dc56142bf886e2fba15ec437183d0a8e21b8a2a853b10dc48d4285886e2b6a13ec437156509e621b8ad484e310dc4be4213886e279a102c43715bd065e21b8adc830b10dc5ed4179886e251a0b9c4370799057e21b8b4682b710dc5974157886e2cda0a3c437164d) (ReplayFast.packedGroup 6 0x115400d4129889a006a090c4d700350446270801a821f110400d410d8886006a07bc3fd003503ce21e801a81df196c00d40e187fe006a06dc6530035034e224801a818b111c00d4085810a006a043c0870035022e045801a8187159c00d40af8836006a04cc419003502362b9801a80ff0c6c1c88ab680f70b4c1c889e280df0af41c88ac680db0a8c1c889e480ab0b3c15f405385f20e4455c404d8c460c7a025c2d1064900ce5be806c804b0384191402381de0a72009c2b70331000e1c880550006004c1cb814680270e4402a8003018a008c00180550026231c41a86f307d6009418183f105520e64073804a80270fac1c880550006057c01980130ffe1fe482985610652009418180230a22056436f83870e0a055c16e83f1063a47248e5804d004e0d1c1c2850f1fe64cd41ce801b067e14dc03d8b52806715dc1c883eb00aa000c0af8053118e15642d580250606008c7d187f71f7e031401982dd16de20a418b84d906560aa406182a701cd014e8e880228053059c013400387d6000c1c8806f07d60e440018327004601fc0ca80db005202348e882df0ab6006c029800a811b000c1f58391011900a600183eb072200a4046c397030900a6011807f0aee1c141e083eb0722000c193819501b617240e68055001607a43f080290dbe0cac363864f0caa1acc069808d169900a601180db07d60e44001832700fe065400580530036474416f85b100aa0bac28c830f02aa118426d902926a6477c0ad40038d5a008c03f819501b60fac1c88179072e02bc00180530551000e1f5807f00460e441cb80af23a200a47d187f5021e1c1400d8003000e03c4211811105ba01b2001c00301e501fe1f580db039a1714011839101ee0b5c0378183078244bc3bd8783107e16dc1cb92930e2e3f7c0c286930a5e01fc3a784590f9a006c04c82df0d9220d204cc07b013103de1c880f7021a425c09b80ae821b0e4435682c881ef002c01180db00aa0e4435682c921722c240b0839d039603ac0038ff311c60d3c0cf825281b700941c883eb00ae1ab418240d390f6052442940bf8a8a48aa046c59d08ce096a02ac3eb0402008c80180050181014e27087590e0a15cc32d821b170a200a012c023093e0fac02a802500a602340864053804a0fac0118053011b001401d4053804a0e7402a800701ea0fac24f8391042e02fc65d8e6309960232012c00b00aa001c1f58391004a034c10b86b900a5034e012800b00aa001c07a83eb00460e4400282811fba1a7c11686b91d2d0096012805507d6127c086800501a607c406d864b06ea030206dc023001a005c034837e81a70fac1c88055093e0434140869f000a008c0ce800b000e03d44208fed0a36167c0cd822d02161c6423d8415106e20ec1618fbf0fb60e0c25280d7003613ac14c8a2305be0fb40908fc305ad0096012805b8d72002a012c5a100aa0fac24f8023004a005410b800501a6283406d805b0459036e1f58055004a085c00a839105021a7c1418005004606542ce87150b2616642c6800b000e03d48f2841510760b0c3ed84a5003615d491f80c10e36082c1fd813081a70fac02a8025042e0014011803b87920302012c5a10b3a1c542c6800b00aa001c07a83eb093e008c1c880d3073a036c08692dd263600141408fed0d3e479420a819b106e20ec1618fbf0fb60e0c25280d7003613ac1658299004a00ec16f83ed02420b5c2ba912881b7008c1ad80bf80aa001c07a83eb093e0e44734869f017e0e02069c00b00aa001c1f5849f00460e44420810d00a703d4734869f00de132c029405b8402016c81840c5870e055a02ac055001502360af829f00dd01561cc80da80530e4416f82f1000a1ab4463402380161cc4011808d018a00142d58029000e0ae41c240538d9a398a011c08d0722031400283290b56008c014805503da0e1488c86ff1dde0dec41e824b003640fc0298fa3118d03160468023005201541c88327072a01bc1de812910761e7400786f7000e158c100408d80520e440e680f7018a001c069818b077607bc3c1883f011a01bc094c69f181902361dd81cd005203dc0c581ef001601541c8877920be0bcc14f801b036a023444e831e81a700a41c8829f064903160148391053e0c94014829f07220eec05fd0f900dd00a6005802900361cc405f8057052209143568302817f01541c880bf03ca034c0cb81e5001e09241dd80c4817f01540078023049202fc06981ed018b105c270865b11922c5410b87af1db102fe02a841709c21d642ba83910506196c34a8b15018a011400f850f017e0f5a011c3910602008a014c3eb005207dc1c8806f064a0e142af90748053109402a839107d6083c09f80050052156c16f84e3040100a6014816d001604fc1c8830100aa0a0c0018399077a0644002842522320e5c41b883b03ae3efc3af8d690252077c271815d1f560b7c0aa81f31a0a0b0c26d846123460b1a0efc00b072e075c2db80550722000c002842509c6057416f81551a0a430416183ed01ae2f22094c16d03b2015400583910506000c0038191000a10940ef83430aee138c10a812903e90856212839103e621dc16184db08c2035c5e484b70aa24aba0efc16d1ad200ec01f8409104900a61cc8391027e0c041de911910761d7c00582830006001c00284250686077c03c88770586)) (q (ReplayFast.packedGroup 6 0x1e343ab81df04c6033c04e8d9b0f1e1cec6f685e70c3637ac102860d1bde1aec4b240a5806e37640d58dc1034a364401a81df1bda18440bc879f052a08dc6d282f502d600440528def0cc202a46f382630cf6205c40c8ff50eae1fb40678511013a481c6cd85e70c363f9407140a98c4e147c90340a59746324c64781f30d76038c1028ccf067609d40bd8102806f077c6f68665051a00dc6e0861103b602943cb879b1fd21cec3cf8da509223f1a053c70f1bd50296076803703be37b4146826d014e03ac05282ad056207c49758dcd1bca087c100835d0666006418a88b4814f366c053836103ca3792053c26d03be00dc10e80bd1bda0a340bc8c8d19224bac05380a90e3e1c8c890858481db077c6f6826d051a05e46f08363000a4bac1b780ed1b3607964358db083b71c3c10281cf8d9a002a01bc1df1bda0a340e881cf1bce098c01b41cf839e077c6f6828d03a23644314866500a23f1c6d2882b0cd237820e7c46b006e379c028866908d600dc6f3805103be37b414681d11b2218a4112866504da37841b1882b000a369418b851f2302076c2f981ce806f077c6f6828d03a23644050803708ba07943f687510a22402c7d781f725d5077e361800a80d3370414381af1b2209b43c6875703be11ac1d1920f23c237bc0f882b3055e37946e680690666095a102cde91bd6379c21481d284030d741b083631bca1ff46f041fb8e4237c20fbc3631bc107ce359800a83e3366c6ec82b51bdd07be398818c8007000c138418d80060632065c003019507b6001822e81cb000c07241e9800608ca0c0c0030301079600189e083bf000c14441d780060cf20b1c00302c5033e00180ce83ab000c55d41cd80060c1a0e5c00313dd0726001827c836f000c48b41b58006084a0cfc0030409066e0018b02822303bc0888158825302340944199899206620c1c01502c1022e064856b026100fe045803e82b7154c0db801a818b34f41b64087811e006a01fc087004d00f60058731007e00f40d78043005e3a8201fc4bf001600fc0ad80030e620c1c00180570302003c044c5a90f46014c7ee8054807b1a4c005803f0e6203bc349800b007e06bc0d281d1007a339c6728e83055e060c73d40639d3e39cc1348da0805f002c0e881a5007a3a7c0178431007e368201ec00b007a134c02b915902e900fe25f803f0336024c03284ba807b19840cf8ce319c239bc740803d055e3a6473c80631b3e0f7c1328e8e80c7089c06280630f5e02243f4419f8c5e0e7a02ec00b00861324262819f005e1cc40da402f83a206946748ceb1d3e39cc74286070cca19ec40b8fe9101a00bc02e8da11cfa060e11380630f5e20540c187c4836b132c001869f1605067e0e880431d3a39c400782671d21066e269873100ad066626980568317026400d41899da23c7c12e8ede830f000c142418584920e2201ec61108e200f207dc0fb05510586020816083070324044835482df023400d416786c20012081c0af1462006a020c1671dce0104081828b138a3864352816f091e1b0c8f7404180823c64021c6c9001501060ff8f1b03a238640b38ee700823c4c001826e8083060c00780431a323bfc1308edb00c6002c09d8093011e0314020418383a238646da81831cc63bfc0c28f1904d6003a0c2cfdb04be3b6a0b7cf191b6a05bc789418381d604540034167801604ec0b081450355058600586c91e323b2c00782671dfd02fe0018278816b100c7814089807e06541a3808f011101be78887211e1901b600181fa80ab0df400240418f5e06541d3403387660dbc002402381de002a002c00507d6066c0c1800f0066158492188010f7a1a62002c00507d6066a002c06d02f201bc00285cd058a058402a81790322008c0c28155016a1b7c403818b030e010205ac7050aee0cac007800b01de1b1c2698079078501be00182c50b9a058402a802302ae3f82011c1890b9a05e4011818b23a20b04037815708bd01be0c4802303164744020c005058a0e341604023801606642e581790312060c2ac92431002283c3fc90cf0fea40541c88705004600cc1c68717058224b4020836b016a0d3439584d309a20724349808b00de0f948ac40b5806605e41c8855900e60dac1a681230e5607240758693017e45640de816700dd0106382857700462d7405a8041073a0ed4395869f039106660bc81890e0a15dc2e6815716ba055402086e5100e0b0436f82b70656002c07786c709a6024c68c8a30831317340c48054832f1b34008415d801603bc0ae418b8c822b2a0c4c1610305061e2b583a8830b15dc87140d781ae002a0c1c003058905e609d800a81f303e401341778c4e04c20b3c40f11ba06ca0b0c19b07220e34108411386a60e940c482490662044a0afc0ef0c9e0cb20aec111036604a20adc1b30975056604681b30035044e1a5818700ea3b72049c1130125023e089808e8213044c084410b8226042a03ec11300f9055e08982168023044c0084015822600520a2c11304e5001e0a28006810b02140034097812e001a0a3c4f3000d050e0a18006826704cc003412f825e001a09ec13d000d05060a08006827f081c00340fd81fa001a07cc0f9000d02260448006825b04b4003402180e60082065c28f019503fe0ea80fe826f0a3c97640df82ee037a049c425012504c6212840a8037) (ReplayFast.packedGroup 6 0x4d417340118002445c5a280038002445c379800f07d600440ff8003036a00540c68075008247a40d0401187d6000400791170de600440bc801503fe02d2008c62b00a227b488b8353069201ec41a80ef0551001e35890a480030fac000813b0551000600c8015035607fc00c81d1000e0adc00080510c5607e401c822500fa023c0868a3110360e8495c86b901f50006002800100663624189831100de0f4c1b080e90369000600780510c5607e40028039000200440098daf00f209ac00e83631dd2043c588401d9cba0454709401380a218ac0fc82b7007208941898311251e04c40b9801300b20dca009c02d015e01c4259855680230adc1128011003a20240b68173033a214c009855706260f940af87128003385478180011dc500660e8801f004e034c08680190c56014404582250016011c24c8a1108c6119401f815306260b9a00fc3eb003e0aa2013c62b00a20824098401f8c560144045801f026205c40df81c50322055c09d401f8062014402380190c56022c0e886c909321194112801b015e00a200cc62b00a21634242848b0b7a04c400c81ab003e1ae4315805101164ae411286c90742006c0c585530166071499586dc803f00640d5858d090a123424585bd027618ac02881310b1e162c04582b70072089407986b92572007c1d080bb0aae063c01f401fa5720e8425a855703221b0200cc5bb0551001e028862b0072089400c801f011607440d580070b16163c1ab85bd228a0c4416e81311ad20adc9098027017600ac01f85550359009e43581c303220d7a003c1ab003e35a431580510116001c00c82b7007208940ee80270092064c027873102ae07641bb8313062214940e28131007d013e0088006809318ac028808b044a009c0c981c7007e3d5c098401f803e001c00c81d103fe06ac008873100a218ac00a8049026216f493b86cd0332060a024c6b9257208940188a1100820ddc364831305ca0b74059818b03420d0408c811b1966381200fc0070032014403e808f021a018402f81d103fe06ac508837506ee0b740088731002a0d9a003c049000e051c0054007812e006415b80510c5608940ff81ab003e28441bb802b000e0b7402785bb0b7a04c4057807700a218ac01c8064809f28441bb82dd05ca0894028802b056e18ac01c83c70842013c032c08b1a91013e508800700ee04fc1af40498266025c02481ff1421012600c8051044a01240d5837506e20b8c07c8148809303f40d5835e80570dc4942823a803f050401582b700a218ac112801f067201840328048803f014400c801e8093025c1128a1104060362015c01900a218ac1128131010a0ce400fc097044a04f409681ab06be4a1405640198032007c0054019805600640e8820c803300ac31582250416006404c85a10b1a0adc0288039055205f41d683af01b6040c2ab815b010d00ae00c803103c60aa200cc5a100a218ac1128131001e0064005873106a2007c03c81990d9a08f200cc62b00a204c40058019003f025c0a3820c8033082403e4001809e19dc13680bd043a002403383130002006406540018056000433b826d017a0874050828f003e1e643ab80cf08ee01241b092cd0009012618986e71f05007e33b826d017a0874189813700330d743d34001822a046c36b867704da02f410e831300020284147839d066a0704024813706ba3f8c17687fd0032007c19b806910d639dc1578e9324161c4416a40699cbe3b5c08582af09623c12024c11502360e740e0831300561e643ab80cf08ee01243738efc80930c4c373804880cf09b4004806706c60014065836f001204541ce811b032e0702033c06702f2045404d406784da0dbc0b38f7e809f09b40048067009e0dbc002836306c23dfa027c04f00d1026e778886b1d0d01a606583630e423e02033c00900ce032c08d872100161b347c5404f8e42013a033c00906c21c847c3804f00ce3a5415a82ad1f1a2d847b14067825e3c1a027c1151d2a21ac7834049828621ac08a8e8a801300246f88037009e07fc024404f806e00246f88dc1061a002c095804f1bb2019c6f680c7035e1afc6c88deb006a01a48cd4067801207ea027c0091be200dc0d480498e4237b201bc14502f100260bc81df1bda00dc6ec800905260a5c6e08d91009202c41bc4009806e37640d58dc1014a1e343ab81a51b2200d40ef8ded009e033c04e8008809f11d40e78de88013077c6f680a50f1600dc6ec81ab1b82013c6d2830b0e461c7c3c7873b0f1a1d5c3b381a51b2200d430886df02f2323464880cf0012028c04f816502c61f442c2855d0fca1d7c0918515097e35941f6820503e637ba027c0a50f1a1d5c3c2876f006e37640d58dc1034a364401a822902f2324c64780a90c4e013c28f82751f8e03b42358de102d6033c04d8009013a366c053835d02fe0b6c3678067011a0e8404c80db031620241eb81210211029e01b8dd9034a36440d58dc1006a02943c6875701523f1c23580cf013a366c3c7873b03be029c6f640a982aa02943c7873b0f1a40ac3ab87850ede00dc6ec81ab1b8206946c8803503be37b436f8c8d1922379c131864d0fda033c28880090146027c04e8d9b015203b46f0816b02f60d74053ccb71bde1834053417b85b61b4c39191c1130903b618a9206815300dc6ec81a51b2206ac6e08035014a))) (q (q (ReplayFast.packedGroup 6 0xc0ca81b30b92008c00281590e0a13bc02286170f560b32003c3eb000205e40cd81cb000e0e540b4800e800f0fac00081cb00220e240bc8015000d00460bc8113001d00361f58001001a015c0d981cf011a008c0028159008a05e400083eb0726073c010800d00ae01dc00885cb001e009c2ab87e90e0a0e240c283491eb900462878597034d0036001800107d6066c1d582ff02f21a7c4a585330039001e0458018800300042d480d08003000c003817900220e3c000807f00964b2438b87f50ff240548679053071a0334007800d0e5214c42958533036201ec82e81d50026001403c814c801b00441d5804a800f0df41c6838f001e003400380870027000c00885a90f4601fc025824d00a5003600885a90f460092003c02902f21734008800f019a00b40068157002a017c2bb81cf011e001c0718b79005d001e00180bd02f200440398c67023a283402680e5073a001a006c00f0062000c00781790026093c047800d002d00a600181790b9a00441c7800f019a08a4015802d0052005402d80330026095465981cf0976060c26881ec806717340bc8015001e00c63d781a28053000c066822902f21734008838f005600b4014800f0b5215dc03781cf005e00fc3d78175086a068c01080eb0372017c506805101bd00be001800f056e038c1289213014605d403c8c96805b015402c40118122000c00885cd02f20e3c1be8085009200b404c83190dbe1bcc0aa88070bf21d2c463402d800605e404281570092000416c81cf008605840ba812880230df4001800f02f201349648801141e13442e685a9003e0e1400880f12286091421a80730141007e38285cb033a006404e8065008e02ac00a83450aee047a00ec14b2525006e033806c8023000c1c2810100990016046815c8007016c00e803701ae073c1f58179001e00840c1801b00f2001487b80930c8a000a002c03701ae00140e7846b1b8e36546ff8dfd1bc600d433082fb0611000e0c8803701ae00140e78031043a284424b8179000643dc04981f5141a06e406f823900a2004404b401b839e05e41f5801d004200dc06b8043030606442e58005001e00c410e8a11020e0324016801b000607d400f8a0c805b00dc0e780050062035c24b80430aa21514079869d0461007e064803701ae00140e78031043a010c00d81b901be08e4028870b00e220e40de401d806e073c002803107d6010c0bc801f001e055c00e86c10302395c73282671cbd007601b80d7000a073c018821d02f201d46e880b70039007e01b80d7000a073c018821d1422125c1f58179001e007c93e819901ee00b40c3802f004e07f40fa8015037200cc06f402f82f20fac0e7927d00ae03d401b8005001e00c4021819b0d3e018a016c4cb0112073200fc1cf07d605e400f802d020e0df404584cb039900b61f5808302f1007e01b81cf000a003c06b80430062125c1f58179003e027c08381051fca134c03c818703360eac0168627080e024c04a814f0e42011c0c28dd6805b00dc0e7800501ae00c410e8a11013600b200fc03701ae00140e78031043a02dc02183eb02f20664001810b00d605ba00ec41f13a100161f5803703a2010c0e78179001e001400a801d024e004c310809f1fc9007601b8179000a005400f870500b606940d781d101aa03740218139007a20540078219214600741328c810071007e01b8179000a005402d81cf02c2003c0e880dd008600bc93e8199007a205412881d30bce07e400f403d806e05e4002801500b6073c0b0800f035e0744021846b0026062401e84a300b900be0938cb300250016030805b006e06bc02181cf02f211ac052927d000a06041cd80211cce0174017400580b6018405281910456064402d81cf00c2029493e8577001e02f40bc8041000a1ebc128801f06fa066403440058322016c01b800f034a06bc0e8804301c60df41c681b900fa017c06683d90472037c02786f101fe1c2c95c800524620b1a052c037001e07440218cb30ce6038a030c05b006e035406e8705014a172c03080a710d60cbc1bf850f0541029e0e7817924fa01941be804080c3010c1958195006e035406e8fab20520064339806115ea0f72052c19500b600dc0d781cf02f211ac1cd8021014a3eac38e927d007a060402e40a5806e003c0e880430736068a041c4d30115016602c808281470324037803f031501a603c8069024a01f4032875f00820e743dc87fb252e4aa41c4400b83de002a002c0c500090286088800a813f07ac005409d91b2001204dc20d001502661f88004812f0d740f0408f8746002a045c35d0181021e00580e7000902061ae8080810b400c002408386da001203ed0e5000901de875800a80eb4564005407186ba02e2037cd69000901a6650800480cf435c00240659fba0012030c35d0939017e0ec800480b3193c00540558caa002a028c3650009013e1b4800480930b74002404787920012020c157030e073414085a9057100e6071871104ed00ce1b28054806300040dd402d86fa0e3400280cd02fe0312015c17f000900a60418004804f01840c8808e8043055c0b0401f8c7a062a00ec1a10432099408b40199fda001200bc0170c69004e8e7802102a100463798176800702dc02f810a80031b9c00881ab03fe000488b80030c5601444f680c3268a1bcc15480ef0d72) (ReplayFast.packedGroup 3 0x2fc1c587f5202a067c5b181c9003e05e2002c00300020fac0c380bf000e05e40108191036601dc00291af0fea4054064819f00222d8c0e44005836600041f581870b92075c2ac81b7000a038406c400782f20fac0c140018086000c1f58179000e05d40e78001001e01e46e38dfb04ce0022000c003039e0fac0bc800702ea0084000800f001a0d241c4837d003d003600181cf07d605e40038175004200040cd83ab001a0e2401d8f84801b000c00783eb02f2001c0ba81cf064209243d78f5c800f00041f5819b0756001c1c48cdf001e20fc1a4909e800f000c1f581cf00020bfc0bc800d098a015c04680070023)) (q (ReplayFast.packedGroup 2 0x12000c0030002002c0bc4005800600040cf8007000a073434f81e90006000405f819f02f2079c3ed883b0e2e47941ce83b7003500160018001000e067c05f817907d6061c01080050716157c3fa87f70ff240547df90cf16c6072400490950a660a6c19586df05d6020437981b68013000c00083eb030e) (ReplayFast.packedGroup 0 0x1039e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27962 : (runProg 6 (evenMask 217) (s27962,get4 s27962 0) p27962).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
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
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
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
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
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
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1308 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1320 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1366 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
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
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1529 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1539 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1587 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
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
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1854 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2000 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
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
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2102 := (m.sepC 40 (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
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
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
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
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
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
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3934 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4237 := (m.poolC true [14, 55] [16] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4453 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4473 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4497 := (m.poolC true [26, 55] [16] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [28, 31] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [28, 31] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [28, 55] [16] 0 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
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
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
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
  have Z5717 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [40, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5989 := (m.poolC false [3, 27] [40] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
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
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 51] [40] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 54] [40] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 30] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6261 := (m.poolC false [15, 30] [40] 0 0 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6263 := (m.poolC false [15, 30] [46] 0 0 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6268 := (m.poolC false [15, 33] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6608 := (m.poolC false [30, 39] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [30, 57] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6640 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 15, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 27] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [15, 24, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [18, 24, 30] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [18, 30, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [18, 30, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h16 h23 h30 h56 h62 h64 h78 h84 h87 h88 h92 h124 h127 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u24 := (R u88 Z1201 88)
  have u94 := (R u30 Z1519 30)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u126 := (R u62 Z3158 62)
  have good : Claims4 f s27962 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3764,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z809,(R Z4933 u56 56),Z809,Z809⟩,⟨Z1772,Z5666,Z1772,Z1772⟩,⟨(R u113 Z2519 113),Z6872,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z165,(R (R Z4126 u78 78) u84 84),Z165,Z165⟩,⟨Z1093,(R (R Z5082 u78 78) u84 84),Z1093,Z1093⟩,⟨Z1976,(R Z5966 u16 16),Z1976,Z1976⟩,⟨Z2770,Z7102,Z2770,Z2770⟩⟩,⟨⟨Z335,Z4474,Z335,Z335⟩,⟨(R u30 Z1318 30),(R (R Z5183 u56 56) u78 78),(R u30 Z1318 30),(R u30 Z1318 30)⟩,⟨Z2101,(R Z6234 u16 16),Z2101,Z2101⟩,⟨(R u124 (R u107 Z3028 107) 124),(R (R Z7357 u16 16) u92 92),(R u124 (R u107 Z3028 107) 124),(R u124 (R u107 Z3028 107) 124)⟩⟩,⟨⟨(R u43 Z516 43),(R Z4760 u78 78),(R u43 Z516 43),(R u43 Z516 43)⟩,⟨(R u62 (R u30 Z1526 30) 62),(R Z5375 u84 84),(R u62 (R u30 Z1526 30) 62),(R u62 (R u30 Z1526 30) 62)⟩,⟨(R u45 Z2310 45),Z6658,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3465,(R Z7695 u92 92),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3833,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4992,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u107 Z1830 107),Z5710,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2553 113),Z6932,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u1 Z200 1),(R Z4168 u78 78),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u88 Z1133 88),(R Z5116 u78 78),(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨Z2000,Z6032,Z2000,Z2000⟩,⟨Z2816,Z7167,Z2816,Z2816⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z4520,(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨Z1360,(R Z5218 u56 56),Z1360,Z1360⟩,⟨Z2202,(R Z6280 u16 16),Z2202,Z2202⟩,⟨(R u62 (R u30 Z3176 30) 62),(R Z7392 u16 16),(R u62 (R u30 Z3176 30) 62),(R u62 (R u30 Z3176 30) 62)⟩⟩,⟨⟨Z559,(R (R Z4795 u56 56) u84 84),Z559,Z559⟩,⟨Z1575,Z5446,Z1575,Z1575⟩,⟨(R u109 Z2327 109),Z6745,(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3557⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3934,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z932 u84 84),Z5016,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1875,(R Z5760 u127 127),Z1875,Z1875⟩,⟨(R u113 Z2616 113),Z7011,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z258,Z4232,Z258,Z258⟩,⟨(R u23 Z1174 23),(R (R Z5137 u78 78) u127 127),(R u23 Z1174 23),(R u23 Z1174 23)⟩,⟨Z2050,Z6074,Z2050,Z2050⟩,⟨(R u128 Z2880 128),(R Z7293 u16 16),(R u128 Z2880 128),(R u128 Z2880 128)⟩⟩,⟨⟨(R u88 Z398 88),Z4572,(R u88 Z398 88),(R u88 Z398 88)⟩,⟨(R Z1409 u92 92),Z5269,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u107 Z2229 107),Z6406,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z3325,(R Z7451 u92 92),Z3325,Z3325⟩⟩,⟨⟨Z613,Z4860,Z613,Z613⟩,⟨(R u23 Z1592 23),(R Z5487 u127 127),(R u23 Z1592 23),(R u23 Z1592 23)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z6783 u92 92),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4048 u127 127),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z998,(R Z5063 u78 78),Z998,Z998⟩,⟨(R u109 Z1918 109),(R Z5792 u56 56),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u49 Z2682 49),(R Z7060 u16 16),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z295 u78 78),Z4331,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1284,(R Z5158 u78 78),Z1284,Z1284⟩,⟨Z2081,Z6150,Z2081,Z2081⟩,⟨(R u62 Z2952 62),(R Z7321 u16 16),(R u62 Z2952 62),(R u62 Z2952 62)⟩⟩,⟨⟨Z478,(R Z4696 u56 56),Z478,Z478⟩,⟨(R u30 Z1468 30),(R Z5319 u84 84),(R u30 Z1468 30),(R u30 Z1468 30)⟩,⟨(R u43 Z2249 43),Z6518,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z3399,(R Z7527 u92 92),Z3399,Z3399⟩⟩,⟨⟨(R u30 Z688 30),(R Z4908 u78 78),(R u30 Z688 30),(R u30 Z688 30)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5634 u56 56),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2499 49),(R Z6829 u92 92),(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3707⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3774,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z813,(R Z4946 u84 84),Z813,Z813⟩,⟨Z1780,(R Z5676 u56 56),Z1780,Z1780⟩,⟨(R u49 Z2524 49),Z6896,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z178,(R Z4140 u78 78),Z178,Z178⟩,⟨Z1101,(R Z5089 u78 78),Z1101,Z1101⟩,⟨Z1982,Z5978,Z1982,Z1982⟩,⟨(R Z2781 u126 126),Z7125,(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨Z348,Z4484,Z348,Z348⟩,⟨Z1322,(R Z5197 u84 84),Z1322,Z1322⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z6244 u16 16),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u107 Z3045 107),(R Z7370 u16 16),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R u43 Z528 43),(R (R Z4764 u56 56) u78 78),(R u43 Z528 43),(R u43 Z528 43)⟩,⟨(R u30 Z1530 30),(R Z5398 u84 84),(R u30 Z1530 30),(R u30 Z1530 30)⟩,⟨(R u109 Z2314 109),Z6696,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3491,(R Z7755 u92 92),Z3491,Z3491⟩⟩⟩,⟨⟨⟨Z35,Z3861,Z35,Z35⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z5001 u127 127),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1849,(R Z5716 u127 127),Z1849,Z1849⟩,⟨(R u113 Z2557 113),Z6941,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u1 Z213 1),(R (R Z4176 u56 56) u78 78),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R Z1146 u94 94),(R Z5121 u78 78),(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨Z2020,(R Z6040 u16 16),Z2020,Z2020⟩,⟨(R Z2836 u87 87),(R (R Z7178 u16 16) u92 92),(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨(R u88 Z382 88),(R Z4537 u56 56),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1366,(R Z5243 u56 56),Z1366,Z1366⟩,⟨(R u43 Z2212 43),Z6298,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R Z3234 u64 64),Z7405,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z585,Z4828,Z585,Z585⟩,⟨(R u23 Z1580 23),(R Z5460 u56 56),(R u23 Z1580 23),(R u23 Z1580 23)⟩,⟨(R u62 (R u45 Z2332 45) 62),(R Z6764 u16 16),(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,Z3585⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3984,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u23 Z941 23),(R Z5025 u56 56),(R u23 Z941 23),(R u23 Z941 23)⟩,⟨Z1879,(R Z5764 u56 56),Z1879,Z1879⟩,⟨(R (R Z2649 u56 56) u60 60),Z7023,(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩⟩,⟨⟨Z267,(R Z4252 u127 127),Z267,Z267⟩,⟨(R u88 Z1247 88),(R Z5141 u78 78),(R u88 Z1247 88),(R u88 Z1247 88)⟩,⟨Z2056,Z6084,Z2056,Z2056⟩,⟨(R u128 (R u88 Z2884 88) 128),(R Z7299 u16 16),(R u128 (R u88 Z2884 88) 128),(R u128 (R u88 Z2884 88) 128)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4588 u127 127),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1418,(R Z5273 u56 56),Z1418,Z1418⟩,⟨(R u107 Z2234 107),Z6420,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3351,Z7474,Z3351,Z3351⟩⟩,⟨⟨(R Z617 u92 92),(R Z4864 u56 56),(R Z617 u92 92),(R Z617 u92 92)⟩,⟨Z1610,(R Z5594 u56 56),Z1610,Z1610⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6788,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4064,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1005,(R Z5067 u78 78),Z1005,Z1005⟩,⟨(R u109 Z1931 109),(R Z5824 u56 56),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u113 Z2708 113),(R Z7065 u16 16),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z299 u78 78),Z4422,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1293,(R (R Z5164 u78 78) u127 127),Z1293,Z1293⟩,⟨Z2086,Z6158,Z2086,Z2086⟩,⟨(R u124 Z2975 124),(R Z7327 u16 16),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨Z489,Z4734,Z489,Z489⟩,⟨Z1505,(R Z5352 u84 84),Z1505,Z1505⟩,⟨(R u124 (R u107 Z2271 107) 124),(R Z6552 u92 92),(R u124 (R u107 Z2271 107) 124),(R u124 (R u107 Z2271 107) 124)⟩,⟨Z3432,Z7544,Z3432,Z3432⟩⟩,⟨⟨(R Z747 u16 16),(R Z4912 u78 78),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5643 u56 56),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2507 113),(R Z6842 u92 92),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3718⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3800,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z824 u78 78),Z4956,(R Z824 u78 78),(R Z824 u78 78)⟩,⟨(R u43 Z1789 43),Z5693,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2529 49),(R Z6919 u16 16),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z189,(R Z4146 u78 78),Z189,Z189⟩,⟨(R u30 Z1112 30),(R Z5093 u78 78),(R u30 Z1112 30),(R u30 Z1112 30)⟩,⟨Z1989,(R Z5991 u92 92),Z1989,Z1989⟩,⟨(R Z2786 u126 126),(R Z7133 u92 92),(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨(R Z352 u87 87),(R Z4498 u56 56),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨Z1341,(R Z5202 u84 84),Z1341,Z1341⟩,⟨Z2155,(R Z6263 u16 16),Z2155,Z2155⟩,⟨(R u128 (R u124 Z3090 124) 128),(R Z7375 u16 16),(R u128 (R u124 Z3090 124) 128),(R u128 (R u124 Z3090 124) 128)⟩⟩,⟨⟨(R u107 Z545 107),Z4772,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u62 (R u30 Z1535 30) 62),(R (R Z5407 u84 84) u127 127),(R u62 (R u30 Z1535 30) 62),(R u62 (R u30 Z1535 30) 62)⟩,⟨(R u109 Z2319 109),(R Z6721 u92 92),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3498,Z7819,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3875,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z905,Z5006,Z905,Z905⟩,⟨Z1856,(R Z5742 u127 127),Z1856,Z1856⟩,⟨(R u49 Z2579 49),Z6954,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u65 Z226 65),Z4204,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u23 Z1162 23),(R Z5127 u78 78),(R u23 Z1162 23),(R u23 Z1162 23)⟩,⟨Z2032,Z6050,Z2032,Z2032⟩,⟨(R u88 Z2870 88),(R Z7186 u16 16),(R u88 Z2870 88),(R u88 Z2870 88)⟩⟩,⟨⟨Z388,Z4556,Z388,Z388⟩,⟨Z1385,Z5252,Z1385,Z1385⟩,⟨(R u43 Z2221 43),Z6332,(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨(R u128 (R u124 Z3307 124) 128),Z7417,(R u128 (R u124 Z3307 124) 128),(R u128 (R u124 Z3307 124) 128)⟩⟩,⟨⟨(R Z590 u16 16),Z4839,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1584,Z5466,Z1584,Z1584⟩,⟨(R u45 Z2336 45),(R (R Z6769 u16 16) u92 92),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3602⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4004,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z984 u84 84) u87 87),(R Z5046 u127 127),(R (R Z984 u84 84) u87 87),(R (R Z984 u84 84) u87 87)⟩,⟨Z1886,(R Z5770 u56 56),Z1886,Z1886⟩,⟨Z2660,Z7028,Z2660,Z2660⟩⟩,⟨⟨Z276,(R Z4274 u84 84),Z276,Z276⟩,⟨(R u88 (R Z1251 u87 87) 88),(R (R Z5147 u78 78) u127 127),(R u88 (R Z1251 u87 87) 88),(R u88 (R Z1251 u87 87) 88)⟩,⟨Z2064,Z6094,Z2064,Z2064⟩,⟨(R u49 Z2902 49),(R Z7304 u16 16),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4608 u56 56),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1427,Z5298,Z1427,Z1427⟩,⟨(R u107 Z2238 107),Z6432,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3372,Z7483,Z3372,Z3372⟩⟩,⟨⟨(R u45 Z628 45),(R Z4885 u56 56),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1625,(R Z5604 u56 56),Z1625,Z1625⟩,⟨(R Z2457 u16 16),Z6800,(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3668⟩⟩,⟨⟨⟨Z139,Z4082,Z139,Z139⟩,⟨Z1067,(R (R Z5073 u78 78) u84 84),Z1067,Z1067⟩,⟨Z1955,(R Z5853 u56 56),Z1955,Z1955⟩,⟨(R u113 Z2725 113),Z7078,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u23 Z308 23),Z4436,(R u23 Z308 23),(R u23 Z308 23)⟩,⟨Z1305,(R (R Z5168 u56 56) u78 78),Z1305,Z1305⟩,⟨Z2090,Z6182,Z2090,Z2090⟩,⟨(R u124 Z2987 124),(R (R Z7343 u16 16) u92 92),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z501,(R Z4751 u78 78),Z501,Z501⟩,⟨(R Z1514 u94 94),(R Z5363 u84 84),(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u107 Z2275 107),Z6612,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z3451,Z7585,Z3451,Z3451⟩⟩,⟨⟨Z752,(R (R Z4917 u56 56) u78 78),Z752,Z752⟩,⟨Z1745,Z5655,Z1745,Z1745⟩,⟨(R u113 Z2511 113),(R Z6846 u92 92),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3738⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3816,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z828,Z4981,Z828,Z828⟩,⟨(R u107 Z1818 107),(R Z5701 u127 127),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2549 113),(R Z6926 u16 16),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R Z193 u84 84),(R Z4154 u78 78),(R Z193 u84 84),(R Z193 u84 84)⟩,⟨(R u88 Z1122 88),(R Z5097 u78 78),(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨Z1993,Z6008,Z1993,Z1993⟩,⟨Z2804,Z7153,Z2804,Z2804⟩⟩,⟨⟨Z360,Z4513,Z360,Z360⟩,⟨(R (R Z1354 u92 92) u94 94),Z5210,(R (R Z1354 u92 92) u94 94),(R (R Z1354 u92 92) u94 94)⟩,⟨Z2178,(R Z6270 u16 16),Z2178,Z2178⟩,⟨(R u45 Z3121 45),(R Z7383 u16 16),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨(R u107 Z554 107),(R Z4783 u127 127),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R u62 (R u30 Z1539 30) 62),Z5435,(R u62 (R u30 Z1539 30) 62),(R u62 (R u30 Z1539 30) 62)⟩,⟨(R u109 Z2323 109),Z6727,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3524⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3883,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z926,Z5012,Z926,Z926⟩,⟨Z1863,Z5754,Z1863,Z1863⟩,⟨(R u113 Z2603 113),Z6967,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u65 Z239 65),Z4214,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u23 Z1166 23),(R Z5131 u78 78),(R u23 Z1166 23),(R u23 Z1166 23)⟩,⟨Z2046,(R Z6062 u92 92),Z2046,Z2046⟩,⟨(R u128 (R u88 Z2875 88) 128),(R Z7238 u92 92),(R u128 (R u88 Z2875 88) 128),(R u128 (R u88 Z2875 88) 128)⟩⟩,⟨⟨(R u88 Z393 88),Z4564,(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1400,Z5263,Z1400,Z1400⟩,⟨(R u43 Z2225 43),Z6372,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z3317,(R Z7434 u92 92),Z3317,Z3317⟩⟩,⟨⟨Z602,Z4854,Z602,Z602⟩,⟨Z1588,(R Z5472 u127 127),Z1588,Z1588⟩,⟨(R u109 Z2356 109),(R Z6775 u16 16),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3617⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4016,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z991,(R (R Z5057 u78 78) u84 84),Z991,Z991⟩,⟨Z1890,(R Z5778 u127 127),Z1890,Z1890⟩,⟨(R u124 Z2668 124),(R Z7054 u16 16),(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨Z286,(R (R Z4312 u84 84) u127 127),Z286,Z286⟩,⟨Z1276,(R Z5151 u78 78),Z1276,Z1276⟩,⟨Z2077,Z6118,Z2077,Z2077⟩,⟨(R u113 Z2934 113),(R Z7312 u16 16),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z471,(R Z4648 u127 127),Z471,Z471⟩,⟨(R Z1436 u60 60),(R Z5306 u127 127),(R Z1436 u60 60),(R Z1436 u60 60)⟩,⟨(R u43 Z2243 43),Z6440,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z3380,Z7519,Z3380,Z3380⟩⟩,⟨⟨(R u109 Z660 109),(R (R Z4900 u56 56) u127 127),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R u128 (R u88 Z1660 88) 128),Z5611,(R u128 (R u88 Z1660 88) 128),(R u128 (R u88 Z1660 88) 128)⟩,⟨(R u128 Z2481 128),(R Z6808 u92 92),(R u128 Z2481 128),(R u128 Z2481 128)⟩,Z3680⟩⟩,⟨⟨⟨Z160,Z4104,Z160,Z160⟩,⟨Z1088,(R (R Z5078 u78 78) u84 84),Z1088,Z1088⟩,⟨Z1965,Z5879,Z1965,Z1965⟩,⟨(R u62 Z2754 62),Z7090,(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨Z328,(R Z4456 u56 56),Z328,Z328⟩,⟨Z1309,(R (R Z5174 u56 56) u78 78),Z1309,Z1309⟩,⟨Z2094,Z6206,Z2094,Z2094⟩,⟨Z2999,(R Z7351 u16 16),Z2999,Z2999⟩⟩,⟨⟨(R Z508 u78 78),(R Z4756 u78 78),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R u30 Z1521 30),(R Z5368 u84 84),(R u30 Z1521 30),(R u30 Z1521 30)⟩,⟨(R u45 Z2299 45),Z6630,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3460,Z7619,Z3460,Z3460⟩⟩,⟨⟨Z774,Z4924,Z774,Z774⟩,⟨Z1768,(R Z5662 u127 127),Z1768,Z1768⟩,⟨(R u113 Z2515 113),Z6865,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3765,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z810,(R Z4936 u127 127),Z810,Z810⟩,⟨Z1774,Z5667,Z1774,Z1774⟩,⟨(R u113 Z2521 113),Z6874,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z172,(R Z4130 u78 78),Z172,Z172⟩,⟨(R Z1094 u87 87),(R (R Z5083 u78 78) u84 84),(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z1979,(R Z5968 u16 16),Z1979,Z1979⟩,⟨Z2772,Z7103,Z2772,Z2772⟩⟩,⟨⟨Z341,Z4475,Z341,Z341⟩,⟨(R u30 Z1319 30),(R (R Z5186 u78 78) u127 127),(R u30 Z1319 30),(R u30 Z1319 30)⟩,⟨Z2102,(R Z6236 u16 16),Z2102,Z2102⟩,⟨(R u124 (R u107 Z3033 107) 124),(R (R Z7358 u16 16) u92 92),(R u124 (R u107 Z3033 107) 124),(R u124 (R u107 Z3033 107) 124)⟩⟩,⟨⟨(R u43 Z519 43),(R Z4761 u78 78),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u30 Z1527 30),(R Z5377 u84 84),(R u30 Z1527 30),(R u30 Z1527 30)⟩,⟨(R u45 Z2311 45),Z6674,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3467,(R Z7741 u92 92),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3837,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4993,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1833,Z5711,Z1833,Z1833⟩,⟨(R u113 Z2554 113),Z6933,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u1 Z201 1),(R Z4170 u78 78),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u88 Z1134 88),(R Z5117 u78 78),(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z2006,Z6034,Z2006,Z2006⟩,⟨Z2819,(R Z7173 u16 16),Z2819,Z2819⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z4524,(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨Z1361,(R Z5221 u127 127),Z1361,Z1361⟩,⟨Z2203,(R Z6284 u16 16),Z2203,Z2203⟩,⟨(R u62 (R u30 Z3178 30) 62),Z7398,(R u62 (R u30 Z3178 30) 62),(R u62 (R u30 Z3178 30) 62)⟩⟩,⟨⟨Z565,Z4801,Z565,Z565⟩,⟨Z1576,(R Z5450 u56 56),Z1576,Z1576⟩,⟨(R u109 Z2328 109),(R Z6748 u16 16),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3976,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z933 u84 84),(R Z5017 u56 56),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1876,Z5761,Z1876,Z1876⟩,⟨(R u113 Z2617 113),Z7016,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z261,Z4236,Z261,Z261⟩,⟨(R u88 Z1241 88),(R Z5138 u78 78),(R u88 Z1241 88),(R u88 Z1241 88)⟩,⟨Z2051,Z6076,Z2051,Z2051⟩,⟨(R u128 (R u88 Z2881 88) 128),(R Z7294 u16 16),(R u128 (R u88 Z2881 88) 128),(R u128 (R u88 Z2881 88) 128)⟩⟩,⟨⟨(R u88 Z399 88),(R Z4574 u56 56),(R u88 Z399 88),(R u88 Z399 88)⟩,⟨(R Z1410 u92 92),Z5270,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u107 Z2230 107),(R Z6410 u92 92),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3327,Z7463,Z3327,Z3327⟩⟩,⟨⟨(R Z614 u92 92),Z4861,(R Z614 u92 92),(R Z614 u92 92)⟩,⟨Z1599,(R Z5499 u56 56),Z1599,Z1599⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6785,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3635⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4052 u78 78),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z999,(R Z5064 u78 78),Z999,Z999⟩,⟨(R u109 Z1924 109),(R Z5798 u56 56),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u49 Z2687 49),(R Z7062 u16 16),(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨Z296,Z4332,Z296,Z296⟩,⟨Z1286,(R Z5159 u78 78),Z1286,Z1286⟩,⟨Z2082,Z6152,Z2082,Z2082⟩,⟨(R u62 Z2963 62),(R (R Z7322 u16 16) u92 92),(R u62 Z2963 62),(R u62 Z2963 62)⟩⟩,⟨⟨Z480,(R Z4708 u127 127),Z480,Z480⟩,⟨(R u30 Z1471 30),(R (R Z5323 u56 56) u84 84),(R u30 Z1471 30),(R u30 Z1471 30)⟩,⟨(R u43 Z2251 43),Z6526,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z3412,(R Z7529 u92 92),Z3412,Z3412⟩⟩,⟨⟨(R Z693 u16 16),(R Z4909 u78 78),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u49 (R u1 Z1694 1) 49),Z5638,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u49 Z2502 49),Z6833,(R u49 Z2502 49),(R u49 Z2502 49)⟩,Z3708⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3794,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z820,(R (R Z4948 u56 56) u84 84),Z820,Z820⟩,⟨Z1781,(R Z5679 u127 127),Z1781,Z1781⟩,⟨(R u49 Z2525 49),Z6912,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z182,(R Z4142 u78 78),Z182,Z182⟩,⟨(R u30 Z1103 30),(R Z5090 u78 78),(R u30 Z1103 30),(R u30 Z1103 30)⟩,⟨Z1986,Z5980,Z1986,Z1986⟩,⟨(R Z2782 u126 126),(R Z7130 u92 92),(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨(R Z349 u87 87),Z4492,(R Z349 u87 87),(R Z349 u87 87)⟩,⟨(R u30 Z1324 30),(R Z5198 u84 84),(R u30 Z1324 30),(R u30 Z1324 30)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R Z6256 u16 16) u92 92),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u128 (R u124 Z3079 124) 128),(R Z7371 u16 16),(R u128 (R u124 Z3079 124) 128),(R u128 (R u124 Z3079 124) 128)⟩⟩,⟨⟨(R u43 Z531 43),(R (R Z4767 u78 78) u127 127),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R u30 Z1531 30),(R (R Z5399 u56 56) u84 84),(R u30 Z1531 30),(R u30 Z1531 30)⟩,⟨(R u109 Z2315 109),(R Z6715 u16 16),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3493,(R Z7757 u92 92),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3866,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u113 (R u65 Z876 65) 113),Z5002,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1850,Z5717,Z1850,Z1850⟩,⟨(R u113 Z2558 113),Z6942,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z218,(R (R Z4188 u78 78) u127 127),Z218,Z218⟩,⟨(R u23 Z1159 23),(R Z5122 u78 78),(R u23 Z1159 23),(R u23 Z1159 23)⟩,⟨Z2021,Z6044,Z2021,Z2021⟩,⟨(R (R Z2837 u87 87) u127 127),(R Z7180 u16 16),(R (R Z2837 u87 87) u127 127),(R (R Z2837 u87 87) u127 127)⟩⟩,⟨⟨Z384,(R Z4540 u56 56),Z384,Z384⟩,⟨Z1369,(R Z5246 u127 127),Z1369,Z1369⟩,⟨(R u43 Z2213 43),Z6300,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R Z3235 u64 64),Z7406,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R Z586 u16 16),(R Z4834 u56 56),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u23 Z1581 23),(R Z5463 u127 127),(R u23 Z1581 23),(R u23 Z1581 23)⟩,⟨(R u45 Z2333 45),(R Z6765 u16 16),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3598⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z3988 u84 84),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z960,(R Z5032 u56 56),Z960,Z960⟩,⟨Z1882,(R Z5767 u127 127),Z1882,Z1882⟩,⟨(R (R Z2650 u56 56) u60 60),Z7024,(R (R Z2650 u56 56) u60 60),(R (R Z2650 u56 56) u60 60)⟩⟩,⟨⟨Z268,(R Z4262 u84 84),Z268,Z268⟩,⟨(R u88 (R (R Z1248 u84 84) u87 87) 88),(R Z5142 u78 78),(R u88 (R (R Z1248 u84 84) u87 87) 88),(R u88 (R (R Z1248 u84 84) u87 87) 88)⟩,⟨Z2058,Z6086,Z2058,Z2058⟩,⟨(R u88 Z2885 88),(R Z7301 u16 16),(R u88 Z2885 88),(R u88 Z2885 88)⟩⟩,⟨⟨(R u65 Z434 65),Z4592,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1419,(R Z5276 u127 127),Z1419,Z1419⟩,⟨(R u107 Z2235 107),Z6422,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z3357,Z7475,Z3357,Z3357⟩⟩,⟨⟨Z618,(R Z4867 u127 127),Z618,Z618⟩,⟨(R (R Z1620 u87 87) u127 127),(R Z5597 u127 127),(R (R Z1620 u87 87) u127 127),(R (R Z1620 u87 87) u127 127)⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6789,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4072,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1009,(R Z5068 u78 78),Z1009,Z1009⟩,⟨Z1943,(R Z5828 u56 56),Z1943,Z1943⟩,⟨(R u113 Z2713 113),Z7068,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z300,Z4426,Z300,Z300⟩,⟨Z1301,(R Z5165 u78 78),Z1301,Z1301⟩,⟨Z2087,Z6160,Z2087,Z2087⟩,⟨(R u124 Z2976 124),(R Z7328 u16 16),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z495,Z4741,Z495,Z495⟩,⟨Z1509,(R Z5353 u84 84),Z1509,Z1509⟩,⟨(R u107 Z2272 107),(R Z6554 u92 92),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z3433,Z7552,Z3433,Z3433⟩⟩,⟨⟨(R Z748 u16 16),(R Z4913 u78 78),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5646 u127 127),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2508 113),(R Z6843 u92 92),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3810,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z825 u78 78),Z4959,(R Z825 u78 78),(R Z825 u78 78)⟩,⟨(R u43 Z1792 43),(R Z5694 u56 56),(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u49 Z2530 49),(R Z6921 u16 16),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R Z190 u84 84),(R Z4148 u78 78),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u30 Z1113 30),(R Z5094 u78 78),(R u30 Z1113 30),(R u30 Z1113 30)⟩,⟨Z1990,(R Z5992 u92 92),Z1990,Z1990⟩,⟨Z2787,(R Z7134 u92 92),Z2787,Z2787⟩⟩,⟨⟨Z353,(R Z4499 u56 56),Z353,Z353⟩,⟨Z1342,(R (R Z5204 u56 56) u84 84),Z1342,Z1342⟩,⟨Z2175,(R Z6264 u16 16),Z2175,Z2175⟩,⟨(R u124 (R Z3102 u92 92) 124),(R Z7377 u16 16),(R u124 (R Z3102 u92 92) 124),(R u124 (R Z3102 u92 92) 124)⟩⟩,⟨⟨(R u107 Z547 107),Z4774,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u30 Z1536 30),(R (R (R Z5414 u56 56) u84 84) u127 127),(R u30 Z1536 30),(R u30 Z1536 30)⟩,⟨(R u109 Z2320 109),Z6724,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3500,Z7823,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3880,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z906,Z5007,Z906,Z906⟩,⟨Z1858,(R Z5743 u56 56),Z1858,Z1858⟩,⟨(R u49 Z2587 49),(R Z6961 u92 92),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u65 Z227 65),Z4206,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u23 Z1163 23),(R Z5128 u78 78),(R u23 Z1163 23),(R u23 Z1163 23)⟩,⟨Z2038,Z6052,Z2038,Z2038⟩,⟨(R u128 Z2871 128),Z7191,(R u128 Z2871 128),(R u128 Z2871 128)⟩⟩,⟨⟨(R u88 Z389 88),Z4558,(R u88 Z389 88),(R u88 Z389 88)⟩,⟨Z1397,(R Z5254 u56 56),Z1397,Z1397⟩,⟨(R u43 Z2222 43),Z6336,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u128 (R u124 Z3308 124) 128),Z7418,(R u128 (R u124 Z3308 124) 128),(R u128 (R u124 Z3308 124) 128)⟩⟩,⟨⟨(R Z591 u16 16),(R Z4845 u56 56),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1585,Z5467,Z1585,Z1585⟩,⟨(R u62 (R u45 Z2337 45) 62),(R Z6771 u16 16),(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩,Z3613⟩⟩,⟨⟨⟨Z87,Z4008,Z87,Z87⟩,⟨(R (R Z985 u84 84) u87 87),(R Z5047 u56 56),(R (R Z985 u84 84) u87 87),(R (R Z985 u84 84) u87 87)⟩,⟨Z1887,(R Z5773 u127 127),Z1887,Z1887⟩,⟨(R u124 Z2662 124),Z7029,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z277,(R Z4276 u84 84),Z277,Z277⟩,⟨(R u88 (R (R Z1252 u84 84) u87 87) 88),(R Z5148 u78 78),(R u88 (R (R Z1252 u84 84) u87 87) 88),(R u88 (R (R Z1252 u84 84) u87 87) 88)⟩,⟨Z2067,Z6096,Z2067,Z2067⟩,⟨(R u49 Z2911 49),(R Z7305 u16 16),(R u49 Z2911 49),(R u49 Z2911 49)⟩⟩,⟨⟨Z455,(R Z4620 u127 127),Z455,Z455⟩,⟨Z1430,(R Z5299 u56 56),Z1430,Z1430⟩,⟨(R u107 Z2239 107),Z6434,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z3375,Z7493,Z3375,Z3375⟩⟩,⟨⟨(R u45 Z634 45),(R Z4890 u56 56),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R u30 Z1626 30),Z5608,(R u30 Z1626 30),(R u30 Z1626 30)⟩,⟨(R (R Z2458 u16 16) u64 64),Z6801,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3670⟩⟩,⟨⟨⟨Z141,Z4084,Z141,Z141⟩,⟨Z1076,(R (R Z5075 u78 78) u84 84),Z1076,Z1076⟩,⟨Z1956,(R Z5856 u127 127),Z1956,Z1956⟩,⟨(R u113 Z2726 113),Z7079,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z309,Z4452,Z309,Z309⟩,⟨Z1306,(R (R Z5171 u78 78) u127 127),Z1306,Z1306⟩,⟨Z2091,Z6190,Z2091,Z2091⟩,⟨(R u124 Z2988 124),(R Z7345 u16 16),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨Z505,(R (R Z4752 u78 78) u84 84),Z505,Z505⟩,⟨(R Z1515 u94 94),(R Z5364 u84 84),(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u124 (R u107 Z2276 107) 124),Z6616,(R u124 (R u107 Z2276 107) 124),(R u124 (R u107 Z2276 107) 124)⟩,⟨Z3452,(R Z7594 u92 92),Z3452,Z3452⟩⟩,⟨⟨Z758,(R (R Z4920 u78 78) u127 127),Z758,Z758⟩,⟨Z1746,Z5657,Z1746,Z1746⟩,⟨(R u113 Z2512 113),Z6857,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3817,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z829 u78 78),Z4985,(R Z829 u78 78),(R Z829 u78 78)⟩,⟨(R u107 Z1819 107),(R (R Z5704 u56 56) u127 127),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2550 113),(R Z6927 u16 16),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z194,(R Z4156 u78 78),Z194,Z194⟩,⟨(R u88 Z1124 88),(R (R Z5098 u56 56) u78 78),(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨Z1994,Z6012,Z1994,Z1994⟩,⟨(R u23 Z2805 23),Z7160,(R u23 Z2805 23),(R u23 Z2805 23)⟩⟩,⟨⟨Z366,Z4514,Z366,Z366⟩,⟨(R (R Z1355 u92 92) u94 94),Z5211,(R (R Z1355 u92 92) u94 94),(R (R Z1355 u92 92) u94 94)⟩,⟨Z2195,(R Z6272 u16 16),Z2195,Z2195⟩,⟨(R u109 Z3150 109),(R Z7384 u16 16),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨(R u107 Z556 107),(R Z4791 u84 84),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u30 Z1540 30),(R Z5442 u127 127),(R u30 Z1540 30),(R u30 Z1540 30)⟩,⟨(R u109 Z2324 109),(R Z6738 u92 92),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3525⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3884,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z927,Z5013,Z927,Z927⟩,⟨Z1866,Z5755,Z1866,Z1866⟩,⟨(R u113 Z2604 113),Z6987,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z244,Z4216,Z244,Z244⟩,⟨(R u23 Z1167 23),(R Z5132 u78 78),(R u23 Z1167 23),(R u23 Z1167 23)⟩,⟨Z2047,(R Z6064 u92 92),Z2047,Z2047⟩,⟨(R u88 Z2876 88),(R Z7255 u92 92),(R u88 Z2876 88),(R u88 Z2876 88)⟩⟩,⟨⟨(R u88 Z395 88),Z4566,(R u88 Z395 88),(R u88 Z395 88)⟩,⟨Z1401,(R Z5264 u56 56),Z1401,Z1401⟩,⟨(R u107 Z2226 107),Z6374,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3318,Z7442,Z3318,Z3318⟩⟩,⟨⟨Z606,(R Z4855 u56 56),Z606,Z606⟩,⟨(R u23 Z1589 23),Z5473,(R u23 Z1589 23),(R u23 Z1589 23)⟩,⟨(R u109 Z2357 109),(R Z6777 u16 16),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3618⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4020,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z992,(R Z5058 u78 78),Z992,Z992⟩,⟨(R u45 Z1892 45),(R Z5779 u56 56),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u124 Z2671 124),(R Z7055 u16 16),(R u124 Z2671 124),(R u124 Z2671 124)⟩⟩,⟨⟨Z289,Z4328,Z289,Z289⟩,⟨Z1279,(R Z5152 u78 78),Z1279,Z1279⟩,⟨Z2078,Z6120,Z2078,Z2078⟩,⟨(R u113 Z2937 113),(R Z7314 u16 16),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z472,(R Z4660 u56 56),Z472,Z472⟩,⟨(R Z1439 u60 60),(R (R Z5309 u56 56) u127 127),(R Z1439 u60 60),(R Z1439 u60 60)⟩,⟨(R u43 Z2244 43),Z6442,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z3392,(R Z7523 u92 92),Z3392,Z3392⟩⟩,⟨⟨(R u109 Z663 109),(R Z4904 u78 78),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R u128 Z1661 128),Z5612,(R u128 Z1661 128),(R u128 Z1661 128)⟩,⟨Z2483,Z6811,Z2483,Z2483⟩,Z3684⟩⟩,⟨⟨⟨Z161,(R Z4108 u56 56),Z161,Z161⟩,⟨(R Z1089 u87 87),(R (R Z5079 u78 78) u84 84),(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨Z1966,Z5954,Z1966,Z1966⟩,⟨(R Z2757 u56 56),Z7091,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z330,(R Z4468 u127 127),Z330,Z330⟩,⟨(R u30 Z1312 30),(R (R Z5177 u78 78) u127 127),(R u30 Z1312 30),(R u30 Z1312 30)⟩,⟨Z2095,Z6218,Z2095,Z2095⟩,⟨(R u43 Z3011 43),(R (R Z7354 u16 16) u92 92),(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨Z509,(R Z4757 u78 78),Z509,Z509⟩,⟨(R u30 Z1522 30),(R (R Z5369 u56 56) u84 84),(R u30 Z1522 30),(R u30 Z1522 30)⟩,⟨(R u45 Z2300 45),Z6638,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3462,Z7623,Z3462,Z3462⟩⟩,⟨⟨Z775,Z4927,Z775,Z775⟩,⟨Z1769,Z5663,Z1769,Z1769⟩,⟨(R u113 Z2516 113),Z6869,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3761⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3767,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z811,(R Z4940 u84 84),Z811,Z811⟩,⟨Z1775,(R Z5668 u56 56),Z1775,Z1775⟩,⟨Z2522,(R Z6885 u16 16),Z2522,Z2522⟩⟩,⟨⟨Z174,(R Z4132 u78 78),Z174,Z174⟩,⟨Z1095,(R (R (R Z5084 u56 56) u78 78) u84 84),Z1095,Z1095⟩,⟨Z1980,Z5972,Z1980,Z1980⟩,⟨Z2773,Z7104,Z2773,Z2773⟩⟩,⟨⟨Z344,Z4476,Z344,Z344⟩,⟨(R u30 Z1320 30),(R (R (R Z5189 u56 56) u78 78) u127 127),(R u30 Z1320 30),(R u30 Z1320 30)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z6240 u16 16),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u124 (R u107 Z3035 107) 124),(R (R Z7359 u16 16) u92 92),(R u124 (R u107 Z3035 107) 124),(R u124 (R u107 Z3035 107) 124)⟩⟩,⟨⟨(R u43 Z521 43),(R Z4762 u78 78),(R u43 Z521 43),(R u43 Z521 43)⟩,⟨(R u62 (R u30 Z1528 30) 62),(R (R Z5378 u56 56) u84 84),(R u62 (R u30 Z1528 30) 62),(R u62 (R u30 Z1528 30) 62)⟩,⟨(R u45 Z2312 45),Z6676,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3488,(R Z7742 u92 92),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3842,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4994,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1837,Z5712,Z1837,Z1837⟩,⟨(R u113 Z2555 113),(R Z6936 u92 92),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u1 Z206 1),(R Z4172 u78 78),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u88 Z1137 88),(R Z5118 u78 78),(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨Z2017,Z6036,Z2017,Z2017⟩,⟨(R Z2834 u127 127),(R Z7175 u16 16),(R Z2834 u127 127),(R Z2834 u127 127)⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z4532,(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨Z1362,Z5235,Z1362,Z1362⟩,⟨Z2204,(R Z6286 u16 16),Z2204,Z2204⟩,⟨(R (R u62 Z3179 62) u64 64),(R Z7401 u92 92),(R (R u62 Z3179 62) u64 64),(R (R u62 Z3179 62) u64 64)⟩⟩,⟨⟨Z573,Z4803,Z573,Z573⟩,⟨(R u23 Z1577 23),(R Z5453 u127 127),(R u23 Z1577 23),(R u23 Z1577 23)⟩,⟨(R u45 Z2330 45),(R Z6754 u92 92),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z3978 u78 78),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z934,(R Z5020 u127 127),Z934,Z934⟩,⟨Z1877,Z5762,Z1877,Z1877⟩,⟨Z2626,Z7017,Z2626,Z2626⟩⟩,⟨⟨Z262,(R Z4237 u56 56),Z262,Z262⟩,⟨(R u88 Z1242 88),(R Z5139 u78 78),(R u88 Z1242 88),(R u88 Z1242 88)⟩,⟨Z2053,Z6078,Z2053,Z2053⟩,⟨(R u88 Z2882 88),(R Z7296 u16 16),(R u88 Z2882 88),(R u88 Z2882 88)⟩⟩,⟨⟨Z401,(R Z4576 u56 56),Z401,Z401⟩,⟨(R Z1411 u92 92),Z5271,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u107 Z2232 107),(R Z6412 u92 92),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3328,Z7468,Z3328,Z3328⟩⟩,⟨⟨(R Z615 u92 92),Z4862,(R Z615 u92 92),(R Z615 u92 92)⟩,⟨Z1601,(R (R Z5505 u56 56) u127 127),Z1601,Z1601⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6786,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3637⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4056,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1003,(R Z5065 u78 78),Z1003,Z1003⟩,⟨(R u109 Z1925 109),(R Z5807 u56 56),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u49 Z2688 49),(R Z7063 u16 16),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R Z297 u78 78),Z4338,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1287,(R Z5160 u78 78),Z1287,Z1287⟩,⟨Z2084,Z6154,Z2084,Z2084⟩,⟨(R u62 Z2965 62),(R Z7324 u16 16),(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨Z484,(R (R Z4720 u56 56) u127 127),Z484,Z484⟩,⟨Z1503,(R Z5342 u84 84),Z1503,Z1503⟩,⟨(R u107 Z2269 107),(R Z6540 u92 92),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3415,Z7541,Z3415,Z3415⟩⟩,⟨⟨Z724,(R Z4910 u78 78),Z724,Z724⟩,⟨(R u49 (R u1 Z1697 1) 49),(R Z5639 u56 56),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u49 Z2505 49),(R Z6840 u92 92),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3710⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3795,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z821,(R (R Z4951 u84 84) u127 127),Z821,Z821⟩,⟨Z1782,(R Z5683 u56 56),Z1782,Z1782⟩,⟨(R u49 Z2526 49),(R Z6917 u16 16),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z185,(R Z4143 u78 78),Z185,Z185⟩,⟨(R u30 Z1104 30),(R Z5091 u78 78),(R u30 Z1104 30),(R u30 Z1104 30)⟩,⟨Z1987,(R Z5989 u92 92),Z1987,Z1987⟩,⟨Z2783,(R Z7131 u92 92),Z2783,Z2783⟩⟩,⟨⟨(R Z350 u87 87),Z4496,(R Z350 u87 87),(R Z350 u87 87)⟩,⟨(R u30 Z1325 30),(R Z5199 u84 84),(R u30 Z1325 30),(R u30 Z1325 30)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z6261 u16 16),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u128 (R u124 Z3083 124) 128),(R Z7373 u16 16),(R u128 (R u124 Z3083 124) 128),(R u128 (R u124 Z3083 124) 128)⟩⟩,⟨⟨(R u43 Z532 43),(R Z4768 u84 84),(R u43 Z532 43),(R u43 Z532 43)⟩,⟨(R u62 (R u30 Z1532 30) 62),(R (R Z5402 u84 84) u127 127),(R u62 (R u30 Z1532 30) 62),(R u62 (R u30 Z1532 30) 62)⟩,⟨(R u109 Z2316 109),Z6716,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3495,(R Z7766 u92 92),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3868,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z883,Z5003,Z883,Z883⟩,⟨Z1853,(R Z5728 u56 56),Z1853,Z1853⟩,⟨Z2575,(R Z6949 u92 92),Z2575,Z2575⟩⟩,⟨⟨(R u65 Z221 65),Z4196,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u23 Z1160 23),(R (R Z5123 u56 56) u78 78),(R u23 Z1160 23),(R u23 Z1160 23)⟩,⟨Z2022,Z6046,Z2022,Z2022⟩,⟨(R (R Z2838 u87 87) u127 127),(R Z7182 u16 16),(R (R Z2838 u87 87) u127 127),(R (R Z2838 u87 87) u127 127)⟩⟩,⟨⟨(R u88 Z385 88),(R Z4552 u127 127),(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1372,Z5247,Z1372,Z1372⟩,⟨(R u43 Z2214 43),(R Z6312 u92 92),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R Z3236 u64 64),Z7407,(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩,⟨⟨(R Z587 u16 16),(R Z4837 u127 127),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1582,Z5464,Z1582,Z1582⟩,⟨(R u45 Z2334 45),(R Z6766 u16 16),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3599⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3998,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z982,Z5042,Z982,Z982⟩,⟨Z1884,Z5768,Z1884,Z1884⟩,⟨(R Z2651 u56 56),Z7025,(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨Z270,(R Z4264 u84 84),Z270,Z270⟩,⟨(R u88 (R (R Z1249 u84 84) u87 87) 88),(R Z5143 u78 78),(R u88 (R (R Z1249 u84 84) u87 87) 88),(R u88 (R (R Z1249 u84 84) u87 87) 88)⟩,⟨Z2060,Z6088,Z2060,Z2060⟩,⟨(R u128 (R u88 Z2886 88) 128),(R Z7302 u16 16),(R u128 (R u88 Z2886 88) 128),(R u128 (R u88 Z2886 88) 128)⟩⟩,⟨⟨(R u65 Z437 65),Z4596,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1421,Z5279,Z1421,Z1421⟩,⟨(R u107 Z2236 107),Z6426,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z3359,Z7479,Z3359,Z3359⟩⟩,⟨⟨(R u45 Z622 45),(R Z4872 u56 56),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R (R Z1622 u87 87) u127 127),Z5598,(R (R Z1622 u87 87) u127 127),(R (R Z1622 u87 87) u127 127)⟩,⟨Z2435,(R Z6796 u92 92),Z2435,Z2435⟩,Z3653⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4076,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1042,(R (R Z5069 u56 56) u78 78),Z1042,Z1042⟩,⟨Z1949,(R Z5842 u127 127),Z1949,Z1949⟩,⟨(R u113 Z2714 113),Z7069,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u23 Z303 23),Z4430,(R u23 Z303 23),(R u23 Z303 23)⟩,⟨Z1302,(R Z5166 u78 78),Z1302,Z1302⟩,⟨Z2088,(R Z6170 u16 16),Z2088,Z2088⟩,⟨Z2982,(R Z7329 u16 16),Z2982,Z2982⟩⟩,⟨⟨Z499,Z4746,Z499,Z499⟩,⟨Z1510,(R (R Z5359 u56 56) u84 84),Z1510,Z1510⟩,⟨(R u107 Z2273 107),(R Z6562 u92 92),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3434,Z7553,Z3434,Z3434⟩⟩,⟨⟨(R Z749 u16 16),(R Z4915 u78 78),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1731,(R (R Z5649 u56 56) u127 127),Z1731,Z1731⟩,⟨(R u113 Z2509 113),(R Z6844 u92 92),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3811,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z826 u78 78),(R Z4962 u56 56),(R Z826 u78 78),(R Z826 u78 78)⟩,⟨Z1807,(R Z5697 u127 127),Z1807,Z1807⟩,⟨(R u49 Z2531 49),(R (R Z6922 u16 16) u92 92),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R Z191 u84 84),(R Z4150 u78 78),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1114,(R Z5095 u78 78),Z1114,Z1114⟩,⟨Z1991,Z6002,Z1991,Z1991⟩,⟨Z2801,(R Z7135 u92 92),Z2801,Z2801⟩⟩,⟨⟨Z354,(R Z4500 u56 56),Z354,Z354⟩,⟨Z1343,(R (R Z5207 u84 84) u127 127),Z1343,Z1343⟩,⟨Z2176,(R Z6266 u16 16),Z2176,Z2176⟩,⟨Z3105,(R Z7378 u16 16),Z3105,Z3105⟩⟩,⟨⟨(R u107 Z548 107),Z4779,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R u62 (R u30 Z1537 30) 62),Z5431,(R u62 (R u30 Z1537 30) 62),(R u62 (R u30 Z1537 30) 62)⟩,⟨(R u109 Z2321 109),Z6725,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3517,Z7833,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3881,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z907,(R Z5008 u56 56),Z907,Z907⟩,⟨Z1859,(R Z5746 u127 127),Z1859,Z1859⟩,⟨(R u49 Z2588 49),Z6965,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u65 Z231 65),Z4208,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u23 Z1164 23),(R Z5129 u78 78),(R u23 Z1164 23),(R u23 Z1164 23)⟩,⟨Z2043,Z6058,Z2043,Z2043⟩,⟨(R u88 Z2873 88),(R Z7192 u92 92),(R u88 Z2873 88),(R u88 Z2873 88)⟩⟩,⟨⟨Z390,Z4560,Z390,Z390⟩,⟨Z1398,(R Z5257 u127 127),Z1398,Z1398⟩,⟨(R u43 Z2223 43),Z6350,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u128 (R u124 Z3309 124) 128),Z7419,(R u128 (R u124 Z3309 124) 128),(R u128 (R u124 Z3309 124) 128)⟩⟩,⟨⟨Z593,(R Z4848 u127 127),Z593,Z593⟩,⟨(R u23 Z1586 23),Z5468,(R u23 Z1586 23),(R u23 Z1586 23)⟩,⟨(R u45 Z2338 45),(R Z6773 u16 16),(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3614⟩⟩,⟨⟨⟨Z88,Z4010,Z88,Z88⟩,⟨(R Z986 u84 84),(R Z5050 u127 127),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1888,Z5774,Z1888,Z1888⟩,⟨(R u124 Z2665 124),(R Z7037 u16 16),(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨Z283,(R Z4286 u84 84),Z283,Z283⟩,⟨Z1254,(R Z5149 u78 78),Z1254,Z1254⟩,⟨(R Z2072 u56 56),(R Z6108 u16 16),(R Z2072 u56 56),(R Z2072 u56 56)⟩,⟨Z2916,(R Z7307 u16 16),Z2916,Z2916⟩⟩,⟨⟨Z459,Z4624,Z459,Z459⟩,⟨Z1434,(R Z5302 u127 127),Z1434,Z1434⟩,⟨(R u107 Z2240 107),Z6436,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z3376,Z7498,Z3376,Z3376⟩⟩,⟨⟨(R u109 Z657 109),(R Z4894 u56 56),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R (R (R Z1650 u16 16) u24 24) u64 64),Z5609,(R (R (R Z1650 u16 16) u24 24) u64 64),(R (R (R Z1650 u16 16) u24 24) u64 64)⟩,⟨(R (R Z2459 u16 16) u64 64),Z6802,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3672⟩⟩,⟨⟨⟨Z158,Z4088,Z158,Z158⟩,⟨Z1077,(R (R Z5076 u78 78) u84 84),Z1077,Z1077⟩,⟨Z1959,(R (R Z5859 u56 56) u127 127),Z1959,Z1959⟩,⟨Z2731,Z7082,Z2731,Z2731⟩⟩,⟨⟨(R u23 Z310 23),(R Z4453 u56 56),(R u23 Z310 23),(R u23 Z310 23)⟩,⟨Z1307,(R Z5172 u78 78),Z1307,Z1307⟩,⟨Z2092,(R Z6194 u92 92),Z2092,Z2092⟩,⟨Z2992,(R Z7347 u16 16),Z2992,Z2992⟩⟩,⟨⟨(R Z506 u78 78),(R Z4753 u78 78),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R Z1516 u94 94),(R Z5366 u84 84),(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u107 Z2277 107),Z6620,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z3454,Z7609,Z3454,Z3454⟩⟩,⟨⟨Z772,(R Z4921 u84 84),Z772,Z772⟩,⟨Z1754,Z5658,Z1754,Z1754⟩,⟨(R u113 Z2513 113),Z6858,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3823,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z4987 u56 56),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u107 Z1827 107),Z5708,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2551 113),(R Z6928 u16 16),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u1 Z195 1),(R Z4164 u78 78),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u88 Z1125 88),(R (R Z5101 u78 78) u127 127),(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨Z1995,Z6014,Z1995,Z1995⟩,⟨(R u23 Z2806 23),Z7163,(R u23 Z2806 23),(R u23 Z2806 23)⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z4515,(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨(R (R Z1356 u92 92) u94 94),Z5212,(R (R Z1356 u92 92) u94 94),(R (R Z1356 u92 92) u94 94)⟩,⟨Z2197,(R Z6276 u16 16),Z2197,Z2197⟩,⟨(R u109 Z3151 109),(R Z7385 u16 16),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨(R u107 Z557 107),(R Z4792 u84 84),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1572,Z5444,Z1572,Z1572⟩,⟨(R u109 Z2325 109),Z6742,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3540⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3885,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z930 u84 84),Z5014,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1867,Z5756,Z1867,Z1867⟩,⟨(R u113 Z2605 113),(R Z6996 u92 92),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z247,Z4220,Z247,Z247⟩,⟨(R u23 Z1168 23),(R Z5133 u78 78),(R u23 Z1168 23),(R u23 Z1168 23)⟩,⟨Z2048,Z6070,Z2048,Z2048⟩,⟨(R u128 Z2877 128),Z7269,(R u128 Z2877 128),(R u128 Z2877 128)⟩⟩,⟨⟨(R u88 Z396 88),Z4568,(R u88 Z396 88),(R u88 Z396 88)⟩,⟨(R Z1407 u92 92),(R Z5267 u127 127),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u107 Z2227 107),Z6384,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z3321,(R Z7448 u92 92),Z3321,Z3321⟩⟩,⟨⟨Z609,(R Z4858 u127 127),Z609,Z609⟩,⟨(R u23 Z1590 23),(R Z5480 u127 127),(R u23 Z1590 23),(R u23 Z1590 23)⟩,⟨(R u109 Z2360 109),Z6779,(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3619⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4032,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z993,(R Z5060 u78 78),Z993,Z993⟩,⟨(R u45 Z1905 45),(R Z5782 u127 127),(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨(R Z2677 u84 84),(R Z7057 u16 16),(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨Z292,Z4329,Z292,Z292⟩,⟨Z1281,(R (R Z5153 u56 56) u78 78),Z1281,Z1281⟩,⟨Z2079,(R Z6132 u92 92),Z2079,Z2079⟩,⟨Z2942,(R Z7315 u16 16),Z2942,Z2942⟩⟩,⟨⟨Z475,(R Z4680 u56 56),Z475,Z475⟩,⟨Z1466,(R Z5316 u84 84),Z1466,Z1466⟩,⟨(R u43 Z2246 43),(R Z6494 u92 92),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z3393,(R Z7525 u92 92),Z3393,Z3393⟩⟩,⟨⟨(R u109 Z664 109),(R (R Z4905 u78 78) u84 84),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R u128 (R u88 Z1671 88) 128),(R Z5613 u56 56),(R u128 (R u88 Z1671 88) 128),(R u128 (R u88 Z1671 88) 128)⟩,⟨(R u49 Z2490 49),Z6812,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3688⟩⟩,⟨⟨⟨Z162,(R Z4120 u127 127),Z162,Z162⟩,⟨(R Z1090 u87 87),(R (R Z5080 u78 78) u84 84),(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨Z1967,Z5956,Z1967,Z1967⟩,⟨Z2763,Z7092,Z2763,Z2763⟩⟩,⟨⟨Z331,Z4472,Z331,Z331⟩,⟨(R u30 Z1313 30),(R (R Z5179 u56 56) u78 78),(R u30 Z1313 30),(R u30 Z1313 30)⟩,⟨Z2099,Z6220,Z2099,Z2099⟩,⟨(R u43 Z3016 43),(R (R Z7355 u16 16) u92 92),(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨(R Z510 u78 78),(R Z4758 u78 78),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u62 (R u30 Z1523 30) 62),(R (R Z5372 u84 84) u127 127),(R u62 (R u30 Z1523 30) 62),(R u62 (R u30 Z1523 30) 62)⟩,⟨(R u45 Z2301 45),Z6640,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3463,Z7627,Z3463,Z3463⟩⟩,⟨⟨Z776,Z4931,Z776,Z776⟩,⟨Z1770,Z5664,Z1770,Z1770⟩,⟨(R u113 Z2517 113),Z6870,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3773,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z812,(R Z4941 u84 84),Z812,Z812⟩,⟨Z1776,(R Z5671 u127 127),Z1776,Z1776⟩,⟨(R u49 Z2523 49),Z6888,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z176,(R Z4138 u78 78),Z176,Z176⟩,⟨(R u30 Z1100 30),(R (R (R Z5087 u78 78) u84 84) u127 127),(R u30 Z1100 30),(R u30 Z1100 30)⟩,⟨Z1981,Z5976,Z1981,Z1981⟩,⟨Z2776,(R Z7118 u92 92),Z2776,Z2776⟩⟩,⟨⟨(R Z347 u87 87),Z4480,(R Z347 u87 87),(R Z347 u87 87)⟩,⟨Z1321,(R Z5196 u84 84),Z1321,Z1321⟩,⟨(R u45 (R u43 Z2114 43) 45),(R Z6242 u16 16),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨(R u107 Z3041 107),(R (R Z7360 u16 16) u92 92),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R u43 Z522 43),(R Z4763 u78 78),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R u62 (R u30 Z1529 30) 62),(R (R Z5381 u84 84) u127 127),(R u62 (R u30 Z1529 30) 62),(R u62 (R u30 Z1529 30) 62)⟩,⟨(R u109 Z2313 109),Z6694,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3489,(R Z7746 u92 92),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3854,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z4998 u56 56),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1841,(R Z5713 u56 56),Z1841,Z1841⟩,⟨(R u113 Z2556 113),Z6940,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u1 Z211 1),(R (R Z4174 u56 56) u78 78),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1140,(R Z5120 u78 78),Z1140,Z1140⟩,⟨Z2018,(R Z6038 u16 16),Z2018,Z2018⟩,⟨(R (R Z2835 u87 87) u127 127),(R Z7177 u16 16),(R (R Z2835 u87 87) u127 127),(R (R Z2835 u87 87) u127 127)⟩⟩,⟨⟨Z380,Z4536,Z380,Z380⟩,⟨Z1365,Z5237,Z1365,Z1365⟩,⟨Z2205,Z6296,Z2205,Z2205⟩,⟨(R Z3232 u64 64),Z7403,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z579,Z4827,Z579,Z579⟩,⟨Z1579,Z5454,Z1579,Z1579⟩,⟨(R u45 Z2331 45),Z6758,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3582⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z3980 u78 78),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z936,Z5023,Z936,Z936⟩,⟨Z1878,Z5763,Z1878,Z1878⟩,⟨Z2628,Z7022,Z2628,Z2628⟩⟩,⟨⟨Z263,(R Z4240 u56 56),Z263,Z263⟩,⟨(R u88 Z1243 88),(R Z5140 u78 78),(R u88 Z1243 88),(R u88 Z1243 88)⟩,⟨Z2054,Z6080,Z2054,Z2054⟩,⟨(R u128 Z2883 128),(R (R Z7297 u16 16) u92 92),(R u128 Z2883 128),(R u128 Z2883 128)⟩⟩,⟨⟨Z406,(R Z4586 u127 127),Z406,Z406⟩,⟨Z1415,Z5272,Z1415,Z1415⟩,⟨(R u107 Z2233 107),Z6418,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3339,Z7469,Z3339,Z3339⟩⟩,⟨⟨(R Z616 u92 92),Z4863,(R Z616 u92 92),(R Z616 u92 92)⟩,⟨Z1604,Z5588,Z1604,Z1604⟩,⟨(R u109 (R u107 Z2409 107) 109),Z6787,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,Z3639⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4060 u84 84),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1004,(R Z5066 u78 78),Z1004,Z1004⟩,⟨(R u109 Z1930 109),(R Z5819 u56 56),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u49 Z2694 49),(R Z7064 u16 16),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R Z298 u78 78),(R Z4356 u56 56),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1292,(R (R Z5161 u56 56) u78 78),Z1292,Z1292⟩,⟨Z2085,Z6156,Z2085,Z2085⟩,⟨(R Z2970 u60 60),(R Z7326 u16 16),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z488,(R Z4733 u78 78),Z488,Z488⟩,⟨Z1504,(R (R Z5348 u56 56) u84 84),Z1504,Z1504⟩,⟨(R u107 Z2270 107),(R Z6542 u92 92),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3417,Z7542,Z3417,Z3417⟩⟩,⟨⟨(R Z746 u16 16),(R Z4911 u78 78),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5642 u127 127),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2506 113),(R Z6841 u92 92),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3716⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3799,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z822,Z4953,Z822,Z822⟩,⟨Z1784,(R Z5689 u56 56),Z1784,Z1784⟩,⟨(R u49 Z2528 49),(R Z6918 u16 16),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R Z188 u84 84),(R Z4144 u78 78),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1105,(R Z5092 u78 78),Z1105,Z1105⟩,⟨Z1988,(R Z5990 u92 92),Z1988,Z1988⟩,⟨(R Z2784 u126 126),(R Z7132 u92 92),(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨(R Z351 u87 87),(R Z4497 u56 56),(R Z351 u87 87),(R Z351 u87 87)⟩,⟨(R u30 Z1326 30),(R Z5201 u84 84),(R u30 Z1326 30),(R u30 Z1326 30)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z6262 u16 16),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u128 (R u124 Z3089 124) 128),(R Z7374 u16 16),(R u128 (R u124 Z3089 124) 128),(R u128 (R u124 Z3089 124) 128)⟩⟩,⟨⟨(R u107 Z542 107),Z4771,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u62 (R u30 Z1534 30) 62),(R Z5403 u84 84),(R u62 (R u30 Z1534 30) 62),(R u62 (R u30 Z1534 30) 62)⟩,⟨(R u109 Z2317 109),Z6718,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3496,Z7805,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3874,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z904,Z5004,Z904,Z904⟩,⟨Z1854,(R Z5739 u56 56),Z1854,Z1854⟩,⟨(R u49 Z2576 49),Z6953,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u65 Z225 65),Z4202,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u23 Z1161 23),(R (R Z5126 u78 78) u127 127),(R u23 Z1161 23),(R u23 Z1161 23)⟩,⟨Z2028,Z6048,Z2028,Z2028⟩,⟨(R (R Z2839 u87 87) u127 127),(R Z7184 u16 16),(R (R Z2839 u87 87) u127 127),(R (R Z2839 u87 87) u127 127)⟩⟩,⟨⟨(R u88 Z387 88),Z4554,(R u88 Z387 88),(R u88 Z387 88)⟩,⟨Z1383,Z5248,Z1383,Z1383⟩,⟨(R u43 Z2217 43),Z6320,(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨Z3237,(R Z7413 u92 92),Z3237,Z3237⟩⟩,⟨⟨(R Z588 u16 16),Z4838,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u23 Z1583 23),Z5465,(R u23 Z1583 23),(R u23 Z1583 23)⟩,⟨(R u62 (R u45 Z2335 45) 62),(R Z6768 u16 16),(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,Z3601⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4000,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z983 u84 84) u87 87),(R Z5043 u56 56),(R (R Z983 u84 84) u87 87),(R (R Z983 u84 84) u87 87)⟩,⟨Z1885,Z5769,Z1885,Z1885⟩,⟨(R u124 Z2659 124),Z7027,(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨Z272,(R Z4272 u84 84),Z272,Z272⟩,⟨(R u88 (R (R Z1250 u84 84) u87 87) 88),(R (R Z5144 u56 56) u78 78),(R u88 (R (R Z1250 u84 84) u87 87) 88),(R u88 (R (R Z1250 u84 84) u87 87) 88)⟩,⟨Z2062,Z6092,Z2062,Z2062⟩,⟨Z2893,(R Z7303 u16 16),Z2893,Z2893⟩⟩,⟨⟨(R u65 Z440 65),Z4600,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1424,(R Z5288 u56 56),Z1424,Z1424⟩,⟨(R u107 Z2237 107),Z6430,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z3361,Z7480,Z3361,Z3361⟩⟩,⟨⟨(R u45 Z627 45),(R Z4879 u56 56),(R u45 Z627 45),(R u45 Z627 45)⟩,⟨(R (R Z1623 u87 87) u127 127),Z5603,(R (R Z1623 u87 87) u127 127),(R (R Z1623 u87 87) u127 127)⟩,⟨(R Z2456 u64 64),Z6798,(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3654⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4080,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u23 Z1044 23),(R (R Z5072 u78 78) u127 127),(R u23 Z1044 23),(R u23 Z1044 23)⟩,⟨Z1950,(R Z5843 u56 56),Z1950,Z1950⟩,⟨(R u113 Z2720 113),Z7077,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u23 Z306 23),Z4432,(R u23 Z306 23),(R u23 Z306 23)⟩,⟨Z1304,(R Z5167 u78 78),Z1304,Z1304⟩,⟨Z2089,Z6178,Z2089,Z2089⟩,⟨(R u124 Z2986 124),(R Z7330 u16 16),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨Z500,(R Z4747 u56 56),Z500,Z500⟩,⟨(R Z1513 u94 94),(R (R Z5362 u84 84) u127 127),(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u124 (R u107 Z2274 107) 124),Z6608,(R u124 (R u107 Z2274 107) 124),(R u124 (R u107 Z2274 107) 124)⟩,⟨Z3439,Z7557,Z3439,Z3439⟩⟩,⟨⟨Z750,(R Z4916 u78 78),Z750,Z750⟩,⟨Z1742,Z5653,Z1742,Z1742⟩,⟨(R u113 Z2510 113),(R Z6845 u92 92),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3737⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3813,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z827 u78 78),Z4979,(R Z827 u78 78),(R Z827 u78 78)⟩,⟨(R u107 Z1815 107),(R Z5698 u56 56),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2532 49),(R Z6924 u16 16),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R Z192 u84 84),(R Z4152 u78 78),(R Z192 u84 84),(R Z192 u84 84)⟩,⟨(R u30 Z1115 30),(R Z5096 u78 78),(R u30 Z1115 30),(R u30 Z1115 30)⟩,⟨Z1992,Z6006,Z1992,Z1992⟩,⟨(R u23 Z2802 23),Z7149,(R u23 Z2802 23),(R u23 Z2802 23)⟩⟩,⟨⟨Z357,(R Z4512 u127 127),Z357,Z357⟩,⟨Z1353,Z5209,Z1353,Z1353⟩,⟨Z2177,(R Z6268 u16 16),Z2177,Z2177⟩,⟨(R u62 (R u45 Z3108 45) 62),(R Z7379 u16 16),(R u62 (R u45 Z3108 45) 62),(R u62 (R u45 Z3108 45) 62)⟩⟩,⟨⟨(R u107 Z551 107),(R Z4780 u56 56),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u62 (R u30 Z1538 30) 62),Z5433,(R u62 (R u30 Z1538 30) 62),(R u62 (R u30 Z1538 30) 62)⟩,⟨(R u109 Z2322 109),Z6726,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3521,Z7843,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3882,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z908,(R Z5011 u127 127),Z908,Z908⟩,⟨Z1862,(R (R Z5749 u56 56) u127 127),Z1862,Z1862⟩,⟨(R u113 Z2602 113),Z6966,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u65 Z232 65),Z4212,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u23 Z1165 23),(R Z5130 u78 78),(R u23 Z1165 23),(R u23 Z1165 23)⟩,⟨Z2044,Z6060,Z2044,Z2044⟩,⟨(R u128 Z2874 128),Z7200,(R u128 Z2874 128),(R u128 Z2874 128)⟩⟩,⟨⟨(R u88 Z391 88),Z4562,(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1399,Z5258,Z1399,Z1399⟩,⟨(R u43 Z2224 43),(R Z6364 u92 92),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u128 (R (R Z3314 u126 126) u127 127) 128),Z7420,(R u128 (R (R Z3314 u126 126) u127 127) 128),(R u128 (R (R Z3314 u126 126) u127 127) 128)⟩⟩,⟨⟨Z596,Z4849,Z596,Z596⟩,⟨(R u23 Z1587 23),(R Z5469 u56 56),(R u23 Z1587 23),(R u23 Z1587 23)⟩,⟨(R u62 (R u45 Z2339 45) 62),(R Z6774 u16 16),(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩,Z3616⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4012,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z988 u87 87),(R (R Z5053 u56 56) u127 127),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1889,(R Z5775 u56 56),Z1889,Z1889⟩,⟨Z2666,(R Z7053 u16 16),Z2666,Z2666⟩⟩,⟨⟨Z285,(R (R Z4300 u56 56) u84 84),Z285,Z285⟩,⟨Z1275,(R Z5150 u78 78),Z1275,Z1275⟩,⟨Z2076,Z6112,Z2076,Z2076⟩,⟨(R u113 Z2928 113),(R (R Z7310 u16 16) u92 92),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z466,(R Z4636 u56 56),Z466,Z466⟩,⟨(R Z1435 u60 60),(R Z5303 u56 56),(R Z1435 u60 60),(R Z1435 u60 60)⟩,⟨(R u107 Z2241 107),Z6438,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3378,Z7514,Z3378,Z3378⟩⟩,⟨⟨(R u109 Z659 109),(R Z4897 u127 127),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u88 Z1659 88),Z5610,(R u88 Z1659 88),(R u88 Z1659 88)⟩,⟨(R (R Z2460 u16 16) u64 64),Z6804,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3675⟩⟩,⟨⟨⟨Z159,Z4100,Z159,Z159⟩,⟨Z1078,(R (R Z5077 u78 78) u84 84),Z1078,Z1078⟩,⟨Z1962,(R (R Z5865 u56 56) u127 127),Z1962,Z1962⟩,⟨Z2734,(R Z7085 u92 92),Z2734,Z2734⟩⟩,⟨⟨(R u23 Z320 23),(R Z4454 u56 56),(R u23 Z320 23),(R u23 Z320 23)⟩,⟨(R u30 Z1308 30),(R Z5173 u78 78),(R u30 Z1308 30),(R u30 Z1308 30)⟩,⟨Z2093,Z6204,Z2093,Z2093⟩,⟨(R Z2997 u126 126),(R Z7350 u16 16),(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨(R Z507 u78 78),(R Z4755 u78 78),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R Z1517 u94 94),(R Z5367 u84 84),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u124 (R u107 Z2278 107) 124),Z6624,(R u124 (R u107 Z2278 107) 124),(R u124 (R u107 Z2278 107) 124)⟩,⟨Z3455,Z7612,Z3455,Z3455⟩⟩,⟨⟨Z773,Z4922,Z773,Z773⟩,⟨Z1756,(R Z5659 u56 56),Z1756,Z1756⟩,⟨(R u113 Z2514 113),Z6863,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3830,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z4990 u127 127),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u107 Z1828 107),Z5709,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2552 113),(R Z6929 u16 16),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u1 Z199 1),(R Z4166 u78 78),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1127,(R Z5115 u78 78),Z1127,Z1127⟩,⟨Z1996,Z6016,Z1996,Z1996⟩,⟨(R u23 Z2807 23),Z7164,(R u23 Z2807 23),(R u23 Z2807 23)⟩⟩,⟨⟨(R Z375 u16 16),Z4516,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R (R Z1359 u92 92) u94 94),Z5216,(R (R Z1359 u92 92) u94 94),(R (R Z1359 u92 92) u94 94)⟩,⟨Z2201,(R Z6278 u16 16),Z2201,Z2201⟩,⟨(R u62 (R u30 Z3167 30) 62),(R Z7389 u16 16),(R u62 (R u30 Z3167 30) 62),(R u62 (R u30 Z3167 30) 62)⟩⟩,⟨⟨(R u107 Z558 107),(R Z4794 u84 84),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R u23 Z1574 23),Z5445,(R u23 Z1574 23),(R u23 Z1574 23)⟩,⟨(R u109 Z2326 109),Z6743,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3553⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3886,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z931 u84 84),Z5015,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1873,(R Z5757 u56 56),Z1873,Z1873⟩,⟨(R u113 Z2614 113),(R Z6997 u92 92),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z249,Z4224,Z249,Z249⟩,⟨(R (R u23 Z1173 23) u24 24),(R (R Z5134 u56 56) u78 78),(R (R u23 Z1173 23) u24 24),(R (R u23 Z1173 23) u24 24)⟩,⟨Z2049,Z6072,Z2049,Z2049⟩,⟨(R u88 Z2879 88),Z7272,(R u88 Z2879 88),(R u88 Z2879 88)⟩⟩,⟨⟨Z397,Z4570,Z397,Z397⟩,⟨(R Z1408 u92 92),Z5268,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u107 Z2228 107),Z6386,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3322,(R Z7449 u92 92),Z3322,Z3322⟩⟩,⟨⟨(R Z612 u92 92),Z4859,(R Z612 u92 92),(R Z612 u92 92)⟩,⟨Z1591,Z5481,Z1591,Z1591⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6780,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4036 u56 56),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z997,(R Z5061 u78 78),Z997,Z997⟩,⟨Z1913,(R (R Z5785 u56 56) u127 127),Z1913,Z1913⟩,⟨Z2681,(R (R Z7058 u16 16) u92 92),Z2681,Z2681⟩⟩,⟨⟨(R Z294 u78 78),Z4330,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1283,(R (R Z5156 u78 78) u127 127),Z1283,Z1283⟩,⟨Z2080,Z6140,Z2080,Z2080⟩,⟨Z2946,(R Z7317 u16 16),Z2946,Z2946⟩⟩,⟨⟨Z477,(R Z4692 u127 127),Z477,Z477⟩,⟨(R u30 Z1467 30),(R Z5317 u84 84),(R u30 Z1467 30),(R u30 Z1467 30)⟩,⟨(R u43 Z2247 43),Z6506,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z3395,(R Z7526 u92 92),Z3395,Z3395⟩⟩,⟨⟨(R u30 Z677 30),(R Z4906 u78 78),(R u30 Z677 30),(R u30 Z677 30)⟩,⟨Z1678,(R Z5616 u127 127),Z1678,Z1678⟩,⟨(R u49 Z2496 49),Z6814,(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3691⟩⟩,⟨⟨⟨Z164,(R Z4124 u78 78),Z164,Z164⟩,⟨(R Z1091 u87 87),(R (R Z5081 u78 78) u84 84),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1969,Z5960,Z1969,Z1969⟩,⟨Z2764,Z7101,Z2764,Z2764⟩⟩,⟨⟨Z333,Z4473,Z333,Z333⟩,⟨(R u30 Z1314 30),(R (R Z5182 u78 78) u127 127),(R u30 Z1314 30),(R u30 Z1314 30)⟩,⟨Z2100,Z6226,Z2100,Z2100⟩,⟨(R u43 Z3018 43),(R (R Z7356 u16 16) u92 92),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨Z512,(R Z4759 u78 78),Z512,Z512⟩,⟨(R u30 Z1525 30),(R Z5374 u84 84),(R u30 Z1525 30),(R u30 Z1525 30)⟩,⟨(R u45 Z2309 45),Z6646,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3464,(R Z7689 u92 92),Z3464,Z3464⟩⟩,⟨⟨Z808,Z4932,Z808,Z808⟩,⟨Z1771,Z5665,Z1771,Z1771⟩,⟨(R u113 Z2518 113),Z6871,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3763⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27962 ok27962)
