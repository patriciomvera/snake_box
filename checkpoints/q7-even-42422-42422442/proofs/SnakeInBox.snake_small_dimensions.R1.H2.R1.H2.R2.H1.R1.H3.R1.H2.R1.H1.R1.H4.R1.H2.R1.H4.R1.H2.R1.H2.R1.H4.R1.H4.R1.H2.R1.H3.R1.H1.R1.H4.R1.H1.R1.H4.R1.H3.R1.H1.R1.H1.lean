import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H4_R1_H3_R1_H1_R1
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
private def s32379 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3195197) (lf 57349) (lf 57349)) (node (lf 101716705222793) (lf 1135007169977434136) (lf 101716705222793) (lf 101716705222793)) (node (lf 12322920488879339913230) (lf 1008911882130292800) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 9298240007368016167084) (lf 1062963871201722388) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 92368171745412) (lf 3162479) (lf 92368171745412) (lf 92368171745412)) (node (lf 132503030833321) (lf 918836589168787486) (lf 132503030833321) (lf 132503030833321)) (node (lf 6510288981) (lf 140752454795278) (lf 6510288981) (lf 6510288981)) (node (lf 16577896691) (lf 1062977066146562152) (lf 16577896691) (lf 16577896691))) (node (node (lf 3691241495) (lf 1144021519011135528) (lf 3691241495) (lf 3691241495)) (node (lf 21206925373) (lf 9371954888128416448552) (lf 21206925373) (lf 21206925373)) (node (lf 193520556818524) (lf 122609506746436) (lf 193520556818524) (lf 193520556818524)) (node (lf 17114816747) (lf 8707709972986590625834) (lf 17114816747) (lf 17114816747))) (node (node (lf 10773348921001831055364) (lf 1135012670153392192) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 6912811079) (lf 15033909344) (lf 6912811079) (lf 6912811079)) (node (lf 16577847527) (lf 936849886690082824) (lf 16577847527) (lf 16577847527)) (node (lf 3326211) (lf 1153049060572987452) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1335431) (lf 3293509) (lf 1335431) (lf 1335431)) (node (lf 15772000427) (lf 1008916274136809496) (lf 15772000427) (lf 15772000427)) (node (lf 132506252353743) (lf 1144027567533047886) (lf 132506252353743) (lf 132506252353743)) (node (lf 132507192090831) (lf 846768000148668454) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 1679499) (lf 3187075) (lf 1679499) (lf 1679499)) (node (lf 8929061901273685835922) (lf 9298113863140357341214) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 679963) (lf 1004393987374891044) (lf 679963) (lf 679963)) (node (lf 16980549861) (lf 1153014974101405732) (lf 16980549861) (lf 16980549861))) (node (node (lf 2080595979) (lf 138551552737404) (lf 2080595979) (lf 2080595979)) (node (lf 69823350956063) (lf 918834391085056054) (lf 69823350956063) (lf 69823350956063)) (node (lf 106994141370981130044981282) (lf 140753864745076) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 141304224768245) (lf 7231970450385677025328) (lf 141304224768245) (lf 141304224768245))) (node (node (lf 12282306727) (lf 1135039060579942512) (lf 12282306727) (lf 12282306727)) (node (lf 114912455614601) (lf 138551887888456) (lf 114912455614601) (lf 114912455614601)) (node (lf 15638257833) (lf 1062963870396416008) (lf 15638257833) (lf 15638257833)) (node (lf 3277077) (lf 140753863868478) (lf 3277077) (lf 3277077)))) (node (node (node (lf 11074084997) (lf 3391829) (lf 11074084997) (lf 11074084997)) (node (lf 15906250925) (lf 7527028273677414498334) (lf 15906250925) (lf 15906250925)) (node (lf 64327135043605) (lf 9372081002112122585152) (lf 64327135043605) (lf 64327135043605)) (node (lf 62129856946225) (lf 1098975076840013872) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 113810124955783) (lf 13087637528) (lf 113810124955783) (lf 113810124955783)) (node (lf 101717107859607) (lf 138549740404776) (lf 101717107859607) (lf 101717107859607)) (node (lf 2056395) (lf 116009885745194) (lf 2056395) (lf 2056395)) (node (lf 17114783927) (lf 936856485638996004) (lf 17114783927) (lf 17114783927))) (node (node (lf 1810593) (lf 15033720928) (lf 1810593) (lf 1810593)) (node (lf 141300197630113) (lf 1135017068803883080) (lf 141300197630113) (lf 141300197630113)) (node (lf 1876069) (lf 1044923083607834632) (lf 1876069) (lf 1876069)) (node (lf 141304358985975) (lf 1098992670099800112) (lf 141304358985975) (lf 141304358985975))) (node (node (lf 31338833174537) (lf 927833887449874456) (lf 31338833174537) (lf 31338833174537)) (node (lf 8560262142083443769480) (lf 139652204838996) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 7181262891) (lf 1153011674090078222) (lf 7181262891) (lf 7181262891)) (node (lf 3260709) (lf 140753864622196) (lf 3260709) (lf 3260709)))) (node (node (node (lf 13355786375) (lf 3162467) (lf 13355786375) (lf 13355786375)) (node (lf 1071953479747289230) (lf 109961766567966) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 103367511432038938879508502) (lf 1004393985495842824) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 132507057856689) (lf 1098981673909780540) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 12013756563) (lf 107214867251230) (lf 12013756563) (lf 12013756563)) (node (lf 1405154423445192728) (lf 8855301938875533361192) (lf 1405154423445192728) (lf 1405154423445192728)) (node (lf 1810645) (lf 140751649767472) (lf 1810645) (lf 1810645)) (node (lf 1153056760913527000) (lf 936849888703348774) (lf 1153056760913527000) (lf 1153056760913527000))) (node (node (lf 12953329823) (lf 1144021519950659638) (lf 12953329823) (lf 12953329823)) (node (lf 97926681115941660810297348) (lf 1144052855360962684) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15906676933) (lf 936839991085285384) (lf 15906676933) (lf 15906676933)) (node (lf 17249050849) (lf 1153051259327840312) (lf 17249050849) (lf 17249050849))) (node (node (lf 97318121824421) (lf 12214255640) (lf 97318121824421) (lf 97318121824421)) (node (lf 130306155323595) (lf 7600923349557583544374) (lf 130306155323595) (lf 130306155323595)) (node (lf 68727060930637) (lf 792721505279934484) (lf 68727060930637) (lf 68727060930637)) (lf 3178801)))) (node (node (node (node (lf 155655) (lf 3350935) (lf 155655) (lf 155655)) (node (lf 6789194545579406164104) (lf 113262180548632) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 131405666967751) (lf 954873084648259656) (lf 131405666967751) (lf 131405666967751)) (node (lf 9298240007367613317292) (lf 1153052356423565332) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 109962438189188) (lf 3375473) (lf 109962438189188) (lf 109962438189188)) (node (lf 1466419) (lf 1135009371282964510) (lf 1466419) (lf 1466419)) (node (lf 6510288921) (lf 116009483894820) (lf 6510288921) (lf 6510288921)) (node (lf 16846315699) (lf 140753327358060) (lf 16846315699) (lf 16846315699))) (node (node (lf 12282224791) (lf 100067101294627) (lf 12282224791) (lf 12282224791)) (node (lf 106115557187757) (lf 1523884) (lf 106115557187757) (lf 106115557187757)) (node (lf 123709622460577) (lf 134154580263028) (lf 123709622460577) (lf 123709622460577)) (node (lf 9372081034555501134010) (lf 1062963872678117418) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 125905692565637) (lf 954873085252239432) (lf 125905692565637) (lf 125905692565637)) (node (lf 15503843527) (lf 109964048269376) (lf 15503843527) (lf 15503843527)) (node (lf 15503777959) (lf 9002839845076273135624) (lf 15503777959) (lf 15503777959)) (node (lf 3293449) (lf 1153052359107919932) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1335443) (lf 3457353) (lf 1335443) (lf 1335443)) (node (lf 8633913990596238000266) (lf 954876376337989656) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 132506252353737) (lf 1135030263882940512) (lf 132506252353737) (lf 132506252353737)) (node (lf 16175194343) (lf 792727003643379754) (lf 16175194343) (lf 16175194343))) (node (node (lf 112161729888388) (lf 3416479) (lf 112161729888388) (lf 112161729888388)) (node (lf 34638441930791) (lf 9372080983420424912926) (lf 34638441930791) (lf 34638441930791)) (node (lf 104576584825608356753915930) (lf 950362886474530852) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 1135041812513980628) (lf 8560081973902582349860) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 1532059) (lf 12214255651) (lf 1532059) (lf 1532059)) (node (lf 35738356260913) (lf 1080963977670688822) (lf 35738356260913) (lf 35738356260913)) (node (lf 1876163) (lf 720657313366704136) (lf 1876163) (lf 1876163)) (node (lf 9445872513900345131228) (lf 9002857881465015205936) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 12282290311) (lf 10603446296) (lf 12282290311) (lf 12282290311)) (node (lf 114912455598217) (lf 123158993305676) (lf 114912455598217) (lf 114912455598217)) (node (lf 15638241449) (lf 8781695088973470040072) (lf 15638241449) (lf 15638241449)) (node (lf 3424537) (lf 1153049061109858372) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1613957) (lf 3490135) (lf 1613957) (lf 1613957)) (node (lf 11879669927) (lf 9371702681051725103134) (lf 11879669927) (lf 11879669927)) (node (lf 134704470204565) (lf 9298167929425630068808) (lf 134704470204565) (lf 134704470204565)) (node (lf 1657386792662171696) (lf 882806692772347960) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 3288457225) (lf 12483584024) (lf 3288457225) (lf 3288457225)) (node (lf 828762948696850582) (lf 8264961092519480180776) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 6510321749) (lf 1062965521945559082) (lf 6510321749) (lf 6510321749)) (node (lf 17249001705) (lf 140751448342564) (lf 17249001705) (lf 17249001705))) (node (node (lf 1302559) (lf 16107044931) (lf 1302559) (lf 1302559)) (node (lf 1153027619828400288) (lf 1080976072298594380) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 7047258149) (lf 140748226887688) (lf 7047258149) (lf 7047258149)) (node (lf 1153061709118619870) (lf 1153052358302613552) (lf 1153061709118619870) (lf 1153061709118619870))) (node (node (lf 26940786647049) (lf 1144006672784883736) (lf 26940786647049) (lf 26940786647049)) (node (lf 5167996939) (lf 138554572243056) (lf 5167996939) (lf 5167996939)) (node (lf 15906726059) (lf 936852086116024334) (lf 15906726059) (lf 15906726059)) (node (lf 3211559) (lf 1153052362329145452) (lf 3211559) (lf 3211559)))) (node (node (node (lf 11208417415) (lf 3309923) (lf 11208417415) (lf 11208417415)) (node (lf 1450033) (lf 123155906297886) (lf 1450033) (lf 1450033)) (node (lf 1777815) (lf 828737103797354504) (lf 1777815) (lf 1777815)) (node (lf 141303419314385) (lf 127554087092286) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 46730922074117) (lf 954870333990141982) (lf 46730922074117) (lf 46730922074117)) (node (lf 12416639145) (lf 8265042157312772997160) (lf 12416639145) (lf 12416639145)) (node (lf 794719) (lf 122609506680892) (lf 794719) (lf 794719)) (node (lf 1153056760108089528) (lf 8560136018197622521894) (lf 1153056760108089528) (lf 1153056760108089528))) (node (node (lf 303139) (lf 116561320296532) (lf 303139) (lf 303139)) (node (lf 112713432342661) (lf 112162400469046) (lf 112713432342661) (lf 112713432342661)) (node (lf 15369543845) (lf 1153012773199069192) (lf 15369543845) (lf 15369543845)) (node (lf 17248952545) (lf 140750105329724) (lf 17248952545) (lf 17248952545))) (node (node (lf 101716705222823) (lf 13690830872) (lf 101716705222823) (lf 101716705222823)) (node (lf 15906480331) (lf 9298059833138968330294) (lf 15906480331) (lf 15906480331)) (node (lf 13429788191944845590604) (lf 1153011674492731412) (lf 13429788191944845590604) (lf 13429788191944845590604)) (lf 3195187)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3473729) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8560118009301034107016) (lf 138550948364312) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 8781650092566125297806) (lf 1144024268998164552) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 69826572574799) (lf 828752502127525924) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 5033517067) (lf 3506545) (lf 5033517067) (lf 5033517067)) (node (lf 1378164161560985618) (lf 8855301933377975222302) (lf 1378164161560985618) (lf 1378164161560985618)) (node (lf 1777877) (lf 122607358967856) (lf 1777877) (lf 1777877)) (node (lf 68727329300565) (lf 6789149506826970382372) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 31337759285257) (lf 109964250415176) (lf 31337759285257) (lf 31337759285257)) (node (lf 139100906021037) (lf 13825835086) (lf 139100906021037) (lf 139100906021037)) (node (lf 8302034753247350751392) (lf 1071984268823871592) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 68727329366077) (lf 1153052357899960362) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1026913085091496068) (lf 1080976073842098252) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 12101532535098123534404) (lf 123158187999296) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 13282160193960349040680) (lf 8707709954294892953608) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3408145) (lf 130855843250238) (lf 3408145) (lf 3408145)))) (node (node (node (lf 1409359877) (lf 3440973) (lf 1409359877) (lf 1409359877)) (node (lf 11611234469) (lf 1135030259721961496) (lf 11611234469) (lf 11611234469)) (node (lf 1080987069898670280) (lf 8855355995265201438784) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 17114718443) (lf 828759099197292592) (lf 17114718443) (lf 17114718443))) (node (node (lf 5301854223) (lf 3359103) (lf 5301854223) (lf 5301854223)) (node (lf 93696104730989123407855654) (lf 12483625000) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 2056413) (lf 950362886608748582) (lf 2056413) (lf 2056413)) (node (lf 8523800631) (lf 8560118002699601379364) (lf 8523800631) (lf 8523800631))) (node (node (lf 12550627475) (lf 1523875) (lf 12550627475) (lf 12550627475)) (node (lf 1441187619047702576) (lf 113262181318734) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1892547) (lf 747685508200841224) (lf 1892547) (lf 1892547)) (node (lf 9335178535360133824700) (lf 1062946276330946608) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 1384489) (lf 1134993975837704216) (lf 1384489) (lf 1384489)) (node (lf 128107668971721) (lf 116562057658446) (lf 128107668971721) (lf 128107668971721)) (node (lf 132506789159081) (lf 1153055654153191432) (lf 132506789159081) (lf 132506789159081)) (node (lf 3359007) (lf 1062977069367787624) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1105927) (lf 3318163) (lf 1105927) (lf 1105927)) (node (lf 16040468647) (lf 900814494077878302) (lf 16040468647) (lf 16040468647)) (node (lf 9003002017000365523092) (lf 9298167932724164952142) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 132507192107217) (lf 1098979474886524984) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 149536802717704) (lf 138549404860440) (lf 149536802717704) (lf 149536802717704)) (node (lf 1107986675685179542) (lf 918836589839876136) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 8389369941) (lf 950362887279837232) (lf 8389369941) (lf 8389369941)) (node (lf 17248985305) (lf 1153052357497307172) (lf 17248985305) (lf 17248985305))) (node (node (lf 10551960982613777367054) (lf 17046683715) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 1614019) (lf 1008922876307046484) (lf 1614019) (lf 1614019)) (node (lf 7852564549) (lf 6936714436824497684488) (lf 7852564549) (lf 7852564549)) (node (lf 17249067261) (lf 8707709980683172020280) (lf 17249067261) (lf 17249067261))) (node (node (lf 57727112224777) (lf 109962706092056) (lf 57727112224777) (lf 57727112224777)) (node (lf 8634004080183119200394) (lf 900822192269885494) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16846250155) (lf 936856484162600974) (lf 16846250155) (lf 16846250155)) (lf 3326247))) (node (node (node (lf 1677795333) (lf 3228009) (lf 1677795333) (lf 1677795333)) (node (lf 7583834161) (lf 837769596852682782) (lf 7583834161) (lf 7583834161)) (node (lf 1827015) (lf 116012436488200) (lf 1827015) (lf 1827015)) (node (lf 9445818464107210014896) (lf 1062957274937262148) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 1243039678253408260) (lf 1144021518340046878) (lf 1243039678253408260) (lf 1243039678253408260)) (node (lf 138001260109995) (lf 8265060171711282511912) (lf 138001260109995) (lf 138001260109995)) (node (lf 1843423) (lf 140750105501756) (lf 1843423) (lf 1843423)) (node (lf 8389615731) (lf 1044949473900167206) (lf 8389615731) (lf 8389615731))) (node (node (lf 1351843) (lf 138551552852092) (lf 1351843) (lf 1351843)) (node (lf 125908377247941) (lf 131953610063926) (lf 125908377247941) (lf 125908377247941)) (node (lf 7047274535) (lf 6789194527430081380360) (lf 7047274535) (lf 7047274535)) (node (lf 3162371) (lf 8781532987974186729532) (lf 3162371) (lf 3162371))) (node (node (lf 128105521160359) (lf 16107044888) (lf 128105521160359) (lf 128105521160359)) (node (lf 130306960629957) (lf 9298086854736732602422) (lf 130306960629957) (lf 130306960629957)) (node (lf 132507057823949) (lf 936845489448812564) (lf 132507057823949) (lf 132507057823949)) (lf 3424567)))) (node (node (node (node (lf 1335429) (lf 3178821) (lf 1335429) (lf 1335429)) (node (lf 1342130965958639626) (lf 1135012667535654936) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 123709085573325) (lf 1144026468021420108) (lf 123709085573325) (lf 123709085573325)) (node (lf 13503521126143666995278) (lf 1062939682751217700) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 1663115) (lf 3228021) (lf 1663115) (lf 1663115)) (node (lf 837769598262853778) (lf 9371864810638310735902) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 761931) (lf 14966980768) (lf 761931) (lf 761931)) (node (lf 1675407238955302996) (lf 8781397866791225835556) (lf 1675407238955302996) (lf 1675407238955302996))) (node (node (lf 10330573028832560988168) (lf 123156846370912) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 16980123837) (lf 16912842876) (lf 16980123837) (lf 16980123837)) (node (lf 942181) (lf 140753326932051) (lf 942181) (lf 942181)) (node (lf 14020088513050675347516) (lf 6936804530807277813808) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 10847144912192706764834) (lf 1135023667417153620) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 114912455614661) (lf 112163608428616) (lf 114912455614661) (lf 114912455614661)) (node (lf 13282160193960214593576) (lf 140746615668744) (lf 13282160193960214593576) (lf 13282160193960214593576)) (node (lf 3522833) (lf 140753058463806) (lf 3522833) (lf 3522833)))) (node (node (node (lf 4630683653) (lf 3408207) (lf 4630683653) (lf 4630683653)) (node (lf 15906218155) (lf 6715371534432717832222) (lf 15906218155) (lf 15906218155)) (node (lf 1728707) (lf 8855392024062220468288) (lf 1728707) (lf 1728707)) (node (lf 17114718415) (lf 114361021759536) (lf 17114718415) (lf 17114718415))) (node (node (lf 10671480971) (lf 3473791) (lf 10671480971) (lf 10671480971)) (node (lf 93696104730988573316399126) (lf 113260972589096) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1826971) (lf 950357389318963242) (lf 1826971) (lf 1826971)) (node (lf 2023607) (lf 8707709969688055742500) (lf 2023607) (lf 2023607))) (node (node (lf 1269909) (lf 13423370312) (lf 1269909) (lf 1269909)) (node (lf 141300197728417) (lf 918844286689706056) (lf 141300197728417) (lf 141300197728417)) (node (lf 1925283) (lf 846764700003172360) (lf 1925283) (lf 1925283)) (node (lf 14093884496544902398014) (lf 1153029268558086192) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 57727112241189) (lf 102265856000024) (lf 57727112241189) (lf 57727112241189)) (node (lf 8560262142083443769540) (lf 139651802185806) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 7449976939) (lf 114359947870222) (lf 7449976939) (lf 7449976939)) (node (lf 3522847) (lf 1071986467645800556) (lf 3522847) (lf 3522847)))) (node (node (node (lf 4765048839) (lf 3473761) (lf 4765048839) (lf 4765048839)) (node (lf 16040419471) (lf 1144008873956327454) (lf 16040419471) (lf 16040419471)) (node (lf 778263) (lf 9372081013107238862932) (lf 778263) (lf 778263)) (node (lf 141303419363537) (lf 114361827065916) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 3422724115) (lf 878294296917508126) (lf 3422724115) (lf 3422724115)) (node (lf 35737953558553) (lf 7527136365566029725736) (lf 35737953558553) (lf 35737953558553)) (node (lf 16980386013) (lf 1044951123838697520) (lf 16980386013) (lf 16980386013)) (node (lf 17248887001) (lf 6936768496512700645414) (lf 17248887001) (lf 17248887001))) (node (node (lf 999887088878043286) (lf 918841538581725238) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 46734412161093) (lf 1135030262943416416) (lf 46734412161093) (lf 46734412161093)) (node (lf 16443580645) (lf 8781388844198808289288) (lf 16443580645) (lf 16443580645)) (node (lf 17249067233) (lf 936856486981173304) (lf 17249067233) (lf 17249067233))) (node (node (lf 57728185999369) (lf 123156845821976) (lf 57728185999369) (lf 57728185999369)) (node (lf 1495245658989871172) (lf 1008908583326974006) (lf 1495245658989871172) (lf 1495245658989871172)) (node (lf 68727060930667) (lf 140751448162318) (lf 68727060930667) (lf 68727060930667)) (lf 3244331))) (node (node (node (lf 40134926082057) (lf 3244397) (lf 40134926082057) (lf 40134926082057)) (node (lf 16174686381) (lf 9297978755151535980574) (lf 16174686381) (lf 16174686381)) (node (lf 1630359) (lf 140751649439752) (lf 1630359) (lf 1630359)) (node (lf 9445818463007429755056) (lf 129756332032108) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 1237015) (lf 864783498371137576) (lf 1237015) (lf 1237015)) (node (lf 1126003273486385306) (lf 8265096200508301541416) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 1843297) (lf 127557509644350) (lf 1843297) (lf 1843297)) (node (lf 16980599027) (lf 1153055656166457382) (lf 16980599027) (lf 16980599027))) (node (node (lf 1351717) (lf 918841539252813888) (lf 1351717) (lf 1351717)) (node (lf 8412670170696942895236) (lf 13423296584) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 6912794663) (lf 1153018270757289992) (lf 6912794663) (lf 6912794663)) (node (lf 3252619) (lf 1071971073140834364) (lf 3252619) (lf 3252619))) (node (node (lf 128104984289445) (lf 900819985864507416) (lf 128104984289445) (lf 128104984289445)) (node (lf 1695823) (lf 9372080996614564446262) (lf 1695823) (lf 1695823)) (node (lf 139104127590573) (lf 1153024868632461332) (lf 139104127590573) (lf 139104127590573)) (lf 3211577))))) (node (node (node (node (node (lf 90117) (lf 3244349) (lf 90117) (lf 90117)) (node (lf 128105521225897) (lf 105565599039512) (lf 128105521225897) (lf 128105521225897)) (node (lf 100949364644899552838074382) (lf 1080969476168351808) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 8855504637150434525356) (lf 140751448211476) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 109960357789828) (lf 3211631) (lf 109960357789828) (lf 109960357789828)) (node (lf 132504104607917) (lf 927843788423544862) (lf 132504104607917) (lf 132504104607917)) (node (lf 5973385289) (lf 950352989795991572) (lf 5973385289) (lf 5973385289)) (node (lf 16846332147) (lf 1071984265401319528) (lf 16846332147) (lf 16846332147))) (node (node (lf 10671546515) (lf 1409059) (lf 10671546515) (lf 10671546515)) (node (lf 173731159212093) (lf 9372026945722454507560) (lf 173731159212093) (lf 173731159212093)) (node (lf 193520556818520) (lf 140751649931332) (lf 193520556818520) (lf 193520556818520)) (node (lf 17114816699) (lf 1153024870108856362) (lf 17114816699) (lf 17114816699))) (node (node (lf 1315106069256880132) (lf 1135014321366990912) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 13893181639) (lf 16107651184) (lf 13893181639) (lf 13893181639)) (node (lf 16040911047) (lf 8560117987306438590472) (lf 16040911047) (lf 16040911047)) (node (lf 3350935) (lf 8781713131959281877052) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1597575) (lf 3342661) (lf 1597575) (lf 1597575)) (node (lf 129205167038635) (lf 1135017065582231576) (lf 129205167038635) (lf 129205167038635)) (node (lf 123709085556937) (lf 1008922877246570580) (lf 123709085556937) (lf 123709085556937)) (node (lf 16175194347) (lf 114360350670886) (lf 16175194347) (lf 16175194347))) (node (node (lf 1417349) (lf 3219847) (lf 1417349) (lf 1417349)) (node (lf 1499191) (lf 9371900839435329765406) (lf 1499191) (lf 1499191)) (node (lf 1007691) (lf 950352990869733412) (lf 1007691) (lf 1007691)) (node (lf 16980549845) (lf 6789194542823244169252) (lf 16980549845) (lf 16980549845))) (node (node (lf 1302683) (lf 139649520484387) (lf 1302683) (lf 1302683)) (node (lf 69823216672799) (lf 927841590339813430) (lf 69823216672799) (lf 69823216672799)) (node (lf 1892581) (lf 6789041405042750504968) (lf 1892581) (lf 1892581)) (node (lf 141304224768237) (lf 936852088397725744) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 11342766215) (lf 1144052856904466556) (lf 11342766215) (lf 11342766215)) (node (lf 128106595147913) (lf 139651399532616) (lf 128106595147913) (lf 128106595147913)) (node (lf 16175145189) (lf 1071971069651173384) (lf 16175145189) (lf 16175145189)) (node (lf 3293461) (lf 1062963874422947908) (lf 3293461) (lf 3293461)))) (node (node (node (lf 13221568645) (lf 3473749) (lf 13221568645) (lf 13221568645)) (node (lf 12684992677) (lf 8264898036627138740254) (lf 12684992677) (lf 12684992677)) (node (lf 102762974726248130400632900) (lf 9298077857433082495048) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 62129856913457) (lf 140749300826160) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 13892706439) (lf 1335320) (lf 13892706439) (lf 13892706439)) (node (lf 135802102669479) (lf 139649252048936) (lf 135802102669479) (lf 135802102669479)) (node (lf 1663131) (lf 950367284923760682) (lf 1663131) (lf 1663131)) (node (lf 16577781943) (lf 1153029267752779812) (lf 16577781943) (lf 16577781943))) (node (node (lf 1548437) (lf 15033983072) (lf 1548437) (lf 1548437)) (node (lf 869298094524989600) (lf 1144024268058640456) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 7315726437) (lf 1062937482117349384) (lf 7315726437) (lf 7315726437)) (node (lf 141304358985967) (lf 140751448440880) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 57728185999399) (lf 954855485616750616) (lf 57728185999399) (lf 57728185999399)) (node (lf 8560262142083443753096) (lf 131956428636256) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16040960235) (lf 1153014972625010702) (lf 16040960235) (lf 16040960235)) (node (lf 3309861) (lf 1153051262549065832) (lf 3309861) (lf 3309861)))) (node (node (node (lf 10134610055) (lf 3195235) (lf 10134610055) (lf 10134610055)) (node (lf 130853696258190) (lf 112160789856286) (lf 130853696258190) (lf 130853696258190)) (node (lf 1777875) (lf 950352988990685192) (lf 1777875) (lf 1777875)) (node (lf 141303419347153) (lf 140750106132540) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 7748434236364146507923) (lf 878307491057238046) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1405158271937216536) (lf 9298023796645367906344) (lf 1405158271937216536) (lf 1405158271937216536)) (node (lf 16980353229) (lf 140752455073840) (lf 16980353229) (lf 16980353229)) (node (lf 1153056760913526968) (lf 8560118003799113007142) (lf 1153056760913526968) (lf 1153056760913526968))) (node (node (lf 15100813471) (lf 107215270133824) (lf 15100813471) (lf 15100813471)) (node (lf 97926681115943859833552900) (lf 12483739702) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15906676901) (lf 8560036922513145774088) (lf 15906676901) (lf 15906676901)) (node (lf 17249050817) (lf 1153052358839484472) (lf 17249050817) (lf 17249050817))) (node (node (lf 101716168335525) (lf 1523736) (lf 101716168335525) (lf 101716168335525)) (node (lf 14027432139) (lf 7822284278442500816950) (lf 14027432139) (lf 14027432139)) (node (lf 68726792429645) (lf 846764700808478740) (lf 68726792429645) (lf 68726792429645)) (lf 3211569)))) (node (node (node (node (lf 155659) (lf 3375425) (lf 155659) (lf 155659)) (node (lf 8560118009301034123428) (lf 116560715481112) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 131405666967695) (lf 1008916280176803912) (lf 131405666967695) (lf 131405666967695)) (node (lf 1957999) (lf 747687708834709540) (lf 1957999) (lf 1957999))) (node (node (lf 1138699) (lf 3408241) (lf 1138699) (lf 1138699)) (node (lf 1378131176212152338) (lf 1144016570537721886) (lf 1378131176212152338) (lf 1378131176212152338)) (node (lf 5973286937) (lf 116009618112550) (lf 5973286937) (lf 5973286937)) (node (lf 9224480056519836713138) (lf 140753461575790) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 12282159239) (lf 107214598930486) (lf 12282159239) (lf 12282159239)) (node (lf 12953559227) (lf 12886310976) (lf 12953559227) (lf 12953559227)) (node (lf 141302345441441) (lf 17181597904) (lf 141302345441441) (lf 141302345441441)) (node (lf 2072701) (lf 140751448391722) (lf 2072701) (lf 2072701))) (node (node (lf 774711505958748292) (lf 1008916280780783688) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 13893165191) (lf 112163071557696) (lf 13893165191) (lf 13893165191)) (node (lf 9076870068535266164902) (lf 1153022668803866632) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3162383) (lf 1153055657642852412) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1597587) (lf 3490121) (lf 1597587) (lf 1597587)) (node (lf 97318390292645) (lf 1135020364117164056) (lf 97318390292645) (lf 97318390292645)) (node (lf 1008921229322191048) (lf 1144037463137697888) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 140203907735759) (lf 846770199171924010) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 1171471) (lf 3441021) (lf 1171471) (lf 1171471)) (node (lf 34638307680295) (lf 11544100904) (lf 34638307680295) (lf 34638307680295)) (node (lf 1827037) (lf 1044957720103157796) (lf 1827037) (lf 1827037)) (node (lf 2023543) (lf 1153018272636338212) (lf 2023543) (lf 2023543))) (node (node (lf 10671579283) (lf 12214362166) (lf 10671579283) (lf 10671579283)) (node (lf 35738356228145) (lf 1135007173199233078) (lf 35738356228145) (lf 35738356228145)) (node (lf 1876131) (lf 6789068426640514777096) (lf 1876131) (lf 1876131)) (node (lf 9445872513900345131196) (lf 1153024870511509552) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 15503646887) (lf 102265184829464) (lf 15503646887) (lf 15503646887)) (node (lf 128107668906181) (lf 131955086458956) (lf 128107668906181) (lf 128107668906181)) (node (lf 128108474212521) (lf 1153049057083326472) (lf 128108474212521) (lf 128108474212521)) (node (lf 3473689) (lf 1153051260133146692) (lf 3473689) (lf 3473689)))) (node (node (node (lf 11074183301) (lf 3359067) (lf 11074183301) (lf 11074183301)) (node (lf 11879669903) (lf 11544018974) (lf 11879669903) (lf 11879669903)) (node (lf 9003002018649834406084) (lf 9372081008709192351820) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1657386792662138928) (lf 114361558630456) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 149536802717704) (lf 13087752216) (lf 149536802717704) (lf 149536802717704)) (node (lf 1107986675685277862) (lf 9297978760649094119464) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 6510321741) (lf 1071972721200316458) (lf 6510321741) (lf 6510321741)) (node (lf 17249001657) (lf 8781695104366632828964) (lf 17249001657) (lf 17249001657))) (node (node (lf 10551960965571011592206) (lf 16107724912) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 9445602263833815416992) (lf 1080977171810222158) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 7852630117) (lf 6125057697579801018376) (lf 7852630117) (lf 7852630117)) (node (lf 1153061709118554334) (lf 1153055656837546032) (lf 1153061709118554334) (lf 1153061709118554334))) (node (node (lf 57727649128485) (lf 1409048) (lf 57727649128485) (lf 57727649128485)) (node (lf 13893214411) (lf 139654083887216) (lf 13893214411) (lf 13893214411)) (node (lf 16846282987) (lf 8707709957593427836942) (lf 16846282987) (lf 16846282987)) (node (lf 3227943) (lf 1153055660864077932) (lf 3227943) (lf 3227943)))) (node (node (node (lf 13356032135) (lf 3342691) (lf 13356032135) (lf 13356032135)) (node (lf 4362477609) (lf 131951999451166) (lf 4362477609) (lf 4362477609)) (node (lf 1728711) (lf 950360685572194312) (lf 1728711) (lf 1728711)) (node (lf 141303419314353) (lf 129753110380606) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 1243006692703223812) (lf 1080971123556745246) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 12953526441) (lf 8855337967672552390696) (lf 12953526441) (lf 12953526441)) (node (lf 778319) (lf 1062965523153518652) (lf 778319) (lf 778319)) (node (lf 1153055660596461752) (lf 8707709970787567370278) (lf 1153055660596461752) (lf 1153055660596461752))) (node (node (lf 319523) (lf 123158390063200) (lf 319523) (lf 319523)) (node (lf 125908377215173) (lf 113261912113206) (lf 125908377215173) (lf 125908377215173)) (node (lf 9003074085041038983332) (lf 6789167505832317108232) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 17248952513) (lf 936856487249608764) (lf 17248952513) (lf 17248952513))) (node (node (lf 97318121824393) (lf 13825064984) (lf 97318121824393) (lf 97318121824393)) (node (lf 130306155323589) (lf 7600977392753112088630) (lf 130306155323589) (lf 130306155323589)) (node (lf 132507057873069) (lf 1153012774004375572) (lf 132507057873069) (lf 132507057873069)) (lf 3227955)))) (node (node (node (node (lf 1106053) (lf 3506497) (lf 1106053) (lf 1106053)) (node (lf 1400875) (lf 139650460008472) (lf 1400875) (lf 1400875)) (node (lf 8781650092566125265038) (lf 927853685907243084) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 69826438324303) (lf 846766900637040676) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 1171595) (lf 3539313) (lf 1171595) (lf 1171595)) (node (lf 102816619585683) (lf 9298023791147809767454) (lf 102816619585683) (lf 102816619585683)) (node (lf 15101272265) (lf 116011094507580) (lf 15101272265) (lf 15101272265)) (node (lf 1675407238955417700) (lf 6936723459416915230756) (lf 1675407238955417700) (lf 1675407238955417700))) (node (node (lf 10330428896601853558792) (lf 112163273670732) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 16980091067) (lf 14228488276) (lf 16980091067) (lf 16980091067)) (node (lf 9445746397716005191840) (lf 140753059340392) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 68727329235005) (lf 1153055656434892842) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 1026915284114751620) (lf 1135019269370642508) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 12101460469257547055112) (lf 131954281152576) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 108807456308923179341512744) (lf 1153024867827154952) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3440913) (lf 17181573182) (lf 3440913) (lf 3440913)))) (node (node (node (lf 2483101701) (lf 3457357) (lf 2483101701) (lf 2483101701)) (node (lf 130303739125925) (lf 1144037459110920216) (lf 130303739125925) (lf 130303739125925)) (node (lf 1080987069898653896) (lf 7822347334334842257472) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 16040943823) (lf 846773497706807344) (lf 16040943823) (lf 16040943823))) (node (node (lf 43432789794827) (lf 3383707) (lf 43432789794827) (lf 43432789794827)) (node (lf 93696104730989123407855638) (lf 105564391079976) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1810587) (lf 1044957720237375526) (lf 1810587) (lf 1810587)) (node (lf 2023667) (lf 1153022670682914852) (lf 2023667) (lf 2023667))) (node (node (lf 12550627467) (lf 1523779) (lf 12550627467) (lf 12550627467)) (node (lf 1441187619047669808) (lf 116560716202068) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1892515) (lf 765699906710355976) (lf 1892515) (lf 1892515)) (node (lf 9445872510601273245884) (lf 1071953475719905328) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 26940786663461) (lf 1144001175226662936) (lf 26940786663461) (lf 26940786663461)) (node (lf 119311039013001) (lf 123159127523406) (lf 119311039013001) (lf 119311039013001)) (node (lf 15638012073) (lf 1153002877996924942) (lf 15638012073) (lf 15638012073)) (node (lf 3440927) (lf 1071984268622545000) (lf 3440927) (lf 3440927)))) (node (node (node (lf 1006706695) (lf 3375457) (lf 1006706695) (lf 1006706695)) (node (lf 16040468623) (lf 954857689606422558) (lf 16040468623) (lf 16040468623)) (node (lf 729159) (lf 9371954909019137376334) (lf 729159) (lf 729159)) (node (lf 132507192107185) (lf 140749837697080) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 18254004232) (lf 138551552344088) (lf 18254004232) (lf 18254004232)) (node (lf 1107986125593821334) (lf 1080966176425508904) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 8389369933) (lf 1004406082808283184) (lf 8389369933) (lf 8389369933)) (node (lf 17248985273) (lf 1153055656032239652) (lf 17248985273) (lf 17248985273))) (node (node (lf 86441664369572064459407374) (lf 17047249022) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1630403) (lf 1135023665873649748) (lf 1630403) (lf 1630403)) (node (lf 7852564517) (lf 738665109840494600) (lf 7852564517) (lf 7852564517)) (node (lf 141304359002337) (lf 1153024871048380472) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 31339370061833) (lf 112161729380376) (lf 31339370061833) (lf 31339370061833)) (node (lf 1679437) (lf 918836590779400246) (lf 1679437) (lf 1679437)) (node (lf 15772246187) (lf 1153029266276384782) (lf 15772246187) (lf 15772246187)) (lf 3424553))) (node (node (node (lf 2751668233) (lf 3309929) (lf 2751668233) (lf 2751668233)) (node (lf 1369155863667154984) (lf 7084369466302363254814) (lf 1369155863667154984) (lf 1369155863667154984)) (node (lf 2023647) (lf 122609506254856) (lf 2023647) (lf 2023647)) (node (lf 8892402629997261095088) (lf 1071964474192019524) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 14295408787) (lf 13087604776) (lf 14295408787) (lf 14295408787)) (node (lf 846779546229620890) (lf 9298077839840896450600) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 1827023) (lf 140751649865788) (lf 1827023) (lf 1827023)) (node (lf 8523833459) (lf 140751448358950) (lf 8523833459) (lf 8523833459))) (node (node (lf 1368227) (lf 139650460311678) (lf 1368227) (lf 1368227)) (node (lf 8412670172896167502018) (lf 138550679928886) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7449927751) (lf 6936768480020026228744) (lf 7449927751) (lf 7449927751)) (node (lf 3187075) (lf 1153029269363392572) (lf 3187075) (lf 3187075))) (node (node (lf 128104447402121) (lf 16912449560) (lf 128104447402121) (lf 128104447402121)) (node (lf 15906480325) (lf 9298113876334496874550) (lf 15906480325) (lf 15906480325)) (node (lf 132507057823917) (lf 1153018271562596372) (lf 132507057823917) (lf 132507057823917)) (lf 3506487)))) (node (node (node (node (lf 1597573) (lf 3195205) (lf 1597573) (lf 1597573)) (node (lf 1342130965958639626) (lf 918844280247222296) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 132505178595533) (lf 1008919578711687246) (lf 132505178595533) (lf 132505178595533)) (node (lf 13503584177088541573198) (lf 140748495519780) (lf 13503584177088541573198) (lf 13503584177088541573198))) (node (node (lf 11476787339) (lf 3277173) (lf 11476787339) (lf 11476787339)) (node (lf 1089973376620322978) (lf 7822347315643144585246) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 1007709) (lf 127557510103144) (lf 1007709) (lf 1007709)) (node (lf 16980549875) (lf 1153012775078117412) (lf 16980549875) (lf 16980549875))) (node (node (lf 10330573028832560971784) (lf 123158389948512) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 16980091053) (lf 17047060606) (lf 16980091053) (lf 16980091053)) (node (lf 876647) (lf 140753327775852) (lf 876647) (lf 876647)) (node (lf 14020088513050675216444) (lf 936849889374437424) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 10847144904496058220550) (lf 1144030866671910996) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 128106595147973) (lf 113263120072776) (lf 128106595147973) (lf 128106595147973)) (node (lf 16175145191) (lf 936856483759947784) (lf 16175145191) (lf 16175145191)) (node (lf 3178773) (lf 1071986461069115454) (lf 3178773) (lf 3178773)))) (node (node (node (lf 4630814725) (lf 3440975) (lf 4630814725) (lf 4630814725)) (node (lf 11879686309) (lf 837761900271173662) (lf 11879686309) (lf 11879686309)) (node (lf 1990867) (lf 9298113881832055013440) (lf 1990867) (lf 1990867)) (node (lf 9372026984762366017742) (lf 1044931881311469616) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 113810124955787) (lf 3506559) (lf 113810124955787) (lf 113810124955787)) (node (lf 101717107957927) (lf 116559507521576) (lf 101717107957927) (lf 101717107957927)) (node (lf 1728715) (lf 950360687853895722) (lf 1728715) (lf 1728715)) (node (lf 17114783987) (lf 1153024869706203172) (lf 17114783987) (lf 17114783987))) (node (node (lf 1319061) (lf 13691805772) (lf 1319061) (lf 1319061)) (node (lf 106115288670369) (lf 927851485944463432) (lf 106115288670369) (lf 106115288670369)) (node (lf 1990851) (lf 87970057535496) (lf 1990851) (lf 1990851)) (node (lf 14093884496544365527102) (lf 1044949474571255856) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 31339370061863) (lf 864783491727163416) (lf 31339370061863) (lf 31339370061863)) (node (lf 7969930299079227113608) (lf 123159530176596) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 7315742763) (lf 1044923084010487822) (lf 7315742763) (lf 7315742763)) (node (lf 3178789) (lf 1099008065410072684) (lf 3178789) (lf 3178789)))) (node (node (node (lf 9597689991) (lf 3490145) (lf 9597689991) (lf 9597689991)) (node (lf 16040386703) (lf 100066161770526) (lf 16040386703) (lf 16040386703)) (node (lf 974919) (lf 9298240000213807661152) (lf 974919) (lf 974919)) (node (lf 132507191877809) (lf 1044938478381236284) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 10134659219) (lf 94568603475998) (lf 10134659219) (lf 10134659219)) (node (lf 31339772715033) (lf 7600923341861002149928) (lf 31339772715033) (lf 31339772715033)) (node (lf 1843421) (lf 1044957720908464176) (lf 1843421) (lf 1843421)) (node (lf 17248886969) (lf 936845490656772134) (lf 17248886969) (lf 17248886969))) (node (node (lf 999887088878043278) (lf 1080963977066709046) (lf 999887088878043278) (lf 999887088878043278)) (node (lf 55531042054213) (lf 1144037462198173792) (lf 55531042054213) (lf 55531042054213)) (node (lf 15638241477) (lf 1153011673687425032) (lf 15638241477) (lf 15638241477)) (node (lf 17249067201) (lf 1062963873617641528) (lf 17249067201) (lf 17249067201))) (node (node (lf 89462576903014139050622984) (lf 131952938975256) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 1495254455082893380) (lf 1080966177365033014) (lf 1495254455082893380) (lf 1495254455082893380)) (node (lf 62129722712141) (lf 1153049057485979662) (lf 62129722712141) (lf 62129722712141)) (lf 3260715))) (node (node (node (lf 79791760605869319544422404) (lf 3260781) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 12953460905) (lf 9371765731446508404766) (lf 12953460905) (lf 12953460905)) (node (lf 2023575) (lf 950352989393338382) (lf 2023575) (lf 2023575)) (node (lf 1990771) (lf 130855843659886) (lf 1990771) (lf 1990771))) (node (node (lf 2080579607) (lf 900827139132686376) (lf 2080579607) (lf 2080579607)) (node (lf 9224218816401005428890) (lf 8855392010868080934952) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1585320401457348696) (lf 129756532932670) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 16980599019) (lf 936845490925207594) (lf 16980599019) (lf 16980599019))) (node (node (lf 1315073083908046852) (lf 954870336271843392) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 8412670172895966150788) (lf 13691732044) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16040927463) (lf 936846588155150344) (lf 16040927463) (lf 16040927463)) (node (lf 3260675) (lf 1098992670905106492) (lf 3260675) (lf 3260675))) (node (node (lf 101716168319113) (lf 918834384642424856) (lf 101716168319113) (lf 101716168319113)) (node (lf 12322920488879339946054) (lf 900825491073204288) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 130307497500845) (lf 140747420975124) (lf 130307497500845) (lf 130307497500845)) (lf 3227961))))) (node (node (node (node (node (lf 155653) (lf 3277117) (lf 155653) (lf 155653)) (node (lf 128104984289417) (lf 109963645616152) (lf 128104984289417) (lf 128104984289417)) (node (lf 131405666967755) (lf 1135012671696896064) (lf 131405666967755) (lf 131405666967755)) (node (lf 9298240007368015970476) (lf 1153049057888632852) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 900812293645844612) (lf 3285391) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 132504104607913) (lf 1008908581716361246) (lf 132504104607913) (lf 132504104607913)) (node (lf 5973385241) (lf 950362885400789012) (lf 5973385241) (lf 5973385241)) (node (lf 16443662515) (lf 140753058922600) (lf 16443662515) (lf 16443662515))) (node (node (lf 12282159251) (lf 1409187) (lf 12282159251) (lf 12282159251)) (node (lf 21207416893) (lf 9372080988917983051816) (lf 21207416893) (lf 21207416893)) (node (lf 141302345474257) (lf 127557510496360) (lf 141302345474257) (lf 141302345474257)) (node (lf 16846315707) (lf 936856486041649194) (lf 16846315707) (lf 16846315707))) (node (node (lf 95119098552453) (lf 1144021520621748288) (lf 95119098552453) (lf 95119098552453)) (node (lf 15503794375) (lf 16912957564) (lf 15503794375) (lf 15503794375)) (node (lf 16040911015) (lf 8707691939896383438856) (lf 16040911015) (lf 16040911015)) (node (lf 3547567) (lf 9003074060844199149628) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1204363) (lf 3375433) (lf 1204363) (lf 1204363)) (node (lf 12550758539) (lf 927853678659469336) (lf 12550758539) (lf 12550758539)) (node (lf 132505178579145) (lf 1144030866067931220) (lf 132505178579145) (lf 132505178579145)) (node (lf 140203907735783) (lf 1044926383753330726) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 1679493) (lf 3375485) (lf 1679493) (lf 1679493)) (node (lf 34638441930803) (lf 9298167906335885885470) (lf 34638441930803) (lf 34638441930803)) (node (lf 614427) (lf 950356289404665892) (lf 614427) (lf 614427)) (node (lf 16443547861) (lf 6936768495413189017636) (lf 16443547861) (lf 16443547861))) (node (node (lf 1269907) (lf 139649520484419) (lf 1269907) (lf 1269907)) (node (lf 1581121) (lf 954863188104085558) (lf 1581121) (lf 1581121)) (node (lf 1925349) (lf 936826796945555464) (lf 1925349) (lf 1925349)) (node (lf 139105067245805) (lf 8560136023695180660784) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 15503532199) (lf 756691601501437976) (lf 15503532199) (lf 15503532199)) (node (lf 119311039013061) (lf 113263388508236) (lf 119311039013061) (lf 119311039013061)) (node (lf 132506789388457) (lf 1098992667415445512) (lf 132506789388457) (lf 132506789388457)) (node (lf 3375385) (lf 140751448604740) (lf 3375385) (lf 3375385)))) (node (node (node (lf 1220741) (lf 3359063) (lf 1220741) (lf 1220741)) (node (lf 15906218149) (lf 8855193846986918133790) (lf 15906218149) (lf 15906218149)) (node (lf 102762089264516544363790356) (lf 9298086864632337252424) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 62129722695729) (lf 846777895753318456) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 13892837519) (lf 1597464) (lf 13892837519) (lf 13892837519)) (node (lf 100617327796375) (lf 837769597523771432) (lf 100617327796375) (lf 100617327796375)) (node (lf 2056347) (lf 116012436766762) (lf 2056347) (lf 2056347)) (node (lf 17249001717) (lf 1044949473765949476) (lf 17249001717) (lf 17249001717))) (node (node (lf 1810581) (lf 16107044899) (lf 1810581) (lf 1810581)) (node (lf 1153027620096901296) (lf 927853684967718988) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 7852597349) (lf 1071944681372106760) (lf 7852597349) (lf 7852597349)) (node (lf 140204578889967) (lf 1153049059767681072) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 57727112241161) (lf 1008898681950502936) (lf 57727112241161) (lf 57727112241161)) (node (lf 1663051) (lf 138553498501216) (lf 1663051) (lf 1663051)) (node (lf 16846266603) (lf 936845489046159374) (lf 16846266603) (lf 16846266603)) (node (lf 3326245) (lf 1153052362060709992) (lf 3326245) (lf 3326245)))) (node (node (node (lf 11208351879) (lf 3228003) (lf 11208351879) (lf 11208351879)) (node (lf 130853696225422) (lf 113260301500446) (lf 130853696225422) (lf 130853696225422)) (node (lf 1777863) (lf 950356287525617672) (lf 1777863) (lf 1777863)) (node (lf 141303419347121) (lf 107762877497406) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 1220629) (lf 900827138461597726) (lf 1220629) (lf 1220629)) (node (lf 106115288719529) (lf 9371810772940340330536) (lf 106115288719529) (lf 106115288719529)) (node (lf 1810637) (lf 950367286131720252) (lf 1810637) (lf 1810637)) (node (lf 1153056760913395896) (lf 1153022670817132582) (lf 1153056760913395896) (lf 1153056760913395896))) (node (node (lf 15101075617) (lf 109964250529864) (lf 15101075617) (lf 15101075617)) (node (lf 117111747322053) (lf 105565330604086) (lf 117111747322053) (lf 117111747322053)) (node (lf 16443547845) (lf 8707610875103090622472) (lf 16443547845) (lf 16443547845)) (node (lf 141304224686305) (lf 114361826263100) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 92919941079177) (lf 12885426200) (lf 92919941079177) (lf 92919941079177)) (node (lf 130305886871749) (lf 8265006136212335362102) (lf 130305886871749) (lf 130305886871749)) (node (lf 13429788193594314408036) (lf 87970862841876) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3244337)))) (node (node (node (node (lf 548875) (lf 3408193) (lf 548875) (lf 548875)) (node (lf 8560081976655523119240) (lf 123157785346072) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 8781650092566125297862) (lf 1080973874214862920) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 69826572574827) (lf 765702107344224292) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 2885804043) (lf 3457393) (lf 2885804043) (lf 2885804043)) (node (lf 1378164161762451490) (lf 7527136360068471586846) (lf 1378164161762451490) (lf 1378164161762451490)) (node (lf 15101272277) (lf 116009886548010) (lf 15101272277) (lf 15101272277)) (node (lf 2007157) (lf 140753864228980) (lf 2007157) (lf 2007157))) (node (node (lf 819742003734659206) (lf 12483657891) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 139101174472891) (lf 13423181896) (lf 139101174472891) (lf 139101174472891)) (node (lf 141302345375905) (lf 17181696208) (lf 141302345375905) (lf 141302345375905)) (node (lf 68727732084797) (lf 1153049059365027882) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 1026915284316102818) (lf 1135017070347386952) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 1646665) (lf 113262583201856) (lf 1646665) (lf 1646665)) (node (lf 1908841) (lf 936852085713371144) (lf 1908841) (lf 1908841)) (node (lf 3293455) (lf 114362363183166) (lf 3293455) (lf 3293455)))) (node (node (node (lf 7158066364012550996100) (lf 3375437) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11879686315) (lf 1080980466318344216) (lf 11879686315) (lf 11879686315)) (node (lf 1080978823360118984) (lf 1144046259230720112) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 17114734831) (lf 1062942981286101034) (lf 17114734831) (lf 17114734831))) (node (node (lf 2080497675) (lf 3473789) (lf 2080497675) (lf 2080497675)) (node (lf 34638307581975) (lf 864785697729937448) (lf 34638307581975) (lf 34638307581975)) (node (lf 1810643) (lf 140751649669156) (lf 1810643) (lf 1810643)) (node (lf 8523800691) (lf 6936804524210208047140) (lf 8523800691) (lf 8523800691))) (node (node (lf 10671579275) (lf 13087719478) (lf 10671579275) (lf 10671579275)) (node (lf 35738222010417) (lf 1144014372453990454) (lf 35738222010417) (lf 35738222010417)) (node (lf 1925351) (lf 936830095480487944) (lf 1925351) (lf 1925351)) (node (lf 9445872513900345000124) (lf 114361020956720) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 15503515783) (lf 900806791724777496) (lf 15503515783) (lf 15503515783)) (node (lf 119310502109321) (lf 138552156323916) (lf 119310502109321) (lf 119310502109321)) (node (lf 16175145161) (lf 1153051256106614792) (lf 16175145161) (lf 16175145161)) (node (lf 3490073) (lf 1153052359644790852) (lf 3490073) (lf 3490073)))) (node (node (node (lf 13221666949) (lf 3391835) (lf 13221666949) (lf 13221666949)) (node (lf 16040468651) (lf 819749700785061918) (lf 16040468651) (lf 16040468651)) (node (lf 8117540287063797563540) (lf 8265096221399022469198) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 1657386792527921200) (lf 1044936279357980728) (lf 1657386792527921200) (lf 1657386792527921200))) (node (node (lf 18253725704) (lf 109964249595928) (lf 18253725704) (lf 18253725704)) (node (lf 1107986675685277846) (lf 864793394311331880) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 8389402717) (lf 1098994318964588586) (lf 8389402717) (lf 8389402717)) (node (lf 16577798329) (lf 1153049058962374692) (lf 16577798329) (lf 16577798329))) (node (node (lf 10551960982613777399830) (lf 16913031292) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 565315) (lf 1135020367338766414) (lf 565315) (lf 565315)) (node (lf 7315693637) (lf 6493992579054663139336) (lf 7315693637) (lf 7315693637)) (node (lf 1153061708850118878) (lf 1153024870645727282) (lf 1153061708850118878) (lf 1153061708850118878))) (node (node (lf 31338833158153) (lf 100067101294616) (lf 31338833158153) (lf 31338833158153)) (node (lf 15772278987) (lf 139654889193596) (lf 15772278987) (lf 15772278987)) (node (lf 16040943819) (lf 1153024868229808142) (lf 16040943819) (lf 16040943819)) (node (lf 3260711) (lf 1153055660998295662) (lf 3260711) (lf 3260711)))) (node (node (node (lf 7305658333200028598407) (lf 3178857) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 62126769446953) (lf 138549069316126) (lf 62126769446953) (lf 62126769446953)) (node (lf 2023635) (lf 828737104602660872) (lf 2023635) (lf 2023635)) (node (lf 132506789224625) (lf 130852622024766) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 10182981044251920580612) (lf 1134996726899245086) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 105565532897448) (lf 9371846801737359360040) (lf 105565532897448) (lf 105565532897448)) (node (lf 1040479) (lf 1062972120223285308) (lf 1040479) (lf 1040479)) (node (lf 2056315) (lf 1153024869840420902) (lf 2056315) (lf 2056315))) (node (node (lf 352291) (lf 131954483085424) (lf 352291) (lf 352291)) (node (lf 117111478853765) (lf 116560447045686) (lf 117111478853765) (lf 117111478853765)) (node (lf 1892455) (lf 936842190108573704) (lf 1892455) (lf 1892455)) (node (lf 17248821441) (lf 8560172059089269456956) (lf 17248821441) (lf 17248821441))) (node (node (lf 128104984289447) (lf 14227767320) (lf 128104984289447) (lf 128104984289447)) (node (lf 14027432133) (lf 9298077847537477845046) (lf 14027432133) (lf 14027432133)) (node (lf 139104127639725) (lf 1153014973027663892) (lf 139104127639725) (lf 139104127639725)) (lf 3277107)))) (node (node (node (node (lf 1138821) (lf 3522881) (lf 1138821) (lf 1138821)) (node (lf 163830118498314) (lf 900825483422728216) (lf 163830118498314) (lf 163830118498314)) (node (lf 8781650092016033906830) (lf 1008918479200059468) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 69826438291535) (lf 114360216453156) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 1269899) (lf 3391859) (lf 1269899) (lf 1269899)) (node (lf 133603213631667) (lf 9371810767442782191646) (lf 133603213631667) (lf 133603213631667)) (node (lf 1843417) (lf 122608164274236) (lf 1843417) (lf 1843417)) (node (lf 1675403390463279188) (lf 936839992964333604) (lf 1675403390463279188) (lf 1675403390463279188))) (node (node (lf 10330573011789929414664) (lf 116559776604244) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 12953559213) (lf 15033794656) (lf 12953559213) (lf 12953559213)) (node (lf 843877) (lf 140753059438696) (lf 843877) (lf 843877)) (node (lf 68726792364093) (lf 936846590839504944) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 1368103) (lf 1144026468625399884) (lf 1368103) (lf 1368103)) (node (lf 12101532535098123534344) (lf 138551351017536) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 13282128667113555558440) (lf 114358336602120) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3457297) (lf 1062977062656868414) (lf 3457297) (lf 3457297)))) (node (node (node (lf 4630585349) (lf 3490125) (lf 4630585349) (lf 4630585349)) (node (lf 12684992683) (lf 1144052852273938456) (lf 12684992683) (lf 12684992683)) (node (lf 696403) (lf 8265069192104676802624) (lf 696403) (lf 696403)) (node (lf 17114718439) (lf 96767761170480) (lf 17114718439) (lf 17114718439))) (node (node (lf 43432789794823) (lf 3408255) (lf 43432789794823) (lf 43432789794823)) (node (lf 93696104703966975552176150) (lf 109962437656616) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1827019) (lf 140751649685542) (lf 1827019) (lf 1827019)) (node (lf 2089207) (lf 936852087592419364) (lf 2089207) (lf 2089207))) (node (node (lf 10805797013) (lf 1597626) (lf 10805797013) (lf 10805797013)) (node (lf 1441187618913452080) (lf 131953878990960) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 1990891) (lf 792721504474628104) (lf 1990891) (lf 1990891)) (node (lf 2089087) (lf 140749300023344) (lf 2089087) (lf 2089087))) (node (node (lf 31338833174565) (lf 11274616856) (lf 31338833174565) (lf 31338833174565)) (node (lf 128107132035209) (lf 131955220676686) (lf 128107132035209) (lf 128107132035209)) (node (lf 8855486620552901755048) (lf 792721504877281294) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3473695) (lf 1099005866386817128) (lf 3473695) (lf 3473695)))) (node (node (node (lf 2617319431) (lf 3408225) (lf 2617319431) (lf 2617319431)) (node (lf 11476983951) (lf 1008900885134966814) (lf 11476983951) (lf 11476983951)) (node (lf 974937) (lf 9372081009808703979598) (lf 974937) (lf 974937)) (node (lf 132507192074449) (lf 103364830937148) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1204243) (lf 139651063988248) (lf 1204243) (lf 1204243)) (node (lf 1515577) (lf 1144016571208810536) (lf 1515577) (lf 1515577)) (node (lf 15101305045) (lf 116012436815920) (lf 15101305045) (lf 15101305045)) (node (lf 16443580601) (lf 1153014974235623462) (lf 16443580601) (lf 16443580601))) (node (node (lf 88521357582479) (lf 107214867447862) (lf 88521357582479) (lf 88521357582479)) (node (lf 1663171) (lf 1144030865128407124) (lf 1663171) (lf 1663171)) (node (lf 6778560549) (lf 936838891573641224) (lf 6778560549) (lf 6778560549)) (node (lf 141304359002305) (lf 114361557827640) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 57728186064937) (lf 113261241024536) (lf 57728186064937) (lf 57728186064937)) (node (lf 59928551710789) (lf 927843790034157622) (lf 59928551710789) (lf 59928551710789)) (node (lf 9224444023324234301610) (lf 1062963870799069198) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3162411))) (node (node (node (lf 4899151881) (lf 3342697) (lf 4899151881) (lf 4899151881)) (node (lf 11879686313) (lf 7600878300367170224158) (lf 11879686313) (lf 11879686313)) (node (lf 1826967) (lf 1044957718224109576) (lf 1826967) (lf 1826967)) (node (lf 9445818464107209818288) (lf 140750643003460) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 14295408773) (lf 102265857007656) (lf 14295408773) (lf 14295408773)) (node (lf 1126003273486450858) (lf 9371864816135868874792) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 2089183) (lf 140750105600060) (lf 2089183) (lf 2089183)) (node (lf 8523833451) (lf 8781695105466144456742) (lf 8523833451) (lf 8523833451))) (node (node (lf 1400995) (lf 139651064479870) (lf 1400995) (lf 1400995)) (node (lf 7822338331541218279556) (lf 139650191573046) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7449927719) (lf 936845488643506184) (lf 7449927719) (lf 7449927719)) (node (lf 3219847) (lf 1044949475376562236) (lf 3219847) (lf 3219847))) (node (node (lf 101716705222821) (lf 17046683672) (lf 101716705222821) (lf 101716705222821)) (node (lf 15906611405) (lf 9371900852629469298742) (lf 15906611405) (lf 15906611405)) (node (lf 139104396091597) (lf 936852086518677524) (lf 139104396091597) (lf 139104396091597)) (lf 3522871)))) (node (node (node (node (lf 1138823) (lf 3227973) (lf 1138823) (lf 1138823)) (node (lf 1342130965958639626) (lf 927851479636181016) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 123709085573321) (lf 1080977172749746254) (lf 123709085573321) (lf 123709085573321)) (node (lf 13503584177088541540430) (lf 792724804620124198) (lf 13503584177088541540430) (lf 13503584177088541540430))) (node (node (lf 13624500363) (lf 3252619) (lf 13624500363) (lf 13624500363)) (node (lf 1089971177395601554) (lf 9298086841542593069086) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 761883) (lf 17181597856) (lf 761883) (lf 761883)) (node (lf 16443662549) (lf 6936741473815424745508) (lf 16443662549) (lf 16443662549))) (node (node (lf 1269787) (lf 131952939393136) (lf 1269787) (lf 1269787)) (node (lf 35738356211743) (lf 102266796605494) (lf 35738356211743) (lf 35738356211743)) (node (lf 942183) (lf 140753327874156) (lf 942183) (lf 942183)) (node (lf 14020088513050138345532) (lf 8560118009296671146032) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 88859811120682653817520134) (lf 1135030262339436640) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 110514274869385) (lf 123158724870216) (lf 110514274869385) (lf 110514274869385)) (node (lf 132506789404841) (lf 1153029265873731592) (lf 132506789404841) (lf 132506789404841)) (node (lf 3195157) (lf 140753326932030) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1122437) (lf 3457359) (lf 1122437) (lf 1122437)) (node (lf 130304007577765) (lf 7084306415907579953182) (lf 130304007577765) (lf 130304007577765)) (node (lf 1728659) (lf 8855446067257749012544) (lf 1728659) (lf 1728659)) (node (lf 1974385) (lf 1062946279820984368) (lf 1974385) (lf 1974385))) (node (node (lf 13892706443) (lf 3539327) (lf 13892706443) (lf 13892706443)) (node (lf 101717107957911) (lf 123156577386536) (lf 101717107957911) (lf 101717107957911)) (node (lf 2056403) (lf 950362886877184042) (lf 2056403) (lf 2056403)) (node (lf 16577880247) (lf 1044925280483262500) (lf 16577880247) (lf 16577880247))) (node (node (lf 12684894357) (lf 13826023502) (lf 12684894357) (lf 12684894357)) (node (lf 141300197695665) (lf 954873083708735560) (lf 141300197695665) (lf 141300197695665)) (node (lf 1597603) (lf 882793497022201864) (lf 1597603) (lf 1597603)) (node (lf 14093884494345342271550) (lf 1062963873080770608) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 26940786663433) (lf 900812289282998296) (lf 26940786663433) (lf 26940786663433)) (node (lf 8560226109437932765320) (lf 131955623329876) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 8255299691) (lf 1062937482520002574) (lf 8255299691) (lf 8255299691)) (node (lf 3195173) (lf 140753327751276) (lf 3195173) (lf 3195173)))) (node (node (node (lf 10134560903) (lf 3514795) (lf 10134560903) (lf 10134560903)) (node (lf 96768433111182) (lf 12483543070) (lf 96768433111182) (lf 96768433111182)) (node (lf 581655) (lf 9372081019704308629600) (lf 581655) (lf 581655)) (node (lf 141303419347177) (lf 1062952876890751036) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 12013707411) (lf 94568603738142) (lf 12013707411) (lf 12013707411)) (node (lf 35737953443865) (lf 7822284270745919422504) (lf 35737953443865) (lf 35737953443865)) (node (lf 14832804045) (lf 1062965522348212272) (lf 14832804045) (lf 14832804045)) (node (lf 17248755897) (lf 8560081975002093977638) (lf 17248755897) (lf 17248755897))) (node (node (lf 999887088878010510) (lf 1080971125167358006) (lf 999887088878010510) (lf 999887088878010510)) (node (lf 46734412128261) (lf 1135039059036438640) (lf 46734412128261) (lf 46734412128261)) (node (lf 15638241445) (lf 6494001586253917896712) (lf 15638241445) (lf 15638241445)) (node (lf 141304358904033) (lf 140751448506424) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 89464347826477860678582280) (lf 138550008840216) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 1495254456089550922) (lf 1135009372893577270) (lf 1495254456089550922) (lf 1495254456089550922)) (node (lf 68727060930661) (lf 1153051256509267982) (lf 68727060930661) (lf 68727060930661)) (lf 3309867))) (node (node (node (lf 110512261111943) (lf 3309933) (lf 110512261111943) (lf 110512261111943)) (node (lf 16174686377) (lf 864793393640243230) (lf 16174686377) (lf 16174686377)) (node (lf 9076798002143725928598) (lf 122609506304014) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 7852679219) (lf 134154378543220) (lf 7852679219) (lf 7852679219))) (node (node (lf 1677910023) (lf 927833893154439208) (lf 1677910023) (lf 1677910023)) (node (lf 1126002723126591642) (lf 8855446054063609479208) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1585320401457348696) (lf 130856044576830) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 16980598971) (lf 1153018273038991402) (lf 16980598971) (lf 16980598971))) (node (node (lf 1315106069458231330) (lf 1008913531800387648) (lf 1315106069458231330) (lf 1315106069458231330)) (node (lf 1630279) (lf 13825949774) (lf 1630279) (lf 1630279)) (node (lf 16577798375) (lf 6936804508817045258248) (lf 16577798375) (lf 16577798375)) (node (lf 3285391) (lf 140751448539196) (lf 3285391) (lf 3285391))) (node (node (lf 128105521160357) (lf 954863182198259736) (lf 128105521160357) (lf 128105521160357)) (node (lf 12322848423038629232654) (lf 918839889582719040) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 139104127393965) (lf 936856484565254164) (lf 139104127393965) (lf 139104127393965)) (lf 3277113))))) (node (node (node (node (node (lf 90119) (lf 3309885) (lf 90119) (lf 90119)) (node (lf 128105521160329) (lf 112162668904472) (lf 128105521160329) (lf 128105521160329)) (node (lf 114912858300559) (lf 1144019870951653440) (lf 114912858300559) (lf 114912858300559)) (node (lf 9298226494919463764140) (lf 1153051256911921172) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 109962438189190) (lf 3342703) (lf 109962438189190) (lf 109962438189190)) (node (lf 1080969475564863656) (lf 1080966175754420254) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 6510288969) (lf 140751649538068) (lf 6510288969) (lf 6510288969)) (node (lf 16577880243) (lf 1071986464424575084) (lf 16577880243) (lf 16577880243))) (node (node (lf 10671546503) (lf 1597612) (lf 10671546503) (lf 10671546503)) (node (lf 173731159212093) (lf 12215222326) (lf 173731159212093) (lf 173731159212093)) (node (lf 141302345441489) (lf 129756533751916) (lf 141302345441489) (lf 141302345441489)) (node (lf 16846250171) (lf 1153029268155433002) (lf 16846250171) (lf 16846250171))) (node (node (lf 125905692598437) (lf 918844288233209928) (lf 125905692598437) (lf 125905692598437)) (node (lf 13490512007) (lf 17047175294) (lf 13490512007) (lf 13490512007)) (node (lf 16577781927) (lf 8781478916191355863048) (lf 16577781927) (lf 16577781927)) (node (lf 3178761) (lf 1153051259596275772) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1597579) (lf 3424585) (lf 1597579) (lf 1597579)) (node (lf 15772115115) (lf 1135019264605519896) (lf 15772115115) (lf 15772115115)) (node (lf 132506252353741) (lf 1080987068354396256) (lf 132506252353741) (lf 132506252353741)) (node (lf 132507192058063) (lf 140748629737510) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 1679533) (lf 3391869) (lf 1679533) (lf 1679533)) (node (lf 31339772796967) (lf 9298239963929923944478) (lf 31339772796967) (lf 31339772796967)) (node (lf 1007643) (lf 1004399484933111844) (lf 1007643) (lf 1007643)) (node (lf 139104664461525) (lf 936845490522554404) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 1269899) (lf 139651064365182) (lf 1269899) (lf 1269899)) (node (lf 35738356260921) (lf 1008906383632629814) (lf 35738356260921) (lf 35738356260921)) (node (lf 1990885) (lf 1152999579059339272) (lf 1990885) (lf 1990885)) (node (lf 141304224719085) (lf 8707709976285125509168) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 100616656707719) (lf 94568603435032) (lf 100616656707719) (lf 100616656707719)) (node (lf 128107132035269) (lf 116561923440716) (lf 128107132035269) (lf 128107132035269)) (node (lf 15638241481) (lf 140751448113160) (lf 15638241481) (lf 15638241481)) (node (lf 3408153) (lf 9003056050843736145988) (lf 3408153) (lf 3408153)))) (node (node (node (lf 1351813) (lf 3424599) (lf 1351813) (lf 1351813)) (node (lf 8707709976289488486564) (lf 9297915704756752678942) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 102762974726248130400632852) (lf 8265096218100487585864) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1657386792662171752) (lf 101165807681592) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 927828394254614662) (lf 107214597963800) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 135801968418983) (lf 7084369471799921393704) (lf 135801968418983) (lf 135801968418983)) (node (lf 9224371956932425629850) (lf 1044951123436044330) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 16577896633) (lf 1062963872275464228) (lf 16577896633) (lf 16577896633))) (node (node (lf 990895282853200020) (lf 16107462768) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 1153027620096835744) (lf 1008918478260535372) (lf 1153027620096835744) (lf 1153027620096835744)) (node (lf 7047258181) (lf 1098966279136378888) (lf 7047258181) (lf 7047258181)) (node (lf 9445881521099734106334) (lf 1153051258790969392) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 31339370061861) (lf 1134999473395925016) (lf 31339370061861) (lf 31339370061861)) (node (lf 5302231115) (lf 139653010145376) (lf 5302231115) (lf 5302231115)) (node (lf 15906726091) (lf 1153018271159943182) (lf 15906726091) (lf 15906726091)) (node (lf 3162407) (lf 1153055660595642472) (lf 3162407) (lf 3162407)))) (node (node (node (lf 13355835527) (lf 3260771) (lf 13355835527) (lf 13355835527)) (node (lf 130853293572238) (lf 116558836432926) (lf 130853293572238) (lf 130853293572238)) (node (lf 2023641) (lf 1004399483054063624) (lf 2023641) (lf 2023641)) (node (lf 132507057660081) (lf 13959954494) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 46730922074131) (lf 918841536971112478) (lf 46730922074131) (lf 46730922074131)) (node (lf 12953526455) (lf 7822320299542938452008) (lf 12953526455) (lf 12953526455)) (node (lf 2072797) (lf 116012436914236) (lf 2072797) (lf 2072797)) (node (lf 1108019664322756792) (lf 936852087726637094) (lf 1108019664322756792) (lf 1108019664322756792))) (node (node (lf 123158188531870) (lf 112163273785420) (lf 123158188531870) (lf 123158188531870)) (node (lf 125907840344261) (lf 109963377180726) (lf 125907840344261) (lf 125907840344261)) (node (lf 16443547813) (lf 8781397851398063046664) (lf 16443547813) (lf 16443547813)) (node (lf 141304224686273) (lf 1062952873400713276) (lf 141304224686273) (lf 141304224686273))) (node (node (lf 128104447402149) (lf 13422362648) (lf 128104447402149) (lf 128104447402149)) (node (lf 13758980293) (lf 9298023804341949300790) (lf 13758980293) (lf 13758980293)) (node (lf 13429734148749317144652) (lf 140748226986004) (lf 13429734148749317144652) (lf 13429734148749317144652)) (lf 3162419)))) (node (node (node (node (lf 548883) (lf 3440961) (lf 548883) (lf 548883)) (node (lf 8560118009301034123400) (lf 131953878499352) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 8191291231262545068174) (lf 1135017069743407176) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 69826572574823) (lf 792723705108496420) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 2885902347) (lf 3482023) (lf 2885902347) (lf 2885902347)) (node (lf 11289920813158002606098) (lf 7600923336363444011038) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 14564368585) (lf 116010289201200) (lf 14564368585) (lf 14564368585)) (node (lf 68727329415253) (lf 6494001601647080685604) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 13745439023113) (lf 13087752364) (lf 13745439023113) (lf 13745439023113)) (node (lf 12685107373) (lf 13691617356) (lf 12685107373) (lf 12685107373)) (node (lf 9445746397716005191888) (lf 1062977069569114216) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 68727732019261) (lf 1153051258388316202) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 8412490009117514285188) (lf 1144024269602144328) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 57729259970569) (lf 116561118134336) (lf 57729259970569) (lf 57729259970569)) (node (lf 62129453998121) (lf 8560136001704948105224) (lf 62129453998121) (lf 62129453998121)) (node (lf 3375377) (lf 140750642249790) (lf 3375377) (lf 3375377)))) (node (node (node (lf 1089541) (lf 3391821) (lf 1089541) (lf 1089541)) (node (lf 130304007577771) (lf 1144030862041055256) (lf 130304007577771) (lf 130304007577771)) (node (lf 1080987069898670284) (lf 1144052856300486780) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 16175194319) (lf 801737501433020464) (lf 16175194319) (lf 16175194319))) (node (node (lf 2080497671) (lf 3506557) (lf 2080497671) (lf 2080497671)) (node (lf 93694038668630720082395158) (lf 100066832859176) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1810635) (lf 950352991003951142) (lf 1810635) (lf 1810635)) (node (lf 8523800679) (lf 936849888569131044) (lf 8523800679) (lf 8523800679))) (node (node (lf 12550660251) (lf 1523747) (lf 12550660251) (lf 12550660251)) (node (lf 1441187619047702584) (lf 109963646435400) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1990887) (lf 738678308946083848) (lf 1990887) (lf 1990887)) (node (lf 9445872513899808129212) (lf 1044931877553029168) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 8486322021408760414342) (lf 954849988058529816) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 128106595131529) (lf 139651667968076) (lf 128106595131529) (lf 128106595131529)) (node (lf 16175145129) (lf 1153052355618258952) (lf 16175145129) (lf 16175145129)) (node (lf 3522841) (lf 1153055658179723332) (lf 3522841) (lf 3522841)))) (node (node (node (lf 13221798021) (lf 3473755) (lf 13221798021) (lf 13221798021)) (node (lf 11879637135) (lf 102266125402142) (lf 11879637135) (lf 11879637135)) (node (lf 9003002018649834406036) (lf 9298113889528636407886) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 141303419363565) (lf 1062950677867495480) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 18254004238) (lf 112163272884248) (lf 18254004238) (lf 18254004238)) (node (lf 9076626847213796245654) (lf 900822191330361384) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6241820749) (lf 140751649718314) (lf 6241820749) (lf 6241820749)) (node (lf 17248985321) (lf 1153051257985663012) (lf 17248985321) (lf 17248985321))) (node (node (lf 10551960982613777399822) (lf 17046683683) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 581699) (lf 1144027566593523790) (lf 581699) (lf 581699)) (node (lf 7315693605) (lf 6789140484234552836104) (lf 7315693605) (lf 7315693605)) (node (lf 1148555360443678942) (lf 936852088934596664) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 57728185999397) (lf 12483657752) (lf 57728185999397) (lf 57728185999397)) (node (lf 13893197963) (lf 864793395250855990) (lf 13893197963) (lf 13893197963)) (node (lf 16040943787) (lf 140747018321934) (lf 16040943787) (lf 16040943787)) (lf 3309863))) (node (node (node (lf 1122313) (lf 3211625) (lf 1122313) (lf 1122313)) (node (lf 7583703081) (lf 139648580960286) (lf 7583703081) (lf 7583703081)) (node (lf 1728663) (lf 1004403881100640264) (lf 1728663) (lf 1728663)) (node (lf 141303419117745) (lf 134151156957246) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 1243039678052057092) (lf 1135014319085289502) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 103916399648939) (lf 7600977385056530694184) (lf 103916399648939) (lf 103916399648939)) (node (lf 778271) (lf 1098994320172548156) (lf 778271) (lf 778271)) (node (lf 8523849851) (lf 140748628934694) (lf 8523849851) (lf 8523849851))) (node (node (lf 417827) (lf 138550948683900) (lf 417827) (lf 417827)) (node (lf 125907571875973) (lf 123157516910646) (lf 125907571875973) (lf 125907571875973)) (node (lf 7449944167) (lf 1153014972222357512) (lf 7449944167) (lf 7449944167)) (node (lf 9482770506746634698944) (lf 8707746011679214305340) (lf 9482770506746634698944) (lf 9482770506746634698944))) (node (node (lf 101716168335497) (lf 15033171992) (lf 101716168335497) (lf 101716168335497)) (node (lf 15906513101) (lf 8265069186607118663734) (lf 15906513101) (lf 15906513101)) (node (lf 130307900154029) (lf 6936768486617095995412) (lf 130307900154029) (lf 130307900154029)) (lf 3359031)))) (node (node (node (node (lf 1204357) (lf 3547567) (lf 1204357) (lf 1204357)) (node (lf 163834346430498) (lf 1008911876090232856) (lf 163834346430498) (lf 163834346430498)) (node (lf 114912858317001) (lf 1080976073238118476) (lf 114912858317001) (lf 114912858317001)) (node (lf 13503584177088541573222) (lf 1044925284241702948) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 1400971) (lf 3178869) (lf 1400971) (lf 1400971)) (node (lf 133603213598867) (lf 9371846796239801221150) (lf 133603213598867) (lf 133603213598867)) (node (lf 1777865) (lf 14161674400) (lf 1777865) (lf 1777865)) (node (lf 13724936101522781798484) (lf 8560036937906308562980) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 10330573028832560988180) (lf 116561320181844) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 139101174472877) (lf 16107536496) (lf 139101174472877) (lf 139101174472877)) (node (lf 876645) (lf 1071986467847127148) (lf 876645) (lf 876645)) (node (lf 14020088513050675347548) (lf 1153019372953288752) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 10846928731713944436742) (lf 1008922877850550356) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 12101532535098123517960) (lf 139650862661696) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 13282160193960348811304) (lf 1044909887320473608) (lf 13282160193960348811304) (lf 13282160193960348811304)) (node (lf 3490065) (lf 1071984262045827134) (lf 3490065) (lf 3490065)))) (node (node (node (lf 2483200005) (lf 3359055) (lf 2483200005) (lf 2483200005)) (node (lf 130304812884139) (lf 92369580261406) (lf 130304812884139) (lf 130304812884139)) (node (lf 1745107) (lf 9298086860234290741312) (lf 1745107) (lf 1745107)) (node (lf 16040911055) (lf 882802294725836848) (lf 16040911055) (lf 16040911055))) (node (node (lf 9961593097067773902854) (lf 3441023) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 93696104730989123407757334) (lf 112161460944936) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 2056415) (lf 950356289807319082) (lf 2056415) (lf 2056415)) (node (lf 2023655) (lf 8560136017098110894116) (lf 2023655) (lf 2023655))) (node (node (lf 1319067) (lf 13087801408) (lf 1319067) (lf 1319067)) (node (lf 106115557171361) (lf 139650460385406) (lf 106115557171361) (lf 106115557171361)) (node (lf 1925315) (lf 828750301493657608) (lf 1925315) (lf 1925315)) (node (lf 14093884496544902529118) (lf 936856486444302384) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 22542605918217) (lf 819747494782369816) (lf 22542605918217) (lf 22542605918217)) (node (lf 128107668906121) (lf 138552290541646) (lf 128107668906121) (lf 128107668906121)) (node (lf 1925227) (lf 846764700405825550) (lf 1925227) (lf 1925227)) (node (lf 3490079) (lf 140753059315816) (lf 3490079) (lf 3490079)))) (node (node (node (lf 2617368583) (lf 3440993) (lf 2617368583) (lf 2617368583)) (node (lf 16040419495) (lf 1135001674701570078) (lf 16040419495) (lf 16040419495)) (node (lf 729111) (lf 9298167936022699835476) (lf 729111) (lf 729111)) (node (lf 132507192074417) (lf 882808891795603516) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 1543675923) (lf 756694358199435294) (lf 1543675923) (lf 1543675923)) (node (lf 35737953558569) (lf 7379562412976084877352) (lf 35737953558569) (lf 35737953558569)) (node (lf 15101305037) (lf 122609506582576) (lf 15101305037) (lf 15101305037)) (node (lf 16443449529) (lf 6789194543922755797030) (lf 16443449529) (lf 16443449529))) (node (node (lf 8191075032088930599054) (lf 900827140072210486) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 1613893) (lf 1080987067414872160) (lf 1613893) (lf 1613893)) (node (lf 15906709733) (lf 8560027915313891016712) (lf 15906709733) (lf 15906709733)) (node (lf 17249067249) (lf 140749836894264) (lf 17249067249) (lf 17249067249))) (node (node (lf 57727649128457) (lf 116559775957016) (lf 57727649128457) (lf 57727649128457)) (node (lf 12249124504285601153092) (lf 954865387798429750) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 1941613) (lf 1071971070053826574) (lf 1941613) (lf 1941613)) (lf 3195179))) (node (node (node (lf 4899282953) (lf 3178861) (lf 4899282953) (lf 4899282953)) (node (lf 12953460909) (lf 7822239229252087496734) (lf 12953460909) (lf 12953460909)) (node (lf 2023623) (lf 140746615840776) (lf 2023623) (lf 2023623)) (node (lf 9445818464106941382832) (lf 127557308776552) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 116558232961156) (lf 107214867333160) (lf 116558232961156) (lf 116558232961156)) (node (lf 1126003273486450842) (lf 9298086847040151207976) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 1826975) (lf 140752455172156) (lf 1826975) (lf 1826975)) (node (lf 17114833147) (lf 1153049059096592422) (lf 17114833147) (lf 17114833147))) (node (node (lf 1466531) (lf 900827140743299136) (lf 1466531) (lf 1466531)) (node (lf 8412634141899923931268) (lf 12886425664) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7986798631) (lf 8560081958509419560968) (lf 7986798631) (lf 7986798631)) (node (lf 3227907) (lf 1062963873886076988) (lf 3227907) (lf 3227907))) (node (node (lf 97318121808009) (lf 102266795638808) (lf 97318121808009) (lf 97318121808009)) (node (lf 8707854109071898132676) (lf 9298167919530025418806) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 139104396091565) (lf 8707709960891962720276) (lf 139104396091565) (lf 139104396091565)) (lf 3178809)))) (node (node (node (node (lf 1204359) (lf 3260741) (lf 1204359) (lf 1204359)) (node (lf 12550774955) (lf 954873077803057176) (lf 12550774955) (lf 12550774955)) (node (lf 132505178595529) (lf 1135020368278290510) (lf 132505178595529) (lf 132505178595529)) (node (lf 140203907735787) (lf 828753601639153702) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 1417355) (lf 3449251) (lf 1417355) (lf 1417355)) (node (lf 1089973376418857106) (lf 8265096195010743402526) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 1007699) (lf 17181696160) (lf 1007699) (lf 1007699)) (node (lf 139104664576213) (lf 936842191987621924) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 2080595987) (lf 131954482970736) (lf 2080595987) (lf 2080595987)) (node (lf 69823350956087) (lf 900819992575541302) (lf 69823350956087) (lf 69823350956087)) (node (lf 942187) (lf 140753462091886) (lf 942187) (lf 942187)) (node (lf 14020088509751603462204) (lf 1153022671488221232) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 10847144912192639614982) (lf 1135030264486920288) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 128107132035271) (lf 131954818023496) (lf 128107132035271) (lf 128107132035271)) (node (lf 15638257865) (lf 1044949471886901256) (lf 15638257865) (lf 15638257865)) (node (lf 3227925) (lf 140753461166142) (lf 3227925) (lf 3227925)))) (node (node (node (lf 10000343173) (lf 3539279) (lf 10000343173) (lf 10000343173)) (node (lf 12685025453) (lf 7379454321087469649950) (lf 12685025453) (lf 12685025453)) (node (lf 1744981) (lf 9298167925027583557696) (lf 1744981) (lf 1744981)) (node (lf 62129856946281) (lf 1071953479075741744) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 10671480967) (lf 11544059928) (lf 10671480967) (lf 10671480967)) (node (lf 135802102669491) (lf 131952670539816) (lf 135802102669491) (lf 135802102669491)) (node (lf 1728667) (lf 1004406082405629994) (lf 1728667) (lf 1728667)) (node (lf 17114783975) (lf 140748494716964) (lf 17114783975) (lf 17114783975))) (node (node (lf 1548449) (lf 14228676692) (lf 1548449) (lf 1548449)) (node (lf 141300197695649) (lf 1080973873275338824) (lf 141300197695649) (lf 141300197695649)) (node (lf 8929278100447367282850) (lf 114359947821064) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 115457101795695841518534718) (lf 1071971072335527984) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 57727649128487) (lf 918826688060915736) (lf 57727649128487) (lf 57727649128487)) (node (lf 8560262138234951729288) (lf 138552693194836) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 7449960491) (lf 140748226936846) (lf 7449960491) (lf 7449960491)) (node (lf 3227941) (lf 140753461969006) (lf 3227941) (lf 3227941)))) (node (node (node (lf 11208302727) (lf 3539297) (lf 11208302727) (lf 11208302727)) (node (lf 130853696258214) (lf 105563719991326) (lf 130853696258214) (lf 130853696258214)) (node (lf 974871) (lf 1004392885984198664) (lf 974871) (lf 974871)) (node (lf 132507057856721) (lf 1071960076145508412) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 12013723795) (lf 13087522846) (lf 12013723795) (lf 12013723795)) (node (lf 1405158271937331240) (lf 8265006128515753967656) (lf 1405158271937331240) (lf 1405158271937331240)) (node (lf 16980353237) (lf 1071972721602969648) (lf 16980353237) (lf 16980353237)) (node (lf 15638143161) (lf 1153018272770555942) (lf 15638143161) (lf 15638143161))) (node (node (lf 999886538786652302) (lf 1135014320695902262) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 97926681079912863791333380) (lf 1144046258291196016) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16443613413) (lf 6789149491433807593480) (lf 16443613413) (lf 16443613413)) (node (lf 17249050865) (lf 1153049060304551992) (lf 17249050865) (lf 17249050865))) (node (node (lf 89464347826477860678565896) (lf 139649520484376) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 1495254456089550916) (lf 1144016572148334646) (lf 1495254456089550916) (lf 1495254456089550916)) (node (lf 62129722662989) (lf 1153055654555844622) (lf 62129722662989) (lf 62129722662989)) (lf 3326251))) (node (node (node (lf 110512261111941) (lf 3342701) (lf 110512261111941) (lf 110512261111941)) (node (lf 16174817457) (lf 900822190659272734) (lf 16174817457) (lf 16174817457)) (node (lf 1777753) (lf 140751649488910) (lf 1777753) (lf 1777753)) (node (lf 111830139851395719213236274) (lf 17181573280) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 3691192343) (lf 1135014319756378152) (lf 3691192343) (lf 3691192343)) (node (lf 1548349) (lf 9298167911833444024360) (lf 1548349) (lf 1548349)) (node (lf 1585320401457348696) (lf 17181597758) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 17114816755) (lf 936852087995072554) (lf 17114816755) (lf 17114816755))) (node (node (lf 10773348921001831055364) (lf 1080971125838446656) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 5302198343) (lf 14228602964) (lf 5302198343) (lf 5302198343)) (node (lf 15638257831) (lf 7231952413996934955016) (lf 15638257831) (lf 15638257831)) (node (lf 3293443) (lf 8707908141265799938108) (lf 3293443) (lf 3293443))) (node (node (lf 128104447385737) (lf 1008906378532012056) (lf 128104447385737) (lf 128104447385737)) (node (lf 12322920488879339945998) (lf 927847088837476416) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 9298240007368016167116) (lf 1153029266679037972) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 3178813))))))
set_option maxRecDepth 524288 in
private def p32379 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x34b2860cd610316064c0fe8d9f0ae208cc6b681b1218142d62dd90b51b4143060b68217042a147c003800b033641641484193831606c46c08d611b2a0aa41e18d75065608cc6b6816d0326066486087c6a0cf157483350c382da1f1c3ea819b217b001c10c505f865a09ca0c9cd811ac2417c0c581931ac208cc6b6816d036242f400381970f921dd43eb9076a17b365411983c31ada05b40c581b10a3608643ea87730fee360485e8d748327011c0c950c18ee61fdc16f41938786062c0b8820f0aba064a85fc7d90ef240ea85ec32b05bd42ee2df8da2a17334fc19c8da68ee31dc400850b7a15a3582119c23102e208cc2ae9060a15f1c2c18683031b1908ce11882331b02062c1e18d751b3e083c12b8d951b460cac3218b0b162e1dac33b4233831642bc0fe8d9f078635d46d18643216e08cc10f8673170542de0c581fd1b3e0f0c6ba90af1b46190c0b88b170ce642d62b19060a15f42bc6bd818b03fa367c0f18d610ae205ac0d883c31aea173c12c8d2500ae066c3e387730fc21ffc6ca823116120bbc6c6832904e60c0c31e86450e1636842b18600a167227440150af8316078c6b090af2166062c0f18d6102d605c4146906d0cfa34b46d2804b0ace08c40c950b3831606c40f18d6103fa367c2b887e90eea1f240b590b1833242be1558d94a15b05ac1548199032e15d402b8da304b2349281ec70b0c02369c31e864f0cba368c81e8d9ea15704fc69f50a986a2427e1f9837a8f5f0d342a8844106c50fc61f883e5098d062e023818a8f0b22843f3473382321e143d746978d2e0f4c84f419182e215740c8418b831636348498da5078635d40b881910aba158c6cf8da10e221ccc33c875f0ed6429c5ca4733a12636940c58d8d1b421c441e18d750c8a2f2485487630e571cac2588732a153062c6c683c31aea2e4c853c3291b2942962b190a382e20642850c57f035e01a403586d90d9211f284fc43f08820dec6cd509d80ce11f284dc35106f5207e40f9099910a226a3bec81f0efa226c34a418b82e2011c121818aa12f228c3f150958ace06360b8818ca127159c848c171008e064281fc171207d21fe06e904e8f071e0c43f508f91421f1a846c171009e15a40c8508b9b3e1b3c6d3508990ee179a843c64f1b4d1de63bc87ca90d714843c1886aa10b16ec10b50838bfe42062e285c7098d41fe3e388a10fc141f608582d0a0f705c42b386850326005c14e50798da6369a83bc21720eb16ec839c2451b4141c63e4906f91461f5a1e1c3c303c208ec0b88047031541b606c828aa0d7416c3ff506982e2064a833c17120c10f0e1e18da520c708ec0b8856720c3011c0c946658cca369a556c27d04fe2ab21e1cd61078608ec8268d8120bf0aa46ca481986a2013c2b483768f3b0d44027856906f10f0e6b0816b20ae34b482f81b103f2367c2a28571078610fc2208d9b06a2013c2b48379071a1654830886c8787358482f81f91b3e15c42a281b10d1a415c6968c711032366c1a8804f0ad20f0c2ca838d06f20ddc26e8491089d0f0e0b5886d10de1dcc3ba87c70f3a0f0c00090629033417c0fc8d9f0ae215140d8816b20ae34b401c88190c7a1644436886f0ee61dd43e3879d0786418e00480ee9033415c696803920be07e46cf8571047606c40b59061069a151440c886d112e0d8c2c8869907a617843859068a0bf415c696823b209a36048248d9b069a154401c844120be367c2b881c320c61a6438590670f8e1dcc40c886d06c616441e9863d0bc241a63028da0a0cf36040e1857120cb05ac0cc5063838615c40b5889720c31dcc3e38198a0bf08ec82ec1710aba063282dc8a10fa941663e488a30fd1415e09d8d3ea0ab1ae416784690dcd414e247905189c2113a40ec89d1039413e342829ea09b011c0fa904b82e2062a824c171009e15a40c7504790f2411644e87bea087153c01b8182a0831de44328520a07f0a6414d80170a4e064a81ec56f0b21182626a848d0a21181630285250c1140ee0b68057033540e63c7903791661ec281ac4610f66227c42350339eba3df41938f92a05f40bc7e3503180aa15c40cd502f9f9618fc7e6502d813a131a414c88f105140ae2788437091a11f2814c1bf0366355a813c4f1092a1da4289502589e210641e5840e875713cc801439b87560e6c23e5023a02e18ea810c2fb203f1c1c382853ea03b3fac0af812d825a00b21e1c57103390ef61e184650779406e1a884490aca0dea80cc1710ad2064a80bc5cd0b96131a80ac3cd098e172c20a4127824a049c016501390aa166645488408b2f166428a8596a02322a442a500f878e0f62806c3cf0829116622f84590e71402e27983830796105c2075009843e09d413150078dfa087c18882f8a00b13c420e90038706104a800c38309e210742074fff8e061d2a7fec4f10846135c2874ffb8dfa1cc27fcc3cb07ed3fde27a86c10e061d3c7fac25905f13fce6ae8d71038635da7f8c7b111661e927f7c73905eb1edc42e88ba85e70bd426282f29fdb15bc2df86189fd7040c095815e9fd317b42fc853e9fcf04bc0ac4fe5863a3f7a7f1c4e90902132427f4fe1824605627efc10102993f7626583d89fb7368c6d086411ae93f6627484890a053f5e2658fd589d213ee24484fa812b025404c84c69fa705b410b4fd181ba0a727e7c16902fd) (ReplayFast.packedGroup 6 0x5a46388c73213e363483c8da1209e36942af87a30e161bf41828803113a1efc3cf818301de155421f90c08f47062c6aa803702d21aa436a843f1b3e03bc2a487a3030621443e1504f8316355401b81690aa6060c3df87c1113a221440187a101de0c0421f8441209e0c946cd85c505da15841bc853f092e080c86ac385078141e606e818b213e36346968d5502d2410c3df889d100641e46d290d38e220c1284fc18b1aaa03746968037067a060484f82ef1ada062c6aa816903061eec45087d52173085c10a85bf011a368c1298d24a09f31c4639843f0882366c2b090b8873707a40d7433d83020e6c19e8da68737434c15d8d61057e0af41518177031635540b48c7118e6435c14f904f0a4e14ec3448da50aa643540c1817d005e00ec01b81b91b3634b46cf839b028a04e41bb83e7098d43560c58d5502d21eec45087c7207a435286bd0d30576358415f82bd0546005c01580d501ba34b486b90791b49436684f8182a1af062c6aa803702d2154c0c187bb0f82228444287c70f4203bc21f84411b36435c2ad90d4a1af062c6aa816918e231cc1bc839b21ab367c2b881b90331434e0c08177031635540b4829b0532149c29d8685002e035406e8da51a5a154c01b81830f7a1f04451888510de1e84077843f0882366c17683790362080c0f4838d1b3e3584868c5710b2942ae8558d8ca19f092c6d18d250aea432e02b819ea143085c10a851b000e067a84bc387005921c61a6844106c106066ba818b1aaa06040d98d6103620aec0bb81cb1b3e15fc0d7806900d6007c6388c73053a1a1c11ac6df08f906060bb818b1aaa05a40c082bb046a35b484b90a1035e07c484f8d9f219619ec438818b1aaa43360b4817ca197062c6aa817702d23f448678d2d1b4600dc12d817f1a4a1eec04688a10faa0852850c18b1aaa14bc2c2857f1b46367c2a490cea12f01948668d250d0a432c6d242359aea060411a82bb02ee31c4639825705de368c6ca8d8d212e190c6cf8da703e24282867c177031635540b485bf042e1f6444e87bf02fe00dc7e88d2ca19b0aec0bb801f0539432e0c58d550aa605a40468215216b1f6444e87bf02f9418600f82a0846b060415d8177216a418411a50b583020aec0bb852f053541d604690b4846b060415d8177031635540b481af03e2367c2a482351ada0a6c14c867b01ba34b401b817b10e31eec45087d510c221c46d1825b1a4a023483a48718b7e15bc43850c99a4a096c863cda3218716fc7e942359b3e35d40c090c30576095c6d18d950c8608d484b8d8c846b05dc14d8535046a08a284bc89b06521ef484b8272a1870aec0bb8025053142d60c590751aa906060c090b191421eec44d509f831635542a98da5031635542a490738daa367a44dc18b1aaa05a434bc2371b4a1a5c6d0854f02f91a5e0c58d5502d205ec300c55f03163554017803b006e366c69683510892427a11bc1690aa605f20c0cd611aea06043ea87c7031635540b482a320e6065c28d8575000e015c6d18d25043209646b641819ac235d40bb818105320a7429385350d0a36940c58d550aa61f540b485b71ada0bbc6ca8d8d065205f43de87bf114622743f1880304e608dc181863d1b421c2c2f4c21f0c0116de3ea87c7042e085428d8007033508de0c58d5502d242146b682ef1b2a36341948711060506063ea8d611aea05dc0c58d5502d2009400b802b01aa038406f80dd1a5a00dc2db90b10536149c29a867b0d121a1c3428da50aa606043df87c1113a221443c87a1113642d411485e91b1a08dc6d080ef031635542a98c7118e610fc2208d9b06f20dec1cd83d31b3e19142f345e9831635542a990c31b421c4434b85e8a187062c6aa803718e231cc077843f088243066cd90b987e20dea85acd6d218615c481e8d9ea163062c6aa8d2d006e05a410b8d6d05de36546c68329215e05ea2dbc18b1aaa037469680370faa1f1c6b08d7502d2145c28d819b000e015c69285b720ea35b41778d951b1a0ca40c090af8f7e429e44e8803060141d60b482148b6f00940bb90751b42062c6aa81690b6e41dc10a8d6ca0ef08e411450758b7616e46b682591b4541ce0c58d5502d20a8c15d8d6103660662830c01f053140f636d8da6a037123c23e47758ab216d23b9c6d51b010f0e0b48549030508ce03581ae8327013480d418b878635d40c581b1046635b40b6819303c6079c6c08d9f0eea40f46c6832d20ee1f543b987e104e61914839503f84b6349281ec2430eeb08cc6b68171216a1dd2375c64504e51b8e37184670dd51dd60c5819303c636041e18d751b2a0cac3ba8d8d21722c2a438c219001a1482099c89d10e104c6099813100591dd617f82330eea0bcc5844775878635d40c5819303c6360419681e71b3e08cc6b6816d0362085c0d087d520f61dcc6d287e10ffe21b42a282730606190c3228da31b42158c2e1903c83270f0c6ba90ab1b1a429c0c581b1046635b46b083c3032607f46cf857120c2430c3b987e11aea09cc3228da1048a062c0c981fd1b3e0f0c6ba81b1046635b46b0857120c2430c3b987e104e6190c6d186451b42170c2b1863d0ffe1dd4585860105ca42bc81f5061846635b40b885bb1b42158c830823320ea35b23bacd610316064c0fe8d9f0ae208cc6b6816d036235ec86087d70eea1f2485850c58286)) (q (ReplayFast.packedGroup 6 0x367c0e5889b0f7622843f381810522036482b8d2c8303003c6ba818b1aaa00146cf81cb11361ef445187e30f76228444087e70faa06046b08d9501c235ec0b4851f0a3a085c6b682571b46190c30b8273063e0ca42db4005851608d46c0819901c235ec0c58d5502d20bbc148800503050bbe0708d7b0cfa0fd20ccc00f1aea36540cc8d8d06520aae85387ea8307060c2a983f4851736540078d750332363419490ae846b36540078d750332363419480e11af6062c6aa82a5038e226c3de88a30ff20b7a10dc85d0f5906660078d751b2a03846bd818b1aaa05a481e8d81054a071c44d87bb11421f9c1814181801e35d40c58d55036603846bd8d95055605a444d87bb11421f1c3f3819700120a2a0a1c7850f7501ae2ab8602801f03846bd81991b4a19f40c58d550aa636540b48c7118e60bbc6b681431ac205cc128824f0436368c692808d043a1f6444e87eb10ca0a3414882a3054a003c6c085210ada15bc1cd8d9f00d601a4366823482870bbc6b680e11af606646d2867d031635546ca816905560a343f688850f9a1f6c0a18d2504a6368c2df85750301050e046805702860872177c0e11af606646d2867d031635546ca8169049609241268d251ac2368c15580570aea0a3482c819e8333062c6aa82ef0332152484542ef9b2a03846bd818b1aaa05a428d821b1ac20aac1778da3049a094c6b68d2500ae02340cf87c911461f5c10a42ef831635540b4821b1ac2146c0708d7b1b2a0aac2df8d6d0496349402b819f0f92228c3f4851f0519086e1248251217635b20cccd9501c235ec0cc821b05560a946b08d8104a2368c2b790728437062c6aa81690436368c126825104a635b46b08d250ae2015c0468d9f043a1f6444e87cb032e06d43b9421b8a3a03846bd818b1aaa05a42ba8d610492093c6b68d25011a08743ec889d0fd60a320ccc1991b420bbc10d8da285df36540708d7b031635540b4824d04a2094c6b68d611a4a435c15580570fb21de40cf421b833236840c58d550436228c3de87d70fd2435c1778d6c8b6f3634181d06d21890bbe0708d7b1b2a09246b082ab031635540b4828b000a060a10dcda704361b3c6cf421b90de06646d0863f031635543698591039e36020ccc60101c235ec0c58d551b2a05a40c187bb11421f1c3ea8217043635b46b0824b0556432c6924181a17a067a070cd9505de358485987bb11421f543e380e11b02062c6aa81811aea071c0b482a9215a06640cb8d6d0a3642f2177cd95030235d40708d810656062c6aa81c721661eec3de88a111461f543f1827305de35b486490b30f7622843ea907485df0bbc0c0817704ae3f6c2e4809720ed0bbe0c58d55030235d42db8d6d21661eec45087c701c236046ca81c7216e16dc6b68257031635540c08d750b6e35b41778d8d21661ef445187e301c236046ca832b038e09cc31e87bf113a200c181870b1b463f6c32185c91b3e155c2f4433d855215d419e45b781c236040c08d75031635540e38169216a42cc3dd88a10faa16dc10a8d61011a40fa85ac18b1aaa05a46d185bf042e1f6444e87bf216703846c0818b1aaa06046ba81c71135086e124821b1ad90dee85987be83030dec0c0423f892e11f20c0c181047e03846c08b0b21632aac850c2dd139506060c58d5502d206c40c08d6d2142358485885b6a14306c40c08d6d031635540b481ed1b3e15241288da30b7e42d410b506182ee1a1c1639061035d0dee69f83411b4d060644d87bb11421f1c07081811b0108fe11f837b045a35b243fc17710fd0dee0708d8121420dec6b050a181c236040c58d551b1a05a485081cf1b3e093c6928d95011a0c9c10a87d511421ffc18182411b421c446d386cf1b49428644d87bb11421f5412890c68d2f16fc10c417d80ae05a434b819b0a2a146c0be909f04311a5e0b487c70f92228445187bb0fae05f428b821886f7062c6aa81b502d23654154837b11421eec34b489980c611f2402c88510091e8e3de88a30ff1086604682188f3f1ae433dc4970b661b9a19ec169036a06620c0c18b1aaa09246b08d95036a42b2070c0e105763584151818120ae19ec6b6818b1aaa05a419e87bb11421f1c12690ce867b062c6aa8d2d006e0cf233dc18b1aaa34b401b816906f622843dd90d8867b0cf43cf85531b3e0fd636a8da486f71f1c3ea90a0867b062c3328d548437062c6aa81692171050e28d819e81c30fd46d0818b1aaa03848608da50aa606040b48143045a35b43d183f51b4206040a1822d1ada16ec07090c11b4a08fc6c68711031635542a9817702d2000c01b821b1a5a1f647e8889d0cf62264349414387ea368407090c11b4a05dc0c58d55067a00bc01d80371b3634b41a88fd10a4e1a240a18d8d0e222c6439884e309be0dea19ec3f51b42062c6aa80e1218236942a9833d02d2060c3df889d1006436c6b682ef21a6363286dc7bb11421f541fa8da10316355486bc16921091e8e2dd87a30305427e82d87ba87eb0cf484f812907e943060bb86850539427e070907982ee1a2414e43f598e231cc14b83f49043214441043f5830209041fa504fa11e1eea3d1c7bb11421f5410b479f83160f0c6aa466582d2060a1fac0e1030205dc14e85270a6a1994301429787d20fd426340e18316355406e8d2d006e0cf414b80e101aa00ac00b818102ee) (ReplayFast.packedGroup 6 0x1374859473d89da1cf27f2c4ef1fc941d626f9118a007107c801506182ee41d20ccc4370331161e2c390608f5f00e43d7469782da1a5a3cfc2e90f3d3ffe27a8ffea01b13cc806437386a20dca1bcc35106f11a2e21d868a81c710f4071418f82e2063a0d7c173035d144e27885128a2313c4288450f89e2143a228c43708a1113621b844c87a30d541e8437586a20dd21bbc35106ed103e279840e845305d4114441189e61042206c4f30819104e2798412882b13cc20a474f89ea1d3a3a3c4f50e8d1d2e27a874a853f05dc14f42a182ee0a8214ec17705390a660bb8298853705dc14d4fd182ee3f420aec4f702b93f8627b8fe082af13dc0ab415b89ee056a3a4c4f50e911d3627a874ca2ab124c8aa517182c243c288bc6f7222d3ff62498ffc9fd713dc7f5516f808602028b6c12322d704240afc4f702bd45a609487f8a2cf0e1423e516586b20e4a8b1c5e11f7945860a584a507f9457e00f80f6a2bb03fc27dc48909d2046486984fa8e6712247f1873310bd456e01e8080a23310dc3539118a2b313cc1c1847ca2af1cd4377876f0e3616b434686e687470e8c23e515589e2135c2118510906b217441a50df89e2437a8a9c55d0b69454635a8757229f13d4381874889ff13a427f514d89de03ec0a6514b8742021a145c28b0665452637d86f90a7d451e25984c50e61209e44f8826a28b434c08951438a7e162435986e0a283122c08c512789b2449a801c62f20051fae44e87eaa23f13d488f4da39b46115c22a8feea27f175c397513d906e209289dc0cf03a60332801c4f7018a400a222c4350889112e22590b306d6180a177c4ef05dd44e6444864aa26f170c35d513586fe0e52227c491089d44ce3518b12a2631ad4372512f86b20e423bfc01110a21dfa86dc4ef21b544b607d8116a25706cc7184fdf89de0c8c7ef418189ea0602894c1d91ab5205e0698799902e1e626b3c7a90f2535666d48d590372359a41bc8b3106d046e039807713a1044e08d84570225449e3b290faa24b34b444451238f52203a227c437089d42ce21b90b2831710dc0c5512190be205419a511f8c5a1d2a446c88f11194476234847b0dc9446e35b859b0dc144661b5844aa22f13d43a886b50e91113e351844e8fdf1fbc459911590160cca889c25505a13fce76e81d91fe544463af8c72860713bc1814ff7825e3fdc8874fef89da3fba3f4c4ed0fd1443e27b8109025e057a886c767221709fc1a24d5581560332165c4e9099a1bbc6aa42c9859211ec1654fef9fde053287bc4f50eaa43da3f6c4f70fd944262f08e6a85df05341778332a20f0a2c1985053886e414a882c43506b2110a881c03d0151440645987ee908b18c435d46bf9166211423046bb8d761afc29f50ff9af60cca828c43720a143f62538840a1f713c421484930a1d205640b8814a1f322e441ec88f107943de37b8748a1eb01d408c42f589de0c8c17a4d558e72355427f50e989e2058c87447f9a03e1fe2879c30b068543c60918da4a1df10ec26347f985ee0be414a87f8a1db15fc2da50eb80ea0012874c1091fc1439e05c802ca1cb110408a50e38d721b92870c6ef1081437e26b84270a1d437622e8114a0af01d408a4fe789ee3f9a17ac6ef05ea3f7a27ec48709f9113e26f844e916322cc4588c7090b7182c13147b19016204c459885d0f62216c82b814ca1b713ec07d885f029a1ee640b87b8a1b30acc3f8c89f0fe1435e08b90d390ae1ea644f87a8a19f1adc359853ea197136c85a477391661dca17ac2f51081432627386fd06261cb2181c3030299229e45488a70e39431e4058813116621743d8885b029a127427f50c591661fbc15947e7863e1f9c638428b851622c20acc4f502b213143a450bd8e021bfc29f50bb8aae16d285cc4f50e061d3a85bc43709ba113a85ac437089d42ce1b2844aa15b13a44298500a14f391c1968e34a11710dc225507790ba216a83ac0dd05313fc67f88116a0e713d4316874c81130e1c23e4087810e004c044506d89b21cb22f4c5a30bd14166305864aa0af115c27f503f8b1a40f616a86e8a0271a7435290118c6218d429f4fdb80ea0e4a6d1c4ed1b451dce27687729b4b13dc08481589b4713fc42988b30ee71ec445887728f6f13b43db47f590be0acc40b87f49b2b3f8c1978d7b90b621744094d6d892e16b437447c789e212543e34d618dde3f8c4208d5590a634b645988b09a4b1bf4639c4e30bea1cba638c4ed0d620c7c39c489b90a63f8a432c3470da60d0a420c4ed0d620c8c39c47f9844e14fa3f6c1091fcd1f1e0b287c68fd31ce43f3c8b11166202c19747db864213bc3dbc4cd046a1edc45384551152215427f439b89e20e6a3ebc4f109b6144a3eac38307811f36300871a8f9722a445347c789b61db428947bf886a120422390131fc51ede27686ef046a1ce445388a911691eb642088a90f4d1dce0a6845f0e71182638186b509ea1d6c3a4439b892a0e6a300d011114d17a635a84f50b3614fc380861f0e8d16de21b86a5202e14fa2c4c69b0d4214fa1fac85d0f6d0e6e26c87610a250c0e19782ef8f620a2e459880a846b1bbc38d423389e2182210bc4910dc905fe01d817e8333123c270844c831713741b2844c830716242c3847c83031c0c3608748801f05cc2c48232800b003c6ba80e11af6062c6aa8169000a))) (q (q (ReplayFast.packedGroup 6 0x1bdc27383190e592956921833b067e445c92a8b5b02c2295459383231e6a09bc9244b2785ce2c9a92ac2d524aa275c5aa81611fb2294c429885701f640dc69687a902323f7c0398b2505ca2aaa92ac9cb05ce494e264924b85aa494c924c2eb155548fe2af85c30a7d0ce619c8b1296b301cc555433996322c2c9218b5913962c545858fe310a6215442c9037111a0584525923f160e492434686b90dca0ce41a09258a49303ec268838d2496052c05580b124aa2c448058b0ea47f134491f8d6115562c6c2d99248a4c32134410835e8b5716ac1b383b8a4bf1c0c17b5255905e1f2c92a525d84de496e03980d2a3fb02c48fe83fea4b31ae4346879f0dce2aac8fc826f00e61c446b983b51e45495e2d986e8a497129c92552558bc2478a8f0c0af23c1494e03984fb202a03ec526c161149949460b08a58a49f089c17c524d81620332925c7cb0b32134422184470e361c5c01c83010bc21774401881d06bd492635a875b0dd1490e92189d709122d42921c4850902276291bc5e1161d2d661758aab05ce0b5491b8b5909a20b540b09243139a2934593924780e6491607d84faa487134491fd23f13952d6659589dd16b203fc920c0730e6548fe58a923d80e6405291dc35f0cca48e641187c4a46f275c5a98b2516a248d603984cd202948ce79c84411be548c62b08376a45f02c48d3522d8886210c1ef522b8152004c0634835906a22ea903d207029541068208802a45315941b951318eb244c2913d07709fd48960588db8a44711dc1e052218706103290fc4a307b9487683b8500a4370f1c4244c9b80920dd2645c37f208532266448c8b0372326a90cc15f242f02e405f802c910f0dfc4434ff988363fe2844c84f2111485635a86e8a2f71d448bd518189ce4602909c2950d154846062815ea41f1ac48c9520d8b5214fa82cc0ab0192416420a520b8ad2426a904c83d10b1481e22e83fca40b0d5c1df52038bae47e2900c61123ff10041ff845d23fb12940a551fb870610ba8fcc58d0b6619348fbc26f155518c631a86310b1147d62e18602a3e7017c105461790da218430b51f188ee10528f7c04906ed47b63448fd0a3d70fec87c8736a3d303ec058811523cf1ea48d851e58852136c2498510a1bb0dfc05891b1104e0e521cbc397072a110486e47f7815a02bc3fb51e387ba128c38b51e1900a1dea8efc45d0231477635c86e8a3b7010c04151d9891e1a941b5908aa3af1b043a751d58156057a8e9c5b30b520dda8e3c12906261bf48e351d180b6020a8e7c0fb110f02c444351cd916e03fc23051cb887e0d648d18faaa39320f43da408980c602228e3c72f0e5a131c2af85c70c0547163778736a38711dc37451c1894a0f628dfc4a30e6d46f62538738a377089417c51b9812a02a287ed0371a5a3f7e87e8fdea36f1d4c37b86c10e91227e246889ea36b04bc0af51b3807e020a8d8c7b31076221a8d7c323234221028d6c75f089e1a8c09e872aa35711741c951a9807a02a400e8082a237446c8a4872ca34f0dfc1fe51a58b22212c43751a380860dd244ec10b1139468645d83f502a1467e24a87690a1d467624a87610a1d466e3178410a333214c81b814a908720cc421519790aa13fa8cac1030059464e3778738a3231784324518f8b1a1b9a8c6c56506ed462e1e5840ca313125426d8510a30f0f1c1fe5185894a0ff28c1c5491f9d46060948313028d45fe08180e2a2fb175c395517b8dee1d2a8bcc77f109945de2ad8376a0fb068416841a7834e41f28b0c5e10c8d45760d0820ea2af04643d488570a05431e81b908590a6140a821c3c707f540c602683768fef1dc43fb43e187c2131a814c61107f5407635c86e6a0330e0c1dc501585b64572459c68d0e2d22a601f80430899228e08588a180c211f21b8c3712115227e26a850e913b0414016489587ae0fec41b882c911f1c2c8ab45b78d3a16da443c4eb22c1112e21b844a910b13a486347b189d21ec2440c4f7203917a63ab85e88f7f13243df487589e64052434c047203105fe2aa817e843305ac10c4867837a40a2431c1c5206121760b6908489df05a4821414f89de053a0cbc16b032d140e2748502851f05bc147428d82de0a32148c16f0521066e0b5819a833f05ac0cf421582da085210ec16d04390d7e1a6835e86c30d341b04363869a0d8a1fec4eb07f9111e21a8446888710d4221450189d2140239cc4ed0e71054e2778152829713bc0a5415189de054239dc4ed0e751cde27687368e7f13b439f440389d6100a200c4eb08010fee27583fa87ff13ac1ff417b82d205ea3c0c85d0f011e5e42e8796905721744154777913a1dda3fdc89d0ff5212e451884a9037228c40d4801914620023dec8a30f7920ce44788328f2b223c3ca4461913e11823e9c89f0fa519fe454867e908f22a4423482f915220ba424c8b310912026404888690a3202443a48239012208a3c6c8510f191e2642887888ffb22143fe47a1910a1e82427c8a1109d1dc6450877090c32284440478b91421e2a33fc8950cfd14864338520909f2184290484d90d21482425c8630a4112a642784a89093212c2544847909a12a2230c84708c11e06424846080231e04008477b8ef600423bbc777002145d62b8819d82d6067227ec4e909f945ce080814d89de053288cc68501be0af414e50b3891e) (ReplayFast.packedGroup 6 0x1ac4159517f82c24a6a7f3d23906bd04ae095917e8207040c7f3529b89ce4a6a94ec1031fc14a6e18c92998246051a94bc78910e54a56205842ea52717dc3975291843e0bca947c4c10e954a36308873ca51703fc07d8a5aa32b041c8ca5029878e0dfc814415988ce11a40ac528986124942943c2ff0bae1c72942c0c502b54a0e09283d1098d4a060928146a45b04a41858146a2e7133c1ac922c9fe304047f89172a3d30dfc8f4527f96c649f65c3832314b949ee06d810ca2bf004c8af5279809641a62b39068a4ef03ec7f8914ca4eb107c33b527380ea13ea8f4c07523d149c624d84fea4df0ec41cf847c888f1324223526d905e0f721bdc16d02fd0c1e866837b060d49ae2fa85f7015149a62b1824520d1499e86b8fd6a4cb03fc08b525f97e6497c550526394da2dcc1918bcca4bf0c8c62c5259a1a613fa690cd1d0e22348292ac35908891a1e3438fd0a4a7023410a5251843e0be2925c21f05f549260588dcc8447088c29f5243808a03da90ac4930a25480e2208f8ea1b31ac486c88b6a3f30e0c20f83c0a2fb0c740808885065d44de094925ea21b0db407a8198a1c71e0c2f350158bea3fe25aec2e70d7221325adc4e30bea0fda5aac4970b5a0ee25a9c2950d512d4617390e296831a348be482384f64572008c82300212cce03980d0964f031420a4b258bc20f72526c5b308650ce658581650671277e210862f0ced275e360907286b712bc287433986722c2c1ad89d706322c5c173910c93af445c58a8161149a275c4d389cd155a277a526ca4d16252ab67f18a51a1fa214a526ca4d14a22cd252ac05f22b5294618c92532219293658b876321921a6c18c86fd0252444417b89dd853a009400b80a893b3010c84d491786aa131a46ec2e5050a0d1233fc62d1ffd0d6e585816106720d6c4eb89d913ba276c4d3876b0cfe277c6b089cd05ce14844e7469180ee03421adcb0b0672490c5ad835b11ba1a42484c2e72215237658b8b0911b71dac1738520900f217c3cc80d08d232c2c0b08a4b100e2c54585816109921a44528876b09fa492c429890916161486185910a86b72c2c19c835b0a4121363b58d6c86b71ae4173884d06b61dac59a484d8d720b9c24b830b025221343748d6d0b4e167c48e891f0ff121363b58b168a432c2c0b08a4b16b6490c290880796a62d445928b550d620c8c165452196b6490c58a83390d2216b4585876b0992125c92585211ada1b8c429885510be11dc34685990f32110c1ab83bf077201bc20f88db109a2c2c185880691b7493459148079616405455683448d232d7c5ae8d611651148626484fe872f18ac206435b9ada2cd219ccb0b02ca2c544e5835b16160c6419c839724861d8c1738521167a01d4281885f0f3247e2290cb0b06720d6c1cb82e70ec60c64151870b1fc6217c3cc8b0d00ea0d1413d80871b16364c4038306872f490c1cb88bf1182275c4e684c902c213fc4d38853206e34b45938fdf13bd0e5e0b0911714963f6442990371a5a242448c8fdf160d0d6e58a835b13950e062c6864a86b72c2c290835b16260b9c7f1885f0f3211a423382d103424974555435b961605841ad8fd910a640dc69689170c122cca1adcb0b02c20ce4290846709d2490c21a84c91fc6214c42a88571a5a1f2c41387a9226e294403a8a5514ae236c46e8a4d24a203fc37786b10e661afc165873707020a94306835b0d1e1a441cb884f0c7e1ffc180871c94ab3f8c42990371a5a2c2c19c852108ce44dc5a08a5516552d0658583390a42119c89b8b071ac22c6a528ca51163e2d046b08b42a26f3f8c4298837206e05843ad8609165e44dc52551f9868a09a4069513781f6221c59890f78c721d32820c57b2179249623d815e8a430ce492185211395248e0d081a705921c6e149802c8cff18244e745d98dd21c0437f857b0ab214fa290cb5b0a422c4c585816114961ae458582e71fc621542cc88570f52217c3cc88270f9613242ec8b0b0d720b9c07d8fe310be1e6442b87a9104e21543e584c905462c3403a8733226e201c18082351631148658581611fb2214c81b8d2d122e1484525435b886a1f2c2cc84430e3619fc1ad90410601242658e884d9a5a40dc7ef8b368a4303ec5858fd910a61324925843510be1e6442b87a9104e21543e58d2d206e13a442686ab0d7e0d3c4918b2b12122cb458f86ef00ea0e0439b87330c1a148438b864101a514863478691072e14842c787fd05bd248e7ef8b1a909b03ec2648fd910be1e6442b87a9104e21543e5859910a634b481b85d91fbe2cac58f86ef00ea1ccc89b871b0602201e40187fb21ed176607d8b4316c224944918075022a03a4073913708860d6c06680ad015e1dfc069880706021c7c38d85d90c8a1bc41ca8381109944de346918f072d43de92e82de96b72c2c3048b088673125c19c4a559fbe2d8248cc60916350ce619c8b14922b1fcc3f883f50eab22dc7ef433996160ce43aa8a5513962c2c48a8fd910b2223458486fd1231294e0d0820a92330c6427387630d721cbc90186e8922f2d545928fdf14a524567ec8161160e214c696903716363f7c525475594aa1d5448d8919164d1d563aa8917122a2c9a3aac3190dee1d54273872f0bae3f8c42c888d16b52c9e59383190dee1d54273872f0abe43dc89b874a96b747e490a4b278eaa)) (q (ReplayFast.packedGroup 6 0x41f29d2c31d17bd4cb69968a8aa747124c20e87d4a74339542868f649eab391c2868f54a73f09ac555539d9096220a9cdc3c70162052c9ccd1c907f9490e9218f46a49709b45554b4f969e39127f8c31b02521bf492547e986420c0c25387e8822f03fc08b8ff10f4a129c6968840a72f3d2c720850d1e81490e71e850d1e7938067dd8e0108823e8a727d2431c9d4e369c68e5ca43f126c90f539581e603d401653938252401a9c8ce33271f3cac2868f22a71b3e1c2868f76a4873d842868f5a969f3d3c2868f5294b329640588b4e8b3b16742d290bc9a2f490c0a34d0f8e064e2a66eccdd1a1e190c68b538b82520c3c928538986a610e423e5283804a10f4941538784a21d3a794cd991f32074475f42cf88da10ec14f82ce9bdf3c8479484411bdd4e161908a5ca7070f041dd93818ab6426a9bfc05b26fb00f4042537b8c5e48829bcc0bd201923b647688ef00594dde112821f01514dd631783aaa6e7124c20e851090b702ac42d5255899e49529b8c10701b600b2955c1cb255546be08091ae835b05cc0d64a7d863e29f29b7c03f01014c360e7930ca6db1bbc638536b83d629529a3c33b268d4b8626b92e0a5bb010496e5131892a44c20bfc16902fd4d2e246934aa33b13648ce5075891e41d2961c61125861cea6d1c6ef0642368a9b4c4fd10b22234326501b886e406a44ac3c711294d6e1ef935b1fc5469e1e391a6a14f429c19383291c613ece7b2832b1e9d3bd621f893e92433a644904edd89224b3a74cc9130bc2247a6aec48d09aa422a6accd5d1ab207140e88e989d971c242634e9789e64d7a6d4cfb11e7619047d9418f83ee063a6aecda91dea06dc76548679aba3b744338e970392358a9b3c6c708f94d9613b8344a6c71ce40a6c45f02994d8603984faa6bf139c1aa843926bb04a437e84c696b7106c5ad493f86a24c0449f4b5b86a20d545ad535b9066216276ecd5d1aee3aa40db8edc96ab0d441a98b54a6b307e482e535789224d56270844ca6a71244226535192f20d644bd499b932a263c1ac899aa69f1d5c3a5534da60617fc2e28746a033107c80c534b89aa1132906c6a321911c7e2d0920c8b9715ec2e5853e8bb312543ac86b522621d342ec87488e331c6424d871ea18f431c0a850db8936129c86d52e58f7222f439d50a995ca28f41918ac69a3b01242b090a88c4718a4311853e996706841674cab89e613c49724ca189e613c468692e51a3931d60bb817505f50ae635882b898c3175429f486382d6218a0a1c1430521317e6308ca11956071462f4c61996631840dc8c74996706dc0e88cb2a667017c0404c67a666319a9a4d2a90b214d0e9a18fcea68f13c427b8166a68b413c0cb533783e64cda9a1c7890f854d0625c84b724a14cce9998c75039232aa999c1cb26654cfe2c281aea67b282c4d58d611425336e1e386ef25e9329e1da8084835b14c40d6802c98cf329c63381d119b54cee2bf81aea673017c02d8260a66f15fc02f81aea66b16ec10e533383ae317a998c5b90bcd34866908cf6a65f190c139532d86420c7c538532b8dde368a53ec32314f94ca602a9312a64f023410e532580aa0672991c3ef25294c862df821ca63f0fbc21552ab8a92190c2b792ab21994c76321931b8ade164a98cc05726254c5e1908ad4a62b015c0cd53138aea066a988c63d260517be2f7853ea61f024c0634ebd80ae15c40cd4d9790a21f426a9d09f04390ae60808323122a0ae2158c2b1039e07346cb42b19d7a07646a942af8562117c157530d839607446b8530b80663f3a984c3a910314c1e28a851b0bcd4c16062910ea607170c2ff53018922137c351908a8c4f189c1c4840ca5ff0df43058414a5fb0ebc2ad804306f145ce2419172a5f7155c2af86e0a5f3121c96352f7890e140a97ac61125e61cdc22a845b09fe48241fd52f3917222ec41e907707f6114c27f52f18b521b9a977c0430ab60ebc1bb4e839d0e38fc3228e82a5db4bb47588e970382355a976d2ed036a07346b152ed9b0606dc77152eb911a2162974c4df09c6426a747c5610aca1caa6aecd5d039606fc0eb8d4a9abb3a3c0e881b91ab93a3e7478d4c9c4b350471281b71c2d4b9e0dc81bf1d494b961f7842ea5c71e6442f52e18832143a96fc27b06913a3e0e28e8ea5bb07dc825418d8ac6063296dc4d5091a144a96cc16106320d1a8fcc5b123f1030626584fe8177030405d802ca5af03246df52d5a5a610aa008c01106c14b4e33c840b0ce14b46025804f08994b3e270908a94a3294427f52cd884a17d433c52cb899a132c5d65237a46e2c62936d26d10a94b26270922ca58f133427f52c58c723ffa961c4a307f54b060ae84c308f2105241ac3c70c220f7441a8736a57f3fa439752af81923732873d29d255e3f84091815b01ea041c87352bd896212cc17c52bb834a162a1e7cfeb079e057c44084c30716103a1e7c479020e103c1e7802c8317123c0c552b98b8e0f4295bc48f07814ad6071802ca5670114024844ca3db0be48f682f2825b4a740ae815b020e04b2958c6bb0e994abe2708fe1253a048c234810702b611340498049005949a60239268908b1d24422874aa55b0c2c1a352ab8b264aa642887c4a32f20bc8cb52a7825e056a952c46908f20efa951c5491f9e413c0cd47678ece31ca950c25902bd4a7e35882caa537) (ReplayFast.packedGroup 6 0x4549d682df01d2039c3fb54e580de01d45b3849729c953a6778849116ce01d408a80e5014e42dc052906923e5539ea4e85a10b52407c92790eea9cb0e0c20b83c0a5ff01dc2c780d10c960e5405592fea27709bc80594c5082e02ac129913b1e35538e16d8118a75b03ec42f879910ae1ea49d68118a21702c4429903701f617c424e814a8947052427c81670616128c420c76b121117c624480fb10be1e6442b87a900e64eb49b044a3829213e40b3830b0252139413f949d0be21dac88582d505d6128c42985030a02122426689f2894734b42518bb716d643845dc44a39a5a40dc05884a329c60404420814b13ea2b0c24e9360a9c72dcc4f08aaf29c3133492354df816246ba8c2c837206e02c40a8814f08ba4612a3ec0fb02a117c631785f128f9537624492c68be3130420d918b0c4e0d4c80f85f107ee156c339547d89e60f2c20d947d2315536e07290528c2b13245d340b3816618548bc54d988ee104a685c4411e6d3286023945c922f10e448b43e98bae0fa41f78ca11a16131aa6bc4cd046953561e58410a9a713242215207879651f420a4b2984e22ca2251c0b1106e40dc25384a3240d53461e59370a99f01d48ab520181624802a66cf7d0e223ef29e0c0bd2781532e40d886e900320043e454c9816247faa63c89d05a14eb69d68114a98b0f2c20b9220a98701d40684ff989ce17d41e5841b1ff2189c09f8c731d1e4522a60c4f30c4e43be29f901f21dd466e055919a9de304ec0c543978796106c1cb4ec58526038a6cfcd9f1d8a06dc77851bb832a182c13050298b1a191a098c131237600b241dd0290c220f1c1bf883b23d6127c23054bf8ac2426a63ac12918e952f6a328c06a977386c0d98e26a97300cca5bc54f1f9d52d60d08264a967153c8665277a4ee44b424e93a890f70c14402887a901320243e854b1889a463485a54af86fe4bdc42988372085489e9138812a95b0c845c354ab8096412aa54cd491c3606dc71354a782020c740a853a586424e92a52d2eb0c95528e1908c10a94306f4994549f864e0cac7194e55a14e3952a4ec17702ea0bcaa4dce8f213552665bd900b16f9525e2588748a92b0dfc1c9549384c6524603281aea91f15842af908a907f20fc3dc814a90931bbc424489980ce22629d5c4cd2755523602d802ca91703ec0808a00a9130fb464d5487863a04041775485909e225a800c4af200140e681c80d0a86f50dc0a754838a5200b2a3bc70328ed1e6e138833081d71e6c07545198522146433254818aaa1992a3fc09507a150c61eb94310e2d51f623584c6a857062c050942aa8f71064288542ba21a50ac9ca547990121f12a3bc62d23ad51d6204847ca8e703ec0a554718c5e19c2902c37d240951be1368334a8db09ac199546b863a2d8aa34c2712321519e1bf9398a8cb0c8c5e7546386b22e22a30c30f028d40b681684c6a8bf1b0c8b3539981620f1c9cc4afd84d62bf2a2ec23127a1516e36090b8a8b315841b9545786263feaa2ac493083a143aa29c2470bae0f729ccd39902a140b6381902d28a30be42e9c5d307a1513e1388334a89b02bc3b8544b8c1642e2917c3c7245d512615e847c8ebb1d7433f50cb891a432aa23c493070610741dd509786a6425a949c7652525478e41787cb23c5089e37e82f9200e089c30154458f1e0342a21c78f019d473e1bf91cea88312349599408a87f15842ab83b8a87b203c199543b813e2272a1cc88716f950de81c80cea86b09d458554338156033aa18c3570d1a3572862c6ef180d229e14490c486070cbc181880d094e229aa17c77f0f9d50b64108360980330041908c2aa85722741ef542989761052a13c183035d4fd629193f49d9714ec29b83551d95509620a8659081d508e1178604a84308ec96e541f80ee270a905c04f2415507603a8d48a8373a3c1b94d679ace0342a0cc04b2145505e48a8323056550560888d46a82714942938708a823037414f540f8d861af47f4540d89c2114482993d723dd502e1c5842ca8131234865918d2695501e1d488a906ed501609c84c687bf0e1c80d42298b9208a21edc3db09320f7aa01cc2b06462f62a00c26f0c994ffe9fc8561098e1c1c2ff5177874e45da9fbc2eb27ed4ff609493fb8e060be29fcc5610b8e17fa9fbc27b06854fd629685fea7e7352496bd2d71c854fc63888fc2a7df1a0c38453ed81620ff29f5c05b01014fa61228604a7cf0b241688105053d4f9644e802d27c706a416853e1845a4f429efc56527bb012484d53db8d821d329ecc2410c094f5e2af856108a14f5629385350bfd4f4e13b8342822f0c8c08b53d1812e02a29e7c64f04bd4f362b390a2904713843d9d05310451d563d98754a7970e2c20a53c989c2131a9e3c21f04c54f16279838320354f0e10f825e81971e5406553c1818600b29dfc6710c5e10aa8f9d1f304214dd620f93748bd717ac29f51f3a3e6020a9dec41f0ce54dee13f8346a6e3107c9bd526781fe499a4aec1231fc2056c049937092b7256c4ae802ca3f70efc8fd83bca7070e0c9c153bb86b23e929dcc1eb276f017c04253b585e60aec12f53b389824ec62088415070610ca9d7c4c7202e4eba816c4f50e0640b417c53af8c720f42575c07515d5208e40c845085cb0b9441153ad82220332225c48f08954eae89693a9a1a63f529d3c46708d2)))) (q (q (q (ReplayFast.packedGroup 6 0x309626d81650a2530860b18fe08e8f1c0c3a34c1d871e0d7a607c31f220e4db2606c4950eb2144a5edc27122421402569c32115a52d4635a90f695a734b481b9510941f2ffc1908c209417301c3088c02921320dc81b94c88d2309ac348483f8a02140c24c883e91bb133428048c9816240dc41b91ff0e99221e19086bda30a214c8e4467580c649ea1b8c6a509220dc22f8d3a52659111e24084468b571af490943e587ca4fe2212c48324a9105e1c691ca86d3139c8e34367899a368a1b2c6b50eb641ca19bd1f10e990b960438004846b167c370414b8922109205ec23506ce0d945c38497029213e40b383671de202f446588c91416283c24084c91fc62944429885f13ee40dc41b879905ce4804504913b201653141c184171372096c31986370f3e16ac16485890d0a1aa205ec3e9091203ec0a484f902ce0d9c2818853206e34b4172900b298a02ac305814b094e1cdc3558853206e03ec80580ab0296127420b8383298a122424b93ad0be201bc1dd83c106a20da42d98ac511ea0b9c05e825b298d0b961b383e90912140c4298337106e40dc172920116f90b962448c1d0162442c9d68ad300de0b921b2c365029213e40b38325014e0ce2251c073159d0f2e056944c86cb0d9c11a8b8706ce278c1b384a310a60f2c1b244258ec61a8c5a843cb8796122407d88570f52209c1b384e516f201d408a93ad01ca02ac9a9835707260df41f6840e86cb03ec5be8837206e48044438c0c866f20dc81b8bdb24022f5211ac23510a63f8c0a484f902ce0d9c19b836516ba309450583e917ad0cde97b91c3140a237424492c7181d08d611a83670cea534419b8fe31fb2282a19bc5ad084a052427c81670ed621542cc8ff914260cdc13f92cc866f282c240814909f2059c508950f1ac20cdc4844ff98b5a20dc81b876b01f63fe487e8c212a1247f27fcc48910ae1ea442a859912120b5417582e7023201cc5624909892e16b43b5884d0dc611dc35c868d077242dc5eb4675846a052427c81670ed60d9c48483cb0836470c33a831916b6466c4648ff8a3873f8c97b8c088ceb0d9c0a484f902ce08d4484841b10aa1f2c8e18a111426282c264876b21fa27dc37782e704fe18bc1a292870ce9470e1b3814909f2059c484841b079604fc8cd4c1188ca470a484c9e3106e40dc07d943916f108d60a484f902ce08d41b2c4910ed610942d6836503160ef41dc847700c21ba4175936e846b052427c816706ce08d41e5841b027e24248e792f69213304487e8908a39f278c8cdc489170e43f44848075233524263b5890917a108d60a484f902ce23741b38235094523763b583190bea1a8c39544a3a5ee140c2448a04846b0d9c8e7814909f2059c42a88dd0f960bfc09e84a30d1a535c5088c1f01f620dc81b80b1110e052c607849d0469473e41b9037142630448e78c2091bb1dac46e950fa1fa1dac48489f691bb43f45be80fb106e40dc443910b17a22374567519ba3364eb29f6c3210c225412479c10111e54726058950f0a06127424c8453029e47249f6483f88ae02c441f83feaa3318e485c551781621404429874f206e20dc8ffc60b23fd545624e8500aa2743f45b250ada1fa42b23b9c3210ee554460a78151094e1162a87c501230a214aa86c6370829542e27283ed089934961898d24aa13182c13f8676aa0f16bc3745505a06e34b439d873d094e0532a81c6852a03159c35454ff8642202c40988851a5a41dc9388458a9fb0b5437354fb85d21b9a3fbc2e90fed4da62c79368a9f31adc37454f78b1e36aaa7ac02b003603da86bd0d71fb153ce38f8210a9e301d457354ef834a083aa76c763241953ae2cf86e8a9d3434c08a54e78abe1aa2a72c7050e0e1c7c80f86b70dcd0b962d982e4a9c71bbc38e51118dfa4442a69c43d08760a7216bc2d706654b0e39e845b25850d9e0a484f906ce4eae1928166a5ff16bc8ae517d89120b648be525d8dde1cea3b3c7a50f5240dc42b8766a3ef1e9408c50b786ae534a7f7c2f9098e092c126846b08290d9e1b384f9029218240b34fdf80e6538a496d07707ea1d9e7ea849d22990fa624480fb06461ac452890db093a3fba1b3c367029213e40b386fd06261d9c3b186fd062604a427283e90e5d23ce3588fee911f35b424b888e8fef1ae42d793a70dcd128e24890b688eb12249d5436789461fdc0a484f902ce0d9c4f989f5118a27c426682e70a02214c42b885f10b240dc41b88270f32223490089eb079611d44da826f2276279c24392fe88eb0f2c27986b905ce0c2c09484e5274e068413d81a729ce0b24105820f0dce0a54020856701063bc435443679fb2217c3cc8853106e40dc244830b293a04a4496847511e601cc1b39201158523ce05391f701a50d9e037807500e623cc55c8ab5092e53141c184170c6e0eec1b387f888eb1ae4173830b293a04a427281a104f641f416484751fbe4eb4055825d01420294178891712453f7ea4e806f00ea0b942d085a90b6624e43fc492d8d720b9c185949d12960284052889d05a20b340d4871a8fef1fdc4f989f513c21334870921d11751fde2518fd90fee029c58d47f78912052427c816710a6217c81b88371a5a1e647ef8b7124022dac3fb925d155d1fde1e584f3125a24ac49488570f5203ec185812909ca06c4175827b29ce53a45b694e50232) (ReplayFast.packedGroup 6 0x122c03a90dc93b30ee4aa7856513b140561da843289c7138c80a55af8d6e166c3744c1d806a3072ad6c023005604349c455ab89221ba2820c6b50a3e41043a4514180f245028fbc43d086e12fc68b4b3d807e03da59dcaab273e046cad589d116762cf407d9185090a47daad5d5ab13aa02c48c2878f0d2156ae07d8d6701622c42ad4c4891fbf03fc7ef511ba6021a8c26f8e8f22354ab60b092acab4f058487355a582ba056c23d84c50e91269e4e68101134d54fe0588909288946b698091ad0ac254fa6b3c0751ace43d2869c0e524c92d268699264968b2d242108b448ca7170c3298602ab47125428855a187da45daacfc55b23dd56760888d3cab370444018807aab3311f416194269b2f15c46cb55978ae207146cbc5931b2e40ea04ac04901291dc60b6808d00a61dc2acac8610c31564e151829cab2300f49f54871807221c2ac7c05d01015636366847cab170ea404143e7a62e28da04ac095098e0f9c0545533888239d284cc553071e0744a9987c10f8a426442886930a3a1652ac4c55b20a701241bb9053213501ae330806a831f01040c75587808648c2ac2c4770dc1560e29a86a8a52f165494b807aab030e34041557f8c0a180c27386fb01290b5e13582d6a4c317dc93053a1a7423da2abec6b920f955ee190950487ff1ee445e87b5107a02c430883fea4af125c35c82e924ad55e62aa83612aef48e40bf55758642541488a557388aa0462ab8c03d010555be8ca847caadb4b8c348556b899213345df4d118c8219146885569825e131aab3d12302254a3e1ab8392866f4a3c19b556581060012ab1c71107b555862d9954eaabf09ac068555d89be131aaadd1210a0118c6318917aaab30d64a4a555780ea034a4aed181008a2572aaac55f0bfd17362e683d0a87b1ea4a1e55538ab61b82aa8c5230af61aa4370554f892e0f02a0cc56728320bcc95e8685211a466aa4bc6b5292e3032164c17702e60b2260ec54718394fee09793fa9f2315d42df8f90aa9b090411d8ec6aa97423c82d903b0a3608626cfd54b1d2a07146cf554b82f207446cf5549864203ec9cc55479b5e3f141c78facaa8b155c2ff520789e613949035543818a1d3c26084c5082a11e40af5541a53a485aa9fc44f260203d41bb5145a28a13fa859c42f216610c2735ce6b0c7e39b2a9ec5bb0e9954ee530835914cd54e621d829e87230f5c31f8390986309bc6185537a73e2c2aa30c12928c13cce27a8743012a54c42634f2f9e5e3ccc31f8f30aa6b51fc2634d539aa613baa99c55326154ebe27a8743275d54c680b840507a14fc619980c9023108fe2da86b9047d3f1e9f88fc6a47700ec91d46218c42488299dc1f12675532e0188545071e11041b094cb0b294c960199325209e3f3aa97c6110dde46444449043906e34b4821952d88b61cda8ffc04523fd54ae24482caa8f7135ca3d434382c20d0aa42c12f200d1a56a428694aa5310848cf55278d6a54963ac914eaa471064a6a54ff82c61fb2a78c4950ec24d3aa4fc769269d50b60f98084a69f136c0b185128bd317a437f934ea83f14bc35447b1901653fc3d88d2d237b11548de457d8e5a1b8c372857d22911f9e16c87e6924b24943a752618dfa0c4439750bf8aae1b8a275c0c109d6214a853c34d24c1395672a90a7293e39123a6d0bf0431147e35a874c8287145c28f81430cc94f5e9eb8451216a0fcc24791ee98c310e421d84bb097a318234cc5510d31287e50f807329e1287ea0f8a1ea64f16ec993481f8a9e00dca1684ee8d331104438881f0d311df6220877d10e11fae23482c12a3d14663ec90450fd614629eec55b27b954862bf951ea123157484843b7876e0e8aa8fc00f035e01a423e542d8f861104a164015803a0054040551d8b760862a8dc641266137fe01b803b1bfd54561619336aa23154c01b8fceaa1f06d47e755098fa21f7c7c8c19b000e0872736cf911cda14347cf526585b2499287ac48b21e9535e08494d1818a5326091815ea98f0f4c21f8359193634f2a21c0b11212510aa41c19504c9505e3589416a89b06dc0e48edea8734dbc8fd8432a7f3364c1c78f72a75b009c00d80a8a74b15948f7536f892e1254219532d8f7a05fa966c3cd08294a8632186451f91291630891c89483291c52285e114814a1e2699254a4db4234851855d077d49561e385e124da140290dcd6122434b8c06750f9a1f244827ffc12f229e3ffc23d92a0a0e308548389064a42705c4a4190a2a4033d0c3218fb6a3ff04ec4ae435f8a8e218c1af881b0f9147f638184f520593fd609787031fea42e264cc48f2565325e64b8c99098d47c627b8123122d473e35c91cb85d241f28e4c8371a5a0ffa8e3c62b0dee4d3a8e1c49509b6143a8dfc5c90b8a0be28cdd3530d5144ee0208190a243383c70881d51c2d442e091815aa1f343e40e581c71c9943e671d81cf1c6142de2208ba68ea71bdc26c87530e590ade35882b6a06b139c37e83130e5d3fe613c8ef18c4619c26d1c27706120d0a6b0c4cb0a0112664448891106e41dc28085030932114c1fd44eb89d6132c90d483f886e10ec35444018246040c185922d1a2e03d44ae43ff88020ffc22d91be82a720fc39c88b7117611841fa84a102a520fe253849f206a054a201c90910a6545441f414f82a2053c22e845f094a129c20190f90e7d)) (q (ReplayFast.packedGroup 6 0x140442988371a5a2404aac895f18e21bb49c58b189203268c3b795bf134110c61fe82fd127a13e41a883530c121ad48a89117217210bc4d089831326234c30582710912322c24c864b131a163424b83b887fb0ff4a9282fd12e20d44980801b005610c44b180f722fd10c64b384cb11963f544298d2d12ea0bf44b883fd0ebe0d44980896909f210c44aa91b7092e259421593ba886331c437684e723e10ff627c835100360d4c011842f08610bf627c835100360d4c01183fd085e0bf4218c43112ca125c1dd83b90b66020217ec70b0a5214dc1fe85ff09f210bc48087ed1cf23a6448982fd0ede39fa17ec12f05f9244e1848e590e22368c73f86d31cf924060b0890107fa133449e897924aa25fa480c70b0a6e0ff427c842f127a14c419288dd10b2223448089130c761dbcae58fbe92271ad485c8d0f0c1651a448f49018e162354687891291ab26443b795bf13290ff6aea89370e1624f4aea90d3099a45442808853106e556442b87a91a5a0d441a995cd11aa12241fe896101fe0b6491e90f5023224044c7806f0b5e575e24b83be87fb133428083c710be1e644298d2d106e0d441a9853100461bbc9b690431216182c10f827904c6097c05581af234e0ff42d7895708ba116c24b952b077e01bc068832b09f557364ca936d12b1556649e84f9003614ec2948023236e443c24884970d5202ac21580830fee001447d88cf234e2332869c96712c6573442988571a5a209c3d490d312d21204aeb8955236e125c465896500ea5562aebd36d2a4a25d2869c351092213848db88cb26a6255424490d2abab57543b584cd22e22554465923d11ee4b7e17592deabab0c2c0b0937aaba709943b5853100460c2c29088412ba30bac0d74cdb8996336a9bdc76b26f5573e0538906aacb18443588736886313e41c6843111960e3400d802300ea5592ae6c35111ba3f8c4b8930112d10bf610f87030a7600ac17e48d591a6140446388d510a634b49b6555f80e6557a17ec29d05f9572e4a5861112a552be0b0937aa5bf058496f520988aa1ce2645c0c12412322a1c8cfe310ae209c42a882f0992121c1bf83c706b20e44a5755c985b243d2ae3c0ab02b957160588dd8ab874d2c93c8d5c91f701d403988faab83234c03a898cab7f24f429b85310c7a184431d842f1f7d267e26984cf133d56f63ad851eab770d4400d802b004e008c474930111d939b631d86111cd956e62148b54a1bf12543b490dea3ab04248ea52ff85d209f497f55b3917641dc2814d6d85d235b2aa7c351260225324cfc351133e4c044cb43f786a20d5427283f6aa4b1ad43ab9072a8df0b74a37491789e2136c0948916a92b1ae49c4543d89e24d7a9c4c4f1092a4e2289dc1ff227546de35c84f702124e228d6c7270bfd44f625e84b708f944d62439134a08f16e42a785e5208e4c2a30ec30b05e5186e30d851b0c39135e26b850ea24f03ecaa745eb8be617aa891c545071e21c288dc4950eb21b82838c22b031d3bd60fd93cc9a4b4f343704b4586fe0d641e39495227a0ff259dd07711b9296677a8a58966f4b1c22a919294b3124488d486b82d615d443543198632139c68b491d8c22410a1f0cb1929e20f823b2c0ff235917d62b8907087c32cec0b28a4b07c217d458c47538d461cb22facb0b14b22c1c18e81010bea276c89389d10ea6274c8ce842128ce27523a9c7651a4a273a2facb0b0ec217d458b9127161917d608082d9063a136445491e721ea1e943d387a9206e20bc4078fe5065e127425282ff166e175c1ee8b450bea247c48e8b5f0c621d4a5a2cb4523392cde39790350dee2cda52ccb0b04e229645834b438666448c87a4a5982020c744e582d9235a0ccc405903721fa529c058919d14b245ec35a86392a4a2cc252ccb43083a29628d6c07509160b64a1e8118a22b09c418f8b6122292cee1cd8b18915303ec87e82d923c90f8658c83e1236e2c6a1f0c3e11631109e45188a901010f861cd95b302ca2c2c19083e1224e0594585919d209e109c2108aab235a428459d43e1ab66059458583210ec2467458484d909e21bf4094903519fe0f841b455b784e22c5aad9d5b32b6b058c52555b3a1e2292a098cc75026146e626383e3237156c62868f2ca09f1ae4174904eaafb1ae42d782e90dd1541e4038502a7db1ea487a52c380de47ea16bc31f05ad226eabd889aa3cb1e9487a49158202245415b49d78eae275a7edc3591fb5442618f90fd05b24452827c4950ed2541a727d04f26512d8669688370c224b0a3ebc4950fad2d362489050965b1f1c5854b2b8642053a1ffc5e10dde538c30890431149053e30883ff0162053a52bc0c5254d1c6658689cb23ca1f1c1cd863d22aa181426d9373161e1c648848b0b09b62d345968b2b21e2295c07d80b102a230341ff8b60965b09c426d82d90666202c6968c0d16c21844358873c8e33136c90a8b0b0e322cb43ac8b60965b0c7c1908b2b21e2295a38cd15509b64dcc5878b0b04e218f430285e124860a1c6068719165a0c7c58d4b2d964654bc596471989b630349b990f10f3e0ba43468e4f064e1c644528b1b14964fb45885107a20e1cea827d04f261547968f28b169adb0424abe49d9892a43ec21485ad1ada1354371847713b1415e2459056a5a30dfcaa451e781620dfc07d91e721e941a69689068aa9f) (ReplayFast.packedGroup 6 0x2966569885293b3143421949a185d20a6a4cfc4db2429264e1b992292aa5264603a8d9c931b196c94a47b186421ec234cc0390d311fae23d87ea86bf00d41af497f8916533a488c03b122125f63af8a5892f3122c8f44975899648f24b6c76913b125ae01d9578859f10f416743638aaa0d8a4b4c4cb133d223e35a911a8c430f3431048718aa221c22e9c0411de9137611d9358831b09140c6409d813a174a1b8c4dd06e1184e5ad815a8167184c059484d909a223a41dc4ed1075259e244926692cb132c9ad441787a6105a4b0c48924ed257e080941692b710e476542cf88de0b3a4acc4892259255e26c929292ab1354a20493d864251921b1c03b06c5249e291852f0d6e1684492d5ab0d5113f6ab684fc923f09c4a438333093a4874409491b83560b422d5c7050b55245e088807a92271394270909a922315547f3817e92173f0c76781d11b5924060038003268a3f3a47fc0491a3a0fcc95b923091ef3ac40e28e9091df48cc7a5477d8aa21df2475c8eb11de3fcc0ea81d31ac523be4758d5f1dae075c77148eb91d623bc0de81bf1b0523be4758d71038a3c72475c1bb038607046bb48e19b1606dc75948db8a4a560a46ace8311a7234c32086431d01234e71e863f1c75233e139907f20c91d0631c9542866f18e406283372a861d0449248cb9f6e3ef431f8fbe8623136437e83112525231e2498c248933110470342fd80ea24e20adc2fd02b6237a17ec499126e1f1c17e449985fa24f424c88c7119e25d446589d712d9232e3ac88cb0d7202c413888c90f1e0344039807511ee495c4b248cf918e233c4a948c785fa13c449e88c711aa24d4469935f1341234eadc90df287a234c4c992d11319235637783210e6a0bf424c949501f2056c49e80270046031c05881510f7222f439d8dcf0ed2572a463cb2b1279126617e893d003600ac013802309322554463895b119e2cac4b048cfaa4e0bf2463c8c70eba2582463d0df12b256e44ab837f2a92231a24cc2fd02b624f4080831d0932233c46a90df2b72259ca33896491ab25d449e85370a6239b44b648cf892a13c435a95ac89330bf4a9382fd09e224f424c88cf287a234c16c874723ce2684adc898c919f4d7c4d1449992a64db445d83f5063a040449e80b102a10bf617e894282b70bf44a1816302b612644a988cd8eb2525a24cc735073612548db893d0a6e14c424c863d0c7623344af874711a52336138801b004654bc46791550106184413883511ce6351446a88c7119a0c7c1c78b612271235603a874712ad233e46789590e8f0b6488a449989b6409c4a5415b82b61f1c1c8893d0a6e14c4294896312fe058c1cd8983122e1c0c4c2863b0c222c2c05389790bfe17847434391892a527a0adc2fd12fa058417e896b07220bf44b5812f02b6182429b85310c76094c3b592ac87231fb448d8531004609dc6d195d127850e0626590ac861b07540e78d4c85fb573c49e802700460bf4063830d070212643058391080623821c8d1510c1624f420188e711de23c437783908933126447789710e8e268c46a88871305235613f95d28933126446a88e111e21d1e35a87570e8d235635e88d511b60c74475895513ae25d2475d15107fa249a46dc9631616343c4c248d584fe0d941318975043e249a24cc8d50dde126435e88dd235e0c84429883711b648bc475827904c6087c4b2895516ba258a46dc8db12cd23ae917891112162d7458548db8d7a0c844ac88db12f1126624c88e091ab02c447388e111de454447886ef0722182c24cd3ad07fb09e49e3439189960f1c97990430e6e214c22a84fe87030c340118027018e13e449e835100360d4c3af83810856125c2d683bf00de0e4405888e124d640d21c8c39107fa2382218c85f0f3203321c8c35126020e441fec75f19024d7a1c8c9691fc6217c3cc924c87030d449808b55070202c46e88c7d26be259c4b4835912c90e06385835111ce2384add88e506b234049af430d927a13e41a88353085e0c341fe870b086202c447388eb11c656ec88b827107223f8c47888e510b2184424b83b9111a0e02218c3fd09f210bc0118027018e24f429b853118fa10c46ec87510c76375c308935f12e910c69af896c87fb0c3427c842f0046009c063893d0a6e14a42ff83fd08621ad438184991baa235447589910996545a46ac8d52896100a46ac8e70bc223ba24cc0b111ce23ac47788e3217209c43058499232110c629485370bfe13e42178023004e031c49e88d512021dbc8b18dd9016223aa186c4f9085e008c01380c7127a14dc298830d07fa182431d84310162239c47588f119b623ba218c5290a6e17fc6ea8dd7124210c447592251bb20d049e344318c8209dc6e243fd8a5214dc2ff896712e223844b680b10bc23752186c4f9085e008c01380c7127a1d8c18695c511c10c363b184f9085e008c01380c7127a18246ec80b111d656fc47842fdab9e24f417e83fd025e10c448988ff123e1bf4097830d05f20bdc29d802b053a1ae4084910f05ce444a48fc9a3132626841e384cb25ea1bb49448b1891ff0ff417e891f13260ff417e891f11a61dac2658fd510a620dcaac895f247a4b7c47f491f825e14ec01586fd061a0bdc420829c9227573c1fe82fd09ee244c9af89829227573c1fe84f726be573c21883fd05fa13e44d189930996))) (q (q (ReplayFast.packedGroup 6 0x52721b1d57706c53a0e27b829d0532534c34495689d03364c75d81d11f0139f6244914486970bac1a54e7381be0432736c1e70afe52426ebc62304bd37561a98355081a056a6e2c1fd20b9368e232958496ab133c5aa4d6389be1be434f872c8c4718bc0ad86228c4f130431391489a9b10dcaae4d45a976390a698d2170259342686786e49a030d641ed4ccfa0d2422a666c6b9223a0b422cdc59b0b11332e34d86a10b5e3bc2664c12905f1331e69781b91a6128fe03a8a3e900f201c7ec4b03a2423f6257ac2f320f20be2480caf51606178458245f5920217d23a4c6b50e91270e4df83591385331633191ac9987330c0e681d31d51330e78e81c91d6133062a59088997b1bdc3a8872e886310c47f14cbb9fae03ec8cc4cb99a5a41dc59b4cb789ce515a657c1092431328e2369017219d32366ae903121950e4e24588270f52477c1c94c838c7e4cc2640c54903a23f3a345c69b0d1531ee41f86e098c7124423e4c618dde46ba380c6ff0e0240449584c258ae21d325fdc17302ea097a5e7c491179e1a9437046018c021c5a48bc469122e44725e7c55b0ab2422a567c4c50962124410b86e90af616da30bd46b14b916462a185b90c2e1642516c6b5092a44c448bc5590dd121f635290ca90e7096c776479d863a2f723c3c43d2a7119ae74b815a829b05348c946618752468a28ec1bf1d79146621b846b08c652fca2c80430781145668387111a110de6328930286bf154c33241438286146410e42a783aa4cba152c04103f60202004c51500110a7e410887d10e64c1c2c9419d8c7a4fa2004c4bf097a0be400440318ae2233a004ccbd006232dc21d843d08da11bc14f8cb919820ca40ce800919760b341528b628013318c0048ca3008e00c465b82e3198e0a9c0eb835f159e0bac5fd42e383fa0642153c43708d6118c1df83c107da482a0cec031196e32f40048ca324d23324023913b198e19140ce8cbb065a075417181e5195e15c415388ce85c7002465193cd0a3906766648cbd0012328c25e8437095a07ec2e982e3211a33343988c8319861c442208bbe80630024651823b0012328c330909506f2318c0048ca30cc249e46418031036207840fa81f9195e32ec66380550ae219ac661838f122e1e1c847819d05460a9c83d8cb88cd700244348ca28cc30024651846d08c63334330866b03ea07e4373466b801252ac65146618012328c330904d197519861bc8c63190600c40048ca3086e044433081b103c207e46578cc700aa15c42a294cb19861e741c692968cc30de463181110012328c0b884bd097610dc235846d2092330c22089c3038207646578cc70aba093c2bf8251270e19846658415145e28b43088a2886f3002465192dd001208ec65142e3808210dc21e80f6801310dc21e866b00122cf464142a18cc617fa004c00905c50a3e02194be801300dc1508cc70a9219940048cc3051e32bc1508cc70ae206e433580430f76423c21b931518f62f3c1bc83a919892f3e2958b60851f19ac021828f197607bc99940d98a9206e42b88592801300dc1508cc70a9219943e188210f821e843dd908f0cd60a3c65d843b087a1104438838d010e06c40f78caf01de002406c91752b2632e2548c38d010d1bae1c6881e8cc3198432b8c608cd70a3c65d8bcf184a32dc335828f197612fc23786eb191a0cec0af81668dd7309465b8cc718c600cc0e88a910f76423c3754c2598c630941af8c80984b318c6128c809917195494a4c818542331a612c1c900662a440648c7b0f8a21443dd908f0a924c74665825b10c632ba5e7c6db199d19ae667866b19892a461478cbb1f9e154c2a48ccd0daa331a375c253049e332c9948cae8cd7143464644398f921ef48c1435f886e322a1a0c38f06bd0b8e666828f19761b4c66742a1999e0a3c36d8cba851f0a3c6578515054232dc0e3843906821f043fe8c8d196e19ac1718c7a8cd703246318cc50b0b00f402f81f3194d0b8e0b98cbd196e0cb45b0813b18c6320c08882e286830a8465b81c702f643341a0854f199110e61508cb7038e145465e832d198e152486687bd0fc610e43758cc8887310e46464341886e00ec1a04439886e34743358c63198e330c1478caf02e62d8409d8c8308720e3466283ef184a333a21cc2a1196e071c2a490cd0f8620841478caf02e610ec21c92ab10e2332c6668585247d19ae66382a1196e10dc640838f0683347466142a185420d0464642a18a2a32f41478caf19820c9c25f84bd05f211bc127815f18f611ac25d8251082a332c2369387087610f45e782a10342340451e8a8f152a073c3088cc7199e19ac5484d018162283a5e7ccc1064e0b54236846f19720b341528bce99170e341c78cc329123312640c28f195e4aac0648ccb04b631ea63ed3070b21309625d846b0a1a10aca1284328a3b0b5423684630dcd145609f8c8c851f0a3c2a98549199a331c3678cce851f0a3c3e487bd2a1e00dc641813b19190a3e66082a9036a10dc14787850f7614748ba819d198e1454a87803b0066330c97e8c628a3b06d421b800100aa543c8c18c630aaa331c97e8cc2851f330415481b520ca330415481b50a3a309465c828f0012065a612c46d05aa11bc0ca82d129a50d061a08cce96c300f421c843d012652325aec5752632202430c4b5b886e4f225aac4832209) (ReplayFast.packedGroup 6 0x1e7410f83450c3a2a1c094900701462a2494a8f7c9513087c88d852327ea428c1234a879e563c0c6e6826304ba494c15d87d9208a2a1c99f933b03de078c7c08d9312da3aea543c05f0192364a50bc79d04ee2d5a3ceccf319ee0da43ce49718882287a03cc07909462e02018c2a30c7a3df421589711e56285c0d881a10b623bb40188f80942f285c56f80731b260ed40408f81008228824b8c27d04f22a1a394c729010e364c0398970950f2b7c50b80731b2600548814a7fa352364a4e2c187048d1ca604389c50e52364a526d3f91f01128e0b18e62866b10bc7be407980f22a1c19a84db21f6293482780871b2629fc03a84a294ff021c6c99277140928fe22d9548942b285403b89ba935b28fc4d68077134928fe0398a3e949b2a2491f8a7f14990cd6534833515131ad48394a878f8e2e02510c1cb1d7525c603a8ae88e5301dc510407980f225c45ab8a5d16ee1ca4a568f6894170c847b44729970645ec35a84950dee1ca426c8cbd141647d2541c137098d29fea5e8f68949b2a545398a7d1ed1282e13882411e5525c662d8b8092df2a645518359152d17ee1288eec866b30047b44079866a01e42fd8e628f3b18145058f868bf705947be86b521ee10ba19ac07916ae293419a8a6b16ae298c2fd8a6c866b2e0c53f85fb1ed21e744b789710d824f6c2ec82710c720b5460f83351192202a53fcc171ed20c745e9827127b63cac31c82532492304a526cb571716300c2fd8c04941f10b47be45fb8bc23e1c35a8495202101e66408a4d1cc601e479585fb1f0e3da45ff8a869407134ca71484798622b622fdc0791e563da4543932504e20ffe54685e1152501e697d8c2d1f0e181413484db04ea3da41ff80871b2601e493b8a7e80f317ec98b94a3064201e450945fb95ae280a1ffd4550bf62a245408a8b07fe2a0a2fdcbfd141e17ec42393068bf74c5c1908a1328de02c403985fa908f134c862871d114a211c6035307a60e3102992cbfd0bc24c925fecbfd18314bee97d8c2d9ed22a1e5438c2d0642300a97dd2fb1ed22a24992cc2f260f0c8460252fb8bc22a0460c8bfd1ed146ae1298251049a37347768f030ae206e4a9e4bfd86422ff2640ca4d18b705947314a4d96ae29343028e6304ee3cac6138bff8c0a33cc67b809f028204dc84194130aae131c7c086431f1232047be4a4d96ae3e1c50582771e562ffc62d864504de3df47c08a4d15fd2ffe5d485e11785282e5058b1896af059c7314b4789224872505cb570bc22d1a2e8c5d10e11211e5ff8a0b208520e603a848b104e1ea48d543fb89da211c41c88b52a5a0fea1f8c56107e24bea8f9c03d23e5246e0de8e9a8d871b0c48d5303a8c62e2a97dd0810c054bd60398ab091e70c8c4794ad780ea01cc56b4a0b94162ffa111d01f044546ae8d59056a5e748dc58b4ef1832a3bc2960d285018a4b0296fc40b04b94b76141876b06894ade44e93c4825f04bc90c486b90d61f42958c1a51bad088e11182f8a55b1434002529780ea01dc4e4527780ea01dc4dc43ff89a60ffa48ac323122947de2ba86188efb00e43be4c83836e4c92640c4bb24ed2c9e2a18c82895b12b48fb47eb88de1faa516c353164d25b60198c808d171acc345491788f6245a315c7591459189686f896c8c430124ad0461f883e188205ac6250c3e18ac0ad853e816702d40594fef89e63fba949c09f2afd49e61c694c682a713b40a94209841253ca93bc4af2a6110060b084009b3f01bc6cf527382ea5502935c1831bad499e13c93c2a4ab01cc0024ee3a71e4e343228f80964f14a429d8b26908b0d4c1aa8ee28e031c04422525180e634da48fc2d9063a247a88dc21f223548fe2f88f68a4670c745fc522984e20a2e18f828a884f10dc213522780e60b7408c4afd84e22bf2912c68d0dc1487621b948f21054856207815aa40b05cc0ba825c968b120c5a251f18bd63fe28f4c6b70d6617aa8efc31f16c52c9e3118355164e056a8dbc4bf02bd468e234847b0dc146662d684972031465e34694fca2e71a348b9518f8b06408a8bad49916f122c637688b09d530b6475451639dfa143477d51459e6e143479c5001a002515289cd18f0c9944c616e8aaa981f09c46075121825e494288ec55b0b691dd637287750dd108260b98171041117ee06588108bdf17ec2f7511ba9264f0a88acf6906563d4a33cc2810cf1444e2b083bca20b3fac14e47418e824a740ad8d308e831d04062847b02b9434e6f18e5708823982845ce1d1c76071469a5089a122091a83fd349219941ee07f92728f9b1f349634729a5f6136435087288cf317cc2d2867886231c2c18883e0a0f30c7c3b250699bc237cc2868df08bab0f342ea505d84823a22826c6451ced40c635a9011a5f64d327f9c75b26c93f9e37186b30d51189e20d84e31d1e189a78ec4c109864a2277ac2e726c93bc630593c29dc710540ad4ed78d6a1d3a765c0c504c53aa618f8489065e3aa43f34eb1891256cc6384ea98936489a74cd1af057202ac0ca825c8f6f3ce41c78d788d2b02c48c2944485971bbc26684890f6e4b1c165885310aa1ab43578d2d0f961ceca71854b0b721a52145cc7105b20a2a4e1d1871386114c8cb49c3a30e481480749bd938626f274bc1b91abd3a4630886ef09a617841e39043105a2294a184e87813a131a200c4010616)) (q (ReplayFast.packedGroup 6 0x3d4c6e28f80806b00d433391c2806b001c26d90fb010e364c7c390351556043c776824f04a209246e68f891e06014c04685b902da08743ee8215209250647b995c31f160d3401a8a1f0efe110406a804701ee37e210ace810cda3df2087c1b7038a3aec26e8f80800f1d7426d90fb010e364c13c821f1e563c0c08780070392063475d4007800e1eec7be82450cbe3aec4b68f80800f423c82d9253042a3f4c6e680070a3616fc0cd827f90e63e22087cf031e56136c87d80871b2618f47c3824710ba16ec04f88190fbe416c7b987830fc215342f38f7d0842145c0438d9319e633dc06482731b9a398c0b1813b0a1226b40638df912aa019c0318a1f137a11f41ac810f02221aac3f48aec83f307e462d82872a6e3caa0fcc4db025233cc67b828d1e560bc484081f9071a267ca2a85212a8a420c13f8f810ac62882290c12921021bf4a9a427f825233cc67b93ff21063dcc2af85630b6107e61788f2b010e364c0fc81c9037a075c75d8eed1f02158c87641f9941e0bc410f8f0309b604a429086fd2192063413f81f90f75148604384db025233cc67b90812a8a4ffc8418f811ee6157c9fc8f8b1aba2b9c22084a39bf204ec73142f19e56087c7818d0f09b63e1c81a824710ba028c3ec877905e2124c463934f0a1e128c2fa8d9327d602041da8dcd00be14847c045f5843e3cac28bc1d721123e02251c9011482282c4238ae10bc22b8a178c0871032364c7b98f7d05e206f40eb8eed1f0215fc8a942f1810e364c50780c91cc6373409d840b12aa3e244de864115d50a3610f82411e063e1c42e87d9208a0a344cf823b1d7604ec2778df8851b021c6c9823b1d76153c019866484ff3aec0bf93a51ee507e66798cf7098e416c9298dcd080e3df20fac03100f207d413e827f03f22c2c03c803103ea07e413e84a30362136c0948cf319ee145c840828d1e060be437e86070b4a15842b189df1ee63aec1bd87bb20b6494c10a8dcd011648aa146c27d1e56445426d812919e633dc840828d0ac607f430389df0dfa3a1a146cf6909b604a42518ebb19e633dc840827d0eba43ec0d883e10e16181c2d2855f0ac2277c7c58d5d1ee602740bf84c70f760bc43c28f4d0cfa0a3418e831f12dd145e0188079094607d40fc827d1e56136c87d9115036209f428b822526ee004c7be8a8b0842031a28bcf871e563c0c42e87d9208a145c75d91a9008e364c05480c90b23024c6e64517a97229fa0fcc27d1e5618f40d8821f1e0607e413987e50fc2411482d885d042a3f4c7c380030a2e09147e78eba83f3087c13e8f2b0946527488a938b0b221c147c385f31bae188c0d181f12012277c98741f5806201e40fa816504f60d1a0fac1f50362136c0948cf319ee2c2c10f8d0f04ea3c0c7958e63200e07e47c3824710ba416c3f082730c823b8c7c48f7d03ce15ec96f902283f304a46798cf721023c0c0d885f527fe420caa2838d1ee6061c7c08ebb27f20dec05191d10106017c3dd8dcd2a963bb20face6303ea3cac0fc82e9222907e60fa8f2b09b604a46798cf71ed24454314838d28aa07e43948129043e401c2c885f51f0d18a60fa8f2b1ed2445426d8a0f0c524b14394cb2904e20c7c5af4629941e04a46798cf7043e401c9c5859105e61c1c7c38a8727fe17d4aa280c31f02028c04193f88beb06c40948cf319ee4ffc8418f73030e157c2d8cebb1f1625ac09d84411bf1164678185d710ba091c3ec81e303fa07ec3bc8eed1f02218c6c9434b9f123bb42dc8b5c83eb136c0fa8a0f24ae33dc679812903f2283c7b4827506d218147c381b10b663e041a58f89049a408c179852f13b90d2e31f856f16e20c7c2c841f98e0640b20fad49d04ea33cc67b83690c0a3e1c490812903ea06840fc91cf199a249c19ac9170ff107e61518a1683eb136c24a91c303f207a410181f504023bb47c08ebb1b26218c3e487bd12d907e6a4e8f6904ea33cc67b83690c0a3e1c49081291ea607e46e68407049e094c7f78eed1f121c1438382a90e3e2dc431f8f8083f3527413a8129015607e47f787050e0e1c7c3748477082a09344ee82f283f30fe40d884c1080a0be47c482490b723bb45ae93190c7e1f247c087bd040a07e46c994b91d7509fe0b2834a80630cd413f807902522a64084910f22e2527498280bf145a00c42d887290c5217d49cf8f2a8beb52741518cf319ee093c1258eed1e061ae42d684970dc23e04a2f90950ff23aec2a081b90be918a6a4e8a2d221e087c17982930146485a2d8d305054618f40d881a11dda18a44e2838d0b623e042b890650fa2214406c85931d76151c4348f72938b10ac7be462984fa52745169121043e4f0c38286290c4617ac4e24a99866a09fc03c94af17223da433f8b6f063e2f1a3cec54920fd0cd613f80790f3a4c1419a4a17840207d410181e91b263aec7c08eed0a9215c4641479d80f209fc3ce83350252031410f8feb15e909fe03c827f142d2a5e4f782d916dd2a362bc80590335148628e8eec84ff2d5c33f827f1e5614847b48a6910820bac39485ad1f022a346e68a99064627fc54b8ac8953328cc5808a9780e6072c6c98ebb152b01049f54a8d81623df420f8c5306462fba545cf2b1b9a03246c9803d03de4ddc12e427f84fe2d5a50bc079142e2d5a544cafd187a09bc56f4a17942e0d14175879d1dea) (q (ReplayFast.packedGroup 6 0xf4c7958f871d76153c6c98033039252dc3e287832a363e249578ebb1e56364c0e48033296e1eec82d825907a901ae0538006801719540fc4007800e002c035808b0152063c75d40a99efa022c120806b007a02a40498dcd01324f8478184f919e633dc3338215058607b49ec842f1f023a3c9d88f7304a200ec7768571087240ea045d26900d6022c7be428d839608a62a4857101b221b4437908f0f7a066c0008fce81173aec795803d0bae13e40768f8103960da49e880a91e06022c1148f890ca247d421986051d1e0e34146436989f203b47c081cb0bae08e478182291f12194494a84331b9a0e341d4808d051b3dcc1bd896b12221eec2648fe320b6215410e882f0b820f72114c0ed1f0215240e58229071a0ea498e8f7310de1ef41bd422981da3e0432181cb0856561c1fc8f731fda51e41bd40ed8cbe4052035ccf319ee03b403580470ac63df40f6c2410cce4a4c054406b9efa364c75d80ed048209a42eb84f919e633dc33384a3086610bc9ec838d070608a42738f0300d63e042a481ed0c1626343298dcd1d1e3dcc1df847f04a23bb4acb83410c924bac06041ed9b264f64273806b1f0209040f6855f1d1e3e2c3968f7309824ec404980a9008a37e4a889239224507b69ec84e7048233cc67b81ed0c0501ae1208cf319ee01ac0f6d081026e398a076d2691efa364c7958ebb039200cc27c80ed1f0215240f6838d1f9e15240e487c510a2032498e8dcd06d23e220f6cebb0a92364c79581c9086619447c4810f1ee64fe498e932d10dd03b675d8f2b0c423dcc2aa84f90cbe10cc1c681c90bae4c2c4b589110f7613247f1908f20b62154064882f1b9a0f741b483c91f124c84a5080ed1e05002e003800b03da508427c8ebb051a3df4161c2151f0206e49b58eec854b0b0c23e428d9f0e13e47be803d27c23c0c2a785bb042a3e04152838d07523dcc146817f1f121f144288520854b08547c0803d27c23c0c219865b1f1215bc152937f010a373402f874d1dd90a9601e93e11e0607ac1408eed01521d342c842158cda40520f6c00b000e3cac0f6821522763e040df81d51dda3d4c02f82a48697563c04283a10766566210ac4f91efa3cac01e8f8726123dcc2a6945d1e0608541c683b50a363e046e68645264e365c82d8eed0fc2017c13982a5222908567c3843308560fe410a8dcd28e218f40ff81f50caa017c1a541ed9e56002c6798cf71d7607b40d881c7039606cc7a98f811dda017c99b951505820edc9be41f5807a329a0f6cf871e563aec005800703da3df41c683a9076a3dcc7c0817f0c8a1f14428859683db3df47c38ebb007a13e4219842b07f251c431e92ef0caa3dcc7c4817f0b721eec43091f71dda017ca16400b8016011c0f6823b03ea15760d8904a83eb3e1c26e8f810476011c9f080a91e06024c2dd8dcd155607846128eec83db002c0238d93000e3cac0f681b103ae06447c041ed89f207b47be8f2b1b2607d41c692af0a373e1c7c085431e5619140238093015208c478185bb04fe3bb412d8f890ce24c742b7842f10da0fe4aca427f8ae2164c428950883eb3cac6c992af25aa10ca0f6cf871efa3cac6c992af09f2364c0f683b1073e011c0498c8b01523e241188f0303ea3bb40f3926c83eb52843e4906f10b907b6957855d008e10cc2158c8b0c7a0fe47c485b903da3bb40f390a283db528440491f68017364c7c380071d76153c0f68f2b039252e43e2885100160e340648dcd03ea3e04322931d01b209fa0facf7d039252e40648dcd0f76416c27c8c8b1f1207d41eac85d1e0507d60e494b9019237343dd908f294203b612a8eec8017364c00381ed09f23df400593bf0865002e0038ebb1e5607247c394b91efa1eec430905b211e13e46788cf52b3e3dcc005891112d6132c1ea8fe310a610cc215863d0caa0fe47c494a1208e3bb40fa8f032642023c424861a8017567c7b980071d7600cc79581c91f0e52e47be87c50f061f043d087bb20b6153c27c851b1e06091c2dd93271b9a024c0548433008a18f432a8df90bce3e241ac9321001601d4076451b9e560724a5c87bb211e001c27c84330caa3e24a508eed03eb03240fa41ed83da3e1a28bc04927c107b675d854f1b2613e47be84a3297207b43dd87c50c42012443088511f024f847818517071a14847c4898d1b9a552c2fd45179efa13e4219842b0c7a196c1fc8fed1f11128e75d8d9319e633dc0d88e81036e07343368eed1ea610bc219857f0dbe1fac1c1958c83db3dcc1a68f7d0a9e364c01984f902fe1eec3e187c50f12214428b8433071a25ac28d80a3008a2aac6fc81ed1f0214847c4898d049a37342518f028a4318fc98d41ed83da080c7768f5300aa566a28dcf731efa13e46c9854f02fe1f14428851708660e349f0851b1e05128e029877100f6039c251451b92d63f8c42f879902fe1eec82d82690a363bb412793271b99146eaa580ce8a2f18f4336865b1f023e241c7931a831f158c11e818e86d3194494a42f19b9a1a5c3ec90450cc90a364c682511b9a3bb40dc8245aa961eec0bf4229845e508c1b4824d26f208a210ac04100b64b4c0ff808483f315ec0ff915283eb09546e6410f8ac247ba03cc5ff2a8a444a01ac2bb05d900c6366951e800f00c426d807903ea07e487d80871b26001c01a8f2b155607240e981d71d76) (ReplayFast.packedGroup 6 0x53a47ea48399072215a507c5c30c75282e37e928893bf2f2c87e8b7093bb529427f49c5960e294458d49c3a27a1d3a4d6cb55168225924cfc63f1e7d25be35b916692af2ac491e8b62927b0c249b249278d4a088a403c07304de201a492c187044508a6971955683f307bc0fc41f1837208a2018c1f100612486021958a8c27184c639446388da118a48bd4070cc124460a6938c920305345a743cf8bea0f3a2bbc1b70aed17ee35985fa80d7080403542178d66085a463c14d12ad043e1f9810e8df314f4516468b8df21a2a451c4cb138521363af8cca8c4b18944264627896e2b3a309c6130c4d118e2318c7a88e711cc65148a1829a4e8243cc14d272121de0a6938e90e71c7c373486f818a056c90b47078e0e493a424c39310ad1ec619087b0908f02acaaf4825914a32e445747b190161ec481b8d2d093a126c9b1481d888238da3e6c4cd0f99202631c93da8fd717844ed475da21e44120a6c14d09b612543ae47e9837235a23f3cde72a663a323b6c37f245e4e6441e845f1172464a3aec13f0a251afe8f3903f224d17c62f886be8c53092c79844d189a218a20a6c76d029a1d723f2c5e124851f7e3d780828b2b4aa42ca47d18c6e4aea3d7c05d00c240aa3aec75d061e2dda3cdc60f109d1e263e38b928f0b095488547839cd639a23b8cd351c760744707475d8f8e053458546bf980e24f435f472da53a34c235fca7d14e5196e16e9250829b05343ac8b870eb2053432d4667970e196e1878b1a8caf178432d414d8d7e0c3c32b87690dde0bfc0a681630cce1fb46078b068e531784501414d85fe1da432b86bf061e2c5c39482710e5a0c3c37782ff0662441c405880d0c1640dc69687cb1496464c22f870b029a054424e80ab29c6548c91b472984e21ca4396c32114951ca637791070c222c4235fc6570e521afc17f872c8e97031488547458a5a14bc384472d82c612543a2947b0e5a43a48ef474593c62df43a390e916c51ca635f8657092a0bfc09f93850e5251ec396cb7b0f36178440687cb14051ca652e8b2b16f9199e33389f08d7f1da45c146578ec2195a336c0f92b8d199e3f390e916e1195e32b8b848cb701d46a14657861e0f82329c4ed0d6247349b6462989a62e9a30dc4db02c6308423485108583027c093813b25690a9616082a48c0f0fbc21945b1847216c22c4c5891a11180e7ba8d8d071e3daa2fdc4910d3a1b822fac35306aa48522f3c4790b151706273935c8b63025c88145978abe42fa0fbc1f71d4a35cc0e88f248b2702a4791459183ce0ed402093b6831f07440c74219843238ca2bdc38d086515deaa587bb2971158e02e88a087471b3436f958f0746021a2aed11908f9150e80b85810e8a18ea290c6b9096e12f40408087092e228a28dc43718c5128e09b901706d1085e34e8216887314bc2c0955087ab04ec0a0883f23361a0c04543b789ee55ba0aed19502b90dee8ca815e86d30504a3f808a815302a46c64219843236da1b1d1f304210d2e17491dc868b424c39543418d720bb2178c0c700c64272161c6e30e961ad437f892480c7018c063429f99de33942208c848457416c7c84219819234e2018c57f0dbe00c20fcc05f007a0d2a0fbc1f71aa2075c75b41f7839607246c741ed87f207861c6842c831f0e3c4884133871a0dda054c0c91b91022e0a08a8280d700f4ac740079efa022c054806b000e3e1c0998f8123563aec023823b0aba46ac75d824d1e0616ec0c78d9304a23bb42b881f704a23bb41268f032b221d346e6418f84a23bb47be83d307da0d047b94133815201ac0998eed0af6195c7c384dd1d76093478185bb03c206c40db8d9304a6373410c87d901b2063c7b940d9807603620f0c4dd1d760934781857b0cae094c6e6954b0f7652e40bf8d931ee608140c7c3af223904ce054825100d502a60f680a881b34114a4040a99f123e1c035800707a6063c7c08b2710ee21e482d881d015203646c981f7008204cc781869727d63732099c1f720e208ac2b385691f163dcc3d794ab1bf103660548f89000e0f4c5938879103a21dc8478c1d1ee603644318eec81b301ac0f0823b209102a67c4800707a62c9c43b905b211e01ac75d80a91e061a5c6e6824f1dda06e47c840a9800e0f4c5938879208a3aec4b68d93026621dc847863f01523bb40dc80d9263205fc1c68dcd1ee6016c8ed418f831e1374035418f9f0e01ac0c78d931efa08140cdc3b5010d063e75d854f1f1201ac0cd8f03031e00cc2a7824f05e1066e2a780a9031f3bb40db8e4e8153092403540018002066a035cf7d01160a7c054806b000e3e1c7c085431e5619141e982ad1dda06fc2b881f91e0608c40c781fb1555063e118818e855b010402f81e501010a7e054913b00d5085602d808480170ed400541f98b76438ca8440a99efa3e1c7958ebb0a9e01ac00383d307da3dcc01d80a91f0219140e594b70f8a1e0c4288c7c81533aec01d8f871e56153c2c685851dda06cca5b891106c61eec3e28483211e1e0ca8d8f8903f202a478141f980de33c467a82591b9a015c98a8a8d032e15dc1ca88250d7e0ab47b4406b80d607b67be808b87de001a035cf7d1f0e022c6c98f2b000e0f4c1f68f730a9a01ac8338f810c8a075c9fc829f1839063e7959115068a2c2a054c7bb20b62172045c00701160fbc7be408b800e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x39c3bd41038f8e19b40818b7302062dbc081831500520d9496e89e114b612249638b6316e20c5419281292512087c25880a7025221543e5882f0dde13348f68af501aa2da449589290bc21ca438b83dd07b60c0434684a507920d5c4018cbb08a202bc53d8b6c86cb040c19d8b74868703a407387768207040c5e2866d02060d0c53482770dde0c545c0821f25220a2474c434382060cec5e341038cda040c1b28a6c82070d94081866d14b9040e1a186ef0d620e04244812906ca0c5401492c710a6215c42f949d1a5a1ea43cc87372b52182c081816104ee4a2410f870727861c1457a8263005602ac066806f146e08240d2892486870d9419d8315005209dc1a18a6e87030d9418a802904ee0d0c4d4436586ca0e0419d83e917990d961c0833b06ca0fa45c34365862a0c9409480a7293a0d94944821f252247b43b59341096212f4376870515ea0fa400b802b01aa037c39f8bc1092242d4a58896f124d1cfe2668fd510aa1f2c41783e9179625444a78baf0bc20f7438e8965094a0f24180835d23c232ea1c0c33b014e1cfc51a8381144d1cfe26690ad13e90cee18a833a8e5b3b946b481cd1d3519b618a802904ee0d0a300c5e10c02030230ec5a129f118567f386e88ae70d4c1a883b8842f085c35291f08abb157423c838b11011576806841509860dea23ac7ad20ad0dde2b9846086cb00a449e4347892e25ba19fc6b7092e53aa19dc0291fe50c660da8d5a86133b347af81cd1b55056689291c482074f4c014c159062a040c3b180a30612048c8bf81610d460c64a7a80290e590c26395824125b10a0e26586148207040c17382eb0f8e029c19d82eb014e05643b187c705ce0a0c18a810305aa0c2424886a32602113c6b1872b06a23a3c026837701ca08d419f8940846b17b47f490cf04690cfe1a389590f52215c7eb8ad10c3a2f4a184cb81068e0cfc1f48308867f2b5419f8bde868f27dc503838114250cee51d847513550a0e88b8159862a0564141833b02c20d1a19fca13183203fc539433b8676040c16a82e70f8e1dc43e3815906ca0cfc53482e71352029c2ae433f8ed61f1c173828302060b5419f807301f6029ca708c2b280630545ec866d183618bc39f87a521ea302c2d692748e7f40dc8808151056e02aca41466d81f646149cc87a508a6046219fc33f13dd157652d897514c511d65428a7112ea2a021a3c76b068d0cfe2668a13215a27da0acc1590677040c1758ab082b305643e38bc506760564053816105ce0b544f9833f17da11d44d9433f814e05644f989751759056619f833b014e040c3e38c27182a1784137816102b230aca97874b183505663ad81592b4a56f481892951f790cfe19d80a702c20b9c16a833f16e219b42ae8b688cdb0b9c4f0455d900e11d63368a72867f0cec91a81611fc2041c885929d0126231446180a300590cee3e382e702060b5423a833b14220cfc5fb8a7929160fd219fc2d50e7d0cee19d833f0f8e0bac17381030aba2e0426689568abb0b9c4f089f10fe615744d5832314251fce35a95bd0c1626ac506840321ee282223ac4750f8e0b9c08182d50ee328445ee873f9852187607f83f48abb09bc79a4475862a040c05382770f8e0b9c16a8865068e1d6c36e855d20a2039430e89f716de11d452d461d93c648d45c0455d8aba27845b78a5b01f60fd22aec4d10aba48f45c0455da67a27ba1fac48900e6455a184c9f7158a2f5c53880fb24810a66830928105310ad63b88a2d1a5e075c70b41039416040a0d7c2b5035e513448d425da9a615720dec385071210b2081c309043e0bcc95e8277293a040c17581650252051c053938b01ba028c25e91ed21d20af415f82bb037a345c12e806720550ad60d78d5b036635a20d7cd79289a3aaa081c309035e0584a4e8103254e028c43741af85ce087c30e828927161bb46878277035e0b54534821f056a03ec5b78bc706461ac415987f30fe20fd445b873f02a10ad64ff895f146506be184821f2716187495e8705035e45c40b08fd1245906be17381ae837b087c12e8093257a4d040168a7d242614a48418246835f0c2410f92bd0c3a0a249c587050dda12f40948d0f04ee4d0417582d51fa2029c916833f0146027c0de8af5003e037c8ad82b5035e2b2c5828a4715e603fc35883230fea3f5a0d7c9a5043e27240189427267e06bc24882630a4602ac8518f2924be01cc21849c9843e097453e80ab13660fa44038aa6934b2fe44ba8c4a856b0b544d28489258e214c696910115860ad455749a585aa122410f92c710be1e644d2933f04c602ac4dbc0730199269624492c710a634b4880821f04ba29f405589a5056a26ce4038b70934b133492389b2837b087c30e82891a1e0b540de89b11402257c51a41bd8612087c95e938b0e0a18747e8809f014648b419f8129051212f4687827726820bac16a8af5003e037c8ad81bd134a26dc52089c894fb087c9e1825d0c5e031a0dec21f037a00c4a13933f035e11fc1318523258e02ac851885f0f32033c06681c903ae3b320dec21f27860974063840b1e8600140de8ef294f70d743bb4a7389964d8242dd3a912b10ad607f86b105691cfe42d873e856b0ad477887369483040419190d921c126ce4d9923d14f528b63b881cb03923502505c1291415288669c8d470e22350a50bc48901f6) (ReplayFast.packedGroup 6 0x1544864875f12061a4c58b879b112d02ce04a84810992294458380e716160c8404a8481099213fc4298ad30156226c30587b101660bfc6ca833104d252d485840b3812a120426480e7161613fc4298d2d064202cc3468395120a1ce4355889b0c162b4c05587b1088e0ccc094884516161c1c85885798b564e9c439444781ce2c2c17582691ca90e560738b0b012a1ec419082e9067102ce0738b0b0642025424084c909fe214c69687390d5a1abc22d8773023e048442b882710aa1f2c2cc8ad311360bac223844301ca00e48c08b190e2e240c2dc854d069a12048bc80b31096014c44186190c7e046c1ca90a688031b0c3fc42eb93960bac1f0c09501ce2c2c583834f8902132427f885f102a215c3d488531a5a440418f86b1056e1cf21a4caab05ba0254ad48073163a046407c834923690bae1758b08869302ac3b1433995564e7c850833285d70bac4e5910f0156025424084c909fe217c3cc80e7161635b43b142eb812a039c143c4f902cd039e21f83250672039a142c81710bd039e07389ca82371204264860081cf039c173809509923f5442f879916120c2c879826927ee496c55540e7960e025424084c914a2039c52541178fe61c5a073c11702362c6433580e68237045c08d88531a5a2c1c358830b238a182c14292c113aa18449bd89da850b2c1c08d811710ae1ea4185809527ee56a4555411b9fc6025208bc11b160e2cd404a84c9139e48f408b8aaa82372c7408d8b190dde025424084c9155a13fc5278853024634b494295651661046e486890f012a2ab452791ff22fd045e3b582eb050a0d2204acb15165a272c58a81170af2046c04a82872b6e1c6403a832104ee02c438c838d162210648d48d3a850f025458a850d050d02562bc8b15022e0f8437780950802046c58b4095962a045c2bc811b162e15e408b8b2b16220254138857901f6045c1908b15069e054405594d5204a182c23c9575239e44c21a7c579022e0c8458a83e10dde40dc3dc880b117a0ccc39d82dd0c162aac8c58479239d025604a8579022e2c541f082710d72046c19086ef0e160534302834f28fa1ed481b87b90f2a202c45e83330e760b5416e860b155616a483e8479081a1304261869505f248dc3144695a9862cba2d4c41308f216a21a7cb15022e15e41f0809501560d3c305841308f20b942d4c6b923962aaa1a7c2710d2902562bc8117162a0f8413880fb06421bbc1a785a9012a054405583ab0c161a56abd888923222c3a04ac383092a0f8437784db09e240dc3dc880b117a0ccc39d82dd0c162aac20685b3097613042618095077116a680594c50156182c972947c869f15e408b8b2b16210a1e2bc8b15022e046c24a83e10dde0c9438584db0a1e0d3c20e84230c0a16a492b9537050e4bcc92145a98b522d2ca6f8b708b532cac138828b16450d3e58a8579022e046c1f086ef069e16a44548b068b532cfc9148b1e869f2c5424a84db0a1e15e408b811b06420f84385834f083218142d48b39167e17847ce45a9962a045c2bc811b2b6e1ae424a80fb064205345a182d505ba1ba455585a10b522c24482890722d10d3e08b8579162a125408d86b916222cac35f8b3e8237125419084db0ed2409c86f919f084243ec1a7957d010e046c5ac8d9882372aac4ea939f02361a521a7c32102920d3c4d389d313aa519c4e8434f869e2c8459192d1163d0d3e07d83e10dde13b416c8c71148223cc87e86b1117605bc25087a502762554589848502321e04039834f00b115e658a95b51496272c58a84db204e2c2458a83e1022e1bbca7f8b17080348a4583411796362c54a938b0881cf139c20040598dde121421a82d9122a194c08b82f5235e01642bc80e701d20484a1793148feb0b9c383827b0e3e294a3f9c68d0e2244e215bc489253e03fc16c8ea9056e0ccc08c8305100252823d6c489239242123bdc07510924bda3b8d10d212e406a3b1caab273e2cca1a2c269068a36a23adce9d027e38323a5cdab036e3bda39fd2011f7d19b679d899f1e790d163218fb8867721a46674317923a18444448646862b08f41a241038b4253ba014c1030ec60c5c014936485a3452495f4277a07251f2081c02902060c540b293d28207040c8b882d104ee29b2168c2d1062a00a496e42d1820645c413b8a69020609dc8b888df020609dc8b88a6b02061ae405382d1005219b419d827722e21cfc3a58a3708660b92168c029059206841bb82d085cb06c403982e48e971bbc24484cd09fe216444688550f961ae424b8a630bc21c5c346867b0dce28dc2c694008e7f45c4537466d820609dc8b889a887931384051813b296109de0148315020609dc35c8b8112860e021bbc0a328750d9688692b684ef09dc5c281030d720c54014894d07010c063578377238909de081833b062a00a49e992dd017a0f243368277170613343778fd510aa1f2c07d86b9054600a41928b7b126624bc2f087290e2e0c043468803100a1fec39f807304de4da41b28a1716f2536c5bf473f95620b7c33d897f16f109de014831502064b7413b93d30d7204a410f8f1d27164d041c092bd097a008c294801b06a2420c1ea8247214619ec219808321d624e2336c029062a040c19d86b9170e254c1c043c993c61ae4462838185924a4414980a3013e4f921b2c073100e285c05780ad01d2)) (q (ReplayFast.packedGroup 6 0x238c69e8d3f142e106c072935726a102d605a802909f2006c011802705ce020c462810d05d61be40b3941d11c90bae4628489055e02d4963810d10be1e6401382e70df2056c1aa8353284a02ac4728075019902d61578029016a133401382e7118a056c1aa8353131e261403a92f910a6217c81b879905d6509405594c30df223c4922832b28f90bae01480b5004e0b9c4c788c509f2006c011808305fa507205ac0270a7614f429480b4855f0abc01382eb0036008c1738083118a056c1a8830b2602471c3af899b1322263a185c0270a7614f429489a3016b1d5c05a851e85d7056c1a8835309c60e5c4d142af8036008c01382e70106056c1a882af09c6106cae08dd5210e0fda157d54f12760abc01382eb0df223a2175c8c509f2006c011802705ce020c014835105d601d41ac8d3d05fb1be40b342eb804e24e4173c15b06a24662157c8c5005204344c1866b12c504362448321125a436c45d873b0c1621140558a590a0500ae26d9528804f23140ad802b00460abc26d810d055e136c0ad84f3004e048c0b194f114ae256a013c029004e24da15ac50d1b59009e4a582af056a02541a8815b288e14dc2948271004e467405385ff05d60012013c27106a2056ca2385370a52106417387610a1a17fc01382eb1a8634ec19089950bc2268a175c07511f657044c382750fc9009e00d802b004e008c47288e70cae23b2173c2710a6214a417388e500ea35e413a85b529ee2362173c93900ea254c1908d98821b1ad460687592712058c404810c856b12540ad801b00460204041841d0b6615ca157c94b012a00a405382af04e224da157c943055e1214281885f0f32034c4a182af090a132415a860b13ba1634281885f0f320d440379439286617d215ac943055e1214281885f0f3250cc42242af92860254053893f12760abcaa78998855f25a4244850310b2223442f879910aa1f2c157802906a21784173897b04e21934324858d0c16211405580d125860ad2173c15b09e60d441aa8edd0d1a1c5c3768b5b025224d2157c09500520abc0b380a7003600ac29e936f10de17d215ac9890452265a157c01b0046125c0418491012a0abc4c480751a7e029c21942af8036008c24b8083055e1a3436886d7283a3524729898b02221efa157c49129ea006c011849701060d443f386dd055e0bf469442af855e1104ace8e48855f505472842838dde0a2a114c2291fb100a6014809484f7343c04a4243863602520b7c0a70129052e1418500816708c412182f2814b0fbc26b4095961202cc58d814b012a02941898b19099a1c0c35a816f1495052e0a589cb22a202941898b1906162c2c17f809509124b1c42f8815162e513ca3782d9155635b4583422585d215e2052c0a5139505bea8b9519162102960598b1b1612182458480a5226e0a4c094827b1fee4ff4a2d85cf012a13e45858167044a2c4c68b8fe309ce139442c888d02dd089658480a5012a13e40948ff702ce12b458593fd28b61c0c27a84e1028e011412691b91cce38e41948e5882df2c64a2d860b0d82241c5879477162e46448b08269249616341748a532a0615e209ec6f70ea21d4a052c13d16162c1c052816f044a0c745274225827a2c1c052816f1616293c16c80ff012a12243b3888502320ccc06490c682df052c35a814b0e0604a417c809509f204f4052816716162c1c16c80ff0912453c85c8257049a395488b8b19258e1b6c42b87a924ca0464072806f028e139465082b5041a2aaa052c14b222e2c1c07f8095091204f458582d916324b1c42b87a9023201bc42f87991612052c9fd82251ffe5274091833702b613e435a91511fea42e4a64837b08de11e405284e5085e05bcab0834882df02544bf8b0c814b02949d7416b82d605bc157427b82ee05d4486870305f504f609e8b0882c3182c201414b81662c6a09ec9190167272c175809507d203ec2448161027a02cc5898b0702960b9c58c92c710ae2c243d492c921e6039413d8b590229058617580b31626025458587b10642272c1f490db125a22ec39c873b120a241c58386ab0c160ce417481610d1a1a94899869d16320d9c3ed811d05fe2c24383840103421fe438f85e682c32c2c17580950f620c844e5833907d22c1c0598b130922138476e90b50f3e0d5c07280e7161904f60b08a4b027a2c640b080b31626025427c816729da2c2209ec0950e6a1c2c26686ef069e2c2c09e868d017a0cec2448fd5138a1f3442a82ff0f96210497987168677025426686ef139e274c1858d61215a21544e687cb10821fac38b413d81662c4c2708491216a04f409a80e51dba0d4419d834f16160254266873513962c244828489142e271403985ab0fea2aaa1a7c09502c213e49d542eb949605864e582eb01662c4c482816102464a140ad95a685d702cc58982eb16322c243519301024613dc2708437241a32dc37e875f07e10bae585809509124b1c429885f1a5a1e649b68b09160e443c08480ab239e1d8a073c83925ed02ce175834f01661fb40738b0b012a120426484ff10a634b41ca88c1117e27349b6895d16310e56175834f01661fb41f040b38166292a1a7c09501660bac0738b0b149e048c4e7834f1b4a2c72059cb09012a120426480e7161613fc42a859911360bac05986ef0dea1bcc58c918101ca1efc222868d069a) (ReplayFast.packedGroup 6 0x1a8c9808e8f191917d6437815c8bdf521404a45eb8fde0c7c94d45e98b3a1b9a2f3c4e70e6108ae847822a8bb311047c245cb828a501203dc111039a4d0c03d4365890e279a00dc01b06c90dde00d837685a3006c1684235803608d210bc01b042d16de00d93c08abb006c2ae40bb803602ea160c01b058116d600d91428b13006c2c443b780360eda0aec01b02b90dee00d837a8447006c11145ab803647a22d4c01b0bdd166e00d859a8b43006c426459d8036433a2bec01b195d11ce00d84728af3006c90c412f803604ba2b9c01b0e01154600d86268a7f006c2f5453d8036410229dc01b202514de00d91948a63006c9394529803617a2098c01b0261141e00d8ff889c7006ca1544d780365392104c01b0411111e00d90ee8833006ca6044018036503a1fbc01b23fd0fc600d859c87c3006c9ca4397803622721cac01b0b950e0600d871e86ab006c2ec412d803604b21a9c01b21cd0d4600d8922869f006c31843498036452219dc01b0b6d0ce600d86ba866f006c85e41278036049a19ac01b203d0c6e00d90208633006c7f4430f803614fa016c01b00590c260e88e1085d70c2417581cf03a2362a175d1291d65087e10f8094855f3c4c6f684411e0d0a8600d91951fc109d639688e103820c6212ec53526ae1aa2123c14d20d908962fb8094834f24c40b2c0832939055e041870318e904f613a8094821b14e429585110a260fbc15040a7848e025204fc09f0129016600d805914d6251c09e8bc323fe0c2a02cc2af027a2f0c02c80a707362f22053c05902ca0c3c09e8bc309b61bbcad18b83012a141c0949461013e029c4f8801b008a0c3c190813d178605344a381570d8a1b4c723810d05ba0b649f08abf16e20bcc0d3871a82af08940ab4165827a1f5c5e14059827a2f0c26d814d09e20bac5e5832102ca2f2404a8b830252016467f8f6904ba3e843888f9d0636029c8658dfb27fe480c5de431b93e20c8409e8bc301ca0c6c5da9455173e01d44548d9916e2021c8d9805d239d097602c82eb179605945e48321012a1bbc09d825c86370c8409e8bc3016225e4a3e8b9f0f723ff445e8bab147e464a12ec13d1786125467f814909b613c4053809f01460974a2a8bb5016246bc6e78b710d720bc212ecbab027a2f0c5cf918d28123e3c1ac8bbc80b30bac09e8bc313e22f2c5c180590da61b1404a814d25220a2412e8b7105b2257a12ec01b0701016600d813d1786142c0b282eb17960c845e480950dde27c40a68949128a04a40ab826b044a2afc8658bbd00b22dc435c82e90701055e00d8157027a2f0c0a6894706660a2c16a82dd16e22afc35c85ab25e21b9c2d08222844b006c09e8bc3029a251c135821f0e0e2afc8f686b90449059609e8bc30ec2059481a8b8282cb0594113c5f90129059600d82eb17960c8409e8bc313e203ec0a6894702ca0c6c39284950d361a8c5de8485170604a417b91bf0a7e09743d29185176a4b84113425d827a2f0c24a84f1244e2afc30e82d505d2097487a8385173d05960b2831ba1922e0a0b2c01b027a2f0c26d814d128e1a0435b82d10129056e9c5809482af055c0ad8b9302ca0bac5e5430f979604f44668bc282cb04f45e1831f06422dc48748a6a82af006c0ab880f0f52202c81b813d178605344a384db061629ac4f8914d28fa03ec5c1811d0156051c0b28b9301622ed41879001173e122c87a922705aa0b6455f8b71092a473c30e8334861f04f45e18157061629ac405903713e251f426d814d229a04740a380b1176a02ac5c1850d061e2f2ca8c863929b10c3e09e8bc309b6055c0a6880b206e0c2c53589f1229a04740a3850d28fa02c45da80ab094e203c4138d2d2a0a1ce4305845508b60eaca918b9f12aa2eac7ed8bbc8617136c0a681632531055e09e8bc30f1227c400d80e5128e055c185880f0f52202c6969037027a2f0c07d914d28fa2e0c25380c92a4e04549048bca82af006c09e8bc301ca20443ca880f0f52202c6969037128e0c3c16a82d916e2055c53580fb229a51f425385d91796541439c860b08aa0454055813d178601d40588b9f200a2ed20abc13d1786058c09181092866055a187c0e5027a2f0c5c1830f2a4e2f2a187cb83027a2f0c18d8a6b29fe0c3a18dc80f0f52202c6969037229a46f4896430f8e6a202c696813d17862dc44ef920f14d653c45e4430ba3fe29aa09ecb8300522e4c1758bcb027a29ac09189f109120c2c5b8831f1d5203fc75886b105b20bfc24d86ed09fe0bdc4538852861704f45358029172627c42448d6d221e2afc05582fd84d601cca8342eb84f62e0a09ecb83027a056e19282ae827b04f41758bbc827b2e4c09e8bc9099a0bf40ad8bca85fb13e44438bb5012a029c5d58d6110a62b4cabd80ab0c160bf209ecb9309c20c4c980813d0d4627c45e58cb701f6122419083e9021e1d9c5b8879f244e2afa175c481172613e41738bc9258e214c1758bcb110e226c5698bb50c1602ac04a80a705fb4ecc9c542eb8992056e38186b502b50b9e9c98094855f00a45c9415baa32545c5da410d9706020c72a40b590fe5044344873081070c3c04a402780361cac2cb84d9092a15f2011c0fb063a0b649f894a68037006c4a180270056056a00dc0270df2009c1738029016a25dc4628075055e133427c801b0046020c0ad835102ce))) (q (q (ReplayFast.packedGroup 6 0x4643d288b10c09054e10b8101072229b2080c15302020d8c10b876909b643ec86f802b209e28045f88be925a22fb20a9c10106420d8c3b484db21f60c44015849504861a545e8815317a90c4608083630ed2136c87d831113f21254121431182020c841b1876909b643ec86f814d092a090c2fb89fb283627f41ac8f8e82030c8410b876909b643ec86f8101062211fc229850f08420e4c22d8a27273228aa22dc8a918865524622439389b61da4188847f0a1e108487d90df0bee114c08083210726116c2418ba7273228a222dca1b273228721c9c8a9090a1a54604431182021da426d90fb0726116c015831111521a545bc431188c20c44502446186fe27aa22dc1010726085c3b484db21f600ac22d8a2306fe28aa22dc8a917410e4e1c984a1093e23ca1c9c4ed0d6211843aa436386c626d41b1876909b643ec1c9807713cd0e4e135876909b643ec04382791af10d8e1c88363146e1da426d90fb010e1dca1b1c32100560d8c058947d206e202c1c982dd28d90e4e190802b06c61da426d90fb092a054c55a436384f21da426d90fb010e1d9c55c42178ed2136c87d845b042e0c841b180750726021c6cc43938ed2136c87d845b042e0d8c454878106421db4015904f16d50d8e3b484db21f6116c3c0821706421db401589ea842f0e444d4876909b643ec22d849500560e443c4821714ea0c7c16c920f01fe4fb445b42178ed20e4426d90fb092a1e2422d848b00ea09e43c084d30dde1c2c1bf86530b5e069c10b82d506c6182c33885d7072616ac91287168727122c03a88a5115e22ac696821b10560e4c9b681131fb60d5c072935314ed0d8e1bf83c723d6410c22f91e4842f136c87d8495034e16bc13c86e32b5e085c30a818706c5194e043876718ee194c51c478984f255f40438767146d1e0626d876921f6116c24a802b0dde437c3cd83210f021e2451280ab230a46bc3c789fb0d2255f44df479b8722437c531478986421e0451280b11b9d1e0619088a902a62facabe808715de1dce13c876682a7122c07d86bf06fe02c435581528ed7069c0948cc923da1c1413c81a10a5e375c29f8187014d116e1c890df005629844f3832101f62e6c05881510f6a1ee441e88bd1732461c22d91928ecf09ac0398d788a5f14bc291827d25611d8e10f80a68cdb01b401642c985924f8c33682f28eaf2b5c50a47039b2636c43888dac8deb0d64ab18b548ccf38e46dc80c91a7d18b691c8870882739946f284411cdd0d6e209841108ca0d6a2e6c029286a2b8a294c09300ca00b2274c4050b990cc60e38d768603330c18081d11d450cbe68f86431a290c0e27994748603075c66142ff8c5e3b2a165c3eb24d614fa161c339217104fe270813e84871d7cabe413f89220cec8284083827e05340418b80827f020c09f41619faa279209fc71f04860cc41658083170a13341348161027e1bd435e8b85034e0bfc4eb862d0eae2d8c29486710202175c1f582c306050b2e12182cb01062e12165c2cb10a6537438142cb8cce129c09f86f505fe1c0c24487cd099a058449688af0e3a152c07d8885065e0b74a6e8857104e1a348be84a11a5a0cc42748083125e24cc5c38b6315620b2cabd919306021e7c34785b90c82116c5bc8cc1234a44ba381c08313c5199e2668161027e1bd499586668d7b09c402c42c385aa0b0a198c2430e062e140b0813f0dea0bfc19887b1179a1ad4a8c86bd176d1c0e0b082ff06622cec40946ff81c600b20b0c13f0dea090c17f80830c2e52b45c289d700b20584174870282c304fc37a8083295a185c0b0863923ae1bfc4eb805904862e1435c82ff27ce0684381cab113c653746bd946e82c304fc04186170dea52b44eb805904862e1426682ff11ba21543e5816123ae1bb438e85e106a705bc5bd4161810604fc37a816116f904fe0a4813f0e05019e07a843707c2057403383b6827f069c09f83528e071bd404187028ea700a44f2475182de2e2a396cd6d15651c0e381871f80522dda38dc02916c91c0e17f870313c61c6c7548b628e37278c3818b7f16c6132417f82d9170e54945ed80588e33120424489ec8e07048c5bf8fe310be1e644f181091ada2ac4423815e8e032b0416e89f28df305bc53146f581062972189c6fd062633220bdc03302f519b6149802c868b19b41a286451b511b0e2ce851a8d830fdc18546b780ce00b211ac6b30d6e0d2418c873081671d8411a4095816602521bbc37701290f261e48094862b0c5404a4217842e025235dd29101290b0616080948447088c04a43fd87fa0252354d26701291a5693080948b5716ac04a45a98b520252340d121012919e682e80948cd7422404a46578cf2025229fc53f012918c6aa680948c53514c04a4627a8c20252283c507012918269e180948c0b231c04a440188020252300cff1012917f69a080948be7401c04a45eda012025218cc3190129112e2f68094847b08f404a4185830a0252118c231012908ee11d80948483090404a423984720252051c0a3012908be1178094845b08b404a422184420252140c281012909e613c8094830f061c04a43eb8be602520c4c1890129091e2fe8094846b227c26a848d029a113c35193011ac61804123872b009a1bec1f59231046a112a168c2d1012918060a68e8f0d4e35722fcc3c5098244fc1ee45f7829a) (ReplayFast.packedGroup 6 0x13fc42f881510ae1ea442a882f10a634b481b811501f2039c04181a726da2f044fa80231fbe29bc561821f0d02120c19a40f9aa4a00ac08080eb2ad61c6410640eb820200aca92849101d603e408a80e50316062496589e3091208361128b86831304040159525092203ac07c811501ca13e427083250106443421b80e7034e04a40a3816709ee027c29b8347066a1a0208ac02b2a4a04545e689f31d621224932849b24b104560159525022a27d49b688bb20ee3584097c16f13d104562448b4929b903e6a92802b0202124407580e716e6278426694dd10aa2d8c41780f90252138401581a726aa062c1ab8b69201e3f745b583c5083e187c20c40f982022dcc01589e129ba215c3d4952516c6122424880eb221a020c07980f9244e2abc10f876a81f3069c07c40eb8106069c075818916ce278424392f700ea215c5b187a90252083407280f301ea045407cc0f9025e4a2a106c4e10792051a0c4c189174227cc16c820981fe25fa075cb75179a2e8c4fa84cd05b241ea073c02b2a4a040407584e123b21a945a68edd01ca0d5c104820d03122d9c07389e0841b2e8c07389f483130c7c0c442099742039c4f941898d624a7ca95836481d700ac38c8101005655ac10685270a4a549427f88570f520fac07581890da6540415b822502de2ebc4fa897505b203fc5618119050201bc10442b781062d8c13c876281d70d5c080802b2ad6549427f8855105e03ac5ba8b73056e296c1b3816f094a3f745b442b782de2da41ab8c9b201e400c5b540eb805655aca9284ff10ae1ea442a882f044a27d40b782d901fe3f7c3bd8baf02322b0c5d1806f092e47e48078bb8804725444a780231fca529c07582b382de2eba112c4ff10be205442b87a910a634b4880822483130404015956b2a4a13fc1f5885f102a215c3d487d310a634b42d1856b02f2061c0c482b316e62f3416b8ac085675494159936d15863f7c4fa42b3aa4a2dd455786ef03b6296c1908459244e27820edcaaf04d60c9417689e100e60b7491381db01f2065413c94c927d623aa106c3eb0b4600ac19284f9041a13848ec86a506e21b8c1768281277e195a106c5a300560404ab5871909fe214c42b885f220234b43d48815041a08944f08b730dde0acc1908a5b16c609e410f816f0ce20bfc5b4860b20862daa159c73b08b2182c913867105022aba112c6b1063e4a7c39e82b713e50836080802b2ad6549438c84ff10ae1ea42d1808316ea2f044fa82d901fe3f7c3998ac300de0a040c3820d0ce2095c0534101834e020c112402b805604045349525178e020c0d38279044a2f1437782b308862dbc87e91af11e62e0441680ab0162047424e84a502de087c5d98ba90c5e09840ca81a5057218a414481870635110e15987f7056616bc13c82e914a6069c22b92690885115e17486b90d0a0ddc6594443856616bc13c82e914a6061c0d38083044a20fc97f86b90056141ca8086230da219cc221815b1701110e27084b702de158c48b9357084b027c1f042b3aa4a00ac5e38279020229a41908325157a09ac0b38e34820300aca928bc70106069c08082b3178a0896273875f044a1cac39786a10d361bec2cd850685672af413589ef01061bbc1458b6f1702054e09181a70d760a4c051857c820300ac4f79525178e020c0d38d6d16de2a5c07f86b1063e04045e2936d116e1fc45c082b305121aea080c75f044a054c395409da222170404e831280570e44a92810114de136c24a802b233e1da44fa8bb908522e8c8f386bf05b21ae45ba43cb813a4ae405343ab80b655c21aec2d921fd0b2621288431a0103ae252811f01d60d747ee40eb879603aa0efc5e10b72178c9ce861883bb138419d411785aa045a0b4c21f059103f69638b3708ae4682074d56706650036037832503620b74199880b101e204c69687a920ee044c07283ab08ae117c39c919309361bb427f800d17022f140418c7502524604ac8803d002a0dec0b3400d89ae0b74199880b1a5a203c3e9806f0f52044c072880d105e0eac22b845f01fe03f439c849b094e0e34379873d0b7a464c40887950b3206c4946860f094603a40ee844303be1a4c0b48897001a1e2c05b80d083bf154c2a281de82d31a4c0cf889703b605a442741dd8b7a0d340ee863f0a8e067c0ed8169243e429a0eec34d03be07742aa819f90d6067a253c1b1010d0eae03782dd022603940d88119228211548c983ab094e135e0808058894f122424284a709ae44342278c29133a2a94094801527d60dea253cc49089e311a1d5c4550e7a464c2448485251a128c2538489090a021c1d583a90332135e54f8c230bde315a1d5c0870c1656441d544a7989a113c62844a38c16021c25184db061646740438aa1153a32649f583aa89470ea420e934b189e53c454d42ef81f60c8419982ef1016203c2538d2d0f5255cc39c44a1834e135a1e4c16f0791127e0d385e8804f1d84013425d8a4a0972241c5330a5d11fe08593e288c31944991445b80765202229c1730a510e8e0f78a548727527419a82f70e0e0a54187436382ee1a14187427f8282128a0dfc1bf04fd0b0605182c08487081c1d14217a93a088a0a9c27d0b410406080876909b643ec1c88a6102020e444d4815302020d8c10b824286230d243974243872212541218a5a842f01d424580ff05b2)) (q (ReplayFast.packedGroup 6 0x604291941e83030604a93827d05aa08245bb427d8eb2069c3158225866e1d22104c4950eb24d3c30b8209014a09a435a8333101629744648b7c830308243ac8495269e06049ed860b14ba0294134944316f908263ac8b50814b05343ac81a703aa02941048225014e1f1c3a483550daa028c13e82570362219c29082ec84fb125435a87590dd21f1ca93934f15620ba45bb82230c2e3cd213cc271172908963ac851e8447005c35e420d837a162a104c1d50eb2159c0d38572814b07540d380170eb21254052834f2061077e0ea81a7069d076e2e785c3014d07563ac80170e9212c424a86b50a1e07540b790f70859075644785a7034e1d6429e418b8106398a0c4c12309ce0fdc0a3417980b600b20b4c4bf0ac6049a0b0c43d0115054e8358304822b33543228d06821310dc0b7920a8203075482f40fd813e00b2075c0eb04d609bc61c40eb95ba09c457d40e783b20c3205ed207276102762b18080805711bc235843d0cd9005e01480170ea2005c04e802b0ed22e42015c0171ac2215441780bd14be048c01580e716ee005c4f28b6512ea2acc26580eb0c5e03142f640eb8106048c38384f7002e069c5c683c70d02087c25884c10c52120c0c3844681cf005c05e8a5f0106054c00b80bd14be048c8b580ab29ae2e346b08853106e461c22e837d234e2e2408489e509ee1cb453982d5092e1ae4166878708f902f600b8b77017a039c055862f07f9039e00b8b7701ce005c2528cbb13c9039e05e862f1ac2215441788530996005c0418279013e09ec10f86bb0d522e5c31490fd16ca4ed416382c5008e05a205ec1491ac2214c00b8b8d0806182c5bb827b01fa544c5cb409d802e020c0d3809d1722437c1c884db1716297c87d89e5171203ec03a848b017a2e3405890dd23ce0dfc4bc8b450b1a0b549cd80e5171e17ec24a95af023a2ddc43e8222817b136c87d84210c5e00141d5835a813b005c04e8b970cfe2dda04ec017013a2e5426680e714be2ddc05e8b8d080642b430580fd16c902f600b80e714be02745bb81290e6a02f407593710982056a05ec0bd083639fa075c01717122e542668a5f01060a1c07584e1028e27940728075142d03ae5c78c9b260639d204ec0170106069c27380e709f225f45c780eb16ee059c64f8c9d013903ae2648481002e020c0d386131716030442a882f0b3217e49b88b89260626b2073c01702022e5408a80e7099a058442a87cb09f203ac2eb865f0e2e1a3437182d502f24c7c32f81a7092e16ac3704179802e2794a6b900316ca08245c440eb802e04045ca84cd02c2215c3d4882710a634b4091802b13ca1224a928b9701d619c42c685af0b5a2acc5c487571fbe44d45b294d7171903ae00b80ea822b005c37686ef223e2e5a073c01702022e54266816110a634b4091802b13ca005ca928b9701ce19dc075c60b0c5e47145c686b10f5a47545b240e7802e16bc2d682e5156500ae42f879910ae1ea400b89e5091209a413e8ab300e63f7c5b2916b0156034200bc10101ce03ac37c80e701d629b401584cd022a297400b802b04f218bc0ad860907fa13040d080ab26e228dc27e8a60822b00ac6b0885301ce03ac536952514de1bbc00b8a652086182c52e80fd87fa1aa40d4930e81d7005c35c802b2a4a020c0758bcd01fa214c41b816f175e05e45dc9185245e100c05894ad1746182c8c385fd02b61aec24b811482f300aca9280fd10be1e645c3952502f2056c5d184c126e105e600b952504f218bc10f82630c1202ac0d0869115850456354837d097a0b1423e40fda9ba27d2075c0170d7200ac0d3888701d62edc27980fd1ac24bdc7f18bad1742138c5df40fd81d6214c569957b170a02ac30583fc81d700ac190888701d6358497b80fd015645d40b783fd0c5e2e92075c02b06ce12942668321104a1bbc42988551a5a2b4cabd882f232602ac30586ad0d5e0ff45be8933125e05bc9ba8b7b16f2077c38b83d70d1a0d5c1ac8edd16fd039e00b8d6d005603ac080870111ba217c3cc80e7002e048ca19916a81f30c9c79640e7820203ac16a8017024600ac27c952501060cac19694d722d602ac35c8d6d0e02039c266882502de18942158f6481d7005ca6b80170212048c27b802b034e45ac05f80b90d7203ac24384890e32279c1f087711d8a278a075c02b002e048c8b580ab1ada03ac4f582fd157103ae00b808301d6054c4f140eb8056140c42f879910ae1ea44298837002e048c8b580ab1ada557c0758075156a125c2d6806f005605bc4518ab681d7557c08c845d02de461c55b40e793ea2b0c24482fc80470c7c199880b102634b483b927118e1005e01595250106040407380eb00462dd4494892b16da2dcc37784811fc621543e5816f16d2005c1fc862f04f203e450187cd0bae1a3c08a837316ce0d647b58f731ee219a40ef856f1ed904562d693bc81f3005c015810101d6008c5b9816f16d22db47f188550b3220bc31782790dea2d9c24b85ad2032107c3ea828f0ce5005e0159525020203ac011816f16d22dcc5b68fe310ae1ea43e98855105e214c240843516ea1bbcab580e70106069c5b58887078e13ac8218a5b023a182c13c8b630d02087c35483350c522bd41318e6d034a05e400b81da80475494015810101d655ac38c8023044a2f32011c101005603acab595250e32) (q (ReplayFast.packedGroup 6 0x3bac02b81b326261f243de817f1ede0ea404342758d7211f20f5c0831b963ae46758ced04f2364401e822d1e021a5c3ec90450ef23ddc0f582b51dd616149dc81f91efe0ea47a885491ede073c01d8fce83d7020c0d881eb04e90ad604193190372066c7bf427980de020c6e58eb91b223ddc1168f010d2e1f64822896d1efe188422d8f6e84eb4c64775426d827637da123c0831cb908f60418e5a845f191419f41ab8106179a0c0c181035506f6180834e83574bb40d58e971a9d06ae0e888f6833f39341848d3682f300f40498178822f045c7e28fc30c823d120a8c3e309d1053623885830675045e9508f470c7e19147a440a19c0e382431f8e04803714ac29c85ff05fd0036006820d02a10036052800d00360834561401b85ba06c400680a503562f3419f90e914de2e1c09485e101f6125426d801707a60534039821f02b61aec37680a1244e044c24280e51782006c31340a184da134c2f086b90f4e1eac3e58795111a1c5c38e955f23221fcc055860b0585006e35c849509e2109c5a382b5000900360d586b9092a43a4192833f034e045c0d8826d05ba01cc1778a6d2a5e299404f80a1001a006c1e4400d864a43a408b81b100e60b7419f826d05de06ac536952f14ca028435c8495034e067c1c1841d000a00349c2815b06ee44f20cfc073036212541e982e5010e54ec28689931b39028626d93730142021c530927914cd045e8748117041a28da08bc23d09a60cfc2f086ef0d72125400b83d3029a0c840cf821f02b61aec260820d04e254bc4508ab9022e40dcabd947d0c1602ac20a9005058610448a581bd156a1dd403a822e841b069c0d0c377239d067e190833f047a134c2f086ef03561ae424a84db002e0a8c1e984f112662ac413881a105d204f41678879041a490c08b90371a5a55eca3e914d2326183c30680af023a1ab40cf8541210508f60d586b921d20cfc1928a6d15820c841748279047a04f4796423da1d229b419f8b2b176e0c8420e8ba100ea11fcab8822f1b3105460d5832513e6134c19f85e1014a27d437790e913520c844da826d0d72125400b83d3029a10644f1821f02b61aec45084c1022e40dc696957b2326182c22f81510156105480282c30822452c0de89e70eea01dc117c50d1a75045e4058889114a045c19941ab814a06aa106cedb1dbe143470e41ab867e005c0d384950ec24674a78841f084a1084134822f0622175c11e82270896091c2ce813d03561ba42c4857f033609d455841ab834e167419282d505da0ccc408888d0c9a19242c6860b0b6a06ac1064311864a136c3b081a7233a1254041872b0e5e1a8437d83110b3a04f41178cff09e2005c0d38083062a3afc0b781bd013e028c23e809d072e36641768ab1039a3d5a212c2e7270910863b0833f04e23cd220fd4f10ec20cfc5378271083e3cd417394ac883f1d845c3822fa06a08bc189441b88ce488a20cc33f13ca27d44f58b2b1351100e9198aa887fb125430a4311829a136418843eb9f7a3edc3228f42872b15641ca43e994322a4c5f38c3f07d231021efc9bb147a2b9456f83e9158d0e4666e8d1119b218fc66f437f8d3e1a9c187437381260bc21b8cf750c8a3c8a1b3cf271efe190c7c143658d3a2d321a0cf2f068219143208f9686830d047ca435b85d2415213ece251ab218fc13e8e1883034bb40e7818086ab122486b434f9b064c346a743478d724c0424894fb21190d063218f9a86730ce43a7433f802e016219bc12b06f61adc1db43178dde178418b42d38ce60d1402c42d1872e0b4a013c4d9092a053430e80270d360b42196c5530aaa3e9a186ccf919fa18fc67d40b59ff602d217fc17102ea029a16dd451098d051e2db93cb005902ee0418146814305bc24684d5256602849bb82fe814313540d392db0142409c02c80a504660534278809f061a051c1f080bb0be209c471a813d05da3d544f18b6305b62ac2186c48d09aa4acc0d392db0142409c0528233029a13c409c81272696432c4aa80bb0c420ea436985f11cd234ec7aa8e551bca0764088813d13710bfe26a814d013e409c11981a709e204a431391ed01760f8217ec425059b051c959812681771ae408583df2816146a050c0bb14be123426a92b3014102ee24684d5059a2e3495980ba859b279407d82fd172a0b345c5915517120dfc4bc8075091602c48d880e5104e4a3c9a542cd802e016474880a5172d02ee00b81a701662794119841d171203ec246947b2812039482b87a70f961ea403a8b8b002e01645ca85e109a602945cb86ef0eaa1c5c5b2868d0d7235743ef92311a8502860d3830b01e602845c680bb025902860d3830b0466123417e8b95059a2e2c05083ed00ce1b146ae42fd834e0b5e00b80b2859b005c02c8e91172e069c3a042c38576099a14bc14121020a5c1b442b98e421c2215bc6b9092a1ba2143c1290e0e0b0a140c3ed0a2d06b60b981ad088d09f60e881b91ac9089609d8e1a838b07147054209863e0c7452441e981a61e5442c8d6083bf34bc0ec8e1683ab3b3474d81c51ab5070e37083410dc506060e181d91a9502963e384db034e1d6435a8181179e08940c084db181a1d6424a80a5067e0f22052c1d50302069c29d8759002e02940ea81df03d21b5426d8c0d2386125435a820d0276542a0efc2ed0c6a4f6a0c0c1df03aa) (ReplayFast.packedGroup 6 0x83611185ce83c7279c18f833f0b9e078c5958b9a83c7078c2e7831f06420a2410695750666182c405903728fa02aca9185e38b9e00345cc420d8b9e0b741068ab483c700a40f1831f8bc60a245bc833f173a279c530910f1ada02ac4038ab485ef0b7403982ee8513279c2e78b7902522d9c145831f0dda0a2417b45e382c629822ecc2411c85173e0148b88863f0c7c16c80ff0bd503f605180fc8a67069c29945c19af2143469a45bf81fe57222dece41103a37822dbc65d0cbe091a27fc1950676072c27f431b86c60c6a2d7c09f0b5d070e01481c28b6b048c1bd45af824e1bfa2d6c257014d16ae094831a8b4b00a45c845a3813e058c06280a302b90bb601482ec8b4303ec87a44678016090c31f84668b373d047da86451f75020e041860286e3020c1b8401b8106006a17ec08305f90bfe04182fe85ef020c17b45998106526a05ac08301690b6e04182da8313020c0c441db8106076a166c08305990a1e04182868b27020c381439381060e4a1e5c0830795164604185928b17020c526458981061a0211ac0830469160e04193fc8533020c14c457d81061aea2b9c083144115ae041870683ef020c0fb4219810608622acc0831bdd154e04191fc8153020c05445478106434a14fc083053d15160419146842f020c10b453d810619aa29dc08315e914ce041897c895b020c2564131810604c2297c08318e914a604194cc8a43020c72a451f8106345a28ec0831f65146e0418d208a2f020c2fe450781064af2281c08320650c6e041831a89ff020c74944fd810632c2276c0831dd113ae0418f7a89d3020c67744e381063dca26cc0831e41135e0418e5689ab020c7b544c981063392253c0830e61128e041872a8937020c397448781063722241c0831ef1119e0418f8888bb020c72f4459810632a222bc0831c25111e0418d508887020c75640a78106029a21ac083190910b60418de28857020c65f442781063342212c08319a510860418ce8883f020c67343f181063d921f3c0831bf10f8e0418df487a7020c64943c98106325217cc08305f10eae0418f7486cf020c792434f8106398219dc0831db10ce60418ea48657020c791432581063b9a18ac0831d690c460418e208613020c7194301810634e217dc0831e9d0bce0418e4485cb020c6b942cf81060bea161c08305e50ad60418efe855b020c71542a7810636da13cc0831e3109b60418d7c848f020c7be424381063e02115c0831f1508560418f2a83f3291c03989b083eb020c66441eb892e167c86a41e587ce2b320ebc0831cb106fe1c487d0800f020c003412da53a05cc229812c836715240dc90d0800315c482287790002460a0cac08325ce3c940d98eb6806b16941f88338801705bc04181bf1b96065479381d704623c0404682c30192364401a8f8300163dfc72e89111f0e1964014842f07f20ab477580570a3a1f3c3c680b703c705240b341d7810600d47c181951e4e06fc6e582c3014e025c0a88eb91cba03246c889111f0e19640148ceb19da05bc219838d076a0ea409b81410276022c7bf8f6f1e6637dc0e5876f12d61c842ec41bf810600d47c1891105863e1c32c816f2529065604181bf1b2200d47c1824d1e020654775823b1d7206dc129817d1b9506fe04181951dd6020c11d8eb9007a00d47c1824d1e0233ac67682531b9606fc0be81b904863dfa0dfc0831d723d440da817c832b020c01a82511f0500d60418f77010607ac0fc8f27006a065477581e303ce3d447bf8f67065608c41538f010fc216fc82d8fd2832b07e40ca860b03d608c412f4035810606fc6c881f91e4e091c01a8eeb29421f2440d81eb04da020c0238191211a424c7bf8f6f22463e1201ac08303d6011c9e68f85006a091c01481d7027605bc4118df7211a2b742208f6e806b020c0df8d9103f23c9c0648dcb048e3d9c0f5804700ca024c014817106563d4448881670a6e00d416041bf810607ac0fc860b037e07fc1b3833e837f020c13c8eeb03ca016c0fc8f2704563c042df81eb0082182c10a81f5071a0ea47bf83671ede151c0df4279855a07aa0f2c08303f208ac78081eb00823c9c0eb8dcb011a46ec77581e5276e16441c683a91efe3dbc2a3931d10da416c990422b846207aa0fcc23b03d5075e0f5823b03d6075c305823104c5075e04181eb03f2364404181d704763c9a0ebc0830362075c8488f7e83f307ac0d88a9483d7020c75c81eb058608ac13c8d9100b6020c0d88ceb19da07d47bf81b9039e07e47754279810607240db82788457020c0f582c304560ad46c8805b1e4e3ae44908f6f0aaa05fc3e2885107560e341da931d1efd0ad604182cf056a3baa167c08303d608ac12a80a6856b020c1158f2705863ae415a94a08457020c75c822b1b220b0c0f5824f1dd64ca415ac7c90f7a0ad2115c08303d6016c161822b1efe08140fa422b81063ae42a481eb219a1eec041824f04963bac1158f008587020c7bb42799e4e093c77541eb8106372c0f58f2704f203246c842b5810625b40bf8f7f0c423dba13cc01704f107e60fc8f5084f3020c7bb808303d63c9c75c827903620b0c0f9805f1efe15240b789211ede05fc3e28851263a0e3415a42c3810609e40d88dcb1d723bac02b93130f921ef4041817f1ede0fb41d482b5922210ca13cc08303d63c9c6e58eb914aa))))) (q (q (q (ReplayFast.packedGroup 6 0x10cc0469159054e0ddc33a40798db205bc184821901d6075c219839f011100a609d816f0d9e562404f80a3002a002c84886db034e1b3c5a686c90db201e404184f106161434052809d270600a448090ab02220f8a041c38d02ce13dc29b926f09d60c541f1881f09a901e64ec808709d642ac1f1897109a900560e581370276050400a865d00f2020c05485570cba05bc3b09082815319741208437084e347408780ea8107072c00a865d00f2155c0a0813b026e09040c6808307de181c31080ed071a06640e480e301d6028c04f80a9021f1b3c14f40a98cba181c054926f034e14dc0b340e3884e0ce426c908312d61c9c2ac408384820cac0e580150cba01e42ab8141027604dc0b7841f07c6420c39393d720a613ac075844109a901e66558420802b005403c8239085501e600a81cb0282005c03c808301c605bc2d882b481c70fbc30383b30b6200240c14083802a072c08781ed04720ad203cc0170396050409d813704820c2c285850d0106043c2c8841b274601e41b94083a2b6021c1c38079083250fc1f9808280f311ac21b8d1d0771005603c8015092e021a00ac079010e01e40378241031a038c0ca81cb028204ec00a86630a1a0ea465581990306109c27e84c908b2187407582450861060e01e809d015302a435a85bc81531c9c0d38227046900560e58141027604dc00b8421002a0e0ca1f83b907e61464041d0530e4e420a00ac16f0482063400b8421071a01e410981cb028204dc041915b002a0e1c20c943f0a32131c84140838482063407184210426072c0a08137013e0cac20f83ab062a0c9414b84c7051a16f43218743090501e607182130396050409b8241031a043c03c81f1030602a404183c10faa024c1f985190ac211c42639081279e17fa0c1c6631956060a0f8c23d039501e60e5810f048206340718213084a109c1b383390676125c0a081372102043c1c681830b22020c3ea809307e6131c03c863d03e1060e0a0813b026e0fbc331850d23f607dc68e40e38396050409d81370482038c212842721022954087823d030611e495283c107e634742b08663235a503211ec497021d060e0e5810f028204dc840817303060e1c1df847d0ac216720c1c1830396043c1208141026e42040b9813b284e08f40b1916b29ae024c12d83ef0cc610ba12dc08308360fcc0248d1d0ac20cdc1b1940c847b059c9d1850d261e1642071ca550396043c0a0813b026e07b40b980a90106108420f809300ca028c0b788ff1a3a1584840802d08f20e14071940c83db050409d813707de198c65581ed1a3a0e940fbd21d0e4e50320f6c3ef0cc61434a1c410f804a043c144808307de27620e5c241031a0c2422b81cb0432072418081d700660fbc3318239055a07dc11e854923061eec3e2908f10c22144431831104b61174321931d03da3fb20fbc2410396075c05183ef039208640c6845722ee135c0fb838d07620e7c4b5808987920f4c36786c90a8e069c044847d04f3036c07e41f78cc6131485d41cb8396066c0eb41cb810e07dc26b818d08ae08f42a482410612072c1c6816f013e25ac0bf87c510a24c7422e85c30c9e09e42a387272aa909e632783c907a604e40a281d702a23ccc2e5872327ea16f49b9902283ef043c1d481d683a711a41cb9520839306340fb86db0392074c17281cd0671074e0e981c7088d07261368443039209e20cac19509fe13b2262c3ef0c0e1d849fa41cb88ae072c11e42898b6e0a22258c4b1098a02ea041c3bd01060092315c15310b9131e05383cb0e46131a10bc129042e0e240ad84c12a1918a69d180248c4b01f401245e5802e16f208dc6f10d1e046a003c5bd000d152e1c180248927124c012401d8a961c4443d85e4802705cc009801d00ca0dea311c4410b9d106624983b8805300a420c43e980520fa230fc02921510f7e01483de81d700a407541e5805207921ffc02907fd18760148a888c3300a44c04617805223e20b3c02902cd184e0148b8a8c1f00a4619460d80522e32304c02915b518160148a8e8c0700a45f045fd805230d22fcc02917c517de0148c368be300a461f45ed805230ea2f5c029156517a60148a3c8bcf00a457145e380522e522e7c029171d16f6014876e8b1700a4620452980522a4a272c02914bd12ce0148b96882700a45f240e386c6038a0e2ce2503a2071217ec5291f810b3e27082fc817b175c27284e709c212cc2588241028a08e468e833f002e4f54a73858b017a16f420982cf04e21c7a209c02909b6005c27387e70ede1ad419f84e508262e445c5896504de4c0c559867b04f62682209c329082502f601484e10482139c272801709b60cfc25984b1095e2eec5c78bbf174e4a1c138921b1762390c05580bd0c721dba2c5c029067e0c242a38271171d0d7603b802486ab0ef40124351ab6238d218fd22100490a262c5866301050096012827b16f1083605182a083c7027c0518b03031302ac2da413186ba3f62012cba316f2279c0c48a610b9e0834144831f0d722e740f1918101ca01140d386fd0642258416a82dd08fe2ad4098802506a10c7e4f38b6705122e742e781e3041a460407282d901fe0d520c4c20d03c6069c0c44289841a078c1cd420d93ce0a245d086ef0b9e05bc106828b0bc62d9a144c029002e1cd43b781e302de10cc73f41e383c6) (ReplayFast.packedGroup 6 0x278c38f826b05062e041428fd88507278c38f82dd04d6069c36080a514ba0bbc5c340238156201c19f401186a61c7c011801105d235b409e81670a4100460088b62804700441b88b628023005c4f180590e3e008c052801104e20a0c5c340118022297438f8023014a01644f194f102c609c461791890e8e41e41098c1e80230044011871e802301644f180110e3d0626051809f0312556a016c345005a00921b8c00d0e3d0ab602192fd055a227cac086c90f5d0db60b380ba800f18f400342f78b1a0db2151c38f01d9078e1be91650a9505ae2f0833e8047278c0118b80826305bc0994023802e008a090c54b068903a613582f680e30a341a240398b1a0d12008c31d04e20b64199880b206e51f4057910102d620443ca880f0f52203441794870242047c252849d023a1d948848039225a03a42428071002205bc098401187ba0f642a6834d002100e626d80e5017605bc0988b2507ba0f64069854d0bb60d3401c80730eee1dfc3ec88030f863f4c7e7830510ee08b411d875a8263029460c4023854603fc02c82d907ea1224138802302623f641b8885f0f32247c27c81e302ce28ec09e816f1c6238e4067842f015618e413282631c7e068c99d823911a5078e02c82711fb2217c3cc80ff05b20fd40f180cf11ea02ac09e920486e30164138927f12e6078a1b7c2890a9600921b6c35706a90dae012938106750d9e0b286c086c7152c207435d8252453c962846d0aa50d6e26991e2838307046cf435188e2463a14bc137052d05a625c8168838b01bc0e242cd8806162a15cc4e1059900060dc8000850f1a0c15c415782ae0a1a12dc04904b50d3e3418394865b15241964085871a02121a3c38d06e900961e08024868b0ee4012433b8776009219cc36d00490cde1d3802486630ea4012431987420092188c399004901fe03f802486170dac012430186de0092179c59f00490b962d3802485c70ec401242bf873e0092156c3af00490a9e1da802485430e94012429f891e0092147c38700490a361c280248513125c012407b806e01ea11ac2070335089e17a90fd094a20b41ec41f18712543206cc0d90fb107ae1448da683ab07543a581d10fd104160828ec482f311aca14415d8b660092095c429004903de211802481670a94176406380c617aa030c02d02e2013c2b4920b10324ba4030908d05c61a8c2278235068e04ac830868b01ee0b8c0f586a30a6605c405981bf216503de1a480f68257013c2b492e924161a8c934945681ef0c6425340b586e2002a030c061009e01f68e9908c80c305c42b4920b009e4ba440c848f0d4608d4373402d844e010c030909b0aca0dd41ce83ad0cc2139c0d5802d01ee036c89e807d0276144203ec1ab0dee32dc03e81670d7207c203ec1a707ed00b6113804300c2426c2b281ab097a32dc273854506ea0e741d685270b32069c05d809f016a01f4016876102ce04ac1db86b9053502d6113804300c2426c2b281ab0dee13041ba839d0a4a148c33092ef27d645bc207805f002e0cfc31d8345010f08b413340618d46113c26f8227094e1bec25b809f034e0f8402e8061016a021c83a86c2816b137c11384a7013e069c1f0805f008603cc0bc813b02ba02d437b945709464bbc03e875f01660d6c21981f084f30afca244227ab0e0e741d48043044e4ba414792ef0d460a7c0d3827908020a3480d809f072d09e624790b5034e089c22582ed00fa0a3413c86c2853f089c247844b0d46127a146c4b5096e12e464b84f709e2059a0a8c3bd004a05446ba42899f6e0e3c7d2425b87da426a11ecfc3044336b41c78faa843311bc8db41c184323a5476481c10db63aba10cc1cd036e3bcc36d8ee08427107401241f786a23cd20f8d27f1ccd07b6110801e837b122c23a844482c303740b086e7203a1a1a0b0c49101ed0516094833516b62d4a05ec565107d007e29c852d0a6a029c2d4853f0896149405e8139028a06f40f8843d003e13dc84140bd82c2029c0a080bc82c3028c05385c50b8e076c0fb816109e2022c21e81ed04c5058605385c70b8a07dc051809f0a72058200fc01f087a4c3c279908282c304dc0b384f70a6e05842bc41f7817604940f8c0a303b606f40f6c45304bd06f60ed826281cf06f40738cc30662355a0e5ce791cf6190471c41c9abae00920cccd271ba60e3c6ed4195822e0cfa0c1cddb2a963c320a8cf37071e3cea0a1c49111320f82088c73f00b1026604c8150821f18b4a8840ed877e0092071c7430b7902a619f826f015100761808d331a82351c6a185bb0c8a0072054c2710bd5022601d808d0285020e35a85e480f33b5c2de4063801a2ada014c57103724a8a00ac02907a604ec21a8437002a002c051816f2702132436784e9053e03ac21384dd083e116428686eb086500a601480a302de0f2400a800b0db21b3c364834f00c656242168b4d013a135c2a38301174e287c1c680590bc21a62031c01500521b6436d86cf0d92069c179809f02de0f2400580450272051404e830101064e0403c84d70a22018c012835d00ea26f2031c0a506020f242cf944724de408c29b81d300c611741888219054e16e42ba81c127c21d341564083a59e18840eb407980521b2400a86d90792011404e81a7013e05bc005938109ae01e49f082a109ba0ab422b845b0f76416c0eb9335085e)) (q (ReplayFast.packedGroup 6 0x3cc0d8804f066e0c441508125049e09440b78193085e10542608241035601e40e1412581e604ec0d8804f066e0c4419882a1003a039c63384ad0165042666c8ca503a23192079c13b009e0cdc00e8331016f38940e28cc6811b3fac741407d898604940a3404f802e013c0b7857a809f013c2b08060809f013c2b28061809204c2027c04f00af05bc0248346809f05bc0d3848d20a201340998527009e005c0f0917701e610dc278828101fa0e2c135829d02c1013e00b83ed00920d1c24681330aca414409d92db027210dc31084db00b202dc00e83ed00920d1c24681330aca414409d81390c4213c402780590a4e029c10f85d116b6026446a404f85fe0b5a00ec017013e08ec934816f241615a40278133053e244c030810902e201f400e808d0b7a13d435a8057065222643d982b9024e059c1db81c7029a0b4a02bc01d00c202342de86b509ea01f404f816f241615a40278133053e04240b8813f00ae0c24167413f803a018404685bd0d6a13d403e8059013e08ec934816f241615a40278133053e244c846810902e24c2418881c708fa059c1678069041e1b4c4118139016f3ccc46a408d803a01f402c823b24d205bc08b83eb252a01f402c926902de023405b814326123ef205bc6451f6e376c9848095819236aa046c01d047608c4934816f1e8e3bf46e3808d1e864cd4984842f0fba35e41fc878d25ae014c05b808f8292059a00ec07d00b208ec9348569009e05bc099920b12260184846810902e213c4052813f0622084c00e87d7022e17ec09d813704fe023c3d990170aa24fbc81591190129050e6ee80c91b5900762b4804f02de04cc084908d1226482c02c807d027e084c984823b24d20a7c0b8850d059e235428680a509e2016404f823b046249a40d881710346083c36986cb1046050c09c90230ada00747148db51c7a54f470e401d803a03246dd86451b7904fe05284f1013e08ec934829f02e20b4c8c4850f027604dc3d99017027e11cc0a686c30552062c04a8286831706fc13f407d809e05bc03e415382aa0df206dc5070021023e80b8581061d011615d818a8007011411d801700b209c46c2808f1b0e360431f8d830006362413687111a9e18846bf80cb88b602463e088050609023e1388d85000636241368711008a09341298d6b1a46054c99340038006036c6b5400384e236141c28d4f048a159400187d9208a13bc695844904b63602001c2711b0a000c3e09327011d000e1388d85070a353c2a780030cc9023e40282711b0a09b4022826918d231b499a808f01220c143878715019612a2122c34f1afe09c41c28d85008a3604122866f1b1509166c18d4f008a016431f8d8704a2094c6af8181048a348a1c2c23b008909c6120804480c305bc03040db845a01166b8838d04e2361c6c080451b0a19041c28058808b36046c58387034e0e5c1c68d810cbe362c6378c6b0db21b241f780450af60afc23e80db0276027c2fa8394872f36041f783971a5635c41c68d810cbe01646c5826f0af60cdc6bf839924d2353a1ccc10f0d9e36221cbc3971b010e366c0838d24d235c46c1822f1b090e5e1c38d8a871b360c6b88d4f01ce0e346c2864500b2362c32c8d870ade1e721cac1671a6d0e366b88c6f18d60e3402c86431b0e362c04c8d37011614343a187230b790e363318d8a871316ac008434f8d9e362a138cd371b02195402c86211afe35c4138809918de31ac045813b034e34ac9ab834f0c4636221c3c50d1a6d0e163348d8a870705bc2ff437d82763f820f5c1eb06a90dc67b08f5f0c7e3d8a194c1a7086e1ad40a1429d84f20a72184c5b502cd0aa60d380df072e4302139c3c707ae2254417837d111640a401242078926152c1b541f384f600420ebc4af0982129a0e5c5ef0021071e2bd842f0512152c1db41bb802e4f620dac28d0049065e0178e7e831b1e5c067402f802e00bc0ba80110626141cad185bc82eb160c0084057851e158c0124035860a200c3ff904520b60f0c001c003266900be0cb8e39006208e473c82311c2a00d401794b70f7a1f8c02b8259039606d201ac1971c7208e411880a90062015c0ba81ed043e096412a85311cf6072c1698e231cce15d402c818d119e00d493e41978496015e1168056820318fc19f40579b7200c471c8667015208c411c8e151cf252cc3dd87bd211e1f8c0808e2300ae3af40cb8e77040e392c1548e668203075c0f781f31c9639dc8268100836b00c4139818d83ae0ca4733404189b6124c2884031808206c40dd853d0362063401880410db6071a018c1b500620dc470f41bb846201040dd83090db60dc60da912b1c210c2611881c7806235120ddc2310062351411881b50062387c36d8040836b00c40da8e1d038e382a0dac1bb036a383a15dc7111d1900c6020803103624242018c2850082383c0188e31039a34d42c28e38806307641428c8f1922010413582bb0061076610f801080830a140ec81b1061238ec1b8908b1c3a06e470785d3008239048528e3d0e2208c43158e2886eb235419f4373a13e430a1b8c1b103b20bb415d83538afa00420ecc2851c7638c40ec8d35050a43e402081b106a60c2471493cd1c8249a471e885d0e22054a1a9c23121f10a16137833e84d70b0c008407185e601c2008c9e304d6004497a4283a1d22aba135c0111562) (ReplayFast.packedGroup 6 0x13e009804f00d304ec0cb404f802600ac0b7909b003a05cc0f6804f034a0532027c16f002600ac84d8061053e05cc00e81ed029a15fc99981b480670cd40ad402b8ac2156c1694013809e0cdc009812b00b2041c036850d005623540158033002601b42868107009e04ac02c84f1066e0c44150813d016605cc12486c102721e0c135806908fa0b1c2c38aaf04f6050a059c011027a00ac009806d0a1a00cc04f8107009e04ac02c821309e20cdc18882a106ce1e0c13d821f04ce056c06384bd0216051a015c01300da1434282809f020e013c109812b01ee13c418883310542007405980df04a60934135804902ee00ac00881290c4e0b6c2a18705227a0ddc7e840df803a041c05bc1d9014d00ce0198010816709442d640338066013c009806d0a1a041c19b8331003a087c0538251016d00ce027801302560164036850d020e0cdc198801d04fa004c036850d020e013c095805909e20cdc18883310542007401980a70722039c10f8785054a0d04052927e8067092401984bd097e0be40084033802601b400e81b1009e13c419b831106620a8401982b101663d52019c01300da14341cd801300da143400e810704920124096804f036213c419b831106620a8406f8109006649fc161806908fa1b2c3628573033e07340ef403382e6013c00984f106220a840194109814a004a06fc26b00d211f416385870b06498a036c107009e004c0958059066e0c4419882a1003a01b406f8109022e0754127824903aa119c0d884f112160bac0b2826b054a02940c084a30dc2468c8178587236a1c449314117821209440ea410980b2045c053825710cd037e0368107009e004c0958059042603dc27883370542007426d851301be07b408b80a706d2012409d8137043e042405287452045037e02782a10026136c9a7806d020e04ac02c80f709e20cdc188813d01be0924128801106ba0b0c034816508fa0b1c0a34109889e166206fc107027a013c009812b00b20cdc06f82a1034e027c03680f7062204242b281c28213136c289813b009213c4829810905da060436382d082130adc1b88aaf136a0b642f540df827a09a402782a100264d3c109860b049a037c46b944311f9037e02783110542004c27884db0a2603dc109806d04fe04ac09b8543227a0ddc2a1913d01be14ec00840df81be09aa036c109009e0a84009843d08de041c0958059066e0c44198801d269e068c17f8117014e03f412c825700d9068e25e843708da11bc083804f002604ac02c833706220cc4150813d0272012404f825b045a14ac0158253061a07d44e181e4827312f423693870492094418681f503c9042625e804f002604ac02c8337066200741378109027209240a5c1f5002104e6027801d06620cdc0ea4107809e004c07b818b09b61584109812b09e20a8400e8d1d0472090404f814b25b6007c0838cc5027241420c5c4371a3901a603482c51ce5060688c93668297347409d8137052e4144392921c8217042c13a4107886e131c90e40f38b864b32032c3b702cd00ce1bb82748027076400983ed002e013c019830b086e10bc0d384f3080a18cc31b830f04d61a2434285cb20a500ce00e83ed00260194083804f066e0cc41508079002e09442178639013e069c079804904b600ac29380330b7a052c0b0c3770d720c0a0a5c313053609aa019ceef00663e746e78d990aee3afa079c01d048201e668e80a680cb4a544c68651014d004e08383ed00260d5c0328269027a005c03c80ab01e6058406787910f2a20bc42c814b15e2290c57c9437099e47020b0c3ed002e10bc03c80c301e6013c15081a702ce0b3a03cc1a704ce013c18883ed002e10bc20a84c100b2041c19b81610ac215940eb807902cb3e647cf863f1f390586027831107da005c21784150982130c17c84af0542096c19c816102ce09ac16781a9053101960328262829b0d94187413f802e0e0a032c01d07da013c15080a70ac2347419b81070126029c0f6825f17f601941f09051198a3cd47cc8f9f25563afa092c3130021041e00e83ed009e0a840a6810703da029c2b0865108c2347409f8099085e481426f81f109e60d241bf8d4d027242d2083c14d024a00741f68013009e0cdc198813d002e094c128842f0c72069c01985bd062607947f58107299100ce7508d6f1e1a370c76a803300a600a20b0c01701e61572092c125029b00440b285070a2e15f400e83ed009e0a840ba8129062607d425e8705029a029c131825f27fe012422980df059505360fa84c102ca15f41f68013009e0c4409e8017085e105406280c301fa0a4c0a3caaf0287082430f41258022059400e83ed009e05d4094831303ea1c1409f80a7002e094c2178217013e0c041bd801d07da0c4c09f80a7002e16f4027833102ce094c0fa84c1025215ac28385170afa0074313809f014603740928e271a92386c6df85770cf104fe2b08378824b09440d68561014d004e092804f066e0cc400e801302ce02da092c01d009e0cdc198801310ce075433780f318be060418882a104323fac36581a708fa041e08380fc81e703141f6842e802705cc092824f01e63fac091801301f903ce092804f06220944127801701e605bc2178415095e130c1b64125802e007402782a106220cc419b805904de042463380e7054a06c417640f3802e))) (q (q (ReplayFast.packedGroup 6 0x1b540e2803f0139011e02386d30daa157c133804f002601742af813f0b8e171441f85cb04b901761548ce2808f1b54369804700260b1a023c6d50da60b1c36b86d30daa1b1c02380a7032a076c034809700ba025408280a50359025605181a70d8e1b5c36986d5012a029c04b819509e610242b195810426019404cce891c8608bc742409599c2344c1178d1a80bb069c2918439107e4d5c09d83e10fae017418181ac80d3065412c81eb040e06549f98137028201a407682d70a9602940d4406980d208f40cc822f0129011e00e86d30daa174c10781eb04861b5c0ca93552a06011c0d3825500d208bc68a80990285095636a86d701da11e414782c084871f5c0f340478da61b542e9820f034e1b5c7de801326aa08f4a8180ed008e11e414785ae841f174c36986d5038b064c0f581c503cf070416b41c582761f5a0d7c55f027d061e0b980df29cd050e2b3801d07a9026e0c3801d269608c404f87d709e2026c1fe83d504ba470c0f382430132101c130409b830e00749a587d72386142430a87d724d2061c8e18509046204dc26d81710dca0574239859d037e050c2ea4027a38649a43eb804709b613c40b885090136128c24d85670ba612f41a480270102066c2b185810329009e93484a30ace05c4013409b8fae142400e934b01362a440c381fb03fe185204dc7d70a1249a4023817104260a9c0ca8099013611b421e80fd0c4a349204dd269032a00749a587d7026e011c26d84f1011607142b18081030e07ec30a40939d56084c249809301364d3c063825504b2016c76f8f491af206bc99487c90f7a25b47a2833702fe3ce2049c0ab014e175c049820f031b063444840938926084c175801301263384671858d01da11dc9a782f085d7024c02d934f018d0b9e1118e2f1e2a143478b42db89e20b662b1915a825b15840968267063d03e678d80f906550b5e0d680130a960722168c1ad032d030e061833e838f071c19f40e381c60cfa165c8cb067d07160e2833e858f0fac19f416f82de4f72139c273067d0b16592833e838305bc0e0833e837f0cfc0b781be835b0cfc0b781ac805b05bc01640b5816a0cfa00ac015067d046e08d833e80c705bc0314007800e0cfa161c467067d0aee2cd833e8143028419f401b867e05bc00d40eb81d60cfa15bc317067d045608a833e835306a419f42b182de0f2a154c32f067d068e19f816f03450a9648e833e854705bc26842a1948a0cfa14ec729067d0a6e0b783ff067d05ce19f816f02e50a66748833e852f336c19f4165867e05bc0b242958e8e0cfa149cb2b067d0a1e0b79588850305bc829414f829e0cfa0adc16f02b60cfa13fd52f067d05360a6833e84fb4a8419f427b82de42da13ac83b067d04e619f816f027109c60b793de825b04b419f40df82de037a0cec33f02de06720ddc16f037509be0b7940c825304a419f426d82de4a0a135d191067d099e19f816f2621098e41a833e84bf416419f419382de064a12dc643067d095e308833e8497177c19f42498bb60cfa122c5dd067d090e0b783d0847f05bc3094105820a0cfa10fc647067d08662c7833e842f05bc55b421582de2ea2108c64b067d083e326833e841705bc0928bac841305bc8848b68840f11ac63c8d030546344a0fac0c50bf904ce0b78049068e04cc2b290ca83e30844105805f2b010796129801683c33d2c10a87111e8d000e16e80730005030e27884f50185077e249834483af4dac0408c890ac507560ae81cd851e03b20e3c63d141d038e31e80e2838b18f42a141c18c7a15ea0dfc63d03c106b631e842e802b18f400a401186ce00420a2c145002106ae18d8010803718f400d40eb8c7a03aa0d4c63d06a1055e0ab8010834b0e4c00841a38c7a2d1a0cfc75d002106062c4801082fb189c00841778ad600420b9c63d2439059631e908282b718f4aa2414d8c7a08fa0a3c52f0021050e2508010827318f49fa412d8c7a0f92095c601002104a631e9022824b0b9c008411782b60042088d1810021042e19a8010821317cc00841078e0a0042082c63d0c7503de094801081c30a5400840c38c7a16f2010cfc70485006601080192b0101c6172859c80d33ce46bc838f1e8900de0e080e080670a24038402b8ac6560200bc16f001e0124009801702660d1c2b280690465005e00784f1005600cc024813d0026124c00b84db0c36143c9f58037004a0dac21b930f0d92226201bc28f261d005e01580330026152c206800f092612bc288850f0186012409e8081004a081c007813b0d9e432a007c1f30056005c00085bd0066092c0924001805600cc125800f002600747648ef31f7e3e4c78590c30fb241143bc8001067a3edc7ae86d51f820d7c01b8e7f0276380a073c013032d021e7648ef303723eda036c167032d01667648ef31bb205f47854033801e021c015400f80564dac008816f0026001402c81730092003c84d829f00da00ca007c02b0026001402c813d0ab6065c09d80e7025205cc147800f020a03f202cc02b0492093c00b8059027a09a4009807700ea05bc0ad827b062613042089297137e2704a9789c681cf0a2401240698276432a027c677022100ae009804f04be00ac11c82d2805700740f6801300562fec0b793dd00c2004c17980690299037e00b93d4816712340b3404f8092013a036c57f0369) (ReplayFast.packedGroup 6 0x1de2f28d4900e6065c64e81e705e60574172861707be0ddc0a6406780ce07040cb406781f613cc02284db2b4601d4033807701ca415c3d287ab21fa1e5407b955704d2006c04f8013010210dc24692db00d20f840b986c50d9e158c6a0822f1a8502062fc81a101d501de099934b0b9d019e01184db01f6133c1ac81bd01ca05f202ec2130081011602284e7022203dc28f80dd0255011607393008047082c011805d047e069c37c80450429008e02e808f00450176097805d014a08fc11182b301d20c8410b813d03ed017601181630df1011611184cd0311008e3858023005e008c11f8197002639d411181c11c8608ec33c82452476386a011c02309b603dc0be851f01ba0d4a011c23f0e1612341198013004604bc11181a7059e35749a592db013e029403386c5008a11fc02e406780ce1b14034406b8dce020c371406381e6165c09f404f8e1600860108023005f07cc2f24023834e1b040118223014a0b54017812f13ea26a41908333001a202c87e89e0805f008c11180a500421b6c01782a300120b54022804f05da04f443c93970e1a01740318b75063a521c19984a5101a20bc162406384460a2c14982ef16d601bc03a862880bb0824159404f814a0ba4006806301d20aca022c2230df229bc377828b001a296a017c0210dba0024967801309c242d4010813b005d008e004804505aa08fc2d284d300ba173c08d84811fc6215442b87a9004613943a9806b009e4912011c23f09a6169416a875300d6013c08c80ff0e360ba48b680230bd5013e11f8075009d01ae11f82d51cfa259c039871b05d217aa02ec23f169a1d4c072896710b61c6c27290f102a645b2027c82f02d60d6c3be83da808b008406180090089013601e802a808b0294259804509ca0134874871a809b069c377823f09a605ac35882630b461832022c0a509661bbc11f84d302d60b54022871b14820c8c90788b50f96538c38b867d11e6047c1558290808b1b2c36e82e9008a173c3a9848505d217ac07d823f014a12cc16a80a900e609fc08c860d0f5620a408b835303c60af489e40458bd61d4c21b8edd169a013404e807300260012010c00900ba011403b804f037600847e58ecf1d120bf400980691f56116c3e1882100d604ec703406b9f56110443882190442080455d404f808a0174004804f1f96078417e8223002601a404c8fab0b9e04ec24c404f8012017403b804f00d60214111828501023ebc2718ec3215e08da040c00900ba01dc027806b010a088c0408ec900d2089476986231bd10206004805d008a01dc027806b010a0a141118239014601bc196803b02fe1eec3e187c5211e416c4108851012e0d8421f808102760e8c15780952a963e440668799112606cc10f408186c210fc050915f010207bc74290d11c4d025e0518097014256048af80691cfd028613787e70b9d025e0bf87bb007608e4051814102760e8cac093d700a2016c04a80290305025677c86231bd5021616a8f451e963ce4755803b08b6390c3dd87c10f861e84410823902760e8c77e8df311de3b7c43880f101de06e4aa580d71acd01ae02e804f00ee00240358f451e963ce46bc87b71d5607440878e43027637ca035c04f0012088c0f5806b00d202147d4404f8ac2004c133804e80d7088c09c800903d601a40358d9d010b08fc2e78da306b20722035c1eb04b60a14064806b010a4fcc6e08ddf0332374c09d810f1b650216230840b014a071a035c06b1f9a3eb47688e8b021e04ec704407780120174022823b003a06740f08da3015207ec11e81c880d71edc12d9546808b002402e80450386175c010822f027a0782022c2890bae0bf40e08509008901a69678d5d03820a7a02ec00900ba175c0b5806903c2088c11f406989ba080c004805d0bae05ac022814102760bf414386df089a08d42c9806904560f9c13d84e280d305ac12287111da63ebc10b807724750176004805d00d201ac11681e080d73a247e581410276088c70382871f561144311406980ba01a4134853d03fa029a034c05d1a36002428d81a703c2080c03482ed00c61b7c8e1819b0b2601dc17982e5057e09e41c4406980ba002403481c105f901a602e80091d12346c0d386cd0dbe027c05182fd057e019202ec15b0b8a17240a540498a96084c0ef40479a1637c201ac56104ce005a004c6d50da61b5c0048035017a081a01ac05d006a157c133813f002e097201ac6d30daa011c02e80090092236c36b906304e208b403481eb014a01ac01a82c280d7069c21c810502c204f41764035814201ac6ff80351f8608f44858fc90ade15242ca83c2806b13bc3dd905b006a3f148618f0c806b04047d68daf1e22063c0b5803480d73b3476881011d9d01260d386d50da61b5c3529357009201ac09882b9051e004c012406b8d4a04dc0098061036a0b2c68681dc8013017402381a70d8e1b4c36b800900d64d5c270804302d2025405d406b8da6011c02e800911b606bc10081a70d8e1b5436986d7012a12c401e806b0e9205a405d84ab0ac611f4042828d0632152c08282ca812b080436386d7268e0b62004c5d3034e10dc21d8cad190e539c68d84ef045a1eec5b083a30012416c63f951d1969017602386d50da61b5c0c9809500ba10f421b8b3d040d02569a38c9e80d3079c0f5405d808e04f436b86d30d8e)) (q (ReplayFast.packedGroup 6 0x3d242868f3e807b001c01e850d1e6e116c753403d9e72116c7554039a2c6001e00c803d0e16008400380390a3900f6011800702d600e400582410655001e011816b0072002c385803d04ce055c003403d804605ac01c800b0aae157c38581c1051200840354039804600640b5870b004207cc2f2803d0072165c7b083271f3900f6011870b03e61794016816b0272059c7444039834e042c08b402d80221c2c0178023003205ac111802d02c61764744402d805a06b4019c181018a13048b681d906a6036c046402d8032008c1118f4302d609047de402b8046039409d82c900b900660f984b300321d4a013c02302b209aa00cc735003201140b3802703961792013c019004e070403a804502ce369c08b8353020e067c01e80bf2b01009e0118019008a059c013802b005a072c2f38297022e0d4c3048107018a067a016c02300560a1403981e8805700642d24025804a004c076402782ba0a240138019008a059c09187350056139c0f38355005a0dbc23581a9001d00ae2f18023003201140b381230e6a1c2c0b584d30dde013c2f2828902ba01ac374868d08f61c5c45288af054a41dc46e92110bf9009e312806f003201140b380271fd6069c07e4027803201140b380ab02aa009c3c78795054221647ec81f4804f048c6aa815e803301dc0928045006600fc28681bf0032028cac0838b00b600e40314019804600fc02280770066143400981bf1522006424a812509b613c409b813b01464d54ac0838b00b6009c20b8d1b0bda00ac43a804f027a1acc04d838103e1009e0118495007e011403b80330a1a004c09d9355152206c4092816b049617b42e68359004e138c1838ec2807f008c03b804500662a440d8804309e2049424a84db0a1e019c03f803f02c604f401e80b5005607c436286b9003a0aec041871b1aba13942e7871306b2089a03fc023024a3414683811502d61732033c6c90d9e00f4015841f0a2a178a021c07700662a4400c812501be010c102838103fe07b2021c067004600fc04186ef0bae01dc01980190916125409284db09e203ec021807f0dce11dc355827501ee068c040882d1a02173a040cd2d21fa1cdc301860b012901fe092849509b613c407b8186808704e480e81af0abe171c2e48145071100fe0928039809e178a019c49500ee049402284db02c613c439a80330072057403f86250102010c01f8345024211dc09e801b024e05942af92f1009e0ba4042408180ee00e4312807f02ba00cc24a8125008a136c0b184f10e6a1434109834b0102165c02780858a5217dc931814e810304fc2318539024e059201cc125006604e42eb849500ee011426d84f10e6a00e428682130662071c04280810c1a008c37784d300ee01bc022816304ae09fc8218fad050a03ac3d288a50bd2121438b80fb21c9020603b806f024a01140b185290bce17dc14282572a7d00e60418023024a1cd4019804300720b94133815b0b8e0c7c2c682b70c19010e09c812d038e005a01cc495006600fc01c8076807f11ac0c583448067020c01180450102143424a807709e205ac683803302ba1b2436782ad013a357401f8e010b9d00ce0118045010214340b58d07092a01dc019860b05a6005c09e8039868a11dc16d40338046010c03380fb008a0204286816b1a0e125403b806f09b613c439a8fb901ee04a40d4803306ae00e41e3860c8087008c03380fb008a05ac040850d1f62125403b806f0a9604841ab8043012e182c01c84a5078a0bd420793eb0362013c00e8f5b1d8e0b7c2a487a3219900e601186ef09a605ac1eb8039106220cc39b87a9115a1aac22a8119232e1c5a04bc54b012b1034047c4c1022d0206011849500ee049402284db02c613c439a91c304260a9c04085290536181426986ef1a32346c7e183c704ae0a6413f83fb04fa047421c8128810301dc8e1821300de049404085f704ae24243c7924c8103011403b91c30662084c011816b1f560d3424a81d91e1e05b409d82eb26aa381c6ee80b1015e02b4929860f06861f6203bc04500ee01d49568023092a011403b8075024a136c278850f00263674040835902d636b42e78085a6ae04d40b94081804636741ac85ed02764d5a03bc023010201142868083002605ac1098493024a136c2788077010a0574172860900e631e46d680f702c902160768da300123042041c1250bc502060928081010618a40ae92550bcd020e09286190e6a011403381630bee053c002926301ee0d4c039817701c2179c2e6838105d24572040c023024a124c033816b09a60204041800500e618240ae8355004a0d5c23c8227239e180a041c4930a9618a419d815d025a368403985ea80cf019c02240818046134c12b827305ee0ada033c16309c900e601188b5117220bc44683d7043e0d5c01c4045808a442c0d380b90419011603380450c1a008c37784d3078e0a9441682c4808b011439a85290c3217dc12b80b1029e2424931878f06ee26dc8e785e680ef008c37784d302d60a241e382b7054a163441688a507ae1c5c1ab868d1b4603b2033c4e5004613cc022873501f6019c02e854b0bca065c144807700de0a9c040816b0dde3a2404180210e6a179403186e901561ae463084128107008c269816b0912030427d885505aa1f2c459806a8103008c2f285f107d2132c27d86b92079) (q (ReplayFast.packedGroup 6 0x38ea00cc0070002124c26d850f0026144c02b8d791e723aac04985551b8e04ec0299069003201ec9cb80091e3d006601d862d06bd001e000823b000e029400c800109264d3c01180571e6900660068000800f08ec00e81710002124c26d800b014a001c36d8355004a0734286846b014649a409381a906e9001e005800104760064052801d00ae001c28681511e6e1b3c9cb819100ce012c6f840078002015c00580311a6a013c01c803d00d601b414180068033029400e81710926136c2788185020605740ea8355004a049c286846b24d204a41ba400f814a0006017800100aa006400581ad0476003c1858e7f00c604ec0048280801f06b4007816f04a20b2a007c1ad00b20934007405982de0b2c043825300b1000602a856104ce000202ac00b035a006411d8ec91f4a091c22d87c1100a015200cc01900160b4200cc0190016015c0d68f430bca08e40ba40198016015c0d68cd71e8633542f2809f00fe0ac404580e305a61b6c00c407f846205d200cc0f90031000e0018018800f001c0fc4023800e498a006c019001a008a03ec007059901e6884801880ef196c00c4071a0f20062036c295003101ae149801880d3001c84c4067800e1a62032d2790045018e281801880c30d64011405f8996008a02ec00711a1016e16e801880af088c00c4055800e0c12028c00717e1013e0038af68093001c5f94047800e28d2022c00718a9010e0038c58807f001c560403d800e2c1201cc007138d00de0038a2a806b001c4d84033800e27ca016c007146100ae0038a468053001c54e4021800e29e200fc0071551002e0058213003e008401780190446059c7214021813e028c00f801b0a6e534200fc0230032001c0058213003e00cc11d813d0146088c2798167005200840f48a3115fe0a240f381d701d21ad462e40298016084c00f806f03cd007e019801e804f001c5e2401f804e04f40038019004e08ec04f80a3003e002c17182a70b1a084c2a584f300562a944ce8aff005205e4966807108fa01940e98a3129521b6c001402b80460064005858d0446084c90d854b03d2132c2808859111a097c1e684c3098212ec2578027045a059c05d814705ca0bcc00582e3066e152c279807108fa0ddc93d81ab00d2457a013c0070016084c013802102ba07e2013c58d00520574013402980460064003800b0446084c305821111122244abd90771ac218e462e40278036027c051801f00160b8c2a584f302f24b34038847d03a6099200fc0190046001c0058223042602ac067921b0f1e2a9481b94a705e60b945fb80f70349002e0038027001629b400f8027818a028c0d383ce804300640038023044607a4552401fa33a01b200ac13d1521002e00a800b04760064003822306563cf4118862b1df50056934800b832e04ec00a800b03ca023c1b1840f00c2015c232856520a1005600380190016065c111814906563a9c00a82390032158411184f300f21384059813b026e0a040b987271e85002e00380190446002c1958f3701963a9a00acf3d027637c404884ee801700541208023003e135418a8487001602b4124822d056a036410e401f832e007c7608dd11f4602b40118249027608b46fe8d531e09007e003830510061ffc822905b08b6009a00ac019003e135418a83f1063a0054855824f064a06dc02a934502fd005600c819707e20c7418a84d50156088c037802101a2140c17d878f0f2640dc3d480150756073c011803b0292116c3e087a10ffa0b8407d947302ce047c024835901de415a00ac2050029007e0038019060a200c3ff904520b6009c22d8f8d0642007c19380211eb1007e22d8d9b02f606c4127801e804f18c4116885d1d3d00861009590803f001c07b81f302120d4c01b8b04800f007c010826903b208ec0168007006a009c014802a806b008c00f802104d200b4003823b03b205ac70c8e2d0053116c84f8028800f008c0b580071f463eac2868e70805b008c0b58357002e0f6c305882f111609aa015c023000e05ac767850d1d8d00a6011801f004209a48619253031a09aa013c023000e05ac787850d1e1100860118019000e05ac1119242803f006438581bb033a07b409f8541035e056c010801f000e088c79b8ea71e7605447a084db014600ec33280292b461f0cac0813b1042011c1b040218e1600d200fc0190056007c111802700261c2c0ec819d037600e401f83730079007e00384930426009c009870b03b206740dd801f02b606bc01680ed08ee0084373402d80321c2c00384db037606740be81d9013e088c01680432672035406e80c705ce38dc7148e0f011236d2021c00709b61c2c0dd8239021a4ce407e402b837e00640118027000e004c0218045044605ac015802302d645cc00384db00261c2c0be81bb0a1a23ba022c9ed004600640228007044607cc5e0800d22122db2022c02d14cd010e04f800709b613c4385848d269603d40d3807d02e5009e011801900261c2c09c8007005a182c13385c30abe155c6ae80450086013c111826b1122086c24a8027145e2a8c2d085bf05aa40745fa402780460064111826b1122086c44587cb111234b4016925d053a009c190832708be43d44d7404f8c7206fa022c007042607cc082404380460064305816b06b2088c135888b105e0f6a014c05100be00a476d403f800e) (ReplayFast.packedGroup 4 0x24a00cc00380010006001409d8132800b000c0008075000e0024006813d152200142868d9d00c2002a006c0090006015c0038001001601848a240098006001c09d934a8007000403a800709b6568c009800d001610dc24692db259e0024007813d1522000c01f400f800e136cad1805709e200042e086c50099003600384db2b46004c02b800100c2019400a8e368017015c0038001014a010c038800d0091001e0038001004e015c1144007805a017c00081c1032e015c0b3805d031100060088001014a001c00f80070002002c014801900da003401040078032000402b800b001e001c0228079001a0142003c019001e0004003806f00ae01ac0588277001a01f2003c017027a004400c801b000e000402b805b000601cc00480050026143406987930f52044c6ce80671b61001e00b8011027a0064003801b8002002c027802b00d6029401e40198002002c01a803700d602940234007802e090400080410026001c02b807300ee016c6a18d2f1a7a034c00487931a8e1ea440f8112802300440004017800e07b40008493002e00940ad80b6802f001c0f6800b051a07cc082801700320a3c00d800100ae136c27880fd04da076408580a705ca157c9cb83550a1a383c71b8d3500d2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32379 : (runProg 6 (evenMask 217) (s32379,get4 s32379 0) p32379).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H4_R1_H3_R1_H1_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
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
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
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
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1553 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1555 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1565 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1667 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1773 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1881 := (m.upC 35 1 [39, 43, 3] (by decide))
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
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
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
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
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
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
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
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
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
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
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
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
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
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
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
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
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
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4193 := (m.poolC true [14, 21] [16] 0 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4321 := (m.poolC true [21, 26] [16] 0 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4365 := (m.poolC true [21, 62] [16] 0 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4421 := (m.poolC true [25, 26] [16] 0 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4425 := (m.poolC true [25, 28] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 28] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4453 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4465 := (m.poolC true [25, 62] [16] 0 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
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
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5989 := (m.poolC false [3, 27] [40] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6025 := (m.poolC false [3, 63] [40] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [40] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [18, 63] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [30, 51] [40] 1 0 (by decide))
  have Z6614 := (m.poolC false [30, 53] [40] 1 0 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6632 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 51] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 57] [40] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6697 := (m.poolC false [53, 63] [40] 0 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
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
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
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
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [30, 53, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h22 h26 h29 h40 h64 h70 h76 h78 h87 h90 h95 h124
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := negOk (f:=f) (i:=29) (fun eq => h29 ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u72 := (R u8 Z353 8)
  have u14 := (R u78 Z671 78)
  have u23 := (R u87 Z1148 87)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s32379 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3599,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1032,(R Z5000 u76 76),Z1032,Z1032⟩,⟨(R Z2021 u40 40),(R Z5712 u29 29),(R Z2021 u40 40),(R Z2021 u40 40)⟩,⟨Z2782,(R Z7279 u40 40),Z2782,Z2782⟩⟩,⟨⟨(R (R Z188 u72 72) u76 76),Z3818,(R (R Z188 u72 72) u76 76),(R (R Z188 u72 72) u76 76)⟩,⟨Z1240,(R Z5260 u29 29),Z1240,Z1240⟩,⟨(R u43 Z2243 43),(R Z6168 u64 64),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u113 Z2921 113),(R Z7388 u16 16),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u43 Z531 43),Z4312,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R (R (R (R Z1540 u14 14) u22 22) u26 26) u29 29),Z5411,(R (R (R (R Z1540 u14 14) u22 22) u26 26) u29 29),(R (R (R (R Z1540 u14 14) u22 22) u26 26) u29 29)⟩,⟨(R (R (R Z2459 u16 16) u40 40) u64 64),(R Z6632 u40 40),(R (R (R Z2459 u16 16) u40 40) u64 64),(R (R (R Z2459 u16 16) u40 40) u64 64)⟩,⟨(R u109 Z3145 109),Z7601,(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨(R Z907 u26 26),Z4582,(R Z907 u26 26),(R Z907 u26 26)⟩,⟨(R u43 Z1792 43),(R (R (R Z5603 u26 26) u29 29) u90 90),(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u113 Z2612 113),(R Z6842 u40 40),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3327,(R Z7790 u64 64),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3639,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u87 Z1072 87),(R Z5024 u76 76),(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z2083,(R Z5737 u29 29),Z2083,Z2083⟩,⟨Z2816,(R Z7311 u16 16),Z2816,Z2816⟩⟩,⟨⟨(R u78 (R u70 Z282 70) 78),Z3866,(R u78 (R u70 Z282 70) 78),(R u78 (R u70 Z282 70) 78)⟩,⟨Z1306,Z5301,Z1306,Z1306⟩,⟨(R u45 Z2308 45),Z6296,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R u124 Z2983 124),(R Z7422 u64 64),(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨(R u45 Z633 45),(R Z4364 u22 22),(R u45 Z633 45),(R u45 Z633 45)⟩,⟨Z1582,(R Z5446 u22 22),Z1582,Z1582⟩,⟨(R u49 Z2505 49),(R Z6712 u64 64),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3185,Z7653,Z3185,Z3185⟩⟩,⟨⟨(R u87 Z967 87),Z4716,(R u87 Z967 87),(R u87 Z967 87)⟩,⟨Z1870,(R (R Z5623 u26 26) u90 90),Z1870,Z1870⟩,⟨(R u124 Z2663 124),(R Z6870 u40 40),(R u124 Z2663 124),(R u124 Z2663 124)⟩,⟨Z3417,(R (R Z7817 u64 64) u95 95),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3708,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u70 Z1137 70),Z5200,(R u70 Z1137 70),(R u70 Z1137 70)⟩,⟨Z2175,Z5788,Z2175,Z2175⟩,⟨Z2844,(R Z7341 u16 16),Z2844,Z2844⟩⟩,⟨⟨Z344,(R (R Z4064 u22 22) u76 76),Z344,Z344⟩,⟨Z1394,(R (R Z5350 u26 26) u90 90),Z1394,Z1394⟩,⟨(R u109 Z2325 109),(R Z6418 u95 95),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u107 Z3044 107),(R Z7468 u40 40),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R u78 (R u70 Z712 70) 78),(R (R Z4450 u26 26) u90 90),(R u78 (R u70 Z712 70) 78),(R u78 (R u70 Z712 70) 78)⟩,⟨Z1671,(R Z5479 u22 22),Z1671,Z1671⟩,⟨Z2522,(R Z6774 u16 16),Z2522,Z2522⟩,⟨Z3238,(R Z7676 u40 40),Z3238,Z3238⟩⟩,⟨⟨Z997,(R Z4945 u76 76),Z997,Z997⟩,⟨Z1888,(R (R Z5642 u26 26) u90 90),Z1888,Z1888⟩,⟨(R u49 Z2700 49),(R Z7081 u64 64),(R u49 Z2700 49),(R u49 Z2700 49)⟩,⟨Z3493,(R (R Z7842 u40 40) u64 64),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3765,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u87 Z1197 87),(R (R Z5238 u26 26) u90 90),(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨(R u43 Z2225 43),Z5976,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z2879,(R Z7368 u16 16),Z2879,Z2879⟩⟩,⟨⟨(R u65 Z449 65),(R Z4212 u29 29),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R (R Z1437 u26 26) u60 60),Z5378,(R (R Z1437 u26 26) u60 60),(R (R Z1437 u26 26) u60 60)⟩,⟨(R u109 (R u78 Z2362 78) 109),(R Z6490 u64 64),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨(R u124 Z3099 124),(R Z7525 u40 40),(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩,⟨⟨(R u78 Z806 78),Z4512,(R u78 Z806 78),(R u78 Z806 78)⟩,⟨Z1755,(R Z5508 u22 22),Z1755,Z1755⟩,⟨(R u113 Z2554 113),(R Z6800 u40 40),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨(R u124 Z3302 124),(R Z7765 u64 64),(R u124 Z3302 124),(R u124 Z3302 124)⟩⟩,⟨⟨Z1016,(R (R (R Z4979 u26 26) u76 76) u90 90),Z1016,Z1016⟩,⟨Z1972,Z5665,Z1972,Z1972⟩,⟨Z2748,(R Z7176 u16 16),Z2748,Z2748⟩,Z3545⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3613,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1036,(R (R Z5005 u29 29) u76 76),Z1036,Z1036⟩,⟨Z2028,(R Z5719 u29 29),Z2028,Z2028⟩,⟨Z2786,(R Z7291 u64 64),Z2786,Z2786⟩⟩,⟨⟨(R (R Z193 u72 72) u76 76),Z3826,(R (R Z193 u72 72) u76 76),(R (R Z193 u72 72) u76 76)⟩,⟨Z1254,(R Z5266 u29 29),Z1254,Z1254⟩,⟨(R u43 Z2249 43),(R Z6234 u16 16),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u113 Z2937 113),(R (R Z7394 u16 16) u64 64),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u107 Z557 107),(R Z4321 u22 22),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1547,(R (R (R (R Z5432 u22 22) u26 26) u29 29) u90 90),Z1547,Z1547⟩,⟨Z2479,(R Z6666 u40 40),Z2479,Z2479⟩,⟨Z3153,(R Z7619 u40 40),Z3153,Z3153⟩⟩,⟨⟨Z928,Z4600,Z928,Z928⟩,⟨(R u107 Z1827 107),(R (R Z5608 u26 26) u90 90),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2617 113),Z6846,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3357,(R Z7795 u64 64),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3656,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1093,(R Z5036 u76 76),Z1093,Z1093⟩,⟨Z2092,(R Z5745 u29 29),Z2092,Z2092⟩,⟨(R u87 Z2820 87),(R Z7320 u16 16),(R u87 Z2820 87),(R u87 Z2820 87)⟩⟩,⟨⟨(R (R u70 Z296 70) u72 72),Z3875,(R (R u70 Z296 70) u72 72),(R (R u70 Z296 70) u72 72)⟩,⟨Z1365,Z5312,Z1365,Z1365⟩,⟨(R u45 Z2312 45),Z6314,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R Z2997 u90 90),Z7429,(R Z2997 u90 90),(R Z2997 u90 90)⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R (R Z4421 u26 26) u90 90),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1627,(R Z5450 u22 22),Z1627,Z1627⟩,⟨(R u113 Z2509 113),(R Z6748 u16 16),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3205,Z7658,Z3205,Z3205⟩⟩,⟨⟨(R u87 Z979 87),(R (R (R Z4924 u26 26) u76 76) u90 90),(R u87 Z979 87),(R u87 Z979 87)⟩,⟨Z1876,(R (R Z5627 u26 26) u90 90),Z1876,Z1876⟩,⟨(R u124 Z2669 124),Z6875,(R u124 Z2669 124),(R u124 Z2669 124)⟩,⟨Z3434,(R Z7826 u64 64),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3722,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R u87 Z1175 87),Z5207,(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z2201,Z5809,Z2201,Z2201⟩,⟨(R (R Z2864 u40 40) u64 64),(R Z7355 u16 16),(R (R Z2864 u40 40) u64 64),(R (R Z2864 u40 40) u64 64)⟩⟩,⟨⟨(R u8 Z359 8),(R (R Z4078 u29 29) u76 76),(R u8 Z359 8),(R u8 Z359 8)⟩,⟨(R Z1407 u95 95),Z5358,(R Z1407 u95 95),(R Z1407 u95 95)⟩,⟨(R u45 Z2330 45),Z6434,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u124 Z3083 124),(R (R Z7478 u40 40) u64 64),(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨Z724,(R (R Z4455 u26 26) u90 90),Z724,Z724⟩,⟨(R Z1676 u95 95),(R Z5484 u22 22),(R Z1676 u95 95),(R Z1676 u95 95)⟩,⟨(R u49 Z2526 49),(R (R Z6778 u16 16) u64 64),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨(R Z3260 u95 95),(R Z7686 u64 64),(R Z3260 u95 95),(R Z3260 u95 95)⟩⟩,⟨⟨Z1001,(R Z4951 u76 76),Z1001,Z1001⟩,⟨(R u45 Z1899 45),(R (R Z5648 u26 26) u90 90),(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨(R u113 Z2714 113),(R Z7139 u40 40),(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3500,(R Z7850 u64 64),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3773,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1201,(R (R Z5242 u26 26) u90 90),Z1201,Z1201⟩,⟨(R u107 Z2230 107),Z5989,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z2883,(R (R Z7372 u16 16) u95 95),Z2883,Z2883⟩⟩,⟨⟨Z474,Z4232,Z474,Z474⟩,⟨(R u124 Z1448 124),Z5385,(R u124 Z1448 124),(R u124 Z1448 124)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z6580 u40 40),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨(R u124 Z3103 124),Z7534,(R u124 Z3103 124),(R u124 Z3103 124)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4532 u29 29),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1770,(R (R Z5590 u26 26) u90 90),Z1770,Z1770⟩,⟨(R u113 Z2558 113),(R Z6805 u64 64),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨(R u124 Z3307 124),(R (R Z7775 u64 64) u95 95),(R u124 Z3307 124),(R u124 Z3307 124)⟩⟩,⟨⟨Z1020,(R (R (R Z4983 u26 26) u76 76) u90 90),Z1020,Z1020⟩,⟨(R u70 Z1979 70),Z5678,(R u70 Z1979 70),(R u70 Z1979 70)⟩,⟨(R Z2759 u22 22),(R Z7201 u64 64),(R Z2759 u22 22),(R Z2759 u22 22)⟩,Z3555⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3617,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1041,(R (R Z5010 u29 29) u76 76),Z1041,Z1041⟩,⟨Z2046,(R Z5724 u29 29),Z2046,Z2046⟩,⟨Z2795,(R Z7297 u16 16),Z2795,Z2795⟩⟩,⟨⟨(R u1 Z213 1),Z3831,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R (R Z1279 u26 26) u29 29),Z5273,(R (R Z1279 u26 26) u29 29),(R (R Z1279 u26 26) u29 29)⟩,⟨(R u124 (R u107 Z2271 107) 124),(R Z6248 u16 16),(R u124 (R u107 Z2271 107) 124),(R u124 (R u107 Z2271 107) 124)⟩,⟨Z2963,Z7401,Z2963,Z2963⟩⟩,⟨⟨Z579,(R Z4336 u22 22),Z579,Z579⟩,⟨Z1554,(R (R (R Z5436 u22 22) u26 26) u90 90),Z1554,Z1554⟩,⟨Z2483,Z6678,Z2483,Z2483⟩,⟨Z3176,(R Z7631 u64 64),Z3176,Z3176⟩⟩,⟨⟨(R Z933 u90 90),Z4636,(R Z933 u90 90),(R Z933 u90 90)⟩,⟨(R Z1858 u40 40),(R (R Z5612 u26 26) u90 90),(R Z1858 u40 40),(R Z1858 u40 40)⟩,⟨(R Z2650 u60 60),Z6852,(R Z2650 u60 60),(R Z2650 u60 60)⟩,⟨Z3393,(R (R Z7805 u40 40) u95 95),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3674,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u70 Z1127 70),(R Z5049 u76 76),(R u70 Z1127 70),(R u70 Z1127 70)⟩,⟨(R Z2100 u72 72),Z5764,(R Z2100 u72 72),(R Z2100 u72 72)⟩,⟨(R u87 Z2828 87),(R Z7333 u16 16),(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨(R u8 Z309 8),Z3880,(R u8 Z309 8),(R u8 Z309 8)⟩,⟨Z1382,(R (R (R Z5341 u26 26) u29 29) u90 90),Z1382,Z1382⟩,⟨(R u109 Z2316 109),Z6366,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u43 Z3018 43),Z7448,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R u109 Z663 109),(R (R (R Z4426 u26 26) u29 29) u90 90),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R (R Z1649 u16 16) u64 64),(R (R Z5457 u22 22) u29 29),(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,⟨(R u113 Z2513 113),(R Z6765 u16 16),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3209,(R Z7663 u95 95),Z3209,Z3209⟩⟩,⟨⟨Z989,(R Z4935 u76 76),Z989,Z989⟩,⟨Z1880,(R (R Z5632 u26 26) u90 90),Z1880,Z1880⟩,⟨Z2673,(R Z6883 u64 64),Z2673,Z2673⟩,⟨Z3460,(R Z7833 u40 40),Z3460,Z3460⟩⟩⟩,⟨⟨⟨Z88,Z3756,Z88,Z88⟩,⟨(R u87 Z1181 87),(R Z5213 u22 22),(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z2206,Z5845,Z2206,Z2206⟩,⟨Z2869,(R Z7360 u16 16),Z2869,Z2869⟩⟩,⟨⟨(R (R (R u8 Z378 8) u16 16) u40 40),(R Z4114 u76 76),(R (R (R u8 Z378 8) u16 16) u40 40),(R (R (R u8 Z378 8) u16 16) u40 40)⟩,⟨(R Z1411 u95 95),(R Z5365 u29 29),(R Z1411 u95 95),(R Z1411 u95 95)⟩,⟨(R u45 Z2335 45),Z6458,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u124 Z3090 124),(R Z7487 u64 64),(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩,⟨⟨(R Z749 u16 16),(R (R Z4467 u26 26) u90 90),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5494 u22 22),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2530 49),Z6784,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨(R u124 Z3291 124),Z7737,(R u124 Z3291 124),(R u124 Z3291 124)⟩⟩,⟨⟨Z1005,(R (R Z4957 u22 22) u76 76),Z1005,Z1005⟩,⟨Z1939,(R Z5654 u29 29),Z1939,Z1939⟩,⟨(R u113 Z2725 113),(R Z7152 u40 40),(R u113 Z2725 113),(R u113 Z2725 113)⟩,Z3506⟩⟩,⟨⟨⟨(R u8 Z152 8),Z3795,(R u8 Z152 8),(R u8 Z152 8)⟩,⟨(R u8 Z1221 8),(R Z5247 u29 29),(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨(R u107 Z2235 107),(R Z6006 u40 40),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z2888,(R Z7379 u16 16),Z2888,Z2888⟩⟩,⟨⟨(R (R Z485 u14 14) u26 26),Z4252,(R (R Z485 u14 14) u26 26),(R (R Z485 u14 14) u26 26)⟩,⟨Z1510,Z5392,Z1510,Z1510⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z6597 u64 64),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨(R u45 Z3111 45),(R Z7552 u40 40),(R u45 Z3111 45),(R u45 Z3111 45)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4548 u29 29),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1774,(R (R Z5594 u26 26) u90 90),Z1774,Z1774⟩,⟨(R u49 Z2579 49),Z6819,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3317,Z7779,Z3317,Z3317⟩⟩,⟨⟨Z1024,(R (R (R Z4987 u26 26) u76 76) u90 90),Z1024,Z1024⟩,⟨Z1986,Z5691,Z1986,Z1986⟩,⟨Z2772,(R Z7232 u40 40),Z2772,Z2772⟩,Z3575⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3632,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z1065 u22 22) u23 23),(R Z5019 u76 76),(R (R Z1065 u22 22) u23 23),(R (R Z1065 u22 22) u23 23)⟩,⟨Z2077,(R Z5731 u29 29),Z2077,Z2077⟩,⟨(R Z2810 u23 23),(R Z7303 u16 16),(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨(R u70 (R u65 Z227 65) 70),Z3845,(R u70 (R u65 Z227 65) 70),(R u70 (R u65 Z227 65) 70)⟩,⟨(R Z1301 u90 90),Z5291,(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨(R u45 Z2299 45),(R (R Z6272 u16 16) u40 40),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R (R Z2972 u26 26) u60 60),Z7408,(R (R Z2972 u26 26) u60 60),(R (R Z2972 u26 26) u60 60)⟩⟩,⟨⟨(R Z590 u16 16),(R Z4350 u22 22),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u78 Z1561 78),(R (R (R Z5441 u22 22) u26 26) u90 90),(R u78 Z1561 78),(R u78 Z1561 78)⟩,⟨(R u49 Z2492 49),(R Z6697 u64 64),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨(R Z3180 u64 64),Z7643,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R Z958 u23 23),Z4688,(R Z958 u23 23),(R Z958 u23 23)⟩,⟨Z1864,(R (R Z5617 u26 26) u90 90),Z1864,Z1864⟩,⟨(R Z2654 u60 60),(R (R Z6862 u64 64) u95 95),(R Z2654 u60 60),(R Z2654 u60 60)⟩,⟨Z3399,(R (R Z7811 u64 64) u95 95),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3682,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u70 Z1131 70),Z5196,(R u70 Z1131 70),(R u70 Z1131 70)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z5775,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u87 Z2833 87),(R (R Z7337 u16 16) u40 40),(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨(R u87 Z340 87),Z3884,(R u87 Z340 87),(R u87 Z340 87)⟩,⟨Z1386,(R (R Z5345 u26 26) u90 90),Z1386,Z1386⟩,⟨(R u109 Z2321 109),Z6406,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u124 (R u107 Z3035 107) 124),Z7457,(R u124 (R u107 Z3035 107) 124),(R u124 (R u107 Z3035 107) 124)⟩⟩,⟨⟨(R u78 (R u70 Z702 70) 78),(R (R Z4436 u26 26) u90 90),(R u78 (R u70 Z702 70) 78),(R u78 (R u70 Z702 70) 78)⟩,⟨Z1667,(R Z5473 u22 22),Z1667,Z1667⟩,⟨(R u113 Z2517 113),(R Z6770 u16 16),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨(R Z3234 u64 64),(R Z7672 u64 64),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z993,(R (R Z4941 u29 29) u76 76),Z993,Z993⟩,⟨Z1884,(R (R Z5637 u26 26) u90 90),Z1884,Z1884⟩,⟨(R u49 Z2682 49),(R (R Z7062 u16 16) u40 40),(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3467,(R Z7837 u40 40),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3761,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u87 Z1190 87),(R Z5221 u22 22),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨(R u43 Z2221 43),Z5862,(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨Z2874,(R (R Z7364 u16 16) u40 40),Z2874,Z2874⟩⟩,⟨⟨(R u1 Z414 1),Z4192,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1419,Z5374,Z1419,Z1419⟩,⟨(R u109 Z2358 109),Z6474,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R u124 Z3095 124),Z7503,(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩,⟨⟨(R Z773 u95 95),Z4484,(R Z773 u95 95),(R Z773 u95 95)⟩,⟨Z1742,(R Z5501 u22 22),Z1742,Z1742⟩,⟨(R u113 Z2550 113),Z6790,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨(R u124 Z3296 124),(R Z7748 u40 40),(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩,⟨⟨Z1009,(R (R Z4961 u22 22) u76 76),Z1009,Z1009⟩,⟨(R (R Z1965 u6 6) u40 40),(R Z5658 u29 29),(R (R Z1965 u6 6) u40 40),(R (R Z1965 u6 6) u40 40)⟩,⟨Z2736,(R (R Z7162 u40 40) u64 64),Z2736,Z2736⟩,Z3521⟩⟩,⟨⟨⟨Z161,Z3813,Z161,Z161⟩,⟨(R u87 Z1231 87),Z5256,(R u87 Z1231 87),(R u87 Z1231 87)⟩,⟨(R u107 Z2239 107),(R Z6026 u64 64),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z2892,(R (R Z7384 u16 16) u40 40),Z2892,Z2892⟩⟩,⟨⟨Z512,Z4274,Z512,Z512⟩,⟨(R Z1516 u95 95),Z5403,(R Z1516 u95 95),(R Z1516 u95 95)⟩,⟨Z2435,(R Z6610 u95 95),Z2435,Z2435⟩,⟨(R u109 Z3137 109),(R Z7566 u64 64),(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨Z883,Z4560,Z883,Z883⟩,⟨Z1781,(R (R (R Z5599 u26 26) u29 29) u90 90),Z1781,Z1781⟩,⟨(R u49 Z2591 49),(R Z6828 u64 64),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3322,(R Z7784 u40 40),Z3322,Z3322⟩⟩,⟨⟨Z1028,(R Z4993 u76 76),Z1028,Z1028⟩,⟨Z1996,Z5707,Z1996,Z1996⟩,⟨Z2778,(R Z7264 u64 64),Z2778,Z2778⟩,Z3582⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3601,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1033,(R (R Z5002 u29 29) u76 76),Z1033,Z1033⟩,⟨Z2022,(R Z5713 u29 29),Z2022,Z2022⟩,⟨Z2783,(R (R Z7282 u40 40) u64 64),Z2783,Z2783⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),Z3820,(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨Z1242,(R Z5261 u29 29),Z1242,Z1242⟩,⟨(R u43 Z2244 43),Z6182,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u113 Z2924 113),(R Z7389 u16 16),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u107 Z551 107),(R (R (R Z4317 u22 22) u26 26) u90 90),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R (R (R Z1541 u22 22) u26 26) u29 29),Z5414,(R (R (R Z1541 u22 22) u26 26) u29 29),(R (R (R Z1541 u22 22) u26 26) u29 29)⟩,⟨(R (R (R Z2460 u16 16) u40 40) u64 64),(R Z6650 u64 64),(R (R (R Z2460 u16 16) u40 40) u64 64),(R (R (R Z2460 u16 16) u40 40) u64 64)⟩,⟨(R u109 Z3147 109),(R Z7604 u64 64),(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩,⟨⟨(R (R Z908 u22 22) u26 26),Z4584,(R (R Z908 u22 22) u26 26),(R (R Z908 u22 22) u26 26)⟩,⟨(R u107 Z1815 107),(R (R (R Z5604 u26 26) u29 29) u90 90),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2613 113),Z6843,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3328,Z7791,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3641,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1077,(R Z5027 u76 76),Z1077,Z1077⟩,⟨Z2086,(R Z5738 u29 29),Z2086,Z2086⟩,⟨(R u87 Z2817 87),(R (R Z7314 u16 16) u40 40),(R u87 Z2817 87),(R u87 Z2817 87)⟩⟩,⟨⟨(R u78 (R u70 Z290 70) 78),Z3868,(R u78 (R u70 Z290 70) 78),(R u78 (R u70 Z290 70) 78)⟩,⟨Z1360,Z5302,Z1360,Z1360⟩,⟨(R u45 Z2309 45),Z6298,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u124 Z2984 124),Z7424,(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R Z4365 u22 22),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1591,(R Z5447 u22 22),Z1591,Z1591⟩,⟨(R u113 Z2506 113),Z6738,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3186,(R Z7654 u40 40),Z3186,Z3186⟩⟩,⟨⟨(R u87 Z968 87),Z4732,(R u87 Z968 87),(R u87 Z968 87)⟩,⟨Z1873,(R (R Z5624 u26 26) u90 90),Z1873,Z1873⟩,⟨(R u124 Z2665 124),(R Z6871 u40 40),(R u124 Z2665 124),(R u124 Z2665 124)⟩,⟨Z3418,(R Z7819 u40 40),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3712,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u70 Z1138 70),Z5203,(R u70 Z1138 70),(R u70 Z1138 70)⟩,⟨Z2176,Z5794,Z2176,Z2176⟩,⟨Z2847,(R (R Z7342 u16 16) u64 64),Z2847,Z2847⟩⟩,⟨⟨(R u87 Z345 87),(R (R (R Z4070 u26 26) u76 76) u90 90),(R u87 Z345 87),(R u87 Z345 87)⟩,⟨Z1395,(R (R Z5351 u26 26) u90 90),Z1395,Z1395⟩,⟨(R u109 Z2326 109),Z6422,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u107 Z3045 107),(R Z7473 u64 64),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R u78 (R u70 Z714 70) 78),(R (R Z4452 u26 26) u90 90),(R u78 (R u70 Z714 70) 78),(R u78 (R u70 Z714 70) 78)⟩,⟨(R Z1672 u95 95),(R Z5480 u22 22),(R Z1672 u95 95),(R Z1672 u95 95)⟩,⟨(R u49 Z2523 49),(R Z6775 u16 16),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3239,(R (R Z7677 u40 40) u64 64),Z3239,Z3239⟩⟩,⟨⟨Z998,(R Z4946 u76 76),Z998,Z998⟩,⟨Z1889,(R (R Z5643 u26 26) u90 90),Z1889,Z1889⟩,⟨(R u113 Z2708 113),(R Z7106 u64 64),(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3495,(R Z7845 u64 64),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3767,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R (R u87 Z1198 87) u95 95),(R (R Z5239 u26 26) u90 90),(R (R u87 Z1198 87) u95 95),(R (R u87 Z1198 87) u95 95)⟩,⟨(R u107 Z2226 107),Z5978,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z2880,(R (R Z7369 u16 16) u64 64),Z2880,Z2880⟩⟩,⟨⟨Z455,Z4216,Z455,Z455⟩,⟨(R (R Z1439 u26 26) u60 60),Z5380,(R (R Z1439 u26 26) u60 60),(R (R Z1439 u26 26) u60 60)⟩,⟨(R u109 Z2363 109),(R Z6492 u64 64),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R u124 Z3100 124),Z7526,(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩,⟨⟨(R u78 Z807 78),(R Z4516 u29 29),(R u78 Z807 78),(R u78 Z807 78)⟩,⟨Z1756,(R (R (R Z5587 u26 26) u29 29) u90 90),Z1756,Z1756⟩,⟨(R u113 Z2555 113),Z6801,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨(R u124 Z3303 124),(R Z7767 u64 64),(R u124 Z3303 124),(R u124 Z3303 124)⟩⟩,⟨⟨Z1017,(R (R (R (R Z4980 u26 26) u29 29) u76 76) u90 90),Z1017,Z1017⟩,⟨(R u70 Z1973 70),Z5666,(R u70 Z1973 70),(R u70 Z1973 70)⟩,⟨Z2751,(R Z7179 u16 16),Z2751,Z2751⟩,Z3546⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3614,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1037,(R (R Z5006 u29 29) u76 76),Z1037,Z1037⟩,⟨Z2032,(R Z5720 u29 29),Z2032,Z2032⟩,⟨Z2787,(R Z7293 u16 16),Z2787,Z2787⟩⟩,⟨⟨Z194,Z3827,Z194,Z194⟩,⟨(R (R Z1275 u26 26) u29 29),(R Z5267 u29 29),(R (R Z1275 u26 26) u29 29),(R (R Z1275 u26 26) u29 29)⟩,⟨(R u43 Z2251 43),(R Z6238 u16 16),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z2942,(R (R Z7396 u16 16) u64 64),Z2942,Z2942⟩⟩,⟨⟨(R u107 Z558 107),(R Z4324 u22 22),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R u78 Z1548 78),(R (R (R Z5433 u22 22) u26 26) u90 90),(R u78 Z1548 78),(R u78 Z1548 78)⟩,⟨Z2480,(R (R Z6670 u40 40) u64 64),Z2480,Z2480⟩,⟨Z3158,(R (R Z7622 u40 40) u64 64),Z3158,Z3158⟩⟩,⟨⟨(R Z930 u90 90),Z4604,(R Z930 u90 90),(R Z930 u90 90)⟩,⟨(R u107 Z1828 107),(R (R Z5609 u26 26) u90 90),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2626,(R Z6847 u64 64),Z2626,Z2626⟩,⟨Z3382,(R Z7796 u64 64),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3658,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1122,(R Z5040 u76 76),Z1122,Z1122⟩,⟨(R Z2097 u72 72),(R Z5746 u29 29),(R Z2097 u72 72),(R Z2097 u72 72)⟩,⟨Z2821,(R Z7323 u16 16),Z2821,Z2821⟩⟩,⟨⟨Z300,Z3876,Z300,Z300⟩,⟨Z1371,(R (R (R Z5314 u22 22) u26 26) u90 90),Z1371,Z1371⟩,⟨(R u109 Z2313 109),Z6332,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z2999,(R Z7433 u64 64),Z2999,Z2999⟩⟩,⟨⟨(R u109 Z657 109),(R (R Z4423 u26 26) u90 90),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1630,(R Z5452 u22 22),Z1630,Z1630⟩,⟨(R u113 Z2510 113),Z6754,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3206,(R Z7659 u64 64),Z3206,Z3206⟩⟩,⟨⟨(R u87 Z980 87),(R (R Z4926 u29 29) u76 76),(R u87 Z980 87),(R u87 Z980 87)⟩,⟨Z1877,(R (R Z5628 u26 26) u90 90),Z1877,Z1877⟩,⟨Z2670,(R Z6877 u64 64),Z2670,Z2670⟩,⟨Z3436,(R Z7829 u64 64),Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3733,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u87 Z1177 87),(R (R (R Z5209 u22 22) u26 26) u90 90),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z2202,Z5837,Z2202,Z2202⟩,⟨(R (R Z2865 u40 40) u64 64),(R (R Z7356 u16 16) u40 40),(R (R Z2865 u40 40) u64 64),(R (R Z2865 u40 40) u64 64)⟩⟩,⟨⟨(R (R u8 (R Z374 u6 6) 8) u16 16),(R (R Z4080 u29 29) u76 76),(R (R u8 (R Z374 u6 6) 8) u16 16),(R (R u8 (R Z374 u6 6) 8) u16 16)⟩,⟨(R Z1408 u95 95),Z5361,(R Z1408 u95 95),(R Z1408 u95 95)⟩,⟨(R u45 Z2331 45),Z6438,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u124 Z3085 124),Z7480,(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨(R Z746 u16 16),(R (R Z4456 u26 26) u90 90),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1677,(R Z5490 u22 22),Z1677,Z1677⟩,⟨(R u49 Z2527 49),Z6779,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨(R Z3261 u95 95),(R Z7687 u64 64),(R Z3261 u95 95),(R Z3261 u95 95)⟩⟩,⟨⟨Z1002,(R (R (R (R Z4953 u22 22) u26 26) u76 76) u90 90),Z1002,Z1002⟩,⟨(R u109 Z1918 109),(R (R Z5649 u26 26) u90 90),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u113 Z2718 113),Z7141,(R u113 Z2718 113),(R u113 Z2718 113)⟩,⟨Z3501,(R Z7851 u64 64),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3774,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u8 Z1218 8),(R (R Z5243 u26 26) u90 90),(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨(R u107 Z2232 107),Z5990,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z2884,(R (R Z7373 u16 16) u95 95),Z2884,Z2884⟩⟩,⟨⟨(R (R Z480 u14 14) u26 26),Z4240,(R (R Z480 u14 14) u26 26),(R (R Z480 u14 14) u26 26)⟩,⟨(R u124 Z1457 124),Z5386,(R u124 Z1457 124),(R u124 Z1457 124)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6586,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨(R u124 Z3104 124),Z7535,(R u124 Z3104 124),(R u124 Z3104 124)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4536 u29 29),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1771,(R (R Z5591 u26 26) u90 90),Z1771,Z1771⟩,⟨Z2574,Z6808,Z2574,Z2574⟩,⟨(R u124 Z3308 124),(R Z7776 u40 40),(R u124 Z3308 124),(R u124 Z3308 124)⟩⟩,⟨⟨Z1021,(R (R (R Z4984 u26 26) u76 76) u90 90),Z1021,Z1021⟩,⟨Z1981,Z5680,Z1981,Z1981⟩,⟨Z2764,(R Z7214 u64 64),Z2764,Z2764⟩,Z3557⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3618,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1042,(R (R Z5011 u29 29) u76 76),Z1042,Z1042⟩,⟨Z2047,(R Z5725 u29 29),Z2047,Z2047⟩,⟨Z2801,(R Z7298 u16 16),Z2801,Z2801⟩⟩,⟨⟨(R u70 (R u65 Z221 65) 70),Z3832,(R u70 (R u65 Z221 65) 70),(R u70 (R u65 Z221 65) 70)⟩,⟨Z1292,Z5275,Z1292,Z1292⟩,⟨(R u107 Z2273 107),(R Z6258 u16 16),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R (R Z2968 u26 26) u60 60),Z7402,(R (R Z2968 u26 26) u60 60),(R (R Z2968 u26 26) u60 60)⟩⟩,⟨⟨(R Z586 u16 16),(R Z4340 u22 22),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u78 Z1555 78),(R (R (R Z5437 u22 22) u26 26) u90 90),(R u78 Z1555 78),(R u78 Z1555 78)⟩,⟨Z2484,(R Z6686 u64 64),Z2484,Z2484⟩,⟨Z3177,(R Z7632 u64 64),Z3177,Z3177⟩⟩,⟨⟨(R Z934 u90 90),Z4644,(R Z934 u90 90),(R Z934 u90 90)⟩,⟨(R Z1859 u40 40),(R (R Z5613 u26 26) u90 90),(R Z1859 u40 40),(R Z1859 u40 40)⟩,⟨Z2651,(R Z6855 u64 64),Z2651,Z2651⟩,⟨Z3394,(R (R (R Z7807 u40 40) u64 64) u95 95),Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3675,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1128,(R Z5050 u76 76),Z1128,Z1128⟩,⟨(R Z2101 u72 72),Z5768,(R Z2101 u72 72),(R Z2101 u72 72)⟩,⟨(R u87 Z2829 87),(R Z7334 u16 16),(R u87 Z2829 87),(R u87 Z2829 87)⟩⟩,⟨⟨Z315,Z3881,Z315,Z315⟩,⟨Z1383,(R (R Z5342 u26 26) u90 90),Z1383,Z1383⟩,⟨(R u109 Z2317 109),Z6384,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u124 (R u107 Z3028 107) 124),(R Z7452 u64 64),(R u124 (R u107 Z3028 107) 124),(R u124 (R u107 Z3028 107) 124)⟩⟩,⟨⟨(R u109 Z664 109),(R (R (R Z4427 u26 26) u29 29) u90 90),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R (R Z1650 u16 16) u64 64),(R (R Z5458 u22 22) u29 29),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u113 Z2514 113),(R Z6766 u16 16),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3210,(R Z7664 u95 95),Z3210,Z3210⟩⟩,⟨⟨Z990,(R Z4936 u76 76),Z990,Z990⟩,⟨Z1881,(R (R Z5633 u26 26) u90 90),Z1881,Z1881⟩,⟨(R u124 Z2674 124),(R Z7052 u64 64),(R u124 Z2674 124),(R u124 Z2674 124)⟩,⟨Z3463,(R Z7834 u40 40),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3758,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u87 Z1184 87),(R Z5216 u22 22),(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨(R u43 Z2212 43),Z5846,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2870,(R (R Z7361 u16 16) u64 64),Z2870,Z2870⟩⟩,⟨⟨(R (R (R u8 (R Z379 u6 6) 8) u16 16) u40 40),(R Z4116 u76 76),(R (R (R u8 (R Z379 u6 6) 8) u16 16) u40 40),(R (R (R u8 (R Z379 u6 6) 8) u16 16) u40 40)⟩,⟨(R Z1412 u95 95),(R Z5369 u29 29),(R Z1412 u95 95),(R Z1412 u95 95)⟩,⟨(R u45 Z2337 45),Z6460,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u124 Z3091 124),(R Z7488 u64 64),(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨Z750,(R (R Z4468 u26 26) u90 90),Z750,Z750⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5497 u22 22),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2531 49),(R Z6785 u95 95),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3293,(R Z7740 u64 64),Z3293,Z3293⟩⟩,⟨⟨Z1006,(R (R Z4958 u22 22) u76 76),Z1006,Z1006⟩,⟨Z1943,(R Z5655 u29 29),Z1943,Z1943⟩,⟨(R u113 Z2726 113),(R Z7157 u64 64),(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3510⟩⟩,⟨⟨⟨(R u8 Z158 8),Z3799,(R u8 Z158 8),(R u8 Z158 8)⟩,⟨(R (R Z1223 u22 22) u23 23),Z5248,(R (R Z1223 u22 22) u23 23),(R (R Z1223 u22 22) u23 23)⟩,⟨(R u107 Z2236 107),(R Z6008 u40 40),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z2889,(R Z7380 u16 16),Z2889,Z2889⟩⟩,⟨⟨(R u78 Z492 78),(R (R Z4264 u26 26) u90 90),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨(R Z1513 u95 95),Z5395,(R Z1513 u95 95),(R Z1513 u95 95)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z6598 u64 64),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨(R u45 Z3117 45),(R (R Z7556 u40 40) u64 64),(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4550 u29 29),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1778,(R (R Z5596 u26 26) u90 90),Z1778,Z1778⟩,⟨(R u49 Z2587 49),Z6820,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3318,(R Z7781 u64 64),Z3318,Z3318⟩⟩,⟨⟨Z1025,(R (R (R Z4989 u26 26) u76 76) u90 90),Z1025,Z1025⟩,⟨(R u70 Z1988 70),Z5696,(R u70 Z1988 70),(R u70 Z1988 70)⟩,⟨Z2773,(R Z7237 u64 64),Z2773,Z2773⟩,Z3578⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3633,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z1067 u22 22) u29 29),(R Z5021 u76 76),(R (R Z1067 u22 22) u29 29),(R (R Z1067 u22 22) u29 29)⟩,⟨Z2078,(R Z5733 u29 29),Z2078,Z2078⟩,⟨(R Z2811 u23 23),(R (R Z7306 u16 16) u64 64),(R Z2811 u23 23),(R Z2811 u23 23)⟩⟩,⟨⟨(R u65 Z232 65),Z3847,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1302 u90 90),Z5292,(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨(R u45 Z2300 45),(R Z6274 u16 16),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u124 Z2973 124),(R Z7410 u64 64),(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨(R Z591 u16 16),(R Z4352 u22 22),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u78 Z1565 78),(R (R (R Z5442 u22 22) u26 26) u90 90),(R u78 Z1565 78),(R u78 Z1565 78)⟩,⟨(R u49 Z2495 49),(R Z6698 u64 64),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨(R Z3181 u64 64),(R Z7646 u40 40),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R Z959 u23 23),Z4692,(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1866,(R (R Z5618 u26 26) u90 90),Z1866,Z1866⟩,⟨(R u124 Z2659 124),(R Z6863 u40 40),(R u124 Z2659 124),(R u124 Z2659 124)⟩,⟨Z3412,(R Z7812 u95 95),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3683,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u70 Z1133 70),(R Z5197 u29 29),(R u70 Z1133 70),(R u70 Z1133 70)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z5777,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2834,(R Z7338 u16 16),Z2834,Z2834⟩⟩,⟨⟨Z341,Z3885,Z341,Z341⟩,⟨Z1388,(R (R Z5346 u26 26) u90 90),Z1388,Z1388⟩,⟨(R u109 Z2322 109),Z6410,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u107 Z3037 107),(R Z7460 u64 64),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R u78 (R u70 Z708 70) 78),(R (R Z4440 u26 26) u90 90),(R u78 (R u70 Z708 70) 78),(R u78 (R u70 Z708 70) 78)⟩,⟨Z1668,(R Z5474 u22 22),Z1668,Z1668⟩,⟨(R u113 Z2518 113),(R (R Z6771 u16 16) u95 95),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨(R Z3235 u64 64),(R Z7673 u40 40),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z994,(R Z4942 u76 76),Z994,Z994⟩,⟨Z1885,(R (R Z5638 u26 26) u90 90),Z1885,Z1885⟩,⟨(R u49 Z2688 49),(R Z7063 u16 16),(R u49 Z2688 49),(R u49 Z2688 49)⟩,⟨Z3488,(R Z7838 u40 40),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3762,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u87 Z1193 87),(R (R Z5235 u26 26) u90 90),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨(R u43 Z2222 43),Z5864,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2876,(R Z7365 u16 16),Z2876,Z2876⟩⟩,⟨⟨(R u65 Z434 65),(R Z4193 u22 22),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1421,Z5375,Z1421,Z1421⟩,⟨(R u109 (R u78 Z2359 78) 109),Z6476,(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨(R u124 Z3096 124),(R Z7506 u40 40),(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨(R Z774 u95 95),Z4498,(R Z774 u95 95),(R Z774 u95 95)⟩,⟨Z1745,(R Z5502 u22 22),Z1745,Z1745⟩,⟨(R u113 Z2551 113),(R Z6792 u64 64),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨(R u124 Z3297 124),(R Z7755 u40 40),(R u124 Z3297 124),(R u124 Z3297 124)⟩⟩,⟨⟨Z1010,(R (R Z4962 u22 22) u76 76),Z1010,Z1010⟩,⟨(R (R Z1966 u6 6) u40 40),(R Z5659 u29 29),(R (R Z1966 u6 6) u40 40),(R (R Z1966 u6 6) u40 40)⟩,⟨Z2737,(R Z7166 u64 64),Z2737,Z2737⟩,Z3522⟩⟩,⟨⟨⟨Z165,Z3814,Z165,Z165⟩,⟨(R u87 Z1232 87),Z5257,(R u87 Z1232 87),(R u87 Z1232 87)⟩,⟨(R u107 Z2240 107),Z6118,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z2893,(R (R Z7385 u16 16) u40 40),Z2893,Z2893⟩⟩,⟨⟨(R u43 Z519 43),Z4280,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1517,Z5404,Z1517,Z1517⟩,⟨(R (R Z2456 u40 40) u64 64),(R Z6614 u95 95),(R (R Z2456 u40 40) u64 64),(R (R Z2456 u40 40) u64 64)⟩,⟨(R u109 Z3139 109),(R Z7572 u40 40),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨(R (R Z904 u22 22) u26 26),Z4568,(R (R Z904 u22 22) u26 26),(R (R Z904 u22 22) u26 26)⟩,⟨Z1782,(R (R (R Z5600 u26 26) u29 29) u90 90),Z1782,Z1782⟩,⟨(R u113 Z2602 113),(R Z6833 u40 40),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3323,(R Z7785 u40 40),Z3323,Z3323⟩⟩,⟨⟨Z1029,(R Z4994 u76 76),Z1029,Z1029⟩,⟨(R Z2017 u40 40),(R Z5708 u29 29),(R Z2017 u40 40),(R Z2017 u40 40)⟩,⟨Z2779,(R (R Z7271 u64 64) u95 95),Z2779,Z2779⟩,Z3583⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3602,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1034,(R (R Z5003 u29 29) u76 76),Z1034,Z1034⟩,⟨Z2025,(R Z5715 u29 29),Z2025,Z2025⟩,⟨Z2784,(R Z7286 u64 64),Z2784,Z2784⟩⟩,⟨⟨(R Z190 u72 72),Z3823,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1245,(R Z5263 u29 29),Z1245,Z1245⟩,⟨(R u43 Z2246 43),Z6198,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u113 Z2928 113),(R (R Z7391 u16 16) u64 64),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u107 Z554 107),(R (R (R Z4318 u22 22) u26 26) u90 90),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R (R (R (R Z1544 u14 14) u22 22) u26 26) u29 29),Z5417,(R (R (R (R Z1544 u14 14) u22 22) u26 26) u29 29),(R (R (R (R Z1544 u14 14) u22 22) u26 26) u29 29)⟩,⟨Z2475,(R Z6654 u40 40),Z2475,Z2475⟩,⟨(R u109 Z3150 109),(R Z7612 u40 40),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨Z921,Z4588,Z921,Z921⟩,⟨(R u107 Z1818 107),(R (R (R Z5606 u26 26) u29 29) u90 90),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2614 113),Z6844,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3339,Z7792,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3652,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u87 Z1082 87),(R Z5029 u76 76),(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨Z2087,(R Z5742 u29 29),Z2087,Z2087⟩,⟨Z2818,(R Z7315 u16 16),Z2818,Z2818⟩⟩,⟨⟨(R u78 (R u70 Z291 70) 78),Z3873,(R u78 (R u70 Z291 70) 78),(R u78 (R u70 Z291 70) 78)⟩,⟨Z1361,Z5305,Z1361,Z1361⟩,⟨(R u45 Z2310 45),Z6302,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u124 Z2986 124),Z7425,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R Z4367 u22 22),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1625,(R Z5448 u22 22),Z1625,Z1625⟩,⟨(R u113 Z2507 113),(R Z6742 u40 40),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3189,Z7655,Z3189,Z3189⟩⟩,⟨⟨(R u87 Z969 87),(R Z4921 u76 76),(R u87 Z969 87),(R u87 Z969 87)⟩,⟨Z1874,(R (R Z5625 u26 26) u90 90),Z1874,Z1874⟩,⟨Z2667,(R Z6872 u40 40),Z2667,Z2667⟩,⟨Z3432,(R (R Z7822 u40 40) u64 64),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3716,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R u70 Z1140 70),Z5204,(R u70 Z1140 70),(R u70 Z1140 70)⟩,⟨Z2177,Z5800,Z2177,Z2177⟩,⟨Z2853,(R Z7353 u16 16),Z2853,Z2853⟩⟩,⟨⟨(R u87 Z346 87),(R (R (R Z4072 u26 26) u76 76) u90 90),(R u87 Z346 87),(R u87 Z346 87)⟩,⟨Z1400,(R Z5352 u29 29),Z1400,Z1400⟩,⟨(R u109 Z2327 109),(R Z6426 u40 40),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R u124 Z3079 124),(R Z7474 u40 40),(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨(R u78 (R u70 Z715 70) 78),(R (R Z4453 u26 26) u90 90),(R u78 (R u70 Z715 70) 78),(R u78 (R u70 Z715 70) 78)⟩,⟨(R Z1673 u95 95),(R Z5481 u22 22),(R Z1673 u95 95),(R Z1673 u95 95)⟩,⟨(R u49 Z2524 49),(R Z6776 u16 16),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3248,(R Z7681 u64 64),Z3248,Z3248⟩⟩,⟨⟨Z999,(R Z4947 u76 76),Z999,Z999⟩,⟨Z1890,(R (R Z5645 u26 26) u90 90),Z1890,Z1890⟩,⟨(R u113 Z2712 113),(R Z7112 u40 40),(R u113 Z2712 113),(R u113 Z2712 113)⟩,⟨Z3496,(R Z7847 u64 64),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3769,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R u87 Z1199 87) u95 95),(R (R Z5240 u26 26) u90 90),(R (R u87 Z1199 87) u95 95),(R (R u87 Z1199 87) u95 95)⟩,⟨(R u107 Z2228 107),Z5982,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z2881,(R (R Z7370 u16 16) u95 95),Z2881,Z2881⟩⟩,⟨⟨Z459,Z4220,Z459,Z459⟩,⟨Z1444,Z5381,Z1444,Z1444⟩,⟨(R u109 (R u78 Z2364 78) 109),Z6574,(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨(R u124 Z3101 124),(R Z7530 u64 64),(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩,⟨⟨(R u78 Z819 78),(R Z4520 u29 29),(R u78 Z819 78),(R u78 Z819 78)⟩,⟨Z1768,(R (R Z5588 u26 26) u90 90),Z1768,Z1768⟩,⟨(R u113 Z2556 113),Z6802,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3304,(R (R Z7770 u40 40) u95 95),Z3304,Z3304⟩⟩,⟨⟨Z1018,(R (R (R Z4981 u26 26) u76 76) u90 90),Z1018,Z1018⟩,⟨Z1975,Z5667,Z1975,Z1975⟩,⟨(R Z2756 u22 22),(R (R Z7180 u16 16) u95 95),(R Z2756 u22 22),(R Z2756 u22 22)⟩,Z3547⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3615,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1038,(R (R Z5007 u29 29) u76 76),Z1038,Z1038⟩,⟨Z2043,(R Z5721 u29 29),Z2043,Z2043⟩,⟨Z2789,(R Z7294 u16 16),Z2789,Z2789⟩⟩,⟨⟨(R u1 Z206 1),Z3829,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R (R Z1276 u26 26) u29 29),Z5269,(R (R Z1276 u26 26) u29 29),(R (R Z1276 u26 26) u29 29)⟩,⟨(R u107 Z2269 107),(R Z6242 u16 16),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z2946,(R (R Z7397 u16 16) u64 64),Z2946,Z2946⟩⟩,⟨⟨(R Z559 u76 76),(R (R Z4326 u22 22) u29 29),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨Z1549,(R (R (R Z5434 u22 22) u26 26) u90 90),Z1549,Z1549⟩,⟨Z2481,(R (R Z6672 u40 40) u64 64),Z2481,Z2481⟩,⟨Z3165,(R Z7626 u64 64),Z3165,Z3165⟩⟩,⟨⟨(R Z931 u90 90),Z4616,(R Z931 u90 90),(R Z931 u90 90)⟩,⟨Z1837,(R (R Z5610 u26 26) u90 90),Z1837,Z1837⟩,⟨Z2628,(R Z6850 u40 40),Z2628,Z2628⟩,⟨Z3388,(R (R Z7797 u40 40) u95 95),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3671,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u70 Z1124 70),(R Z5043 u76 76),(R u70 Z1124 70),(R u70 Z1124 70)⟩,⟨(R Z2098 u72 72),(R Z5749 u29 29),(R Z2098 u72 72),(R Z2098 u72 72)⟩,⟨(R u87 Z2822 87),(R Z7328 u16 16),(R u87 Z2822 87),(R u87 Z2822 87)⟩⟩,⟨⟨(R u8 Z302 8),Z3877,(R u8 Z302 8),(R u8 Z302 8)⟩,⟨Z1377,(R Z5317 u22 22),Z1377,Z1377⟩,⟨(R u109 Z2314 109),(R Z6346 u64 64),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u43 Z3011 43),Z7444,(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨(R u109 Z659 109),(R (R Z4424 u26 26) u90 90),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1636,(R Z5453 u22 22),Z1636,Z1636⟩,⟨(R u113 Z2511 113),(R Z6758 u40 40),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3207,(R (R Z7661 u40 40) u95 95),Z3207,Z3207⟩⟩,⟨⟨(R u87 Z981 87),(R Z4928 u76 76),(R u87 Z981 87),(R u87 Z981 87)⟩,⟨Z1878,(R (R Z5630 u26 26) u90 90),Z1878,Z1878⟩,⟨(R u124 Z2671 124),(R Z6880 u64 64),(R u124 Z2671 124),(R u124 Z2671 124)⟩,⟨Z3437,(R Z7831 u64 64),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3735,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u87 Z1178 87),(R Z5210 u22 22),(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z2203,Z5838,Z2203,Z2203⟩,⟨(R (R Z2866 u40 40) u64 64),(R Z7357 u16 16),(R (R Z2866 u40 40) u64 64),(R (R Z2866 u40 40) u64 64)⟩⟩,⟨⟨(R (R (R u8 (R Z375 u6 6) 8) u16 16) u40 40),(R Z4088 u76 76),(R (R (R u8 (R Z375 u6 6) 8) u16 16) u40 40),(R (R (R u8 (R Z375 u6 6) 8) u16 16) u40 40)⟩,⟨(R Z1409 u95 95),(R Z5363 u29 29),(R Z1409 u95 95),(R Z1409 u95 95)⟩,⟨(R u45 Z2332 45),Z6442,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u124 Z3087 124),(R Z7482 u64 64),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨(R Z747 u16 16),(R (R Z4464 u26 26) u90 90),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5492 u22 22),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2528 49),Z6781,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨(R Z3262 u95 95),(R Z7704 u64 64),(R Z3262 u95 95),(R Z3262 u95 95)⟩⟩,⟨⟨Z1003,(R (R Z4954 u22 22) u76 76),Z1003,Z1003⟩,⟨(R u109 Z1930 109),(R (R Z5652 u26 26) u90 90),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u113 Z2719 113),(R Z7144 u64 64),(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3503,(R Z7852 u64 64),Z3503,Z3503⟩⟩⟩,⟨⟨⟨Z139,Z3793,Z139,Z139⟩,⟨Z1219,(R (R Z5245 u26 26) u90 90),Z1219,Z1219⟩,⟨(R u107 Z2233 107),Z5991,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z2885,(R (R Z7374 u16 16) u95 95),Z2885,Z2885⟩⟩,⟨⟨(R Z481 u14 14),Z4246,(R Z481 u14 14),(R Z481 u14 14)⟩,⟨(R (R Z1460 u76 76) u90 90),Z5389,(R (R Z1460 u76 76) u90 90),(R (R Z1460 u76 76) u90 90)⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6588,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3105,(R Z7538 u64 64),Z3105,Z3105⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4540 u29 29),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1772,(R (R Z5592 u26 26) u90 90),Z1772,Z1772⟩,⟨Z2575,(R Z6812 u40 40),Z2575,Z2575⟩,⟨(R u124 Z3309 124),Z7777,(R u124 Z3309 124),(R u124 Z3309 124)⟩⟩,⟨⟨Z1022,(R (R (R Z4985 u26 26) u76 76) u90 90),Z1022,Z1022⟩,⟨(R u70 Z1982 70),Z5685,(R u70 Z1982 70),(R u70 Z1982 70)⟩,⟨Z2769,(R Z7226 u64 64),Z2769,Z2769⟩,Z3559⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3619,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R (R Z1063 u22 22) u23 23) u29 29),(R Z5012 u76 76),(R (R (R Z1063 u22 22) u23 23) u29 29),(R (R (R Z1063 u22 22) u23 23) u29 29)⟩,⟨Z2048,(R Z5727 u29 29),Z2048,Z2048⟩,⟨Z2804,(R (R Z7301 u16 16) u40 40),Z2804,Z2804⟩⟩,⟨⟨(R u70 (R u65 Z225 65) 70),Z3835,(R u70 (R u65 Z225 65) 70),(R u70 (R u65 Z225 65) 70)⟩,⟨Z1293,Z5276,Z1293,Z1293⟩,⟨(R u124 (R u107 Z2274 107) 124),(R Z6260 u16 16),(R u124 (R u107 Z2274 107) 124),(R u124 (R u107 Z2274 107) 124)⟩,⟨(R (R Z2970 u26 26) u60 60),(R Z7405 u40 40),(R (R Z2970 u26 26) u60 60),(R (R Z2970 u26 26) u60 60)⟩⟩,⟨⟨(R Z587 u16 16),(R Z4346 u22 22),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u78 Z1559 78),(R (R (R Z5438 u22 22) u26 26) u90 90),(R u78 Z1559 78),(R u78 Z1559 78)⟩,⟨(R u49 Z2490 49),(R Z6688 u64 64),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3178,(R Z7637 u40 40),Z3178,Z3178⟩⟩,⟨⟨Z936,Z4648,Z936,Z936⟩,⟨(R Z1862 u40 40),(R (R Z5615 u26 26) u90 90),(R Z1862 u40 40),(R Z1862 u40 40)⟩,⟨(R Z2652 u60 60),(R (R Z6857 u40 40) u95 95),(R Z2652 u60 60),(R Z2652 u60 60)⟩,⟨Z3395,(R Z7808 u95 95),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3677,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u70 Z1129 70),(R Z5056 u76 76),(R u70 Z1129 70),(R u70 Z1129 70)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z5769,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u87 Z2831 87),(R (R Z7335 u16 16) u95 95),(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨Z318,Z3882,Z318,Z318⟩,⟨Z1384,(R (R Z5343 u26 26) u90 90),Z1384,Z1384⟩,⟨(R u109 Z2319 109),(R Z6398 u64 64),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u124 (R u107 Z3031 107) 124),(R Z7455 u40 40),(R u124 (R u107 Z3031 107) 124),(R u124 (R u107 Z3031 107) 124)⟩⟩,⟨⟨(R u78 Z698 78),(R (R (R Z4428 u26 26) u29 29) u90 90),(R u78 Z698 78),(R u78 Z698 78)⟩,⟨(R (R Z1651 u16 16) u64 64),(R (R Z5460 u22 22) u29 29),(R (R Z1651 u16 16) u64 64),(R (R Z1651 u16 16) u64 64)⟩,⟨(R u113 Z2515 113),(R Z6767 u16 16),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3211,(R (R Z7666 u64 64) u95 95),Z3211,Z3211⟩⟩,⟨⟨Z991,(R (R (R Z4939 u26 26) u76 76) u90 90),Z991,Z991⟩,⟨Z1882,(R (R Z5634 u26 26) u90 90),Z1882,Z1882⟩,⟨Z2677,(R Z7056 u16 16),Z2677,Z2677⟩,⟨Z3464,(R Z7835 u40 40),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3759,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u87 Z1186 87),(R Z5217 u22 22),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨(R u43 Z2213 43),Z5852,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2872,(R (R Z7362 u16 16) u95 95),Z2872,Z2872⟩⟩,⟨⟨Z406,(R Z4120 u76 76),Z406,Z406⟩,⟨Z1413,(R Z5372 u29 29),Z1413,Z1413⟩,⟨(R u109 Z2356 109),(R Z6470 u40 40),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u124 Z3093 124),(R Z7500 u64 64),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨Z755,(R Z4472 u29 29),Z755,Z755⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5498 u22 22),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2532 49),(R Z6787 u40 40),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3294,(R (R Z7742 u40 40) u95 95),Z3294,Z3294⟩⟩,⟨⟨Z1007,(R (R Z4959 u22 22) u76 76),Z1007,Z1007⟩,⟨Z1949,(R Z5656 u29 29),Z1949,Z1949⟩,⟨Z2731,(R Z7159 u40 40),Z2731,Z2731⟩,Z3517⟩⟩,⟨⟨⟨(R u8 Z159 8),Z3800,(R u8 Z159 8),(R u8 Z159 8)⟩,⟨(R u87 Z1228 87),Z5251,(R u87 Z1228 87),(R u87 Z1228 87)⟩,⟨(R u107 Z2237 107),Z6012,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z2890,(R (R Z7382 u16 16) u64 64),Z2890,Z2890⟩⟩,⟨⟨(R u78 Z503 78),(R Z4270 u29 29),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨(R Z1514 u95 95),Z5396,(R Z1514 u95 95),(R Z1514 u95 95)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z6599 u64 64),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨(R u45 Z3119 45),Z7558,(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4552 u29 29),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1779,(R (R Z5597 u26 26) u90 90),Z1779,Z1779⟩,⟨(R u49 Z2588 49),(R Z6823 u40 40),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3320,(R Z7782 u40 40),Z3320,Z3320⟩⟩,⟨⟨Z1026,(R (R (R Z4990 u26 26) u76 76) u90 90),Z1026,Z1026⟩,⟨(R u70 Z1989 70),Z5697,(R u70 Z1989 70),(R u70 Z1989 70)⟩,⟨Z2774,(R Z7259 u40 40),Z2774,Z2774⟩,Z3579⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3635,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R Z1068 u23 23) u29 29),(R Z5022 u76 76),(R (R Z1068 u23 23) u29 29),(R (R Z1068 u23 23) u29 29)⟩,⟨Z2080,(R Z5734 u29 29),Z2080,Z2080⟩,⟨(R Z2812 u23 23),(R Z7308 u16 16),(R Z2812 u23 23),(R Z2812 u23 23)⟩⟩,⟨⟨(R u65 Z239 65),Z3854,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1304 u90 90),Z5296,(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨(R u45 Z2301 45),(R (R Z6290 u16 16) u64 64),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u124 Z2975 124),Z7414,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨Z618,(R Z4354 u22 22),Z618,Z618⟩,⟨Z1578,(R (R Z5443 u22 22) u29 29),Z1578,Z1578⟩,⟨(R u49 Z2496 49),(R Z6700 u64 64),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨(R Z3182 u64 64),Z7647,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z960,Z4702,Z960,Z960⟩,⟨Z1867,(R (R Z5620 u26 26) u90 90),Z1867,Z1867⟩,⟨Z2661,(R Z6868 u64 64),Z2661,Z2661⟩,⟨Z3413,(R (R Z7814 u64 64) u95 95),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3684,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z1134,Z5198,Z1134,Z1134⟩,⟨(R u109 (R u107 Z2141 107) 109),Z5779,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2840,(R Z7339 u16 16),Z2840,Z2840⟩⟩,⟨⟨(R u87 Z342 87),Z3886,(R u87 Z342 87),(R u87 Z342 87)⟩,⟨Z1389,(R (R Z5347 u26 26) u90 90),Z1389,Z1389⟩,⟨(R u109 Z2323 109),Z6414,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u107 Z3041 107),(R Z7463 u95 95),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R u78 Z709 78),(R (R Z4444 u26 26) u90 90),(R u78 Z709 78),(R u78 Z709 78)⟩,⟨Z1669,(R Z5475 u22 22),Z1669,Z1669⟩,⟨(R u113 Z2520 113),(R Z6772 u16 16),(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨(R Z3236 u64 64),(R Z7674 u40 40),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩,⟨⟨Z995,(R Z4943 u76 76),Z995,Z995⟩,⟨Z1886,(R (R Z5639 u26 26) u90 90),Z1886,Z1886⟩,⟨(R u49 Z2692 49),(R Z7064 u16 16),(R u49 Z2692 49),(R u49 Z2692 49)⟩,⟨Z3489,(R (R Z7839 u40 40) u64 64),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3763,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R (R u87 Z1195 87) u95 95),(R (R (R Z5236 u26 26) u29 29) u90 90),(R (R u87 Z1195 87) u95 95),(R (R u87 Z1195 87) u95 95)⟩,⟨(R u43 Z2223 43),Z5868,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z2877,(R Z7366 u16 16),Z2877,Z2877⟩⟩,⟨⟨(R u65 Z440 65),(R Z4195 u22 22),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1430,Z5376,Z1430,Z1430⟩,⟨(R u109 Z2360 109),Z6478,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R u124 Z3097 124),Z7507,(R u124 Z3097 124),(R u124 Z3097 124)⟩⟩,⟨⟨(R Z775 u95 95),Z4500,(R Z775 u95 95),(R Z775 u95 95)⟩,⟨Z1749,(R Z5504 u22 22),Z1749,Z1749⟩,⟨(R u113 Z2552 113),Z6794,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3298,(R (R Z7758 u40 40) u64 64),Z3298,Z3298⟩⟩,⟨⟨Z1014,(R (R Z4964 u22 22) u76 76),Z1014,Z1014⟩,⟨(R (R Z1967 u6 6) u40 40),(R Z5661 u29 29),(R (R Z1967 u6 6) u40 40),(R (R Z1967 u6 6) u40 40)⟩,⟨Z2745,(R Z7169 u64 64),Z2745,Z2745⟩,Z3524⟩⟩,⟨⟨⟨Z177,Z3816,Z177,Z177⟩,⟨(R u87 Z1234 87),(R Z5258 u29 29),(R u87 Z1234 87),(R u87 Z1234 87)⟩,⟨(R u107 Z2241 107),(R Z6148 u40 40),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u49 Z2902 49),(R (R Z7386 u16 16) u40 40),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u43 Z521 43),Z4286,(R u43 Z521 43),(R u43 Z521 43)⟩,⟨(R Z1518 u95 95),Z5408,(R Z1518 u95 95),(R Z1518 u95 95)⟩,⟨(R (R Z2457 u16 16) u40 40),(R Z6618 u95 95),(R (R Z2457 u16 16) u40 40),(R (R Z2457 u16 16) u40 40)⟩,⟨(R u109 Z3141 109),(R Z7577 u64 64),(R u109 Z3141 109),(R u109 Z3141 109)⟩⟩,⟨⟨(R (R Z905 u22 22) u26 26),Z4572,(R (R Z905 u22 22) u26 26),(R (R Z905 u22 22) u26 26)⟩,⟨Z1784,(R (R (R Z5601 u26 26) u29 29) u90 90),Z1784,Z1784⟩,⟨(R u113 Z2603 113),Z6839,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3324,(R (R Z7786 u40 40) u64 64),Z3324,Z3324⟩⟩,⟨⟨Z1030,(R Z4996 u76 76),Z1030,Z1030⟩,⟨(R Z2018 u40 40),(R Z5709 u29 29),(R Z2018 u40 40),(R Z2018 u40 40)⟩,⟨Z2780,(R Z7272 u40 40),Z2780,Z2780⟩,Z3585⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3603,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1035,(R (R Z5004 u29 29) u76 76),Z1035,Z1035⟩,⟨Z2026,(R Z5716 u29 29),Z2026,Z2026⟩,⟨Z2785,(R Z7289 u64 64),Z2785,Z2785⟩⟩,⟨⟨(R (R Z192 u72 72) u76 76),Z3825,(R (R Z192 u72 72) u76 76),(R (R Z192 u72 72) u76 76)⟩,⟨(R Z1253 u72 72),(R Z5264 u29 29),(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨(R u43 Z2247 43),(R Z6230 u64 64),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u113 Z2934 113),(R Z7392 u16 16),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u107 Z556 107),(R (R (R Z4320 u22 22) u26 26) u90 90),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R (R (R Z1545 u14 14) u22 22) u26 26),(R (R (R Z5431 u22 22) u26 26) u90 90),(R (R (R Z1545 u14 14) u22 22) u26 26),(R (R (R Z1545 u14 14) u22 22) u26 26)⟩,⟨Z2478,(R Z6658 u40 40),Z2478,Z2478⟩,⟨(R u109 Z3151 109),(R Z7617 u64 64),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨Z922,Z4592,Z922,Z922⟩,⟨(R u107 Z1819 107),(R (R (R Z5607 u26 26) u29 29) u90 90),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2616 113),Z6845,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3351,(R Z7793 u64 64),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3654,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u87 Z1083 87),(R Z5034 u76 76),(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z2089,(R Z5743 u29 29),Z2089,Z2089⟩,⟨Z2819,(R (R Z7319 u16 16) u64 64),Z2819,Z2819⟩⟩,⟨⟨(R u78 (R u70 Z293 70) 78),Z3874,(R u78 (R u70 Z293 70) 78),(R u78 (R u70 Z293 70) 78)⟩,⟨Z1362,Z5308,Z1362,Z1362⟩,⟨(R u45 Z2311 45),Z6304,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z2989,(R Z7428 u40 40),Z2989,Z2989⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R Z4368 u22 22),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1626,(R Z5449 u22 22),Z1626,Z1626⟩,⟨(R u113 Z2508 113),(R Z6747 u64 64),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3195,Z7656,Z3195,Z3195⟩⟩,⟨⟨Z970,(R (R Z4922 u22 22) u76 76),Z970,Z970⟩,⟨Z1875,(R (R Z5626 u26 26) u90 90),Z1875,Z1875⟩,⟨(R u124 Z2668 124),(R (R Z6873 u40 40) u64 64),(R u124 Z2668 124),(R u124 Z2668 124)⟩,⟨Z3433,Z7825,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3719,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z1143,Z5206,Z1143,Z1143⟩,⟨Z2178,Z5802,Z2178,Z2178⟩,⟨(R (R Z2861 u40 40) u64 64),(R (R Z7354 u16 16) u95 95),(R (R Z2861 u40 40) u64 64),(R (R Z2861 u40 40) u64 64)⟩⟩,⟨⟨(R Z348 u72 72),(R Z4076 u76 76),(R Z348 u72 72),(R Z348 u72 72)⟩,⟨Z1401,Z5353,Z1401,Z1401⟩,⟨(R u109 Z2328 109),Z6430,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u124 Z3082 124),(R Z7475 u40 40),(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨(R u78 Z720 78),(R (R Z4454 u26 26) u90 90),(R u78 Z720 78),(R u78 Z720 78)⟩,⟨(R Z1675 u95 95),(R Z5483 u22 22),(R Z1675 u95 95),(R Z1675 u95 95)⟩,⟨(R u49 Z2525 49),(R Z6777 u16 16),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3258,(R Z7684 u64 64),Z3258,Z3258⟩⟩,⟨⟨Z1000,(R Z4950 u76 76),Z1000,Z1000⟩,⟨(R u45 Z1892 45),(R (R Z5646 u26 26) u90 90),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2713 113),(R Z7117 u64 64),(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3498,(R Z7848 u64 64),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3771,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R u87 Z1200 87) u95 95),(R (R Z5241 u26 26) u90 90),(R (R u87 Z1200 87) u95 95),(R (R u87 Z1200 87) u95 95)⟩,⟨(R u107 Z2229 107),Z5984,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z2882,(R (R (R Z7371 u16 16) u40 40) u95 95),Z2882,Z2882⟩⟩,⟨⟨Z463,Z4224,Z463,Z463⟩,⟨(R u124 Z1446 124),Z5384,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u109 (R u78 Z2365 78) 109),(R Z6578 u40 40),(R u109 (R u78 Z2365 78) 109),(R u109 (R u78 Z2365 78) 109)⟩,⟨(R u124 Z3102 124),(R Z7533 u40 40),(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩,⟨⟨(R (R Z828 u72 72) u76 76),(R Z4524 u29 29),(R (R Z828 u72 72) u76 76),(R (R Z828 u72 72) u76 76)⟩,⟨Z1769,(R (R Z5589 u26 26) u90 90),Z1769,Z1769⟩,⟨(R u113 Z2557 113),Z6803,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3305,(R Z7772 u95 95),Z3305,Z3305⟩⟩,⟨⟨Z1019,(R (R (R Z4982 u26 26) u76 76) u90 90),Z1019,Z1019⟩,⟨(R u70 Z1976 70),Z5670,(R u70 Z1976 70),(R u70 Z1976 70)⟩,⟨(R Z2757 u22 22),(R (R Z7187 u16 16) u64 64),(R Z2757 u22 22),(R Z2757 u22 22)⟩,Z3553⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3616,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1040,(R (R Z5008 u29 29) u76 76),Z1040,Z1040⟩,⟨Z2044,(R Z5723 u29 29),Z2044,Z2044⟩,⟨Z2792,(R Z7295 u16 16),Z2792,Z2792⟩⟩,⟨⟨(R u1 Z211 1),Z3830,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R Z1278 u26 26),Z5270,(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨(R u107 Z2270 107),(R Z6246 u16 16),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z2952,Z7399,Z2952,Z2952⟩⟩,⟨⟨Z567,(R (R Z4328 u22 22) u29 29),Z567,Z567⟩,⟨(R u78 Z1553 78),(R (R (R Z5435 u22 22) u26 26) u90 90),(R u78 Z1553 78),(R u78 Z1553 78)⟩,⟨Z2482,Z6674,Z2482,Z2482⟩,⟨Z3167,(R Z7629 u64 64),Z3167,Z3167⟩⟩,⟨⟨Z932,Z4620,Z932,Z932⟩,⟨Z1853,(R (R Z5611 u26 26) u90 90),Z1853,Z1853⟩,⟨Z2647,Z6851,Z2647,Z2647⟩,⟨Z3392,(R (R Z7802 u64 64) u95 95),Z3392,Z3392⟩⟩⟩,⟨⟨⟨Z35,Z3672,Z35,Z35⟩,⟨Z1125,(R Z5046 u76 76),Z1125,Z1125⟩,⟨(R Z2099 u72 72),(R Z5752 u29 29),(R Z2099 u72 72),(R Z2099 u72 72)⟩,⟨(R u87 Z2823 87),(R Z7332 u16 16),(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩,⟨⟨(R u8 Z305 8),Z3878,(R u8 Z305 8),(R u8 Z305 8)⟩,⟨Z1381,(R (R Z5340 u26 26) u90 90),Z1381,Z1381⟩,⟨(R u109 Z2315 109),Z6350,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u43 Z3016 43),(R Z7447 u40 40),(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨(R u109 Z660 109),(R (R (R Z4425 u26 26) u29 29) u90 90),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R (R Z1648 u16 16) u64 64),(R (R Z5455 u22 22) u29 29),(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨(R u113 Z2512 113),(R Z6764 u16 16),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3208,(R Z7662 u95 95),Z3208,Z3208⟩⟩,⟨⟨Z986,(R Z4931 u76 76),Z986,Z986⟩,⟨Z1879,(R (R Z5631 u26 26) u90 90),Z1879,Z1879⟩,⟨(R u124 Z2672 124),(R Z6882 u64 64),(R u124 Z2672 124),(R u124 Z2672 124)⟩,⟨Z3439,(R Z7832 u64 64),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3738,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u87 Z1180 87),(R (R Z5211 u22 22) u29 29),(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z2204,Z5841,Z2204,Z2204⟩,⟨Z2868,(R Z7358 u16 16),Z2868,Z2868⟩⟩,⟨⟨(R (R (R u8 (R Z377 u6 6) 8) u16 16) u40 40),(R Z4092 u76 76),(R (R (R u8 (R Z377 u6 6) 8) u16 16) u40 40),(R (R (R u8 (R Z377 u6 6) 8) u16 16) u40 40)⟩,⟨Z1410,(R Z5364 u29 29),Z1410,Z1410⟩,⟨(R u45 Z2334 45),(R Z6446 u64 64),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u124 Z3089 124),(R Z7485 u64 64),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨(R Z748 u16 16),(R (R Z4465 u26 26) u90 90),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u49 (R u1 Z1694 1) 49),(R Z5493 u22 22),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u49 Z2529 49),Z6783,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨(R Z3263 u95 95),(R Z7735 u40 40),(R Z3263 u95 95),(R Z3263 u95 95)⟩⟩,⟨⟨Z1004,(R (R (R Z4955 u22 22) u29 29) u76 76),Z1004,Z1004⟩,⟨(R u109 Z1931 109),(R Z5653 u29 29),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u113 Z2720 113),(R (R Z7151 u64 64) u95 95),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3505⟩⟩,⟨⟨⟨Z141,Z3794,Z141,Z141⟩,⟨(R u8 Z1220 8),(R (R Z5246 u26 26) u90 90),(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨(R u107 Z2234 107),Z5992,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z2886,(R (R Z7375 u16 16) u95 95),Z2886,Z2886⟩⟩,⟨⟨(R (R Z484 u14 14) u26 26),Z4248,(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨Z1497,Z5390,Z1497,Z1497⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6594,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨(R u45 Z3108 45),(R (R Z7545 u64 64) u95 95),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4546 u29 29),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1773,(R (R Z5593 u26 26) u90 90),Z1773,Z1773⟩,⟨(R u49 Z2576 49),(R Z6817 u64 64),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3314,Z7778,Z3314,Z3314⟩⟩,⟨⟨Z1023,(R (R (R Z4986 u26 26) u76 76) u90 90),Z1023,Z1023⟩,⟨(R u70 Z1985 70),Z5688,(R u70 Z1985 70),(R u70 Z1985 70)⟩,⟨Z2770,Z7229,Z2770,Z2770⟩,Z3572⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3620,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R (R Z1064 u22 22) u23 23) u29 29),(R Z5016 u76 76),(R (R (R Z1064 u22 22) u23 23) u29 29),(R (R (R Z1064 u22 22) u23 23) u29 29)⟩,⟨Z2076,(R Z5728 u29 29),Z2076,Z2076⟩,⟨(R Z2809 u23 23),(R Z7302 u16 16),(R Z2809 u23 23),(R Z2809 u23 23)⟩⟩,⟨⟨(R u70 (R u65 Z226 65) 70),Z3842,(R u70 (R u65 Z226 65) 70),(R u70 (R u65 Z226 65) 70)⟩,⟨Z1299,Z5284,Z1299,Z1299⟩,⟨(R u124 (R u107 Z2276 107) 124),(R (R Z6270 u16 16) u40 40),(R u124 (R u107 Z2276 107) 124),(R u124 (R u107 Z2276 107) 124)⟩,⟨(R Z2971 u26 26),Z7406,(R Z2971 u26 26),(R Z2971 u26 26)⟩⟩,⟨⟨(R Z588 u16 16),(R Z4348 u22 22),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1560,(R (R (R Z5439 u22 22) u26 26) u90 90),Z1560,Z1560⟩,⟨(R u49 Z2491 49),Z6690,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨(R Z3179 u64 64),(R Z7642 u64 64),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R Z957 u23 23),Z4676,(R Z957 u23 23),(R Z957 u23 23)⟩,⟨(R Z1863 u40 40),(R (R Z5616 u26 26) u90 90),(R Z1863 u40 40),(R Z1863 u40 40)⟩,⟨(R Z2653 u60 60),(R Z6858 u95 95),(R Z2653 u60 60),(R Z2653 u60 60)⟩,⟨Z3397,(R Z7809 u95 95),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3680,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1130,(R (R Z5195 u26 26) u90 90),Z1130,Z1130⟩,⟨(R u109 (R u107 Z2129 107) 109),Z5772,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u87 Z2832 87),(R Z7336 u16 16),(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩,⟨⟨(R Z326 u23 23),Z3883,(R Z326 u23 23),(R Z326 u23 23)⟩,⟨Z1385,(R (R Z5344 u26 26) u90 90),Z1385,Z1385⟩,⟨(R u109 Z2320 109),Z6402,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u124 (R u107 Z3033 107) 124),Z7456,(R u124 (R u107 Z3033 107) 124),(R u124 (R u107 Z3033 107) 124)⟩⟩,⟨⟨(R u78 (R u70 Z699 70) 78),(R (R Z4432 u26 26) u90 90),(R u78 (R u70 Z699 70) 78),(R u78 (R u70 Z699 70) 78)⟩,⟨Z1663,(R (R Z5463 u22 22) u29 29),Z1663,Z1663⟩,⟨(R u113 Z2516 113),(R Z6769 u16 16),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨(R Z3232 u64 64),(R Z7667 u40 40),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z992,(R Z4940 u76 76),Z992,Z992⟩,⟨Z1883,(R (R Z5636 u26 26) u90 90),Z1883,Z1883⟩,⟨Z2681,(R Z7059 u16 16),Z2681,Z2681⟩,⟨Z3465,(R (R Z7836 u40 40) u64 64),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3760,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u87 Z1187 87),(R Z5220 u22 22),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨(R u43 Z2214 43),Z5855,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z2873,(R Z7363 u16 16),Z2873,Z2873⟩⟩,⟨⟨(R u1 Z408 1),Z4190,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1418,Z5373,Z1418,Z1418⟩,⟨(R u109 Z2357 109),(R Z6472 u40 40),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u124 Z3094 124),Z7502,(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨Z772,Z4480,Z772,Z772⟩,⟨Z1731,(R Z5499 u22 22),Z1731,Z1731⟩,⟨(R u113 Z2549 113),Z6788,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨(R u124 Z3295 124),(R (R Z7747 u64 64) u95 95),(R u124 Z3295 124),(R u124 Z3295 124)⟩⟩,⟨⟨Z1008,(R (R Z4960 u22 22) u76 76),Z1008,Z1008⟩,⟨(R Z1964 u40 40),(R Z5657 u29 29),(R Z1964 u40 40),(R Z1964 u40 40)⟩,⟨Z2734,(R Z7160 u40 40),Z2734,Z2734⟩,Z3519⟩⟩,⟨⟨⟨(R u8 Z160 8),Z3810,(R u8 Z160 8),(R u8 Z160 8)⟩,⟨(R u87 Z1229 87),Z5252,(R u87 Z1229 87),(R u87 Z1229 87)⟩,⟨(R u107 Z2238 107),(R Z6025 u64 64),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z2891,(R (R Z7383 u16 16) u40 40),Z2891,Z2891⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R Z4272 u29 29),(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨(R Z1515 u95 95),Z5401,(R Z1515 u95 95),(R Z1515 u95 95)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z6600 u64 64),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨(R u109 Z3134 109),(R Z7560 u64 64),(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4556,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1780,(R (R (R Z5598 u26 26) u29 29) u90 90),Z1780,Z1780⟩,⟨(R u49 Z2590 49),Z6824,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3321,(R Z7783 u40 40),Z3321,Z3321⟩⟩,⟨⟨Z1027,(R (R Z4991 u29 29) u76 76),Z1027,Z1027⟩,⟨Z1990,Z5700,Z1990,Z1990⟩,⟨Z2775,Z7261,Z2775,Z2775⟩,Z3581⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3637,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u87 Z1070 87),(R Z5023 u76 76),(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨Z2081,(R Z5736 u29 29),Z2081,Z2081⟩,⟨Z2815,(R Z7310 u16 16),Z2815,Z2815⟩⟩,⟨⟨(R u78 (R u70 Z281 70) 78),Z3861,(R u78 (R u70 Z281 70) 78),(R u78 (R u70 Z281 70) 78)⟩,⟨(R Z1305 u90 90),Z5298,(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨(R u45 Z2307 45),(R (R Z6292 u16 16) u64 64),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z2978,(R Z7417 u40 40),Z2978,Z2978⟩⟩,⟨⟨(R u45 Z631 45),(R Z4356 u22 22),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1579,(R Z5445 u22 22),Z1579,Z1579⟩,⟨(R u49 Z2499 49),(R Z6708 u64 64),(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨(R Z3184 u64 64),(R Z7651 u64 64),(R Z3184 u64 64),(R Z3184 u64 64)⟩⟩,⟨⟨(R Z962 u23 23),Z4704,(R Z962 u23 23),(R Z962 u23 23)⟩,⟨Z1869,(R (R Z5621 u26 26) u90 90),Z1869,Z1869⟩,⟨(R u124 Z2662 124),(R Z6869 u40 40),(R u124 Z2662 124),(R u124 Z2662 124)⟩,⟨Z3415,(R (R Z7816 u64 64) u95 95),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3688,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u70 Z1135 70),Z5199,(R u70 Z1135 70),(R u70 Z1135 70)⟩,⟨Z2155,Z5781,Z2155,Z2155⟩,⟨Z2841,(R Z7340 u16 16),Z2841,Z2841⟩⟩,⟨⟨(R u87 Z343 87),(R (R Z4062 u22 22) u76 76),(R u87 Z343 87),(R u87 Z343 87)⟩,⟨Z1390,(R (R Z5348 u26 26) u90 90),Z1390,Z1390⟩,⟨(R u109 Z2324 109),Z6416,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u107 Z3042 107),(R (R Z7467 u64 64) u95 95),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R u78 (R u70 Z711 70) 78),(R (R Z4448 u26 26) u90 90),(R u78 (R u70 Z711 70) 78),(R u78 (R u70 Z711 70) 78)⟩,⟨Z1670,(R Z5477 u22 22),Z1670,Z1670⟩,⟨(R u113 Z2521 113),(R (R Z6773 u16 16) u40 40),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3237,(R Z7675 u40 40),Z3237,Z3237⟩⟩,⟨⟨Z996,(R Z4944 u76 76),Z996,Z996⟩,⟨Z1887,(R (R Z5641 u26 26) u90 90),Z1887,Z1887⟩,⟨(R u49 Z2694 49),(R (R Z7067 u16 16) u64 64),(R u49 Z2694 49),(R u49 Z2694 49)⟩,⟨Z3491,(R (R Z7841 u40 40) u64 64),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3764,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R u87 Z1196 87) u95 95),(R (R Z5237 u26 26) u90 90),(R (R u87 Z1196 87) u95 95),(R (R u87 Z1196 87) u95 95)⟩,⟨(R u43 Z2224 43),Z5972,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z2878,(R Z7367 u16 16),Z2878,Z2878⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4204 u26 26) u90 90),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R (R Z1435 u26 26) u60 60),Z5377,(R (R Z1435 u26 26) u60 60),(R (R Z1435 u26 26) u60 60)⟩,⟨(R u109 Z2361 109),Z6482,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R u124 Z3098 124),(R Z7511 u64 64),(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨(R Z776 u95 95),Z4508,(R Z776 u95 95),(R Z776 u95 95)⟩,⟨Z1754,(R Z5505 u22 22),Z1754,Z1754⟩,⟨(R u113 Z2553 113),Z6796,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨(R u124 Z3301 124),(R Z7762 u64 64),(R u124 Z3301 124),(R u124 Z3301 124)⟩⟩,⟨⟨Z1015,(R (R Z4965 u22 22) u76 76),Z1015,Z1015⟩,⟨(R (R Z1969 u6 6) u40 40),(R Z5662 u29 29),(R (R Z1969 u6 6) u40 40),(R (R Z1969 u6 6) u40 40)⟩,⟨Z2746,(R Z7172 u64 64),Z2746,Z2746⟩,Z3525⟩⟩,⟨⟨⟨Z183,Z3817,Z183,Z183⟩,⟨(R u87 Z1236 87),(R Z5259 u29 29),(R u87 Z1236 87),(R u87 Z1236 87)⟩,⟨Z2242,(R Z6166 u64 64),Z2242,Z2242⟩,⟨Z2916,(R (R (R Z7387 u16 16) u40 40) u64 64),Z2916,Z2916⟩⟩,⟨⟨(R u43 Z522 43),Z4308,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1519,Z5410,Z1519,Z1519⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z6626 u64 64) u95 95),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨(R u109 Z3143 109),(R Z7599 u40 40),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R Z906 u22 22),Z4576,(R Z906 u22 22),(R Z906 u22 22)⟩,⟨(R u43 Z1789 43),(R (R (R Z5602 u26 26) u29 29) u90 90),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2605 113),Z6841,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3325,Z7787,Z3325,Z3325⟩⟩,⟨⟨Z1031,(R Z4997 u76 76),Z1031,Z1031⟩,⟨(R Z2020 u40 40),(R Z5710 u29 29),(R Z2020 u40 40),(R Z2020 u40 40)⟩,⟨Z2781,(R Z7277 u64 64),Z2781,Z2781⟩,Z3598⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32379 ok32379)
