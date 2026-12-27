import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1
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
private def s36888 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3162371) (lf 57349) (lf 57349)) (node (lf 12550627475) (lf 113259361976336) (lf 12550627475) (lf 12550627475)) (node (lf 93696104730988573316399126) (lf 792721504474628104) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 14564368537) (lf 936842191719497770) (lf 14564368537) (lf 14564368537))) (node (node (lf 79791760605864921497911300) (lf 3440943) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 127005875298439) (lf 1117009263874179100) (lf 127005875298439) (lf 127005875298439)) (node (lf 12819325111) (lf 9002677717688710758412) (lf 12819325111) (lf 12819325111)) (node (lf 1990851) (lf 6936777502612443775012) (lf 1990851) (lf 1990851))) (node (node (lf 43433863667727) (lf 3473761) (lf 43433863667727) (lf 43433863667727)) (node (lf 33538393350187) (lf 12482871354) (lf 33538393350187) (lf 33538393350187)) (node (lf 1663051) (lf 8781695091172493295628) (lf 1663051) (lf 1663051)) (node (lf 9150666052578913616040) (lf 936842186350592042) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 7748434236364146507923) (lf 13087604776) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 62125695672337) (lf 116008409301012) (lf 62125695672337) (lf 62125695672337)) (node (lf 123709085524113) (lf 765693304271880212) (lf 123709085524113) (lf 123709085524113)) (node (lf 16577880243) (lf 9003083062545895768114) (lf 16577880243) (lf 16577880243)))) (node (node (node (lf 1335443) (lf 3178765) (lf 1335443) (lf 1335443)) (node (lf 88521357615247) (lf 92369177608216) (lf 88521357615247) (lf 88521357615247)) (node (lf 66524279136297) (lf 6567788562548890320904) (lf 66524279136297) (lf 66524279136297)) (node (lf 614427) (lf 97867273175090) (lf 614427) (lf 614427))) (node (node (lf 110512261177481) (lf 3424567) (lf 110512261177481) (lf 110512261177481)) (node (lf 57727112241161) (lf 1080956277062221864) (lf 57727112241161) (lf 57727112241161)) (node (lf 97926681115941660810297348) (lf 738667308461096972) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15638241445) (lf 7010609514903689986084) (lf 15638241445) (lf 15638241445))) (node (node (lf 1187857) (lf 3260781) (lf 1187857) (lf 1187857)) (node (lf 59927477723173) (lf 16643981388) (lf 59927477723173) (lf 59927477723173)) (node (lf 1695823) (lf 738668407972724750) (lf 1695823) (lf 1695823)) (node (lf 13429734148748914294828) (lf 801737494453698608) (lf 13429734148748914294828) (lf 13429734148748914294828))) (node (node (lf 116558434312324) (lf 1080971125435793466) (lf 116558434312324) (lf 116558434312324)) (node (lf 131953274978448) (lf 1098994318561935396) (lf 131953274978448) (lf 131953274978448)) (node (lf 1744981) (lf 801722104780570644) (lf 1744981) (lf 1744981)) (node (lf 8121147447) (lf 134148204101688) (lf 8121147447) (lf 8121147447)))) (node (node (node (lf 13221568645) (lf 3424537) (lf 13221568645) (lf 13221568645)) (node (lf 88521290481808) (lf 1116976278525280280) (lf 88521290481808) (lf 88521290481808)) (node (lf 94902964506261946789871642) (lf 846751500763332616) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 6241755165) (lf 936856485370658884) (lf 6241755165) (lf 6241755165))) (node (node (lf 11476787339) (lf 3293511) (lf 11476787339) (lf 11476787339)) (node (lf 128104447402121) (lf 8855446054063609479208) (lf 128104447402121) (lf 128104447402121)) (node (lf 15503794375) (lf 6567833600744187363340) (lf 15503794375) (lf 15503794375)) (node (lf 16577781927) (lf 792724797640802342) (lf 16577781927) (lf 16577781927))) (node (node (lf 88520417992845) (lf 3187075) (lf 88520417992845) (lf 88520417992845)) (node (lf 846771849111306380) (lf 8855365006862502707272) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1071971074416656526) (lf 7231970431693979353102) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 1974385) (lf 846773494217146416) (lf 1974385) (lf 1974385))) (node (node (lf 6715326495144419672198) (lf 15033983072) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 3825623061) (lf 116010422566962) (lf 3825623061) (lf 3825623061)) (node (lf 974937) (lf 9002947938064399990804) (lf 974937) (lf 974937)) (node (lf 8121131113) (lf 1071960072790048828) (lf 8121131113) (lf 8121131113)))) (node (node (node (lf 10134610055) (lf 3178789) (lf 10134610055) (lf 10134610055)) (node (lf 125905692598437) (lf 1116992771199516700) (lf 125905692598437) (lf 125905692598437)) (node (lf 846779546229620890) (lf 9002947931467330224136) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 123709555343520) (lf 747687705345048612) (lf 123709555343520) (lf 123709555343520))) (node (node (lf 81000834017453136196747268) (lf 3375445) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 58827831894059) (lf 14227767342) (lf 58827831894059) (lf 58827831894059)) (node (lf 128106595147973) (lf 1044912086343680012) (lf 128106595147973) (lf 128106595147973)) (node (lf 132506789404873) (lf 7674692302657953431590) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 114909770817673) (lf 13087473688) (lf 114909770817673) (lf 114909770817673)) (node (lf 61027123585067) (lf 76971384438796) (lf 61027123585067) (lf 61027123585067)) (node (lf 44535388905489) (lf 87970863218708) (lf 44535388905489) (lf 44535388905489)) (node (lf 7584161873) (lf 97863783088178) (lf 7584161873) (lf 7584161873))) (node (node (lf 119307817394313) (lf 79169937702928) (lf 119307817394313) (lf 119307817394313)) (node (lf 7852236821) (lf 116012436258896) (lf 7852236821) (lf 7852236821)) (node (lf 2023575) (lf 1098968479770247204) (lf 2023575) (lf 2023575)) (lf 1999068)))) (node (node (node (node (lf 1106053) (lf 3252619) (lf 1106053) (lf 1106053)) (node (lf 10478020865789331144716) (lf 136349106503696) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 135801968418983) (lf 936836692550746120) (lf 135801968418983) (lf 135801968418983)) (node (lf 16711885001) (lf 801737501433020464) (lf 16711885001) (lf 16711885001))) (node (node (lf 84122371432583) (lf 3211569) (lf 84122371432583) (lf 84122371432583)) (node (lf 8486322021408760414342) (lf 100066161770526) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 565315) (lf 792721504743063564) (lf 565315) (lf 565315)) (node (lf 1876069) (lf 8560090981101837107236) (lf 1876069) (lf 1876069))) (node (node (lf 81605370723245044522893318) (lf 3162467) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 24741897609229) (lf 131953878499386) (lf 24741897609229) (lf 24741897609229)) (node (lf 15772246155) (lf 666610813934665742) (lf 15772246155) (lf 15772246155)) (node (lf 7449960491) (lf 7010609518202224869418) (lf 7449960491) (lf 7449960491))) (node (node (lf 1946361877) (lf 11543273516) (lf 1946361877) (lf 1946361877)) (node (lf 91882494582086001678942224) (lf 116009886548010) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 1008921229322158224) (lf 6567833605142233874452) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 7852679253) (lf 1044938474622779448) (lf 7852679253) (lf 7852679253)))) (node (node (node (lf 872488965) (lf 3326221) (lf 872488965) (lf 872488965)) (node (lf 105014166282383) (lf 10200924184) (lf 105014166282383) (lf 105014166282383)) (node (lf 8120639513) (lf 8560036922513145774088) (lf 8120639513) (lf 8120639513)) (node (lf 1810635) (lf 114359947362360) (lf 1810635) (lf 1810635))) (node (node (lf 7379454313395251101828) (lf 3359035) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 31338833158153) (lf 11274911784) (lf 31338833158153) (lf 31338833158153)) (node (lf 125907571875973) (lf 738667311950757900) (lf 125907571875973) (lf 125907571875973)) (node (lf 1099005867796758692) (lf 846766897147379748) (lf 1099005867796758692) (lf 1099005867796758692))) (node (node (lf 26939175854089) (lf 3211631) (lf 26939175854089) (lf 26939175854089)) (node (lf 103915728511147) (lf 136353267253326) (lf 103915728511147) (lf 103915728511147)) (node (lf 100949364644900102929465358) (lf 747675607227482126) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 62129856700463) (lf 8781451916583824146480) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 3691175955) (lf 1335372) (lf 3691175955) (lf 3691175955)) (node (lf 3691405331) (lf 950357389318963242) (lf 3691405331) (lf 3691405331)) (node (lf 102762974726248130400632852) (lf 882786895388934164) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16712130803) (lf 855787290541670460) (lf 16712130803) (lf 16712130803)))) (node (node (node (lf 11074183301) (lf 3375389) (lf 11074183301) (lf 11074183301)) (node (lf 303139) (lf 10603446300) (lf 303139) (lf 303139)) (node (lf 105016045559987) (lf 1098953083654176776) (lf 105016045559987) (lf 105016045559987)) (node (lf 794719) (lf 1044949473497514064) (lf 794719) (lf 794719))) (node (node (lf 7453250302387237781643) (lf 3457353) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 128104984289417) (lf 109962706092076) (lf 128104984289417) (lf 128104984289417)) (node (lf 57729259987013) (lf 8560081960708442816524) (lf 57729259987013) (lf 57729259987013)) (node (lf 66527500738633) (lf 801731996895559718) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 97316511015049) (lf 3244417) (lf 97316511015049) (lf 97316511015049)) (node (lf 26941189349391) (lf 1080977167783411788) (lf 26941189349391) (lf 26941189349391)) (node (lf 44535523156041) (lf 8781496933888400261134) (lf 44535523156041) (lf 44535523156041)) (node (lf 62129856946225) (lf 882802291236175920) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 10330428896601853558792) (lf 16644595832) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 7852236851) (lf 116010422992946) (lf 7852236851) (lf 7852236851)) (node (lf 581655) (lf 1098959680724369428) (lf 581655) (lf 581655)) (node (lf 113643491687329514818043960) (lf 8781587035567761784900) (lf 113643491687329514818043960) (lf 113643491687329514818043960)))) (node (node (node (lf 13356032135) (lf 3326245) (lf 13356032135) (lf 13356032135)) (node (lf 8412490009117514285188) (lf 13825064988) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 4094124061) (lf 6567680478356856487948) (lf 4094124061) (lf 4094124061)) (node (lf 106994141370981130044981282) (lf 6936741473815424745508) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 774698310208405636) (lf 3490133) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 90068884532266470469812234) (lf 1080987063388209198) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 128107132035269) (lf 7231970430594467725324) (lf 128107132035269) (lf 128107132035269)) (node (lf 132506789388489) (lf 8560226090190170095654) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 7674566190327676371080) (lf 13086851100) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 61026049777679) (lf 950373879980359692) (lf 61026049777679) (lf 61026049777679)) (node (lf 62128917192777) (lf 6567779561946705330196) (lf 62128917192777) (lf 62128917192777)) (node (lf 132507192074417) (lf 846774593728774194) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 972861642219094152) (lf 92368640737296) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 11363716799950966112276) (lf 6493884492663606050824) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 5973385289) (lf 91270202982438) (lf 5973385289) (lf 5973385289)) (lf 16376365244)))) (node (node (node (node (lf 1597573) (lf 3350935) (lf 1597573) (lf 1597573)) (node (lf 85837127663780156267462668) (lf 1080943082922934288) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1107989974220161190) (lf 6125057697579801018376) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 778333) (lf 936845490254381104) (lf 778333) (lf 778333))) (node (node (lf 110511187370119) (lf 3326257) (lf 110511187370119) (lf 110511187370119)) (node (lf 31338833174565) (lf 10603823134) (lf 31338833174565) (lf 31338833174565)) (node (lf 1663171) (lf 882793497290637324) (lf 1663171) (lf 1663171)) (node (lf 7047258149) (lf 846766893926121508) (lf 7047258149) (lf 7047258149))) (node (node (lf 113809185431687) (lf 3178857) (lf 113809185431687) (lf 113809185431687)) (node (lf 59926403964941) (lf 116561655005256) (lf 59926403964941) (lf 59926403964941)) (node (lf 59928820162629) (lf 792721504877281294) (lf 59928820162629) (lf 59928820162629)) (node (lf 130857655943338) (lf 846770195682263082) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 5704491029) (lf 109964249595950) (lf 5704491029) (lf 5704491029)) (node (lf 97318390276241) (lf 116011631378500) (lf 97318390276241) (lf 97318390276241)) (node (lf 1080987069898621072) (lf 7674638249566820237332) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 16712114419) (lf 1098982770468175928) (lf 16712114419) (lf 16712114419)))) (node (node (node (lf 2483134469) (lf 3375377) (lf 2483134469) (lf 2483134469)) (node (lf 855771900802187414) (lf 10201169944) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 34638710399027) (lf 792708304966385672) (lf 34638710399027) (lf 34638710399027)) (node (lf 1663131) (lf 134151156957240) (lf 1663131) (lf 1663131))) (node (node (lf 1006739467) (lf 3162431) (lf 1006739467) (lf 1006739467)) (node (lf 57728186064937) (lf 131952670539816) (lf 57728186064937) (lf 57728186064937)) (node (lf 8412670170696942895236) (lf 6494019602851450667020) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7449927719) (lf 936838889694953508) (lf 7449927719) (lf 7449927719))) (node (node (lf 44531361882121) (lf 3252619) (lf 44531361882121) (lf 44531361882121)) (node (lf 103915460059277) (lf 131956428636256) (lf 103915460059277) (lf 103915460059277)) (node (lf 114912858300559) (lf 6936768483318561112078) (lf 114912858300559) (lf 114912858300559)) (node (lf 16175194347) (lf 1044931877552980016) (lf 16175194347) (lf 16175194347))) (node (node (lf 10671562903) (lf 13826023502) (lf 10671562903) (lf 10671562903)) (node (lf 133603213631667) (lf 1044928579018317866) (lf 133603213631667) (lf 133603213631667)) (node (lf 134705007206549) (lf 1071938082557067284) (lf 134705007206549) (lf 134705007206549)) (node (lf 2023667) (lf 882808888305942588) (lf 2023667) (lf 2023667)))) (node (node (node (lf 1105927) (lf 3490077) (lf 1105927) (lf 1105927)) (node (lf 1351843) (lf 1080956277062172700) (lf 1351843) (lf 1351843)) (node (lf 103916399648923) (lf 8560136001704948105224) (lf 103916399648923) (lf 103916399648923)) (node (lf 6510288977) (lf 1099005863165591656) (lf 6510288977) (lf 6510288977))) (node (node (lf 24740957921293) (lf 3457357) (lf 24740957921293) (lf 24740957921293)) (node (lf 1044928033423917192) (lf 123156845821996) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 44535120437257) (lf 6936777489418304241676) (lf 44535120437257) (lf 44535120437257)) (node (lf 66527500509225) (lf 846767993437749286) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 114910844559503) (lf 10939924496) (lf 114910844559503) (lf 114910844559503)) (node (lf 61026184060967) (lf 950352988990685192) (lf 61026184060967) (lf 61026184060967)) (node (lf 53331750412361) (lf 765699907515662356) (lf 53331750412361) (lf 53331750412361)) (node (lf 7584211025) (lf 1044931877821808688) (lf 7584211025) (lf 7584211025))) (node (node (lf 10330573028832560988168) (lf 113262784528460) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 4094107685) (lf 127557509644344) (lf 4094107685) (lf 4094107685)) (node (lf 1777863) (lf 801730904363253796) (lf 1777863) (lf 1777863)) (node (lf 136905708437736) (lf 8781695128555888640080) (lf 136905708437736) (lf 136905708437736)))) (node (node (node (lf 40133852209159) (lf 3309863) (lf 40133852209159) (lf 40133852209159)) (node (lf 30239724216359) (lf 16643981340) (lf 30239724216359) (lf 30239724216359)) (node (lf 12685099180) (lf 6051198665889813790732) (lf 12685099180) (lf 12685099180)) (node (lf 1876163) (lf 9002776810074652622884) (lf 1876163) (lf 1876163))) (node (node (lf 94567463469188) (lf 3473751) (lf 94567463469188) (lf 94567463469188)) (node (lf 129204227498123) (lf 109963377180726) (lf 129204227498123) (lf 129204227498123)) (node (lf 128107668971721) (lf 8781496932788888633356) (lf 128107668971721) (lf 128107668971721)) (node (lf 136905372803241) (lf 6936768498711723900970) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 1204243) (lf 107212987285534) (lf 1204243) (lf 1204243)) (node (lf 91277957943850287122137102) (lf 116008006647822) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 101553901283135817486237712) (lf 738671709997269012) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 132507124957360) (lf 8560172053591711318066) (lf 132507124957360) (lf 132507124957360))) (node (node (lf 2080612379) (lf 8855193839290336739344) (lf 2080612379) (lf 2080612379)) (node (lf 31339772796967) (lf 720654014831771656) (lf 31339772796967) (lf 31339772796967)) (node (lf 8120967257) (lf 1044926383753330726) (lf 8120967257) (lf 8120967257)) (lf 1949886)))) (node (node (node (node (lf 1597575) (lf 3211529) (lf 1597575) (lf 1597575)) (node (lf 10551960982613777399830) (lf 8855446040869469945872) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 3825655849) (lf 6936714436824497684488) (lf 3825655849) (lf 3825655849)) (node (lf 778267) (lf 97867272749106) (lf 778267) (lf 778267))) (node (node (lf 110510650499205) (lf 3506485) (lf 110510650499205) (lf 110510650499205)) (node (lf 26940786663433) (lf 131951999451166) (lf 26940786663433) (lf 26940786663433)) (node (lf 42336097181701) (lf 1071944681640542220) (lf 42336097181701) (lf 42336097181701)) (node (lf 7852564549) (lf 1044925280483213348) (lf 7852564549) (lf 7852564549))) (node (node (lf 7600770206283894702214) (lf 3342697) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 33538393350157) (lf 13825065036) (lf 33538393350157) (lf 33538393350157)) (node (lf 100344827939109294114947140) (lf 882793497424855054) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 13429734148749317144620) (lf 9002947950159027896362) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 954846693886673028) (lf 12483584058) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 97318323159184) (lf 950357388916310052) (lf 97318323159184) (lf 97318323159184)) (node (lf 1745107) (lf 9002803822876323872788) (lf 1745107) (lf 1745107)) (node (lf 16443547861) (lf 1098992666072973368) (lf 16443547861) (lf 16443547861)))) (node (node (node (lf 4630814725) (lf 3522833) (lf 4630814725) (lf 4630814725)) (node (lf 88521357598865) (lf 131951596797976) (lf 88521357598865) (lf 88521357598865)) (node (lf 33539064422427) (lf 6936777487219280986120) (lf 33539064422427) (lf 33539064422427)) (node (lf 6510321741) (lf 1044938478381236284) (lf 6510321741) (lf 6510321741))) (node (node (lf 10403029131) (lf 3195205) (lf 10403029131) (lf 10403029131)) (node (lf 92919941079177) (lf 1080956277062467624) (lf 92919941079177) (lf 92919941079177)) (node (lf 6912811079) (lf 7010528436916257636364) (lf 6912811079) (lf 6912811079)) (node (lf 15638257831) (lf 6494019617145101828134) (lf 15638257831) (lf 15638257831))) (node (node (lf 10035389090457605750796) (lf 3424633) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 103915460010125) (lf 1008916274136842312) (lf 103915460010125) (lf 103915460010125)) (node (lf 131405532717199) (lf 846754799298215950) (lf 131405532717199) (lf 131405532717199)) (node (lf 16175194319) (lf 7010609521500759752752) (lf 16175194319) (lf 16175194319))) (node (node (lf 12282159251) (lf 14228676692) (lf 12282159251) (lf 12282159251)) (node (lf 1089973376418857106) (lf 116010288349232) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 9003002018649834406036) (lf 846758101054357524) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16577781943) (lf 8781587031169715273788) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 9597689991) (lf 3440927) (lf 9597689991) (lf 9597689991)) (node (lf 1351717) (lf 5100650524) (lf 1351717) (lf 1351717)) (node (lf 102816351084699) (lf 7674728314962298044424) (lf 102816351084699) (lf 102816351084699)) (node (lf 123709823844560) (lf 747687701855387684) (lf 123709823844560) (lf 123709823844560))) (node (node (lf 42334217805837) (lf 3457359) (lf 42334217805837) (lf 42334217805837)) (node (lf 32438747504683) (lf 12482723886) (lf 32438747504683) (lf 32438747504683)) (node (lf 99135164195684672269221896) (lf 846753699786588172) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 108807751456828358694338600) (lf 91266713321510) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 97317584773261) (lf 107212048007184) (lf 97317584773261) (lf 97317584773261)) (node (lf 34637770743847) (lf 116009215295500) (lf 34637770743847) (lf 34637770743847)) (node (lf 53331750412305) (lf 846764700808478740) (lf 53331750412305) (lf 53331750412305)) (node (lf 62129722695729) (lf 846774590507515954) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 88520954929289) (lf 83572547584016) (lf 88520954929289) (lf 88520954929289)) (node (lf 7852204069) (lf 116011094081596) (lf 7852204069) (lf 7852204069)) (node (lf 2023635) (lf 936838893184614436) (lf 2023635) (lf 2023635)) (lf 136905574121688))) (node (node (node (lf 40134926016521) (lf 3244331) (lf 40134926016521) (lf 40134926016521)) (node (lf 88859811120685952419553314) (lf 131948912148508) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 34638576082975) (lf 666609714423037964) (lf 34638576082975) (lf 34638576082975)) (node (lf 1892547) (lf 8560081973902582349860) (lf 1892547) (lf 1892547))) (node (node (lf 43431850270727) (lf 3318163) (lf 43431850270727) (lf 43431850270727)) (node (lf 8633913990596238000266) (lf 123157516910646) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 8560226109437932765320) (lf 882782500026875916) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 9150666052579048063144) (lf 801734199408476202) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 10403094675) (lf 107212987531294) (lf 10403094675) (lf 10403094675)) (node (lf 62125695688745) (lf 116009215361044) (lf 62125695688745) (lf 62125695688745)) (node (lf 132506252353743) (lf 747678905762365460) (lf 132506252353743) (lf 132506252353743)) (node (lf 1990771) (lf 8781695112063214223410) (lf 1990771) (lf 1990771))) (node (node (lf 3959676955) (lf 100065222246416) (lf 3959676955) (lf 3959676955)) (node (lf 93694038668630720082395158) (lf 7674512142180183867400) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 8120901657) (lf 801734202898137130) (lf 8120901657) (lf 8120901657)) (lf 25770786928))))) (node (node (node (node (node (lf 90117) (lf 3187075) (lf 90117) (lf 90117)) (node (lf 12550627467) (lf 116557896908816) (lf 12550627467) (lf 12550627467)) (node (lf 105015642841255) (lf 87970057486344) (lf 105015642841255) (lf 105015642841255)) (node (lf 15101272265) (lf 1044928582776586282) (lf 15101272265) (lf 15101272265))) (node (node (lf 79791760605869319544422404) (lf 3457327) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 819747502366670982) (lf 92369580261406) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 12819325087) (lf 738678309214519308) (lf 12819325087) (lf 12819325087)) (node (lf 1990819) (lf 7010564478907416199204) (lf 1990819) (lf 1990819))) (node (node (lf 81604190059559036492267526) (lf 3490145) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 26941055131661) (lf 113262180548666) (lf 26941055131661) (lf 26941055131661)) (node (lf 5302231115) (lf 1098955282677858316) (lf 5302231115) (lf 5302231115)) (node (lf 1925227) (lf 1044928579018096682) (lf 1925227) (lf 1925227))) (node (node (lf 1220629) (lf 1080971124227833896) (lf 1220629) (lf 1220629)) (node (lf 62125695639569) (lf 950367283447365652) (lf 62125695639569) (lf 62125695639569)) (node (lf 132505178546321) (lf 6936741465019331723284) (lf 132505178546321) (lf 132505178546321)) (node (lf 1108019665060905138) (lf 855787287454646328) (lf 1108019665060905138) (lf 1108019665060905138)))) (node (node (node (lf 1597587) (lf 3195149) (lf 1597587) (lf 1597587)) (node (lf 105014166282395) (lf 756688305382555672) (lf 105014166282395) (lf 105014166282395)) (node (lf 66524279136281) (lf 747672308692598792) (lf 66524279136281) (lf 66524279136281)) (node (lf 1007643) (lf 1098976176351641650) (lf 1007643) (lf 1007643))) (node (node (lf 110512261243017) (lf 3506487) (lf 110512261243017) (lf 110512261243017)) (node (lf 31339370061861) (lf 100066832859176) (lf 31339370061861) (lf 31339370061861)) (node (lf 97926681115943859833552900) (lf 6936714439023520940044) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16443547845) (lf 7231970443788607258660) (lf 16443547845) (lf 16443547845))) (node (node (lf 9346855575561) (lf 3309933) (lf 9346855575561) (lf 9346855575561)) (node (lf 59926403915789) (lf 116562057658446) (lf 59926403915789) (lf 59926403915789)) (node (lf 61028331806735) (lf 6936714440123032567822) (lf 61028331806735) (lf 61028331806735)) (node (lf 1957999) (lf 6936777509209513541680) (lf 1957999) (lf 1957999))) (node (node (lf 1237015) (lf 13423108168) (lf 1237015) (lf 1237015)) (node (lf 1080961228892078224) (lf 950352991003951142) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 64327135043605) (lf 9002812830075578630164) (lf 64327135043605) (lf 64327135043605)) (node (lf 7986896951) (lf 7231979464182001549372) (lf 7986896951) (lf 7986896951)))) (node (node (node (lf 10000375941) (lf 3473689) (lf 10000375941) (lf 10000375941)) (node (lf 123156108132504) (lf 8265096191712208519192) (lf 123156108132504) (lf 123156108132504)) (node (lf 94905178124558541550665770) (lf 936823494652919816) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 15101305045) (lf 1044942876427747396) (lf 15101305045) (lf 15101305045))) (node (node (lf 13624270987) (lf 3375433) (lf 13624270987) (lf 13624270987)) (node (lf 97318121808009) (lf 11543101484) (lf 97318121808009) (lf 97318121808009)) (node (lf 13490512007) (lf 792710503989641228) (lf 13490512007) (lf 13490512007)) (node (lf 15503777959) (lf 6936768496512700645414) (lf 15503777959) (lf 15503777959))) (node (node (lf 97316511015053) (lf 3219847) (lf 97316511015053) (lf 97316511015053)) (node (lf 846773498580074636) (lf 8265096218100487585864) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 1071971074416623758) (lf 7674692289463813898254) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 62129856946281) (lf 8781496952580097933360) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1253401) (lf 16107462768) (lf 1253401) (lf 1253401)) (node (lf 7852204083) (lf 950363986925699122) (lf 7852204083) (lf 7852204083)) (node (lf 729111) (lf 1044916484659019796) (lf 729111) (lf 729111)) (node (lf 8121131065) (lf 1098981670956924988) (lf 8121131065) (lf 8121131065)))) (node (node (node (lf 11208351879) (lf 3195173) (lf 11208351879) (lf 11208351879)) (node (lf 125905692565637) (lf 12482723868) (lf 125905692565637) (lf 125905692565637)) (node (lf 855786745484361882) (lf 720654015100207116) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 843877) (lf 6494019616045590200356) (lf 843877) (lf 843877))) (node (node (lf 81000834017453136398098436) (lf 3391829) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 90067113590792198824411146) (lf 15033172014) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 128107132035271) (lf 76973062160396) (lf 128107132035271) (lf 128107132035271)) (node (lf 132506789404841) (lf 8560136018197622521894) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 114910844559497) (lf 107212987154460) (lf 114910844559497) (lf 114910844559497)) (node (lf 61026049810447) (lf 116007872430092) (lf 61026049810447) (lf 61026049810447)) (node (lf 62128917192781) (lf 1098966279941685268) (lf 62128917192781) (lf 62128917192781)) (node (lf 7584161841) (lf 1071954575231483954) (lf 7584161841) (lf 7584161841))) (node (node (lf 720660063086346376) (lf 1080943082922541072) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 7852040213) (lf 134154579509356) (lf 7852040213) (lf 7852040213)) (node (lf 1108004269683425430) (lf 765703206855852070) (lf 1108004269683425430) (lf 1108004269683425430)) (lf 1999036)))) (node (node (node (node (lf 1138821) (lf 3293443) (lf 1138821) (lf 1138821)) (node (lf 10478164980977407000588) (lf 8265042144118633463824) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 105015642742935) (lf 1044923083607834632) (lf 105015642742935) (lf 105015642742935)) (node (lf 14564270233) (lf 96767761121328) (lf 14564270233) (lf 14564270233))) (node (node (lf 92918464454791) (lf 3244337) (lf 92918464454791) (lf 92918464454791)) (node (lf 1035927981061849222) (lf 102265185058846) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 581699) (lf 801728703997820940) (lf 581699) (lf 581699)) (node (lf 7315726437) (lf 801730900873592868) (lf 7315726437) (lf 7315726437))) (node (node (lf 87420906365067) (lf 3228003) (lf 87420906365067) (lf 87420906365067)) (node (lf 59926403964965) (lf 136351925076026) (lf 59926403964965) (lf 59926403964965)) (node (lf 1053955576127045770) (lf 738678309348737038) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16040943819) (lf 7231970447087142141994) (lf 16040943819) (lf 16040943819))) (node (node (lf 46731190542357) (lf 13087637548) (lf 46731190542357) (lf 46731190542357)) (node (lf 11216124826914795126800) (lf 116010423418930) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 1080978823360086160) (lf 792714902036152340) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 8121131109) (lf 103361341259832) (lf 8121131109) (lf 8121131109)))) (node (node (node (lf 1409359877) (lf 3162383) (lf 1409359877) (lf 1409359877)) (node (lf 105014032031895) (lf 100065759117336) (lf 105014032031895) (lf 105014032031895)) (node (lf 66524279021593) (lf 765686707202113544) (lf 66524279021593) (lf 66524279021593)) (node (lf 1810587) (lf 127554087092280) (lf 1810587) (lf 1810587))) (node (node (lf 7379454317793297612932) (lf 3391803) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 57728185999397) (lf 113260972589096) (lf 57728185999397) (lf 57728185999397)) (node (lf 1026937276696404162) (lf 9002749775282748817420) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 1892455) (lf 8781496945983028166692) (lf 1892455) (lf 1892455))) (node (node (lf 44531361898505) (lf 3285391) (lf 44531361898505) (lf 44531361898505)) (node (lf 97318390292621) (lf 123159530176596) (lf 97318390292621) (lf 97318390292621)) (node (lf 100949364644900102929432590) (lf 6936723447322287325198) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 13503521126143666995278) (lf 9002812845468741419056) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 3691241495) (lf 622659) (lf 3691241495) (lf 3691241495)) (node (lf 7717969971) (lf 116009885696042) (lf 7717969971) (lf 7717969971)) (node (lf 102762974708232082422267924) (lf 936830091722686484) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 2040055) (lf 8781505966376422457404) (lf 2040055) (lf 2040055)))) (node (node (node (lf 13221666949) (lf 3391773) (lf 13221666949) (lf 13221666949)) (node (lf 319523) (lf 92362064068636) (lf 319523) (lf 319523)) (node (lf 105016045559979) (lf 7010609499510527197192) (lf 105016045559979) (lf 105016045559979)) (node (lf 778319) (lf 1098992669026058320) (lf 778319) (lf 778319))) (node (node (lf 1155085) (lf 3375437) (lf 1155085) (lf 1155085)) (node (lf 792726454291169416) (lf 11543347244) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 40136939708425) (lf 792710507479302156) (lf 40136939708425) (lf 40136939708425)) (node (lf 66528037642313) (lf 6936777503711955402790) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 114908697059465) (lf 3277185) (lf 114908697059465) (lf 114908697059465)) (node (lf 61026184060971) (lf 1080987063388209228) (lf 61026184060971) (lf 61026184060971)) (node (lf 53331750412365) (lf 8781695092272004923406) (lf 53331750412365) (lf 53331750412365)) (node (lf 7584211049) (lf 8781532981377116962864) (lf 7584211049) (lf 7584211049))) (node (node (lf 10330573011789929414664) (lf 109964249628744) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 3422855189) (lf 1098994319501459506) (lf 3422855189) (lf 3422855189)) (node (lf 974871) (lf 747687708834709540) (lf 974871) (lf 974871)) (node (lf 136905775554793) (lf 9002947964452679057476) (lf 136905775554793) (lf 136905775554793)))) (node (node (node (lf 7305658333200028598407) (lf 3162407) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1026913085091496068) (lf 14227767324) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 33539064438813) (lf 6936615359831718608908) (lf 33539064438813) (lf 33539064438813)) (node (lf 1892581) (lf 7674611236765148987428) (lf 1892581) (lf 1892581))) (node (node (lf 79174300680324) (lf 3539285) (lf 79174300680324) (lf 79174300680324)) (node (lf 90068884532267569981440010) (lf 102266795671606) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 114912455598217) (lf 7674692288364302270476) (lf 114912455598217) (lf 114912455598217)) (node (lf 132506789388457) (lf 9002947947960004640806) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 7674638247921714299016) (lf 116559171977244) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 61027123585039) (lf 116007872856076) (lf 61027123585039) (lf 61027123585039)) (node (lf 53331750363153) (lf 738671706507608084) (lf 53331750363153) (lf 53331750363153)) (node (lf 132507191877809) (lf 8781496953679609561138) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 972865490711134344) (lf 756683907336044560) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 11363716799950563344404) (lf 630578718380752904) (lf 11363716799950563344404) (lf 11363716799950563344404)) (node (lf 8120901717) (lf 846768000148668454) (lf 8120901717) (lf 8120901717)) (lf 16577847487)))) (node (node (node (node (lf 1138823) (lf 3514795) (lf 1138823) (lf 1138823)) (node (lf 10478164998020038557708) (lf 1116971880478769168) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 1107989974220161174) (lf 6493992579054663139336) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 761931) (lf 1044931881311469616) (lf 761931) (lf 761931))) (node (node (lf 110512261111943) (lf 3375413) (lf 110512261111943) (lf 110512261111943)) (node (lf 22542605918217) (lf 113260301500446) (lf 22542605918217) (lf 22542605918217)) (node (lf 1613893) (lf 936836692819181580) (lf 1613893) (lf 1613893)) (node (lf 7852630117) (lf 855774093315080228) (lf 7852630117) (lf 7852630117))) (node (node (lf 113810124972175) (lf 3211625) (lf 113810124972175) (lf 113810124972175)) (node (lf 33538393350181) (lf 123158724870216) (lf 33538393350181) (lf 33538393350181)) (node (lf 44535388872717) (lf 801728704132038670) (lf 44535388872717) (lf 44535388872717)) (node (lf 62129722662989) (lf 8781496949281563050026) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 117108257235091) (lf 13086851118) (lf 117108257235091) (lf 117108257235091)) (node (lf 132503030833321) (lf 14161281132) (lf 132503030833321) (lf 132503030833321)) (node (lf 696403) (lf 8560081965106489327636) (lf 696403) (lf 696403)) (node (lf 16443662549) (lf 936856480001851448) (lf 16443662549) (lf 16443662549)))) (node (node (node (lf 4630618117) (lf 3408145) (lf 4630618117) (lf 4630618117)) (node (lf 855771900802187406) (lf 113259898847256) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 67624193466427) (lf 6936768480020026228744) (lf 67624193466427) (lf 67624193466427)) (node (lf 120960373571738) (lf 855787294031331388) (lf 120960373571738) (lf 120960373571738))) (node (node (lf 2885787659) (lf 3350935) (lf 2885787659) (lf 2885787659)) (node (lf 57727649128457) (lf 136350717116456) (lf 57727649128457) (lf 57727649128457)) (node (lf 1026937276495052932) (lf 6567806579146423091212) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16040927463) (lf 9002947946860493013028) (lf 16040927463) (lf 16040927463))) (node (node (lf 44533509398541) (lf 3277175) (lf 44533509398541) (lf 44533509398541)) (node (lf 103915728511141) (lf 136354475212896) (lf 103915728511141) (lf 103915728511141)) (node (lf 131405666967751) (lf 801718802756026382) (lf 131405666967751) (lf 131405666967751)) (node (lf 132507192090831) (lf 96764271460400) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 10268893319) (lf 14227767331) (lf 10268893319) (lf 10268893319)) (node (lf 837769598262853778) (lf 1044951123436044330) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 134704470204565) (lf 1098959680723943444) (lf 134704470204565) (lf 134704470204565)) (node (lf 16577880247) (lf 8781532987974186729532) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 1006706695) (lf 3522845) (lf 1006706695) (lf 1006706695)) (node (lf 1368227) (lf 11543085084) (lf 1368227) (lf 1368227)) (node (lf 103916399583387) (lf 846751503984590856) (lf 103916399583387) (lf 103916399583387)) (node (lf 12986944728738600517712) (lf 134151156957292) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 42333143965709) (lf 3359055) (lf 42333143965709) (lf 42333143965709)) (node (lf 1044931881915957384) (lf 131952938975276) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 57729259970569) (lf 8560090967907697573900) (lf 57729259970569) (lf 57729259970569)) (node (lf 108807751488355205487820872) (lf 882796790993584166) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 88520417976457) (lf 9664225296) (lf 88520417976457) (lf 88520417976457)) (node (lf 34637904994319) (lf 950362884595482632) (lf 34637904994319) (lf 34637904994319)) (node (lf 62127843434569) (lf 792721505279934484) (lf 62127843434569) (lf 62127843434569)) (node (lf 7584210993) (lf 8781695110963702595632) (lf 7584210993) (lf 7584210993))) (node (node (lf 10330573028832560971784) (lf 116561319460940) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 4094107669) (lf 14160855096) (lf 4094107669) (lf 4094107669)) (node (lf 2023641) (lf 90170691354660) (lf 2023641) (lf 2023641)) (node (lf 136905708437720) (lf 1098992666073202768) (lf 136905708437720) (lf 136905708437720)))) (node (node (node (lf 40133852209157) (lf 3326247) (lf 40133852209157) (lf 40133852209157)) (node (lf 30239724199943) (lf 927851479636181020) (lf 30239724199943) (lf 30239724199943)) (node (lf 1564735) (lf 6272559594774731063308) (lf 1564735) (lf 1564735)) (node (lf 1876131) (lf 6567833613938326896676) (lf 1876131) (lf 1876131))) (node (node (lf 94567664820356) (lf 3539287) (lf 94567664820356) (lf 94567664820356)) (node (lf 837764100167843978) (lf 12214435894) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 128107132035209) (lf 9002857861673805905932) (lf 128107132035209) (lf 128107132035209)) (node (lf 132506789159081) (lf 792727000153718826) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 3422724115) (lf 10940039198) (lf 3422724115) (lf 3422724115)) (node (lf 1450033) (lf 950362884998135822) (lf 1450033) (lf 1450033)) (node (lf 123709085573321) (lf 9002749779680795328532) (lf 123709085573321) (lf 123709085573321)) (node (lf 132507124760752) (lf 9002893911361545863218) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 1946378259) (lf 94567664025616) (lf 1946378259) (lf 1946378259)) (node (lf 34638441930791) (lf 6936615357632695353352) (lf 34638441930791) (lf 34638441930791)) (node (lf 6510288921) (lf 91270203408422) (lf 6510288921) (lf 6510288921)) (lf 16510730430)))) (node (node (node (node (lf 1204363) (lf 3227913) (lf 1204363) (lf 1204363)) (node (lf 10551960982613777399822) (lf 10200776728) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 3825655833) (lf 7674584199774221926408) (lf 3825655833) (lf 3825655833)) (node (lf 680011) (lf 846774597218435122) (lf 680011) (lf 680011))) (node (node (lf 92919001325701) (lf 3522869) (lf 92919001325701) (lf 92919001325701)) (node (lf 57727649128487) (lf 136350046027806) (lf 57727649128487) (lf 57727649128487)) (node (lf 55531042086981) (lf 6272631652368769122316) (lf 55531042086981) (lf 55531042086981)) (node (lf 6778560549) (lf 90167201693732) (lf 6778560549) (lf 6778560549))) (node (node (lf 927820697673220230) (lf 3178861) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 59927477755949) (lf 14227767372) (lf 59927477755949) (lf 59927477755949)) (node (lf 100344237589254090412032012) (lf 936836692953399310) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 110016382146554406048989228) (lf 1044928579286925354) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 116558434312338) (lf 13087752250) (lf 116558434312338) (lf 116558434312338)) (node (lf 131953275011240) (lf 116009483042852) (lf 131953275011240) (lf 131953275011240)) (node (lf 1728707) (lf 801722101290909716) (lf 1728707) (lf 1728707)) (node (lf 1117027414004498644) (lf 127550597431352) (lf 1117027414004498644) (lf 1117027414004498644)))) (node (node (node (lf 9463472261) (lf 3358995) (lf 9463472261) (lf 9463472261)) (node (lf 123705863954585) (lf 136349643374616) (lf 123705863954585) (lf 123705863954585)) (node (lf 67624059232299) (lf 7674647250169005228040) (lf 67624059232299) (lf 67624059232299)) (node (lf 6510321693) (lf 103364831313980) (lf 6510321693) (lf 6510321693))) (node (node (lf 11476770955) (lf 3227973) (lf 11476770955) (lf 11476770955)) (node (lf 128104447402149) (lf 8855364989270316662824) (lf 128104447402149) (lf 128104447402149)) (node (lf 4899528711) (lf 7674611223571009454092) (lf 4899528711) (lf 4899528711)) (node (lf 16577847527) (lf 765703199876530214) (lf 16577847527) (lf 16577847527))) (node (node (lf 10035389090457605750792) (lf 3449251) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 846773498580123812) (lf 1080973869248512072) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 131405532684431) (lf 936826793187803150) (lf 131405532684431) (lf 131405532684431)) (node (lf 16040943823) (lf 7231970450385677025328) (lf 16040943823) (lf 16040943823))) (node (node (lf 10671546503) (lf 15033172003) (lf 10671546503) (lf 10671546503)) (node (lf 8929061901273685835922) (lf 950362887279837232) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 9003002017000365523092) (lf 9002857866071852417044) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2039929) (lf 1044938474891575356) (lf 2039929) (lf 2039929)))) (node (node (node (lf 10134560903) (lf 3473695) (lf 10134560903) (lf 10134560903)) (node (lf 3020234789) (lf 131948911902748) (lf 3020234789) (lf 3020234789)) (node (lf 855787295844221098) (lf 8560226073697495678984) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 1013430876934635680) (lf 6936723459416915230756) (lf 1013430876934635680) (lf 1013430876934635680))) (node (node (lf 81000833945388945089052676) (lf 3490127) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 25841543503883) (lf 13422362670) (lf 25841543503883) (lf 25841543503883)) (node (lf 99135754527527676485877768) (lf 855760899175546892) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 108807751488355205487591464) (lf 1098969576328593446) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 114909770817677) (lf 10200834072) (lf 114909770817677) (lf 114909770817677)) (node (lf 25841409253391) (lf 950349690724188172) (lf 25841409253391) (lf 25841409253391)) (node (lf 62127843434513) (lf 882793497827508244) (lf 62127843434513) (lf 62127843434513)) (node (lf 7584194641) (lf 855781789896474674) (lf 7584194641) (lf 7584194641))) (node (node (lf 88520954912905) (lf 756683904920027152) (lf 88520954912905) (lf 88520954912905)) (node (lf 7852204053) (lf 950373883738456132) (lf 7852204053) (lf 7852204053)) (node (lf 1728663) (lf 1044925284241702948) (lf 1728663) (lf 1728663)) (lf 8255332411))) (node (node (node (lf 40134926082057) (lf 3309867) (lf 40134926082057) (lf 40134926082057)) (node (lf 88859811084653856798556166) (lf 136347495530524) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 34638307647519) (lf 6936642381429482881036) (lf 34638307647519) (lf 34638307647519)) (node (lf 1990891) (lf 792723701618835492) (lf 1990891) (lf 1990891))) (node (node (lf 25840603766799) (lf 3375457) (lf 25840603766799) (lf 25840603766799)) (node (lf 1053944578863022218) (lf 131953610063926) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 8560262138234951729288) (lf 936825695555420172) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 8855486620552901755048) (lf 9002812842170206535722) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 12013707411) (lf 954870333990141982) (lf 12013707411) (lf 12013707411)) (node (lf 62125695688721) (lf 950352989795991572) (lf 62125695688721) (lf 62125695688721)) (node (lf 123709085573265) (lf 6936723450620822208532) (lf 123709085573265) (lf 123709085573265)) (node (lf 8255365235) (lf 9003056040948131495986) (lf 8255365235) (lf 8255365235))) (node (node (lf 10671579283) (lf 102264245534736) (lf 10671579283) (lf 10671579283)) (node (lf 93696104730989123407855654) (lf 738678308946083848) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 15101272277) (lf 93469226237994) (lf 15101272277) (lf 15101272277)) (lf 25770786912))))) (node (node (node (node (node (lf 90119) (lf 3195139) (lf 90119) (lf 90119)) (node (lf 837756402512576650) (lf 123154966773776) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 105015642841239) (lf 846764700003172360) (lf 105015642841239) (lf 105015642841239)) (node (lf 16711950553) (lf 93469226663978) (lf 16711950553) (lf 16711950553))) (node (node (lf 79791760605869320014209030) (lf 3506479) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 1035927981128999074) (lf 94568603549726) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 12819292319) (lf 747685508469276684) (lf 12819292319) (lf 12819292319)) (node (lf 1597603) (lf 7231925407792333471780) (lf 1597603) (lf 1597603))) (node (node (lf 81605370651179753903570950) (lf 3514795) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 59926672416811) (lf 116560715481146) (lf 59926672416811) (lf 59926672416811)) (node (lf 15772278987) (lf 720657313769357326) (lf 15772278987) (lf 15772278987)) (node (lf 7449976939) (lf 93465736577066) (lf 7449976939) (lf 7449976939))) (node (node (lf 46730922074131) (lf 11543085091) (lf 46730922074131) (lf 46730922074131)) (node (lf 11215841098488869093392) (lf 116008409726996) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 132506252353681) (lf 765693307761541140) (lf 132506252353681) (lf 132506252353681)) (node (lf 2007157) (lf 882808885621522488) (lf 2007157) (lf 2007157)))) (node (node (node (lf 7158066364012550996100) (lf 3244301) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 88521357582479) (lf 7822176175558769311768) (lf 88521357582479) (lf 88521357582479)) (node (lf 3825541145) (lf 6936723444023752441864) (lf 3825541145) (lf 3825541145)) (node (lf 104576584825608356753915930) (lf 103364830920760) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 6198790635083801870468) (lf 3522871) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 26940786647049) (lf 102265856147496) (lf 26940786647049) (lf 26940786647049)) (node (lf 125908377215173) (lf 7674584201973245181964) (lf 125908377215173) (lf 125908377215173)) (node (lf 16443547813) (lf 7674692301558441803812) (lf 16443547813) (lf 16443547813))) (node (node (lf 26939175854093) (lf 3342701) (lf 26939175854093) (lf 26939175854093)) (node (lf 59927477723149) (lf 123159127523406) (lf 59927477723149) (lf 59927477723149)) (node (lf 100949364644900102929465414) (lf 738668411462385678) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 62129856929871) (lf 8560090987698906873904) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 2080579607) (lf 13423370312) (lf 2080579607) (lf 2080579607)) (node (lf 1466419) (lf 116009617260582) (lf 1466419) (lf 1466419)) (node (lf 102762974726248130400632900) (lf 846758097833099284) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 7986798647) (lf 7674701321951836094524) (lf 7986798647) (lf 7986798647)))) (node (node (node (lf 11074117765) (lf 3490073) (lf 11074117765) (lf 11074117765)) (node (lf 123156108132496) (lf 9150539907251877609496) (lf 123156108132496) (lf 123156108132496)) (node (lf 94905178124558541550665754) (lf 1044909887320424456) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1843421) (lf 107762877825092) (lf 1843421) (lf 1843421))) (node (node (lf 11476885643) (lf 3408201) (lf 11476885643) (lf 11476885643)) (node (lf 128104984289445) (lf 100067101294636) (lf 128104984289445) (lf 128104984289445)) (node (lf 8486430125394151096454) (lf 6936768482219049484300) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1908841) (lf 8560081975002093977638) (lf 1908841) (lf 1908841))) (node (node (lf 114908697059469) (lf 3416479) (lf 114908697059469) (lf 114908697059469)) (node (lf 26941189349415) (lf 8855446071655795523656) (lf 26941189349415) (lf 26941189349415)) (node (lf 1071970524325265550) (lf 8560136005003482988558) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 7584211053) (lf 9002857881465015205936) (lf 7584211053) (lf 7584211053))) (node (node (lf 31337759301641) (lf 16107724912) (lf 31337759301641) (lf 31337759301641)) (node (lf 4094058533) (lf 950367285460631602) (lf 4094058533) (lf 4094058533)) (node (lf 974931) (lf 8781695095570539806740) (lf 974931) (lf 974931)) (node (lf 66528306077753) (lf 8560226106682844512324) (lf 66528306077753) (lf 66528306077753)))) (node (node (node (lf 13355835527) (lf 3227941) (lf 13355835527) (lf 13355835527)) (node (lf 774711505958748292) (lf 13422362652) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 1548349) (lf 6051171644292049518604) (lf 1548349) (lf 1548349)) (node (lf 876645) (lf 6567806592340562624548) (lf 876645) (lf 876645))) (node (node (lf 95117487743115) (lf 3424597) (lf 95117487743115) (lf 95117487743115)) (node (lf 90068884532267570048622626) (lf 16107044910) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 114912455614601) (lf 1098955282677432332) (lf 114912455614601) (lf 114912455614601)) (node (lf 136904835915945) (lf 846767996659007526) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 114910844690577) (lf 1335324) (lf 114910844690577) (lf 114910844690577)) (node (lf 34637770711055) (lf 950362884863918092) (lf 34637770711055) (lf 34637770711055)) (node (lf 53331750395921) (lf 6272631656766815633428) (lf 53331750395921) (lf 53331750395921)) (node (lf 7583965233) (lf 1098976173398360114) (lf 7583965233) (lf 7583965233))) (node (node (lf 7969714099905612644488) (lf 1116971880478375952) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 11363464596172407341076) (lf 5239505895649074839560) (lf 11363464596172407341076) (lf 11363464596172407341076)) (node (lf 1777753) (lf 792724804620124198) (lf 1777753) (lf 1777753)) (lf 16376365244)))) (node (node (node (node (lf 1204357) (lf 3318163) (lf 1204357) (lf 1204357)) (node (lf 10478164998020038606868) (lf 927820693310636048) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 135802505322663) (lf 87970057912328) (lf 135802505322663) (lf 135802505322663)) (node (lf 16711884953) (lf 846773497706807344) (lf 16711884953) (lf 16711884953))) (node (node (lf 110510650499207) (lf 3260721) (lf 110510650499207) (lf 110510650499207)) (node (lf 1384489) (lf 9150422816960100646942) (lf 1384489) (lf 1384489)) (node (lf 1614019) (lf 87970325921804) (lf 1614019) (lf 1614019)) (node (lf 7852597349) (lf 8781451909986754379812) (lf 7852597349) (lf 7852597349))) (node (node (lf 113809185431691) (lf 3260771) (lf 113809185431691) (lf 113809185431691)) (node (lf 33538124898317) (lf 13422395464) (lf 33538124898317) (lf 33538124898317)) (node (lf 59928551710789) (lf 747685508603494414) (lf 59928551710789) (lf 59928551710789)) (node (lf 16040943787) (lf 7674692304856976687146) (lf 16040943787) (lf 16040943787))) (node (node (lf 5704458261) (lf 1335342) (lf 5704458261) (lf 5704458261)) (node (lf 11216124826914795094032) (lf 10738098232) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 1080987069898670224) (lf 6936768486617095995412) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 8121131093) (lf 1071960072789655608) (lf 8121131093) (lf 8121131093)))) (node (node (node (lf 2483101701) (lf 3244303) (lf 2483101701) (lf 2483101701)) (node (lf 105014032031887) (lf 102264782405656) (lf 105014032031887) (lf 105014032031887)) (node (lf 11511308765289750265880) (lf 6936741458422261956616) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 1728715) (lf 10738303032) (lf 1728715) (lf 1728715))) (node (node (lf 7379454317793767399558) (lf 3440955) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 57727112224777) (lf 116559507521576) (lf 57727112224777) (lf 57727112224777)) (node (lf 954873085387358340) (lf 747674507715854348) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 7449944167) (lf 9002857874867945439268) (lf 7449944167) (lf 7449944167))) (node (node (lf 44533509398543) (lf 3342703) (lf 44533509398543) (lf 44533509398543)) (node (lf 103915460059301) (lf 131955623329876) (lf 103915460059301) (lf 103915460059301)) (node (lf 100949364644899552838074382) (lf 765690005736996878) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 13503521126143666995246) (lf 846773490995888176) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 3691175943) (lf 1597516) (lf 3691175943) (lf 3691175943)) (node (lf 63225610002451) (lf 950362886877184042) (lf 63225610002451) (lf 63225610002451)) (node (lf 134705007239381) (lf 1044916484390191124) (lf 134705007239381) (lf 134705007239381)) (node (lf 16712130791) (lf 7674728343549600366652) (lf 16712130791) (lf 16712130791)))) (node (node (node (lf 13221798021) (lf 3440925) (lf 13221798021) (lf 13221798021)) (node (lf 352291) (lf 11274616860) (lf 352291) (lf 352291)) (node (lf 105016045559963) (lf 7231970428395444469768) (lf 105016045559963) (lf 105016045559963)) (node (lf 778271) (lf 127554087125096) (lf 778271) (lf 778271))) (node (node (lf 42332338626571) (lf 3391821) (lf 42332338626571) (lf 42332338626571)) (node (lf 1044931881915957412) (lf 113261241024556) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 57729259986953) (lf 9002803818478277361676) (lf 57729259986953) (lf 57729259986953)) (node (lf 66528037642281) (lf 8560090982201348735014) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 97317584773263) (lf 878294295977984016) (lf 97317584773263) (lf 97317584773263)) (node (lf 34637904994343) (lf 8855446074954330406990) (lf 34637904994343) (lf 34637904994343)) (node (lf 62127843434573) (lf 738678309751390228) (lf 62127843434573) (lf 62127843434573)) (node (lf 62129856913489) (lf 9002893910262034235440) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 10330573028832560988180) (lf 927851487487967304) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 7852154917) (lf 116011227922488) (lf 7852154917) (lf 7852154917)) (node (lf 103367511432038938879508502) (lf 765702107344224292) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 136905641238745) (lf 1044942872938086468) (lf 136905641238745) (lf 136905641238745)))) (node (node (node (lf 1122313) (lf 3211559) (lf 1122313) (lf 1122313)) (node (lf 1026915284114751620) (lf 15033171996) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 4094009373) (lf 639588120148426764) (lf 4094009373) (lf 4094009373)) (node (lf 1925349) (lf 8560054952304818077732) (lf 1925349) (lf 1925349))) (node (node (lf 774698310208405636) (lf 3359063) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 102815948431499) (lf 8264979114614571089974) (lf 102815948431499) (lf 102815948431499)) (node (lf 128107668906181) (lf 8560136003903971360780) (lf 128107668906181) (lf 128107668906181)) (node (lf 136904835899561) (lf 6567833617236861780010) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 7674638256168252850312) (lf 116561319460892) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 91276186993368266130636814) (lf 1098994316951322636) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 62127843385361) (lf 6936714443421567451156) (lf 62127843385361) (lf 62127843385361)) (node (lf 132506789224625) (lf 9002857882564526833714) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 972865490711117960) (lf 7600815242275805528080) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 11363716799950965997588) (lf 6936606350433440595976) (lf 11363716799950965997588) (lf 11363716799950965997588)) (node (lf 5973385241) (lf 882796797167697958) (lf 5973385241) (lf 5973385241)) (lf 2015470)))) (node (node (node (node (lf 1204359) (lf 3547567) (lf 1204359) (lf 1204359)) (node (lf 1302559) (lf 8265069165716397735952) (lf 1302559) (lf 1302559)) (node (lf 1107986125593821334) (lf 6567779555349635563528) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1007709) (lf 96767761547312) (lf 1007709) (lf 1007709))) (node (node (lf 84122371432581) (lf 3391797) (lf 84122371432581) (lf 84122371432581)) (node (lf 57727112241189) (lf 116558836432926) (lf 57727112241189) (lf 57727112241189)) (node (lf 46734412161093) (lf 1044923083876270092) (lf 46734412161093) (lf 46734412161093)) (node (lf 7315693637) (lf 882795691481956388) (lf 7315693637) (lf 7315693637))) (node (node (lf 113810124955783) (lf 3228009) (lf 113810124955783) (lf 113810124955783)) (node (lf 26941055082509) (lf 131954818023496) (lf 26941055082509) (lf 26941055082509)) (node (lf 59928820162573) (lf 87970460139534) (lf 59928820162573) (lf 59928820162573)) (node (lf 62129722466349) (lf 855777394937020458) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 117108257235077) (lf 12215148598) (lf 117108257235077) (lf 117108257235077)) (node (lf 132503030833297) (lf 134154579869812) (lf 132503030833297) (lf 132503030833297)) (node (lf 942163) (lf 792714905525813268) (lf 942163) (lf 942163)) (node (lf 16712114405) (lf 107759387836472) (lf 16712114405) (lf 16712114405)))) (node (node (node (lf 2483200005) (lf 3440913) (lf 2483200005) (lf 2483200005)) (node (lf 855771900802154638) (lf 116558433779736) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 33539064487979) (lf 7674638242969750470664) (lf 33539064487979) (lf 33539064487979)) (node (lf 1810525) (lf 882808891795603516) (lf 1810525) (lf 1810525))) (node (node (lf 2885804043) (lf 3547567) (lf 2885804043) (lf 2885804043)) (node (lf 57728185999369) (lf 900812289551695912) (lf 57728185999369) (lf 57728185999369)) (node (lf 1630279) (lf 765688906225369100) (lf 1630279) (lf 1630279)) (node (lf 16577798375) (lf 1044925280752042020) (lf 16577798375) (lf 16577798375))) (node (node (lf 44533509398537) (lf 3375481) (lf 44533509398537) (lf 44533509398537)) (node (lf 97318390243469) (lf 136355548954736) (lf 97318390243469) (lf 97318390243469)) (node (lf 114912858267791) (lf 6936777490517815869454) (lf 114912858267791) (lf 114912858267791)) (node (lf 16175194343) (lf 1071953475719856176) (lf 16175194343) (lf 16175194343))) (node (node (lf 12282175639) (lf 14228414548) (lf 12282175639) (lf 12282175639)) (node (lf 1089973376620322978) (lf 116009886122026) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 9003002018649834406084) (lf 7231970434992514236436) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 2023655) (lf 8560226102284798001212) (lf 2023655) (lf 2023655)))) (node (node (node (lf 2617319431) (lf 3359007) (lf 2617319431) (lf 2617319431)) (node (lf 1400995) (lf 376860) (lf 1400995) (lf 1400995)) (node (lf 105015911276715) (lf 8781496930589865377800) (lf 105015911276715) (lf 105015911276715)) (node (lf 123709890896033) (lf 6494001601647080685604) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 42334217707533) (lf 3408207) (lf 42334217707533) (lf 42334217707533)) (node (lf 1044931881915941000) (lf 136350985551916) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 57729796874249) (lf 801717706734059532) (lf 57729796874249) (lf 57729796874249)) (node (lf 108807751488355205487820840) (lf 936839987327336486) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 97316510998665) (lf 13087408144) (lf 97316510998665) (lf 97316510998665)) (node (lf 61027123601455) (lf 950373879711924232) (lf 61027123601455) (lf 61027123601455)) (node (lf 44535523123217) (lf 801728704534691860) (lf 44535523123217) (lf 44535523123217)) (node (lf 7584194665) (lf 1071953475720282160) (lf 7584194665) (lf 7584194665))) (node (node (lf 88520954929301) (lf 131954482479180) (lf 88520954929301) (lf 88520954929301)) (node (lf 7852236857) (lf 134154579509304) (lf 7852236857) (lf 7852236857)) (node (lf 1777815) (lf 846766900637040676) (lf 1777815) (lf 1777815)) (node (lf 1121531563521933528) (lf 1071984262045859944) (lf 1121531563521933528) (lf 1121531563521933528)))) (node (node (node (lf 22541666230281) (lf 3162411) (lf 22541666230281) (lf 22541666230281)) (node (lf 56628540203047) (lf 1080973869248479260) (lf 56628540203047) (lf 56628540203047)) (node (lf 34638576148527) (lf 6493920523659648335884) (lf 34638576148527) (lf 34638576148527)) (node (lf 1925351) (lf 792723698129174564) (lf 1925351) (lf 1925351))) (node (node (lf 1171471) (lf 3359067) (lf 1171471) (lf 1171471)) (node (lf 1053944578930204834) (lf 113261912113206) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 8560262142083443769540) (lf 855760902262603788) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 136904835670185) (lf 9002803834970951778346) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 82814444134824463330082835) (lf 13087522846) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 26941189365777) (lf 1044913185855528974) (lf 26941189365777) (lf 26941189365777)) (node (lf 132505178595529) (lf 6494001592850987663380) (lf 132505178595529) (lf 132505178595529)) (node (lf 1085498367650955440) (lf 9002947954557074407474) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 3959660571) (lf 9664053264) (lf 3959660571) (lf 3959660571)) (node (lf 65425170178103) (lf 7674485120582419595272) (lf 65425170178103) (lf 65425170178103)) (node (lf 8120901705) (lf 1098969579281874982) (lf 8120901705) (lf 8120901705)) (lf 16510730430)))) (node (node (node (node (lf 1335435) (lf 3293449) (lf 1335435) (lf 1335435)) (node (lf 10551960982613777367054) (lf 1080947480969052184) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 8120639543) (lf 8560027915313891016712) (lf 8120639543) (lf 8120639543)) (node (lf 679963) (lf 936846589766008882) (lf 679963) (lf 679963))) (node (node (lf 92919001391241) (lf 3359031) (lf 92919001391241) (lf 92919001391241)) (node (lf 31338833174537) (lf 94569274638376) (lf 31338833174537) (lf 31338833174537)) (node (lf 46734412128261) (lf 6493992581253686394892) (lf 46734412128261) (lf 46734412128261)) (node (lf 16443580645) (lf 1071946878650089508) (lf 16443580645) (lf 16443580645))) (node (node (lf 927828394321764490) (lf 3195245) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 59926672416781) (lf 15033172044) (lf 59926672416781) (lf 59926672416781)) (node (lf 100344827939109294114947084) (lf 1044923084010487822) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 13429734148749316948012) (lf 8781695107665167712298) (lf 13429734148749316948012) (lf 13429734148749316948012))) (node (node (lf 954846693886673028) (lf 900827140340645946) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 1080961228892078224) (lf 950363985986175012) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 1990867) (lf 6936777493816350752788) (lf 1990867) (lf 1990867)) (node (lf 2023543) (lf 1071984262045827128) (lf 2023543) (lf 2023543)))) (node (node (node (lf 10000343173) (lf 3375385) (lf 10000343173) (lf 10000343173)) (node (lf 123705863954577) (lf 7822320290746845429784) (lf 123705863954577) (lf 123705863954577)) (node (lf 34638576115755) (lf 8560090965708674318344) (lf 34638576115755) (lf 34638576115755)) (node (lf 6241820749) (lf 1071960076145508412) (lf 6241820749) (lf 6241820749))) (node (node (lf 13624254603) (lf 3293509) (lf 13624254603) (lf 13624254603)) (node (lf 97318121824393) (lf 8855392010868080934952) (lf 97318121824393) (lf 97318121824393)) (node (lf 98531217785703672605851654) (lf 765688909715030028) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16040911047) (lf 6936741474914936373286) (lf 16040911047) (lf 16040911047))) (node (node (lf 10035389090457605734408) (lf 3506553) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 792728653582860428) (lf 1117002666804346952) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1071971074416656582) (lf 1098956382189060110) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 16040911055) (lf 7674692308155511570480) (lf 16040911055) (lf 16040911055))) (node (node (lf 12282224791) (lf 15033720928) (lf 12282224791) (lf 12282224791)) (node (lf 4094107699) (lf 1098994319367241776) (lf 4094107699) (lf 4094107699)) (node (lf 778329) (lf 7674728321559367811092) (lf 778329) (lf 778329)) (node (lf 66528440393785) (lf 8781695117560772362300) (lf 66528440393785) (lf 66528440393785)))) (node (node (node (lf 11208302727) (lf 3490079) (lf 11208302727) (lf 11208302727)) (node (lf 88255274378863047984037892) (lf 12214255644) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 855787295844221082) (lf 936823496532164616) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 123709823844512) (lf 7674593222366639472676) (lf 123709823844512) (lf 123709823844512))) (node (node (lf 81000834017446539126980612) (lf 3539279) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 58827026571307) (lf 622638) (lf 58827026571307) (lf 58827026571307)) (node (lf 99135754527527676485861384) (lf 882782497342423052) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 108807751488355205353373736) (lf 7010609516003201613862) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 114910844559501) (lf 10939990040) (lf 114910844559501) (lf 114910844559501)) (node (lf 61026049810471) (lf 950352989259120652) (lf 61026049810471) (lf 61026049810471)) (node (lf 53331750395977) (lf 936836693356052500) (lf 53331750395977) (lf 53331750395977)) (node (lf 7584194609) (lf 936846584397103154) (lf 7584194609) (lf 7584194609))) (node (node (lf 119307817394325) (lf 79167924437008) (lf 119307817394325) (lf 119307817394325)) (node (lf 4093943829) (lf 116011630952516) (lf 4093943829) (lf 4093943829)) (node (lf 2023623) (lf 90170691780644) (lf 2023623) (lf 2023623)) (lf 8255266875))) (node (node (node (lf 79790579942186610048679940) (lf 3326251) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 88859811120682653817520134) (lf 1008922871206674460) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1432179320012849182) (lf 7674512144379207122956) (lf 1432179320012849182) (lf 1432179320012849182)) (node (lf 1925315) (lf 9002803831672416895012) (lf 1925315) (lf 1925315))) (node (node (lf 43432789811215) (lf 3408225) (lf 43432789811215) (lf 43432789811215)) (node (lf 1417261) (lf 136351656640566) (lf 1417261) (lf 1417261)) (node (lf 8560262142083443769480) (lf 9002947933666353479692) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 9150634525732254580904) (lf 846770192461004842) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 12013723795) (lf 1080971123556745246) (lf 12013723795) (lf 12013723795)) (node (lf 26941055115281) (lf 950356288330924052) (lf 26941055115281) (lf 26941055115281)) (node (lf 132505178595473) (lf 6494019607249497178132) (lf 132505178595473) (lf 132505178595473)) (node (lf 16577896691) (lf 1071954575231909938) (lf 16577896691) (lf 16577896691))) (node (node (lf 10671579275) (lf 109960827043856) (lf 10671579275) (lf 10671579275)) (node (lf 93696104730989123407855638) (lf 747685508200841224) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14564368585) (lf 846770199171924010) (lf 14564368585) (lf 14564368585)) (lf 25770721376))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3219847) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 33537050976269) (lf 131951059927056) (lf 33537050976269) (lf 33537050976269)) (node (lf 100617327796375) (lf 882793497022201864) (lf 100617327796375) (lf 100617327796375)) (node (lf 15101272217) (lf 1098971778305130538) (lf 15101272217) (lf 15101272217))) (node (node (lf 79791760605869320014209028) (lf 3178801) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 1035920284480454790) (lf 10603577374) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 105015844192414) (lf 765699906978791436) (lf 105015844192414) (lf 105015844192414)) (node (lf 8929278100447367282850) (lf 7674647265562168016932) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 81605370723237347941498886) (lf 3539297) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 33538124898341) (lf 123157785346106) (lf 33538124898341) (lf 33538124898341)) (node (lf 13893197963) (lf 6567707501054132387854) (lf 13893197963) (lf 13893197963)) (node (lf 7315742763) (lf 1098971775351849002) (lf 7315742763) (lf 7315742763))) (node (node (lf 5704425491) (lf 11544059948) (lf 5704425491) (lf 5704425491)) (node (lf 11216124826914795126824) (lf 116009483894820) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 1080987069898670280) (lf 9002776801278559600660) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 8121131123) (lf 936852081955274808) (lf 8121131123) (lf 8121131123)))) (node (node (node (lf 1089541) (lf 3293453) (lf 1089541) (lf 1089541)) (node (lf 105014166282391) (lf 94568200896536) (lf 105014166282391) (lf 105014166282391)) (node (lf 8120639529) (lf 7674593206973476683784) (lf 8120639529) (lf 8120639529)) (node (lf 1810643) (lf 107762877497400) (lf 1810643) (lf 1810643))) (node (node (lf 7379382255801213173892) (lf 3211577) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 57727649128485) (lf 109962437656616) (lf 57727649128485) (lf 57727649128485)) (node (lf 117111478853765) (lf 8560027917512914272268) (lf 117111478853765) (lf 117111478853765)) (node (lf 15369543845) (lf 8560136017098110894116) (lf 15369543845) (lf 15369543845))) (node (node (lf 44531361898509) (lf 3162479) (lf 44531361898509) (lf 44531361898509)) (node (lf 97318390292645) (lf 131955220676686) (lf 97318390292645) (lf 97318390292645)) (node (lf 100948774286038799349235726) (lf 6494001589552452780046) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 62129856897103) (lf 801737497943359536) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 3691192343) (lf 622627) (lf 3691192343) (lf 3691192343)) (node (lf 3959873587) (lf 950356289807319082) (lf 3959873587) (lf 3959873587)) (node (lf 102762089264516544363790356) (lf 855765297222058004) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 13798705064518622167094) (lf 8560145037491505184828) (lf 13798705064518622167094) (lf 13798705064518622167094)))) (node (node (node (lf 13221601413) (lf 3522841) (lf 13221601413) (lf 13221601413)) (node (lf 123156108083344) (lf 9150593950447406153752) (lf 123156108083344) (lf 123156108083344)) (node (lf 94905178124558541550600218) (lf 74774038904840) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1810645) (lf 1098986071956291652) (lf 1810645) (lf 1810645))) (node (node (lf 13624500363) (lf 3424585) (lf 13624500363) (lf 13624500363)) (node (lf 128104447385737) (lf 102266124582956) (lf 128104447385737) (lf 128104447385737)) (node (lf 1646665) (lf 7231916387398939181068) (lf 1646665) (lf 1646665)) (node (lf 62129454227529) (lf 9002803832771928522790) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 88520417992841) (lf 3383707) (lf 88520417992841) (lf 88520417992841)) (node (lf 34637904994347) (lf 1008919572671742028) (lf 34637904994347) (lf 34637904994347)) (node (lf 1712209) (lf 846754802519474190) (lf 1712209) (lf 1712209)) (node (lf 62129856946257) (lf 8560172052492199690288) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 31337759285257) (lf 16644333688) (lf 31337759285257) (lf 31337759285257)) (node (lf 4094058517) (lf 950373882530496562) (lf 4094058517) (lf 4094058517)) (node (lf 974919) (lf 1071938082557493268) (lf 974919) (lf 974919)) (node (lf 8121032761) (lf 936856481880997956) (lf 8121032761) (lf 8121032761)))) (node (node (node (lf 11208417415) (lf 3309861) (lf 11208417415) (lf 11208417415)) (node (lf 1026915284316102818) (lf 622620) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 4094124077) (lf 6272532573176966791180) (lf 4094124077) (lf 4094124077)) (node (lf 876647) (lf 765702100364902436) (lf 876647) (lf 876647))) (node (node (lf 95117487743109) (lf 3473749) (lf 95117487743109) (lf 95117487743109)) (node (lf 90068884478223274941366282) (lf 16643981358) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 128106595147913) (lf 7010609501709550452748) (lf 128106595147913) (lf 128106595147913)) (node (lf 136905372803301) (lf 8781496947082539794470) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 6493974569610265067656) (lf 1597468) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 61027123585063) (lf 950367282910494732) (lf 61027123585063) (lf 61027123585063)) (node (lf 62127843418129) (lf 6493992585651732906004) (lf 62127843418129) (lf 62127843418129)) (node (lf 132507192074449) (lf 8560136024794692288562) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 972865490711134356) (lf 86871082516496) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 11363716799950966112292) (lf 720652915320127496) (lf 11363716799950966112292) (lf 11363716799950966112292)) (node (lf 6510288981) (lf 801732003874881574) (lf 6510288981) (lf 6510288981)) (lf 1802428)))) (node (node (node (node (lf 1335429) (lf 3326211) (lf 1335429) (lf 1335429)) (node (lf 10478164998020038606860) (lf 1008885487811264528) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 855784546461073558) (lf 1098966279136378888) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 9150593986187708924056) (lf 882802294725836848) (lf 9150593986187708924056) (lf 9150593986187708924056))) (node (node (lf 92919001325703) (lf 3309873) (lf 92919001325703) (lf 92919001325703)) (node (lf 26940786663461) (lf 109961766567966) (lf 26940786663461) (lf 26940786663461)) (node (lf 1630403) (lf 846764700271607820) (lf 1630403) (lf 1630403)) (node (lf 7047258181) (lf 9002812838871671652388) (lf 7047258181) (lf 7047258181))) (node (node (lf 87420906365063) (lf 3309923) (lf 87420906365063) (lf 87420906365063)) (node (lf 59927477723179) (lf 113263120072776) (lf 59927477723179) (lf 59927477723179)) (node (lf 42336231399437) (lf 765699907113009166) (lf 42336231399437) (lf 42336231399437)) (node (lf 15772246187) (lf 8560136020396645777450) (lf 15772246187) (lf 15772246187))) (node (node (lf 1946329093) (lf 1597486) (lf 1946329093) (lf 1946329093)) (node (lf 11216124826914660876304) (lf 14161281080) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 8855446076609906933904) (lf 7231916391796985692180) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 7852564565) (lf 1098981670956531768) (lf 7852564565) (lf 7852564565)))) (node (node (node (lf 4630585349) (lf 3293455) (lf 4630585349) (lf 4630585349)) (node (lf 720663361889681550) (lf 109961363914776) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 1531963) (lf 7674611221371986198536) (lf 1531963) (lf 1531963)) (node (lf 1728667) (lf 130852622024760) (lf 1728667) (lf 1728667))) (node (node (lf 7379454317793767399556) (lf 3506491) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 31339370061833) (lf 123156577386536) (lf 31339370061833) (lf 31339370061833)) (node (lf 1026930679425286276) (lf 6936723446222775697420) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7047274535) (lf 8560226089090658467876) (lf 7047274535) (lf 7047274535))) (node (node (lf 26939175837705) (lf 3482023) (lf 26939175837705) (lf 26939175837705)) (node (lf 95119232770189) (lf 136353669906516) (lf 95119232770189) (lf 95119232770189)) (node (lf 131405666967755) (lf 6936741461720796839950) (lf 131405666967755) (lf 131405666967755)) (node (lf 110620845065368920025317422) (lf 936845484885475376) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 10268893331) (lf 13825761358) (lf 10268893331) (lf 10268893331)) (node (lf 102816619585683) (lf 950367284923760682) (lf 102816619585683) (lf 102816619585683)) (node (lf 134704738771093) (lf 81371108671508) (lf 134704738771093) (lf 134704738771093)) (node (lf 16712130743) (lf 8560172059089269456956) (lf 16712130743) (lf 16712130743)))) (node (node (node (lf 7231862348606289805445) (lf 3473693) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 417827) (lf 92364077334556) (lf 417827) (lf 417827)) (node (lf 103916399648939) (lf 7674692286165279014920) (lf 103916399648939) (lf 103916399648939)) (node (lf 1843297) (lf 1071984265401319528) (lf 1843297) (lf 1843297))) (node (node (lf 42333143932939) (lf 3440973) (lf 42333143932939) (lf 42333143932939)) (node (lf 8560081976655523119240) (lf 116559775957036) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 57729796874309) (lf 801717703244398604) (lf 57729796874309) (lf 57729796874309)) (node (lf 62129453998121) (lf 9002812839971183280166) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 114909770817679) (lf 9663963152) (lf 114909770817679) (lf 114909770817679)) (node (lf 26941189316623) (lf 9150593983432754987092) (lf 26941189316623) (lf 26941189316623)) (node (lf 44535523155985) (lf 747685509006147604) (lf 44535523155985) (lf 44535523155985)) (node (lf 62129856913457) (lf 9002947953457562779696) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 84628054252196339615170568) (lf 954873085252239432) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 7852154901) (lf 116012436029496) (lf 7852154901) (lf 7852154901)) (node (lf 1777875) (lf 792723705108496420) (lf 1777875) (lf 1777875)) (node (lf 1121531563521933528) (lf 1071964470836559940) (lf 1121531563521933528) (lf 1121531563521933528)))) (node (node (node (lf 40133315338247) (lf 3227943) (lf 40133315338247) (lf 40133315338247)) (node (lf 1368103) (lf 16107044892) (lf 1368103) (lf 1368103)) (node (lf 12685107373) (lf 720657313635139596) (lf 12685107373) (lf 12685107373)) (node (lf 1990885) (lf 765702103854563364) (lf 1990885) (lf 1990885))) (node (node (lf 94567664820362) (lf 3424599) (lf 94567664820362) (lf 94567664820362)) (node (lf 129205167038635) (lf 8855274924974350483510) (lf 129205167038635) (lf 129205167038635)) (node (lf 128106595131529) (lf 846753703007846412) (lf 128106595131529) (lf 128106595131529)) (node (lf 136905372803273) (lf 792726996664057898) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 7674638256168252833928) (lf 131954482479132) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 91277957943850287122169870) (lf 950352989393338382) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 62128917192721) (lf 7674584206371291693076) (lf 62128917192721) (lf 62128917192721)) (node (lf 132507124957392) (lf 9002866889763781591090) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 1269787) (lf 8264898028930557345808) (lf 1269787) (lf 1269787)) (node (lf 1499191) (lf 7674476113383164837896) (lf 1499191) (lf 1499191)) (node (lf 6510288969) (lf 936839992696242214) (lf 6510288969) (lf 6510288969)) (lf 2015422)))) (node (node (node (node (lf 1335431) (lf 3178761) (lf 1335431) (lf 1335431)) (node (lf 10551960965571011592206) (lf 8855364976076177129488) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1107989974220062870) (lf 738665109437841416) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 761883) (lf 1098975076840013872) (lf 761883) (lf 761883))) (node (node (lf 92918464454789) (lf 3424565) (lf 92918464454789) (lf 92918464454789)) (node (lf 31339370061863) (lf 123155906297886) (lf 31339370061863) (lf 31339370061863)) (node (lf 55530505183301) (lf 87970326347788) (lf 55530505183301) (lf 55530505183301)) (node (lf 7315693605) (lf 936838887815708708) (lf 7315693605) (lf 7315693605))) (node (node (lf 711647915559436422) (lf 3309929) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 59926672416805) (lf 136352864600136) (lf 59926672416805) (lf 59926672416805)) (node (lf 59928551661581) (lf 846764700405825550) (lf 59928551661581) (lf 59928551661581)) (node (lf 13429734148749317144652) (lf 936842188229836842) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 83572884127876) (lf 13087719478) (lf 83572884127876) (lf 83572884127876)) (node (lf 132503030800529) (lf 950352990869733412) (lf 132503030800529) (lf 132503030800529)) (node (lf 679955) (lf 8781442893991406600212) (lf 679955) (lf 679955)) (node (lf 16712114389) (lf 114356457701432) (lf 16712114389) (lf 16712114389)))) (node (node (node (lf 4630683653) (lf 3457297) (lf 4630683653) (lf 4630683653)) (node (lf 855771350710796430) (lf 123155503644696) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 67624059232307) (lf 8560081958509419560968) (lf 67624059232307) (lf 67624059232307)) (node (lf 6510321749) (lf 936852087324147772) (lf 6510321749) (lf 6510321749))) (node (node (lf 9597722763) (lf 3178821) (lf 9597722763) (lf 9597722763)) (node (lf 97318121824421) (lf 9150485872852442087464) (lf 97318121824421) (lf 97318121824421)) (node (lf 5302198343) (lf 6936741460621285212172) (lf 5302198343) (lf 5302198343)) (node (lf 15638257863) (lf 1098968476817391652) (lf 15638257863) (lf 15638257863))) (node (node (lf 10035389073414974177288) (lf 3408249) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 103915728511117) (lf 927851479636213832) (lf 103915728511117) (lf 103915728511117)) (node (lf 131405666967695) (lf 9002812826777043746830) (lf 131405666967695) (lf 131405666967695)) (node (lf 132507192058063) (lf 1098975073886732336) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 10671546515) (lf 14227767363) (lf 10671546515) (lf 10671546515)) (node (lf 1089971177395601554) (lf 1098994318964588586) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 8117540287063797563540) (lf 8560136008302017871892) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 2023607) (lf 936852083834486844) (lf 2023607) (lf 2023607)))) (node (node (node (lf 2617368583) (lf 3408159) (lf 2617368583) (lf 2617368583)) (node (lf 1466531) (lf 109955994992668) (lf 1466531) (lf 1466531)) (node (lf 105015911211163) (lf 7674701293364533772296) (lf 105015911211163) (lf 105015911211163)) (node (lf 123709622460577) (lf 6567788577942053109796) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 42333143932933) (lf 3440975) (lf 42333143932933) (lf 42333143932933)) (node (lf 1400875) (lf 12214255662) (lf 1400875) (lf 1400875)) (node (lf 99135754527527676485877828) (lf 9002812825677532119052) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 108807456308923179341512744) (lf 1044926379994841126) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 114908697043081) (lf 900827137522073616) (lf 114908697043081) (lf 114908697043081)) (node (lf 61026184060943) (lf 950340894631034892) (lf 61026184060943) (lf 61026184060943)) (node (lf 62128917192783) (lf 87970862792724) (lf 62128917192783) (lf 62128917192783)) (node (lf 62129722695761) (lf 1098975073887158320) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 84122774184073) (lf 1080980471888609364) (lf 84122774184073) (lf 84122774184073)) (node (lf 3825508373) (lf 1044951124644003900) (lf 3825508373) (lf 3825508373)) (node (lf 1728711) (lf 882795697656070180) (lf 1728711) (lf 1728711)) (lf 136905708339416))) (node (node (node (lf 40133852274697) (lf 3195179) (lf 40133852274697) (lf 40133852274697)) (node (lf 88858040197222780681601030) (lf 116553870311452) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 34638576148511) (lf 6567707499954620760076) (lf 34638576148511) (lf 34638576148511)) (node (lf 1990887) (lf 6936768495413189017636) (lf 1990887) (lf 1990887))) (node (node (lf 43431850270731) (lf 3391835) (lf 43431850270731) (lf 43431850270731)) (node (lf 1053936882281627786) (lf 116560447045686) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 7969930299079227113608) (lf 7674728317161321299980) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 9150666052579048063176) (lf 801734195918815274) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 10134659219) (lf 900827138461597726) (lf 10134659219) (lf 10134659219)) (node (lf 26941189333009) (lf 1044951121556996110) (lf 26941189333009) (lf 26941189333009)) (node (lf 114912858284177) (lf 6567788569145960087572) (lf 114912858284177) (lf 114912858284177)) (node (lf 132506722107568) (lf 1044932977333436466) (lf 132506722107568) (lf 132506722107568))) (node (node (lf 2080595987) (lf 1080943082922688528) (lf 2080595987) (lf 2080595987)) (node (lf 34638307680295) (lf 666607515399782408) (lf 34638307680295) (lf 34638307680295)) (node (lf 5973286937) (lf 792727003643379754) (lf 5973286937) (lf 5973286937)) (lf 8121098337)))) (node (node (node (node (lf 1597579) (lf 3326217) (lf 1597579) (lf 1597579)) (node (lf 86441664369572064459407374) (lf 86871619387416) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 31339772715033) (lf 6494001586253917896712) (lf 31339772715033) (lf 31339772715033)) (node (lf 1007691) (lf 1044932980823097394) (lf 1007691) (lf 1007691))) (node (node (lf 110511187435657) (lf 3408183) (lf 110511187435657) (lf 110511187435657)) (node (lf 57728185999399) (lf 11274666024) (lf 57728185999399) (lf 57728185999399)) (node (lf 97926681079912863791333380) (lf 6567779557548658819084) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15638241477) (lf 1098968476816965668) (lf 15638241477) (lf 15638241477))) (node (node (lf 927828394321764486) (lf 3244397) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 33538124849165) (lf 16107044940) (lf 33538124849165) (lf 33538124849165)) (node (lf 100344827939109294114897932) (lf 6567779558648170446862) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 13429720636300764741676) (lf 1098971775352274986) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 116558232961156) (lf 107214866579514) (lf 116558232961156) (lf 116558232961156)) (node (lf 131953275011216) (lf 950373881590972452) (lf 131953275011216) (lf 131953275011216)) (node (lf 1728659) (lf 7674647256766074994708) (lf 1728659) (lf 1728659)) (node (lf 8121147507) (lf 130849266565176) (lf 8121147507) (lf 8121147507)))) (node (node (node (lf 11074084997) (lf 3408153) (lf 11074084997) (lf 11074084997)) (node (lf 123705863905425) (lf 954846689524023320) (lf 123705863905425) (lf 123705863905425)) (node (lf 67624193450035) (lf 9002812823478508863496) (lf 67624193450035) (lf 67624193450035)) (node (lf 6241820701) (lf 1098981673909780540) (lf 6241820701) (lf 6241820701))) (node (node (lf 10403045515) (lf 3342661) (lf 10403045515) (lf 10403045515)) (node (lf 128104984289447) (lf 9150539916047970631720) (lf 128104984289447) (lf 128104984289447)) (node (lf 13893181639) (lf 9002776796880513089548) (lf 13893181639) (lf 13893181639)) (node (lf 16040911015) (lf 6567833615037838524454) (lf 16040911015) (lf 16040911015))) (node (node (lf 79724190736521) (lf 3539321) (lf 79724190736521) (lf 79724190736521)) (node (lf 846773498580123788) (lf 8265069196502723313736) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 936862535504150670) (lf 7010609502809062080526) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 1080995317913796814) (lf 8560136023695180660784) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 12282159239) (lf 15033172035) (lf 12282159239) (lf 12282159239)) (node (lf 3825623077) (lf 97862105366578) (lf 3825623077) (lf 3825623077)) (node (lf 729159) (lf 936830093601931284) (lf 729159) (lf 729159)) (node (lf 8121147449) (lf 9003056046445689634876) (lf 8121147449) (lf 8121147449)))) (node (node (node (lf 13355786375) (lf 3522847) (lf 13355786375) (lf 13355786375)) (node (lf 95119098552453) (lf 1008906378532012060) (lf 95119098552453) (lf 95119098552453)) (node (lf 855787295844155546) (lf 8781587002582412951560) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 123709823778976) (lf 8560036937906308562980) (lf 123709823778976) (lf 123709823778976))) (node (node (lf 81000834017453136398098442) (lf 3244369) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 32438747488267) (lf 13825065006) (lf 32438747488267) (lf 32438747488267)) (node (lf 114912455614661) (lf 936825693676175372) (lf 114912455614661) (lf 114912455614661)) (node (lf 136905372803303) (lf 7231970444888118886438) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 97317584773257) (lf 10201096216) (lf 97317584773257) (lf 97317584773257)) (node (lf 34637770743823) (lf 950357387305697292) (lf 34637770743823) (lf 34637770743823)) (node (lf 62127843418185) (lf 1044923084413141012) (lf 62127843418185) (lf 62127843418185)) (node (lf 62129722499121) (lf 1044932977064607794) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 119307280490633) (lf 9663905808) (lf 119307280490633) (lf 119307280490633)) (node (lf 7852236837) (lf 1098994320709419076) (lf 7852236837) (lf 7852236837)) (node (lf 1630359) (lf 1071946882005975076) (lf 1630359) (lf 1630359)) (lf 16443482301))) (node (node (node (lf 79791760533807327459983364) (lf 3359023) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 100616656707719) (lf 1080980466318344220) (lf 100616656707719) (lf 100616656707719)) (node (lf 105015911309471) (lf 666609717912698892) (lf 105015911309471) (lf 105015911309471)) (node (lf 1925283) (lf 801730897383931940) (lf 1925283) (lf 1925283))) (node (node (lf 43433863553039) (lf 3440993) (lf 43433863553039) (lf 43433863553039)) (node (lf 26941055131685) (lf 109963645616186) (lf 26941055131685) (lf 26941055131685)) (node (lf 8560262142083443753096) (lf 1044912086612508684) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 9150666052579047833768) (lf 882798990016839722) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 12013756563) (lf 11275624488) (lf 12013756563) (lf 12013756563)) (node (lf 62125695672361) (lf 950357387842568212) (lf 62125695672361) (lf 62125695672361)) (node (lf 132506252353737) (lf 6567806583544469602324) (lf 132506252353737) (lf 132506252353737)) (node (lf 16443662515) (lf 1098976173398786098) (lf 16443662515) (lf 16443662515))) (node (node (lf 12550660251) (lf 9664299024) (lf 12550660251) (lf 12550660251)) (node (lf 93696104730989123407757334) (lf 765699906710355976) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 16711885013) (lf 882798996190953514) (lf 16711885013) (lf 16711885013)) (lf 211114286514272))))))
set_option maxRecDepth 524288 in
private def p36888 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xf0c5fc901d18c142b61a98c3b104230d4128909d185e408c15d8c4318b60ef41e083c3189e2fe463080490d4a09b419c8bef18ba02cc34587590e0e0ba443a880312361c6c854c5172032316284ecc43208f09441de83c10786313c5fc8c61065a407602486a504d9236e2d785b30bc613e424780650a761af42624353904230d412888db17f201240bd90471fbe09b433786a10d4a3f6c1dc8c5b18ba31843ac90a9213a429c17b901d0182315c1a98bf4a1530c1418d904da09a30ba84ec28d070e221c4018875213a30bc22785b18b62313a84ec70705c9411e62190a911b62fe412890471fb61dfc63083d508de313a823d09d185e208485390ab10ea200c44382fd051a30d48238c5ca1570bf484850a7985e429c61a50a9a13a30bc17e88db17f205ec4108c3504a2416c1d98c6118860f54627833917de3174059870705d221d443b8803100e221c43690a3214f408c1a3840318ad428e0bd825107721a041d98049051a208461a90a3214b0aec62d8759070d428e1f78b55184e09dc0288057004a2fd406180bf0c66191c0cf509d91b62fe40bd8251065a313c84e909ba0b6426a84ec32d189e098422a845905da0bbc84e877f213542861c3909f90d62504443509d989e0a0484dcc610b630f54621428184a23f6c0bd804916aa0a0424886330b62067a140c687004a0a0434380250f7206fc20b48db91b630bc825906f865a41ba84cc3d31885425e00d82ed0771412e128904aa12b01145f78821186a0c7462e509387b6310a846c2510d4a1dfc136800d076d236e46d908d1885424684482e4a11b0bf416b8821186a0f4c627833917de3174059870705d221d440188871236422c15d8c5b0d161d6438c508b851a30d481190478eba0e1a46dcc4307a60f6c6278c61104230d412886a504da0034022905b17de11241818c57068e2b0a410c2511042310c46d8bf90782411c1e983db211a30ec6178c4f18c20a3415b82c50efe09343528c2718b609b4357800d008a416c1db8bef085e11241f78c57208209e4845886d211f250c43b5075856e094484782690cd619b483a508f8012002c143867505ed42364109059a0ae3164128826720b20992845c0b305d642263838c5ca0830d64617836706ca4102843c6a521070944841508584a209b2841c04504d940e61289038a103123402686a7095d41fe246804d0d4e12c283ec48d009a1a9c259507b84a21a841335079928221d246dc0491042310c1288b5504da1a9c3528c61078630ec0bd819f032e180432388daa0ef05646045075850e41ce00982f6a08b175420b482186660cd41938c5d189e2fbc6178821208a3164621906f17f241cc0cf85b307aa3182839c17b077a30ea838c60b09f941be62183d3189d41b61148240a0d7209c406906992461c7a833c92320cb23e441350638c8e16e282fd05f10e94186412905d926222ea822c33517de00cc62e85170d2a12241998c4f064e30bc41080b30e0e093417e825120ba09ac33786a518c21c7c48d891f1006202443a88bb05d2128c21784350b4630ec8228bf8a0bb0cd45f78c5d0a2e1a541998327185e1c1c17e8251056e0b146138c4318b61abc82e905f9006246c38f505d98ba2fbc34a848901661c1c1268c4f10ea24241748669085e10d43bc8c3b077205ec1e98bf8904302cc383824d05fa09440068027009a012462c8bf909121a5428b820701c220844128803101221d445d82e9094610bc21a85a31876318482dc77f077141660248bf9008a2fbc013800b0912094433686890d4a317463085170b46128c45d8809123e0bdc617870706221c7a82bc251009a1a9c1345055808a03b2829c91f20a324c4432504f82f61dfc22783b8a08f411c5fc904ba096310a826c44f189d412e1e983c107b6313c61d8c61089e4126352877f077200341365047809209b433786a5188631841ea83c3189e30ec227904582f60ee2821c821116e03840c884a2921720244858668a0832fd462f80c1207f1c3417b503d8e3640ee43a8941123540e622483b3076a0034337826ca06f190c2fd865aa06b145c5905033849a015c1ad827aa06320c4817c94710a9047e3598fec823b0474009811ea05b1dfc3cd502b80aa1abc13d5029858a0d02813c0c70c65409649788c8a047309c61a8345185d1c0630185810cb51bfe380866b0dfd40862cc85fb0bc513b614d828f1839138627684e10bc5407e386873ea03b095c22a83b90cf60bd280dcff1046e13fe0fe802489f313fc2e884f8a03312342d986a30965405e3858632a02b141431950138c1607a2808c60b03d5403e47e86dd928a238a36dc6dd0cc61b6a806c63f0b4e082c805c8e512762132804c63b0416194c803c84b128a23f2802c5030a35236e128826d033e1a942da48139026236a800c6030ae640043148658a00712fc2a15001897e15cc29f4fff8e1a0bea7fec1d11ff721544a3883c9ff318340f54ff783ea11a422241ed8e1e18ca0f1c1ed0baa078a7fac7070e313fce00582f69fe306dc0fd82369fdf1cec08d4fed8d3a1bda7f5c1ff04613fa61d383fc9fcf17742e9874d814613ea308c74d0e8e3eea2dec5930b7a18442d44fe59476106c57e4fe3835608627f0c6390aca146a05ec0b9017a18ca7efc67f0cda3f76024826c9fb705ec1db4fd9849209727ebc04301d5) (ReplayFast.packedGroup 6 0x138425584af0c02012c0f443b384ae1162174d06d17e90b8e3848363016a0b9a140c2e3184e0ecc03182811886038460d82e9219941b635c82bf0b610a06621825701c2306c14682ab05020a1a174d0cb185e0cdc5f780b301c2306c0188c5d0e0e1a5c17e8c4304ae092412e8861128221d4174842f21aa416c1ec8c6087670b8c61390cb185e095c5fa906d06be0d8c62b8c5f08061afc1458015218e313c22483b2a0db432c61780b51886038460d90cd05c6309c8658c2f05fa310c0708c1b04920cdc4038c5d17de100c34b870700620b9c43c893110ca097420c8ad685c7432c61782fd1886038460d829121c641b45fa80b506b6015c1eb83d907a22fe46308c4f0efe0b8a871c0e11836315c1ac90cd100f0bf40708c1b04920cdc62e880717dd41b68368c08a1c3174c3f650df82f6437612b83b2a1b702d41ad82e6a1b319ec86bc257077141b60a6906ca1ab038460d8c4302f60f5c5fc50d38452121a868c6430b71433e3d786090dea1f52866c3d1189d432e19490c9989e431e0708c1b07a2310a862c0c105ed430e025819e8947122428b84a2a18302f407850bfa0f2218285ec009022d22f647c88bca09b038460d8309063e413285dc2ed10c142e614a8c26900f1c1c059880720f20b9a85bc17b216b010c0cb50b38eaa3fd2858c74310ed42b62618024a15712242d184a0a14f095c33a867b051600541dd509d8026006c145867707750b8e0bd825701c2306c1248fdb07720fbc217844f04ee30bc436908f05c542260708c1b004e00e401a8c5917f216cc0bd819e90ef1c1438c42e590ea21ac17282e30cce001413d48078166038460d8249100e42241734807a13a309c43b880710da21840708c1b0062315c0708c1b0492429c7ec866304f20fcc62150a781c2306c1488c42a14b17f42f1509da13a316c35c90a3187642948538c5918ba12240708c1b10c200c47ec828d123622dc38382630a2e41bc3a0849f18c2131c34e86faa14f038460d90a718c2310c1eb8bf902f642a602585b3033d429e0708c1b07b2310a852c0e118361a5c62e50a381c2306c1df8c42a13b21840708c1b00621a447ec82ab1885426e0348288a033012c80c47d18fa2174c3ec5099880640e248ac9311229425610182010049422e031828a9047250c41150598d424212825c87910de40ca400c801000d41261aa8386900b201400350438e9e1b5281ec931123d408e84f838c9fbb09447ee4815902a211a80ec7050d5a1c64334891b128224227f9c0690bc5209e35986fa90431234259480d8e3220261c38803886a247234cc251008a0ce413242638e0e0934059851704c516c60318286886b250c444435385060a14009867505f50a0635c8c5a84db1a94133c25104cd098e81e82e681c309b421a82fd04c60384630426384da0944131826b00922fe40228bef004e003421a82fd21263164244828106a610bc4108699079e0f8461d8c4f07660cb48538c2f18ba209c059851705ce41e48214263886a1a94630826317de0ce42d84263886a0bf4136880d185e208461a86a118b631743ac86a518c2209c13186890cd6424c62c84890502094401980b30a2e1c6c48d891f1006202443a88bb05ce128c81185a10b460a1c5fc8015033d10d682c826d85020d4c2178251086a310c80e8c3b124a31841ed826c924b0944824426d97f201240bd826d0cde0ee221acc43086a317222cc17b20b510d621a8c3b124a30bc17e828106a610bc41082510e0e1164627833917de02cc7f98c6107b62fe40bd83b3214e0b9c43a88771006201c443886d21453fce4928c2f05fa10d461d8459189e0ce45f780b30e0e0a341408353085e208461a82510efe0ed485382e710ea200c44390a5211510d662183c318c20f045fc828105fa24941a98c2f086a313c19c8bef0166317412f882121523fcc15d8c5b186a1ddc62e8759163d3fce617870720460b9c43a8803110e422a492c32d189e116484e8c3a90232044492445988b205ec84c445985020d4c217825121350bb64a0886a85030944126824f185e30ec7f98c43209609841968c4f07a60f545fc8c6102f6416c3bf82ed05de115422c8280a097310c1278c3b049a30bc128904b17f201240bd826d0cde1a941dc8c61089e0f546274ff3849a30bc406825105fa4254132480d81c23fcc4068c6086a7208461a825106a642ac17e8265008a317418e8beea13342645fc50ab86a6424c62c848904a231740708c610d26209c7f9880d185e42ac1358027008a01245f78bf90166145c821907905d142ae1a980e118c23fcc4068c2f104e3174349909318b2208461a82510cde1a8462d8759215a2fbc19c8c4f07920f8461d8bf91fea3f6c48d90a7100621d485550ad8166145c81e82e8a127094402686a704d541be34990478a2e1c7a7f9c0e118c20944132804921262fe2413c0e118c2317412887030e0e30bc4068ff304c9203619685b081c3317441082510d4a099c1358027008a01340248bef18b22fe440680e10e0e411a406d0b118b9038662e86950a2e122438d891f1246202440688bb104e128c0c880e10166411e8378c2e86a7208461a828d06a630ec8568c43208e407461782fd2156317443a8803110e0e1c41090b18eba30d2857c91b0e3521be404886ea15b0d4c61d90ad05fa310c80ec2510782)) (q (ReplayFast.packedGroup 6 0x212c47188ff0416169c2898c2ea2f717c432686d10aba125432988fb11fe251c49d8855118e135c25a85c9096e085c56680f5187715f429f41d39876074c542517998ba20ca8bbd025108523a648288e8907322d441c50cd91a6149a423c94711a5074e54e884715aa413c11d8a27084a211c56a904f0476289c54e823d13e601d432290cd0fc107260e985c3039143363c28797159e06242c9863f0bda43340e9484783fe191454e9173144e17e421584830fde1fc45fc85d30bc217643918ac50cb208dc31981a70a8e14dc07a850122b22b34423864b0a5222d446e5175847a27ca366c6450d9a1b44569912b159145ce322823b226130ee61d8a848dcf1eac87787cf0f061b9a831c59920c545c624190f0a2df156431d86490a0645ac4188837128e24bc46989010a4e16fc329516d8b2617ac0c8878d0c7e16a28b5c0d30a9e04e28adc6d10bea01e425b855509b530ee568848317f22a7424190f115aa109c2f8863b0c922b1461d8a27034e456442087f712761fc456988ff0e7230bc8b38acc9877120c0ff81b1187608e48ad8236a2d31fdc569515b93e62b144c38a9d15860e64138837722b63b028b3c54b159545962ea85e10fa5458e31d86490f2e2b3c2c985e72122403c32950918f0a1e5c8488ace8b6b12942da516183124222831c79720c5447e2f6911ea2bf03bc0698cc2a2bb3b9428a8caea2b7018c1415159831207328abc27107fd45560c5820ca2a71edc24287eea2a343dc0e6514f8f0a1f928a6c1bd229707fc11b514983ea11a40c4820ca28f034c10551458f261a1a208c1910c7e1e34826440f881e17842085143836a18040f351418bf6197289fc537023944f604f9010a2771b7449b4095812a022401251398c16079a222c3fd088a227c455c945115544de2c984950b4944d601d80eca267251c44e51318c0e1972897c4b711db251c47685cca25b1ec43da8686a25715fc894c6030cb1449e1e28dd2a24b24bc46c512380ee0742890c0d300ee2faa88fc18b039944763d0841d1fd1446e2c2865ea2330e9c7fb4feb89063faa88bc6b90df5150e2be8542a22b1ebc3e951138b92072a888c1fb0049443e2f7856b0ca543462cc90d090bf22d442f510d92762282885c8ff221324ec42051078f5a1ea434351058b9a20f44a388eca2071ce429e50e38c9207e432988fb128e069423c90e2a1cb439442a51018be619240fc80af043143fe0218197003603c23c1c59d0f0543f624187f48b7316642dc50fb8b3216d287cc20d21ef317441f4ffb83e2069462b8218815f3fec0e640ad815a002405750418c8a1f92373c6e7208143be3d587910f2a43ba87ac191209943ce0c5904d8b264132878c7ab0fdd43be3f690ed8e621cd434350eb8c1a079a874c5e70b2606940c6821920e616a2873c41b07f943964a388faa1c7215410c503f8c1a40fa86ac1fd021608ba844c5ed0b264222866d0770b51229645a88a4a197182437787d6a19311fc0de8feaa18f12045fc50b381a601dc5f350a389ba4276471909b928a2312848c1910b51422e0c8820c91cb24ec47250898b52073483bc8e3128a20fa839c8e3128a215a827c60518b141362d488e51276213410650478d661fb2820c7ab0dbe1a1c39887eca07f06d40f34c618fda1cd439887d318bf1e443ca868690bb241442e4c5d928a212a62cc6450cb9315e1068c4390aa251c4244c3b83623faa61ac5ff0fa530be2f9865284bb00e412e4c27817640fa435c08110d6250440b46c38d861b042f14bf98f6e1fba5fac68d0f821b5233fc2530d86426a1dcc67b0cfe05fc1dc4b55808603c2422c905108903ce07990a31875236e05d80e8914f1a7437c486590ca24c448f871885d3050c07440f381e60ba2403c00901d510d621a886281e7310c0708c1b01e6201c61748758d72422a079c8db18ae03cc61a8347085e03cc61a80e118360bfc62182a304920f5c1ec8bf918c24224453825d10c2250443a9090914f03844538c1a91b7112486440f39886038460d80f307a20ba42248c4e85cb0314319428184ae4272079c2e905ca41345f7828120ee03be077800b01e510b630681e885cb0b9462b82811886095c0708c1b07ae0f641e88bf918c2313c8278c2f153a0a441558c2718b641b482342e585d210bc62b82811886095c0708c1b04920a3462e8c2f085a309c82082e5128221841eb83d917f23184844825d114f1a6c80c8c58885b0a3415f80e11836316c3488c5d185e0ba462b8281188609245aa907307de0ebc203840915860f5c1ec835f06c22fe46308bf518be422446d825d10c6250c45387c7085a070c0cd507398ae095c839828b0d7e317c1b08ac2a0e7315c031904797ea0d7c5614c5d85d2310c0708c1b100f113c86644598d7e1c34839828a85d3310c0708c1b07ae0f645fc83b318c10a068648329185e0cdc5f782fd01c2306c1248c5d00621a5c621828118b60aac12e88651262247c8594281a19643241948c2f066e2fbc0708c1b00623174383869705020bf4621824916aa0ba42248807184e0a4412e88651262247c8638459208e3162403c25708061ae415f828485d343241948c2f1886095c62b90e3100e309c1af82e8a19743241948c2f0502310c12b85d30bc21e040f4817b07723f6c224840921c6309a863c1b1080a121a22cc69f091a) (q (ReplayFast.packedGroup 6 0x193c2d38ac522a6090c561839b08e20de42348e0c8b4f17cc31d8649083e069c8ac8841127623fc61785631595143e513863b0c922b1c0fa87ab0fda1c8c39c8acd0b4e17fc3048acf1592154425b8c2f0a1e23ec30f894711a614922d3c7ab1316261c630450f8316164c2f9863b0c9230bc80488fb11fa251c4a288f511c618942d3850f15951c060e9870115a2191423887e68e0301e43d5860d03a62b1c0fa863b0fa61e143cb8acf08d21c042f3904c90971ebc3eb4701830606448318ace8d9b464c4f9407983a62a7456a8079144e10ac4258ad10c8a1b34464917d150a457c5698a9d15aa10ac11e865f0e022b2437f807b188a058c56183791e61232654e81d315aa01e44258ad10c8a289c21585f922562b248be8a8522a6215456289f3034e4564421892f119242448ad8659159a174c481c7390fd9215611e911a9097289c21585f9158e07d43fb8ad310962a148c6883d128e230c42a893d1599212e31d864922a62b140d39159108224ec47f8653159615942a589f3232a2b3203cc079150a2b540e98ac703ea2a748018ad10c8a1b34303865d0cb208fc4f990cd15a60e0c80e8acd01fa2b2c320916b106625144258902a03b2a744f98ad307060e8c2b986ff159603bc0698cc8a0072b1c0fa863b22d217c4542864d11862b3449e8855128e23ec8b38652927b19347248ac50f6e1fbc239918b0435230e39c84378fda1fc408ac7b7090d01e603c917315a101e656a87f715aa454c56287a1153a10842f8863b0c92074c56381f515a6230c4f98079086e2b2408a8acd0ab2194c47e894510962b2c481c0d3041e227623287e6822b27cc8a98ac5130e2a7439c857520061fc408a8ac3073208a4141837704e2379221bc5f10c921b448878903120a24f48c087c8886744b43f6407993e62b4c3d084210be218ec32481f5130a26243238acb01de2b3c06985650b26402432988fb11fa240c47f8947128a241449d889d11a623d442588cd127a231c10780791592337c2ba8acd0a06401428e86250936168c3ed8433086e1f241fe901d0b92149203cc6d100f2125426e48c3836208e489e9195159a230c11c8ad522a62b143d08a9d084217c432481b1130e262c56486d1230e12dc56585032332251c46985270a4a03d4391822f0fda07ec0fe85d3012a07aa8ccc9350f921e1423887e4a32f09c476a51958e72044c2a1c7ed0bba150a461c23903622b544c38a9d0c56191c118822f15962b3c24280f5021e044c562828315862b3421082710a96230c56485831da9230e281854b0be219243688495096e135c2938847118546462c985a6a2ef034c1074883831218fc367c78d2111171632e865906e3161412041d38b8a19140e98215153a0dc451381a522fa2b548278605048219642c08585084a2b2456985f70d9e220c8bb9158a2fb289c0d281f10c9a08542fc918d107a210c4a3892f10aa232410c8473144e17e4366864511063f8e2e987ee9107289c32e86590482151c2c0857b15922b3403d84b709b50dc62e2864503a607c43268a9d0c0e45f48278659047e27cc8c88ad307061eac87890c70fda11cc56287231fc62b0c42d827101f624bc4418370a323151c326912b0af22b245668acb00f203f425b850301a604dc2939189908e20c28beca9d0b8a2b54303864503a631648638659047e2b144f98421219a457e54e89f315a60e0c1d1915f1595451e3209146a19b151c326912b0af242445648acd1596230c07e84b70a06251c8665091a25615e4564915b15993b1e2ff906291b318fc82648a18c1a1f4a373c7ab0fa51716568863b03a6261c4c588d903e2193454e87ab21e2431c3f68473158a2b0c0d58fe3083209c442a8859128e24ec41e884911c223ec45083ff07f217042e283a522fa45643299091144e183437387cf15a60e6c3598765050a3b1a8bec3cf079208328bdc859221a0ffa405c00711f2202a6f7c1a5039923660e9821515a237bc121824515aa45a454e81d315aa45ec2f8863b03e21934863917d158a215442c885b08421e840d58947127624bc49a88fb11de23643298547230e2b2404f860b23021f2436284fd0bba12d425f87ed0b9a2b34391861b1586040429651818f0a1f828bdc63b03e21934314864715962b3c8bd8ac90b0646048c488fa9bdf2b4456a8def2321464e56580ef01a61594649519183a627cc2f8863b03e219348638ac51c9221544a388fb0ca6463e2b28aca9bdf2b4456a8def22d146360d2842b22b137be56a81d30be207c454e8def144e06942159159107a46264a3885522fb431c5628e49a3062b0a6f7d1890b0645f456a85f103a6261c0f8864d153a027c8c88183231e4024604918d01960ad414e816f02d239248368deea323027c0f1518f813e182c2c18acb0a962b3425f84f720321f828c6c5831c51462656a81d30be218ec3268ac92312151c2be8653159a2b2c47d84b70a06251c469852723170404561518995aa2a748c48421218e2b128c4ce291592461e2ae8acaa2fb2b540e98a9d0c52191c567917d144e45a4565863b03e219348bd8ac90b06460447d894710aa461a8bec5f1085645f28c3c09f1586460c5629185836a40428c1c64d08f63f8a8c0c5f10ca6152c566917f897e440a8bec647159e164c565863b03e219340d2818b22b220fc42089451276) (ReplayFast.packedGroup 6 0x289c0388ad50852438c529907700e22b5411e8a85144e06942fc872703a1438e513807115aa2b442148a2714a62b0c47f910920ee06240e4507794a601c456a90e3047a2a1483b87bd944e06940f8864d0bf2164c31f818b0e4e447c2118ac521d22b24804885310ae217c36e91910b52132c3de883aa1d31914894472783e220f48178726a1c7289c0388ad50852425e84b8acf0c8e16645138a5315a22b0c47e8c5d11f6211c31d824321c617240d38ac521d243ce8a48ac6a1d307fc8a6863301ea044c28085271599438e5138a5315a22b0c47f910900e22b542fc9158a1b71a7c25750b18e86149284bca2714a62b4456188fd0dba01c48b68ad4a0ef2b3c826c6430bf61962815d18d0c722b2a814c7c30b5140768268ad0a01b01343539084a01311cc5fc50038a061492561c63b23191dee3cb85ff0fa243ec2dc86ed0cd101c603887258bfe3fec3cb877b0fa21bb476386470e491dee37a87d08e4b19a487d46c78bba1f5a334c04b095d07de32390fa80e3294c5138acf0bda18fc0c5807103ee058456586690ca62b4411e8581150a2b240d284d9892a072c83b919083ef01c45298a27159e062c31f85ed1ff62b2c39280a1159212548c888e711d6409440a911309b101ce8b484da80e3294c5138acf031618fc2f685930f7626244c2806d15961c94334865315a208f42c085850af62a145648ad3159a19340f881a500e201cc24a84b70a0624bc8c880cf11c2239c475902f108e18944769025102a14943bd84d7223e1b1c0fb46699596289c567818b0c7e17b47fd88fd0dba46442d48669092a1e1456487a78c121bd427d85dd0fa91c965298a27031618fc2f68ffb0e4a464447086dd205e23f43298ad1047a2a140f881a50e4f0864561847b08f22b148638ac68e4b124c24a8ac90dea13e2334cacf144e124c0c6919087eb1a7c25541f78e4e1c9433487a711de0fd440581f710a53fee03c8a52929700f402085b6928f017c2f141b9837200924a2d0290dfd250e325915e92831804801493b8c6e43a2461d195118524e631f90f4926719347fd49318c7e43ca497c593201924b63249008925717cc87142638622098a493c3e1203924762ba917e92331924887425d8d3609721a9c25506a5243e34590b0921b092c86d44a38d2a128a22cc25508b113b614c84ec920b007484b48b5854240aa10dc64d043509de125827684f7092c13d4279849609e2173c24d05cd0bae12682ea893f122424f44a1891212822d5c5930b55149e32585268b53164c2d445a58b26169210fc64d043d085e3268216843b193410e452d8c9614b2295c64b0a55149632585248a53192c294489b916a226a428c90510a1206e498881a900b250c40248b9928622e2431c94310c524264a1891c91a324bc4684837925e20da407c93b101d23e649d8938912f24ec44b48c1928a2302466c945119922564a288948c4b251c3124175928e05d2454c947115121fe4a3887e916722cc49648f79166246245fc8b3117d12f647c84bc905f23e4417481d91f220723d3c92b0f4d23d6495894a91e32504478480192822002479c941124d22c64a088b09057250441547a792661e9a334c90d0cd123c6484866891df243c334462591ea1892460c8f70c49173647885cc907723cc2e6480f91de173225ec8c1097905d641d8174800f203c00351998d5e09f6125827ca32706ac10cc64d043146362f986538c92194a8c5c01b21ad16d632385b49097183442543838c160e0a43ac25310e90b8e12682e2a18b095486245b184a616c2613c255184d40b6352902ca0b7095c82d51878d7e407a7ffc2551ffd09ae128826a8957123425544b1891a12c20c0c59f030109a6128826884cb0944132428984a60a22145c25305150bce12a82f2850f094c143428584a60a12141c253050516ee2cc85ba8b6f16642db450b8922142a256c48d095912be24684ae898b123c26242fb84aa0bea17ac25505e90be612a82f885ef095417b4c1b81c2306a1ddc25707750ede12b83b6876b095c1da4fdb84ae3f6a8bec1b51ff1453623f914ca2eb1ec43c1506d84a641b283ac32720e945a636287d0a2cf17cc2428a8521c62b0a260c4c10bc5457e10b86210a4d456e25f857709f944060d29100a2371824866c6ef0f9d16d62cc87990b69411e3da9046a1371e643c990eca1231e848a98ac48d9f063436750638d6a1bf2826d16915a940f625f85e2a03b0f6c1f18e90a007079c0f5819301291f6627385e2896718244c586ef0afe1f643eb85dd09ea13f43518041096533263d587d698c31c6c45dd03d117530be462883f039617240d284db150a15b48ba4be98f0a1f4254ec4b7200a136449ed09b1199238e0da81e891a7427426b48c9a2761f22085c10b021e0092463c1b11fd5214e32681a5043120ce49d88c68e0322d442945a788ca1f92287c6450b890e8e3228854870706c411c809f03c9074e322912a80f32a7403c8701144e143c56886450c0a19642a385a715a6074c2c08573159603bc4f983a3159a1904069850300ea0e0c09e8be9106613cc4a28cc9119a1d5428e41d3953a2b2438081d3158e23243208aca9193289c03d9149084a0624420c84d221207222d3c0790a1e2b4430286450cb2261c4c587ab21de1fb43b387ce8a1f2a740e98ac700f21c042878ad3144e)))) (q (q (ReplayFast.packedGroup 6 0x2a742d44ac7a3222a7636e8a2791fa194a421c5c90a4d202e2a5900281ef2b445698a5300f24684038860b01ed197623b81f9232507ce310821681ef1bd46644071944e01c44f980f714a607cc40588430c8a074c564865d0cbe01dc2fd85470af22b3c5658acd0c7e034c24a8a9c9313180c2bf8660901701c44f98ad31016159c565480b83e603dc322914101ee07cc8278ad510862b4c513807113e6294c567818b13122b2403b86cb10162b2a4c4c0f703e6261632281c8913b317410541f395a226148648a2714a601c44f98ad1158623f462e81f3159e191c31d8acb01a622720f9cad114a603dc03881f313122fa456a8a53144e2b0c47f91090f4e2b145138a530c761edc86387ef22ce2b1a5f4ca53144e062c31d807101ee3fec3788be911fe2b0c4c4c5470d991e9e0d38423223d07ce5688ad32342289c56885f314a6062c31d807113e62b4c2b78ac311fa1b748c884930b521e1447f9109106607cc5138ffb0f4e433c0368ac5034e072a0f9cac900ee07cc3628be8930b01c48c789f2908703dc51385f30bf22b448278ad49017125431e90a32321169e02384ae89b702dc07644998de21f420f9c4dd09b6168c88941c98c06197207bc07113e63fec1468a27131226142d38547185e1d044058ac900ee17dc52982470caa195c2bc8acb159a034c3208a9d0926125424c8acf031243ec3cb8ad50852072441f884318ba20dc10581f301ed223e24981830b6d202e61785a700e215fc12340f98f6e12143fa40f7826e04f407c80f701fe0e1c405888e985f169c2a3807113e6289c56991a30caa195c56591ad15aa17e48de8acf235e4244529864101a6062444e884d109e317447c88d1237e2b342b98ac900ee1b2c61751bf8bf2140c802851d092643ec3c284290eaa1f228deca27235a2b542fc8acb0b4e468c32a807113e618f452980d30316227442688e50b521e142d391a30caa1f828ddc8d1109d46b62d391a30cae19547fd91ad159e3b1c3cb90fb00961f448dcc6f50dda12ba8d6c07113e62b2c8d18a5301a619042d38655144e062c8d68be9109a227644e821297d3289c2f688e517d216a28d6d1a314a6289c0c585ed00e227cc56580d315a6169c2a38ffb0d8a1bd45648077092a46b461751b789061fba8dac0a7236700540cb51b18fde1fb42398723043a14a4844d12510b52fbe0c690888b4f01c44f98a272346169c0e9904d159e2b2c52980ef0316034c5f751af80e209022d3ca27234619148cd8ad50bf201c44f98ad314a609048268659159e174c301863f03162b248a987ef00ee1b2c5628483185e069c2118ac718ba42240fa87850b4e08328d6c64118ba233410586210a3531f602180e897df2b3c565807113e6289c56480770ac212545f78c7d19ee00f425651ab8a0a1ccc29e51a99212244a8d3c01b032d469626e909da13a16924a1c85911ae250a8d1c071048d46863fb8ad4a2b7405c29c850aa22312fc29f41d1834e108c0e8501d896e149a26cc041095901c60388547203a13648cf47bd872e0284379816f02da13e40238727816e03c226ccacb203a01c42a38a27047a2a1452981a50c821c9c32281d323362b2456a86590bee17ec567818b0f7a1362393cacb203a294c513823d150a06940388ffb15a6157c2a68ac9159a180c050915b0dea2b542fc81890e4e44420dcc1bf0371466e3028658a03b01c42a38ffb15a240741cb8acb0aba2b243798776a053011c078501da0524072815c8fb205e085a814cad100e23fec8158ad30de22b2c2ae854b159240a4566502b8ad2155c5648acd0142182437a915aa0530284304915a91a712548c885190e4b234447340738c7a234a038c0710e4a01cc565858115921614569857b159a289c2fb902b15aa1b2c81484b714a619048cd88d3892a234c8c8519b959e45662fd8c58927b135c49e8518a1e7124c2db502b8e4a01c4827472580e2289c568902b11f6211c39281a30b92069c0d28ac5150a12143db823501ea044c56690f30fe91c968648a2715a21c9481588ff221217cc888c429039943a60db80248e4b289c56885f300e601c47fd89871316432481588ff22121c94036808b012e052c0e581a3034a2a1486a9111045d1c9656890c921d22b3c3928ad4a1d32b54529863b144e17cc81588fd0dba3fec2d491910f0a124c3d390e9159143ce391852aa193289c814c18914a501ce039864500e2197c039ca2722b201cc2148ad480e701c48ac8073159e40a46ae85ff0c8e1e5c87d8e4b0096065c1e1817b1c3940a651391590852060c0398acf1d8e2b520e2c6a3095d01ce5688a270be6466c03991590c6e194c47e86dd205101ce5688ad5038a466c31b8a270be601c47fd8c090ca6028447e88ff15921b7441991090b52072c3c285c900e507168cd8ad10c6e289c2f9915900e201b40e2865311f623f48178c5d14a64684542841b144e2b1486490f2a34307c44968217019603d40b4519f8c8a197a8cec6050cc1466e0c68a26a2ff3f6421a838ea2d3140c293515f8c42149a8acc0711c51443e0db8180a1eb1afc1455097a02e1cfa83bd0511fb101c6513807115aa10a483b8a53144e01c456a85f9212e08f42c0857b150a2b2c5648acd03e2069428184b70312073441e902f108e086429284730e461fc2874c4951595438e40588eea0ef) (ReplayFast.packedGroup 6 0x48e61da87810fdd48de443838ca46b1b0c145523385ee1c343b944ff8086011c2db410ba446042a119cfbb09a63ec2085c10b244608d411981bb09fd022e04b808b004948c605b811a8eeb15d439c8774a45f19bc1da522d91ee21a2467c495096e18dc46751c783fe11720b3c16d02ce160c8e3522b83fe08ca914c5d50bbe13ea913d0bb04f5489633d879a926b028449a5209a44a48241e583c71ba948966aa8e1b07ba3742911c1fb036e08c2910c079093d443e0fd910e8417179c31d8857205e317436e88fb041646442898652a3d7179c31f85650ca623f436e91eb0b51487e8b6819108d20e9c521521d8dae020490dc81d122d41de1c7869720ee222a8a8c1890c7645448a452198a6e163290bc0bb242b00ec07552138a0614a2908d20724161972874d12d0fdd42c60dd90e891a7157c28190b111a502be0c585ed03e202ba51ec5eb0bea28f2897c64b225d233e80291e1119e20ce41987c109ad23262f588c90b51458631f81a722c1483e2fc807703a1481e0d59206a41b142c319520b90ba228a566cacd043d147e31e84950a3d48266ac83c51a99481e23b911c815f06ac0579192a40b16a4521c8e907d120968288824926b1bcc2c184f8914b0bfc18b83131e2120ee183830b1e8113c602484cd8d4a4212264c5f109e1073e2c984c911c223ac36e88ed102a24dc0e784cd0f9116f60d280af10a516ae31e850300e61d5446944cb914a20ea264c5930b7a16ac26581cf107a2054476893f0991132e26584d311da24d43e444f18bd617e452144e389e2138c2f146b78d6e1ad42f152038c6e16a25a7ca450be62d3a900c8cd0a3947fe34e87e2a3fb044c11751fb892a46428fcc00b05ed23a64748898a2771b1489d51f7870e423e8478888a3eb318c5f8812f1a2113f625f857509f947ce0f88849205e460c4fa5185814646123dfc7bf101d2b260c48ac8a2cf152c8b389f2834343944f9419b834200340cd51f1985e14aa8f7c6090dde13d28f6c6b9051547ae3c287e2a3cf17a4469513ba2762312895c21920e616a2003c8bf000d2b561bd813a95a71bd42c84acf8e1a0bda566d0890a552b2e0c68ac988360732562c0bb05ed2a16020882094a7124431944c989921f224f9c6370ca5262e2f08236930f1acc34e8686925f11ec07d821c91df40bc8c9489d83f2223e23c821a8ef723bc45e849e83e703f40f9852889bb1bd43eb44b381fa04da07bc0fd042d01e645f886880e303dc038860718b201c407b8607047e08ec4f98a8514a607c4565864101a613745698079159215842598643209a15e45668503096e03f429388d518ba2334105888f200912ce07b8071047e27cc56580791592294c069823b150a07c456785e923d501e626e8ad301ee01c411f89f314a62b2c069823b150a07c4303912b00f215fc05186f30c8613e427e8acf0966124c8518ad5030617ac49744dd81ee01c411f89f314a62b2c06980ef04762a14303898713161d042b386450cb22274564858b0ef62b542fa86cb09ba2b3c3f087930f32453c3f687b50f6e3fb4562841d19c1453e39e873b0d0d23163d0841d0f91137632081f1092a24bc0c1914f10ae231426b84dd0b9201b410c81e908e617843f7514f98ba1b7410785a508ca453a3bdc89d159203dc3228a5300f21dec56785e9113a2b2407b8071047e294c4f98acb01a608ec54281f123d62b3a44ec07101ee181c3228659047e294c03c89f31596159c069864104762a140f8857301462b3428180fd23ce068c2e490130a4e060c44e88d4a3d712540c8892ea3d3064403951e78ace140c07e821710ae216c46691250a3a1d1429451df8fda1fbc391847323be14aa8f2c1f10431478e26285e28e4b03f480e451f8b4a1c9428f51e18c7a401439285a4a3bf237442f821aa3b72124817884723a7210c10b4e49a2d61d2428e4ad18d4612aa07bd1d301ee2b444c3898b0c8e294c31d91db0306477c84d87ed0fe21edc3f38ac508ca11c42418a8503e2472c6218e48a3bf03dc8eec6470fc1476e568898b130e01c407b91d314a6475456a85f10c76191c30085b70b721a8c84d87ed0fe244b43db87e7158a11c422584830e222a1428281f115962b34724854b2359476647d8652a3af03f468d51d58c8e1e5c3f051d380e203dc3008ad115a61fdc56a87970dcd47460da81eaa39f12fc29e51cda1aa25028e5c1f10419472604781b30859471e02384aca38b17840f340f781ee2b245688acf0c6e179c565855d092a194c47e86dd2322064452951c3808e1a8c25851c1896e400a8dfc60d0de21f5a8dec063051546be3e28e2ca35b439432951a3a08e1bea8d0c09d03c5463e3d587eca28302740f5511387621e0a864c0d319ed428e2e885df03d11ef609082448d9b1bb434340f795a22b3c31b85e701ee294c03c86f32192444c0c190a315aa2b2c36685470b06194c4f980ef11fa034c64a86dd0b521f1464646cd94a61ef4366511380e2028c0f150c981ee294c03c86f300e2028c5688acf0c6e179c8518ad52192444c565914113e61594329916791fa458e36e916ca2831bcc2c1839709f20b5402586a71041444e03890cf8146404a864c60b0bbe06c427e85830489428e37980710146182c3e890cb0bba458c2a384fca12315943294ffb8bc207aa617d12512012fa60d881ea953b)) (q (ReplayFast.packedGroup 6 0x4a7c19d474d8c16123424786f30e99067631f819ca6af166c24793558f6e4d224e8cf3b1a820d2478549cd93a2152c2ae89cc93a327442a889caa40318e42a58503240227ca9a9c48d091e027c30584f6a6a315f49a5534f9986338c1828cb4a69712442479102986f304c61b8e7905263b128f7c48d091e47ba93cc63724f227ca9a3c2c5264502be9a38687267e02ba8a8c5d30b6d44ae306859b091e4d2a49dc46903ea0832324cac3200e4522057c48d0b36123c4e487ab21e24aa423989b90bce18dc057860d0bc6068c0d889750dce1e140ce89668343068410c419d832207c489540af891a4aa44dc90f108e61924008802312c206740c6934f015e265c863915321ae266c4ba910103f235541e1893a815f179c23981a70836259c8a880af1336120c4ba534f891a4aa44dc8961031a179c9a68997034e106c0e6910911fe27cc2b189aca69b454c121534b8f5e4d260da85e2a68f270434353458c1a1b9a9a1c44921ad4d0616287d0a67f1fdc4e05191935a12544dc410d821a141c29f48d3896e19042fb84950316464403988e1108e234a99ec7230d8a1dc2311c6430b6d110e2d984b08883110c31184408d9b1b9436649318bda24c299dc60718b14ce60608ace81db002400980eca66f281458e93358ac22c4a999c8fd13e54cc635c82b70d4209a4997c009050d427e02b909e916b092c45a532d80ba0292995c67505ed4ca691686d4a64f05641224821808e2082992c0bb05e54c8e3509321808a09a20b4c05d02d14c7e0a6811ca63b1ae4142487980a601f440d8878a63707e442948cf8bea233a98bc6a1262d4c660ed8242a62f0b1c01f8268a62b219c40e807ca6270204988c81d10cd4afe18192bea61f13cc054503ba0763fd2986c2452617054c0f442638d2a098a984c70705cd4c1e35f8284a60b018c141530395be03f44fa5301807a02a297fc05d050d4bf602e8282a5f7423c1c552f980ba4bde35c8286a5eb04941c752f380a60202978c12300a601f2977c5ef16214bb602a92dea5d71afc14352e980aa09f2973c05902354b963a792e38d5a1b5a970c05706d24b7e358827aa5bb198c333880ca5b703047ff52d991f627ce2f389f2956b144455a52d7955e2aac2a58aa8a5ab1b5c969c8f710e527b64f6854b13d54b461a492bda57a0e12967c6bf0b614b3630687d68b970f4c1eb8eac87f7112420183b487f30fec2e583f8a5970a9c1568c30a0c3182430680aa81b700cc24f906101b54b260168fd8a58f1a5c96192c5a0a61c6a95fc0b3257d4b0e0188fd8a58313ac84052bf8e120d2c1c492bda11e0b9a95dc0570d5e427e1a78389213e09ea95cc6630cce1c6a95bc081256b22fc40f52b3a566366c1ee8e7ea5670f1c1e28d6aa56312dc2a88526a55f17843f687ef0d7e102c1454f5d8efe0eda6cfcd9f1b563a5c1e58f5c968300ec09f924c96772d0459d855116914ab61eb83c11ce5367e9568d9f07ae3a1a956c3bf078235ba955d2ab07ae0f0474552ab9d360f2c7b0529782fa10141db4b378ac62cda59cc54d0aa62ce259bc5570ad22cda5a0c54b0aba2d0202dc05b03ae4a5a954c5ff0c8e1e5c87d44b38a9e12ca8a3c5a92016451a28fc5e90a3d4a9e0bc80bf00494a96031923ea54716fc2e4865321ca0862950ccc51cee0c8c7a0529f85ea0bec05d8342a53b010434f84ef095d4a6e197804501e14a6621082711dad307694c8e991cbe0a7460e5299a5320a441548c28a53331141498ed6a4e7191c4104cd381a6334a60fc6a30fc5233e2ae88ce9827304c153829b05663042609cc13055a0a5460f4c13a4e6304a85ed0bd01d53b3600680ea987b1ce42c4877694bf1fdc52f4c21987a0ab414a8c20987b3b341498c3ca52f00f40555283a52e4a0c65b830b19454a0e1889282a52f33bc75483091e214a5694a830d063e39ba94accbd060e32a2949c0eb06814a4614a829b1ced3c5611080bf022d33d600f801101e132e69488cb91e2a0c3467a4cb9861e0c9465c52919f523c241888ce6a51f076c052528d802e0064896528b8eaa1a2c38b4a9d8bce2a72944c7c719b106862f381a0a50f11a449c489b8f1a226a942d1ff0df14a0e1918e68a5030114132527f874e333a93ed1ad042d49ee41f8c5d041149e6803820e944f3174513489ba2da0644475889b07d949de7388eb7060a39f293accab1d6e0c7473e527385423952938c2c304c949be38682f4a4db49b4937830b06123352937ce8b0622327a936cef91cca0c8c659526b834e49a62f99150a4cb49949348f2705fe3a2a934c305061639ca933c01b033d499677c8eed062e3992577c0bd09fe03a2576caef0fee2bb2931d26324ca3a3c1ed8d68a4cb0f641eb8da2a4c73d946cd83e31cfd49861ec8cd6a4bf497c7bd87c31ebd497e3e387c11ec9334e66787c719a5497692e8c9f05fe3302208c5eb0821497618483031ce5496e6598eed062a399292cc78d1191495e021819ea4ab003c008912ca37b190406c821084271afc8de42098412185c10952538c8e1e643f052518a52184e309865289fb1bcc27e524f808e493605b80eaa49702ec0755249922e1b5a923c589248b1ddc29b8770a487012402685b6a48319b439f523f85161ed435f87f4a47b426c3b95201a40223f291dc85b224a216432680fd096e203c30dc61b0a4d) (q (ReplayFast.packedGroup 6 0x516e3c694108c27216c817912511f6184c29346178fda1fbc391847324a2086c30b86210ca630bc29454598ab218e432988fb205e211c8e95457a4221fb43db89f8a12318e484854558c2e194a905d20b0439474e28180fd23a5494642d902f224a23ec928488f81f6223a881c57d2205514e0ad81590eed3ba60fc88529d5f0694367c4290d9d316e62d8eaf05263ba28dec46508de46f4038545188f607c48c9544f88d22c0aa26c46915b14e9e2b193a6a897494c84d90eda2ea43b27fdc5d31ff511ae2358070a893062c2d45447834a220e21488828b77494c9c145b98b7216ec2fe9080a7074e0c3f754458ad2158c58654438e464fd2a20c429084e2882a1fc30b1bf950f60bd943b8092067aa1cc2ed04f550de8238fed0fc150d68238fec8887012c221543386463852a18c5d10a7d22ce4598872a85f16dc0e285b8a85b01241324929921224a2027c60b032a013aa15c31b0a393f8e7f18c58a85307c40c485bca2271e4c889542785324bb2a12c25704aa116aa11c0492759455e0d5847b22ad45ee0d5847b230609c48bd542191ba217c10b541b8aa612dc080941aa83f152c0809212a83b06ac10f541b88f21ca45665419a69e0c4418e8eee86df1ca41b74ffd834a3ff410b5417813a0e440f582d5059606cc8f653f78c8203641075031a062086a833c0dd20ce1c6a719c4551c65169624a85a52375129e27f80ea809f129c4a584ff2486013a8e0d3f70e7215e4314853d0bba1fb28ddc5492381146e28191bb0a35505644b884ca7f7124c9fd54138b061dda8edc0fd0a06476c10753eb8e0223728b4c54b22d11fd639c87f48b4b4fac2d25411892a1692a07c41d13f1503620e8afa8b4b17ac31e85a4a79f06cc9e744fd814613f2260c7b90981502e19788daa813252c0f447f58f6e12043fa5407890e1fba867c1b5219d501608091dea7e7180c9f954038e1e142a802c54f200950067d6851719d51c962b085030e494ffe2ec87eca7fb3cb41958efca1a317ec86850ad891e42b29fdc1830c454fe63919002a06340c409c53f78e7215e48708658a7eb1edc3f653f38ae619629f8c57b206d4fbe58486cb15fd230628188c090d722d402a886aa7db1e642dc50898a9a040410f908927394fae89288e6a7d301149d653e79f1e0f7474f52b3a5663a447ac83cb1b494f963618288a7c719c433c86f6a7c306d420b53df80b2045a9eecc1f09554a168239284a7b702dc08b53d982f6435a9ebc283050a019c36153d58bf643440e28622a7a71c541c080d519954f4606382faa79f130c85253cd89c616429e5cf2d078e3c829e4c5d30baa10529e3c2d505961ae47f650db89d2436a9e2c6a71fb94f0e07d837b02714f062988632a77f174c2ea84128127130c04984faa77b19ec17d53bb80b202929dad3b51c594ee6352833526414ede7cd8e9b055a311a9dacd61038e30327cfcf331f361d3c7cf48218d4620829d9d2ab1b5e35c49d8c3bf1b412d0e2f585f516850446088816ca75f151c0b753ad8d4a09aa9d5d02f0b2d1dd639c8774a49312fc852448b891649223bac91d0eea14143748432a75311e498d50458ba6411261ecc3d0ee14e9e2a58b26a74b03f48ef53a3897e04329d0c5410a8a12fc2c8539fa04e117a912c66d24494e763949212a737002400581168d9f18f436753999cf620ec779539785f219b48425395891e166c2f153938b32191c05e539181ca039c012538f8b9e176c0f25277a4ee4e3c18b82ff1e3d4e3e7ab830b1de94e3666685a318e94e2e0d78180a38b174c8e25389836601aa9c3c2670d4a1f829bfc25704a610529b9c5d90b3a435c20a536f836a4dcc0f553659e763d142d18d8ca13b3cec79e85111e813e8e7d48fa30a223e9250ac09f26de4d924b6c059007602a24b5c5670ac6153450a48c18b2618f4460471392d625b40124087a13a135a042c0850002021a24bc55f0e26125c28c5141836a4502888c57722214b2e3db87b1076d196e2bd865b0ba2175429f8631045d47ee31e91faa58f0c8c96352bb85364aea8bbc64122ed2b260d38ac880e717a4039528f8bf24dfa59dcb3716752ce62ab8b38a39700f49474b4f85564b2a54ec6371539172e1ed85ca90770bfc41d492f89922d3a2cbc1ab125d07462fc81d0897b18ec8e541758b2e05d2245c48b0979110e3518442a55f019c957529b81764a6a938c03f24e128f62fc8a3ca70b0304179425d8c0a1b9a124c24904b9128e01984a290a706342f986370b5223848178852958f179c31b8ac68c4717ec311519b8c8a466a2dac5fd0b694e0e3d890ed0fe142962cc90a4a703154425b8524a2b718cc061915aa6ff1e8421187c8a6fb07fc1174ad580ee2b529bdc239036207ac86a8094a6f3140c95853778b36123c30687ab0bc54dd67c58cd90a2e3e129b8d37126ea0f541ef8e9aa6eb3e2c7e183d91d514dce2e98414a6e33e8475b83d11f854dbe33c86710dfa304c37c536d813a1bea9b5c5fb0c8643ea9b4c48d091e19e433886030b0213d427b80a10df1256606c8958a6cf1eac966535383ae178a61bd2631b660efc6b94c29858609a2609c58326a513b66098c3709da397c1528c28a6cb1234247860b09f54d8e9149010a6c3096494183212529115e22b8632a6bf4d7478283171ddd4d7617f830b1e654d6e3808210a6b3) (ReplayFast.packedGroup 6 0x316aa93c27b25a61b52a92c55d13e5548e0519010817302e40755521877e3dfaa8fc017003a046aa8ec7072095546e12b825508c554662ce90d6aa2f0b240f1551580ba4c02a89c1b1045d54465048b3506f62b9a1bfc37f15620e044f4437f86fa0dfc503550f9912048c600550d917e207c03f40db89a6036a4a3c1b3128d13961888e6280bf139402f84c4aa172b64543847715ad51a62f1901728d154260da81b1090d4f0611693c08dff191432c46b5a18e49bc3f644e1a37617bc31c88dc89631ad435b84e1096217fc37f4611aa1218447da87431f6d54267dc8fbd0eae3f02a83c159028608ba41dd507114a20ec77855079cee3aa41828e68aa0b17b40d281f1032224cc2de83d50339540e32387e4a7cf0aa414e8e5a9b4b3b841488ea4924f369449393e687bf0f241ea83df1cfd5406a8083c307b23a02a80ce91079a3d628e7c2c520f5234e2b0849511a51cce39991ce959b12dc2aa80fd1599422e31f908aa9ff08e446354fd8c1a1372a7dc767231d4c7e114931ea9f300ac34684d30b461284a30d4610db153de01692e921763f62a7ac33324e153ce22790d6a9e31a5c19192c2a9df0d4439754e78c8a539aa76d03f22fa00f40cf54eb833e07a2a46c64122912376617865290bf193446b88dd101e217ca46515b83fe120c3f787f10bc217648ad914aa9d301a414353eba7d64522a73d0ef0fc1539689983f8839b069c21181cca9c711bc3f354e18bb6173c0f4542f929650ba9eac64312964f523bdc4890ef5537e3aa8bf4a097412c48654dd8d7216c2a6dd4db1ab238fc1ed8e24a9b7536c6ab83d51ac5536e1e983e11c61536628884d1093d198630386608ae31d1c2918570a9a3057407744c1836a182c260533589de534294ad33514093db62f78b169d5b004c00580a89b473ab47b6929507be0f146d14eada9b2536c75683cf1d01536e1e383e11d1d53666b48d6d079235ca94acf6d1b3a0f346dd4f6d87c60f741e58f6c814b004c00580a4a5074a0c94a8325061e326aa6bd4d7006a00e46da54d79ada00dc7515311805e4c44040487b820e20bc43d54d590e621f4a69c27b000a0b9a10ec10103560872219c7390865534634f86fca25316048945131847e44c2891c5f7224542b630590ad004a024427b54cf8c7215948c654cd80b248c2a65c14b299307ec11754c79aae437c70c51d3908e40bc0f891d28a371904868936b0306124c28d82088cb715ec32d54c58d46169aa61c0150036046a9add35b11d553060bc8204a58f145c96354bf8c6e18e431d8a768cff19fc14486b909f54c469888248a97b1cfc3f641118aee0442a5dd09304d61a8427d54b981820bea93ec1f10be218ec93e4a278be218ec51384bca92b0b54166805d0515524ea499494a96f120c0ff87ef0fe2178499c8236a56b1a3c2698085256a127aa5ac03f29671a8413554b18b920ffaa57c59f0b32067aa56c77f076945163239253228a1f82a55c0530052048c04054a98d161abc26a87570dad529e34788b5093e22e443654a5825e3012a51d16d032223aca3ec701041148fe005811a86270c4ca3e498ba2b6262a4c4c23d13113e3e91f92a5037608da7b2cf8f1d1e3db41e88f649f1f528c75683bf1f1d528e1de83c51d3d5286069927ea93f1ce48c7549d80260a1a402c32d1009526e28b80b101b9526602b834f04f5525e73a8e9905363962a4acdcf1ba60ac46ed52a19ad60f3c74f4313a92a4a84189831519dd4a86a4a8ccb063e4a82a4ac32106460c5c662547da92a51f464e8325254151f618d947ca92b39ec65483191d51524ea4982a7054638aaa49ce130556382aa48c6c323c524ce0c48932a313140c2a780ff0a5246248b5548f82f2065a2cbc565235a165a8abc7a10842455a32dc1130cb608f4314862b0a7e177c117548d8c3a087aa10c559290614ac8afc8fb22bd3926281854f01fa190406981f1042e508442b885b119a20dc724480588960bca066c48910da21c445c8805103a127c0668080a1b30034005844f065a436417c548b80521a2c28b948989a6127aa43d0dd076a005433b828aa90b0484a338b130ada2cc26d2cda51b660f7c6b5528783ea4a1a8cec5852339517e3d591bea8ab1c3c17b53d1831624ca9cec995271706d43d7937ea4a31bbc425515f843a086c2e194548fe7211c817945e8a57216c92891250b7e14aa0f9c0fd205e211c8af84730fe61c8c0f9523b8a9a4e7232dc23d0cb5480e2f39202840308049c54b438be22d0a8fdc5e923f525b609f896ca14f1c3c9e842818806115414090a705f5073e2fb81cea28f18fc8a34aef8b322bba2d5c5530b5547a62aa923aa34b17a48f448d38bd24692363c54d11a5184e2f7856b01fa184a2e8c5d10d8d508607e94210a51184e25b8612a90715648af54818202185aa3fc18d153951f618e8ca2a8f71eb43eb54798d423f72a3bc449082d0ebe1d78412a8eb167c2ce83b6a8e7155c080872924a208728afc847205e03f410e821b0b92457a914c0a3245151c68dd8b22a8df10a420e8a2aa74715dc9d1546d808a502a914c60b245207a2a35c47915d5294e2cd8a52a8cf519c4fe856f162951a635e873ea8cf15ac2b48a06a8cb16743cd538b875e4e2aa31c0912025518645c8912a8bf03f40f9c1f328bb17242954ad581f62b52447c1f9111d))))) (q (q (q (ReplayFast.packedGroup 6 0x2ffe0b98305061e290417e943f2aca38340228bff051a0b0c16282b7180a38e46f58c8706b60ba468b4c878d5e134c0178695294e22d438a92d497ff29045ff943e94270bf413241739bf629046e682fd142605cc703826500920f6c6a84bff85fa4a04ab24a13948237340b987e3051a343c6ff86951426131c5208dcd05fa37dc0b991cf29ea0adc7038e0317fe378c3e286af28c21b64a7c8c8712263544022956e9bef29046e68d0f1bfe1a5450984c7051a0bf4aaf8df72aba01142668e0721061a8470187590f8a1b6c48988b9006e3544a628bff0142558201bc0372155343e5208dcd167b0bf48064a13948237349388a411b9a343c7008df9051a0b14701868b056e378c3578bff09a6124c6fd82fd02e6381c59e87c50092284c36c8c872ae7244cab7c8b9298937e65208dcd05fa50b45208dcd05fa09b46fc556780aa1abc150827c967b2cf46a84e019482373417e955f2aba011413282fd14823734aaf955d008a37dc2668e070d26343c5ff828d1c023f7435086a71c0637fc2698759298a22f448b95670db5531601784d3094216840cf801b16a938065208dcd1a1e2ffc6a88e0124e342046ff4e0180560a3417e8a411b9a557caae80451c0222fc40f8dfb038e53142698e0320b31a848414e0180560bf45208dcd2abe557402284cd1c0e1a4c85584d320b2380a687ca411b9a0bf401f93171c061a2c700955f1bee55743ac84cd1c0e49c414682b91bc637ec35787c50daa244417694991a1e4ade09f84daa4e30bf401f82649ca7055cab04e019482373417e927094830c5c1858df70646321c5208bff14ef0554ab14a4186160c8c64383171bee1a5c12c82fd005a290453b93b50552534470084d11ca603ba88bc15d2ac522ee15f91168e2f22ec38b4e538242050c0ae8d0f1c02014c95b94d894830c2c1918c8700da55bc6a895731482394aab9c0470b66110c0cf819b035e4042174c0b705d155be12c83d727695316041808500a6048426d8d0ea78b131ca624a7794ee375a9dacdd3061637ea0b9c2fd04da13c435284cd21060a34013804d007e55ccaaf956f239e0adcabb8e051ac239149e28e4d276a37cc12680b309121abc02a8083102e0bb440092e902e60fbc8468e20aaef0c446a88dff1c0637ec6f184d32916071c02a9575917e207c0415573851a0bf4637955d192e32445f391cf056e1a5464a8c85191a134c3578055038e020c40c881f2ae322e447b849f0e2a1b5aab2d565191e321c1878c96a87f37346ee830f1ba9394e703830b1ca529de722830b1bfd0c1e1838321287d0c1e70283071c7529163579526947f28fc53b8309148928fe51f956105fa49c4ab7cc0d06222ffaab6c2fd04cd30a601f8c2894ef37341888ddc947f28fc53b83112ad70c246ee49e3942203644f1556988a20ee253bca3f1b9a29161918e0494830f646fd4a3f947e2914520907d2ac2284c18887bb20fa00a403682fd1c8a29dc8e7826d276a39349e2828d056e1a3c6f986af00aa46be36c921b010529de1888d6120fa391453b8e5294270bf45094a3f948241f4ab082fd147e284e2788fdd0d12284a51fca41148a1eecab082fd20fa37fc7028a3f0d2a473c136828d056e518253dd2d30db128fe03681e31c0a35447038dfb1bfe071c28b85a3147d2916ab08a4114f60bf48e791af0d121a9c5228a1385fa473c01480491426099414682b728c20c447268e45278a37cc35780550db2244c48b88b9103a127c06a8080a8c338147018dff1bc6522c26986af28c129160368a44a35f0bf48e7806d1fba42140268a45948a0c446fccd511c0e2cf61ed8dfa948b078c8d78e53276a39146b085a3148929ee17e84f1205a29ec1888e2d1ac20f047104a7b9aa237ec1e08df89483558417e8a410f2e27948e78a7b0622380c3e38dfa94f739343e38e2c93cb279406880d514f52906ab48a41167a27929e2ce4d09a6391259ec2fd0bfe191c59e4a4185fa03545204b3d8b724f1487d4a418c8e16e47ee86a70b6a43ec9548b3d0c0201dc5205569aad2284e17e8a131fba1a848d74a1385fa0c447038fdd0d42284aab4c6470b71559e3e28dfaa35f394c8d78e4caacb5594702830d1c75559619283111bf91f063e08e310f8e39423e0c7c30f8238aa509cdfb0f8a380a4f2ca1301b2279253bc5a31406034406a8a76aac70bf4077556185fa557c077955caabf557c18e83111bed557e70283031c2955766448c97060a321aaadc09d1ff150bea1781e889bb18243d784dc80f31a6c2508079049155666f28dcf05263002aabc06302355546aa891faaaab091c12281b12295554e85885e2aa831ebc30695411095554647088472375553e0ff8632a89318fca24554d8312210642082088967034c8e988310965552e00980eaaa93182437351eb81a6082423291eaa00b19040699004aa8f191c3195545847e413aaa1c23f0cc155063e987950df5532e0d8823921aa532c04a553f8c4e178a8edc1f101a6153c8ed553d847e4ceaa9dc5e7127154e618e8c528e1702740f4450b8e16142aa9bc6090fad54d634f87ceaa67182481e5531835e43aaa97c5e309ce07aaa96c25704a6103aa44c68f291154ae0ff848308bd534e358870906ba534a486c2ed20f240cc333890caa533c3c771835b1a893976a948e5d0542316aa94c259055a) (ReplayFast.packedGroup 6 0x8fc8ce4acda1be3afa55ac7972a05150e39c854294f71fdc57d4a77850a4c1c3da87ec90bb217432e48ad915a44341fc4a41803e008c1028a5291a71e1482048bb8cee1bf2417c191105d21ee31e88d2906b09b43f1482f8c7e4962400c07503f23ff23d1c63f27a11e7e0f88acc8ef719048ed475783e216f21b8d15906e24132395c6470fcd11162e084448e2f15fc82646898c72194a287c6050a1d122e2a3877285d7174c2e242e980a6134c0408173a4361b6a081c35b00ae40cc081882f10e105a640d807c800f29040b9831102d2320c0038dd7276a0c146e7943f05fa011c5c3870705d203bc2388d0b024205540ae842f17f6376402982eb1bbe186432392730fbe03c4344869f1bc21f0400d8ddb0eb60e740cf8dcb1a9a00ac2454619808e43022e6c7c70db5165634f85a68a1b1d5c3e284d5056a1b6a175c0b506c6148c43d82ea8917122c28685950102376c40f87570f8a23dc36d45958ed20afc1cd450d898e13546ed869f0ed222ea245c28d056a0e6c3b48dda873b1abc14f805706b6549a0b4c00702e60c44182839d167a383c6488169222e39020b4c2fd060a383c1888c91268e390c02284cd1c8e1a4c3ab82e90d3253d468c82b7180e37b426a8168873b001c0b9830f05fa559471a86a7210505c635686d712220bb41ae88b482d31abc15086d725a640ca003c48b02d205cc188830514820bf42868dcf19064ed46ed80071a9a071c0b88dcb057e41b468585951bb21db40ae839c8b2b014c017869509a25364095950c82e335340e3831119060c146e7802f0d2a015414e91171bb21344aba94d8800f290428681730622320c1828dcf09160bf402182e91a16014c003802f21fe070c0cf860102e222fc40f864715de04840ae807f09a237620b8c02f0d2a1c5a003c02f0d2a1224126801b02e203a40a1815d1a16376405a8053000e5362286c48b00da05a45ff817306220c1417e850d1c26325402284cd0b2a3f743378699056e17347158e1f078639422e6c17b1fb64f640cb84491ff64f822cac2fd008a13347288e2b07b6357a286c17306220bf428691cf2ab9143617e9058891705a40b98311060a0bf4245850d18022f9c9a38c0a8a1b0bf498b8e1314ee3252245ca4117f6290417e8173060a373c188850d19050eb630090fa82d329040b98311075a05a426984cf060a0bf42454493a38a4b32245cdcf0916320a1d6c169099e134c5ff817306220c1417e83ad29ea2f9c245c0ef02aa057460443ad991230047298e1082d32ffc0b98311060a29041d681691b9e1a646444169875a2ffc0b9859506220bf40b4869904ca53d4133800917ce19ac1438c85030b0a84643416985b60c443838305049a0bf434c85cd07320e6c0b48c850d5e0d6c1ae8c6302922f9c01782a1030905a62458c6306c6326435f876b02d20a1a245c6c5092605240a88be709f2324c2458c8c8b9b0d641b0835f190a32649678c628b2b0eb4362849302e60c4452082fd19060e640aa815d276a2fec6ec84f909170ad455a4407828603ba1d6c1730622290417e83ad004e00bc203848b19062fec286c15501dd122e203877b0d5e0a3434a8311060a0bf416184cd1806122c60790330f8a29ea203c28d0d2a0c4418282fd1b9e300426682b90b9a385c6f28e0b0f8a1abc53d9032875b05cc188830514820bf428686af075a373c6448de5008a0ae42668e0b1c2e0f6c1e190831aa63824337817b1fb6101c0cf81970c0207aa1d6c50d0d5e05cc1888a4105fa18641d682b71bd2321402284cd1bea0f6c1e190831a9e379c337817b1fb6067c0cb860123a10eb65208173060a1c1c188850d075a1abc3bd8053016a0a3434a824d05fa320c9da85950e2f5364a688dd88b2b122445b88bf1002207c0b880830386071c85a8d4c875b1ab435786950b2a1dec1d68c831a16372c6ef814300c648c429b8dd90eae144438b94d8875b1abc17e83ac8b2b1abc17e8dcf191234446f28251008a02dc03184cd1c16385c1ed83c32106354c704867102f60092286c28d0d2a05cc188830514820bf42ca850d1b9e32242e68045091613347058e170f8a53e436c95731aa514362ca850d02e60c4417e872b075b0adc64283ad1a191cae52085950a1a0a3434a817306221c1c6418d0b1b96050c03193b524621cac24f88bd122e1f1c36c472b8a42342c34a85110e2a376436b85371222377c479872a8b2b0a342ca81730622290417e90330f3e245c40e87a30ef6014c0408121106a0adc0778c82906b03bc64247a3851a05cc1828a411b9e3794ab082b902424bcc600479f851a1a543aa86d68ef718645fe82b717f5186615e82c31b95165634a886d2ae221ca286c28d0b2a321c0b98311060a290417e848b0a1a173617e8dcf1912344401f92b68b2b0a3434a817306221c1c182824d14820bf416d835b06ba0d640c2848b0eaa1b5c48988b9093e144428695611912055c708450d8586320c685803b02aa136a245c2fd17f630045f38bf1075b011417441858d2a122402a877b1222244c48b82ed11e2200445c881d25d21654a6c94890942020c04081a7075a1e8c38a850d0bda061409c8831106e211c0ba85290c32122c2e6477b80aa1a5424486d90dae52a438a94890ef622dc45f879f05da200440f92e9010602040d383ad084604e41fe910d1069)) (q (ReplayFast.packedGroup 6 0x184c4e4864f004626c416c89c9017225d41dd89a5096e17c44d6868911f640bc423865d1016510c4cb43bb817226044e48a150b062584218842b135a152c71440b99302272433c80190172269450a858312c210ac8a989ad132e0a244c7854b232d02e63388679098e1bf44c089c90da200648a9899705124a644c740238c2627244d8848d0046255405c89612a7a27042f883bb126a26942a889ad0c7247644d6848d126a269425b8397085e211c40593790e464fd433e801f0cf200644c782fb05160da41ab83631d710eee30989c90046255405c89612a7a0b6699f89c48173008c4aa848d0172271449a89a50c2626c416c91530776263a294c585047a40da1ddc997138a11d44e48423034e1e8425b8967135a140c2a483a313822b0c47d9133108e0ffc40583690a4d0b6605c89c50046255430989b112ea123449a89a5096e27242fc864b05b2265c1dd89c10aa21edca40898e877706942fc8585209a259c4dc85930316263c9d4847910b21efc3ab42d992ea06940fc84b70bf2070c325848d0f42108c23b865d0b7a0b6442c81830862203c4e085930c4626e216cc4230f42069425b85f90c96197442c8b8d101d02e61dd8741004625541468613085e26c433e801f0cf202e4263855327c6263c17d873f0e523c747e882d905c20b7c03883911ea64b446a5814f1c9d10fe0fc941a8863193c12140b98e82184c4e48023017225521ddc7410046255430989c90d9602e64d29369267d008e30989b1017207cc4e48961085e19145209153132e108c01186810776259c248859b0c6607bc090864b0022007c4d680eb0a06034c6678b61086232341118cda8863190421f84310c4907ce217864522e6290205cc0b9138a184c99f89c883a31234826919119ed02e621781d1138226b40e989a50922166c3228633024226c4008801f0032259c52080b901a645cc4b080a7131e046c03b80ff17c9074630989c9136215642f881f303a21d344d2865311f6211c4c780ff26f226b20e8c1f313621564246848f12c246340e888fb00da01dc42389a50de613ec2e989ad0a061fb44c7872301fe14a20f9c63b12cd07464b089b10ab2184c4e4918d11f623fc88481d1132e1edc4d881f322a625d2309d127138248bc30989b1135a15648c7872312c2533c47d8847242603fc4c74993a902264a4e7c9d723a2273a61bcc3724c60f0c1e692a0a45f25543098961224e27044d8867d0d021a1433c867112ce4a044d291d1245d4a06246855125524a02941c8fb0d114a064dc818b23222b1a90fc0af12dd47960388f65a6c24a0a609cf6507aa5402309c9b1224e479460989550c26487c4ba461393821564306848d0cfa1a04342848f0cf219c423b8613015e26944e286ef09f626b44b3806d0965479689589969827449c60989b0a35b46b48f2527187ae38624bdc48d12f548fe3d5867d0cf252f2609c67d0d021a1433c867118261234954923f108e26b492c91baa47f27042a892d91371304e4d28c13245f02bc4e25127a24e48fc9178974a24f48fc4ba89ad085e3a7c4dc896112ce062c3029127132e008c34083bb0022066400f926b12aa03ac06983a718ed49ae11e904ea4b31c8c8c7523f8c8a08542178a409c8f08e4723522f8476413a4bdd2a912f5487e0d89376a33b1eac8ce915e8aff15fc8f751ed8c8a2902344c54b0d1147462c191ee8e2712340088023003e0064954871280f701ec62251b58f0a09728ced0f1044e413a74fc48d0022008c0cb86229bdf07c487c8dee8383431c8db81c08b6f18042db4a5383fe294a61bd263186e0f041e58e9ea2bf18149ca5155858e52d2183c307287d449e3d781bd272905be04c816ea0a71c1434b871920a64b2288bcca1196a0c2c67150ff8c561f9a873c0071c59192631d8648a157114c3195089a48652ca82cc33304d941060ad80ee806f1a342698036a00f0cb422793969ffb1d7c099838e8c4b1894424917697cf04945f34807816e201c9184ff3833e002491f4fdb9986328417f8cb49db7036406a89dc9daf47540cd4ec1a45e09aa75fc09d1ca1394e9558dae9ca30b2c8f682d49c8f06c4aad4e43872e1bc43bb4e41a02e44b270fc7970fc9385e1488f309c27069c1d390e6839f1e340e744b38a9e12ca708d0bb2591187611e919c81ef47a4407861d01ed383e47688e12821381e92184cc9c0718fc8aa4e01845204726ffd2af1bf33fcca4840878bd212542a484b7010d303e0f880fb181d24c60f889309bef012c86d4df583e212f462182189be3179c9434a438f1a290a6f6d00722ed37960f684629bc73b6c72c83cd1d91377e72c83cb1d91375e3bf8fda9b9b37c41558dca8c2703f4309948322bd34662f08fe70146406480941cba1ee072a688c895107d30c66188c23051e305a44fc895113d343e20d926a9a1b38648938e249a1700f48da4c99816e3f5a64ac78d083a487a521d16d08d206445214c9383222a722cbc6390b2d324631d81f1235a460a643cf610eaa3d7a419c83311ad3216844854d0b92477a631c02f2911303e1bd80d32061302e3988710981302741224c078bc252dc0ff848329fe452c3f884630e72530c96541c18032008c0e09394980317fc3eb4bff9dae0a9c7604bfda7ce309210ec47b04392fee10b88fb17e3170c3294b879d8634c41ad8ef095df) (q (ReplayFast.packedGroup 6 0x172e2ee87eb0a79045e2b38c0e80cb08a40a6806480c3053411480610eda019208accdf022a338a061c9270186172c6b683d91b75019616c824480c305341cf806108de019208ac51119b901960a68229090e091403285cf1c2d0196114814d273641b41d082c9022e091408a84870482542430384150bc6238c0bd80651e2a067c3218632822f08a4243931f0a724fd2061c9270b960f441ea8d72817f18cc298865880c305341d082c9045209041228607017e07a42ed80611e2a045c06186d0817f0534114939b128a02fc06194af0da125160a682290482075470782450c0e251498f471f90221c7a4a2c11700ca00541cf939b033e52bc81086430f561964298857308ae03ac4a24e0f829a08a412082450c0e0e84162839f090e383c70bc62727ea44fc32c4e0fa6aa019408b80b701820d02368c6d1048938269fa84869bcf115c08a85e29b9709244bc8fb092fb00a4098808091bf0af44be457196c2134482e88df0ae1352e6788eab06463f02663d38d198d34a67ed8d291cea0c0c7334d29862a0c247774d1b9a363d4c3aa8f549a371d143a58f50895712ac568953499ef453c8c744a189a6128267ac0b7028a14dcaab4c818d161ab448791a90dad30c63b59218985f18fca824bff805e529a5fdc02f256916ae25b85aa932300e44c84be580524bc20e6c5f9039910c610a8430810f18f40434079807201e25c6c5fb27a91ad63db86b496c31a54a6c4111811a0442577c0fd284126c62cf89b092ef0c144bb4a53a1b2401a50bc145249d28562f694488e67141439949d7866a4d1a4eac0c72805274e0639454939f4d2c01149cda6a2008a1bac37500e1272e2d88675218927268a094168b5717a42d549b984064e7a4d8c5db26e5268631e91e68f671ecc889499f8092065a3d6c7ad0d724b324cec63b2359266e0d58df486270c4c1a1c34300e1264e0e38082917b22f483449918d364884124497d80ba4baa4bdc5610ada1c6a4bcc6971fb125de1a480b5261120964bb882529e125de0188515024e03720bfc45102fe416a4b8d569202d258e74c82a11cb1256618b831d190524d6aac8957126a372a4abc299052e30c249ac2a31bd123b649a88ed292e0a5c14f8e78926b24d45ff82a305563b1249ace591caa0ac472f48ed851e0a5470b48438a96285a405cc7919020f0c63b48018d2e4b223f9c3cb24e11e7e1e583e307ae3c84a568f368e9b372c6f383bf1bd118566a990df1c11184e6f58e0d06a238f22c9cfeb0bc243f2222c09d085910ae11f842a83a3067c01281b31281070623483a708ee07e40d5841b12661d5c30a8444823317ac2c9864b096e383a011c9670382008c08c89b1138226b42f885030a961a2447d884703a204044c741d1908649f20e0c1c10c2626c40e984e100e233d43a6858512ce26b44d280d90a9207423a6c0230c2607044d8896709c201c40e9874d12aa26b407e85030c821fcc8e991db1062232ca15916a8e9b03444ac42d98c8a197c37f8607048107060e08613004604644d889c112ce27143dd864b218e265c3d081ab05b22554a9e93691d3e25844d289b9147a12dc2c991050f4d0b6672489ac838327143fb81188047008c4cd81c113820b644ba466180220064053801f01d625844d6896712aa42cc4d246258bc246da0e0c1c112e915fe3d081a711d912363238a5283e7555491541c1804626c4246848f003e00644cd81ff14a6120c8db87f1135a191c2e985e10e46152c7f582370236051c0f9814f09ed068e2328410823318944ba89c9023218144d8874d0f5643c43f6866122be070423987230afe068c5778967134a1e7c4aa47f38a9e15244ab47bfa9c601c23a6c1190c4a47b2389c4910b361b4632286328cc348fc4e4455383e2086a270c64529c5046608c89c085b3191452941199392046416c866122e2008c4d8864f0cfa1a0434286790ce213844ce91d10aa513862a5925909c119860119171133d0b664e482d9247d12ce04f901285b3272408c918f23a227344d8872305b225e4270897685b3474416c89cb0bde27344d887ab13250b668e889cd13621234954874105b2211c47d868913e617bc4e742d98e4647448dd941f132107ce4d289b9237630bc4f9413b8bde46ec42392828233272431282d90032007c08c89550c9e26c4246848f0cc2162430486ef09f601b40f98559027625e44bd86390bce258c32980d3120e20e409b413b891a4aa42ac813b0e2612cc4e9413b93e623ec48387f310721c8c09d83730ee119862ac91ef0cc203f468d864f048919862468011003e25e44bd8977092a03ac864896285b3193c2c68019003e04644d889550cfa1a0434286790ce202bc327897d13aa091416c4625939245c4309c023133507ce07e81f28aa702bc4d0442b8b0a19821ddc63b03e2156407e852b0fe62fea16cc54f23ad0a26183807083e703fc4b840b9847206c489e40ab8c164d5203dc59b091e18049aa4023815601ec011861312aa26044e489b1003e19e400c9153132e0a244c7811b084203fc1388d28815725d40fc807b12aa184c4e489b1015627042f89459135902ae30989c90046260403d8955136203f405581f312c102ae2fc842b100101ee01189810c26272400886790ce2006405c89c12a7a258421582d9134a1bf405586d100f50b660e993688173) (ReplayFast.packedGroup 6 0xf267128e191a1a0f1c1e48d57284638c2877ce191c360f4c6aa43dd87ba38946ea83d71ab10f768778dd307ba355a877c3d107a6353270ecdd91c520efc70e41b38366518a73cd0ef05520abc73c50ef9e620a9474c4ff3a9863fca866d0ef219945ae2b289f3032223f462e91eaa05707a40f181b104892fc6a6781a5205520c64188837205e24045f882169de7251473d8ef30612332a8afcdf9082922f634a88bd093d0bd6a638dd3079a38c2101c2f713a60bd41018632a28307c4208513daabe5572412c323104944de2f085d302ca058c0f55127aa16449c23a847b1515449ea358a88a22b445c18883231ccd441605e8b54931717644c54e7da20a445479583bf1cf944561ec83c31ce5444e66083c31999441679b8e75079a3c8287ec64727d9433630487ab219943462ec9017220d19a69b5866921a1439684590c9a01647ea85fc483238d42f602c8537029642ca24fc6950066127a859c0c10235423e5108aa308462aca834c691055a3f62173c70906ba0b9a3c1c7910f0521ae014886aa0af06441054f179e2e2b8a821c007192e55ac70250378d420b1437d50218f9a54fa803c6a1058a1be278bcae50fee2b9a758cf1719f60c247584a47860a04a4497c34912ee423c1c444c9925e13242f385ed148d3f6e26d800924613f4600491b28cb3196448c4c5783ea315c4474ba9975230927acc2ad1ba93d560c8818914693d4600591a69c930e9c57c4841831201dc42040bf883602fa6d9c18d14d52fee214818d0f1a36ca5f0c5ef0ad2324242ec47710ba44625dbc00d015111e623c8116923318ec48c4bb5872a01c25d9c2291a712ebe02b86af069e549a12ec25d0d3a1f5a5d4cba91dc5079604a81e4887b06246ce843d1b052eb61ad83631dcd2eae0c49100915f0cec41d807090bb21744574ba9855a396a5d3c59f2a312e8e3069114817f0e9c7ac406580ca02fc5f04b978452053c1224b8986ae0e220ccc35103312dee34a8b5c96df0fc457d4b5d8e921c1428b871a85370a6c7a8432d865a01c25a8c0131ffd261e09287592575166e2ce859b130d2afe85f9308956f032c72a40658a260192512c40321e9288e2cc907c8d1b1ab434682b10f8a410a13cc2b925fd066614b83f10d6209e2015ce49172e00ac8aa8198932716742cc85d90b9e21c20ccce49172e16742cc85d90b9e06645db88718d4a1f5c3cd419980562e240cc8b7b07b62eaa015c02b175509a628b8bfa805709a47248b9704fa2dec0158b5d008a0ce426683db176d00ae7248b970b3241f40158ba716a204bc4388bb31c922e5c13e8b7b038e0abc5d78bfb0a2e2ed2438cb511c922e5c13e8b7b038e173c2ed81e900562e9c157887113260aec5ae8e49172e424c5d78bb50a2e288a4c9c26913260f045d449938b3a167c2ec85db21ae51dc1db48719c922e5c3508269008a0ce484242699c922e5c2cc859f28762eb41348baa8fab16642cf85db0b9e53aa13ec5990b3e50ea015ce49172e16742cf802b06662eb45d5827d21ae0ef45d4427d957e2d447248b9704fa0adc5d18055058a2ecc015828d066a2d740148bb5066618bc2ce85990b3e117c2308b6f076e0fbc8cc886d10e222e440e948b01022ebc263907e84fb39245cb802b0666189c3f48bab1c922e5c0158333175a508c134c3d316f500ae7248b9704d209b455f8b511c922e5c13484f116f600ac14682b7058a2e8c5d58bb300aa1abc3ea8baf09a6264c40b82ed04fa0fbc1f8908d17511f56724900d172d09a655f8e49172e16645db8a2504d20a3415b82c517462eac5d9868d0f8a41f45d986af16a201545d7802f09a61b64488891705da207413e841b010509a67248b9700922edc5a885d70bb2173c82b8269175e2eac3508bb30faa13ec3e282b5156d28965d58abf16a22dec0158e49172e16642ed85cf038e07a4512828d056e0b145d18bb300aa1abc34687c529f22ebc83f84c7235d289655f8b51038e39245cb859920ae2ebc2d18a25053a0ad45d1933117652afe7248b9705862afca168e49172e0b0c55f94230c4e0ccc3f44abf9c922e5c01f82c3157e0ccc9d68f538c4e1fa255fcb7b175639245cb82c30b3217642e78c29262e415c33586a517662ebc5db87d50b461f1455f829f25fe2e8a7a8c6af29313c7634882950d5e1b5a78ac16302ae0cf2762c76724313ae61a8942697ff134c5ff4e499c922eaa74fc6270fcd397e029812901012ade2698ab69cab0cf40384e4987a20f5c1df8bad16f62ea47278b5d0b3a39249ec4e4f808652ba724c46f00e20c8c5da4e17845242f2707c59d0b3e4d0a0ccc5990b3e00f40cc44ad8b3212b25b7c123025e2dbc5c48061174d06660ed81989bcf173c3194571825614442b84dbb8d624b846b9c8b30e5d32a61808cee99370bf41828fdd18e5303e6078c9b19620c3c6624c9b864a0c447784c0f99963bcc1868f4097bb50649a783031e092f6ea0c8f32928b251418a831d060639ba4a2c65519520bfc65e4655860a0c5c64d4535a102508c87d453187b2548205fc51717b5019628a8bdc80c325140328229263e14d40a682450caa176412086070a6217846f3857907420e7c89f8061017e3c5400b801900c6023c16882610e2244b24a2c229029a019489f87ec8187030c2248c36924f179c2cb46d18bd244da32cd0e5111d)))) (q (q (ReplayFast.packedGroup 6 0x1ed480f536d8c4a091c9b5c14d26354da61238624a6c3120c3f8535f812e394299dc6290e214c6e8db84830bc2452a979c48303fe118a756c03b1d5a03aa96ac68f175d47b67ff92db23d9483e00a81af23c546c619d93e9067d0c0619d8300a347251472a4fe3868a098a71fcc5d127537e63ad8f3c9aeb138c6fc4c85a53e22ba49fc677127d17462f184e30ba12b361388acd1ae92dd69a2879516e92ec677187551dc92dd6723860d0f561f5c05c91a2927f19ec39f483d89aa398a407c5030202477c2e491b08b7b040464243a38dd61dda175c479165e2b841d18a9505d628d40f885f9218e2bdc23d84231b6616f2175ca35152a07c42fc8ae1160a4ea481788fb05d62cac58d94cf0d12280c30dc8c316450bae54a91c103a60bac5918b110f6e040425b91df0a922c6a1d1c47907462cac58d861b0906431c3f886250fde1ce412385e11646452c2a5814f26c1186e582915325aa2bda2bfc27521c50e8e5708b2f146a11e48e08b2322a6074c1d18af71622280c2aac0ff0c9617e49078555096e20f4423861b0afd0bae32282ea88f311e4596410f821e01aa23cc80f26be4cec11d823f152a280c5708b1b08f2045c58290c715ed234e24181f2907f45dc58d48158c8a456a407ca35165e4c6c57b935f0c8a203c8ad8a95102a2164a288ae0902b17e48ed480f96362cbc596935f26362bdc51a8b0503ea203c50188151c7e2c4240ac6cb241e20fc40a8c5d127e45dc947846511a5203e5828b1b0c8a2cbc21187a1034e17e45969129162250dc36592f3047a196c62c8fe323222c8c2e785d508e62b84391864b096e43548dd8fff0a16235c319910d101e08b41ff8b7506b62ec29b0cb2f146a2bdc211819b1b6636aa71fca030c8a4fcc5918ae106f638fa9afcb2f165a1fdc595531b946a2fe4863915308e62c1454a931b10ae3174a468b1aa6bb1414388535b98864fda9a9c0d721c54d46728934f8012552a08bc47b022d4d2e19580eea68f4e842c6534381fa12dc2aa91dea2f310848bd413d841245e409e533f8a6e08da98fc00b05f54bce54a9211165d4bc63d59406813f027c9b652d9825e382a96acd0f1469301e60391b6a5a715140114feb81a211b410746258c4a3faa175c2eb280d0ebe1d794eca5a34b449698ea7064a329a969c321064633b2968ccff1d6a0c7c7dd4c23852a308a206c9d508ad102e205840d1bf116e622989d50c6514d69218535275a16e295bd0dd28ea553a7aac045296536ce7aa8db31435360e63d8db90622360a7b2c071106a3d9295acc5f0fc54ab677e835b1a71311e1888c46a22f2a8c20d8a209bbf377c6bc41158a2a045279bcd8b1e6e0f3c7905115a22a3c1488b83091d354a868c59256a18318ac23044ff8b3213fc8605275a4ea39cc18b8530a4eb0efc1e192749ce7327c739831d1d1522ee33788baa4bb4a84932525ba4ba496a950ceef0782359a8f5cd291cfa0efc1e191eaa27b44f40385299808a4a0e26687e2a43b056c6ea4e7b8012004c0784e6380aa1abc90e4c3b9e260d5c69742e9805e0ba2452c28b0d821fb241dc491187514f624784910a7a008a180c071107622947318301063639ba731ce7b061e398a452c83b114a0c849cc4c0f981e01c2661d2832532330c18d8ce2a5330c9418c8f32a5073cb466c831d1f154a062478491004615f429e933913a614fa93ed1070fad476e8848ac8a35b106c8b046d18c7a1b428cbc6470f261f9261dc48f1876008a460c64b118132f62ae899c995332f46548d8a997b4f2c654ccbd07a632a265ecd8d077a3622654c3c11e45303e6079197197a0c0c6544cbda32e3c4418c8cbca32f0c6c18e8305196d359e8cb91ad23b6359a938c34f1d79499e1ed8de0a4c71664aa341c1831207028f3c00f0042067a777d1e71ddd49660d7819ea47f077ca579352a4630054004819ea45f0bfc05d8314a443064431f935b22d947be362882e9ddf3bbc73a4e158086011461b4e058c0232c264ed1d72981322688387d285ff001c4ac82ff1c2925660038e0485ff0bfc6ee4315991225646ee8315192d32266e79433191125164a28c9ca3db031411750fb807e4c5c26687d09963191c8068cb09ddb0c747764d879b0e360478383cf1ded361e87d8d8707823bea87dc3db078635fa86cc3c31de73bd465f831d1e3d381e703830306223652703cc75060a31fa5eecfdd0cde4f6217cc2f921b242125edcbdd17b532c670390fa993b3bcc272cc9d0646139264ecc9d061632c28f3d35f23cd47ae65583031ce1479e73383051d35476e8cb83051ae12afe0598abf29e1394e9d88e52a3b347648ed8d8b07963c828edc3d7077e36228ecce75255a359a074c01b001a03a28ebc00b24cd474e05d8b5497330f0c5cc51d1807a065a8e3c31d1771469e5d391a6a35b0b5c17f91aca317006c00680f085f319b4337918b05f146ce7c88da707c63a4a8d7c2bb20f52b1e24a855d158d46b677783d71afa0c2c6ca4eefa6ba3bba8d3c17f0c65465e6c28d7d062e35926edc7ab2a6d37366ed8dcd1bd1376e8cb8e2b0522376a8cbc295053e374a8c8d0e118b143be7128c05056a38e2766c1a50be62672254c4a909f138fe39491889ab303fc91d4d0d80363b321e4c3c91a1a386c87783d107aa3744a118e229a1b0efc1e183bd078238fc6ea94231ab1) (q (ReplayFast.packedGroup 6 0x13847618ee51dce1d24abd44e1a8c622bc05d84e11cee3aa475587492ae51386a3180bb09c23cec7a08f431e5a1d14ab780eb00860f5c6c644e1ab0e55ac2708d391a7e0a041df8d34aad355a4457958f1cee3aa4755874915ca0d547508e171ba9563eab482fd2b1a3d047a1874520a5563653795878eba1d4c7e05569aad2561cac5d21d01dd5626029812906ae0e34445881b00fa071c5aa8d6cab0f55a4ac08071062e5616077958382b638eaac0d0411c1955fe03883171f160f5c5aa8db8aafb34c418b8d46aaef051407755759d860c5c77255698e820bf4ab495752aee55ee7618e5b1dca3b9c6958801086a2e22abcc129071134fe6a08d311a9234fc1248435209155deabb8e771d56348c1ab8a4aaaef0bf43a0957690ef3d0443b8f42aaef1ae414394632ad655bc004924ba49622baabac2fd115e53747618e5b1dca3b9c40088631112412476e8deb1c2f051405d8e16aad301b416586eb0de61b8c17e874128c622bc05d956907630ec4ab9ce771d463aac7488d23025200bc5c480531116206c03e81c71ada3754021815b01d50ec617e87412ad60ec4ab7c12102b655bc70643b185fa092443488110d361d0403688af2ae20ec438187191e821386094956e876302ec12a929f29c61384314858901d6151400480110086428c7288687229a0ec41209208aae335248298d46aad700b47d88f3b1a821a5cab5556f8d3600b48bf556b825245faab4d3f510e947d63b591f52a7e1aec8db556186b2557e1f98276aabb1c34562410780a604ac0834ac586562b12aadc1252575427e35f870d184e4d64863828a90071d7c096834f213e0e2440192b8942301741608a10aab34b6c8638212aaaf0fcc4fc555589d2420290dc02f0d1e397c90d92e4a61f1db4279954e942300ec0ab930e932314444c8484390862842a6ac8f729a9491e0a292470b2122ce75c88b329112e260948b88a5c71d0c9714f1d852a3c7491694f0aa9f058c2c840db8d16145c06d554781aa29e2aa0caf915c609c4557553f8a6e407aa9ecb1d16561254589553796a243d2a9aca5513be54be07f8a68aa4f298c52a847514b9548632287e6967f29541bd89de96732ce459f855f168d4cfe2af8a0e81f306f407c8485267d4c0ea90930301f60404500552193ce2a4c07f8a869c93392458342e585ca0beaa8dc9df01fa29a2a8cd0a70c65543e0038d60aa1b279c0698a90aa17001c71d53d59c764f546ea550599b23a441918f8a8f5b1eb4aa05503974627e2a80c77b164553e60bd9256a9ef2c5424a8b1ea9df034406c89fea9db145c7d744a78b32129aa75c77b16511146226845108255296a528c8ea9d31e5c0cd535f8012097c9af51fd831647f2a6cc4111655533e1238e0aa98f38f41ae8dfca98b51849fa54c3848e37aaa5ec08f03c5450e391813a981318046049142a96b3c3c7d383591dc53f9e3628fe68e131c2402a86b106ba52a613d88b30e5946ee2088478891f4a246764235891e12440119395022615143f5823497673e0c5d98e249067169441991ba888f09c41fc42e18fba0b8422354a78e72505c7ae427388de42fa0d6c27303594dae9b58624a933138c37b43ffa95a47720d6c1ad07fd525e36294128d931b2487154118c7e5042254c0990951524656887e0a6a71b249a9548d908e48ea19bc33700e10e8e1d18070a7d74fac8dd4b8d9a162e32640c74319013ff618e8ffca9131ac4a775483852653da9cdc39727352afe1858abe89cb19542724571805e15c232ac31d0ca9128634784a0904b02c44124c3182a230c2a35c2a12951474e19891d2a0d300b4834449f8a2e127a3c1c7a90f052d860178b60a8c7011c86d47338aea1ccaa30c7350e621ce40118686a47b463c3988735293e008c62f51f582a244fa066c02901992b56305952e896319ac2584171854205c22b6c56d15a93dae4e7923c82070ce407740b5816a040a72ec06d1cb93b2e7658d3506d23daa5f3d1f52a1e04a45f344a7817a129a6ddc52306d236eaa2cc6b1209551563d894068403064c1004205898a004c10251cd836247322dac5b50d0d16ee0ff84832a3612342dd54498e7215f43b9541b8a06506a0f2c1b1047243540f2544388de01c2a1fc39100e14b4e247849125a550ee0d8823903cd39063238e40a867343c57d542b9f1a3bf41b18d38837f06fc13f8414a84f1e5c5d153f1847e4fc27c8d4fd0b153d6e7c88e93079a3d6aa10c0230afa14f23e7c5ff0f9d506e2a4901ca83311cc4995417a9863fc2a08c6411635500e69c83691f190ee61dc9016a7db08e48e6537da71644ac4a0513d8a8e05aa32fc1ff047a196c3228c590cbe17546f3937d13aa05140a894e322792a360f881f5151913f630584fc9813302447153e38896113c20953e1813a238a8fec0d323f94f561918c8ea6f70e4c03840858db6486c04251fda19208228afc1b10c1a08e49bd915f03f647f29e8d3b508294f2e37a8d1929f94ed62f186c329d1457e0d8860d0f5e40fca7680b90b3e05ec8af43af836a1ebc1d753b188de1f8a9d0c1b1047208bc9cfc62b0fc14e6e37994128b7b1fbc23985bca7330d6c6fe48c78476231a385c5d30bc21c2a9cbc1f524f315940699278a71b242438c537984724682039c4b70a9201ca9b9d1b726e64d821d1c39307454dde47e8688a6e7) (ReplayFast.packedGroup 6 0x1ba414cb1f165a2c545638b3080df009c037958710f604844ee8db514f2424cac38a5110520abc69f4db590f61dcc2c1857d13ba1b146da87e30f2e1e140434db5804e31863508b5da0c61fb2414ccd9198631047c68f8b26ea3e1401480e30d2a20a44088b5c981f296c0e38d3e94b736e463d85171b6927764ee86f32b1927ae90d8ee7069e35224eed58714de1dcc43d857d0d8a1f8c3f387850c8e021e5338a6514d2021c535492994b62fb46298c551496313461287050d2a52244948b5c90f721ec013806f13d6277437784c72176561c6308e01025e33641578ab093bb009c840887b00de380484089dd29ba3ab460750bb956a41f2700d0bb17da314c626851713fd27aeac38a6f10f6009c03789eb0ee5295e52b89dc98c32fb46298c551496313424f87050a2e1a546304a57804638024f5c6a104a2295c01189eb09d2277c4ee94dd181e38060978c8f1c024e0a85dc9e913fe0abc9ba49eb8d42420437e86b9181e3ab44f582af13d127ae7689375053227aa756c12f195e0a645264a578d42561c290857521021bf435c8c0f14b6276c1578a56981f2fb46298c251882313414b8517155121ee0378027057621ec37886f52102303a69fcbed18a6145c6264c3b97da04cc0704c0fab0e303c5038a5b026a04bc290858b19d5303e5f68c53189a145c58f487bab0e21ec5374a5b825e33c46778d3f195d27764ee8bed024a2fca43dc06f004e1bcc8408a570d8a299c53289df14e21f0c3f3864714d6125443d812f19d1295e66c8c4126ea04bc4f0433f867e303a525d53917d92776094812f18d501be03787712b1901be037958713ba055c85d49dd80de009c98b832f058e561c5a08ead187613cc3b98a5a928f02a4056860d128d01be03780272536561c5378773028a30ec52a406f804e0114ac3940b258a03bc07582fd016e30ec52d89dd0ee2534c52586f314ae4b941c3812900de222c6a48d2b10de4b7aa69d4d3184a55ae14b8c40a9a70a649e2c2af1da132062698c80a5cb30b462a8c25068a0e1c445888710de41e4a69419998aa3104612819918714b160138045258a03ac00992e3051a4bda971d2e318a20abc7c452e385660ac462052c5804e0114a0580eb016e30ec5258c3b2b0e009c15d877114b54a466168c5312ee2fca7a2cc411a723e2c5238efc987730ec1a583491a91236e7878c511f76291c6a242a79d860a447964027804e0a9c1898bf506264124013c2a71cee009c61982a91e59138614b8e90854f561c01388af062602ec27082a71d52236c72d92911d4e4a7475192e50ee64b1475248db89c20a9c01388db1d4e0ac474842a7ab0e009c457831301760a9c1478f451dc63b9494e8edf25ca1dcc77092c58a2229e27a2c02705460a9c7c488db804e0a3497c487790ee30641598ea690ef0a9c1528c5089c3009c2708c19055e3a42270c027054a0a8c620402789c2009c619887705fa0c4c01d88af11b62fd60a98e0c90ef009c2708c33258a1dcc79e8f411e861d143828e7706262d046988dbb1d8621dc79f929d05823cec2888ab890ef3d047a187450d2e1ab4ab58f3b10ee244c5fa92e3278a3d1243bcf411e861d1434b890910ed4b1618984e1004e30cc01d88af01764b12925c313209300ec9254ae9a0923b72013d587004e42ea4fbc9f70aca2ba2ab5c4cf13214b7e1a892de804f138445783130176009c62a92e580764b160ab80ea804f1384189802702b6055c6024027ab0e1384457831301764b1417e80eb004e00ec0238c1918a6372c38288658d2e2192962c07111b600ec90ecc19062e314a90dc35106ae34aa72fc6ad0d623b8a5c4d463142231345f9824906ae218c444838693971c1443246118d2e4b1440044e180da0c4c45784e12ad601c490d861117123cf473b8f411e863cfc26a802d0d2e4b8c4898917117220745b08f3b008e236c0908e63010234d402989cb1a612e26308806d1712397c7548ea71d4a1c1434586ad09aa4b9448882ed11e63ae469a89cb1a460d5c291872e9cbf01b401683171f6e3eec09a84d50d224b9473189171a6a207472f957d13970b544e5521b8626560403888af06262e24ab78ea72aee348c90d8ea3008e487446d5573898e12baab7c071062622bc18b8fbb2ade351c90d8fb1008e560c46d521b89a6486aab7c317028a236c0218db907ae3e2aab5c4e105fa55ac73b8f411e86346c829556bab0e13843b8806d05aa2942976cfb71d5204d40168081098e13442ca8fb089c30c4c2708773115e02ec9768f3d1cee3d047a187472ad60bf40788a79008e144479d556b9e863cf43a39052aad304d40948d42a71b05046f552edab0e0c4c27090bb8ee629ba70bd463086a385a5c4cfc1062e3aaa270c4e11712385cac04d738d6235cc9764e17ab0a01c418b958a9a7f1c144594b8980aa518c45782fd086a39dc7a1802d1b96218417692e125be34c41b38f391c2e383221ac2fd21761d7417e90bb1a7e2e246a48eab069e55e401684351b952e2675c886d05da218c44388011712348a85dcfc11d523ae401690bb1b9534fe17e8d3f1d463aac34a87051d724e344364d3f85fa22bc0168dcb10c2218c17688891d7234fc7d58e171c7934fe1a6838689c31384a3195772b02561c45780bb2afe3a8c7558d231d2200bcac44d35aaea396a270c2fd2ad2))) (q (ReplayFast.packedGroup 6 0xd6c69154c7a98e5482ad5ca1d1f6d56a678783611f4d243e6298c55121e3142640cea91d563a9c60c8c811d45569ea2084251475567e7de8f0f06c63512a63c29f052a3a42825d04b195d1036a63959f081a3b92ad2cbad29333b740309498a63f35247db931f19dd568e2898ceeab433ec467483111e15567ea638d3f05423eec28b8cecab3b5674acf5577991e55dc6ea528d9f7a0d9c7d342ef86a60a0c14282ef0fda19ac94653298d5a4ca2acfd04b23ca566cabbc6af0d221b5491692c2975355dc5d4559da3ca0a54acdcfbd06d23512acccd4718d60c8c69155979d423ea41918ce6a6570a0c14280132655565682591e506463f041b48d46ab2701849ea5591a1763b92ac7c24f1dc95636753830b1e1d55deabb8295054230620b8cfc11f763aa47888c531dca1a440b8558bab0a351aac4c3631a8d5616691830b1a5d4ca634882ad265241a2ac1cc2d05c62fcaabfc3631c7955f66168c5506c62fcaabbcea718a20a4c77154c79f5e31341508edea933531c6f54edd9dba526477383591e253b767848fab06ba3b724b6c5d327ad15d64b68575299954867718e5b05563b42a4cc36706c23af2a00c7050e32243c34b8ea6a63f144c7d8521f829a4f528f2ceab06d2348a85dccaf0646396a825ccf106d231aa1a0c34123c93c8e752832319d53526a0085150a2233a25ddcee1184a04ac6954bad975a3b9c75e83631a552eb65dd8bad06ba35225ddcf1306d234ba50ecf0d06163a9229acfb906d2350a127ce5b06163af2013d521004d04b6022929b01de03ac77882fd016e1c1c8258d3080df17ec29a4027825a3d041278bbb0f56009c79f87550fc61e5c53f92cd1439009e5dd824f025a3d04ab780270d661f8c3ca87970f2255dc4578ead0dea41f479d806f0e76487c8a7406f8b0e37e40374a1d943a066c0c68d8c9777093cab780270e621ce439a80232569298635986f1190a3ab206dc0b10246036a52fc6af0da90a9e57d8a5f14c1093e12787e3025a3d040138a6f0eaa3cfc9428bbb14ce1d6c79e86a50d661bdc2748f3b0a2e331494d82bb14aa4c7c1534bbb8fc6009c457870d025a093c5dd8f412ade29bc3aa875b1e7e3cf4359928523fe3fb405784f30f62526495782ca92d31d5479f4779a7d21f8a2e6c3f11e450a9e02282bb01d602dc5c3424f825a3d04ab780270e721f8c011909b14ce093c52682a727d241f44b442a798c239dc8639307054d093e533956f0e72008c84d87850e823d0414695350d4a41f481694611e763c8c3bc84890d2a093cabe8f3f0a2e331485d90831de20bf43838ff51236247c47889150d5e3b0c15c8c331e5a134c2e6557d8e721c8c3799538aa6b1d047a088af062639dc61388210d2e0bf479d824910d2204447b87210e3214443338f3d0ece3cfc36b84c709a616240ab8c32a63f42ec0a28b86825b5484096837d14de1f8cab7923d263d3ab675687e2859f0c4c0ab82cea63f04b43f18785004e1c8c39c87e70c8e54d4abe51b1a75a4c7c8d8557da912504ca9c5535804e1f8c39c87e70c8e18d409687850e4654d49cd9538aa6b1ddc2a38a6d14ce29c4a9a8a690be2237646e9212aaf70df446d87c71e8955e60f081d90bc555be1288255115d04b601386b321fe04b4ab795792aea22bc64287132aed55e63f1956f0f2204b48ff80270dea1f9c3229577115e09444b38a6f229e161c3b255778fc61e448ff86b304aa1c3490f8c84aadf04b43f386452aab29bc53687f714e104b609680270d665554ab79575115e273464255758d663d54a59833f00223212ab7c76723fe1acc37e81d30e7229345368a7114ce29a42a584271f0d555609687e30f0a009c39186f127361ce43f386472a7329945388a6714d6169453452179c7638d42888e36825b04b459f4ead915e46c441a4c8584aa1c3495a412d804e1d9ca4487310e72273c4ef8c85115e0cfc1638045249a04b2642d1ff04aa44b4756812d058e485c1894c61915e1c346424b3f967e29ba206c517195d0b964ea840d05c930ee6308c3aa9a705143bb54a984a23e141308dfea9132954526837713bd502e2d28aa68d771acc35d87d6a65b3b842888ede981f2c7c6078a388ecb1d743b28fb686fb1d743b18fba86eb0dd41be8a9ea62f38e46f592bb1a2d303e6079374a5bf3ebc6a092bb1dbd4b1667481251a8149c69818d16a437542c03850bb865e309a81ac7c720693e1635a84589bff1ce4011873128c244b42ce8dfe9d5b04748db92da9c0336d469783451a5536d61a4927099532fcc1a48c2c98c304d40978cea94f31acc35086fc825b55a4627812d17e525be16686bf2929038e01f932c80df161c79e8b3b0a222d2a013c0e300de3d047a1874512de29e401382510fc61fb43f386a5225a18a4323871120fa4a6c4b4cf3b0a2e33120dcc1b908291b7e28b85151e76555479e40e3804e01bc0718f410ee61dc437895551e761b7c1288db5198a0cfc28b89690fc64ad4a1194b320f60bbc654800d20b5038e071806f14ce1dc43b98f41004e36d46628c610a2e13a479d4db581c61dc47aa802681c701bc01387710de60aec76182c718660a347a18f4121023cec3a280e3198a145c53340e3a5361c2477840df8d6252a2001c0df0006038a037d58700de1dc453749dd8052020243dccf106a232ba037c02722aa) (q (ReplayFast.packedGroup 6 0x1d04147872d0ece419c83bcc3b13d1419e3a0804526460bf41979053985a0d141c3888720f24934948472d98a631541a886b10e0a414c5258387110e23cc3965053a6460bf419792e48dbf011c0088f41051e3d5466286df1551385e1898e170ee538464a3853c81e33d0434b8f430ee605140788d3105fa384497040df8e0a0d9c06f404780220a3c82980470a7b55bc557898123fe2aa482386fd0eea160c555854b1f6d011e008828f0a7a414c6298313115e02ec4f4813501d603bc7db8767008d414e008828f128e14f221ac02d20ed011e3b98313008e10d2805c7411832487462686971fb221a440887210e3214443828c4f0ece31524a3c313115e02ec065956f004e2abc4c08ab30fc647fc39593830be21e145548aad208e1bf43ba8aab0a96478434a849d128e402c4f4858301ce48ca805caaf24f21dec0fa8a8309062a924a3c74101d603c4090858305fa45fc752453d86263d040138aaf0fc647fc3958aa9155a20848238f3b0dfa144479e85830a791f663e587cd0fb2251a270c7451e850a660a98dea851f0a3c14c84e1184a00447618ed10562455477144e180220a649e28ec285330a3c0088c0f05310a767a08c331e7a3314098851513fd0a6614e82992ad50a76619829d1e590a3e008828f1d86396c1518ed0851f004414784e11ced0a3e148828f1e59277602a89dc9b4b523c1174983815e260a607c03f17fb4eb43f1466d82ca55922e5cee50eb63b822bacc8f026238da206c26704ca19b48fc43c986ce0d946a593392b3105c62ff860920fd00462e582510aea05c43f186a5284610343c8909304d6004401f83a117fa059487887ab0fce33dc3138587181e0f2460fce390eaa38ea1e4c4e3252e0f22607c1e3181d2ff63cb87910f0a4c7c5428b1b0f9a463c67b882709ee428c58f8b1d163228c42ab947e975338dc3ad8e3a881b172c2ba8171250a1f9c323907d150a0e840b1815107363c5c19395c5163e10345584a859f724c7c58f45cb82e215d43f18785150a172c3cb8ba9149a2abc5548aad1562158c6494ba997fa36940b195c3163d172e5428575250a172c1444a858aea0e822e5cba902be56e22bac5750b960c9c41a45cb82e2172c3f38a4d0c8e2abc5568aa922d627a41ca8a9f00e2564406c905315521f9c3238629263e33ac9ee854b123a2aaa2e5c57502e2172c1ca80712b22419c35a872b150a2b741388af2950b4c7c8058c1f1509419e3b681631751414e3b581512b29172e0b8915d0fda1fc43f393f50c52419c2e5905316322bcc56e89ff163a09c42ac8ee0a0a7414c3b7515d8ed25002833c76d2801414e98f929d2017414c8ae8f6505263aa428a8ca29ecb314c28a8bec9c6b0534ab245758aea0e540b88f648aeb05c41a08575158309443f190ff0fce48f43238a4d205a118455689e9155e2aa49cb8aa4957732bc61281311dc115d60b883410fc62ae40b883410fc61a94550857504a252643b4876b139e4e0c55d80611bd51cde39b92b495772aec03094c7054252d255dce39054230122bac39905fa05c41a087e3154215d455cc03f27592a8687f87e304a21cac91e902d14aa118456c8ae115c627d49cb8adc8aeb1d045d687690ed654a42ba8ee5195e3af45dd8c251dc21a2c01480b30e0e14548334575854256ca29ac2452ac905c671a832b2aba05c42ba814302ba05640aa8751158a274c336854126424f9c5508ac1157614d42a58ab89c6b15d40aa815902ba05c480582fd066a4f9c3f187e70c8e38d47dc8ab09c6b20840aa815902424a148ff918f104e131c6028deb1baa38d402a9310a01756d42ba4a5194a22b040c8863f0bce082480585a88aeb05c41d0428995622abc3fb8ab282e305c4195955d051205740ac876f13ae02ec5aa83dc85134d2c0b8c17127721f8a0b8c28902e21da43b587310e6a15d44e792b5003a003c075457581961f9c3239401149a2ab4a518ab282e3463c0b8453da2d627a20b8c171051305641ca828882e31d041cc82fd0a7a1dbc3f387e30c8e20840b88575175a500454f453d8eda14f483186e90fce1fb43148711225a495400e80eaa0c71fb48ff9062ab471afc98382870026431c7ff4e819ed233441918e809b4b50045fe930f253a568c6d255c5ab8a2ec23a5c74b1f761d147de55c5aa521d54788835b1a8d1d2e3a587551f81570e6d2875b1d523b941488f8a9b4b36947c355839dfa3e2c1858e90a0a7414c62753e79bd630141498dd497fb4f9c5fe8ed0a7cf560c14993e71d21560e60c829118813ee67dc8fb70eaa3ed27dcc75b0ec23eea3a8c7511f721d147db47518ea21d6c7e055218d4e013413583932109531e616835918955006a9094c71f120a4475350539d4a0a4c7704d419f663b7c1b48d409e27313c5f6812717e532067e08ee506ce3ea229ac5351dc1243e3e3839c8d37560c62a4171975232040b88fb11f66414c62641719752092434d88691022243c7898fbb09a605c2789d4011fea3c4aad7d5af183157067dd8f0f062233b2ad1cd491f623524ad152ada55a3b42adfcfbb0a2a33b241ec029107956f67dd8ea7104a33b2348c68b0d223aa2addd58d1f7556e66ea8deb052a38e2adbc3952b6b056490d55b397e60d6c61655b19832314cad7c30b185935b66ce8e81078235b26cec3bf07ae3672ad6ce691cb6) (ReplayFast.packedGroup 6 0x18471d44359d520a34486835b26e2218478b87971b961bd48e14225808e558c084c1591c75011e00882c9058a0a3421a804700e20e44112875b0e8a11741a0810900aa2e1c23e88b11b7638f2458c6b32a7d11f614682c500e20e443ad83410ea233ac7c38ea525b653c45d4842f10c2018412288b11f4a08541f9847c970f0d043a28011051a350c76e8247048a070c10a8b871d56348c65186b3203e02c40918be50a42205e082882b102d2e1e0e18011051a00b44008867103a2e1a76ecf091baa02064008867103a00b45ae80809a871d6c1468e011d4a3c8c5d48b538386091a084cb5318322fb46278c5529e21acc80f88612a7e14844158bf300ae02c46028247048a06c410a810906ca312c3f593cc88bb08943a2875b0022011c0388391086a0b24162828d065611746a180551e7230c47558f8d100238f4430806105da3b74aaf8faa9e7301543ad82c5051a3c347c38ea5100221841768ba900c255847d24d43989e30c462a445d8eb60044146845d00aa2dcca318d431e723a8c6918e69005e243440b8d489e730154016880110ce20746a44f23805a4c544004d43851a37f468b8b651ba92dce7868d431d4a2d9648688611001117660c8bf3185a313c486946310c2101e1248c4c844b00440238071072210d416482c5051a101c1a08a0716ca2dcc70886b325b654fc863857500c2091c1228221044a1fbc22e85d303d2375c3f14e11858a36ec432c28d1c7a323c6ea870510ca53c26ddc0610fe12dce1a08c1917da1a5ca78886910222dcc62787190e061c14a5c91f518a92dce5f694f110d2204434b8f650e412d96503834104aa2b94008828d1b76380470886b3203e14cc7848247048a06c49c488d31ffe002c00f901b0fd64f345b9812316c93c2664781231a2d38468f2904b024655c2700ce0119d6048c6a14e01826204ac6354dbb95ca2d4c60c8bed17e620941b48365189e315462587eb180a091c12281b12799101e008804700e210d419580c7080e36ec61880f500e20cac21a8ae507220b141b9828d1c0201841228e111d4239a4784869710020fcc4348b31140e520c40892b90aca3c32750c3590e0e3a84308924f1f4538469fe8359176538061468df99baa37f43838611249e485a6ddcae505923636a6389f780c23012203c011086a011c038839106562b9416482c5051a56b420395b300aa00b44008867103a27dc6a4c24703862e1e0418b5d898e1642203c69700e22b941c882c9058a0a34203802d1002219c434881d102225ec55ecd4306b63c324bdc05500e22b941c8828d13ee091c0e1807d010604ac4bd87071a5d27de9cc8d16880f30646278bf3185a1a5c1ad8707121a27dc85740c7ab4a2b92023c011086a0b1417e84070682095402387451a962b3c359870d2672407c00f80c7073e44443f192b51fd9011e1628aab06820bf421a804724de1ad457d83f107e63a0422a959695573a441918cd8808f0b14164804700aa0a346a580df2b2e564c162959515c9101e20382fd15565574a6887509557004416284070eb610d4ad5815d14c1101e17e94d1080d298617e839e93073e3406f8f82880f0bf42038011051a0b14164843513062984aae95ab2b1604ac1838159140d2986008843505fa294468b8159073d29465728369073e056471e498385fa313cad8955d18aa1c146dd840717e5251e1b38c4a886b0b24162828d0e820e5c1c9876d0ed201c40778f231a961c146dd9599051f011c02a80df026b564cacb404798320c8c5f6401180220a3c09a8947086a04d4023828f0022260c27091550626032c5284435826a0a3c008843493031d946fc8f40886b4a144a34135802210d43b88135051e55bc4c087310e6a4ad221ac135051e0044530843494af38045c34435a31e04d61478011004e04d43b887390e462acc55587e30e561e1421a8aa9155a504ca0549699e823b0c79f8f2d1a623bc4487c68b121d04d6023828f002204d43b387392ade009c3f18f6b086a45547089534826b011c008877309e6418a023c011051e011c09a894795620df61be89691e8104d60088947026927b64848ff4929b38346988b971e71251eab7923d0fc51dd67a08c331e7e3cec2d2c68b09a600bc7314135808e00443bb81350e460a3c3f187850eea504c2be8aa715662aa4555872b0b4a2ab23bac011004e0a3c21a453da14222d221acaaf13d21cac554916b155904d602380110ee21d2c1478ab0808f0a3c0088047157a4a12023c53d00220a3c52b80470ece3b846128ee51d861d7409a9575086914f6008828f008e30947728ec314ae1d9c77081350a7910d67618ee51a6a10d472d453d8d661d9cab787e323fe1bf43ba894727d214f23bac9ef129a1dd44f64a57a31e00440238ec31dca0a3c4a387ed0fc6418c2f087b71da2508c809908e808f0a3c008804714ae2af655e89838d6655bc3f187910f2a3ab4386898319092af62708ab094a31f8c3cb878514a22af252bc011051e011c52b8a619302298252bd18f008d1cb60c88d8c8dbf402c6294047808e4a12270d58709c23d02023c6df008e1a8414780111eaa1cb43b3853d8a7a424c6a48aa88e5b00443b9858316b91b7e36f8047051e1cb43b38f5520ed1cb639686df008e1a8414780112ade3d544c089e920c61dd452b4f559eaa011a396c6df008e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x32dc0988f0c816b3e940988ce6812730c42ba4035802200041a082c3008e024cae2803519de351c05a8c52806b0d041618755006a351467680b5824627d2049c01100020d04161807d140e024c6778d470246314a049c07d140e004400083410586011c1468035073e0bf45729529255a1abc34587c70daa244c48480931fea34ba049c12306b632da000c00100fa011c04980c708fa3c42049c011008e01f400080b5016e03d406583730eaa281c0778ae5166203442a38a17027220dc48089f3293214dc2c7811b012618242fe847914dd03463aa8ae505fa02dc068828d168204d46fc80611d4239a47868801245a51aa09acd8d15c9034619a9054816b02d4063cfb918621d2a05acae506ce52d2000c07d008e00440008d47016a0cd407740b5851a3c447dd86af206621cc47b835b0d222b947dc8591098e1b643dd8f16800301f40008335073d00d66288755018d000603e804700220a3400080350eaa1abc345839f15ca0bf4ad68801005a219c434881d102223dc4bd86d716ba2dca01ad5bb1e1e35145b28ea68003032c1b9828d016a1d54357868b140e03441cf8ae505fa56b495687c70daa244448982ed10c63f6400080352332106c5378b311472028ca33813c81a356c4616951d17e502d662895291d4e00ec7c483d707b20efc78b8db71f7e3d9c0bd8797033d01f602380110726172c05a807d1f7633bc09a933908ba01c44fa8edb01a2296209accef17b20e4c4e98741051a351c09a82c318a63e2c09187c713ea0ba41b483651f623f047d4804d0d4e49bc9398456826b0e4c3a0828d02e63e2a03ec011072602d42e580710e82011c1468611267243149c28703026a0b0c14780550e121abc345872f00521d443e386d51222244c48b82ed1212207497483f307e2205c03e80d52515205e0e182471c66386a3a8c05513060184712472f8d161abc6788cd92512037c36a88b112220fc417691988e1301547de80df1f4e0d9e0308e38851f431438193390e8231445f68c5518821abc34587c70daa244c484828f06ce0f264fb8c4a851f01c476d928a826b4ce4038828d25a2352c14786910d5e01c499c8d4b218a1c0c060828d00b22aac08d87c70a421b5448888f30e5e0f2409a4611816a172c00883930e82011c146861105861c243b5926f0ea2015470089f5102e1abc345883d0f8e1b54488891705da207497483f307e222c401489dd09aa01f40e182471c6d22c6668845519cd20f666c883d1f0d205e6a283651f4e38e422a90bf04891d466288bf318823c4c357868b00ae1f1c4fa86d506ca244462582ed08aa46641f88c388e13004402385cb016a184416183930e820a3435887092b361abc34594030f8e1b5448882ed25d20fbc1f88ecb211a1f8a384c9f51e121f8c123824509e206c487081e88d6331445f98c4118aa1a2c02b87c706d22912308c39300e21d0414692d1155605ce038959900ae1a4435787c7148a1b541e495951222565c93782ed08aa46641f88e80816b172c008839300e21d04023828d0682570416180b51e22314c6778f8b00aa1f1c3848fc10ed63edc26a817312f902d605a85cb00220e4c03880472b821abc1a082c30e820a3434586b10daa2444176853525d218441f98cb900c25592308c61119b114d65f68311185902d6008839300e2172c29a8215008e5704357834105860a343a88f111a8e314c677812301691d4600885cb06820b0c1c98071008e57043a0828d0d16031c02a86b1148a2eb43b58e01157a1354a858b5301091ac63e392890c230c4477e45cb8022093e1c980ee818f31446168bf3121e3102023c011058a011c063839100e25644112c1591bd5031e02380110592089435880c7073e0cac12788b10b962aec503424f818e004402382250d620e7c19582fd1dca1d4470840c78022011c11282c51cb60b246128ee5051a0d041278ebd0e0e031c61885cb0c22493c99640c78022011c77282250d62031c3a8c7451dcd1ac616482c507261db403895912b1e02ec5628fdb1bd631f48d590a3048d089600882c9008e309469580531dca0b1411286b10ea201c41958caf170e048c503475194c21ac60088047058a0e4c03880ef2b2108961648c251a56014c1628e5b005a3b94146824f00e225e41c98867103a1ac411285ca8d6330946958053140e2eec112cd491bd5011e00882c9058a011c6298f8b044a0d0467786b100e20e4c1c88751102e4b6c45890c71f6e04c471d80612aae3ea240bc04700220b24629822519de1ac4038839307220b141a087511b7638ea22ec45d19011d4602a828d1a8e1d44359901f0a4238ec09180b1048e09140e18215102e2f923a8cd471f820da48c78f168d6300441628225008e1ac41cb8751029a38ea3a8c2fd06823aa47c58b6f0ea22b3c359901f24de33ac08685dd0fde11541df8e808ea31d44675c1651c752dbe17e8ae5079256547d4926f08aa1ad45b78e808d63004411280470d6233ba651c0d12a8d1ac617e82c918a60e7c3b68fb7086b04c4a7789de844b0044164804718a601541628ea9005a0a34112807107260e441958f11086a351c6518ceb1f6e518c6188dcb1f822184358835d287133ae71d80611f520d644fa856f15c5328e0238011058a0b246298ea9005a0894038839306563c4421a8d4708fb2b941ac8fa908bb) (ReplayFast.packedGroup 6 0x4b04070812d258a04d409280d31a8a34e40b8c7c7164104d66768c6b25124b52096c9ff1412046e9ba87c71f7653b467640e19e823cb479f8cc5206a3cea063c001009a031a06fc0771809015e123833f0ee21c343bb956f0b12198439b404d8002011c00886f10de60c4c163805704be01343b38741051a42042c4852101be24a450489ff26ea4fd4a0740df9e8230cc7a180550e0a35cc06f836912990136189829d18761f8c0e2804c80af0044000804706260b1c3798741004e0a3403880570ece53bc2c48cc519de2fb4678852110f61c146b9405786260b1c14e8c3b201a013698f89fe808f1d040008011051a015c090939b008e0bf4026832f210203843bb924702ae295c3ba88db02364aec5f940e18022015c9cd8047009a420419782fd02421d04000828d0de20b1c0968767026a0504706838f11162224437905d1212038471d80550e8205c41a2813c82e33c2c5b08f0c827b4b7413d40e198a630b462680e10e0e1a54288871a826b015c023804d065e0044378812d0ece0b1c9cd908105fa04843a08001051a295c3f187e70c8e40b409a8f45071e222c443886f20f24a4402a827b04ee198c33383f1101a3da209acf41186634c47788f3d1e76243445b8b60825b00449cd80cb00021dcc0a2857d14ae2b745738ae315b62b7c39588cf15c1013602b8001002204b402b804705fa00449cd81210e8200041468595009a04fc0a280f1071e222c828905d103604d402a92ed10023a945b08ea2809b015c02380112736165400088af01ce039417e81210e8255bc146883b009a02740ab81530ee61c345fa838f11164144371828d228a066ca6b8dcb1ba901369cd859502421d04146804d0ece03c41c7888b20a2206c09a805525da20046918ea51d4614444014135880e3062078cf411cee30cc79e8f3b09a22642026c77301e2385c629804d183103c673b80f11865011e94c805700020044023812d859e1dda023c057000222bc94080bb2ade00448c58c27011601c414680471c2e56043b940578e820004008828d00ae02d407782fd065e04b400292452999001652b8969070e222c443886f20f204d44868d471a8a4c24357800504f504d6787829b1a5d04b60228741249a0346022807d14ae034408dc53d11b503467a0812d0d5e3cfa063c2d3002102d600082cd0021024e630931b24e1015e02b8045249a004400080ef065e1bc452b80cb004e1f9c3238ae729462b8203ed0531865015e000924b00220004165404d8d2e1d043b3946318aa31344e58248808f4874619401f885a17849664001808e00047718ee500220a340268caf003e04841c8807121760b0c61287e31da213c46bd81c704d2403476f401f809a011c0008bb1003e3b8c00887e31da237ac3e38247166a4b343cb8d1915a21644542404d800208940238001002237ac12387e3009a1a9419a9082809b3b4472d82d103b60f5c6bd401f80023b940238ee30d162ec4008828d072e0e4c038801f217632bc1618311184a3b4475e87c700ae013469593391dce397c36a89131172522ca908ede809b048c1748edf009a1a9cab9808480af070ca61401f80220e4c1cb80ee8003011c000801f1f72059460f401f80ae0044000839100e20e5c0908047051a2b9403e801f029205440a69339270a4f5471c81351c760154345872f0052398c26a84d3201a3eb200fc0110002015c03e839715ca09541c88121008e0a3404982c3016a3eec6a38c531f160da43e38fc1166a0ba43868acf0fa23ec400f86a502e249f205ac011008e000409083970722015c03e8093058602d4567800b250502d65728011051a566c82594030d621a2c01487c71cc62cd426384d30fa235043cb907e812701c414692d102e6541203ec3970722050c0ac955d14a2345a02bc01100020e44038804700ae3ee40ae866c80af0044000839100e20e5c0908047051a2b9401a8341058638d403895c1068256cc95687c7166a1f442788d83038e0214269900d2b4100d61c895b48003000403e8047002200d47dc874b00ae47d496d40578e960e7c19382fd2aba3ee4146805701263eec6778ea90d5e1a44961886911ee3e2c3e38b5d0db1024e3a5839f064e0bf4aae8fb9051a1d546a28ced1d4e02c4a78803110ce419440e80b518a2031c04980dc818f145caa784eb1f5d02d65ae94aa80af1d2c4c78f17190a1aac05a8fbb19de351c754869100ae489c96140b58eaa35146768ea700ae489ca78403580fa281c01a80b519de04f453740b5800201f405a839f064e0bf40608035008e004414680c703b201649ef80d102360184123822101461fc485e853924c6136454241d98022011c03e8001073e0c9c1684135980a31540308946818f0e7c19382fd15ca0a346768ea71c721a5ca78806110d24a3440892db23ea3ed4adf8720816b00d403e8001008e00441cf8327016a281c572839f064e024c17e8255051a031c0688247048a0764047809b026a406c0f9801f1ffd04d609a8a6f166a4a2409ec0d3163d04d63f592cc81a355dc3e38e24818f56743e39402816b0b440084093851a2f5c6a28ced2b3656f471c812306ca3ed4123824518a23e9c05181b103c2163c29987eb0bc500d6000807d06560e7a000c047006a031c03e8a07006a0044000834105862b94a4c8d8d0126018461880b506b2)) (q (ReplayFast.packedGroup 6 0xe840ac8dd505523892063c0c702b200e4abf8dfc818f000415f934f25ed02d600082bf016a1da41d08159180902d64eb8c190d2e30b4008800120da40ec34d405790223fd201cc39515c9004600082bf05fa39ec97b400586162d92000c0390f76001477280011d861d74008828d00ae0cfc1898caf063a031c77180b51ffa4bd41c78ee11a5604bc6128deb217a2e5c5748ee6816b1a2c05a40c7800a015c6578001062600e47728ec30eba004437886f502c22c7a02bc0051dca0004761875d00220a34063813d059a04dc5a08056826f0a64a3640c78072001477280011d861d74008813d0076031c0ab86f1163e46e499640b59116222448a89090db61b5426381612571015e7618ebd060a34ac52b91f712ed00e600080051d863b94008817100720cfc1898caf00ae0b1c77187770ee23b4485e87c71a560494504939b02c22c8201cc171000a3b940008ec30eba009c00880390fc61f9c3238b1f08f2208476f932d29ee055c05194c28073032c0b8806d000a3b940008ec30eba009c008828d00723b8c3bb868b0a8e055c05a929b1da23af43e383050e0e28245998deb048e028c58b8919120e20e409b8db5101900e60b8803b000a3b940008ec30eba004414682c70dd61bcc72d8d350d2e05cc090917f095e00e476f4173800200440b882c7249505c6000801105a600146128ee500023b0c3ae8011051a04f41898caf00ae04bc18e86f3071e2224484813502c3145c8408ede827b00440028c2500020b2c022813d016e4e34075413d800a3b940008ec30eba00441468d2b148e4a6c75e41358e3a199439040d185fa43ea03ec1532429011e2f78cbc800b00040138011008e0014189805700fa0b1c1be87e316622c7c3cb8b2d20fa06448b58a5b140e02740cd407d808e001402b8001067e55bc00880d109c20df438686b30dda01f2070c63308ae03147ff40d1808e001402b800100220b4c58f8313067e55bc37286f521024c7c69f85870a4227143f18797190a4ad4596870329ee3cec4598fb280af000401387e70c8e11e431483130fc61a9419f805709c20df44c086b32a7e1bdc80f911101a228145998b1d01a6528a068c7f7141245ac590405780020c4c01387e70c8e41f458f931f0a8e2cc423c87e30f0a2a743f38647009b064423c4005800255bc008804d00ae0014270837d058e1b9437688af0e1a02bc3408c84800b015c0238001000a04fc0a98bf51a2e0d3c57240058022000402b828d018e0b34077929b16820bf400240c7858e412202bc04d008e015c008800106fa1bd437684e10d662604ab785870e7601f605786812569015e02680110002011c16982cb00ae4a6c03e814501c101f658f8b310dea165458a855d1f5a53dc9548b2c80af013402380010022015c1be8ad31301015e026804700020044503828d01de2c7c17e82cb008a4a6c075807d016e034437a91b90b2255a484e404d808e00043f187e70c8e2084026805702ae054c4c09217163d015e000801105a601340238001004e1f9c32384790fc620843148011051a411c7f680c7253604d44c0814500ad04d687f87e72536191c3f1902d08c2009c23c80cb166a04b658481f52441038652b8ae4818f1e1445780c709c2309c80f82fd0aee1d9407840c78242032c5988b1f0bce031c2a3815b0aee2c9c8f0849b093a38ec6ea8e0d062e45fa063c0cb213a031c0a09216818f179c263812122222c9c2a5920123c2313c7528055062e4c42026c00100220a3407782fd009a48545a080bb115e0b1c1be8004809b000402380ef009a011419780eb016e015e52b8f16809b000401380470fce191c23c80ef009a1f8c41088af017603ac02180570e5a561c3ae92191a8e0d3c78b405785fa00040138011051a03c43b2804d96622c7c8b58a06808f00040138011051a1d04023833f06260134090939b00ae1eec3788e430ee2420406381610296383409a80e11f76351c96a8fb081c30c7498b40c782421dd4063812d029e4ce417e838f1116245482e881b01c22774119813d1f5e1abc34586d4827b522c71c40e198a23134357868f0da9015e02681210002011c1898741004e00441468057058e1ddc0b0814b2582038409a931719860c7406c81711f75015e008800100ae0b4a096c0c7025a4b7c1c780331116222440d8823027a27742698fbb2936351209ecc512ab62fca096ca4b063a03647dd8d471f620d3c5ff40c799da33bc5f685a519d1015e000804706260044026939b02420cfc3a0828d2102015c3b3857d13aa031c0cc814f025a05cc1c7888b10de184c09e4173863a05cc7e082ed06a248da096c87b204604b20ccc0110002011c026939b0626420402b8767018e0cfc2be89d502421d0414689eb071a222c4378173027b1d0414687e321fe498c816819900aa3ae409e8fc082e704b4525831d1d723f02096cbed1d7233c2063c3131e823cb46628f3b0a2e1f8c39593f5205a17345794057a7360c4c8408027263e2c7458687e328921cac3c28b1916361544649404d8002011c008804d018e0c4c146812d09321a943b8833f0eee42f43868741004e55bc9608173026a015c883895501a626b202bd0cb237e015a0b9cf41198a3cec28b89ad220e38348df8246825b1dc419f8777217a1d04096413599da33bc63592890d162eba096c313004e) (q (ReplayFast.packedGroup 6 0x194c47d88fd108e1b748b68b1b28e22c42054c01100a21ddc04080830626055c16a4093812630ca042c001002201443bb8067067e33d40409413115e4204041804505720484146874104a61f8c91e872b25061a9417e8dff0c1e070c054809311b655ec0428ae709a62742049cd311e5a3cec79f87c705d10206033873900021afc04995590102454c98d8b510515024e0338739002201443bb80010d7e0cfc67a81e10101020e008800100ce568c7564081848a49c2028c00100ce1d0400882530ece020414682bb0de61bac1608313115e309c63082fd2ab237fc863931b1ca20144049812102da169c12180f1038607741c794d7111605a4041409380ce02040088001057622bc630955926361ce4122809281030004033801125ee568c00494b3115d019e008877100ce0004008831305762ff400492f680cf000400887710d721dcc3a094631422020405d80b50b06051494d8067051a1bac9fa8e511cf60bf41d88a11186630645c48c5480cf00443b891ff0ee602d42c180010d721bf497b931d00d2019c3d787e320421f9a05ac00100221dc405a808128da1dcc50893f526a102d60008011016a1dc2041c6df1865020600080110ee21dcc35c8253115e0aec35080812842160c04186fc815330cc6548c3325f64a42040c0110ee222bc02280010576552c97b40118002004483a80a9057e0af407681092aba461c2908f8505fa0e44aac80811d523eec62980e319de351c8348053042a02c4091886110560412040c0a90002004408480ed1f0a0e4417e955d057a0afc146907502561d547dc8ced18a23514753805302460202095c0a90002004408480ed1f0a0e44aae82bd057e281c09587ab259a091c7848c04825702a40008011021203b47c28391140e557415f8a6f166a2c7c069848e821303b400080a9057e004483a874b02120e4457280710256352c90f959906d6565c1408e81026e3aa41df8f8a826f00040089075021202a41c88071057e1d2c076812b25a22aac3e3918f166904ae0548109072200040088ac50cea1ad473d828a8213000405482bf0e9603b40089075073e0bf4195810910ca38ea084c01101da00041cf832b01520afc3a58a07057a09146dd931b214e4d1c7008f1281db02a4000801120ea0e4c1cb807101da557422c933924de453408440ed81520e4c00886b501520e4c03883970002004483a87ed0d820a2c00980ed05e64d84084c24527a9038e1228e3a8153000400895a301524fd400082ef002102d69fa931c8153000400886b5265500d635f949d159d0046000801106820adc08480b5006a3eec09b80111e2200041a082b70e9602a4629812b156102a67e08bd9056e4bf497f80a90292562457240a9807e017407184c1015104de000801106820adc084816082570ad47c540b5800202d40088341056e042635f828700122ff205ac00100220d0415b812b02c204dc05a874b02122ac43a5803906820adc0b882b5285605448498a8482e305c4acf4137825600040088341056e06643a581c70072303c09b957c838f0d040388535185219ac13c419982c200441a080b500010586095800100220d041ca807126621dbc0b2950a825700040088341056e0e84000801106820adc01a812b02c203d40368ac1154205c415a8f8d1dfa0d848778bb3048905c67de83672b5105861a08ac11542567c15a942a825700040088341056e0e84000801106820adc095803f04f219ac135412b80220d040958137154104aeabe8aa0821300440008341056e0424143800904c904261a0866b04cd02d612986b920da4b4c80380838fce4cec95a4035800200441a082b7005b4bdc00494b2802300440848011000203bc17e83351d5200d414682bf057a0e4c7dd8f8b18a641a43e3802d10ce21a440e88f7016a04ac67a8d4716ba014c04181c3048e38ea095cfbb1f723edc26a86da816b3eec7e0874b265100d6000813d002203bc01a817101de0cd405a8000806b0cd475482fd000200d43b486bf11be1dac9678fbb050e314c7db8d4700a241a401682ad09aa04ac989403580021fb43db8a7680230044000803511be06640b081c700c6084c8a993da82c305740ac8fb902c20e4490d416195620e6c19a81611809071e0cc8001006a237c00883a1073e0a3415b82fd038e07643aa8ea718a23514016880100a6219c40e8d491c71076600086bf140e2b94000934f0516454c1228d1701f62a620e3c0010d7e3ee45988a07038e076412281e1a2a64d3c14541d99a2e04ac71b41c7985a30646288c4f18821c1c34b87c70aca15ac38d91a90db5066600080350d7e06640a1824f0b610666adb80350ed61d0400088df0022066414682b7072601c4ac695af2b0a560c50e84d502561f1c0428b53060d066601a8001027b1afc9a78286826f30b409e8c54806b004409b8171006a05ce000934f27ea22920b8c17102aa0e820b8c74b15620e840a1815907362b9419a957d02c33d6471c413780221dbc0ae824f026d04f61b083c8826f00443b7815d018f4d3c0008283050e1ee43f640b5a5ee002400992928023000415f86b925fe000415f80110e820e840ae815917510046008807100020afc05a8137018e1da455840c780e2275c000906d018e55c4691413793ae00048368137018e348c1548d38826f275c00082bf0ed2) (ReplayFast.packedGroup 6 0x456c1b842bd83c2445214cd00915e504f609e8645226244a414c918f23361c8c2bd8a6705822994534955123aa29aa14cc2bd027a19148949131286e0cd45388a6f1436299453184290d960a6452e83a71ebe52b413442998c8a44a453291311436454c5248a55034a10fc534857b209a0a6219ac2bd027a191489494372262431c538946f14de299419786cb033636cc6d6432f88de510c3228599209a45642fd8cb109fe15ec0b285b91a510af68e0813d0c8a44c442a85c50ba61fb4391858523360dc489487e10f0a54e209ec13d057a510c197833507de4bc45384335827a0af4a21832f05b2151c3228a4114ce29c44b28a5d1492298c30287ab209e07e412e824114aa2e8c407879119ee29a2197d1730c8a0cbc5338a71143647540d3841b14d618f48c08bee865f454c52e42ef8c8a1f848c7919b247a1dac00e800f04a20954075833c827b277c19786450f760bbc5338a6f14c6159c09e82d9149207e49088a5d0f6e4fd452a913f111e03ec407885b14d220dc9f98533286e2994365856d16ee347450d865726a904f68b9915328de454c52e91731436069c53186452a4e295409e88a3108a204c8918a6527e6356453442ef8c8a1eec8e081d30fc2299c19a8a4914c629a453281f905de1edc9a1433583a647048b99153295a549c52e8a6314d2299450d946f0f420e9c32585f5096e069c09e8bbf09950cbea2182bd93be0bf415e8a6701de0e7c9e98a6e857b0af48e0802314e22594a7342bd85fa11c486391c114ce277c5348a5d14aa19140e982bd0a061e8407f915b14ca407452485f5096e06ac195c47b10bd0c5e24a85e9096e20ca177d51b14e2277c52e8a6514d20af407b42e98f5e212c5d181b509ba13cc2719013174e393ca118b6316be0efc5ad42cf8bda2b2203bd501140501d603389fd145e2bc458780d30312106c104851b2a9a2134427878500ea225c46883ed00f24012033caf7146a280c588841b00ee019a0c5ca151262062c475950d28f90b060c18ec71b650af62b0854f14e50ae62d08db2853b152424a85a12aa236f439183f50edd0a6e5179447151d0a665338a6b14923abc50d428f8bf2062421487568503034c42488cb04124fec802427ba9462a5213ccb1b22822a4213bcaff08522102134c6450fc1099e0da841484cb07e453140f7896e17d432681ab0f4203dc4a142618c7e51bc0b68a890f1a069c5f7424f85d62a02124caf1235a2c42119cd1107d1072e0f881a50395089607f8ae6839717b4701818b039508861cf93d2842710a459041d983b227620f9ca3f192d071e0e38a3883c351bc7f241d9885228220e3c4291669066620e8af2830307c4545417398064b646464171a67248aa0b6c1a503e218fc0c590f9223d05a60d3818b24f6447a0b0c6cb074e3d7a09ec7a1034e3fa209bcf4d0a2e3332096c6c30b6104ae5f58c471855046e1758a6a822329a44ef854f14cd04260038c0c820b210c50c4027804e15742a58b0e81f3088c12140f1805e1282076c54f0aca2c92071c59d01c21fba06fcb351532484458440c796762d145a58549169902d65038a050fee2822054ca3708462be2049d40d166902160be90dc8107317c6444081966e2ce2033c0d32a99018e0db94c880b7003486e404189de010437d84ad00b612c2028cc7b19d2168c67940279626152459240198282020a008d1a90e31000602880110002009c270837d00320aec04240198002004401384e10d7e26041be809300a2094c18988af213e28440ad95a30e1a461c00c8111256a4f1c3f1402780a20044013800100c6019c3d580810576376c96687d7147217fc596818b1051020603387ab00220004040833f2b461fb2040c77900c5019e03180510022009c0008b350fc643fc3f3864720fa2c7c23c902d00ce0aec08d80cb25361184096406780c601443f187e70c8e40b43138001255e43fc00889c501262ac494294230302019c19f95a30fda4fd44b640678d4a094c990939100ba0202031c0510022271400088af00c6463c35f8c8480c7019c0088313115e01440138b310126000459a87e321fe17c43c287e70c52191c410847900c6427c8c3955900ba44449e34063963e4abc0658b310fda4fd42e985dd0d822bec572828b00c601742a28b270a96478464894f7153213dc0ad822e80cf004445780012b46463c0008011115e568c0288ab1250a1fb403386c125fd024e008800101260cfc18980a909c20df415d95a2815302a43d5801101260c4c0288001140e02d415d82b9259a091ca528e0c816b0044049833f0002568c8c780a98022024c1898051000202a41be82bb250902a60288011004e1f9c323847901260c4c83e90ff00022cc45038b1f01a64c7c93c8c8f0b1a07d412280f91612120c7c740938022024c00080a905760df415c8051140e02d43d58ddb259a2c5412380df147102d602880110126000405482bb06fa009c02280cb166a03ac9c994a308f102a60b98011000222bc9a7909e8127000409e80c6810b55d4942408380c608a49ed4081a5c63cfc79682b51865019e43b8e7718660ab479f40518e820044013800104a6019c39180510eee151c041828d0e72008c0408121282602147c2955913aa0bf405482b92952420413085cf0bca024c9c1838f0502038444690ed0c6a16b447a87f90ffa)))) (q (q (ReplayFast.packedGroup 6 0x44c4232806f22e61bfc06c84a724a62a6c54c89732a1a25d41068a930ae650dc8ee8a8f0f261b2c07e420d827a01d48b98a9b08ca01bc32291310c0e1bfc06c816115121074a8681c1094e151c28d820d295a49fc545420d80ea45cc09e86452262279c0378a990382181c23280d9094e510c23782208383119409e806f00ea45cc32291310c0e1bfc06c81610a8e2c7c59089ff15e62a4490881f11602510ca77838115ba03ec23d903082c3166430386ff0a8e191489887b717f24fd49aa84730e4612d429986bd0b164c0c39f84df202e188c0f7818302c219041068849205e211c2a99003152505864ff8a91274a2c6207eccff229e1d1468040d988f203640f884110315036654d950d04f501d6322813d00de119403a9129286e0364826915924a615ec11e86690f0a03f40f0832f295a0724320816115fa2a6c51d81c11615058611985f9031237bc5458a99151e05845444233945a28ac9088a1e81fb1edc8638bf927ea11cc39180fd0c82084c4998a8b151e4fac5494213947228b450f8a33145207d42de40fd94622c8454885f9042650a206cc645225211e40cd82b901fa092451e829b01b2125411981e1292236a2119c2b9218e1e3446c92870301036606c8a9081fb19148949437047a197c8a9865b18b246440f085cf0baa36b486a82250a1618cc0fd92b71b360e9c9f78b0a80eb01bc09e846501fa09048ac847900ea450412440fd827a09e4322806f08ca454c0f080fd0bf6494c2538233286e2e343348785295a0724140829d01a6281c4fd8a0902c227f214ecccf19c633841d3875516110a065158af1224227e2119c5fb0c8a129c8a981e127e609a43c294ad039208cc1408a0929422c2a140c64105020a7406989fb13b2452487b81cc853b0824667884d074e44240e68a2c850341340c181890c4628b44ec84e9074e334a119cafb13f22bd41408ad705de52320e4ca3116422bcc58085f903122b241d3823281fb04f48a981e104f21914037846508f2066c15c829d039250dc6d68225065603f4504422595f62bc43658afc839304f403784790572066ca08915303c209e4322846527e6072417290d31a120bbc1958a09044a2ca2195c78d192a458451642ef95ea27e407f8ad685cb0ae48a981e10c8a1fbc3f892391316366c0f7820d109a23948b68afd074e2c2a14ec1e114622c8457982998f1a458213cc645027a431ca21846f22b60784a7780ef0482323213bc1f1057205b41068a2b11de2122130c9ff15ba2c6c07d824e843f07c48638a0715f645dc424902f23062b920c5c1f1166a2c8450480d30ace45dc427883727862b9a0b6d1b5126103f651d91fd162d03de30381f1140e1dec8bb8b2710924fcc80084bf205e189c07a935515ca154c23d8afa81b328c40b687a308460a6203ac9e71522090450f91fd130a2a3a037c13d01b24704232807100ea181c215917301ee062c10f834f0b3241343218717094e03f41b390f1231e517c398876b00de0b9419e421f8856470410f836721e211cc981824f83e2422c6218552843f10ac8e08a9b1526279c8c7945f0e462a1c54183772311062e07b91c1004626a410f40f780ea45cc215813d2382008c232818b01ee0d3c38b80fd049e4774130877b12a227ec84d945684c3008c58189af2422426c9fa8af4849f47048639303039e28044fe89f913ea17d425b941b03561e8419541cf83e21dec8bb8af515be4eac42440fd8e2e470454989e7151e0a044239303283503de8e08b1913fe2a4413c80fd03e2413438b8547161a4d0c07b87b715e5062e03a9173085604f4232819122da23ac38091412a1a082203ac13d08ca073c320807503160dc4130824f146a2a54a0c90f084c304f40c5807508ca143c124ca9b147630bc0b6847317f23f920c5c075039e04f48a9818b147609240f0824f0bf6190c38b8529094e2c5c5048b8d2241062e06c80710c3a0bba03ac1cf027a03648e084650f76062c08d904d0bf6190c38b8371066a14a4253854722a62e3403a81e104d252b41308a2d13b2528451542618bea1904130912113f245243d083a7034e21245df912f140109864fd80d304ed062e09e8465228204f40e787bb049216840cd82b9238211945498a1f0f1a062c2c281d3053a2a3a124c5a103360ae48a981e10c8a074c3f0878515a236a424a8249145d073e8e080231352073c10fd4e71641073e51891c11632073c58d871706e214a4586915313fe2bcc2aa8adc839f04f421480d908ca05b4548915315e63254a218b0081b304f417e91c1004611c4863864522b6087c06c81cf0c0a1eac878904f2336463ca7385c5237e112c11f90410ed609444a8837509ca332a0e7c13d05fa11c4863864522b6087c06c8641238211940e7826115fa2b9c1b3847b085624cc51d4261827a119417e8471218e19148ad821f01b2073c0f891c104c2488419f8607085603bc03b9303023a16646588c6518da0c2c2dc8c6684c3431c0e1833504c20baa0e7d0c70c8a456c10f81d323822a4c54d8a8f1512192c0e78a1f08564c0c4f3941b04f6211c14041cf8f4210740e18189034e0cd40e782ea843f074c8e0802313522c645798add161a2a44a7381ab020211ec0f88b21043e1e842fa885723d21b744ff916d0b0a413458d4367a9d628221a7c07715290cfe51a83358c86) (q (ReplayFast.packedGroup 6 0x2c8c20e8469074e11d428182eb019e4e04958836306d222b422040cf88ea0e9c234841d0f4207d446a88d718ba2254455910d04220fa4170911d07f206b406b80cf0f161e1c0d4857e85d701d411c8183238a450c3f642e583220b941758c95162e01cc59442eb95e201cc57a42e59642325457942cf8c1a48f43734073aaa24cf40394299872a0cfa0e4c64f00ea072414c80b901690a668a981c900ea1eaca7e8a77017210bc5018a0713f227d44f483a106f206441d38acc8393454c0e487bb08f2325419a41c98392454c03a8a09140627f44fc90f10f5611cc450918f0e4606444aa87850f2a1e449018cf711c2280445488472702187c88c41c9a2a610bc03a81b10c7608e45ba8b2f166a2c5c57e8ae703220e9ca228475164216ac8fd84951652238447381131152234411791190c5607ec30f943721ba14649d0875515a23dc20bac42f08e211ac000416f836208e486a82e522560b3a07bc009002a074203ac64f00ea091c07b915303c205bc0c48d57033618940ba83670c8e15943f391dd08ca1e140e4416f81ee454c0f0864f00ea091c51d8a2b0c4a28b419583a7146a0ffc70c40f78c9e01d4123915302de189407b416f8f56193c03a82470c7627643128a2d058247540b7893b146a28e462e856f266503de1b381750aca475407b417593f6343c4fc416f858218ec4ec8a2d1276213462e88e511fa2464517911b0f0a1e5c9018a3480eb454c0ba807522e2120c98d936b02264a940b785bb09061fbc3da85d926c2407c39f86472a5625c4979416f83c206240cd82eb1b16369c6bc834d15ae0a64573407582ea06248a9863b0c9e0d3c1b3854706a24754323816f139a0e543f391dd0ee6119484d89c700ee26540fa807482df0d9c10983351a1e05ba1a8c64f069e05d48a9835104260dbc0f082eb06e22bac1958b0a86e307d4687846908222bf21a8d15302ea0d9c2b180f6842750cc5844175a2a625744b0817522e2120c3f7931b26d618940f08a3b04261e740a7938324a61ddc8f78a3482eb454c515895f12b618ec51681f508d20e9c1a88db3146a0dd42f38c95146628ec8ca90f106e228e45148a31288a11cc51791fb11c2239c47588a911a21c042208ff705c2084416f861f0fb6035c4d084970eaa46942e484b9097605d48714351a2a628ac51683a70c9e0d3c4b0895d23aa191c0f0821314520e543f094ad21363c843b88f6306ae0d4469988751d910dd65158a2d074e11a431d8db3146a179c64a8a3b231e1c8c1b88a2f2aa228c21b8ca2b2a921e1490284191bb61bd4510436f872a0cfc8ea836e86cf17cc561864906cd0dbe0c4836f1a1e2bfc5828ac701ed0dbe5758af115ee07d423490e515e50d9e47f91db15d50d3e038847108da000219fc6ef28250cd653d8afc841b083458441718b2605c4a95424986f6092218bc549062d0a0614695a6818f0c74140400585260012040c081018d0cbe1e88d9c85df0c745bd426186e609820e8c1d1032d0ba61b9927485cb06d49be42cfa716457a15cc59f241d0a761508e62853700f491f42819936195213dcba7077109e6150886a84ef145c45e426184de255a12ec421088d06ee98282830376452a127c5e12a121fba124c0ff06dd08ce2a58a66844b152c4074221836a4dfa10fc7f71535084e51c87f7147508363fb8b0a839f15744fe41cd93fe246458641c193861fdc4e3418b96421fdc58f416f8ac62c020b6c5f11ed905861ca80e702c105a62ac8b1882c3160c0b7413d9b2a3d242d18f5681fb179c97740ef83e2068206cd015241d01de12b825525e6266203ad0f9039901be2b585651619019e037813d08ca191403a919b00ce49acaa291290af647548788473282201dc07780d9126609dc51a40d981b2287a077c077282243c423987ab218e084c49980d995322a5454986c7151d01de5188a9102da2c6a033c07523aa04f4232806f00ea019c8b980d921e201dc24340d988ca04f4037807500ce18143d5825d233643c4322944308de1134225844901de0e7c3898783128a09449c38cf71f2101de232813d00de01d4033917321e211cc30287ab04ba466c863935727162e8c3c88cf70b164c0c174950d049e01dc1304067a09e18143d5825d2336463c8788645048245c48a9919d0446089c8ea819b01ee03642b9852f0956019c31982b90b3a2e0c67b8495134503668ea80f72822162c07e816101a627e44ec89fb01b2280a0b0c2c123aa066c3d5820910922134423910902c205a41d387e1295a2dfc2e84169945a0b3c582416195ae2bd4177923a81fb281c51c8afb165a034c20d816881ef50445188af316362c0406cc5ed159243dc8a440758c8a04f4037846500ea181c8b991310dfe151c06c9253094e05840e0820d031603dca1b858b23ba1e4c0e78a4101be08840f880d322ee213c41b93c301fa484456c40fd932a089407e40df81be2bea0e7c075027a119403791730c8a44c430380d901ee50dc10681c1094e510c237821f29de1c541cf8ccb0ec633fa07bc465027a01bc3228075226208340c581c122e603640b093f301ee073c3bd822193f248444fd41cf9606484457a40f78c8a4fcc232813d00de083403a81c1226203dc0f8864122e6181c37f80d902c2151ca2194ef0e2a4fdc42788d10a3a140c0e78a00841b01d4303813d0c8a) (ReplayFast.packedGroup 6 0x69c565421f96621c5458e4205853e297a100c7a5121507be3db822080f71edc0da937f00f5062e19f8a4c82d7109c557407b80f60d3c32385990c024d543db90c722a61fb48a290170e7605ac15c820482d7191c3db87ed00f61664300834f228a1cac4b881b527a21edc9e785990c8e1fb403d834f06d2431c8a2901703de1cec395847122a6509c13f820105d63024051918529824a9c1229393072205ac2a3818b043e2a5a0c5cf17066a1fdc0c5880f16510cd658e880f164909fe323821180ce1f9a100c7b722a61fb403d834f0f6e06d49bf82010e764512100c07b069e1edc0da937f06d20dbc54c872304022c240fa8ae505d6191c2cc860126aa12d439f8b27202e09ec080841508264f440df840b219e028c3f394c1254e019c238939323be0d9c1c8913c84031edc0da937f069e0bac32386010b3208042408335082e26e49da827f04210dbe03d834f0f6e06d49bf8a6f06d3454c86384370e6245121b3cb31140e2a641dd8b2686a311a4583434f8c0216643dc93550d7a1fb21a6c46d08ce298a19fc46915490cf63a9875d1fa90bae0da864705d50cee72e8c5b2172306a19ad52d0f6616649ca84510bc6105c9318069004a141c28485b509890c861cb8944863f0cd4190831f192d0cd664183251bb901d603a8d56865f0f346e942eb8c020baa195c9d30c650bae0ca940885cb12546d441f9831a07e488083d510a50b7e9eb88ec850b07c4a0e4275a90a519c505933f143109ce959832f07a60ef46b4426f8c02424c92193ad075909762f5878d0322451a11ac0a32a4649640f142298dca51ea108c59900f61804012935501360654851420da3624d62104cffb0fd907363d09178839348c40f1405b80b63b020d6c66f076d06a614282830cee00541db4199a5464fe20b6c3b320b605b40f4418f9ba20f046e94175a2c6215a0b6c015176d035e1d98ba280ef549480786d080eb0f646a6404f80ee05d42dd818f00ea05d430080d7009e18ec585816d0be2194c47e86470e56317446684651602034c8bb82090c42060c8798fe0831f05d403b85bb00ea05d403b804f13320b944fd417580ee01d40d8864f02ea04840c7848311a6431c8db93610ba61ec439c94171fe60edc97990b300b207a20c7c17501ae013c5858b0503221e340b68a9c82eb01dc0ba818f0e724d820c7c17500ee01d424194ff236e505c9658273180d05d603b80d7009e193c5858b05069e27ec2f8916d03221e341ca919522a61b745808b0315d624dc03988c5292e2bfa0b6c565160101de027807702da07fc24181750b321fc48db9253091a39020bac0d708f2072403a816d0c9e53fc06b80b482db035c027820c81af45c402780d723aa2c1206bc04f01ae45ac58040d7a2e201d4027899913f60b3c5ba406ba76201c2027c0750c76193c0fa8175009e0074007825104aa01ac4e381c10be2454c4ca80cf08ca0e9c20e8c95136a18048ee878501ae254417589a881af0e54a1d833d0306032c1f494150421033e9498395067501ae027825504a6095c03a81b10c1a4e741d391d50f56463c4da91e7131a06445bf8d771afe178c138835b12fe341c723853b2a3d013e2178075019e1664300864722a6494c8ea80d7024208d43f391dd08ca1e143c994ad28c21fc43f684730f3a129c12e912d0e0605b4399804f0be22bf45908ae716520e9c06980ff191608a4634404f819e191c3f3846501ae07d41758075019e10bc323915323aa035c11a87e708ca47743c292530f2651843f884730fda1e742cc825d225a1c0c0b6804f0e661774a56863b164206645798b19074e1564329806b11fa060c71f416d82da04840fa82eb0c762c840cc8af3134e26ac56e8b0d039a0e9c47d88fd11fe44cc4548c5d11f20ff41fc81ad2232110449d88c5035209d43ed82df031e1b2212ec023139e4f04969423581ae048432780cf22a647540fa833508d20e9c0c580d30aca45dc424884f18ba44cc454883711fa42442e185c10be23c5ca888475027211041ad840081af10bc067915323aa01d492986470b3218ec06b87e723ba11943c28793295a51843f887ed08e617743ce823505ca2554504940f13f227d489685f1074e0cac02787331402152c035818320320fa44498895226624dc12e87c91fce27a2035c4730362443c89c82290446194c31988fb0a1244cc01283f9012209bc035432b80ea033c300925301ae47743c994610fda454c8ea87f105ca25548968703141217c44fa89f9281e253c4a986470fce1e1411a879d08e611940d8863b13fa0cac0c1942e86570e9c0fa83e91126226444a91331152214449b83fd07f206b488c844104221f240d482750fb60b7c9a942e5836208e486a89cd128108d60d889ad27da27fa06bc64f019e475403a8601036202d411c90d5046a2502067c1f500ea033c06b82cf08d20b945978b1b0be20bae6f6909085cb11a40fa916b08222c8206bc0d708f207268b5818a81af454c0fa807521e21eac23981c929fa11a406b8af716362b8455683a722ee106413894e51091035e23481f522d6422c62e88fd01ae2c7a0e4c1f50c76193c07e94850ca623f462e8469211620fa06bc56f13e5033e03a81c922a60b3c06b80b9019d035e5048a03192a27e2067c64f22a605d431d8395232a0b944db89b316222cbc57b8b1b15c2))) (q (ReplayFast.packedGroup 6 0x41ea247c2fd1069123617e8c0689030bf430c447d85fa473a136c2fd04d911c617e908288df0bf4a5b446b85fa274a233c2fd099911764e4807088b70bf4567445985fa136a22bc2fd09e1114617e8fdc888f0bf484c443f85fa2d5221ec90500e110ce17e903888630bf4492442f85fa4232215c2fd1fbd097e12f807086670ccc0384339867201c2198c33100e10c9e193807086530ca403842f185e201c21ccc2fd07310e6e17e839a85e70bf417942f785fa0bda18dc2fd08e10396072807081cf039c03843198356482a09ed085076e00fc471405180a204f418c831b19f2340c2d18c7e827b04f41928cc68847382c6e7879f077e1852205c07520b6063a203c0071bb90ffe87380071bba0f5ca8740b18162399473883c31ccd083e10783c104790fde4f7804f13b50e165578385009e1ef2028d36500a20c746dc8fb10b463f0a1b4c70d0701008e011836887eb008c8e643f3804643a2041c023010506e601181b887e3008caa941e5804607921f4c02321d90f7e01190cc87ab008c86843d380464e0a1e8c02319ed074601181d08117008c04543c98046532a1e2c02321610ef601190ac8773008c8a243b1804610ca1d6c02328950e7e01186cc872b008c84a410b8046042a1c9c023229d025601180948723008c62f438d804644b21c3c02320350e060118686804b008c012437d8896112492e437b8b9e176c0f54379855a374a1bac419084e2bf21b8d11708321094515436f9fe245347ae409f813e07a40d781b51eb90dae122807580ea0dac1eb926686d738c41f18dd2831f0dac3f9818e86d735546ab83bf1a9901d603a8d6285bf0a3416f4367a8822aca1b2c35f17362f541e68bc086bf0d7c5cc8ba086bf0efc1ec8bca853b0a7467283cd199d0a761df926084f33bdc73383cb1b01041e61a88a1033502c60588f07077e3bea058c3d9079a3bda01ac39500e200d40589114806b05740a1803481633a6c1ca8279020e3a4c0588e9702ca374a058c0b11a4205346e9427980e24c942388ca1064a3a42083c07108963a441928ca102aa05740a180bb184e305c74b8d211d3a15c48148e94806b3a5c6908dd304f2041c74e803506d63a4c1ca807102b2328414e8e91064a3a6a14ec44b08e109e61ca807106ce445201ac0351ba5041e1ca80712aba49bc74d8ca1064a02c4748844b1d2500d61ca8071072e04843a0815902be328460b8029222a274c0838769006a3a6474d8e5909aa1a2c14e410781ea151c74e85410a462b7a058c397072a041c0588dd2820f0d7c1b28e668163056465080b102be305c1ca8071072e04841b781070a463a743b48e99222a135401a82791cb10dbe0af8c1702b20e54038882d122a445423987f1072e0e543b480351d323a6ca358e5886cb0d941b58e59006a3a721b3c1591ba50c7e18f93d4869f2f6c19a83050622444a190c3cf1c61031e19083350782031c6be43359dda32ca190ce07060a0c441e08cc085b30c845ed425397b60b641e082528483090419a8f61079e3e8219ac24107b60f047bf432185b20f0c7ab8d0306063c7a16ccf2719aa0c0c77c42539c0e3612120cdc91b420f0c6d7423f9ace49dc1ed8eee847b08f46b2423b847639c211ecd71062231c211dceb7062232aa107c20f07960f5c955830b1ded083e729830b1b020efc6bf41ef973e18ca0e0ce871d660f0c74b4197a3d6496a08bcca313c504160cb8117020a153c2ac8b4a820b04140cbc96b032e155c2ad8a0e832f25ac506856f168d045e5a688430aca2d22010c021132a07044e3811704a2095c4b2804f12e606ac0cb89b50bce064487884731bea0f7c0ce4197838247544e340218382271c08b864f04a200840078257271625742f98965032e0b04027863b12e6090c9048d551a9a11941df8dee838307040f78973041e431c057834e841f045c0e081ef12e610c44ae842904a2094c12b89950e9a38641fb834e83df074c08b41c1822e07040e9c04f12c907064b9896503e207044d481d3133211a420891dd1369074e0f890c7276226544c6807128a211b49ad41c192e625940f881170c761eec0e0868304aa0944339879b03de191c4ca92110f4210744cc94e3131a01c4a28917b08da215c4bf8c5d041e3fac065832112a1033e0678070822f26f4033823d12a2259411f823b12e6191416c81171332074c0f7899483a711a40f884772326484442b89c718ba387c84589b4822f07c403390c7284a26542399193131a216c89281d31386045c4d4423f80ce0944010800f04ae065c904823b048108f64de823d137a019c12a8257047e0d3c1b3847308b6266211fc23f06690d9e4b2846904aa0084007825712ba065c21e834f92ba25941a7828f138d074e0e985791352268c39289ae847b25cc11dc021001e0cd411d819712ca019c11e823b12a225740c48251001e007412b89a901d6034c6388c77078a31ea1a7c9650042003c0cb895d185e3b1c4da4335a2b2019c1288021001e095c0cf83351b450cfe1398d6c866b1a0c339904f0f3503de3359240802f005c04481e30046004c07b427f848a410a057c47317f2449a011c02309221a043428671015e09fc48e94610fe24fd423989c112ce013c4cb89ad134a25d4175c1ab008d09fe05791c1004502be33886790d0a1a0433e89c5015e084632282108443) (q (ReplayFast.packedGroup 6 0xc40018e8f1d121f1460983291cfa0ac43868c370fa22acc59a82d50eee510c85e82fb1a3e3d44092809d1411000e0258c13065239f40188e8b1d1e019c61b87c302c61d9c0e08515026604d44908923102223d483288910ffe000c1c7804f055e374498c8c1482c72cd4096c7ab020d012e60983291cfa00c43ae8e8a8063304c1ec83bf0ab614c42ca812d00623bec19485a280630a746098531077e0f640338c3705ae39540188c3f02c6052402541639a6e075c0b18f75104a1d1c1488f8111be3b3a0ebc5591c45012e3a083a10592075a018c531077e0f6403382a9157e00c409181311a6e388c7ba806106c23dba018c0b30a620aa4400886720ca00c41df83d901ba145c28a8f731eea012c86d81d78eaa1542096c595053a304c2ad85310d2e0efc1ec8c3706be0a8c795832901621c1c1b18d370b4e04b461f82a91002015e02b8868825b0524096937b140d04b602c8149007a0efc1ec93bb2602075c0ef84c7025a3b3c1488f1d258e27c42a88f730dde1b8499a45a7877e0f6403381210b4e091c71145a79c4601840ed8f6f187e0aa40988abf1eea0d861b08c311f010d8e1ec83bf0a620a8c795806706c6048409185a686c70d8c5da943f156216962128419084e28e457d8ba316690d8e1df83d906c6109420c84271412540c4ec4363957e20941b18f751f021dac50342a380621a5c15185a522fe019c09785a79c46156461f45a58d2e0a8c018812122fd168e3ae8e7c8b2b0f641df855b182614c419b8e7d066202c415185950e0e1a5c3ae87188b2b1a5c48d891f20f241444bb92c91a6e2d0461f455b986e156c2c9c7e10c8e12d22adc3bf07b20a741918f7e853b0a742ad458b9512431c5454585a05e23ec42d91250d1216fc8b4452988ca4a1c0c0893889df02249784417949a14a45528df11559099e5e18bcd077e2e72044c60d010606d40df94430f221e5c3ef84ef00ce091442581b50f5e1834044826703d102260da80d70112429c97b84171362038470444ef90961ebc81f8267a7b248c497b8266837f508c55c81e881af057c0a98e548107035c041845d09de06fc425857f9eba375ca9844ef8f0a019c23284ef0afe2a5c51b89310f2e2caa2bfc4ef0c760b04277845d0106035c3c2846528861e5c0cd839f1abe3584a1f875515ca281c54c8c57161113be3c28067143629b452494430f2e02bc5318ee914d51176010923c837f020c06b81bf06661a9422e8493231e0084a2187970fbe32741ea92cc88bb1e14a7487ab18020e7e2328db31abe35846a9875914722cb45378931153106fe06b839f0f2e06fa1cfc0d7031e020c033860d073e11742a484ee873f548c05181af21524d8a041c6f50de2020ca1f854900ce1b9481b80d7073e13be2c88e1c873f13bc010839e810713bc0108083073f1dfc0bf839f0fbe15e22b9cd610eba354a041c0d70ae6020c0f191a122aa153a041c4ef0dca1f34376802128861e5c3ef8083193a15e22b9c6f50ae6066c22192a88af3405c8c745738dea035c0c7832d06720aec763856fa0fe36cc6b08d5318de356c6a78d510eba3f8a277c7cb01ae189c2cc862d2886469c277819b171e2e2c1e08b7889df175c2ed90eb05363fe20dfc19b031d035e0338243048a1834a1f856f0f5e06d49f0857301ae166472794af23ae15e40248e551ffe4fd206bc067048a090c306856f27c215cc3d7857528861bd40da87af0c1a008406b87910f2e1f7c0df8c9d09dd15e69f184eb057639522bac0672692090a2b9c0670486212c2b745718ae215cc7998f27078236522b9c5730aea0f046cb87431b2515d679887431e6915ce79487431e4915c62b887490eb237147bc83c11f3915c67cf85710782370c3a78dc68ae33ddc3a78f7c8adf510c978456d837a02122b3c403290d158620181a88ab7327c1e18caa8ab3076c12345578f9e066a2aac38d0fd915461df83d91ef5153e0338245031d0bae54f8529149a2a0c5518aa9154e11ec175454980ce09d217ec2fd14710f8e60b8bf707c631222a0c55f16250ace73c82b3055a39d229ecba706c90cbe718832f1c3114ee3c093d88443463488582208a73168c58d45359b3e52b41ebc3d71ade3acc1ed8e9687af0f5c6e083d91b550f5e1eb83e31f310ace1598e788a67392c6ec83d91c51073e94a8565039d148e3a085228a53019c5574523a74e155c58c452196624e9c58f451d80ce2c7228dc0671409146634e877f00421acc287c27b0701141e033824289ff0c2c1888ca689e33c0c7cd831119c10bd60c182f48797342469083cb1a6513be35b839f202a1312275d477082913968c7873b0e7a0e4437344e18bce23049bb44dfa0b211f43e844dd8e1a0fca26dc68b0d5e0a8436b410f878a043c01244d99436106c52e42039bca080a0f2c60d03c913567798f5706223332268c46f2a550bf62128ab081af035c86f413d85fa04f217cc2fd05f10cae17e86b4841b0bf41954071841a01c2266d35f00e10a6614c807082c30584038417185fa05c2265c2fd2269103617e840c807300e403844c185fa381225dc2fd18f912e617e8726896b0bf495044b185fa4412257c2fd28f112b617e908689570bf45ee420385fa080a253c2fd235d128617e8cb081d30bf4074449d85fa462a24dc2fd2649126678a8070892f0bf4a16449185fa) (ReplayFast.packedGroup 6 0x1bd4809879b00a2046a087ce9f0b9e175c27d86a109ee09f4102804500ce0a5c196810f04d6002411b42538b3a167c86b825304ae09cc13bc70704ed08de03385cf0bae13dc27d862f0bb2176c8098243048e053c11b8e0f053a0dc497b8414853b16646d98b80821f0944317862d0b3e175c2ed825f0576404c1218247021e053c06442978bb2176c24884a70dea404c18d813309d60782148c133170a0f6c5f14281863a04cc5be83db177909ce5ab8b6d079e2d7a12bcb8517c60f3c5e4425397be2e0c1e78bc4840b175c2e7820509f611f41998e9e840b189c16194f515721fa20abcb5917262e4428b8204808b01142eb85cf02ae13eca5d86a10dea11c419c85990b3a1e6c7a941578bae189c2e7915509ea055cab183390fcd08162cc8b91172a14e45bc4203809e2cfa001c0031cfd074682d81d083ff3e2c1888cd8835b001c726408b942655b400681ac807700ec02181e280c74354031808a83bf50fc26641d7a53e0c020e8c46504e5070611c83f4824b0954092419785f20cb20b1c2570efe0e020a9c021075a494c3bf9460827f00840e840e38f62038a09ed52f14a904d60278a4c825f0b240a483a0818f031c2568457025e04d42358252826b04f418d412f863604fc3c887df018e04bc233800d095a09b422b8153085e05fca7981350f5e379c15d87d682a7094c8558bc907822e1209fc0c7025e12b4033846508ae1e140a9825302c604fc0f08b33026229c454d84c103e254ec5974153886204f6863842e818f04bc25684570d4a054c063813d085e111c0b8c4090fdd054e0b8815321e105c6233800b100a04bc0b186a504a20784260922507e5058e233800b14a6054c9df82f7094248920a9c4670016201209fc4670016294c097826d08ae107409f82bb08b615c43b8832b15f504fe233800b14a604bc402841d00ce1194207946f003229742608a8922822bda09ec12f095a115c35280c7086210bc2249045026a1284816413588ae1dfc3528467001a10c4224842f208a04f4136803f05a612b43e586f509d6176c2ef81bd094215d42b7413194e2013c599412f895a2f6c099812f026104ce5b191c717a504c63ef820c825f119c005812f08a60bca097c4ad17b5049e0338126825307fc18d412784860e7a092c6b306d1045e241817080b3107400ccaf9009e2972008ca05009e277a001c0310006004400c956302a63742025c419151101061408366802301040188011038230540019563086a0a72020c041006237440ac80199826000c18d8c3724da112c00c864723ae116c3f840198006304c18d835f003101060188003186e304c0208e728033112c2298202802300c460a80111a3e304c61b800300960a7409180591ce63a2c00c811729de1c544f04059982630dc001804b006239cc0b28dd08097558c0ae8041a3a64992008c003002238540a284588023004473e82e9000500460018011018230dc0a884bb053a298400cc76d0fa2497c4f24011802205449368e1508b100460cb8e150971000e0188c1300ce30dc7458003053a0cdc1988e7d016200443af87490eb207047468e8900320104443907912ee347c0a28ec480831d6474494631d0a305401782af0e923a346e8815b048e070c0208cf51a3e25dc09488788083395c1658345070a293200cc499024d00466098003053a0cc405883371cfa30dc0188e8f00223a2400c828d052e0abc72b92f918290066609833101620cdc73e8e8f1d161a4c0258e5700820d241a38d1f1ba20064741404b868a01064048ff51d15004674587070d260ac43e280111d1a010472b8345040a1abca6a40418d8a0cdc74580410242012c4978d1e809704fc16a92ce80833a2c0338c991a3e291c0b1401185620d2c346891111ee41e444889770712347c0908c98800700c47478e8b0196000c0588e5500223a240208e8d0e861ab402585a50f8a3a2c34986d513da244a025c6ad1d161d0c74787c501661a4c61b8bb526f63fd448d891f20f2245417394df0da6395c15a8c15098e5452020c0311d1e004474487c50196000c72a80b11d161a4c02087410ed607040928ff4808300c474780111d121f146098e8b000602c438380cb1caa1a4c020804b1a3e01640e085150e36049648f89150a1a081460a88df1cad016603381512431012e745839d1cae237c60a82b50246012c5f289ed1031012e0e182fd287e281a020c03100223a243aa8e8a8023304c06580031caa02c40188e8b00ce30dc09280110e8201043a28e8d00b202cc0258e850066037409092191a3e048c0b141278ab23742025c69f09d2209ca1f82c90b1e305429b80291a3e048c06e404180221d040188e8b024a000c05880b30196395461b81c10096016406e80290066305474282c90d3e010202cc0311d16049400180b10e0e3a3c349906a809704840988127182a374468f82c900b2472a008c0311d16049400180b101661c1c0658e55009600447468769163d049661b85170265012e7478693186e21f4408871b20de04ca008c2e305ce347c8368e56800700c46098e8b1d1e019c61b83291cfa012c0018e8d00223a2409a881111220494090812f02c737442ac8c14826b1c147478693186e1c6c17781338a2a3a146fb81c0824b0e3c1c5828d052e0d5c72b94dd1a3d004674587050d26004434640038096))))) (q (q (q (ReplayFast.packedGroup 6 0x125458b407da88601f4194869d004203e4a5687df208e095c3b4937b176a0f4c3f681351c121bf412685d30bc21ec41c68509221e06cc0f4879b1296009212bc07d0d3a1be47f6943f0592153c12681b1202503e63db869d00fa1f7c3f69153208e1da437c8519287e153a03ec69d004201f43bf87df0f7e0ed4823850f27e901f68ec93b30eba1a743c28067208e1f7c3df807d166a1be45988a6f0be2013c0c7852901be090c604847880fb1f7c3df869d00420f4c03e8e5501f21dcc398859b04ad03e603e8e550d3a00841e987df0f7e1d9c3f687b1071a1e6c387843724c6088c0c7407d8fbe008403e92250e623dac3f6946322a101f634e802107a61f7c3df90470f0a019c1c0838d07620ee417c807d01f2063a03ec7ed0ece367c2ce824b00ce1b14127807d11760bf40f181e90446179404380270a522c6a17ec09d242901f656a807d20250be62ce824b241909360338247031d08ee11d824d06120c8c78f423d87b208f2179d01103c622ec9ec42ef88ca0fac474920285db05cc7058e2f1bf64afc646423d87b608f2174c5d904190b9e18a922f09750b8e73a879f1b150b76033836a849702f412542db86360b6c16e819b05510b7601d82fb1ca90b6e010819f004a52f415442d3a026079c27395788497092c72a42c3986e3d4417d42b58c1617f40cd42b180ce09142a485910a650abe72791a28553019c1238074810b30dc042856d036a0a7a12eca710852286a129d0dd00360ed43c09475051a008412e83f104a50a8ea3a802107260edc00a817d23c50a86202808484a7019c0f082431c1638b46468dfb02e637a438380b304a5021e5388a6b0f1a021a129c345257907de1208031063a03061298f368053031c5ed802903ed00c6060880a80070cbc00180311bc10a7e033824300e90a7669e83cd1a650a5e03382451c390a460f4815f21d50a0625a833684e729741388a5484d7030c1da8c3684bb07a4471808484b71f7c878944304af429c07040f383e20972002c0f31e023b5474b8d3b000a3e5a001c3d90786000a129c25307b60f0479542539b320f0c6c441f789aa0f6c7038d7c83bb2f6c16c9113060a436419a40c18182335c1e08ce481830f6c1e78cce8053031c01481dd1c0e0c140608d0283bb031c0148ef318e603061ed8bda80530c0c18e8028806f3ac40608323006d075e26986af03ae1b62014cf1f04a636142578f1b00520f0c77c817b12b2012459e899f033e07740fb425387b63c12126ccbf0616340a060cca519f60c2c65d40b7818202dc8d1424b818a409a11bc7f701bd08a60278a9b15fa055c4cd420d88a6083201ac39904b600d210cc60d0451081618b8745127907fe2f085d3099612ec0f441f3a8c21dc203fc9df03b2279c4fc81f31412254490889fb03fe280c395846500ce146ca21824523e612f40c1818913b2180426090fd0fee01fc503844b07a507fe0ec89e703e628244fc81ab13be1e342f5819d08f627d20f9c9f9042243c4502847323aa280c4ef81d90322279c0f881ab0432082c4ff41d9842200420d2c9d90f7627ec4ef8a050022279c0d289d903b249a20c3c77714f21dca06ad4ef01a904460888011009e03b60768b1c81ab277c06a8a66830b18a409acc0b0aa904ae210801882470dd4559841d154503c612280db826a2aba037c06f266d033673684ff1d6901feab1904280ab001c0f94053853e0ad460840379cd60c44652402fa22a13c45ed8029005e04aca7a8037196a0c3c66c403786220c9477e402f805203345ed9115005e134c01b80550622127c75d88bf056e207c24b956d1b0219ac2d88d2d0246014c06d818900fd015665682b72ada284c335932e806f00a4066802f09121a2c88a824b0d5e01540c280372ace0fbc0788cb5061e1c1c1ac82db19b2336c2198205199d03c601480cd0542134c0eb875509b503365ed9115019a0c441928eff007e3bf2066cbdb222a337465a803f061e07fa01bc87311ee21b445c84d318c61c5426d402997b644547828ce3049a0c340598f8b29ea00fc0958f9509a600a4244868f006e3e8482c8457051a0adc6d78ed900aa08dc43680cd1172061c078423780aa1abc1269567116a0fbc16e842f1ec208161d483ab21c500de1868f8b007e3e543478785040a125cab68a131b5e09043358009006e022c45b83ef05da559c1438ed8840b134c244824d051a0adc76c86af03ae1b643c6878701e222dc17688f105ba22d20ebc4d31226245c45c881d18c603544ee415796162a6c23b8afc82670cfc959410f85921f5a064d1550fad024668d8763067901960eb870d060101464b78770808b01945b38b6b0a222da201fcb3d066500ae5118045040a09f4028803f0056119c099829105022d5c1ed8b6c805709440228051007e175c2e7915509ea043c19682730056264c033827d098e18bc316859d0b3e17642ed825304ae09ac3358237012200940648157172e118c1db85b109d509ce317862d0b3e02340a580c90049095e05180a1046f091c0ab410f80a245542ce85990bb2173c4388f5280a3043c2e785d709f609f41028045052e0142087c27d021e01140ab8e9f04fa043c9c785cf0bae13ec350859d0b321e6ca2186f504d6002411b8371271e0a7211bd2f7136101462e785d709f61a8413e8205008a16742cc85db0922) (ReplayFast.packedGroup 6 0x2a720eac60d0c5a1c3c2f181d50362020a0eac451006d03663d594fd0c1a1f4c22192a923ae03647eb8e47087e020a06cc60d0fa6086401083910fbe53f422192a901b2026c06494af033e468c0bc81ec81b353f430687d308864aa4918821900420e443ef92cd0dda0ad40ea82d9288613bc16d804904fa067c0fd80d885b718343e987df259a038c8d142d9818e0c6c8d193e31ca10ad6918860d22fa2fa404180c71ca10906295889c83ef1e4c3cc8380818303041204197818e07dc0cb802883bf077c15a8d630782388a15ac3c307b6355203ccdd300f2389a155c06714d90a5666f8f971f26098c780429380ce28da139c0830aae0b720ebc68f03ad099e02491a280a73074155805284cb019c72442578f0a0f6c1eb83331b2108f66228b4f182d07760ee82d8845f3d341ed8d8e845b158c2a0422b8062361c1888240841f08f411d41dd869e00bc0ee83c3063a13520efce190642355a060c0c1060a361a0cbc44f032d06f67a884c123ad04be19b8c79066635ac1948d811b5e04bc28a81bd1b561dac3b68db11b5a0d7414a8abe825f0ca46c0833718f236bc1998d6b0d2e1c1c0ef835d06b636c4684812f29e21c7c434412f85260a545fb8dad0ed204ba0efc3291b020cdc63c80b3066635ac6d786970e0e417c98441bd866e31e41998d6b065236046d78067037a369c1ac8abf05260a545fb8dad261e4a746d58da90eb6098a0dec3291b020cdc63c83331ad636bc0de8abf051a0a4c1d08bf702be355a0dec35b1a1201846ab41b3a1ea12140de8386832b18340d881be83030c6c3c2806708ca1b140f0800504b204c400c813f251e24dc44a83e707da0e9c0c48a62827f286c0278a36820b00143ef831b0d3a04140c091a3072e0b248639047286e0af4305809f027e1fc43f6844d226e0be204fd1150d3a027c0c9c20f24d904fe01081b30b66064c0ca813f02ca0ef20d9c7df00421e6c912893f07e615dc22682f8830300143ef831b0d3a00441064105800a1f7c18d869d0022083400287df0d3a019c01d8eef010a04140088d67078249943bf84810b6e1e6a082c43f0009021612182fe80771f7c18d815d02aa05641cb90c7286e00ec0f090e6807700848d0801700760e5417c40118b325192002d4430022060c0338465000a14f48ee819b010a2cbc0988b3314e22c8454d8a8d045212f43db93f5036a06cc4248ae70e460ad481e8847283e2ca2042c005208e4774a2180110d8a02148a990df00ce454c02c819b246200643d081050516378c0a2937b1ca205ce0ed8002828b036caa0804f04e504160338043105e11e205ec06708ca46ec0214085802200148ee91d70336411ca21853d00ce03ac05e82450006437c0bd853b27b206d40cf8ad50cde19ec45d803d010a0b6a075c0eb03ea0602075c265149102f60088183288600148ee80bd0bd61f8431a878d0b521b7447e806708ca10445368a6700861a244618a68817b019c2328a9516362cac5358a2708f2152c30d404394de1fdc5364005802200147278043066e1f7ca219047017a0414a6081451fda229c15a80eb01420b2c95782f902b615dc6ba90110f6e078421180df0eba38b20a2c7df0022393c05e9443298218cc02180eb1186142c21b41058022001472787df017a411c02183370d3a04140a286fd01d600842c180b91ed6066a0a2ce4f0fbe02f40108043078a454c19b8fd702e63dac0e0815b028a36920b9d2311d7e066a082c011000a393c3ef80bd0086454c82383371fda229c07580b901423f4472840058fbe1a74a218011045e18bc3188179000a395412594c1208e038c8a985e10bba3ffc3f88223045a15140828fed114e548c7e891d11ca10416a218e551ffe00440338773020a1bf41a981230b0613cc0b9893507ed041603386f30b12077c09f4005845e18bc34e80110042411c12b8005071a0e043f687ef0f261da4111822b03362b547f64005845e004412b81fd22a6411c194863102f242a4033922518161c4439d85af1fda229c09882bf287e0b2402c81050b1a13dc00284c31fdd095e82383290c621a74a21802100ce3274a6087931ea20e041278c0b1fda229ca91943f048908be3ef801128860ecc34e802104ae08bc057830304ce1fbc3f8901707190c0e82387df1c121da41818fed114e0b2417c422fa08e0ca43ef869d0042019c1178fed114e50fc16482f906061fb41c6935d0b190c0e34e802105fa1cec297859b0c650bf684b893f0b321e6a17cc2b505e6406427b42f38bbe17742eb84bf28d21fb2117c69d0042411c1948067176a1da49bd876d0fda04d437e85d30bc217741c6901909ee4d74284855925ce08ba12bce550fbe1a7412b926328ca18ca12bd443214d038e3f68125214e038a042cba715aa0bcc9bd86f680fb05ec22492cb0fdd004603e9443010a47740338011165e046c5958b05163629ac027847905ba2a5446184b3004e48441eb8af70ece4fd2008c07d28860214033801114e204c45468b2105ba0a7c25981b2802301f4a21853d010a477461b802100ce1b145fd825714ce29b450d87f714de0be416e801122a615941da83d70cde19ec3c084e30762162217cc8c30966021a12bd44300ce11940c8916d11d61c0412b8b07009e12f454542578f1a17ac94341b38322119420890e5162d03e60c88a431b52)) (q (ReplayFast.packedGroup 6 0x19ac070866f019200c4a21809125b600849578fff0026002c21e91d705164bac0d987b70292104a008c0c90062510c04892db0e1a008408690a71ffe004c00580c524c6475c00892eb0366052487a4011802200c4196816d01d200c4a2180911ffe429c062926323ae1c3408680c922a605240b1416d80620324196832911d90046018944301223ffc05b801f065a0ca43ef80110495058e05b801f08ca2a0c52681f1156610445564149816e00c4196832905aa0b3404e84030a9d0386048870d00420ee2048c0b7003e00c4a21832d0fe2382400280310652019c3b880911662013c53740c9806202dc00f832d000902de01894430292454c19680e1016e463c3ef879504b6173c06440e18062510c853814922a60cb4198832903c2001407487df02c603843f693ff0ee202442e987b505be525455840e1a5b60384a9b8bb917a62f445d28b71130e2d8a0b1c7f10fde3ffc2ec824a829300c40b18f510336510ca6086470062510c0a4416382c6019c018824328860cb414f840b0fbe05fc00d814882c7019c0188243065a063a0afc56316410526a8c8fff27fd00c618d803106361f7c22582e90fdd043e0269554821b00841f940318062113c0ef810f021a0cb2018c10f065a00c4086c42b037a0bda018c10f065a019c01880cb081a11bc2838245021a065a018c10f089e4a6c018411594ce29c4a2d8a6a821f043c2278c3708961fc4a21925323ae116a087c44b004213743f8410d88960e5c3f887ef238a116c2ee87b502ca043480f40e9a88603a4087811521be05ca087c10f022b045461b410fa3ba066a074c0b7000a0ca416a81230292043c07482f500e90526194800505aa04be0918487224e3d6c86f91b2821f06c4087823923da0822087c0b70652043c08ad0dd076a006c9de410f800a0b540338e7d2912013c098826524bd03a60338243065202dc00282d500ce03a427680da81d30d4c22581ba816f007c878844b231e1c3417d801b21ba0b0a058c02103e5027e12183dc812b4bac3f64061803e53a2022c061008a1f443d587d30c12020404a810704d502560448060810319bc33b86fa80c30e6c1948333000a020461b80b123ba510c0cd923100c20a0c97593f480c354241b2806102461edc9e493d080c3019c78b82891bc609c41ad809500c205249b782a7013e121a04ac29d1a4102061998005066e019c2248561054247743f0862905120204020819b1b6604bc6bc4081812a12cc1eb8081016e057c0a4943103cd02de0f190a3029a14fa04ac02102f6475c04a90c30676307405b8761163d02de029833b022a4eda044c01f00ce4d340448045003e3b5c0c74089a2a601143d7801f0112041c14f40898f0a1dfc8788449252e475420b87910f2a1f7c5d3831b06660fec6e687cd0d6e058c13d8e088107007c76b404589be0cca00fc60d003e4d1408781b5037e02dc02280670f2e0224041844f0892468c1d794f92619022600f93450f2e183408781b510961ebc05b8083011213ac1cc80e90521043e0229345003e1834a568dd71eba113c00681af275a038ca218291093a468a068cbb50eed02de087801f268a01140ca81b10c1a1e5c05b80e30f5e212c0b684eb288629843d680e901a2404a0b6c77f27b22e9c169816c821f01149a2816f047215fa05bc01f268a1e5c02281950362183403380e30f5e212c928816d09d611fca21836f01d2113c1cc80b72056132c4a240e9a4624bda071d4ad1eba510c227839901d2468a06ccbb529a6468a04fc067009e05141328c211cad01169a2801f0c1a00843d592cd21e201143f6844d0896411c3cb87df09ca510c91e909704da0e6c2cf91a324ae0df2022c045268a0084041923d16e90116022845d2689011600f83a1003e019c306804520564d14a11809f22e22fa43ca87df0042463c87884e51992411c0648223055e425a064c7ab01c6332204fd3450f2e007c033860d2056508c12281eb02ee495c041944307320c52041d345063613ba022d345003e2ae4022944309de020c1d0810e810706c49a2801f0c1a00f4a5787d9199101169a2801f15720e641bf91d903b60b9c8ec402580ce2a5c595851d03e2064486491bc803f1834022801f174622843e891650f5211140f482c9058e30dc1da844f076e006ca2181ff1289007e022945f003e027c04e80d10106026c05191c90432183401087df07221e543c8944301b2443c01281fd0a120bc4388810f07aa0322087c06723b24ecc3ae82031661036630683b521ae469c3d785050571034618d80d106fa43c204fc01f008a10b42f081b101060c6c063804986fa1fba00fd45f008a0864306806700920364216801f29c206c41628083048a0c6c0ac87df041a027a06cc60d0f56043a024d517092501169a280d90c1a008403387970fbe48c48eb8281008a05e40bf819f009200f49e581d5237e07bc0f684e50b0d07be02287970c1a05e4918819f009200f40ea91bf2796008403384e5010107b631780d903da391ca1f94c1041a00da0f6c60d052e2fa411190f083ab08643d787cb05160b42022c0d90fbe1e5c14092310f2a086401083910f0a060c033901927964d9c16286f105921f2c02284c50b0e02040ea81ef21e215e47078bc7077e2f3a022c5050c660dec02281650b2101162eb853f008a053458e8b1b04ea) (q (ReplayFast.packedGroup 6 0xe401982d505a24deca2191dd255e00f416e8245056240440cd403d81c2454ca4340398012005c00580670072035c2ac8247048a30dc04d80a3011e06c402882750b220f5a01cc0090fa200e48ee803d013a02d201ec0090072477402082dd056200f411a819a80831f4403387c1026100e601c8009051a005c005874126f61dc472a82cd0eee33d40058e311c5a37ec7058d150d261c1c1a4880c807300e400487d100ce0104064824480a3005c005802126f61dc472a82cd0eee289467a83868083002403a8003007a05ec8ee819e807300243e880170016126406b809d01a2477405a4009802e002c01c800500a2015ca218009051a50fc01982cd0932035c04b80a1013a071405a85a1008207843db80cd0fde159c0c7404180f238ac71384cf1c51002600b80670072015c028800500160a24004805301ae0102029c053014901060048067002e00e402b8289000a3732004c039002e019c02b8289288600143c28a770f6e1fbc04a856700ba01a400480410112019c00b803900a2015ca21915301d60014121816500f641c405e9231162e2ccc59a85691b3d01060338041084e01ec5998a71161637c45974009802e019c01c805714ee1edc04a806900ba0024a21915301d60a24002800b1caa017c0658041084e1f5403d9355166629c459a80ab009a1794a22892c80bf0acc11e40578fbe005ca21805100162ed472a80e5007200143b880d10afa142c24c803301ce056c010873502a6469c02b87b703720a1c918818e80af014400b8039000a002c068849900662ed4a098771260e23b405382ea80a301440568057002e00e4002878500ce091402f944301c6037ca56854f030603c43fb8b0715f2484454b40f180ce1194599822914e1038e03380eb230a01ec05e8b3314e22c2c59780fd250d017e00b937b0ee21ddc16682d50e721cd44b7805f218e1edc3f7829b0ace153a028c0ad002e00e40029153288652b4070937b00a103868a98067003204c420e8043009e09946438b30815b015c00b8039015a03848a980dd01c603a600b9153024600140338a77014a076c0a28dde81c3005c01c80ad00ae019c12280dd802e0014a498dcd14ee01ec9fa92eb11be0722056c78500ce0a24a2180a7082e054c21b40a780ce036a02bc057002e00e400280672886091c05680b5014e0b44066824d295a159c0b840cda55e16643ef80211ea216bc7e886c3246a07dc9fa91532982405a053c017007200140338247015a02d42d087df00ae0a34053803d0b5e47442d98d0b291e05dc263807903c21edc17990a4814f005c01c800500ce091c05680b50b321f7ca21824d081605fca568015001a05f43db93f5014e49242fe9468816b066c6d98d5f1ac2355c3aa81c6815b019c00b82472886015c01c800500164dec72a877102a6066c686840a80c302542e987b727c9015e02b86a3203200e403080170042510c12694ad0efe5312030c04100ce02d478b828907420ddca6740578072005c020800500c2015a052cc1d014a308c60b40a5855a258a044ce2b06f2300a02bc0170016019c1238e2b1c5a300c6fd8dd31c4e1d54347805720d1018601c80170082002c03380a5015a131c12392151c5a32346fd82771c4d00ee6568ed30a2e3b6201cc03b002e463c3d5801f28861f7c0308039295a14640449153287e09ca01cc017231e007c00593b3049a063ca1f814d02ca022429a930706e21d6c13c8ddf07960d6c01c403b803e005c005802100ce3954878918f28861f7c3c887950f2e48f403083d100764ecc8ec824d0eba2cc458f818f0a0e056c2428535009e01262a58a6880771e14a56851922a6049a00bc31b002e002c8d180cd0fbe00ec72784b0807700ec00b9563009202162e985e12616471201dc017001600ec033808501ba42dc97940dd802e002c03380851dde0df46b390f104ba062409f40cd802e002c2c9823e8077002c8d180178076005c066831b0016454c8b882bc819b005c005803b222a019c00f80c9a2a600de02c8130802f002c01d911500ce037400f8017063609fc1cb90c70245005e18d803701ba007c033800b00764454863827f0246027400b80c91ff601f43f787ed24da113487a83c305a208ec34e8105208e3fb43ef93a305f900de03380dd003e002c01d91150636431c13f8123013a05340b280371e2e038403e926d077e024c3ad87611cde3494066835b057e3982070c00b00764454107819308923d743f7817d0ba607a206ec00b0076019c121904280770c6c01d806701ba04a407080e9048e0322074d36b01b9038685a9563036e541a06ec03b0016019c1218007080e439c06483bf216e388201dc31b007612349b58a608077431c00f800b00ce4c9c06495630b26055400b8ffb0fda43d401d812321cd00ee0aa800b00760b42064c00b07fd03160339554816f019c599801f146d02ce11c939f2a2608c40a880448123002c92b8267033d00cea1f82d48053002c18d92f3091a01f453080288063054c8ee401381661c1c34a80330e36247c491905d20ca127c25180dd098e15ac2d0953c8023002c232889b2442096455b400b8062510c008832d00160ca406480b7012206c48f682cd0472019c47680f08023002c008866b01c20324018832d0652004c47681628027002c0648031065a0ca4166400b8022) (ReplayFast.packedGroup 6 0x1f42005c00b231e1c8ca4f801f004200441ef91d50582004c0278a6914ca04ec5334013800e019c5928b13163a01cc5954011801600348c7872321e211cc3988735293e1eac00f87bb00060ce4010806708ca00440098a97016e24cc1dc94108027003400183390016007c3d5949f21e211cc8c787230022019c1218007002600dc08e8be713cd00de006800b293e007c8788473231e1c8c033824300060ce43d5801100262a4c14c8a8f02762a42009c63b00060ce4003846503e224cc5148a3302020eec10d89d9275e14aa008c0670486001c5368a4914aa29a450d8aef020217cc4ef93af0c2d002e00680070042019c00587770ee2151c39187350e621ce4a2183b9002602bc016803714da29245348a6b15de277c2c18010806f019c006800700161ddc2a387710e461ce4a218013005a03ac39880210e6a0ee423294d9005f0034a2180eb000e1dc439187770a8e17c431d84650ca6104447d8a9516462c6c5708847283d00b65858b3315362ca457381010481004e003800b0ee21cc4010873507720034a2187390e461ddc2a3915300260056011800304b2019c2328131003201fc01e813d2a4e29a45358a630f1a0e9c1f388932266211ca2e911c802700348a9800700161dc439880210e6a0ee4a2187390e461ddc03385830262006401e8a6914d60046533831714c9002e001800b057600b2005c0030d4200443c280130f3640b43be800d288600548a98023000e002c0338131003200f452a8a63074e3c8476483451ded008e0338036802b0034a21806708ca03aca038415049e066c264811b1b66090c6ab88d904b9004e00880030d42411c00986fd0fbe00fa009d04700061a8401083d30022003419c8741000e002c033828d0de6510c7b587930046054c0048589002607840c0850705d9004e01081c1090d00468ee800300421a8400587e1030a0fa4a1e83a507a61fac3b3873920fa0034a2180110d8a0ce43a0825900ce004c00a87c3084e00bc01992d70de6021c013819105de2c72017cfd31dd633f478c8fe31f9500560338a7102622ccc5468ae716422ca41128a9a8027000c19c8007045e004c1ed82570f8631d42898b208027000c19c80070016019c7a7802f1eae33340098ef48023000c3508021001a00548ee83d308e60ce43a080070016510c3f080eb20fa061439c876707d20e94a1e82a1008200447808ed5052a0d147974041800641f45388b2f16160104590901301f100568ee800d2886000c3508339000e002c010806722a61f8482381850e720fa486f805b21ba097c3798015098a094c3079379008900fe00185fd0de64222017c1371ead00a60338b2a804b001c0058d8b1b0236a463c8daf1a120d24131400d800e000c063800b004a065c060800308e219bc18d90c7001900960038003018e002c25780250b260772012c00300fa12aa006c49d076d001e0018333063600a4863936b00060ccc00580070d32416424b808b0455001e0148003066611f401f94f50016019c14682b7072e00341218007021206b48738df31c8a1f1c0f081d7268212b464b400d80060ccc014847d007e53d400580670386007c2608f17018a01440ac8165005e13e4049800d0fee00945894051803e03140338f170386000c199847d007e53d49b181e3001a115c3e0402980060ccc18d805100060ccc23e800b218e040c017802903c10146001833314c20e64010923d268100a6001800b00ce00a412280548013002c010800907261552022c0670262454c00c803d168603145358a65187a1e3489d81148083019c5858a7115362ccc5d58a3a807b019c0278b0700733254595401180ce00cc0088a6d046629a2019cb2b1646152c58d401780ce043a006cb35153602dc57e8be1162d002639d935c800b019c51c8b31165a2c7c109818d158e29d2001c00d000600cc004801700ce04b40028039176a0a24a2191dd033648c412780b300821edc04a87ef007a1052020c033001204ba01cc0170012003409680050066002c0338e551c9e47740cd923129f202448ba81af00720a2403088ec8073002c00b8e550006002406880d928a602c424c81670d51003600b9443002e0024006829f003e001461b80030066019c01c8bb5051200f43f787b7247100f600b8003176a00cc004800b008a158424c80528073005c004800d053e007c0028c37000600cc00580671caa02143f79407080623b4144945300e900360048c37000600cc00b8067007219bc33d9153021a29dc86e8015001a00f400f87d10dce41841b8860907c602045da88c329f60b8c1eb8041155e013c0138a4e80830a941308e58807b000c0198009002e002c00280a711da014c5da8499008900e68a983b4800700cc0048017007204b400180a722a6510c8ee90df033603a406e4003802e002401c812d000a060c0338465048a000c3e0807d161629c48ee8ae714122a6ca088c568073005c00482a9003e00cc16e80a7000a30dc8a98039035223b4005802100ce510c3f083b50c5219bc33d813507621dac08883d6807300cc0048017001600f461b82dd22a6510c86e8d0d007100f600b80330012002c8ee91d71fae00e61d08e548067002400b8033000a459400f800b004243c43d58107186e0aa414f80c3287e454c72a94870596035c5a080628067002400b80670fa2)))) (q (q (ReplayFast.packedGroup 6 0x1da040c05b002a001203cc647008a014402d8009002a01a63fb808080a3017c598805b16662c4c36585f5163a08b40288b2b2a7a01e4034875d043e00143c286d111ce1b74812893709ae171c3e480890b2250d47e240899666022408f8f47287e05aa044c7ed27ea3f247a59137015101a603c953d00a201a402d8fcf16662c4c59886cb0e7a00147f68fcc80f32cac5988b1d045a2c4c3a280790a3e02163c2800480f31c8c3f685dd16621d14a9e8b2b00a2016caaa8b1d045a2c4c004820701a626845028501010a02247224069963a016caaa864116622ccc58986cb0bea08b45928503096e017c595953d0409016e02d8b1323aa2cac58e8b3121e211cc0048a6d08d2064458385ab22e22c9454b8087185e183451b405b811e022ca2291d500a243c403c80690026016c8a9809080b7066c121805a8123066c243804f027e13645328a6b031a0b92034d1d500f2066c010808b288a45c412182c100d2016c6ae86a50f220f442c34079811651148c7860d010e024435d918f127e03dc86387ab203e0a8c03c804081231eac00988a0811f022ca2291d5297e03f487884730f560024533804f15223b344ce8a31035618345798087218e0042045c081001102262c3814f0a89021e01084e4810b3f1c3a28fc8810747543238015008902065378b1f08d2013c5848a99218e07c4040905700be2cb2040cafb28a22b9203ec07707c22b1a001c003013d0196001806480f3000c86040758006033a039c003068501c6001807080db000c08b406980060f72033c003017d018e00190be80c3000c247405f80061caa02ec0032a55016e00194da80af000c189405580065092029c0030265014600193dc8093000c230404580061f92020c0030fcd00fe0018340807b000c18040379626013c5324031809e2c92017ca8b08d22922015c1310256036a014c00300ca4fd2000c00304220002012c00309a1008eab1800309a2000c108824501aa11b46474017a18e01fa00ac785166a2ccc00a879916422cbc2b18c9314e1005600180150e562cba00ac131153600540128023002d00960018a9b14e207c433d89c7166a2ccc01287230fd60e4c38690ff08be148c01640258f6e2bf40d58b3516661fc4239815f0341005600189c7071a1fb45998023002e2cbc8cb8015072616fc3288a7115ce2ca40f894048047000c00081ab15fa007e8638a7108d22c2a00bcb330bce1fbc2398785033a29c200ac9c7166a0e340fb87ef0fda1cf42398ae728e62ca2009c00300021eac878918f156a1e543c8847300420e4ca5f801114ce29545348013002a203c5244013800600848c787910f2a0e4c00087ab21e211cc55a94bf002229bc5348a5514c629ac533878501d610e44f98a9d00ee23ec0c18db314ca21fc1c18012802b000c00087ab21e211cc010918f0f221e541c98ab5297e00445378a63090a52b45348a5514ce1e1453589f3153a138447d81831b6610ec43f910f03ca004e12489de8023013ca2680eb289e00342348a8a801b4a8ca02400b80060c7a004c0030001001e0018306800b1f8c001c00921e211cc00f87bb000609640338465001a120c8a991d5000a0b0402789bb137e02dc57c8b0715c62cac3fd8265083607d431f85ed240a25241f2878f0f12224c89988a91c260b841004005801a0024878848323aa020c8a987ab003e000c0058067000e089c533801114fe28e457d8b31000a179c31b8221005654cc024401180ce29ac52e8a1b14da179c31b85630441003600490f108e6007c033824301060034003c01f0016001c53782c10ae5003600f8ec7001a019c121800b000e119431d82c11aa635843ae8a3912662a62006c06708ca0aac54b82930f4600a2004c003001a002c033846528860314008864723ba1a943c9800900262cd4585813116662a345948a9b02be18ec3248a3b00f609bc57e8157280e0a341d3865d10ba06ac951879d10ae216442d861f0fba22ac88691250882100429394590a49004e0058067000600448ee86a50f2600243c2800d018a510c12c8465002a454c02780131e2e01645988265160e2c943d084750e520f9c44991331152211c1fc83fd223211042e4861f06b614b200ac067002247743c2800d2886000c12c8465002a005c20e802304ca2c1c54b83e7113e481a011c00b046d005e005806715f61fdc57c40158022003400580c5288601ec05780150fee17c451c8a99038e50a200ac067152e0a3c149401380ce454c00c4011801a002c03380c508f2510c00b8013002217ac3c692870a52454c5764013801603140338465166a04c45998a9b097a317447e815f13e50046001825908ca107444d400b801a510c0088013000e000c00591550ee21c8c3bb854706721d0401087350e621ce48a983b9258200548a9802300420f240a5819b1b660092009c00b00da019c2328013152e0aac01787bb016e072c8ea8028805f019c0098b33006200bc01440318556019c54b81f1034500be0038003001645540188770802700340038003001645543bb85470ee21c8c009801f0e7200dc39887350042019ca2183b9005e00b201bca6914922954a21810101d602bc295821a8027001c001800b22aa1dc439c87310e6a003400880670e461ddc2a3802128860ee4016811b1b661e3454e40118016000c8aa8021247a) (q (ReplayFast.packedGroup 6 0xd602e89030e7224743db87f1004a121a00ac1190025002e0328770800717c42f58a7c80032ed410880010012000c2368a4880072ed4108800908da29540018a5d08f625941cb804b000a002c91e801f0632455a005c0f50202150c534400384222ed48638014800300d400182390001000e5da80350016000c5da4035976a0e5c0304001976a0e5c025800108da286c2128034809b475c7eb40178422005c502804d13b207644f389fb034a007c87891d508e600240fc8a02809b2544026801f001a28140ec89e700fe17c44ef81f10c761edc48189ff00aa280201cd0c70072014410887b712062c9402b8a6880a308448a9805f00ce014454b8a49152a17c48b34051a2a603ac033805114da17c431c805480a3454c02f80eb00ce5044028805b15c5014602f810100a22c1c0348b2a80cf2a440288b1c80b717c402a40518072016c10a805100ce2c64863805f15ba2c0458d810100d305d444e40678072016c0f8863b0be2015402b405b8fea230a02bc64f218e513c0044055842a1edc344854b11f6211c86387ed015e0662028c7b714ce431c4818a5501d60894534404980920142027c8e1003e17c431d864f0072194c02780338e72017c8b68032809f160c3b9404980722624024848300aa298c0278b0680ab00e44c4805500ee29b202ac03900aa262402580190b0602e409f841f028a013c8ca803114ee08cc76a4055a73600e2024c049007226244de83d3009200e44c48a6d137a008400f8af90b061ba402a84a91656042c11c8a37034e220a02ac5fd094a13e427a808d0132177c0858147070d012601c864f009e29740248021047204fc0d3801f00be299c367811a8093488c32780390092042c0b0806d0172013c52e864f14c604fc86e834d00cd01260e989bc804f07c431d852b042e170c2e491f10ca5007e108802716522b9c5388b3302622a6c080801f15fa51442c28b20803f007c004402780b6282402b857b009229c40358a9b2a8628ec02a88570dba009c50a405594e22b9ca2893a900a9015e0248b33001a01a4009808516410126024801300d2003402d8a090092004c2bb904d165d0126597804900d62a6c02d8a0915ce29c402b8a3b27e22ccc2f78c9100f62bf203bc4690011015e2fb804900d62a6c5738a7100ee2ccc31d892b00ad01de02d8a090af64132024c0770092004c8e08b350abe2c8203bc04900262ccc2ae8b20809301a4006805b00922822035c05b1412196c0984069897e016c5048063a2060176314804080b70844599805b0aca2c8202dcae7042204c454d8a711666016c00985ef0cb2015a02dcb2114e208440988a9b03e22ccc31d8ae701f620c402d8bf101a628ec9e18139166a0ddc27e804a80b72b9c1088131153603ec5998a7116520eec590916f0b0a0d542a940579922015658590c715f9014e03b801280a3009401cc211001900961088025004204c2012c05f001200940278013000e01f45354025a2a6009457c805f007229b201bc05326d1009602881d9006e45c40124051824200dc02888c700a60032018c03114d1014e0318483091a1fc403590c7294d0146090881526d100de531804f04222c1a012d31b29fe197c01b936d09060154312802500b605040a783a3030e015a01bc05d2636044c9b940278f0a09a2009c21115b62c4c5328037151e004c58b805115e200342f881f1039a51446488aa710b2442402f8b0d1622009c10581cf0f4e240c0c1870b145d014656d8a65006e2a3c3db800d03e2240c5868b0f004e203a009c9a300260032026c2cf0019012e1088aa900be2ab455780db150629340f88a9f0012062c82b90c728a22a8a024c6030b021bfa022cae3009e2952021cd13078e3412016c0ed0aca05a2010c021002500561a68008802748f4002400794ce013c58e4003802605540a18159000e02ec24d843f03c6014c22a922b0005004e0ac815d233d0036028804300420034599860909ca010c0068b3314da2c745988009164a004c8b88350802715343d58a6d152e07c44078ae2801b014400695550c12021c006955514de299c2b18a5514d200548b88013000900568ea8a6b0bce1eac2b19481149100360278015009200342908b1f005a2a62006c04f002a012487884730f5618ec291804516322a4456e81f1001901260288609010d01162b1802d009a03dc49f804f150e00548ea8a9521e211cc02886090f5618ec004801108d206448638ddb0fa6162c02086f5024a4c743158a830092012c1388dd71af100b600a90f108e6014430491d50f5618ec026872303e200b4570800d010e2c8a016c63b21e211cc0f892a300a218244f981a111f606ac4239003005a021c57a402d80a2182400490c7010e513a00ac04f0c760134391804300a22cd459080151e2e2a6c2b18083008a11e431385e719222bf48638b0b005a24ac25f80ab1475013602187f1231e4fd42399555166a2c840988afd0ac6020c54d81ab01de11e2021c00900d2010c0268a9715c601e457c945110ae1b748b6805f165501e600490c706a1016e9b0848309ba0172026c0430f76016c23c915300321e8458e8641166200143c28009009a11a48d6841d160e28dc46493612636018ca7f87610eaa48646eb8dbe80b70024323915b06a1014602d805100f2555423c80810fee2c5458f8085810a) (ReplayFast.packedGroup 4 0x50443df862900160024037891d0059002e5958b1d01e62a5a004c5f10ca623f436e916d16362a5457b859715c1001e5358a6d14ce297452a89271491000e004834d0006151c0068005006a007c007802d002e000401c804901a21dcca2a869d28c1000e006800f006a010431a805f003e0174002800900161a941e98473000e302c1c6801108d229a45368a670006295400c813d0202005c01780390091006600780050d4a0174605838d0fda1c8c020863511b900460048b070022298a003c00d001e001400586a507a6017c8168035003e0024193929b000e3ffc96d87eb23ae0064a038039260609140214019801a002c193929b000e3ffc02f800523ae1cc403892db20fa00d400f802522a6012402280310de6016400b80ff245236cc6844007801a017c83e93f5086e1dc401280070de600ac98e81450075002e006803500be007c0028009003a0064005802900e6019441087ed086e1dcc2e980250092011401884f30de6005c403934f01fe19fc025814506ee349a00cc2d7001a00d41b9800126f6005c025801b0fe21fb49fa843708e61e7400c8145008a00c400384210a0603fc1b688851102204c88694b10a4d006e02f80050ed63ffc00d905b23ae367a00ec03d007e0004686805f000a01340e8400f803a003c128825500e9))) (q (ReplayFast.packedGroup 3 0x160c029401383e206ac8c98047205e004c47d804e80232bcc5488a6715ba122c648400f801a001c00485f1218e01240088af31522299c0078adc8023003439c8007001217c4863804900be00445248a9322ce2a52008c00d0e721c8c00490c700222b5c52e8af50202152c0134011801a1ce400485f1001629a456f800f992251448398032801717c402f868911f623f481786dd043a29548b68ae0801300348638007009229b458e8a9715f22b8c3d081ab08f600243918739164a0404142885710b61b74892803324250026006805f165600043b980050afa160c3c280151649001e0068037002e431c02f80070046) (q (ReplayFast.packedGroup 1 0x12400485f1001e004400580051529002e863801f000201242f88011002a1fb42ee87f108e6002c009806314d10056000805f15ee001600287730f0a) (ReplayFast.packedGroup 0 0x208645001a0084006800300be431c00f80070002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36888 : (runProg 6 (evenMask 217) (s36888,get4 s36888 0) p36888).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1.H1 := by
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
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
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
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
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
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
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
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
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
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
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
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
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1257 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1308 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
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
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1367 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1595 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1744 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1773 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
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
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2193 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2200 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2211 := (m.upC 42 0 [43, 46] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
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
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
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
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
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
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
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
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2904 := (m.upC 56 0 [58, 60, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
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
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3287 := (m.lowC 63 0 [62, 61, 59, 47, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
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
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4557 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6061 := (m.poolC false [5, 27] [40] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6149 := (m.poolC false [6, 51] [40] 0 0 (by decide))
  have Z6150 := (m.poolC false [6, 51] [40] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6253 := (m.poolC false [15, 27] [40] 0 0 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6429 := (m.poolC false [20, 51] [40] 0 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6493 := (m.poolC false [24, 27] [40] 0 0 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6502 := (m.poolC false [24, 30] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6510 := (m.poolC false [24, 39] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 15, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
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
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 24, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 27, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h16 h26 h32 h64 h78 h87 h90 h92 h96 h102 h118 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u127 (R u109 (R u107 Z2420 107) 109) 127)
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u127 (R u126 (R u109 Z3134 109) 126) 127)
  have u62 := (R u126 Z3158 126)
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s36888 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3317,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u109 Z663 109),(R (R Z4861 u32 32) u96 96),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1386,(R Z6767 u16 16),Z1386,Z1386⟩,⟨(R u107 Z2272 107),(R Z7326 u16 16),(R u107 Z2272 107),(R u107 Z2272 107)⟩⟩,⟨⟨Z164,Z3539,Z164,Z164⟩,⟨Z982,(R Z5180 u78 78),Z982,Z982⟩,⟨(R u127 Z1611 127),Z6915,(R u127 Z1611 127),(R u127 Z1611 127)⟩,⟨(R u113 Z2518 113),Z7435,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z320,Z3761,Z320,Z320⟩,⟨Z1097,(R (R (R Z5709 u32 32) u96 96) u102 102),Z1097,Z1097⟩,⟨Z1890,Z7028,Z1890,Z1890⟩,⟨Z2680,(R Z7591 u92 92),Z2680,Z2680⟩⟩,⟨⟨Z455,(R (R Z4276 u32 32) u96 96),Z455,Z455⟩,⟨Z1217,(R Z6194 u92 92),Z1217,Z1217⟩,⟨Z2093,(R Z7217 u92 92),Z2093,Z2093⟩,⟨(R u113 Z2934 113),Z7730,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3372,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z752,(R (R Z4942 u32 32) u96 96),Z752,Z752⟩,⟨Z1422,Z6795,Z1422,Z1422⟩,⟨(R u45 Z2310 45),(R (R Z7349 u16 16) u118 118),(R u45 Z2310 45),(R u45 Z2310 45)⟩⟩,⟨⟨Z186,Z3575,Z186,Z186⟩,⟨Z999,(R Z5336 u87 87),Z999,Z999⟩,⟨Z1755,(R Z6936 u92 92),Z1755,Z1755⟩,⟨(R u113 Z2552 113),Z7453,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z353,Z3814,Z353,Z353⟩,⟨Z1113,(R (R (R Z5765 u32 32) u96 96) u102 102),Z1113,Z1113⟩,⟨Z1996,(R Z7072 u92 92),Z1996,Z1996⟩,⟨(R Z2760 u62 62),(R Z7633 u92 92),(R Z2760 u62 62),(R Z2760 u62 62)⟩⟩,⟨⟨(R (R Z511 u78 78) u90 90),Z4540,(R (R Z511 u78 78) u90 90),(R (R Z511 u78 78) u90 90)⟩,⟨(R (R Z1252 u87 87) u96 96),Z6342,(R (R Z1252 u87 87) u96 96),(R (R Z1252 u87 87) u96 96)⟩,⟨Z2155,(R Z7244 u118 118),Z2155,Z2155⟩,⟨(R u43 Z3009 43),(R (R Z7764 u92 92) u118 118),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3434,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z824 u78 78) u96 96),(R Z5033 u102 102),(R (R Z824 u78 78) u96 96),(R (R Z824 u78 78) u96 96)⟩,⟨Z1487,(R Z6839 u92 92),Z1487,Z1487⟩,⟨(R u45 Z2338 45),(R Z7377 u16 16),(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨(R u65 Z232 65),Z3649,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1025,Z5408,Z1025,Z1025⟩,⟨(R u107 Z1818 107),Z6971,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2616 113),(R Z7502 u92 92),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z381,Z3866,Z381,Z381⟩,⟨(R Z1146 u118 118),Z5798,(R Z1146 u118 118),(R Z1146 u118 118)⟩,⟨(R Z2046 u111 111),Z7138,(R Z2046 u111 111),(R Z2046 u111 111)⟩,⟨Z2840,(R Z7656 u118 118),Z2840,Z2840⟩⟩,⟨⟨Z559,(R (R Z4572 u32 32) u96 96),Z559,Z559⟩,⟨(R u26 Z1310 26),(R Z6494 u92 92),(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨(R u43 Z2213 43),Z7281,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u64 Z3063 64),(R Z7791 u118 118),(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3488,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z922,(R Z5135 u78 78),Z922,Z922⟩,⟨(R Z1517 u125 125),Z6872,(R Z1517 u125 125),(R Z1517 u125 125)⟩,⟨(R (R Z2486 u111 111) u128 128),(R Z7407 u118 118),(R (R Z2486 u111 111) u128 128),(R (R Z2486 u111 111) u128 128)⟩⟩,⟨⟨Z272,Z3707,Z272,Z272⟩,⟨Z1057,(R (R (R Z5545 u32 32) u87 87) u96 96),Z1057,Z1057⟩,⟨Z1866,(R Z6996 u92 92),Z1866,Z1866⟩,⟨Z2660,Z7533,Z2660,Z2660⟩⟩,⟨⟨Z397,(R (R Z4084 u32 32) u96 96),Z397,Z397⟩,⟨Z1163,(R Z6061 u92 92),Z1163,Z1163⟩,⟨Z2062,(R (R Z7184 u16 16) u118 118),Z2062,Z2062⟩,⟨(R u64 Z2857 64),(R (R Z7693 u92 92) u118 118),(R u64 Z2857 64),(R u64 Z2857 64)⟩⟩,⟨⟨Z609,(R (R Z4760 u78 78) u102 102),Z609,Z609⟩,⟨(R u26 Z1326 26),(R Z6658 u118 118),(R u26 Z1326 26),(R u26 Z1326 26)⟩,⟨(R u107 Z2240 107),(R Z7305 u16 16),(R u107 Z2240 107),(R u107 Z2240 107)⟩,(R (R u126 (R (R Z3205 u118 118) u125 125) 126) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3322,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z692 u16 16),(R (R Z4865 u32 32) u96 96),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1401,(R Z6773 u16 16),Z1401,Z1401⟩,⟨(R u107 Z2276 107),(R Z7332 u16 16),(R u107 Z2276 107),(R u107 Z2276 107)⟩⟩,⟨⟨Z172,Z3546,Z172,Z172⟩,⟨Z986,(R (R Z5248 u32 32) u96 96),Z986,Z986⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z6920 u16 16),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨Z2522,Z7439,Z2522,Z2522⟩⟩,⟨⟨Z326,Z3765,Z326,Z326⟩,⟨Z1101,(R (R Z5713 u32 32) u96 96),Z1101,Z1101⟩,⟨(R u109 Z1936 109),(R Z7043 u92 92),(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨(R u49 Z2694 49),Z7597,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u26 Z471 26),(R (R Z4331 u32 32) u96 96),(R u26 Z471 26),(R u26 Z471 26)⟩,⟨Z1224,(R Z6242 u16 16),Z1224,Z1224⟩,⟨(R Z2097 u102 102),Z7227,(R Z2097 u102 102),(R Z2097 u102 102)⟩,⟨(R u26 Z2956 26),(R Z7736 u92 92),(R u26 Z2956 26),(R u26 Z2956 26)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3380,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z758,(R (R (R Z4969 u32 32) u87 87) u96 96),Z758,Z758⟩,⟨(R u26 Z1429 26),Z6801,(R u26 Z1429 26),(R u26 Z1429 26)⟩,⟨(R u109 Z2315 109),(R (R Z7356 u16 16) u92 92),(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨Z190,Z3589,Z190,Z190⟩,⟨Z1003,(R (R (R Z5374 u32 32) u96 96) u102 102),Z1003,Z1003⟩,⟨Z1773,(R Z6942 u118 118),Z1773,Z1773⟩,⟨(R Z2574 u118 118),(R Z7457 u118 118),(R Z2574 u118 118),(R Z2574 u118 118)⟩⟩,⟨⟨Z359,Z3820,Z359,Z359⟩,⟨Z1123,(R (R Z5771 u32 32) u96 96),Z1123,Z1123⟩,⟨Z2020,(R Z7085 u92 92),Z2020,Z2020⟩,⟨Z2797,Z7640,Z2797,Z2797⟩⟩,⟨⟨(R u43 Z528 43),(R (R (R Z4558 u32 32) u96 96) u102 102),(R u43 Z528 43),(R u43 Z528 43)⟩,⟨(R u26 Z1257 26),Z6406,(R u26 Z1257 26),(R u26 Z1257 26)⟩,⟨Z2178,(R Z7250 u92 92),Z2178,Z2178⟩,⟨(R u107 Z3028 107),(R Z7772 u118 118),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3451,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R (R (R Z5063 u32 32) u78 78) u96 96),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1493,(R Z6846 u92 92),Z1493,Z1493⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z7383 u16 16),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩⟩,⟨⟨Z244,Z3656,Z244,Z244⟩,⟨Z1034,(R (R Z5464 u32 32) u96 96),Z1034,Z1034⟩,⟨Z1840,Z6977,Z1840,Z1840⟩,⟨Z2642,(R Z7512 u92 92),Z2642,Z2642⟩⟩,⟨⟨Z385,Z3889,Z385,Z385⟩,⟨Z1151,(R Z5819 u102 102),Z1151,Z1151⟩,⟨Z2050,Z7142,Z2050,Z2050⟩,⟨Z2844,(R Z7669 u118 118),Z2844,Z2844⟩⟩,⟨⟨(R Z586 u16 16),(R (R Z4580 u32 32) u96 96),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u26 Z1314 26),(R Z6518 u118 118),(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨(R u43 Z2223 43),(R Z7288 u118 118),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z3076,Z7820,Z3076,Z3076⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3496,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z932,(R (R (R Z5150 u32 32) u78 78) u96 96),Z932,Z932⟩,⟨(R u26 Z1525 26),Z6890,(R u26 Z1525 26),(R u26 Z1525 26)⟩,⟨(R u49 Z2505 49),Z7414,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R Z294 u78 78),Z3713,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1067,(R Z5577 u87 87),Z1067,Z1067⟩,⟨Z1875,Z7002,Z1875,Z1875⟩,⟨Z2666,Z7552,Z2666,Z2666⟩⟩,⟨⟨Z401,(R (R Z4160 u78 78) u102 102),Z401,Z401⟩,⟨Z1167,Z6078,Z1167,Z1167⟩,⟨Z2066,Z7191,Z2066,Z2066⟩,⟨Z2873,(R Z7701 u118 118),Z2873,Z2873⟩⟩,⟨⟨(R Z615 u92 92),(R (R Z4789 u32 32) u96 96),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨(R u26 Z1330 26),Z6719,(R u26 Z1330 26),(R u26 Z1330 26)⟩,⟨(R u43 Z2244 43),(R (R Z7310 u16 16) u92 92),(R u43 Z2244 43),(R u43 Z2244 43)⟩,(R u126 (R (R Z3209 u118 118) u125 125) 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3328,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z696,(R Z4879 u102 102),Z696,Z696⟩,⟨(R Z1408 u92 92),Z6779,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u45 Z2297 45),(R Z7337 u16 16),(R u45 Z2297 45),(R u45 Z2297 45)⟩⟩,⟨⟨Z176,Z3551,Z176,Z176⟩,⟨Z991,(R (R (R Z5269 u32 32) u96 96) u102 102),Z991,Z991⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z6925 u16 16),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2526 49),(R Z7444 u92 92),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z333,Z3793,Z333,Z333⟩,⟨Z1105,(R (R Z5755 u32 32) u96 96),Z1105,Z1105⟩,⟨Z1955,(R Z7056 u16 16),Z1955,Z1955⟩,⟨(R (R Z2731 u118 118) u125 125),(R Z7601 u118 118),(R (R Z2731 u118 118) u125 125),(R (R Z2731 u118 118) u125 125)⟩⟩,⟨⟨(R u26 Z478 26),(R Z4388 u87 87),(R u26 Z478 26),(R u26 Z478 26)⟩,⟨Z1239,(R Z6266 u16 16),Z1239,Z1239⟩,⟨(R Z2101 u102 102),Z7232,(R Z2101 u102 102),(R Z2101 u102 102)⟩,⟨(R u126 Z2973 126),(R Z7746 u92 92),(R u126 Z2973 126),(R u126 Z2973 126)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3392,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z773 u111 111),(R (R (R Z5013 u32 32) u96 96) u102 102),(R Z773 u111 111),(R Z773 u111 111)⟩,⟨Z1467,(R Z6819 u92 92),Z1467,Z1467⟩,⟨(R u109 Z2326 109),(R (R Z7360 u16 16) u92 92),(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨(R u1 Z195 1),Z3606,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1007,(R (R Z5378 u32 32) u96 96),Z1007,Z1007⟩,⟨Z1781,Z6959,Z1781,Z1781⟩,⟨(R u49 Z2588 49),(R Z7475 u118 118),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z366,Z3854,Z366,Z366⟩,⟨Z1129,(R (R Z5779 u32 32) u96 96),Z1129,Z1129⟩,⟨Z2026,Z7109,Z2026,Z2026⟩,⟨(R u127 Z2815 127),(R Z7647 u92 92),(R u127 Z2815 127),(R u127 Z2815 127)⟩⟩,⟨⟨(R u107 Z545 107),(R (R Z4564 u32 32) u96 96),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1293,Z6429,Z1293,Z1293⟩,⟨Z2200,(R Z7254 u92 92),Z2200,Z2200⟩,⟨(R u127 (R u107 Z3037 107) 127),(R Z7778 u118 118),(R u127 (R u107 Z3037 107) 127),(R u127 (R u107 Z3037 107) 127)⟩⟩⟩,⟨⟨⟨Z88,Z3456,Z88,Z88⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z5084 u78 78),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1498,Z6851,Z1498,Z1498⟩,⟨(R u64 Z2452 64),(R Z7390 u16 16),(R u64 Z2452 64),(R u64 Z2452 64)⟩⟩,⟨⟨Z261,Z3675,Z261,Z261⟩,⟨(R Z1039 u92 92),(R (R Z5468 u32 32) u96 96),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z1850,Z6983,Z1850,Z1850⟩,⟨Z2648,(R Z7522 u92 92),Z2648,Z2648⟩⟩,⟨⟨Z389,(R (R Z4010 u32 32) u96 96),Z389,Z389⟩,⟨Z1155,Z5978,Z1155,Z1155⟩,⟨Z2054,(R Z7175 u16 16),Z2054,Z2054⟩,⟨(R u64 Z2848 64),(R Z7678 u118 118),(R u64 Z2848 64),(R u64 Z2848 64)⟩⟩,⟨⟨(R Z590 u16 16),(R Z4624 u102 102),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u26 Z1318 26),(R Z6550 u92 92),(R u26 Z1318 26),(R u26 Z1318 26)⟩,⟨(R u107 Z2228 107),(R Z7296 u16 16),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R (R Z3100 u92 92) u128 128),Z7834,(R (R Z3100 u92 92) u128 128),(R (R Z3100 u92 92) u128 128)⟩⟩⟩,⟨⟨⟨Z150,Z3505,Z150,Z150⟩,⟨Z941,(R (R (R Z5154 u32 32) u78 78) u96 96),Z941,Z941⟩,⟨(R (R (R Z1566 u78 78) u90 90) u96 96),Z6902,(R (R (R Z1566 u78 78) u90 90) u96 96),(R (R (R Z1566 u78 78) u90 90) u96 96)⟩,⟨(R u113 Z2509 113),Z7421,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R (R Z298 u78 78) u102 102),Z3721,(R (R Z298 u78 78) u102 102),(R (R Z298 u78 78) u102 102)⟩,⟨Z1078,(R (R Z5663 u32 32) u96 96),Z1078,Z1078⟩,⟨Z1880,Z7006,Z1880,Z1880⟩,⟨Z2672,Z7569,Z2672,Z2672⟩⟩,⟨⟨Z406,(R Z4200 u87 87),Z406,Z406⟩,⟨Z1173,(R Z6130 u92 92),Z1173,Z1173⟩,⟨Z2072,(R Z7198 u118 118),Z2072,Z2072⟩,⟨(R (R Z2888 u118 118) u128 128),Z7713,(R (R Z2888 u118 118) u128 128),(R (R Z2888 u118 118) u128 128)⟩⟩,⟨⟨(R u45 Z622 45),Z4795,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1362,(R Z6732 u16 16),Z1362,Z1362⟩,⟨(R u43 Z2248 43),(R Z7315 u16 16),(R u43 Z2248 43),(R u43 Z2248 43)⟩,(R (R u127 (R (R Z3261 u111 111) u125 125) 127) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3352,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z747 u16 16),Z4894,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u26 Z1415 26),Z6784,(R u26 Z1415 26),(R u26 Z1415 26)⟩,⟨(R u45 Z2305 45),(R (R Z7343 u16 16) u92 92),(R u45 Z2305 45),(R u45 Z2305 45)⟩⟩,⟨⟨Z180,Z3569,Z180,Z180⟩,⟨Z995,(R (R Z5273 u32 32) u96 96),Z995,Z995⟩,⟨Z1744,(R Z6929 u16 16),Z1744,Z1744⟩,⟨(R u49 Z2530 49),(R Z7448 u92 92),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z348,Z3800,Z348,Z348⟩,⟨Z1109,(R (R (R Z5761 u32 32) u96 96) u102 102),Z1109,Z1109⟩,⟨Z1964,(R Z7061 u16 16),Z1964,Z1964⟩,⟨(R Z2756 u62 62),Z7621,(R Z2756 u62 62),(R Z2756 u62 62)⟩⟩,⟨⟨(R Z507 u78 78),(R (R Z4514 u32 32) u96 96),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R (R Z1248 u87 87) u96 96),Z6306,(R (R Z1248 u87 87) u96 96),(R (R Z1248 u87 87) u96 96)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z7236,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u126 Z2989 126),(R Z7757 u92 92),(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3399,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z808,(R (R Z5017 u32 32) u96 96),Z808,Z808⟩,⟨Z1474,Z6830,Z1474,Z1474⟩,⟨(R u45 Z2331 45),(R Z7365 u16 16),(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨(R u65 Z225 65),Z3633,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1018,(R Z5393 u102 102),Z1018,Z1018⟩,⟨(R u43 Z1792 43),Z6963,(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u113 Z2605 113),Z7489,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R Z377 u16 16),Z3860,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1138,(R Z5791 u102 102),Z1138,Z1138⟩,⟨Z2038,(R Z7128 u92 92),Z2038,Z2038⟩,⟨(R u127 Z2821 127),Z7652,(R u127 Z2821 127),(R u127 Z2821 127)⟩⟩,⟨⟨(R u107 Z554 107),(R (R Z4568 u32 32) u96 96),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R Z1305 u90 90),(R Z6454 u92 92),(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨Z2204,(R Z7261 u118 118),Z2204,Z2204⟩,⟨(R u107 Z3045 107),Z7784,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3463,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z883,(R (R (R Z5107 u78 78) u87 87) u102 102),Z883,Z883⟩,⟨Z1509,Z6863,Z1509,Z1509⟩,⟨(R (R Z2482 u111 111) u128 128),(R Z7401 u92 92),(R (R Z2482 u111 111) u128 128),(R (R Z2482 u111 111) u128 128)⟩⟩,⟨⟨Z267,Z3684,Z267,Z267⟩,⟨Z1044,(R (R (R Z5532 u32 32) u87 87) u96 96),Z1044,Z1044⟩,⟨Z1859,(R Z6992 u92 92),Z1859,Z1859⟩,⟨Z2652,(R (R Z7527 u92 92) u118 118),Z2652,Z2652⟩⟩,⟨⟨Z393,(R Z4020 u102 102),Z393,Z393⟩,⟨Z1159,(R Z6038 u16 16),Z1159,Z1159⟩,⟨Z2058,(R Z7179 u16 16),Z2058,Z2058⟩,⟨Z2853,(R Z7688 u92 92),Z2853,Z2853⟩⟩,⟨⟨Z596,(R (R Z4741 u32 32) u96 96),Z596,Z596⟩,⟨(R u26 Z1322 26),(R Z6586 u118 118),(R u26 Z1322 26),(R u26 Z1322 26)⟩,⟨(R u107 Z2233 107),(R Z7301 u16 16),(R u107 Z2233 107),(R u107 Z2233 107)⟩,(R (R Z3104 u92 92) u128 128)⟩⟩,⟨⟨⟨Z160,Z3521,Z160,Z160⟩,⟨Z958,(R (R Z5168 u78 78) u102 102),Z958,Z958⟩,⟨Z1586,(R Z6907 u92 92),Z1586,Z1586⟩,⟨(R u113 Z2513 113),Z7429,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z307,Z3756,Z307,Z307⟩,⟨Z1093,(R (R Z5667 u32 32) u96 96),Z1093,Z1093⟩,⟨Z1886,(R Z7018 u118 118),Z1886,Z1886⟩,⟨Z2676,(R Z7584 u118 118),Z2676,Z2676⟩⟩,⟨⟨(R u65 Z437 65),(R Z4224 u102 102),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1208,(R Z6170 u16 16),Z1208,Z1208⟩,⟨Z2083,(R Z7205 u92 92),Z2083,Z2083⟩,⟨Z2893,Z7724,Z2893,Z2893⟩⟩,⟨⟨(R u45 Z634 45),(R (R Z4839 u32 32) u96 96),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1381,Z6758,Z1381,Z1381⟩,⟨(R u43 Z2252 43),(R Z7321 u16 16),(R u43 Z2252 43),(R u43 Z2252 43)⟩,(R u64 (R (R (R Z3286 u32 32) u62 62) u63 63) 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3318,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u109 Z664 109),(R (R Z4862 u32 32) u96 96),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1397,(R (R Z6769 u16 16) u92 92),Z1397,Z1397⟩,⟨(R u107 Z2273 107),(R Z7327 u16 16),(R u107 Z2273 107),(R u107 Z2273 107)⟩⟩,⟨⟨Z165,Z3540,Z165,Z165⟩,⟨(R Z983 u87 87),(R (R Z5198 u32 32) u96 96),(R Z983 u87 87),(R Z983 u87 87)⟩,⟨(R u127 Z1614 127),(R Z6917 u16 16),(R u127 Z1614 127),(R u127 Z1614 127)⟩,⟨(R u113 Z2519 113),Z7436,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z321,Z3762,Z321,Z321⟩,⟨Z1098,(R (R Z5710 u32 32) u96 96),Z1098,Z1098⟩,⟨(R u45 Z1892 45),(R Z7032 u118 118),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2681,(R Z7592 u92 92),Z2681,Z2681⟩⟩,⟨⟨Z459,Z4300,Z459,Z459⟩,⟨Z1220,Z6206,Z1220,Z1220⟩,⟨Z2094,Z7218,Z2094,Z2094⟩,⟨(R Z2942 u125 125),(R Z7733 u92 92),(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3373,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z753,(R Z4944 u102 102),Z753,Z753⟩,⟨Z1423,(R Z6796 u92 92),Z1423,Z1423⟩,⟨(R u45 Z2311 45),(R Z7351 u16 16),(R u45 Z2311 45),(R u45 Z2311 45)⟩⟩,⟨⟨Z187,Z3578,Z187,Z187⟩,⟨Z1000,(R (R Z5353 u32 32) u96 96),Z1000,Z1000⟩,⟨Z1756,Z6937,Z1756,Z1756⟩,⟨(R u113 Z2556 113),Z7454,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z354,Z3816,Z354,Z354⟩,⟨Z1114,(R (R Z5768 u32 32) u96 96),Z1114,Z1114⟩,⟨Z2006,Z7073,Z2006,Z2006⟩,⟨Z2787,Z7634,Z2787,Z2787⟩⟩,⟨⟨Z512,(R (R Z4554 u32 32) u96 96),Z512,Z512⟩,⟨(R Z1253 u96 96),Z6350,(R Z1253 u96 96),(R Z1253 u96 96)⟩,⟨Z2175,Z7246,Z2175,Z2175⟩,⟨(R u43 Z3015 43),Z7769,(R u43 Z3015 43),(R u43 Z3015 43)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3436,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z826 u78 78) u96 96),Z5042,(R (R Z826 u78 78) u96 96),(R (R Z826 u78 78) u96 96)⟩,⟨Z1488,(R Z6842 u92 92),Z1488,Z1488⟩,⟨(R u109 Z2356 109),(R Z7378 u16 16),(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨(R u65 Z233 65),Z3652,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1027,(R (R (R Z5421 u32 32) u87 87) u96 96),Z1027,Z1027⟩,⟨(R u107 Z1819 107),(R Z6972 u92 92),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2617 113),Z7503,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z382,Z3868,Z382,Z382⟩,⟨(R Z1147 u118 118),Z5802,(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨(R Z2047 u111 111),Z7139,(R Z2047 u111 111),(R Z2047 u111 111)⟩,⟨Z2841,Z7657,Z2841,Z2841⟩⟩,⟨⟨Z565,(R (R Z4574 u32 32) u96 96),Z565,Z565⟩,⟨(R u26 Z1311 26),Z6502,(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨(R u43 Z2214 43),(R Z7283 u118 118),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u64 Z3065 64),(R Z7792 u118 118),(R u64 Z3065 64),(R u64 Z3065 64)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3489,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z928,(R (R (R Z5138 u32 32) u78 78) u96 96),Z928,Z928⟩,⟨(R Z1518 u125 125),(R Z6885 u16 16),(R Z1518 u125 125),(R Z1518 u125 125)⟩,⟨(R u49 Z2490 49),Z7411,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z273,Z3708,Z273,Z273⟩,⟨Z1063,(R (R (R Z5546 u32 32) u87 87) u96 96),Z1063,Z1063⟩,⟨Z1869,(R (R Z6997 u92 92) u118 118),Z1869,Z1869⟩,⟨Z2661,Z7534,Z2661,Z2661⟩⟩,⟨⟨Z398,(R Z4124 u78 78),Z398,Z398⟩,⟨Z1164,(R Z6062 u92 92),Z1164,Z1164⟩,⟨Z2063,(R Z7186 u16 16),Z2063,Z2063⟩,⟨(R u64 Z2858 64),(R Z7694 u92 92),(R u64 Z2858 64),(R u64 Z2858 64)⟩⟩,⟨⟨(R Z612 u92 92),(R Z4764 u78 78),(R Z612 u92 92),(R Z612 u92 92)⟩,⟨(R u26 Z1327 26),(R Z6694 u118 118),(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨(R (R u107 Z2241 107) u111 111),(R Z7307 u16 16),(R (R u107 Z2241 107) u111 111),(R (R u107 Z2241 107) u111 111)⟩,(R (R u126 (R (R Z3206 u118 118) u125 125) 126) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3325,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z693 u16 16),Z4871,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1403,(R Z6774 u16 16),Z1403,Z1403⟩,⟨(R u107 Z2277 107),(R (R Z7333 u16 16) u92 92),(R u107 Z2277 107),(R u107 Z2277 107)⟩⟩,⟨⟨Z173,Z3547,Z173,Z173⟩,⟨(R Z988 u87 87),(R (R Z5258 u32 32) u96 96),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨(R u49 (R u1 Z1694 1) 49),(R Z6921 u16 16),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u49 Z2523 49),(R Z7440 u118 118),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z328,Z3769,Z328,Z328⟩,⟨Z1102,(R (R Z5714 u32 32) u96 96),Z1102,Z1102⟩,⟨(R Z1939 u102 102),(R Z7053 u16 16),(R Z1939 u102 102),(R Z1939 u102 102)⟩,⟨(R u113 Z2719 113),Z7598,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z472,(R (R Z4332 u32 32) u96 96),Z472,Z472⟩,⟨(R Z1225 u32 32),(R Z6250 u16 16),(R Z1225 u32 32),(R Z1225 u32 32)⟩,⟨(R Z2098 u102 102),(R Z7228 u92 92),(R Z2098 u102 102),(R Z2098 u102 102)⟩,⟨(R u26 Z2961 26),(R (R Z7737 u92 92) u118 118),(R u26 Z2961 26),(R u26 Z2961 26)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3382,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z762,(R (R Z4992 u32 32) u96 96),Z762,Z762⟩,⟨Z1433,(R Z6808 u92 92),Z1433,Z1433⟩,⟨(R u109 Z2317 109),(R (R Z7357 u16 16) u92 92),(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨Z191,Z3591,Z191,Z191⟩,⟨Z1004,(R (R Z5375 u32 32) u96 96),Z1004,Z1004⟩,⟨(R Z1778 u102 102),Z6944,(R Z1778 u102 102),(R Z1778 u102 102)⟩,⟨Z2575,Z7458,Z2575,Z2575⟩⟩,⟨⟨Z360,Z3823,Z360,Z360⟩,⟨Z1124,(R (R Z5774 u32 32) u96 96),Z1124,Z1124⟩,⟨Z2021,Z7086,Z2021,Z2021⟩,⟨(R Z2808 u63 63),Z7641,(R Z2808 u63 63),(R Z2808 u63 63)⟩⟩,⟨⟨(R u43 Z531 43),(R (R (R Z4559 u32 32) u96 96) u102 102),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R u26 Z1258 26),(R Z6410 u92 92),(R u26 Z1258 26),(R u26 Z1258 26)⟩,⟨Z2179,(R Z7251 u92 92),Z2179,Z2179⟩,⟨(R u127 (R u107 Z3031 107) 127),Z7773,(R u127 (R u107 Z3031 107) 127),(R u127 (R u107 Z3031 107) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3452,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R Z5074 u78 78) u87 87),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1494,Z6848,Z1494,Z1494⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z7386 u16 16),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩⟩,⟨⟨Z247,Z3671,Z247,Z247⟩,⟨(R Z1036 u92 92),(R (R (R Z5465 u32 32) u96 96) u102 102),(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨Z1841,(R Z6978 u118 118),Z1841,Z1841⟩,⟨Z2645,Z7513,Z2645,Z2645⟩⟩,⟨⟨Z386,Z3890,Z386,Z386⟩,⟨Z1152,(R Z5828 u102 102),Z1152,Z1152⟩,⟨Z2051,Z7164,Z2051,Z2051⟩,⟨(R u64 Z2845 64),Z7670,(R u64 Z2845 64),(R u64 Z2845 64)⟩⟩,⟨⟨(R Z587 u16 16),(R Z4592 u102 102),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u26 Z1315 26),Z6526,(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨(R u43 Z2224 43),(R Z7293 u16 16),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z3080,Z7821,Z3080,Z3080⟩⟩⟩,⟨⟨⟨Z139,Z3498,Z139,Z139⟩,⟨(R Z933 u90 90),(R (R (R Z5151 u32 32) u78 78) u96 96),(R Z933 u90 90),(R Z933 u90 90)⟩,⟨Z1527,Z6892,Z1527,Z1527⟩,⟨(R u113 Z2506 113),Z7417,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R (R Z295 u78 78) u102 102),Z3715,(R (R Z295 u78 78) u102 102),(R (R Z295 u78 78) u102 102)⟩,⟨Z1068,(R (R Z5653 u32 32) u96 96),Z1068,Z1068⟩,⟨Z1876,Z7003,Z1876,Z1876⟩,⟨Z2667,Z7555,Z2667,Z2667⟩⟩,⟨⟨Z402,(R Z4166 u78 78),Z402,Z402⟩,⟨Z1168,(R Z6086 u118 118),Z1168,Z1168⟩,⟨Z2067,(R Z7192 u92 92),Z2067,Z2067⟩,⟨Z2876,Z7702,Z2876,Z2876⟩⟩,⟨⟨(R Z616 u92 92),(R Z4791 u102 102),(R Z616 u92 92),(R Z616 u92 92)⟩,⟨(R u26 Z1332 26),(R Z6721 u92 92),(R u26 Z1332 26),(R u26 Z1332 26)⟩,⟨(R u43 Z2245 43),(R Z7311 u16 16),(R u43 Z2245 43),(R u43 Z2245 43)⟩,(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3337,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z697 u16 16),(R Z4880 u102 102),(R Z697 u16 16),(R Z697 u16 16)⟩,⟨(R Z1409 u92 92),Z6781,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u45 Z2299 45),(R Z7338 u16 16),(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨Z177,Z3563,Z177,Z177⟩,⟨Z992,(R (R Z5270 u32 32) u96 96),Z992,Z992⟩,⟨Z1731,(R Z6926 u16 16),Z1731,Z1731⟩,⟨(R u49 Z2527 49),(R Z7445 u92 92),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z335,Z3794,Z335,Z335⟩,⟨Z1106,(R (R Z5756 u32 32) u96 96),Z1106,Z1106⟩,⟨Z1956,(R Z7057 u16 16),Z1956,Z1956⟩,⟨Z2746,Z7602,Z2746,Z2746⟩⟩,⟨⟨Z489,(R (R Z4392 u87 87) u102 102),Z489,Z489⟩,⟨Z1240,(R (R Z6278 u16 16) u118 118),Z1240,Z1240⟩,⟨(R u45 (R u43 Z2103 43) 45),Z7233,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u126 Z2978 126),(R Z7748 u92 92),(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3393,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z774 u111 111),(R (R Z5014 u32 32) u96 96),(R Z774 u111 111),(R Z774 u111 111)⟩,⟨Z1470,Z6820,Z1470,Z1470⟩,⟨(R (R (R u109 Z2328 109) u111 111) u125 125),(R Z7362 u16 16),(R (R (R u109 Z2328 109) u111 111) u125 125),(R (R (R u109 Z2328 109) u111 111) u125 125)⟩⟩,⟨⟨(R u1 Z200 1),Z3613,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1008,(R (R Z5379 u32 32) u96 96),Z1008,Z1008⟩,⟨(R Z1782 u102 102),Z6960,(R Z1782 u102 102),(R Z1782 u102 102)⟩,⟨(R u113 Z2602 113),Z7477,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z369,Z3855,Z369,Z369⟩,⟨Z1132,(R (R Z5780 u32 32) u96 96),Z1132,Z1132⟩,⟨Z2028,(R Z7118 u92 92),Z2028,Z2028⟩,⟨Z2816,(R (R Z7648 u92 92) u118 118),Z2816,Z2816⟩⟩,⟨⟨(R u107 Z547 107),(R (R Z4565 u32 32) u96 96),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R Z1301 u90 90),Z6430,(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨Z2201,(R Z7255 u92 92),Z2201,Z2201⟩,⟨(R u107 Z3041 107),Z7779,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3458,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R (R Z5092 u32 32) u78 78) u96 96),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1500,(R Z6852 u118 118),Z1500,Z1500⟩,⟨(R Z2457 u16 16),(R (R Z7393 u16 16) u118 118),(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨Z262,Z3680,Z262,Z262⟩,⟨(R Z1040 u92 92),(R (R Z5469 u32 32) u96 96),(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨Z1853,Z6987,Z1853,Z1853⟩,⟨Z2649,(R Z7524 u92 92),Z2649,Z2649⟩⟩,⟨⟨Z390,(R (R Z4011 u32 32) u96 96),Z390,Z390⟩,⟨Z1156,Z5994,Z1156,Z1156⟩,⟨Z2055,(R Z7176 u16 16),Z2055,Z2055⟩,⟨(R u64 Z2849 64),Z7679,(R u64 Z2849 64),(R u64 Z2849 64)⟩⟩,⟨⟨(R Z591 u16 16),(R Z4628 u102 102),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u26 Z1319 26),(R (R Z6554 u92 92) u118 118),(R u26 Z1319 26),(R u26 Z1319 26)⟩,⟨(R u107 Z2229 107),(R (R Z7297 u16 16) u92 92),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R (R Z3101 u92 92) u128 128),(R Z7838 u118 118),(R (R Z3101 u92 92) u128 128),(R (R Z3101 u92 92) u128 128)⟩⟩⟩,⟨⟨⟨Z156,Z3506,Z156,Z156⟩,⟨Z953,(R Z5158 u78 78),Z953,Z953⟩,⟨Z1572,Z6904,Z1572,Z1572⟩,⟨(R u113 Z2510 113),Z7423,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R (R Z299 u78 78) u102 102),Z3724,(R (R Z299 u78 78) u102 102),(R (R Z299 u78 78) u102 102)⟩,⟨(R Z1089 u87 87),(R (R (R Z5664 u32 32) u96 96) u102 102),(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨Z1882,Z7007,Z1882,Z1882⟩,⟨Z2673,(R Z7574 u118 118),Z2673,Z2673⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4214 u32 32) u96 96),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1201,Z6134,Z1201,Z1201⟩,⟨Z2080,Z7200,Z2080,Z2080⟩,⟨(R (R Z2890 u118 118) u128 128),Z7716,(R (R Z2890 u118 118) u128 128),(R (R Z2890 u118 118) u128 128)⟩⟩,⟨⟨(R u45 Z625 45),(R (R Z4803 u32 32) u96 96),(R u45 Z625 45),(R u45 Z625 45)⟩,⟨Z1365,Z6739,Z1365,Z1365⟩,⟨(R u43 Z2249 43),(R (R Z7316 u16 16) u118 118),(R u43 Z2249 43),(R u43 Z2249 43)⟩,(R (R u127 (R Z3262 u111 111) 127) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3353,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z748 u16 16),(R (R (R Z4911 u32 32) u78 78) u96 96),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u26 Z1416 26),Z6787,(R u26 Z1416 26),(R u26 Z1416 26)⟩,⟨(R u45 Z2306 45),(R Z7344 u16 16),(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨Z181,Z3570,Z181,Z181⟩,⟨Z996,(R (R Z5274 u32 32) u96 96),Z996,Z996⟩,⟨Z1748,Z6933,Z1748,Z1748⟩,⟨(R u49 Z2532 49),(R (R Z7449 u92 92) u118 118),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R Z349 u87 87),Z3810,(R Z349 u87 87),(R Z349 u87 87)⟩,⟨Z1110,(R (R (R Z5762 u32 32) u96 96) u102 102),Z1110,Z1110⟩,⟨Z1965,(R Z7062 u16 16),Z1965,Z1965⟩,⟨Z2757,(R Z7623 u118 118),Z2757,Z2757⟩⟩,⟨⟨(R (R Z508 u78 78) u90 90),(R (R Z4516 u32 32) u96 96),(R (R Z508 u78 78) u90 90),(R (R Z508 u78 78) u90 90)⟩,⟨(R (R Z1249 u87 87) u96 96),(R Z6310 u92 92),(R (R Z1249 u87 87) u96 96),(R (R Z1249 u87 87) u96 96)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z7238 u92 92),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R Z2996 u90 90),(R (R Z7759 u92 92) u118 118),(R Z2996 u90 90),(R Z2996 u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3401,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z810,(R (R Z5018 u32 32) u96 96),Z810,Z810⟩,⟨Z1475,Z6833,Z1475,Z1475⟩,⟨(R u45 Z2333 45),(R (R Z7366 u16 16) u118 118),(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨(R u65 Z226 65),Z3635,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1019,Z5399,Z1019,Z1019⟩,⟨(R u43 Z1793 43),Z6965,(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨(R u113 Z2612 113),(R Z7491 u92 92),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R Z378 u16 16),Z3861,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R Z1143 u118 118),(R Z5792 u102 102),(R Z1143 u118 118),(R Z1143 u118 118)⟩,⟨Z2041,(R Z7131 u92 92),Z2041,Z2041⟩,⟨(R u127 Z2827 127),Z7653,(R u127 Z2827 127),(R u127 Z2827 127)⟩⟩,⟨⟨(R u107 Z556 107),(R (R Z4569 u32 32) u96 96),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1306,Z6458,Z1306,Z1306⟩,⟨Z2206,Z7263,Z2206,Z2206⟩,⟨Z3052,(R Z7787 u118 118),Z3052,Z3052⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3464,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u26 Z894 26),(R (R Z5111 u78 78) u87 87),(R u26 Z894 26),(R u26 Z894 26)⟩,⟨(R Z1514 u125 125),Z6869,(R Z1514 u125 125),(R Z1514 u125 125)⟩,⟨(R Z2483 u111 111),Z7402,(R Z2483 u111 111),(R Z2483 u111 111)⟩⟩,⟨⟨Z269,Z3686,Z269,Z269⟩,⟨Z1045,(R (R (R Z5542 u32 32) u87 87) u96 96),Z1045,Z1045⟩,⟨Z1862,(R Z6993 u92 92),Z1862,Z1862⟩,⟨Z2653,(R Z7529 u92 92),Z2653,Z2653⟩⟩,⟨⟨Z394,(R (R Z4081 u32 32) u96 96),Z394,Z394⟩,⟨Z1160,Z6042,Z1160,Z1160⟩,⟨Z2059,(R Z7181 u16 16),Z2059,Z2059⟩,⟨(R u64 Z2854 64),(R Z7689 u92 92),(R u64 Z2854 64),(R u64 Z2854 64)⟩⟩,⟨⟨Z602,(R Z4752 u78 78),Z602,Z602⟩,⟨(R u26 Z1323 26),Z6630,(R u26 Z1323 26),(R u26 Z1323 26)⟩,⟨(R u107 Z2234 107),(R Z7302 u16 16),(R u107 Z2234 107),(R u107 Z2234 107)⟩,(R u45 Z3124 45)⟩⟩,⟨⟨⟨Z161,Z3524,Z161,Z161⟩,⟨Z959,(R (R Z5169 u78 78) u102 102),Z959,Z959⟩,⟨Z1589,Z6908,Z1589,Z1589⟩,⟨(R u113 Z2515 113),(R Z7430 u118 118),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z308,Z3758,Z308,Z308⟩,⟨(R Z1094 u87 87),(R (R Z5668 u32 32) u96 96),(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z1887,(R Z7023 u118 118),Z1887,Z1887⟩,⟨Z2677,Z7586,Z2677,Z2677⟩⟩,⟨⟨(R u65 Z440 65),Z4232,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1211,Z6182,Z1211,Z1211⟩,⟨Z2084,Z7206,Z2084,Z2084⟩,⟨(R u49 Z2904 49),Z7725,(R u49 Z2904 49),(R u49 Z2904 49)⟩⟩,⟨⟨(R u109 Z657 109),(R (R Z4849 u32 32) u96 96),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1382,(R Z6764 u16 16),Z1382,Z1382⟩,⟨(R u107 Z2269 107),(R (R Z7322 u16 16) u92 92),(R u107 Z2269 107),(R u107 Z2269 107)⟩,(R u64 (R (R (R Z3287 u32 32) u62 62) u63 63) 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3319,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z665 u78 78),(R (R Z4863 u32 32) u96 96),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1398,(R Z6770 u16 16),Z1398,Z1398⟩,⟨(R u107 Z2274 107),(R (R Z7328 u16 16) u118 118),(R u107 Z2274 107),(R u107 Z2274 107)⟩⟩,⟨⟨Z166,Z3542,Z166,Z166⟩,⟨(R Z984 u87 87),(R (R Z5212 u32 32) u96 96),(R Z984 u87 87),(R Z984 u87 87)⟩,⟨(R u127 Z1617 127),(R Z6918 u16 16),(R u127 Z1617 127),(R u127 Z1617 127)⟩,⟨(R u113 Z2520 113),Z7437,(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨Z322,Z3763,Z322,Z322⟩,⟨Z1099,(R (R Z5711 u32 32) u96 96),Z1099,Z1099⟩,⟨(R u109 Z1930 109),(R Z7037 u16 16),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u49 Z2682 49),(R (R Z7593 u92 92) u118 118),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z463,(R (R Z4329 u32 32) u96 96),Z463,Z463⟩,⟨(R Z1222 u32 32),(R Z6218 u118 118),(R Z1222 u32 32),(R Z1222 u32 32)⟩,⟨Z2095,(R Z7223 u118 118),Z2095,Z2095⟩,⟨Z2946,(R Z7734 u92 92),Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3375,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z755,Z4946,Z755,Z755⟩,⟨(R u26 Z1427 26),Z6797,(R u26 Z1427 26),(R u26 Z1427 26)⟩,⟨(R u45 Z2312 45),(R (R Z7353 u16 16) u92 92),(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨Z188,Z3579,Z188,Z188⟩,⟨Z1001,(R (R Z5363 u32 32) u96 96),Z1001,Z1001⟩,⟨Z1771,Z6940,Z1771,Z1771⟩,⟨(R u113 Z2557 113),Z7455,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z356,Z3817,Z356,Z356⟩,⟨Z1115,(R (R Z5769 u32 32) u96 96),Z1115,Z1115⟩,⟨Z2017,(R Z7078 u118 118),Z2017,Z2017⟩,⟨Z2790,Z7638,Z2790,Z2790⟩⟩,⟨⟨(R u43 Z519 43),(R (R Z4556 u32 32) u96 96),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1254,(R Z6362 u92 92),Z1254,Z1254⟩,⟨Z2176,(R Z7248 u92 92),Z2176,Z2176⟩,⟨(R u43 Z3019 43),Z7770,(R u43 Z3019 43),(R u43 Z3019 43)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3437,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z827 u78 78) u96 96),Z5044,(R (R Z827 u78 78) u96 96),(R (R Z827 u78 78) u96 96)⟩,⟨Z1489,(R Z6843 u92 92),Z1489,Z1489⟩,⟨(R u126 (R u109 Z2358 109) 126),(R (R Z7379 u16 16) u118 118),(R u126 (R u109 Z2358 109) 126),(R u126 (R u109 Z2358 109) 126)⟩⟩,⟨⟨(R u65 Z237 65),Z3653,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1028,(R (R Z5444 u32 32) u96 96),Z1028,Z1028⟩,⟨Z1833,Z6973,Z1833,Z1833⟩,⟨Z2628,Z7507,Z2628,Z2628⟩⟩,⟨⟨Z383,Z3875,Z383,Z383⟩,⟨Z1149,Z5807,Z1149,Z1149⟩,⟨(R Z2048 u111 111),Z7140,(R Z2048 u111 111),(R Z2048 u111 111)⟩,⟨(R u64 Z2842 64),Z7658,(R u64 Z2842 64),(R u64 Z2842 64)⟩⟩,⟨⟨Z573,(R (R Z4576 u32 32) u96 96),Z573,Z573⟩,⟨(R u26 Z1312 26),Z6506,(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨(R u43 Z2217 43),Z7284,(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨Z3067,Z7818,Z3067,Z3067⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3491,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z930 u90 90),(R (R (R Z5148 u32 32) u78 78) u96 96),(R Z930 u90 90),(R Z930 u90 90)⟩,⟨Z1519,Z6886,Z1519,Z1519⟩,⟨(R u49 Z2491 49),Z7412,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z276,Z3710,Z276,Z276⟩,⟨Z1064,(R (R (R Z5547 u32 32) u87 87) u96 96),Z1064,Z1064⟩,⟨Z1870,(R Z6999 u92 92),Z1870,Z1870⟩,⟨Z2663,(R Z7535 u118 118),Z2663,Z2663⟩⟩,⟨⟨Z399,(R (R (R Z4150 u32 32) u78 78) u96 96),Z399,Z399⟩,⟨Z1165,Z6066,Z1165,Z1165⟩,⟨Z2064,Z7189,Z2064,Z2064⟩,⟨(R u64 Z2860 64),(R Z7695 u92 92),(R u64 Z2860 64),(R u64 Z2860 64)⟩⟩,⟨⟨Z613,(R Z4765 u78 78),Z613,Z613⟩,⟨(R u26 Z1328 26),Z6713,(R u26 Z1328 26),(R u26 Z1328 26)⟩,⟨Z2242,(R Z7308 u16 16),Z2242,Z2242⟩,(R (R u126 (R Z3207 u125 125) 126) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3326,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z694 u16 16),(R Z4876 u102 102),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1404,(R (R Z6775 u16 16) u118 118),Z1404,Z1404⟩,⟨(R u107 Z2278 107),(R Z7334 u16 16),(R u107 Z2278 107),(R u107 Z2278 107)⟩⟩,⟨⟨Z174,Z3548,Z174,Z174⟩,⟨Z989,Z5265,Z989,Z989⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z6922 u16 16) u92 92),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2524 49),Z7441,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z330,Z3771,Z330,Z330⟩,⟨Z1103,(R (R (R Z5753 u32 32) u96 96) u102 102),Z1103,Z1103⟩,⟨Z1949,(R Z7054 u16 16),Z1949,Z1949⟩,⟨(R u113 Z2720 113),Z7599,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u26 Z475 26),(R (R (R Z4382 u32 32) u87 87) u96 96),(R u26 Z475 26),(R u26 Z475 26)⟩,⟨(R Z1226 u32 32),(R (R Z6253 u16 16) u92 92),(R Z1226 u32 32),(R Z1226 u32 32)⟩,⟨(R Z2099 u102 102),Z7229,(R Z2099 u102 102),(R Z2099 u102 102)⟩,⟨(R u26 Z2962 26),(R Z7738 u92 92),(R u26 Z2962 26),(R u26 Z2962 26)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3385,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z764,(R (R Z5002 u32 32) u96 96),Z764,Z764⟩,⟨(R Z1438 u32 32),Z6809,(R Z1438 u32 32),(R Z1438 u32 32)⟩,⟨(R u109 Z2322 109),(R (R (R Z7358 u16 16) u92 92) u118 118),(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z192,Z3593,Z192,Z192⟩,⟨Z1005,(R (R Z5376 u32 32) u96 96),Z1005,Z1005⟩,⟨(R Z1779 u102 102),(R Z6949 u92 92),(R Z1779 u102 102),(R Z1779 u102 102)⟩,⟨(R u49 Z2576 49),Z7459,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z363,Z3825,Z363,Z363⟩,⟨Z1126,(R (R Z5775 u32 32) u96 96),Z1126,Z1126⟩,⟨Z2022,(R Z7097 u92 92),Z2022,Z2022⟩,⟨(R Z2809 u63 63),(R Z7643 u92 92),(R Z2809 u63 63),(R Z2809 u63 63)⟩⟩,⟨⟨(R u43 Z532 43),(R (R (R Z4560 u32 32) u96 96) u102 102),(R u43 Z532 43),(R u43 Z532 43)⟩,⟨Z1270,Z6414,Z1270,Z1270⟩,⟨Z2193,(R Z7252 u92 92),Z2193,Z2193⟩,⟨(R u107 Z3033 107),Z7776,(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3454,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u49 (R u1 Z849 1) 49),(R (R (R Z5078 u32 32) u78 78) u96 96),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1495,Z6849,Z1495,Z1495⟩,⟨(R u45 (R u43 Z2395 43) 45),(R (R Z7388 u16 16) u118 118),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨Z251,Z3672,Z251,Z251⟩,⟨(R Z1037 u92 92),(R (R Z5466 u32 32) u96 96),(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨Z1847,Z6980,Z1847,Z1847⟩,⟨Z2646,Z7517,Z2646,Z2646⟩⟩,⟨⟨Z387,Z3988,Z387,Z387⟩,⟨Z1153,Z5843,Z1153,Z1153⟩,⟨Z2052,(R Z7173 u16 16),Z2052,Z2052⟩,⟨Z2846,Z7671,Z2846,Z2846⟩⟩,⟨⟨(R Z588 u16 16),Z4596,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u26 Z1316 26),(R Z6538 u92 92),(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨(R u43 Z2225 43),(R Z7294 u16 16),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z3092,(R Z7823 u118 118),Z3092,Z3092⟩⟩⟩,⟨⟨⟨Z141,Z3500,Z141,Z141⟩,⟨(R Z934 u90 90),(R (R (R Z5152 u32 32) u78 78) u96 96),(R Z934 u90 90),(R Z934 u90 90)⟩,⟨(R u26 Z1536 26),(R Z6897 u118 118),(R u26 Z1536 26),(R u26 Z1536 26)⟩,⟨(R u113 Z2507 113),Z7418,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R Z296 u102 102),Z3716,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1076,Z5658,Z1076,Z1076⟩,⟨Z1877,Z7004,Z1877,Z1877⟩,⟨Z2669,Z7567,Z2669,Z2669⟩⟩,⟨⟨Z404,(R Z4168 u78 78),Z404,Z404⟩,⟨Z1169,Z6094,Z1169,Z1169⟩,⟨Z2068,Z7193,Z2068,Z2068⟩,⟨Z2885,Z7703,Z2885,Z2885⟩⟩,⟨⟨(R Z617 u92 92),Z4792,(R Z617 u92 92),(R Z617 u92 92)⟩,⟨(R u26 Z1333 26),Z6722,(R u26 Z1333 26),(R u26 Z1333 26)⟩,⟨(R u43 Z2246 43),(R Z7313 u16 16),(R u43 Z2246 43),(R u43 Z2246 43)⟩,(R (R u127 (R (R Z3258 u111 111) u125 125) 127) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3339,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z724,Z4884,Z724,Z724⟩,⟨(R Z1410 u92 92),Z6782,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u45 Z2300 45),(R (R Z7339 u16 16) u118 118),(R u45 Z2300 45),(R u45 Z2300 45)⟩⟩,⟨⟨Z178,Z3564,Z178,Z178⟩,⟨Z993,(R (R Z5271 u32 32) u96 96),Z993,Z993⟩,⟨Z1742,(R Z6927 u16 16),Z1742,Z1742⟩,⟨(R u49 Z2528 49),(R Z7446 u92 92),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z344,Z3795,Z344,Z344⟩,⟨Z1107,(R (R Z5757 u32 32) u96 96),Z1107,Z1107⟩,⟨Z1959,(R (R Z7058 u16 16) u92 92),Z1959,Z1959⟩,⟨Z2750,(R Z7608 u118 118),Z2750,Z2750⟩⟩,⟨⟨Z500,(R (R Z4474 u32 32) u96 96),Z500,Z500⟩,⟨Z1243,(R Z6286 u16 16),Z1243,Z1243⟩,⟨(R u45 (R u43 Z2114 43) 45),(R Z7234 u118 118),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨(R u126 Z2983 126),(R (R Z7750 u92 92) u118 118),(R u126 Z2983 126),(R u126 Z2983 126)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3394,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z775 u111 111),(R (R Z5015 u32 32) u96 96),(R Z775 u111 111),(R Z775 u111 111)⟩,⟨Z1471,Z6823,Z1471,Z1471⟩,⟨Z2329,(R Z7363 u16 16),Z2329,Z2329⟩⟩,⟨⟨(R u1 Z206 1),Z3620,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1009,(R Z5382 u102 102),Z1009,Z1009⟩,⟨Z1784,(R Z6961 u92 92),Z1784,Z1784⟩,⟨(R u113 Z2603 113),(R Z7479 u118 118),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z372,Z3858,Z372,Z372⟩,⟨Z1133,(R (R Z5783 u32 32) u96 96),Z1133,Z1133⟩,⟨Z2029,Z7119,Z2029,Z2029⟩,⟨(R u127 Z2818 127),(R Z7649 u92 92),(R u127 Z2818 127),(R u127 Z2818 127)⟩⟩,⟨⟨(R u107 Z548 107),(R (R Z4566 u32 32) u96 96),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R Z1302 u90 90),(R Z6434 u118 118),(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨Z2202,Z7258,Z2202,Z2202⟩,⟨(R u127 (R u107 Z3042 107) 127),Z7782,(R u127 (R u107 Z3042 107) 127),(R u127 (R u107 Z3042 107) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3460,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R (R (R Z5105 u32 32) u78 78) u87 87) u96 96),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1503,Z6853,Z1503,Z1503⟩,⟨Z2476,Z7399,Z2476,Z2476⟩⟩,⟨⟨Z263,Z3682,Z263,Z263⟩,⟨(R Z1041 u92 92),(R (R Z5470 u32 32) u96 96),(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨Z1856,(R Z6988 u118 118),Z1856,Z1856⟩,⟨Z2650,(R Z7525 u92 92),Z2650,Z2650⟩⟩,⟨⟨Z391,(R (R Z4012 u32 32) u96 96),Z391,Z391⟩,⟨Z1157,Z6006,Z1157,Z1157⟩,⟨Z2056,(R Z7177 u16 16),Z2056,Z2056⟩,⟨(R u64 Z2851 64),(R Z7682 u118 118),(R u64 Z2851 64),(R u64 Z2851 64)⟩⟩,⟨⟨Z592,(R Z4636 u102 102),Z592,Z592⟩,⟨(R u26 Z1320 26),(R Z6562 u92 92),(R u26 Z1320 26),(R u26 Z1320 26)⟩,⟨(R u107 Z2230 107),(R Z7298 u16 16),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R Z3102 u92 92),(R Z7843 u118 118),(R Z3102 u92 92),(R Z3102 u92 92)⟩⟩⟩,⟨⟨⟨Z158,Z3517,Z158,Z158⟩,⟨Z954,(R Z5161 u78 78),Z954,Z954⟩,⟨Z1583,Z6905,Z1583,Z1583⟩,⟨(R u113 Z2511 113),(R Z7424 u92 92),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z300,Z3733,Z300,Z300⟩,⟨(R Z1090 u87 87),(R (R Z5665 u32 32) u96 96),(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨Z1884,(R Z7012 u118 118),Z1884,Z1884⟩,⟨Z2674,Z7576,Z2674,Z2674⟩⟩,⟨⟨Z429,(R (R Z4216 u32 32) u96 96),Z429,Z429⟩,⟨Z1204,Z6149,Z1204,Z1204⟩,⟨Z2081,Z7203,Z2081,Z2081⟩,⟨(R Z2891 u128 128),Z7721,(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨(R u45 Z628 45),(R (R (R Z4816 u32 32) u87 87) u96 96),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1367,Z6742,Z1367,Z1367⟩,⟨(R u43 Z2250 43),(R Z7318 u16 16),(R u43 Z2250 43),(R u43 Z2250 43)⟩,(R u127 (R (R Z3263 u111 111) u125 125) 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3357,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z749 u16 16),(R Z4917 u78 78),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u26 Z1417 26),Z6788,(R u26 Z1417 26),(R u26 Z1417 26)⟩,⟨(R u45 Z2308 45),(R Z7347 u16 16),(R u45 Z2308 45),(R u45 Z2308 45)⟩⟩,⟨⟨Z184,Z3572,Z184,Z184⟩,⟨Z997,(R (R Z5317 u32 32) u96 96),Z997,Z997⟩,⟨Z1749,Z6934,Z1749,Z1749⟩,⟨(R u113 Z2550 113),(R Z7450 u92 92),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R Z350 u87 87),Z3811,(R Z350 u87 87),(R Z350 u87 87)⟩,⟨Z1111,(R (R (R Z5763 u32 32) u96 96) u102 102),Z1111,Z1111⟩,⟨Z1967,(R Z7063 u16 16),Z1967,Z1967⟩,⟨(R Z2758 u62 62),Z7624,(R Z2758 u62 62),(R Z2758 u62 62)⟩⟩,⟨⟨(R Z509 u90 90),Z4520,(R Z509 u90 90),(R Z509 u90 90)⟩,⟨(R Z1250 u87 87),Z6318,(R Z1250 u87 87),(R Z1250 u87 87)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z7239,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2999,(R Z7760 u92 92),Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3432,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z812,Z5023,Z812,Z812⟩,⟨Z1477,Z6834,Z1477,Z1477⟩,⟨(R u45 Z2334 45),(R Z7367 u16 16),(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨(R u65 Z227 65),Z3639,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1021,Z5404,Z1021,Z1021⟩,⟨Z1807,(R Z6967 u118 118),Z1807,Z1807⟩,⟨(R u113 Z2613 113),Z7492,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R Z379 u16 16),Z3863,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R Z1144 u118 118),(R Z5793 u102 102),(R Z1144 u118 118),(R Z1144 u118 118)⟩,⟨(R Z2043 u111 111),(R Z7135 u92 92),(R Z2043 u111 111),(R Z2043 u111 111)⟩,⟨(R u127 Z2830 127),Z7654,(R u127 Z2830 127),(R u127 Z2830 127)⟩⟩,⟨⟨(R u107 Z557 107),(R (R Z4570 u32 32) u96 96),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R u26 Z1308 26),Z6486,(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨(R u43 Z2211 43),Z7272,(R u43 Z2211 43),(R u43 Z2211 43)⟩,⟨Z3056,Z7788,Z3056,Z3056⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3465,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z906,(R (R (R Z5128 u32 32) u78 78) u96 96),Z906,Z906⟩,⟨(R Z1515 u125 125),(R Z6870 u118 118),(R Z1515 u125 125),(R Z1515 u125 125)⟩,⟨(R (R Z2484 u111 111) u128 128),Z7405,(R (R Z2484 u111 111) u128 128),(R (R Z2484 u111 111) u128 128)⟩⟩,⟨⟨Z270,Z3688,Z270,Z270⟩,⟨Z1046,(R (R (R (R Z5543 u32 32) u87 87) u96 96) u102 102),Z1046,Z1046⟩,⟨Z1863,(R Z6994 u92 92),Z1863,Z1863⟩,⟨Z2654,Z7531,Z2654,Z2654⟩⟩,⟨⟨Z395,(R (R Z4082 u32 32) u96 96),Z395,Z395⟩,⟨Z1161,Z6050,Z1161,Z1161⟩,⟨Z2060,(R Z7182 u16 16),Z2060,Z2060⟩,⟨(R u64 Z2855 64),(R Z7691 u92 92),(R u64 Z2855 64),(R u64 Z2855 64)⟩⟩,⟨⟨Z604,(R (R Z4754 u78 78) u87 87),Z604,Z604⟩,⟨(R u26 Z1324 26),(R Z6638 u118 118),(R u26 Z1324 26),(R u26 Z1324 26)⟩,⟨(R u107 Z2238 107),(R (R Z7303 u16 16) u118 118),(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R u45 Z3125 45)⟩⟩,⟨⟨⟨Z162,Z3525,Z162,Z162⟩,⟨Z960,(R Z5178 u78 78),Z960,Z960⟩,⟨(R (R Z1595 u32 32) u63 63),Z6911,(R (R Z1595 u32 32) u63 63),(R (R Z1595 u32 32) u63 63)⟩,⟨(R u113 Z2516 113),Z7432,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z309,Z3759,Z309,Z309⟩,⟨Z1095,(R (R Z5669 u32 32) u96 96),Z1095,Z1095⟩,⟨Z1888,Z7025,Z1888,Z1888⟩,⟨Z2678,(R Z7588 u92 92),Z2678,Z2678⟩⟩,⟨⟨(R u65 Z446 65),Z4240,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1213,Z6186,Z1213,Z1213⟩,⟨Z2085,Z7215,Z2085,Z2085⟩,⟨(R u113 Z2921 113),(R Z7727 u118 118),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u109 Z659 109),(R (R Z4859 u32 32) u96 96),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1383,(R Z6765 u16 16),Z1383,Z1383⟩,⟨(R u107 Z2270 107),(R Z7323 u16 16),(R u107 Z2270 107),(R u107 Z2270 107)⟩,(R u64 (R (R (R Z3288 u32 32) u62 62) u63 63) 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3320,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z688,(R (R Z4864 u32 32) u96 96),Z688,Z688⟩,⟨Z1400,(R Z6772 u16 16),Z1400,Z1400⟩,⟨(R u107 Z2275 107),(R Z7330 u16 16),(R u107 Z2275 107),(R u107 Z2275 107)⟩⟩,⟨⟨Z167,Z3545,Z167,Z167⟩,⟨(R Z985 u87 87),(R (R (R Z5225 u32 32) u87 87) u96 96),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨(R (R Z1619 u87 87) u96 96),(R Z6919 u16 16),(R (R Z1619 u87 87) u96 96),(R (R Z1619 u87 87) u96 96)⟩,⟨(R u113 Z2521 113),Z7438,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z323,Z3764,Z323,Z323⟩,⟨Z1100,(R (R Z5712 u32 32) u96 96),Z1100,Z1100⟩,⟨(R u109 Z1931 109),Z7042,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u49 Z2688 49),(R Z7595 u92 92),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u26 Z469 26),(R (R Z4330 u32 32) u96 96),(R u26 Z469 26),(R u26 Z469 26)⟩,⟨(R Z1223 u32 32),(R Z6234 u16 16),(R Z1223 u32 32),(R Z1223 u32 32)⟩,⟨(R Z2096 u102 102),Z7225,(R Z2096 u102 102),(R Z2096 u102 102)⟩,⟨(R u26 Z2950 26),(R Z7735 u92 92),(R u26 Z2950 26),(R u26 Z2950 26)⟩⟩⟩,⟨⟨⟨Z35,Z3378,Z35,Z35⟩,⟨Z756,(R (R Z4956 u32 32) u96 96),Z756,Z756⟩,⟨(R u26 Z1428 26),Z6800,(R u26 Z1428 26),(R u26 Z1428 26)⟩,⟨(R u109 Z2314 109),(R (R Z7355 u16 16) u92 92),(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨Z189,Z3582,Z189,Z189⟩,⟨Z1002,(R (R Z5373 u32 32) u96 96),Z1002,Z1002⟩,⟨Z1772,Z6941,Z1772,Z1772⟩,⟨(R u113 Z2558 113),Z7456,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z357,Z3818,Z357,Z357⟩,⟨Z1122,(R (R Z5770 u32 32) u96 96),Z1122,Z1122⟩,⟨Z2018,Z7083,Z2018,Z2018⟩,⟨Z2793,(R Z7639 u118 118),Z2793,Z2793⟩⟩,⟨⟨(R u43 Z522 43),(R (R (R Z4557 u32 32) u96 96) u102 102),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R u26 Z1255 26),Z6402,(R u26 Z1255 26),(R u26 Z1255 26)⟩,⟨Z2177,(R Z7249 u92 92),Z2177,Z2177⟩,⟨(R Z3021 u63 63),Z7771,(R Z3021 u63 63),(R Z3021 u63 63)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3439,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z829 u78 78) u96 96),Z5048,(R (R Z829 u78 78) u96 96),(R (R Z829 u78 78) u96 96)⟩,⟨Z1490,(R (R Z6844 u92 92) u118 118),Z1490,Z1490⟩,⟨(R u126 (R u109 Z2361 109) 126),(R Z7381 u16 16),(R u126 (R u109 Z2361 109) 126),(R u126 (R u109 Z2361 109) 126)⟩⟩,⟨⟨(R u65 Z239 65),Z3654,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1031,(R (R Z5454 u32 32) u96 96),Z1031,Z1031⟩,⟨Z1837,Z6975,Z1837,Z1837⟩,⟨Z2640,Z7510,Z2640,Z2640⟩⟩,⟨⟨Z384,Z3881,Z384,Z384⟩,⟨Z1150,(R Z5818 u102 102),Z1150,Z1150⟩,⟨Z2049,(R Z7141 u118 118),Z2049,Z2049⟩,⟨Z2843,Z7668,Z2843,Z2843⟩⟩,⟨⟨Z579,(R (R Z4578 u32 32) u96 96),Z579,Z579⟩,⟨(R u26 Z1313 26),Z6510,(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨(R u43 Z2222 43),(R Z7287 u118 118),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u64 Z3070 64),(R Z7819 u118 118),(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3495,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z931 u90 90),(R (R (R (R Z5149 u32 32) u78 78) u96 96) u102 102),(R Z931 u90 90),(R Z931 u90 90)⟩,⟨(R u26 Z1524 26),Z6888,(R u26 Z1524 26),(R u26 Z1524 26)⟩,⟨(R u49 Z2495 49),(R Z7413 u92 92),(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z285,Z3712,Z285,Z285⟩,⟨Z1065,(R (R (R Z5548 u32 32) u87 87) u96 96),Z1065,Z1065⟩,⟨Z1873,Z7001,Z1873,Z1873⟩,⟨Z2665,Z7536,Z2665,Z2665⟩⟩,⟨⟨Z400,(R (R (R Z4152 u32 32) u78 78) u96 96),Z400,Z400⟩,⟨Z1166,Z6074,Z1166,Z1166⟩,⟨Z2065,Z7190,Z2065,Z2065⟩,⟨Z2872,Z7700,Z2872,Z2872⟩⟩,⟨⟨(R Z614 u92 92),(R (R Z4774 u32 32) u96 96),(R Z614 u92 92),(R Z614 u92 92)⟩,⟨(R u26 Z1329 26),(R Z6715 u16 16),(R u26 Z1329 26),(R u26 Z1329 26)⟩,⟨(R u43 Z2243 43),(R Z7309 u16 16),(R u43 Z2243 43),(R u43 Z2243 43)⟩,(R (R u126 (R (R Z3208 u118 118) u125 125) 126) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3327,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z695 u16 16),(R Z4878 u102 102),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R Z1407 u92 92),(R Z6777 u16 16),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨Z2294,(R Z7336 u16 16),Z2294,Z2294⟩⟩,⟨⟨Z175,Z3550,Z175,Z175⟩,⟨Z990,(R (R Z5268 u32 32) u96 96),Z990,Z990⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z6923 u16 16),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2525 49),Z7442,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z331,Z3773,Z331,Z331⟩,⟨Z1104,(R (R Z5754 u32 32) u96 96),Z1104,Z1104⟩,⟨Z1950,(R Z7055 u16 16),Z1950,Z1950⟩,⟨(R u113 Z2726 113),Z7600,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u26 Z476 26),(R (R (R Z4384 u32 32) u87 87) u96 96),(R u26 Z476 26),(R u26 Z476 26)⟩,⟨(R Z1227 u32 32),(R (R Z6254 u16 16) u92 92),(R Z1227 u32 32),(R Z1227 u32 32)⟩,⟨Z2100,Z7231,Z2100,Z2100⟩,⟨(R u26 Z2966 26),(R Z7739 u92 92),(R u26 Z2966 26),(R u26 Z2966 26)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3388,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z772 u111 111),(R (R Z5012 u32 32) u96 96),(R Z772 u111 111),(R Z772 u111 111)⟩,⟨Z1466,Z6812,Z1466,Z1466⟩,⟨(R u109 Z2324 109),(R (R Z7359 u16 16) u92 92),(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z193,Z3595,Z193,Z193⟩,⟨Z1006,(R (R Z5377 u32 32) u96 96),Z1006,Z1006⟩,⟨(R Z1780 u102 102),Z6950,(R Z1780 u102 102),(R Z1780 u102 102)⟩,⟨(R u49 Z2579 49),Z7474,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z365,Z3830,Z365,Z365⟩,⟨Z1127,(R (R Z5776 u32 32) u96 96),Z1127,Z1127⟩,⟨Z2025,Z7098,Z2025,Z2025⟩,⟨Z2810,(R Z7646 u92 92),Z2810,Z2810⟩⟩,⟨⟨(R u107 Z542 107),(R (R Z4562 u32 32) u96 96),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1292,Z6422,Z1292,Z1292⟩,⟨Z2197,(R (R Z7253 u92 92) u118 118),Z2197,Z2197⟩,⟨(R u107 Z3035 107),Z7777,(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩⟩,⟨⟨⟨Z87,Z3455,Z87,Z87⟩,⟨(R u49 (R u1 Z850 1) 49),(R (R Z5080 u78 78) u102 102),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1497,Z6850,Z1497,Z1497⟩,⟨Z2435,(R Z7389 u16 16),Z2435,Z2435⟩⟩,⟨⟨Z256,Z3674,Z256,Z256⟩,⟨Z1038,(R (R Z5467 u32 32) u96 96),Z1038,Z1038⟩,⟨Z1849,(R Z6982 u92 92),Z1849,Z1849⟩,⟨Z2647,Z7520,Z2647,Z2647⟩⟩,⟨⟨Z388,(R (R Z4009 u32 32) u96 96),Z388,Z388⟩,⟨Z1154,Z5854,Z1154,Z1154⟩,⟨Z2053,(R Z7174 u16 16),Z2053,Z2053⟩,⟨Z2847,Z7676,Z2847,Z2847⟩⟩,⟨⟨Z589,Z4600,Z589,Z589⟩,⟨(R u26 Z1317 26),(R Z6546 u92 92),(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨(R u107 Z2226 107),(R Z7295 u16 16),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R Z3099 u128 128),(R Z7827 u118 118),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩⟩,⟨⟨⟨Z148,Z3501,Z148,Z148⟩,⟨Z936,(R (R (R Z5153 u32 32) u78 78) u96 96),Z936,Z936⟩,⟨(R u126 Z1554 126),(R Z6901 u16 16),(R u126 Z1554 126),(R u126 Z1554 126)⟩,⟨(R u113 Z2508 113),(R Z7419 u118 118),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R (R Z297 u78 78) u102 102),Z3719,(R (R Z297 u78 78) u102 102),(R (R Z297 u78 78) u102 102)⟩,⟨Z1077,Z5659,Z1077,Z1077⟩,⟨Z1879,(R Z7005 u118 118),Z1879,Z1879⟩,⟨Z2671,(R Z7568 u92 92),Z2671,Z2671⟩⟩,⟨⟨Z405,(R Z4176 u78 78),Z405,Z405⟩,⟨Z1172,Z6118,Z1172,Z1172⟩,⟨Z2069,Z7196,Z2069,Z2069⟩,⟨(R (R Z2887 u118 118) u128 128),Z7710,(R (R Z2887 u118 118) u128 128),(R (R Z2887 u118 118) u128 128)⟩⟩,⟨⟨Z618,Z4794,Z618,Z618⟩,⟨Z1360,Z6725,Z1360,Z1360⟩,⟨(R u43 Z2247 43),(R Z7314 u16 16),(R u43 Z2247 43),(R u43 Z2247 43)⟩,(R (R u127 (R (R Z3260 u111 111) u125 125) 127) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3351,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z746 u16 16),Z4885,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R Z1411 u92 92),(R Z6783 u92 92),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u45 Z2301 45),(R Z7341 u16 16),(R u45 Z2301 45),(R u45 Z2301 45)⟩⟩,⟨⟨Z179,Z3566,Z179,Z179⟩,⟨Z994,(R (R Z5272 u32 32) u96 96),Z994,Z994⟩,⟨Z1743,(R (R Z6928 u16 16) u118 118),Z1743,Z1743⟩,⟨(R u49 Z2529 49),(R Z7447 u92 92),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R Z347 u87 87),Z3799,(R Z347 u87 87),(R Z347 u87 87)⟩,⟨Z1108,(R (R Z5758 u32 32) u96 96),Z1108,Z1108⟩,⟨Z1962,(R Z7059 u16 16),Z1962,Z1962⟩,⟨(R Z2755 u62 62),(R Z7619 u118 118),(R Z2755 u62 62),(R Z2755 u62 62)⟩⟩,⟨⟨(R (R Z506 u78 78) u90 90),(R (R Z4476 u32 32) u96 96),(R (R Z506 u78 78) u90 90),(R (R Z506 u78 78) u90 90)⟩,⟨Z1246,Z6298,Z1246,Z1246⟩,⟨(R u45 (R u43 Z2115 43) 45),Z7235,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨(R u126 Z2984 126),(R (R Z7755 u92 92) u118 118),(R u126 Z2984 126),(R u126 Z2984 126)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3395,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z776 u111 111),(R (R Z5016 u32 32) u96 96),(R Z776 u111 111),(R Z776 u111 111)⟩,⟨Z1473,Z6824,Z1473,Z1473⟩,⟨(R u45 Z2330 45),(R Z7364 u16 16),(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨(R u65 Z221 65),Z3632,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1016,Z5387,Z1016,Z1016⟩,⟨(R u43 Z1789 43),Z6962,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2604 113),(R Z7484 u118 118),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R Z375 u16 16),Z3859,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1135,(R Z5789 u102 102),Z1135,Z1135⟩,⟨Z2032,Z7126,Z2032,Z2032⟩,⟨Z2819,(R Z7650 u92 92),Z2819,Z2819⟩⟩,⟨⟨(R u107 Z551 107),(R (R Z4567 u32 32) u96 96),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R Z1304 u90 90),Z6442,(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨Z2203,Z7260,Z2203,Z2203⟩,⟨(R u127 (R u107 Z3044 107) 127),(R Z7783 u118 118),(R u127 (R u107 Z3044 107) 127),(R u127 (R u107 Z3044 107) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3462,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R Z5106 u78 78) u87 87),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1506,Z6857,Z1506,Z1506⟩,⟨Z2479,Z7400,Z2479,Z2479⟩⟩,⟨⟨Z265,Z3683,Z265,Z265⟩,⟨Z1042,(R (R (R Z5522 u32 32) u87 87) u96 96),Z1042,Z1042⟩,⟨Z1858,Z6990,Z1858,Z1858⟩,⟨Z2651,(R Z7526 u92 92),Z2651,Z2651⟩⟩,⟨⟨Z392,Z4016,Z392,Z392⟩,⟨Z1158,Z6034,Z1158,Z1158⟩,⟨Z2057,(R (R Z7178 u16 16) u92 92),Z2057,Z2057⟩,⟨Z2852,(R Z7683 u118 118),Z2852,Z2852⟩⟩,⟨⟨Z593,Z4680,Z593,Z593⟩,⟨(R u26 Z1321 26),Z6582,(R u26 Z1321 26),(R u26 Z1321 26)⟩,⟨(R u107 Z2232 107),(R Z7300 u16 16),(R u107 Z2232 107),(R u107 Z2232 107)⟩,(R (R Z3103 u92 92) u128 128)⟩⟩,⟨⟨⟨Z159,Z3519,Z159,Z159⟩,⟨Z957,(R (R Z5166 u78 78) u102 102),Z957,Z957⟩,⟨Z1584,Z6906,Z1584,Z1584⟩,⟨(R u113 Z2512 113),Z7425,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z304,Z3735,Z304,Z304⟩,⟨(R Z1091 u87 87),(R (R Z5666 u32 32) u96 96),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1885,Z7016,Z1885,Z1885⟩,⟨Z2675,(R Z7578 u92 92),Z2675,Z2675⟩⟩,⟨⟨(R u65 Z434 65),Z4220,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1207,Z6150,Z1207,Z1207⟩,⟨Z2082,Z7204,Z2082,Z2082⟩,⟨(R (R Z2892 u118 118) u128 128),(R Z7723 u118 118),(R (R Z2892 u118 118) u128 128),(R (R Z2892 u118 118) u128 128)⟩⟩,⟨⟨(R u45 Z631 45),(R Z4822 u87 87),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1371,(R Z6754 u92 92),Z1371,Z1371⟩,⟨(R u43 Z2251 43),(R Z7320 u16 16),(R u43 Z2251 43),(R u43 Z2251 43)⟩,(R u64 Z3281 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3359,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z750,(R (R Z4927 u32 32) u96 96),Z750,Z750⟩,⟨Z1421,Z6794,Z1421,Z1421⟩,⟨(R u45 Z2309 45),(R Z7348 u16 16),(R u45 Z2309 45),(R u45 Z2309 45)⟩⟩,⟨⟨Z185,Z3574,Z185,Z185⟩,⟨Z998,(R (R (R Z5330 u32 32) u87 87) u96 96),Z998,Z998⟩,⟨Z1754,Z6935,Z1754,Z1754⟩,⟨(R u113 Z2551 113),(R Z7451 u92 92),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R Z351 u87 87),Z3813,(R Z351 u87 87),(R Z351 u87 87)⟩,⟨Z1112,(R (R (R Z5764 u32 32) u96 96) u102 102),Z1112,Z1112⟩,⟨Z1969,Z7071,Z1969,Z1969⟩,⟨(R Z2759 u62 62),(R Z7628 u118 118),(R Z2759 u62 62),(R Z2759 u62 62)⟩⟩,⟨⟨(R (R Z510 u78 78) u90 90),(R Z4524 u102 102),(R (R Z510 u78 78) u90 90),(R (R Z510 u78 78) u90 90)⟩,⟨(R (R Z1251 u87 87) u96 96),Z6326,(R (R Z1251 u87 87) u96 96),(R (R Z1251 u87 87) u96 96)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z7242,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u43 Z3002 43),(R (R Z7763 u92 92) u118 118),(R u43 Z3002 43),(R u43 Z3002 43)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3433,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z821,(R Z5030 u102 102),Z821,Z821⟩,⟨Z1479,Z6837,Z1479,Z1479⟩,⟨(R u45 Z2336 45),(R Z7368 u16 16),(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨(R u65 Z231 65),Z3641,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1022,Z5405,Z1022,Z1022⟩,⟨(R u107 Z1815 107),Z6969,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2614 113),Z7501,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z380,Z3864,Z380,Z380⟩,⟨(R Z1145 u118 118),Z5797,(R Z1145 u118 118),(R Z1145 u118 118)⟩,⟨(R Z2044 u111 111),Z7137,(R Z2044 u111 111),(R Z2044 u111 111)⟩,⟨(R Z2836 u87 87),Z7655,(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨(R u107 Z558 107),(R (R Z4571 u32 32) u96 96),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R u26 Z1309 26),(R Z6493 u92 92),(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨(R u43 Z2212 43),(R Z7279 u118 118),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u64 Z3059 64),Z7789,(R u64 Z3059 64),(R u64 Z3059 64)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3467,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z921,(R Z5133 u78 78),Z921,Z921⟩,⟨(R Z1516 u125 125),Z6871,(R Z1516 u125 125),(R Z1516 u125 125)⟩,⟨(R (R Z2485 u111 111) u128 128),Z7406,(R (R Z2485 u111 111) u128 128),(R (R Z2485 u111 111) u128 128)⟩⟩,⟨⟨Z271,Z3691,Z271,Z271⟩,⟨Z1056,(R (R (R Z5544 u32 32) u87 87) u96 96),Z1056,Z1056⟩,⟨Z1864,(R Z6995 u92 92),Z1864,Z1864⟩,⟨Z2659,Z7532,Z2659,Z2659⟩⟩,⟨⟨Z396,(R (R Z4083 u32 32) u96 96),Z396,Z396⟩,⟨Z1162,Z6058,Z1162,Z1162⟩,⟨Z2061,(R Z7183 u16 16),Z2061,Z2061⟩,⟨Z2856,(R Z7692 u92 92),Z2856,Z2856⟩⟩,⟨⟨Z606,(R (R (R Z4758 u32 32) u78 78) u96 96),Z606,Z606⟩,⟨(R u26 Z1325 26),Z6646,(R u26 Z1325 26),(R u26 Z1325 26)⟩,⟨(R u107 Z2239 107),(R Z7304 u16 16),(R u107 Z2239 107),(R u107 Z2239 107)⟩,(R u126 Z3203 126)⟩⟩,⟨⟨⟨Z163,Z3536,Z163,Z163⟩,⟨Z970,(R Z5179 u78 78),Z970,Z970⟩,⟨Z1610,(R Z6913 u118 118),Z1610,Z1610⟩,⟨(R u113 Z2517 113),(R Z7434 u92 92),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z310,Z3760,Z310,Z310⟩,⟨Z1096,(R (R Z5708 u32 32) u96 96),Z1096,Z1096⟩,⟨Z1889,(R Z7027 u118 118),Z1889,Z1889⟩,⟨Z2679,(R Z7590 u92 92),Z2679,Z2679⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4274 u32 32) u96 96),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1214,Z6190,Z1214,Z1214⟩,⟨Z2092,Z7216,Z2092,Z2092⟩,⟨(R u113 Z2928 113),(R Z7728 u118 118),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u109 Z660 109),(R (R (R Z4860 u32 32) u96 96) u102 102),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1385,(R Z6766 u16 16),Z1385,Z1385⟩,⟨(R u107 Z2271 107),(R Z7325 u16 16),(R u107 Z2271 107),(R u107 Z2271 107)⟩,(R u64 (R (R Z3290 u32 32) u62 62) 64)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36888 ok36888)
