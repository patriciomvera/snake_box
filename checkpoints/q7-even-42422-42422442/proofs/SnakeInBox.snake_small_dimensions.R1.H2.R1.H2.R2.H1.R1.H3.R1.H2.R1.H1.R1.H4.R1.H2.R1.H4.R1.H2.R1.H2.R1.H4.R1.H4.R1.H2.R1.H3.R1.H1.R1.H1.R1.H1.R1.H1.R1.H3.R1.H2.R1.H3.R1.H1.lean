import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1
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
private def s33579 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3227943) (lf 57349) (lf 57349)) (node (lf 100616656707719) (lf 9371720692151699734552) (lf 100616656707719) (lf 100616656707719)) (node (lf 8560262138234951729288) (lf 131955623329876) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 108807751456828358694338600) (lf 103364831592462) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 79791760605869319544422404) (lf 3440993) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 59926672416781) (lf 12885426204) (lf 59926672416781) (lf 59926672416781)) (node (lf 123159329751240) (lf 9298276029010826690656) (lf 123159329751240) (lf 123159329751240)) (node (lf 69826572574823) (lf 747687701855387684) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 1225023080049508360) (lf 100066498117656) (lf 1225023080049508360) (lf 1225023080049508360)) (node (lf 103366039732372) (lf 105563719991326) (lf 103366039732372) (lf 103366039732372)) (node (lf 14564270233) (lf 1044951125180874820) (lf 14564270233) (lf 14564270233)) (node (lf 16712114419) (lf 15570796648) (lf 16712114419) (lf 16712114419))) (node (node (lf 2080595987) (lf 15033983072) (lf 2080595987) (lf 2080595987)) (node (lf 175926223028272) (lf 9371900844932887904296) (lf 175926223028272) (lf 175926223028272)) (node (lf 942181) (lf 114358336749576) (lf 942181) (lf 942181)) (lf 1139548161054572732))) (node (node (node (lf 1335435) (lf 3277107) (lf 1335435) (lf 1335435)) (node (lf 31338833174537) (lf 1135007171857055768) (lf 31338833174537) (lf 31338833174537)) (node (lf 7315431437) (lf 954868686333313088) (lf 7315431437) (lf 7315431437)) (node (lf 136905372803241) (lf 747685509006147604) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 2885787659) (lf 3195245) (lf 2885787659) (lf 2885787659)) (node (lf 6936768500368374268044) (lf 927847081589604380) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 134704470204565) (lf 1071972719321268238) (lf 134704470204565) (lf 134704470204565)) (node (lf 1974385) (lf 12617809956) (lf 1974385) (lf 1974385))) (node (node (lf 10182981046451145187346) (lf 116561319460892) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 35737953443865) (lf 8855301933377975222302) (lf 35737953443865) (lf 35737953443865)) (node (lf 1827019) (lf 630578718380752904) (lf 1827019) (lf 1827019)) (lf 16712130803)) (node (node (lf 10551960982613777399822) (lf 139650191876222) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1613893) (lf 954863188104085548) (lf 1613893) (lf 1613893)) (node (lf 1990851) (lf 765699906978791436) (lf 1990851) (lf 1990851)) (lf 9408965512754617893054))) (node (node (node (lf 10000343173) (lf 3227973) (lf 10000343173) (lf 10000343173)) (node (lf 97318121824393) (lf 9371900836136794882072) (lf 97318121824393) (lf 97318121824393)) (node (lf 114912858267791) (lf 8265042170506912530496) (lf 114912858267791) (lf 114912858267791)) (node (lf 15906726059) (lf 792727003643379754) (lf 15906726059) (lf 15906726059))) (node (node (lf 237581) (lf 3375481) (lf 237581) (lf 237581)) (node (lf 106114751766697) (lf 1008922871206674460) (lf 106114751766697) (lf 106114751766697)) (node (lf 103367511432038938879508502) (lf 14161313828) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 132507192074449) (lf 8707655929791062081578) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 10268893331) (lf 1144021518340046878) (lf 10268893331) (lf 10268893331)) (node (lf 1126004373065187482) (lf 9372026940224896368670) (lf 1126004373065187482) (lf 1126004373065187482)) (node (lf 8389369941) (lf 103364831543304) (lf 8389369941) (lf 8389369941)) (lf 13872496543863466033208)) (node (node (lf 105563922088088) (lf 100065758904344) (lf 105563922088088) (lf 105563922088088)) (node (lf 13893181639) (lf 9371954890327439704108) (lf 13893181639) (lf 13893181639)) (node (lf 15638241477) (lf 90169349013516) (lf 15638241477) (lf 15638241477)) (lf 3457297))) (node (node (node (lf 10134560903) (lf 3440975) (lf 10134560903) (lf 10134560903)) (node (lf 10994736873683535806474) (lf 100066832744476) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 6510223439) (lf 9298239982621621616704) (lf 6510223439) (lf 6510223439)) (node (lf 110016824881924623630630956) (lf 11946688562) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 927828394254614662) (lf 3359103) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 12282388627) (lf 7822176178857304195102) (lf 12282388627) (lf 12282388627)) (node (lf 8120901717) (lf 14161510456) (lf 8120901717) (lf 8120901717)) (node (lf 16443662515) (lf 127555160834096) (lf 16443662515) (lf 16443662515))) (node (node (lf 10330573028832560988168) (lf 1116987273641484332) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 174826644299806) (lf 954863187835650088) (lf 174826644299806) (lf 174826644299806)) (node (lf 1826975) (lf 7010555456314998652936) (lf 1826975) (lf 1826975)) (lf 2072827)) (node (node (lf 10773348923201055662114) (lf 8264852997332330070040) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 99135754527527676485861384) (lf 123158187999296) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 15638257831) (lf 1062952875548573708) (lf 15638257831) (lf 15638257831)) (lf 3490077)))) (node (node (node (node (lf 155655) (lf 3162411) (lf 155655) (lf 155655)) (node (lf 1035927981128999074) (lf 113259898847256) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 647243) (lf 131956428636256) (lf 647243) (lf 647243)) (node (lf 132506789404873) (lf 8781442890692871716878) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 92919001325701) (lf 3539297) (lf 92919001325701) (lf 92919001325701)) (node (lf 97318390292621) (lf 15033171996) (lf 97318390292621) (lf 97318390292621)) (node (lf 131956429430984) (lf 116011094310920) (lf 131956429430984) (lf 131956429430984)) (node (lf 140203907735787) (lf 6494019616045590200356) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 1543675923) (lf 927831143637172248) (lf 1543675923) (lf 1543675923)) (node (lf 1098981675118133396) (lf 131951999451166) (lf 1098981675118133396) (lf 1098981675118133396)) (node (lf 1007709) (lf 14161576004) (lf 1007709) (lf 1007709)) (node (lf 16980582645) (lf 7674728344649111994430) (lf 16980582645) (lf 16980582645))) (node (node (lf 1302683) (lf 16107724912) (lf 1302683) (lf 1302683)) (node (lf 106115691421857) (lf 12215222316) (lf 106115691421857) (lf 106115691421857)) (node (lf 106994141370981130044981282) (lf 134149546344456) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 2089087))) (node (node (node (lf 7158066364012550996100) (lf 3277113) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 26940786647049) (lf 7822284261949826400280) (lf 26940786647049) (lf 26940786647049)) (node (lf 12249124504285802479628) (lf 927851486615552072) (lf 12249124504285802479628) (lf 12249124504285802479628)) (node (lf 9150666052579048063144) (lf 1098966279941685268) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 11476770955) (lf 3342703) (lf 11476770955) (lf 11476770955)) (node (lf 8707709976289488437388) (lf 1135012667535654940) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 9002984002601856041108) (lf 116011094409236) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 62129856913457) (lf 127554355527716) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 10268876947) (lf 756694358199435294) (lf 10268876947) (lf 10268876947)) (node (lf 1405158271937216536) (lf 7822320294045380313118) (lf 1405158271937216536) (lf 1405158271937216536)) (node (lf 2056403) (lf 76974940848136) (lf 2056403) (lf 2056403)) (lf 17114783987)) (node (node (lf 88521357582479) (lf 1080971125838446656) (lf 88521357582479) (lf 88521357582479)) (node (lf 125908377215173) (lf 1135007173199233068) (lf 125908377215173) (lf 125908377215173)) (node (lf 7315726437) (lf 103364831576076) (lf 7315726437) (lf 7315726437)) (lf 3285391))) (node (node (node (lf 11074117765) (lf 3375433) (lf 11074117765) (lf 11074117765)) (node (lf 128104984289445) (lf 756691601501437980) (lf 128104984289445) (lf 128104984289445)) (node (lf 131405532684431) (lf 9371846814931498893376) (lf 131405532684431) (lf 131405532684431)) (node (lf 16846250155) (lf 882798996190953514) (lf 16846250155) (lf 16846250155))) (node (node (lf 9463480452) (lf 3473785) (lf 9463480452) (lf 9463480452)) (node (lf 105564995944616) (lf 1144030862041055260) (lf 105564995944616) (lf 105564995944616)) (node (lf 1777815) (lf 14161330214) (lf 1777815) (lf 1777815)) (node (lf 132507057856689) (lf 103365904629808) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 10671546515) (lf 864783491727163427) (lf 10671546515) (lf 10671546515)) (node (lf 1581245) (lf 12215189544) (lf 1581245) (lf 1581245)) (node (lf 8389369885) (lf 10738532360) (lf 8389369885) (lf 8389369885)) (lf 136905708437736)) (node (node (lf 1008911880453079192) (lf 954846689523630104) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 13893165191) (lf 12886392896) (lf 13893165191) (lf 13893165191)) (node (lf 15906676901) (lf 93467883945996) (lf 15906676901) (lf 15906676901)) (lf 3277077))) (node (node (node (lf 11208351879) (lf 3375445) (lf 11208351879) (lf 11208351879)) (node (lf 15772000427) (lf 1116985074618007580) (lf 15772000427) (lf 15772000427)) (node (lf 663625) (lf 9372081002112122585152) (lf 663625) (lf 663625)) (node (lf 139104396091621) (lf 129754989854828) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 927828394254614662) (lf 3473791) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 12282388627) (lf 9297915704756752678942) (lf 12282388627) (lf 12282388627)) (node (lf 6510288921) (lf 134154579509304) (lf 6510288921) (lf 6510288921)) (node (lf 68727597867123) (lf 12617924658) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 88520954912905) (lf 1491011) (lf 88520954912905) (lf 88520954912905)) (node (lf 17114341567) (lf 7379562412976084877352) (lf 17114341567) (lf 17114341567)) (node (lf 1585320401457348696) (lf 1044909887320424456) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 2056435)) (node (node (lf 11611218085) (lf 819747501359038488) (lf 11611218085) (lf 11611218085)) (node (lf 128107132035271) (lf 139650862661696) (lf 128107132035271) (lf 128107132035271)) (node (lf 16577781927) (lf 8707745985290935238668) (lf 16577781927) (lf 16577781927)) (lf 3440927)))) (node (node (node (node (lf 1204357) (lf 3326251) (lf 1204357) (lf 1204357)) (node (lf 1384489) (lf 136349643374616) (lf 1384489) (lf 1384489)) (node (lf 15772278987) (lf 136355548954736) (lf 15772278987) (lf 15772278987)) (node (lf 128108608430249) (lf 936852086116188174) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 756688309476966532) (lf 3260771) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 130303739125925) (lf 17046683676) (lf 130303739125925) (lf 130303739125925)) (node (lf 1728707) (lf 14161084424) (lf 1728707) (lf 1728707)) (node (lf 140203907735759) (lf 846773497975144484) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 7748434236364146507923) (lf 1144021517937393688) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 135802505322675) (lf 900819991636017182) (lf 135802505322675) (lf 135802505322675)) (node (lf 1007691) (lf 1071986467847127148) (lf 1007691) (lf 1007691)) (node (lf 16980549861) (lf 114362363281476) (lf 16980549861) (lf 16980549861))) (node (node (lf 10478164980977407000588) (lf 16912449603) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 106115624304800) (lf 116559775957036) (lf 106115624304800) (lf 106115624304800)) (node (lf 1876163) (lf 7010402336126691033100) (lf 1876163) (lf 1876163)) (lf 14093884494345342271550))) (node (node (node (lf 4630585349) (lf 3375425) (lf 4630585349) (lf 4630585349)) (node (lf 57727112224777) (lf 9371810764144247308312) (lf 57727112224777) (lf 57727112224777)) (node (lf 100949364644900102929465414) (lf 1008922876978135124) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 9150666052578913616040) (lf 747687708834709540) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 13624270987) (lf 3457393) (lf 13624270987) (lf 13624270987)) (node (lf 4362477613) (lf 1080973869248479260) (lf 4362477613) (lf 4362477613)) (node (lf 729111) (lf 1098994317488193556) (lf 729111) (lf 729111)) (node (lf 13577312605488510992464) (lf 8560081975002093977638) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 14295441557) (lf 10940039198) (lf 14295441557) (lf 14295441557)) (node (lf 16845889725) (lf 9371846796239801221150) (lf 16845889725) (lf 16845889725)) (node (lf 2056347) (lf 7010402333927667777544) (lf 2056347) (lf 2056347)) (lf 16577781943)) (node (node (lf 8191075032088930599054) (lf 1144019866924638272) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 954873085387358340) (lf 9150485875051465343020) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 7852630117) (lf 1062937482385784844) (lf 7852630117) (lf 7852630117)) (lf 3350935))) (node (node (node (lf 13221798021) (lf 3539273) (lf 13221798021) (lf 13221798021)) (node (lf 1044931881915957412) (lf 864777994168942620) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 8781650092566125265038) (lf 9298086860234290741312) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 68727060930667) (lf 11409817642) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 11543879812) (lf 3219847) (lf 11543879812) (lf 11543879812)) (node (lf 131954281685160) (lf 1117024657037197340) (lf 131954281685160) (lf 131954281685160)) (node (lf 1826967) (lf 1071972721602969648) (lf 1826967) (lf 1826967)) (node (lf 1085498367919587504) (lf 936852088397889584) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 12282159239) (lf 1135014319756378152) (lf 12282159239) (lf 12282159239)) (node (lf 2072765) (lf 116559507521576) (lf 2072765) (lf 2072765)) (node (lf 138553499295956) (lf 8560027915313891016712) (lf 138553499295956) (lf 138553499295956)) (lf 136905574121688)) (node (node (lf 352291) (lf 1134990677302804504) (lf 352291) (lf 352291)) (node (lf 57729796874309) (lf 15033876576) (lf 57729796874309) (lf 57729796874309)) (node (lf 9003074085041038983332) (lf 7674638245168773726220) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3424537))) (node (node (node (lf 7305658333200028598407) (lf 3490133) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 26941055131685) (lf 100067101212700) (lf 26941055131685) (lf 26941055131685)) (node (lf 62128917192777) (lf 9298113886230101524552) (lf 62128917192777) (lf 62128917192777)) (node (lf 1135039063399416036) (lf 936856485370658884) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 3288457225) (lf 711652306357305368) (lf 3288457225) (lf 3288457225)) (node (lf 12685041813) (lf 7379472335485979164702) (lf 12685041813) (lf 12685041813)) (node (lf 15101272277) (lf 127557510332520) (lf 15101272277) (lf 15101272277)) (node (lf 68727597867093) (lf 15972810808) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 972865490711134356) (lf 13423370312) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 12819292319) (lf 9150449844055423057960) (lf 12819292319) (lf 12819292319)) (node (lf 123709622460577) (lf 1044938476770623496) (lf 123709622460577) (lf 123709622460577)) (lf 1711436586065756268)) (node (node (lf 15369314469) (lf 9297915701458217795608) (lf 15369314469) (lf 15369314469)) (node (lf 128107132035269) (lf 138551887888456) (lf 128107132035269) (lf 128107132035269)) (node (lf 66527500755017) (lf 8707908114877520871436) (lf 66527500755017) (lf 66527500755017)) (lf 3178789)))) (node (node (node (node (lf 1204359) (lf 3244337) (lf 1204359) (lf 1204359)) (node (lf 57727112241189) (lf 900819991233363992) (lf 57727112241189) (lf 57727112241189)) (node (lf 7315480589) (lf 139654620758136) (lf 7315480589) (lf 7315480589)) (node (lf 136904835899593) (lf 104463134605326) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 900812294652502150) (lf 3211625) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 130304007577765) (lf 116560447045660) (lf 130304007577765) (lf 130304007577765)) (node (lf 64327135043605) (lf 950349690858405902) (lf 64327135043605) (lf 64327135043605)) (node (lf 1080995317913796814) (lf 1044925280483213348) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 46731190542357) (lf 12215148572) (lf 46731190542357) (lf 46731190542357)) (node (lf 1107989974220161174) (lf 1144014371514466334) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1810643) (lf 16376291444) (lf 1810643) (lf 1810643)) (node (lf 2023543) (lf 127557308317776) (lf 2023543) (lf 2023543))) (node (node (lf 1279072873654419468) (lf 105565331415104) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 581699) (lf 138550008840236) (lf 581699) (lf 581699)) (node (lf 1892547) (lf 78074720927756) (lf 1892547) (lf 1892547)) (lf 1148555360443678942))) (node (node (node (lf 2483200005) (lf 3506497) (lf 2483200005) (lf 2483200005)) (node (lf 57728185999369) (lf 9298086838244058185752) (lf 57728185999369) (lf 57728185999369)) (node (lf 100949364644899552838074382) (lf 1135043457754038392) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 7181262891) (lf 11007164452) (lf 7181262891) (lf 7181262891))) (node (node (lf 1946263563) (lf 3178869) (lf 1946263563) (lf 1946263563)) (node (lf 62126769446953) (lf 954876376337989660) (lf 62126769446953) (lf 62126769446953)) (node (lf 778263) (lf 116009483042852) (lf 778263) (lf 778263)) (node (lf 13577312604388730732592) (lf 12617826342) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 2080579607) (lf 900809546275553310) (lf 2080579607) (lf 2080579607)) (node (lf 16845889707) (lf 9371900839435329765406) (lf 16845889707) (lf 16845889707)) (node (lf 794717) (lf 747685508200841224) (lf 794717) (lf 794717)) (lf 66528306077753)) (node (node (lf 106113677910169) (lf 711652306021744664) (lf 106113677910169) (lf 106113677910169)) (node (lf 1630279) (lf 9150539918246993887276) (lf 1630279) (lf 1630279)) (node (lf 7852564517) (lf 6493992581253686394892) (lf 7852564517) (lf 7852564517)) (lf 3293449))) (node (node (node (lf 2617319431) (lf 3457357) (lf 2617319431) (lf 2617319431)) (node (lf 1044931881915941000) (lf 1080950779503951900) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 7583965263) (lf 9298113881832055013440) (lf 7583965263) (lf 7583965263)) (node (lf 8389533805) (lf 936845490254381104) (lf 8389533805) (lf 8389533805))) (node (node (lf 5301854223) (lf 3441021) (lf 5301854223) (lf 5301854223)) (node (lf 168232929878050) (lf 1144050653250650140) (lf 168232929878050) (lf 168232929878050)) (node (lf 9076798002143725928598) (lf 950363986925699122) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 1085497268139327664) (lf 8560172052492199690288) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 10330428896601853558792) (lf 100067102187564) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 139101174472877) (lf 138549740404776) (lf 139101174472877) (lf 139101174472877)) (node (lf 778271) (lf 8560036922513145774088) (lf 778271) (lf 778271)) (lf 8523833451)) (node (node (lf 1400995) (lf 819742003800817688) (lf 1400995) (lf 1400995)) (node (lf 99135754527527676485877828) (lf 17047142526) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 7449927719) (lf 103363488710668) (lf 7449927719) (lf 7449927719)) (lf 3375389))) (node (node (node (lf 2751668233) (lf 3391835) (lf 2751668233) (lf 2751668233)) (node (lf 59926403964965) (lf 1080958476085461020) (lf 59926403964965) (lf 59926403964965)) (node (lf 123709085573321) (lf 8855446074954330406990) (lf 123709085573321) (lf 123709085573321)) (node (lf 1135037413930598572) (lf 13959954512) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 5435924489) (lf 10200834072) (lf 5435924489) (lf 5435924489)) (node (lf 12684927125) (lf 9150359766565317345310) (lf 12684927125) (lf 12684927125)) (node (lf 15101272265) (lf 1540191) (lf 15101272265) (lf 15101272265)) (node (lf 13724918087124272316500) (lf 13154877508) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 1269787) (lf 14228414548) (lf 1269787) (lf 1269787)) (node (lf 1144019871287656606) (lf 7822347321140702724136) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 1013431976714698912) (lf 7674728314962298044424) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 139105067245805)) (node (node (lf 1324080283297005574) (lf 7822194189957278826520) (lf 1324080283297005574) (lf 1324080283297005574)) (node (lf 128107132035209) (lf 136353267253326) (lf 128107132035209) (lf 128107132035209)) (node (lf 66527500509225) (lf 134149814779916) (lf 66527500509225) (lf 66527500509225)) (lf 3309861))))) (node (node (node (node (node (lf 90117) (lf 3260711) (lf 90117) (lf 90117)) (node (lf 127005875314855) (lf 12215058456) (lf 127005875314855) (lf 127005875314855)) (node (lf 8560262142083443769480) (lf 136353669906516) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 108807751488355205487591464) (lf 936836692953399310) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 92919001325703) (lf 3473761) (lf 92919001325703) (lf 92919001325703)) (node (lf 59926403915789) (lf 13422362652) (lf 59926403915789) (lf 59926403915789)) (node (lf 131955422773448) (lf 9372081019704308629600) (lf 131955422773448) (lf 131955422773448)) (node (lf 69826572574799) (lf 7674593222366639472676) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 1225023082331226124) (lf 864780748853870616) (lf 1225023082331226124) (lf 1225023082331226124)) (node (lf 134153036513444) (lf 109961766567966) (lf 134153036513444) (lf 134153036513444)) (node (lf 16711884953) (lf 1062965523690389572) (lf 16711884953) (lf 16711884953)) (node (lf 16980549875) (lf 15839232108) (lf 16980549875) (lf 16980549875))) (node (node (lf 2080595979) (lf 16107044899) (lf 2080595979) (lf 2080595979)) (node (lf 1441187619047669808) (lf 9298167911833444024360) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 876647) (lf 127552476479496) (lf 876647) (lf 876647)) (lf 1139548160517701820))) (node (node (node (lf 1597579) (lf 3309875) (lf 1597579) (lf 1597579)) (node (lf 57728185999399) (lf 1144014371111813144) (lf 57728185999399) (lf 57728185999399)) (node (lf 12249124504285802479684) (lf 1116998272918945856) (lf 12249124504285802479684) (lf 12249124504285802479684)) (node (lf 132506789159081) (lf 765699907515662356) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 2885804043) (lf 3342701) (lf 2885804043) (lf 2885804043)) (node (lf 8707709976289488486564) (lf 954868679756480540) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 9003002018649834406084) (lf 14161133582) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 62129856946281) (lf 107763145932836) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 10182981044251920580612) (lf 123158389325852) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 66524816023593) (lf 9150449838557864919070) (lf 66524816023593) (lf 66524816023593)) (node (lf 2056415) (lf 846753704886501384) (lf 2056415) (lf 2056415)) (lf 17114800375)) (node (node (lf 10551960982613777367054) (lf 139651064447102) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 5704851525) (lf 1008906383632629804) (lf 5704851525) (lf 5704851525)) (node (lf 1990819) (lf 792721504743063564) (lf 1990819) (lf 1990819)) (lf 3162371))) (node (node (node (lf 11074084997) (lf 3260741) (lf 11074084997) (lf 11074084997)) (node (lf 128104984289447) (lf 9298167903037351002136) (lf 128104984289447) (lf 128104984289447)) (node (lf 131405666967695) (lf 8855337980866691924032) (lf 131405666967695) (lf 131405666967695)) (node (lf 16846282987) (lf 801734202898137130) (lf 16846282987) (lf 16846282987))) (node (node (lf 368653) (lf 3408249) (lf 368653) (lf 368653)) (node (lf 132503030833321) (lf 1080980466318344220) (lf 132503030833321) (lf 132503030833321)) (node (lf 1777875) (lf 116011094556710) (lf 1777875) (lf 1777875)) (node (lf 132507192074417) (lf 1062952877561839658) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 10671562903) (lf 11275624488) (lf 10671562903) (lf 10671562903)) (node (lf 1126004373065121946) (lf 9372062969021915398174) (lf 1126004373065121946) (lf 1126004373065121946)) (node (lf 6241820701) (lf 936836692550746120) (lf 6241820701) (lf 6241820701)) (lf 13872496543862660726840)) (node (node (lf 123156108132504) (lf 864774695634042904) (lf 123156108132504) (lf 123156108132504)) (node (lf 15503794375) (lf 9150666019036560490540) (lf 15503794375) (lf 15503794375)) (node (lf 15638241445) (lf 6494019602851450667020) (lf 15638241445) (lf 15638241445)) (lf 3490065))) (node (node (node (lf 11208302727) (lf 3457359) (lf 11208302727) (lf 11208302727)) (node (lf 10994736873683535806474) (lf 900812289282998300) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 7583965263) (lf 9372026958916594040896) (lf 7583965263) (lf 7583965263)) (node (lf 139104396091627) (lf 12617777208) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 113259295359110) (lf 3383707) (lf 113259295359110) (lf 113259295359110)) (node (lf 16308953267) (lf 8264898036627138740254) (lf 16308953267) (lf 16308953267)) (node (lf 5973385241) (lf 116011630624824) (lf 5973385241) (lf 5973385241)) (node (lf 16577880243) (lf 129754184122416) (lf 16577880243) (lf 16577880243))) (node (node (lf 10330573028832560971784) (lf 1144021519279570988) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 174830805049374) (lf 1116992774421282856) (lf 174830805049374) (lf 174830805049374)) (node (lf 1843297) (lf 7674638242969750470664) (lf 1843297) (lf 1843297)) (lf 17114816755)) (node (node (lf 88255274378863047984037892) (lf 9297870665461944008728) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 114912455614661) (lf 131954281152576) (lf 114912455614661) (lf 114912455614661)) (node (lf 16577847527) (lf 12617613324) (lf 16577847527) (lf 16577847527)) (lf 3522845)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3195179) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1035920284480454790) (lf 116558433779736) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 614411) (lf 136354475212896) (lf 614411) (lf 614411)) (node (lf 132506789404841) (lf 96766553096206) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 110511187370117) (lf 3162467) (lf 110511187370117) (lf 110511187370117)) (node (lf 130304007577771) (lf 16107044892) (lf 130304007577771) (lf 130304007577771)) (node (lf 696403) (lf 950367282642059272) (lf 696403) (lf 696403)) (node (lf 132507192090831) (lf 846770199440212004) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 3422724115) (lf 1134996726496591896) (lf 3422724115) (lf 3422724115)) (node (lf 134153036398740) (lf 136350046027806) (lf 134153036398740) (lf 134153036398740)) (node (lf 761883) (lf 14161674320) (lf 761883) (lf 761883)) (node (lf 16712114405) (lf 114361960628286) (lf 16712114405) (lf 16712114405))) (node (node (lf 1269907) (lf 16644595832) (lf 1269907) (lf 1269907)) (node (lf 106115691323553) (lf 105564659515436) (lf 106115691323553) (lf 106115691323553)) (node (lf 1892581) (lf 720654015100207116) (lf 1892581) (lf 1892581)) (lf 14093884496544902529118))) (node (node (node (lf 1089541) (lf 3211583) (lf 1089541) (lf 1089541)) (node (lf 57727649128485) (lf 8855301930079440338968) (lf 57727649128485) (lf 57727649128485)) (node (lf 12249124504285399777292) (lf 954873084379824200) (lf 12249124504285399777292) (lf 12249124504285399777292)) (node (lf 8855486620552901755048) (lf 10738630676) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 13624254603) (lf 3375473) (lf 13624254603) (lf 13624254603)) (node (lf 1450033) (lf 1144019866924613660) (lf 1450033) (lf 1450033)) (node (lf 9003002017000365523092) (lf 950363984912433172) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 62129722695761) (lf 792724797640802342) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 14295408787) (lf 878294296917508126) (lf 14295408787) (lf 14295408787)) (node (lf 1405189058732695592) (lf 8265042151815214858270) (lf 1405189058732695592) (lf 1405189058732695592)) (node (lf 1728667) (lf 720654014831771656) (lf 1728667) (lf 1728667)) (lf 16577880247)) (node (node (lf 105014166282391) (lf 1116998271643877440) (lf 105014166282391) (lf 105014166282391)) (node (lf 125907571875973) (lf 1144014372453990444) (lf 125907571875973) (lf 125907571875973)) (node (lf 7852597349) (lf 855771899526365196) (lf 7852597349) (lf 7852597349)) (lf 3293443))) (node (node (node (lf 13221601413) (lf 3408201) (lf 13221601413) (lf 13221601413)) (node (lf 128104447385737) (lf 774706000279355420) (lf 128104447385737) (lf 128104447385737)) (node (lf 8781650092566125297862) (lf 7822347334334842257472) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 15772246187) (lf 1044928582776586282) (lf 15772246187) (lf 15772246187))) (node (node (lf 94567463469188) (lf 3506553) (lf 94567463469188) (lf 94567463469188)) (node (lf 1080969475564863656) (lf 1080987063388209180) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 1728711) (lf 14161362986) (lf 1728711) (lf 1728711)) (node (lf 132507057660081) (lf 1044931877552980016) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 12282159251) (lf 864783491928686632) (lf 12282159251) (lf 12282159251)) (node (lf 12953559213) (lf 105564391079976) (lf 12953559213) (lf 12953559213)) (node (lf 15101305045) (lf 6125057697579801018376) (lf 15101305045) (lf 15101305045)) (lf 136905708437720)) (node (node (lf 123158188531864) (lf 1008889885857382424) (lf 123158188531864) (lf 123158188531864)) (node (lf 8486430125394151096454) (lf 13423263816) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16443547845) (lf 792710503989641228) (lf 16443547845) (lf 16443547845)) (lf 3293461))) (node (node (node (lf 13355835527) (lf 3391829) (lf 13355835527) (lf 13355835527)) (node (lf 15771984011) (lf 1134999473395925020) (lf 15771984011) (lf 15771984011)) (node (lf 7584096337) (lf 7822347338732888768584) (lf 7584096337) (lf 7584096337)) (node (lf 132507057823917) (lf 1540256) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 1006739465) (lf 3506559) (lf 1006739465) (lf 1006739465)) (node (lf 16308953267) (lf 9371702681051725103134) (lf 16308953267) (lf 16308953267)) (node (lf 8120901705) (lf 1728568) (lf 8120901705) (lf 8120901705)) (node (lf 66528306159701) (lf 1540152) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 119307817394313) (lf 1597622) (lf 119307817394313) (lf 119307817394313)) (node (lf 106115691372703) (lf 7822284270745919422504) (lf 106115691372703) (lf 106115691372703)) (node (lf 1585320401457348688) (lf 9127264264) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 2056427)) (node (node (lf 95119098552453) (lf 7084306412609045069848) (lf 95119098552453) (lf 95119098552453)) (node (lf 114912455614601) (lf 116561655005256) (lf 114912455614601) (lf 114912455614601)) (node (lf 15503777959) (lf 107761535320076) (lf 15503777959) (lf 15503777959)) (lf 3473695)))) (node (node (node (node (lf 1335429) (lf 3457325) (lf 1335429) (lf 1335429)) (node (lf 26940786663461) (lf 138548666662936) (lf 26940786663461) (lf 26940786663461)) (node (lf 13893197963) (lf 138554572243056) (lf 13893197963) (lf 13893197963)) (node (lf 136905372803301) (lf 12617629710) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 900803497552822404) (lf 3309923) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 130304812884139) (lf 105565330604060) (lf 130304812884139) (lf 130304812884139)) (node (lf 1990867) (lf 116011094343692) (lf 1990867) (lf 1990867)) (node (lf 140203773485263) (lf 8560081973902582349860) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 1220629) (lf 107213658325020) (lf 1220629) (lf 1220629)) (node (lf 135802505322663) (lf 954863187164561438) (lf 135802505322663) (lf 135802505322663)) (node (lf 614427) (lf 1099008065611399276) (lf 614427) (lf 614427)) (node (lf 16980549845) (lf 127556503011396) (lf 16980549845) (lf 16980549845))) (node (node (lf 1279072873654468628) (lf 16913031292) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 106115624206496) (lf 123156845821996) (lf 106115624206496) (lf 106115624206496)) (node (lf 1876131) (lf 7674485122781442850828) (lf 1876131) (lf 1876131)) (lf 115457101795695841518534718))) (node (node (node (lf 1409392645) (lf 3408193) (lf 1409392645) (lf 1409392645)) (node (lf 31339370061833) (lf 7822320290746845429784) (lf 31339370061833) (lf 31339370061833)) (node (lf 100948774286038799349235726) (lf 1117015865104990304) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 7449976939) (lf 765702107344224292) (lf 7449976939) (lf 7449976939))) (node (node (lf 13624500363) (lf 3482023) (lf 13624500363) (lf 13624500363)) (node (lf 62126769446957) (lf 1117002666804314140) (lf 62126769446957) (lf 62126769446957)) (node (lf 680007) (lf 14161510560) (lf 680007) (lf 680007)) (node (lf 13577312605488510992432) (lf 96768163708966) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 14295408773) (lf 13087522846) (lf 14295408773) (lf 14295408773)) (node (lf 12685041835) (lf 8855392005370522796062) (lf 12685041835) (lf 12685041835)) (node (lf 9224371956932425629850) (lf 78074452492296) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 9372063017957968363702)) (node (node (lf 8191210140627843104918) (lf 1008922877850550356) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1026930679425286276) (lf 9150512896649229615148) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7315693637) (lf 1098966279404814348) (lf 7315693637) (lf 7315693637)) (lf 3514795))) (node (node (node (lf 7231862348606289805445) (lf 3375437) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 8560081976655523119240) (lf 900806791724777500) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 8781650092016033906830) (lf 9371873836529263165504) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7584194667) (lf 801737501433020464) (lf 7584194667) (lf 7584194667))) (node (node (lf 1171471) (lf 3375485) (lf 1171471) (lf 1171471)) (node (lf 1080969475564863656) (lf 1135039055815114780) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 2023623) (lf 14161412144) (lf 2023623) (lf 2023623)) (node (lf 8892402629997261095088) (lf 1062952877964492848) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 1253401) (lf 11544059948) (lf 1253401) (lf 1253401)) (node (lf 16980091053) (lf 123156577386536) (lf 16980091053) (lf 16980091053)) (node (lf 794719) (lf 90169080578056) (lf 794719) (lf 794719)) (lf 2056315)) (node (node (lf 417827) (lf 1143997876691763224) (lf 417827) (lf 417827)) (node (lf 44535120437257) (lf 16107618416) (lf 44535120437257) (lf 44535120437257)) (node (lf 1892455) (lf 8707655913298387664908) (lf 1892455) (lf 1892455)) (lf 3473689))) (node (node (node (lf 1122313) (lf 3539285) (lf 1122313) (lf 1122313)) (node (lf 26941055131661) (lf 900814488306286620) (lf 26941055131661) (lf 26941055131661)) (node (lf 6510223433) (lf 9371900862525073948744) (lf 6510223433) (lf 6510223433)) (node (lf 9298240007368016167084) (lf 13154648132) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 5435940873) (lf 711652308504789016) (lf 5435940873) (lf 5435940873)) (node (lf 16443220147) (lf 7822194193255813709854) (lf 16443220147) (lf 16443220147)) (node (lf 14564368585) (lf 129756533588076) (lf 14564368585) (lf 14564368585)) (node (lf 66528306045013) (lf 12752224318) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 972861642219094152) (lf 13825761358) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 17114325175) (lf 9298023796645367906344) (lf 17114325175) (lf 17114325175)) (node (lf 1013431976714764496) (lf 12617580552) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 1711436586065756252)) (node (node (lf 11611185285) (lf 94568200896536) (lf 11611185285) (lf 11611185285)) (node (lf 114912455598217) (lf 139651399532616) (lf 114912455598217) (lf 114912455598217)) (node (lf 66528037642313) (lf 127552744914956) (lf 66528037642313) (lf 66528037642313)) (lf 3195173)))) (node (node (node (node (lf 1335431) (lf 3162419) (lf 1335431) (lf 1335431)) (node (lf 31339370061863) (lf 954863186761908248) (lf 31339370061863) (lf 31339370061863)) (node (lf 7315529797) (lf 139654889193596) (lf 7315529797) (lf 7315529797)) (node (lf 136904835899561) (lf 114358739402766) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 900812294652502148) (lf 3228009) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 103915728511117) (lf 138550679928860) (lf 103915728511117) (lf 103915728511117)) (node (lf 102762974726248130400632900) (lf 116011094360078) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1144046262788374734) (lf 11006312484) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 46731190509573) (lf 13087719452) (lf 46731190509573) (lf 46731190509573)) (node (lf 1107986125593821334) (lf 7379562407478526738462) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1810635) (lf 5239505895649074839560) (lf 1810635) (lf 1810635)) (node (lf 8523817079) (lf 129756331606096) (lf 8523817079) (lf 8523817079))) (node (node (lf 1302559) (lf 123158390030432) (lf 1302559) (lf 1302559)) (node (lf 1614019) (lf 139649520484396) (lf 1614019) (lf 1614019)) (node (lf 1990891) (lf 720657313635139596) (lf 1990891) (lf 1990891)) (lf 1148555360443547838))) (node (node (node (lf 4630683653) (lf 3522881) (lf 4630683653) (lf 4630683653)) (node (lf 97318121824421) (lf 9371873814539030609944) (lf 97318121824421) (lf 97318121824421)) (node (lf 131405666967755) (lf 1144052856032051324) (lf 131405666967755) (lf 131405666967755)) (node (lf 16040960235) (lf 765703206855852070) (lf 16040960235) (lf 16040960235))) (node (node (lf 106507) (lf 3277173) (lf 106507) (lf 106507)) (node (lf 7583703081) (lf 1117005965339246620) (lf 7583703081) (lf 7583703081)) (node (lf 974919) (lf 116011094540324) (lf 974919) (lf 974919)) (node (lf 132507192107241) (lf 107763280150566) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1677910023) (lf 954852741804097566) (lf 1677910023) (lf 1677910023)) (node (lf 12013887643) (lf 9150593953745941037086) (lf 12013887643) (lf 12013887643)) (node (lf 8389402717) (lf 765699906710355976) (lf 8389402717) (lf 8389402717)) (lf 66527500640313)) (node (node (lf 123705863954585) (lf 756688302966538264) (lf 123705863954585) (lf 123705863954585)) (node (lf 5302198343) (lf 9371900847131911159852) (lf 5302198343) (lf 5302198343)) (node (lf 6778560549) (lf 846766899294666764) (lf 6778560549) (lf 6778560549)) (lf 3375377))) (node (node (node (lf 2617368583) (lf 3490125) (lf 2617368583) (lf 2617368583)) (node (lf 1400875) (lf 1134993975837704220) (lf 1400875) (lf 1400875)) (node (lf 663631) (lf 9371900858127027437632) (lf 663631) (lf 663631)) (node (lf 68727060930605) (lf 1062946279820984368) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 113810124955787) (lf 3473789) (lf 113810124955787) (lf 113810124955787)) (node (lf 1378164161560985618) (lf 1144052852273938460) (lf 1378164161560985618) (lf 1378164161560985618)) (node (lf 1777753) (lf 950367285460631602) (lf 1777753) (lf 1777753)) (node (lf 7852679219) (lf 107763951239216) (lf 7852679219) (lf 7852679219))) (node (node (lf 10330573011789929414664) (lf 100067101401132) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 16980091053) (lf 139649252048936) (lf 16980091053) (lf 16980091053)) (node (lf 1843423) (lf 91268592222216) (lf 1843423) (lf 1843423)) (lf 17114833147)) (node (node (lf 1466531) (lf 7084261376612771282968) (lf 1466531) (lf 1466531)) (node (lf 99135164195684672269221896) (lf 109964048269376) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16040927463) (lf 9395699724) (lf 16040927463) (lf 16040927463)) (lf 3391773))) (node (node (node (lf 4899151881) (lf 3318163) (lf 4899151881) (lf 4899151881)) (node (lf 59926403964941) (lf 1116987273641295900) (lf 59926403964941) (lf 59926403964941)) (node (lf 132505178595529) (lf 9371954909019137376334) (lf 132505178595529) (lf 132505178595529)) (node (lf 1135039063399366828) (lf 15839002732) (lf 1135039063399366828) (lf 1135039063399366828))) (node (node (lf 5436219405) (lf 10939990040) (lf 5436219405) (lf 5436219405)) (node (lf 16443220133) (lf 9297933719155262193694) (lf 16443220133) (lf 16443220133)) (node (lf 16711950553) (lf 1827004) (lf 16711950553) (lf 16711950553)) (node (lf 13724936101522781798484) (lf 1044949475376562256) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 2080612379) (lf 14227767363) (lf 2080612379) (lf 2080612379)) (node (lf 1581121) (lf 9298086847040151207976) (lf 1581121) (lf 1581121)) (node (lf 1013431976446263456) (lf 8560172030501967134728) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 139104664527037)) (node (node (lf 1324114368224616482) (lf 8264916047727113371672) (lf 1324114368224616482) (lf 1324114368224616482)) (node (lf 8560262142083443769540) (lf 138552290541646) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 108807751488355205487820872) (lf 738678309348737038) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (lf 3326245))))) (node (node (node (node (node (lf 155653) (lf 3309863) (lf 155653) (lf 155653)) (node (lf 127005875298439) (lf 105563317338136) (lf 127005875298439) (lf 127005875298439)) (node (lf 8560262142083443753096) (lf 138552693194836) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 108807751488355205353373736) (lf 846773496498749454) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 110511187370119) (lf 3490145) (lf 110511187370119) (lf 110511187370119)) (node (lf 11068262641749675245580) (lf 13825064988) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 131956429430990) (lf 950340894362599432) (lf 131956429430990) (lf 131956429430990)) (node (lf 13503584177088541573222) (lf 8560036937906308562980) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 1225023082331226120) (lf 878307490654584856) (lf 1225023082331226120) (lf 1225023082331226120)) (node (lf 134153036513428) (lf 116558836432926) (lf 134153036513428) (lf 134153036513428)) (node (lf 9150593986187708924056) (lf 1071972722945146948) (lf 9150593986187708924056) (lf 9150593986187708924056)) (node (lf 16443662549) (lf 15973449838) (lf 16443662549) (lf 16443662549))) (node (node (lf 10671579283) (lf 16107462768) (lf 10671579283) (lf 10671579283)) (node (lf 175926222979120) (lf 9371954888128416448552) (lf 175926222979120) (lf 175926222979120)) (node (lf 942183) (lf 129751499767816) (lf 942183) (lf 942183)) (lf 9335178535360133824700))) (node (node (node (lf 1335443) (lf 3178809) (lf 1335443) (lf 1335443)) (node (lf 57727112241161) (lf 7379562404179991855128) (lf 57727112241161) (lf 57727112241161)) (node (lf 12249052440094292082700) (lf 1135012671428460608) (lf 12249052440094292082700) (lf 12249052440094292082700)) (node (lf 136904835670185) (lf 792721505279934484) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 9597722763) (lf 3162479) (lf 9597722763) (lf 9597722763)) (node (lf 8707709976289488486540) (lf 1080969471201902620) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 8117540287063797563540) (lf 950349691261059092) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 62129856946257) (lf 8560226089090658467876) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 10182981046450943836164) (lf 136350381572124) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 66524816023577) (lf 9298023791147809767454) (lf 66524816023577) (lf 66524816023577)) (node (lf 1826971) (lf 7010393326728413020168) (lf 1826971) (lf 1826971)) (lf 16712130791)) (node (node (lf 88521357615247) (lf 900825489529700416) (lf 88521357615247) (lf 88521357615247)) (node (lf 55531042054213) (lf 1080963977670688812) (lf 55531042054213) (lf 55531042054213)) (node (lf 8929278100447367282850) (lf 801728703997820940) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3187075))) (node (node (node (lf 13221568645) (lf 3293509) (lf 13221568645) (lf 13221568645)) (node (lf 128104447402121) (lf 9371954879332323426328) (lf 128104447402121) (lf 128104447402121)) (node (lf 113813078204559) (lf 9150485886046581620800) (lf 113813078204559) (lf 113813078204559)) (node (lf 16040943819) (lf 93469226237994) (lf 16040943819) (lf 16040943819))) (node (node (lf 3020136461) (lf 3424633) (lf 3020136461) (lf 3020136461)) (node (lf 132504104607917) (lf 1117009263874179100) (lf 132504104607917) (lf 132504104607917)) (node (lf 1777863) (lf 950363986120392742) (lf 1777863) (lf 1777863)) (node (lf 132507191877809) (lf 12617859114) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 10268893319) (lf 13087604776) (lf 10268893319) (lf 10268893319)) (node (lf 1126003272882405530) (lf 9372080983420424912926) (lf 1126003272882405530) (lf 1126003272882405530)) (node (lf 1024093) (lf 1044923083607834632) (lf 1024093) (lf 1024093)) (lf 13872496542763149099064)) (node (node (lf 1008911880453079192) (lf 900803493189877784) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 13490512007) (lf 9298239971626505338924) (lf 13490512007) (lf 13490512007)) (node (lf 16443613413) (lf 846770197829599244) (lf 16443613413) (lf 16443613413)) (lf 3522833))) (node (node (node (lf 13355786375) (lf 3490127) (lf 13355786375) (lf 13355786375)) (node (lf 1342130965958639626) (lf 954855485616750620) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 6510223433) (lf 9298276011418640646208) (lf 6510223433) (lf 6510223433)) (node (lf 132507057873069) (lf 1310776) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 113260302033034) (lf 3408255) (lf 113260302033034) (lf 113260302033034)) (node (lf 1466515) (lf 8855193846986918133790) (lf 1466515) (lf 1466515)) (node (lf 6510288969) (lf 127557509644344) (lf 6510288969) (lf 6510288969)) (node (lf 9224480056519836713138) (lf 130853695766576) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 88520954929301) (lf 1490979) (lf 88520954929301) (lf 88520954929301)) (node (lf 12953575607) (lf 1135007172930797608) (lf 12953575607) (lf 12953575607)) (node (lf 12986944728738600517712) (lf 8560081958509419560968) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 17114816747)) (node (node (lf 10773348921001831055364) (lf 9371657641756916432920) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 128106595147973) (lf 136352327729216) (lf 128106595147973) (lf 128106595147973)) (node (lf 16040911047) (lf 7674701295563557027852) (lf 16040911047) (lf 16040911047)) (lf 3359007)))) (node (node (node (node (lf 1106053) (lf 3244331) (lf 1106053) (lf 1106053)) (node (lf 8486322021408760414342) (lf 123155503644696) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 7181295691) (lf 138553498501216) (lf 7181295691) (lf 7181295691)) (node (lf 136904835915977) (lf 9529917454) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 110512261111941) (lf 3195235) (lf 110512261111941) (lf 110512261111941)) (node (lf 103915460059301) (lf 16643981340) (lf 103915460059301) (lf 103915460059301)) (node (lf 942163) (lf 1044951121154342920) (lf 942163) (lf 942163)) (node (lf 140203907735783) (lf 8707628904894762926116) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 10403094675) (lf 1135014318682636312) (lf 10403094675) (lf 10403094675)) (node (lf 105015642841255) (lf 138549069316126) (lf 105015642841255) (lf 105015642841255)) (node (lf 680011) (lf 1062977069569114216) (lf 680011) (lf 680011)) (node (lf 16712114389) (lf 127556100358206) (lf 16712114389) (lf 16712114389))) (node (node (lf 1269899) (lf 16912449571) (lf 1269899) (lf 1269899)) (node (lf 869299194305052832) (lf 109962706092076) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 1925349) (lf 6493893502061884063756) (lf 1925349) (lf 1925349)) (lf 14093884496544902398014))) (node (node (node (lf 1409359877) (lf 3244351) (lf 1409359877) (lf 1409359877)) (node (lf 31338833158153) (lf 9150449835259330035736) (lf 31338833158153) (lf 31338833158153)) (node (lf 12249124504285802430476) (lf 1008916279908368456) (lf 12249124504285802430476) (lf 12249124504285802430476)) (node (lf 9150634525732254580904) (lf 96766955749396) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 10403045515) (lf 3408241) (lf 10403045515) (lf 10403045515)) (node (lf 35737416605737) (lf 927851479636181020) (lf 35737416605737) (lf 35737416605737)) (node (lf 729159) (lf 1044951121959649300) (lf 729159) (lf 729159)) (node (lf 62129722695729) (lf 846773498109362214) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 10268876933) (lf 774708756708950046) (lf 10268876933) (lf 10268876933)) (node (lf 1405189058262794264) (lf 9150485867354883948574) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 2056395) (lf 6493893499862860808200) (lf 2056395) (lf 2056395)) (lf 17114783975)) (node (node (lf 105014166282383) (lf 1116999922857476160) (lf 105014166282383) (lf 105014166282383)) (node (lf 125908377182341) (lf 8265042159511796252716) (lf 125908377182341) (lf 125908377182341)) (node (lf 7047258181) (lf 936836692819181580) (lf 7047258181) (lf 7047258181)) (lf 3318163))) (node (node (node (lf 11074183301) (lf 3424585) (lf 11074183301) (lf 11074183301)) (node (lf 128104984289417) (lf 10603446300) (lf 128104984289417) (lf 128104984289417)) (node (lf 8191291231262545068174) (lf 8855365002464456196160) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 9224444023324234301610) (lf 1062942981286101034) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 11543879818) (lf 3539321) (lf 11543879818) (lf 11543879818)) (node (lf 131953275011240) (lf 1117015860944044060) (lf 131953275011240) (lf 131953275011240)) (node (lf 2023635) (lf 116010288349232) (lf 2023635) (lf 2023635)) (node (lf 132506789224625) (lf 11811618864) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 10671546503) (lf 954870334661230632) (lf 10671546503) (lf 10671546503)) (node (lf 16980123837) (lf 109962437656616) (lf 16980123837) (lf 16980123837)) (node (lf 16980386013) (lf 6493992579054663139336) (lf 16980386013) (lf 16980386013)) (lf 1121531563521933528)) (node (node (lf 303139) (lf 1080947480969052184) (lf 303139) (lf 303139)) (node (lf 1646665) (lf 13825917006) (lf 1646665) (lf 1646665)) (node (lf 16443547813) (lf 846773496364531724) (lf 16443547813) (lf 16443547813)) (lf 3375385))) (node (node (node (lf 11208417415) (lf 3424597) (lf 11208417415) (lf 11208417415)) (node (lf 1053936882281627786) (lf 1144006672784883740) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 794705) (lf 8855365006862502707272) (lf 794705) (lf 794705)) (node (lf 139104396091565) (lf 882809991307231294) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 3288457229) (lf 3539327) (lf 3288457229) (lf 3288457229)) (node (lf 16308920467) (lf 94568603549726) (lf 16308920467) (lf 16308920467)) (node (lf 5973286937) (lf 116011631607876) (lf 5973286937) (lf 5973286937)) (node (lf 68727329415253) (lf 13959299128) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 720660063086346376) (lf 12886237248) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 140200686117047) (lf 8265006128515753967656) (lf 140200686117047) (lf 140200686117047)) (node (lf 1585320401457315920) (lf 882808890184990728) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 2072701)) (node (node (lf 125905692598437) (lf 7822176175558769311768) (lf 125905692598437) (lf 125905692598437)) (node (lf 128106595147913) (lf 131954818023496) (lf 128106595147913) (lf 128106595147913)) (node (lf 9076870068535266164902) (lf 8707800028486463782924) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3490079)))) (node (node (node (node (lf 1597573) (lf 3178801) (lf 1597573) (lf 1597573)) (node (lf 31338833174565) (lf 139648178307096) (lf 31338833174565) (lf 31338833174565)) (node (lf 1053955576127045770) (lf 139654083887216) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 132506789388489) (lf 7674701296663068655630) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 900812293645844612) (lf 3342691) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 130303739125901) (lf 109963377180700) (lf 130303739125901) (lf 130303739125901)) (node (lf 1728659) (lf 14161117196) (lf 1728659) (lf 1728659)) (node (lf 140203773452495) (lf 8707655926492527198244) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 46731190509587) (lf 1335324) (lf 46731190509587) (lf 46731190509587)) (node (lf 855784546461073558) (lf 1008906382693105694) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1007643) (lf 15839420524) (lf 1007643) (lf 1007643)) (node (lf 16443547861) (lf 129755526299716) (lf 16443547861) (lf 16443547861))) (node (node (lf 1279072873654468620) (lf 17046986878) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 106115489988768) (lf 131952938975276) (lf 106115489988768) (lf 106115489988768)) (node (lf 1925351) (lf 8707502790911056789516) (lf 1925351) (lf 1925351)) (lf 140204578889919))) (node (node (node (lf 2483134469) (lf 3440961) (lf 2483134469) (lf 2483134469)) (node (lf 57728186064937) (lf 9298059816646293913624) (lf 57728186064937) (lf 57728186064937)) (node (lf 100949364644900102929465358) (lf 1135030263614505056) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7315742763) (lf 792723705108496420) (lf 7315742763) (lf 7315742763))) (node (node (lf 7453250302387237781643) (lf 3506545) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 7583703085) (lf 1135017065582231580) (lf 7583703085) (lf 7583703085)) (node (lf 974931) (lf 1728672) (lf 974931) (lf 974931)) (node (lf 13577312605488510795824) (lf 1044926379994841126) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 954846693886673028) (lf 100066498166814) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 12819259563) (lf 9150539910550412492830) (lf 12819259563) (lf 12819259563)) (node (lf 1810525) (lf 720657313366704136) (lf 1810525) (lf 1810525)) (lf 2039929)) (node (node (lf 8191210140627843104910) (lf 1135030264486920288) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 8412670170696942895236) (lf 9371873825534146887724) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7315693605) (lf 10738565132) (lf 7315693605) (lf 7315693605)) (lf 3547567))) (node (node (node (lf 1105927) (lf 3391821) (lf 1105927) (lf 1105927)) (node (lf 1044928033423917192) (lf 927828389891653660) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 1712209) (lf 8855392024062220468288) (lf 1712209) (lf 1712209)) (node (lf 68726792478765) (lf 96767761121328) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 2080497675) (lf 3391869) (lf 2080497675) (lf 2080497675)) (node (lf 1466419) (lf 1144046255204073500) (lf 1466419) (lf 1466419)) (node (lf 1630359) (lf 14966718512) (lf 1630359) (lf 1630359)) (node (lf 1085498367919390896) (lf 12617908272) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 31337759301641) (lf 13087637548) (lf 31337759301641) (lf 31337759301641)) (node (lf 12953559213) (lf 131952670539816) (lf 12953559213) (lf 12953559213)) (node (lf 778319) (lf 6494001586253917896712) (lf 778319) (lf 778319)) (lf 8523849851)) (node (node (lf 1351843) (lf 6346391613663047041048) (lf 1351843) (lf 1351843)) (node (lf 57729259970569) (lf 16644489336) (lf 57729259970569) (lf 57729259970569)) (node (lf 7449944167) (lf 96766418878476) (lf 7449944167) (lf 7449944167)) (lf 3490073))) (node (node (node (lf 1677795335) (lf 3359063) (lf 1677795335) (lf 1677795335)) (node (lf 59926672416811) (lf 954857684640038940) (lf 59926672416811) (lf 59926672416811)) (node (lf 7583965257) (lf 8855446071655795523656) (lf 7583965257) (lf 7583965257)) (node (lf 1080994218402152620) (lf 1062963872007028816) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 5436219407) (lf 878294296514854936) (lf 5436219407) (lf 5436219407)) (node (lf 16443138213) (lf 8264916051025648255006) (lf 16443138213) (lf 16443138213)) (node (lf 16711885013) (lf 1540179) (lf 16711885013) (lf 16711885013)) (node (lf 68727329300565) (lf 936856487249707076) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 972865490711134344) (lf 13826023502) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 17114325151) (lf 7822320299542938452008) (lf 17114325151) (lf 17114325151)) (node (lf 8302034753247350751392) (lf 7674701293364533772296) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 1711436586065690716)) (node (node (lf 15369347237) (lf 819749700382326808) (lf 15369347237) (lf 15369347237)) (node (lf 128106595131529) (lf 116562057658446) (lf 128106595131529) (lf 128106595131529)) (node (lf 66528037642281) (lf 129751768203276) (lf 66528037642281) (lf 66528037642281)) (lf 3227941)))) (node (node (node (node (lf 1597575) (lf 3195187) (lf 1597575) (lf 1597575)) (node (lf 26940786663433) (lf 1008906382290452504) (lf 26940786663433) (lf 26940786663433)) (node (lf 5436383245) (lf 900825490804768832) (lf 5436383245) (lf 5436383245)) (node (lf 128108474212521) (lf 130851414065166) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 1138699) (lf 3309929) (lf 1138699) (lf 1138699)) (node (lf 130304007577741) (lf 139650191573020) (lf 130304007577741) (lf 130304007577741)) (node (lf 102762089264516544363790356) (lf 950363984509779982) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 1144046262788341966) (lf 1044938478649671716) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 10182728842672787832836) (lf 105564055535644) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 1107989974220062870) (lf 7600923336363444011038) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 2056413) (lf 720652915320127496) (lf 2056413) (lf 2056413)) (node (lf 8523800691) (lf 134154378182736) (lf 8523800691) (lf 8523800691))) (node (node (lf 10551960965571011592206) (lf 131954483052656) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1630403) (lf 900819992575541292) (lf 1630403) (lf 1630403)) (node (lf 1925315) (lf 81373255860236) (lf 1925315) (lf 1925315)) (lf 1148555359906676926))) (node (node (node (lf 4630814725) (lf 3547567) (lf 4630814725) (lf 4630814725)) (node (lf 92919941079177) (lf 8855392002071987912728) (lf 92919941079177) (lf 92919941079177)) (node (lf 114912858300559) (lf 7600959383852160712768) (lf 114912858300559) (lf 114912858300559)) (node (lf 16846266603) (lf 792724804620124198) (lf 16846266603) (lf 16846266603))) (node (node (lf 1946263557) (lf 3309941) (lf 1946263557) (lf 1946263557)) (node (lf 7583834161) (lf 1135020364117164060) (lf 7583834161) (lf 7583834161)) (node (lf 581655) (lf 1044951123033391140) (lf 581655) (lf 581655)) (node (lf 132507192107217) (lf 8560226090190170095654) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 2080563219) (lf 954870333990141982) (lf 2080563219) (lf 2080563219)) (node (lf 855787295240175770) (lf 9298167906335885885470) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 6510321693) (lf 792721504474628104) (lf 6510321693) (lf 6510321693)) (lf 13872496543863466164312)) (node (node (lf 123708011454623) (lf 774702701744455704) (lf 123708011454623) (lf 123708011454623)) (node (lf 6912811079) (lf 8855446056262632734764) (lf 6912811079) (lf 6912811079)) (node (lf 15906709733) (lf 7674584201973245181964) (lf 15906709733) (lf 15906709733)) (lf 3408145))) (node (node (node (lf 2617434119) (lf 3359055) (lf 2617434119) (lf 2617434119)) (node (lf 1342096881098178570) (lf 1144001175226662940) (lf 1342096881098178570) (lf 1342096881098178570)) (node (lf 53331750412361) (lf 8855446067257749012544) (lf 53331750412361) (lf 53331750412361)) (node (lf 7584194605) (lf 1098975076840013872) (lf 7584194605) (lf 7584194605))) (node (node (lf 113810124955783) (lf 3506557) (lf 113810124955783) (lf 113810124955783)) (node (lf 1378164161560985618) (lf 92369580261406) (lf 1378164161560985618) (lf 1378164161560985618)) (node (lf 6510288981) (lf 1062965522482430002) (lf 6510288981) (lf 6510288981)) (node (lf 111830139851395719213236274) (lf 8560226095687728234544) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 10330573028832560988180) (lf 107214598930476) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 1564735) (lf 864791195288076328) (lf 1564735) (lf 1564735)) (node (lf 1827023) (lf 792708304966385672) (lf 1827023) (lf 1827023)) (lf 16980599027)) (node (node (lf 1351717) (lf 7379409281792660979736) (lf 1351717) (lf 1351717)) (node (lf 99135754527523827993837576) (lf 113262583201856) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 16577798375) (lf 936852085981970444) (lf 16577798375) (lf 16577798375)) (lf 3440925))) (node (node (node (lf 4899282953) (lf 3375457) (lf 4899282953) (lf 4899282953)) (node (lf 26941055082509) (lf 1144008871808172060) (lf 26941055082509) (lf 26941055082509)) (node (lf 132506252353743) (lf 9372062995410194464846) (lf 132506252353743) (lf 132506252353743)) (node (lf 1957999) (lf 16375873652) (lf 1957999) (lf 1957999))) (node (node (lf 5436219401) (lf 10201096216) (lf 5436219401) (lf 5436219401)) (node (lf 16443220117) (lf 9371720695450234617886) (lf 16443220117) (lf 16443220117)) (node (lf 15101272217) (lf 1098994320306765886) (lf 15101272217) (lf 15101272217)) (node (lf 13724936103172250566740) (lf 13960183888) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 1946378259) (lf 14228676692) (lf 1946378259) (lf 1946378259)) (node (lf 35738356228145) (lf 9150539916047970631720) (lf 35738356228145) (lf 35738356228145)) (node (lf 843877) (lf 107761266884616) (lf 843877) (lf 843877)) (lf 1139548161054703836)) (node (node (lf 10847144904496058220550) (lf 9150359763266782461976) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 7969930299079227113608) (lf 139651802185806) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 108807751488355205487820840) (lf 765699907113009166) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3162407))))) (node (node (node (node (node (lf 90119) (lf 3326247) (lf 90119) (lf 90119)) (node (lf 819747502366670982) (lf 109961363914776) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 1663051) (lf 139652204838996) (lf 1663051) (lf 1663051)) (node (lf 136905372803303) (lf 7674638246268285353998) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 110512261111943) (lf 3514795) (lf 110512261111943) (lf 110512261111943)) (node (lf 97318390292645) (lf 14227767324) (lf 97318390292645) (lf 97318390292645)) (node (lf 1080987069898670280) (lf 116007603994632) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 13503521126143666995278) (lf 91270471270436) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 1225023082331209736) (lf 900809545872900120) (lf 1225023082331209736) (lf 1225023082331209736)) (node (lf 134152365310100) (lf 123155906297886) (lf 134152365310100) (lf 134152365310100)) (node (lf 761931) (lf 1098994320709419076) (lf 761931) (lf 761931)) (node (lf 139104933028053) (lf 16376103028) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 10671579275) (lf 16107044931) (lf 10671579275) (lf 10671579275)) (node (lf 106115691421873) (lf 9298239969427482083368) (lf 106115691421873) (lf 106115691421873)) (node (lf 942187) (lf 130851011411976) (lf 942187) (lf 942187)) (lf 1139544861982818492))) (node (node (node (lf 1597587) (lf 3211577) (lf 1597587) (lf 1597587)) (node (lf 31339370061861) (lf 7600923333064909127704) (lf 31339370061861) (lf 31339370061861)) (node (lf 12249124497688330010636) (lf 1144019870683217984) (lf 12249124497688330010636) (lf 12249124497688330010636)) (node (lf 9150666052579048063176) (lf 87970862792724) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 10403029131) (lf 3285391) (lf 10403029131) (lf 10403029131)) (node (lf 8707709974640019669132) (lf 1116998268757737500) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 9003002018649834406036) (lf 116008409301012) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 62129856946225) (lf 114360215797796) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 10182981046451145187332) (lf 138551552344092) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 66524279021593) (lf 9371810767442782191646) (lf 66524279021593) (lf 66524279021593)) (node (lf 1728715) (lf 7674476113383164837896) (lf 1728715) (lf 1728715)) (lf 16712130743)) (node (node (lf 105014166282395) (lf 954868685058244672) (lf 105014166282395) (lf 105014166282395)) (node (lf 97926681115941660810297348) (lf 1116992774689718316) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1876069) (lf 87970325921804) (lf 1876069) (lf 1876069)) (lf 3252619))) (node (node (node (lf 10000375941) (lf 3342661) (lf 10000375941) (lf 10000375941)) (node (lf 97318121808009) (lf 9372080980121890029592) (lf 97318121808009) (lf 97318121808009)) (node (lf 131405532717199) (lf 9298059838636526469184) (lf 131405532717199) (lf 131405532717199)) (node (lf 16040943787) (lf 103365502828586) (lf 16040943787) (lf 16040943787))) (node (node (lf 94567463469188) (lf 3449251) (lf 94567463469188) (lf 94567463469188)) (node (lf 132504104607913) (lf 1135023662652096540) (lf 132504104607913) (lf 132504104607913)) (node (lf 2023641) (lf 1062965521677123622) (lf 2023641) (lf 2023641)) (node (lf 132507057856721) (lf 97868346441776) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 12282175639) (lf 107214598897704) (lf 12282175639) (lf 12282175639)) (node (lf 1126004372394033306) (lf 94569274638376) (lf 1126004372394033306) (lf 1126004372394033306)) (node (lf 761885) (lf 1098966279136378888) (lf 761885) (lf 761885)) (lf 1121531563521933528)) (node (node (lf 123158188531870) (lf 927825091356753944) (lf 123158188531870) (lf 123158188531870)) (node (lf 15503843527) (lf 9372062976718496792620) (lf 15503843527) (lf 15503843527)) (node (lf 15906676933) (lf 8707628891700623392780) (lf 15906676933) (lf 15906676933)) (lf 3178773))) (node (node (node (lf 10134610055) (lf 3539279) (lf 10134610055) (lf 10134610055)) (node (lf 11611234443) (lf 1008898681950502940) (lf 11611234443) (lf 11611234443)) (node (lf 7583965257) (lf 9372062987713613070400) (lf 7583965257) (lf 7583965257)) (node (lf 139104127639725) (lf 104466222415934) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 113260302033030) (lf 3441023) (lf 113260302033030) (lf 113260302033030)) (node (lf 1990835) (lf 9150341752166807830558) (lf 1990835) (lf 1990835)) (node (lf 8120967257) (lf 129756532932664) (lf 8120967257) (lf 8120967257)) (node (lf 2007157) (lf 103366038847538) (lf 2007157) (lf 2007157))) (node (node (lf 88520954929289) (lf 1491107) (lf 88520954929289) (lf 88520954929289)) (node (lf 12953575583) (lf 1144014372185554984) (lf 12953575583) (lf 12953575583)) (node (lf 12986944728738600517712) (lf 96766150443016) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 2089211)) (node (node (lf 10773348923200854310916) (lf 92369177608216) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 110514274869385) (lf 138551351017536) (lf 110514274869385) (lf 110514274869385)) (node (lf 16040911015) (lf 104463000387596) (lf 16040911015) (lf 16040911015)) (lf 3408159)))) (node (node (node (node (lf 1138821) (lf 3260715) (lf 1138821) (lf 1138821)) (node (lf 1035927981061849222) (lf 131951596797976) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 5302214667) (lf 139653010145376) (lf 5302214667) (lf 5302214667)) (node (lf 136904835915945) (lf 882808890587643918) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 110512261243017) (lf 3228003) (lf 110512261243017) (lf 110512261243017)) (node (lf 95119232770189) (lf 16912449564) (lf 95119232770189) (lf 95119232770189)) (node (lf 1745107) (lf 1062965519663857672) (lf 1745107) (lf 1745107)) (node (lf 132507192058063) (lf 792723698129174564) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 12013707411) (lf 1144003925751349272) (lf 12013707411) (lf 12013707411)) (node (lf 105015642841239) (lf 139648580960286) (lf 105015642841239) (lf 105015642841239)) (node (lf 679963) (lf 15570985064) (lf 679963) (lf 679963)) (node (lf 139104664461525) (lf 130854635290686) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 1279038238836817932) (lf 16912769148) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 106115624304816) (lf 113261241024556) (lf 106115624304816) (lf 106115624304816)) (node (lf 1990885) (lf 846754804666581004) (lf 1990885) (lf 1990885)) (lf 14093884496544365527102))) (node (node (node (lf 2483101701) (lf 3350935) (lf 2483101701) (lf 2483101701)) (node (lf 57728185999397) (lf 9298023787849274884120) (lf 57728185999397) (lf 57728185999397)) (node (lf 1695823) (lf 1144024268729729096) (lf 1695823) (lf 1695823)) (node (lf 9150666052579047833768) (lf 12617678868) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 11476787339) (lf 3441009) (lf 11476787339) (lf 11476787339)) (node (lf 3288703017) (lf 954873077803057180) (lf 3288703017) (lf 3288703017)) (node (lf 974937) (lf 1062965520469164052) (lf 974937) (lf 974937)) (node (lf 62129722499121) (lf 7674638259462424887334) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 117108257235077) (lf 878296495940796446) (lf 117108257235077) (lf 117108257235077)) (node (lf 12819341483) (lf 9298059819944828796958) (lf 12819341483) (lf 12819341483)) (node (lf 1663131) (lf 846754804398145544) (lf 1663131) (lf 1663131)) (lf 17114783927)) (node (node (lf 105014031999119) (lf 1144019866924613667) (lf 105014031999119) (lf 105014031999119)) (node (lf 1026937276696404162) (lf 8855337969871575646252) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 7047258149) (lf 1044923083876270092) (lf 7047258149) (lf 7047258149)) (lf 3326211))) (node (node (node (lf 13221666949) (lf 3457353) (lf 13221666949) (lf 13221666949)) (node (lf 792726454291169416) (lf 100066161573916) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 8781650092566125297806) (lf 9150512907644345892928) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1941613) (lf 1098971778305130538) (lf 1941613) (lf 1941613))) (node (node (lf 94567463469188) (lf 3187075) (lf 94567463469188) (lf 94567463469188)) (node (lf 131954281685164) (lf 1135030259721961500) (lf 131954281685164) (lf 131954281685164)) (node (lf 1728663) (lf 116011094638640) (lf 1728663) (lf 1728663)) (node (lf 1085498367919587536) (lf 882808892869345328) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 12282224791) (lf 1080956277062393896) (lf 12282224791) (lf 12282224791)) (node (lf 1548461) (lf 113260972589096) (lf 1548461) (lf 1548461)) (node (lf 16980353237) (lf 738665109437841416) (lf 16980353237) (lf 16980353237)) (lf 136905708339416)) (node (node (lf 319523) (lf 1116976278524887064) (lf 319523) (lf 319523)) (node (lf 57729259987013) (lf 14228570196) (lf 57729259987013) (lf 57729259987013)) (node (lf 15369543845) (lf 7010555458514021908492) (lf 15369543845) (lf 15369543845)) (lf 3408153))) (node (node (node (lf 13356032135) (lf 3473749) (lf 13356032135) (lf 13356032135)) (node (lf 1417261) (lf 11543085084) (lf 1417261) (lf 1417261)) (node (lf 925777) (lf 8855392028460266979400) (lf 925777) (lf 925777)) (node (lf 139104127590573) (lf 12751994942) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 5435940877) (lf 89620398440472) (lf 5435940877) (lf 5435940877)) (node (lf 12685041829) (lf 819749700784979998) (lf 12685041829) (lf 12685041829)) (node (lf 8120901657) (lf 116012436914256) (lf 8120901657) (lf 8120901657)) (node (lf 68727597867109) (lf 15570108472) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 7969714099905612644488) (lf 13087801408) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 140200686117023) (lf 8855301938875533361192) (lf 140200686117023) (lf 140200686117023)) (node (lf 123709890896033) (lf 936852085713534984) (lf 123709890896033) (lf 123709890896033)) (lf 14020088513050675347548)) (node (node (lf 11342749829) (lf 8264898033328603856920) (lf 11342749829) (lf 11342749829)) (node (lf 119311039013061) (lf 136352864600136) (lf 119311039013061) (lf 119311039013061)) (node (lf 1908841) (lf 114358605185036) (lf 1908841) (lf 1908841)) (lf 3522847)))) (node (node (node (node (lf 1138823) (lf 3211569) (lf 1138823) (lf 1138823)) (node (lf 22542605918217) (lf 864791194214334488) (lf 22542605918217) (lf 22542605918217)) (node (lf 7315480645) (lf 138555109113976) (lf 7315480645) (lf 7315480645)) (node (lf 132506789388457) (lf 8781505941087655018510) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 7379454317793297612932) (lf 3178857) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 97318390243469) (lf 113261912113180) (lf 97318390243469) (lf 97318390243469)) (node (lf 1744981) (lf 950340894765252622) (lf 1744981) (lf 1744981)) (node (lf 1144046262788374758) (lf 96768029491236) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 15944596496389) (lf 1597468) (lf 15944596496389) (lf 15944596496389)) (node (lf 1107989974220161190) (lf 1135007172259708958) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 104576584825608356753915930) (lf 15973638254) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 9298276040563618513108) (lf 134153572876356) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 10478164980977407000588) (lf 17047249022) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 565315) (lf 136350985551916) (lf 565315) (lf 565315)) (node (lf 1990887) (lf 9002650696090946486284) (lf 1990887) (lf 1990887)) (lf 140204310388927))) (node (node (node (lf 4630618117) (lf 3473729) (lf 4630618117) (lf 4630618117)) (node (lf 57727649128457) (lf 9371846792941266337816) (lf 57727649128457) (lf 57727649128457)) (node (lf 100949364644900102929432590) (lf 1144037462869262432) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 7449960491) (lf 855774099891798052) (lf 7449960491) (lf 7449960491))) (node (node (lf 1155085) (lf 3391859) (lf 1155085) (lf 1155085)) (node (lf 4362477609) (lf 1144024264971190300) (lf 4362477609) (lf 4362477609)) (node (lf 679959) (lf 1826976) (lf 679959) (lf 679959)) (node (lf 13577312605488242360368) (lf 11140530214) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 1237015) (lf 864780749256523806) (lf 1237015) (lf 1237015)) (node (lf 12819194011) (lf 9298113863140357341214) (lf 12819194011) (lf 12819194011)) (node (lf 6510321749) (lf 738678308946083848) (lf 6510321749) (lf 6510321749)) (lf 66528440295481)) (node (node (lf 8191210140077751713934) (lf 1144037463741677664) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1026937276495052932) (lf 8265096202707324796972) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7852564549) (lf 6272631652368769122316) (lf 7852564549) (lf 7852564549)) (lf 3178761))) (node (node (node (lf 1006706695) (lf 3440973) (lf 1006706695) (lf 1006706695)) (node (lf 1044931881915957384) (lf 954849988058529820) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 5436465225) (lf 9150539929242110165056) (lf 5436465225) (lf 5436465225)) (node (lf 68727060930661) (lf 103365905481776) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 2080497671) (lf 3416479) (lf 2080497671) (lf 2080497671)) (node (lf 168228701880338) (lf 1135043453861691420) (lf 168228701880338) (lf 168228701880338)) (node (lf 2023575) (lf 116011094655026) (lf 2023575) (lf 2023575)) (node (lf 1085498367650955440) (lf 7674701315354766327856) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 31337759285257) (lf 100067101212707) (lf 31337759285257) (lf 31337759285257)) (node (lf 16980123837) (lf 136350717116456) (lf 16980123837) (lf 16980123837)) (node (lf 1040479) (lf 747672308692598792) (lf 1040479) (lf 1040479)) (lf 8523833459)) (node (node (lf 1368227) (lf 86871619387416) (lf 1368227) (lf 1368227)) (node (lf 57729796874249) (lf 16912924796) (lf 57729796874249) (lf 57729796874249)) (node (lf 7047274535) (lf 97865930522636) (lf 7047274535) (lf 7047274535)) (lf 3522841))) (node (node (node (lf 1677795333) (lf 3424599) (lf 1677795333) (lf 1677795333)) (node (lf 24741897609229) (lf 1008900880973791260) (lf 24741897609229) (lf 24741897609229)) (node (lf 7584096337) (lf 9371900865823608832078) (lf 7584096337) (lf 7584096337)) (node (lf 1135039063399415980) (lf 1071971071261786192) (lf 1135039063399415980) (lf 1135039063399415980))) (node (node (lf 3288440841) (lf 774708756306296856) (lf 3288440841) (lf 3288440841)) (node (lf 16443138197) (lf 8855211861385427648542) (lf 16443138197) (lf 16443138197)) (node (lf 14564368537) (lf 1728700) (lf 14564368537) (lf 14564368537)) (node (lf 13724936103172250681444) (lf 1044942878306795588) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 972865490711117960) (lf 14227767331) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 140200551833759) (lf 9298059825442386935848) (lf 140200551833759) (lf 140200551833759)) (node (lf 1013431976714764448) (lf 104462731952136) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 1711436585663037532)) (node (node (lf 8412490009117514285188) (lf 7379472332187444281368) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 128107668971721) (lf 123159127523406) (lf 128107668971721) (lf 128107668971721)) (node (lf 62129453998121) (lf 130851279847436) (lf 62129453998121) (lf 62129453998121)) (lf 3260709)))) (node (node (node (node (lf 1204363) (lf 3227955) (lf 1204363) (lf 1204363)) (node (lf 57727649128487) (lf 1116992773347541016) (lf 57727649128487) (lf 57727649128487)) (node (lf 7315529741) (lf 927847088569040960) (lf 7315529741) (lf 7315529741)) (node (lf 136905372803273) (lf 738678309751390228) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 1006739467) (lf 3342697) (lf 1006739467) (lf 1006739467)) (node (lf 130303739076749) (lf 900825483422728220) (lf 130303739076749) (lf 130303739076749)) (node (lf 102762974726248130400632852) (lf 1062965520066510862) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1144045712696983758) (lf 1062952877159186468) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 83418980732527781374738436) (lf 116559171977244) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 9076653868811560468630) (lf 7822284265248361283614) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1810587) (lf 6493884492663606050824) (lf 1810587) (lf 1810587)) (lf 8523800679)) (node (node (lf 10551960982613777399830) (lf 136352529563768) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1663171) (lf 927841590339813420) (lf 1663171) (lf 1663171)) (node (lf 1925283) (lf 738678309214519308) (lf 1925283) (lf 1925283)) (lf 1148553160883421374))) (node (node (node (lf 9463472261) (lf 3178821) (lf 9463472261) (lf 9463472261)) (node (lf 128104447402149) (lf 9298113859841822457880) (lf 128104447402149) (lf 128104447402149)) (node (lf 131405666967751) (lf 7822320312737077985344) (lf 131405666967751) (lf 131405666967751)) (node (lf 15906726091) (lf 91270202982438) (lf 15906726091) (lf 15906726091))) (node (node (lf 3020136461) (lf 3252619) (lf 3020136461) (lf 3020136461)) (node (lf 11216124835161333661736) (lf 1144027563506122780) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 974871) (lf 1062965521542905892) (lf 974871) (lf 974871)) (node (lf 132507192107185) (lf 846773498377797674) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 2080563207) (lf 1144003926154002462) (lf 2080563207) (lf 2080563207)) (node (lf 1126004373065187498) (lf 9371954882630858309662) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 761941) (lf 87970057486344) (lf 761941) (lf 761941)) (lf 13872496543863466164280)) (node (node (lf 123708011454617) (lf 10200776728) (lf 123708011454617) (lf 123708011454617)) (node (lf 4899528711) (lf 9150593961442522431532) (lf 4899528711) (lf 4899528711)) (node (lf 16443580645) (lf 8707601870102859120652) (lf 16443580645) (lf 16443580645)) (lf 3440913))) (node (node (node (lf 9597689991) (lf 3408207) (lf 9597689991) (lf 9597689991)) (node (lf 1342130966025822242) (lf 11274616860) (lf 1342130966025822242) (lf 1342130966025822242)) (node (lf 5436465225) (lf 9150666030031676768320) (lf 5436465225) (lf 5436465225)) (node (lf 8389500973) (lf 11812470832) (lf 8389500973) (lf 8389500973))) (node (node (lf 86871016292486) (lf 3539325) (lf 86871016292486) (lf 86871016292486)) (node (lf 1499315) (lf 819747501761691678) (lf 1499315) (lf 1499315)) (node (lf 5973385289) (lf 14161428530) (lf 5973385289) (lf 5973385289)) (node (lf 16577896691) (lf 114361021104176) (lf 16577896691) (lf 16577896691))) (node (node (lf 84628054252196339615170568) (lf 1008900885470511148) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 69823350956063) (lf 900819992307105832) (lf 69823350956063) (lf 69823350956063)) (node (lf 2089183) (lf 846773496096096264) (lf 2089183) (lf 2089183)) (lf 16980599019)) (node (node (lf 10773096719422698307588) (lf 7822131139562495524888) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 99135754527527676485877768) (lf 116561118134336) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 15638257863) (lf 1044938477039058956) (lf 15638257863) (lf 15638257863)) (lf 3473693))) (node (node (node (lf 40134926082057) (lf 3408225) (lf 40134926082057) (lf 40134926082057)) (node (lf 59926672416805) (lf 1490972) (lf 59926672416805) (lf 59926672416805)) (node (lf 132506252353737) (lf 9372081013107238862932) (lf 132506252353737) (lf 132506252353737)) (node (lf 69826572574827) (lf 6494001601647080685604) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 1225005487863463944) (lf 13087473688) (lf 1225005487863463944) (lf 1225005487863463944)) (node (lf 16443023509) (lf 12215107614) (lf 16443023509) (lf 16443023509)) (node (lf 16711885001) (lf 14161526846) (lf 16711885001) (lf 16711885001)) (node (lf 139104933028083) (lf 1062977068025610344) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1946378251) (lf 15033720928) (lf 1946378251) (lf 1946378251)) (node (lf 175926223028280) (lf 9298113868637915480104) (lf 175926223028280) (lf 175926223028280)) (node (lf 876645) (lf 8560226073697495678984) (lf 876645) (lf 876645)) (lf 1139548161054703804)) (node (node (lf 10847144904496058220550) (lf 9297933715856727310360) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 8560226109437932765320) (lf 123159530176596) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 108807456308923179341512744) (lf 792721504877281294) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3211559))))))
set_option maxRecDepth 524288 in
private def p33579 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1d9c1ba87a0a133123c2535097891e128a84ac88711093f9e31d86bb1fcd424e0c990918fb61f3a806c17b027240340cf409b9e76057204cc099001a026a847c54d0f01409e30990269ed3176c2de8f68a11b0334845c0c11bc542262588568a10f17bc3a750858e021c2c2d25083823240b6245902ca1030b7c19e507f85be0d0283ec6890d1a169283dc50302e140de2ab9036a0f3238c43e50378ad221f447187e511c240da82cc55720b140e62a49038a07b138c245903ca0ef3ca483ac37f20e72214838c887107141be27f861f0e9d40fe81f886aa0db21f4835c8e311c1411624586e7208941a60758190a0cf1c9c832c14f20c70b7c18c506190fa3ca282fc371029e3caa81cc35f207141763c688e111c6416e418837ea0b314ec807904111aa12bc46b887f0ad1415e2ad902ea0ab0f0420150539eaa1dca828c8d711a9413e438888711ba1dca826c0c10cb236c2825c3e1209321ac425c8d7109521b6463886ca08f122c26e9045893e410e7b18f28a083155c3aa900f0f1a235481fc8d711c940f624f815d207721ac46b87cea073155c3aa900f11aa235c3f388e5206f067c25f878ca06b1d9c39190338abe0da43cd503190d6235c3f3502f89f6406a816c49f10da231c3ee8192a057050c0b850298bb61e627aacf5511a9409e391855f0c0e16943b286890f3140960a38170a0471b9c3b95021910e1fb280fc35d033d40767ab81928fb7235c3ed501b8a9a15da80cc885110e232a80bc37f202b1f94809c8e3106140460a3872f0631403e3aa8772a01b064c805c7e511c61f62804c1431e5519ee2ad867aa00f1c8c802c70d09ea1d2a0f1c03d03c5400e19284ef02c140062098f429fff02a47c94ffd8bd617a426c4ffb8c8e1a5a7fcc7671fef1cbc3cd4ff58b3e1654031820a9fe7011c0674ff191963fbe44387d49fdb02a40634feb8fae1fc27f4c5bd0c513f9e2de86749f9f17647e74fbd8bc23ef23bdc77b0b8a19e27f2c5e70d2d3f8e2ed825481a317143c040cd819a003c0684fe189fe13627ccc5e70c8e3e641074fdf89ae05ca7eec63704c13f6e2f0824311453f6606f806709b13df626284c71ef93f5e2ed869684c3028c1304fd58a96129a7e9c7271fa313fc312874c9f9f073410a81fa9f9b02bc1364fcb8a9e1e027e4c8090fe13f1e00680de908b21ec4224fc58ffa1fc2330c6a30cc13f0e1cb8499074d20063f98801057d198631986609f831a843384f698d7618aa3a8c04f1ed11d263a484c70ea1226e45f889a9f7f06340c580289f7b01a41074fbb901a1e9c0fe47a38f46002a7dcc18b06813ede0e782d8917b172433948bb8d5217f240dc7c70faf233c40d47b58f6a1f5a450c7ad11791dfe3bf851d0f0d0ede1cd83b69087176c314483f9086229c45d47a58cc20afc40088a085b7042c36d81d3107e1e9440d82da914701a4105480191a2205a3d8c7b111451ff646787fc8f4f1e9c4004fb59f6a18d440888958b121ec444a45e5873a01ac22485e507953ed631a825e9f6719c47d8c63d0c7e14ca7d7c2bf1f5b1ff446788149f57169401482050b4a00a43988fa982a20c727d3c0a104e609727d2c7ff101723444054f9b847607547d181f70b1616347cd4fa3801a003c105859504d93e86320826c9043042c16b47a98f5220827cfc81b119e20927cec39b00a2173c1d947cb82461eb63d687ca9013233c404481d8c8219d2202c8d1103900260e98223080a002416d4f9b84163e6600b826c908322fc4204f9783aa01442e781f68feb22fc3fa488f8f4e223c2c44f95815e3e4e323826c8cf7152c27885748cef19dc2c6867a83fb074402d81fc9f231eec7c7c8e30fc9039e2e3877c81cb039400b80e698db11a4237845b18d927a6191832513d13e361938a169e2f36241ea8f169f1701642024f898c4e09242de82a69f0f02cc2994f858dc216fc38b4d899ad61ce46c44f838b4a1a3c33a4f818e361d0c7bfc383118a231c41a4f7d8ab615c43cc852d089518c6459884e8c5f18c42c5862e9ef70af45074f798ab6123c27884d89eef087c1098d509eeb156c27d85769e8b15747a24f7381520a240634f718c8e1a627b7c7970d351926324826c9edb0d147b5c76b0ed2169279acf35036e061c01443c587860f1410744058bae07fa1ffc405098a0ffa7b4c39b0942172c1db46438c8a190c2994f678a0205ca7b2c50102e93d8e43f860591ae21aa301c6050afa180a05ac18701693d862a1849d1ebf06447aec86d1eb7231c3ee4f598a7a06442b38f578fb63d5646b887e9ea710242124f518826114a7a7c1d503ae0952432c55f09b21e5429947b38f6621927a6c4f90ab611e47a1851b0ae53d2e27c847907823d0c7a384030822176c31186969e9304c40b944b9897e12e43c64f478ab611e47a2c3c108a13d0e1e0855b08f211327a0c7670f393cfe3b087848d3b35546ae82231ac91a6e34e85950d353cf60b08f3b8fca238c3e64f398a0605d219fc78d0fda221c47541778c9614ca0b6c177099205b219ec33f0a620cf279bc5d50c6e1a1a79ac149030a06da799c5bf0c4d3cc615e846f1e5f03040814f2d8cce19bc2d24f2b831206ca794c55309ba14dc2b44f278a7211b42124f258aa611dc274856c9e4714e42a9856588da13a42b240ab814e02ac2994f21839a078a78fc0470191) (ReplayFast.packedGroup 6 0x44d41918ecc975f443c5d785f91d95443e2fa8ee0a1a7036406082c901ca3632865d13d020a42ce42688c70f7d372e5c58b47056e033406082c91b9542c60608106a05b21743dd4bc18a8e443a4afc6b9118a231c457488585763b82253d12902f62d1c8ae8b8b110a257c4fd832102722f043f288e30f9a1f6481684db09c62edc24787070a8e129a5e0c17b0ab2067c5d1835f21f62f02816d0d302ba2edc0898f3b89ea42ca4afc88522ba257c26e84e913f2153c8a7495f968e44a48ae8b8b110a15644af90fb1e7628041a8870905be0c8409c8305022642aa79dc7270a7a05ec2ac876106be15a48b3887d11ee238c1a8870905be1f941818305033e013409b81f70636162c2e4820b0f0a00642a7813492bf44a45c5888512be05ec8ae8b470e121d845d5912f06ba256427f8559173a27d403f832102723cec0b0495f86be459c4fa4885a2ba22144af835121622e8a5d0c543205922168ae85030e1242f48ae888509ba1c2428190cb174144b6281874a910b45748948b8b168e2214384835105be42c486ec1d50605221628187090ec20d448658ba1110a25765d589598e461d2a442c53d0ab225644ae912b174a15a444088c7109a221444388b510fe235c42a887d11c623843f282b902f60d7c81b819f0342144409b84bd097e034c3c8867d0d062e7c2ae912d22d6134c229851b0f0a193c86e516b92b225748958ba50e9a17bc8b5512d88aa11c4896516b8aba1ae432787850a3213641e08b9d22d30e8c1ec5153809a04d2892c30322a60c12886c35f0e360c8c2ac813909de449488647ab801621ec3d5501186e640428aed15d172d459e29e817b215f156485751658e26432a7c9c1d91f25458e2de85a4a2c304e40ae501f8ab2407a8aed1291716066c0e3915ca03f1c6425f901f0631457e35d877ea2bb2d1c1918e64a2b701e40b044a78a9e129c0898192a2b30b7c18150fb8abe43ea8abc2391aa545562458113093d454e02681f6a2971f6c3de5129a252452c57651378a8e44da438c88710e1454606680c11ba91f1641e87c4a29715348a7914a90bb238c42e514f8ec20d443848780a2972e2c0c48b4722960c8c5d38371229b1d841a8907ea2972d1c5c582b705923b328a4c03f018d451e2a68fa18ab606ec27e857682c707647d0415982c612c40ac51458a2a14240c9514382ba45068548834a167123c85944ad88c214f42a98409227e1eec3e088e3116621744418433095a159a894c351225144fe060845b020544f62fc84eb00fa0eec22f83dea27720ec1c25139856e0e12458c8b3116144de0608198a267132426b874aa25344a48998aeca0230b7c80851238aa6448a899c76106ea06241a081db1f2a2e22897c55f0e461e6a7cac72f1f2a426a894d129225e2bb2858c5030e4e0b7c3848305060642c43a6512b8efe44ac3a550b38e0e42ca897d12f17122e5c3b0818906860d040ed911705d244cc0a78727063944d615c8b94a26702bc0348fa311461664014513189c6434a897c3711711432e247854f219544b67a28b9c8d3b3ac411c869ca25719a433190a6a2532e6c5c58b470aae2e4c15b8323219e449e442888710720e12892c8e3106223043e683830e8608dc0b05123a0e6433a79dcf3b033d448608c8192a02f156480b511f891e432a46ac741062f0c5c46a511da0a220ca7cac76706e606247ca9116867f155c19f4f5b82b6151c84947d18fa23d6c0c8511ba1e21d0282ec55720b943f6245811921f94466099812b0051445e2b0814f031206da88ac4d509a60c62889c113060944462a78784a21f03040c8506d8aa614ec3aa906ca21b1f94470819f0a2a1e32879c54121e5442e7f887409ff30d942ad8ff8862f235c4614315862a135c18b51098fc2221c46e50f38eaa1c6c24584e10de243ca883c543023204e481e50bfa17e1cf219fc33f033d441639790d6a207051c27b8170a1af157c86b51018a3a147c1a050ff891643f6378849ea0bf158482f50fb86e63fe280ac19f202a0e0a87cc44301c9404e8098380a1ef03b41c050f586e6418a879c49f10d621c446b88871186239446e873d0f161a8c3b750f18c0a230a877c71b208143b624583a3093543ae4618740a1d341ac460487591c621d426050e78e521cb42d25073a0e60e0a872c55b08fe13e42b9483b907a20ea871c8e910c722cc43150e182321bc481e50df8cb243760608428a1b73c9c86cc5130329435e3ad879aa1ab01ec0b04fcb8e263f2a690c07b1a41434e08c815ca1a303046da50cf89ce14f42b4506d8f1a41b42b44f959f2a0d0a866c56106ea3caa865c131094d432627585f30e85431e16f831aa18b124c29950c38bc218aa860c0ab005142fe25d83dea17b1c9c3a550a3869a428a448c8290b12229c44850bb897a056a85cc07b02b542d62b090b4a16f13942398566a16b0d9c79550b38a9e129a2b2c53d0ac94226418883911c6221c3f288852112067a858c5c3025a07da7eac48f1fa942be2b281391112067c3f7c83d0fdd42b62988780a15714f4274856502ba2204854c8c70fa1429e39287210b49405e80b819ea14b1534851c7610f014286418883911c6221c3f28885033e142c2b45013a026238284fc55f06de06cc298879aa0f341e43f2509d8eca1d8c2d2507189261d8c37247ed8fda41c41c0509b8abe)) (q (ReplayFast.packedGroup 6 0x10028dcc8d90ee546de1708110a36b172c1d951b3a1e2126a875c4e30de2150424f903d0c0a12fc87551b1881210ca8d7c513086546b60a48110a357179c10751a986ba06da8d3c4ab1f3a0c2a8d2c64f0efd21de3d58876a34717041d951a189de046487e919fa076056a7d4c2011f5146768ce873c8f471e8c3e3519d89760f628cdc75b0f3146662048430a32f0b7c18a518789a61d32867d097213204cc1d950b7809e0eca855c5c1075d4286393874ca1130f041fd50838dce1dba823c041008a1292817c15100ca1362806c11309513fde2a585729f6b052c0144fa790ba214a7c4cf890c5d3e8e2aa91869f0718ec7c14f9983a23ed27c6c5030fa53e2e22f902e8aa7154c8554f778aa642827b0c55920193d662a190829e93154c8444f358ac23cd246bc48b1ec123462a98f58919f137c7fb48c78a6e411a462c553216d078e2dd81e2916f152480748b38aa6433a330c5a90cc109860e78260915307647cc48a786463e32452c21d1eed20860e98820913f08947c5489383a23e9a446c1d91f45221e27b8f48834315640d041f9839e07e22b6c5530ad90b660e982d885bb074c16e42d783a60b5a0fdc1cf03f509760e8825c84c70744131425f83a2097a132c1d104c90e9e1cb83a683c307340f041e7839a079a219c5550865127e245849e8937122c24d456b8aa615aa3c6c5570f1906762ac819c834715640d1478f8aae1e3a3c5c5570f151e4e2ab87928873155421c44378aaa10da218c555086110d62aa843483cb07340f241df839a077a3e1c8870f851f8644387e08f5f23443d747f391a21fca42cc8b310b1204e45988128f8322cc3e044c1918e1302445c8c711891b7646b86dc8a2f235c28b485591ae2152417c82f115121ee417889e908f20bc42347b990f61ee2414c8a710511f2645387c88b13233c2c447a3919e1e8a43cc8cf11491b7645b86dc8b13222c2c44877912616223d7c88d0b11145e43c8516898321dc260400b8f5e002a8cac5d703ff073c0ff419f8ab2067a2b3c5530acd464e0a181b28f23155c3c850298abe40a2883c503220d406e2af901a9f7b075c7de4fdd83a23f727e6c1d91f99228e0eb88a29fff07647ff43c583ae0f128c8c5e71ee119260ec86489e83157c7a04f518aba3d421d7c39b075d0ed61cd83b48dcb124c3724111892a04420fbc1d503ed08360eb820c841f075c10745798ab615e22bbc55b0aed15d62ad85748ae7156c2b9420b83ae082a104c1d70411081e0eb82068957123c25544a5891e1292254c48f095110561cf841487630e6c1d843b387360eca226c55d089915ee2ad857a87970e741e5426d83b209b2227c55d089d112e2ae844a88a3157422844538aba114a3d0c55f0f411e662af87988f3b157c3ce518f828e3ce20d8c56103613cae2b08f2a836715840d941b58ac206d23cdc55f0f351e7e2af879ea22f0dc488b518d8eb644ba882c36d220941c639490709fb7075c7ed4f9b850e3e6a7fbc4691fed462e2f78748836f15840db5189878613628c3c19d0a2610ca73dc6591cf5461627f861f0e8d460e8748740a30316fc38b85970c5140a63969028894717e425147878cd21c443c3517f86e2053c18c50878e4e421a8bec8dd10b7221c42d517790e22372425c3bb1ea60f6c4258854909f170c31547d5828e05ca3e9c7230e961d3c38090268acb154c2b244a3891e01fc277832722ee12fc25d81610fa61f544598887109e232c1ee874507421b9c25150fd89de152487e517b828643322b4c5530ad145e618b8772a2ef123c27783270bf245dc3a184bd1192232c4598887109e1f541ee81590742044c252517789de0c9c03f85f91fe305847f88742a2eb06ec82f50098ab606ec804517391861cf2881c131220545c62ac8139033d11c623886b69e7b13b403f8f3ca2df044c0b8516d90620e023afc75f0eba1692426c8c71099457e8af8748a25719a48b6483d8e1244aa3f1c83d0fc545b633185a4a2d7153487248e385fa05c2470c8e30aae23843c648bf8ab6406a40fc8bf103d459680c8742a26b030469451298e4e4436384874aa06f40dc25884af067d441e393874ea1971c243a4502f80fa432a7fbc5f900fa0e8c1f04bb189ee45925d7c56106ee3fda424c85d109127de081823302011276245849c90d703040ca44a7818211b46f742d3a252066c253855b05a621ac0e0902e90d721ac5a38b8b05a627dc89484a70a9a066c8838bb909f218bc5d78bb1178617dc1658eca975f21ac2539129033615345c582d3220e2ee427c82cb0c5e2d1c4fb8baea20f44d45a3486b968e2e2c1699129094e15342ad819b1772131c278886b13ee1d841a887810dce1c0c38891070f32254c4aa907ca20f28048838bba90d7129c894819b0a9a0b4c5dc8b47171627dc4354bb98ab607042bb49f786460c844fe486b894e13c426d854d21ca0b4c8948b8b0ec22d1c1a887810dce2ee438d910d0e8227dc4fc88c30916150c1d188d710d6126a5dcc9fd220e2ee2169c4a70a9a453c169515d8182443e03e8106a1a703645c750158ab240523f2c559070620c441a88e3118e1f94462819f097e1d0a6e5c7db10650b4e1698b96976718ec87342d385a644a4253854d171613f42ad857303362d1c23e80cd1b962ecc15b90d29b972e2c5a383231b950b4e1698b471716) (ReplayFast.packedGroup 6 0x1d603a8b9097671d6c1a683691766428a4fec00f012501d65c5807514de27f44f981bd0a9a2bb496d9068a34b41a42a692da93fb27f44f9506589f64b624fecb8b14de01d40de906513fa41a4373836505be0d24960519f89f642f2834c13902f6138c08c8543233e127c43488731f1e1f8c834819ca1bf3fe457e500b8dce46924fec9fd13fe27ca5cfc54d229d27fe0de8aef0ec204e427181190a9a150c4ff8b9d00f6467c37383570f0127fe09c817b09f215cc060847903222e7c06c900a93fb437c4fe89fea1bf06f486f920595de47565cc91a1827205ec7af90fd234203ac8ea50df837a2e9c7ca906595f627f635089fc9f2b138c08c854302f604e406081910fba42a4436815d02b6127c03c807b0dce49424fec6772439275602480c691ef02bc014482b86ca0e3a1b0c5bd0efd01d65c5807514de0d348464075976e29bc959836110562e42005c89500ea002a415cb8b105623dc4ab8af491ef2e2c794887d10fe2204835888b11ee255c57d48f7a0a2150c83288f713aa27f437892b914020d247ca50658c0a43f457c895786d60d24902482b97462ea4794887f20a221542a1882b13fa1bc423b89570a22437a4abc6590edd20ae794887f10aa1f6c2a1811908ee064c28990de86c32e441b089f28cff19642144361976e29bc1b08b931716159433f887e8f5f1c9c1b590648cff150c08c8605093e1b9c1b2834925e50d869598bb714de2e4c5d48b8b206a150c08c856510fe1f6c0c985430232159443f8605093e1bb424e85b7072e21f4835851512ae2eac97c84bf20da1e2c340867f0f5e20ac1b052f98a8604642b2887f0c0a127c37388812152154c0ad807900f649465a39251173922f632088bca5ef17840a8820aa03b04642a1817b203a159297ac7db03254bce39392cd05be1d3418a8305060601342e1823f03ed4bc63658572a5df146c2b952eb86ae1c241c792eb0efd456e193915aa5db02a413652eb8d921d22974c045076d4b9e1cf8532a5cb173438b52e3858e0e3a970c07d02094b7e44487c502094b7629b8566a5b71b9c85152d98e4e25641b6874f0f361e7c38592d78bb6427296ac4d7036d4b4e3cd879f12b21d3c3b2876325a3176c2df85a4a59f192c059826ca59b1324263836520c5454e0c4914c821b0b7c8a68305060604348a952cb8e361d02964c58d04d94b1e308861d0b492ece3c185c521ae2ecc3ce52c58b8a4b0e31d85a4a5830e3c18a8303257f3e6c19e52bd85be4aee3b38340a5731d5438d876f0e7a1a8c3c552b78c4a1d3a95ac51308514ace0cd81c2a563036408052af81b20672928c07302ae49448c352ad83ee003410552ab84523b325dbd2ab13f213a45db52ab89c613744fd4847908e1fea954c6950d261692953c5c707654a9601492a3830e036c0d852a182f6067a94fc3a31e294a7606c91e8a39b14fc7a991cd09354a6e42d88eaa533126c878d0f10e794a5e3ec8f8f10ba496692c819ca52b44fc3538428a527172c1d752918c4611fc201528fa12a15a2946c14501294a2e3e288dea513051c0ba52878782112a8dfc7db20a246fa942c51108514a0e445884d233948be32c922f08454a060bd8192a4ff1c84372527d80960ec293dc4d702e149e631090caa4ef140c93ac6210e9d49ce29b84dd08ca0e8c8e552718c421d228e8d1d1093d49be034820ea4db1d84935c3510f0949a6391874ea0f341e42b352678eb649963918798a4c7186c2d252618a0605ca92fc5cf076d49761808f850615496e0a18174a4b312f421952578742100292ac437086a12f4289819ca4a717bc35c525187421272927c35d0cfa1e82926c63b0ce9492e0318250a4931f6c0c8524780e603fa922c3770365490e1d08424a483176c34c504b874614fc825849ca47f446c24f523d8cfa1e2a91dc04b076548e68548860a46f135c0d951ed88f647b291ac3bb01b248d4430519fa33e127a91ac84d07bd48ce1f083df093242ea918c429245f14443b7416189da1b9c25583a107c205841ed522d808a024a915c0d3036d48a6214922790b21f7a912c6250c360eca911c05f012548563aa871b2429487606686592439473e27683a30232473c28988d6a4430dd490fc7670f3548760608df4a437218c3f551558dce455290cc7550f15485e25f8740a42b1a0c3c5521389a61d3a908c513084940ee81d8158a41f1cac17186e4a41b14443c5520b8a2a1e327fbc4f11fed48262d2920788221a2c22552058312480e16f911706820cf43b58fcca403218c21a51ffa3ca3c428fec7550e361e2a8fdc189036d47e60208092a3ef0e841fd51f58b2e1c5a8f9c3e12093412424d51b7829646da7d1c0af1f2521863f488611f451ece3d988dc82c312f439c8160a3e31c6c3c651ef8c86111c20a51ed878211328f5c71b20d947a61dd8432a3cf17f43d78898a3cb01141d850bf8be642fa8f1c5c50ce5478605280cea3bf13ec2bd4fb582a23ed28ead1d510d1477627d85729ebf152408c8f5f21f9476e3aa876ea3b314dc3788f2923af3d8c24d51d59f1e0672805d00b0339474e24e91d18c0a21fc2b451cf8746127421191cd90b221ba8e5c49d0c0a21fc2b351c98f6622d28ddd1bb0f41471e0a48028a38b1c6c8e1c7550f1947060c481b0a37f45143b951bd8cb21ad28ddc67d086d461e27f8625230e))) (q (q (ReplayFast.packedGroup 6 0xd343ad879d0d7e0e3a47ac34d231a157c9ae833b073e435c266875b0a6606243c086e7002a16742c8801d0e5a4414350867526a64d541069349133e024447a85f51227244c74c8e8504423542489c913042a08b46ac49139ad2085c75a48f5929a24ac489906911e93e2e06c8f8aa64f139c993856ca6bf22c44415327a64e220a9aec1d9069a076c19e533f879a189a6aac5c70b961dfa6a6cd4d0456087c11b8d4a9a9b353411882191aa93f1e7e38ed49a9b4cfc6a64fc79d4209f46f14bb39f8e032219dc34d071e0d3486b872d0e524d8c9b0833a8fd303046f943618082025a19dc33b26c61d6c1a6935c86774d7c9b193650eb6435c1a683610b1a135c3f48fcd06760b345d981b70a9a0e4438881f103860c2c0b48254a6cb1d6c1a6879d0d7e24ba9a6d34d1d414d8e1a690d70eb61e749b190e6a68f4d949a38dc504f236ea9a3c27b268d4d966f08e9f04ee3b0a9afc34d0eb61e749af93638c76191c98f8782a6bf0d3486b872d0e52439c9af93619e5a24ba9afc75b0f3a44141a688a926bb1c4498f8780803f003c00f8134a6b7003400c81349fd31aec7f45359834a02b406f535783e21c44181535585820e3a9a9c299071d4d460608a70a69f1f14444534d9bc609dc762534b837e22fa9a4c3610c514d1e1418e8aa0f303b407d907903391c3e023817281cf153c38780e7212d4d167ab8194a03340643a1534381124d060418028a67f089473f533d89ce17d48b28568a4df02ac98b80c68333179c937418f831e142c0cc533b8a9e19a4387877ca6731e743cf872d21392e963118ba4a66f037406d8028a66b012c999c0a50191436e43f88550fb614f486d533181520322997c481265b1b6422186d0a657013402884a4a65316642ce86988307163434c4181841e1cb42f387a0824b00b48b881a30a1e05ec0c1818100ae130409283990f454c9e45886b48fd30cf41a0818d04d914363f588630fd2156406c83bb0982143421952498fce03042a39248a64b13c42a58576a6471444218529b88121a0c214929b0f154c867968782a63f147428f8342a1d31d543a090e90f154c767fe820ea63703042348100a633104c0145317808e012c2525315814a038a33fc46f0cfd40ce3b39032a62717fc43d87faa623188c36b41b5831206d2987c5af1e424c367e281fea3a314dc8e851ad830a46b2985c3670369154e09c8552a01713742a1846d0182159c468887f0a26215430284292016127a984c44309094c1e0549305807e0322981c4090869436686c8428a52319b43c1523789f24a428e3c14d238d427e91b8577098e132484f52378a3e14741b7923706de1e6a5d4c64f1751446e378911aa60305ec8b852ff89f211fc2bd511ba236126a97dc65f0ee94a0694092ff25f63afa97fc27104fa371297dc2771b994a0674892811d154b26138827f1d854ace13c8ed2a50309cc6dd52518cda0a8a04dc139013645c2919c04f076d0fde284856887d30fdc1f484d8a40b177c2ee84d886c316fc1b051d583a209c40f151cf874612728d2d177201d460e3aa91830f1946863a09019a032159a86fc4ef111642a43a184bf02b942ee007826ca1470e8c8e6506581460972827c47d0af13e5614a81629cdb02a49644bc585820aa25e1c2690b492ef627c8576976f0e8c7364ba5878211ec2014b9d88ee15aa57dc53d25012bde29e9251116501d603a8b9095e313142b949ff813234a24aed2e907f524be388877e925b2024131407580ea27ca3c3c5f91b050f761b2834905be44021abc7db032901d65c583dd037a29bc2a180750232138c57b895d0a9a45ac4ff9105174a469457e8af9125a24bc578871b00f62bec5ce849f10d221cc83587b502b20c9c5a383570f0e0b1c97187830ebe0d743a9860b0f262ea633e86d0973b1b9c1ab877e95f7150c32780c108d2473a4aecb8b0a8625745ce8ba517522bec57c90fd0eaa1bc48274ba989c64acc5cb86f117312e96271811909f6467c39386e720de1d3c2f78621168e41a4578807908d2412a5cecb9d15de41a45d386f117512e767ca8aee92bb25745ce8b97233e1b9c8348afd125a24bc8324b9d92ba475486f495da40a2e5c27d895d0dce41a457e892d125e1f4a4aec4fb12b92bde0de8af720d21b9c5ce8bc50a9a428a5ced0690dce46845e1919f17490f764f98bbd176e29bc5c59233173a0d341ee5045864e2eb603c815887bb41141ee8bbf0232150c0e1836b25c603045a3832700f205643e787db032205e48a643dd82322edc2a1872720de2eb438487490bde18845a3807f0746127443788730c621ed485d83dca08b04645db8543069a41140e1836b071e1dfc36580cd094d2e8e1a6882a973b2e8c5c58b9d03864bec97ec0cd0182376a97dcba7064e2d1c1ab92f9858e4bce1b3838ea5b711b406088d0a5b304642a9523380ea2e525deca6f00ea2e2c5de89f29ec71bc43a04bbd976e3d8c5de521d89fe187c1fd4f639ec648cc90e4f63976e3d8c919c95703853d8e5c98b9d8232150c794887f1102181442690a9093e1b9c3a485ef0c42187c5a38b9d08e601e49194bbd8232150c5de8f631e5221fc302849f0dce0d245d2836525e5409e8138748a583178410752b382f63d627b1cf631785494643f87db25013d8e5de8f63178948765cb8ba317523d8e7948f6321f9) (ReplayFast.packedGroup 6 0x3d02925d24b04b15186162838ea8bf19942d2545da7ca07a4925d24b0125476e378865f23b5516e32f80c3085151661b4838ea8af0e8c788491f80c6025220bd0510c0a151427086f10936105c48f51d788ca0e8c8eb8566a8ab113c22983c109113e1e2af87671f0e0d0aa29c65f0ee1469e8d39098a57f0d9416f838f062a4afc1804417882e1dba8d3c4f3234d5146031820ea89f0754180544d856627caa25d11d07015126006800f01bd511e27c847920a93e061af901509623e02a22c40901b2067490d843292bf257c3a154398dce0c2a82dc35f20b63e3c8359438a8870ac41c2544186be405c28a905ca87f1dd4942c5092509416e192905aa87b1cc41e38f78a02b1c6c1af8383202a20c428a88e0a87719643b8543986be50de8f8851522e150d67c7906b034214548f8543389de0c943a14ff189de3fc2a18c6b910b622d2a17c1e9049d50b61ce849109b146ce27091b282230b940a08110a4f7131c93d542b828a01c2a14c1db03ae0c6a8e4c40307fa41262e083b69243017c01f8094923f122c29f85169237247c49080289233246c48c80288e8b4c0c8e486b687b341241ec473f8e7e12bc3a2504b88ce17cc82551b3a3661d12a13c08f02d9509638d835f2081508e27c84790ae950862a283a32235473e29f91cea72b075c9ca531384564c4a874c71b21d121ae2a3886aa2b713bc8ad51ef8a3647ba825c4df20954f9e32093e6a6cb09cc9b252bd86aa4d52959c2712565476626e91d88dbb0dcc95e448d891a1b7281cc17b207150362af940c9fd3176c7f440b5882602d23f4c0a90fd1507e27d8958a48b053c922515386e2454a0f1c1cd03c543ce2ab90f2a397137429b91ca8e53050c39453d789e24f5a9a5c4fd2695427e0de909ea83b15348ee541b8ec23f2e1a88fcaa0e30b9c83850e18a924382991c68326461e3aa0cc75506be40daa0bc7ed03414c66228844f07924c629f0c883216b22c435c479d85be07c40f793e08e5306e485a445d8e5a1ca484e907d0f3910c622e83bb0861505629991ef816247ba87ac72f21e9504e0a39411811e221aa07c30b06021b8438b540d89220e74281872309b1502e384877ea8132394828876ea537116494d540789e2152c84b54058736500e27b81310949500634b8452a7ff091c0fb53f581be114a6a6c5310f0522966a693f5114a3a141148d58a7fb12fc0cf4337866e14ca9fdc7610f054fe639793eca7ef19b41ad877ea7eb35346b28e93042e3ac290ec39b073a48729f9c537268a4b72894c50322514fc612493c2a7df140c248839d0e4e4fb60a384d8a7d7050c83d53e9829e0c729f3c28b0ce94f960f482c104b14f8e384850312b14f8618a820104063efc7b58340a7bf0d3c9eec1e9060518f69ae86710c7a1e628dec46f2379422623d9088a7b719f49ecc5ef0da14f5e2a584a4a4c7183c9314f5989c63d62969c4fb0e464b4a3bbc2b527ad1dc63b885090eed4f5e32d86b4a7ab13f480d50af8a12145485753d380964f462e383b696e316741364b6b96e22dac3788b7281d315742b0800d001e03a29e7c98f13261692956c5e10476170c95653cd841e09529e5c1db03b20d127cac0a91f294f2637285a4913f073c44f4feb9fd60b729e3c0630121033e00980cea78b012c1db53c38b864f0602481f6a77f178410453bd8db60b729c7c01704d932de9c78cb6a777170c12593b9808607da9d7c245275d4ede16f8378a71f0dec9c747f98f721fe29dac5950ce94ece1fc8094a7632c7c1d18b1aa75f1784106c06304194eb631a8262a7570d3c67d4ff182723fc29d4c68317f54e9e2f38208a36f04a48db53a58c6e24b29d1c68315094e8658080d917b941fe1af8bc88a4b1494291907ea73f010404a539d80c6082a9cdc063040d4e6603193978bc2082a61fc4e5187d4e56105801d0b494e4e3aa9036840b081418d538180b24e029c8c24100c6179c105538f8ab615840e3538d8146098a9c5c05903fd4e2631b8262a62716bc35485d5262607829c3c6a9270b17542ff538380b64e062ec81fea6ff1a849ae519580b646529bec74f0e96181c842492b8e1a24aa96ec4dd25b94dee43d8806a6f31a8434d53778bce228a7e4cfc904c54dd627e8576a6e7140c3a744a1860612841805371805e3c829b7c64105163f329b6c5d50b5e4c4c9b5c0351e414da67ce83b3008a09629b3c3f31f394d960508262a6c70eec22e8432a6c300fc999535d8c7619c29a9c4f50a9e1c1c84b53498d1e0f1c22540b581b602d2993c67d08a54ac61fa85c1008a0ed2495c503026224ac254528388b64ac2882c5bd0b8a1d1a7dbc4e50ad935460348180933f13ac2f99282933b373474882831da5253630d874c928f1b6c7db492b8e4e051c3a6817311eb01142e083f507651fa614789d486771d6c1a6935d0676008c2ce88f50f061fa41c782c512551fa686b918d069a4d7419d872d220a25349a4898b128e008c00a80c9133a246c2fa87e8929b0d3447a935d06761d6c3c1859d00464d54495c26d263d23d647a935d067616442ce892b0cea0d341c7828b263d23d686b84c711ea4d2c9ae833b073e1d6c327859d004600741a6879d0cfa1cb4269918d220a0e441c781b905561afc34c80df089a11544c4898b264e266a47ac34d0eb63f2c495935d0676441447a899c9257)) (q (ReplayFast.packedGroup 6 0x1f6c43e8f8f14fe2bdc089927b2a1e28f23d6c82102161f2a090c4e72a22222441d887f0fb614ec25b9103028e404416f8e61024205ec57b81951cd6044c410927b0f520c64407835d065e0e044498e508243139ca88887f0c0a14ec0a9812121fe2b22090c8210216208c3d68121023a00ec8ec47cd88e6041a25bc48b096e2f443e684b71036280a500c0c513e9206e2a4817b09ce544443f87db032a222441d8325027241e41c247cd94fe12dea9584b68ab31f3480144b7891643ec52284b713a50b5e01d82d6896f139ca88887f0fb614ec0bd81951cd60d3c0628a008917156425b84fd10361c6ca6b88e511ce23ac3ed860511164084a9a951529be122c27085410de243fc24d873d0e82044c191902502e204dc2608a61079e509c54a54df89fa535c47287db11d64084a8a94df0cf62a1aa6fc4fd29ae23943ed88eb20425454992847d29be2ae2a8ac35f0a925452a9ac81b29ae2394302835f0f1212dc27e837b03364c949ba8e6f0a6a54d487f8113204a0de2a9ad4d711d6408447290510fb61d541af95152a6a2b0aa25c2bd289554e641d8380903712dca9c8a7f20222a4216bc10b05ae206c08e5539896e54e427086f102f62e8408984fd204a54f4066953b1b6954f61a78e6aaa7702fc9a85539a64a12dc6039011179d54161338344a1c30b742c081e68f971f2c41144b7a1c212dc1929504a1ef0ac41c04a3d82f615240ca90f7034112de870953729ae23ac81088e50eaa0d7c51e84b7139219ec23e94df138d12de82887db0ab205ec2a48195033e1dd425b84190a2d28f687094d711ca41443aa9325147a54de2a094258de2509251eca3d0a8a54d632c8774aa673e3c80f5531817e0652a91c34f1dd54386a919325142a2a44192813921c2301aa97c0ab082954b632d8770aa570c94732552980d2037aa93d317019154961a78a788fdb1fb40cf55239cca0c94a8f55219efa1a4423e851b0a3a112c2698798aa3f43ec501543f8cb21524060846f032a1f7c3f1885911be50faa8ec409244e1092a8dc4e72a2154662a090feaa2f0af406c9416aa2b05ec0cf8193026e45baa89c4fd0ae9544629d8568aa1f0d7490f550d905e1fea8d0c4e72341542e89d88cca42f12c490b54d3a9a6405aa84c65f01864a14a7444238a8a1dd42888422a52f036420492970329495e1dc9256aa0f0adc52f54d3906a12c4a69519d88ce4672914c0c1245221aaa82c71b06be1d5482e55038cb22b2aa80c323267953f61d194fca9ff1f1443954f786be53da8cec53f074617cc8ce54d188125342a7ec4e10a7e126a7c3cf870a652fde604869117ed53ee6ea8d6701d6382aa7cc08f174953de38d901509623dfa8c4c7312311486e06c8409243553d61478feca9e71cbc1b9879ea9e3171c1d7519d89d64672a77c07302d953b60a394eb811e3d9aa74c54525f5539e38887030b4952f623e8ff68f0b0f0423c84f912ba0fec2e594bd0f094a662709298a2d3119c8b454e589f211e42b954c79f3a531c1d9521b8346486ca68519d893621bc302863111864672a71d4d513f13dfe7bf8740a9c30d7c50a54df81b210241af94d711d223ac431902129a212f40d14f878ece3e1c1a1864b8c961052a6ec2bd0709536e22d8f52a9b317bc84454d786be4712a6ac2df27bd534e4459216885745f421554d188b610caa5cd4b908554a76234840925393f562788fd4a99f13e41e0847907f953361588b9aa99709a47b654c988d2041aa63c5c7054553163278770a46321548289230a9871eec08154c189e24c5ca4254bf818637d24aec479078213e44ae9446a97b171c2de83faa9770af46095493864a13bc38d835f29253e467c881029efb1a4423e904f1efa15ca259c5590965511639787988967102406c845b288a067425985170fcd52e61d086e7280d52de1388ea0a96b16f431354b386be30daa58c30b0b8a503a9dbc6f10ee523061af8c0e900b0d149db834282bb1eac4024125864a04e427785590e360d7c3aa878d286e239c47588c10f9a40843a0900302ba1bc409254379f1e41aca1b54af8eb64a42a56c52708a552ae2c885990c5151d62c59474a95316642d087332859529e9028626a94b166410554018b320e742ce839f280148fe270923ea9470294a4f546d848e51b2a50c28b0ced527e02f80dea93b01f44f6549b85820e5292fc05124bd52661d883af1f3a01142e08258a92f01ec6a454959aaa0ebaa49c74111823e3c835920b22e13fc603c8ff0a9230fe4317548f840a3cb2a46c113291707a41855489814a037a885c7310e563cb2043d24b010e09620afc4ef2216057aa43c207041201b47fe548589e23f548da93d6a907082c0368318a9030fcc82383b282bf13bc09c815e8a0f07540ec82a0885b0964963947c85d3076c1748faa884f109c283842ca8ff41ac8f851a78e26469aa3ec259049e178479950b5a16a236aa3dc1e9178951e6a3c85c70a661dac33851a387e2468a87fc4e121fd51e62e3863f0ce151de3208670a8eb16543385473898e132418c547180be0242a04c755281151be2c6859b0e2d51b62e6829727815146128945104b151a6a369468861f0c4418784d8a81350248e2546d8b1e166c338546584ce5192a35c267068551a62e28716a8cf1d6c3c151b38bf214fc1d191b2a8cb0804014546386d2) (q (ReplayFast.packedGroup 6 0xdbc19d4185830a06c2aeac2df232e0c642f488a2a987036492a94c2aa3b06fc9ba503ba076473a752c85d1f1e05ec752528d8a8e3f54a038113074254740c748a182e24a340b646fb8216126436d812311421bea08ec10b0239574e6b983d51df157462088452a65306642f380e526521a6c34c8baf0b1a4272adec6832b79573e0ea81d7049d40662739018ab9b4834ae5d34f020557268118fd4ab8f0dd40c4921f1e82135c7d181b6a82b1ff43eb938b0b0a0b7268cc7391a313b661d18ed8a23344647ea4dbb80be024c00780e2933b26746dd4f8786ea06243b3855f1f0d4b56a0a92d487bf12c425e83dea23f01f485ac4691b0135460c4876721363e8c1a14953830235440a681b682ab13b425e815507bd15de27b911e82bf15dc5cb95c9171606fc4f9807512aa254c16f836506920c5419e838f257e57147cd8113168e0c0c03c83270dce057a2bbcb8b09f6467c85a95c70aed42d65c5854b216a06fc03a50b58a9a2e6429a872709f61d3c85a857aab932e2c38c871b172e13ec3a795c920ae15dc2bd8b990a6a42d61b2875508aa17bc1c982ab0d9a2e5432c90b50ee957265c5871b172e467cae3c1bf0e1a01d2ae2c3652b860b7c19e831506020c0c101820122321c54382826b0b49570e1b2879cab83086c0fd48e18eaa0d7c0bd87ed070212fc47055bf89ce15b2adec85d20d610d2addc5412b4556e63789492a9af112c22783c901bd423e115936a9d1f3a3c74c821f1d012676847899d04fa3782847c28304fe37326ddce9f1b7626723d1c75b211d047e3d1811ea5a7050c0dc8f64a52b0d6ca05520d8a7211b42b5502da05a44fa8e0c54f0eb61df2871c1bb028647023c9c08f288d10de1b992d2886b10dc21a84bb241910e60d181a1097a12fc28985150872438c3c9419d8812116c06c8547018205ec0ce94d70fce1fac42a87c1252955e63b38798988355e4620847518b956de0bd87ecab6b29bc06690d0a4ef1c8c93b55b3857a449c5ce55b18c823f32ad7c11901354b969728304ab5b05d41c680630482082aad5c53d0ad156a61b695a78e5e487aa41c3150b2e1caca4155a582a20c62ad1c1191ec112e61af84b893332664a14c1470e4e50a225cd06b1f1e12e292ac85d1f1e4952970c2b725c1568629d856aab3f076c0eb831512cd47be29791eea39f137c8e7479d83aa1e72937c48f24dd506629d94188a1b117c28651f389be47ca425c457109548f6306874687730aec2fb810507be034c1dc84bb247a114aacec53b1ea9566e0728e1aa4271314909559981b22fe2acbc0af2a51535e06c94d7086954e6a9c8888ab2b090c16855938226231a25cc1a10346145425c4fb788e63eda470c8e110613dde7c7906b0f1e1e4428a93fc87ef0d7c41888391eee41ac84a83f7097136ee1408dbaab231c943a7558fa4c609625bac07b16e90ba617582e8ab1b1d543ba4e079b2603dc703558b8dce403a37bc81b0ded4c8e3c884bb2645562600e8023073a037c22651af90ba3e3c06c81a3034212f48d75587826e05ca304c6150c1156160758d76ab07132418f558183d20c02abfcb9b03d22d6a304c6090b494b9e24892e6aafb0ac408152e5a5ca0c02abdc4770ad930f62308c3caaf311cc23b8c42aaef14ec807448d891a21daa27c1db289d55d60428f669eab3d543ba55738cb61dd2ab8c07302e555be2058876a4ab036492a533d864e4cf285fc07b217d22563748894a6230b1c98852598aba4d24862c5a51ed6431275ec72f06da1e7a752c40901b24962218c431189935fe6bf8ea5042e3af2ab6c71124d943c6878849ea183133c0a290c0aad70f1c26c5569a40a18a2ab3c6831541559608c849e821b0d44086533b8eb64cec22e44aba13212ac2798f9c88bb11743cd5563a1524582927c719249d553e82e94b5aa9e0dfa799d029296a3ccc3be5561840201c2aafc2b3070155767a48380aab70c944df5559898a1132aabc82f100d11c62f98470aaab0d7c1bf5553894a46d484c528fa51e20e2088c129022155463f981e4aa9f20cc3ed9144aa9b0ae42fa8f80aa970d4473555498e263f52aa3c21d270155161be8e56aa8717d415c86b68f434aa43d0554183b6076419e553f9aaa0eda888c7132221469e2a791a6aa7714743cd5535904a0ca2a8ac3bb08ae0f6aa87c79920e241f2a6fc5c70b8a425aa6bc8670fde0672a69c4110895509e2a4865f09b650868848774a4871b9c254522f8812490a339c5950ce5440e473888b0e7943fe8e2903f2a3141e6382920e9ec713847b150258de246727c8c545245d39be275942095ef0e046e58194958303041d188d694c300bc0f2418b958e0e8c55a41118316044251ec1211cca0c8c5ac49cb869e2d1a45cc089025a05b2449c2b916b1206e2c488b889b7151ca98448b82423032092cf91034104861bd819b091604843c4835f1cde0b5c092837885af535c476883b11d6408447287db06be28f2092d4d711d64254a8d88e50c0a04940a991031036409471584db05be2b0473085410de20b5c24d481b822654645604125a9ae23ac84a951b05be39840e98125139512dea69837e8243122c09084b717a11f2e44586e7242d12de090848b181e404425b4121896e139c29d951110fe1f6c09087cb153a05ec0ca8e6b069e02fc5d547cb89ce5444444883b10fe) (ReplayFast.packedGroup 6 0x59f471942db85f20bec7118e4f05b63f0ab3ec2f91c8d0b6e17d82db1c9d36867288e331c8e0be47288e331b4234ec711967d1f3a392216dc2db05de390ab3ec02d1ca238cc72382fb1c9e16c432f8e4505de055c37d8e429b43193c72d8e511c6609bc02193ff048e173c724967908423682b3dc017018d59e6af580c6ac3f175c02d961ea187090c8615677879a48ea6fec10b2779015e040805723c237f2728c2791ca139a67348da8aceb03346d456738bae587a9ffc04327fd584602292a69cd339a413d8e46a54b09bc0664e5b84de39340668db09c9b3934140827b1c81393672682731cb536c66d18db104ea36821efc3df21a922e60a188b92c2205d40b88483010604a49525671823243aa811c34f03d20b7c1a083030ea6408aaaec17b0a7a5572b37cf97095159b60988fd4acd70d7c7bb44358fde23b43f5886301b21a0c21a566989f211e49779286908f16ec1d3884703c538f671e8e35042e34f203bc06901c5002e03b800aaccf072c0e3814323f559968e384d8acc71cbc18e52b586be4ad2b30c0c30cbe109aa2dc40928b5460e27086f10e36460a3c6c17b0fda0e0425f8831106641ac3ed91450f19597e3ae920ea5f7152497d565d8a7a02fc1589630acb7046424e565986be459ab2bc6f123a15956391921ea19f152c278870d280e58a48675653827205ec1af833eaca345f43ba54b98fbe1f8c42c88df0eea1dc428894b8ac9f136c28a94e8ac9b175443b564b8a8655928dcc86d0a2a46e28a0c38522820562941c0c11d4a1eec9415649807e024cb23c017019159162a181190321452e8a5818ea3d3117c8f441618a8e0304a6d415b8e4648820aac161022605640ad873902a9590e2a78532ac8305eca0c563fa21222dab1ec4fd0a9a15cc38393531e7604bcb1dd1a30e9158e60bd835f032a1f647c7906b254212fc8e150a389d61bc4851510f855e443ab1bc08902e558d63868576ac6722cc1919126ac63572c2b5562faae2041294bc17b0182116c94b562d9d4a1f62a35c1e928d51f3624c87728c8b01ec3e644158c8a1052b15c7c3107158a62e08746ac4f13fc201562588861a6aa9dc7232a763dd2b11c1db03ae0c52b10c1890ece0dd41a155df8bb218dcaef4e838ffa20240fe858304c135feb108e83044a35fab10c1dd046235fab0fc1ff26f617f2b0ec35f0272486a816c409205a10ca3c8c71b0f21586e19185f90e364062b0cc66d2a89585e1ba918cac2b16f433853e1857a2e7423b93e0ac27150437890eea56b1d5480991f091a3030495a88d0ac23023c7b2503b8642046403f903aa2b3570c8ac560f85be0d948cb833d06063e6c1c6552fa0ea15929fcc1131fa942961a890a4a5fb029c06452c983b607641a350d3855a2d52860c0b101c51e8684e87a09fc3157c9fc4e89aa5e14ca530c27b1d1119ce2c586728b7316e45304b93828243020afcb9302be3f844f94053825a014a7f0d5b514de06ec576817b037e13f47f085730a6a153406081950fb23e3c8358b89028e29bc5c58b89173205ec87d82df1736407c1af91c29fc356d40df81bb14de2bb47f080e521a603347f84fe188fa3f82959c35f02f61d5482e84bf202d3fc60608d9882bf057c5c94b8d8bea0c9c7f8415f971a057c5cb81532b6a07045c4906786e2419a8a8c113031d3d6e3939004971b054cada837b037a01d45768a6f1fee152c09c8b8d02be2e5c8a895b514de06f4576817b027213b403d8f5aa2a3054cada837b00ea044c5c7c70d1fa92e365c690e508f22e540ce8b8e82bf56d48a8837b037a2bb45c4815f1ff22e6a8a8ca6f17160c9497e4fe194de2e545c582cf057a454274fc62b0c521c9c7f04e8b9d164b249598ebe9d173a4474f82751d1558367758ea1042a3ae20c3c1870361582e78387391e010e1e1c3838b1cd558261b4833aa8d70b049f2825100c60602042c085011647ce0148fbf28d524be23483a323e519a6334892eac0f1a2c943525588c64952b02c5030e46050c2b081bb26ea146428e851f09b249942f281b0ac0706ec41f56018a064ada93fc5a50c523dac38082e724fd57fe0d680e49f3f0cb47cf93bc9f8b00bc9c58fc51e4157f62da828326d54c2e0de930aa1b31524060958d11ba1f8442d90d8abf71a0c2318755237a22ac8ccc85d20d6466425d878aabf31c9c18c55f7828e0c62ab9c5492ae54a560e18390907b140c41e528f8cda4a528f5c4e723d5206e94783808df3206c37c55f58dce22daaa6c3232a99418e3939062a41701bc10543f790620fdc7a4906b095e482aaf9c71b064a4172af8cf031d4209e476255458ec20d4c3c1516d86be3ddc8b6549da08e554a7f5c54b208e52127d4d5410ece1cbc1a18fa91f7d398e73395451cc53eee15f88190f4e4e0a2c3cfbb04c115fe391879e83cf15fc2c38feb03cd2dd62f088a28dfb16dc37e4a33946601e45ba4a33a93a28ca9c6c635271957be1f883ae907f13f42bd46fd89323f0c41f86fca1c312647e1883f0df1207e40687f5103e43828c4c1470a024622aedc3f52bb557b66cd86fb1b4957ae00b800f012957a60778da28123005c0078090abcf1b7c37183088247042c09155e58b5e0792af1c21503c9578640388112bbf07fc0038262abbb4cd49b083fc9ec30d7c7b055db8b8218b2aecc4f90ae5435627690d4abaf))))) (q (q (q (ReplayFast.packedGroup 6 0x24ca874c6f121d15a5e26b9220ad2b425c17f84a487230d9c1a48390a3a304648e8560f8a9e583ab33d15312d506d6b3381b4ad271bc43b848d58e36235445b43178de21c6c18b88b6aacb138c2a187e70c0a595cab2569182f60682826c0c90ce24132848c54521215a3e3919578ad1b0d241c7568b884237bab0ed61d12d55a2627f8400ad0f0d2ca305685818204640c75683822655c269ac07b023234d2985c18926155876011801d2c395a060898f56a24314f489054ab8a020e6c1ce83fb07fa023ca55567f8a9e0e6cb3f51d78226475a18bc3171ec5434606490d0acff1c4c84b567d864a3baab3cc39b0e26501ab38c07b1ae5597e1d18160aa2b3b1476a82751e054d16248839d09ee3f828ebc54f094945ce3b9905122e5249e05f9344924713748eb491b9236248c2a48543124d246e29d891aa81b08cc1108eb2896704e4259491b8a7a14dc48d5161828650324dac72322c256b2318c6312a2926ce2a684fb1771249e1cd89b526a626ca48dc39b002a009c011801d12364d4c49356578dce507a8b0d18d0356415a849d09322c1583e3b0960ea85b13d4393942cac5b1c3425456278e1a44c2b0ec0e3222d583e2b0818925cd57b627381132cad572e2739656ab5f152ca02547b86aa51ea898c4f7226156b62ad84fb2859568e3938561029e50b2924c17b24924a82291c5290a461362a7fd5cb0acd353628f8d4ca45706540808c7d82f248aa5a1cb43101631f2a36c24502e9517e06c87bb227d392609c8e48a7e319aca2f537b8a9a15ca991c82f10211d1e27d8746a5d30e3c1ca92d7835a527a960c63526c94abe1b4845ca5370d54735484995060e8c543443387760e8c2049515109210ca94bc11325b54496a8884af2385437686e9124a507089c7595199849e4b0412c50c98d0646627f7c0c114f93cce3ad8f3287bf01ec2f984752192232446586311fde0f7a93ac0d31e610d5e0768356a473085476552358e06597a90ac3a31db51bde34d8ee48b6f16dc37b52018e4e43828f1c72724e9470639582eb063138a6714920c9eaf03049068f57031d44c609884a8a0c359ac83050f385be465c18c87312b59438627d9274886b118c21a50d9a0d621743418463264542e60699116a05b116c9414f39811e3ce225ec0d9057a067425e902c886b0d7c21a509188b219643aa958d0d064664469443990a610a221ac683086a036421c50138cb211bc86c4fc3a0261e3a7bec3252ce139a690a84090d064a6cafd88e901da480272dc11921e539561a4960e8a1f11f42bd450d82720672260c50d0982143c9574e5182f658b45e04e4389f6439423f861f20de152c3a484d31c8513b627690b89c9f0eecb0e4e4d81b2117c1dd813924724352725c6e720d13926276807b2469391e2b1815e9c8b0c946a34e4387f6589c2e592e89c83134c390920887b3137c1d1845707760f6271dd4ff216138ce39384d89c533d5c4354e239b3e1f9a710c3f9091105de0bb83469c3f09149cc4dfb8a3a1932303c7250c0e1d3a6d9cd5d1aae084c6a74db1814a3c7a6d7d0912261369e344864c9b4b1c4c8e04da19d6a08ac755457f8e4615fc96b879a9b3f1f6c4354d9b8746212a6a3c17b09c656ba69dc47b250d34e62df87171a6f165c316492f80fa227629f892e908b150cad1480b8a8e4a5a3dcc1c126491bf623f8ff68df73df434886038a3a49922c2c63b0d7e478a16dc63b0d7e19d20fed4d701c900b62e0923a8013394471c802d1ce607f400482751cbe09bc2e782ef1f2e084417d82f904f64ffc12480cd1a3a369c6d78db31b36369439c815702163e7a0fec64f04de033473440318bae17fc9bd81fc805b394471c802d001209ec1378031019a36ba018c2db006239ac2d9800904f609d417c85851b4e366c0ab82fb05de1bf46d9458584de0be401885b327860bec12482ef1caa389472e8e5302ae197c37d42db805a002413d827504de180c16d8d3d1a3a4fc46a242db84de4eec9528dae818f21e4343402d9cd6002413d863504ea3944137802d079a0f5416d82f91c6a367c69b8047018e478404e95eb1bf608442c2805b0bae07fc3ff87b79016099216dc02d07aa0f34735800904f609d472882db1c3e34d47138d9b1c4a091c021946d0132025445082ef1c5249ec03181450a061ce4710831b04462d8a16dce511c7200b41ea83cd1cd6002413d827504de0bec16d8e5d1a8e36cc12380432cf10b6e73582ef007600b41ea83cd0b66002413d82db254a3474123809902a61bf632f95ec805b39ac004860304f64a9417c82fb1b3636cc6d387390059180e7288e388b0b161469c823b1a6d161612082471c61015e01f91e0805b00ec2d980570dfa4384422865b0b0a22742fd40099c8e002472485b31b420f34728802d1c650b6e3278e5a80af00ec7e1402d85b60be401d8e22801336841e68e511c6609bc2e78f97042239140168d3b27764ffc11e8e4b1c8238ec2d486ad0bae17fc723889705f60bbc3fe87d71c9e390c36d8008805b39147288e33005a393c17d8e46805b3944719805104de3e5c1088da1079a193c3db8e3b047608fc7268e411c9636c435687391c8e180c17c889d1c461ee4016815700ad1ede7288e3304de3e5c1088da1079a0164b3e8e23005a055c04087b7282a390c1778e46a82b042ca0a567d9ca2) (ReplayFast.packedGroup 6 0x245e3bb8981004e0384253847b12e2139422a856d10fa15741cd8015003a25ac9f788ff012601ec48b8933029e50b44be83a31af9245e070839f073a008c00e819b2cd6037c99344a7922e1ddc4c08015004603242534777804e1ddc070847d23ba152c4be921d13111dde07080270eee52f44be847d22d626264b883a30736239e2348f108eef03840139521132e262c38d839d073e11f4225867d0b22264c8fe88e511ce1814445877712fa1bc4270873d0bde067c4ae89708eef0384a5e8026833f1bc4a7e4027833e37b44c4819f132619642c8859d0ce235ec3bb80270736005400e87232b5a37a44b889b512fa4f5c0b288ff012601ec6c24de981c20e6c1cf80231e86533c0d4949e936b26240cf89930cb216442ce867107364a7a0cfc777004e03842ae839b0a9a1d6c97381791bd21c8ca0e89b526a64634ad68479126625f41ae813712e214fc26f819f07461f9c3029657093537a601389890b3216444c58df112fa3ccc9bd84f91bd13cce4c58df112fa009c4c480e10b32164423c8de992e2189c2f983a31bd137c6b3c80269bd30e6c7894d7b8eee009c4c480e10736005400e8de920ae153480d93d51316508c2788f3311fe25c44be85f30746024c03d8d7a9bd337a46f6c98b1312264c32c85910b3a19c401380e1002a008c2cc89171bda11e406489710c4e03042f98df09bd326244c986590b221674338802701c20e6c00a8023264a477c4be8479122e03244b880c1074637a23bbc0e1004e0e741cf859d0b321a5c225847912e2007400a877711fe024c03d8015004634d648b80c922691dde013801d004643c406f80150376434448b4027931203841cf859d073a16642c88d35004e1ddc244844b209a1a5a48dc2b52d311dde01384891d1d009e69a8591131203841cf839d0046007401380df08a643c4b048776804f262469a898108ee1644070839f073a246c01380d308a643c4826d5d70eef264c9ae86590eed246e2b5853d122d009e4c4891b0576251415a895505561664013898b09fe1894ad18f2f83d25142013c87f0c0a34d44c4891b0576251415a8955002a009c797850109e623fc4be835503d2245c09a943923b53cbe4c084e711121f14440888b1312246c15d8945056a255469a847707360054013839d0046245c06480c1020201cc20085ef1e5e58241ac89970e361cf437392d32cfe04d4a454f2f8b3a1644338947a923726044c484771e5e262c82680d3122e246c0609630a09b260469a898921e2483444188b12c1241344c94f2f9a6a26044c484772b7e222444187c51162245c8de960913263cbc82651bda1e23cbe0698f2ea09b03841cf839d08a619f48de4d35931226044b78d351316245c29e927512e2413447f83252b6549d64c4898108ee34d44c595bf110622c4a2d80e1073e0e742f986b70cfa49d4225504d9a6a49d4a554d359a6a41344be4d35892e53044b88015004e007448b950f11fe024c09a81cb1a695306070855d2982516c4c0904d12fa3ca448b887f0c0a005401388ff026a072c08c91db1c4a1b9c1688fd312d54136a87839b26a6264c4c480150b3a008c2c8891703964132a87c0e10aba53069f7896aa4eb262c4c48455130225bcadf88890f8a245ca2e927521e1517687d896a9bdb2624070839d073e112c2c8935d122e005401180c908de03046f6477781c219f44c084770a76517444188b10eee255434886b528b60aec4a2801500460324a3d545d8ad62602a2dc96f057a262203bc0a5088601daa10c1692c8e47e2a00c6c526110fde1af83f69aa30dd46a8532983ae4ca2749c5411d25474626e91d0a5af1514a2d52bf8a925632948c0af25ad0f6629f83d89b4f1d946d34847807a211a91cc1472cc548a6271965a9fd713c47f5508f84fa423a491c539124547be13a938c917b0a4445e47478e461d1a8edc4e32c95446e2089606a09f15348274e8f873e3a3a878d40101c1192e29391ee816702cc32550bf914616547e6442dab1e10b27d5c4eb217d3e7e3b3950e9d6b0b04a2e4eb1ac463eaa3c2c54d0f093aae27090f09d3315148ed4087801a021a3a2c4590e893a4e270911a9d1f56240704e858a9a4a42740c54b2981209e1a492be800b1ce42d58f9f065a0014aa888269cff1c942f093729c7f11b4ae64e3d8a8e38f42898511284221aa71ec547018210a491488590a2a236c3ba4e31818215143ed905110d6063c28a81132b9136ce0bd95309acb1da49074d5d9d3208947404d599c7a35746ac8e309abb087410d8db29ab3089c71f469d9aba359434e8235046635626b2cd5d1aae3aac11b8eb49abb35946ae821d043e35a26aecd651aba08947654d658436088c1108d649b43368491c8e8f0436088c7494da19cfe3684113822f1d6139fe7408e7f046a3a1291cc213043248e273ac6410ef539c673a84211ce15aa62da9370a8b7116ca2d56a79bde3c6c1418ea69f5b0afc7d681faad4b2c94b51cb1f0de22c8ab0ec4211df125d62a180bd02360642156c2ad2c6503864ba961d122e066c07056a1869216742d080230b3216441b2919707ba0b7ca02833d0e2e4e54b4fc2df27be09b2b4ec755284d49760f4925cad370ac495a56198a9a58627f8c54d0af24dec25ec4fd0381118e23184bc81c30054011801d0192038406c8ff0ad3302fc081561dac3a)) (q (ReplayFast.packedGroup 6 0x22ee35e935c903f175411a87391175203e24984912589075e327863b03ad1ea611e939c83f717640fd46858c6e4e2435485d5102220bc34241e784e602843d481e71972329c67082fb101e33a20f3c7a904e6028401a81e70216329a0f3c1e7103e098a410caf90fe11ea613980a1166a1ea441041d7892612440eb85e7041616940f883070b8a32fa59ac27301422be43f881df1952329417d87a919621b6c16c4b2d81da325a57cc80904b9203e6fe87a98f52203c12e41df806a089c0ef49f9891e12644fc81570842339a4dac8092759265e2108c8e932701149e849898b5e08642eb85fe93030f3404c48eb8bb623aa4bec51909864bc2475c493092216f496147eb8d7e1e5e31d86988f2b09049cc457d842a07ec0fc857d0002578a2c2c05b03f1148e2ec93832aae1a1a198ced31b9a09ec75f427184e209f414082731d1909c61988dbf04e2371a198c27504fe36da189c1f506050c460d19177116d06861918ade8163162c2c68696815b007401180de800b57fc00280ad035a0e2c0e081c708fa13f423c82cf05a216140d080b106f20c4439583130a461d8419881e904aa05a47f592e48a4706840d6838b000a02b40e095ff038e11f416880b106f20c4c26682cf0ade10f42ae853326b2020c4c440b1835a0e2caff855d0882071c2b784cd038213f421e84d7066e11f416882cf21f202b4058879526b2006c00e80690106095414c81ed0c9a439a0d0c1ad000a43e41c581a12af20de20d0c1ad07160704aff8005038e11f427e844121f215740a3852309b25114295838b05a20b3c0d69449069e20140f4936f1ee606820d1c4df21d906861c582cf035a0a9cacb8980800b0e2c0d681c1000a02b40d6838b2bfe0aac1ae80d30f2e0de4883814717ca071c7f88ff709fa15cc29a897d0346316c6348aab01821384378817b1742068408987eb02e61f0492341a397ce471447288eb0c0a40840d081a302f612c4551819f0de22a7c24d83c123ed25f65938b252d4a43ba3cbc0ad035a57fc2ae838b038e25f4a9084fd059e0b442b9851b0a3a1e5c3cc84491fc213640cc8167131307a412a498187160b4416780ad054e4a4412a479789a61e5c2254585928a1d3a002c005015a06b4a24838b2bfe0aac1ae80d30382071c7f895211fee0b443c983b10b0a25149b945858b0a26244c084751e223c642f983a3166926064c084751e223c642f983a3158926264c48a53165a2ca45978f310cb24a2cb49498997e22604557846f0cb23c6ca348ab30de23c722c2c58517d926060bd94168b0b1614599897188d2515a2c2ca8b08d203040bd8124861f146c2254005835a0e2c0e081ad07160de405695ff0aba051c0e38ff11fee13f42b985190a36147428f800502e64a442c283c112ba0c3c1fd85cb0b9e0c1a2c2d4a300be51248f280950482091c2c2834f100925ae23786b68b0b0de416f831b09a60c1c22585850e7725ac6f58f11083e3c52002c38b035a071c27e85730a6a147c28e851b0a3257fc7fb8ff106f2051c056910702a65124155835d022605a416f9447076225c426983c700d6112418d820b01be084411d80a5015e0d141a782fd059e1b3c32783811066181482880051302262439d8d8901f23bb24c4cd8301f23c624c0c0c317323fbc53d88e115f11cee39d87391e2e127c3b88c70800b37046fc8ddb1be600146eb497186f2512416f855d09b2112c1898981068a3dcc4b8498185f20d3c12a82c892e351241d88345015e4dbc7d180df04de0a1c02a896b1d763c446be8f131d4608941eb8080888b157426584450a6525ae4b58f1b083a37d24b5c41b2d15219605780de8ff311a46bc40ad871657fc0d68fdb015a1b3436181c1038e548427e83790ae6146c22584d3028e431a0b2cc4707463162056c38b059e0d3c05640b190ca10f42b940ad87160b44124824d059e57fc0d681c1038e13f40568173099e019c9ac80df014a02bc05882a70b7a25ac4b840ad871606b40e081c709fa0b4412482cf2bfe059405280af015a02c415385bd12d625c4294897d100905961c581ad038205947ed81310ff213344be90c706f11fe60d680df00d60e2c0e081c709fa0b4412682cf289257fc2ae84d9240a25143fc851b0ade032422591c90f2e3fec7c447f9928a0b3ca248980810300bc0ef87f9010126062b9855d087a11e419b80c91f1125f629484cd0a320e2c0d681c1038e13f43cc90f90ae525c60e3855d12e214742b7854d0896134c31e880492e314cc3b08fb292df17647e2496b8b7a43e42b989558a9a4d72499c63712652516393872306f124ce9c08fa504c50cde19c8336922f043c09a48ffab3a15b22d0c189257516761d792932c5116669549266894f1ddc4c08917131616844c984e7094e115429d856710fe414442a887d20d6009c070847b12e21664a2e8997238a0d742ce896f2a12586c4b58955128a062481145a1acce16622cec02701c2129c47f8599922e262c3bb898101c2009c253853908f625c41cf859d0b420e7401185990b22007449980df08a6231433e86910d8a21f44cb896b20d659ac8fe896f17464f3a48bc02701c2245c4cb86912d1d245e0708027094e0e7c1ce8023003a245c4b7897d01be114c4b586c506ca5a324bec02701c2129c47fc47b12e20054011801d0e5223fc049807b1a69) (q (ReplayFast.packedGroup 6 0x43ca663c147231e3d943174517a32e53cc16f85e70a2d331623b86b899833ff49ce4cbf81b63d4265ec8dd0fc2063a28bc20904161cbcad244b5828a55d220cc7672051079e1af91c3096a1d542ab854902f6079cb1c87e720a2145c20c92be83cf05ec0f3445d8ece117265ccbd7231a2f6265ac99d0552057a411c46f0cb2208a658c0bf221d32be4598883116214f419182b92a02550c9279122995314f4a9890f72cba05e46544cad8e4e44b2655c4f5214132a606991a8994f1f6c89b4ca590fe483264fc17b10d53276089958699370d6ca464c998566434a64bc2711d2a3b0413b8dd2991f15043aa83250e361bc48bc8f62991b03043f0885b242221aa41cc381106220e4645d06b212a4492643c54908de030432c882310d5321648b8302943f09b4967818d0a6527a64cb89e90642287a5fbc4cd25a912ee38c84bb23752fb62a491be9747501c85b8fd496fb11f48ef4b6383764faa5aecf5d239d2cb6281910c8b430dd42d04af980be110c4fcc0af01c527b64f68d811c0603c472c49ed93da03d407e8d2a93db34f40798dfe939739646a180f71b59265e5ae89e916c5258636186c508051b962d782311e410fa62c593b4870f028410b827712650a6e37f86e4835f0014361829b088658947b780e50abe06bc65a83e909050a6e14d9335070d23ae0ec833527910e1e1c386c3000a0b441268e791a9203e46da48c58b860924314429b853600142368e7885370e1c36188eb085e176c002829b0e7618ec2de8697118a256c5fb429b8d860a6c167495b88de39e2475c6c311d60b3c1b380e4928f13fc1fe48eb8bb61fac39d829b800a0a6c73548c5a3be15ec27c8626917b39c46d6488d88ee2d52411c5130a2a5944214481fa6c235ca407c71521311eaea6f8670863f3ff418f4739873a0384056869108a50a4e14990bc8b5717042df90968023004404a44cf8a7a2312248c37d1dd50cce7d985c905410caeb068b46852716fc3a7428d856e2d620f3c35f03bf4ff48e141d3835a071a0aec4cd099e0c62019ccf70066079c665815d05260ccc73a830682bb077c0ae81d3051a345419582ab091e343c68b931308420f34a4c8d0883bf077c0e989ca880b1704af7432b891e34542108d09083e1704af78d0a851b00cc66041f187e647920e9c03304fa3302019ccf70066079c665828d05f6074c0f8832b0c821724202432b865634320f8c1d3098600cc17d84cd0e9a079c665828d03be057424784cb03e23e5c5be84910b921eac0fb888d0bd912466578d130932340a0f8c1d305f6079c6658333006605740f88d0d195e344466e8d1319ce042c2d5881f112e1f5c9de41f183e2079c665828d0c8210161a886788657344c39c8ce683a7123c92f8281098600cc17d84cd0e9a079c6658333051a077c0ae8421092234146808cdb1a0e338c31985d50b52074c36d873912c2479a019c1df03ce332c26784c30656200c67b828d06660bec9dd817300660a045a3823f080a03dc6424405899a133c18d84211916101467140338986133c0b98803091e32bc6478d0319ba344c67380330932055c09189ed0f8e08fca0a8cc6892310843538d048657170c0f38ccb0c821eac148832b0c161b1c7cb867906a233b420e8cee880b055c4fa432b83ce332c45e835119ed077e0ef8213043632e40ef821f043a086c0f38ccb190e338414693bb19c9077e66481e719960cac20285e103be12441138229190e339c24792b10842338a248c21116ea03b464c41df83b2124c24881de880b0cac202822704563392202caf919790cae20287a903ce332c20287ab04220cac644828d1f2e265c645432b901e079c66584050f560cac10884cf098608cc670828d1f2e33a40b98ce719c60a044fc480f85f632241198ce09007123c92f47ab83b2124c24886410b921692202c5e1080a08cc11b8ce4880b17842028c8d046a321a202c21103ce332c2c5804303ee0a342f08cf10422079c665858b008607dc146823519c10cae19585e1195a08d4653432b86561ea46428233194d0cae1088ca5045632b45ba8b2c83bf19048b141d7843e46520aecceb03ce332c32381d9099a133c0ef81dd0f5609bc1408fa310060cac136832f066a005c04e8ca919e6326c6788cd703ae00cc11a81d30216330c18d805b232a25a40ae432b83be14ac294832b05f60bd41a0432b83ce332c3d5826f1f460a04407821b080a0caa401c4930922176c2e185a4880b200c6798c9f195e344c199858519ba1ffc08584052779200e68c81d911d50cae10d8ca319fe0df42c2832b1052200a407c80f060a330c16f88a8901f0ccc4078cc88f57077c0f38ccb19ee0a3419982fb1f46203c26684cf0636079c665832f06922e2c1be8cc5193a32ac67e8cd9039e027c02d8033128e042c411895b0f55203e26684cf192d077e0f38ccb03b20aac05b8ba304de2fb418582a9101e174c2f38cb103be32ea658c7f10ffa57046614bed869e2e8e0f38ccb0c8e076426684cf17460ccc1838bed192f22a4197831897db2fb415582511b42133426782f306362d225d1c1e71996191c0ec82ab06020c2c16f88a917da2e8c13e8cba97db124c24892d0974709446d08b46966b0d3c5c541e799d6079c67b82ef198209cc050882103bd2be611a8cb891d723ac68741e783ce337a4dac9b50fe1) (ReplayFast.packedGroup 6 0xd3c19e86ef01823762377c28f060505fe192921721aa30aa08bc32100f20e14b1580fe80170c9427788d50dde1ba438d8549288602fc1588833106a36243ed9051111642a40ca818f2b1a50cc0be817f022e19542ea800a975347f45d492be9e2b300471fcc031c7e2f3a747c1bb22f538fe7478e3f19923b0c8ba8b049d8743ec15e8c071b3f0d7c0bd83811b3e20ca71fce3f179d3b06798835d01a606d271fccc91d820af45ff80c11c7e034c88b8b049d833324747813b033605ec0e382bd17fe11ac27388b325b6222408987c529de42c275bc3750369372e6e5818e977b07045de4bf78ec215345fb4e8f9416300c7478eb7179e332487d8ebf980e416c5824e8f9806282c6008c0519920c94a6e8833190f1f6c6434e758a9236e2734c05910ed111622284d89ba7066c0e081209a3b0d3cac04ce98bea456c25f9432999304ec5ef43c58822193209dca870276374c1e28c6f82f638a25fac46b08ca31ba5f5c6211e5d28ce0a3836520c50f161e28bce93ff023c8cc44b3a6620a8a0bac14502e90f161e28cc902750f1609d81bf17fd0e4e84a920c871306e482f434d960a06ce4058bf4829b1c6c23786590eaa1514734413b950e282c09d8ec3069a06241b381bd261606cc97f84c9029a15ec23e80c107264c546dd82c7146634721a6c13b1d860e248b596191c8e0334062834d058e27fa1a6c34d22d62fac3b0854d0f06198c3c096191c8e156c799847d26f63a3c2618a1f2502075417a8d0d0a5e4d24a7343899d8604ec1c492ff01820f1416382c51d810f16761813b07124bfc1c983651d7e30aa1c4c13b1d8633a41b2838b071211f41e284f921ca59a41e0851b089a51240cc91c928e2188c844925f04a10f1609d8ec3071211f4674838b06ca0f1406084b32c9239d478e4b519dfe4662259cd8108d230aa1e2c07b18550e26674838907160d941b4813b1d863c5484684b309f211fc5a893110c460f1436c89930cca31de1fd83c30d3d0f163119237078a095a259cce906d231dc259807b1e6512ce2a38c6b18e22ca43aa817b09652fae03d8bea9e2b01e47994ce99e2a0d2c09d8ec319d211f478b84f921ca0f0428d931f089a099ca24949f23913c5e761813b25c628cc04c847d1b0211a45f54ce98696550416280e11e2e3d74872847f0a3a4c7c78d8f9504d24abc36a8ce90d3d3d761a592e314663cce5828f25a05a2fd278bc0e506964b8c16280c11e2e11fc78ecdd51b3203d46f74f1b8cd6185436c4f17818227fe51989fe9e2b0d248464ec1819a28cc7604f1382f65a7277fc00d2c8d31de59c880b18ed10e6060854708123a9421c4ec382763b0c3b0854d069a1e0c3c085c5179e0d941c793e721013b4e23c857a9d8730142c88c009d83026468e4ebf818201ec6da96491a9118f639191050c793aee0668de2827704ec5434179818238fa09dca0b027605e475bd153179d3a8ea2a848482f304ec5ff81c3179e13a41b2834d05be42048cb914d071a3e6c0bc92970601164632c846f1c7904ee5e78ea3029e445c1b3834920ce255c16f95d52a8245fc9ef81e90e561c5c180859102753a8e74a8bce9d3b14b429783409d2b0d941a492949d1b41443ed964e9d0f43ec5e74baf8eaa2eba664c34906ca332273ad44924452ebe2a49573221254c2298d2450a622eba738c53d173937f605f82b115ed1d1e3a38b9c9be71c6c99e4df18b8617343a6497992f242126f6c35f2abd37a66039641180937860e38e6a9bbf3f1c7ca8d049ba71ca45824dc7a57a57526e2c3271dd5370e26b84c90c421d326dfc091229136e6a9885152ae536de05f818e8277255c1b2908104ce3c7c1b282df02ba149496691970312053c88b83411ffa228c7b591590b8a51ea005c877001604ec8014dafad2e43326d0c76717ef06242b0837524422fdc7a04747857a54e237cc6e70bde1d1a2d8c7552be614ec27490592a2241b443e887f0e3a1c7c83590510f1e56342d886330df136268fe8325227623b26c2d2d722fa53a26bdd4d124ae3d4a6abceff1d3a0a0c6ef4d538432355a6a1c2a90542537ca3b4d3d81660cda69bcf9d2d2934d69d48c1a9a5702cc299416f89fa06ec0a1816e8393072472f444580d6132c2998445218134666b98ea104623c0268acde31e0609ec762421384263682399c0e10aba4b9a36fc6df0e65344e2c78d369a23084c5a34d0f801a59ea683cd071d52354c11b8e969a1b1d841a242739daa09cc76242139a1a341c9d782151d9a084c75b4215842a4a0a686ce9b1d2e08cc10d8d53275e3a1a684cd071d363a5c1198d529a0f341c6b582271acd341e11692aa9a0b3b14a5b8ed49a070e741cf844b01c134061728fb899ff33cc2254cfda14e4612679cfa3259e1132677d0bb03ed33b61a693fa99d714fc0d14ce98daa176c36c4ce78026009409a944e99cb05ec09c8daf2c89033e01080ce8663476c818930084e709cc6f14275866209d467282731bc133967618275850209d46e24ce38b8617249964a61891e590a4d0d6231341119e23383a3084d09c61388a60992f18ec35d8fd694c3325c671828314c1338e6dc82791b8526d605089b52bf9338628186e72179337e902862c99bb0aac07e80f11c0d336e2c591f499b3170c3144cc78bc24e746634cd786da48e2665c47725be3c92664d2cd028e)))) (q (q (ReplayFast.packedGroup 6 0xdec16f906306360d741c088331cea057c1a785b705a2333c16cc4d91ffa482a01ec0970db600f450986db012e00f460d81190a86419c7b08b0c807b00f48098a0f0a8604647b09067161100f660a8a1502320af40e4803d03c21b9c83382df27be38e457541e18a86127201ec4e3057a04640e4837b20ce0b7c0e082cf1ca6395c71282fd05f2397471a86ed0dea0b643eb87f103c2079405f8657007a145446b46db8db62f5a47fd0a70e991b6e5e98543092e19443aa82bd1406046427186570392127c5c48b490dce0d3c0f4830b190a010402791872ce22f2a32bc0bf197a55ca328c09717b116de0f4834f070220cc82885b702260c2c18086e7066a1dc43b9864f0a2a0a9c05b8af68b6f07a41a790510fb62fb48a2818f0dce1dd405b93df0c9e0cd4153449d9eb246e48ed41c9864201e48a040b986f6072428180b90e4e441c0a382df22fe0c6c0e38cc682fb3ca443f860509ba05f205cc1c9012e02e45eb417d918e16dc24e40b981722f4c1bd817d038e39ac1a782bd11c22c545778f891e5105f63aa85030a860dec0a182bd17a21374794874708ee23fc43e887f11120d7432b865b20d641443e291fb116e034c37386ed2c5e44b43a481130e321c848e59219072e1a047cc817d069e2e220beced52a823b141688b89004e3c5a05ccc15017239ac1a78c371e5221fc73a8baa817302e41a78c0f1e5221fc73a8b9a81730dec0e381430a06150c60784dd1e5221fc44488830fb6181482887c511620af43a384771daa0d740da80d32c5e04140818113017a02e45f691450326127437386ed0dea1dd40be83970e9219442f78fdb0d6e3ae40e785d91cd107260e486da948f072c73545b9948e320c80e8b4483930dec0e58e6b05be07242dc8a0e83930dec0e5905f05be0d3c2dc944d059e072236dc0971e7e1b6c5108b17203a30d236dcf3f17a63e94373918b06f6072c73585430db60d3c58a8aef0cb64f8279fcbd306f6072c2a18fa50dce44cc7958f3f17a139960a88fb51f7e5412730c14720c5127e8d2849e9c7305ec2a1811909c6064c5ad87dd0642558a715c9e306422ba26a4ce7f27391b6e36d835f108a2874b208a208db71b6c80e8a228db752cc4228a448b7339947308727092e04641908e2b26b60bf417c8e7d0e9244cc71c86db06360b642f087d704161fc412285b91a913e962a18fa51fde237428a8fd69fdf150c7ac8fa51442288c46e900e9faf1dcc61a91d114413e9684a88711e52476c50e4c2b8776115c42e91b08f9b03048a58f3082c33ca443f905110aa150c7d28f5702c214543e642ef85de09c2560d25f1df1228626f8ac0873f3f141ad875b073e52bc33686690a36228483e8c2b2af13f1638190709f730a043ba4fa588da03049f94f9f857a304230bc58b0c2e51427c4ce7510fd12462488ef29ef70adc5ab4f6f85622e5a7a7c12d2c6d025e87d80969ceb1f6c8288e749e8310840c74d11a4423444494497b858625ea6acc14f21e9025e04b8bd49a231cb47b84cb380be27e21bbc72f06ee4fa24b5c1cb1b5d24e68cd866721cd24d61a7962092530dd47a04909a4420dd426b91fa920f0dd40c483468873116c21c4531807e57ac06440cf81e6384a04bc531019e025a450cd4d27950c1e0e388a0819f241c183819b0e464dcc93b968f0d761b0c1cf8f8d03aa0764484834f1a22033c138490985463a2c68849078abe50a49f78f8c860f140c3918607225a1c2c38083068f37238c65943078e465a3c9108689073e24c42d240978a620c1c04b46fb95be40ec588430789f61c8c1bd830703362ee428e879b06ba1becab29300860f0c1c37dc6fb01c213ec721941f24d21f4c37385ef12120f6448346038d8e1aec30191dc860f1c8c91086fb01c213ec3918e4321c21f4c49c903b1251025e2988097060e1b9c0cd968f0d121a341cf908520d223ea183c19b092e41c41cf8307204d0e7e1cf8738812f025c2984837a0a65442359c01b0026024c7a7430783b6004c01281d5026a0c1a04bd68f0d220384391837b24420714346868921f6025c3a489352109025e391906f2d1e1a44070868d0d1243ec91086130c421b0c9d38097210a3e7a04bc01b0026075449480971ab114c629886b30a62140c15e965506ba1c8c3b38799070220dc458867d0e461d3c2f7896a9e37165c78d4f6585722b72663d46d198d3d7684e92649e7f0d743a34f1da5522f32359d01117a514c62988f1d141e3c7427d837b02b6070480d953b1eea0d7428e92650cfa3dec50986b307013cce27d92689e3b0dec08c815b03823c72298cf330a62280c7bd8a0d09ba150c2b4887f0fb6275c0bd953113e6557457d835d02260b7c68e85168a633ccc1bd81cb0a62280a799d0fb1e66056c80e8afe9e6743ec5e84f2fab7630d278ece2b1cd60bf4a0f4f1b8b361a6278bc26924c53afe8428d65129a169237cc709283d1ace32c8833106e4144458943b0df21aca743c351246a539c8958f3e9b4f4a8c6c4c0dd0051002e601800b141530ae87382691b4d002e664800b1d0e3afa4bdc66b0c2e1b624bbd6191c8d002e6018a0b1e2a3324005813b0ddf2f3c0bfc1cb20bd002e743800b2c32391c158916b064a0e1441a888b21524294373915302fd002e277832512ee25ec6038c050eaa2354af98bcf0dce0d7416f800b1722) (ReplayFast.packedGroup 6 0x421423e96910d16034c22743118a861bb44f1831113b91bb68ed886d11b222dc597903b15d10d86393836106be2834add8d4706422e0a1b0c37b038a125c59e89e115c604640f083211c4e1b9c9ad918516560d8403f8d3e8d67025c0138161088a04344608e430d660d7c50195bb1a8e0c845b246b38df62762086c10d0dda1acc38f901d14291c7e4f28aeb06424b64a97813706ba418a376c10d0e4e0dec2ad84fb1c862ee43a7874b0a3217bc37382df0dda41a44878911146e0f649be8a3b08fa481c26a8da68ddb2794575903b16611ace2a18b85167e2914190817b0232138c849410d821a2c6441e8e4314462d9c81d8c2e8b735904b2c8a12888b025c0138161088a16e43598f2910fe414410885430dd91ace90089a314861b9ca6a89f113c22bd408c80bf1b9643da2dcc097004e058422285b90dea2bfa2dcc097004e058435984458b7211145ec46f5ac82596451046ed95fa2d74376964114251bb6794887f20a221f483584dd0a86278c47988f120ee41b43aa900f2b1a1bb437a832d0e3e1e3c319889096bb3ca443f90510c0a1f6c2a181192cb248a40c78421257e2c3257ec35d06be418c586958b1b8516e608682df16ba13742b185431e5216e443f860510362bf436dc34f0db52bf650a8f2910fe41443ed8543023240740c791451f722bf25aec35d20c6370c37391d129c22792086c5630219290e5ae89e12072290a5aed1db10d221b47c788d9260222dc59e49f1908a28324d1c35f160d1ace01381610a862304721927121c21b9c38c874720821acc8348b169183230458a8f2f143923061af8b14888b480459f88c1088920f6a598445967e320cadd8a4482c3009c222883d02c1266e06089f0907b432c384876103120d448af877f27961b1c681883c82c311140138161028606ec7d0851f03624bfc2818b6324b6017c9cf927105fa39aa3c5c2b711f905868338445004e025c4cd816117a21374794887d10fe222483590510f8a2f5c45b86e70f1604440a18503094e2d244b382b710720d748fd80d301ba036c014812d24c258bc045847317951e2e3aa81110286140c3108f4f0e9a134c38c906d0f160d7433e91fb2b3e129c65f8d8882c32f445eb81611799266e5ae8c0f133604440a185031e9e306c2a189a323f6037406d8995175b129c0144b5d981e306c0b08bfc93471374a88887f20a21814310835d10360aaca66834f17d607a436d8725066a1d3415186e72989266e60d84dd0222050c2819511133622241ae87c523f6034c06e80db134626845b38029056e04b4930962f011611cc6174a1985862faa4cdc4dd0a86206c3e6c2b716b511162228b9f0f9923f6234915c8f9b419c3e68027088a266c47e49f196ba063a4cdce430a861acc50c86e7133628d44f8846903460adc03e8e3a9433125c06087490c260ebc50083a31431280677c8deb11f30d3c06646b389f6188493886e70e161d3c30386b31336243451a80c109be0e8c23491cd11f228e24cdc543116e286446e8871034523f63e68097142923e623e8e408f9b11143e6919f0dce476c43987e32d091f3608c87cd0dce476c43987e3226d1f3622280271c8649c408c80c1031e1f74854886d239e2d7c3abc3211759111601384450eae2834794887f0fb606243b084970e124a3c8a983510cd24f2c3bf86631e0e1f3424c8ef9073633f41d747cd9402063a3abc445023206243b0802706f61c24947915306a249c43bf866927960b4c33187cd0eae3ca23e6c119018a063c3ee886d239e266c67e8c2c8eaf21fc3ed8db6888b025c8338bd720ce2f6450184e30232150c222951110fe1f6c3029051031e48a421092be888b419c5e8417d888a445a0a5c17d222d009e0a58b9f004d052e0a58c09004e1d5c584901d141e44a45e94757804e1a068a98bd282fb034c3e6414b86f605f404b8027029644a41bc83510eda1a043a381c71ccd1d1e1bd907f15fd1a061bd8379197105f60be8f2911121f142a1874706f63b0224ac7272bed05f6013814b22522f420a5c495004e2fec0a58097142a0d44384876d0a86275c47c88fd02f6538481b906114061d643ab868105be444c0be4495941a052e0138bfb012e331c1a88709196e150c24b8da31e52407443f8aff0c0a1c9c16f9229060a0c0c1d1804d160604d427f8fd3092a052c6d3c2d90635368e08c85431ec22c1a663cc0f203a2c3a65ec37b02fe2f425fdc02722a6280c08c8f5717a12d160bd835f11ad2bbe0898db6821b0434511478d87463be214dc7610e420b9c14d449d86b64f72086cc37203a2c6205cc35f0f1900f6384810c804f12746098097017200f424e82bd09f6156c1bd802705a22f5c393814705be0c6c66982d8804f306c01384fb0ab6150c586817b06be235c1a78bd70e4e051ca1493ef05be3d3c18d93df0406080438590851f7e532a1f0c46f09be01f42fb83a3216242cc1f048d79bfa391a013c111057a13ec1bd900921c6050c0dd8b6306ba496c0968073004e3ce49b082d10182368a013c2bd01a6009c4c78bf11b4e11d45fd810521b21eea36dc1e927be19468aa8300893b025c05c803d093a30542b1854317a6051c16f906306ba19440bd903911c237f437382b716aa4f7c0af4651893a2c242dbd06717a51276809803d017213ec2ad85630a8619440a382bd0e4e)) (q (ReplayFast.packedGroup 6 0x1bb40be46ef8cfa3f0a376c28520ce2f3a309c1bb264916c63098384850b152c3868fd5280e04ccb1d91dc83933bac47c8dda82fb009c0e48761050a140c0a185b1091e153c9a983a102fa1d5c5e8417d831215840be45b18dda0a1614286ee8393009c3c7879b039112e690687571eae21fc1d0811320a257d425441c986f6072c82f8bd706f6072c82f81c9004e208c3c78a0320be25944b485b106ba12e479548238f1e32f43cdc1430e3d1e3e37786ed8a06050c5ff853d018211b4906887f11121f6c3e28f5702261bb45e746ef86f61bba3c2d20d1eae38a43ab887f022614541d0905124861dca3abc0c121b6483238fc70d0262589c93088f50e910cc647a874c8393009c19881c90e3e3cec2b0848f0ec206242a78533080e4d4c1d0811301823c9c913818e8e3f585c607417d8e4e05f2376c3710dd907260138331039211b4060854702b613d49068f5710fe044c3ed885520a221ac2898515084a0e8425486e70ee6306a37dc0c109ea48347ab887f02261f6c42a886b0a263c9c1d0962c8ddb55c491546b38182208ca1f4285ac1e0a1225cc4d7200912c6a5a905d06fe12fc25791428867123ca6f8fb28663056c60342858ec206241a893cb0ac2153c0c4848f1e764d4c027870709ea0a6c93692a71f62537c853923d0b490586235856b10fe1f6c42a905102c107260ad8c0e82c350ec37386590eea108c8a283a1201901fe27a870712b100ce26f84570865009e2a181c902c201fc5a2802709725864608833105be150c0e4816100fe00cc5a2834f09720994b0c8761004e0a141af817b092e10d45fc84b1018211bc5ab812507c2034c5f786639e8e210c3c244b185be0d3c0bd94d503d21b9c1808113249212c45d04657ad0603fa25cc4b9006701fc0e48543006519560a382df069e04440f48f4f065a20148408fbf01060804944824f06360014269942a850b19547cf41dd83ba0a120e4c02702c2072419891751615194683591c28393072432880271421194603f835f1089072601381c90662454c58541c9804e2c2c19880270cae0dc488b8c1701a6009c50882df004e04640f086e70ca20724331834f210209a4133969f16ad198e08c81c902c2009c08c85630a862d5c0af80bf222a063c3ee87df10da1f04914810301fe0f4c039923717dd195e013833106e2305c0138a11004e3e7c1bd811903c21b9c32b834f21023b5413482672d3e0b4232bc07f0eaa009c0b085631822195c0af4655ac32305a328cf7b29aa3dba309cca7106516e628f90ac840b14bc7df864d040a169225cc027182d1116328830286c30b7c840831528e605741348ffd27290cb613482670b4a00a4102c73104090c4e16f908122020c54a39815d04d23ff474342658e220c4a0b0c07f004e150c198816109ba3ca443f860504ca0b7c8a9835710363dec36d8f6e84cb01fc0b084dd004e150c1bd8265038e39ac1ab881b069e3dba132c331029e009c1bd816100fe3ca4444883b10fe414430284dd0a860b7c82f8371222e06240e591b702a645fcb11919728e61cc403488a304221b6c7a78f6f23c20e14196898b182e2e5c41280290eaa1dd405f86551012027405782651b910d5e1af8b0a8663009c5ea4161804e302a04bc50129f101fe0138097183100ce0609638804f01fc65b83310a06058401380330c0e0d5c1b08727028e0b7c9008cad220e0c6c10582d9273a003400b851902e603248ee82fd05fe1b34363899d0552391a1b0ce4306c20f645eb436186be05ec2a1849720721b9cb1c8749225a02fc309871926a20ebc8e1834f1df2239424c92f486af140c65b83570e4e50a40a382df27de4804656937d06363fd416c844502e50d5e1ec8b171c86150c1ab849716222b7c1d1807d0182280493e91e51a510d5e87092710e321b9c3a390408067009c03f833102c216e40198356834704b40f9830080670dec65b93ef0346051c281872705be0c6c16c8cad0dce05ec2a184b91e520d84463887f02261f6c0198194897332b437390390cc50d5e198802702c201fc2dc835f02f60f642a186b3186a1374794881b10fa21fc1ab84b88d6759045e8466387b230322dccaff06f632dc9f781a30a06051c39382df06360b6465681c70f35111617e8cf6866301fc0b08027012e0cc41ecc7610e122cb48658351229e184c8af877f0a3e198c36393cb1a06429a198cbd9028e1c9c2818cb705be0c6c19885632402441c656860705b2082c9ce8519001a005c93091dd01920bf417f86c70d9a32d2198cbd9028e1c9c16f831b196e4fbc587850306f6068c16c833118350d8626e814720c60d742a1881a8663051c831835d181e05ec2a184dd2a22557443f87db15f6065408980328347051c39382df06360444a1485030c423d3c100820303461d347df80291d7e0bf4385826b1ed90c46853937c8347071c83d407f82c20dec03f89b3038a552a086c709251e0d4416f866921b901fe0138161012e111408681a3062216e44eb87271e522204854811923a21b9c8c283311c562cbc574807f02b10cc62a18f2910fe1814914811920a21f6c7a0958c86233ca444090a90dea276456f81190ead068e04b802702c21114086854306f61acc393836109f6390c5dc86070e9e1d2c28d85ef0dce0c441af90390662243451a890b03460f644348a391f1e) (q (ReplayFast.packedGroup 6 0xdec14d87b885e3202c5e641c989e207241ab813105e21f545e942f1a7ae0bc47fb43578b222f5c7fb81c909e2051c09893d702e60bc61f98fea83930bc40e48c130392284c013832518361c6c1ef8ff706ae11e45f841c98b22283c0138325018207221abc69b1a6a3bc21a6c1890a96156c247837105be588c8bf87310e5605da14dc1890ece0dd414d43318d5a3c02178c54b06f636840e0429b8a96123c2ad853301660d1c0a58342832706ec815416d8a9636820a5c2f105e63f5205cc2e52359009e01380b8820716ac313407f853620ca013c03d004e300c01e8331029601fc01e8103182e2c2c0acc54902f640e43738fd50226064c21b87d8822f0d3c1804103829600f460b810320263042081c03d0296305c3aa816d1422053c03f84f101820a6c3e7885f0f7a0d5c1ae91fb01a6040c7b78f7b06fa045c08993d703d20b7c1a784a0822f030401e814b182e15240c781590fbe01cc03d80fd10b22fbc5d286231af60d32081c0c1007a44fc081811701fe2fe42348b5700e62e945f7435780fe00f40a58c170eaa0a6c47291c30e320b7c8bf429b8a921f6c82891512b9105b6309807e829700f40138c0302960a6c0b6807f007a0dec60c8713280e5524099854d1b4a2ef4953429b80fe05b401e814b06ae2844585817b22e2151c3f387db075a064a0a5c07f2a92044c14d803d029630421d6c1132a910a6e03f84f10a9a15cc22a94bd007a2fe40608713251905b601e8331007a01fc8a3816d1f3e00f41ab838110661f6c64f8b0a82db01fc8a38789297a00f45a1835702da05ecacc8e232d2104be3458269078904362ae87312ad501fe086812f09ee01fc01e87571eae0a6c1d091d6869b00f45fc4331a1f6306214dc53d0f0a305a0f3c1890ece0dd4964960f2675058620491e8825f00f40138c02821b00f4508812f021a00f414d9659161504be086829b004e00f4005812f167605ec09c835f25421f9c3f787db11da079c640854f0e2649b433684db177d04360b0810c853702e41bd817e82c343ec05c403989ee054c247813105be465c0b98ffd0f524e741208e2d1d2e3b1c01c87ac825f04bc03f803d182200f40138f15176213dc0b08c1682fb1c541d6913082db00f4585412f86f6072c01e8f9f1cbe54f4167410d807a306205cc03d17a901fe605803d804e05f401e807f01721bb405c84fb179e478c6568e430dce0434097903902f621ac40587df0f8205b4a0e847d16f21e2c635416d96fe1e2c638412f821a02e45e78cad0dce390c27d91e315c22ca415b88fd0f7a414445b8b9f166d04365e78e4309f6478c086817b10d61f7c3e0812f2a420d32097cb810f1631ca086d0fb167102e627d837b0f7226cc09780b90e4e478c721874b0dce2c141af810c817304bc1bd87b913662c4c05c86e72072301205cc0b9180904be1bd87b9180e04bc1bd84fb1772147428d87b90e724994344868d12f104be1bd87b9283e301a086d039147e2dfc638813926020c8479e40b9a566286c938832116c101fe01e817d021a01fc0b6829b025e1b9c38383312072304c37390390e0e1c9c0a38f7909f610fc44980b922da044c9d483c907cd10fe37390390a9652ec05c811327ae1f54a76904723690cc61988c150e0e0cc42c88c1a87cf152c9eb8173208e0f9c04a412f80fe1c9c086803d0536051c7bc854b09f63f54a03874d025e16ac1f283b2886f41ac0f342b982a2080418d416d961205b42c882b919590cc62ad93ef285210da15cc707161905de7b581770b4901fe01e810d02fa0a6c15c8bd3066201fc15e8d9f2c7a30ea03fc07f17ad0cc619882bd11c22f62198c17b0e4659543b387991fee0d7415e95172b6e04dc7bc843f17990ae658485912c7a2c3214dc10d007a05f40b6c37b0f7104360be8027021a30047618b04821b009c5e7403d82da506c0b6803d004e49e40868bce807b05b40be80270e120a6c01e84f50a9e3cec9a990a12cfe16ac09982b90e120d4416f86f521b90ae679d813309ea1c24850922526a500f614d91290aa60cc414d90fb057200f4b2c8a0a807b290401e916685732ccc57089df007a0ae22a9c331053644a487d853d0e123f4c5fa856b111220ec43f87db0aa605ec26d86fb2cb2538a37dd4d51775154e3848b33007a557ca6a8af2807b0d7401e429b86621bec5e7878f0f363cec0898bb10aa65964507835f02f614f481b87532cb20fdc79d8133176213d4b3f93530a9e1c241bd955f05a60d6c88892a729be199c480829b1e5a429c91e455396ce288c19085528f372ec43cd8bd313b22b7c15cc56505720c84839479b8e8e2c623c7caff0f1e2f4c29e916702f63d2479d8133176213d4b3f93530a9e1c24aaf890113ea49b433394df244a23fa3c7c76d06ba0d7c65c46fb8e4640149f1918d06ba0cc4589916714351bd638482df24da0c0c33392a703aa183493f433186622f420b6c17d004e05b41988c6f1eb62c12198cf5b17fd05b60be837b038e009c198816d0df62c4a198c79b06621bec37a87890f1d1e6e19886fb18de401c61b46fb82f638a46184331960a1bec58a416d8a061c34098962702da49ec198442b8cbe0314a1392fb0a2610aa376c70d0dd91e3e3c7871920091e3e61a8c37143a1d54b2941618a7a058238fc88910760e147b28b088ddb44cc38f417d804e) (ReplayFast.packedGroup 6 0x454c50147ad9c8e033405f8de28eb33c4493e8dee8e870354178d6191c8e030c178428d8dce467209ec543104a009a08bc0d5027a1d0cb0c8759022e0a34747809a8eb3454c04d47438562391a146c2bd182904f606a8027007a04f41468743246a0b7c87d9175127e25040a384fd0ec2156c1bd961904ca2d0432a82d115d60c8c2fa8ccd2ad23b2a146c0d5027a43ec3e591530b62279209ec13d17b23a3c57f41178f96035401381170eb2009c06a83530232150c1464759942a2fdc4eb413d827a1f2a3a1ce47017e0bc61a88eba827b03541a88543004e045c09e8119051b1fbc37387a317b1045e1928116827b035408bca2317ee276206ac11705e20d7c013817b027a150c16b88d701aa0c8c27087c305be2d649ef813f9a3a1b9c0898ba081ab045c178835f027a150c3e182d702f6009c38d88d705be26344c880d5051a1f0468e86e7022648fa09ec07f022e1eb417840d586be05ec013901529ee3e041c1813d027e1bac3798831106641ac7bb94350fb647c42ea80d512ea1d6443b44b7804e13841af817b0e36553c80b84b720ba0dfc08d8115027e1bac3798759106220d47bb943511160354b2687428f87045c17882d717ad1bee27086f1093d0bc637d82f1161a45d45eb46fb80fe00f4005854305e2009c08b871b0df6284c08c8325247e1b9c2d887c185620a34a6a8e468963009c08c832509611bee1788bd68937009c582831708bb0c8c56e42f1822e01fc01e845d00160bc437d9013141d117622e917509fa1d542a480270e3601fc58284e1062e1bc4b0982df22e60c8c45b849f06fa2b7446e81131a3a1f0c43887d529da2bb424d8073160602fc1e8810688bb01fc0138bcf15fe584c1ae900885e31d542a480270e3601fc01e800b09c20c5c37886fb2c2645cc19188b7093e0d74501837d13ce237408989d7222e0b7c3e1887101a6347488a849b13e602fc07f807307aa48dc50341b39c8a009a08bc117036643ec5eb41b39836045e22e81b3022e43ec2a182f10d662f4a178d52105e1045e0d9845d004e05ec5ec84e10de22e8408982df0f820adc15894cd2afe045a3e0c37b004e374c0bd8bd905be13f427086f11742044c3ea814700fe1f041918b5b29d62fcc8f280c1074628023e0c3850f9a54cc418445d83661f043ec8b0d08ba52ec411482582320c943f7445d83121d9c1ba92c92a4203846d7845d1b4215bc41182b1051a25ec72348239d1e16c450947d983661f0441187d921f62bfa3ecc0270de21f62411c6fb2a3d1fbe81e84bf247d1f0660d87c10366009c3788b0f0fb313f40a181bb1cfa238c73547cf869e4fc416181e904ce0a8a3e6d50b0e8116c60138325023216c23e0c1b318361bec50a41b38f961f0403f803d1e2a54840d947cb80fe00f4060800b160a06c627e814303763e846da851f03624d8492d47c180fe301a3d6c2d718091e6e91793d680ff506c03f478f97860d0a3c5c45b1ca11dde01f94208bb3176434347739a064c623b4c70b129909961ad82648eaf09e44da473986f627a2149c72705250c5e18b80268e6358cc013470788b63a9237ec767120d1b9601786e48df73df401346f58a8648a2346c5af211d1a2609d8aa28c97012c8d1447b88f6446a290c5210c95189e4598026807b1cd401e46138d1a1a2434880e10b490b5e16b802682ab13ac0aa4085aa820212216d5cf085916ae1b98fa88aef11d47d5455d815e4ba22a9c7251c8113462688b9289430d24ae1443f86ca575221bc22128290f9e0398d7e86af115c851431f88be392214dc5491b6507262a584f105520a8c054952680ff01fc99240bd818259d204dc2bd161101fe03f813127ae152c2bb8715017a009c278809b06462f5c3ea904716b2504c1d941778e620d5a04dc1c902ee026a0e4c0bd00fe06ec58640bd813601fcad7802703761c6c2a4854b0aee1b9c820835d0e8e152c2bb87050e2a04c4278855b091e051c16f96230faa465c18f904700c63efa04dc29b183601fc013829b013602f4191854b09e204c43ea904716b6504ca4240bd8a9604c49eb85770e2a1b9c16f802702a6158c24b80bd1066230c1c2873f05561f342f7941326d102f62a487db20a22fb43b98515032a54c405e815f0f5a0d3c773409b85362f6203fc437004e072419283e7013601fc5864437804e0724192807f086e445c2a584f10eee0d340608715101e501c099933507522fc49118d20886f01fc5eb43e780fe0a6c60d41c980fe284a0bbc35f004e1c6ca20954f06fe044c41a87cb1fa901fe1bd87b903920a6c03f8177004e13bc19288d50dce3f54089871b0a920304718818f1066230c47294b9070a50cc8fe864f05564f6a0bbc29b00fe2f6416f8027064a38c44198385299a1f343bb93df0e2a0d320acc76920f101fe03f8a1502b2275a03fca1500fe009c19181890a96156c247877711f6280c4f38e3105be0dc488b917f062a1ef447280d30e621cac10091c502ee0df438a913f2232036c504407f8eaa01fc013871b20ba0d742a584f10ac6280c0af80c1222e0d3c84080af2a4e376203fd443017e01fa04dc02709de05eca49835f0dce4fe404d435789a61cac904431f82ee1cc418f429b83920d5c14d43c581da34ca1abc54b0aee1c54a9080e10e0a13c437e81312aa6004c83e949d1fbe55e214dc1c92a42)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xdfe092862710fe18143ed887d20d6009c29e84e7022e026c8f591f10a2a0dfc1ce84db15d90e7616f835126ae48d45d88147022207a416186db0346494449e893b06590dfe08b8b0c86fb026c08b836306090c4e1a7948a860b045c57f42b7996e049408b809b004e0df415b814705be0dfc1ae91972b3e0574a3984a715ba3ff4156939d15da05cc1a783130262126c586419181360b7c132866d004e0494313887d20d61e4433e91f10a2a051c088888910762204445887f0fb614f4273811725960e0c37382ab1aca0c141818113025a07540c880b724da0a9428d8267065a00741ce93f501c10dfe01381250c4e222441d811708ba0dfa1bec11701360adc1b1d011161d0ade0928627111220ec013811703420e1415b8adc86a7071c090413f88d632ba092c11700fe0dec0e3954b00fe0dec0e3802709162c1a08bc09b022e04fc09243179752009a09fc317028604fc1ae837d08c647ea09fc027062e0c8c3138889107621fc42a887d20d6139c0a191eb23e243dc28a8511027e454c5d88b49179e030479392db0746044ca758bca827f129c5cc898f16b204fc5eb431786c6009c31388811116139c96586e7056e0ac41a9835d062e454c1a88b4917125a04a4543179dd60d3c5c48b9905be0c5ca3984b91721118e069817886c7449c3134353a0ea189a092c1170136049406a826f004e050c2b0807f056202fc88b837122a60b7c8cb8c0d28e605747fe8069041615247a791e11baa09043ea888702261bec5ff4125824a026a170c12905c246b2092c027024a0c8c06a807f02be129c4bf8b53027f050c08882df069e0dc4a398315067a3d3ca324125aa46057a08bc09b024a045c31388890f8a21fc3ed826f028604fc88b837120220b7c06994cd06c504fe09f81430c4e222441d887f0fb632a423b8bd2827f01fc1bd813f21f63adc069862711121f1441d887f0fb6050c65482b106a6118423984c70a02426c3488c28827f189c44487c510fe1f6c013853d09ce09bc0a194cd10360d748fd80d3027e0b7c1b1d47306a702fc32b818e827f189c444883b027e21fc3ed8143017e32a40c78473022653ac617413f8c4e21fc3ed807f06f604fc87d8eb701a62bbc31388890f8a20ec43f87db004e0ab40a180bf19520ac407f847300e63d9c5af413f804e0ab45ad4117827e045a0eec057014a2754127413f9ab20352092c125013604fc87d911701a60dc40c4862711121f1443f9051004e14f427381430ac2454c16f811128e605748cb89a11ffa01a44518f4f03ba53344b18b990052036c0578bb5068e11843a9962f276e04c45dd41dd85be1814a6a8d1d0db61b9c089813117da31fa09fc12501362f6409f837b00fe3adc069862711121f147988bd283670b0ca17413f822206243b383752592254c0cd8b89094e24d41a78267027e0aac15b8b49268650ba09fc627111220ec013853d09ce206c398838506c62d2441682c303d21fd43d38ead0afa3a4209ec1e904a1049606a90fb022f01fc60740d580fe2f4205ec7552ae5026e05e809b01aa189c43f87db0a7a045a04dc0d5004e01fc04d89fb13c202fc158817b06be2bdc87b85090f95035603f837b0396417c50140bd817a189c43f87db0a7a035408bc1172a6205ec4eb4117813627ca06ac07f06f625ac50a40bd80fe283204dc07f06f6072ca9e407f822e026c01380bd0d4200f403f8e3f0a862d14270817b027a0b7c06a813f29a903561bd80d50136066c08b8789017a10d4013954d02f60d7c350803d00fe38fc0d98543168a04f40ee82bd05be0d4c3b082d1018211bc132812501a6198c3178b4d075e17cc76c41dd85be48d41a98761169e4d5c2538973141216c45a7413d81aa045c04d8027017a1a8401e807f1c7e150c5a2835f03660af4aa684350f122f340bd8b4914060304237812501a607745e5919d027a22820eec08f1e9502f606a80bd246a026c013811706be1e240cd807f007a0dec3b0874305be3c542a184b1168a129c4c389851306283c25b84fd064609940ee425b88fa3fc20eec65516a904f63738c9a822f045c350803d00fe38fc2a1802709c2026c0bd80d5057a118c09e8e4711ae02fca98835d0fba1f7c436881306a20b7c840844504b6077209ec0d521f61d8404d819b004e0dec16f9235027a0c8c1928265132a28542538b5b0b6313f432a413d81aa48d416f835321f60af401386a1007a01fc71f84e10ec2026c0bd819b0ab60dec09e8995142a129c27e814704ca19545ad83610bea0d743f24463822e03541a88bd90f5a03541a887a30e221d842a687831f8a035404d84a712ce24e42318f1c827b026c0608ce4822f02f487d8743182902f63a18bd281371f0c35080d506f60d4404d8e47059e0acc76a409b81aa026c01383230ec202f427e81170b621e241bd813d0b622b7209ec4a712622bfc16f923504ca195204dc0d506a21f0c350837b0136391c15982cf1d91026e05e80d5022e1f0c3b084fd0d4216c43c4837b0136129c4988aff05be48d41328ecd0caa0b4205ec0d506a216c41bd81c1017a1f0c08b85b10d4200f403f8e3f004e275c08c813d0d021b9c57f94d515b91f0e3a18b090b6303548a385b08d031c6c82285f50f6a2334a1945b180fe00f400587c30d020af42d846818e861a0406a47cba8fe20c23e1c0d50f83) (ReplayFast.packedGroup 6 0x175c0f1884709321fec783887b28d21cd4300441b9d8a084467b8cfb0afa106c6b9841d1df24a9ca78800d264a03ac2a58e13104300149ac83430ec251e220ec0a103c61fc4404826301d618dc709841d1e0a110c77e441b9d8a0284108824d1e0216bc410936a824f3c0c093841b0f1a152c41a829724be20c241ac82d1ae63b14781821104de3a8415396a90fe220249d6809d01460324709800d0096533c98a478da9ca1bec6d087438e862a2a20dc1271e06084414382891d42378cafe87fb10f6108477c841b1ae603ac709883d09f253942b989f907e201a412a441b879a093412083f31e023ae477e86ab1311049e781857d106a049c2a5841b054e185c93e8ab10f1a2b0a20dc54b0512378c20d8d73107b03e477e856f1cd5049e78188350afa049c30b8a8a906b0a5c7ce8831ac3a378a30bc82d1ae63b1478182c1042209bc75082a72d52185c3f88f0510124eb404e80a30192384c025844304bd20b67818ec50c6a0844137824d048e090478082a71d724d842eb85871c25049e1608211050e099c1448ea11bc657f43f887fd024e3e8427e93750ae620b46b980eb1c2643e4a948f0527023ae2416c169293a106e8f2961c824f0844afe87fb10f61fc43fe85b50afa106c6b984211df203ac70981270b072ac403d89cc824f0844afe87f70f9200d407c8efd024e110c78086a31e09049e8d184051dd6013c24b8e2f02ae049a20dc211049a09047758f011d72175c20d8aa5139a0c942fe441b8d561a8c77e8f0515f24654709425f9dfa097620d8ef8800f1ff4404906504ba097c70980070b0618dc0ff8f0526ee3ae2412c0a51c25148e75c86330a45208e3aa8d84903b0f34240481b9f2634ea409c1d71d7112e677e8de3083e107425c47efa6de384a3f2c4431ee11f6626a84d305b23ae23e7c0f501e23bf46b9808f09111f36542845715051f2e23f87c389623bf23d6c2c301991e46ab38aaa8f1f13e476947438d363c143a0d3a31521185e13782d1052e0a741088ea11e065aa435187f11e021ff440495950c2d1cc62428efd0e62116c63c4731890a11bc77e471f944a01f44f544b181f603d407e84b08df729340728e130db70364542468194a60e8c52b466383c63a8232bc3a3156d195653b80cd0c4f030c6f14617abbe3ae22dccaa70de21a222d8c4891df915f663684831df914265548aa50d122a7c32c83a309733c0ca788ef8896f1514ac644b19c26207c6f144ab893629e432f8ad289371974723448baa062b3a17dc2fb05f212aa231c02718b23c4c58f41978a865464439886d0fc623640cb8515276d064e27e819288bb00fc925438584de0e121cfd63f05350e7632e865f18c10e164ce928129be20721bfc65f1be90df63f188df28a50d8e6f18d7306a703ac7094317804e2f72182c0f71bc50b5e4cd8c4685a7202c62742cb80f601e45b442b797c61a0c5ee42ad9ed61e3a132c119133508161a5882a832303ac6f1417f804e2f7a09fc02717cd04960138be281ab009c5f2407f804e2f8201ec02717d100e60df8e6a804f009c03f803902a60dec01e81c52a5500f606a803d0c4e222441d8039004e0c94a21403d807a04946ac8b88824b189c444883b1102222c43f90510a7a00f401c8027064a2e6c38d94331712454c5cc83852b1a04943568b9481ab00e40a9807f06f605fc06a4125804e00e41928627111220ec1c282ab1102222c43f905110fa41ac38d83170bde50ca08bc1e90586094a04dc1ed0c2d00f601c8027069e59f201cc03906a2045c03f83048073026c01c8027022e01fc1bd803d20220d4c5eb403d824a189c01c817b10fe1f6c01e84db05ad00f6092803902f6189c09f82df013600f443f86050a7a009c27381a11a3a04c46f4413f97ae50645ec403d855a0dec1a88191007a0b2c1698c991da900f604d82ad176200f40c88f15027e0b7c1a89235028e00e465b81250c4e21fc302887d1f1e14f401384e7022e0dec13282b706c2034c1ae969083230ab401c817b024a189c43f87db06f6064426d82d283230ab43b0813f05be0d4404d814721ea044491a84a700720494313887d004e045c1bd8265034619b40c8832312862d6c196966b100a19f41024191996e026c09f8147055a0d4491a82df04ca0d841ae81a3007205ec092862710fa3e3c80f90f50222129c440888b004e139c3a081910dce26542dc832d1a190b5e5cd82d717310ab60138039022e01fc1bd81c7147904fe09286270072222441d8027022e2d24156836317ae1d841be8bd32a9a04fc5ec437d97ae2e24191839f2aaa2f621b1c039004e045c03f837b06a50c161bd8de0856f0d6c91a811121ea1d8416f90f104ca068c22281d5065a20146a68fbf2216523a0d0c2df0db500e615b8cb7024a189c43f905110fa41ac0138117013606841be830506ba1d1c25389311612051c16f919728e608047a78fbf229a2c34abb92bf23fa1bc4353803916090c161be809b034204943138889107621fc30280270a7a139c08b91eb16122c34aaf8bb115da2c1436d82df15fd068609280270a7a045c0d0871b15ba540458441a1822e026c1b18117004e0684092871f0c4d0ade1be809b056e0494313887f20a21f6c08b8111060a051c16f837f06ba588c8cb94730632129c10082031e9e1cac7df8029229a1f3c586964f15d9)) (q (ReplayFast.packedGroup 6 0x384c35691ef0062203475c889b0bfe174c3d4441b807e53d47628ed51e061224240842f0836384c29191ef1e021b44406868f0f4e1ea440945238d42092c3ec86c100c6148c78247d9807e4eca3e5c58b0415031e7818f010b523b543568049014a032c1478ec50c6a1e3475c80771e0a1b449c385d5090a225c21780c68f1b175c2ff887b2bc11d0e99784888e3b3a844108d728df71a8c9c2468d8d421b343628f011e0a0f549c246859d4235cc13b8ec526de0d4a1d3cd73074e17ee07b8ed4874f3a841418d73079a00b42b183a71dfa0fc47808d1901d6384ca008f050d464db21d3c0f91ae5074676281d1014214e40768e13079e3c1435486370baa4e24342880d1136210444793870bf60e9c38e82350dd6468232aced51bc603ec77e46178b920a649ff45b1850e3e8a2bec68d04561fec43d80ed0a134e1c7098f05079f1af498443878e6218dc7e481e2823f50049c88e131d72086474187f103c5042604f802d0ac6042478086e50fe220240758e1328024dbc78293891d890426365802d0ac616f49f38ec501d6121470984431fb60e1a02ec1cf072e13941e783a310ea0174084811e89633a840f18227844e3baa21ecde31daa00b42b180fb0b61107e0768e128837010c02f932d04960252199c5db0496213a0e9c6a11ae600b42b180f91dfa1b343628f0503a6097e217848083a718cc78085d51ae6108477c8f9d1d42346414196a9018e1fc204fc0a1013e1fbc76241278ac6122420f40ab8b8e48ea01cc6750c823412016ca89083600e40168ed509623bf4055847f08fa049c6f19361007e592470980c921c6099c73594c70eee3be4740868101b22ae41d18aac824f00b476a84b11dfa02ac23e847f04de00e405b80ed1c26017c4fc8ec5054a0a8405086bd00863c1404a9389042208f44068eb90f4e07ea055c02d1daa12c477e825f005a3b542588efd007233dc67d81271bc600fcb2480c904ce39aca63856f0eee06fc77c80ab1d021d8428482bd15620e8c5614127805a3b542588efd0afa03b4709843d0072017c735856f016e33dc67d93590a661d8409381bb293e099c19982a4824f03b4709805f09623bf4735856f0ae2024c9169047024d00e66b9802d1daa00e46f181d30f9635cc01c8de303a600b476a84b11dfa097e735856f0f19074e0168ed50f8603c47358e130ae215bc05293352a4e049e4248ef8807300b476a803581ee35ca016c127005a19540668de304be00e401a90e50a3e147428d92ff059206fc0de838b01221bec40d8342806b0f3435082110c46091c1208f011d423ae401a898911321fccaf2403984be049c01680cd1bc619540e986cb1e06185c01c82c88c2f091c750828302bd074e06681d284bf35cc01680cd1bc6049c12f8f030d96107e07c8efc84bf35cc01680cd1bc6195409380f91dfa11f437d818904be3b1413d815e84bf4b3c67b8cfb01d639ac709856f1f9a1dac299402d9512049c161826f0d4233dc67d802d04be0f3427c90e508fe152c20f86bf0d920a7414c89931e0a3c041fd8de31d424db410c87d8883f049c12f847f1dfa00b41618f03107a0a2420f8de284bf00b409382c30a62378c30b87430d96097a30bc02d024e0b0c04c825f08fa1bec65990e284bf14c40e9402d824e35cc01690e525fe11fc77e825f097303e46f1425f9ae60a2498f8005019d00b6093802d0d960a740e9cff7097100b60938f0303a6378c14b848b1a321b34016825e89170b0c52f41d39ae6049c161874301f20a1c77e86cd1a32297a093c127159619542378efd0912074c533861707f23c0424582991d421cc61178eea89172b2c53385f5159a3c0ca05848a8c2f299c565846f1dfa35cc30b829d0532378c7508d1901d6085c7098fdb1d71185e6b98a671e06122caa2854f0c2e1cc46f182971d4220861168eea8e633c0c05b842115820a9a30bc287051234646f1841d87e258720e9c127159611bc77e84890caa0b040e9808f148d074e093865505820844137873119ee33ec6b9861705160a7414c8ec51bc63a84075841d1cd6384c77c81c703a6037498f88208c2f049c32a82c1159611bc77e87311e06122c3bf88351bc60a2414b8616906b12242108e6b1df2071c0e583ef0ea212660a18172824f049c20dc0cd1bc6030c72341278932106c1458127108a1e3424cc41b0532049c41a88431ae621dc24c885e870f3c141c38eb890ef35cc7508d19042e16f48618eb890bf26ec03d8a62906b0a2c98f883505a1210e04c8499aa3a0b4220dc1270932106c4218845a63e0b441c583670f1e1bea421c78d083520f641e9361007e3d34064809121c61bea41ecf031bc60a9c2108ef924be4d9c7fb441b8932049c3a18de30a6235cc78182d108364c7c41ac38b25351d0e78180b7054e3e74b0e44999e06049c14482d11bc612643008d7301f23bf423c86fb213e1d0a300c4211df20fcc2c1c41f1df912661448de3024e0b4478180391ae603e477e841b0ade4a6a20dd51d19da160c32c8a6b00fa2ad201cc0390131049e1378211024e0a2c14e82991d8a378c75080a108361e3428e851f0a9a152c98f834528ea12646b9860127a2171c00689551e0a59a41c386fb1d720dc410746019df2533c0f187eb0fe24e947824499879a0844047824d048202344c989171e023ae477c8e2f0b5e) (q (ReplayFast.packedGroup 6 0x18b2194c3291ade03d4697445d84a2179ca28443d88ba096220ec043278d106e7da831a88171b6c52643db899a14a43cc43cfa4be0fc47fb43b38766348c0768d2e876703c407b8d8e87333ebcaa34397879a120a1c3c3cd07650ca607e80f11c210a5631a827b0b0d097e36290f90fca58942f1922083f34dc43f887fd00b207e20fdc64703a1074e3db87ff074e4e020e8c28925d9047e7ed8e131fba20343fa88212d51042602b8e1281770a3c7ff40a380be0252050c3f90651027610d8eea80bb179c323820f21f61a5a01cc063048a1f6201bc5e70c8e110c0cc90fb0d3d00b60518039006e185c02e8efd08da00b202ec03701463a840e68de30186017401c802d0ac600dc05186cb09120fcc77c83eb0bb23c042428455039a378c04f82ab0c9e29e404e867d0d6a0e4c45a409d8cee3c1404e84532ba2146c29680d10ce902769b783871d89017601c802d0ac600dc05186cb09120fcc77c85d91e0207346f1809f04de0a2c762811f070e3c1201bced50f8604247808039013a010c05185c91daa4d9c77c85ad00ba0f3401b840b03ee3c14108823d0d5217542ff8eb9112e1ff40fd403780ba0f3401c809d26ce3be405180ab1bc600dc0848f010b5a0e5c22a8ed5005a158c137829103a101760168563090200e404e80430146172405081f7047a3ae40558de326ce3be40848f011daa33dc67a8cf919f603b47358e130882488c0a9816b02d2059c71784d90e32030c01b8a731f6e02ec02e887c814300b42b18489014602740558de305223b14050826f02123c0401685630d421af47829389102220bc12f8f368213027401c80a327760a7c32a80a3007200b42b185ba813b3b543e18ea11daa00e4051802d0ac602746f18109079a0fe478085af0af90426750802d0072028c04e8de31f8e3b542b196111df212c421e87f30d421b1c35e88171e023c14076822b1c26206c7628e6b2522124415f40398212028c01c81cd0c4d042601c810901460a6453741099ae6042477e84b90072073405141099ae63a8401c80a3039a378c3428108839b0a7406640399ae63b541828039014602ae14f80cc807335cc76a83051daa35cc051802d019a09bc05583cd0f863a8476a856300723c041e786e481573b54051802d0f8635cc2b1803901563c02051c0a31e06378c2c180a31bc63c0c0e981cd1d424d9cb0e41cd805a0a540e980a31bc63c0c30085630bb23c0422a84890d421b1478287310baa18cc14181cd0b5201ccafe936d08421fc43fd84e51df21ec443d856d008a46d433085fd11023c1c42686e907b60e642c441d38146378c6b983531ae6106c78081d3066708e477541d3852a00b42b194011e0a106c78085d51e0616a40e983cd066635cc0518de30df6225c3fe84211df2173c028841d04de07dc11d938b1d7110760e983cd1e06106c78085a9052a00b42b194011e0a1bec44b88790baa1a8c319841d090a10bc343441d94de122c14a41d3852a028c6f18f03005a158c0e98488883735cc14a80a31bc63c0c01686cd083a049a1d3c2211dd50cce0518de31ae60a54781802d0666074c09343338146378c78183a72c390ca63608332852b3b543e182951ae6028c6f18f031daa00b42b180ed084218047098ef90912120447a932c852b028c2fd8de284c701a44fc40a381463c0c0168563019a0a5c750811d018e07fe40987ee823b033414b8ea105123b1413785631ae611b477e871d2d521fc4404811d271a384a08ec0cd04de0a5c75096a90ff621ec3f888090ffa16d41448ec5266a500477c8f050d1a577c2448eb9079a3f6c37d8f008147028c01f8ed51e0600b42b180cd019202a4151841b0a461f0a051ced51ae6028c02480cb8192029406540a39e063b5475080cd054602a40648047014638ba065c0f11c25028e6b9827f04525aa43fb88290f9208a40178eeb02ae0ca408e8491066a3ba2000c5af0bae262444b88990ffa1fcc0ff80011e41000e9c480031e4102767508ed5007e193c05b856308aa16ec780822b01463fb40658ec51a0a027440d8f050d7a493424486771aaa0f3413140a38ac616ec780822b08aa193c05b826f052a3b1440d8f050d7a4c242448e13079a0fcc05182639df2475442387f10a6e4b74404887f04c6215431c8428903716ec78085af0456206c1e683f3270e3be444c87f323a9206e2dd8f010d5208ac2409611085e3be479b950d23a916ee3638e208a1303c46b9440b8d7a49321e7c5af04521fec43d80f10a1102ae75085af1ae63b5411484890d7a3c140558ef92ba64e1c44c87f303c603c41378d052b62384a01ccea11daa16f436383cf04de00e21e7c64b1df216ec2b186c709120f3422a82290c9e02dc9b888470fe214dc96e880910fe03c442a8e1308520f3c2058f0527123e5476248138bb21cc478047ef807e3dcc76282790b6a18d42ec8f010fde0f341f98ef9023e078c78287fb10f61bea3f7c5d91e0200fc7b98ec509121b1478285d50fde248404a8e1300c6161c75c47ef807e3dcc762824105863ae40658587104917663668e208a47084401f94f51d8a148c2e9cf010b6708d477545238c6a0fe43ec84890902248403186a10d8210bc7098eb91e0a47bc99185d88837158c01880c788da3bf2018ced5007e3c0c9b38ef90b6653d4762951508360f341fc80c71e02) (ReplayFast.packedGroup 6 0x3a840ab855d1ae5015e01f8ed5005a009c781800104223b14a8a863500ae378c9b2875710123a8407b88151ae60afc125833080af00fca8a8ed5005a009c75c8f030002084402b8f010d5a0cac2fd8d7326c2384a02bc03f00ae0a8c75c8ed52a2a00c401680271e060004108824b1ae60e3c21b841f06ce384c78290f90d8d015e01f95151daa00b40138eb91e06000410880571e021ab419585fb021235ca02bc03f2a2a3b5475c8f030002015c3578efd0c963be402d81dd1c25016ea8a8ec5042210dc7418d730fe2092c3314057805a009c10882bf0512206470987f500ae02946b996a913aa3a8201fc0311d723c0c00082c1007e3c040fc8ec5019a378c10b86a30d563c1477e825f1c26016c750824701d635ca02dc05b0bae084498695fc842f0b040668de3058e085c5ca41f99d72175c16082c7042207e435186ab1e0a3bf40668de304f60a54709962521f20ddc5c441f985820b1c5ca827b1d7500fe018800105823ae47818211049209347508d730b6a00fc76280cd1bc60a0c0758e131f4625bc782403f8b6a07e2018ceb91e060004108825d1e02175c01f8ed50d5a00c46f18281005a009c7d6403184ba3c04781803f1daa1ab475c8001042216142fe80310db23bf413087e91e063b5435685a91d8a545431a84650f1917f612e803f04a200022c2c25d007e095c000432b9e063b54356802d004e545433040c797160b0c04e403f8b0a097401680271e0600040638247007e3dcc7508ec504f220b45c540c7865635cc7808eb904223a842fe86a30d563c1477e81fb28023b140638e128bfb1eb404e443781e23b5212ec02d004e3c0c000825d1daa10dc6f1828117160aa42c4c24b006910de12e8ed51e0600042c486a10d4e1abc7828efd0bfa092c21b8d728bfb176c76a802d004e3c0c0008ea104fe2e2c15187e51c2639ac3e781ca8b1316243f4802d004e54540f48b8a8b133c0c75c8ed50512384c016802704223a8413f8b8b0546207c0abc27f005a009c20f8f0501fa3bf43608156851308441448ea104961422144c02d004e09fc2da82bf10321fd49b881e31ae623d477c425d9d7200b40138f0300020844124824d1d4235cc775825d1bc60a0cafe8b8b0fe20b0c15387fd01d6384c07c8efd02ae3f3c782425d84ba1a842c48ec505120b3a2c4c0011d723c0c1248ea10b6a09346b9821103f309e40fc40c784f2031a12ec001049a3c0c3d6811d04c1087e2c48ed0842f02fc54541d7852e27520e7c3cd0911055e2ed87e4818f3a0c3f896a8814736a40758e00813b04945454001818e3c0c75c8ed50146027478081570002010c0e781d71bc603b410b41d79daa3c0410f8b4701463c0c3568157000216a4018828f1dfa3b143428635079a1e320e7c0c71d72028c04e8f0102ae3b547818001008609bca8a828103ee39b46f140019daa087c78186ad005a009c750827f168e0aa400082bf079a206449087a703ae384a0abced5043e00b401385d71ae609742fe8305043e2d1c02c8f030d5a253c2d485d7039e0a3c0ab8ec50efe3c1c31a95e1170e2254b3945fd9daa3c0c137951505020fd66f18e6d278109767818ed50d5a1cc204ec0c71d72028c76a8f03013a17f46b9825d16aa1abc3538efd01423c1212ec5fd1ae63c0c76a868d013a2d1c154825d1dfa0fe4298425d8d0a0fd412e45fd814600b476a8f0301fa3bf4013868d013a107c782843781e24c24709441f8d4e0e62051ced51e061a8420f873501463c0436c86d10bae16a410f961f0bfa384c44b87fd101210dc2ff8af900623b149608de2886f227c6b940a39daa3c0c01680270c3e1a3404e8b47086e35cc38e86c11dfa1ba4154804301ea028c70946e99dfa3b54342c92101ea384a21bc09d0dd1107e3508ed51e061a1478086d90da2087c21b85ff0062378c1408b47054a2be420f45ff9daa087c781802d004e3a8413f8b4705462be470985fb9f5e075a21bc6a10d0a3c042eb8ed5043e1cc46b983051daa3c0410f8f030b52175c36c86a1086e0f342ff87e910f63b14a8a85fa886f3b5407887431c25055e17f82f51c5e3bac7748157086e54d2398cd731e0616a476a8ea104fe1b945a387fb055203c443d8e130bfe4cd4ae946859daa3c0c01680270d0a1ba46b9871d0d823bf478185db2bb6097238ecf031daa1a345a386a1005a009c36a8f0507f23eec70980a31242010c15446e98d1a1a841cc8f050d821b1e07e8efc8d1b09bc140827f1bc64f0c7504685813a3b52330cfaf113d180603e8c46818f031c2c2cde3018200b210bce1300be180404a40c7818e085c14482cc84c331740138aca842f031c05b82ab005a3c0c75c8ec50c6a0b3414b8ea104c2034c10b8b530a7a2234b184217842e207a130ceb9052e09bc7098261101a1e9cb068584818f031c32ac2890199031e063832b852e0332063c0c7058a3c0c7628ea104f20caa063c02d1d723a840138b4b17c2086478086cd018d18e65f08027151101b60368e9e8c4f1d3c27f8098896312c47ec45fb8c6a57822ecc5d91dee0f5c6b645d987a20f4c6b845bb914651242c581f6840f0824103858b001a07da2d7c647248116b62788d368b1303cc702416b82d6059c26c458783aa0c422c1d507150115f62ed85e30e9d12c62b096648923471c0db448ba1f622a2240c5db0b86)))) (q (q (ReplayFast.packedGroup 6 0x33ba01fc0fb01da384201cccbb199e09f464940378ec2287a018cea3000e146c29680d0800f19d431f8ea2800719bc49c40018002000c0038f9b1daa00c411e8d73006e02ec1824037800e000401880031f363b5411e8d73006e0e5402e838e806f001c0008031047e3c0478180031f361b4476a86ad024a00b2018c0010006001c7cd8037006220ac9d340318002001c0018f9b1daa3c0c78286a700622d540008003000e3e6c76a80391c262dd42e94039800e000c0008039051e378c7cd80ed1da900e67cd8ed5217e384c07683f480633e6c76a86d10daa2dd40ab8030806f3e6c76a80370bce4ddc3d480bb076500de7cd8ed5005a009c7818f050d4e2f8c7818f9b1daa00b401386d116ea1a347098b8b051e03b46f14007800600040038039007e01dc2f3803728b23fea01bc037055207e49714077807e00e41088ea11e06001c76a8003005a000478280771e021b440518bc5016e175431986a704fe16d401382bf0f4a302440c88150a921fd444d88792d52078c37d868709ca212a051c0070002000c7508f031daa09fc01c803f1e0a1a9c03b86d1172901de76a8245072a0e3c6b9805d81e20774709403f80723a8478180071daa09fc001802d004e00045c582a9007e179c01b8ffb00ba028c0318030806f3b540ff86d9006e384c9838508807f001c01680271e063b5478286a717c63c0c0038ed51e0a1a9c01c82111d4209fc016802700021b441228d7310025aa201ccea11e06001c76a827f000201dc5a382a900723b5401f8f050d4e2d5201cced5007e00e203bcea1044e3b5201fc5e726ee384c9ce850880731b4436a8b75007200c62848e12800f3a840018001000e00fc2f3803105820b1c2458ffa80633c0c001803f03f6378c00085e7048235cc0188ffb01460d4a01fc03f0002090c7808f031e0a1a8c1208d730422000c01680270062317432a8de305064db41e68126806300b401382c3019a015c5c540078002000c003939126ee07ec1b140079d423c0c782800700ee00c478086a316aa0b145a380cd00ad00c600080031e0633ec67b8fdb0f2a4efc7098d73006201b42c681d1032100c61628031168e015e1418de2800f00b401380771695000e7818cfb19ee000400186a1000e015c76a86ad1e0208fc1154057800e000c3508ec51e0633ec67b80010476032c78285e727224ddc6b9822b0416384c780805706662d1c14b8190819708ec3508cfb19ee1a8c1158f00800f000c3508ec5005a009c78180011d4209e40038ed505461abc35686a717163bf47808f05019609141c78d73086e384c7de836d2c49032e1138b46800f000c3508f030002001c12182411e0235cc35186ab1e0a3bf406582c1019a378c0758e1308864ca2065cea10002001c1208ec51e0609e4016802717160a9c08e8be0800f3b147818ea104f2000403b8b47054e001c10f8f04800f000c7628f03000e000203bcea101960002003c2790d461a947808efd0072047c6b94003800201dc0038003047608f410bced51ae60e541c784371c26085c1824003800e084403b8f031d8a00b401380011d4209e42da803f1daa000c782823504b2018c1c78365235508d60168245072a0e3c6b984371c26030410b8de280070afc40c88150fea202400141ff848a1b043638d72807f00b4160908c800f00fc7628ed52a2a00b401381ff1e0208d415f8007102908d62d98ed483ff00040ff823519f633dc1154235807e545476a81ff1d8a00b40138f03000209741528235054a1b4436a85e1007235cc45184371c2509767818f971df2108475d405784de09ec6878de2807f0004781807703fe00fc5aa8cfb19ee3bac1158f01047235cc9cd8057273908ae2e1822980da4efa01fc2c51f2e00fc41841ff9e063b140008ea104f207fc76a82a3168e08a41158d731c3e3c020ffc0771d8a3a847818279000207fc0658b5483ff0b145a380cb9dd608b4117826080ef00b40138001019607fc11d823f047a3b54a8a8d73171610dc1528e1304ba01dc363425d8da202720ffc0cb1e063b14016802700023a8413c8b8b054e0a8c12082c3023a3172065cec5005a009c781800103fe097476a951517160a940658235a6ee384c8f78809102a0afc07880f51ae6148c77e40cb83fe097401680272a2a2e2c1528eeb005a009c76a800101962dbc11a823304c33c049cc8d728197012476a80010da21b5401c80cb1ae5097e0798efc84bb07fc016908b052e0b220ffcf031d8a00b401380011d4209e45c582a703fe087e2f38eff041507fe01680271d8a3c0c750827917160a8c1538eeb05a200b40138f0300023bfc9cb8f010d9e08bc0ff811d16d9085e03481ad291107e61b288a883bb06b4acb41d78652087c6af4157847e0fe4021891e814743ec0cc406f81463502036c5e1272e01bc036405b8b1616349c7820a80af010c031841d2312025201fc1d72782005c3e54035a20e39fc10740318486343c9cb4001800208440168f031d72009c018803f1daa015c02d8de30502055c78086ad0bf6384c2ae803482af3b546f1821101da384c2c48f031daa378c140802d004e3a8415495fd1f461fcc78288170d4e0afa02dceb900b61fa4128405b81523b54781805b0d421a9c3578f051dfa176c3f28e131daa03c49828d72821309bc136405b9daa08441448e130fd2) (ReplayFast.packedGroup 6 0x1345554157869e033402d8b8b035e1db432f80c3096e37d446988dd0cee41ac42d887123fa4b5c33e804d154211f4b348ff702ae027a026c65f1c7a013422a8ff6835f098402dc05b0d4203460138351069e12ac0668e4700cb19dca5f405b83ba009c02d80d115760d44182802708fa3fdc1a8834f019a29ec14782b10186197c2348dd51bea2acc35f966880b7077411f805b069e009c0328abf15aa29f40d7847d1fee2b22032c7550ac60c940af8065288508fe013829483bb0d440ee82bd0d420d3c24d8677047d07761a881dc81cf039c5d141dd804e0d3c0ee8ad9060a208c53d41dd869e009c19881dd053e0ccc3aa8a9c8667009c6c28a70853f009c54d41dd804e016c192829f00f60ccc88b8a5d14b61ee40ee4333879a10bc6dd8d6a8663009c1988a830a9a439404e433186620ccc872847f0a96116c1a7828f804e03346f7828f018629ec4de8a7d191e2e62199c027156e2ad43aa8d85069e29ca198c02715aa2b4c3aa8d852a490cae393814706350ca655e8435057d0c7e0058ac4860b2b5c0138c6485b72af40138c50857f31840138ad2856f2c940138a5a856713ec3a7429f8776117c2aa84ef02720364726831f10c21cdc26041e18f222a920eecdd303c1024e96b8c4e80c30184049406583ba20ca030c06100ca3de20e9c02703a609ea14cd175004e033a026c735013e013439a809f03a20464502429586a22a3a115c02704562742147c0c314e90a260138a868507152cb1a427d8eaa53a213dcb1f004e295a13ccb1b004e294a13bc3551c8d09b60a988a71845090e0ca818f0a86090a130c35117cd097e15b8be884bb03dc07e8de484870eb478a4241804e556a11fc2cf1dc5032e013837b0196273a11ac02714de26fc11a8a4d0566196c1af81392b1a142c3f6423b804e29fa11ac8df1076009c5268ded14dd089e01388df1076089c527422b804e274c112835f289508a61d0885520a2108a113c35f0701089632c84b6843f22bc35c411f8376047a10ed07f02f60cfa10bc53f1b35081ea7481ffa23a43da0fcced71b9e03e46b041f7804e29320f1d613150d078601389b9191e295a0eed05129d1066601381990faa044c09881d114ae074eb4d8a7483a313843788541093d06660138a4f03324ad20d7c325288620cc82886f128a5066601382b114e1065e0138a90832303d407d8d1a830b03e46c64157833e2a7a026c04d146105264538996824f04640cb4125804e2a3208fc4fd24b503a60138a8e819f0d7c52640cb804e27446e989b8813f002c34440638a824eda02ec027149a009c95a8a8e80b7009c4df404d8de20782018c02714bd00b60138a82800300c4000802d039a422a018c0311daa001c6b9802d004e013478082371695013601880010b7a013467b8cfb045101366b98ed51d720874003802d004e2d2c018ced5000e35cc07480f701fa378c77e8e6b014a12240e581c70192050c2808f4e800f35cc00080070062016c36582c7058a3bf402e8b47019e4dbc0268ec51d4209dc75d405d8062000402d86c91e020ccc6b9405b8062001c6b9800100c6016c762805d26ee3f6c0268f051e023a8431b82cd04de0a743728de30fe2027c496405b8516016c9f340638062001c6b9802d00020b04121823b1e023a8402e936f1d8a018c78280cd0c6e378c04f80bf1f921b92031c0010332018c09295a680bb055c018c217000f35cc0008eb9000e00c435f86cb0d923c1477e8f0101e6049a018c0070d423ae46b9802d004e3b5410e80311e0a0e6413780f71d7500c66b980071daa000435e86c6800f3ae46b98001000e00c40658f01023e3c1402e81279c264dbc7628127039a378a093c225005a0524000411f9ae6055ca008efd044a2d5423b8b52819700c40038d731d720004093936f1d8a032c7828637023e378c04f81d2823f073400040cb800216f46b98fe9023e325c1d3844301960e6c0d789430afd055e6b9805d1c25049e709803100ba35ca08fc5db0fd5017600081cd032100c60038eb91ae600b401380011daa087402e8f052a8e03f43ff88071dfa1fcc43d811f1e021aa41cc80310b4e171cae99386823f3b5410e8126806309bc0668031000101760748d731daa4c24363403184e601747e340079d7235cc01680010422001c08f936f05823b140188f05019a378c0a4c09f017e24ca018c007023e000416080312c4a43e422195d70ce61faa08fcd731daa1b1c0038eb91ae6095c76a82110002047c78295470ffe1fcc093c00109120fc477c80f71bc63e540668ec5053e4754750411f8c76110c92040079ae6384c003825e80633bf46b980cd0971001e07482c10002001c0188676800f03a4160800700020b0416d85c904a9001e00085bd000e16f416d40e99c2610dc6b9404d8476228c2ca85c9053219e411d8299040e228c2f485c903ee03a4026800f1f2e3f6c034811f07d21b2c2dd80e307fe469c0a783892692141429382d8824b18ec2f3869706da066203bc5d900ed018e31d8fe4806b4e742f48063272e00d4313411fa55a432a08ec6410522172467740d198be009c56840cb8c76176c7b486990892251a051c55f066d01de77d8d6f07aa3bd201fc077007e028a05dc149030901de03b8d8e814738140778ed0806f190401b40779b9a03d46ee4017802e27f202ec2910c82)) (q (ReplayFast.packedGroup 6 0x24c08d90690dce507c5f2411b832a009c49b81d31645024e0ad8093060903460ca80c504de00bca90802701a2066c066818e81a3049c1a880d1005e1d9c0ca80c504de5484013855b03c2046c4ed827b09fa152c937818f81ca4e846cc40d1805e1cd40ca80c504de54840138497031e066c0f1865f0de2033407293a11b2a03446cb41e3aa42202c16d418f84de54840f0811b163a0d5c13c80cd01ca4e8423f818e82373a3c4848929144e034c33e845b0235078615b8e8f145d049e0a98735032a009c017835103ba027c062812721f6078a0eec54b1b421ee20e9c02f01c3548407084fb0fa5022e0458172832b00bc87d8a7e831f116c6c9414d9e66499c3848fe70ef9039e278871301cd052e615885282374b5c7d39302805f0d24017405d829a217c03e89c4805f00bc5cf805d023600f2091d0ab29e21b6208dc02f00ba063c0a5811b0246151c0ee81e103c605ec0ca87e311be074a0f0c027164a1acc59041238506390c0f08123004e3074060880b074611a460f847d0eb1078e0138c248247151c0138b25004e390c13c846905064ec464688dd0eaa009c97d8b3482370174013802f2012438c08f8b6302364d8402f82fd05f2048c9cf8749049a0d3c1978b8b0cee09c20f0c0271841052e0a5805d004e06be1a780cd035d077601381dc83a708945e9414b831e01742a38027005e13ec142814b03a62894481890514520e8c26f80c108d2078431092710dce1c2c3a791cd144e11f42a941e1944a11a451484df074602644f5807d1096289c23e8d2724fa35e20e9c28503a605fa0eec0bf1669074e08c899b004e30720c9c02705ad063e01784fb0e4e1d3c3a582f305fa063c0a387d5063609146a4418f80ba009c502802f00ba063c39384fb0e961b9c2a38193004e138c8348119093e2c920c9c02f1eb6017401384631669063e833802e81b3137c10b406581b246bc3dd80c32af901761a8806500ba0d3c56d80cd0cee064c53e405d831e019402e802f151e074c0ee8a81151611bc15e82250cb2236c11388b124a6441a0eec9c3137208ac4e641d3805e13ec2ad81d32c06402487181431f420d74220851909b21c648e188e520a212dc1a784aa83a713ec4e189cd08de0af4112865911b622c435c90871381063e548806500ba00bc0c781d303ba2a940f08aa114a2089492a88d283bb0174032802f031e078c0e9c02f00ba01940c781d32c06120c08dd603023e046c5b141d3938e42444e6418f95522b4c4e88abd031e0af434190e301a61d142f7910715350196540802f00ca11f47fb81d31592390c55b865708d23c44949925f215647949388ea71e3236041188a6c83a70194547805d03a600bc23e8e4303ba0d7c0f281ff869e29ba0f2c1ff04f907767fb8a530d0211a41a787590186292a0e9c47d03a5019602e802f03ba274c55f845b03ca297406c806508fe2adc94e88670f8a4b8454e920114d9019655f806514b90796017960308fe048a0eeca8f03ba078e1a7875503c60d7c1038a6e83c729546c28a4a83bb00bc02e81d308fe048c83389c083a7580c4df41b18bde1b9c44e41af971619dc1ce94be83330f14694419381860dfa02ec05d1501055e8f487b3201d05360a9807910bd017602e815303820d3c0668db5018656d202ec05d005d052e721802e80bb0d3c066906714e2030c02e834f019a419c53882b101863754721814b1fee1c34366874882972a6406181571529048e8718193023e017c17e9271273d046e17e83f90e91042e52a814d14b9017633b84ab1be900be1a4802f17ca00bc092404d87764a7490d8863097e23a48e1402f809a13f402e802f155626bc4d8810b228e4dec5938455101605ec629886b04b611e43ee87df18c63124426886d10b2046c5d88c5a823717cc27580c10a8e0e8c4cd916919d6119c212811b022a0ef41df86f30dd6194cab7410b955631a40858c5b1fee4c940dd8b271016314c23e859118c5042e63486f1155603045558c6903622c9c1a7817b17160df426d402f86a201340cc8ff70a96125c02e84fd05f6052c09893d7101e520427e87d502a60d3c5c580cd152602fc6e08d9d1a52376c6eb802f021608b409187c70f921f5c3fb82dd0b0207920ccc05d009a0d3c0d7834f171602fc0668db50376118c0cc817b10d61f8c46f8e9917cd06665c58b252d4606620d7c0cd17162aa406185b90333197c6fc8df501a351bc3bd405d832e013402e8bb1009a017406880e9264a06ec27e834f02623fac0cc40d19fee11fc068418f804e0ca415b405d80ba063c1a88027156e11a4564865715b6067c43788592cc20d3c53e418f86a201340c781af004e2b1c1a781d2835f03a4b0982990e8d063e804835d004e078c547405d804e0174548406581b2566a02ec351004e2a1c026805d035e0d3c01380cd031e12ac03241afa2ea08ea02ec04d08fe580c1a7818f056201720c7c027173254dc525415780f60e8c69491e51bd5016e03d94c8809b016c0268351069e319c6328755154e28b40ab8b8a81272e2c55380c1135626b4516855b0232266c0c78c450fba1f7c27c90e525fe21b442c85190a36147428f81c10dea024c7a183a12cd20f0423d9089035206b47d184d90c121b8c1a341578cbe030497d8e3d11ba11543f08ff7031e046404f404d835e016c1a78b8b02ae) (q (ReplayFast.packedGroup 6 0x33ea130c1d9065909161a78360846b191c475422b802a497210bc015100907fe15d83e083bb0054222400980124b920e9c0152b89071600a94b0832f0024a074195805e3bca0c9c02f1da9046e2a4953081a31b9c38980d0806b00d408d801502ab506c09d81192015046e3e0803582aa00d408d8a0f0b6e2f4c00a836b172a4af46088dc516a905b60a7843f222d00d60c7811b006a05b41b38bd903264af45c441938a7a2f546f98b48831f0dac0a7818e82db039c1b3913323f6034c2b288890f8a005423b810500e6000201ac11b006a05b20c7c9571b8e445a0b6c01506ce27cc50892bd08ee279c2fa80011dfa5244780403582360d9c4f992bd14060d9c00a814f0e4e0c7401a800082ab0aac0a6c01525e5046e08d8bd304de255a08dc26f12ae03145eb40e78dce1c34068d1d1027502f626e84e9139100561a88009802a00240c74015804e2a3c004c349017a00540688009032d034600a8009045501fe52e8027164d00261a7834900122e2c0138a6e801314ec03f800906be0fdc87b400986921d5429d800901a2064c55340d19e2601fa004c00900fe0d240688a930eaa24ac34484dd19c20772068c7550a7605ec81b835d1cc22f2203fc0e703ee0552004c0e700fe009c0ff802f06f6071429d81f706be20e4068958d04fe0a04004832f1b561fa471b407f86922a041a783491716039c03f814d0236159443f87db053605561a480e71601046e4ed811b145905360a689db142e0e7c14d87270dce1f6c8c281d2823705ec08d40e7802a039c0cb834904e2039e073834f02aa009c537802702da2a320aad0670475039e1a4834f17161d5429d819306922f9407387550a760d3c1a48b8b02aa589c1d0842b150105561a48a8106920d3c5c58155029b05342b2415586922812073c0e7069e0d245c5815502da315a0aac3490eaa13740ee86f117c9039e1a4906715260d3c0aa8b8a81a3234c64588dc817b00bc31c407f817a039c01780bd069201fa05ec0bd069204fc54740bd817a0d2404e40bd84ee1d540ca80d1017a32b437382f32aee09140ee40bd832a034413b875506923d6c05e8217069e1c9c16f917f0469085e1a782170d1102f6068819504ee0d247ad8755004e02f41308a28848b125446984af06ba1942068c277048a009c3aa853b024a034432d81fe848b0d241224277802a065c1a48271802a2fa2115c34917d10656115827117a6009c29d834f14e2196cac6819511b909c600a819704570d241154261869e085e10b8b8a817b159443f9051017a2cd2115c09d04562a02122c0150a762fa43aa834f1716196c0688be4835f2b640628bc6832b42545ce4015802a049e87d823a802b0d240d78127005e065428192770e4644b483782fd048a0c1c00980151f190916391906f24ee140c0a1916102e63e3400d80130129090e26e8c3e847f076c0ec86fc84570d3c0628b8a844f076447b8f34844b521c75941278692049a10bc5370cb63d5479441dd8a7620da093c1dd024e0dcc28b41d390fe074a103c48f09ea0b620eec02f17c2285c103821715520adc2b2887f0fb6077459a4217952613a4a88887f069e3a345c5420782b606520f2c4a724c5078e3868caa83c31c049074127869200bc5f08349024e2f9a0eec17b09b5049e50284e9069e2e2c09381dd0dce1c04385870d03c2544443f90510ee2196c04e86132d1d07864d391d1123907761a78b8b024e49c439184e90a76544443f88830fb6414445881e1013a196c0ee87750bde14543a684f517be448454041dd8a76196c0ee87750cfa1e7c1ae90af160107862749511110622c443f87db10fa217493887231fa241c43b3802f06ea062484d92c90cfa07840f185ef0c3607745528c4318aa26a489092a90a2610c20f1c74d0992072c79541e189ea1d342f781dd1d1a2a920eec65b08d61ac20e9c5652a2213945124195966a049e0ca812701d10656093818f86922f9a093c18f024e2a320c7c16d031d064e32f80d0831f049c073416daa3621fc42a853b0cbe030c236928501a105567468ca4824f009c1a48be5024e139cad5814d9d1a21fa093c027069200bc5f040c58a92031208dc549124e546a073c02f151103467aa951a812711d403d888b109a42a404940c59ce221fc3ed90511b71024e0aa8576805f0d2408d809306b600bc3ad854d0299024e0ca80d5012606540178735018a066c0688f150a96046c3ad8bb1177a039a08dc093032a04fc2c8809c81a30654062817b0e6a024c013854301a213f408d854d06b64dec7238455017e090c3ef885917c61974233842908122f74a728bda8237065409f86f1032a0314049809d0cb21dc446e87e102f6009c26d8b3481a30654062809306a2009c06886f120d2164451540d18336070401382bf145e143408c82db0f1e064a062c7350126065401380c51e2a046c59085470f722ec4068411b82da00ba062c1950126009c0628b2106a2150c068c6b3056d03161a88195004e2cd4049802f04de033433b95c7059e0bbc37e4093812609dc0498195004e2cd2049c34901a20654062826f005e548401383510126049c74780cd01ca4e8408d81e30cbe36540c786031e65063e01382d2824f0654013890303a628b2049c0d1032a009c017815303ba024c18f89a703a5024e0a9802f06a203441378195004e) (ReplayFast.packedGroup 6 0xdb43978fe119ae1f5481785eb0f420f2a097c01506ca45341ee82bf05320e3c2958d4d051600da045cc6f0115047629e88d081ab07a416084b513fd004600c8010811714f409d84dd0ad221fc30280d50115046e03e83b8822b070c94d410da086035600a82df06ca0352080c11d0f5249b417f87d481ab465c06a82be80470b7c0ee8365057e0684250802316e103fe00a8d008083010c020828081ab07747cd838e8117001c57f403d838601d201dccdb0415001e045814d004e00ec01e81e7000e2f9a066d3f1025e03fa003c007007613dc184405589ee221c7a79340807705fc0a680070202009c8088c2108da001c0a18101029a158c75b80d30076022c348909b098e009c11f81110ece06242a88733266e3d3c06a88b31102222c43f860509ce1c6480882dd00aa2dcc5b591d90e7a067c1d094d91839015645988890f8a22044458027184a3d8c06089f6807705340138bdf029a158c00381011d6e0054b1089f900be035413181430116009c01d81b31aa2131c5f395ed02e500ee0a68563000e040475b805f00aa11b40a180d511662204445887d10ba21fc27380150b420b5480880d30ece0dd416e8027183e12ec08d8b7316d6252c4a491d92b96043439e803b074a04542f880cc823722cc440884d004e05340038143227a3094086d5cb02263d9c60e40d585ba0352066d3630a221034207848c8117022c0a6803d0ac6001c75b80d3047e005408885a12c420b9c4948d1102f24aa40be93368117009c0a6811b007a001c08889a90286158c75b823f021a4cdc09680cd0a02022a086c0270ac6053416e803d1d6e3c5408d853d09ba15a444487c501a63134230810d0369046e013814d007a158c0038eb701a611dc16e8f1509ba14f42b388890f8a246c5c5823f002a044449a811b046e04320bcd45b02f108de1e080dd0a0209a43b383750286488449484432956021411390e707560ff2103c2f70969046e01e814d0ac63adc23b82dd1e2a137429e85671102213408d8295040d046e013814d007a158c75b80d308ee137429e856711121f1448d8b8b021b344449a4063825a046a01ec2e500c6001c01e850103121584086876114c2101c2a7853d241a11b4060887f10aa10941d096810949018e031817f829a009c8a98bc8807b1e240bf8007029a009c4b68bb1007905fe0a6817f222e0b1a0bfc027029a03340bf810d0a7a090c2b48881109a081c11b8295800e0534013896d094e2f7c5f288cf124649cc0888b4b0dce044c08d9336846f0f6400340cd829a009c2b18c4109122f6c066814d004e2f7c5f181ff124649cc5a586e702260c4a066c02717160b3c06680bf1ba20ad45f141b5804e2e2c48d8be282ff04340bf8bb1000d05fe0a680270a7a0a542b5887f10aa2f7c18180272cbe2f6a086c78902030534013896d007b053401e814d004e2f9c0318563029a0b7400380d523d60d740da80d302fe040406e80db09ee050c2b08111026253ac08694a9011600a2080d51b11121f1438d814d000e050ca08853d004e2f745a58461018212b408089f7046e40620bfc14d0ac603548f5835d036a034c0bf814d0ac647ac1ae81b501b60374069951b11121f140038143022213dc01384a717b600a47a78b4b00fa4c6a0bfc14d004e546c43e885d17ba05845ed406385ba05340138be7029a1d5406a951b10fe4144031817e821b13dc2478143222e0dc408688a3232d0c2629e87848607053418b42e5829a00f216ed067029a0b1e0138bc8856f04c438696271f3a0a02157c1130456514214ac473187903560a680d4840f009c0a68bda83df076c0ea827e82c712cc154415583b6164c0ea85a30e2e09fa0a6c729000d04d602480c881ff07b42d240e780f20aec66540d1840e0c7203ac0151cd500d61b88034800f001c00a8563148d00d60c480152405001e00a803525f20d9c00396870069001e003802701a22e64a0d8075072103461b389570312001c01a801501ce03fc0a682b70ec20344a0d82dd06861dfc1728163023a003c09a8280829b02fc0a681ef00f22d620a6c32716c903fe4ab8a0281cf00d41b38007002a0a540aa8035000e0d9c0a6829509d20aac00a95410a7a305c05f80e701fe25445bb906f0c3e135c392874923f64214069847b29fe11845bd40ff855601e407f429594264bac50841ef9bb636fc6b5416dac163baa07fcf23269e0a52073c4cf269e1912003c035000e0d9c073400783de00d40a6800706ce05b416280ff0ac9001e0b68bd503de158c00a8007006903fe44090a916922e2403c915b026e03fa0f7c035029a0b1c0b68a02823707bc14040ff91121f1443f87db017e046c1578c7d01fd039e163968c800f039c3a4861f000d0a5623690b0806b0c0c01a8189052a2f4a181c03506de0cec1818d5917ad0c1e8fc9198860711dcad08c8710fd0c063738280800f026400340358ac600d217ec4592191019622d806484bf1a8412f42fb805e3c0217cd48103e10bce0178eea85df00543ce42dd802a4372136c32104d90b6e2a585ac85af0f3c7ce415182a25582097c76b025d068e00a81a285a7005467342bf802a420215bc0150cd10a7e00a95e6853700bc7424299802a149214ac0150db90a3e00a830885030054185427f802a0c0a13ec015060109ee01787a284ef0054a274271802a))))) (q (q (q (ReplayFast.packedGroup 6 0x46e0cb81131866043e09d90ff181d041e27388b3023a21fa073d2bd003902f60bc801c815b0a04087827e810b29fc03cc01d05820812036c34b25e500ee01d84d507923cd201dcf5108a614bc248401d80762d6405e801d058a081200ec0bd003a1c9c04284fb0e9e0d9408d401d80764a6c05e808500da3fe40de81bf015a279c1b2801d15ca2b9c5758e5b00f100761b28181003902f601d8b48810b00ec04281532536070c036814d16a5021601d929b010a06fc4f3408580764a6c03680bd0076021456e40bd837205344f74085807602145a9406d94be00ee1a5803a803b0b7c00e817f0276392c13f403b83a601b41b281b703a601b494d81bf1ff20d940de8181071e0b1405682df003a465c0bf882726b600ec13f4079803a04ea036d29b03a606f40df806d026613ec05e82ab058a280c03c8bd317ae2bfc2a4817b018211bc32c81070f7a1f6c5e0964502fa04ea05ec4fb140602f472186070132082403c80e7046e086c6ad40bd817a039e2ad8ecd19a6521c0738213281a088c6b38ee101320244a4f804307f2382c0648edf01de3752099d29b03a606f40df806d02660b141038a0300f22f4c5ec822517aa0c9c2fa8e5b1ad63bbc09d94911fed081e94d81d302660b140de81bf14062f545e990330e322e3457f4133837a06fc5018215040e01e409982379ad60264048949f08fe383407a8eec844b30e411f8b16842b06fc50180bd040f2f541938ecc83a7081c0e987af00da074c0a68bd083a7081c94d81c31466074a103c06d040e08540a68c0a842b01b4103929b1b8a05340dc8a0c840f0854605929b040e0e2c0e98181058a089405682150386051c03693ab05be4b344138245003a05fc18c9115022605a409d827f0e32150c37391810b963aac20085f90bea31d2112c1d32536081c16281c319ae3af49c88000842b074c0368365003a022a103c82b03a72f4403681d315fd039e66a8224817b0aec5e9406d94fe0a5494d80bd037a06fc2ad8a7f04ee02b411b80e70e4e13ec8cf8f5b0e9e0a4c16982070716334c766806d281a08546b38e97012207cc17a841a840f29fc94d8277017a039c0dbc4fb0e4e1d3c08dd06325ee465a085c9bf064e2a32073c1bf137e2a3403c81bd037e0c9c0738d6b289251c2073c079037a06fc1938e0d1ad602647a686db021502f694d8a7f040e070c15a836b28c202f2068c113032d02f65448a8f03860dac2b0814f04a2034409d87550e4e0c7405e8f2910fa2204444906b109a1f144df8a8b00f2039c23b80d3036e14ac29782d909fe02645418d810236121a128c2b713a22b3c5698ad7064e094215bca890a7626fc5458df31519081e53f8207052b0d94a304207a53609dc53f81b9028e20ac1c582950a061c9cafc9107195a0a4c18e90c3040e4e5a14ac0ad15122a3c29d8a8d2a36139c43f860505290ad613b8a90852b0d940c0801d05be05fc0ee813a84ef56a453f422d9d523bbc1168d8284d700bc1ca410b94b2042c52d4263a0024c1212bc71b0de2440c8e242518e36139c2fa91652af506ce0f9800f005e13c42a581b2847f08fc5e942438042004c0648506847f1c6c5c6423785762a2a114c4e121d1079e27c91c883a702145eb41b3aa4e350a056c0ad21e106be97e843283030baca41417986960da49aa40d18e4e0342062c23f026209dc27b82df07ba5a843ea827d101e074c9dc4085811600f40988085018a0b1400a945902f605e41ae81e682f35a1c04240c586ca0b7c68e801c810b00f4045813109ee021411f81af02f208a40c081b3048e0a0437380c48367221c26b9032830305e43b383690abe08fc098827709ee0054247838d03661c5411b80890106059c0478181294e094417a9101068250147df423783661d9c2af8015091e221c26b81450f3e466417a833d2202191c50f40c5811608fc06241b38ece04c4898828100c60e6c7ce84b5011e06040d982568453022c11b86e7018b2f4c062951b10fe4144a968b88818b03145d341af811600f40428131104e06bc1ae8228835f022c11f8563002a04c41c782cd0002091c18081ae847f04c427b870d056e08dca7584d71fa106be29e8bd3035e139ca8d887d10fe2204835905111164ae40628baa846f59bc14041af82f606bc5d78ba6810b00f411f826305820aac045876706d2044409884f7002a090ca8d8883116208dc90f946309ae19f40b984a716aa02142388b4c846f090ca8d88831162022c0bc823717a5098e045803d047e05e43b383690dda4eac09884f7002a123c1ca826301aa0c4c0f4946b28fa1c540b394a684c7022c121951b110622c40bc8bd3169208de2fa82bb046d090e045817901161bb45ea423f811600f43768131002a209c114835d071e4af41558b4917a62f542fa8e71110622c411bc659198908a60bd81e78a7a4e4c5ec403d8ac6001c01e41b5aa8247ca0d9c0ff002a55040148fbf06820d0c173826b258d04ce1938bd482570a8415482690ce1007616f831502560074a52412b857e09a413382df02b205fc13e827f026604ac38a8eb082ff0afc1338299002a55040f981f51f6a091208ec0c108da215429e811d02fb414442a9285210605f20bcc13109ee1f540a3848f0abe4d14397836d19ae40bc8e08ffd04161ea4a0982810e2a05e20bec113045212a20bcc55f04ee) (ReplayFast.packedGroup 6 0x19ec28f9193024a0d740dd84fd004e45d4543802702862a748b790fe8173009c54680e9047611f4a90802f03b2445c05780dd017206f40c2c715046d02e61b880270512090405c871b04523a4c33e82df1d3a34ec42440b984821bc488b80dd06e2062401381d913a643ac089803505be02e4062826922023a740868a6d03664d240f988a3051e0c2c2df85cb2366422455b414d829a2ada07ec18501f90ca62348b68864f00bc952899c863b19042de82a6862f070418ac7052cd90c4e7858d7701f2379a188c451089e13149774191832233746c0430b898e560a0c8ccdd032109de2ed8276818b0b7c062430988ae3c42183c43b08290c0e2af864324c90bb607a80ef1a3d061607982ec81fb381c07e8184860339646d680ed1c050bde0138a9c85df009c55942ed99ba381c0758dd085d71ae49af856c84df092c36c40bf85fe0bd48d6409d857e099c0cc4023813a02fc0118bd2818b3474062413b84de04ea045c26f011501e603c80c48137026c062402980520312121c2430189033606680c482c7058c06241b5836a031200ec01d018900d61378034806f09bc01b4117822e03120d1c1a3018906860d080c485d30c4c0624235846a0312173d4d5018908b611680c485cb127406240038006031216ec26f19e50b561378cfe845708ac06242d3a85e0312109c21301890b3e13792ce85370a6c06242cda7ee0312164c26f27750b1e1378fa2858b09bc7c942c384de4782160c26f1fe50ade1378ffe82f309bc0bc415f82be031215ac667018907ae0f580c483e707cc0624297852e031214ec29d01890a4614880c4850f0a1c062428b85160312134c269018907a60f480c4855f09bc16442ad8cca0312154c2c301890a9e1378678854b0aa406242a38cde03120f6c1ed01890a8633580c483eb07d4062429985420312133c2670189021e04380c4852b0e146a180c4817f2a2c604801d018a02fc00e802f1d75061e0c38bac85270b7c13f42778c8e0572043c4a7010d026e253809a8053129c014403b894e00ea066c4a7019909d6253933680ab129c02a41b5894e06d2113c4a7044d09ae25384b084c3129c2c34251894e4ce2122c4a71eb908fe253831082ef129c0bb4237894e0d3211ac4a704c108b62538e648007129c0014225894e429a10dc4a70469085625385988427129c9f84207894e22e2102c4a70aa50776253857e83a7129ca7341c9894e13420e1c4a70b5506f625391188373129c30441b7894e43120d9c4a724b106be25382e88337129c2164199894e3ed20c7c4a705dd060e2538fbe8303129c954417f894e1d7a0bec4a7210905e62538f8282eb129c7b54167894e3db20afc4a71e59057625385a4829b2acc8c18ab4827b08b409e822f046235aa09ed1571d3504ee7c980e682670f34315412f8bce1faa012c66d0189006e01280130042006c477891928522492095c0271229047606480e6823707640ea85072502031208ac2a31d160312087c58b0305043625381d911ed041e81f819e820709d415280c4820314e42b540e7854e4d1c06240d58e1637c414040d186ba4702062c15f14de009c5c58023171102f675982211acd026e0ec8bc280c300c45a5403d87ce3602011c365003a158c00a895705be0afc8cb803d0046070c72a838d0dce1c4c7cd813b2b2609f2011c36505be05741ee8299232e0afc9668bb1028e04ec7fe84dd0a6e3ca443f8605004604040ee403d86ca005400e89570ac64a5400e8061018a00f2030c0610276137429d810c80c3063c3b6801d018a0182045c0af259e192429940618ac63a5202bcf0300ae3a8200ec01d025e0182043c75f264101e699593170551018603c8061253606f457f406180c22f440a68a7e80c3018408a407980c200743b0835900f215343c086e7140629fc8348fcb027501e60cd811480c3018400e934b17a1018600e8a7f1762022a00fd4fb033203c407b8d98803b00741608205003e2f5a01ec08b151d007e03c803d003a0b0400f826b09f606fc0f48085143213ec04294510c4a00bc05e8060810b183cac84061a8a2186c095401f807a00bc00e82c128b2156c04281e9003e518404d8061010e123c2a58ff708fa02f469e82a0810f03540cb40618c46034200fc01d03d20b0400f808709e2152c0d98eb5020617742f08061049d021e00e81e90582039c9f28087087a47e40e2947a81cf07a411580d5a6b60c1a00fc01d03d20b0427c801f0366152c017855b039206bc6a1401f803a07a401782c101aa07a4115861d003e3c7c09540d5a7ca0234a28858b19b632140cb40d1a1ca13e423f854b26221b644ae845d0c76497c63b40bdac922d42014cf6b1f7e00a41a082ed0559021601e802f003a0b040df839480db020c0ba403d80f22f4401e8085011613d4184403d803a0b04036801d0582081404280bd007a2f4205ec01d010a039c0838c33003a021405e80e70266041c1ae81e9002a152416080d50486026c0688131062609f43738705066a0a8c150864f28123bfc4db811d233252249f8868f260a0f1c7a840d181a2043a06ac01d03d24eac160811b091e13dc098831301aa1c54a3e808302ce4c74a53813c823700740f482c10236043c2c582ae820f07a400a82c1011613dc098827d066a0a8c327810717a904ce00e80152935047659f843918f5)) (q (ReplayFast.packedGroup 6 0x11f4018803d139227141d184690eb23c4405b94f101d100f6019847d012e00bc032803d064a11f404b8027150611a4776406b84e60a6201ec37b060a0c7c01e949512e10196019847d012e0dec032831f048200f2032c097004e1c6c19280cb150500ce04b802701a201940598027150601ec72781f701da0c7c01980d300d503b6013871b064a032e7378a86816727244e289cf0746137c07d819e80cb0344013837b0166070407680cb00ca26e2076c097004e0dec0768ab504f201964bb835f00c903b622d8e79004e525c72781f10d0239ca059c027031203b45628ac7139213bc19280b281db034404b8027005e03d407e89c501da274207ac09706f600bc182803d01db1534a4a8761074603b407a40fd89c606240138325151e02ce38d802f0ab615344bb8761254a0ac43c187810dce3dfc1ae8343068202cc17a853312fa3f1a068c097004e2ab455c89c7157601ec38d832501a239bc52a8abd22a62a5a04bc02701fa2a141bd92ff012e0704872851f0a3a146c01780311e8606b41a140e9a4be039a04bd2ff037603f4074875521ca14d428d847f0f12009c1bd8e43020e4a1c04b80cf0b061bba083c02715722aeca128a5481fb11fc017845b1df903a68b580e881f721bc318886f10b221a442e83a30a7e536c075816081eb0e8c18440ed805e0a6c3c182b10d963b6a06cc03301da0362068c13906be50dc2ac40cd933a0a92035c027222e29fa02ec1490e7201ac4cb4017802e009c02e406b84da28b201ec2ef1889005e165871e8023112c22881ad1d390026018801700122f7c0188017150200c400b8b010a965484018801704b600f427e817b17ce2fa43aa8bc9284e051ca1e813102b2203c04d4009802e00c400480111c862f92008c009002e0044018847d2a4207640358c6723ba146c9a492130e92481c0be406b802e00c45808009092e00f400b8011006211f4a908be515022f6c06084690746441c1bc907f1e1249f46f24009802e096c0188be7007a005c12d80312a422fa438d8755160200245408137028e0872004c7550aae1bc42708735092e2a040bd8bc9082e2e8416f87e711ca044c00480d103bd00f601e8031002e070423e801100d60334176857b0a365562066c1c10cf602bca2495971766527ca2383b101ea0a2c06688bc81eb272c34e832880d70aa403580af2b2e527c08b406b93da4c1c180806b1b1603ec6ff406b81ea57a201ec47d002e070416782d5098a15ea00bc01108fa00bc00e82cf254a3fdc16a84c507920f049bd8865089e191c162800f0762005c35f873a802f4a9436c82a70b923f1a008c47d0022007416792a505aa13141e483c10a1e21940df844f058a1b0c00b8066802311f400886c306220bb4057851b03f9004612d847d2a4200bc008803d00d602bca248163192e0cb2035c47d00d60c2c226406b802200bc12d803d00d611f4262857b038213540b1800f054a4c1438740cd88d22f6a05ccc4702ca2dcc30087f880d711f4a908c97062100f618e8326802311f43f48011059e0b2416a83c910ca019a008c03d0b8611f40ec81e90172010c03580111e9a1202008cf4500221dca05cc7e908fa019a035c47d03b213ec1888647047d019e07e8d81032206f201ec1e908fa02bc06f806b240e5124a4f82910b86076401e806704ee1b52033c5c31a2613ec130403d89f206e48e483170cf500c623e837b01720bb40188123036611f405c80af01be01ac903810900ce565ca24949f04525484067837b005e076428d94d70d86058c2e182d7299e05341bc833502ee0c6a018c123036611f405c80af01be01ac90381092892527c1149521019e156c0ec94470062146428d854b26920ec401e84fb265a09ac143820502fa174201ec54b288e0dec12d802708fa548401e8107019a2aca083c02706f607e403f8a5b14ae09e408391c483f3009c0908ab5019b11a445e403d88fa4cb40028312806306cc05780b9293e511c091847d01be01ac903810906f6096ca2482292a42033c017855b03b2477401e81630da61a3c2238031019a124c19b814d804e07e412e90b5150500c606782db0062447c0a6403d88fa47740d980af0172527ca2380df00d6481c084959706f6096ca249521019e009c1548287065e0ec401e8a6b1492298c5328a6908d20e8c09080051e1100f6067803d08d205360138ab3155e0c8c0a6432fa8920dec278867b2aa604c40e04123836602bc23e80b901be01ac90381092b2e0deca4f828b0522048c196c1fd0617146c176c573097a15e2091c02706f611f4a908c97288e094c4528ff70246160c531921514c908a60d980b9015e2eca0d9c0272a4206cc54841bd85da34b20d9c1bd2a4202e406781b304520f04013847d15062a3454791c511ca18147fb819f150d033e01380cf152106ce23e82290782134c2628ff703650a2623e8310845311f4226851b0ae611f4226851b23ba06f405c952109e213f40138229137d090603d8469074647fc6c04229804e2a345478a91150e56e452641bd88fa4dec18884c505ba25da05cc47d01724dec82784c3098a06f4226852d059e0a6a0dec54d0ab6069404589768173009c05c8b7d037a06a40d6906314fd06f623e80b923ba146c7fb84fb1e86113426981b38b3a009c541884911cd02e623e952101d202e427e81bb0aea) (q (ReplayFast.packedGroup 6 0x7400b810881570124999403782c200dc05586bb08fa056a055c0370d7611f428d844b0792153405596691fee06a40bc816923f105e61258179050106a623e80370d760c449b0851b08960f24b3486c9012a02640219603001201aa0bcc62104963e1413e416188fa00dc35d9669062216f42b984c509fa481c0b0805f013247e4305824b0502032c13e416188fa00dc35d815bacd200b47fb94f103ed00de23e8037288e00b47fb94f1002902ae2bd8579098a0c3a01fc4c9035215ea01cc8a504a6018201bc037007202ac1204039a54a0a8201bc47d006e0ab41508ff712ba00e401f80990552046c36b868f02ea01ac23e86d7001206fc22e403f88fa13f441f857302d2146c140827d2692032a01cc037054211f47fb895d2a42156c0ea86170dae1a3c1098493007220fc01f85e502d61c8439586df052900e60219223007d00de23e815b006e075430b86d70c761a3c0bc81d3054d00de0ad81610d7e18ec0358039006d058623e816082b711f42e4815b02c30c4436b936f02c1056e2e486bf02b5074e0ea875d0a9a074c0fc4037854e156c012854d006d090623e8ff712ba4a94156829d0dae1a3c160883f0a6209043bb845d02ba0b8c13e42c188fa3fdc4ae9648829711f47fb86d9058217444ae814b01ce4a941548530829711f402b80090552052a160c47d1fee47940228f4d26c2017c07380ad02190ace2c5858d0d3e11f47fb82b30ba2012c1d883c109f23d349b091c885671b0c08a80a91e3e0a02158c2a9027a018202ac14500a90a963898116853300745ee429582da0492148c07d005908ce0be90a0844308841198eae846b0ffc01641e58a3614b40f2408f811e00b2092c125046906fe0c4837105be06fa145c70728bd0a1e943802c84f31d840f2427783d20962139d0fb04764884397826a846b00745f2422d80fa01820f0c65901d1027604e82df067207841168234813b027483141a189c615040d0402d805a00745ed41cb803a072a030c01d00c109b603e8108826f007409b41f783ee04241e9806482470074091426b803a2f22130c141025205ca12ec01d0c71096e00e8a8082b31d243a7872502f9007600e80c381864a9407a407781d206443518158802b005403b4039802a00e2122c0152a7d03ee00a80fa848700546614011802a00420ebc01503ad090600a82428277005409d411b802a046a03cc01500f1021e00a8086805300540144163802a058a0dac015036905b600a816c807f005401f406f802a01ba116c015045908fe00a8d568463005414a422f802a3212114c01528cd040e00a8102838700540e1421d802a3e1a066c0150199085600a8e6280d700540354205802a44020b3c01502cd07f600a8cf083f300543c041f7802a3be20f8c0151ad9079600a878283bf005470841dd802a32ea073c01501cd045600a811483b7005464441c9802a0d0a0dfc015068106f600a8ddc8373005469141b3802a35ba0cfc0151b1d066600a8d2e832300547804177802a3ae20b2c0151c25058600a934c80030054000415b802a377a0acc0151e0905360cc831881ef044407b414bac0602620a4c5bf019504de00a8de08247072c03a411d802a3baa032c0151df9015e00a95f100ca015a08bc0150efd042600a8d7280af005402b4107802a3452017c02f1226041c6a98d4e820f08c46ae402f922608bc01740c7803a031c5a540f5802a378a074c0151e05038622d854701821e2c383811310a61e6a051c0490585028639382b2810b146c6fd406581520b04140402f844608e46a54005a06a13ec050806505a2038400280a324ca1a4ca0f869502f90016002872300ca028416884fb01c2028c932810f1e3603a433e82ab005e056c87d81c12c021d3c042824901a21e5c07380b718da2934a618a96800b1c8c03280a105a213ec07080a301d244bc002802702b64e840e09601090631b470d40e989f615ec95b848281471c8c3b1876503ca1d3a050d41f01c2019439184fb005e041c050851d0a3e44bc93287010e16060405182f50e9e16bc1a240a3819a045405483351e3e09f2050c10709f600bc2b980f50142033408a80a92d1e0c1c0519654814313ec391874f283e03842e68701005e13ec81a81071eea15cc07a82ff014210640ae40a183ba16543b280e9048a069c05080d1020601240e081c902e503f601780fc820f041c27d8723220a507c07080650c7a1bfc10a41078ece13ec391874f00ca4994814879681fb1534a3340fb8c8e18ec08a40e18df2019427d802f03b2075400980210c7a0472032c06501c2009c39180fd09f603ec2ce9521005e056c20580e51c1e2e7c0c5406580ca038607e80fb020e427cb0280e1120626944d382651239041ea909035274203940178e1280cb019407ec72320dd0196a90872309f600bc07d80650e4613ec07d859d004e548401780fd020e1f3477a410781f6212207ec6cd24d103ee39190ce80cb009c2a2859d10922a145418a8700ca3b3a07bc083175903d600a8cf681e300bc2a693fa81db11a43ac40e98eca0c0a06cc0cf150103460ec82768197076c370815c8167163c13040978e82008a032c45b0746036407b80f102963d4a019c027137e00cc27d8097004e2a0c013807b109229fc39391e30b3a02646be403d805e11f42348efc8067025c013802f0066) (ReplayFast.packedGroup 6 0xb6201802c83cf0fec01641e587fa00b20efc3f10059075e1f9802c83ab0fac01641d387ca00b20dec3e3005906de308802c83670ea401641b18c3a00b20d7c60d005906b61f6802c83531864016419f87f200b20cbc3ef0059062e279802c830f0f0c016417f854e009c4e3417d84a6009c54b416785ee0b020b1c2c3004e23ba095c12b0591021e0618086814302840d8919e8007030c001822882bf158c09b414b804e056a081c5f5020504fe0c1820302cd04ee26594ac821b1894016405588fe00b200cc01900a9041e3a98755003a030c14d4103807a018207cd025233a0074373827a81ef379cac28e1881e703cc69280ef1a6103ce07980f91b2103b670a8de501d635d2068c0c302fe057c9354085810a008a065c55f0e5a136205fc045048a0a94a0d899281770b7c07f401d803a2a3a05cc479005902ce234807d0bf2233c44e88510dce1f1465882cc815f1404016407f804e01fc28681f8814b0964683806081470824186827e813f05d410b4099ad1200b204bc08901ed024629b91d2811b2a140138298811703cc07c819e80cf06cc03381de810b025c013825e80cf03cc07581bc80bf1004016405d819a1714024405980b2175c10c930e80af050c05d818680930334a3b806a80870f04016403f800a049201ec5ef0be61e4c016403789f200b2018d5d9005900a61348267035d005e09887d4802b09c46604009807a00b400a8017006e11f401880e70012580c014403189f20f04aee8262805300f40168015002e00dca5e802901224c1406680310d8659a2018c037002e0054a5e803d005a13e41e0847d07f625742e5814a805300f401684f90782005400b803708fa188c04683fb12ba172c02b82a902c50056033802d009252f400a80312a4211f401484c509f613f416e8977008617bc04f812500ba00fc02f404388fa00a42628085011500fe2a286f10e36010a014c067009252f400a8017006e11f401f81fb0d8600a4016813b047e5a9c00783d707a20ec40f8403f802a012401b8017019a0adc3458977015200fc22484d500ce00b434794bd00620764a90847d0db217bc0048f1f02de47ec1ae8335051e05f4092809f09d6017412b805e807f00dc00b8085019a0054a90847d00921a3c16e82671e3e0024345855b0ae615ec36c85190a36113401f81ad09b2081414f814905660342042c04908fa005416e806700530aa4014810880cf0124a5e8017006e11f41e084f9299e47244b0804b01990126a5e801708fa01248ee8067010a00b427c94cf20aa18549198196810b00540248067297a11f48ee80310012028c04f8125006e548402e871b00be151437880430bde1b3a033c03704f1017e0e98265048101760d4826503f1012628d8d3b005a11f4a5e80370d9e42ac0fb404387464a6200ac47d1fee005c01b80e708fa005493e804b0782079a014c22d0059005600b8037022a039c23e8015005207942a6937b209e131427e844b03824a943618098802b005c01b80e7254a010ca67802d002e00dc08a80e708fa0aa4030807d0092477428d9349002a1b0c2df8289010a032c6d8827c809301843b6802d024a34e43c34043a99e00b400b8037022a042402182a90459010e00b803700ad00a6a678017006e039c05b811508fa00a495282a9017100a6016847d004e062c0764017805211f400b854b24be0294016804300920aa4136806080930abc12480148053010c052804908fa005c28d93490a3a14640ea80370ab6019c08186d90daa338c05780090d160b1c0f980dd007e09d4014805d017e131c10d4043802e146c23e805f089a0f24021405f80be010e02180a5006e11f404a824b048e1b62052c049002e152c92f851b006e11f41e084f923da533c69d83fb00be010c361824b020651c4088810c8093005c2a5925f0a3601248f69361299d012623e8049006e4a94298829704dd01760ea85c300ba0572024c04908fa4a940648297014a075a02ec0b303d2337a00bc017006e11f402e86ce814706eca89405d80ba04fc06e805d0a421a3c34580a30ab6041a04cc47d23ba0494154806129ca580c14880990f0e00b209fc47d05a1041e0ea81f503e6060c0db40a388fa00dc00b805d01461b3c09f85b1020d04fe36982c70205007600e813e8173007405c42d1803a0bb206cc01d01b101fe00e807e84bf007412f42cf803a2512165c01d1331085e00e8216838f00740e342c9803a25b2157c01d055d0b1600e82d0838300740e042c3803a240a160c01d184d0ab600e8c4a854f00745134295803a2c72129c01d183d090600e8a2e83f3007451841d3803a2aa20d4c01d1555069600e8be082f300745024161803a2c7a0adc01d160104d600e89da81ff00741bc40ab803a2fa202ec017006e11f436c801d002e11f48ee90e5005a02ac154812500c217e403e82ed003a438c88b809900ba35a2055c01d08fa005c8728f9d005a0abc1238014811700dc36c401788fa477487280170116104c055824b049204d403340ab8b8618b424085df08a1022e23e8af10899005e23e80170ae613f42bc868f0d16170c2ad801d0a4207540e081a5036d005e23e8579002e439423e91dd0ab600240d280dd035a022c29682cf03e603fc0da408b8b864d24225862d0996022c0f440178156439423e8037020609242b984fd0132)))) (q (q (ReplayFast.packedGroup 6 0x1ec022813c80f70e1c0fa85cb0a9613c49928109213205a44c0401f81c6007a037c0cd022a012c998403f8be6267c10f401780de005c084807b007e0e1c006800f0096013c07a80eb01c2059201fc6a10b1616342e385c100ee0bec34b85f3007d005e2b8856f11ea0be42e5816d002d01be00e806f008a0e1c2e381e080df00740f094970b8e0e1c006800f0096013c03780e181be05bc0504051818e03940b240298386099c01483730299005e3a48124802b1d440b6400780ea497c00380170b9e01441c3818b002a071c0988498802b497c00385cf00a20e1c0c5880311ea07a400a8060802f001c0f4806124be04c45c781251fee03849b38323002e09aa003c123000e0a1492f40e1a4be152c2e78051070e0b5c01880230bea3bba003c1e900c2001c08e40d98e9a074c26c4015802a05dc0c882230239035e02a8022800f001c085401b800e006a063c0070815030600380d8817b001c53f40b3800e2a62050c007137d02760038a908127001c5434081800e293203fc2a903da033202dc00700b501e6003825a80b70af412d4035830e06dc02f400b836e0522003c0c30016001c004814b10160232013c08f04ed002e011800b00b600d403082bb00f2009c09285f500fe3b84030819f19b2342203fc023006a002c03080790576016c03f819f0bc202f4766407f806a0184011800b00f2009c09285f51109009e0038061057601fc005805b006e3b340138187035e1c9473f857d0bd9009e03082bb00fe002c0138ee1220e08e41118d67041a3aca013c00700fe016c05c8037033e009a03cc02308de008c01a80610576002c76f4035804601fc00580f3000e016c01b808f03d20b4c05285e1036200d403c815d062a02040cc80268103018c37081a280f301fc005800700b600dc07d80270086534a01ac05b00fe023c0118007006e02e4013c035004e056c046878b193a067201ec1c100e9002e0058035004e01e40ad400b800e0024011805b0172024c01e800b006a009c92f815b02f20b14060846f0422023c0cc800d001e012c6c080df1b2636f406b8080812700d4013815b000e016c01b80790172010c0f281e7000e00240b8407985560a2c046403d8016001c013854b007a500c0bc403d80b6002c01a8007004e00f40e081350cf6038405c817e807b0e845d8801d000e0a0c09282ab006a009c0ad80c101c202340048023058a11bc32c803d2862109a02dc00b000e009c02d854b0126084403c80c708ea05e41418bb1280659b4092801d07421b9c050407980b6002c013809d00b6001c5c781252a92007403c80231faa1b9c9eb83a108ea02864cf88d910ae3e4203cc05b000e3f5438293d709e2152c407809303d20e1c0798079208e084c30582588127001c02d854b09e200d4030809300ea0704a018131101e0e1c0f990471a11024e02d800b004e024c04ec13102f1024e15580610296016c0038b8f024a3e2c0a082c480b700d4013815b000e016c092809d00c217e404981f105f5024e02d8125013a01842fc807d0126007405086f1125d028600380091e490276049805b000e009c04e80090552028408980b30f160ab2059c17b114102860f4822b038a0964066930702290276049801d00b6049401190251e29024e02d8125000e009c049806100fa40b404e800901660ab204ec02303fe3c52049c05b024a05ec003802719920bc4450802302260a34174407f8016046202dc07f0016016c00384fb004e05e413581470e4e3d3c3b4811105be027419582b9027d01fe003802700c201f466480a104d5016e01382cb02c5002e0a9800b0236009c01a815b001603042a3800702f604e402d8b8f02261f44276405b806a054c0e080070a9613c4005826500f601fc0b0802301820494102809300c21f743df81e91782016c08982ab2a92203c9eb967704610586003802700124c94156407f806a001c013902d264a0582005c0c10a8e00d40a981c1000e0694005808d000a415c22d8409003a39e402a802300fe19fc3aa82fd10a5002e003803502a607040d2802700160154011815b0a1a0232005c007006a054c0e081a5006e03040138e790016116c0bd8294834b002405c895b0045002e0928153000e19ec2ba800b0a9a3d7c00e4199806e010c104414b806a052a0c2c0090045046e013817904ca332208cc02702f103ce01080130192046a01ac035004e09aa01ad067006902ae35082c4806b06642a4812501e6009c0bc84ef030a332408c90fd0de221a4439860510da00d46ac81bf20d61ed446188d901561d4c8fe904525721dbc38d867d018e008c32793d91d5506160928007030a009c003854b09e203cc0bc81a5006a0b9c2518060834b001ca0381b3046d06668a9801c81e745d4003c027000e0692077c1b901de0662076c0f301d904be1548797025e3f8a0b8c24d05890506004808c825304a40a08170802b4e6c0a38014840b008c10885f703e226046a240b7816e0812018c055006102fe0f380bf0059086615e82190bea087a10dc04503e9086644590a919d1005e27b8016842f0aa40114209805a41240f242058a8a48c2014c3350051005611e801481231374048415f81860b92003c00702bd080e06182b4804b030c01241fb81860a8a04ac3cd012907e61e683ae83ef0f341da41f5879a0ec20f8c3cd0c5d) (ReplayFast.packedGroup 6 0x2fc208800a8037001c04280ab0325001e003802d001f02140558ecc800f00b403080070bde01d40e58323024a4dcc39380bc800f01d40e5802d00c20c8c092850302a6006c0e381430ac209740268085000e01cc0b4804500b20354685816b001e02ac76e400f801e06b202cc04d09a61c9c3918167241a222444187c51162041401980d30cfa01fc228817c808b01cc281804d00b201740ea819f0202222444187c51162041401980d30cfa57440ac400780ea072c01680610646049428181530036071c0a1856104ba0134042817304c204b40988101110622c4019867d008a016402e806f008609d409d81a92ba2001c26c404580c21584022807d0412134c26580ab00e101160558d62805b0974016804d00c900b605e80c3000201d40e5805d015e0164021808f00be02640e381430ac200b401a80450bde021412e804d024a56fc44188b1006619f465f84e70196193c1708f4f0192039c0ec827502a22eb204cc05d00b2010c03a81c7018600040e580af011e017c2f7808504ba01340a18561005a0494adf8883116200cc33e8cbf09ce032c32781e91e9e0324066406f80ba030c037402d8a0604340479261018601bc016823509a6132c3a880d880df016400080430131008e0378022801f003c0114007800e008a071c1e1004500fe01f802281c30864011406b80d6008a02ec05d0045016e02d802281bb03e401140d78206008a02cc0590045015602a8022809f013c01140ab8156008a025c04b0045032e1758022808b0114011403b8076008a058c3df004500e601c8022805f00bc01140a9abf6008a015c02b0045029e8ce8022803f007c0114017802e008a051d04b004502564af8022802b00540114091a6fe008a045d3790045021615e802280ff1a0c011407b8cb2008a028cfc10045013623b8022809317cc01140338d6e008a018c6b900450096237802380f2009412e802300920072011c02504ba014404e8075009a06ec019854b00623fdc0c2808d0812008c2a28d85000202f4a0386e72172055a026c02504ba0614046845b00a202740678081018e039470d80d70092013400e40478a5214ac0e44025817a158c012812520ce04da012c051013a02f403d832300c20c9403f91eb003a030c012821703d2033408a80a90192011c062407f86ba0d7c15f818f232e0b7c040820104fa02840a782e1025a089a03dc07b0726232a03dc0bd241a222441d80c300f601fc0f4913900c101fe373829280f7139c02892cb013901461398137030a0142014c72f005101de002809c80e30b64110406780ce022c077406f81ca031c06080ff00aa4de470b400f8d42003a003c6a1000d008e083802280d71a843d5405d8d42073a02dc6a1072d0166350848480ab1a84042404f8d424cfa018c0310045012e350805c806700cc0114025804a008a024c2f10045011635088c480771a8405840398d42081a017c6a12c2900ae35094a0803f1a84a3440178d42066a00ac6a127cd003e9028132801308bc1404007844a17743144001802a000401d8055004602e40ef8197000e002400780170d36406c73d801c802f000401d80550046077c0048076801f015401180b90ade070403b821d0d3500260038015000200ec05c8055037a065c0048797003e1a6c06585e32036435c0d581c08013002414e85c7000e000401d8055002a02e42ad81d708aa01d42b781c10c9e008c02d812b011a003c042809d0d6a361c6fb88ab01d656f2007c00304a2069c7d940078012000401d80b903ae123c007803b0002015424780b903be075c003801707b6043c1db93c50056039c0ee81fd2322090c02c81da802f021434d8d16801f0a749e8800d001e038c00b4009800200ec02a802300b602e40ef81d7032e001c01c806f00920114266848f005e46448cd80088093171c2ad804900964f4c06480a70a9610ca022c03b00020154011805b0172011413d80850ded0116000803b00de080c2a680150172156c0cb80070ef222fc02281c100d606246954015800200ec02a81df03ae001c00a8061058a341a022c04b0192029c74440158076000405c805503be06f40eb8197000e0114092811f04aa0394063801509ae051c0a291ab2af2021470e4015802a05ca022c55b000a021434d811f01ca031c0608e17194203fc16793ec80770004091825d0076071c0a181d7032e05cc1d08113012204c4049403b83ae065c94480bc805f04549e9806a803f171c45d4009810a3342000c009000e011401d802f003e07dc03785c105620002017c04b001a00ec0228009000e073c20281f90b160a8403f802e8077011400480750396071c0a184f70076013c0b9403b808a002403a81cb038e050c003801f00de073c40e838700f61b1415483c90b16164c2e580dd0076028c038404580ea00240e58007008a05a414085cb070d00be017806080f70e1c2c591a3003e001c03782a900c20254017c20b005d01be003806e803f171c1c34017992a32440758ca28013001c00f806f0012005c01184550742193c2e3838703f2013c79d8fd5024a1b9c02d803e803f005c011800908aa0e84155801f0c9e171c1c381f9009e3cec7ea81250dce00fa00fc0f10011005e4bb8009800e005c011800900f601bc1508387001a003c0258045003d01ee00b8023000e0aa4366806100fa)) (q (ReplayFast.packedGroup 5 0x240038005003a2e7c0f48bb100021b9c3818711001a0044047800f023e015404580c701ca3872008c009000e001400e8b9f024a2ec40538092801b0494006808f01ba024a006c0fd0a9a04ac04380030d2a04ba000c007000a007400d800909fa030c04481eb001a09ec07e937b040600043818053039a005a006c01b00120224003811f0186001c00480cf034602ec0ca4005804a006c004800701861db400281e90022007c00980210b1a16542cd8027019e05d404d809f0a5e06343268097053a006400681a300a6037c05d800101d90066004876d0186006c0f48013000e0094002801f004e00842ca858d0b36026c04f818d012e14ac27e855b010a00a40a2801902e6044c01580a9012602340e883c9024a38cc05e402b800a0272014c183013d009e27e814303763d3c036812900ae00e45d680db005900863b680c3003607a4009801f002200240028025000e13f401080e3053a00ac2e28063015a009c5d68029037602d401c802d80aa39da014c0270036030c004802101c6171417480072cda07a413f85c70eda00bc2c58013003e001427e80cf01763c340148233041e09540478169176e024a014c12501ae015478740278186006c0f480090042038c2e2827f0eda00bc008829d000a001c041811f04aa033c05d806901ed00863b6805101c5004e2c98021002607642cf80c900a2039a00fc76d000a00ec04880e28023030c00d81e90012001403d876d004a001c04280111dca03ec771803b00a1004606181e900aa00442f780d7004e02940928283043648540494011818607a403d876d006222b400886e7016e012a008c0c305ce02f2002c07b01d2001c00281250eda009400d800909fa030c04280110376064c14e801f0a9659b438a806b28061b9c048863f0742000401f8287011e0394033401f818607a403d80e9000a04943b68155038a007c096816d0b7a00a411d40118012001c002812502423a3c040400f81720662005c0550116031c0728e0880130284004800700ee0042004c00900c20c840074009805a007400585ef0022151403d8755000e13ec061803700121b9c3b788dd10e200ca004d0a105d21d343928008806f078c05e400983d200249ad8041279900ce05e81a1012500b60088b9f000d0046092832505e6001a005c025000e030c04280a1001600740088125064a01ec070803100c222bc44590df0e7e044c37386f1018a3f540594011817a419c01e400b800e2e7c01280a1024e0494005871b0139002e09284ef064a001c2a68085016250cc04a88c9119a193c458883b24da00cc1c1801b0cfa00dc02a80c10172069402182870022) (q (ReplayFast.packedGroup 3 0x7a40048005003a2ec40038b9f000215340428011023e096412785e10016003c02781fb2ad90046004801b011e003407980c3000e001400e854d09fa004437382e902be05a4a898215007202ea006c009000e001400e8b9f024a2ec400d80c3001a0ba4089801300e6023c05180928027001400e8009003600340af800704f62e7c0928bb10002047c06780bb0026163c2cb92350046003c06b804f1e19004e002801d000e003413d80090036030c08f80cf173e0494000801303f6045a009c27b02be047c05d81e9015a07bc5d8854d09fa156c1db80d1006a0124786876124da06d400a8145008e4812006c01b0186) (ReplayFast.packedGroup 1 0x1e40038005003a153400d800909fa030c0f4800d01e6000413d80fd26f6000c38187110406060400b805b011d000600680c30036)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33579 : (runProg 6 (evenMask 217) (s33579,get4 s33579 0) p33579).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1.H1 := by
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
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
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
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
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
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
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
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
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1593 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1598 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1773 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1777 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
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
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z1996 := (m.sepC 38 (by decide))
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
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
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
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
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
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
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
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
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
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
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
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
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
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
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
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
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
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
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
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4053 := (m.poolC true [11, 14] [16] 0 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4273 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4275 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4321 := (m.poolC true [21, 26] [16] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4323 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4373 := (m.poolC true [22, 26] [16] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4397 := (m.poolC true [22, 41] [16] 0 0 (by decide))
  have Z4398 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4399 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4413 := (m.poolC true [22, 61] [16] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4587 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 30] [40] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 54] [40] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6370 := (m.poolC false [18, 30] [40] 1 0 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6398 := (m.poolC false [18, 63] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6502 := (m.poolC false [24, 30] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [30, 57] [40] 1 0 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6642 := (m.poolC false [33, 54] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6706 := (m.poolC false [54, 63] [40] 1 0 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h23 h27 h30 h38 h64 h72 h78 h87 h90 h92 h93 h102 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u26 := (R u90 Z1307 90)
  have u29 := (R u93 Z1466 93)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s33579 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3501,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z970,Z4965,Z970,Z970⟩,⟨Z1887,(R (R Z5573 u23 23) u87 87),Z1887,Z1887⟩,⟨Z2652,(R (R Z7059 u16 16) u30 30),Z2652,Z2652⟩⟩,⟨⟨Z165,Z3760,Z165,Z165⟩,⟨Z1111,(R (R (R Z5105 u23 23) u78 78) u87 87),Z1111,Z1111⟩,⟨(R (R Z2097 u72 72) u102 102),Z5866,(R (R Z2097 u72 72) u102 102),(R (R Z2097 u72 72) u102 102)⟩,⟨Z2792,(R Z7401 u92 92),Z2792,Z2792⟩⟩,⟨⟨(R (R u8 Z375 8) u16 16),(R Z4074 u27 27),(R (R u8 Z375 8) u16 16),(R (R u8 Z375 8) u16 16)⟩,⟨(R (R u90 Z1354 90) u92 92),(R (R Z5225 u23 23) u87 87),(R (R u90 Z1354 90) u92 92),(R (R u90 Z1354 90) u92 92)⟩,⟨(R u107 Z2277 107),Z6634,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R u90 Z2976 90),(R (R (R Z7790 u30 30) u64 64) u128 128),(R u90 Z2976 90),(R u90 Z2976 90)⟩⟩,⟨⟨(R u45 Z631 45),(R (R Z4404 u23 23) u87 87),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),Z5407,(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨(R u49 Z2492 49),(R (R Z6873 u64 64) u128 128),(R u49 Z2492 49),(R u49 Z2492 49)⟩,(R Z3207 u128 128)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3559,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z997,(R Z5000 u27 27),Z997,Z997⟩,⟨(R u38 Z1962 38),(R Z5666 u27 27),(R u38 Z1962 38),(R u38 Z1962 38)⟩,⟨Z2672,(R Z7174 u16 16),Z2672,Z2672⟩⟩,⟨⟨(R u1 Z200 1),Z3811,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1142,(R Z5150 u78 78),Z1142,Z1142⟩,⟨Z2201,Z6158,Z2201,Z2201⟩,⟨Z2840,(R (R (R Z7460 u30 30) u64 64) u128 128),Z2840,Z2840⟩⟩,⟨⟨(R Z482 u26 26),(R Z4168 u78 78),(R Z482 u26 26),(R Z482 u26 26)⟩,⟨Z1430,Z5273,Z1430,Z1430⟩,⟨(R u109 Z2319 109),(R Z6721 u92 92),(R u109 Z2319 109),(R u109 Z2319 109)⟩,(R u107 Z3028 107)⟩,⟨⟨(R Z748 u16 16),(R Z4510 u27 27),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1731,(R Z5448 u27 27),Z1731,Z1731⟩,⟨(R u113 Z2518 113),(R Z6919 u16 16),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3263⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3635,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1021,Z5046,Z1021,Z1021⟩,⟨Z2029,Z5756,Z2029,Z2029⟩,⟨(R u113 Z2714 113),(R Z7320 u16 16),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u38 (R u8 Z262 8) 38),Z3858,(R u38 (R u8 Z262 8) 38),(R u38 (R u8 Z262 8) 38)⟩,⟨Z1238,(R Z5178 u78 78),Z1238,Z1238⟩,⟨(R u43 Z2225 43),(R (R Z6346 u64 64) u128 128),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z2872,Z7574,Z2872,Z2872⟩⟩,⟨⟨(R u107 Z542 107),Z4252,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u93 Z1515 93),Z5309,(R u93 Z1515 93),(R u93 Z1515 93)⟩,⟨(R u45 Z2335 45),(R (R Z6770 u16 16) u30 30),(R u45 Z2335 45),(R u45 Z2335 45)⟩,(R Z3075 u64 64)⟩,⟨⟨(R (R Z824 u72 72) u78 78),(R (R Z4909 u27 27) u78 78),(R (R Z824 u72 72) u78 78),(R (R Z824 u72 72) u78 78)⟩,⟨(R u107 Z1815 107),Z5502,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2551 113),(R (R Z6945 u64 64) u128 128),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3395⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3683,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1065 u23 23),(R (R Z5076 u27 27) u78 78),(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨(R u8 Z2058 8),Z5784,(R u8 Z2058 8),(R u8 Z2058 8)⟩,⟨Z2756,(R (R (R Z7352 u16 16) u64 64) u128 128),Z2756,Z2756⟩⟩,⟨⟨(R Z348 u72 72),Z3880,(R Z348 u72 72),(R Z348 u72 72)⟩,⟨(R u90 Z1283 90),Z5202,(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨(R u43 Z2245 43),(R (R Z6534 u30 30) u92 92),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R u113 Z2928 113),(R (R Z7681 u64 64) u128 128),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z590 u16 16),Z4359,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R (R (R Z1593 u23 23) u27 27) u29 29),(R Z5357 u27 27),(R (R (R Z1593 u23 23) u27 27) u29 29),(R (R (R Z1593 u23 23) u27 27) u29 29)⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6821,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨(R Z905 u26 26),Z4932,(R Z905 u26 26),(R Z905 u26 26)⟩,⟨Z1863,(R (R Z5546 u23 23) u87 87),Z1863,Z1863⟩,⟨(R u113 Z2605 113),(R Z7005 u30 30),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3456⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3517,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z984 u87 87),(R (R Z4972 u23 23) u87 87),(R Z984 u87 87),(R Z984 u87 87)⟩,⟨(R u45 (R u38 Z1892 38) 45),(R (R Z5577 u23 23) u87 87),(R u45 (R u38 Z1892 38) 45),(R u45 (R u38 Z1892 38) 45)⟩,⟨Z2660,Z7115,Z2660,Z2660⟩⟩,⟨⟨Z181,Z3764,Z181,Z181⟩,⟨Z1124,(R (R (R Z5110 u23 23) u78 78) u87 87),Z1124,Z1124⟩,⟨(R (R Z2101 u72 72) u102 102),(R Z5994 u30 30),(R (R Z2101 u72 72) u102 102),(R (R Z2101 u72 72) u102 102)⟩,⟨Z2815,Z7411,Z2815,Z2815⟩⟩,⟨⟨(R u1 Z408 1),Z4094,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u90 Z1358 90),(R (R Z5231 u23 23) u87 87),(R u90 Z1358 90),(R u90 Z1358 90)⟩,⟨(R u45 Z2300 45),(R (R Z6650 u64 64) u128 128),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u90 Z2985 90),Z7797,(R u90 Z2985 90),(R u90 Z2985 90)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z4408 u23 23) u87 87),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1654,(R (R (R Z5419 u23 23) u27 27) u87 87),Z1654,Z1654⟩,⟨(R u49 Z2505 49),(R (R Z6883 u64 64) u128 128),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3211⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3585,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1001,Z5015,Z1001,Z1001⟩,⟨(R u38 Z1967 38),(R Z5673 u27 27),(R u38 Z1967 38),(R u38 Z1967 38)⟩,⟨Z2676,(R Z7186 u16 16),Z2676,Z2676⟩⟩,⟨⟨(R u65 Z226 65),Z3825,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1147,(R Z5155 u78 78),Z1147,Z1147⟩,⟨Z2205,(R Z6198 u30 30),Z2205,Z2205⟩,⟨Z2847,(R (R Z7482 u64 64) u128 128),Z2847,Z2847⟩⟩,⟨⟨(R u90 Z488 90),Z4190,(R u90 Z488 90),(R u90 Z488 90)⟩,⟨(R (R Z1434 u26 26) u27 27),Z5279,(R (R Z1434 u26 26) u27 27),(R (R Z1434 u26 26) u27 27)⟩,⟨(R u109 Z2323 109),(R (R Z6730 u64 64) u128 128),(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R u107 Z3037 107)⟩,⟨⟨Z755,Z4576,Z755,Z755⟩,⟨Z1771,(R Z5452 u27 27),Z1771,Z1771⟩,⟨(R u49 Z2523 49),(R (R Z6923 u16 16) u30 30),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3324⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3652,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1028,(R Z5057 u78 78),Z1028,Z1028⟩,⟨Z2041,Z5760,Z2041,Z2041⟩,⟨(R u113 Z2725 113),(R Z7325 u16 16),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R (R (R Z295 u72 72) u78 78) u102 102),Z3862,(R (R (R Z295 u72 72) u78 78) u102 102),(R (R (R Z295 u72 72) u78 78) u102 102)⟩,⟨(R (R Z1248 u72 72) u87 87),(R Z5182 u78 78),(R (R Z1248 u72 72) u87 87),(R (R Z1248 u72 72) u87 87)⟩,⟨(R u107 Z2230 107),(R (R Z6398 u64 64) u128 128),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z2879,(R (R Z7643 u30 30) u92 92),Z2879,Z2879⟩⟩,⟨⟨(R u107 Z551 107),Z4273,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u93 (R u90 Z1546 90) 93),(R (R (R Z5328 u23 23) u27 27) u87 87),(R u93 (R u90 Z1546 90) 93),(R u93 (R u90 Z1546 90) 93)⟩,⟨(R u45 Z2339 45),(R (R (R Z6778 u16 16) u64 64) u128 128),(R u45 Z2339 45),(R u45 Z2339 45)⟩,(R (R Z3100 u92 92) u128 128)⟩,⟨⟨(R Z828 u72 72),(R Z4915 u78 78),(R Z828 u72 72),(R Z828 u72 72)⟩,⟨(R u107 Z1828 107),(R (R (R Z5522 u23 23) u27 27) u87 87),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2555 113),(R (R Z6970 u64 64) u128 128),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3417⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3707,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u93 Z1077 93),(R Z5085 u78 78),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u38 (R u8 Z2062 8) 38),Z5788,(R u38 (R u8 Z2062 8) 38),(R u38 (R u8 Z2062 8) 38)⟩,⟨Z2771,(R (R Z7366 u16 16) u30 30),Z2771,Z2771⟩⟩,⟨⟨(R Z352 u87 87),Z3884,(R Z352 u87 87),(R Z352 u87 87)⟩,⟨(R u93 Z1292 93),Z5206,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u43 Z2249 43),(R Z6562 u92 92),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z2947,(R (R (R Z7704 u30 30) u64 64) u128 128),Z2947,Z2947⟩⟩,⟨⟨Z602,(R (R (R Z4375 u23 23) u27 27) u87 87),Z602,Z602⟩,⟨(R u93 Z1602 93),Z5373,(R u93 Z1602 93),(R u93 Z1602 93)⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z6843 u92 92),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨(R u90 Z920 90),(R Z4940 u27 27),(R u90 Z920 90),(R u90 Z920 90)⟩,⟨Z1869,(R (R Z5550 u23 23) u87 87),Z1869,Z1869⟩,⟨(R u113 Z2616 113),Z7018,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3463⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3525,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z989,(R (R Z4976 u23 23) u87 87),Z989,Z989⟩,⟨(R u109 Z1930 109),(R (R Z5581 u23 23) u87 87),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2664,(R Z7139 u30 30),Z2664,Z2664⟩⟩,⟨⟨(R Z188 u72 72),Z3771,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1128,(R (R (R Z5114 u23 23) u78 78) u87 87),Z1128,Z1128⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R Z6026 u64 64) u128 128),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2821,(R Z7425 u30 30),Z2821,Z2821⟩⟩,⟨⟨Z455,Z4120,Z455,Z455⟩,⟨Z1399,(R Z5249 u27 27),Z1399,Z1399⟩,⟨(R u45 Z2309 45),Z6690,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u90 Z2990 90),(R (R Z7822 u64 64) u128 128),(R u90 Z2990 90),(R u90 Z2990 90)⟩⟩,⟨⟨(R Z693 u16 16),(R (R Z4415 u23 23) u87 87),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R (R Z1674 u92 92) u128 128),(R (R Z5425 u23 23) u87 87),(R (R Z1674 u92 92) u128 128),(R (R Z1674 u92 92) u128 128)⟩,⟨(R u113 Z2509 113),Z6893,(R u113 Z2509 113),(R u113 Z2509 113)⟩,(R Z3236 u64 64)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3614,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1005,Z5020,Z1005,Z1005⟩,⟨Z2017,(R Z5693 u27 27),Z2017,Z2017⟩,⟨Z2680,(R Z7293 u16 16),Z2680,Z2680⟩⟩,⟨⟨(R u65 Z233 65),Z3829,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u8 Z1215 8),(R Z5161 u78 78),(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨(R u43 Z2214 43),Z6226,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R Z2861 u64 64),Z7507,(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R u90 Z501 90),(R (R Z4198 u23 23) u87 87),(R u90 Z501 90),(R u90 Z501 90)⟩,⟨(R u93 Z1496 93),Z5284,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2327 109),Z6740,(R u109 Z2327 109),(R u109 Z2327 109)⟩,(R u107 Z3045 107)⟩,⟨⟨Z772,Z4587,Z772,Z772⟩,⟨(R Z1779 u102 102),Z5478,(R Z1779 u102 102),(R Z1779 u102 102)⟩,⟨(R u49 Z2527 49),(R Z6928 u16 16),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3328⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3660,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1037 u92 92),(R Z5063 u78 78),(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨Z2047,Z5772,Z2047,Z2047⟩,⟨Z2736,(R (R (R Z7331 u16 16) u64 64) u128 128),Z2736,Z2736⟩⟩,⟨⟨(R (R (R Z299 u72 72) u78 78) u102 102),Z3868,(R (R (R Z299 u72 72) u78 78) u102 102),(R (R (R Z299 u72 72) u78 78) u102 102)⟩,⟨(R (R Z1252 u72 72) u87 87),(R Z5187 u78 78),(R (R Z1252 u72 72) u87 87),(R (R Z1252 u72 72) u87 87)⟩,⟨(R u107 Z2237 107),Z6482,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R Z2888 u128 128),(R Z7654 u30 30),(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨(R u107 Z558 107),Z4308,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R u93 (R u90 Z1552 90) 93),(R (R Z5334 u23 23) u87 87),(R u93 (R u90 Z1552 90) 93),(R u93 (R u90 Z1552 90) 93)⟩,⟨(R (R Z2381 u78 78) u102 102),Z6788,(R (R Z2381 u78 78) u102 102),(R (R Z2381 u78 78) u102 102)⟩,(R (R Z3104 u92 92) u128 128)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4919 u78 78),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1849,(R (R (R Z5527 u23 23) u27 27) u87 87),Z1849,Z1849⟩,⟨Z2574,Z6976,Z2574,Z2574⟩,Z3434⟩⟩,⟨⟨⟨Z139,Z3713,Z139,Z139⟩,⟨Z1096,(R (R Z5090 u27 27) u78 78),Z1096,Z1096⟩,⟨Z2066,Z5805,Z2066,Z2066⟩,⟨(R Z2781 u102 102),(R Z7377 u16 16),(R Z2781 u102 102),(R Z2781 u102 102)⟩⟩,⟨⟨(R u8 Z359 8),Z4053,(R u8 Z359 8),(R u8 Z359 8)⟩,⟨(R u90 Z1339 90),Z5213,(R u90 Z1339 90),(R u90 Z1339 90)⟩,⟨(R u107 Z2269 107),(R Z6582 u30 30),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z2958,(R (R (R Z7767 u64 64) u92 92) u128 128),Z2958,Z2958⟩⟩,⟨⟨(R Z614 u92 92),(R (R Z4388 u23 23) u87 87),(R Z614 u92 92),(R Z614 u92 92)⟩,⟨(R u93 Z1610 93),Z5379,(R u93 Z1610 93),(R u93 Z1610 93)⟩,⟨Z2479,(R Z6851 u30 30),Z2479,Z2479⟩,(R (R Z3180 u30 30) u64 64)⟩,⟨⟨(R u90 Z924 90),Z4950,(R u90 Z924 90),(R u90 Z924 90)⟩,⟨Z1875,(R (R Z5557 u23 23) u87 87),Z1875,Z1875⟩,⟨Z2636,Z7027,Z2636,Z2636⟩,Z3488⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3547,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z993,(R Z4993 u27 27),Z993,Z993⟩,⟨(R u38 Z1953 38),(R (R Z5585 u23 23) u87 87),(R u38 Z1953 38),(R u38 Z1953 38)⟩,⟨Z2668,(R (R Z7151 u64 64) u128 128),Z2668,Z2668⟩⟩,⟨⟨(R Z192 u72 72),Z3794,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨Z1134,(R (R Z5132 u27 27) u78 78),Z1134,Z1134⟩,⟨Z2175,Z6110,Z2175,Z2175⟩,⟨(R Z2836 u87 87),(R Z7448 u92 92),(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨Z472,(R (R Z4142 u27 27) u78 78),Z472,Z472⟩,⟨(R Z1409 u92 92),(R Z5257 u27 27),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u109 Z2314 109),(R (R Z6710 u64 64) u128 128),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z2999,(R (R Z7836 u64 64) u128 128),Z2999,Z2999⟩⟩,⟨⟨(R (R Z697 u16 16) u30 30),(R Z4474 u27 27),(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨(R u49 (R u1 Z1694 1) 49),(R (R Z5429 u23 23) u87 87),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u113 Z2513 113),(R (R Z6900 u64 64) u128 128),(R u113 Z2513 113),(R u113 Z2513 113)⟩,(R Z3258 u128 128)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3618,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1009,Z5040,Z1009,Z1009⟩,⟨Z2022,(R Z5705 u27 27),Z2022,Z2022⟩,⟨(R u49 Z2700 49),(R (R (R Z7306 u16 16) u64 64) u128 128),(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨(R u8 Z249 8),Z3842,(R u8 Z249 8),(R u8 Z249 8)⟩,⟨Z1219,(R Z5172 u78 78),Z1219,Z1219⟩,⟨(R u43 Z2221 43),(R Z6310 u92 92),(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨(R Z2866 u64 64),(R (R (R Z7538 u30 30) u64 64) u128 128),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R u43 Z519 43),Z4218,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u93 Z1507 93),Z5302,(R u93 Z1507 93),(R u93 Z1507 93)⟩,⟨(R u45 (R u38 Z2331 38) 45),(R Z6765 u16 16),(R u45 (R u38 Z2331 38) 45),(R u45 (R u38 Z2331 38) 45)⟩,Z3067⟩,⟨⟨Z809,(R Z4904 u78 78),Z809,Z809⟩,⟨Z1784,Z5496,Z1784,Z1784⟩,⟨(R u49 Z2531 49),Z6934,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3357⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3675,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1041 u92 92),(R Z5069 u78 78),(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨(R u38 Z2052 38),Z5777,(R u38 Z2052 38),(R u38 Z2052 38)⟩,⟨(R u38 Z2748 38),(R Z7337 u16 16),(R u38 Z2748 38),(R u38 Z2748 38)⟩⟩,⟨⟨(R u8 Z309 8),Z3876,(R u8 Z309 8),(R u8 Z309 8)⟩,⟨(R (R (R Z1276 u26 26) u27 27) u29 29),(R Z5191 u78 78),(R (R (R Z1276 u26 26) u27 27) u29 29),(R (R (R Z1276 u26 26) u27 27) u29 29)⟩,⟨(R u107 Z2241 107),Z6502,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R Z2892 u128 128),Z7668,(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨(R Z586 u16 16),(R Z4322 u27 27),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1560,(R (R Z5338 u23 23) u87 87),Z1560,Z1560⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6801,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,(R u45 Z3119 45)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4925 u27 27),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1858,(R (R (R Z5531 u23 23) u27 27) u87 87),Z1858,Z1858⟩,⟨(R u49 Z2588 49),(R (R Z6992 u30 30) u92 92),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3451⟩⟩,⟨⟨⟨(R u8 Z158 8),Z3735,(R u8 Z158 8),(R u8 Z158 8)⟩,⟨Z1102,(R Z5098 u78 78),Z1102,Z1102⟩,⟨Z2080,Z5843,Z2080,Z2080⟩,⟨(R Z2785 u102 102),(R (R (R Z7387 u16 16) u64 64) u128 128),(R Z2785 u102 102),(R Z2785 u102 102)⟩⟩,⟨⟨(R u8 Z366 8),(R (R Z4065 u23 23) u87 87),(R u8 Z366 8),(R u8 Z366 8)⟩,⟨(R u90 Z1350 90),Z5219,(R u90 Z1350 90),(R u90 Z1350 90)⟩,⟨(R u107 Z2273 107),(R (R (R Z6599 u30 30) u64 64) u128 128),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R Z2970 u26 26),(R (R (R Z7781 u30 30) u64 64) u128 128),(R Z2970 u26 26),(R Z2970 u26 26)⟩⟩,⟨⟨Z618,(R (R Z4398 u23 23) u87 87),Z618,Z618⟩,⟨(R Z1623 u87 87),Z5397,(R Z1623 u87 87),(R Z1623 u87 87)⟩,⟨(R Z2485 u128 128),Z6863,(R Z2485 u128 128),(R Z2485 u128 128)⟩,Z3189⟩,⟨⟨(R (R Z957 u23 23) u27 27),Z4960,(R (R Z957 u23 23) u27 27),(R (R Z957 u23 23) u27 27)⟩,⟨Z1882,(R (R Z5569 u23 23) u87 87),Z1882,Z1882⟩,⟨Z2648,(R (R Z7036 u64 64) u128 128),Z2648,Z2648⟩,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3503,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z971,(R (R (R Z4967 u23 23) u27 27) u87 87),Z971,Z971⟩,⟨Z1888,(R (R Z5574 u23 23) u87 87),Z1888,Z1888⟩,⟨Z2653,(R Z7062 u16 16),Z2653,Z2653⟩⟩,⟨⟨Z175,Z3761,Z175,Z175⟩,⟨Z1114,(R (R (R Z5106 u23 23) u78 78) u87 87),Z1114,Z1114⟩,⟨(R (R Z2098 u72 72) u102 102),Z5868,(R (R Z2098 u72 72) u102 102),(R (R Z2098 u72 72) u102 102)⟩,⟨Z2795,Z7405,Z2795,Z2795⟩⟩,⟨⟨(R (R u8 Z377 8) u16 16),Z4082,(R (R u8 Z377 8) u16 16),(R (R u8 Z377 8) u16 16)⟩,⟨(R (R u90 Z1355 90) u92 92),(R (R Z5226 u23 23) u87 87),(R (R u90 Z1355 90) u92 92),(R (R u90 Z1355 90) u92 92)⟩,⟨(R u107 Z2278 107),Z6638,(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨(R u90 Z2979 90),(R (R (R Z7793 u30 30) u64 64) u128 128),(R u90 Z2979 90),(R u90 Z2979 90)⟩⟩,⟨⟨(R u45 Z633 45),(R (R Z4405 u23 23) u87 87),(R u45 Z633 45),(R u45 Z633 45)⟩,⟨(R (R Z1650 u16 16) u64 64),Z5410,(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u49 Z2495 49),(R (R Z6877 u64 64) u128 128),(R u49 Z2495 49),(R u49 Z2495 49)⟩,(R Z3208 u128 128)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3560,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z998,(R Z5001 u27 27),Z998,Z998⟩,⟨(R u38 Z1964 38),(R Z5669 u27 27),(R u38 Z1964 38),(R u38 Z1964 38)⟩,⟨Z2673,(R Z7175 u16 16),Z2673,Z2673⟩⟩,⟨⟨(R u1 Z206 1),Z3817,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1143,(R Z5151 u78 78),Z1143,Z1143⟩,⟨Z2202,(R (R Z6166 u64 64) u128 128),Z2202,Z2202⟩,⟨Z2841,(R (R Z7473 u64 64) u128 128),Z2841,Z2841⟩⟩,⟨⟨(R Z483 u26 26),(R Z4172 u78 78),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1431,Z5274,Z1431,Z1431⟩,⟨(R u109 Z2320 109),(R Z6722 u30 30),(R u109 Z2320 109),(R u109 Z2320 109)⟩,(R u107 Z3031 107)⟩,⟨⟨(R Z749 u16 16),(R Z4512 u27 27),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u38 Z1742 38),(R Z5449 u27 27),(R u38 Z1742 38),(R u38 Z1742 38)⟩,⟨(R u113 Z2519 113),(R Z6920 u16 16),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3317⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3637,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1022,Z5049,Z1022,Z1022⟩,⟨Z2032,Z5757,Z2032,Z2032⟩,⟨(R u113 Z2718 113),(R Z7321 u16 16),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u38 (R u8 Z263 8) 38),Z3859,(R u38 (R u8 Z263 8) 38),(R u38 (R u8 Z263 8) 38)⟩,⟨Z1240,(R Z5179 u78 78),Z1240,Z1240⟩,⟨(R u107 Z2226 107),(R Z6366 u30 30),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z2873,(R Z7601 u30 30),Z2873,Z2873⟩⟩,⟨⟨(R u107 Z545 107),(R (R Z4258 u23 23) u87 87),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u93 Z1516 93),Z5311,(R u93 Z1516 93),(R u93 Z1516 93)⟩,⟨(R u45 Z2336 45),(R Z6773 u16 16),(R u45 Z2336 45),(R u45 Z2336 45)⟩,(R Z3077 u64 64)⟩,⟨⟨(R (R Z825 u72 72) u78 78),(R Z4911 u78 78),(R (R Z825 u72 72) u78 78),(R (R Z825 u72 72) u78 78)⟩,⟨(R u107 Z1818 107),Z5503,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2552 113),Z6959,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3397⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3684,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1067 u29 29),(R Z5079 u78 78),(R Z1067 u29 29),(R Z1067 u29 29)⟩,⟨(R u8 Z2059 8),Z5785,(R u8 Z2059 8),(R u8 Z2059 8)⟩,⟨Z2762,(R (R (R Z7353 u16 16) u30 30) u92 92),Z2762,Z2762⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),Z3881,(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,⟨(R u90 Z1284 90),Z5203,(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨(R u43 Z2246 43),(R Z6542 u92 92),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u113 Z2934 113),(R (R Z7684 u64 64) u128 128),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z591 u16 16),Z4368,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R (R (R Z1598 u23 23) u27 27) u29 29),(R Z5360 u27 27),(R (R (R Z1598 u23 23) u27 27) u29 29),(R (R (R Z1598 u23 23) u27 27) u29 29)⟩,⟨Z2435,Z6823,Z2435,Z2435⟩,(R u109 Z3143 109)⟩,⟨⟨Z906,Z4935,Z906,Z906⟩,⟨Z1864,(R (R Z5547 u23 23) u87 87),Z1864,Z1864⟩,⟨(R u113 Z2612 113),(R (R (R Z7008 u30 30) u64 64) u128 128),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3458⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3519,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z985 u87 87),(R (R Z4973 u23 23) u87 87),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨(R u45 (R u38 Z1899 38) 45),(R (R Z5578 u23 23) u87 87),(R u45 (R u38 Z1899 38) 45),(R u45 (R u38 Z1899 38) 45)⟩,⟨Z2661,(R (R Z7117 u64 64) u128 128),Z2661,Z2661⟩⟩,⟨⟨Z182,Z3765,Z182,Z182⟩,⟨Z1125,(R (R (R Z5111 u23 23) u78 78) u87 87),Z1125,Z1125⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6002,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2816,(R Z7414 u30 30),Z2816,Z2816⟩⟩,⟨⟨(R u1 Z414 1),Z4114,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R (R u90 Z1359 90) u92 92),(R (R Z5232 u23 23) u87 87),(R (R u90 Z1359 90) u92 92),(R (R u90 Z1359 90) u92 92)⟩,⟨(R u45 Z2301 45),(R (R Z6670 u64 64) u128 128),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u90 Z2987 90),(R (R Z7807 u64 64) u128 128),(R u90 Z2987 90),(R u90 Z2987 90)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4412 u23 23) u87 87),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1659,(R (R Z5421 u23 23) u87 87),Z1659,Z1659⟩,⟨(R u113 Z2506 113),(R Z6885 u16 16),(R u113 Z2506 113),(R u113 Z2506 113)⟩,(R Z3232 u64 64)⟩⟩,⟨⟨⟨Z35,Z3608,Z35,Z35⟩,⟨Z1002,Z5017,Z1002,Z1002⟩,⟨(R u38 Z1968 38),(R Z5674 u27 27),(R u38 Z1968 38),(R u38 Z1968 38)⟩,⟨Z2677,(R (R (R Z7187 u16 16) u64 64) u128 128),Z2677,Z2677⟩⟩,⟨⟨(R u65 Z227 65),Z3826,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1201,(R Z5156 u78 78),Z1201,Z1201⟩,⟨Z2206,Z6202,Z2206,Z2206⟩,⟨Z2852,(R Z7502 u92 92),Z2852,Z2852⟩⟩,⟨⟨(R u90 Z495 90),Z4192,(R u90 Z495 90),(R u90 Z495 90)⟩,⟨(R (R Z1435 u26 26) u27 27),Z5280,(R (R Z1435 u26 26) u27 27),(R (R Z1435 u26 26) u27 27)⟩,⟨(R u109 Z2324 109),(R Z6732 u16 16),(R u109 Z2324 109),(R u109 Z2324 109)⟩,(R u107 Z3041 107)⟩,⟨⟨Z756,Z4578,Z756,Z756⟩,⟨Z1773,(R Z5453 u27 27),Z1773,Z1773⟩,⟨(R u49 Z2524 49),(R Z6924 u16 16),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3325⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3653,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1031,(R Z5058 u78 78),Z1031,Z1031⟩,⟨Z2043,Z5768,Z2043,Z2043⟩,⟨(R u113 Z2726 113),(R Z7327 u16 16),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R (R Z296 u72 72) u102 102),Z3863,(R (R Z296 u72 72) u102 102),(R (R Z296 u72 72) u102 102)⟩,⟨(R Z1249 u87 87),(R Z5183 u78 78),(R Z1249 u87 87),(R Z1249 u87 87)⟩,⟨(R u107 Z2232 107),(R (R Z6446 u64 64) u128 128),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z2882,(R Z7647 u92 92),Z2882,Z2882⟩⟩,⟨⟨(R u107 Z554 107),Z4275,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R u93 Z1547 93),(R (R Z5330 u23 23) u87 87),(R u93 Z1547 93),(R u93 Z1547 93)⟩,⟨(R u109 Z2356 109),Z6779,(R u109 Z2356 109),(R u109 Z2356 109)⟩,(R (R Z3101 u92 92) u128 128)⟩,⟨⟨(R (R Z829 u72 72) u78 78),(R Z4916 u78 78),(R (R Z829 u72 72) u78 78),(R (R Z829 u72 72) u78 78)⟩,⟨Z1833,(R (R (R Z5523 u23 23) u27 27) u87 87),Z1833,Z1833⟩,⟨(R u113 Z2556 113),(R Z6972 u92 92),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3418⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3708,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u93 Z1088 93),(R Z5086 u78 78),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R u38 Z2063 38),Z5796,(R u38 Z2063 38),(R u38 Z2063 38)⟩,⟨Z2773,(R (R (R (R Z7369 u16 16) u30 30) u64 64) u128 128),Z2773,Z2773⟩⟩,⟨⟨(R u8 Z354 8),Z3885,(R u8 Z354 8),(R u8 Z354 8)⟩,⟨(R u93 Z1293 93),Z5207,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u43 Z2250 43),(R (R (R Z6566 u64 64) u92 92) u128 128),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z2949,(R (R (R (R Z7740 u30 30) u64 64) u92 92) u128 128),Z2949,Z2949⟩⟩,⟨⟨Z609,(R (R (R Z4376 u23 23) u27 27) u87 87),Z609,Z609⟩,⟨Z1604,Z5376,Z1604,Z1604⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R (R Z6847 u64 64) u92 92) u128 128),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨Z921,Z4942,Z921,Z921⟩,⟨Z1870,(R (R Z5553 u23 23) u87 87),Z1870,Z1870⟩,⟨(R u113 Z2617 113),(R (R Z7021 u64 64) u128 128),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3464⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3531,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z990,(R (R Z4977 u23 23) u87 87),Z990,Z990⟩,⟨(R u109 Z1931 109),(R (R Z5582 u23 23) u87 87),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2665,(R (R (R Z7144 u30 30) u64 64) u128 128),Z2665,Z2665⟩⟩,⟨⟨(R Z189 u72 72),Z3773,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1130,(R (R Z5128 u27 27) u78 78),Z1130,Z1130⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z6066 u30 30),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2827,Z7429,Z2827,Z2827⟩⟩,⟨⟨Z459,(R Z4128 u78 78),Z459,Z459⟩,⟨Z1404,(R Z5252 u27 27),Z1404,Z1404⟩,⟨(R u45 Z2310 45),Z6694,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u90 Z2991 90),(R (R Z7826 u64 64) u128 128),(R u90 Z2991 90),(R u90 Z2991 90)⟩⟩,⟨⟨(R (R Z694 u16 16) u30 30),(R (R Z4416 u23 23) u87 87),(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨(R (R Z1676 u92 92) u128 128),(R (R Z5426 u23 23) u87 87),(R (R Z1676 u92 92) u128 128),(R (R Z1676 u92 92) u128 128)⟩,⟨(R u113 Z2510 113),Z6895,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3237⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3615,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1006,Z5023,Z1006,Z1006⟩,⟨Z2018,(R Z5699 u27 27),Z2018,Z2018⟩,⟨(R u49 Z2682 49),(R Z7294 u16 16),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3830,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1216,(R Z5162 u78 78),Z1216,Z1216⟩,⟨(R u43 Z2216 43),(R (R Z6258 u16 16) u30 30),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R Z2862 u64 64),(R (R Z7511 u64 64) u128 128),(R Z2862 u64 64),(R Z2862 u64 64)⟩⟩,⟨⟨(R u90 Z505 90),(R (R Z4200 u23 23) u87 87),(R u90 Z505 90),(R u90 Z505 90)⟩,⟨(R u93 Z1497 93),Z5299,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2328 109),(R (R Z6747 u64 64) u128 128),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3047⟩,⟨⟨Z773,Z4676,Z773,Z773⟩,⟨(R Z1780 u102 102),Z5491,(R Z1780 u102 102),(R Z1780 u102 102)⟩,⟨(R u49 Z2528 49),(R Z6930 u16 16),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3337⟩⟩,⟨⟨⟨Z87,Z3671,Z87,Z87⟩,⟨Z1038,(R Z5064 u78 78),Z1038,Z1038⟩,⟨Z2048,Z5773,Z2048,Z2048⟩,⟨(R u38 Z2737 38),(R Z7332 u16 16),(R u38 Z2737 38),(R u38 Z2737 38)⟩⟩,⟨⟨Z300,Z3873,Z300,Z300⟩,⟨(R Z1253 u72 72),(R Z5188 u78 78),(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨(R u107 Z2238 107),(R (R Z6490 u64 64) u128 128),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z2889,(R Z7656 u30 30),Z2889,Z2889⟩⟩,⟨⟨Z565,(R (R Z4314 u23 23) u87 87),Z565,Z565⟩,⟨(R u93 Z1554 93),(R (R Z5335 u23 23) u87 87),(R u93 Z1554 93),(R u93 Z1554 93)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R (R Z6792 u64 64) u128 128),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3105⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4920 u78 78),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1850,(R (R (R Z5528 u23 23) u27 27) u87 87),Z1850,Z1850⟩,⟨Z2575,Z6978,Z2575,Z2575⟩,Z3436⟩⟩,⟨⟨⟨Z141,Z3715,Z141,Z141⟩,⟨Z1098,(R Z5093 u78 78),Z1098,Z1098⟩,⟨(R u8 Z2067 8),Z5806,(R u8 Z2067 8),(R u8 Z2067 8)⟩,⟨Z2782,(R (R (R Z7382 u16 16) u64 64) u128 128),Z2782,Z2782⟩⟩,⟨⟨(R u8 Z360 8),Z4055,(R u8 Z360 8),(R u8 Z360 8)⟩,⟨(R u90 Z1340 90),Z5216,(R u90 Z1340 90),(R u90 Z1340 90)⟩,⟨(R u107 Z2270 107),(R Z6586 u30 30),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z2960,(R (R (R Z7775 u30 30) u64 64) u128 128),Z2960,Z2960⟩⟩,⟨⟨(R Z615 u92 92),(R (R Z4394 u23 23) u87 87),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨(R u93 Z1611 93),Z5380,(R u93 Z1611 93),(R u93 Z1611 93)⟩,⟨(R Z2482 u128 128),(R (R (R Z6855 u30 30) u64 64) u128 128),(R Z2482 u128 128),(R Z2482 u128 128)⟩,(R (R Z3181 u30 30) u64 64)⟩,⟨⟨(R u90 Z926 90),(R (R Z4952 u23 23) u87 87),(R u90 Z926 90),(R u90 Z926 90)⟩,⟨Z1876,(R (R Z5558 u23 23) u87 87),Z1876,Z1876⟩,⟨Z2645,(R (R Z7030 u64 64) u128 128),Z2645,Z2645⟩,Z3489⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3553,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z994,(R Z4996 u27 27),Z994,Z994⟩,⟨(R u38 Z1955 38),(R (R Z5586 u23 23) u87 87),(R u38 Z1955 38),(R u38 Z1955 38)⟩,⟨Z2669,(R (R Z7162 u64 64) u128 128),Z2669,Z2669⟩⟩,⟨⟨(R Z193 u72 72),Z3795,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨Z1135,(R (R Z5136 u27 27) u78 78),Z1135,Z1135⟩,⟨Z2176,(R Z6134 u30 30),Z2176,Z2176⟩,⟨(R Z2837 u87 87),(R (R (R Z7452 u64 64) u92 92) u128 128),(R Z2837 u87 87),(R Z2837 u87 87)⟩⟩,⟨⟨Z477,(R (R Z4144 u27 27) u78 78),Z477,Z477⟩,⟨(R Z1410 u92 92),Z5268,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u109 Z2315 109),Z6713,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u43 Z3005 43),(R (R Z7839 u64 64) u128 128),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨Z724,(R Z4496 u27 27),Z724,Z724⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z5430 u23 23) u87 87),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2515 113),(R Z6901 u16 16),(R u113 Z2515 113),(R u113 Z2515 113)⟩,(R Z3260 u128 128)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3619,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1016,Z5041,Z1016,Z1016⟩,⟨Z2025,(R Z5707 u27 27),Z2025,Z2025⟩,⟨(R u113 Z2708 113),(R Z7307 u16 16),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u38 (R u8 Z251 8) 38),Z3847,(R u38 (R u8 Z251 8) 38),(R u38 (R u8 Z251 8) 38)⟩,⟨(R u8 Z1220 8),(R Z5175 u78 78),(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨(R u43 Z2222 43),(R Z6314 u30 30),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2867,(R (R Z7551 u64 64) u128 128),Z2867,Z2867⟩⟩,⟨⟨(R u43 Z521 43),Z4230,(R u43 Z521 43),(R u43 Z521 43)⟩,⟨(R u93 Z1509 93),Z5304,(R u93 Z1509 93),(R u93 Z1509 93)⟩,⟨(R u45 Z2332 45),(R Z6766 u16 16),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3072⟩,⟨⟨Z810,(R Z4905 u78 78),Z810,Z810⟩,⟨(R u43 Z1789 43),Z5498,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2532 49),(R Z6937 u30 30),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3392⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3677,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1042,(R Z5071 u78 78),Z1042,Z1042⟩,⟨(R u38 (R u8 Z2053 8) 38),Z5778,(R u38 (R u8 Z2053 8) 38),(R u38 (R u8 Z2053 8) 38)⟩,⟨Z2749,(R Z7339 u16 16),Z2749,Z2749⟩⟩,⟨⟨Z341,Z3877,Z341,Z341⟩,⟨(R (R Z1278 u26 26) u27 27),(R Z5192 u78 78),(R (R Z1278 u26 26) u27 27),(R (R Z1278 u26 26) u27 27)⟩,⟨Z2242,Z6506,Z2242,Z2242⟩,⟨(R u49 Z2902 49),(R (R Z7672 u64 64) u128 128),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R Z587 u16 16),(R Z4323 u27 27),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u90 Z1563 90),(R (R Z5339 u23 23) u87 87),(R u90 Z1563 90),(R u90 Z1563 90)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R (R Z6805 u64 64) u128 128),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,(R u109 Z3134 109)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4927,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1859,(R (R Z5542 u23 23) u87 87),Z1859,Z1859⟩,⟨(R u113 Z2602 113),(R (R (R Z7000 u64 64) u92 92) u128 128),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3452⟩⟩,⟨⟨⟨(R u8 Z159 8),Z3756,(R u8 Z159 8),(R u8 Z159 8)⟩,⟨Z1105,(R Z5099 u78 78),Z1105,Z1105⟩,⟨Z2081,Z5846,Z2081,Z2081⟩,⟨(R Z2786 u102 102),(R (R (R Z7394 u16 16) u64 64) u128 128),(R Z2786 u102 102),(R Z2786 u102 102)⟩⟩,⟨⟨(R u8 Z369 8),(R (R Z4066 u23 23) u87 87),(R u8 Z369 8),(R u8 Z369 8)⟩,⟨(R u90 Z1351 90),Z5220,(R u90 Z1351 90),(R u90 Z1351 90)⟩,⟨(R u107 Z2274 107),(R (R (R Z6600 u30 30) u64 64) u128 128),(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨(R Z2971 u26 26),(R Z7782 u30 30),(R Z2971 u26 26),(R Z2971 u26 26)⟩⟩,⟨⟨(R u45 Z622 45),(R (R Z4399 u23 23) u87 87),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1625,Z5401,Z1625,Z1625⟩,⟨(R Z2486 u128 128),Z6864,(R Z2486 u128 128),(R Z2486 u128 128)⟩,Z3202⟩,⟨⟨(R (R Z958 u23 23) u27 27),Z4961,(R (R Z958 u23 23) u27 27),(R (R Z958 u23 23) u27 27)⟩,⟨Z1884,(R (R Z5570 u23 23) u87 87),Z1884,Z1884⟩,⟨Z2649,(R Z7053 u16 16),Z2649,Z2649⟩,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3505,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z982,(R (R Z4969 u23 23) u87 87),Z982,Z982⟩,⟨Z1889,(R (R Z5575 u23 23) u87 87),Z1889,Z1889⟩,⟨Z2654,(R Z7109 u30 30),Z2654,Z2654⟩⟩,⟨⟨Z176,Z3762,Z176,Z176⟩,⟨(R Z1116 u30 30),(R (R (R Z5108 u23 23) u78 78) u87 87),(R Z1116 u30 30),(R Z1116 u30 30)⟩,⟨(R (R Z2099 u72 72) u102 102),Z5962,(R (R Z2099 u72 72) u102 102),(R (R Z2099 u72 72) u102 102)⟩,⟨(R Z2809 u23 23),Z7406,(R Z2809 u23 23),(R Z2809 u23 23)⟩⟩,⟨⟨(R (R u8 Z378 8) u16 16),Z4084,(R (R u8 Z378 8) u16 16),(R (R u8 Z378 8) u16 16)⟩,⟨(R (R u90 Z1356 90) u92 92),(R (R Z5229 u23 23) u87 87),(R (R u90 Z1356 90) u92 92),(R (R u90 Z1356 90) u92 92)⟩,⟨Z2294,Z6642,Z2294,Z2294⟩,⟨(R u90 Z2982 90),(R (R (R Z7795 u30 30) u64 64) u128 128),(R u90 Z2982 90),(R u90 Z2982 90)⟩⟩,⟨⟨(R u109 Z657 109),(R (R Z4406 u23 23) u87 87),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R (R (R Z1651 u16 16) u30 30) u64 64),Z5411,(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z1651 u16 16) u30 30) u64 64)⟩,⟨(R u49 Z2496 49),(R (R Z6880 u64 64) u128 128),(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3209⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3581,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z999,Z5012,Z999,Z999⟩,⟨(R u38 Z1965 38),(R Z5670 u27 27),(R u38 Z1965 38),(R u38 Z1965 38)⟩,⟨Z2674,(R Z7176 u16 16),Z2674,Z2674⟩⟩,⟨⟨(R u65 Z221 65),Z3818,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1145,(R Z5153 u78 78),Z1145,Z1145⟩,⟨Z2203,Z6174,Z2203,Z2203⟩,⟨Z2843,Z7474,Z2843,Z2843⟩⟩,⟨⟨(R Z484 u26 26),(R Z4178 u78 78),(R Z484 u26 26),(R Z484 u26 26)⟩,⟨Z1432,Z5275,Z1432,Z1432⟩,⟨(R u109 Z2321 109),Z6723,(R u109 Z2321 109),(R u109 Z2321 109)⟩,(R u107 Z3033 107)⟩,⟨⟨Z752,Z4554,Z752,Z752⟩,⟨Z1745,(R Z5450 u27 27),Z1745,Z1745⟩,⟨(R u113 Z2521 113),(R Z6921 u16 16),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3318⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3639,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1025,Z5050,Z1025,Z1025⟩,⟨Z2035,Z5758,Z2035,Z2035⟩,⟨(R u113 Z2719 113),(R (R Z7322 u16 16) u92 92),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u38 Z267 38),Z3860,(R u38 Z267 38),(R u38 Z267 38)⟩,⟨Z1242,(R Z5180 u78 78),Z1242,Z1242⟩,⟨(R u107 Z2228 107),Z6370,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z2876,(R (R (R Z7604 u30 30) u64 64) u128 128),Z2876,Z2876⟩⟩,⟨⟨(R u107 Z547 107),(R (R Z4260 u23 23) u87 87),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u93 Z1517 93),Z5312,(R u93 Z1517 93),(R u93 Z1517 93)⟩,⟨(R u45 (R u38 Z2337 38) 45),(R Z6774 u16 16),(R u45 (R u38 Z2337 38) 45),(R u45 (R u38 Z2337 38) 45)⟩,(R Z3078 u64 64)⟩,⟨⟨(R Z826 u78 78),(R Z4912 u78 78),(R Z826 u78 78),(R Z826 u78 78)⟩,⟨(R u107 Z1819 107),Z5504,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2553 113),(R Z6962 u30 30),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3399⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3686,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R (R Z1068 u23 23) u29 29),(R Z5082 u78 78),(R (R Z1068 u23 23) u29 29),(R (R Z1068 u23 23) u29 29)⟩,⟨(R u38 Z2060 38),Z5786,(R u38 Z2060 38),(R u38 Z2060 38)⟩,⟨Z2764,(R (R (R (R Z7361 u16 16) u64 64) u92 92) u128 128),Z2764,Z2764⟩⟩,⟨⟨(R (R Z350 u72 72) u87 87),Z3882,(R (R Z350 u72 72) u87 87),(R (R Z350 u72 72) u87 87)⟩,⟨(R u93 (R u90 Z1286 90) 93),Z5204,(R u93 (R u90 Z1286 90) 93),(R u93 (R u90 Z1286 90) 93)⟩,⟨(R u43 Z2247 43),(R Z6550 u92 92),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z2942,(R (R Z7686 u64 64) u128 128),Z2942,Z2942⟩⟩,⟨⟨Z592,(R (R (R Z4373 u23 23) u27 27) u87 87),Z592,Z592⟩,⟨(R u93 Z1599 93),(R Z5361 u27 27),(R u93 Z1599 93),(R u93 Z1599 93)⟩,⟨(R Z2456 u64 64),Z6824,(R Z2456 u64 64),(R Z2456 u64 64)⟩,(R u109 Z3145 109)⟩,⟨⟨(R Z907 u26 26),Z4936,(R Z907 u26 26),(R Z907 u26 26)⟩,⟨Z1866,(R (R Z5548 u23 23) u87 87),Z1866,Z1866⟩,⟨(R u113 Z2613 113),Z7010,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3460⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3521,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z986,(R (R Z4974 u23 23) u87 87),Z986,Z986⟩,⟨(R u45 Z1904 45),(R (R Z5579 u23 23) u87 87),(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨Z2662,(R (R (R Z7136 u64 64) u92 92) u128 128),Z2662,Z2662⟩⟩,⟨⟨Z183,Z3767,Z183,Z183⟩,⟨Z1126,(R (R (R Z5112 u23 23) u78 78) u87 87),Z1126,Z1126⟩,⟨(R u45 (R u43 Z2114 43) 45),Z6010,(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨Z2818,Z7419,Z2818,Z2818⟩⟩,⟨⟨(R u65 Z437 65),Z4116,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1397,(R (R Z5233 u23 23) u87 87),Z1397,Z1397⟩,⟨(R u45 Z2306 45),Z6674,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u90 Z2988 90),(R (R Z7811 u64 64) u128 128),(R u90 Z2988 90),(R u90 Z2988 90)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4413 u23 23) u87 87),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R Z1672 u92 92),(R (R Z5422 u23 23) u87 87),(R Z1672 u92 92),(R Z1672 u92 92)⟩,⟨(R u113 Z2507 113),Z6889,(R u113 Z2507 113),(R u113 Z2507 113)⟩,(R Z3234 u64 64)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3609,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1003,Z5018,Z1003,Z1003⟩,⟨(R u38 Z1969 38),(R Z5675 u27 27),(R u38 Z1969 38),(R u38 Z1969 38)⟩,⟨Z2678,(R (R Z7237 u64 64) u128 128),Z2678,Z2678⟩⟩,⟨⟨(R u65 Z231 65),Z3827,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1212,(R Z5158 u78 78),Z1212,Z1212⟩,⟨(R u43 Z2212 43),Z6214,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2853,(R Z7503 u30 30),Z2853,Z2853⟩⟩,⟨⟨(R u90 Z499 90),Z4194,(R u90 Z499 90),(R u90 Z499 90)⟩,⟨(R (R Z1437 u26 26) u27 27),Z5282,(R (R Z1437 u26 26) u27 27),(R (R Z1437 u26 26) u27 27)⟩,⟨(R u109 Z2325 109),Z6736,(R u109 Z2325 109),(R u109 Z2325 109)⟩,(R u107 Z3042 107)⟩,⟨⟨Z758,Z4580,Z758,Z758⟩,⟨Z1777,Z5476,Z1777,Z1777⟩,⟨(R u49 Z2525 49),(R Z6926 u16 16),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3326⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3654,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1034,(R (R (R Z5059 u23 23) u78 78) u87 87),Z1034,Z1034⟩,⟨Z2044,Z5770,Z2044,Z2044⟩,⟨Z2731,(R Z7328 u16 16),Z2731,Z2731⟩⟩,⟨⟨(R (R (R Z297 u72 72) u78 78) u102 102),Z3864,(R (R (R Z297 u72 72) u78 78) u102 102),(R (R (R Z297 u72 72) u78 78) u102 102)⟩,⟨(R (R Z1250 u72 72) u87 87),(R Z5184 u78 78),(R (R Z1250 u72 72) u87 87),(R (R Z1250 u72 72) u87 87)⟩,⟨(R u107 Z2233 107),(R Z6454 u92 92),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z2885,(R (R (R Z7651 u64 64) u92 92) u128 128),Z2885,Z2885⟩⟩,⟨⟨(R u107 Z556 107),Z4292,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u93 Z1549 93),(R (R Z5331 u23 23) u87 87),(R u93 Z1549 93),(R u93 Z1549 93)⟩,⟨(R u109 Z2358 109),Z6781,(R u109 Z2358 109),(R u109 Z2358 109)⟩,(R Z3102 u92 92)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4917 u78 78),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1837,(R (R (R Z5525 u23 23) u27 27) u87 87),Z1837,Z1837⟩,⟨(R u113 Z2557 113),(R Z6973 u30 30),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3432⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3710,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1091 u87 87),(R Z5087 u78 78),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨(R u38 (R u8 Z2064 8) 38),Z5798,(R u38 (R u8 Z2064 8) 38),(R u38 (R u8 Z2064 8) 38)⟩,⟨Z2775,(R Z7370 u16 16),Z2775,Z2775⟩⟩,⟨⟨(R u8 Z356 8),Z3886,(R u8 Z356 8),(R u8 Z356 8)⟩,⟨(R u93 Z1299 93),(R (R Z5208 u23 23) u87 87),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u43 Z2251 43),(R Z6574 u30 30),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z2952,(R (R (R Z7758 u64 64) u92 92) u128 128),Z2952,Z2952⟩⟩,⟨⟨(R Z612 u92 92),(R (R Z4382 u23 23) u87 87),(R Z612 u92 92),(R Z612 u92 92)⟩,⟨Z1605,Z5377,Z1605,Z1605⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z6849 u30 30),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3158⟩,⟨⟨Z922,Z4946,Z922,Z922⟩,⟨Z1873,(R (R Z5555 u23 23) u87 87),Z1873,Z1873⟩,⟨Z2626,Z7023,Z2626,Z2626⟩,Z3465⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3545,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z991,(R (R Z4978 u23 23) u87 87),Z991,Z991⟩,⟨(R Z1939 u102 102),(R (R Z5583 u23 23) u87 87),(R Z1939 u102 102),(R Z1939 u102 102)⟩,⟨Z2666,Z7146,Z2666,Z2666⟩⟩,⟨⟨(R Z190 u72 72),Z3774,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1131,(R (R Z5129 u27 27) u78 78),Z1131,Z1131⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R Z6098 u64 64) u128 128),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2830,Z7430,Z2830,Z2830⟩⟩,⟨⟨Z466,(R (R (R Z4134 u23 23) u78 78) u87 87),Z466,Z466⟩,⟨(R Z1407 u92 92),(R Z5253 u27 27),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u45 Z2311 45),(R (R Z6698 u64 64) u128 128),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R u90 Z2992 90),(R (R Z7829 u64 64) u128 128),(R u90 Z2992 90),(R u90 Z2992 90)⟩⟩,⟨⟨(R (R Z695 u16 16) u30 30),(R (R Z4418 u23 23) u87 87),(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨(R (R Z1677 u92 92) u128 128),(R (R Z5427 u23 23) u87 87),(R (R Z1677 u92 92) u128 128),(R (R Z1677 u92 92) u128 128)⟩,⟨(R u113 Z2511 113),Z6897,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3250⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3616,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1007,Z5027,Z1007,Z1007⟩,⟨Z2020,(R Z5700 u27 27),Z2020,Z2020⟩,⟨(R u49 Z2688 49),(R Z7295 u16 16),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z244,Z3831,Z244,Z244⟩,⟨(R u8 Z1217 8),(R Z5163 u78 78),(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨(R u43 Z2217 43),(R (R (R Z6290 u16 16) u64 64) u128 128),(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨(R Z2864 u64 64),(R Z7526 u92 92),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R Z507 u78 78),(R Z4206 u27 27),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u93 Z1503 93),Z5300,(R u93 Z1503 93),(R u93 Z1503 93)⟩,⟨Z2329,(R Z6748 u16 16),Z2329,Z2329⟩,Z3052⟩,⟨⟨Z774,Z4704,Z774,Z774⟩,⟨Z1781,Z5493,Z1781,Z1781⟩,⟨(R u49 Z2529 49),(R (R (R Z6931 u16 16) u64 64) u128 128),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3339⟩⟩,⟨⟨⟨Z88,Z3672,Z88,Z88⟩,⟨(R Z1039 u92 92),(R Z5066 u78 78),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z2049,Z5775,Z2049,Z2049⟩,⟨Z2743,(R (R Z7333 u16 16) u92 92),Z2743,Z2743⟩⟩,⟨⟨(R u8 Z302 8),Z3874,(R u8 Z302 8),(R u8 Z302 8)⟩,⟨Z1254,(R Z5189 u78 78),Z1254,Z1254⟩,⟨(R u107 Z2239 107),(R (R Z6492 u64 64) u128 128),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R Z2890 u128 128),(R (R (R Z7659 u30 30) u64 64) u128 128),(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩,⟨⟨Z573,(R (R Z4316 u23 23) u87 87),Z573,Z573⟩,⟨(R u90 Z1556 90),(R (R Z5336 u23 23) u87 87),(R u90 Z1556 90),(R u90 Z1556 90)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6794,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,(R u45 Z3108 45)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4922,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1853,(R (R (R Z5529 u23 23) u27 27) u87 87),Z1853,Z1853⟩,⟨(R u49 Z2576 49),(R (R Z6981 u64 64) u128 128),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3437⟩⟩,⟨⟨⟨(R u8 Z146 8),Z3716,(R u8 Z146 8),(R u8 Z146 8)⟩,⟨Z1099,(R Z5096 u78 78),Z1099,Z1099⟩,⟨(R u8 Z2068 8),Z5807,(R u8 Z2068 8),(R u8 Z2068 8)⟩,⟨(R Z2783 u102 102),(R Z7384 u16 16),(R Z2783 u102 102),(R Z2783 u102 102)⟩⟩,⟨⟨(R u8 Z363 8),Z4060,(R u8 Z363 8),(R u8 Z363 8)⟩,⟨(R u90 Z1342 90),Z5217,(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨(R u107 Z2271 107),(R (R (R Z6597 u30 30) u64 64) u128 128),(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z2963,(R Z7776 u30 30),Z2963,Z2963⟩⟩,⟨⟨(R Z616 u92 92),(R (R Z4396 u23 23) u87 87),(R Z616 u92 92),(R Z616 u92 92)⟩,⟨(R u93 Z1614 93),Z5384,(R u93 Z1614 93),(R u93 Z1614 93)⟩,⟨Z2483,Z6857,Z2483,Z2483⟩,(R (R Z3182 u30 30) u64 64)⟩,⟨⟨(R u90 Z927 90),(R Z4954 u27 27),(R u90 Z927 90),(R u90 Z927 90)⟩,⟨Z1879,(R (R Z5566 u23 23) u87 87),Z1879,Z1879⟩,⟨Z2646,(R (R Z7033 u64 64) u128 128),Z2646,Z2646⟩,Z3491⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3555,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z995,(R Z4997 u27 27),Z995,Z995⟩,⟨(R u38 Z1956 38),(R Z5663 u27 27),(R u38 Z1956 38),(R u38 Z1956 38)⟩,⟨Z2670,(R (R Z7171 u64 64) u128 128),Z2670,Z2670⟩⟩,⟨⟨Z194,Z3799,Z194,Z194⟩,⟨Z1137,(R (R Z5137 u27 27) u78 78),Z1137,Z1137⟩,⟨Z2177,Z6138,Z2177,Z2177⟩,⟨(R Z2838 u87 87),(R Z7456 u30 30),(R Z2838 u87 87),(R Z2838 u87 87)⟩⟩,⟨⟨(R Z480 u26 26),(R Z4150 u78 78),(R Z480 u26 26),(R Z480 u26 26)⟩,⟨(R Z1411 u92 92),Z5270,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u109 Z2316 109),(R Z6715 u16 16),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u43 Z3011 43),(R (R Z7842 u64 64) u128 128),(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨(R Z746 u16 16),(R Z4500 u27 27),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5445 u27 27),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2516 113),(R (R Z6916 u64 64) u128 128),(R u113 Z2516 113),(R u113 Z2516 113)⟩,(R Z3261 u128 128)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3620,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1018,Z5043,Z1018,Z1018⟩,⟨Z2026,Z5754,Z2026,Z2026⟩,⟨(R u113 Z2712 113),(R Z7308 u16 16),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u8 Z258 8),Z3848,(R u8 Z258 8),(R u8 Z258 8)⟩,⟨(R u8 Z1221 8),(R Z5176 u78 78),(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨(R u43 Z2223 43),Z6330,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z2869,Z7552,Z2869,Z2869⟩⟩,⟨⟨(R u43 Z525 43),Z4232,(R u43 Z525 43),(R u43 Z525 43)⟩,⟨(R u93 Z1513 93),Z5305,(R u93 Z1513 93),(R u93 Z1513 93)⟩,⟨(R u45 Z2333 45),(R Z6767 u16 16),(R u45 Z2333 45),(R u45 Z2333 45)⟩,(R Z3073 u64 64)⟩,⟨⟨Z813,(R Z4906 u78 78),Z813,Z813⟩,⟨(R u43 Z1792 43),Z5499,(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u113 Z2549 113),Z6940,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3393⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3680,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R (R Z1063 u23 23) u29 29),(R Z5072 u78 78),(R (R Z1063 u23 23) u29 29),(R (R Z1063 u23 23) u29 29)⟩,⟨Z2054,Z5779,Z2054,Z2054⟩,⟨(R u38 Z2750 38),(R Z7341 u16 16),(R u38 Z2750 38),(R u38 Z2750 38)⟩⟩,⟨⟨Z344,Z3878,Z344,Z344⟩,⟨(R (R Z1279 u26 26) u29 29),(R (R Z5194 u23 23) u87 87),(R (R Z1279 u26 26) u29 29),(R (R Z1279 u26 26) u29 29)⟩,⟨(R u43 Z2243 43),Z6518,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z2916,Z7673,Z2916,Z2916⟩⟩,⟨⟨(R Z588 u16 16),(R Z4324 u27 27),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1572,(R Z5353 u27 27),Z1572,Z1572⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z6819 u92 92),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,(R u109 Z3137 109)⟩,⟨⟨Z883,Z4928,Z883,Z883⟩,⟨Z1861,(R (R Z5544 u23 23) u87 87),Z1861,Z1861⟩,⟨(R u113 Z2603 113),(R Z7003 u30 30),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3454⟩⟩,⟨⟨⟨(R u8 Z160 8),Z3758,(R u8 Z160 8),(R u8 Z160 8)⟩,⟨Z1107,(R Z5101 u78 78),Z1107,Z1107⟩,⟨Z2083,Z5851,Z2083,Z2083⟩,⟨Z2787,(R (R (R Z7397 u16 16) u64 64) u128 128),Z2787,Z2787⟩⟩,⟨⟨(R u8 Z372 8),(R (R Z4067 u23 23) u87 87),(R u8 Z372 8),(R u8 Z372 8)⟩,⟨(R u90 Z1352 90),Z5221,(R u90 Z1352 90),(R u90 Z1352 90)⟩,⟨(R u107 Z2275 107),Z6622,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R Z2972 u26 26),(R (R (R Z7786 u30 30) u64 64) u128 128),(R Z2972 u26 26),(R Z2972 u26 26)⟩⟩,⟨⟨(R u45 Z625 45),(R (R Z4400 u23 23) u87 87),(R u45 Z625 45),(R u45 Z625 45)⟩,⟨Z1630,Z5405,Z1630,Z1630⟩,⟨(R u49 Z2490 49),(R (R Z6868 u64 64) u128 128),(R u49 Z2490 49),(R u49 Z2490 49)⟩,(R Z3205 u128 128)⟩,⟨⟨(R Z959 u23 23),Z4963,(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1885,(R (R Z5571 u23 23) u87 87),Z1885,Z1885⟩,⟨Z2650,(R Z7055 u16 16),Z2650,Z2650⟩,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3506,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z983 u87 87),(R (R Z4970 u23 23) u87 87),(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z1890,(R (R Z5576 u23 23) u87 87),Z1890,Z1890⟩,⟨Z2659,Z7112,Z2659,Z2659⟩⟩,⟨⟨Z177,Z3763,Z177,Z177⟩,⟨Z1122,(R (R (R Z5109 u23 23) u78 78) u87 87),Z1122,Z1122⟩,⟨(R Z2100 u72 72),(R Z5990 u92 92),(R Z2100 u72 72),(R Z2100 u72 72)⟩,⟨(R Z2810 u23 23),(R (R Z7410 u64 64) u128 128),(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨(R (R u8 Z379 8) u16 16),Z4086,(R (R u8 Z379 8) u16 16),(R (R u8 Z379 8) u16 16)⟩,⟨(R (R u90 Z1357 90) u92 92),(R (R Z5230 u23 23) u87 87),(R (R u90 Z1357 90) u92 92),(R (R u90 Z1357 90) u92 92)⟩,⟨(R u45 Z2299 45),Z6646,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z2984,(R (R (R Z7796 u30 30) u64 64) u128 128),Z2984,Z2984⟩⟩,⟨⟨(R u109 Z659 109),(R (R Z4407 u23 23) u87 87),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1653,Z5413,Z1653,Z1653⟩,⟨(R u49 Z2499 49),(R (R Z6882 u64 64) u128 128),(R u49 Z2499 49),(R u49 Z2499 49)⟩,(R Z3210 u128 128)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3582,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1000,Z5014,Z1000,Z1000⟩,⟨(R u38 Z1966 38),(R Z5671 u27 27),(R u38 Z1966 38),(R u38 Z1966 38)⟩,⟨Z2675,(R (R Z7178 u16 16) u92 92),Z2675,Z2675⟩⟩,⟨⟨(R u65 Z225 65),Z3823,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1146,(R Z5154 u78 78),Z1146,Z1146⟩,⟨Z2204,(R Z6194 u92 92),Z2204,Z2204⟩,⟨Z2844,(R (R Z7478 u64 64) u128 128),Z2844,Z2844⟩⟩,⟨⟨(R Z485 u26 26),(R Z4184 u78 78),(R Z485 u26 26),(R Z485 u26 26)⟩,⟨Z1433,Z5276,Z1433,Z1433⟩,⟨(R u109 Z2322 109),Z6725,(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R u107 Z3035 107)⟩,⟨⟨Z753,Z4566,Z753,Z753⟩,⟨Z1755,(R Z5451 u27 27),Z1755,Z1755⟩,⟨Z2522,(R (R Z6922 u16 16) u92 92),Z2522,Z2522⟩,Z3322⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3641,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1027,Z5056,Z1027,Z1027⟩,⟨Z2038,Z5759,Z2038,Z2038⟩,⟨(R u113 Z2720 113),(R (R Z7323 u16 16) u30 30),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R (R Z294 u72 72) u78 78),Z3861,(R (R Z294 u72 72) u78 78),(R (R Z294 u72 72) u78 78)⟩,⟨Z1245,(R Z5181 u78 78),Z1245,Z1245⟩,⟨(R u107 Z2229 107),Z6386,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z2878,(R (R Z7642 u64 64) u128 128),Z2878,Z2878⟩⟩,⟨⟨(R u107 Z548 107),(R Z4268 u27 27),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R u93 Z1518 93),(R (R Z5313 u23 23) u87 87),(R u93 Z1518 93),(R u93 Z1518 93)⟩,⟨(R u45 (R u38 Z2338 38) 45),(R Z6777 u16 16),(R u45 (R u38 Z2338 38) 45),(R u45 (R u38 Z2338 38) 45)⟩,(R Z3099 u128 128)⟩,⟨⟨(R (R Z827 u72 72) u78 78),(R Z4914 u78 78),(R (R Z827 u72 72) u78 78),(R (R Z827 u72 72) u78 78)⟩,⟨(R u107 Z1827 107),Z5507,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2554 113),Z6967,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3412⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3688,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u93 Z1076 93),(R Z5083 u78 78),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u38 Z2061 38),Z5787,(R u38 Z2061 38),(R u38 Z2061 38)⟩,⟨Z2769,(R (R Z7362 u16 16) u30 30),Z2769,Z2769⟩⟩,⟨⟨(R (R Z351 u72 72) u87 87),Z3883,(R (R Z351 u72 72) u87 87),(R (R Z351 u72 72) u87 87)⟩,⟨(R u93 (R u90 Z1287 90) 93),Z5205,(R u93 (R u90 Z1287 90) 93),(R u93 (R u90 Z1287 90) 93)⟩,⟨(R u43 Z2248 43),(R Z6554 u92 92),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z2946,(R (R Z7688 u30 30) u92 92),Z2946,Z2946⟩⟩,⟨⟨Z596,(R (R (R Z4374 u23 23) u27 27) u87 87),Z596,Z596⟩,⟨(R u93 Z1601 93),(R Z5362 u27 27),(R u93 Z1601 93),(R u93 Z1601 93)⟩,⟨(R Z2457 u16 16),(R (R Z6828 u64 64) u128 128),(R Z2457 u16 16),(R Z2457 u16 16)⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨(R Z908 u26 26),(R (R Z4938 u23 23) u87 87),(R Z908 u26 26),(R Z908 u26 26)⟩,⟨Z1867,(R (R Z5549 u23 23) u87 87),Z1867,Z1867⟩,⟨(R u113 Z2614 113),(R (R Z7015 u64 64) u128 128),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3462⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3522,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z988 u87 87),(R (R Z4975 u23 23) u87 87),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨(R u45 Z1905 45),(R (R Z5580 u23 23) u87 87),(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨Z2663,(R Z7138 u30 30),Z2663,Z2663⟩⟩,⟨⟨Z187,Z3769,Z187,Z187⟩,⟨Z1127,(R (R (R Z5113 u23 23) u78 78) u87 87),Z1127,Z1127⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6014,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2819,(R Z7424 u92 92),Z2819,Z2819⟩⟩,⟨⟨(R u65 Z440 65),Z4118,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1398,(R (R Z5234 u23 23) u87 87),Z1398,Z1398⟩,⟨(R u45 Z2308 45),(R (R Z6686 u64 64) u128 128),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z2989,(R (R Z7816 u64 64) u128 128),Z2989,Z2989⟩⟩,⟨⟨(R (R Z692 u16 16) u30 30),(R (R Z4414 u23 23) u87 87),(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨(R (R Z1673 u92 92) u128 128),(R (R Z5424 u23 23) u87 87),(R (R Z1673 u92 92) u128 128),(R (R Z1673 u92 92) u128 128)⟩,⟨(R u113 Z2508 113),(R Z6892 u30 30),(R u113 Z2508 113),(R u113 Z2508 113)⟩,(R Z3235 u64 64)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3613,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1004,Z5019,Z1004,Z1004⟩,⟨Z1996,(R Z5679 u27 27),Z1996,Z1996⟩,⟨Z2679,(R (R (R Z7264 u30 30) u64 64) u128 128),Z2679,Z2679⟩⟩,⟨⟨(R u65 Z232 65),Z3828,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u8 Z1213 8),(R Z5159 u78 78),(R u8 Z1213 8),(R u8 Z1213 8)⟩,⟨(R u43 Z2213 43),Z6218,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2856,Z7506,Z2856,Z2856⟩⟩,⟨⟨Z500,Z4196,Z500,Z500⟩,⟨(R u93 Z1494 93),Z5283,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2326 109),(R Z6739 u30 30),(R u109 Z2326 109),(R u109 Z2326 109)⟩,(R u107 Z3044 107)⟩,⟨⟨Z767,Z4585,Z767,Z767⟩,⟨(R Z1778 u102 102),Z5477,(R Z1778 u102 102),(R Z1778 u102 102)⟩,⟨(R u49 Z2526 49),(R Z6927 u16 16),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3327⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3656,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1036 u92 92),(R (R Z5061 u27 27) u78 78),(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨Z2046,Z5771,Z2046,Z2046⟩,⟨Z2734,(R Z7330 u16 16),Z2734,Z2734⟩⟩,⟨⟨(R (R Z298 u78 78) u102 102),Z3866,(R (R Z298 u78 78) u102 102),(R (R Z298 u78 78) u102 102)⟩,⟨(R (R Z1251 u72 72) u87 87),(R Z5185 u78 78),(R (R Z1251 u72 72) u87 87),(R (R Z1251 u72 72) u87 87)⟩,⟨(R u107 Z2234 107),(R Z6458 u30 30),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R Z2887 u128 128),(R Z7653 u30 30),(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨(R u107 Z557 107),Z4299,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R u93 (R u90 Z1550 90) 93),(R (R Z5333 u23 23) u87 87),(R u93 (R u90 Z1550 90) 93),(R u93 (R u90 Z1550 90) 93)⟩,⟨(R u109 Z2361 109),(R Z6783 u92 92),(R u109 Z2361 109),(R u109 Z2361 109)⟩,(R (R Z3103 u92 92) u128 128)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4918 u78 78),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1840,(R (R (R Z5526 u23 23) u27 27) u87 87),Z1840,Z1840⟩,⟨(R u113 Z2558 113),Z6974,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3433⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3712,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1095,(R (R (R Z5088 u23 23) u78 78) u87 87),Z1095,Z1095⟩,⟨(R u38 (R u8 Z2065 8) 38),Z5803,(R u38 (R u8 Z2065 8) 38),(R u38 (R u8 Z2065 8) 38)⟩,⟨Z2778,(R (R (R Z7376 u16 16) u64 64) u128 128),Z2778,Z2778⟩⟩,⟨⟨(R u8 Z357 8),(R Z4050 u78 78),(R u8 Z357 8),(R u8 Z357 8)⟩,⟨(R u90 Z1338 90),(R Z5210 u27 27),(R u90 Z1338 90),(R u90 Z1338 90)⟩,⟨(R u43 Z2252 43),(R Z6578 u30 30),(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨Z2957,(R (R (R Z7762 u64 64) u92 92) u128 128),Z2957,Z2957⟩⟩,⟨⟨Z613,(R (R Z4384 u23 23) u87 87),Z613,Z613⟩,⟨Z1608,Z5378,Z1608,Z1608⟩,⟨Z2476,(R Z6850 u30 30),Z2476,Z2476⟩,(R Z3179 u64 64)⟩,⟨⟨(R u90 Z923 90),Z4947,(R u90 Z923 90),(R u90 Z923 90)⟩,⟨Z1874,(R (R Z5556 u23 23) u87 87),Z1874,Z1874⟩,⟨Z2628,(R (R Z7026 u64 64) u128 128),Z2628,Z2628⟩,Z3467⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3546,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z992,(R Z4992 u27 27),Z992,Z992⟩,⟨(R u38 Z1949 38),(R (R Z5584 u23 23) u87 87),(R u38 Z1949 38),(R u38 Z1949 38)⟩,⟨Z2667,Z7149,Z2667,Z2667⟩⟩,⟨⟨Z191,Z3793,Z191,Z191⟩,⟨Z1133,(R (R Z5131 u27 27) u78 78),Z1133,Z1133⟩,⟨Z2155,Z6102,Z2155,Z2155⟩,⟨(R Z2835 u87 87),(R (R Z7433 u64 64) u128 128),(R Z2835 u87 87),(R Z2835 u87 87)⟩⟩,⟨⟨Z470,(R (R (R Z4136 u23 23) u78 78) u87 87),Z470,Z470⟩,⟨(R Z1408 u92 92),(R Z5256 u27 27),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u45 Z2312 45),(R (R Z6706 u64 64) u128 128),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z2993,(R (R Z7832 u64 64) u128 128),Z2993,Z2993⟩⟩,⟨⟨(R Z696 u30 30),(R (R Z4420 u23 23) u87 87),(R Z696 u30 30),(R Z696 u30 30)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z5428 u23 23) u87 87),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2512 113),Z6899,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3255⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3617,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1008,Z5028,Z1008,Z1008⟩,⟨Z2021,(R Z5701 u27 27),Z2021,Z2021⟩,⟨(R u49 Z2694 49),(R Z7299 u16 16),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z247,Z3835,Z247,Z247⟩,⟨(R u8 Z1218 8),(R Z5164 u78 78),(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨(R u43 Z2218 43),(R (R (R Z6292 u16 16) u64 64) u128 128),(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R Z2865 u64 64),(R (R (R Z7530 u64 64) u92 92) u128 128),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨Z512,Z4214,Z512,Z512⟩,⟨(R u93 Z1506 93),Z5301,(R u93 Z1506 93),(R u93 Z1506 93)⟩,⟨(R u45 Z2330 45),(R Z6764 u16 16),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3061⟩,⟨⟨Z776,Z4708,Z776,Z776⟩,⟨(R Z1782 u102 102),Z5494,(R Z1782 u102 102),(R Z1782 u102 102)⟩,⟨(R u49 Z2530 49),Z6933,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3351⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3674,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1040 u92 92),(R Z5067 u78 78),(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨(R u38 Z2050 38),Z5776,(R u38 Z2050 38),(R u38 Z2050 38)⟩,⟨Z2745,(R (R Z7334 u16 16) u30 30),Z2745,Z2745⟩⟩,⟨⟨(R u8 Z305 8),Z3875,(R u8 Z305 8),(R u8 Z305 8)⟩,⟨(R (R (R Z1275 u26 26) u27 27) u29 29),(R Z5190 u78 78),(R (R (R Z1275 u26 26) u27 27) u29 29),(R (R (R Z1275 u26 26) u27 27) u29 29)⟩,⟨(R u107 Z2240 107),(R Z6498 u30 30),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R Z2891 u128 128),Z7661,(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨Z579,(R Z4321 u27 27),Z579,Z579⟩,⟨(R u90 Z1558 90),(R (R Z5337 u23 23) u87 87),(R u90 Z1558 90),(R u90 Z1558 90)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z6796 u92 92),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,(R u45 Z3117 45)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4923 u23 23) u87 87),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1856,(R (R (R Z5530 u23 23) u27 27) u87 87),Z1856,Z1856⟩,⟨(R u49 Z2579 49),(R (R Z6991 u64 64) u128 128),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3439⟩⟩,⟨⟨⟨(R u8 Z152 8),Z3719,(R u8 Z152 8),(R u8 Z152 8)⟩,⟨Z1101,(R Z5097 u78 78),Z1101,Z1101⟩,⟨(R u8 Z2069 8),Z5842,(R u8 Z2069 8),(R u8 Z2069 8)⟩,⟨(R Z2784 u102 102),(R Z7385 u16 16),(R Z2784 u102 102),(R Z2784 u102 102)⟩⟩,⟨⟨(R u8 Z365 8),Z4062,(R u8 Z365 8),(R u8 Z365 8)⟩,⟨(R u90 Z1343 90),Z5218,(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨(R u107 Z2272 107),(R (R (R Z6598 u30 30) u64 64) u128 128),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R Z2968 u26 26),(R Z7777 u30 30),(R Z2968 u26 26),(R Z2968 u26 26)⟩⟩,⟨⟨(R Z617 u92 92),(R (R Z4397 u23 23) u87 87),(R Z617 u92 92),(R Z617 u92 92)⟩,⟨Z1617,Z5388,Z1617,Z1617⟩,⟨(R Z2484 u128 128),(R (R Z6862 u64 64) u128 128),(R Z2484 u128 128),(R Z2484 u128 128)⟩,(R (R Z3184 u30 30) u64 64)⟩,⟨⟨Z932,Z4957,Z932,Z932⟩,⟨Z1880,(R (R Z5567 u23 23) u87 87),Z1880,Z1880⟩,⟨Z2647,(R (R Z7035 u64 64) u128 128),Z2647,Z2647⟩,Z3493⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3557,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z996,(R Z4999 u27 27),Z996,Z996⟩,⟨(R u38 Z1959 38),(R Z5665 u27 27),(R u38 Z1959 38),(R u38 Z1959 38)⟩,⟨Z2671,(R Z7173 u16 16),Z2671,Z2671⟩⟩,⟨⟨(R u1 Z195 1),Z3800,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1140,(R Z5148 u78 78),Z1140,Z1140⟩,⟨Z2178,Z6154,Z2178,Z2178⟩,⟨(R Z2839 u87 87),(R Z7457 u30 30),(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨Z481,(R Z4166 u78 78),Z481,Z481⟩,⟨Z1412,Z5271,Z1412,Z1412⟩,⟨(R u109 Z2317 109),Z6719,(R u109 Z2317 109),(R u109 Z2317 109)⟩,(R u43 Z3016 43)⟩,⟨⟨(R Z747 u16 16),(R Z4504 u27 27),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5447 u27 27),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2517 113),(R Z6917 u16 16),(R u113 Z2517 113),(R u113 Z2517 113)⟩,(R Z3262 u128 128)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3632,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1019,Z5045,Z1019,Z1019⟩,⟨Z2028,Z5755,Z2028,Z2028⟩,⟨(R u113 Z2713 113),(R (R Z7310 u16 16) u92 92),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u8 Z261 8),Z3854,(R u8 Z261 8),(R u8 Z261 8)⟩,⟨(R Z1223 u23 23),(R Z5177 u78 78),(R Z1223 u23 23),(R Z1223 u23 23)⟩,⟨(R u43 Z2224 43),Z6334,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z2870,(R Z7569 u30 30),Z2870,Z2870⟩⟩,⟨⟨(R u43 Z530 43),Z4250,(R u43 Z530 43),(R u43 Z530 43)⟩,⟨(R u93 Z1514 93),Z5306,(R u93 Z1514 93),(R u93 Z1514 93)⟩,⟨(R u45 (R u38 Z2334 38) 45),(R (R Z6769 u16 16) u92 92),(R u45 (R u38 Z2334 38) 45),(R u45 (R u38 Z2334 38) 45)⟩,(R Z3074 u64 64)⟩,⟨⟨Z822,(R (R (R Z4907 u23 23) u78 78) u87 87),Z822,Z822⟩,⟨(R u43 Z1793 43),Z5500,(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨(R u113 Z2550 113),Z6942,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3394⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3682,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R (R Z1064 u23 23) u29 29),(R (R (R Z5074 u23 23) u78 78) u87 87),(R (R Z1064 u23 23) u29 29),(R (R Z1064 u23 23) u29 29)⟩,⟨(R u8 Z2056 8),Z5783,(R u8 Z2056 8),(R u8 Z2056 8)⟩,⟨(R u38 Z2754 38),(R (R (R Z7342 u16 16) u64 64) u128 128),(R u38 Z2754 38),(R u38 Z2754 38)⟩⟩,⟨⟨(R (R Z347 u72 72) u87 87),Z3879,(R (R Z347 u72 72) u87 87),(R (R Z347 u72 72) u87 87)⟩,⟨(R u93 (R u90 Z1281 90) 93),(R Z5196 u27 27),(R u93 (R u90 Z1281 90) 93),(R u93 (R u90 Z1281 90) 93)⟩,⟨(R u43 Z2244 43),(R (R Z6530 u64 64) u128 128),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u113 Z2921 113),(R (R Z7677 u64 64) u128 128),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z589,Z4350,Z589,Z589⟩,⟨Z1582,(R Z5354 u27 27),Z1582,Z1582⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z6820 u30 30),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,(R u109 Z3139 109)⟩,⟨⟨(R Z904 u26 26),Z4931,(R Z904 u26 26),(R Z904 u26 26)⟩,⟨Z1862,(R (R Z5545 u23 23) u87 87),Z1862,Z1862⟩,⟨(R u113 Z2604 113),(R Z7004 u30 30),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3455⟩⟩,⟨⟨⟨Z161,Z3759,Z161,Z161⟩,⟨Z1108,(R (R (R (R Z5103 u23 23) u27 27) u78 78) u87 87),Z1108,Z1108⟩,⟨Z2092,Z5862,Z2092,Z2092⟩,⟨Z2789,Z7399,Z2789,Z2789⟩⟩,⟨⟨(R (R u8 Z374 8) u16 16),(R (R Z4068 u23 23) u87 87),(R (R u8 Z374 8) u16 16),(R (R u8 Z374 8) u16 16)⟩,⟨(R u90 Z1353 90),(R (R (R Z5223 u23 23) u27 27) u87 87),(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨(R u107 Z2276 107),(R (R Z6626 u64 64) u128 128),(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z2973,(R Z7787 u30 30),Z2973,Z2973⟩⟩,⟨⟨(R u45 Z627 45),(R (R Z4402 u23 23) u87 87),(R u45 Z627 45),(R u45 Z627 45)⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),Z5406,(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,⟨(R u49 Z2491 49),Z6869,(R u49 Z2491 49),(R u49 Z2491 49)⟩,(R Z3206 u128 128)⟩,⟨⟨(R Z960 u27 27),Z4964,(R Z960 u27 27),(R Z960 u27 27)⟩,⟨Z1886,(R (R Z5572 u23 23) u87 87),Z1886,Z1886⟩,⟨Z2651,(R Z7056 u16 16),Z2651,Z2651⟩,Z3500⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33579 ok33579)
