import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1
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
private def s23465 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 9371720687753653223440) (lf 57349) (lf 57349)) (node (lf 59926672416805) (lf 7600959372857044434988) (lf 59926672416805) (lf 59926672416805)) (node (lf 2023635) (lf 8560172060188781084734) (lf 2023635) (lf 2023635)) (lf 3227941)) (node (node (lf 7379454317793297612932) (lf 94568201158700) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 1098977826827436180) (lf 1008922877649223764) (lf 1098977826827436180) (lf 1098977826827436180)) (lf 1585320401457315920) (lf 3424633)) (node (node (lf 114908697059469) (lf 1008900880973791260) (lf 114908697059469) (lf 114908697059469)) (node (lf 46734412161093) (lf 846770197829599244) (lf 46734412161093) (lf 46734412161093)) (lf 15906726059) (lf 12885450780)) (node (node (lf 1302559) (lf 927847086958428190) (lf 1302559) (lf 1302559)) (node (lf 131405532684431) (lf 114362363281476) (lf 131405532684431) (lf 131405532684431)) (lf 206715971502168) (lf 927851487487967304))) (node (node (node (lf 4630618117) (lf 927847086018904080) (lf 4630618117) (lf 4630618117)) (node (lf 11879669903) (lf 1144016572014116922) (lf 11879669903) (lf 11879669903)) (node (lf 15101272217) (lf 1153055660998295662) (lf 15101272217) (lf 15101272217)) (lf 3424585)) (node (node (lf 42332338626571) (lf 927843788020891706) (lf 42332338626571) (lf 42332338626571)) (node (lf 7010609527555859234970) (lf 1062965522348212272) (lf 7010609527555859234970) (lf 7010609527555859234970)) (lf 1892547) (lf 3441023)) (node (node (lf 46731190509573) (lf 12885524508) (lf 46731190509573) (lf 46731190509573)) (node (lf 98531217785703672605851654) (lf 1153055654421626892) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 15906717868) (lf 927848736225869854)) (node (node (lf 1400995) (lf 1008900885806055468) (lf 1400995) (lf 1400995)) (node (lf 5436465169) (lf 17181868148) (lf 5436465169) (lf 5436465169)) (lf 208914994790492) (lf 1144037463741677664))) (node (node (node (lf 9597689991) (lf 12080840732) (lf 9597689991) (lf 9597689991)) (node (lf 1450033) (lf 1144030865665278036) (lf 1450033) (lf 1450033)) (lf 2056403) (lf 3375445)) (node (node (lf 1171471) (lf 139648178307148) (lf 1171471) (lf 1171471)) (node (lf 8523341883) (lf 93467615510536) (lf 8523341883) (lf 8523341883)) (lf 16443613413) (lf 107212048007184)) (node (node (lf 253975) (lf 1144030862041055260) (lf 253975) (lf 253975)) (node (lf 128106595131529) (lf 12617826342) (lf 128106595131529) (lf 128106595131529)) (lf 7449747505) (lf 102266662314042)) (node (node (lf 15503532199) (lf 12886278220) (lf 15503532199) (lf 15503532199)) (node (lf 123159329751184) (lf 1044938479454978096) (lf 123159329751184) (lf 123159329751184)) (lf 17249059040) (lf 98965710405648))) (node (node (node (lf 110510650499207) (lf 927828394858102814) (lf 110510650499207) (lf 110510650499207)) (node (lf 102816485367955) (lf 7822347331036307374138) (lf 102816485367955) (lf 102816485367955)) (lf 761885) (lf 3440993)) (node (node (lf 13892837519) (lf 1008893184392282140) (lf 13892837519) (lf 13892837519)) (node (lf 141300197744817) (lf 6493893502061884063756) (lf 141300197744817) (lf 141300197744817)) (lf 860263) (lf 113262785134670)) (node (node (lf 2080612379) (lf 837768497341087774) (lf 2080612379) (lf 2080612379)) (node (lf 42336231399437) (lf 17181311024) (lf 42336231399437) (lf 42336231399437)) (lf 2007157) (lf 107214866579514)) (node (node (lf 10994736873683535806474) (lf 98967589847084) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 121510330671253) (lf 1153052358302613552) (lf 121510330671253) (lf 121510330671253)) (lf 3457297) (lf 9371657637358869921808)))) (node (node (node (node (lf 1204357) (lf 98965710798864) (lf 1204357) (lf 1204357)) (node (lf 103915460059301) (lf 927836086473424940) (lf 103915460059301) (lf 103915460059301)) (node (lf 9076798002143725928598) (lf 1153055657777070142) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 3244331)) (node (node (lf 5033287691) (lf 1144008873553674284) (lf 5033287691) (lf 5033287691)) (node (lf 417831) (lf 9371900862525073948744) (lf 417831) (lf 417831)) (lf 1013431976714764496) (lf 3187075)) (node (node (lf 792713258540826760) (lf 109963242962972) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 125908377215173) (lf 7674638245168773726220) (lf 125908377215173) (lf 125908377215173)) (lf 16846250155) (lf 116559171977244)) (node (node (lf 10551960982613777367054) (lf 900806791993557022) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 8781650092566125265038) (lf 129756331606096) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 1007675) (lf 116561319460940))) (node (node (node (lf 10000343173) (lf 7822320286348798918672) (lf 10000343173) (lf 10000343173)) (node (lf 11476983951) (lf 116561118920788) (lf 11476983951) (lf 11476983951)) (lf 761883) (lf 3375437)) (node (node (lf 42333143965709) (lf 109964048924744) (lf 42333143965709) (lf 42333143965709)) (node (lf 9224218816401005428890) (lf 1062953972912513086) (lf 9224218816401005428890) (lf 9224218816401005428890)) (lf 1925283) (lf 89620399390736)) (node (node (lf 117110136283283) (lf 139650862661660) (lf 117110136283283) (lf 117110136283283)) (node (lf 1646665) (lf 134149948997646) (lf 1646665) (lf 1646665)) (lf 7449960527) (lf 13087801512)) (node (node (lf 95119098552453) (lf 109963243749448) (lf 95119098552453) (lf 95119098552453)) (node (lf 5436448785) (lf 846773497975144484) (lf 5436448785) (lf 5436448785)) (lf 1720444884026638398) (lf 774702708455473168))) (node (node (node (lf 11208351879) (lf 10201169948) (lf 11208351879) (lf 11208351879)) (node (lf 12953460909) (lf 927847088837476410) (lf 12953460909) (lf 12953460909)) (lf 2056347) (lf 3490133)) (node (node (lf 43432789794823) (lf 1008922874964869204) (lf 43432789794823) (lf 43432789794823)) (node (lf 106115691405471) (lf 114358336749576) (lf 106115691405471) (lf 106115691405471)) (lf 16443547813) (lf 13087473692)) (node (node (lf 10268893319) (lf 837761900271321118) (lf 10268893319) (lf 10268893319)) (node (lf 8560226109437932765320) (lf 12617859114) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 7047094321) (lf 12080930892)) (node (node (lf 97318121808009) (lf 139650863005822) (lf 97318121808009) (lf 97318121808009)) (node (lf 680003) (lf 7231979457584931782704) (lf 680003) (lf 680003)) (lf 17248813248) (lf 954842291477118992))) (node (node (node (lf 84122371432581) (lf 94569275523116) (lf 84122371432581) (lf 84122371432581)) (node (lf 1089973376418857106) (lf 9371954898024021098554) (lf 1089973376418857106) (lf 1089973376418857106)) (lf 778319) (lf 3539297)) (node (node (lf 26939175854093) (lf 12886278172) (lf 26939175854093) (lf 26939175854093)) (node (lf 140750441922748) (lf 93467883945996) (lf 140750441922748) (lf 140750441922748)) (lf 128108474212521) (lf 139648916717694)) (node (node (lf 10671579283) (lf 927840489888661534) (lf 10671579283) (lf 10671579283)) (node (lf 100344237589254090412032012) (lf 12752224318) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 958549) (lf 1008913531397734458)) (node (node (lf 102815948431499) (lf 1144013272942362668) (lf 102815948431499) (lf 102815948431499)) (node (lf 9003002018649834406036) (lf 140750240579646) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 3391773) (lf 105564391735312)))) (node (node (node (node (lf 1204359) (lf 864793392700669968) (lf 1204359) (lf 1204359)) (node (lf 103915460010125) (lf 7822347323339725979692) (lf 103915460010125) (lf 103915460010125)) (node (lf 729173) (lf 8781713142954398154832) (lf 729173) (lf 729173)) (lf 3359035)) (node (node (lf 13624254603) (lf 12080840780) (lf 13624254603) (lf 13624254603)) (node (lf 34638576115755) (lf 1144030862041055308) (lf 34638576115755) (lf 34638576115755)) (lf 106994141370981130044981282) (lf 3416479)) (node (node (lf 936845489248239752) (lf 139650057355292) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 954873085387358340) (lf 1098981672567603212) (lf 954873085387358340) (lf 954873085387358340)) (lf 7315693645) (lf 92369916772382)) (node (node (lf 999903581552459926) (lf 9371900839435329765406) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 53331750412365) (lf 129757942218856) (lf 53331750412365) (lf 53331750412365)) (lf 17114816699) (lf 1008919579315667022))) (node (node (node (lf 11074117765) (lf 7822347307946563190800) (lf 11074117765) (lf 11074117765)) (node (lf 12819161231) (lf 927851486481334344) (lf 12819161231) (lf 12819161231)) (lf 1007691) (lf 3490125)) (node (node (lf 95117487743115) (lf 123158188458080) (lf 95117487743115) (lf 95117487743115)) (node (lf 103916399665325) (lf 5239505895649074839560) (lf 103916399665325) (lf 103916399665325)) (lf 8929278100447367282850) (lf 107213659176976)) (node (node (lf 117110136283269) (lf 1008916274136809500) (lf 117110136283269) (lf 117110136283269)) (node (lf 57729259970569) (lf 93468420816916) (lf 57729259970569) (lf 57729259970569)) (lf 17114718439) (lf 123156577386563)) (node (node (lf 99517413499013) (lf 123157383282784) (lf 99517413499013) (lf 99517413499013)) (node (lf 6510223377) (lf 140750106165284) (lf 6510223377) (lf 6510223377)) (lf 141304358953199) (lf 900803498022076432))) (node (node (node (lf 7305658333200028598407) (lf 139648178307100) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 12953460881) (lf 7600959380553625829434) (lf 12953460881) (lf 12953460881)) (lf 6510321741) (lf 3424599)) (node (node (lf 113809185431691) (lf 774706000279355420) (lf 113809185431691) (lf 113809185431691)) (node (lf 140200686117023) (lf 7010555456314998652936) (lf 140200686117023) (lf 140200686117023)) (lf 16577798375) (lf 12080930968)) (node (node (lf 84122774184073) (lf 1008898686111711262) (lf 84122774184073) (lf 84122774184073)) (node (lf 1663051) (lf 134151828045866) (lf 1663051) (lf 1663051)) (lf 1657385142991847472) (lf 116561320247380)) (node (node (lf 792726454291169416) (lf 1144024267790205000) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 1728707) (lf 8781587024572645507120) (lf 1728707) (lf 1728707)) (lf 3285391) (lf 6346391609265000529936))) (node (node (node (lf 110511187370117) (lf 11275534412) (lf 110511187370117) (lf 110511187370117)) (node (lf 134702322573461) (lf 1008916280579457096) (lf 134702322573461) (lf 134702322573461)) (lf 1827023) (lf 3408241)) (node (node (lf 44533509398543) (lf 139649252048924) (lf 44533509398543) (lf 44533509398543)) (node (lf 1597507) (lf 129751768203276) (lf 1597507) (lf 1597507)) (lf 128108407095464) (lf 13087604764)) (node (node (lf 12550627467) (lf 864793393640194078) (lf 12550627467) (lf 12550627467)) (node (lf 100344827939109294114897932) (lf 15973449838) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 134706416615636) (lf 113262785462350)) (node (node (lf 1417261) (lf 7822257251347178405932) (lf 1417261) (lf 1417261)) (node (lf 729111) (lf 140751448539216) (lf 729111) (lf 729111)) (lf 3522845) (lf 810742500590714896)))) (node (node (node (node (lf 1597579) (lf 8264979093723850162192) (lf 1597579) (lf 1597579)) (node (lf 8707655931444491223180) (lf 900822192135667770) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 15101272277) (lf 8781713156148537688168) (lf 15101272277) (lf 15101272277)) (lf 3178821)) (node (node (lf 11476885643) (lf 139650057568382) (lf 11476885643) (lf 11476885643)) (node (lf 103916399583387) (lf 12751364158) (lf 103916399583387) (lf 103916399583387)) (lf 1876163) (lf 3539325)) (node (node (lf 12013707411) (lf 954865381221548060) (lf 12013707411) (lf 12013707411)) (node (lf 5302198343) (lf 1153035863212032012) (lf 5302198343) (lf 5302198343)) (lf 7315497005) (lf 878304192522305566)) (node (node (lf 303139) (lf 105564660367404) (lf 303139) (lf 303139)) (node (lf 5436465225) (lf 134156257230956) (lf 5436465225) (lf 5436465225)) (lf 208915397509228) (lf 1144030862041055267))) (node (node (node (lf 13221798021) (lf 9371954874934276915216) (lf 13221798021) (lf 13221798021)) (node (lf 1071961176731369638) (lf 116560312827980) (lf 1071961176731369638) (lf 1071961176731369638)) (lf 1810643) (lf 3440975)) (node (node (lf 774698310208405636) (lf 1144024266716463176) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 103916332548268) (lf 1152998479547695112) (lf 103916332548268) (lf 103916332548268)) (lf 15906709733) (lf 878304191582781456)) (node (node (lf 954862087049461892) (lf 123151745384476) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 110514274869385) (lf 96768029491236) (lf 110514274869385) (lf 110514274869385)) (lf 7449976913) (lf 107213927055404)) (node (node (lf 8412490009117514285188) (lf 102265856294970) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 123709085524113) (lf 1062952877561839658) (lf 123709085524113) (lf 123709085524113)) (lf 9445881521099197104318) (lf 1008889889079164944))) (node (node (node (lf 1188989885118226438) (lf 837756402310529054) (lf 1188989885118226438) (lf 1188989885118226438)) (node (lf 106114751733905) (lf 927843783054819386) (lf 106114751733905) (lf 106114751733905)) (lf 761941) (lf 3490139)) (node (node (lf 113810124972175) (lf 900806791724777500) (lf 113810124972175) (lf 113810124972175)) (node (lf 17114325151) (lf 8560145008904202862600) (lf 17114325151) (lf 17114325151)) (lf 16040911015) (lf 12886237336)) (node (node (lf 972861642219094152) (lf 7379472335485979164702) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 15772278987) (lf 114361021104176) (lf 15772278987) (lf 15772278987)) (lf 16846332147) (lf 139651064430718)) (node (node (lf 1044931881915941000) (lf 1144030864859971668) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 64327135043605) (lf 8781695110963702595632) (lf 64327135043605) (lf 64327135043605)) (lf 3227913) (lf 7379409277394614468624))) (node (node (node (lf 110512261177481) (lf 98967590469676) (lf 110512261177481) (lf 110512261177481)) (node (lf 134702322458773) (lf 123158187999308) (lf 134702322458773) (lf 134702322458773)) (lf 12986944728738600517712) (lf 3424627)) (node (node (lf 44533509398537) (lf 900814488306286620) (lf 44533509398537) (lf 44533509398537)) (node (lf 1614019) (lf 6493992581253686394892) (lf 1614019) (lf 1614019)) (lf 7181262891) (lf 13087703068)) (node (node (lf 1279072873654468628) (lf 8264979101420431556638) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 100948774286038799349235726) (lf 127556100358206) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 17114783987) (lf 123158187999299)) (node (node (lf 24741897609229) (lf 105564659613740) (lf 24741897609229) (lf 24741897609229)) (node (lf 12617996333166321254422) (lf 140753327587436) (lf 12617996333166321254422) (lf 12617996333166321254422)) (lf 3473695) (lf 774698305845559312))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 837768496401563664) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 59926672416781) (lf 7822320301741961707564) (lf 59926672416781) (lf 59926672416781)) (node (lf 2023623) (lf 8560226103384309628990) (lf 2023623) (lf 2023623)) (lf 3309861)) (node (node (lf 7379454317793767399558) (lf 927836091439497260) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 9002857884217955877012) (lf 1144030866470584404) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 141302345474257) (lf 3449251)) (node (node (lf 114908697059465) (lf 1144008871808172060) (lf 114908697059465) (lf 114908697059465)) (node (lf 55530505183301) (lf 8707628891700623392780) (lf 55530505183301) (lf 55530505183301)) (lf 16846282987) (lf 13087801372)) (node (node (lf 10551960965571011592206) (lf 954868684722700318) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 8781650092566125297862) (lf 127556503011396) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 2056315) (lf 1008916280780783688))) (node (node (node (lf 2483200005) (lf 954868683783176208) (lf 2483200005) (lf 2483200005)) (node (lf 16040468651) (lf 109964049154120) (lf 16040468651) (lf 16040468651)) (lf 14564270233) (lf 3457353)) (node (node (lf 15944059559941) (lf 954865385785163834) (lf 15944059559941) (lf 15944059559941)) (node (lf 9224227824150620029098) (lf 114361826435152) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 1892515) (lf 3473791)) (node (node (lf 1243039678052057092) (lf 113262583201820) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 13893181639) (lf 96766553096206) (lf 13893181639) (lf 13893181639)) (lf 130307833233580) (lf 954870333990141982)) (node (node (lf 1466531) (lf 1144008874627416108) (lf 1466531) (lf 1466531)) (node (lf 5436448841) (lf 6494019616045590200356) (lf 5436448841) (lf 5436448841)) (lf 2089087) (lf 83572547616784))) (node (node (node (lf 10134560903) (lf 102264782405660) (lf 10134560903) (lf 10134560903)) (node (lf 3288702993) (lf 1144037462735044704) (lf 3288702993) (lf 3288702993)) (lf 1728667) (lf 3391829)) (node (node (lf 17043571204103) (lf 954876380901441614) (lf 17043571204103) (lf 17043571204103)) (node (lf 69823216705567) (lf 96766150443016) (lf 69823216705567) (lf 69823216705567)) (lf 15906676933) (lf 954852740864573456)) (node (node (lf 188423) (lf 1144037459110920220) (lf 188423) (lf 188423)) (node (lf 128107132035209) (lf 17181229094) (lf 128107132035209) (lf 128107132035209)) (lf 7315726417) (lf 107214867431482)) (node (node (lf 1035920284480454790) (lf 113262583939150) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 1008921229322158224) (lf 1062952877964492848) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 17249059008) (lf 837748699420655632))) (node (node (node (lf 92919001325703) (lf 954849992622374942) (lf 92919001325703) (lf 92919001325703)) (node (lf 133603213615283) (lf 8265069188806141919290) (lf 133603213615283) (lf 133603213615283)) (lf 15101305045) (lf 3473761)) (node (node (lf 7600770206283894702214) (lf 94569274638364) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 141300197728433) (lf 7674485122781442850828) (lf 141300197728433) (lf 141300197728433)) (lf 860261) (lf 116559172534356)) (node (node (lf 3959660571) (lf 105565197156382) (lf 3959660571) (lf 3959660571)) (node (lf 59928551710733) (lf 12617924658) (lf 59928551710733) (lf 59928551710733)) (lf 958579) (lf 927848738104918074)) (node (node (lf 12550774955) (lf 927840490828185644) (lf 12550774955) (lf 12550774955)) (node (lf 134705007206549) (lf 1044939579771912254) (lf 134705007206549) (lf 134705007206549)) (lf 3522833) (lf 774711504548495376)))) (node (node (node (node (lf 1335429) (lf 954862086713409552) (lf 1335429) (lf 1335429)) (node (lf 103915460059277) (lf 954857684640301100) (lf 103915460059277) (lf 103915460059277)) (node (lf 1777753) (lf 8707908152260916215888) (lf 1777753) (lf 1777753)) (lf 3309867)) (node (node (lf 9597722763) (lf 102266662223930) (lf 9597722763) (lf 9597722763)) (node (lf 516135) (lf 9371954905720602493000) (lf 516135) (lf 516135)) (lf 1153045214564942040) (lf 3219847)) (node (node (lf 7674638247921714299016) (lf 12080218140) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 117111478853765) (lf 8707655913298387664908) (lf 117111478853765) (lf 117111478853765)) (lf 15772246187) (lf 116561319460892)) (node (node (lf 86441664369572064459407374) (lf 8265042151815214858270) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 8781650092016033906830) (lf 130855843250256) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 8523833403) (lf 123158389325900))) (node (node (node (lf 11074084997) (lf 954842291477512208) (lf 11074084997) (lf 11074084997)) (node (lf 16040419495) (lf 123158188687456) (lf 16040419495) (lf 16040419495)) (lf 680011) (lf 3391821)) (node (node (lf 42334217707533) (lf 12886147148) (lf 42334217707533) (lf 42334217707533)) (node (lf 9224227823600260169882) (lf 1062963868517163088) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 1990851) (lf 107212585435152)) (node (node (lf 99516071190661) (lf 109956263641116) (lf 99516071190661) (lf 99516071190661)) (node (lf 57729259987013) (lf 17181032462) (lf 57729259987013) (lf 57729259987013)) (lf 7449927759) (lf 113262785265742)) (node (node (lf 125905692598437) (lf 12080971852) (lf 125905692598437) (lf 125905692598437)) (node (lf 6510223433) (lf 7010555471708161441828) (lf 6510223433) (lf 6510223433)) (lf 14093884496544365527102) (lf 98966248226832))) (node (node (node (lf 13355835527) (lf 113259898847260) (lf 13355835527) (lf 13355835527)) (node (lf 11879686289) (lf 954868686601748538) (lf 11879686289) (lf 11879686289)) (lf 9224371956932425629850) (lf 3539285)) (node (node (lf 9961593089371192508422) (lf 1144030863786229844) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 140200686117051) (lf 129751499767816) (lf 140200686117051) (lf 140200686117051)) (lf 15369543845) (lf 107212988153886)) (node (node (lf 10671546515) (lf 105564391850014) (lf 10671546515) (lf 10671546515)) (node (lf 8560262138234951729288) (lf 107763548586026) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 1657385143260479568) (lf 113261778591822)) (node (node (lf 128104984289445) (lf 109962437689416) (lf 128104984289445) (lf 128104984289445)) (node (lf 942163) (lf 8707718983484380266544) (lf 942163) (lf 942163)) (lf 3195139) (lf 1008885487810871312))) (node (node (node (lf 92918464454789) (lf 12080971928) (lf 92918464454789) (lf 92918464454789)) (node (lf 103915996995749) (lf 109964048302152) (lf 103915996995749) (lf 103915996995749)) (lf 1040479) (lf 3228003)) (node (node (lf 44531361898509) (lf 11274911772) (lf 44531361898509) (lf 44531361898509)) (node (lf 1153027620231151792) (lf 96766418878476) (lf 1153027620231151792) (lf 1153027620231151792)) (lf 128108541542600) (lf 139651064201342)) (node (node (lf 10671579275) (lf 954862087652933662) (lf 10671579275) (lf 10671579275)) (node (lf 100344827885064449117683724) (lf 13960183888) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 7852564565) (lf 1144021520219095098)) (node (node (lf 12550758539) (lf 7379535393577343860780) (lf 12550758539) (lf 12550758539)) (node (lf 9002984002601856041108) (lf 140750643232836) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3440925) (lf 900812294115098640)))) (node (node (node (node (lf 1597575) (lf 7379535378184181071888) (lf 1597575) (lf 1597575)) (node (lf 130304812884109) (lf 9371900847131911159852) (lf 130304812884109) (lf 130304812884109)) (node (lf 6510288969) (lf 1153051260938453072) (lf 6510288969) (lf 6510288969)) (lf 3391803)) (node (node (lf 10403045515) (lf 113261778501710) (lf 10403045515) (lf 10403045515)) (node (lf 11585104751532957909018) (lf 8265096221399022469198) (lf 11585104751532957909018) (lf 11585104751532957909018)) (lf 1892581) (lf 3441021)) (node (node (lf 3422724115) (lf 105565598990364) (lf 3422724115) (lf 3422724115)) (node (lf 1026930679425286276) (lf 8707718963693170966540) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 893005) (lf 107213659291678)) (node (node (lf 999903581552459918) (lf 9371954882630858309662) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 5436465229) (lf 134155988795496) (lf 5436465229) (lf 5436465229)) (lf 16846250171) (lf 1144027568137027662))) (node (node (node (lf 13221601413) (lf 9371873810140984098832) (lf 13221601413) (lf 13221601413)) (node (lf 16040583335) (lf 1008916279774150728) (lf 16040583335) (lf 16040583335)) (lf 614427) (lf 3539277)) (node (node (lf 95117487743109) (lf 139650862874750) (lf 95117487743109) (lf 95117487743109)) (node (lf 106115557138605) (lf 76974940848136) (lf 106115557138605) (lf 106115557138605)) (lf 7047258181) (lf 98966986424336)) (node (node (lf 810731505810817156) (lf 1144024264971190300) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 57729796874249) (lf 129752305074196) (lf 57729796874249) (lf 57729796874249)) (lf 17114718415) (lf 98967590559788)) (node (node (lf 125906229502117) (lf 139650057699454) (lf 125906229502117) (lf 125906229502117)) (node (lf 123709085573321) (lf 846773498377797674) (lf 123709085573321) (lf 123709085573321)) (lf 141304358887615) (lf 83572548010000))) (node (node (node (lf 1122313) (lf 92369581178910) (lf 1122313) (lf 1122313)) (node (lf 106114751766697) (lf 7822320309438543102010) (lf 106114751766697) (lf 106114751766697)) (lf 794717) (lf 3490135)) (node (node (lf 87420906365063) (lf 98966649946140) (lf 87420906365063) (lf 87420906365063)) (node (lf 12819325087) (lf 1153018270757289992) (lf 12819325087) (lf 12819325087)) (lf 15638257863) (lf 13087703192)) (node (node (lf 84122707067016) (lf 1144006674933071902) (lf 84122707067016) (lf 84122707067016)) (node (lf 5302231115) (lf 17181261866) (lf 5302231115) (lf 5302231115)) (lf 1657384043480219696) (lf 123157383241824)) (node (node (lf 1044931881915957412) (lf 113260972589132) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 1990867) (lf 9002947953457562779696) (lf 1990867) (lf 1990867)) (lf 3293443) (lf 810734804009205776))) (node (node (node (lf 110512261111941) (lf 116559508078676) (lf 110512261111941) (lf 110512261111941)) (node (lf 103915996881045) (lf 1144024269400817736) (lf 103915996881045) (lf 103915996881045)) (lf 2089183) (lf 3457393)) (node (node (lf 26939175837705) (lf 98967589584924) (lf 26939175837705) (lf 26939175837705)) (node (lf 565315) (lf 130851279847436) (lf 565315) (lf 565315)) (lf 1925227) (lf 94568939094044)) (node (node (lf 837756402512576650) (lf 7379535385880762466334) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 1695823) (lf 16376103028) (lf 1695823) (lf 1695823)) (lf 134706416615604) (lf 116561118781524)) (node (node (lf 26941055131685) (lf 8264979109117012951084) (lf 26941055131685) (lf 26941055131685)) (node (lf 680007) (lf 1071984267280367720) (lf 680007) (lf 680007)) (lf 3359007) (lf 6862963493724590800912)))) (node (node (node (node (lf 1597587) (lf 9371783738148436525072) (lf 1597587) (lf 1597587)) (node (lf 8707709976289488486540) (lf 102266661601338) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14564368585) (lf 1153051262549065832) (lf 14564368585) (lf 14564368585)) (lf 3260741)) (node (node (lf 13624500363) (lf 105565599760442) (lf 13624500363) (lf 13624500363)) (node (lf 138001394393259) (lf 13154017348) (lf 138001394393259) (lf 138001394393259)) (lf 1876131) (lf 3359103)) (node (node (lf 7748434236364146507923) (lf 1008908577555300380) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 6912860231) (lf 8707908114877520871436) (lf 6912860231) (lf 6912860231)) (lf 15906717924) (lf 107215269904414)) (node (node (lf 352291) (lf 900814494748966956) (lf 352291) (lf 352291)) (node (lf 44535523123217) (lf 17181802604) (lf 44535523123217) (lf 44535523123217)) (lf 208915397509212) (lf 1144030862041055299))) (node (node (node (lf 7231862348606289805445) (lf 86871619387420) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1071953479747289230) (lf 123157382692940) (lf 1071953479747289230) (lf 1071953479747289230)) (lf 1810635) (lf 3457359)) (node (node (lf 94567664820362) (lf 113259898847308) (lf 94567664820362) (lf 94567664820362)) (node (lf 105565801316524) (lf 78074452492296) (lf 105565801316524) (lf 105565801316524)) (lf 16443580645) (lf 105564056190992)) (node (node (lf 954862087250813060) (lf 139646433067036) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 119311039013061) (lf 12617809956) (lf 119311039013061) (lf 119311039013061)) (lf 7449976881) (lf 927848737165393964)) (node (node (lf 8412526037914533249156) (lf 1008908582387449914) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 123159329751240) (lf 140750106214442) (lf 123159329751240) (lf 123159329751240)) (lf 9445881518900173848766) (lf 1143997877900525584))) (node (node (node (lf 1188989885118226436) (lf 105563720712222) (lf 1188989885118226436) (lf 1188989885118226436)) (node (lf 864788446778294416) (lf 954865381221695546) (lf 864788446778294416) (lf 864788446778294416)) (lf 6241820701) (lf 3318163)) (node (node (lf 13892722831) (lf 86866519113756) (lf 13892722831) (lf 13892722831)) (node (lf 1144019871287689374) (lf 1153051256106614792) (lf 1144019871287689374) (lf 1144019871287689374)) (lf 16577781927) (lf 13087801496)) (node (node (lf 118757524684936) (lf 774706002426953758) (lf 118757524684936) (lf 118757524684936)) (node (lf 13893197963) (lf 129754184122416) (lf 13893197963) (lf 13893197963)) (lf 16443662515) (lf 105565599850554)) (node (node (lf 1400875) (lf 1144037461929738336) (lf 1400875) (lf 1400875)) (node (lf 102762974726248130400632900) (lf 1153049059767681072) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 3293449) (lf 711647911062257680))) (node (node (node (lf 110512261243017) (lf 837764098891923500) (lf 110512261243017) (lf 110512261243017)) (node (lf 846776247694688404) (lf 139650862661708) (lf 846776247694688404) (lf 846776247694688404)) (lf 12986944728738600517712) (lf 3252619)) (node (node (lf 10035389073414974177288) (lf 94563100622876) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 1630403) (lf 846766899294666764) (lf 1630403) (lf 1630403)) (lf 16040960235) (lf 107214866432028)) (node (node (lf 1279072873654468620) (lf 9371783745845017919518) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 100949364644900102929465358) (lf 129755123646526) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 17114783975) (lf 123158390112352)) (node (node (lf 59926403964965) (lf 927847087897952300) (lf 59926403964965) (lf 59926403964965)) (node (lf 1777863) (lf 140753461805166) (lf 1777863) (lf 1777863)) (lf 3490079) (lf 7600833256674315042832))))) (node (node (node (node (node (lf 1106053) (lf 105565197041680) (lf 1106053) (lf 1106053)) (node (lf 59926403915789) (lf 8265042159511796252716) (lf 59926403915789) (lf 59926403915789)) (node (lf 1630359) (lf 1153035866567475262) (lf 1630359) (lf 1630359)) (lf 3162411)) (node (node (lf 7379454317793767399556) (lf 954857689203769388) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 1098981675319459988) (lf 1144037463540351072) (lf 1098981675319459988) (lf 1098981675319459988)) (lf 141302345441489) (lf 3473785)) (node (node (lf 114908697043081) (lf 102266661453852) (lf 114908697043081) (lf 114908697043081)) (node (lf 97926681079912863791333380) (lf 846773496364531724) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 16040943819) (lf 13086851100)) (node (node (lf 10551960982613777399830) (lf 1008911880251244574) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 8191291231262545068174) (lf 129755526299716) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 1040507) (lf 113262784528460))) (node (node (node (lf 4630814725) (lf 1008911879311720464) (lf 4630814725) (lf 4630814725)) (node (lf 16040468623) (lf 12886376524) (lf 16040468623) (lf 16040468623)) (lf 761931) (lf 3490121)) (node (node (lf 42332338626565) (lf 1008908581313708090) (lf 42332338626565) (lf 42332338626565)) (node (lf 9224227824150620029082) (lf 127555966140499) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 1990891) (lf 3506559)) (node (node (lf 99516071190675) (lf 116561118134300) (lf 99516071190675) (lf 99516071190675)) (node (lf 13490512007) (lf 12617629710) (lf 13490512007) (lf 13490512007)) (lf 15906668716) (lf 1008913529518686238)) (node (node (lf 10773348923200854310916) (lf 102266662355002) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 6510223437) (lf 846770199440212004) (lf 6510223437) (lf 6510223437)) (lf 1720444884832075870) (lf 711652313672171536))) (node (node (node (lf 11208302727) (lf 12886147100) (lf 11208302727) (lf 11208302727)) (node (lf 167129056116752) (lf 900825491073204282) (lf 167129056116752) (lf 167129056116752)) (lf 2056395) (lf 3424597)) (node (node (lf 43432789811215) (lf 1008919576429985870) (lf 43432789811215) (lf 43432789811215)) (node (lf 8523341855) (lf 12617580552) (lf 8523341855) (lf 8523341855)) (lf 15906676901) (lf 954870333050617872)) (node (node (lf 10268893331) (lf 774711505488019486) (lf 10268893331) (lf 10268893331)) (node (lf 8560262142083443769540) (lf 96768432144426) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 7315726385) (lf 12886376611)) (node (node (lf 128104447402149) (lf 116561118822484) (lf 128104447402149) (lf 128104447402149)) (node (lf 123159329702032) (lf 1071960077219250224) (lf 123159329702032) (lf 123159329702032)) (lf 141304291655872) (lf 105562780172304))) (node (node (node (lf 110511187370119) (lf 1008893188150919198) (lf 110511187370119) (lf 110511187370119)) (node (lf 837768498751226002) (lf 8265096210403906191418) (lf 837768498751226002) (lf 837768498751226002)) (lf 15034196180) (lf 3490145)) (node (node (lf 1187857) (lf 12080971804) (lf 1187857) (lf 1187857)) (node (lf 106115624304816) (lf 1152999579327774732) (lf 106115624304816) (lf 106115624304816)) (lf 860233) (lf 116561320018004)) (node (node (lf 3959676955) (lf 900818892124389406) (lf 3959676955) (lf 3959676955)) (node (lf 59928551661581) (lf 134152364916786) (lf 59928551661581) (lf 59928551661581)) (lf 7852679253) (lf 954870335869190202)) (node (node (lf 11611234443) (lf 954862088592457772) (lf 11611234443) (lf 11611234443)) (node (lf 9003002018649834406084) (lf 1062953978281427006) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3277077) (lf 98967321968656)))) (node (node (node (node (lf 1597573) (lf 1008905282241953808) (lf 1597573) (lf 1597573)) (node (lf 130304812884139) (lf 1008900880974053420) (lf 130304812884139) (lf 130304812884139)) (node (lf 6510288981) (lf 8781695128555888640080) (lf 6510288981) (lf 6510288981)) (lf 3457325)) (node (node (lf 10403029131) (lf 12886376600) (lf 10403029131) (lf 10403029131)) (node (lf 4228276247) (lf 954876376337989708) (lf 4228276247) (lf 4228276247)) (lf 1153045214564942032) (lf 3375485)) (node (node (lf 936845489248256140) (lf 116560312827932) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 125908377182341) (lf 1153018271025725452) (lf 125908377182341) (lf 125908377182341)) (lf 1941613) (lf 123158389325852)) (node (node (lf 105014032031887) (lf 954849988058906654) (lf 105014032031887) (lf 105014032031887)) (node (lf 1712209) (lf 134154378182736) (lf 1712209) (lf 1712209)) (lf 17114816755) (lf 139651063988300))) (node (node (node (lf 13221568645) (lf 1008885487811264528) (lf 13221568645) (lf 13221568645)) (node (lf 12819193999) (lf 139650863104126) (lf 12819193999) (lf 12819193999)) (lf 1007699) (lf 3440973)) (node (node (lf 42333143932933) (lf 113262583808078) (lf 42333143932933) (lf 42333143932933)) (node (lf 106115557187765) (lf 1062977069569114216) (lf 106115557187765) (lf 106115557187765)) (lf 1990819) (lf 107212047613968)) (node (node (lf 117108257235077) (lf 927851479636181020) (lf 117108257235077) (lf 117108257235077)) (node (lf 57729796874309) (lf 7674638246268285353998) (lf 57729796874309) (lf 57729796874309)) (lf 8523735119) (lf 123156577386531)) (node (node (lf 99517145063557) (lf 113261778632782) (lf 99517145063557) (lf 99517145063557)) (node (lf 53331750363153) (lf 8707655926492527198244) (lf 53331750363153) (lf 53331750363153)) (lf 141304358985967) (lf 837753103238774800))) (node (node (node (lf 11208417415) (lf 116558433779740) (lf 11208417415) (lf 11208417415)) (node (lf 12953460905) (lf 1008911882130292794) (lf 12953460905) (lf 12953460905)) (lf 1810525) (lf 3359063)) (node (node (lf 87420906365067) (lf 1144037460855996512) (lf 87420906365067) (lf 87420906365067)) (node (lf 12953575583) (lf 17180983304) (lf 12953575583) (lf 12953575583)) (lf 7047274567) (lf 13087604888)) (node (node (lf 10671546503) (lf 92369580556318) (lf 10671546503) (lf 10671546503)) (node (lf 8560262142083443769480) (lf 127554758180906) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 1657385143260479536) (lf 113262785364046)) (node (node (lf 128104447385737) (lf 954873083440300104) (lf 128104447385737) (lf 128104447385737)) (node (lf 679955) (lf 8560226095687728234544) (lf 679955) (lf 679955)) (lf 3227907) (lf 1143993478645252112))) (node (node (node (lf 110510650499205) (lf 102265856917562) (lf 110510650499205) (lf 110510650499205)) (node (lf 134702859460787) (lf 927851487286640712) (lf 134702859460787) (lf 134702859460787)) (lf 778271) (lf 3309923)) (node (node (lf 26939175854089) (lf 116559507521564) (lf 26939175854089) (lf 26939175854089)) (node (lf 140750441922736) (lf 104463000387596) (lf 140750441922736) (lf 140750441922736)) (lf 128108541542568) (lf 107212987154460)) (node (node (lf 12550660251) (lf 1008905283181477918) (lf 12550660251) (lf 12550660251)) (node (lf 100344827939109294114947084) (lf 15570796648) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 134706483601589) (lf 109964250579016)) (node (node (lf 15772115115) (lf 837764093791649836) (lf 15772115115) (lf 15772115115)) (node (lf 9003002017000365523092) (lf 1044949475376562256) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3473693) (lf 954855489643642896)))) (node (node (node (node (lf 1204363) (lf 837748700628860944) (lf 1204363) (lf 1204363)) (node (lf 6936768500368374268044) (lf 9371954890327439704108) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 794713) (lf 1153052360450097232) (lf 794713) (lf 794713)) (lf 3522875)) (node (node (lf 11476787339) (lf 116560313385044) (lf 11476787339) (lf 11476787339)) (node (lf 11585104751532957843482) (lf 9371900865823608832078) (lf 11585104751532957843482) (lf 11585104751532957843482)) (lf 1925349) (lf 3473789)) (node (node (lf 10134659219) (lf 900822184887795740) (lf 10134659219) (lf 10134659219)) (node (lf 1026937276495052932) (lf 1153029266142167052) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 892973) (lf 107214464598046)) (node (node (lf 999903581552427150) (lf 98967590600748) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 44535523155985) (lf 17181769832) (lf 44535523155985) (lf 44535523155985)) (lf 1144052310303654074) (lf 1008922875703066708))) (node (node (node (lf 11074183301) (lf 8265096187314162008080) (lf 11074183301) (lf 11074183301)) (node (lf 16040386703) (lf 1144024268595511368) (lf 16040386703) (lf 16040386703)) (lf 1007643) (lf 3359055)) (node (node (lf 774698310208405636) (lf 109961363947592) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 105565801365684) (lf 6493884492663606050824) (lf 105565801365684) (lf 105565801365684)) (lf 7315693637) (lf 107214464483344)) (node (node (lf 954846693886673028) (lf 113254932774940) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 99135754527527676485877828) (lf 17181081620) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 1144045712696983758) (lf 837764099630121004)) (node (node (lf 6641602578041397330052) (lf 105565599891514) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 114912858284177) (lf 8707655929791062081578) (lf 114912858284177) (lf 114912858284177)) (lf 9445881521099734106334) (lf 927825095786348560))) (node (node (node (lf 1188959098322862084) (lf 774706007527227422) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 97318390276241) (lf 8265042167208377647162) (lf 97318390276241) (lf 97318390276241)) (lf 6510321693) (lf 3359067)) (node (node (lf 9731956871) (lf 837756396002066460) (lf 9731956871) (lf 9731956871)) (node (lf 17114325179) (lf 7231979435594699227144) (lf 17114325179) (lf 17114325179)) (lf 15638257831) (lf 102265521373242)) (node (node (lf 972861642219094152) (lf 810742501530239006) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 7181295691) (lf 12617908272) (lf 7181295691) (lf 7181295691)) (lf 13651140117478999998514) (lf 123158390014048)) (node (node (lf 8560081976655523119240) (lf 116559507521612) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 1728659) (lf 1153035865627951152) (lf 1728659) (lf 1728659)) (lf 3514795) (lf 6862900443329807499280))) (node (node (node (lf 92919001391241) (lf 123156577845344) (lf 92919001391241) (lf 92919001391241)) (node (lf 134702859460773) (lf 113262583201868) (lf 134702859460773) (lf 134702859460773)) (lf 1826975) (lf 3482023)) (node (node (lf 44531361882121) (lf 837764092583575580) (lf 44531361882121) (lf 44531361882121)) (node (lf 581699) (lf 17181016076) (lf 581699) (lf 581699)) (lf 7315742795) (lf 107213926793244)) (node (node (lf 1279038238836817932) (lf 837756397210255390) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 61028197556295) (lf 2097340) (lf 61028197556295) (lf 61028197556295)) (lf 134706416484532) (lf 116561320345684)) (node (node (lf 26941055131661) (lf 9371783753541599313964) (lf 26941055131661) (lf 26941055131661)) (node (lf 778311) (lf 140753059151976) (lf 778311) (lf 778311)) (lf 3408159) (lf 864785696119160848)))) (node (node (node (node (lf 7158066364012550996100) (lf 900825488254631952) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8707709974640019669132) (lf 954865387664212026) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14564368537) (lf 1153052362060709992) (lf 14564368537) (lf 14564368537)) (lf 3162439)) (node (node (lf 1155085) (lf 900822190256619578) (lf 1155085) (lf 1155085)) (node (lf 105015911211163) (lf 15838576723) (lf 105015911211163) (lf 105015911211163)) (lf 1925351) (lf 3383707)) (node (node (lf 1220629) (lf 1144016568389681180) (lf 1220629) (lf 1220629)) (node (lf 5302181895) (lf 9003074034455920082956) (lf 5302181895) (lf 5302181895)) (lf 130307833233580) (lf 900827138461597726)) (node (node (lf 1351843) (lf 94569274900524) (lf 1351843) (lf 1351843)) (node (lf 6510223439) (lf 134156391448686) (lf 6510223439) (lf 6510223439)) (lf 208915397443676) (lf 1144030866671910996))) (node (node (node (lf 1006706695) (lf 11275534364) (lf 1006706695) (lf 1006706695)) (node (lf 1071961176731369614) (lf 139650057355340) (lf 1071961176731369614) (lf 1071961176731369614)) (lf 2056413) (lf 3490127)) (node (node (lf 94567463469188) (lf 116558433779788) (lf 94567463469188) (lf 94567463469188)) (node (lf 1564735) (lf 6493893499862860808200) (lf 1564735) (lf 1564735)) (lf 15638241477) (lf 107215269789712)) (node (node (lf 1237015) (lf 954876376337989660) (lf 1237015) (lf 1237015)) (node (lf 128107132035269) (lf 129753378816036) (lf 128107132035269) (lf 128107132035269)) (lf 7449944145) (lf 1008900885470511148)) (node (node (lf 8412526040113556504708) (lf 1144016571208810554) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1008921229322158224) (lf 8707664940288851722288) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 9408965512754617893054) (lf 711647907975233552))) (node (node (node (lf 84122371432583) (lf 900806797093830686) (lf 84122371432583) (lf 84122371432583)) (node (lf 1466419) (lf 1008908577555447866) (lf 1466419) (lf 1466419)) (lf 761933) (lf 3375457)) (node (node (lf 10671480971) (lf 927828389891653660) (lf 10671480971) (lf 10671480971)) (node (lf 106115691421873) (lf 1153052355618258952) (lf 106115691421873) (lf 106115691421873)) (lf 15503777959) (lf 109964250251336)) (node (node (lf 118757524668552) (lf 8264916051025648255006) (lf 118757524668552) (lf 118757524668552)) (node (lf 1053955576127045770) (lf 130853695766576) (lf 1053955576127045770) (lf 1053955576127045770)) (lf 16846315699) (lf 107215270133818)) (node (node (lf 10994520700901422022666) (lf 837768498280611884) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 102762089264516544363790356) (lf 8781713125362212110384) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 3293455) (lf 7822131135164449013776))) (node (node (node (lf 7379382255801213173892) (lf 105564660236332) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1098981675319574692) (lf 954876383585796174) (lf 1098981675319574692) (lf 1098981675319574692)) (lf 1585320401457348696) (lf 3375481)) (node (node (lf 10035389090457605750796) (lf 927836086473162780) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 1663171) (lf 8707601870102859120652) (lf 1663171) (lf 1663171)) (lf 16846266603) (lf 12885188636)) (node (node (lf 10478164980977407000588) (lf 900825489194156062) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 100949364644900102929432590) (lf 130854635290686) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 139654554599654) (lf 139651064529022)) (node (node (lf 59926403964941) (lf 954868685662224428) (lf 59926403964941) (lf 59926403964941)) (node (lf 2023641) (lf 140753864458356) (lf 2023641) (lf 2023641)) (lf 3522847) (lf 7822194185559232315408))))) (node (node (node (node (node (lf 1138821) (lf 900818891184865296) (lf 1138821) (lf 1138821)) (node (lf 11068532859376786292748) (lf 9371846803936382615596) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 2023575) (lf 8707908142365311565886) (lf 2023575) (lf 2023575)) (lf 3195179)) (node (node (lf 2885804043) (lf 1008900884732313644) (lf 2885804043) (lf 2885804043)) (node (lf 516147) (lf 954873077803089992) (lf 516147) (lf 516147)) (lf 9445746397716005191888) (lf 3506553)) (node (node (lf 114910844559497) (lf 12886376476) (lf 114910844559497) (lf 114910844559497)) (node (lf 97926681115943859833552900) (lf 7010555458514021908492) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 16040943787) (lf 113262784528412)) (node (node (lf 10551960982613777399822) (lf 1144019869072605214) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 8781650092566125297806) (lf 127557308317776) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 1007723) (lf 116559171977292))) (node (node (node (lf 9463472261) (lf 1144019868133081104) (lf 9463472261) (lf 9463472261)) (node (lf 12819194023) (lf 113262584037454) (lf 12819194023) (lf 12819194023)) (lf 1007709) (lf 3293515)) (node (node (lf 24740957921293) (lf 1144016570135068730) (lf 24740957921293) (lf 24740957921293)) (node (lf 9224227824150619963546) (lf 17181409363) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 1925315) (lf 13087473699)) (node (node (lf 117108257235091) (lf 123158187999260) (lf 117108257235091) (lf 117108257235091)) (node (lf 8486430125394151096454) (lf 114358739402766) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 1957999) (lf 1144021518340046878)) (node (node (lf 99517413531813) (lf 12886376616) (lf 99517413531813) (lf 99517413531813)) (node (lf 53331750395921) (lf 8707628904894762926116) (lf 53331750395921) (lf 53331750395921)) (lf 1720444884831944766) (lf 92369178460176))) (node (node (node (lf 13355786375) (lf 109961363914780) (lf 13355786375) (lf 13355786375)) (node (lf 11879686313) (lf 105565599137850) (lf 11879686313) (lf 11879686313)) (lf 1663131) (lf 3473749)) (node (node (lf 43432789794827) (lf 1144027565251346510) (lf 43432789794827) (lf 43432789794827)) (node (lf 12953575611) (lf 104462731952136) (lf 12953575611) (lf 12953575611)) (lf 16443547845) (lf 1008913528579162128)) (node (node (lf 10671562903) (lf 98967322083358) (lf 10671562903) (lf 10671562903)) (node (lf 7969930299079227113608) (lf 97867943788586) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 7315529777) (lf 13087801524)) (node (node (lf 128104447402121) (lf 123158188589152) (lf 128104447402121) (lf 128104447402121)) (node (lf 696403) (lf 140750106263600) (lf 696403) (lf 696403)) (lf 141304291655872) (lf 79169937702928))) (node (node (node (lf 110512261111943) (lf 1144001176972279838) (lf 110512261111943) (lf 110512261111943)) (node (lf 1089970077883973778) (lf 9371900854828492554298) (lf 1089970077883973778) (lf 1089970077883973778)) (lf 794719) (lf 3514795)) (node (node (lf 9346855575561) (lf 102265856147484) (lf 9346855575561) (lf 9346855575561)) (node (lf 1153027620231151792) (lf 90169349013516) (lf 1153027620231151792) (lf 1153027620231151792)) (lf 128108608430249) (lf 123158389784672)) (node (node (lf 3959644179) (lf 98966650322974) (lf 3959644179) (lf 3959644179)) (node (lf 100344827939109294114947140) (lf 17181327410) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 958565) (lf 1008908582051905594)) (node (node (lf 15772000427) (lf 1008905284121002028) (lf 15772000427) (lf 15772000427)) (node (lf 8117540287063797563540) (lf 1098982775300456510) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 3375389) (lf 837761899331797008)))) (node (node (node (node (lf 1138823) (lf 1144013271063314448) (lf 1138823) (lf 1138823)) (node (lf 130303739125901) (lf 1144008871808434220) (lf 130303739125901) (lf 130303739125901)) (node (lf 5973385289) (lf 1153049061915164752) (lf 5973385289) (lf 5973385289)) (lf 3244337)) (node (node (lf 11476770955) (lf 109963243618376) (lf 11476770955) (lf 11476770955)) (node (lf 1531963) (lf 1008922871206674508) (lf 1531963) (lf 1531963)) (lf 1153045214564909264) (lf 3391869)) (node (node (lf 936845489248256136) (lf 123157382692892) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 1026937276696404162) (lf 1062952875548573708) (lf 1026937276696404162) (lf 1026937276696404162)) (lf 7315742797) (lf 139651063988252)) (node (node (lf 999886538786652302) (lf 8265096195010743402526) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 44535523156041) (lf 17181573200) (lf 44535523156041) (lf 44535523156041)) (lf 17114816747) (lf 954876383787122766))) (node (node (node (lf 10000375941) (lf 1143993478645645328) (lf 10000375941) (lf 10000375941)) (node (lf 16040419471) (lf 109963242995784) (lf 16040419471) (lf 16040419471)) (lf 679963) (lf 3457357)) (node (node (lf 42334217805837) (lf 116561118691412) (lf 42334217805837) (lf 42334217805837)) (node (lf 106115557187757) (lf 1071986467847127148) (lf 106115557187757) (lf 106115557187757)) (lf 1597603) (lf 878288798419763216)) (node (node (lf 117110136316053) (lf 954873077803057180) (lf 117110136316053) (lf 117110136316053)) (node (lf 44535120437257) (lf 1153018271159943182) (lf 44535120437257) (lf 44535120437257)) (lf 17114718443) (lf 123156577935456)) (node (node (lf 125906229469349) (lf 116560313516116) (lf 125906229469349) (lf 125906229469349)) (node (lf 5436416017) (lf 1062952877159186468) (lf 5436416017) (lf 5436416017)) (lf 141304358985919) (lf 105563317993488))) (node (node (node (lf 13356032135) (lf 123155503644700) (lf 13356032135) (lf 13356032135)) (node (lf 11879653521) (lf 1144019870951653434) (lf 11879653521) (lf 11879653521)) (lf 6510321749) (lf 3408215)) (node (node (lf 9731956875) (lf 92369580179484) (lf 9731956875) (lf 9731956875)) (node (lf 17114341567) (lf 7010501413119470108680) (lf 17114341567) (lf 17114341567)) (lf 16040927463) (lf 107213927677996)) (node (node (lf 711652314142883974) (lf 954855490583167006) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 8560262142083443753096) (lf 129753781469226) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 1657385143260282928) (lf 116560313475156)) (node (node (lf 128104984289417) (lf 1008916278968844360) (lf 128104984289417) (lf 128104984289417)) (node (lf 1745107) (lf 8707800048277673082928) (lf 1745107) (lf 1745107)) (lf 3252619) (lf 756691608480759824))) (node (node (node (lf 92919001325701) (lf 12886278296) (lf 92919001325701) (lf 92919001325701)) (node (lf 99517816152213) (lf 954873085050912840) (lf 99517816152213) (lf 99517816152213)) (lf 1843423) (lf 3375473)) (node (node (lf 44531361898505) (lf 123156577386524) (lf 44531361898505) (lf 44531361898505)) (node (lf 140750441906352) (lf 107761535320076) (lf 140750441906352) (lf 140750441906352)) (lf 128108541313192) (lf 11275624476)) (node (node (lf 12550627475) (lf 1144013272002838558) (lf 12550627475) (lf 12550627475)) (node (lf 100344827939107644646129676) (lf 15839232108) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 134705544077493) (lf 13087801420)) (node (node (lf 8633913990596238000266) (lf 7600896322462261133356) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 729159) (lf 1071971073140834384) (lf 729159) (lf 729159)) (lf 3490077) (lf 1144006673993547792)))) (node (node (node (node (lf 1335435) (lf 7822257235954015617040) (lf 1335435) (lf 1335435)) (node (lf 8707709976289488486564) (lf 105565599989818) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 729161) (lf 1153055658985029712) (lf 729161) (lf 729161)) (lf 3547567)) (node (node (lf 13624270987) (lf 123157383151712) (lf 13624270987) (lf 13624270987)) (node (lf 11585104749883086422042) (lf 9371954912317672259668) (lf 11585104749883086422042) (lf 11585104749883086422042)) (lf 1990885) (lf 3506557)) (node (node (lf 10403094675) (lf 102259682131996) (lf 10403094675) (lf 10403094675)) (node (lf 1630279) (lf 8707800028486463782924) (lf 1630279) (lf 1630279)) (lf 7315497005) (lf 837759151492251678)) (node (node (lf 8191210140077751713934) (lf 837764099965665324) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 53331750412361) (lf 130857722298476) (lf 53331750412361) (lf 53331750412361)) (lf 1711434936395595868) (lf 1008922877850550356))) (node (node (node (lf 13221666949) (lf 9371900831738748370960) (lf 13221666949) (lf 13221666949)) (node (lf 855780697633505422) (lf 113261777895500) (lf 855780697633505422) (lf 855780697633505422)) (lf 104576584825608356753915930) (lf 3408207)) (node (node (lf 79174300680324) (lf 954873082366558280) (lf 79174300680324) (lf 79174300680324)) (node (lf 105565801365676) (lf 7010393326728413020168) (lf 105565801365676) (lf 105565801365676)) (lf 6778560549) (lf 837759150552727568)) (node (node (lf 954862087250813074) (lf 116553870311452) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 99135754527527676485877768) (lf 93469494558756) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 7449976937) (lf 878304193461829676)) (node (node (lf 8412526040113757855906) (lf 900822191330361402) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 123709085573265) (lf 1153018273038991402) (lf 123709085573265) (lf 123709085573265)) (lf 9445881521099733975230) (lf 954846693550620688))) (node (node (node (lf 9740205138888510980100) (lf 98966650945566) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 106114751766673) (lf 9371846811632964010042) (lf 106114751766673) (lf 106114751766673)) (lf 6241820749) (lf 3391835)) (node (node (lf 10671497359) (lf 105563719712796) (lf 10671497359) (lf 10671497359)) (node (lf 140200551866527) (lf 7674701293364533772296) (lf 140200551866527) (lf 140200551866527)) (lf 16040911047) (lf 107214867202106)) (node (node (lf 118757524684948) (lf 6862963501421172195358) (lf 118757524684948) (lf 118757524684948)) (node (lf 99740291179273090748661770) (lf 104465416306736) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 16577896691) (lf 139650057658494)) (node (node (lf 1044931881915957384) (lf 1008922876038611028) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 1744981) (lf 8707908134668730171440) (lf 1744981) (lf 1744981)) (lf 3211529) (lf 864777999537651728))) (node (node (node (lf 110511187435657) (lf 139649252262014) (lf 110511187435657) (lf 110511187435657)) (node (lf 134702859460757) (lf 116561118134348) (lf 134702859460757) (lf 134702859460757)) (lf 1843297) (lf 3506545)) (node (node (lf 44533509398541) (lf 105564659351580) (lf 44533509398541) (lf 44533509398541)) (node (lf 614467) (lf 6272631652368769122316) (lf 614467) (lf 614467)) (lf 7449960491) (lf 12080930844)) (node (node (lf 10478164980977407000588) (lf 7822257243650597011486) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 100949364644900102929465414) (lf 114361960628286) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 134705476960436) (lf 123158187999267)) (node (node (lf 59926672416811) (lf 900825490133680172) (lf 59926672416811) (lf 59926672416811)) (node (lf 581655) (lf 1099008064067895404) (lf 581655) (lf 581655)) (lf 3440927) (lf 7379472327789397770256)))) (node (node (node (node (lf 4630585349) (lf 105562780565520) (lf 4630585349) (lf 4630585349)) (node (lf 8707709976289488437388) (lf 1008908583192756282) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 15101272265) (lf 1153055660864077932) (lf 15101272265) (lf 15101272265)) (lf 3408201)) (node (node (lf 15944059559947) (lf 102264782553146) (lf 15944059559947) (lf 15944059559947)) (node (lf 138001528610987) (lf 2097235) (lf 138001528610987) (lf 138001528610987)) (lf 1990887) (lf 3408255)) (node (node (lf 46731190509587) (lf 109964048269340) (lf 46731190509587) (lf 46731190509587)) (node (lf 6912794631) (lf 1153051256375050252) (lf 6912794631) (lf 6912794631)) (lf 130307833233580) (lf 107212987531294)) (node (node (lf 1368227) (lf 927836092513239084) (lf 1368227) (lf 1368227)) (node (lf 53331750412305) (lf 17181818990) (lf 53331750412305) (lf 53331750412305)) (lf 1711434936395595868) (lf 1144037461594194016))) (node (node (node (lf 4764852231) (lf 94568200896540) (lf 4764852231) (lf 4764852231)) (node (lf 1071961176731336846) (lf 1008922876843917396) (lf 1071961176731336846) (lf 1071961176731336846)) (lf 1810587) (lf 3539279)) (node (node (lf 94567664820356) (lf 123155503644748) (lf 94567664820356) (lf 94567664820356)) (node (lf 4228341791) (lf 1152999579059339272) (lf 4228341791) (lf 4228341791)) (lf 15638241445) (lf 900827137522073616)) (node (node (lf 2080563207) (lf 1008922871206674460) (lf 2080563207) (lf 2080563207)) (node (lf 114912455598217) (lf 17181212708) (lf 114912455598217) (lf 114912455598217)) (lf 7449944113) (lf 1008913530458210348)) (node (node (lf 11342766215) (lf 109964049055816) (lf 11342766215) (lf 11342766215)) (node (lf 114912791167120) (lf 936852088397889584) (lf 114912791167120) (lf 114912791167120)) (lf 141304358772929) (lf 774698303697944592))) (node (node (node (lf 92918464454791) (lf 86871619764254) (lf 92918464454791) (lf 92918464454791)) (node (lf 7718002739) (lf 1144016568389828666) (lf 7718002739) (lf 7718002739)) (lf 6241755165) (lf 3408225)) (node (node (lf 10671480967) (lf 954849988058529820) (lf 10671480967) (lf 10671480967)) (node (lf 141300197744829) (lf 78074720927756) (lf 141300197744829) (lf 141300197744829)) (lf 1908841) (lf 13087473740)) (node (node (lf 1269787) (lf 9371720695450234617886) (lf 1269787) (lf 1269787)) (node (lf 59928551710789) (lf 134152230699056) (lf 59928551710789) (lf 59928551710789)) (lf 9224480056519836713138) (lf 900827140340645946)) (node (node (lf 10994736881380184383522) (lf 105565197271084) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 102762974726248130400632852) (lf 9003074054247129382960) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 3375377) (lf 8264852992934283558928))) (node (node (node (lf 7379454313395251101828) (lf 900814493675225132) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 1098981675319574676) (lf 1008919579114340430) (lf 1098981675319574676) (lf 1098981675319574676)) (lf 1585320401457348688) (lf 3408249)) (node (node (lf 79724190736521) (lf 954857684640038940) (lf 79724190736521) (lf 79724190736521)) (node (lf 1613893) (lf 6494019602851450667020) (lf 1613893) (lf 1613893)) (lf 15906726091) (lf 12886237212)) (node (node (lf 1279072873654419468) (lf 105563720089630) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 131405532717199) (lf 17181425726) (lf 131405532717199) (lf 131405532717199)) (lf 958569) (lf 109964249628744)) (node (node (lf 26941055082509) (lf 900814488574951468) (lf 26941055082509) (lf 26941055082509)) (node (lf 1777815) (lf 7674728344649111994430) (lf 1777815) (lf 1777815)) (lf 3178789) (lf 8264916043329066860560))))))
set_option maxRecDepth 524288 in
private def p23465 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x341632486968c3f187c3154d0382c205e2680c58508c2166a639c46718e531d6239859118e9034e06680d3003911f6233847c99ff16244cb4c5788de315a67ec67f0b0132fe0ce8cbe99f704746544cf9823a055a310c6830c4117c630b85f099ef051c03b815499eb0584614469b8d3a1a6c660c58b1981327622a858b02c60b0c64e83f1054533be23a8cee99e702741b64cf188ea10fc677c2d9032133b620a845519310f761e383dc99d70c6419b4cd188be33422f5c45b0bd5174e001865b0ba530a623682c5185133a61e3811d07bd17a632f86910bd205ea673c11d19cb02740bb4ce3880a0552670c0db18691926333864899bf11bc210848a8bc7185c2f146358d3a18d2659c46f19653376648866e99b710d4213817899b302a41ca80fc8ce719d43394ca785ae11cc62b43e9879e0fa2347cca70d1d335e16182a388d60a8a66accd304fe15b42b784b099a704c4094801c99a302a40bb464388b2190a667c5e702f5329e348867e994b17bc33386968c8716141e384110ad2190a151c2a30309309e20e815693470f1c2b483de934304740bc499f8182329a4cec0771889190e1ef86430c921a44333867f0d3e1a5c2c085a50a6e165a4cdc06900ba00724ccc5891909265e233841508a631ca309c6910c2514be29789948c9b1a7432683f8932b15e42bd84b0928b10d464648e38d4618ee33a863a90d3309c219817a8fc7238c4cf8945133621a44cc840b07fa05040b0846d08aa11f432e869d0be630a40c182bd058a0afc4d189970b2232944ca87e29337238c0b08999199e268465c89a30b7e266c3f1899d017602a457a4cb988da0b1465c4ccf91c626640b0846d082a115423e865d0d3a17cc61482bd057e265c4ca87e319062672665c0a915e1265612882e5055a2652647c41508aa11f24cdc46f091e0ee44ce852109de266c28984e51835267e471899f191e21a64d0842110d133062358cc0991f102c1ff846708aa266465e8c8e9933119c2c582c11931267e23a88e3133e268c4cc82d11996267c4d18467082a11546678c8f932e11f432f86910d1e16246474ccf85a211d46674cc988ea164416b8c2d080e17242db499f933233243f1858519a21a7434d899e99a311842f38cd1132e058c0bd80a91339334623a82c9199f315c4344ccd88d616142d34ccb934216fc245843d087e16dc2038190999311842c2846b1992265c16085a70d361a743468c8f991e1672664c47502da0b2406b8192985b11d416b8c2c87d304bc1f44cc7813a03f223cc413075611e2662c5851919267e23a846b0b4e169415e82c10a5a265c4cf816d01c2064a661c2cd05d1330616085a6997f12fc0db4cbd88ea32f265cc585197230a265ec2c91859318e1e78c628bfb185c2fe4cbb8a26307a64bc69d192d32e614c8c8c996f1a44347859c996b11d4659c2d318ad32c623982d1032211242db4c9b993617ca657c58f0b1a12c2656c02f0266005405e455f87a616342af4cab88e6164416b85bc99530f3c1f44ca7813a04221f2c3cf07c919963338664810b058c0bc4083810600140424ca588e603144cf82d50a6616f2651c52f0a6212c22f5c3c70bd532862c4859a993f119c615865d0d3a17cc6144c9d88d6326264dc69d0cb9325e2358c96993311f432e869d192f1a6c2d34c9582d603340c74c7998f2190a649c65d19231a7434d4c8f8a262672646c46b058a169a645c32306993226348868e990f197c6154c858c92199c34b859a990702ec2908c81815231fe2898af08c3f1a4430f4c7d987630aa322c6830c8931ee3478c798d221a7a63bc46b0b0a31bc34786910d3e169a63ac2d50b6d17ae1ef86450d0617ac0bc4c738b3611f461dcc3b0d1d17ee33385fa98e31a442f44c6f8b0a166a636c5f30d3a179a62bc147185913762378c56834b05ac0c84025804a069226dc4dd09b61022027c19f09ba013a635c02f017931a620283468a3f12e428f4c678342023c10581ee817f130429140bb8176001c05f4c65898e15ca27bc4f7010e0782631c46307d10c1e1798365060d3096192801c8c37068c61245e5897213b22e8c4bb09d9013e02781c282e305c40b7801c8b97172c00144d7833a00d413981bc862b0be418a4123809e1022089c1130c3617442f28122899f133c276404b85f6012c1c084d7064d318628d8c5f89fa13fc22546078d16181a62ec2f90072132c18946058d12181262dc5010a3d31660ce8039099606e2300c67b0c0119ae285809b03dd173e2e7866b0921315e23184190911149610985218a4212542924c558d3a17ca629c4bd09d531460eb81d1097e13aa627c09b089531362ad84bb0ae1188e33a8622989711bc20f83b9091113c6272885c89df13c424984ee989311bc1e78419081114166188197069f05ac00e4349869e0fec1a445038a0a140c2254c4788460562622c42302b5310e32f8c418d22190a61fc45502ee11ec61ec5e918771a4432f463d86a60da22eac5d50c7930e60978158986f078c123823c986b0c8c23783b3070930ce2c885b88547169c14cc5fb0cce1a920aec1630525054e0ae83ff02a5026614c809903dd0a861518449054130c60a58169032d30be25d84ea985b05b40c84c2b88ce1034227847c985305040c24c2788a20e9c1b44091811a02442254c258232099a611c02f016d) (q (ReplayFast.packedGroup 6 0x15c26e2c44f08f5370e62a8d7a9b83101c0cb4d79857e059432e8c551a3100c601881bc9a9f139c27484b09a9b06fc0e84d1d8b220a9266bc5850b2e160429b85a4999f03146bc837a93fb07b415340fb818a03ea4fcc0c5030527de12682e690fb144c47d464790fa191c4fb812f057627e4289852116dd27ee0b0818493ef191c667846310fa10841f38ca9098e1f8c0a9865900f60c4a4efc32708111fd60a08cd68c8f277c4fe87f50fc60474667887d0256191c4fd8d1d13ee0c444fc83010a2614845c24d1d88420ecc03d8323068e35341a6464793f20d4c68e84110c8d34761c989f88c8f115c32389f70a263472323c45710fa333c210807b188a1014289856907be191c620862f0cfe0d9c6a7858095df1a342cb48f78c621a92343c68707b51fd64fc89fd10fa23dc3f1815300ea01ec03787f5017627dc18880a906022bba6dfc5890c9d36a631083f9066e04f46d440dd82d603740c74dbd87be1a1e6208cfc8c3b18743434dbb828233141fc86a09a5b105c6964db98bce36de62a86351afb35f40c14cd999b214ec1b64db5897630bc24f85728c2b05040c142938526185434c4db3987a11f26d8c5590ae536be04580b49b5b16442de4dab88060d326d4c05302b5369e19183829b4b15842c04da388620db26b2c5131aca0d9a6d0c6970cca11fa6cfc3530c9d367620381568cf30c6433c4d1f9a3e0f7a6cdc1971b33037406f801c9b2f08d40874d958cc2364e328858089eb13d43274d91837e01426c7cc9b08f5363603a81529b1701d40ad4d8986fa03b42a84ce387f6338a6c3c6511a5d36162658314989b09ec62682849b07101c0ad4d818c76198a6bfc14702b535f61fb837884570e4433c41eb845607ac0e881ad003935ee15f81651a3135e621981829aef32446af4d75808a074a6b9c2ff0ac20f926b8c40307150da617f83689adf34142cb4d6d86ee238c2d24d6b8cb207626b4c4070321359e1b68d658862165a6b1c36d1ac318bc2f64d5f8b0a35426aac5131aa9357603e80110265356e16c8d598b2216da6abc0bb1aab02a458f4d538c7617e2674c56119d1354629685a49a9f0bfc26f834a9a9b13a418a4d4b86ee10c42d24d4983d60a9a614c07306160d1a4a2cc551922251461446578832195a6a3c69f19121a226a2c63b06f5350e2c285a48b9b0f1c1a68349062e0bfc2e68c4107b535060b681969a7f00a403e4d3d802a04ca69dc4bb185e34e624f85709a6f17dc31c865499f7162c2d345038ac233ea1bfc50306fe0d7269ac301188534ce18c83789a6300b41884d2f8ad234b627285809a5708d42de4d29811602f2693c0db070d349606d810e9887113c2b48c2b18860f6a691c45508fa058432e8c550305348664885a49a3f310432f847c9a3b0c041ee83671a3718bc32346778cbe11ea2eac3770a96175433b499f86f2267c1b6461f866a187c1b34ccf999e27e2689c14b0039333e29085c91a1d323e223838a987f144c2a74577898e0c4a2bac577092e15d261cc3190d3b0d4c1bc469188660de22e9c44f0ad211ec62183de8923174c248468b897a0c4a344c46119411a0e04780bc8d03141c0f7467b8072132c0de467986a60dda33ac36708621672336c0370625199e29683768b97172c2eb465b8ac2165a32cc029005a0f9a32bc463090d19562348d128ca71074667450588ea141230bc467187d12de20a8c98804b12dc01244b588ce323a183c4b5060d120620e8c38830f11b40c3430588ce12020f0c19b03c107760cd81dc83bf066c0ef42f385e60c121bcc46906f10f7e1e383de87b70f1c1ed447f88ce11fa2d3c46b0b4d062e236818a830711b40c1418988da06222d2c46b0b4916ae23585aa86fb11a41be437788d20dda1bdc46906f5185630b8614886f199c21b461d8cce18722f7c6670bdd18963338624800719ec00145d98cf617622e5c68b0b9518be33a862e8c1b19d430645e18cea17822aac6830aa90fe634183f88ca31a0c34046278d22189a315c6910c55193e34e864e8c231a7430843578cb60d5a2eec65b0bb9176e32d85da86431a2419045558cf21552248c66d092110de32c84368c9f195421b46278cae10da1fcc65107f1187632983f88b9b193c1fc43578c4e0d5a190c61d0641000e2e6800299af162c0b28cd688f3119c23c4d1982820616236818488f7119c23d4d17828e06422d4c46b0b5133de2118cf6834b11d40d244f7833613da619c473186506f60ce81bc837706740dd430f85f20c3a04cc1a10131046e1ea811a836f06740db41b9833a06e20dac19d0369070e0cf81c2891b11bc246448b88de122a244c46f0911121e237848687db0f3c1f643e7879e0f9a1f5c3cf07d50d7617e835c86230be4188431385f20c4a1c2c4710709123e237848e864f0bec19341ef834207ba1c3c471070d0e0e2388382871311c41c4438b88e20e2a2dec4730b7916d623985b48b7311cc2dc4269834609a2133c1a304cd09960d18264832b11d40ca418f88ea063a0c8c4750321064e23a81928b6f11cc2db45bb88e616ea2afc5790abd19ae0d0866a986311d46184d15828a05520cbc475032d344e0c1843306f134462908d0f8a262e6a686c47106461022667c15702b6049c4cd4c9588ea32522f9c5f30d3a333a685c461010934260b08cb89a0f1a5c318c6670c61) (ReplayFast.packedGroup 6 0x155620d8c2886af103462143218796155217ac2f706ad06d617a832082a3010c0a84199805606d2012c19900490c1e01083068c8711ac3214cbd828e32f2768c4191da137be13c8dee86ff097414b81db043609ac10c437788f20eac33186730aa50ce61cb831906ed025e225809706fd0c9e0238339064d3b1e76382849dff0e9c1b88ed31b893bf60b6818e9d530d4c7544efb876a0d6a77cc25102213b9e17c82fb0942126420d8ee69def0b1c1724ef58ad21d42779c4a1093213b2642c40d19091ce628985150e713bc634f8c890b2d23de1c988f69ddf0af41724eed8832118c1f24eeb85fa0bec1db80db07093ba617c82fb0942126420f83b91dcf0d141a3807909d93b9612b8ee385660bba770c2cf05d93b7e17c84ab093210741f383e5025e15ca76ecd050b3135be2b48d6e9db701ec76b4c0d98162f3429d8c0c9db3139436e4ed785f20bec211834a9dab38cc622429d853a112a769c62f0cc50d6e17c82fb00ee108c1a340d181a20d6c1c24d6f88b235bc1ef4c3f875230fa768c46307cd3b3e05380a912b53b3615881e3036608522a7c2430a9d16662cc84270b41153e28a854e8ba710542e94ecb997227d230ac0c50c2925164a2847e9d930a142608ec784f6156c2b84ec59bc22722761c0331d83130c18a4ebf80be353275ec569138911c6238846f07813aee0d081ef094e007275cc5d90c113ade25f81cd0c0700ac0dc41c7838e3ada2edc5db0c053ace48c82c112813a661a985851d313ac67598eb1130d3ade26a85ab808a070a14cc2990b553a2e0d181bf1d1612ac00e4eb5882629ba759c2c5058225c2758c2bf149d17fe07280b683bf077c2ff4eaf82c211540bb4dc5881a3712756c5e908fd3aae2ec860e82a305446f84e1f859a387a2cfc589057e11840b08d190bea31c43098c8902f60a540fe859e9d530c641cb83789d4f10840ab45b584a20b92119c4070b6a08cc2db4ea58ab6099a72dc02701fe396a751c4fb0a353a861c1838b02060f12747c04302a23a3a07dc39501f53a7e08b809300393a7620983049d37105c2728d929d330e742968e978b4a1a8c352863b0cca0ddc1f7847a9d2b2c145d4820517850d0601684bd06820c4a4e7c4e5139d3a4e27289a89d23002405b4e8f80520202746c2851d1704641344e799d1639e458081fb15f539e60fe8e789d172c3c5d781f917713a26003801502693a1e002801102693a1600c800d01793a0e3f988f5015227b2740c17308951e0e12982e68eff1e0c1d583a50efd1e0e3c183990f2139fe6bd872285d7094417541b7899206da73dce7b1cfb02bc05388149cf71f0c05589169cf308145d24e779b1e060a33bcc710ced39d65cd81fd16a539ce0378063003906d60e481b49ce3005409c4e6f801600344ca4e6d88be02bc0be417f88c61064245417582ea10a40bf4e6b88a639a620a847c9ccf0dec212847a9ccb114423d4e6385a2034a730c451074a11ea72fc0bb15e939760198e5b811602da434c65f0c5631c422a88689cb3023c05b4e57806a00e41f34de1828210541628de10c0b251423e41df8c0a077a72ac5150a2627826f3cde70cbd30de2998c369ca717e431d85f708da031418c83f908560de2728c533186535ce22e8d729c9f06542238405071535ce2c285130832118c26e838d06a6357c34f862b19120d9c6b9859691ef0d4c296836d11ee1692726c4c10ae5392e20c84631c930f9465480370265391e21e843f054d39160f182169c87125c252851a9c83145471fc52117350d3e017803307cd034e71880d3029b38c40ca8193029a0d3a71ec9950b7538ee06780d5003901ae035805f003938e61218b5a8a5f16dc29785b89c6f165c0558da29c6b05b40c94e3387fe10141a544c7898e0d2a718c1690296064268fc44f1a3d38be16481929c5b052c65e4e2b82d2112a714c35306f5389e0f182a09c4b11142dc4e2382de099a710c55d04cd344e0a68d128ccf0e8c1a983190ccd387e06b81929c3b0edc24648b78822105c45b4e158b7e385270dc2cd1c33035c0ca4e159c2a122c1fe83ff1961385e20f83b90699385621f843d05a235a416885b6906711ac23488329c270b340ca4e11883e0ee42474e0f8ad22e82706c4e51729377e1578dde9c13144c7044e0b8152117c0bd4e098b121672703c0e10325187623483190c3938162df8ba09c070d742254437886e1a5a642c4590ad232141ef4e018b1e16f26ffc5190b3937f61ff848a9bf7114c25b4df98ad228fa6f9cdf31bf637e45d94dfb83e607fc5804df983f22c126f9cba91be62e926fbc1f304022ee26fac1fb178537ce0fa8afa9be304540a74def806a37b626481bc9bd7105420888c889a3134c26884089bd3113c1ef4de78c560db26f2c19b03e6009264bcc9708f50f7618083dc9bc7341463741dd810e07726f0c429084e0a8a6efc2c703c60a9a6eec253043d2c8e20f848a8d371a6c3464adf82c611840bd4abb95be2aec0798b229bb70ec423f4d0388aa340a6eccdcd068917ce2f98cf4962b0c0458a4dd78b0a0b0c3448c7b0b4d325e64b865c827731c464341378276002409b4617874e02a430b4dd58ad2166a6e9c6891ba332242fa4dc39b86179a30cc06700390bce30c82f29b9f10ec2434945928a19726e6c02d0629372e17e844a9b9315a44cb4dc78992))) (q (ReplayFast.packedGroup 6 0x34645cd889b057a14842c88c750a5e3f141fe9017898613041f250159cf622ca31fc845120e016447445fd8c7e17f40c1501380a633aa808c24b0211403e0d38255043d403665c8a829ac340247f58d61155d402e0d381e30562085a804c4610a323fac803cca50b39401678d8214a007144c8018f591735400e28984e517363e645ca50018ac20faa7e7c65f18e2058423685891f9e2b7a1b4c35306d134d64928d35123d3ffe060810c9c1b13bc7064a5187560e745284ffd880a3c5a7f7c49b033a12b47f74c79999a31e47b04ffb8a2a2fda7fcc6970cca39aa7fbce3b02113fd62b48cfe9fe71a5c33284788a9b19cc2a64ff18ad21a1a6b2c45d1ac93fbe2b88280908f13944234d9d82de3672617c06f0256054a268c4d1185d3fae22f8fea9fdb10ec61a4feb815e05ea7f4c2d51f8b0ac47e24fe79f3238327e7c65d0cbe32247e74fe59ba23282670c43b19c13f8e16a8e269fc3029c0bd4fdf8a2615a45cd8f491741389e1588e269fbb0d3c05b4f9f86ce3e7c2cb430b861619641a78e5700753f6e289846101520ea40bd8da38bda17c431786991b4519e61c786789fb304747b0c4591ec11a3e3478598939713944e54fd7877213727eac42109113f4e229847c9fa31a643444fcf88ba193c1b1859c9f9b0ad45ba4c6587ce3194654467588ba19d27e5cca502f51896289841709ca18942cc4fc98ce61a526dcc0c506a636e40bd4fc78ad22dca6b1c0a91ac6382a7e2c1e31c8d1a761c8869c9f8708a410c49cd89ca27327e0c4e5137d3cae1808f2a8d0f115c18084e50d0d3cae208845707b507ae2c882d51b5a0a9c11181ea8a17142c2254ec7961a2b4c0738b2e989f03141a98c4e898f108c03d81a719c63b1c1428c4d098d0d4662a814102ca0afc6df818b06a23caa187c4c3061d1a1e20b86869bff11746ff4fbf88221a1a6d2c4df1b493ebe1d480ab1f5e3e9a7dec51715e13ede20f83b3090d33ce10b82150a1a33ca627c1891aa63eda285c591189e0a9c1aec50b06b918f61ca863c9f770c6430f4f059e0a16627dccdd11af53ede1ca83788c4b0c641a983a30d1a1a5c34a86350c621894339837906da33ac2a980c1013a014c12081089f6b10646314fb3883e0c8c1d98346984b0bec6124fb18ad21fb26b3c62b1912359a7d7c0fd0bc618ca7d6c419069e15da7d5c0ab163d37661d98323083e37646454fa989ca288a7d3c3a91e593e9628b836c9f470fcc3134fa186a62bba7cfc2ff0ac23bb27cec5c302fd3e6e2c28589149d3e6625c84ea9e6711747994f978b9216da7cac49b095a15ca149c29319413e4e24c84ab0ae53d662498f589f231284255857d1e3d3e3e24c84a109d53e3626884ea948315a45204f8b9caa2e427c4c49b0946067c0ce84eb03a53e1e11381d29f0b01bc0a94d85867e0cf40ec8039807236127c1c495093a13b27c0c03503753dfe1da8d249efb069c1424e8d9d1a09f27bdc2cf0b813de662e8eec9eef155c2b984930af91a2e3458db51dd915de20c8c630aee3b427bac33f0cb20c4a7b9c5171ee3090c0558b0a8cd719ac2254f6f833a068410a437183b2353c7b3436b86d610941b84f6d857e0b145344f6b81aa06fc11d4f69834e08527b3c1d903a2135461745118b7e0b2c288848a9e6316fc7984f6585de0b9416585c09bbb069c6ee468b867a1a2a7b1c0e903050a9608c82a49ec310444d14f5f849a0b927aec5010a353d6e25c84eb1eb3127428d4f578ab216527aac495094a15ca7a9c0c506f139367218e4c9ea315642ca84951b613bc62c28ef09e9f144c5cc4f2f8b7e3cba7a6c495094a15c27a5c03306293d267218f3c95df16246df8aee9de33bc46664f4784920b926dfc46d1b7d3d161c88e649e87158413e41e983d20a9a7a0c4c903753cfe1af869e9e7b13042b84be9859e2fa279dc1e304713ce61658c329e6f085c05c4d759aea076279ac56914393cce2c48dfe9aeb35d403e4f3185960ba267dc2c319f53cbe16782e89ab30b2c6ac4f2d8a3202ac1b64f2b81820e2a288c3fd1ab1034619180d086bf3224620845d082215a41ed835f0a210f162648572870f0e1c1c58323078938067518e010a35313e2398591189e0a9a794c24905cd3c9e28c859886bf0d7c2cb4e37991218ac22e85191c6d3c960ce827a80e701cc0d681d0835f06bc1424f238cb20552645c41f0766322a790c353018a060c6a983789b471674557c4271b45186620f83b306460d141a6802d0c312ab62b48a2895432a84556853f155d3c7e17d83d108113c7622884789e3702c4059801c9a2b10740938d149b3b098408dc145023536461fe8d9c80a305240284325864a364278cc0771de63b5a78bc34d068e3c5625e831498eb172463a4511878e115c313405b8e121c2c00e4059825e3632000c0590002016a181c3a30a220c0c1b345a98a5a16a44718e289b7f05946df4d6f882235ba789c28504f6156c1344f1180f6054a787c2d31c6937f60c98195087e37f2786c58b0a5a35b2785c57904cd175628984e507460d4c18c85d49e1315a463b4f07883e0ecc2444f059a0a0f6a781c0db0a660e22780c3b709120fec1ff8385088e063a1eec45707b93a0e251819f034212a429a82389cf711543024e099cf63a0a6fac45d1c1134d62098d348f070acc3c14c438296063a614c1f31be9) (q (ReplayFast.packedGroup 6 0x58420a84551ced365603b8257021234540a9812d1c75173620a85cc984b1054691474f855e3d923a5c07702a51ace1a983910a26379c23f404185a2168c7c286b3008210542308d91023a11f43a4cc3d1a151ace02083fd028e0b440c886f70df2414a1c0c41509ca365423c404185a2168c0208f8480970c6c7e7404180960b4467f8569008226ba025c14705a2064422485bd088610fc0d28e311c2a11d420e8f2308120e040258c250ea61bdc3a58e1b082a0e7435986770e9101060a381a51c6206443a780411dea33fa3a7cff50e9d0106224905307fa16f411a9055003a04e40208152a0ab01bc0a98035044a07427c2d055028e064421f8e310eaa1d4c4878d991e4637e451f86890d2e19247b0811d1f0a26c282ac1470322385421087570eb2414e0ad8157008200a474f41bb805612fc0dd4bdb9b1a01d426b81d097ab414c5ed853d17a9414e2a0853f181d384e0a38e129e4710740968f229f03051c70d4e9582ca050415f818a8cef1174054867715bd370613c8f8095f73a5457d450b85ae05b42c884730a15025e04b8dc087d310741f4430b88360c2a284c50903dd1a3e2f3868d1a161a2408e868ea0a330ac61d8688a09f16fc0bf4e95a09e3a540ff8b0ea09f08141008b0495f72ebc57d8e9493bf136c4ef504d84920abc172504b828e31127fbc63518aa3fda824c451074e11fa823c46908a2367a780c1170265336603d8c8a86eb0fcc1ba86268bf30364780843b087e0e14202818e8bc30d4c1ca80c508be02a40b0818306f617d42fc862b0bc23362822c1470329326e6bd8c9b1cd5371e6e3827ea0870af464f503d88aa11f2814c5bf05d140866b6842b1b51332e05d8cca9ea718d462a90209ccf17e4733863b07de0df2745c45308fd10961cf83f787ee1974212432588a6409a033c067064937a62068de89ca7103481443dd881e0f72621c169188536a620b8da89b130e846c44d87881e361a6ddc1191d1535c61cd8e529aa711ac6dd45bb9ae216ea2fecc9119f50a8e0a082a2884b03141cf903d060a10a421283ef030e354c7a9437b818a17f41bd50418a663afa667c0c5073e40f423f82bd0cba16f462a86350a4e333a81fc3b1128940f61cf847f07ee197275fc2d51b592bee1018afa965b16142ce4ae395c603cc59643d387aa0f4c1334691849e3afa1fbc63518aa03140c4c189030e0fdc348503b80f640e2319c3b50c6503461da80d0a073108c7198158a06f31340ec4dcb848e07621e8c3d11b95371e6e3827aa06b0ec41825033903a0e7c536503187560ec440e502f89ca152a816c3ad072e208232ac0c5073e1952792c1a31e49311e0328c46a05730ec2ce5029889e0f6a813c589204b14542ce4051837e0142811c07b188d35f61cf80c50c6a315421a84311af9407e0d38216999f407c1cf8ccea0430314667901f87ee0df280ec5152037090c2a9501985aa14ba80ac3531fef03146be4e678bf2315431d865d1ccd173622a85cd08f53abe1278ff686ef13941bb4db388aa36cc7574e4584963912801c1611a313c5e2028f17006e0d1a6c1c3fd1b0535260b88d4900393ff60a2812502a93f7e65483ed083631727e7c31d09213f361d583a514d53f160fd8b489f773c6c0844f03840a2d6a76ec11d1b2136760928d9c9c2f06a40b84d358496078c11b4c63884604b418549a3934232a2347c5611f691a2e2e38b748c670c8c78146258346068415045cd8cbe31c4681423388da08cc3128633115629dc1e385690822173453584e50282160433e8c910c9a331418b831914f629d41db8f028b9b15a422c85cc8c6708cc34586330ad21a3c34389a28d1f15a422e85cd80ee0ee420883c7084211b40a085cd0d1e137c69a49a38c6610442b4868b08ba144c4df8d8d023a3b744d146338d161894119892518c629bc51483a30a2605843b98775084211744e28075185e36340ad811d024a052400e8e17076e29f41a9824f019e042404e80b106da191c31985f11cd9385e12780cf021d318e3128a290d1601dc11983b9084218946318c2f1c1b3ff44ce4c638c4a271254fc0af162d1a3e03b858109be26742028e168d1708cc22e862508da22bc2b484110a261a1c454841f0772050434584df0b9a01e4437468b882215a434785808c4b18944558a2500b22702312c2330c4a13741c683b9076e2a7c7dd8a230a261394631812d0d163832631c41918c636d47064fbb89ba0ee41c68059025e3b4417f89bf1d3618b43498d649c1b2e4c7268b908c4b13741c683b9076e2a7c22e88a90c4a22b254fc45d083215846318eed05fe38340978a23153e289a706c45d115222b454fc513082e13941a98fba846708cc54f8a79150215a42e48fcc9a6b3efc33e82ff0c9a0c5c1a34a9f846610542298e0d153e29dc7e9865f1882268c08e8d8d13812a7e1198e0d0b92105469a81611fa62a7c7e78fc51f9a15a48068a4b18ea101c4ce4fc59fbe3f127e6cba11e92343a7e2d00314dd34d64928d3500ee0e942e9811d02a538362e488ab1fbe22ba31fc23d0092070a119c63f0b9238347e68a2b02c210547e9865d18aa223420e8e7b1a320a2c5168b43134e16441198d8a9c1b38344588059138d383631f85c9082a3f1402c812f02a601dc70689be9f8b3f4c32e8c550b922a7c0b086db0db222ac80a85131f9e) (ReplayFast.packedGroup 6 0x7f45cc8b8516660f641cb80ab11792d360298153169e2cc45a88b4b06ca0f6445e480b95d2072c26281f110163dea262cf4304ea15d20e5cae903e2072c7968f4304ea39d417182ba83972ba471381f1006a2d347988f43098a06e40e58b6d0afe2dca798c4d7097e13147a54b4d83e207f47988b5109ae12fc5a64e2795d207c42908e271ef73d2c0fe8b4d16a13d2e5cc857f17213d0e5b78f3183fa2d22713c1cb09de31647134b95974215fc5ca4b4d8afe2d32574cae91e5b07c42904f1983e202ea784c32900f92ba60f88b4501762ba26f6c2751bd92d16784820303fa2d12784cb4f03ea2d6a574caeb15e207dc57445059b32141277dcc2f00393ab662c83ea9b9f11540b180a71d5918de20f83b31b9e369a0c4c6370bea06225b4cb5705c62da276bc25900ea04221bec31907360df276ac3531e59201e81d8806810b11540424d1f8ad2347a755c0d701a60d3c32c81089a0f341c2ce4ea584ae0b926ffcfeb086a37fa0c9c0c1032538960b6844a8b7738942dd40fb815216a42ef80fa861704c41854e778b922dd2722c2b31e8d38ce00780b69c4f106c1f54e0788be02a431e4df78b821f226f4cca51a01379e62a89fa9b830b343884dbd884204bc30381529b730af46cac25105d9361603781589a2b0a84153816f1d492b3e0a38ace99e3058405483951b7132de2d485e6988b14cc2dc4c3f855a3cc261dc07502b130a606b8f0e97d3100c1a34711828e1c425e4c4c91b812ede0b6859105ae0a9a5d7c4b90a352eae16c80e10b7a1114224838b080a065a5d4c4591e112e9603d8c44974707640eb81ad037e3522597c08d016d2c362ba8b72960f088c1554add8c8e090c3f44ac395d6039c56149f783fa2e8a41bcf4d017d16c62d8823e906b15a41cb48318ad225aa415c82b1bee30a45d9482b97522ebc0fb8ba4905315a434488239a0a3d8240bc16b031d202e0e58cbe8ffb019403881e9803a05c40f447dd828e3bf2362c52d0b0a30fc690866e872f202c1cb8823058e208c3628397055a0ba23e4c2ad058e27da3dbc06f025606b481b46c58f92208c36288350b7e20dc2c283970f6e32f43ee8cc50d3e32243f684e90ff91fb623090248d8b1f241cb882310160ab43f684150f6e32f43ee8e7b106e0b2c7af46c3874a11fa1cbc7c90d861a7c6448397106e205c2c584610b3a144c41546c3872e20dc6608816881731ec6fa43979046202c20582b3072e20d42df88171c2a1f7415f8be91045102e3fe88170b121f240b1900910550e5e40b8453072e1ff47fc9026872f208c40582b3072e094c3f64397872e0b944114397872e20dc1678822872f205c160858b10461b1436187c9193a11543ee87b7059a051c68b819520a6038420584231062325c1cb882895b730ec7324ad384920dfa0aec58902b92b46344811d04ba15841404acf99e2337a55bc21b04e60862388c4210ddf4114829819085271624149466782920194622460f8cca12d2303c4630cb215da300c3911cca411c32e45f98842123a2eecb6905222d22204c4bd1e95013e02781c3009a102227bc2c71c4d032e05a808d031d021e04384f70196177430545db9cba396c1a345d9859a381a2ebc11d1bd1173628984610b0a199c65b86368b5318d462a8161202916861db85f8889f054c7ba84dc82e7006400680b8819f0e4c2d44025822e05ca000c44f004a000403b8257188a054c0a28149023a033c78c8f1b021204441dc8e3b025600dc71984df1bf2243c2308245147d13a6163904c848b10446de40cf80ee095c0008c45029205146c1844f004a16840848111019e0ee46c28e3309d209140d381a90eaa00722d0c07702a6095c000811d188a05240a2844f004a02cc0588f1b02723ba476b870d0f160acc0d3879709be117c17281d108220b1c6dd8f431b79113e000807704ae11dc6228153028a113c059813905663b947bd82e4889f113c03b82570002054c62281451b0611dc08481111b0a38cc27485a1048b0744118822905da091410c45a1834e06a409c444f80ee00040128f19133a05240a28f1b089e051c09e85a0889f113c2288455126d168620a825702220e3423d85cd02220e3420a847b0cbe32244a784a30ad216822e6c2570212030423b8c2504ae0424060865d18aa3a543a788e68b6737d41a983c7086d128e289894c86b70abc72242459c021702012c00100ee095c24d84a30016084418a807709da3b52000c07704ae00041088fd7004a1cba108c19d033e0742012cf81000201dc12b819d033e128c24d8423188a054c0e88405023a13b41a6838d0e22173437740019fae01dc1948d150932129c1ad8f191df60164622904b027a3b7c28d843d089a1d5412b838d0002027408480c10e2a379c37c400184ae1d3c0a9811d071a0be40128001048a39dc10842458df60afc37642119a0605f40b18718804b129c250825703e203942e0853515b62c3408085d68003360c12b81f101ca3b8416785bd004a2c1c55b82451d560002012c25703e203942d985b50422176c122860f0c0217640008acf004a2b522edcad117922eac00085db0049175e25384a103e2170429a82ef04162b6c5698bb717c200042eb860709ee2cba56dc2450c1e17640008add0a762b6a68ac0771a2a365478d8149133939de638865f08fd1ace22e86b29bcf)))) (q (q (ReplayFast.packedGroup 6 0x1e3417c8cef166e33c42fa8c891bea1e22678c3051c2a39fa677c16305f22cdc23084690f3a1fdc3c4478d88b20f5c2558499060a15c437085690f1a38142b486e1094e128429a870f0a5a2e723c6c5690b120f5c25584990ae20f1c0b18689086e1a346488d511c0a1e3254ec5690f2d2a6e370870d02c6129c24c878b08be146c2898a9d086d1fee234858b0ff5180663d859c86cb3224638845502c6162456f86010b3a0d9454d47298e5233ae1688d169997031419886be996f15a43724c938ad21e72640c6e1094e12845d085bf0a6a2e74296875898ff15a43c74771828e1dc262cc14713392e1626f8eda966f3b44776811d0ac21e4e2308d0b0be21a6465047859cc2360433c477185b2386221bc58908d20d4c21b4729828e3e42182c3050e511d1e2b48774860b1b8436d87850ef610541ce83050dc21dc435e86db0f0a1dec1ce8147082a01d4229847b0cbe322419287470c8e2e9412a81a71f1e0762182c71b1af20c123c8ced11bde3bb23b8c7710db61e163818785173216243ba856908c210443c7c59b191233f23b8c6e107421dec38187710db51e1626f84e51db61db23b8c41508aa11ec32f8c890ee21d1a3c0c3a1082e139418c8b368ee30be43448ff50ac2189c3ba45e9814e17a23b1c24905d91d363ac8cb90e291cee6c789fa8e5709447704721859a345a370c6e10ee11c1e20e83e687a311d40b683d08dc31d8c17c87930f22119c20a8c7f0cba197c3308c410ca21c1c3c783c70ad2316472986e1197a1c840a085810c9a1cac26f832b20761e02383c74d0dc21d8c1568c7f0cbe31c432e8c910e0e32f476f872102c22e143c282cb1fd6391c0f1873a98ff1c1c3c984b50f2131663c98791082a047468f4c3d882a347a3c9c7070dc21d8c65e872102c21d3461f8cb90f252e163c98b8519992e662318ede8ec71d8c3a687070dc230f408e812f173130f63b18707187a1c8464d87910e9a006c255826905f23b446e3878f056615a42cf873a987b1c1c3a687630dc2051c577878f082215a44148689023a1a5c3498ea702ae199432486510f22108c6e28e530b020cb43c04ba985663772313c41d0c4d2e66414878e837707340dd403980722cea5c2c2c50f252db61578520969b02bc053882e8a3f317c28f4b478762373a207c40f1a5d2cde6c48cea956703a45594b23999a15a46a34aef825e309a340cc931cd11366166847501ae30a470f8e1b04a21a04221816b07fe101c027849d09b207bc11e468181ae30a470f8251046e08fc0b5868095d309440d0819f01ae0b3411b4acb84b20b923fcc319073214b46a547d185fe381a362cacb20911a8e0549049187a05d2313c12f07d510ee1268f648873189c35186470b66148421c88fb0f7e144c1d48b9b171216fc24186c5120510e62d980bb0a4210e421d8c81141e16fc70a8b230bf2256c21e83b315d2031459582cf0b720894176443b8a421fe440085bf1a1d10e62d985a3087210ec65e8d090fa110e62d980bb0a4234245a38147197a10e464089ed1aee179c6858a09823a3a9a21ccb47197a14846408a0913da0ecc26e843881f70e5407d4ae98a422ba45044a07996a0ada501cca7056d28065d4839690ff144c2c28b2d0a5a348434647f78b0a0e4c1a98d5f0a5a1fdc6b648338c520db23fdc52d10fe169221cc52108420ecc78384390ff6256c505814710523b7468647fb81520ea42898b16887716cc3f9843b0f7d16ce7eb8a008877058c2d983b31e0e137421d8a011b4e1fe440083970a4e11ac2c58f3f1a8516ce2d98fd70ff220046b987fa8b67058c50087f910021fec419839708be162c2d94437886e37d2500c421077201dc0ad8f1702a527fe0a380d7031d23e60a38cee90ff3c343fbcfa30d3d1a8e32386270d46256470a8cbd140e27ac34d8df513fd1a8e47c862708c22cdc50385bf209e17e450183c70ad227fc29085130d46307c1db8575140230fc1a98aef13d51a8e4ff88f91aae1fda31dc0e11e1d189e3238b4d10fd064e1a9858508d6350c6b6869f0d460fcc313863b02be064c7144b4d907e220422f8521169a385428988890b0a2db405d87a901520ea447b8b170766220a5b6c51307721684441839317111b16289858508ba107c7838489189623f41c687bf1abe0d4c29688f70d8a1a8c0748d44969b20fc4408855169a1ea45a8c52115d12d3623088811c223f5c2df8885111215a428982c51de12d2e2908a0f15d3144c5744b4781ca02ec767895b0a4231fa59bcd0911f110be6b883f9085e27e2599c161166332dc66849df8c9a1904795426b84d634c40a941238246277a574c0e519952b2e61e8e0a860f058467a83070be906de13a81b6958300a46ae480b8116308a0a7c0130036053c78f43f1830619741f8847a898b04743a5430798e2382a135c0370621072620e8475028e384c7918f911b31066622f8cf0822703846a040399f8a2dba010c1f10042202c0fc84c4804300e457481f11e5a3d0c560802b1d6e07240cc8ded18b209cc1358f4b03fa2d445a58b31168e0f640108113060d2b0656581fd1581202e59b81f103fa2cca01cc1f10072202c0fe81f91667148459e480b807207c459b84c5840a14845a740399e5a00e20e5c1cb015602bc3d141cb8f66029c4244039839600e40298f43098a202c1398153169a) (q (ReplayFast.packedGroup 6 0x1b363668afd03e62c0a366c1f704022bda14fcc5d17920f9214ec29f053904d608c81348d8f05b468e46bf8ad23caa1fac59120310dd61fa83748cef0e9c33b419388ba064a028c06300a1181e20c860686bb3bac00d409b81360d7235ac2431f5d1a9e1ca8f208b97114477f45b188ba3e922d2c4631f590df62d288e306f915ce6e98d7a87db115439d434588be0d142198431200e382a1a2c45f01520db46b1862f086a1a542ce42f182c23f82175c0271b5d06de0db8eac853308041018ae68027068471881cf1d76004c06f814c850f140405f41cf8342001c00c80950299064e1ca8ed482ef091c805414f8a662eaa051c533028e0b640708bab032e100c647405b827200740a48652803f116c051812102ed006e0c981410532007c0c986e10036058425a865d18aa27e402d41078b9216e202dc2330d79007e00d86db00361dec37081930036060425580190932004c5cc85710466038c3ba86bd0ad20314594401b83260a6400d801f02c206043a6401f80b60ab400d8573058e1704174401b80b60b2c0a7878d003e0a6408384b50cbe31c432e8c5508aa064c0b082f90956006c7c982671a32073c77a841d13420faa0e7c28716c9053e14c8107096a197462a801f03260584370814f0c2a1ad20a7c4b50cc2194432e8c5508aa058430a841505f21ac40a783810b022e1435f414f8ac215a43138396820f15cc0c9829900b61b8408386c7028217843c541078eaa0b2c3c6401f80b6007c65b86cd094e1b4c156800d003604d425584990ae20a140d3851d1ff61b3a02ac1a71899007e2b9805b05f20bec00f805508361c4c15681071de63d940e783c1068d041e20d857305f20bec1e0834480ab064c0c080130032038c37082f9001a01f47c783c30efe2b245c38b2719962e0200fc05b0dda0b2c1f682ad05d6016c1f682ad0dda0b2c00f8acb1de5007e02d86ed059611cc0c9818105f20bec2508013003e106c77387150696041c03c81c30b62053a00fc6e103260a642b98ed901ca1b9c1ce84b50cc2188432e841508d20bc40a08c250dba1a9c06480c706320cd419b864d003e01541e685ca87db016c37682cb0b2215cc17c800d003612647c981330e260fb41fe841b087e38041dd877f1bbe1ce45c446ed8ae6129c25084990b8214d4376871308363e3c1dd877f0a36303c609853718291bb602d82ad0ae6170402d86a1858e0baa2b9c05b095612642b986a1058e09441fb46a1895612642b982f90ae23b4408e8b990d42137236fc41709ca364c31c46a1871a0a640c986e102c21aac59886de8ae70be477681930532058402d857319721e7461f87508ae715a4640805b055a2dca1fbc71b0ae50a6614c870d0d921c1425384ab09322e6413885710a363d3a1e8c411078e11a418c89de8533105437087030e0a3d1432f8c8900b61b2413884e91e4e1bd2138c2f90ac215a437c86270e15016e02d827103261b843b585850a5a0a6437d427180b61b840c9827107a216fc37d8769073a1054229847b0cbe31c40b083f70d720b3c3a18251094e006424c8e450e6e07bc28e8b4502f50fde1ce841508a611ec32f8c890cba0fdc6be82bd0fda1d0c722873687a3016c3ae427180b6129c24c87610a36343a0c9c19300b61a8436b419383260f4435086e683271b8413886a10dda1c7c70a82c90dd61aac36486df0a5a0e8423081928e3f1a8436d46ed985209c2350c271196a09c41e8805b0ed21bb43ae46398c721a843fc46ed828e11d42108f1f0956128470a857c87a309c41e8805b0dda32f423a871f0ebe108c394843f028e1b8476f8765073a33e42e9471f8dda32f420a805b0dc2384c06086fb08aa11f432e86351d521d821f3c3e504f20f9a38ecafb0fc51c6e15682e48e2b0be417d834502060d2a389c2f9001a006c0998f9307d51bb637686d3055a0b247af86cc8ddb016c36b43d184e2016c1e8875c8d03051c70c43d188ea1b2c1e886db028e10747c843d18d020f442c18dc90ee91a0634086cb0dc214b43be46818d96113425384a10a6a12ac24c857108ee17146108c930d02350a365c47719910b9e6558407185909c637686cb04e21b84392839d082a115423d86610ca21c4c27282e70e391c4e20a82f90e2a16042b085690c4e1c8a173c4df1db61c4a138c71b05f22e743918eed1da212ac24c857304e2016c38c82ad0dc2129c25082e70e4e14d42968af30e3e175438e42e7859616fc67882a104460b9a5cec6e1173a347c6864b9d87ae12ac24c85710ad2129c2508d1f0a6a2e7268fc3d7095612642b885691c092bce38f86ed001a006477486af016e02a45794d0d8a5a1c9a678c5bf1e710a66162829919e92c5e0558b1690ff117443f4cef88a20d4c74b4b3788a23a6254dc51d15f51e3615685b487e305b4717436588aa05841cf80c51cce3d4c1f84305859a1e0a02dc305051e1b8402d841506ca0e74229847b0cbe322481386f50df20acc255801b09321bc40d38e8d1e2615c409786c886cb1b8402d836508aa10541ce847b0cbe32246fa86de86cb1b8402d836500b611543708415073a11ec32f8c710f190d9622a8415073a11ec32f82f906ca3fd43c4478d883a11540b182f902f204741f5856119fd1c3e2c58d5080b72a6c18286e1001a006c00c80130f1a2cdc02d904f0e1e35cc3824b378dc2) (ReplayFast.packedGroup 6 0x22d42bb83cf08de125c252866d1b6215ea1e2c4dd1fae10642318259142222d42bb805b076e0f3c2378c5d0ab20f1202dcfd71b7a016c7eb904f09ba0edc6de8419136611ac1c688bb139628bc51b85850c7214b418c9020885710ac6b648bb9fae413c26e83b71b7a26cc6b989ac80b709447eb846314220f4c1ae84191b1601d40a2871b116a3abc02d8c5d01621e4245ace571ad51b7e45d86df1169284623184191b6a12ec33646018b0a1804646455d8a5a161422e851306a63484314868d1f3d156677684a50ab215ea14fce57053e3d047ef405b9b1636340a2812d00b50f4e24d8f950cd9099e20c8e4d202e19b20aac421028e0552132c47504ce09941e9855d1c4927de6f982150fc5155e41587e28707043c013810c8407155c2be41f396762d240f98b5483fb0bec17e8383003507de7b689790582264a05ec08f017907d60fe81f7040607d45874203977207de10181f7160126ae00a89aa8127024c22549df9b320532366c3a306020daa14cc5150d9a0a645ad40bd804e02f2366c515169d0a660f98b3c83ff1b3414c8b3d03fe2bc2366cb391e062baa065c02705d6032a0fcc6cd03f126be070801a83f70b04162896083f307e40fd820513ed07ee57c81fb15fd26ae00480bc9353001c73849a1811e31aa26bc4bf09ad1326264803091c7071465f4875848203e40768ae28f3b0b04591478d892634e23a8c1e5043115ee3a88f011c0513b65cd82e316b5133e16584ed099e15ec6d6477f897e13b23bdc5310af63afa3b5c157028a3c4a398c3b10aa51cb6097815289f3005474844cd85423884153429382c60a4a251cd17087e337a246c21f042a13047ae444380d2054a039c24d00e5102e0a48c4687a3170c24640898816330201fc03f12a202244a441b788a637d41d28da0811339ac32f8c8908a61624251859c807f060401f89bb11ce0f440b08e6b0cba315468c82bd0cbe31c44da845302f626e40578e450fc500fe0c08c9b11de0f444e3872d0e620afc01f89d710ea04bc2b985611af602242fa825d0c260572044c41d036d00fe23082bf02ca16240a0846d078e10442b488290d121e3c1498121023e1a3434b825f18aa18446df864d0c923a5414a84f9011200fc26683db096612420dbc27f05020acc0db43d187a2110c4d843d1928e23944d2816502820afc4d3876b10d626bc2108569164626cc2df848f13560f443f28e0b18da27ea1e8ce11076e26a41e889ac8ed7251c4d281650ed632e44d9476b88c6269c394886a8887251c64d89a483af01d412c8bdb03a212fc0eb409388860094048809302111d361d485130865161e739815289eb161c27a859c8cd70f642cb454b9a8633742a542ab8b220aaa0fcc6cd175a2ed40fc8b0a880311841d480a90a2610cc70541378a7215045ad4135826e04d413e4099813219aa04bc401012d19b6776866d1f691b1e16b86c6886710cc21a8d0706d916be0b18fda8b1f15bc65444b9876e349a1afceed06120efa05fc0bf06be12e41a884b9017e22542b4835f0aea16bc16785bf1c2a302415f88568b1b16342c78ca31c7912e63b585af017e1d341af88971c2a1a3c62a84b88ed702fc1af8727882a110444847238be23f422eec16308c23f2c34445ad8832392228fc5dd16c5134e0cf81a1047112e66bd885686a3225c7fa8894817f1d341af85af0f1a1c9c05f8351057e1124675841512ce11061d28adb1be90d462d6844919d6058c64d8583132e2da45be88310a821dea05fc5af0e4e16b43c6874d06be10f4394844919d611842c6858f0b061d4c4b68755017e11045b48a9916fa14fc2a089b10a762de45bb8d4f0b3a2dec25c84eb07861a342698350888310f4394844919d60afc4b640bf8b5e10f4394844919d625b41af82bf0b5e10f439484490f1a1d34230858d0b1e16442c1844108e61c8c15c89e70a2a2f9428f80bf17c615fc5f34723800228cc20b84e50f1e15846fc841d07ca1c8c01b81270eaa1d4c02d80b1136201d475747278f1a0d7c2d7843d0e52112467587270ed625b2393c78d06be1c9c3b5c2bf16fd1c9e2d7843d0e521124675874d06be058c2c885830e4e1dfc3b58997083a20c23c6c2cf0b5d1dfe1d88c9b0fa51dee20e846108fe140c32f476b8b0625b474589970cbe140c4184765a02e146a3a8c0071a790f161e28f788b5f164415a874d06be058c22487510b5e22343b0841d0a0617d468b8d7b12c51d865568b0c8ea3223421e858d0e9a0d7c3a88761155a33fc515476182c61184391811d02f231c432f8e6b14551d463a8888c8ebf118470585130152368a3a8c43d19bd1c967f9897286bf164450b874d0b2211242c18751143e119c20a875f19d625840b0903d0cbe1c9450e835f14351c9620a8591089233ac4b0903d0cbe0584392475f8b22222a3a8c591087a1ca4445474d8b2224143a6890f19361124483884119d6234a3a6c907087a16fc66f88408e7711240c847298b7e337a25dc4bd09760f92393c2e905da095c15c4725883a140a391c41d18c9140e2308583087a31c464481790a06166a38fc51312b51c6e03a824f03b11c560b184368df70b4c6cd46ed942214b450946e7867e34c2370c1d30fc51b76028801c8db715a44f24057807a03b402b46cf9bce19720fecbc3160a07f45d946cd8d9a07fc10181f5174d))) (q (q (ReplayFast.packedGroup 6 0xe5c02784f70b5e1b1453243f3813609441f984db01b613dc027841314ca299c52982cf1e3a197c43889f11c8a2872209c45f0825136e03b8f7e8827162420982cf0a6608f40ed8df50d1a184414a81b709b5104e54b8a891fe637d21f9c04f07e62a4c0db8a6087e713dc027841300ee0fcc53286b3000202bc4f843f38726094422f83530a2637d421b868d0d2e0fcc31a8631133d104e027839304a213dc1dd883314ca294c20985130f0a2d645c48f5b0a7e2e1a419c04f0726117c1a985131bea10dc34683f315462aac31a85251ffe0de21a2c397009e23fc05583448137026c42646e5800a38ca04dc09b0dca13a41cb8c83009d026e3728c2901351fee054845f06a616a4419409b8dca026c43187fb0ebf0e5c02783a902c21d7a3fdc2510ff6232c274858510c60584027900911091fee2df87fa90e70ecc24747fb85960bb23c4c3530ff51b9604d86e51c2a013c451808911951e1e044804e8dcb228c3c388628dc7370c56f44f782c2058c4bb4345809e148405d8513163d026e4268789013605b40278e1f072e098628983a90689026e027878911921b8c37288630282342446582cb1bd640f4691865f0182225443882ad110a13dc0f1824904c208f4293853310e6026c3e4839690e332246388dfe8f93069c34890048f1323246f5804f0882228a3c3c04f088f3ee46fa4445888a111c6ef471d81823b5a307c2ad058e0b9412689d68b2b14f45e0457d814e2bd22acc27f19ce086a2a7c7ed1f92153a2abc0e1032914d62c58cc10d3e32243f6437d8a5a0df2284c5890a0311843f68ca51fc1136e15f898e89a314345d4448d99f62502217c4151af240d21d5c7090e16051c1688d17032a1124229890d20a60ff421185bd125e149c11783ab1d3a139432f8663191219cc8138551205e23b447f82410a1a0acc80f442b997225021fbce311b3206521f2c4551bb50f166bd85891ba21fb21c5c11d0b0d0d96307869708aa409a1adc1631fc10c9e06b8382853f051c0d28efa853b01bc0e8429b8716006a101c7c90b4611dc2e041d39fc210d43f641518562078c5db409b909a218c1b288c2812f158428682b315a609fa027c09b1522025c5478937009e33b452d404f94ee013c4c68cbd1179013e04b8a8f009e026e04b8a8f0136263453b815114b6114c1658e6b0cba197c62a8c7114720ab449b816102f605040c180c10b6a0e5c05389f913aa282c61b8a8c831b3f946bd4151812e2a3c04d8c9b1319026e53b88bd0136296c04b8a8f1472162422982d10f121e1c0a38ceb089205a40b5819520a60ff421185bd150e149c11784e5075611e432f8663191219cc4ea90270b3a15442c38c2f141614341208ab71cc62cba04dc8bd197a29da04bc09b012e16fc53b4097926e22f4230809b14ee2a442c28097131a1e243c38421028e32f452d816319820b0434f8a3918e2184c64482950fda1674388815703b6282c28682e1023a339455b409b813622f2094cc2d080e356a02dc59100b5026e66f843f14ee025c390898c812f026c04b8e411415048e28a8b9a812f026c53b80971522092477041158a2a090c2768b6e813729dc2df8a91012f342449b40938a4202ec28a8243014e2c2a040c42f1a6d01ae216842a80b705b423a82d71ab6025c619404f9bc22a42026c75f072d00de0b18589201100967eb841908c601ac01284db053d00961288fd708c601ac20c80250cb20d3c084804d009e00da022c21f008a0852027c463009e0acc1338fc2809f148411481f90fc501362318419004a19641a781091fae01ac277805b09ba0edc82783cf08de00dc02685210dc207e404d8081055a013a040c009000e142406b8e80809b413c159804e806f27dc01b821f008b405c7ae40378a421c72012cfd70aee00dc03584ef00b6413c26e8025020a3a3c0408045008e31241018f771eb209dc10f8afb0dc100967eb8577006e118c035805b09ba0edc8278419079e11bc027856d0ade09dc08a82e5009a024c2908ea30a363184280848d011a00940c6823a812711bc1e78fd70832413c26e83b700b601ac2bb8037009e15b413b82e5009a13bc0498128809b048c166804d1be104a637085570d062bea049cfd70aee00dc82784dd076e016c035804f04ee0b9408a856d042e13741db809b209e118c1e7846f03ce0b342ca8092822b13741db805b00d600dc827804f0ada15bc16383f6809f26cc0e989ac806f3ed40a881290832045426e83b7209e118c7eb866d0926125429a849b092e0f9401b806b06ba0f3c237857d009e38ec11d8109047e026c14e8c671d19074e6b9887082a310642318fd70cda405c24b849507ca3ed401b805b09ba0edc1c6904f079e11bc2bd859506b60f146568afb053607e208ac4dd076e413c2318fd70cda124c20c849707ca3ed40358e8f064e15f4624406b88c6413c1ae84dd076e10647eb83cf08de09647c4811509b613442ac8fb50cda04a424b84bb03b201ac12c81d3024605440b58e1e8ab3136c2b78f751ecd13467eb841908c6045426d8259209e13741db83cf08de3b44776856d04ee3d9c17284d1059a0542268c12309a2074a26dcc5d07cd0f164f089e90aba278a08acfd70832118c12c8a11116a15dc02d904f09ba0edc1e7846f078a074c2ac8123022a04ca091c12309b615f22acc41908c6) (ReplayFast.packedGroup 6 0x24346ea45ad859a38c423185ad0ac23404486c68d1922330444547f9859a17640708e4e888b09947ce8aad0b861fe2132c26509d232cc4b1426583c6223422282c7055e391c15088571c5a099247fc41d1dbe414a476c46118ed232628988aa918702a44e048bd8ac215a41f4804c91770c8411e46dd81522aba33cc5690bb90fee4ff816901ae051c64a8679185e0fec36e46fb82da1bea3e8c7d10c4d175605385d4916b16143f6489588b6117c027488594322e944d2455189ca1542434d045135e1c4227bc4110ad213da0b5c51502d60bc23fcc575056a2ff2337cc0f1a76305a1a2c34519bd154629685510cde18d464887f886d30da4768406780ce14122d4cac10c0d0e461c88cee872b0e5459942eb872a16a2105c20b13410a1e07f82ea841b08341434863806a2492426c21117451ff631287fc86e308441b848338c4a3522178c46105e10c2e18583be905b2aec56180ed15651fee2318419043e085c0478fdc812302447ee40e981d22afa25dc4bb1f1915763d987b50aba1eea33dc67b0f211fde7ba8ed08f93035c11b8eaa8f3712ec2754653828e3254329479985f60bf414d458d828e055a297c58d0a5d1e5e12a8fba852711841494795843609d410c4787872e1b14027448d83c612323c2c2a11c460a9a3b9cd0914851d7e1908ebe8e7711843858a3c8d47412435186c50e36197c08e843505fe3224800859a8e3702a44349048825b049c0968d988e1702a43a68fda8e1310fc0af89a28ddb0f3c80b8c60870b0e1400d430986120faa11bc19f034208da1c4c0c107111b0e00d8e3a8cf301d46bf463f88d2367a295c52b04f9183e0708c308bab02bc41641438006173c0a1831f07f1155e0a4805d02b5152e7f68fb68a5733a413d4529848e3da2288c0e10fb913de6f183de819f31c430980ce89b70ff42038c3a891b18fc79d4443825636121ffc2d9029e38c400d89de829f0b640a780e1080e06521d5c3fd07fe0eaa215c2d90479104e6ad82d7080e35021fac3950ff50eae39d85b6864314cc00d8ca2819f3224067425f84be0c821a2c43f031d05ae65285988227294452a8a510732298a067c15d15a2342a064c1a71b1a01d43488c2f024a3c6c757405b9b4a0762026c04d006a016c0898983028e032454185c319be10fc68b818f009e0af406080cf01c229f2064c035009a044c4c18ca714961dc40644113806a08cc3af405b806a013454085c9009e1054730865d0cbe11946488c891bea292c0b5814700b62a0c59b8ccd14fa0af4089416b806a013c20a8e610cbe32246fa8a4b0cba31544c1887102c2191c8068161006a1dd43b98591145234646ce82b1138a0af41fa824703c61edc76682a70f922cba04dcbb705ce08bc787404d915e00d601a809b009a237c65e8919009e11742c4816b127e0eac20a83a512823acc64b416b806a026c02688df0e121c2c6e0404d809a00d40b5834512820b1416384e9072e00d4027851311fe148405d80ab16250d1601a804d02d60d14027839707521c24385809b05961644797893f082a398433188ed121a19cc12687b71b3a35240318d4d1746069c26f901d11fd0d161cb8035009e144c1578b6d11fe0d1405d80ab048610061718b0a82d701340b58035055a2432026c035123205940268397057e2434200842f127e3cbc2154401872e00d40278513056623fc2908345017602ac16f8b12809b00d448c8165009e1174236809b121a01344a0848d0fee1a7c49e8c89204e23fc12b8ee50b820edc47680751a49013601a804d009e3cbc0db893e809b00d448682bf0b120594027851308ba0acc2ce85210d1a31543088c911d2a0a5424682510182076c167823d155214cc21b893c806b00d4027804d072e412432f8c7108010f367648216809b013404d8cbd079625ac0268035079605ac0b0804f08be0abc4f28feb18e2197c361416b858e16d201ac16b079a28fc20982510136013465e82c709d21484027851305ca026c2d98035139a13bc60389d9058a253a01ac04f0a26026c2d9835d084201d46c68d8b03ae3e244d48c6b028a052400e8ed71df200d406d8229071a1c6c0fc84df14261bb42a543cd879a104e0278397009a13a45a843f3834e2ea472c8216879b01341e5c251055a3bda155c14902b505ae04d804d02d616441658a3f0a2216fc21f85b705da3ce42bc8d910c36088c155416b987e183a056c12b08850136027816b0a2602b422f809b009a3854533858507960e5c05488f714c20384709404d828e29940268a67166e29841668556809b29941d2814719d6057c70d804c82d7013c1e68397013602b43c3816a82fb368c0be416b875202a40b1814708be05ac2898da3141205f20b5c1630d8a0ea4054816308be2a5c3ca879719d6144c0b4816b1b4605f408e858713ad0f3605683cb9f02026a056c3cb015a25dc27b8cb887971e1c056436d98f633ea056c09b07e613dc02780ad12ee299c28987290b7e0b3c21e85f90b72031c1c6852714c21fec2ea83970b66294a181c43d018d02b605680c9809e16bc1cb40c7859e3112056c09b0b66094405683b71a4a17e403a85bf13b102b60278df50d2e18c434686350a26117c20989910f321e6c54a8a8906a610dc1c986791a660db418183cb079a14a429580c7019202b4248441384a216fc77043f387e6)) (q (ReplayFast.packedGroup 6 0x1bac45386e90a2a090c05384610b12167434a860d040e25dc0be841908c614841a7840082fb090c28a82b3006a15a44c6826d106e2ef41488bca80270acc156811511ee16fc17182df0a02106423184dd0a4205f43d486ab0d5225dc1a78e57002607e20bec2c30b0a118421c84e5082e1e3c2b08fb502fa2202280c58508c20acc01a8dd5082215a43468695135218044768c910c1a145426f84e51a86357c29f85010f62322c3da450185660ab4053898d040e09b413a8837177a0764148886c822b16fc292811508d711dc0658840822b11ac1598521055a14942df82e305be02d408a42c38a2a38e208ac7a31076210c428883f058614541218bca816b13741c680b5111204543dd40b588c610642c285010f4a2154053854f0a2a090c5858527069e02d46d7808f0479149623585bf08ee1cb406588d310961f0415785bf0e5a11dc065891105c60b7c16288f31346145412185251795212e46989110fea2412235c0350b7e11dc23580cb10ba11dc0658459082215a4488860118de211e26f88470d1a322c6488d5f1095217601a81530e3b0474321891088d700d42df82e3055a0acc4b684110a42116438e85691352145471c85990d2e19241ed82ff1f661ecc0e587bb0f5a1ed4235839308651c7645b89a90ad214542cc868d19221c7441d885119f6210a38ec5690a2a166434b85ef08b21c74272860110ce0bc43dd471d8f6222e438e885c9353116421c84e50c0222224b6c153023a0acc15684590ad225b47b086450d261664650851513e9268e5ab8aed01e62b1a4d0cc8910f9267e47b823311ad26461178e34931f291c7f88a44831b218c22c867b031926361218b5e867b07640e8833d09aa314a4bbce3113bd154629387f88a0305842c285510f5a140443d496d82a604740978643006925ae684882682fb04740be493f91561c2c3d7425b84b62c2a2a6c4e50a99053616c80d7127e08dc059814c929f15a40274941913a3fc4451467585fe18ac64486748be7144c2f9493f81ae404228bc3a90a2e2c5a49ec0cb120d1d363a68c6e925f08cc4be898312fe161449748cb914e22e444488cb126f1d34799492f8e9a21f2492c45d009d03de07880f7156103d607a8ae0921b248435f891e91ef10846bf48af809a218a43ec4591ba90e1617d82fd07091e763ce8b54853712ac17e8321053521ce1fe8be88f3b1e74592480f8ad200d23cec0ed15891e2619483be85370bec14d41dd86520c4a02bc0571d7207723b9cc7b1ba91d8606b82d91bf91d6621f843d05b235a42db4757883e21ca1a2c1470689181e09786068ea700f4043473392760c04499467b8ad2218a30cc8df1fe223622f9c45d16590c2e289897e83df29ec4bf82c3148d026628a887c812b3d347ab81ef08de026404a8483021909ce05380af1cfa1f6c1618b22839f09d41398fde8027073c28380130ff20c2a278c41108b615a430085f31bae13c2300c58518fd17ce44e85850e65073e0e781ee8bab08cc4b845b380ee0ee4706417d88c2144c054817c8abb15a4457444f88421632170c56914950aee768841908c6113a152c5dd12e107ee3eb80a912fd04ce0998f010549072628a8b6e819707ec17082bb143e058c0e488970196330434f8c711362363408e8e6d14750b8615d82e1112e32f415d877312d90cde0f8833683930aec06581fb0b660aec2ae896d05c20aec0e445b38baa11840b085f28abb0aec44b42e194560aee06581fb057618042ae82e103e2148472a80350aea18644188967015e3fc458e89650b6602ea30cc1f10a42395465e82b90ad22fda135c26b16290b860f88463004a05fc33d80bb0a420b843e98e550803029c121840085c307c40a38cbd1e460ae457d8e7905c2004a2aec55d006a116c0f885750a421b443698857112239542c28569082223b40578ff10f1e23dc15e8b1d111e137c4498e310176034430c886a8e9b341435f473b8b0a15a4208873389ca1e3a2aec02503e202ec0e5817f0a42157472a84008abb13741c681f1017619ec120824315f61e942ae863b0571180623085150c011c766f482f0857707ec7ce81f105761d8231cc0a7015e207a19bcafb1be6405c62d40cb83f6032c5218a2d11320cdc31c8a4102d6203a19bc337004a07c405d85210a2a2bc219bc0251699032e0fd8a43113225bc5168cbd144207c415c81470c72203c0538337006a15d45208829162204740658154866f28b43ac81470eae118c19b41c9997a072219bcf23066d10062008b0e8a97382c506437d813a1c720fdc37d0ee607ea151c2c5054502461e7809086fb07ec68481fb0a9622641be8639804a16cc51e80351fe228d22edc82914ae3fc452f45ad8e16291a2a8c5fd0d1d152e68484610466209c3858a7a88d70e4c3c44445859a3a921fbc3b30646152c2ed8b1886fb1cec4074337859a0fda132c4e5082e0ebc1be86390632154431080ed066d01ae2968265063201aa132c46b09ca18e418c8da883f707ec4f381fb10f2255432382cd0e6621a20fdc1fb04ca28ac4b681c9912e1c8421f81690ea6072401a8a430f3a287a132c1fb04ca25b465e889684cb261465a88b082fb0ea43a6817c83f7099422282490b5a2494486896103f633045918c910d1e00d2492c96f121b384c16680e11d0621a22d6c857113211842c285ad006a) (ReplayFast.packedGroup 6 0x115c2c5867b18de025434685fd11ad13c623b893c89770ac425d80e50562191c31c84d58026397a25dc0e5002602ec3238921015619ec244c519164220dc58f433f81320cfa213c8ab04c221121e9c519067d0d3e04c8e3e867f14847d542d782ca244a040c319082e11b40a08080854b13943374291802605fa143c1610a11011e22c89248087010c0238c48816b109c151409590fa1a5c32485251ec1004e05a8095108a025405a888d052202542e182a5016a004c42d88ab119216844568393067e226c15882d71c6a191c290828702062a7a19fc6d908c2058c21b83c7009a1064231865907fd0a9605a8095108a02541198291812a02d43d78261115509d6272892a816b09d405a8095056a241c23b80cb194e0d3a13ac0b5012a241c132c80504c228920fcc43f11f102d604a80130b8607e405a425b92fa260c7f888da83f308cc0fc8077022a329c45784590ad209d44c789991219045608a897e816b02542e18265194e0ac421080130c8e145405d85210522096c43180b508c604bc2c787f684b7108402684630cb204bc45e85770b320ca434b85ef04b50a4605d86470a2a15a42cc86970d2617bc3248d870522096e29086470c720a9403d8add04b50a9640e82f112f9099604a801304ca244c4908df50d2e192428088630523243403d88e884cb0254009826504ea1404026427584ea263c03d89b484eb14944144265812a09940268463117a020c13a42658ad2099413ac1fb054909962b4808384ca15cc04142659022081c3eb41f980ee181a05ac9210c8e145c3e2408388c216b203ec659079e020c03e8d75008612ea04ac5bf05c611dc05a8025006a025406589110aea10442c284590ad2180443e84e50d1a32446a18d510a7e14f45e983b7077224b204ac0b5004a00d42df8013055a0acc04a81f9123a240c22c85690822409c34b864907b61ccc03c88f083f3025415982ad016a009401a85bf002604e622d83c7004a15a413285150b321a4c3288139114e23040ad8163086e312c67088c6827301d403b840f13a1025605a8025006a16fc15682b308220b8c009858508b215a4300887d09be13943468439192214546a185270a7e14f42908aa117be2f3c13a8105012a07e205ac5bf027211dc05a80cb122104e62df8477016a032c17182df0026161426a82af02720cfc01a857508b210442b4887d0c021a346488d430a7e2d7a09cc4f10842345c2278147208a38c421f80290272122414888ff07660f4a278c90b0be61a34648890519f6234a26ac5bf08ee02d406582e305be0ae429080bb013223cc26a80bb197a1f0404c852104863dc45e582c511b502d62df82e3056602d427889030f9a145429080bb1ee224ea278c0b505660ab42df8521017613c428a8b4d15e113c64fa88010b5e283a1a0cd870d2502d605a82b3055a0b8c1a085210176026441f84d58f463dc442443418b0a148405d80990a0200d422c859d0d1a324420885a71a86180429f8b0b0582382205ac4d5056602ec29085850682145445a84010d1a324405a8d431aa2149c3fc87b4816b0d0426a82b30176148415685bf05c60b7c27880b4868311842c284d5056616fc171801308720ca4041841709ca26a43c780350ac2106423181cf0cb23bb41a08d74816b02d401a44d585660ab41718501006a02ec290846109aa10e432184f10a4b047422745018842118c097858f057513c645a868d1922350c28a846108221804139853f16151356194841709ca36f43008034867f11bc1e785a90832118c26e86591e0e0cfc7768ed11eaa3d442bd42918036108423184dd0cb20efc19f807b0cce10842378eed1da23e547a88e4d1e82049c00e80910ea1099621c818d9fe2283a08ac97d1fe2260a053c58504c9004e08a80a70026267c42240a7822a004c2df8025006a029c012803502a6047438e82b3055a02643218d6f0b122472053c8510b0a029a08ac11500260a4461488f7056a0adc44d858910de09540d3818d03b2074420c84631fae13543cd4291822a004c0c88291069f08cc4b142c38466252a148c15308421cb4095804d0b6608cc2b4897d0d0e25fa0c8c23310b5045600985bf05c60b7c08a88f7004a00d423b80cb05660ab4148841f0772312c088810f087e34a40c8803318d10a462d0815b0ad21b7c0448940822b004c17184770b7e032c15682b3004a00d422d83c7022a04440878d29015a00cc14883291f6610e416188a711821c5446342c38b0a22d43468c911aa23314430429188ee032c05682b3055a0094148411587720454148c4f102b7232c460411582a6047422d84f70bb5004e08a801302b623dc422411582b6004c23b811501960ad4653888c831b1184026855d08221e3c26f8dca82b706340098907031a004c4028963031a004c23b80cb056a118444681610842054c6c1815b023a04f40bc85e718aa27ec4fc82bd1b5a14cc513418d802604544228013022a235c0c689130562191c28a872d02a6218c33d811d104616620c6c72d031909b60b08970840f35ec2b98c550ad21a3c02641158026118449f872d02a6013408e8f610c9619142f8869319b621f2009c5bf022a004c47b846a8027045447b801305661e8c41f851502fb090c29084ec814f11646ea8411108e1802009c2b3055a045447b85bf05c60b7c00988890f76))))) (q (q (q (ReplayFast.packedGroup 6 0x456395802081d3058415f8c9e818f145404cd02b1cd502567c4872e80430acc156801300420254443887b0f52105433b40958566008429080af01763ef2049c41b0611020e1f2865f18e232240e9407d9ff20c92010c2b30a4202ec4408515024610043d94013810601f4009872b004101f60638083002605fc0498575006a025403e8835097501f603e8013015215a42898b210426307a04ac0930106004c04a802105720b2c04c82ec818f024c009817f0aea253c5d040998042004c0418d590af23ce41658cdf087e10f46c8861b160d024e04180950026008466f843d018e020c04a82b30026108424783bf065210e403e80bb0a42026404180950566004c210848f077e0ca421c807d055a00840bf80351c2a024c3ed88150ad2167a049c083012a0acc0098421091e0efc194843900fa337c21e802101260b742db8d831b220d0c13b8b94812b004c0bf80210106385403e8013012a02fc4488857018e096a04ac083006a0ab41598095002601f405d8521041a02660578138812b020c03e8035055a0acc44f8881039619e2041c0210106004c15a80950252223466f80e908c608cc08a409580fa0994041c01300fa025404c8233010615a4208807d08b6026428982610b321a3434b85ef0c920f6c22d83c702c23fac0bd864706c20ac46df8810810701f404c81810ad208cc40f816b0c8e0ac4041409980fa004c04a801307ae09ac04c827301d20452139c26b10b60266009809884d701f413987d704d625fa139c02100262b3c3d788ab00fa09ae22d870a84b71eac0cc8892841b15a421c86bf0c8a1a4c344887a82b735ec52440fd848602ac062835301fa1ad42ef84291fed02663b0802080fb02640ad807d0026009401a8e1112163fc4484409982b60264010807d1c2a242c46984471209026603e815b01320abc479419391b235ec48a415b80fa241a04cc07d013207c405d87c1002607c419f4099921601f6009807d1c2205fc0c9815b0042083415682b3006a026412d83031c39096e22b83c70ad23fc448a8fa11259083603e8233032501f603e82b300260d3a03ec07d0026064c0ad891302ca05fc4318457078e3fc421b820c80fb056c00982ad056202ec03e41ef85aa394203ec07d0f89064e009817f02b600840c98e1103de18620c9c01302fe056c12d88df0f7a15a42898ff10b32236434b87570c6223740c984390566235a12dc01303de0082106c91f0eae248a0f7c2d90eb20eac24541cf86020e3c5c0415b80262484159834e8207162408141398a2a2c7a081c1630c9d03a61dc85f880fb0f4c323403781d22ae2010c4770042032c009803700fa040c15682b31a22009401a8e1114be20a40ad811d0272054a081c07d006e004c53d8291150638447f88a7280fb00dc010801300fa009401a85691b7223b203ec0370042004c03e8013012b05fc026407d8b0a11841eb8dd50d2e192403e80951c2224ba03ec8ab0d7e3844454403788ee008406581ef00fa0ab415981031036200401b882e820707bc00981cf0042004c0f78477019601f4156810308be0acc05d85850c8615a46ea811d0d2e19247958521041a10842c68513087209cc58f420d8a4202ec3d4851503962c7a081c103039f05fc1cb4103889a1eca03ec4770042032c0f7801308de1184413881f02060e5c32b841908c6073c1c68d730be6144c41086930d2a0ecc3288673103a105c27285810aa6158445e82411dda1fa403e833c8207161435e86bb078e0f5c6ea856914021a3434b82bd0f5e324432487111a863cac3eb8527103a058431b863f10410086009817f020600840f78013006a1f04708825b12763fc44994103804207bc00987c5122238440bf84770cf6109a010c1ef0026008408182ad05660834708802510c6096c49d891d120624dc499425b90c615a4023858518de1a346488db90b4d08363e387bd0f9a1efc3e1836d1e65040e009817f004207bc00988450f8a17e411983b904b50086009817f03de004c023826b055a0acc43180210bf20d1447b844f0206047427b87cc804307bc00980211c2216842b48849041a24744998ca11a0a3caa106c56918de1a3434b8c910c921afc48a870f1259008620880130f8e1f3405d87bf0c02146426f8b9515ea2e6c106802084d707bc00988450bf2128c1a288f7057a040c50087cc83df004c0bf84770912032c072801304ea07bc15980bb091200d42b484d501520b0421c832904d5135607280bb089a15f4507444d8ad2104466f844d11da16143008c6f057a1a341768c91049a272c6a8875713a512260f784890aea004c7078034891307bc13a801319be113401a82ad0912039415980bb0ad20b04278874d087112262b4893b122e1a6c6374275891209d405480e503de11dc06582b309a91226244885089e307bc07282b30176240c2b482c0891307bc01a827503de12242b485750977004c5d0448988ae039415980bb0b0a15a42cd86970c921afc21c82c1802602ac2444275918209d402781ef08ee032c156856911da0b0444f42759276004c25d804f0822161402385690f1e1d5c13a44bb809e24d42c280470ee6357a0f7c1ef1252098453d41ef802605fc0f744278196248443184571bc624320f7c42709e212ec28481ef112a1c2a0f7ca47009e162c591809503dd1426490891310c6) (q (ReplayFast.packedGroup 6 0x292c1708f611baa166408e84310b0226d4811853706722912052c0210eb6244c00980a50ade172429740a58c4e0bfc7038a46814310547e9865f191218ac32e86350c220b640ad86810146051c22980210156191c00985891942375404c85610ac6159c28681850e02218c3e286fd124604bc1f48627073e10f421f82ff12423e5c0cb863d0a1e0d8c06081071cba0294050837902360c6c18e8167092106162298c89194215842c48c7105b21a040a380210026058c6858adf0f0e047404e841d0c4e140c3848f97032e041c08dc11b033a068410c4107844a041a08dc0a30036051c16c837f0236366c0d8830d0432079c737415b804202ac3238453082a3f4c0ad865d0cbe18446388c89030a162465080990ac2143401080ab0c8e0b6406b88450b12092c0b18d0b15be047404e837f0abe0a0411b81b3041222ea0c2c1511135056e158889b108a10543d78677115504a601080d9802622c202cc0d908a602ac0108647056201644b885890616026202cc0d91cd6197c638865d18aa04a422980590156008432382b10026326c489816102f2346408e82bd02b6160c7cb84db007d056e05580210c8e0ac406c8c9b08a602642898a46825300840c8805881b3016401080130466261202cc0ab0042191c158801300b239ac32e8c5501b225c4408891302820584612818513f2030415e815b0a6617242dd40d99cd6197c6388c9b11ae07ec56f40598042004c02c8926815707c401081a51406008409480d911ae08cc3e280ab124108360098926815739ac32f862b08a6146405583a7155e02620d2c0d900422112094c02100260364493412388c2004c05785191fd640242f685f1086218bc34c836f0b320bfc2b085690c4e2a0206cc02103e20adc06c8ca70252105400980210b9207c415b846103de06944c0839d08f6197c315812312fd0696009802103e20adc63a81a50252105406c903d0cbe31c44388d03023a136c4e041a5825200840f882b701b2004c1068c751cd6197c6388edd1a0504a60098021130a058400980210a2a07c415b85c903de29fc53c80af0726358206cc0d9004207c415b80130b9204a46648190825304a40d2820d81061f5a0d2c4b50cbe31c417887ae81b3008400981f1056e172402c8233130a035c209405980261184412870b14f10086010805901b20acc0098901055a23d420a821281b3036415982ad0026083423082b3055a12d4132865f0e6e1cd44ab8c7105a233ac0a381a51c62057c3f1838b02f109962c4846119fe026445e843f19d61c7a106c73d13e61cfc4ae813905a2051c0d28e310b0e1f8a0e9cd7b0bea31c42a540d985660364106809503a5083615982ad002627cc09c81d39b1a1f8a09cc11d025e20a401a40d982c20acc1568139012a12d406c865d18aa326c3f981411a3227e415e89ef0a6636442de41398566004c3ff82611419036621e8583117a265a04ac11d025e340c09d8034810711840414059812a0084156801301b2246c28a81390f86074c01a805911cd074e22985690b321a5c332864908f23d8426289148273145415680131236105422983b108f6197c3158c890b3a10c410640d9804202542c4813903a6036212dc11d025e321401a40d98b12004c28a80d91b1a23ba09cc58903a6025400987cb0042162404a80130a2a03644778f11126213941d7901d0ce232246fa893881b304740978d6f0069025612d8021055a004c04a80ad027209d416082d1028e065462c8aef01b200d400d811301a609942e942c180260ab412d8095004202b409c827508c21454160803500b22522160c5690b320e0434b89730c923f643a5427592f21da43b38e6284cb04740d18fee8273008404a877104ea025612d846100420ab404a826502720b446758147032a10fc0af88bd04ee1ae435b905308460a461c0881284ef11842f48e6a827304e43ea4265855a004c4bc88190ed21d9c1688ceb028e065428a8243087e112482988bd07fa108c2cc85bd14aa1a54293854c812b0d94009802104b6118404a8035025e2bbc0a387df204e1a5433989511e22262c27283af2039025616780130042096c2c48461082215a4414811d1b2237543c786930ca209940a381a5029e38c40ab8cb10036108c17180950b0e273a132c951081e3c444c5425b83020084156801304b60f1413b84b50cbe31c41328d0284ef008415680130a2a09dc01a8059137509de00985690b321a5c4dd86491fb2363213ac26b004109ce7b0803484d70ab4009826b006a016401f426b9052099608e8d8d007d096e0b08461055a096c25a865f18e221c47f083651029096e1568013078a20641308a5c8427110447d40218042004c42782ad108610542208848841b0ab47d3891683a7114c063417d8a2a0acc0be416b88ba10da09cce6b0cc619cc32f8c890a2a0ec42cc857f2035008601082b30026221c20a82ad10f6110444041159fea00d2010c021055a0454171816b0272105423081d310b2053c450839d113e11ec769812283a70c9422086970cca11ec1c6885f15d20c9c1ff413988c2004c4528865204e1a5c318814f027105ae0b58e6b0cbe322443882ad064a227a0b5c161022a0b8c16f8461055a004c4528589204e1a3434b8c550c2218c415f8e95052a03040ed823d0a6604e646288bf024702bc1c983530b61) (ReplayFast.packedGroup 6 0x2bbc0a9807f00220ad4301849704d20862186c2cd12ed0a265b3828916850c2e5c38b8b0a7e2d62176c5c105d901fe0ab842300fe002401582b4861314dc5e8430380fa11dc2e08cc3197a0a1c166876285ef068c24d819d095a15c413e42e7893e1e3415b41af9f0201f60d7807d11190b061fe857918c90ae61578f28835f01f416080bf035e05b46ef82b90f56020c43c42c180fa0b0444c42df896a0b764d0865e8583161403e82b90f5606bc164816d07ca020c32e887919220abc0f18d51099a183c44942b9985206be03e872711150696010900e80fb01f4010819788ee39da0c2c02116e905d62b78284829b06b414240978b12169c34f8c710c2632240ae407d80fa0ec4745865f191231c40cb809701a7069c22a80d3013a2ea4286859d0b32053466d40d388aa05ec0ba8435023a034c4cb415195be16242ce809d09a1025e0cb8185012e0544436409780fa0ec4745865f191231c432e8611032e11540b18adf1a161a242c4859d013a047404b4197830a01f40cb82d100420ae40c8419780fa2d1c2d7888081a71584142407d830a0b4403e815101a61eb4146886c81a701f406981a7082a33fc063814d8ac2047414240d380fa1e9c124818505a211dc036c0d715d2034c1ff814f001a053403683ba80fb06141688021032e0a3435586a90f52105428a8fd300fa197c04c87ad18e2322466d877b02da1b1c2cc811d034a098c2b081af09610ae61738991176d01f603e87a8830b11dc0c2409988a6026207ec39301f90ade0108e8c856b008478942b39eea1b9a158c01316dd0ab601080ca853f00847be4295804214a2146c021159506be01081ae851700d44c1428380420a0a13fc02104fd0a16010828484fb008413e427b804209ea143c02105710a0601082b484ef008479241eb804207aa13ac021109909ae01083f284cf008466a426588c6099a12fce31053d0156010805484b70084263424f804214aa11bc429086508660108dc6842700843db420d80423b22104c021189907ee1af83c0830b00840c241db81c2006c6cc41b1804206c4142802f042906962c989fc81a70e141c180d2832f13643d34191810621ea0aec5850042058c0ae8c6f165a0a5412e85610a1a076c2ac41858b822dd20becb6905162d020adc3a51d15019e0a39023024a04ac6cc806682870e7420684e506320cd41ec838081b3051c37740ab84ee205204ac5691145008604a8021002602ac06c8a69055a2a1206cc021002602540558a8501b216240108013012a02ac1598a1512861fb409c86930ca2050c0c0828704d620e20a1c79f0f42264c16689770142054c0388a97081e2a2a091cd7b1325036605580130042025446640ab828602ac04a80d9030a05f4106815b002605840918a78830b02540a180ab0fea056e009898481b3025406c814385660ab40558585012a008400985c10286246c4f98979116a1a3434b8c910bde169c17882bd1b2a20620a1c013028623840c28cfa82870acc009853512ba33ec34f8c890be62832055c0ab012a050c0ad817d03e2281a0adc143012a056a0c2c69f191217cc49c417d8026191c1588a4c828702ac04a8013055a0acc0508035028611642c287731981050e0a1891a815702ac04a820d00260254055817d149a0ac432388b50d1a32442c28d510c7629fa0bec0950156056e009808914f102ae1568095002602ac48d8013055a0acc0a1c9f3116a1a3464885851aa2350c2a88a6281570acc04a8013110e004c01085c105660254055853502fa1f2a094c2e107022912090c161020d031e3a48fd2815704a426c40958156031c0908021055a02541598de10b0a114c46a895710b2046c45a825b0e961c9204ac2b3055a24744bd89f50106229c40d80951b1a26f2090c0c70156008409084150b0a114c0ad82b10285056e4b88e7b122504864948a4f130e0ac40b08647014a29ea063c0ab0042114c0ad84b70566162422980c71936257a055c021024202ac15982ad08a606142c280c70b0a114c43d814704b62bbc0ab803508461cec4f5418588a624744fa88a70106051c40d8aef133a00d452b8569070102ae090802108a606142c28143004204840c285850562226c4898059102206444da4059882a02ac2b0805905c10646158875b0eba0fea0c2c8b302cf32d45274143818e191a090c021002617040ad82b30242050c660869f19120c943f14143882a110426c8a0f0286020c3f74121849a04820adc0211bf610542208a7a82870c943468c91198223c2094c24f02430b34176411b81061f52083c515014a166463e804e8207103475a40ab88a631ca052c515015e0e946b040a1828e2bba02cc62705fe1c6c523404b85ee0f24081402180b2008405080130156191c0a88a4d124e029454085690e4600840508013014a2a040558647124e10440a88a4d02c615a42f5811f02420b640948681104a028c53f84610eee1de40bd809f082215a41e384690b1237543c7868d0d2e1a4c32483db0966097c02540a58042028400982d902521a0441280a314fe02ac3238151149a249c0b18a791c1602a42f685dd0c5e15843e8404b8c22193c1aa81430c12078414b8295051a012c1fc40a182b6028c00d82d90d02051c2298415004202ac32381511fa6197432f86610c6a18ac6208c890ca202844088a49014a))) (q (ReplayFast.packedGroup 6 0x11f432f8c890152144c2e5866b0c2d016e0018059007611dc163805b0106257c03bc5c10571016e0ca80348097020c3f14003800600d4206845508fa19843288067009630f42b48357023a16041c082ff134a137c81d8a18809701dc0018035081a115423e865f191200ec04a88310d11000e02d8067007600d402c840d08aa11f433086510cbe31c417880030096322423b80d3007d012e2068477187a15a41ab811d05fe103c2c0803f01a227aa001c40d08aa11f432f8c7105e2058400f8c890cba18d43088c55078e119c82880c70b12012c33b8dbf15be15842b58565023a047c27a809f04fe097414b819b03c2182430580030b9e0bd409f831f0ca901de074803480b700d4206845500b211f433086510cbe31c4033803b00b604544ab8c3d023a103c4a4825b12e5019e01a805900ce30ac03b80850cbe31c41788879055e15d47e34085806a0164615865f18e20bc4274803502c2327c15e807d829a1f8a03bc47700ee0d44445407780ce00d402c8c2b00ee058464f82bd1c8901de32f8c7105e23fd443d4067810a00ec42b80590042019c23b8f6504a604b2033c03b0106215202dc0e5007611541ad811a80b300d402d8059106a019c3d5840d078e119c1ab8e6b187a0bfc32e8661023a19440a0864d0b021f9426f832b100d019e01d87d280b300d40338c2b0cbe31c46818059006a016c08e815300ee01f202cc03500ce30ac330865102c2016c02c840d08aa1b4436986050282327c2b488991a46103c15e886b024216042c880c1111e094403c887909be34d46ef81d9037e385a03ec575023a36342b484ef1d262e4a033c05b007600d4033845510620e044b280770002255428a859900fa1a5a033c03b10ad016e089802100b200d420683c708aa119c02d80ad1b3a019c615865d0cbe310408382c702ce16440a08d230c9a030418b818702fa09341098051106505f60a08c2b0cba0f1c20684670c9a0c5c0be418789320a6a0becc2b0cc219442068fb10d620d5c20781210b020bfc3f587e309be108c3fe834a82f306cc190848c82d300841e6416788ee37dc3f74067806a0164089805b015a3674010803b08aa1abc3f082cb0b2215a41c087d9190e31047b08e53023a0bfc3bd840b106601c481c80670412071403940ad815a058464f82bd0f4e05360108f5e80b7044c02c8035081a39ec0a64041835a01bc02d8040829b00ec10187ce82530584094412d8076214a094cd8d051a047415e8db306fa061a089c3cb00b1041e0d1819d049d02b601d87a480b300d408a8059111602540b08575100602b464f8001057a0a1c2da40ad943215a461e84e5023a2e4c6c684ee812b00ec4b04059806a045404a80ad18561984328840d08aa01642b48c3d06ae047417f87e70522040e2c080d189be40ea02cc03502c2008402c40ad80761f54056803b0e321c5c22a84770ad20e044b980770e96108c333899d023a049400e84050ba6091406884df0225025604281150f5a058401a9043004202540838ea510f5021608a803b10b101f632485d702a5019e3bf820880b3327c15e85b48077016401d40418256053201dc03b00fa028c03e8103010a010401d806710220ec423b82810b92059c50b812f0251040e04280410076019c4088a4b076201f423b85d3023a04a405181028253051c81189b482070b842e48a4507860a92033c77100f900ee020803b010a0164527403b80b20214020875b0b4600ea02cccb500f900ee0208059145a00ec0208059010a293c09480e508ee1714081403b808201640948e6b0cd2178c3be8085149e01f40a38a8306ae30f451682ff023a36744e4902314e60eb43ee86fb0182084c03781ad0482331c01d4059825211dc02085c500ce016403e841d01ca010408181791449040e03e87dd0a22006c096841d0082051c6ce86fb0206008423b816902cf0ef45f8410380e2056202cc1290082021403e8f9b00b2285a033c12902ce040c03e851100360b4c02081951452019c4e24103808201f428887dd018203940b48455020611f432e8635032e16140be419794fa013c61c8a6e82fb115416e847c82cf010404282e11f36265a094c07d025232d4042804100fa1d74329881082530104042807d02ce0214020807d025232d40be41958b0a0b7a0bec81114961a0467b82bd023a31e2094c07d196a01040428455025105e622a86a282d340b48194085882a01040428179100a19dc5124085810a316403e4143850239da09dc3a5073a29d2042c415008211540be903108f6197c638813b023a021209dc07d027601340a38c26827705f40ca845502f2010420a903108f60f5c0b486610c42058c03e813b0286028c5134195808205e4511417d80fa05e4020841508aa05f423d865d192233043b88a2c82fb01047e64179804201040cb416988aa040c64c8a2c827711540bc813b0f0d044e1c6834d02250106020807d197a051c0b4874115de0bda0b4c04100fa051c18182d1032a33ac21f8cbd02d239ac330865111fe2214207803482d301f40a3830305a206546758169089232f45778035063603641fe85bd046a0084172824102fa0ba218dc4ab04d230f408e8218808301f40a3830305a20654020830300fa008416882e504820ba40a3819519d605a42248cbd0442147c13485790b7a08d40be407f8256) (q (ReplayFast.packedGroup 6 0x118c003819d035606a415d8127003a079404f809504ca19b410d8f510121025623b8095002601ec3ce409f88c6004c237808b1d3e1bb410d409581961f02042c06f0026010412982e5057a16fc23b803500ef1164065890b013e2442003c4630832004c03b8007010901de231801308de1fec03b804480c7018c155406f815a031c03780410b820c12037c06f01b2007c02080c7034e094c05681f7012a033c05585f5024503a600f81a70b821e0c15e8095019e17d434f8cc1024502b605680c780de031c40682611475037e1678f4681b30104129874e818f0104129874f003d01be03780c7059a010412982ec80df02b403740a3850a046413e406f8082031c05f8841059a094c7098147014638c406f8ba500363e2428280d900de06a41fe8d2b03a1031e06384e90082094c2e081031dc61e8c46980e9121d031e0638103808213a408381a70206238448d8d7b0bea17dc620865102260ad408e812f04e5044e0a28125053e408c2b08d2d1261040e0d384531cd6197462a8113056a0474097810282270514092829f204615841c08192820f13a448787c10762234c745865d18aa35ec4824103987a00d2074c0e90b0a40fc21482a281d310bc48e40d3802640a2063c0ad1081010604b80410026092417782e50b7e031c15e887708c2333434f86a518e2184c64485fb19ea214c164886d02ba21aa063c097107902b61678e44812f0104009824905de16fc17282bd08ee02b427482cd1292233c4a98461012d030e09c80ca808313a401f82490186007c4dd84610492010415e82d1012e276a020c0411361030e47282cd008102b6056824909d2060401f801305ca0b3c27482071a1226f2056c24909d2060401f801305ca0b3c15e88e50a02011e0238034812f025c06540ab88c2025a023c8f111d6011c04fc5690a263bc204cc001136e3fc44dc409592f2342453440938076032a014c0290265003e00c800f000e005404140859fba011203bcb2f0dd9012e0978277083a0f2c05d8077049a012c2b6856f1b221d7a03bc77b07961644165812f04ee367420e802100ee02142408ce3080e05246d6853300360f0413a81eb106610fc2aa879a810b1644037806300f620cc24c82fb09560bf400d83211d4101de3bd82cb025e09dc20e802100ee012c2b6856f06421d7c20381590c0616ac11c86e103da2a6a025c285009609fa03bc4ef099e124c03b40678042007c16384e9029a019a041c62503d101de26785d10125019e3f185210391016e00d80db030d012e1378eac803f016c0258589003e00ec04c851312cd016e025801f036e00ec2c480990a2a39ac32f8c8918e211544ad81511299012e00f80950076007c4ba8e6b0cbe18ac644887112ae000c01d8455074a144c4a48859025e0a7c6c685610faa1b742cb401f9936007c0b0800308aa012c20e8e6b0cbe31c450d887100b60e9428988030152019c668405b800610743a0874313ba05044d28c2500b3363403a80c10aae049c3cb404b9116007e64d804b0006107400f8e6b0cba197c62a887100b2016c4388c7102c211543f98e09074e3344289806680b739ac32e8c550cbe21c402c8003025e058422a86c500b5019e644862b155e196c033405b8fce069c14f82b50ac20514811829080b3000c097841d004211543a58aef0ed604f462e89fb0c4e0af42b0804104ae016a00fc0590006012c097816108ee105473581410cba198469189b918aa19440608129015620544f680c50492007c14f8a5904d615bc299838706b2146a02cc02102c211dc2e08e6b0cbe01644388ecb00ee0af479440779cd6197462a900280b332e452f404b9936012c0b0800308aa12d432e865f18aa18ac44f887100b21b5c36a887b082a1eb443681411a32095c69182bd0182020c45086330a66227411e823f070207942b080768107069c34883a500420d4c3598cf3013a079c0f281a519a605d428d404b809606dc64e88c080ef069c0df8cd30509019e08e867507d5016e1c089ea80b3008443683b1032210540a082531dde0fb2025cd09114d010601082e4803f093402040038006007c033804b00b6164401a840d08aa016423e865f18e20bc40b082c7010a01dc2998dad0af2278415781e30f0901de206847d0b220b1c33086510cba315403b82af03c61e142bc8ccf187a15a41ab840f135a047417f858101a228c203bc61513c5012e00182c7006a103422a8059003e11f433186730cc21884328865d0c6a019c01d808312aa0abc0f182a1009625bc2c88ddf106205bc61e83571e16047417f8dad0a4e14cc4b489470f02040c4b2404b806a103422a847d0cc2194432f8c890cba324400f803b1062335a00fc04b00b200d40b0840d08aa11f432f8c71003e1984328865d18aa0f1c23380850282348c4fc80c30ad20d5c20785810c9a138427181b505e5012e02d80030ef60084165862500ce016401a807700963f8c0f1824904c630f408e816904b605e203bc059010600d4206845508fa19843288591007601dc6ef815f010a103c4c4404b881a115423e86610ca2012c61e856906ae047417f810280ef103c4ac405b8006016c04f82c708ee115401a840d00b211f432f816118e20bc40428077141d02161d8840d08aa11f432f862b0152144c5578084813f115401a840d0c0a016a042c40d08aa) (ReplayFast.packedGroup 6 0x3a14025870d0f16146405780a7161d012e00182f900261e440254047882a011c38283a51cc2197c37c86f10d92000400f800304e204bc71b8d8d0d59011e0008e850002003425384990a46011c03381bc808f000402580378002007c04c82e3008d000e001880f0e8e000e01b8003002612ac24c8571001a129c1ae876f0a361b04000801f04861ce40b9807d17bd00de0018013095612642b884a70a3600dc02d80010e722fda01bc499094e146c001801300360be400682fd00323ba47d983b3186a37640fe8225045e3bcc01b81cd1e6d016e3ba8ff10ed9000e00187750ad21dbc25584990ae2129c28d85c91975000e000801f0a2a000c00084a70932147425780a100b61702001c0010032003405c84a709321474001801f00fe000425384990a3a006400680b90e720284171807c814312ac24c8571183e3bd40108bf88007000c05080a780421d52050c001003e000c54e84ab093215c4253851d1ff501f603e804a813f092c00f4099800207fc00f4089865a2b6203fc6ad1ee61c1203ec24d0371016602c80248097007c012805915f500de0fa821b003d00a61078682804b087473c801f806e007c01480cb003e012c01286470b7e15d436d8ba08097007c4f38029803e00dc01d8955006e007c22a8415207a191c3f18141184a030432f8c7102c205ec04e88791dae1fc436289e0803f00a4025801f110d012e01b80670c8d007e014804b006e191c147801f0fc601f404c841108b6162409c856910fa1e3c34b84df0c920f6c17f903b09ca281203ec0370c8e0a3c00f8163025e36343ff80a103a62572025c037005201f404c807f00961f8a03fc647003e27ca025c6470052012c6fb864680fb00dc323802907ae000c4f9864707ae000c65e895d1a1228543f1864705960532014c03700fa061401484390c8e16fc0c68029087215a420884610b0a34242728581048a19fc08e8c89089e1c7c2cb407d805210e42078029087219fc62086bf110101062b483410d1100de02087e30c8e00dc12c807f08ee170403e88f280ff191c16787e30c8e00dc14688f280fb008417740418082240201bc0411202105401b87bf11f60e9c732865d1922191c03e89031982378447a88d102da176203ec0411202191c3df88fb074e1054732865d18aa23cc3f1802100fa23446bd843b11e901f60a78036808300a421c8ff111f500de323803711fa1efc0208e151206029c21c4041806e23f402082cf01a5010621c831911a2240c0148417078e354a01bc8fd0f7e2404323803711a2109415e807d11e500de48086470dea1bcc166803712060ffc002883f0e42051c65e843f1e46010412f807e806f23f44808647006e23d465e883e806f14b42c5839111f500a604c80258052191c01287f10f5210e41948dbc8053022401b802908720ca46de8954811300dc23180890e52191a044c03708c6051c7918edf08ee191c0448aef01950226379830c806f10e401480370c8e385442a40378052215444480370c8e03841f8887b0112220201bc889014e220a014c029006e10e4194809f1b7a23ca04fcd09169500de41f80291a122222014c64708c61ca4014883f040e21ea014c4630c8e16fc39482cb1ab23ce420c80e50176118c24380130af218942c880e503de0c840fd856f1a2a0b04111822f005200da04cc0350c8d01b6120806d00dd025e5ea8be1183a152460a4085810a2f345eb853917b1021604285430a7a2f72042c309179d01be60685410a8e3062036c53f0a92304202cc22304421e62023cb3f1736081457a4041806a000c000840d08a611f4331867306ae30f417f811d11e61f0428a824306ee239439880d11211000603680470002004c0208059035e0abc010806f120a330434f8c890be6242a02cc05900db0004023802100260ab448740018002011c009804104ae0b3c03680470042004c02c8896800301040008047004202fc0098257059e025c03a8d830b7a14cc29883bb1b2e314202cc047055e0084009801f0df20162023c041088a011a039c0db0d85011e0238041010a009401a825705ca01cc06f809901560af404f80ad023a20a463c88a6813f21dc591886c81330104042825705ca0af403980df008e02ac020802505ee0d7406480350132010401280350ad210842ab82f706ba11dc12b80c305263a9c0a9825d028a266c10c827f1e3607947218794810b010406f85c100e6011c35080e9007d011e055804104ae021417282bd00e6009417b803501be0d7402380c9015a047404f40478082009402340ab8082095c77b408581be01cc02085c11dc901de1da8ee680e7010412b82ef00e616fc23b8041004a00d412b82e5057a01da02cc041003e234c48286f708a605040b282bf108200044848479070219742b48c55006a00fc0c5841d00b101ce06f85c080df244401d8a42806f3b1c01b80ed01e62b92020c06f010a01040d3807304a6001a04fc851013e31e2039c06f09d201cc042409f90760afc4214073815601040d382e70026094c17280ad1d0e3a240398d3f18a23d9c11381b1026901ce020825300260b94056809f184601cc1138294815b069c0b480551f0d02ae0208c2f013f01040d3825304d6390c04acf49056d0216037804104a6004c177806f0b7e11ac03785bf09d2004c237804104a6108403180851732)))) (q (q (ReplayFast.packedGroup 6 0x270406989bf1f8213bc1d18167008e02ec0d389c901a63f04277814908c60f3c4e083b70586270c0cd89b502c6065c0b54149808e26fc0a489c08177011c06989bf138202ec0a4cff1138902ee02381a7022604f40238463034e034c4df89c10a2602ec132813e8177144c1d18107117a0bfc74d80ba827b011c43740d3808e269c02381a71382034c2318c4b04c21fa2069c04710de011c0d38ebd01a626d43c985dd023a052467b82c281a7011c0d389c11392329c4a582c30fd204f40cc89c301a63c1a0d3c04711d101667ac846f1e9213042318059012106962388139090612143768449012100ae02385c2804f009c01580c282cb011c0b2414d808e053209cc0470b91049e023813880430084093401b8042006a078c02101e1019e010806681db0084076401980420062007c021001d000e0108002808b00840224135804204d20d1c0210a3d029601080a48337008428540c38042030a05fc021017d065e0108aa4832b00845f5419380422fba0c8c02117e5063e0108b70831b00845d8402580420092006c0210019062e0108aa6830f0084153418580422dca0bec021177d05e60108b5482ef0084562417580420a820b9c021169105c60108b2482db00845fa416980422f1a0b3c02117d90596538803b123d0576010816d05a60a9a0acc02116d5055e0108bfa82a700845dd4151809a116c122414d80421a2a0a4c11311d105162b484591e0904fe0108b6e827b04e428a8f2d056104e60108e768137008404d413380422fc2096c02103e5020e0108082825300845ba40a7814e3bf2093cbbf0b2a2f12091c3fd1b5504861dc8312823f24a416288d68113022456b8bff0662300a044c08915aa0ccc6004089865e022205ac945085202d208dc11b02c609b208dc2d711ad044e46187e881e306740d0800c81d324841c98922802703c43e286bb01d2004c413811300021fa408ac4210171004e07481030026026a081c8110206207a089c5a30125040e6fa86970cca044c081800082271f1425a8824820737d434986970c621174289858902060e5c26e8113025e2012089c38d1f6a3b442b082ff1d360d9c40e835307662082081c5131ade3fc408e881d1e221fa2003c463120e044c51381031896318c40283a1144a04544b18d73000e28b208ac45f01520e54175811d0c520da2089c4631e0e040e51285131f5209945088b90800f001c1ff40ef81de271a033c50709f60032000c7af00ce1ee400981030001019e3d180670f55041e097870682073cb478c81cb0a2a2c3a01ac035145103e61ee8d1b0d9903de02382328093067c02440bf9be602fa07ac277000d03ce0d1855b0095030e57d80c2810b10840a38c57057a0212078c7d712d61f12075c04d12310206062839b0101038626f8fbe810b33e463c406f80de2b2407080eb157901be037808481df00ec47440498116012400e40ed80fe0aa2075c87501ed03a6412803b0f89039e02c85bc81c303c40758ab480df03bc037408595c603e407a403180f216aa010c085002600840188a2a810b008401880e10062008448380210062021440281610d8a2892042c0e700760214018823281cf0084018890681c3021401d8906810b00c4010896280df21d457180e7161101b6053818e803f0214036854500dd003e007801e8007000c00f40018002007a06fc29f003d03660f889aa80ab015400f40d39fd2007a068c177003d026604c801e819f083c00f40cb83ce007a064c1e5003d031e0d3801e8187087c00f40bf842a007a05ec255003d02c6058801e816702cc00f40bb8c5a0daa022c337008a007a05cc1470886055c031812503b602be40b801c81072dbc59d820116a9000e0018082815b000c4bb40ab80061f22053c0031a25029600188328143000c1b8409980063c6a03fc00302e101f60018cd280ef000c133405b8006265202cc003195d012e00184b0803b000c00e40478002148401881c9003d00de0f1801e806300c40008021003e395401b80470026016c02585611bde37b401580590486054c3d58897112204242cc80db01821a3434b88930c6a199434e83ef1cc1016600080211caa13b2025c0470002008472a805b16b6011c01b8031009601dc02c807d000200847c5407d8002008400f803711c632fc0eb8891015e210203bc0010042007c72a8b1b0376135c0a9807680b3000400f82430042202405787c08097008426f8001008e39547a540318042011c0008e55006e132401884bf1e9500de0238037008e012c000801f00b202740008021003e395403bc0210026225c4208891074a08dc052405b848213b202cc299041602f40a9404b84a2011c00080bb006d011e0008520800f001c3a24039848e007a00dc19d03420034254849b0a3500660d0819d1ede37cc00f400d842e20ac00f4007800e00341718001003e06840ce82990952126c000851c801b067c0d18288800f000400f84a90342067424d851d0071000e023801b094e128424c851b000e000c275876d0ede0e8c27285131816306c1db85c88007000c03b801a800f011c00180071732172435e800d003202dc24c84a70a361dbc6aa8702800f1264253851b00060be400c805b002610647688eed0e26308c13c804b00b2001a02dc0470b921264253851b1a1e1dba023c0470002007c25384990a46) (q (ReplayFast.packedGroup 6 0x19c05f8e5b0202035c0088161046216f42dc81230272005602885a501ee072c7f8828a802302fc02c80d701b604040068011016e01b2008c4a5092a04e426e857101ee072c14581b90ad20e4c5c6400980b2003403384a9017e00240088f6b1e5a0262008c0150022019c0158096802b12742f2800c8023016403380bf020208ec006800909523cb40484009801a12a4008800907aa005403f80a3001a0054004828f017e011c02c84ff00ce13cc24a80d900e6041408080890046048424181528047065c1dd832916562d8459f8b53159a2cd40118056811303941b984b9032e2cac5cf8b530ea62b32039c059001a13fc0338d27017e005406c828f09e601cc231802b017e0034761815280e7065c036c13b171d005600680bf09520164004801500ce025421f806d0136059c0f4823d0202036c03984631d86022401580b79c223d6a04dc0090022052c04d409587aa003427e84ff012a059c23a8e2a812b02fc02c8067047a040406d80d703d20794039c19702763012023c00d00e60f5408b8095008e028e62f846f029901b62548e5b047a01b40b340478952129400680bf00e60254008802f09fa04640768495016e15c423284770146011a04dc0d7015d02562548073002202fc017800d09fa0464076811707aa047402c84ff00ce125404e850d08e6112c04d8095047a380472d810101ae21cc05b805101ee072c07c828a812b127400680bf012a396c118816103a2179204ac00d017e01cc08b84fd07aa13fc239844b00b212742548011005e046407680670476025405b84650772120c7f38050816f118c0a1409b87c23b0a04ac011022e13f41ea84ff08e6112c24e81c3012a129424a810f038e026c23183e302722e5204dc5710269025603a810e80e712a403380bf005e0164039823b025a024604c81bf007d016605f800d09fa049c0488ec300ce038c02c84f9095200ac04d80b703b60d147448094812310640484095801a02fc033812701c6016427e815d08ee025204dc00d017e019c09380e300b213f40ae8477005e00cc04aced1012a011a02cc4f9094a13f40ae8269095210ac04d8e5b1016107c0aa805904fe0662071c0bf0dca003424e812700ce05fc11e808b1cb639740718fb31f3205f20a9c169032a054c0c681df1bc905fe05f84f9094a05fc13482d5005604a20bfc00d017e049c0db86e50952129427e81a502ce00ac076817f005e3cf414141a5824e003405f82d5012a05fc0d284dc812b129404a800c836f00040b28261039902462378463012105f60ec803e81df05f45c44089811203ba0cdc5690099055e1a58050827704ec0f58393036d04ce099854102ad064e06184c102050426084882d000105f60be853b032502be62180ae81a7014401a80d30399040e0618f5d017d004e645805080070c8c0284001800207240cd8127002610840818d9d0b2202ec617806305aa000a0f9c4df09ca336402841f1883e0142095c1551ffa04ac00e4047808e24f208dc0470235047e023811e81d3011c0744103808e040a009c0470025001e023800683df011c526413b808e04ea0f6c047142d07ae0238a788287011c0a141e9808e3ac20f3c0470ba9079602383d083c7011c55641e1808e1bfa0ebc0470db107560238a7a83a7011c53a41cd808e28920e5c04712fd072602387e8838b011c49141bd808e29f20ddc047115906e60238980836f011c53f41b5808e22aa0d9c047122506c60238a46835f011c3ad41ad808e249a0d5c047124106a60238844834f011c494419b808e20120ccc0471119065e02385c68317011c46b416d808e25c20b5c04710b5059e02382da82cb011c4834163808e293a0b0c1d5007d03be1a480508157011c524407b80f6014204dc047013603bc37f82d910d2011c422809b813601440558113809a16241a0887c8157026c2c480ef00a202ac20b84e5008e118c230878f117a001a055c0471156144c09f8f2d01de05fc231841905b2044c04f80aa81df011c04d828f0285026e02380ef02c2026c4088a4d1226226c023846102c6053c5244163808e014427283af028e1d6c20b82d907fe345c21f8f2305c2292c2c082450d0a0474311901302a9058661487710293011c44d40ef808e00ec48980470d95029601c803e810b144c09f4051808e02944be8051010a291465988a8810b011c48f8085103a16bc5354085808e02944be8051123e30a42d08a45010a058c077818b02d629aa077c047014a25f42e18771115102ee28a8f2d027d0296023891f01ee20741308a6a80a3011c05d891f02ca25f425a865d18aa05840a08de11af634646128a73137e291415e80c101de011c2c88c7507fa101c2018a23088601446ce80a48227011c26e85c3029e0efa077c047115102ee0238a70810b011c536403f808e0214077803f008e021407789c70176252c47484b50cba31540b08141030617240f789c3018a0b0c3f440bb808e0214077894b1d8a271a042c0470176168c2e180470292107c05d81a7010a1fa44e08113075221fc1fb89c28293011c2778fc102da011c05d85a30b85034e180830f1705021602381a7017627040698047138a161475e82c30b42270c0a48163136a02144374149808e0f1c230863f0c823cac4df8c5910dd034e26e80470176069c1dc83b7137e17344e140bb808e) (ReplayFast.packedGroup 6 0x3b0c2ff808d08c61bb2026c00d1d8602fa025c285007500f602180c3001a00cc01e4047808602940128513027e130c022c1dd0066040a010c30b004215242a08190808700ec063803e8003000408f4041800203a201dc00102c900e6000867a806b00040f0403180020712014c0010359009600081aa803b00040d440178002069a003c18b0003049c00b8001000e0094289801c804b00040e6401d824e005c2318419000211bc09f8e4d0dda3ed408b8e4a802f000444a81cd0a26000401a812703c6104434380750b3207c417f81990d2e1a4c324865107be047401f858100f6137c6718156800302ec000400b80b20192000c03f001600040528017024e009403d80c702fa01ec0f88ffd018e30bc031801d019200a45d7800c8017029401280010016049c0b581b5002a06ec01f839501f6031c08e805300120a1413d855b0141009601f8039007e031c093803108c61064000803b025e04c40eb848b00120094776856d0ade00ac050805b008602f2012c0310002009401dc0310002049c7da8ed10ac20bfc1d78e9b0c5a1a4c6b281b50062049c7da8ed10ada1064231858f007e03d406380390012012c0e0829d03b900c601f80c7000201347f88031023a06d406f8039041a084c0068019032500c6026856909ca054200ac0150752056200dc2d5000900460f8803a8003049c00080bb015a012400580110396074c04f801b009e1064231803f018e00240228765013a034437180048037002c0e583c7082e103c0a0861c8023049c000804900223fc402640118176027c01f812708c6106405d80c700121d9404240018002006c05d809f0162049c26e80bb007e031c0ec801100a9006e023812709ba06d40268ff1004d000605d809f0002006c013c06d007d006e04f800100e2049c26e801b008e049c26e8027009e06f41c78158804f06d40e781ba803700c4039807f0001002e005801b004e010405d805700fe027c04d80f1188602c400e805d00be04f202bc00b004e02ec04f8060808302ec0488089013e02ca013c1270016006c05d8049015a027c078802707fe01040e981d500ae06d2020c01b0109009e04f807f004e021a00dc1270016006c05d808300d201347878005024e01040244069813e1064231901700d20f9c004851a80d3027c02481dd056601a2041c00b0135006e00580bb013e002c04a800b0036018604d80b28037002c09384dd0176022403f80971886006c00e80a700c2044c002400b801609840da40258262049c20c846303ba0294041400b828e037404c849b001606740d084a90bfe146c012406580ca007204cc127084202e401f4083a02e132c041800d0186006606485fe802f005c00585ff0031024e01b8004811f04ec0ac4071813e028c059406f81de04dc5ae8547172d00f604785fe8077000c0378070806300b4039402f815a1372014c009018e3e0a002c149007607bc01e8163005206c40028513005e02ac01880af02d900c60fc8fd4805f052401d81ef036200f40b180050a26024c0148031013206cc054802f00f2053c2fa816d0236050405a818300060e22002c149007607bc0d880050156005401880b58a26052401d81ef082e024c01481b3015200bc03c8cfc813300f42998162800b0524014800502da02640d840af87ea06ca002c149007607bc01e8163035e10840a380af159e0ffc06e8483000a3c8c02c812b0aea3cd40c240af829200a40a780b6813305042f081b2812705241d4802880af108402b403d8b4606c40d9803d007e00ec0f78149035e0454049403d829206cc014830702d900ee0a48477036600ec0b681410052115420a8de1184a058c06080c5007a02ac29981390b75021e04d810880d3026c03f8108807b07bc15e82d902da050423e86cf036500a603481ef005205b401d81b2805306c403481ef00520e9405a81628053011c0bb80bb013e05e404c80ab0a66028c0c7810902e214ec03f803d027e021c0148172813301a40f783a508a211fc32f8c710cba011c1a981810366046c6db817b018202740844069836201a41c68049015a02ac1a98319082e139422e85131fe2187c17f80eb08c63bb40838e4d027d025604d80b080d3137401f81b10842011c0d780eb01763fc404c8001016201fc0448095019600740f6812519c5011e023803e80bb01740348147013602ba065c0511e2a01c205ec0e51e1102de07287888003044400040b3821a0002058c10f000101be037800080db01b4000406180c2000204fc09f000102b61db80008147036c000409b81ae000204cc0bd0001017e02f8000812f03fc000409581aa0002048c0cd00010226058800080ff02cc000405d80ba0002034c069000101e622e8d6680eb10440a2407386520c42028c34d00a101c61a3805080df0ed4028406d80f20142035c4e700a1019e19d805080c30184028406580ca014202cc07100a1015e1cc806a805f00bc0cd404980a20ee4000404780ea0002018c1f3007d00be23188bd000d008e037810b000100561d980508013032c0044011807208440e88231045200bc0248119015a202c0ba81a303cd002605f806700b2011c00480110856008c094813907720052011c067002208ec02c849d001a011c01181c70062025c09c805109ba083427280d280470164087801180b20034004804709fa))) (q (q (ReplayFast.packedGroup 4 0x92009c56107d200ea008c025024e117445780391fe20054013801100260bfc070403d804a0d4c22e8513082e139418c861f05fe3bb42b080238b0219f433f864d191210b42cb400180021a6c2f980248003009400e8023000100ce012845d0ac200ca016c051007a055a000c5a300023334016869e806f01240ac40218a4e0082019c03908fe3bb4014402d991217ca015c28f023500168208004801f003c0024023996a0012010cebf0009007e0b7800480331644002400d830e0012004c0a5007a007c0218009001a134c01f80190042011c022806a804300f4015813302d1006601e8020801b003401e801f003237340218161081200f402180c3004602fa00cc00d007e010c00c803d005a008c037402d817e08ec019804e8047033c1168022803300f400f8043020600b401e801f03ba396c03680190475003601e801f00860024025800d006d012e019802d017e08a40114037833e00f400f8043001200fc0e081bf006e0134064804b062a01f401d404d809a08f4027c08b0bfe028c26e808e806f010c004819f038206fc06180bf019200dc0258dbb007601dc760404b809603cc13d803a801b089c28d800c808f016c073401f898612f400f403d809e011c0938049014a00f2027c043008e019c0938049014a130c23781030066) (ReplayFast.packedGroup 3 0xda001c02508ba144c18b8007028211b400680310006105c2728ff1003a22bc23180130045003601280070002005c07e86a702be00ac0064009804a001c0a0846d024e117400a804100620d4c00e8421001600dc0628009057e00ac2c48c4f03120dd41bd4009804a000400b801901fa006c006800f02be007c004400b804a3fc401e88ae801300941a98141006a02043538ff706f6002c1f7867d0cba149c016800909be00cc2c0400d8032024c00d800c802b049c008c011005e0094093801108c6001c22e851302820ea400a841709ca007400985810cfa19fc3428c55191201e433985970aa610d47b14015802a)) (q (ReplayFast.packedGroup 1 0x100c0038001002e002c0188c9b0009002e01483170806001c0128001002e056c64d865d0c6a008411540038012001c0a0846d0006004402080310016) (ReplayFast.packedGroup 0 0x7409380030002005c01a82d910d1000e00180290012))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23465 : (runProg 6 (evenMask 217) (s23465,get4 s23465 0) p23465).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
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
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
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
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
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
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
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
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1666 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1777 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1804 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2008 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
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
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 0 [42, 44, 32] (by decide))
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
  have Z2199 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2200 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2219 := (m.upC 42 0 [46, 34] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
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
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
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
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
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
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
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
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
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
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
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
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3898 := (m.poolC true [11] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4149 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4571 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4689 := (m.poolC true [41, 62] [16] 0 0 (by decide))
  have Z4691 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z6261 := (m.poolC false [15, 30] [40] 0 0 (by decide))
  have Z6265 := (m.poolC false [15, 33] [40] 0 0 (by decide))
  have Z6277 := (m.poolC false [15, 53] [40] 0 0 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6577 := (m.poolC false [29, 39] [40] 0 0 (by decide))
  have Z6581 := (m.poolC false [29, 51] [40] 0 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6613 := (m.poolC false [30, 53] [40] 0 0 (by decide))
  have Z6657 := (m.poolC false [39, 53] [40] 0 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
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
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h16 h27 h28 h30 h56 h60 h62 h64 h78 h80 h87 h91 h102 h120 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u23 := (R u87 Z1148 87)
  have u92 := (R u28 Z1413 28)
  have u26 := (R u60 (R u28 (R u27 Z1417 27) 28) 60)
  have u32 := (R u60 (R u28 (R u27 Z1420 27) 28) 60)
  have u20 := (R u60 (R u28 (R u27 Z1422 27) 28) 60)
  have u12 := (R u60 (R u28 (R u27 Z1423 27) 28) 60)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u59 := (R u60 (R u43 (R u27 Z3009 27) 43) 60)
  have good : Claims4 f s23465 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4812,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1108,Z5474,Z1108,Z1108⟩,⟨(R u107 Z2233 107),Z7798,(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3491⟩,⟨⟨Z191,(R (R Z4958 u12 12) u102 102),Z191,Z191⟩,⟨(R Z1357 u92 92),(R Z5774 u32 32),(R Z1357 u92 92),(R Z1357 u92 92)⟩,(R (R Z2460 u16 16) u64 64),Z3860⟩,⟨⟨Z383,(R Z5097 u78 78),Z383,Z383⟩,⟨Z1742,(R Z6962 u30 30),Z1742,Z1742⟩,(R u113 Z2714 113),(R (R Z4151 u32 32) u78 78)⟩,⟨⟨Z724,(R Z5270 u32 32),Z724,Z724⟩,⟨Z2041,(R (R Z7377 u16 16) u80 80),Z2041,Z2041⟩,(R (R u60 (R Z3073 u59 59) 60) u64 64),Z4596⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4861 u32 32),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u87 Z1177 87),(R Z5607 u26 26),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨(R u107 Z2275 107),(R Z7852 u64 64),(R u107 Z2275 107),(R u107 Z2275 107)⟩,Z3654⟩,⟨⟨Z251,(R Z5005 u12 12),Z251,Z251⟩,⟨Z1513,Z6478,Z1513,Z1513⟩,(R u113 Z2513 113),Z3883⟩,⟨⟨Z477,(R (R (R Z5149 u32 32) u78 78) u102 102),Z477,Z477⟩,⟨Z1807,(R Z7036 u64 64),Z1807,Z1807⟩,(R (R (R Z2784 u102 102) u120 120) u126 126),Z4228⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5322 u20 20),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u56 Z2059 56),(R (R (R Z7397 u16 16) u64 64) u80 80),(R u56 Z2059 56),(R u56 Z2059 56)⟩,(R (R u62 (R Z3184 u30 30) 62) u64 64),Z4708⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R (R Z4908 u12 12) u26 26) u78 78),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1201,(R Z5642 u26 26),Z1201,Z1201⟩,(R u109 Z2323 109),Z3707⟩,⟨⟨Z300,(R (R Z5035 u12 12) u102 102),Z300,Z300⟩,⟨(R u27 Z1585 27),(R (R Z6766 u16 16) u80 80),(R u27 Z1585 27),(R u27 Z1585 27)⟩,(R u113 Z2553 113),(R Z4020 u102 102)⟩,⟨⟨(R u43 (R u27 Z531 27) 43),(R Z5182 u78 78),(R u43 (R u27 Z531 27) 43),(R u43 (R u27 Z531 27) 43)⟩,⟨Z1879,(R (R (R Z7311 u16 16) u30 30) u80 80),Z1879,Z1879⟩,(R u56 Z2850 56),(R Z4426 u26 26)⟩,⟨⟨(R u87 Z969 87),(R (R (R Z5374 u20 20) u32 32) u102 102),(R u87 Z969 87),(R u87 Z969 87)⟩,⟨(R (R Z2099 u102 102) u120 120),(R Z7655 u30 30),(R (R Z2099 u102 102) u120 120),(R (R Z2099 u102 102) u120 120)⟩,(R (R (R Z3311 u120 120) u124 124) u126 126),(R (R Z4755 u26 26) u78 78)⟩⟩,⟨⟨⟨Z174,(R Z4930 u12 12),Z174,Z174⟩,⟨Z1286,Z5732,Z1286,Z1286⟩,(R u62 (R u45 Z2339 45) 62),Z3760⟩,⟨⟨(R u87 Z346 87),(R Z5068 u78 78),(R u87 Z346 87),(R u87 Z346 87)⟩,⟨Z1660,Z6889,Z1660,Z1660⟩,(R u60 (R u56 Z2633 56) 60),(R Z4096 u12 12)⟩,⟨⟨(R u45 Z622 45),(R Z5236 u26 26),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1950,(R (R (R Z7342 u16 16) u64 64) u80 80),Z1950,Z1950⟩,Z2946,(R Z4524 u102 102)⟩,⟨⟨(R Z1065 u23 23),(R (R Z5435 u26 26) u102 102),(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z2199,(R Z7686 u64 64),Z2199,Z2199⟩,Z3395,Z4783⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4830 u26 26) u102 102),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1126,(R Z5481 u102 102),Z1126,Z1126⟩,⟨(R u107 Z2241 107),(R Z7817 u64 64),(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z3521⟩,⟨⟨(R u1 Z207 1),(R Z4965 u12 12),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u28 (R u27 Z1362 27) 28),Z5806,(R u28 (R u27 Z1362 27) 28),(R u28 (R u27 Z1362 27) 28)⟩,(R Z2483 u80 80),Z3866⟩,⟨⟨(R Z400 u80 80),(R (R Z5118 u26 26) u78 78),(R Z400 u80 80),(R Z400 u80 80)⟩,⟨Z1771,Z6976,Z1771,Z1771⟩,(R u113 Z2725 113),(R Z4166 u78 78)⟩,⟨⟨(R Z749 u16 16),(R Z5277 u102 102),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z2047,(R (R Z7384 u16 16) u80 80),Z2047,Z2047⟩,(R u62 (R u45 Z3115 45) 62),(R Z4628 u102 102)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4870,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u87 Z1186 87),(R (R Z5611 u26 26) u32 32),(R u87 Z1186 87),(R u87 Z1186 87)⟩,(R u45 Z2301 45),Z3671⟩,⟨⟨Z262,(R (R Z5012 u12 12) u32 32),Z262,Z262⟩,⟨Z1517,Z6613,Z1517,Z1517⟩,(R u113 Z2517 113),(R Z3974 u12 12)⟩,⟨⟨Z495,(R (R Z5156 u32 32) u78 78),Z495,Z495⟩,⟨Z1837,(R (R Z7066 u16 16) u80 80),Z1837,Z1837⟩,(R u56 Z2790 56),(R (R Z4276 u20 20) u32 32)⟩,⟨⟨Z921,(R (R Z5343 u20 20) u26 26),Z921,Z921⟩,⟨(R u56 Z2065 56),(R Z7425 u30 30),(R u56 Z2065 56),(R u56 Z2065 56)⟩,(R (R Z3236 u59 59) u64 64),(R Z4736 u12 12)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R (R Z4913 u12 12) u78 78) u102 102),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u87 Z1229 87),(R Z5710 u32 32),(R u87 Z1229 87),(R u87 Z1229 87)⟩,(R u109 Z2327 109),Z3713⟩,⟨⟨Z318,(R Z5042 u12 12),Z318,Z318⟩,⟨Z1601,(R (R Z6773 u16 16) u80 80),Z1601,Z1601⟩,(R u113 Z2557 113),(R (R Z4052 u12 12) u78 78)⟩,⟨⟨(R u107 Z547 107),(R Z5197 u20 20),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1886,(R (R (R Z7323 u16 16) u30 30) u80 80),Z1886,Z1886⟩,(R u56 Z2859 56),(R (R Z4438 u26 26) u102 102)⟩,⟨⟨Z1027,(R (R Z5381 u20 20) u32 32),Z1027,Z1027⟩,⟨(R u45 (R u43 Z2113 43) 45),Z7660,(R u45 (R u43 Z2113 43) 45),(R u45 (R u43 Z2113 43) 45)⟩,(R (R (R Z3316 u120 120) u124 124) u126 126),(R Z4762 u78 78)⟩⟩,⟨⟨⟨Z178,(R (R Z4937 u12 12) u20 20),Z178,Z178⟩,⟨(R Z1306 u91 91),Z5746,(R Z1306 u91 91),(R Z1306 u91 91)⟩,(R u45 (R u43 Z2393 43) 45),Z3764⟩,⟨⟨Z356,(R (R (R Z5078 u20 20) u32 32) u78 78),Z356,Z356⟩,⟨(R (R Z1674 u80 80) u92 92),(R (R Z6919 u16 16) u80 80),(R (R Z1674 u80 80) u92 92),(R (R Z1674 u80 80) u92 92)⟩,Z2670,(R Z4118 u12 12)⟩,⟨⟨(R u109 Z657 109),(R Z5240 u26 26),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1965,(R (R (R Z7362 u16 16) u30 30) u80 80),Z1965,Z1965⟩,(R u62 (R u60 Z2958 60) 62),Z4536⟩,⟨⟨Z1076,(R Z5442 u26 26),Z1076,Z1076⟩,⟨Z2204,(R (R Z7775 u30 30) u64 64),Z2204,Z2204⟩,Z3452,(R (R Z4789 u20 20) u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4849 u32 32),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1138,Z5488,Z1138,Z1138⟩,⟨(R u60 (R u43 Z2245 43) 60),Z7837,(R u60 (R u43 Z2245 43) 60),(R u60 (R u43 Z2245 43) 60)⟩,Z3589⟩,⟨⟨(R u65 Z227 65),(R (R (R Z4983 u12 12) u26 26) u102 102),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1477,(R Z5827 u102 102),Z1477,Z1477⟩,(R u49 Z2505 49),Z3875⟩,⟨⟨(R Z405 u80 80),(R (R Z5126 u26 26) u78 78),(R Z405 u80 80),(R Z405 u80 80)⟩,⟨(R Z1779 u102 102),(R Z7007 u30 30),(R Z1779 u102 102),(R Z1779 u102 102)⟩,(R u56 Z2746 56),(R Z4190 u20 20)⟩,⟨⟨(R Z773 u80 80),Z5302,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z2051,(R (R Z7388 u16 16) u80 80),Z2051,Z2051⟩,(R u109 Z3147 109),Z4656⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4883,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u87 Z1191 87),(R Z5618 u26 26),(R u87 Z1191 87),(R u87 Z1191 87)⟩,(R u45 Z2309 45),Z3677⟩,⟨⟨Z276,(R (R Z5016 u12 12) u32 32),Z276,Z276⟩,⟨Z1550,Z6713,Z1550,Z1550⟩,(R u113 Z2521 113),(R Z3988 u20 20)⟩,⟨⟨Z505,(R Z5160 u78 78),Z505,Z505⟩,⟨Z1853,(R (R Z7175 u16 16) u80 80),Z1853,Z1853⟩,(R u87 Z2831 87),(R Z4295 u20 20)⟩,⟨⟨Z926,(R (R Z5347 u20 20) u26 26),Z926,Z926⟩,⟨(R u56 Z2069 56),(R (R Z7460 u30 30) u64 64),(R u56 Z2069 56),(R u56 Z2069 56)⟩,Z3242,(R Z4742 u12 12)⟩⟩,⟨⟨⟨Z139,(R (R Z4920 u12 12) u78 78),Z139,Z139⟩,⟨(R u87 Z1235 87),Z5718,(R u87 Z1235 87),(R u87 Z1235 87)⟩,(R u45 Z2331 45),Z3719⟩,⟨⟨Z330,(R Z5058 u78 78),Z330,Z330⟩,⟨Z1608,Z6821,Z1608,Z1608⟩,(R u113 Z2603 113),(R (R Z4070 u12 12) u26 26)⟩,⟨⟨Z593,(R Z5203 u20 20),Z593,Z593⟩,⟨Z1890,(R (R Z7330 u16 16) u80 80),Z1890,Z1890⟩,(R (R u56 Z2865 56) u64 64),(R Z4448 u26 26)⟩,⟨⟨(R Z1036 u92 92),(R Z5389 u20 20),(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z7675,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,Z3324,Z4769⟩⟩,⟨⟨⟨Z182,(R (R (R Z4944 u12 12) u20 20) u102 102),Z182,Z182⟩,⟨Z1343,(R Z5756 u32 32),Z1343,Z1343⟩,(R u109 (R u107 Z2419 107) 109),Z3827⟩,⟨⟨Z363,(R (R Z5087 u20 20) u78 78),Z363,Z363⟩,⟨Z1678,(R (R Z6928 u16 16) u80 80),Z1678,Z1678⟩,(R (R Z2680 u120 120) u124 124),(R (R Z4128 u20 20) u78 78)⟩,⟨⟨(R u109 Z664 109),(R Z5258 u32 32),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1969,(R (R (R Z7367 u16 16) u30 30) u80 80),Z1969,Z1969⟩,(R (R Z2993 u124 124) u126 126),(R Z4564 u32 32)⟩,⟨⟨Z1095,Z5458,Z1095,Z1095⟩,⟨(R u43 Z2214 43),(R (R Z7786 u30 30) u64 64),(R u43 Z2214 43),(R u43 Z2214 43)⟩,Z3458,(R Z4800 u26 26)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4854,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1144,(R Z5599 u26 26),Z1144,Z1144⟩,⟨(R u107 Z2269 107),Z7843,(R u107 Z2269 107),(R u107 Z2269 107)⟩,Z3632⟩,⟨⟨(R u65 Z237 65),(R (R Z4990 u12 12) u26 26),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1500,(R (R Z6261 u16 16) u80 80),Z1500,Z1500⟩,(R u113 Z2509 113),Z3879⟩,⟨⟨(R u65 Z440 65),(R Z5142 u78 78),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u43 Z1789 43),(R Z7026 u64 64),(R u43 Z1789 43),(R u43 Z1789 43)⟩,(R u62 Z2754 62),Z4212⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z5317 u20 20) u32 32),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u56 Z2055 56),(R (R Z7393 u16 16) u80 80),(R u56 Z2055 56),(R u56 Z2055 56)⟩,(R (R u62 (R Z3180 u30 30) 62) u64 64),Z4689⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4897,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u87 Z1196 87),(R (R Z5626 u26 26) u102 102),(R u87 Z1196 87),(R u87 Z1196 87)⟩,(R u109 Z2314 109),Z3683⟩,⟨⟨(R Z296 u102 102),(R Z5028 u12 12),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R (R Z1570 u78 78) u126 126),(R Z6730 u64 64),(R (R Z1570 u78 78) u126 126),(R (R Z1570 u78 78) u126 126)⟩,(R u113 Z2549 113),Z4008⟩,⟨⟨(R Z510 u78 78),(R (R Z5167 u78 78) u102 102),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1867,(R (R Z7295 u16 16) u80 80),Z1867,Z1867⟩,(R u56 Z2843 56),(R Z4340 u102 102)⟩,⟨⟨Z932,(R (R Z5365 u20 20) u102 102),Z932,Z932⟩,⟨Z2093,(R Z7601 u30 30),Z2093,Z2093⟩,Z3261,(R Z4746 u12 12)⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),(R Z4926 u12 12),(R (R Z166 u12 12) u20 20),(R (R Z166 u12 12) u20 20)⟩,⟨Z1244,(R Z5725 u102 102),Z1244,Z1244⟩,(R u62 (R u45 Z2335 45) 62),Z3739⟩,⟨⟨Z335,(R Z5064 u78 78),Z335,Z335⟩,⟨(R u87 Z1618 87),Z6858,(R u87 Z1618 87),(R u87 Z1618 87)⟩,(R u113 Z2614 113),(R (R Z4082 u12 12) u32 32)⟩,⟨⟨(R Z615 u92 92),Z5213,(R Z615 u92 92),(R Z615 u92 92)⟩,⟨(R u109 Z1930 109),(R (R Z7337 u16 16) u80 80),(R u109 Z1930 109),(R u109 Z1930 109)⟩,(R u113 Z2924 113),(R Z4468 u26 26)⟩,⟨⟨(R Z1041 u92 92),(R Z5407 u20 20),(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨Z2175,Z7679,Z2175,Z2175⟩,Z3353,Z4775⟩⟩,⟨⟨⟨Z186,(R (R Z4953 u12 12) u26 26),Z186,Z186⟩,⟨Z1353,(R (R Z5763 u32 32) u102 102),Z1353,Z1353⟩,(R Z2456 u64 64),Z3837⟩,⟨⟨Z372,(R Z5093 u78 78),Z372,Z372⟩,⟨(R u113 (R u65 Z1714 65) 113),Z6934,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,(R u49 Z2700 49),(R (R Z4140 u26 26) u78 78)⟩,⟨⟨(R (R Z694 u16 16) u30 30),Z5263,(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨Z2018,(R (R Z7372 u16 16) u80 80),Z2018,Z2018⟩,(R u107 Z3037 107),(R Z4571 u32 32)⟩,⟨⟨Z1101,(R (R Z5465 u32 32) u102 102),Z1101,Z1101⟩,⟨(R (R u43 Z2225 43) u59 59),(R (R Z7793 u30 30) u64 64),(R (R u43 Z2225 43) u59 59),(R (R u43 Z2225 43) u59 59)⟩,Z3464,(R Z4805 u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z4827 u26 26),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1111,Z5475,Z1111,Z1111⟩,⟨(R u107 Z2238 107),Z7803,(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z3495⟩,⟨⟨Z192,(R Z4959 u12 12),Z192,Z192⟩,⟨Z1358,(R Z5778 u32 32),Z1358,Z1358⟩,Z2475,Z3861⟩,⟨⟨Z386,(R Z5101 u78 78),Z386,Z386⟩,⟨Z1743,Z6967,Z1743,Z1743⟩,(R u113 Z2718 113),(R (R Z4152 u32 32) u78 78)⟩,⟨⟨(R Z746 u16 16),(R Z5271 u32 32),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z2043,(R (R Z7378 u16 16) u80 80),Z2043,Z2043⟩,Z3105,Z4604⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4862 u32 32),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u87 Z1178 87),(R (R Z5608 u26 26) u32 32),(R u87 Z1178 87),(R u87 Z1178 87)⟩,(R u107 Z2277 107),Z3656⟩,⟨⟨Z258,(R Z5006 u12 12),Z258,Z258⟩,⟨Z1514,(R Z6577 u30 30),Z1514,Z1514⟩,(R u113 Z2514 113),Z3884⟩,⟨⟨(R (R Z483 u12 12) u26 26),(R (R Z5150 u32 32) u78 78),(R (R Z483 u12 12) u26 26),(R (R Z483 u12 12) u26 26)⟩,⟨(R u107 Z1815 107),(R (R Z7056 u16 16) u80 80),(R u107 Z1815 107),(R u107 Z1815 107)⟩,(R (R Z2785 u102 102) u126 126),Z4232⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5326 u20 20),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u56 Z2061 56),Z7411,(R u56 Z2061 56),(R u56 Z2061 56)⟩,Z3211,(R (R Z4733 u12 12) u78 78)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4910 u12 12) u78 78),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u56 Z1217 56),(R Z5646 u26 26),(R u56 Z1217 56),(R u56 Z1217 56)⟩,(R u109 Z2324 109),Z3708⟩,⟨⟨Z305,(R Z5036 u12 12),Z305,Z305⟩,⟨Z1588,(R (R Z6767 u16 16) u80 80),Z1588,Z1588⟩,(R u113 Z2554 113),Z4026⟩,⟨⟨(R u43 (R u27 Z532 27) 43),(R Z5186 u78 78),(R u43 (R u27 Z532 27) 43),(R u43 (R u27 Z532 27) 43)⟩,⟨Z1882,(R (R (R Z7319 u16 16) u64 64) u80 80),Z1882,Z1882⟩,(R u56 Z2852 56),(R Z4428 u26 26)⟩,⟨⟨(R Z986 u91 91),(R (R Z5375 u20 20) u32 32),(R Z986 u91 91),(R Z986 u91 91)⟩,⟨(R Z2100 u120 120),(R Z7656 u30 30),(R Z2100 u120 120),(R Z2100 u120 120)⟩,(R (R (R Z3312 u120 120) u124 124) u126 126),(R Z4757 u78 78)⟩⟩,⟨⟨⟨Z175,(R Z4931 u12 12),Z175,Z175⟩,⟨Z1287,Z5733,Z1287,Z1287⟩,(R u109 Z2356 109),Z3761⟩,⟨⟨Z348,(R (R Z5073 u20 20) u78 78),Z348,Z348⟩,⟨Z1666,Z6895,Z1666,Z1666⟩,(R u60 (R u56 Z2639 56) 60),(R Z4098 u12 12)⟩,⟨⟨(R u45 Z628 45),(R (R Z5237 u26 26) u32 32),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1953,(R (R (R Z7344 u16 16) u30 30) u80 80),Z1953,Z1953⟩,(R u62 (R u60 Z2947 60) 62),Z4528⟩,⟨⟨(R u87 Z1070 87),(R Z5436 u26 26),(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨Z2200,(R Z7771 u30 30),Z2200,Z2200⟩,Z3399,(R Z4784 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4832 u26 26),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1129,(R Z5482 u102 102),Z1129,Z1129⟩,⟨Z2242,Z7833,Z2242,Z2242⟩,Z3524⟩,⟨⟨(R u65 Z221 65),(R (R Z4980 u12 12) u26 26),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u28 (R u27 Z1365 27) 28),Z5810,(R u28 (R u27 Z1365 27) 28),(R u28 (R u27 Z1365 27) 28)⟩,(R Z2484 u80 80),Z3868⟩,⟨⟨Z402,(R (R (R Z5119 u26 26) u78 78) u102 102),Z402,Z402⟩,⟨Z1772,Z6978,Z1772,Z1772⟩,(R u113 Z2726 113),(R Z4168 u78 78)⟩,⟨⟨Z750,Z5280,Z750,Z750⟩,⟨Z2048,(R (R Z7385 u16 16) u80 80),Z2048,Z2048⟩,(R u45 Z3121 45),(R Z4632 u102 102)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4877 u102 102),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u87 Z1187 87),(R (R Z5612 u26 26) u32 32),(R u87 Z1187 87),(R u87 Z1187 87)⟩,(R u45 Z2306 45),Z3672⟩,⟨⟨Z263,(R (R (R Z5013 u12 12) u32 32) u102 102),Z263,Z263⟩,⟨Z1518,Z6657,Z1518,Z1518⟩,(R u113 Z2518 113),(R Z3976 u12 12)⟩,⟨⟨Z499,(R (R Z5157 u78 78) u102 102),Z499,Z499⟩,⟨Z1840,(R (R (R Z7067 u16 16) u64 64) u80 80),Z1840,Z1840⟩,(R u56 Z2793 56),(R Z4288 u20 20)⟩,⟨⟨Z922,(R (R (R Z5344 u20 20) u26 26) u102 102),Z922,Z922⟩,⟨(R u56 Z2066 56),Z7426,(R u56 Z2066 56),(R u56 Z2066 56)⟩,(R Z3237 u59 59),(R (R Z4738 u12 12) u26 26)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4914 u12 12) u78 78),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u87 Z1230 87),(R Z5711 u32 32),(R u87 Z1230 87),(R u87 Z1230 87)⟩,(R u109 Z2328 109),Z3715⟩,⟨⟨(R Z323 u23 23),(R Z5046 u12 12),(R Z323 u23 23),(R Z323 u23 23)⟩,⟨Z1602,(R (R Z6775 u16 16) u80 80),Z1602,Z1602⟩,(R u113 Z2558 113),(R Z4056 u12 12)⟩,⟨⟨(R u107 Z551 107),(R (R Z5198 u20 20) u32 32),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1887,(R (R Z7325 u16 16) u80 80),Z1887,Z1887⟩,(R (R u56 Z2861 56) u64 64),(R Z4442 u26 26)⟩,⟨⟨Z1028,(R (R Z5382 u20 20) u102 102),Z1028,Z1028⟩,⟨(R u45 (R u43 Z2114 43) 45),Z7663,(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,Z3319,(R Z4763 u78 78)⟩⟩,⟨⟨⟨Z179,(R (R (R Z4939 u12 12) u20 20) u26 26),Z179,Z179⟩,⟨Z1338,(R (R Z5753 u32 32) u102 102),Z1338,Z1338⟩,(R u45 (R u43 Z2394 43) 45),Z3769⟩,⟨⟨Z357,(R (R (R Z5080 u20 20) u78 78) u102 102),Z357,Z357⟩,⟨(R Z1675 u80 80),(R (R Z6920 u16 16) u80 80),(R Z1675 u80 80),(R Z1675 u80 80)⟩,(R (R Z2675 u120 120) u124 124),(R Z4120 u12 12)⟩,⟨⟨(R u109 Z659 109),(R Z5241 u26 26),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1966,(R (R (R Z7364 u16 16) u30 30) u80 80),Z1966,Z1966⟩,(R u62 Z2963 62),Z4552⟩,⟨⟨(R u87 Z1082 87),Z5455,(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨Z2205,(R (R Z7781 u30 30) u64 64),Z2205,Z2205⟩,Z3454,(R Z4790 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4850,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1141,Z5498,Z1141,Z1141⟩,⟨(R u43 Z2247 43),(R Z7839 u64 64),(R u43 Z2247 43),(R u43 Z2247 43)⟩,Z3591⟩,⟨⟨(R u65 Z231 65),(R (R Z4984 u12 12) u26 26),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R Z1489 u30 30),Z5838,(R Z1489 u30 30),(R Z1489 u30 30)⟩,(R u113 Z2506 113),Z3876⟩,⟨⟨(R u1 Z414 1),(R (R Z5138 u32 32) u78 78),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z1780 u102 102),Z7012,(R Z1780 u102 102),(R Z1780 u102 102)⟩,(R u62 (R u56 Z2748 56) 62),(R Z4192 u20 20)⟩,⟨⟨(R Z774 u80 80),Z5306,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u56 Z2052 56),(R (R Z7390 u16 16) u80 80),(R u56 Z2052 56),(R u56 Z2052 56)⟩,(R u109 Z3151 109),Z4672⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4888,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u87 Z1192 87),(R Z5620 u26 26),(R u87 Z1192 87),(R u87 Z1192 87)⟩,(R u45 Z2310 45),Z3679⟩,⟨⟨Z285,(R (R Z5020 u12 12) u32 32),Z285,Z285⟩,⟨Z1556,(R (R Z6715 u16 16) u80 80),Z1556,Z1556⟩,(R u49 Z2525 49),(R Z3998 u26 26)⟩,⟨⟨(R Z506 u78 78),(R Z5164 u78 78),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1856,(R (R Z7184 u16 16) u80 80),Z1856,Z1856⟩,(R u87 Z2833 87),(R Z4318 u26 26)⟩,⟨⟨Z927,(R (R Z5351 u20 20) u26 26),Z927,Z927⟩,⟨Z2080,(R Z7569 u30 30),Z2080,Z2080⟩,Z3246,(R (R Z4743 u12 12) u102 102)⟩⟩,⟨⟨⟨Z141,(R (R Z4921 u12 12) u20 20),Z141,Z141⟩,⟨Z1238,Z5719,Z1238,Z1238⟩,(R u62 (R u45 Z2332 45) 62),Z3722⟩,⟨⟨Z331,(R (R Z5060 u26 26) u78 78),Z331,Z331⟩,⟨(R u87 Z1612 87),(R Z6828 u64 64),(R u87 Z1612 87),(R u87 Z1612 87)⟩,(R u113 Z2604 113),(R (R Z4072 u12 12) u26 26)⟩,⟨⟨(R (R Z612 u80 80) u92 92),(R Z5207 u20 20),(R (R Z612 u80 80) u92 92),(R (R Z612 u80 80) u92 92)⟩,⟨(R u45 Z1892 45),(R (R (R Z7331 u16 16) u64 64) u80 80),(R u45 Z1892 45),(R u45 Z1892 45)⟩,(R (R u56 Z2866 56) u64 64),(R Z4450 u26 26)⟩,⟨⟨(R Z1037 u92 92),(R (R Z5390 u20 20) u102 102),(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z7676,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,Z3325,(R Z4771 u26 26)⟩⟩,⟨⟨⟨Z183,(R (R Z4946 u12 12) u20 20),Z183,Z183⟩,⟨Z1350,(R Z5760 u32 32),Z1350,Z1350⟩,(R u109 (R u107 Z2420 107) 109),Z3829⟩,⟨⟨Z365,(R (R Z5089 u26 26) u78 78),Z365,Z365⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z6929 u16 16) u80 80),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,Z2681,(R Z4130 u78 78)⟩,⟨⟨(R Z665 u78 78),Z5259,(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1996,(R (R (R Z7368 u16 16) u30 30) u80 80),Z1996,Z1996⟩,(R (R Z2994 u124 124) u126 126),(R Z4566 u32 32)⟩,⟨⟨Z1096,Z5459,Z1096,Z1096⟩,⟨(R u43 Z2216 43),(R Z7788 u30 30),(R u43 Z2216 43),(R u43 Z2216 43)⟩,Z3460,Z4802⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4858,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1145,(R (R Z5600 u26 26) u102 102),Z1145,Z1145⟩,⟨(R u107 Z2270 107),(R Z7845 u64 64),(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z3637⟩,⟨⟨(R u65 Z239 65),(R (R Z5002 u12 12) u32 32),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1501,(R (R Z6265 u16 16) u80 80),Z1501,Z1501⟩,(R u113 Z2510 113),Z3880⟩,⟨⟨Z455,(R Z5143 u78 78),Z455,Z455⟩,⟨(R u43 Z1801 43),Z7027,(R u43 Z1801 43),(R u43 Z1801 43)⟩,(R (R (R Z2781 u102 102) u120 120) u126 126),(R Z4216 u32 32)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z5318 u20 20),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z2056,(R (R (R Z7394 u16 16) u64 64) u80 80),Z2056,Z2056⟩,(R (R u62 (R Z3181 u30 30) 62) u64 64),Z4691⟩⟩,⟨⟨⟨Z87,(R (R Z4904 u12 12) u78 78),Z87,Z87⟩,⟨(R u87 Z1197 87),(R (R Z5627 u26 26) u102 102),(R u87 Z1197 87),(R u87 Z1197 87)⟩,(R u109 Z2315 109),Z3684⟩,⟨⟨(R (R Z297 u78 78) u102 102),(R (R Z5029 u12 12) u102 102),(R (R Z297 u78 78) u102 102),(R (R Z297 u78 78) u102 102)⟩,⟨(R (R Z1571 u78 78) u126 126),(R (R Z6732 u16 16) u80 80),(R (R Z1571 u78 78) u126 126),(R (R Z1571 u78 78) u126 126)⟩,(R u113 Z2550 113),(R Z4010 u32 32)⟩,⟨⟨(R Z511 u78 78),(R (R Z5171 u78 78) u102 102),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1874,(R (R (R Z7298 u16 16) u30 30) u80 80),Z1874,Z1874⟩,(R u56 Z2844 56),Z4344⟩,⟨⟨Z933,(R Z5368 u20 20),Z933,Z933⟩,⟨(R (R Z2096 u102 102) u120 120),(R (R Z7604 u30 30) u64 64),(R (R Z2096 u102 102) u120 120),(R (R Z2096 u102 102) u120 120)⟩,Z3262,(R Z4750 u12 12)⟩⟩,⟨⟨⟨(R (R Z167 u12 12) u20 20),(R (R Z4927 u12 12) u32 32),(R (R Z167 u12 12) u20 20),(R (R Z167 u12 12) u20 20)⟩,⟨(R Z1253 u120 120),(R Z5726 u102 102),(R Z1253 u120 120),(R Z1253 u120 120)⟩,(R u45 Z2336 45),Z3756⟩,⟨⟨(R u87 Z336 87),(R (R Z5065 u78 78) u102 102),(R u87 Z336 87),(R u87 Z336 87)⟩,⟨(R Z1621 u91 91),(R Z6880 u64 64),(R Z1621 u91 91),(R Z1621 u91 91)⟩,(R u113 Z2616 113),(R (R Z4084 u12 12) u32 32)⟩,⟨⟨(R (R Z616 u80 80) u92 92),(R Z5214 u102 102),(R (R Z616 u80 80) u92 92),(R (R Z616 u80 80) u92 92)⟩,⟨(R u109 Z1931 109),(R (R Z7339 u16 16) u80 80),(R u109 Z1931 109),(R u109 Z1931 109)⟩,(R u113 Z2928 113),(R Z4514 u32 32)⟩,⟨⟨Z1042,(R Z5411 u20 20),Z1042,Z1042⟩,⟨Z2176,(R Z7681 u64 64),Z2176,Z2176⟩,Z3357,(R Z4776 u102 102)⟩⟩,⟨⟨⟨Z187,(R Z4955 u12 12),Z187,Z187⟩,⟨(R Z1354 u92 92),(R (R Z5767 u32 32) u102 102),(R Z1354 u92 92),(R Z1354 u92 92)⟩,(R Z2457 u16 16),Z3854⟩,⟨⟨(R Z375 u16 16),(R (R Z5094 u78 78) u102 102),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z6937 u30 30),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,(R u113 Z2708 113),(R Z4148 u78 78)⟩,⟨⟨(R (R Z695 u16 16) u30 30),Z5267,(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨Z2020,(R (R Z7373 u16 16) u80 80),Z2020,Z2020⟩,(R u107 Z3042 107),(R Z4572 u32 32)⟩,⟨⟨Z1102,(R Z5466 u32 32),Z1102,Z1102⟩,⟨(R u107 Z2228 107),(R (R Z7795 u30 30) u64 64),(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z3465,Z4806⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4828 u26 26) u32 32),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1114,Z5476,Z1114,Z1114⟩,⟨(R u107 Z2239 107),(R Z7807 u64 64),(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z3517⟩,⟨⟨Z193,(R Z4960 u12 12),Z193,Z193⟩,⟨(R Z1359 u92 92),(R Z5782 u32 32),(R Z1359 u92 92),(R Z1359 u92 92)⟩,Z2478,Z3862⟩,⟨⟨Z392,(R (R Z5116 u26 26) u78 78),Z392,Z392⟩,⟨Z1754,(R Z6973 u30 30),Z1754,Z1754⟩,(R u113 Z2719 113),(R (R Z4160 u78 78) u102 102)⟩,⟨⟨(R Z747 u16 16),(R Z5272 u32 32),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z2044,(R (R Z7379 u16 16) u80 80),Z2044,Z2044⟩,(R u62 (R u45 Z3108 45) 62),(R Z4624 u102 102)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4863 u32 32),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u87 Z1184 87),(R (R (R Z5609 u26 26) u32 32) u102 102),(R u87 Z1184 87),(R u87 Z1184 87)⟩,(R u45 Z2299 45),Z3658⟩,⟨⟨Z260,(R Z5007 u12 12),Z260,Z260⟩,⟨Z1515,(R Z6581 u30 30),Z1515,Z1515⟩,(R u113 Z2515 113),Z3885⟩,⟨⟨Z488,(R (R Z5151 u32 32) u78 78),Z488,Z488⟩,⟨(R u107 Z1819 107),(R (R (R Z7059 u16 16) u30 30) u80 80),(R u107 Z1819 107),(R u107 Z1819 107)⟩,(R (R (R Z2786 u102 102) u120 120) u126 126),Z4236⟩,⟨⟨(R Z906 u20 20),(R (R Z5341 u20 20) u26 26),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u56 Z2063 56),(R Z7414 u30 30),(R u56 Z2063 56),(R u56 Z2063 56)⟩,(R (R Z3232 u59 59) u64 64),(R Z4734 u12 12)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R (R Z4911 u12 12) u32 32) u78 78),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R (R Z1222 u20 20) u23 23) u32 32),(R Z5708 u32 32),(R (R (R Z1222 u20 20) u23 23) u32 32),(R (R (R Z1222 u20 20) u23 23) u32 32)⟩,(R u109 Z2325 109),Z3710⟩,⟨⟨Z309,(R Z5037 u12 12),Z309,Z309⟩,⟨(R u27 Z1591 27),(R (R (R Z6770 u16 16) u30 30) u80 80),(R u27 Z1591 27),(R u27 Z1591 27)⟩,(R u113 Z2555 113),Z4028⟩,⟨⟨(R u107 Z542 107),(R Z5193 u20 20),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1884,(R (R Z7320 u16 16) u80 80),Z1884,Z1884⟩,(R u56 Z2853 56),(R (R Z4430 u26 26) u32 32)⟩,⟨⟨Z1019,(R (R Z5376 u20 20) u32 32),Z1019,Z1019⟩,⟨(R (R Z2101 u102 102) u120 120),(R Z7657 u30 30),(R (R Z2101 u102 102) u120 120),(R (R Z2101 u102 102) u120 120)⟩,(R (R Z3313 u124 124) u126 126),(R (R Z4758 u32 32) u78 78)⟩⟩,⟨⟨⟨Z176,(R Z4932 u12 12),Z176,Z176⟩,⟨(R Z1301 u91 91),Z5738,(R Z1301 u91 91),(R Z1301 u91 91)⟩,(R (R (R Z2381 u78 78) u102 102) u126 126),Z3762⟩,⟨⟨Z353,(R (R (R Z5075 u20 20) u26 26) u78 78),Z353,Z353⟩,⟨(R (R Z1672 u80 80) u92 92),(R Z6900 u64 64),(R (R Z1672 u80 80) u92 92),(R (R Z1672 u80 80) u92 92)⟩,(R u60 (R u56 Z2645 56) 60),(R Z4100 u12 12)⟩,⟨⟨(R u45 Z634 45),(R Z5238 u26 26),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1962,(R (R Z7351 u16 16) u80 80),Z1962,Z1962⟩,(R u62 Z2952 62),Z4532⟩,⟨⟨(R u87 Z1071 87),(R Z5437 u26 26),(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z2202,(R Z7772 u30 30),Z2202,Z2202⟩,Z3417,(R (R Z4786 u20 20) u26 26)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4833 u26 26),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1130,(R Z5483 u102 102),Z1130,Z1130⟩,⟨(R u43 Z2243 43),Z7834,(R u43 Z2243 43),(R u43 Z2243 43)⟩,Z3531⟩,⟨⟨(R u65 Z225 65),(R (R (R Z4981 u12 12) u26 26) u32 32),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u27 Z1372 27),(R Z5817 u102 102),(R u27 Z1372 27),(R u27 Z1372 27)⟩,(R Z2485 u80 80),Z3873⟩,⟨⟨(R Z403 u80 80),(R (R Z5121 u26 26) u78 78),(R Z403 u80 80),(R Z403 u80 80)⟩,⟨Z1777,(R Z6981 u64 64),Z1777,Z1777⟩,Z2734,(R Z4172 u78 78)⟩,⟨⟨Z764,(R Z5286 u102 102),Z764,Z764⟩,⟨Z2049,(R (R Z7386 u16 16) u80 80),Z2049,Z2049⟩,(R u109 Z3143 109),(R Z4648 u102 102)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4878 u102 102),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u87 Z1188 87),(R (R Z5616 u26 26) u32 32),(R u87 Z1188 87),(R u87 Z1188 87)⟩,(R u45 Z2307 45),Z3674⟩,⟨⟨Z265,(R (R Z5014 u12 12) u32 32),Z265,Z265⟩,⟨Z1546,Z6674,Z1546,Z1546⟩,(R u113 Z2519 113),(R Z3980 u78 78)⟩,⟨⟨Z500,(R Z5158 u78 78),Z500,Z500⟩,⟨Z1849,Z7112,Z1849,Z1849⟩,(R u56 Z2795 56),(R Z4293 u20 20)⟩,⟨⟨Z923,(R (R Z5345 u20 20) u26 26),Z923,Z923⟩,⟨Z2067,Z7430,Z2067,Z2067⟩,Z3239,(R Z4740 u12 12)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4915 u12 12) u78 78),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u87 Z1232 87),(R Z5712 u32 32),(R u87 Z1232 87),(R u87 Z1232 87)⟩,Z2329,Z3716⟩,⟨⟨Z328,(R Z5050 u12 12),Z328,Z328⟩,⟨(R u87 Z1606 87),(R (R (R Z6778 u16 16) u64 64) u80 80),(R u87 Z1606 87),(R u87 Z1606 87)⟩,(R u49 Z2578 49),(R (R Z4060 u12 12) u20 20)⟩,⟨⟨(R u107 Z556 107),(R (R Z5200 u20 20) u102 102),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1888,(R (R Z7327 u16 16) u80 80),Z1888,Z1888⟩,(R (R u56 Z2862 56) u64 64),(R Z4444 u26 26)⟩,⟨⟨Z1031,(R Z5384 u20 20),Z1031,Z1031⟩,⟨(R u45 (R u43 Z2115 43) 45),Z7673,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,Z3321,(R Z4767 u78 78)⟩⟩,⟨⟨⟨Z180,(R (R Z4941 u12 12) u20 20),Z180,Z180⟩,⟨Z1340,(R Z5754 u32 32),Z1340,Z1340⟩,(R u45 (R u43 Z2395 43) 45),Z3773⟩,⟨⟨Z359,(R (R Z5082 u20 20) u78 78),Z359,Z359⟩,⟨(R (R Z1676 u80 80) u92 92),(R (R Z6924 u16 16) u80 80),(R (R Z1676 u80 80) u92 92),(R (R Z1676 u80 80) u92 92)⟩,(R (R Z2676 u120 120) u124 124),(R Z4124 u78 78)⟩,⟨⟨(R u109 Z660 109),(R Z5242 u26 26),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1967,(R (R (R Z7365 u16 16) u30 30) u80 80),Z1967,Z1967⟩,Z2982,(R Z4556 u32 32)⟩,⟨⟨(R u87 Z1083 87),(R Z5456 u102 102),(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z2206,(R Z7782 u30 30),Z2206,Z2206⟩,Z3455,(R Z4793 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4851 u102 102),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1142,Z5502,Z1142,Z1142⟩,⟨(R u60 (R u43 Z2248 43) 60),(R Z7841 u64 64),(R u60 (R u43 Z2248 43) 60),(R u60 (R u43 Z2248 43) 60)⟩,Z3596⟩,⟨⟨(R u65 Z232 65),(R (R Z4985 u12 12) u26 26),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1490 u30 30),Z5842,(R Z1490 u30 30),(R Z1490 u30 30)⟩,(R u113 Z2507 113),Z3877⟩,⟨⟨(R u65 Z434 65),(R Z5139 u78 78),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1782 u102 102),(R Z7021 u64 64),(R Z1782 u102 102),(R Z1782 u102 102)⟩,(R u62 (R u56 Z2749 56) 62),(R Z4204 u26 26)⟩,⟨⟨(R Z775 u80 80),(R (R Z5314 u20 20) u26 26),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z2053,(R (R (R Z7391 u16 16) u64 64) u80 80),Z2053,Z2053⟩,(R Z3153 u126 126),Z4674⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4889,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u87 Z1193 87),(R Z5624 u26 26),(R u87 Z1193 87),(R u87 Z1193 87)⟩,(R u45 Z2311 45),Z3680⟩,⟨⟨(R Z294 u78 78),(R (R Z5021 u12 12) u102 102),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R (R Z1568 u78 78) u126 126),Z6719,(R (R Z1568 u78 78) u126 126),(R (R Z1568 u78 78) u126 126)⟩,(R u49 Z2528 49),(R Z4000 u26 26)⟩,⟨⟨(R Z507 u78 78),(R (R Z5165 u78 78) u102 102),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1858,(R (R (R Z7187 u16 16) u64 64) u80 80),Z1858,Z1858⟩,(R Z2834 u120 120),Z4326⟩,⟨⟨Z930,(R (R Z5363 u20 20) u32 32),Z930,Z930⟩,⟨Z2082,Z7574,Z2082,Z2082⟩,Z3258,(R Z4744 u12 12)⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),(R Z4922 u12 12),(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨Z1239,Z5720,Z1239,Z1239⟩,(R u45 Z2333 45),Z3733⟩,⟨⟨(R u87 Z332 87),(R Z5062 u78 78),(R u87 Z332 87),(R u87 Z332 87)⟩,⟨(R u87 Z1613 87),Z6856,(R u87 Z1613 87),(R u87 Z1613 87)⟩,(R u113 Z2605 113),(R Z4078 u12 12)⟩,⟨⟨(R Z613 u80 80),(R Z5209 u26 26),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u45 Z1904 45),(R (R (R Z7334 u16 16) u30 30) u80 80),(R u45 Z1904 45),(R u45 Z1904 45)⟩,(R Z2916 u59 59),(R Z4452 u26 26)⟩,⟨⟨Z1038,(R (R Z5391 u20 20) u102 102),Z1038,Z1038⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z7677 u64 64),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,Z3337,Z4773⟩⟩,⟨⟨⟨Z184,(R (R Z4947 u12 12) u20 20),Z184,Z184⟩,⟨Z1351,(R (R Z5761 u32 32) u102 102),Z1351,Z1351⟩,(R u109 (R u107 Z2421 107) 109),Z3830⟩,⟨⟨Z366,(R Z5091 u78 78),Z366,Z366⟩,⟨(R u49 (R u1 Z1694 1) 49),(R (R (R Z6931 u16 16) u64 64) u80 80),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,(R u49 Z2687 49),(R Z4132 u78 78)⟩,⟨⟨(R (R Z692 u16 16) u30 30),(R Z5260 u102 102),(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨Z2008,(R (R (R (R Z7369 u16 16) u30 30) u64 64) u80 80),Z2008,Z2008⟩,(R (R Z2995 u124 124) u126 126),(R Z4568 u32 32)⟩,⟨⟨Z1098,Z5463,Z1098,Z1098⟩,⟨(R u43 Z2219 43),(R (R Z7790 u30 30) u64 64),(R u43 Z2219 43),(R u43 Z2219 43)⟩,Z3462,(R Z4803 u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R Z4859 u32 32),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1146,(R Z5602 u26 26),Z1146,Z1146⟩,⟨(R u107 Z2272 107),(R Z7847 u64 64),(R u107 Z2272 107),(R u107 Z2272 107)⟩,Z3642⟩,⟨⟨Z247,(R Z5003 u12 12),Z247,Z247⟩,⟨Z1506,(R (R Z6277 u16 16) u80 80),Z1506,Z1506⟩,(R u113 Z2511 113),Z3881⟩,⟨⟨Z459,(R Z5147 u78 78),Z459,Z459⟩,⟨(R u43 Z1802 43),Z7032,(R u43 Z1802 43),(R u43 Z1802 43)⟩,(R (R Z2782 u120 120) u126 126),Z4220⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z5319 u20 20) u102 102),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u56 Z2057 56),(R (R Z7395 u16 16) u80 80),(R u56 Z2057 56),(R u56 Z2057 56)⟩,(R (R u62 (R Z3182 u30 30) 62) u64 64),Z4692⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R (R Z4905 u12 12) u20 20) u78 78),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u87 Z1198 87),(R (R Z5631 u26 26) u102 102),(R u87 Z1198 87),(R u87 Z1198 87)⟩,(R u109 Z2316 109),Z3686⟩,⟨⟨(R (R Z298 u78 78) u102 102),(R (R Z5030 u12 12) u102 102),(R (R Z298 u78 78) u102 102),(R (R Z298 u78 78) u102 102)⟩,⟨Z1572,Z6736,Z1572,Z1572⟩,(R u113 Z2551 113),(R Z4012 u32 32)⟩,⟨⟨Z512,(R Z5172 u78 78),Z512,Z512⟩,⟨Z1875,(R (R Z7303 u16 16) u80 80),Z1875,Z1875⟩,(R u56 Z2846 56),Z4350⟩,⟨⟨Z934,(R Z5372 u20 20),Z934,Z934⟩,⟨(R Z2097 u102 102),Z7639,(R Z2097 u102 102),(R Z2097 u102 102)⟩,Z3263,(R Z4751 u78 78)⟩⟩,⟨⟨⟨Z172,(R Z4928 u12 12),Z172,Z172⟩,⟨Z1254,(R Z5727 u102 102),Z1254,Z1254⟩,(R u62 (R u45 Z2337 45) 62),Z3758⟩,⟨⟨(R u87 Z340 87),(R Z5066 u78 78),(R u87 Z340 87),(R u87 Z340 87)⟩,⟨Z1653,(R Z6882 u64 64),Z1653,Z1653⟩,(R u113 Z2617 113),(R Z4088 u12 12)⟩,⟨⟨(R (R Z617 u80 80) u92 92),Z5217,(R (R Z617 u80 80) u92 92),(R (R Z617 u80 80) u92 92)⟩,⟨(R Z1939 u102 102),(R (R Z7340 u16 16) u80 80),(R Z1939 u102 102),(R Z1939 u102 102)⟩,(R u113 Z2937 113),(R Z4516 u32 32)⟩,⟨⟨(R Z1063 u23 23),(R Z5432 u26 26),(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨Z2177,Z7682,Z2177,Z2177⟩,Z3388,Z4778⟩⟩,⟨⟨⟨Z189,(R (R Z4956 u12 12) u32 32),Z189,Z189⟩,⟨(R Z1355 u92 92),(R Z5768 u32 32),(R Z1355 u92 92),(R Z1355 u92 92)⟩,(R (R Z2458 u16 16) u64 64),Z3858⟩,⟨⟨(R Z377 u16 16),(R Z5095 u78 78),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z6942,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,(R u113 Z2712 113),(R (R Z4149 u32 32) u78 78)⟩,⟨⟨(R Z696 u30 30),(R Z5268 u32 32),(R Z696 u30 30),(R Z696 u30 30)⟩,⟨Z2021,(R (R Z7374 u16 16) u80 80),Z2021,Z2021⟩,(R (R Z3047 u91 91) u124 124),(R Z4588 u32 32)⟩,⟨⟨Z1105,(R Z5467 u32 32),Z1105,Z1105⟩,⟨(R u107 Z2229 107),(R (R Z7796 u30 30) u64 64),(R u107 Z2229 107),(R u107 Z2229 107)⟩,Z3467,Z4807⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R Z4829 u26 26),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1119 u30 30),Z5480,(R Z1119 u30 30),(R Z1119 u30 30)⟩,⟨(R u107 Z2240 107),Z7808,(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z3519⟩,⟨⟨(R u1 Z206 1),(R Z4961 u12 12),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u28 (R u27 Z1361 27) 28),(R Z5790 u102 102),(R u28 (R u27 Z1361 27) 28),(R u28 (R u27 Z1361 27) 28)⟩,Z2482,Z3863⟩,⟨⟨Z398,(R (R (R Z5117 u26 26) u32 32) u78 78),Z398,Z398⟩,⟨Z1756,Z6974,Z1756,Z1756⟩,(R u113 Z2720 113),(R Z4164 u78 78)⟩,⟨⟨(R Z748 u16 16),(R Z5276 u32 32),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z2046,(R (R Z7383 u16 16) u80 80),Z2046,Z2046⟩,(R u62 (R u45 Z3113 45) 62),(R Z4626 u102 102)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4867 u32 32),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u87 Z1185 87),(R (R Z5610 u26 26) u32 32),(R u87 Z1185 87),(R u87 Z1185 87)⟩,(R u45 Z2300 45),Z3668⟩,⟨⟨Z261,(R Z5011 u12 12),Z261,Z261⟩,⟨Z1516,(R (R Z6597 u30 30) u64 64),Z1516,Z1516⟩,(R u113 Z2516 113),(R Z3898 u12 12)⟩,⟨⟨Z489,(R (R Z5152 u32 32) u78 78),Z489,Z489⟩,⟨Z1833,(R (R Z7062 u16 16) u80 80),Z1833,Z1833⟩,Z2787,Z4252⟩,⟨⟨Z920,(R (R (R Z5342 u20 20) u26 26) u32 32),Z920,Z920⟩,⟨Z2064,Z7419,Z2064,Z2064⟩,(R (R Z3234 u59 59) u64 64),(R (R Z4735 u12 12) u20 20)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4912 u12 12) u78 78),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u87 Z1228 87),(R (R Z5709 u32 32) u102 102),(R u87 Z1228 87),(R u87 Z1228 87)⟩,(R u109 Z2326 109),Z3712⟩,⟨⟨Z315,(R Z5041 u12 12),Z315,Z315⟩,⟨(R u87 Z1600 87),(R (R Z6771 u16 16) u80 80),(R u87 Z1600 87),(R u87 Z1600 87)⟩,(R u113 Z2556 113),Z4032⟩,⟨⟨(R u107 Z545 107),(R (R Z5195 u20 20) u26 26),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1885,(R (R Z7321 u16 16) u80 80),Z1885,Z1885⟩,(R u56 Z2856 56),(R (R Z4432 u26 26) u32 32)⟩,⟨⟨Z1025,(R (R Z5377 u20 20) u32 32),Z1025,Z1025⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R Z7659 u30 30) u64 64),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,(R (R Z3315 u120 120) u124 124),(R (R Z4760 u78 78) u102 102)⟩⟩,⟨⟨⟨Z177,(R Z4936 u12 12),Z177,Z177⟩,⟨(R Z1304 u91 91),Z5742,(R Z1304 u91 91),(R Z1304 u91 91)⟩,(R u45 (R u43 Z2383 43) 45),Z3763⟩,⟨⟨Z354,(R (R Z5077 u20 20) u78 78),Z354,Z354⟩,⟨(R Z1673 u92 92),(R (R Z6917 u16 16) u80 80),(R Z1673 u92 92),(R Z1673 u92 92)⟩,Z2664,(R Z4104 u12 12)⟩,⟨⟨(R u45 Z637 45),(R (R Z5239 u26 26) u102 102),(R u45 Z637 45),(R u45 Z637 45)⟩,⟨Z1964,(R (R (R Z7352 u16 16) u64 64) u80 80),Z1964,Z1964⟩,(R u62 (R u60 Z2957 60) 62),Z4534⟩,⟨⟨(R u87 Z1072 87),(R Z5438 u26 26),(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z2203,(R Z7774 u30 30),Z2203,Z2203⟩,Z3451,(R Z4788 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4837 u26 26),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1131,(R Z5487 u102 102),Z1131,Z1131⟩,⟨(R u43 Z2244 43),(R Z7836 u64 64),(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z3547⟩,⟨⟨(R u65 Z226 65),(R (R Z4982 u12 12) u26 26),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1466,(R Z5823 u102 102),Z1466,Z1466⟩,(R Z2486 u80 80),Z3874⟩,⟨⟨(R Z404 u80 80),(R (R Z5122 u26 26) u78 78),(R Z404 u80 80),(R Z404 u80 80)⟩,⟨(R Z1778 u102 102),(R Z7005 u30 30),(R Z1778 u102 102),(R Z1778 u102 102)⟩,(R u62 Z2742 62),(R Z4188 u78 78)⟩,⟨⟨(R Z772 u80 80),Z5298,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z2050,(R (R (R Z7387 u16 16) u64 64) u80 80),Z2050,Z2050⟩,(R u109 Z3145 109),Z4652⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4882 u102 102),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u87 Z1190 87),(R (R Z5617 u26 26) u102 102),(R u87 Z1190 87),(R u87 Z1190 87)⟩,(R u45 Z2308 45),Z3675⟩,⟨⟨Z267,(R (R Z5015 u12 12) u32 32),Z267,Z267⟩,⟨Z1547,Z6690,Z1547,Z1547⟩,(R u113 Z2520 113),Z3984⟩,⟨⟨Z501,(R Z5159 u78 78),Z501,Z501⟩,⟨Z1850,(R Z7117 u64 64),Z1850,Z1850⟩,(R u87 Z2828 87),(R Z4294 u20 20)⟩,⟨⟨Z924,(R (R Z5346 u20 20) u26 26),Z924,Z924⟩,⟨(R u56 Z2068 56),(R Z7457 u30 30),(R u56 Z2068 56),(R u56 Z2068 56)⟩,Z3241,(R (R Z4741 u12 12) u32 32)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4916 u12 12) u78 78),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u87 Z1233 87),(R Z5716 u32 32),(R u87 Z1233 87),(R u87 Z1233 87)⟩,(R u45 Z2330 45),Z3718⟩,⟨⟨(R u87 Z329 87),(R (R Z5057 u20 20) u78 78),(R u87 Z329 87),(R u87 Z329 87)⟩,⟨(R u87 Z1607 87),Z6785,(R u87 Z1607 87),(R u87 Z1607 87)⟩,(R u113 Z2602 113),(R Z4064 u12 12)⟩,⟨⟨(R Z559 u91 91),(R Z5202 u20 20),(R Z559 u91 91),(R Z559 u91 91)⟩,⟨Z1889,(R (R Z7328 u16 16) u80 80),Z1889,Z1889⟩,(R (R u56 Z2864 56) u64 64),(R Z4446 u26 26)⟩,⟨⟨Z1034,(R Z5385 u20 20),Z1034,Z1034⟩,⟨(R u109 (R u107 Z2129 107) 109),Z7674,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,Z3322,(R Z4768 u20 20)⟩⟩,⟨⟨⟨Z181,(R (R (R Z4942 u12 12) u20 20) u32 32),Z181,Z181⟩,⟨Z1341,(R Z5755 u32 32),Z1341,Z1341⟩,(R u109 (R u107 Z2409 107) 109),Z3826⟩,⟨⟨Z360,(R (R Z5083 u20 20) u78 78),Z360,Z360⟩,⟨(R (R Z1677 u80 80) u92 92),(R (R Z6925 u16 16) u80 80),(R (R Z1677 u80 80) u92 92),(R (R Z1677 u80 80) u92 92)⟩,(R (R Z2679 u120 120) u124 124),(R (R Z4126 u20 20) u78 78)⟩,⟨⟨(R u109 Z663 109),(R Z5246 u26 26),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1968,(R (R (R Z7366 u16 16) u30 30) u80 80),Z1968,Z1968⟩,Z2992,(R (R Z4560 u32 32) u102 102)⟩,⟨⟨Z1093,Z5457,Z1093,Z1093⟩,⟨(R u43 Z2212 43),(R Z7784 u30 30),(R u43 Z2212 43),(R u43 Z2212 43)⟩,Z3456,(R Z4798 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4853,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1143,(R (R Z5598 u26 26) u32 32),Z1143,Z1143⟩,⟨(R u60 (R u43 Z2250 43) 60),(R Z7842 u64 64),(R u60 (R u43 Z2250 43) 60),(R u60 (R u43 Z2250 43) 60)⟩,Z3620⟩,⟨⟨(R u65 Z233 65),(R (R Z4986 u12 12) u26 26),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1491 u30 30),Z5856,(R Z1491 u30 30),(R Z1491 u30 30)⟩,(R u113 Z2508 113),Z3878⟩,⟨⟨(R u65 Z437 65),(R (R Z5140 u78 78) u102 102),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1784,Z7023,Z1784,Z1784⟩,(R u56 Z2750 56),Z4210⟩,⟨⟨Z776,(R Z5316 u20 20),Z776,Z776⟩,⟨Z2054,(R (R Z7392 u16 16) u80 80),Z2054,Z2054⟩,(R (R u62 Z3179 62) u64 64),Z4676⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4893,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u87 Z1195 87),(R (R Z5625 u26 26) u102 102),(R u87 Z1195 87),(R u87 Z1195 87)⟩,(R u45 Z2312 45),Z3682⟩,⟨⟨(R (R Z295 u78 78) u102 102),(R Z5023 u12 12),(R (R Z295 u78 78) u102 102),(R (R Z295 u78 78) u102 102)⟩,⟨(R (R Z1569 u78 78) u126 126),Z6723,(R (R Z1569 u78 78) u126 126),(R (R Z1569 u78 78) u126 126)⟩,(R u49 Z2532 49),Z4006⟩,⟨⟨(R Z508 u78 78),(R (R Z5166 u78 78) u102 102),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1862,(R (R Z7294 u16 16) u80 80),Z1862,Z1862⟩,(R u56 Z2841 56),Z4328⟩,⟨⟨Z931,(R Z5364 u20 20),Z931,Z931⟩,⟨Z2084,(R Z7577 u64 64),Z2084,Z2084⟩,Z3260,(R Z4745 u12 12)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z4924 u12 12) u26 26),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1241,Z5724,Z1241,Z1241⟩,(R u45 Z2334 45),Z3735⟩,⟨⟨(R u87 Z334 87),(R (R Z5063 u32 32) u78 78),(R u87 Z334 87),(R u87 Z334 87)⟩,⟨Z1614,Z6857,Z1614,Z1614⟩,(R u113 Z2613 113),(R Z4080 u12 12)⟩,⟨⟨(R (R Z614 u80 80) u92 92),Z5211,(R (R Z614 u80 80) u92 92),(R (R Z614 u80 80) u92 92)⟩,⟨Z1913,(R (R Z7335 u16 16) u80 80),Z1913,Z1913⟩,(R u113 Z2921 113),(R Z4466 u26 26)⟩,⟨⟨(R Z1040 u92 92),(R Z5403 u20 20),(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨Z2155,Z7678,Z2155,Z2155⟩,Z3352,(R Z4774 u32 32)⟩⟩,⟨⟨⟨Z185,(R (R Z4951 u12 12) u20 20),Z185,Z185⟩,⟨Z1352,(R (R Z5762 u32 32) u102 102),Z1352,Z1352⟩,Z2435,Z3831⟩,⟨⟨Z369,(R (R Z5092 u32 32) u78 78),Z369,Z369⟩,⟨(R u49 (R u1 Z1697 1) 49),Z6933,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,(R u49 Z2694 49),(R (R Z4138 u26 26) u78 78)⟩,⟨⟨(R Z693 u16 16),Z5262,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z2017,(R (R Z7371 u16 16) u80 80),Z2017,Z2017⟩,(R (R Z2998 u124 124) u126 126),(R Z4569 u32 32)⟩,⟨⟨Z1099,(R Z5464 u32 32),Z1099,Z1099⟩,⟨(R u43 Z2223 43),(R Z7792 u30 30),(R u43 Z2223 43),(R u43 Z2223 43)⟩,Z3463,Z4804⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R (R Z4860 u32 32) u102 102),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1147,(R Z5603 u26 26),Z1147,Z1147⟩,⟨(R u107 Z2273 107),(R Z7851 u64 64),(R u107 Z2273 107),(R u107 Z2273 107)⟩,Z3653⟩,⟨⟨Z249,(R (R Z5004 u12 12) u102 102),Z249,Z249⟩,⟨Z1507,(R (R (R Z6289 u16 16) u64 64) u80 80),Z1507,Z1507⟩,(R u113 Z2512 113),Z3882⟩,⟨⟨Z466,(R (R Z5148 u32 32) u78 78),Z466,Z466⟩,⟨(R u43 Z1804 43),(R Z7033 u64 64),(R u43 Z1804 43),(R u43 Z1804 43)⟩,(R (R Z2783 u102 102) u120 120),(R Z4224 u102 102)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5320 u20 20),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z2058,(R (R (R Z7396 u16 16) u64 64) u80 80),Z2058,Z2058⟩,(R u62 (R Z3183 u30 30) 62),Z4706⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z4906 u12 12) u78 78),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u87 Z1199 87),(R Z5638 u26 26),(R u87 Z1199 87),(R u87 Z1199 87)⟩,(R u109 Z2317 109),Z3688⟩,⟨⟨(R (R Z299 u78 78) u102 102),(R (R Z5031 u12 12) u102 102),(R (R Z299 u78 78) u102 102),(R (R Z299 u78 78) u102 102)⟩,⟨(R u27 Z1584 27),(R Z6747 u64 64),(R u27 Z1584 27),(R u27 Z1584 27)⟩,(R u113 Z2552 113),Z4016⟩,⟨⟨(R u43 Z530 43),(R Z5178 u78 78),(R u43 Z530 43),(R u43 Z530 43)⟩,⟨Z1876,(R (R (R Z7306 u16 16) u64 64) u80 80),Z1876,Z1876⟩,(R u56 Z2847 56),Z4352⟩,⟨⟨(R u87 Z968 87),(R (R Z5373 u20 20) u32 32),(R u87 Z968 87),(R u87 Z968 87)⟩,⟨(R (R Z2098 u102 102) u120 120),(R Z7654 u30 30),(R (R Z2098 u102 102) u120 120),(R (R Z2098 u102 102) u120 120)⟩,Z3300,(R Z4753 u78 78)⟩⟩,⟨⟨⟨Z173,(R (R Z4929 u12 12) u102 102),Z173,Z173⟩,⟨(R u27 Z1267 27),(R Z5731 u102 102),(R u27 Z1267 27),(R u27 Z1267 27)⟩,(R u45 Z2338 45),Z3759⟩,⟨⟨(R u87 Z343 87),(R Z5067 u78 78),(R u87 Z343 87),(R u87 Z343 87)⟩,⟨Z1655,(R (R Z6885 u16 16) u80 80),Z1655,Z1655⟩,Z2628,(R (R Z4092 u12 12) u102 102)⟩,⟨⟨Z618,Z5221,Z618,Z618⟩,⟨Z1949,(R (R Z7341 u16 16) u80 80),Z1949,Z1949⟩,Z2942,Z4520⟩,⟨⟨(R Z1064 u23 23),(R (R Z5433 u26 26) u32 32),(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨Z2178,Z7683,Z2178,Z2178⟩,Z3392,Z4779⟩⟩,⟨⟨⟨Z190,(R Z4957 u12 12),Z190,Z190⟩,⟨(R Z1356 u92 92),(R Z5769 u32 32),(R Z1356 u92 92),(R Z1356 u92 92)⟩,(R (R Z2459 u16 16) u64 64),Z3859⟩,⟨⟨Z380,(R Z5096 u78 78),Z380,Z380⟩,⟨Z1731,Z6959,Z1731,Z1731⟩,(R u113 Z2713 113),(R (R Z4150 u32 32) u78 78)⟩,⟨⟨(R (R Z697 u16 16) u30 30),(R (R Z5269 u32 32) u102 102),(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨Z2038,(R (R (R Z7376 u16 16) u64 64) u80 80),Z2038,Z2038⟩,(R u60 (R u28 Z3067 28) 60),(R Z4592 u102 102)⟩,⟨⟨Z1107,(R Z5473 u102 102),Z1107,Z1107⟩,⟨(R u107 Z2230 107),Z7797,(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z3488,Z4808⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23465 ok23465)
