import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1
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
  | n + 1, v => if v == 0 then 0 else (1 <<< (v &&& 511)) ||| mkLits n (v >>> 9)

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
  let st := stepTok depth mask st (w &&& 16383)
  let w := w >>> 14
  let st := stepTok depth mask st (w &&& 16383)
  let w := w >>> 14
  let st := stepTok depth mask st (w &&& 16383)
  stepTok depth mask st (w >>> 14)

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
  have h1 := stepTok_sound depth n hs ha (w &&& 16383)
  have h2 := stepTok_sound depth n h1.1 h1.2 ((w >>> 14) &&& 16383)
  have h3 := stepTok_sound depth n h2.1 h2.2 (((w >>> 14) >>> 14) &&& 16383)
  exact stepTok_sound depth n h3.1 h3.2 (((w >>> 14) >>> 14) >>> 14)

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
    let mask : Nat := 72057594037927935
    .w4 (x &&& mask) ((x >>> 56) &&& mask)
      ((x >>> 112) &&& mask) (x >>> 168)
  | d + 1, x =>
    let n := 224 * 2 ^ d
    .seq (packedGroup d (x &&& ((1 <<< n) - 1))) (packedGroup d (x >>> n))

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 524288 in
private def s34646 : Store4 := (node (node (node (node (node (node (lf 3589) (lf 207153) (lf 6627330242932786) (lf 3589)) (node (lf 7663276583) (lf 58794080) (lf 7663276583) (lf 7663276583)) (node (lf 17480567057566) (lf 67223052) (lf 17480567057566) (lf 17480567057566)) (node (lf 130783) (lf 11701382566926) (lf 130783) (lf 130783))) (node (node (lf 20573393541) (lf 218023) (lf 8317830725410876) (lf 20573393541)) (node (lf 14641547789) (lf 8949358694788126) (lf 14641547789) (lf 14641547789)) (node (lf 14112033289) (lf 16247776401468) (lf 14112033289) (lf 14112033289)) (node (lf 8671741968485542) (lf 8599300335509524) (lf 8671741968485542) (lf 8671741968485542))) (node (node (lf 27955371144) (lf 14178803555368) (lf 27955371144) (lf 27955371144)) (node (lf 14968357) (lf 34136456236) (lf 14968357) (lf 14968357)) (node (lf 7825252091006094) (lf 6697693350490120) (lf 7825252091006094) (lf 7825252091006094)) (node (lf 29139505) (lf 17618535745572) (lf 29139505) (lf 29139505))) (node (node (lf 49362068) (lf 10878116183064) (lf 49362068) (lf 49362068)) (node (lf 17068569) (lf 27699223616) (lf 17068569) (lf 17068569)) (node (lf 108183) (lf 24710766604) (lf 108183) (lf 108183)) (node (lf 67501280) (lf 8598066337709098) (lf 67501280) (lf 67501280)))) (node (node (node (lf 99987) (lf 217409) (lf 8598067411450930) (lf 99987)) (node (lf 24874667685) (lf 6767926803721240) (lf 24874667685) (lf 24874667685)) (node (lf 34544646841) (lf 16246159497252) (lf 34544646841) (lf 34544646841)) (node (lf 124645) (lf 8386818906552334) (lf 124645) (lf 124645))) (node (node (lf 71179) (lf 215423) (lf 8599305972654142) (lf 71179)) (node (lf 14911036971) (lf 27421874206) (lf 14911036971) (lf 14911036971)) (node (lf 29180138121) (lf 34423815796) (lf 29180138121) (lf 29180138121)) (node (lf 29153899) (lf 17614509198372) (lf 29153899) (lf 29153899))) (node (node (lf 55913107) (lf 26218131502) (lf 55913107) (lf 55913107)) (node (lf 30702117) (lf 13767280726062) (lf 30702117) (lf 30702117)) (node (lf 30253883085) (lf 8177086256685064) (lf 30253883085) (lf 30253883085)) (node (lf 31779413) (lf 8315216432485414) (lf 31779413) (lf 31779413))) (node (node (lf 17055257) (lf 14177456397342) (lf 17055257) (lf 17055257)) (node (lf 24878076056) (lf 14595404113992) (lf 24878076056) (lf 24878076056)) (node (lf 23368217) (lf 12943973445644) (lf 23368217) (lf 23368217)) (node (lf 222127) (lf 14317562913840) (lf 222127) (lf 222127)))) (node (node (node (lf 51718789) (lf 215375) (lf 17617467242552) (lf 51718789)) (node (lf 87595) (lf 26883428376) (lf 87595) (lf 87595)) (node (lf 5840189336398889988) (lf 16383600024618) (lf 5840189336398889988) (lf 5840189336398889988)) (node (lf 30724709) (lf 8596276678510612) (lf 30724709) (lf 30724709))) (node (node (lf 73231) (lf 42803320) (lf 17623375990852) (lf 73231)) (node (lf 25681548967) (lf 6767928951204904) (lf 25681548967) (lf 25681548967)) (node (lf 10354461197) (lf 17612085929992) (lf 10354461197) (lf 10354461197)) (node (lf 31871310509) (lf 16377276031012) (lf 31871310509) (lf 31871310509))) (node (node (lf 41758343) (lf 26222850112) (lf 41758343) (lf 41758343)) (node (lf 5588619561984085014) (lf 8952247060316206) (lf 5588619561984085014) (lf 5588619561984085014)) (node (lf 108227) (lf 12251944200204) (lf 108227) (lf 108227)) (node (lf 17487962426550) (lf 8316453383075878) (lf 17487962426550) (lf 17487962426550))) (node (node (lf 11817509) (lf 12530336427054) (lf 11817509) (lf 11817509)) (node (lf 97855) (lf 8951426721556558) (lf 97855) (lf 97855)) (node (lf 38427) (lf 16793084132364) (lf 38427) (lf 38427)) (node (lf 212243) (lf 15968178829360) (lf 212243) (lf 212243)))) (node (node (node (lf 43855495) (lf 207763) (lf 17623372845112) (lf 43855495)) (node (lf 6588487181) (lf 7048440515153950) (lf 6588487181) (lf 6588487181)) (node (lf 27038279) (lf 14526162962482) (lf 27038279) (lf 27038279)) (node (lf 64342725) (lf 6486176410133524) (lf 64342725) (lf 64342725))) (node (node (lf 27829019279) (lf 13426109218846) (lf 17624996046952) (lf 27829019279)) (node (lf 12869165) (lf 30108860456) (lf 12869165) (lf 12869165)) (node (lf 16247379040964) (lf 8315212405953544) (lf 16247379040964) (lf 16247379040964)) (node (lf 32139746991) (lf 6697971986495524) (lf 32139746991) (lf 32139746991))) (node (node (lf 29173822089) (lf 54101582) (lf 29173822089) (lf 29173822089)) (node (lf 8668436978558102) (lf 15417621921846) (lf 8668436978558102) (lf 8668436978558102)) (node (lf 8599858840176788) (lf 16789594458124) (lf 8599858840176788) (lf 8599858840176788)) (node (lf 13449173914926142) (lf 34404327466) (lf 13449173914926142) (lf 13449173914926142))) (node (node (lf 23532490375) (lf 17480554708032) (lf 23532490375) (lf 23532490375)) (node (lf 8470158879) (lf 14522662278152) (lf 8470158879) (lf 8470158879)) (node (lf 113245) (lf 10189554067470) (lf 113245) (lf 113245)) (node (lf 202021) (lf 34411153456) (lf 202021) (lf 202021))))) (node (node (node (node (lf 69253) (lf 220469) (lf 8597655094587442) (lf 69253)) (node (lf 14107824679) (lf 7047752515075096) (lf 14107824679) (lf 14107824679)) (node (lf 8740698673) (lf 28358762516) (lf 8740698673) (lf 8740698673)) (node (lf 34553049809) (lf 13075775774734) (lf 34553049809) (lf 34553049809))) (node (node (lf 27017941637) (lf 213369) (lf 8319479992864828) (lf 27017941637)) (node (lf 31859235499) (lf 7472302250819614) (lf 31859235499) (lf 31859235499)) (node (lf 5912387943877872648) (lf 34418292796) (lf 5912387943877872648) (lf 5912387943877872648)) (node (lf 31773225) (lf 8601224480872468) (lf 31773225) (lf 31773225))) (node (node (lf 4938833749578622995) (lf 26216558632) (lf 4938833749578622995) (lf 4938833749578622995)) (node (lf 16016917) (lf 7893829671742510) (lf 16016917) (lf 16016917)) (node (lf 107089) (lf 8597649457442824) (lf 107089) (lf 107089)) (node (lf 27566641) (lf 17620146364452) (lf 27566641) (lf 27566641))) (node (node (lf 29577262228) (lf 13764334227480) (lf 29577262228) (lf 29577262228)) (node (lf 31748633) (lf 28504533056) (lf 31748633) (lf 31748633)) (node (lf 102039) (lf 27938283532) (lf 102039) (lf 102039)) (node (lf 34560655552) (lf 17620147937322) (lf 34560655552) (lf 34560655552)))) (node (node (node (lf 5509637) (lf 198981) (lf 8388198127935538) (lf 5509637)) (node (lf 31321313959) (lf 24467500056) (lf 31321313959) (lf 31321313959)) (node (lf 34410429628) (lf 34418280484) (lf 34410429628) (lf 34410429628)) (node (lf 124647) (lf 8319473818849294) (lf 124647) (lf 124647))) (node (node (lf 40705675) (lf 26212376600) (lf 8390123883911230) (lf 40705675)) (node (lf 8468585999) (lf 14589766969374) (lf 8468585999) (lf 8468585999)) (node (lf 8177095005538440) (lf 12937530972168) (lf 8177095005538440) (lf 8177095005538440)) (node (lf 62773995) (lf 6626366291203108) (lf 62773995) (lf 62773995))) (node (node (lf 55913093) (lf 13426115510326) (lf 55913093) (lf 55913093)) (node (lf 10844766130431012) (lf 14042158635054) (lf 10844766130431012) (lf 10844766130431012)) (node (lf 30253883025) (lf 17620139024392) (lf 30253883025) (lf 30253883025)) (node (lf 32946899156) (lf 14315952300070) (lf 32946899156) (lf 32946899156))) (node (node (lf 38671498264) (lf 17475991305246) (lf 38671498264) (lf 38671498264)) (node (lf 16546347) (lf 52490312) (lf 16546347) (lf 16546347)) (node (lf 56994457) (lf 16242520911884) (lf 56994457) (lf 56994457)) (node (lf 204041) (lf 34406425648) (lf 204041) (lf 204041)))) (node (node (node (lf 3936775) (lf 211285) (lf 17617735679032) (lf 3936775)) (node (lf 5372023466279846922) (lf 27420301336) (lf 5372023466279846922) (lf 5372023466279846922)) (node (lf 30791799493) (lf 29977240624) (lf 30791799493) (lf 30791799493)) (node (lf 28625477) (lf 11702187873300) (lf 28625477) (lf 28625477))) (node (node (lf 9505144613639174) (lf 99984) (lf 8319482677219408) (lf 9505144613639174)) (node (lf 32128196267) (lf 8949360036965416) (lf 32128196267) (lf 32128196267)) (node (lf 14649952781) (lf 6907425195051016) (lf 14649952781) (lf 14649952781)) (node (lf 16317982808236) (lf 6626916047021092) (lf 16317982808236) (lf 16317982808236))) (node (node (lf 78361) (lf 14183106911304) (lf 78361) (lf 78361)) (node (lf 33200369331) (lf 7894517940256822) (lf 33200369331) (lf 33200369331)) (node (lf 15725791765) (lf 34398545932) (lf 15725791765) (lf 15725791765)) (node (lf 13237654830231608) (lf 17623368126502) (lf 13237654830231608) (lf 13237654830231608))) (node (node (lf 30781297317) (lf 45686830) (lf 30781297317) (lf 30781297317)) (node (lf 33325631) (lf 54063182) (lf 33325631) (lf 33325631)) (node (lf 113363) (lf 15970863194124) (lf 113363) (lf 113363)) (node (lf 218393) (lf 34409052208) (lf 218393) (lf 218393)))) (node (node (node (lf 9808654857) (lf 217441) (lf 8601366751665208) (lf 9808654857)) (node (lf 14641550885) (lf 23126890526) (lf 14641550885) (lf 14641550885)) (node (lf 60658375) (lf 16791473536562) (lf 60658375) (lf 60658375)) (node (lf 118375) (lf 8597238751192084) (lf 118375) (lf 118375))) (node (node (lf 23529856647) (lf 15419376713758) (lf 23529856647) (lf 23529856647)) (node (lf 17064493) (lf 24472742956) (lf 17064493) (lf 17064493)) (node (lf 6020121941324106766) (lf 12937530990600) (lf 6020121941324106766) (lf 6020121941324106766)) (node (lf 34288279215) (lf 8316453114640420) (lf 34288279215) (lf 34288279215))) (node (node (lf 7612489329617032) (lf 30115950688) (lf 7612489329617032) (lf 7612489329617032)) (node (lf 94777) (lf 17479207809078) (lf 94777) (lf 94777)) (node (lf 61017) (lf 12941557517324) (lf 61017) (lf 61017)) (node (lf 34560931567) (lf 7330604299346986) (lf 34560931567) (lf 34560931567))) (node (node (lf 24607805063) (lf 26881355848) (lf 24607805063) (lf 24607805063)) (node (lf 25954184879) (lf 34418266120) (lf 25954184879) (lf 25954184879)) (node (lf 59095765) (lf 11289065703438) (lf 59095765) (lf 59095765)) (node (lf 200999) (lf 16795500060720) (lf 200999) (lf 200999))))) (node (node (node (node (lf 99973) (lf 219447) (lf 7331292567861298) (lf 99973)) (node (lf 14105727525) (lf 21246262296) (lf 14105727525) (lf 14105727525)) (node (lf 8740172337) (lf 34418272276) (lf 8740172337) (lf 8740172337)) (node (lf 17622443342032) (lf 34396987406) (lf 17622443342032) (lf 17622443342032))) (node (node (lf 27022140041) (lf 219513) (lf 8390123615475772) (lf 27022140041)) (node (lf 31720821924) (lf 8950045889560606) (lf 31720821924) (lf 31720821924)) (node (lf 27030030985) (lf 34418296900) (lf 27030030985) (lf 27030030985)) (node (lf 31332864681) (lf 11429457447972) (lf 31332864681) (lf 31332864681))) (node (node (lf 47001235) (lf 26217607212) (lf 47001235) (lf 47001235)) (node (lf 30696981) (lf 7050091930091566) (lf 30696981) (lf 30696981)) (node (lf 13040393801) (lf 7331286930716680) (lf 13040393801) (lf 13040393801)) (node (lf 64875251) (lf 8390120394250276) (lf 64875251) (lf 64875251))) (node (node (lf 5155429569463331854) (lf 20438904856) (lf 5155429569463331854) (lf 5155429569463331854)) (node (lf 16255308313) (lf 50393152) (lf 16255308313) (lf 16255308313)) (node (lf 25473621) (lf 32779558924) (lf 25473621) (lf 25473621)) (node (lf 199939) (lf 8601227433662506) (lf 199939) (lf 199939)))) (node (node (node (lf 9705989) (lf 209223) (lf 17623371272242) (lf 9705989)) (node (lf 31317117577) (lf 7894513913724952) (lf 31317117577) (lf 31317117577)) (node (lf 36419) (lf 29975142442) (lf 36419) (lf 36419)) (node (lf 120515) (lf 17624972453902) (lf 120515) (lf 120515))) (node (node (lf 53302923) (lf 23396687918) (lf 17624179727422) (lf 53302923)) (node (lf 6319525391) (lf 8952244912832542) (lf 6319525391) (lf 6319525391)) (node (lf 104011) (lf 34395396104) (lf 104011) (lf 104011)) (node (lf 65920747) (lf 12254091698212) (lf 65920747) (lf 65920747))) (node (node (lf 14430743) (lf 15419383005238) (lf 14430743) (lf 14430743)) (node (lf 93751) (lf 14179597589550) (lf 93751) (lf 93751)) (node (lf 30253879953) (lf 11289062546444) (lf 30253879953) (lf 30253879953)) (node (lf 33354359) (lf 34403278886) (lf 33354359) (lf 33354359))) (node (node (lf 20003) (lf 14041359620136) (lf 20003) (lf 20003)) (node (lf 11052161509643290) (lf 7895895282591820) (lf 11052161509643290) (lf 11052161509643290)) (node (lf 15422343712920) (lf 13494268229644) (lf 15422343712920) (lf 15422343712920)) (node (lf 199949) (lf 15967641956400) (lf 199949) (lf 199949)))) (node (node (node (lf 18619911) (lf 221525) (lf 17618540988472) (lf 18619911)) (node (lf 11980319310986) (lf 28494047256) (lf 11980319310986) (lf 11980319310986)) (node (lf 30791797381) (lf 28371355696) (lf 30791797381) (lf 30791797381)) (node (lf 26511909) (lf 8596688995374100) (lf 26511909) (lf 26511909))) (node (node (lf 21378702987) (lf 13423691717656) (lf 8390126299830352) (lf 21378702987)) (node (lf 32123997839) (lf 25813876776) (lf 32123997839) (lf 32123997839)) (node (lf 31864494789) (lf 17614233421832) (lf 31864494789) (lf 31864494789)) (node (lf 122479) (lf 17616119817252) (lf 122479) (lf 122479))) (node (node (lf 14955017) (lf 52528712) (lf 14955017) (lf 14955017)) (node (lf 24878337687) (lf 7895067696074806) (lf 24878337687) (lf 24878337687)) (node (lf 6128982939130169364) (lf 12254091692044) (lf 6128982939130169364) (lf 6128982939130169364)) (node (lf 128635) (lf 12667215437866) (lf 128635) (lf 128635))) (node (node (lf 15690632610948) (lf 47783990) (lf 15690632610948) (lf 15690632610948)) (node (lf 17062723119) (lf 30120394836) (lf 17062723119) (lf 17062723119)) (node (lf 114331) (lf 16248963387404) (lf 114331) (lf 114331)) (node (lf 217375) (lf 16380765699120) (lf 217375) (lf 217375)))) (node (node (node (lf 9293627408781830) (lf 207203) (lf 8316593774820412) (lf 9293627408781830)) (node (lf 8200149541) (lf 7471065300229150) (lf 8200149541) (lf 8200149541)) (node (lf 8106588688450694) (lf 15971286831160) (lf 8106588688450694) (lf 8106588688450694)) (node (lf 64869095) (lf 17616920932372) (lf 64869095) (lf 64869095))) (node (node (lf 6132957785691270) (lf 17480961031198) (lf 6132957785691270) (lf 6132957785691270)) (node (lf 58931) (lf 13767012290604) (lf 58931) (lf 58931)) (node (lf 28105873095) (lf 16236078456840) (lf 28105873095) (lf 28105873095)) (node (lf 17486886575278) (lf 7331428127767588) (lf 17486886575278) (lf 17486886575278))) (node (node (lf 15899) (lf 58820192) (lf 15899) (lf 15899)) (node (lf 31748663) (lf 7895069038252096) (lf 31748663) (lf 31748663)) (node (lf 6165082517612825622) (lf 12667215434764) (lf 6165082517612825622) (lf 6165082517612825622)) (node (lf 34560925375) (lf 7331016616210474) (lf 34560925375) (lf 34560925375))) (node (node (lf 8104385361822854) (lf 15420581003340) (lf 8104385361822854) (lf 8104385361822854)) (node (lf 34276212399) (lf 28364526604) (lf 34276212399) (lf 34276212399)) (node (lf 113365) (lf 7329638468569102) (lf 113365) (lf 113365)) (node (lf 197931) (lf 16798721298480) (lf 197931) (lf 197931))))) (node (node (node (node (lf 99975) (lf 209815) (lf 17617465669682) (lf 99975)) (node (lf 7663276553) (lf 11565304664088) (lf 7663276553) (lf 7663276553)) (node (lf 11263474171670576) (lf 29973569572) (lf 11263474171670576) (lf 11263474171670576)) (node (lf 54887) (lf 8597650262749198) (lf 54887) (lf 54887))) (node (node (lf 7048438653193348) (lf 213919) (lf 17624984512572) (lf 7048438653193348)) (node (lf 89647) (lf 26885001246) (lf 89647) (lf 89647)) (node (lf 28104297097) (lf 34420663912) (lf 28104297097) (lf 28104297097)) (node (lf 16042568028328) (lf 6907566392101924) (lf 16042568028328) (lf 16042568028328))) (node (node (lf 22295061) (lf 13424771230766) (lf 22295061) (lf 22295061)) (node (lf 14961173) (lf 25815449646) (lf 14961173) (lf 14961173)) (node (lf 21273161) (lf 7331424369671176) (lf 21273161) (lf 21273161)) (node (lf 64874163) (lf 17624172911652) (lf 64874163) (lf 64874163))) (node (node (lf 15281266963606) (lf 12528188943390) (lf 15281266963606) (lf 15281266963606)) (node (lf 25952604825) (lf 14045648296008) (lf 25952604825) (lf 25952604825)) (node (lf 25473609) (lf 14317562913804) (lf 25473609) (lf 25473609)) (node (lf 206083) (lf 12668289180720) (lf 206083) (lf 206083)))) (node (node (node (lf 39129733) (lf 216393) (lf 17624981891122) (lf 39129733)) (node (lf 15965644998792) (lf 7261744967225368) (lf 15965644998792) (lf 15965644998792)) (node (lf 100933) (lf 14526160865322) (lf 100933) (lf 100933)) (node (lf 100003) (lf 6485214337452052) (lf 100003) (lf 100003))) (node (node (lf 9434640309031940) (lf 26894737480) (lf 8388200543854660) (lf 9434640309031940)) (node (lf 8468057615) (lf 23129511976) (lf 8468057615) (lf 8468057615)) (node (lf 61710027) (lf 10188748761096) (lf 61710027) (lf 61710027)) (node (lf 61707947) (lf 13491046998052) (lf 61707947) (lf 61707947))) (node (node (lf 40185479) (lf 14594341644352) (lf 40185479) (lf 40185479)) (node (lf 8470160935) (lf 28499814446) (lf 8470160935) (lf 8470160935)) (node (lf 15421268398224) (lf 34396969996) (lf 15421268398224) (lf 15421268398224)) (node (lf 64874167) (lf 6697697377021990) (lf 64874167) (lf 64874167))) (node (node (lf 85667) (lf 17477333482536) (lf 85667) (lf 85667)) (node (lf 33341) (lf 8952251086848076) (lf 33341) (lf 33341)) (node (lf 47643) (lf 16380497262604) (lf 47643) (lf 47643)) (node (lf 208141) (lf 34408001584) (lf 208141) (lf 208141)))) (node (node (node (lf 52236935) (lf 218455) (lf 8599305167347768) (lf 52236935)) (node (lf 16103756350602) (lf 17475181277208) (lf 16103756350602) (lf 16103756350602)) (node (lf 8036632260609156) (lf 32804497456) (lf 8036632260609156) (lf 8036632260609156)) (node (lf 61196965) (lf 15962810114068) (lf 61196965) (lf 61196965))) (node (node (lf 23526186631) (lf 26212364312) (lf 8390129521055848) (lf 23526186631)) (node (lf 16378768215182) (lf 26887622696) (lf 16378768215182) (lf 16378768215182)) (node (lf 15146256012484) (lf 8174200038640648) (lf 15146256012484) (lf 15146256012484)) (node (lf 17074789935) (lf 8316178236731428) (lf 17074789935) (lf 17074789935))) (node (node (lf 24870465161) (lf 15420594372684) (lf 24870465161) (lf 24870465161)) (node (lf 24608853655) (lf 27696602166) (lf 24608853655) (lf 24608853655)) (node (lf 32939281045) (lf 14315683858444) (lf 32939281045) (lf 32939281045)) (node (lf 34157225194) (lf 14316489170986) (lf 34157225194) (lf 34157225194))) (node (node (lf 5299825684777029154) (lf 14182019800128) (lf 5299825684777029154) (lf 5299825684777029154)) (node (lf 33324599) (lf 34146942036) (lf 33324599) (lf 33324599)) (node (lf 128715) (lf 16799258171404) (lf 128715) (lf 128715)) (node (lf 203041) (lf 15969252575280) (lf 203041) (lf 203041)))) (node (node (node (lf 27015844487) (lf 209263) (lf 8176268602279996) (lf 27015844487)) (node (lf 14645748269) (lf 6767927609027614) (lf 14645748269) (lf 14645748269)) (node (lf 9816541705) (lf 34415145016) (lf 9816541705) (lf 9816541705)) (node (lf 62770887) (lf 8597925945964564) (lf 62770887) (lf 62770887))) (node (node (lf 7259959083474566) (lf 13424769657896) (lf 7259959083474566) (lf 7259959083474566)) (node (lf 16654588003474) (lf 28499290156) (lf 16654588003474) (lf 16654588003474)) (node (lf 28105870991) (lf 6697281033626632) (lf 28105870991) (lf 28105870991)) (node (lf 29153873) (lf 17617730436132) (lf 29153873) (lf 29153873))) (node (node (lf 41760403) (lf 99960) (lf 41760403) (lf 41760403)) (node (lf 7664849433) (lf 7895343916161088) (lf 7664849433) (lf 7664849433)) (node (lf 126681) (lf 16240641856524) (lf 126681) (lf 126681)) (node (lf 9024756338244798) (lf 7331291494119466) (lf 9024756338244798) (lf 9024756338244798))) (node (node (lf 6587436581) (lf 54075470) (lf 6587436581) (lf 6587436581)) (node (lf 34275683999) (lf 28368203788) (lf 34275683999) (lf 34275683999)) (node (lf 65119) (lf 17614234994702) (lf 65119) (lf 65119)) (node (lf 208171) (lf 34421659696) (lf 208171) (lf 208171)))))) (node (node (node (node (node (lf 5637) (lf 211253) (lf 8175442626375730) (lf 5637)) (node (lf 6587436553) (lf 17484849675360) (lf 6587436553) (lf 6587436553)) (node (lf 17480567053470) (lf 14522663851022) (lf 17480567053470) (lf 17480567053470)) (node (lf 114335) (lf 12251138908174) (lf 114335) (lf 114335))) (node (node (lf 22720877189) (lf 219505) (lf 8388199470112828) (lf 22720877189)) (node (lf 14645746189) (lf 7050089782607902) (lf 14645746189) (lf 14645746189)) (node (lf 14114132489) (lf 34409063996) (lf 14114132489) (lf 14114132489)) (node (lf 119401) (lf 17620142170132) (lf 119401) (lf 119401))) (node (node (lf 54600334) (lf 14594745608232) (lf 54600334) (lf 54600334)) (node (lf 14968341) (lf 6767929756511278) (lf 14968341) (lf 14968341)) (node (lf 8389164252632206) (lf 7331012052807688) (lf 8389164252632206) (lf 8389164252632206)) (node (lf 28627537) (lf 8177090014781476) (lf 28627537) (lf 28627537))) (node (node (lf 57750676) (lf 11565310955544) (lf 57750676) (lf 57750676)) (node (lf 31752761) (lf 8951012525644864) (lf 31752761) (lf 31752761)) (node (lf 114375) (lf 25248686092) (lf 114375) (lf 114375)) (node (lf 67501248) (lf 17617732009002) (lf 67501248) (lf 67501248)))) (node (node (node (lf 6836920372497540) (lf 219457) (lf 17617734106162) (lf 6836920372497540)) (node (lf 22726658697) (lf 7190139271932952) (lf 22726658697) (lf 22726658697)) (node (lf 25953925304) (lf 16247770109988) (lf 25953925304) (lf 25953925304)) (node (lf 117443) (lf 17617456232462) (lf 117443) (lf 117443))) (node (node (lf 3938827) (lf 217471) (lf 8319480261300286) (lf 3938827)) (node (lf 8468586023) (lf 7895476791712798) (lf 8468586023) (lf 8468586023)) (node (lf 31327621769) (lf 11288257239048) (lf 31327621769) (lf 31327621769)) (node (lf 28628523) (lf 11704335356964) (lf 28628523) (lf 28628523))) (node (node (lf 40184453) (lf 45696558) (lf 40184453) (lf 40184453)) (node (lf 30702101) (lf 26889195566) (lf 30702101) (lf 30702101)) (node (lf 28105874065) (lf 8317823746088968) (lf 28105874065) (lf 28105874065)) (node (lf 32946899156) (lf 17615046595622) (lf 32946899156) (lf 32946899156))) (node (node (lf 25443865) (lf 15414406987806) (lf 25443865) (lf 25443865)) (node (lf 13219017609368) (lf 28506630216) (lf 13219017609368) (lf 13219017609368)) (node (lf 31765017) (lf 13081412923404) (lf 31765017) (lf 31765017)) (node (lf 198921) (lf 15966836646960) (lf 198921) (lf 198921)))) (node (node (node (lf 51726981) (lf 216399) (lf 8175855748545592) (lf 51726981)) (node (lf 12343851) (lf 8950594840072216) (lf 12343851) (lf 12343851)) (node (lf 5840189336935760900) (lf 16795916888106) (lf 5840189336935760900) (lf 5840189336935760900)) (node (lf 27576901) (lf 17614236567572) (lf 27576901) (lf 27576901))) (node (node (lf 6316367371) (lf 51191928) (lf 17623912863812) (lf 6316367371)) (node (lf 23533014671) (lf 7893828866436136) (lf 23533014671) (lf 23533014671)) (node (lf 14651005509) (lf 5851894024521736) (lf 14651005509) (lf 14651005509)) (node (lf 31869737645) (lf 16789594464292) (lf 31869737645) (lf 31869737645))) (node (node (lf 48053911) (lf 50415168) (lf 48053911) (lf 48053911)) (node (lf 25684176563) (lf 45674542) (lf 25684176563) (lf 25684176563)) (node (lf 124627) (lf 12664262633484) (lf 124627) (lf 124627)) (node (lf 16271069753) (lf 17617462523942) (lf 16271069753) (lf 16271069753))) (node (node (lf 26499621) (lf 13217531199534) (lf 26499621) (lf 26499621)) (node (lf 17071671) (lf 15420843147342) (lf 17071671) (lf 17071671)) (node (lf 63003) (lf 34409577484) (lf 63003) (lf 63003)) (node (lf 198933) (lf 16243057784880) (lf 198933) (lf 198933)))) (node (node (node (lf 52252295) (lf 211297) (lf 8390123078604856) (lf 52252295)) (node (lf 14642600491) (lf 7470652983365662) (lf 14642600491) (lf 14642600491)) (node (lf 19172871) (lf 16246163167282) (lf 19172871) (lf 19172871)) (node (lf 64342693) (lf 6626913899537428) (lf 64342693) (lf 64342693))) (node (node (lf 23529856651) (lf 13770109259806) (lf 17624191786092) (lf 23529856651)) (node (lf 12869161) (lf 44101672) (lf 12869161) (lf 12869161)) (node (lf 106063) (lf 17615038731272) (lf 106063) (lf 106063)) (node (lf 34288291535) (lf 6909078220601380) (lf 34288291535) (lf 34288291535))) (node (node (lf 12664958429320) (lf 28496949332) (lf 12664958429320) (lf 12664958429320)) (node (lf 8668024526163094) (lf 30112530486) (lf 8668024526163094) (lf 8668024526163094)) (node (lf 8600133718083732) (lf 34402748428) (lf 8600133718083732) (lf 8600133718083732)) (node (lf 13449173378055230) (lf 6486179362923562) (lf 13449173378055230) (lf 13449173378055230))) (node (node (lf 31050257063) (lf 14045654587464) (lf 31050257063) (lf 31050257063)) (node (lf 17062194735) (lf 28355616776) (lf 17062194735) (lf 17062194735)) (node (lf 25475669) (lf 8595176361568270) (lf 25475669) (lf 25475669)) (node (lf 207141) (lf 15970863194160) (lf 207141) (lf 207141))))) (node (node (node (node (lf 71301) (lf 210231) (lf 17616928796722) (lf 71301)) (node (lf 14103629321) (lf 7188490004479000) (lf 14103629321) (lf 14103629321)) (node (lf 17071677) (lf 14526155098132) (lf 17071677) (lf 17071677)) (node (lf 9022690991124688) (lf 16236883763214) (lf 9022690991124688) (lf 9022690991124688))) (node (node (lf 27022135941) (lf 214393) (lf 8389848737566780) (lf 27022135941)) (node (lf 31859235493) (lf 7894514719031326) (lf 31859235493) (lf 31859235493)) (node (lf 5912387943877871624) (lf 16795922131006) (lf 5912387943877871624) (lf 5912387943877871624)) (node (lf 27562537) (lf 17623900280852) (lf 27562537) (lf 27562537))) (node (node (lf 39660179) (lf 51204136) (lf 39660179) (lf 39660179)) (node (lf 30702131) (lf 12530330135598) (lf 30702131) (lf 30702131)) (node (lf 10892384841) (lf 17616917786632) (lf 10892384841) (lf 10892384841)) (node (lf 25303559753808) (lf 8319476771639332) (lf 25303559753808) (lf 25303559753808))) (node (node (lf 57768084) (lf 14039212136472) (lf 57768084) (lf 57768084)) (node (lf 8739115545) (lf 15418964099136) (lf 8739115545) (lf 8739115545)) (node (lf 126615) (lf 31165800460) (lf 126615) (lf 126615)) (node (lf 67485888) (lf 8319477576945706) (lf 67485888) (lf 67485888)))) (node (node (node (lf 9703941) (lf 200005) (lf 8599304362041394) (lf 9703941)) (node (lf 31317118601) (lf 8949357889481752) (lf 31317118601) (lf 31317118601)) (node (lf 34410429624) (lf 14522670142502) (lf 34410429624) (lf 34410429624)) (node (lf 118467) (lf 8600948797657102) (lf 118467) (lf 118467))) (node (node (lf 44899979) (lf 21918982174) (lf 8601230118017086) (lf 44899979)) (node (lf 14914708015) (lf 28495620126) (lf 14914708015) (lf 14914708015)) (node (lf 8177644761352328) (lf 13487288883208) (lf 8177644761352328) (lf 8177644761352328)) (node (lf 65919723) (lf 8315216164049956) (lf 65919723) (lf 65919723))) (node (node (lf 14588969297028) (lf 13770115551286) (lf 14588969297028) (lf 14588969297028)) (node (lf 10844766130430996) (lf 27426068526) (lf 10844766130430996) (lf 10844766130430996)) (node (lf 30253882057) (lf 17623360262152) (lf 30253882057) (lf 30253882057)) (node (lf 32946899156) (lf 15965226033190) (lf 32946899156) (lf 32946899156))) (node (node (lf 38679886872) (lf 11979775302696) (lf 38679886872) (lf 38679886872)) (node (lf 16016939) (lf 34143796296) (lf 16016939) (lf 16016939)) (node (lf 59093705) (lf 16792278822924) (lf 59093705) (lf 59093705)) (node (lf 206089) (lf 12943973445680) (lf 206089) (lf 206089)))) (node (node (node (lf 10228231) (lf 212309) (lf 8176268065409080) (lf 10228231)) (node (lf 23533541003) (lf 27688737816) (lf 23533541003) (lf 23533541003)) (node (lf 28641168005) (lf 28368203824) (lf 28641168005) (lf 28641168005)) (node (lf 28625445) (lf 6274520420209684) (lf 28625445) (lf 28625445))) (node (node (lf 9505146761122822) (lf 34142494846) (lf 8389851421921360) (lf 9505146761122822)) (node (lf 32123999887) (lf 7472303592996904) (lf 32123999887) (lf 32123999887)) (node (lf 5984586550283113540) (lf 7329637663262728) (lf 5984586550283113540) (lf 5984586550283113540)) (node (lf 31871047852) (lf 7330603494040612) (lf 31871047852) (lf 31871047852))) (node (node (lf 6564361) (lf 15420057501768) (lf 6564361) (lf 6564361)) (node (lf 25684176551) (lf 13218598649910) (lf 25684176551) (lf 25684176551)) (node (lf 6128983214411523140) (lf 11429454825484) (lf 6128983214411523140) (lf 6128983214411523140)) (node (lf 6777679273082794040) (lf 17623904999462) (lf 6777679273082794040) (lf 6777679273082794040))) (node (node (lf 11842341913732) (lf 13218604941366) (lf 11842341913732) (lf 11842341913732)) (node (lf 8740695599) (lf 17482429034574) (lf 8740695599) (lf 8740695599)) (node (lf 113355) (lf 16245742149644) (lf 113355) (lf 113355)) (node (lf 220441) (lf 13494536666160) (lf 220441) (lf 220441)))) (node (node (node (lf 9291426234108932) (lf 218465) (lf 17624178154552) (lf 9291426234108932)) (node (lf 8199099917) (lf 6415534129699870) (lf 8199099917) (lf 8199099917)) (node (lf 52792967) (lf 34415141938) (lf 52792967) (lf 52792967)) (node (lf 27577895) (lf 17616115622932) (lf 27577895) (lf 27577895))) (node (node (lf 27824823943) (lf 26213937182) (lf 27824823943) (lf 27824823943)) (node (lf 17064489) (lf 25814925356) (lf 17064489) (lf 17064489)) (node (lf 6020685853485732878) (lf 13487288901640) (lf 6020685853485732878) (lf 6020685853485732878)) (node (lf 17486886587598) (lf 8386821859342372) (lf 17486886587598) (lf 17486886587598))) (node (node (lf 14868143221896) (lf 58769443) (lf 14868143221896) (lf 14868143221896)) (node (lf 17068599) (lf 34139077686) (lf 17068599) (lf 17068599)) (node (lf 60999) (lf 34403273740) (lf 60999) (lf 60999)) (node (lf 34560931519) (lf 8315766725174314) (lf 34560931519) (lf 34560931519))) (node (node (lf 31052357287) (lf 52502600) (lf 31052357287) (lf 31052357287)) (node (lf 25954184863) (lf 28358748172) (lf 25954184863) (lf 25954184863)) (node (lf 59095757) (lf 6625951021549582) (lf 59095757) (lf 59095757)) (node (lf 202023) (lf 34414305328) (lf 202023) (lf 202023))))) (node (node (node (node (lf 71303) (lf 210235) (lf 8175717504284722) (lf 71303)) (node (lf 7661177353) (lf 6415121007530008) (lf 7661177353) (lf 7661177353)) (node (lf 17070649) (lf 14522669618212) (lf 17070649) (lf 17070649)) (node (lf 17622443339984) (lf 8597237945885710) (lf 17622443339984) (lf 17622443339984))) (node (node (lf 27022144137) (lf 221561) (lf 8601229849581628) (lf 27022144137)) (node (lf 31724755626) (lf 7261745772531742) (lf 31724755626) (lf 31724755626)) (node (lf 31327621831) (lf 16246171031632) (lf 31327621831) (lf 31327621831)) (node (lf 31333140680) (lf 6485353923890212) (lf 31333140680) (lf 31333140680))) (node (node (lf 47003283) (lf 45172268) (lf 47003283) (lf 47003283)) (node (lf 16020005) (lf 7261198164197422) (lf 16020005) (lf 16020005)) (node (lf 21274185) (lf 8175711867140104) (lf 21274185) (lf 21274185)) (node (lf 65923827) (lf 8601226628356132) (lf 65923827) (lf 65923827))) (node (node (lf 25677346447) (lf 39919640) (lf 25677346447) (lf 25677346447)) (node (lf 25952612009) (lf 34141699136) (lf 25952612009) (lf 25952612009)) (node (lf 23374409) (lf 67133452) (lf 23374409) (lf 23374409)) (node (lf 201607) (lf 17623906048042) (lf 201607) (lf 201607)))) (node (node (node (lf 18094597) (lf 211273) (lf 8601228507404338) (lf 18094597)) (node (lf 31321313929) (lf 13214572118040) (lf 31321313929) (lf 31321313929)) (node (lf 101059) (lf 14523744937002) (lf 101059) (lf 101059)) (node (lf 120483) (lf 5992633124538388) (lf 120483) (lf 120483))) (node (node (lf 13904191757451) (lf 26218143790) (lf 17624985036862) (lf 13904191757451)) (node (lf 14910510631) (lf 41480222) (lf 14910510631) (lf 14910510631)) (node (lf 20748875) (lf 5780013451320328) (lf 20748875) (lf 20748875)) (node (lf 62772939) (lf 12666410131492) (lf 62772939) (lf 62772939))) (node (node (lf 14433815) (lf 47793718) (lf 14433815) (lf 14433815)) (node (lf 8470687283) (lf 27694505006) (lf 8470687283) (lf 8470687283)) (node (lf 15421268400328) (lf 19071507468) (lf 15421268400328) (lf 15421268400328)) (node (lf 31780407) (lf 6486178826052646) (lf 31780407) (lf 31780407))) (node (node (lf 22051) (lf 15415749165096) (lf 22051) (lf 22051)) (node (lf 11056284949308458) (lf 28507678796) (lf 11056284949308458) (lf 11056284949308458)) (node (lf 48733) (lf 14318905096204) (lf 48733) (lf 48733)) (node (lf 203021) (lf 16242520911920) (lf 203021) (lf 203021)))) (node (node (node (lf 37556871) (lf 210263) (lf 8177092699136056) (lf 37556871)) (node (lf 16103756617378) (lf 15413595389976) (lf 16103756617378) (lf 16103756617378)) (node (lf 8036632798268098) (lf 29981968432) (lf 8036632798268098) (lf 8036632798268098)) (node (lf 62247653) (lf 17615041877012) (lf 62247653) (lf 62247653))) (node (node (lf 23526186635) (lf 13770107686936) (lf 17623916009552) (lf 23526186635)) (node (lf 32128196239) (lf 7191378370007080) (lf 32128196239) (lf 32128196239)) (node (lf 31867642573) (lf 11425699351560) (lf 31867642573) (lf 31867642573)) (node (lf 33349199) (lf 6627328363884580) (lf 33349199) (lf 33349199))) (node (node (lf 5047131659050690568) (lf 17481633430600) (lf 5047131659050690568) (lf 5047131659050690568)) (node (lf 33200369319) (lf 13768354467894) (lf 33200369319) (lf 33200369319)) (node (lf 32940337861) (lf 12666410125324) (lf 32940337861) (lf 32940337861)) (node (lf 65147) (lf 12942094393386) (lf 65147) (lf 65147))) (node (node (lf 15691169481860) (lf 17479212530742) (lf 15691169481860) (lf 15691169481860)) (node (lf 17062723103) (lf 8952252160589908) (lf 17062723103) (lf 17062723103)) (node (lf 108235) (lf 16798721298444) (lf 108235) (lf 108235)) (node (lf 218399) (lf 16793084132400) (lf 218399) (lf 218399)))) (node (node (node (lf 9293627408781828) (lf 207213) (lf 8598068753628220) (lf 9293627408781828)) (node (lf 6588484109) (lf 7893277768440862) (lf 6588484109) (lf 6588484109)) (node (lf 102985) (lf 16246164740152) (lf 102985) (lf 102985)) (node (lf 61198023) (lf 7331288541329428) (lf 61198023) (lf 61198023))) (node (node (lf 7258857692533894) (lf 11979780283432) (lf 7258857692533894) (lf 7258857692533894)) (node (lf 32662972051) (lf 26888671276) (lf 32662972051) (lf 32662972051)) (node (lf 32132931275) (lf 16785836367880) (lf 32132931275) (lf 32132931275)) (node (lf 17486885526702) (lf 8175853064191012) (lf 17486885526702) (lf 17486885526702))) (node (node (lf 81563) (lf 17484854656096) (lf 81563) (lf 81563)) (node (lf 8739122729) (lf 13769696645184) (lf 8739122729) (lf 8739122729)) (node (lf 111315) (lf 12942094390284) (lf 111315) (lf 111315)) (node (lf 34291441343) (lf 8316179042037802) (lf 34291441343) (lf 34291441343))) (node (node (lf 8104935117636742) (lf 53551180) (lf 8104935117636742) (lf 8104935117636742)) (node (lf 34276212383) (lf 29975139340) (lf 34276212383) (lf 34276212383)) (node (lf 113357) (lf 8174063404992526) (lf 113357) (lf 113357)) (node (lf 199979) (lf 34420609072) (lf 199979) (lf 199979))))) (node (node (node (node (lf 75403) (lf 211265) (lf 6909217538604082) (lf 75403)) (node (lf 14107828777) (lf 22588444696) (lf 14107828777) (lf 14107828777)) (node (lf 25954187961) (lf 14523743364132) (lf 25954187961) (lf 25954187961)) (node (lf 6381115388755739682) (lf 17616919359502) (lf 6381115388755739682) (lf 6381115388755739682))) (node (node (lf 7048439726935172) (lf 210303) (lf 8176268870715454) (lf 7048439726935172)) (node (lf 6589011495) (lf 8950595645378590) (lf 6589011495) (lf 6589011495)) (node (lf 29178038921) (lf 16799283079276) (lf 29178038921) (lf 29178038921)) (node (lf 31333126312) (lf 7329778860313636) (lf 31333126312) (lf 31333126312))) (node (node (lf 22292997) (lf 15416559452206) (lf 22292997) (lf 22292997)) (node (lf 30700069) (lf 8950048037044270) (lf 30700069) (lf 30700069)) (node (lf 25469517) (lf 17617723096072) (lf 25469517) (lf 25469517)) (node (lf 65922739) (lf 17624978221092) (lf 65922739) (lf 65922739))) (node (node (lf 15281266963598) (lf 13215383715870) (lf 15281266963598) (lf 15281266963598)) (node (lf 13219017609368) (lf 27432884296) (lf 13219017609368) (lf 13219017609368)) (node (lf 31769177) (lf 16241715602444) (lf 31769177) (lf 31769177)) (node (lf 209815) (lf 12943168136240) (lf 209815) (lf 209815)))) (node (node (node (lf 43324037) (lf 216397) (lf 6697974670850104) (lf 43324037)) (node (lf 8175441434724488) (lf 7472851201331224) (lf 8175441434724488) (lf 8175441434724488)) (node (lf 11428729413) (lf 14527771484202) (lf 11428729413) (lf 11428729413)) (node (lf 8530729332999330) (lf 6625951826855956) (lf 8530729332999330) (lf 8530729332999330))) (node (node (lf 18427031853578) (lf 27431608396) (lf 8599306777960516) (lf 18427031853578)) (node (lf 14914706983) (lf 6767379195386920) (lf 14914706983) (lf 14914706983)) (node (lf 54367883) (lf 7328538151626760) (lf 54367883) (lf 54367883)) (node (lf 121453) (lf 14315683864612) (lf 121453) (lf 121453))) (node (node (lf 48050839) (lf 15418975371328) (lf 48050839) (lf 48050839)) (node (lf 5586648824694721558) (lf 8951422426589230) (lf 5586648824694721558) (lf 5586648824694721558)) (node (lf 15421267873936) (lf 11289867855884) (lf 15421267873936) (lf 15421267873936)) (node (lf 66973415) (lf 8175441015762982) (lf 66973415) (lf 66973415))) (node (node (lf 87715) (lf 14041896491052) (lf 87715) (lf 87715)) (node (lf 31277) (lf 53538892) (lf 31277) (lf 31277)) (node (lf 42571) (lf 34409052172) (lf 42571) (lf 42571)) (node (lf 197903) (lf 13081949796400) (lf 197903) (lf 197903)))) (node (node (node (lf 39657095) (lf 210267) (lf 17620151607352) (lf 39657095)) (node (lf 88621) (lf 34131213336) (lf 88621) (lf 88621)) (node (lf 8036632797480068) (lf 67216944) (lf 8036632797480068) (lf 8036632797480068)) (node (lf 64346853) (lf 16237689069588) (lf 64346853) (lf 64346853))) (node (node (lf 27821153927) (lf 42807320) (lf 8601235755161704) (lf 27821153927)) (node (lf 16380782793870) (lf 7473128226723880) (lf 16380782793870) (lf 16380782793870)) (node (lf 16245767640260) (lf 17614501858312) (lf 16245767640260) (lf 16245767640260)) (node (lf 6597710727469374510) (lf 8386546981433380) (lf 6597710727469374510) (lf 6597710727469374510))) (node (node (lf 24870464137) (lf 27431596108) (lf 24870464137) (lf 24870464137)) (node (lf 25683644055) (lf 7895892329801782) (lf 25683644055) (lf 25683644055)) (node (lf 8600134121530564) (lf 15964957591564) (lf 8600134121530564) (lf 8600134121530564)) (node (lf 130687) (lf 15965762904106) (lf 130687) (lf 130687))) (node (node (lf 5299825134215644166) (lf 15418970390592) (lf 5299825134215644166) (lf 5299825134215644166)) (node (lf 16539167) (lf 58781792) (lf 16539167) (lf 16539167)) (node (lf 104091) (lf 34421659660) (lf 104091) (lf 104091)) (node (lf 205089) (lf 16244131530800) (lf 205089) (lf 205089)))) (node (node (node (lf 22722974343) (lf 211313) (lf 8317006091683900) (lf 22722974343)) (node (lf 14642600461) (lf 7893827524258846) (lf 14642600461) (lf 14642600461)) (node (lf 14112034313) (lf 34418290744) (lf 14112034313) (lf 14112034313)) (node (lf 62770855) (lf 17617457805332) (lf 62770855) (lf 62770855))) (node (node (lf 7259959083209862) (lf 13770111881256) (lf 7259959083209862) (lf 7259959083209862)) (node (lf 32527697042) (lf 30109909036) (lf 32527697042) (lf 32527697042)) (node (lf 32132931215) (lf 7330599735944200) (lf 32132931215) (lf 32132931215)) (node (lf 29153841) (lf 7331840444631076) (lf 29153841) (lf 29153841))) (node (node (lf 41760395) (lf 34142485624) (lf 41760395) (lf 41760395)) (node (lf 16255315497) (lf 14044574554176) (lf 16255315497) (lf 16255315497)) (node (lf 111255) (lf 16790399767564) (lf 111255) (lf 111255)) (node (lf 9024755801373886) (lf 8316453919946794) (lf 9024755801373886) (lf 9024755801373886))) (node (node (lf 7661178405) (lf 28491968596) (lf 7661178405) (lf 7661178405)) (node (lf 34275679903) (lf 29978816524) (lf 34275679903) (lf 34275679903)) (node (lf 48671) (lf 11426504657934) (lf 48671) (lf 48671)) (node (lf 198961) (lf 16799526607920) (lf 198961) (lf 198961)))))) (node (node (node (node (node (lf 5639) (lf 212277) (lf 8316180115779634) (lf 5639)) (node (lf 14105727527) (lf 73848) (lf 14105727527) (lf 14105727527)) (node (lf 17480430476446) (lf 28357189646) (lf 17480430476446) (lf 17480430476446)) (node (lf 115297) (lf 12663457341454) (lf 115297) (lf 115297))) (node (node (lf 27015844485) (lf 203659) (lf 8599305704218684) (lf 27015844485)) (node (lf 25412589221) (lf 7190827272011806) (lf 25412589221) (lf 25412589221)) (node (lf 5912387943877872708) (lf 34415147068) (lf 5912387943877872708) (lf 5912387943877872708)) (node (lf 31773287) (lf 8600949602963476) (lf 31773287) (lf 31773287))) (node (node (lf 54600328) (lf 15415754145832) (lf 54600328) (lf 54600328)) (node (lf 30700083) (lf 7049404735319086) (lf 30700083) (lf 30700083)) (node (lf 8389164252630158) (lf 8175436989231112) (lf 8389164252630158) (lf 8389164252630158)) (node (lf 28627505) (lf 8388196248887332) (lf 28627505) (lf 28627505))) (node (node (lf 29577262228) (lf 12527383637016) (lf 29577262228) (lf 29577262228)) (node (lf 14963225) (lf 7895893671979072) (lf 14963225) (lf 14963225)) (node (lf 114327) (lf 25517645836) (lf 114327) (lf 114327)) (node (lf 34560655552) (lf 8317003675764778) (lf 34560655552) (lf 34560655552)))) (node (node (node (lf 68101) (lf 220481) (lf 8598479728314418) (lf 68101)) (node (lf 31317118629) (lf 7893826718952472) (lf 31317118629) (lf 31317118629)) (node (lf 17618139969720) (lf 16795915315236) (lf 17618139969720) (lf 17618139969720)) (node (lf 117411) (lf 8177087061991438) (lf 117411) (lf 117411))) (node (node (lf 11278859) (lf 219519) (lf 8389849006002238) (lf 11278859)) (node (lf 6589009423) (lf 27690310686) (lf 6589009423) (lf 6589009423)) (node (lf 8177645701663940) (lf 11700575672328) (lf 8177645701663940) (lf 8177645701663940)) (node (lf 29152811) (lf 6274522567693348) (lf 29152811) (lf 29152811))) (node (node (lf 55915157) (lf 51207214) (lf 55915157) (lf 55915157)) (node (lf 30689813) (lf 8950597792862254) (lf 30689813) (lf 30689813)) (node (lf 30253883081) (lf 8388192490790920) (lf 30253883081) (lf 30253883081)) (node (lf 64349412) (lf 12666678566950) (lf 64349412) (lf 64349412))) (node (node (lf 25461279) (lf 21244211230) (lf 25461279) (lf 25461279)) (node (lf 25818386584) (lf 30117249096) (lf 25818386584) (lf 25818386584)) (node (lf 59093717) (lf 14318368223244) (lf 59093717) (lf 59093717)) (node (lf 200969) (lf 16241715602480) (lf 200969) (lf 200969)))) (node (node (node (lf 13491068014725) (lf 218447) (lf 8316593237949496) (lf 13491068014725)) (node (lf 6320051723) (lf 7895338547451928) (lf 6320051723) (lf 6320051723)) (node (lf 28642218693) (lf 34418283562) (lf 28642218693) (lf 28642218693)) (node (lf 27576869) (lf 8596414117465108) (lf 27576869) (lf 27576869))) (node (node (lf 10615537167) (lf 83600) (lf 17624181300292) (lf 10615537167)) (node (lf 32123999911) (lf 12529524829224) (lf 32123999911) (lf 32123999911)) (node (lf 10891856397) (lf 11288260397064) (lf 10891856397) (lf 10891856397)) (node (lf 31871060172) (lf 34402754596) (lf 31871060172) (lf 31871060172))) (node (node (lf 48049799) (lf 51216448) (lf 48049799) (lf 48049799)) (node (lf 24878343847) (lf 17478134067246) (lf 24878343847) (lf 24878343847)) (node (lf 108179) (lf 16237689055244) (lf 108179) (lf 108179)) (node (lf 13237654830239832) (lf 17617730960422) (lf 13237654830239832) (lf 13237654830239832))) (node (node (lf 5263725831013024772) (lf 15416554471470) (lf 5263725831013024772) (lf 5263725831013024772)) (node (lf 17071663) (lf 30118821966) (lf 17071663) (lf 17071663)) (node (lf 6237280849675981850) (lf 16793889441804) (lf 6237280849675981850) (lf 6237280849675981850)) (node (lf 211225) (lf 16380497262640) (lf 211225) (lf 211225)))) (node (node (node (lf 6977933276680327) (lf 213345) (lf 8601229312710712) (lf 6977933276680327)) (node (lf 8199099941) (lf 11566109970462) (lf 8199099941) (lf 8199099941)) (node (lf 5876288089845695494) (lf 16247773780018) (lf 5876288089845695494) (lf 5876288089845695494)) (node (lf 60132005) (lf 6697282644239380) (lf 60132005) (lf 60132005))) (node (node (lf 27824823947) (lf 14044987168798) (lf 17624997095532) (lf 27824823947)) (node (lf 17064495) (lf 7189592200469548) (lf 17064495) (lf 17064495)) (node (lf 14919441935) (lf 12250333601800) (lf 14919441935) (lf 14919441935)) (node (lf 34288291503) (lf 7331290688813092) (lf 34288291503) (lf 34288291503))) (node (node (lf 14863981684872) (lf 28505337940) (lf 14863981684872) (lf 14863981684872)) (node (lf 8668436978551958) (lf 8952248134058038) (lf 8668436978551958) (lf 8668436978551958)) (node (lf 48729) (lf 11704602217484) (lf 48729) (lf 48729)) (node (lf 6885977045520137278) (lf 6626916852327466) (lf 6885977045520137278) (lf 6885977045520137278))) (node (node (lf 24606232199) (lf 14183093541960) (lf 24606232199) (lf 24606232199)) (node (lf 17062194719) (lf 14527762571272) (lf 17062194719) (lf 17062194719)) (node (lf 25475661) (lf 17612087502862) (lf 25475661) (lf 25475661)) (node (lf 208165) (lf 16245742149680) (lf 208165) (lf 208165))))) (node (node (node (node (lf 75397) (lf 213303) (lf 6697973865543730) (lf 75397)) (node (lf 7663276581) (lf 7258858749180952) (lf 7663276581) (lf 7663276581)) (node (lf 17071673) (lf 16246155302932) (lf 17071673) (lf 17071673)) (node (lf 15491736383696) (lf 16374323240974) (lf 15491736383696) (lf 15491736383696))) (node (node (lf 22722978441) (lf 215971) (lf 8600954971672636) (lf 22722978441)) (node (lf 25278370980) (lf 13215377424414) (lf 25278370980) (lf 25278370980)) (node (lf 28104298181) (lf 34418293822) (lf 28104298181) (lf 28104298181)) (node (lf 16267907625) (lf 17624168717332) (lf 16267907625) (lf 16267907625))) (node (node (lf 40708755) (lf 14041878648867) (lf 40708755) (lf 40708755)) (node (lf 13388309) (lf 24473267246) (lf 13388309) (lf 13388309)) (node (lf 13040393805) (lf 6697968228399112) (lf 13040393805) (lf 13040393805)) (node (lf 25303558692912) (lf 8600951750447140) (lf 25303558692912) (lf 25303558692912))) (node (node (lf 81439) (lf 14176651090968) (lf 81439) (lf 81439)) (node (lf 16257413673) (lf 30115151936) (lf 16257413673) (lf 16257413673)) (node (lf 8670640303869078) (lf 31703719948) (lf 8670640303869078) (lf 8670640303869078)) (node (lf 197891) (lf 8600952555753514) (lf 197891) (lf 197891)))) (node (node (node (lf 18092549) (lf 202053) (lf 17620150034482) (lf 18092549)) (node (lf 24874666633) (lf 7190826466705432) (lf 24874666633) (lf 24874666633)) (node (lf 34410428600) (lf 34418281510) (lf 34410428600) (lf 34410428600)) (node (lf 118435) (lf 17623898707982) (lf 118435) (lf 118435))) (node (node (lf 53288587) (lf 26213949470) (lf 17623911290942) (lf 53288587)) (node (lf 14911036943) (lf 15414400696350) (lf 14911036943) (lf 14911036943)) (node (lf 8177645701663880) (lf 14311925749768) (lf 8177645701663880) (lf 8177645701663880)) (node (lf 62248651) (lf 8596691142857764) (lf 62248651) (lf 62248651))) (node (node (lf 77335) (lf 14594749278262) (lf 77335) (lf 77335)) (node (lf 10844765591980052) (lf 7473266470984750) (lf 10844765591980052) (lf 10844765591980052)) (node (lf 28105347729) (lf 17623897135112) (lf 28105347729) (lf 28105347729)) (node (lf 64342228) (lf 16240104988710) (lf 64342228) (lf 64342228))) (node (node (lf 38679904286) (lf 13216725893160) (lf 38679904286) (lf 38679904286)) (node (lf 16541227) (lf 7895482965728332) (lf 16541227) (lf 16541227)) (node (lf 59093657) (lf 34408001548) (lf 59093657) (lf 59093657)) (node (lf 208137) (lf 13081412923440) (lf 208137) (lf 208137)))) (node (node (node (lf 18616839) (lf 217429) (lf 8317005554812984) (lf 18616839)) (node (lf 31587130027) (lf 7895888303269912) (lf 31587130027) (lf 31587130027)) (node (lf 28642216581) (lf 29978816560) (lf 28642216581) (lf 28642216581)) (node (lf 30722629) (lf 6485626654315540) (lf 30722629) (lf 30722629))) (node (node (lf 9505146765057546) (lf 13421544225816) (lf 8600957656027216) (lf 9505146765057546)) (node (lf 25681546895) (lf 7894516061208616) (lf 25681546895) (lf 25681546895)) (node (lf 31864494795) (lf 8174062599686152) (lf 31864494795) (lf 31864494795)) (node (lf 16317982808236) (lf 8315765919867940) (lf 16317982808236) (lf 16317982808236))) (node (node (lf 14955029) (lf 26886336584) (lf 14955029) (lf 14955029)) (node (lf 25684176535) (lf 25817546806) (lf 25684176535) (lf 25684176535)) (node (lf 6128138514200037396) (lf 11704333781004) (lf 6128138514200037396) (lf 6128138514200037396)) (node (lf 13237654827085880) (lf 17624978745382) (lf 13237654827085880) (lf 13237654827085880))) (node (node (lf 15691170269858) (lf 15417628213302) (lf 15691170269858) (lf 15691170269858)) (node (lf 8740695583) (lf 34145369166) (lf 8740695583) (lf 8740695583)) (node (lf 128733) (lf 16795500060684) (lf 128733) (lf 128733)) (node (lf 210207) (lf 15968447265840) (lf 210207) (lf 210207)))) (node (node (node (lf 9293625257364484) (lf 220075) (lf 17624983463992) (lf 9293625257364484)) (node (lf 14645746219) (lf 6767377853209630) (lf 14645746219) (lf 14645746219)) (node (lf 60661447) (lf 34418287666) (lf 60661447) (lf 60661447)) (node (lf 29150759) (lf 8316176089247764) (lf 29150759) (lf 29150759))) (node (node (lf 27829018247) (lf 42810398) (lf 27829018247) (lf 27829018247)) (node (lf 10700453750265896) (lf 7191378906877996) (lf 10700453750265896) (lf 10700453750265896)) (node (lf 6020685853485730830) (lf 14311925768200) (lf 6020685853485730830) (lf 6020685853485730830)) (node (lf 17486886587566) (lf 8597928093448228) (lf 17486886587566) (lf 17486886587566))) (node (node (lf 14868143220872) (lf 58803808) (lf 14868143220872) (lf 14868143220872)) (node (lf 14970409) (lf 7261750335934528) (lf 14970409) (lf 14970409)) (node (lf 36375) (lf 22829618188) (lf 36375) (lf 36375)) (node (lf 34560929519) (lf 8597241703982122) (lf 34560929519) (lf 34560929519))) (node (node (lf 6415535501558918) (lf 17481628449864) (lf 6415535501558918) (lf 6415535501558918)) (node (lf 34276212407) (lf 28362950668) (lf 34276212407) (lf 34276212407)) (node (lf 115421) (lf 6696319766251534) (lf 115421) (lf 115421)) (node (lf 207143) (lf 16248963387440) (lf 207143) (lf 207143))))) (node (node (node (node (lf 75399) (lf 212283) (lf 8316454993688626) (lf 75399)) (node (lf 14107824677) (lf 6766964731039768) (lf 14107824677) (lf 14107824677)) (node (lf 17070641) (lf 15347303339044) (lf 17070641) (lf 17070641)) (node (lf 52837) (lf 17616114050062) (lf 52837) (lf 52837))) (node (node (lf 5921439234722948) (lf 199555) (lf 17623910766652) (lf 5921439234722948)) (node (lf 16243074880676) (lf 7895064474849310) (lf 16243074880676) (lf 16243074880676)) (node (lf 28104298121) (lf 34415157328) (lf 28104298121) (lf 28104298121)) (node (lf 31333140648) (lf 6626091413294116) (lf 31333140648) (lf 31333140648))) (node (node (lf 7400970914441363) (lf 51206188) (lf 7400970914441363) (lf 7400970914441363)) (node (lf 16019989) (lf 7894516866514990) (lf 16019989) (lf 16019989)) (node (lf 25469519) (lf 8316449356544008) (lf 25469519) (lf 25469519)) (node (lf 64349875) (lf 17623904475172) (lf 64349875) (lf 64349875))) (node (node (lf 25677344399) (lf 11566116261918) (lf 25677344399) (lf 25677344399)) (node (lf 25952611993) (lf 7262026287585352) (lf 25952611993) (lf 25952611993)) (node (lf 31765077) (lf 12668289180684) (lf 31765077) (lf 31765077)) (node (lf 201987) (lf 8601364872617002) (lf 201987) (lf 201987)))) (node (node (node (lf 18098693) (lf 213321) (lf 17623908145202) (lf 18098693)) (node (lf 12667110115464) (lf 25809682456) (lf 12667110115464) (lf 12667110115464)) (node (lf 102083) (lf 14524550246442) (lf 102083) (lf 102083)) (node (lf 124611) (lf 11289871009812) (lf 124611) (lf 124611))) (node (node (lf 18422728758276) (lf 26220240950) (lf 8177094309748804) (lf 18422728758276)) (node (lf 14914706987) (lf 34132786206) (lf 14914706987) (lf 14914706987)) (node (lf 54368971) (lf 9776431897608) (lf 54368971) (lf 54368971)) (node (lf 62772907) (lf 12941289087012) (lf 62772907) (lf 62772907))) (node (node (lf 40185491) (lf 13769707917376) (lf 40185491) (lf 40185491)) (node (lf 7664854567) (lf 7895891256059950) (lf 7664854567) (lf 7664854567)) (node (lf 14390073069712) (lf 12938336279564) (lf 14390073069712) (lf 14390073069712)) (node (lf 33353271) (lf 6626916315456550) (lf 33353271) (lf 33353271))) (node (node (lf 26147) (lf 22586388520) (lf 26147) (lf 26147)) (node (lf 11056284949308442) (lf 15420574711884) (lf 11056284949308442) (lf 11056284949308442)) (node (lf 47691) (lf 15968178829324) (lf 47691) (lf 47691)) (node (lf 204045) (lf 16379960389680) (lf 204045) (lf 204045)))) (node (node (node (lf 39654023) (lf 213335) (lf 8317830188539960) (lf 39654023)) (node (lf 8245123388097674) (lf 30104666136) (lf 8245123388097674) (lf 8245123388097674)) (node (lf 7473132551373956) (lf 31193878576) (lf 7473132551373956) (lf 7473132551373956)) (node (lf 64344805) (lf 12251944214548) (lf 64344805) (lf 64344805))) (node (node (lf 27821153931) (lf 15415080173592) (lf 17624184446032) (lf 27821153931)) (node (lf 13080233331854) (lf 7472853348814888) (lf 13080233331854) (lf 13080233331854)) (node (lf 31867640517) (lf 6485350165793800) (lf 31867640517) (lf 31867640517)) (node (lf 33349167) (lf 7331015810904100) (lf 33349167) (lf 33349167))) (node (node (lf 20574972553) (lf 14183643782220) (lf 20574972553) (lf 20574972553)) (node (lf 25683650215) (lf 26891292726) (lf 25683650215) (lf 25683650215)) (node (lf 29181184661) (lf 12941289080844) (lf 29181184661) (lf 29181184661)) (node (lf 66975475) (lf 13079533871146) (lf 66975475) (lf 66975475))) (node (node (lf 7394316839) (lf 13769702936640) (lf 7394316839) (lf 7394316839)) (node (lf 16543279) (lf 55636052) (lf 16543279) (lf 16543279)) (node (lf 128723) (lf 34420609036) (lf 128723) (lf 128723)) (node (lf 220447) (lf 34409577520) (lf 220447) (lf 220447)))) (node (node (node (lf 20573393543) (lf 209261) (lf 17617736727612) (lf 20573393543)) (node (lf 14642600485) (lf 23395327006) (lf 14642600485) (lf 14642600485)) (node (lf 10890808901) (lf 16247775352888) (lf 10890808901) (lf 10890808901)) (node (lf 61197991) (lf 8175713477752852) (lf 61197991) (lf 61197991))) (node (node (lf 7259957204161670) (lf 13423695911976) (lf 7259957204161670) (lf 7259957204161670)) (node (lf 24474633362) (lf 27425544236) (lf 24474633362) (lf 24474633362)) (node (lf 28105873039) (lf 34395414536) (lf 28105873039) (lf 28105873039)) (node (lf 8953285932850350) (lf 8316590553594916) (lf 8953285932850350) (lf 8953285932850350))) (node (node (lf 79507) (lf 17484863044704) (lf 79507) (lf 79507)) (node (lf 8739122713) (lf 26893914176) (lf 8739122713) (lf 8739122713)) (node (lf 114393) (lf 13491852301324) (lf 114393) (lf 114393)) (node (lf 9024756340350174) (lf 8597654020845610) (lf 9024756340350174) (lf 9024756340350174))) (node (node (lf 8104935922943110) (lf 15420849438798) (lf 8104935922943110) (lf 8104935922943110)) (node (lf 25683648159) (lf 55336972) (lf 25683648159) (lf 25683648159)) (node (lf 49759) (lf 8385169639098382) (lf 49759) (lf 49759)) (node (lf 203051) (lf 16386939738160) (lf 203051) (lf 203051))))) (node (node (node (node (lf 83595) (lf 213313) (lf 8175854943239218) (lf 83595)) (node (lf 14105727497) (lf 23125317656) (lf 14105727497) (lf 14105727497)) (node (lf 34544647869) (lf 14524548673572) (lf 34544647869) (lf 34544647869)) (node (lf 118501) (lf 7331287736023054) (lf 118501) (lf 118501))) (node (node (lf 7048439728771718) (lf 211867) (lf 8317006360119358) (lf 7048439728771718)) (node (lf 8468586027) (lf 7895339352758302) (lf 8468586027) (lf 8468586027)) (node (lf 31325522569) (lf 34421712492) (lf 31325522569) (lf 31325522569)) (node (lf 31332602024) (lf 8174203796737060) (lf 31332602024) (lf 31332602024))) (node (node (lf 9716662359303172) (lf 15419380908078) (lf 9716662359303172) (lf 9716662359303172)) (node (lf 30700053) (lf 7261747920015406) (lf 30700053) (lf 30700053)) (node (lf 25469513) (lf 7331836686534664) (lf 25469513) (lf 25469513)) (node (lf 8813030826419378) (lf 11704603792422) (lf 8813030826419378) (lf 8813030826419378))) (node (node (lf 15281266961550) (lf 13765139533854) (lf 15281266961550) (lf 15281266961550)) (node (lf 25818393768) (lf 7895482428857416) (lf 25818393768) (lf 25818393768)) (node (lf 25473561) (lf 16791473513484) (lf 25473561) (lf 25473561)) (node (lf 218023) (lf 13080607614000) (lf 218023) (lf 218023)))) (node (node (node (lf 51712645) (lf 210255) (lf 8316455798995000) (lf 51712645)) (node (lf 15967659052168) (lf 7895063669542936) (lf 15967659052168) (lf 15967659052168)) (node (lf 10353936901) (lf 15971283161130) (lf 10353936901) (lf 10353936901)) (node (lf 117349) (lf 8174064210298900) (lf 117349) (lf 117349))) (node (node (lf 9434640309031940) (lf 28505350228) (lf 17620154753092) (lf 9434640309031940)) (node (lf 14910508559) (lf 7893279110618152) (lf 14910508559) (lf 14910508559)) (node (lf 8247326714725514) (lf 8313700577454088) (lf 8247326714725514) (lf 8247326714725514)) (node (lf 28613165) (lf 15964957597732) (lf 28613165) (lf 28613165))) (node (node (lf 41758355) (lf 15419385626688) (lf 41758355) (lf 41758355)) (node (lf 5588619561984091174) (lf 15416548180014) (lf 5588619561984091174) (lf 5588619561984091174)) (node (lf 43603) (lf 11702186289164) (lf 43603) (lf 43603)) (node (lf 66973367) (lf 8597653483974694) (lf 66973367) (lf 66973367))) (node (node (lf 91811) (lf 14179335445548) (lf 91811) (lf 91811)) (node (lf 50690733) (lf 34144844876) (lf 50690733) (lf 50690733)) (node (lf 63059) (lf 14319173532684) (lf 63059) (lf 63059)) (node (lf 200975) (lf 13494268229680) (lf 200975) (lf 200975)))) (node (node (node (lf 43851399) (lf 212315) (lf 8319479455993912) (lf 43851399)) (node (lf 6588487205) (lf 6133646834028574) (lf 6588487205) (lf 6588487205)) (node (lf 101959) (lf 67223088) (lf 101959) (lf 101959)) (node (lf 62245573) (lf 16787446980628) (lf 62245573) (lf 62245573))) (node (node (lf 23529857679) (lf 51195928) (lf 17623922301032) (lf 23529857679)) (node (lf 16380782791822) (lf 27424495656) (lf 16380782791822) (lf 16380782791822)) (node (lf 16247379040970) (lf 11700577260552) (lf 16247379040970) (lf 16247379040970)) (node (lf 34288293583) (lf 8597653215539236) (lf 34288293583) (lf 34288293583))) (node (node (lf 29165431433) (lf 53577292) (lf 29165431433) (lf 29165431433)) (node (lf 6697699689188502) (lf 14592988194870) (lf 6697699689188502) (lf 6697699689188502)) (node (lf 7755433910044820) (lf 16239836547084) (lf 7755433910044820) (lf 7755433910044820)) (node (lf 13449173917031518) (lf 16240641859626) (lf 13449173917031518) (lf 13449173917031518))) (node (node (lf 5299825683971458054) (lf 25807614016) (lf 5299825683971458054) (lf 5299825683971458054)) (node (lf 33324591) (lf 34150087776) (lf 33324591) (lf 33324591)) (node (lf 128667) (lf 34422184972) (lf 128667) (lf 128667)) (node (lf 198949) (lf 16381571008560) (lf 198949) (lf 198949)))) (node (node (node (lf 27017941639) (lf 215409) (lf 17618542037052) (lf 27017941639)) (node (lf 8199096845) (lf 12528182651934) (lf 8199096845) (lf 8199096845)) (node (lf 14114132549) (lf 15971287879740) (lf 14114132549) (lf 14114132549)) (node (lf 64868007) (lf 8598063384919060) (lf 64868007) (lf 64868007))) (node (node (lf 28089589385) (lf 14041364600872) (lf 28089589385) (lf 28089589385)) (node (lf 16654588003474) (lf 45150252) (lf 16654588003474) (lf 16654588003474)) (node (lf 32132402831) (lf 8597237140579336) (lf 32132402831) (lf 32132402831)) (node (lf 29151825) (lf 8176265381054500) (lf 29151825) (lf 29151825))) (node (node (lf 49624725) (lf 66668158) (lf 49624725) (lf 49624725)) (node (lf 16255315481) (lf 27430787136) (lf 16255315481) (lf 16255315481)) (node (lf 108231) (lf 34404324364) (lf 108231) (lf 108231)) (node (lf 8989227831901374) (lf 17617463572522) (lf 8989227831901374) (lf 8989227831901374))) (node (node (lf 5513169417) (lf 55648340) (lf 5513169417) (lf 5513169417)) (node (lf 13219822918814) (lf 32804497420) (lf 13219822918814) (lf 13219822918814)) (node (lf 115423) (lf 6626088460504078) (lf 115423) (lf 115423)) (node (lf 201009) (lf 34422185008) (lf 201009) (lf 201009)))))) (node (node (node (node (node (lf 4650039322884967428) (lf 219445) (lf 8386548860481586) (lf 4650039322884967428)) (node (lf 7661178377) (lf 66658430) (lf 7661178377) (lf 7661178377)) (node (lf 98881) (lf 14522665423892) (lf 98881) (lf 98881)) (node (lf 12391577405141072) (lf 12938336296974) (lf 12391577405141072) (lf 12391577405141072))) (node (node (lf 22722974341) (lf 211321) (lf 17620152655932) (lf 22722974341)) (node (lf 31855040165) (lf 7261196016713758) (lf 31855040165) (lf 31855040165)) (node (lf 5911824443228325896) (lf 34409070140) (lf 5911824443228325896) (lf 5911824443228325896)) (node (lf 31773257) (lf 17623363407892) (lf 31773257) (lf 31773257))) (node (node (lf 13380115) (lf 22591369256) (lf 13380115) (lf 13380115)) (node (lf 16016933) (lf 7260510969424942) (lf 16016933) (lf 16016933)) (node (lf 8389164117101710) (lf 8316174478635016) (lf 8389164117101710) (lf 8389164117101710)) (node (lf 28615217) (lf 8599302482993188) (lf 28615217) (lf 28615217))) (node (node (lf 57768090) (lf 13214578409496) (lf 57768090) (lf 57768090)) (node (lf 31748649) (lf 14594330372160) (lf 31748649) (lf 31748649)) (node (lf 126663) (lf 26324525068) (lf 126663) (lf 126663)) (node (lf 34560655552) (lf 17618537318442) (lf 34560655552) (lf 34560655552)))) (node (node (node (lf 3412485) (lf 222127) (lf 8177091893829682) (lf 3412485)) (node (lf 24874667657) (lf 12527377345560) (lf 24874667657) (lf 24874667657)) (node (lf 17618139969720) (lf 34415134756) (lf 17618139969720) (lf 17618139969720)) (node (lf 120551) (lf 8599299530203150) (lf 120551) (lf 120551))) (node (node (lf 11279883) (lf 221567) (lf 8600955240108094) (lf 11279883)) (node (lf 14911036967) (lf 7895889108576286) (lf 14911036967) (lf 14911036967)) (node (lf 7614145052117128) (lf 18266200072) (lf 7614145052117128) (lf 7614145052117128)) (node (lf 32298539) (lf 6485628801799204) (lf 32298539) (lf 32298539))) (node (node (lf 28628560517) (lf 17478143769646) (lf 28628560517) (lf 28628560517)) (node (lf 10840917301282836) (lf 7895341500241966) (lf 10840917301282836) (lf 10840917301282836)) (node (lf 28105872017) (lf 8599298724896776) (lf 28105872017) (lf 28105872017)) (node (lf 64349396) (lf 13078997000230) (lf 64349396) (lf 64349396))) (node (node (lf 25461273) (lf 41492510) (lf 25461273) (lf 25461273)) (node (lf 16546355) (lf 8952250549977160) (lf 16546355) (lf 16546355)) (node (lf 56994505) (lf 15967641956364) (lf 56994505) (lf 56994505)) (node (lf 201993) (lf 16791473513520) (lf 201993) (lf 201993)))) (node (node (node (lf 69127) (lf 221519) (lf 8598068216757304) (lf 69127)) (node (lf 12342795) (lf 14039205845016) (lf 12342795) (lf 12342795)) (node (lf 27567426181) (lf 28366627888) (lf 27567426181) (lf 27567426181)) (node (lf 30726757) (lf 17614505004052) (lf 30726757) (lf 30726757))) (node (node (lf 9502945590383622) (lf 73795) (lf 17624986609732) (lf 9502945590383622)) (node (lf 25681548943) (lf 24471694376) (lf 25681548943) (lf 25681548943)) (node (lf 14651005453) (lf 6625950216243208) (lf 14651005453) (lf 14651005453)) (node (lf 31871060140) (lf 6486178557617188) (lf 31871060140) (lf 31871060140))) (node (node (lf 6414433838244998) (lf 14045667956808) (lf 6414433838244998) (lf 6414433838244998)) (node (lf 24878343831) (lf 34136980526) (lf 24878343831) (lf 24878343831)) (node (lf 109141) (lf 16787446966284) (lf 109141) (lf 109141)) (node (lf 13237654830239800) (lf 17618536269862) (lf 13237654830239800) (lf 13237654830239800))) (node (node (lf 23264053893) (lf 23391694894) (lf 23264053893) (lf 23264053893)) (node (lf 17071647) (lf 8952251355283534) (lf 17071647) (lf 17071647)) (node (lf 114397) (lf 34411153420) (lf 114397) (lf 114397)) (node (lf 217369) (lf 16792815695920) (lf 217369) (lf 217369)))) (node (node (node (lf 70153) (lf 215393) (lf 17623909718072) (lf 70153)) (node (lf 6051088909) (lf 22590017566) (lf 6051088909) (lf 6051088909)) (node (lf 54366919) (lf 16795918985266) (lf 54366919) (lf 54366919)) (node (lf 8601235784829092) (lf 8315763772384276) (lf 8601235784829092) (lf 8601235784829092))) (node (node (lf 27829018251) (lf 14594742986782) (lf 17624997619822) (lf 27829018251)) (node (lf 12868137) (lf 23398997036) (lf 12868137) (lf 12868137)) (node (lf 6020685853485732934) (lf 12662652035080) (lf 6020685853485732934) (lf 6020685853485732934)) (node (lf 32138698415) (lf 8175715625236516) (lf 32138698415) (lf 32138698415))) (node (node (lf 14868143221908) (lf 55674452) (lf 14868143221908) (lf 14868143221908)) (node (lf 8668436843023510) (lf 47771702) (lf 8668436843023510) (lf 8668436843023510)) (node (lf 45639) (lf 22292745228) (lf 45639) (lf 45639)) (node (lf 34560931575) (lf 6697285597029418) (lf 34560931575) (lf 34560931575))) (node (node (lf 31052354215) (lf 15420044132424) (lf 31052354215) (lf 31052354215)) (node (lf 17062190623) (lf 15352396292104) (lf 17062190623) (lf 17062190623)) (node (lf 24422989) (lf 5851894829828110) (lf 24422989) (lf 24422989)) (node (lf 197927) (lf 16383181627440) (lf 197927) (lf 197927))))) (node (node (node (node (lf 83589) (lf 214327) (lf 6909080099649586) (lf 83589)) (node (lf 6587435529) (lf 10878109891608) (lf 6587435529) (lf 6587435529)) (node (lf 17071665) (lf 16787447004692) (lf 17071665) (lf 17071665)) (node (lf 17622443342040) (lf 16786641674254) (lf 17622443342040) (lf 17622443342040))) (node (node (lf 27017945737) (lf 217465) (lf 17623373893692) (lf 27017945737)) (node (lf 16243074880676) (lf 25811255326) (lf 16243074880676) (lf 16243074880676)) (node (lf 31325523653) (lf 16795923703876) (lf 31325523653) (lf 31325523653)) (node (lf 31333388969) (lf 17624974026772) (lf 31333388969) (lf 31333388969))) (node (node (lf 47000211) (lf 14041901471788) (lf 47000211) (lf 47000211)) (node (lf 30696997) (lf 8949360842271790) (lf 30696997) (lf 30696997)) (node (lf 21274189) (lf 6909074462504968) (lf 21274189) (lf 21274189)) (node (lf 124531) (lf 17623367602212) (lf 124531) (lf 124531))) (node (node (lf 16530959) (lf 15413601681432) (lf 16530959) (lf 16530959)) (node (lf 16257413657) (lf 8952249476235328) (lf 16257413657) (lf 16257413657)) (node (lf 111193) (lf 31972679692) (lf 111193) (lf 111193)) (node (lf 199555) (lf 17623369175082) (lf 199555) (lf 199555)))) (node (node (node (lf 5511685) (lf 209221) (lf 8600953629495346) (lf 5511685)) (node (lf 31321313957) (lf 7261195211407384) (lf 31321313957) (lf 31321313957)) (node (lf 35395) (lf 28364529706) (lf 35395) (lf 35395)) (node (lf 124651) (lf 8601361114520590) (lf 124651) (lf 124651))) (node (node (lf 44906123) (lf 23128252460) (lf 8601367556971582) (lf 44906123)) (node (lf 8468059687) (lf 30106239006) (lf 8468059687) (lf 8468059687)) (node (lf 8177645701662856) (lf 16236078438408) (lf 8177645701662856) (lf 8177645701662856)) (node (lf 62248619) (lf 17615046071332) (lf 62248619) (lf 62248619))) (node (node (lf 8139287) (lf 15417633194038) (lf 8139287) (lf 8139287)) (node (lf 10844766130423828) (lf 7895478939196462) (lf 10844766130423828) (lf 10844766130423828)) (node (lf 30253882001) (lf 17624970881032) (lf 30253882001) (lf 30253882001)) (node (lf 126583) (lf 16789862899750) (lf 126583) (lf 126583))) (node (node (lf 18979) (lf 13766481711144) (lf 18979) (lf 18979)) (node (lf 16537115) (lf 27702369356) (lf 16537115) (lf 16537115)) (node (lf 56988313) (lf 13081949796364) (lf 56988313) (lf 56988313)) (node (lf 198925) (lf 14318368223280) (lf 198925) (lf 198925)))) (node (node (node (lf 10231303) (lf 218453) (lf 8598480533620792) (lf 10231303)) (node (lf 31587128971) (lf 14588961663000) (lf 31587128971) (lf 31587128971)) (node (lf 30789700229) (lf 28369254448) (lf 30789700229) (lf 30789700229)) (node (lf 30722597) (lf 8315214016566292) (lf 30722597) (lf 30722597))) (node (node (lf 9505146765057542) (lf 13423423281176) (lf 17623379136592) (lf 9505146765057542)) (node (lf 32128196263) (lf 13216719601704) (lf 32128196263) (lf 32128196263)) (node (lf 31863445189) (lf 8385168833792008) (lf 31863445189) (lf 31863445189)) (node (lf 31869474988) (lf 8597240898675748) (lf 31869474988) (lf 31869474988))) (node (node (lf 7656974857) (lf 26894725192) (lf 7656974857) (lf 7656974857)) (node (lf 33201943223) (lf 8950049110786102) (lf 33201943223) (lf 33201943223)) (node (lf 6128983214411523092) (lf 22024308748) (lf 6128983214411523092) (lf 6128983214411523092)) (node (lf 13237654558650424) (lf 12254897004586) (lf 13237654558650424) (lf 13237654558650424))) (node (node (lf 8033879178167428) (lf 24465436726) (lf 8033879178167428) (lf 8033879178167428)) (node (lf 8740691487) (lf 15421648453716) (lf 8740691487) (lf 8740691487)) (node (lf 113307) (lf 34414305292) (lf 113307) (lf 113307)) (node (lf 215327) (lf 16243326221360) (lf 215327) (lf 215327)))) (node (node (node (lf 9293627404848132) (lf 200035) (lf 8175856285416508) (lf 9293627404848132)) (node (lf 14641550861) (lf 7048852832017438) (lf 14641550861) (lf 14641550861)) (node (lf 54365831) (lf 14525359225912) (lf 54365831) (lf 54365831)) (node (lf 62771943) (lf 8597651068055572) (lf 62771943) (lf 62771943))) (node (node (lf 27829026447) (lf 51199006) (lf 27829026447) (lf 27829026447)) (node (lf 28211) (lf 7472853885685804) (lf 28211) (lf 28211)) (node (lf 6020685853350202382) (lf 15961199501320) (lf 6020685853350202382) (lf 6020685853350202382)) (node (lf 16455422287022) (lf 17617461999652) (lf 16455422287022) (lf 16455422287022))) (node (node (lf 79387) (lf 58769475) (lf 79387) (lf 79387)) (node (lf 14970393) (lf 7472856570040384) (lf 14970393) (lf 14970393)) (node (lf 60951) (lf 12254897001484) (lf 60951) (lf 60951)) (node (lf 34560929471) (lf 17616121390122) (lf 34560929471) (lf 34560929471))) (node (node (lf 8104935923207842) (lf 14183630412876) (lf 8104935923207842) (lf 8104935923207842)) (node (lf 25954180767) (lf 29973563404) (lf 25954180767) (lf 25954180767)) (node (lf 58043085) (lf 6907426000357390) (lf 58043085) (lf 58043085)) (node (lf 208167) (lf 16386402865200) (lf 208167) (lf 208167))))) (node (node (node (node (lf 83591) (lf 219451) (lf 8597929972496434) (lf 83591)) (node (lf 14103628297) (lf 7048439709847576) (lf 14103628297) (lf 14103628297)) (node (lf 17068593) (lf 28362956836) (lf 17068593) (lf 17068593)) (node (lf 54885) (lf 8316175283941390) (lf 54885) (lf 54885))) (node (node (lf 7047339141565572) (lf 201607) (lf 17624179203132) (lf 7047339141565572)) (node (lf 31724755620) (lf 13765133242398) (lf 31724755620) (lf 31724755620)) (node (lf 31327621829) (lf 16798746208360) (lf 31327621829) (lf 31327621829)) (node (lf 16042568028328) (lf 6696460157996068) (lf 16042568028328) (lf 16042568028328))) (node (node (lf 76309) (lf 12530341407790) (lf 76309) (lf 76309)) (node (lf 30702137) (lf 13217524908078) (lf 30702137) (lf 30702137)) (node (lf 13040392777) (lf 17617454659592) (lf 13040392777) (lf 13040392777)) (node (lf 65924851) (lf 8601364067310628) (lf 65924851) (lf 65924851))) (node (node (lf 15277104901262) (lf 11978433125406) (lf 15277104901262) (lf 15277104901262)) (node (lf 24878338713) (lf 7895344989902920) (lf 24878338713) (lf 24878338713)) (node (lf 23374361) (lf 12943168136204) (lf 23374361) (lf 23374361)) (node (lf 203659) (lf 17624979793962) (lf 203659) (lf 203659)))) (node (node (node (lf 18106885) (lf 214345) (lf 17624176581682) (lf 18106885)) (node (lf 15967659052196) (lf 7191376222523416) (lf 15967659052196) (lf 15967659052196)) (node (lf 104131) (lf 14525355555882) (lf 104131) (lf 104131)) (node (lf 124579) (lf 6274108103346196) (lf 124579) (lf 124579))) (node (node (lf 18427023725572) (lf 26222862400) (lf 8317831799152708) (lf 18427023725572)) (node (lf 14910510607) (lf 11842330056744) (lf 14910510607) (lf 14910510607)) (node (lf 53843595) (lf 7328125834763272) (lf 53843595) (lf 53843595)) (node (lf 65918635) (lf 13078728564772) (lf 65918635) (lf 65918635))) (node (node (lf 41759383) (lf 14044585826368) (lf 41759383) (lf 41759383)) (node (lf 8470687271) (lf 14591914453038) (lf 8470687271) (lf 8470687271)) (node (lf 15421268400272) (lf 15962004790284) (lf 15421268400272) (lf 15421268400272)) (node (lf 66973427) (lf 17616120341542) (lf 66973427) (lf 66973427))) (node (node (lf 84643) (lf 44113960) (lf 84643) (lf 84643)) (node (lf 96829) (lf 30118297676) (lf 96829) (lf 96829)) (node (lf 63069) (lf 16243057784844) (lf 63069) (lf 63069)) (node (lf 206093) (lf 16792278822960) (lf 206093) (lf 206093)))) (node (node (node (lf 43848327) (lf 214359) (lf 8388198933241912) (lf 43848327)) (node (lf 16103487915146) (lf 39907352) (lf 16103487915146) (lf 16103487915146)) (node (lf 8036082504795268) (lf 31730751536) (lf 8036082504795268) (lf 8036082504795268)) (node (lf 61196997) (lf 12664262647828) (lf 61196997) (lf 61196997))) (node (node (lf 21378702983) (lf 15419375140888) (lf 17624989755472) (lf 21378702983)) (node (lf 16380782793894) (lf 13766475419688) (lf 16380782793894) (lf 16380782793894)) (node (lf 8318658068976836) (lf 7329775102217224) (lf 8318658068976836) (lf 8318658068976836)) (node (lf 29138479) (lf 8175440747327524) (lf 29138479) (lf 29138479))) (node (node (lf 24870465173) (lf 14595960645708) (lf 24870465173) (lf 24870465173)) (node (lf 33201942195) (lf 27428165686) (lf 33201942195) (lf 33201942195)) (node (lf 32940337813) (lf 13491046991884) (lf 32940337813) (lf 32940337813)) (node (lf 66975467) (lf 13491852304426) (lf 66975467) (lf 66975467))) (node (node (lf 5298136284355380230) (lf 14044580845632) (lf 5298136284355380230) (lf 5298136284355380230)) (node (lf 16543263) (lf 17483234340948) (lf 16543263) (lf 16543263)) (node (lf 108187) (lf 16386939738124) (lf 108187) (lf 108187)) (node (lf 200993) (lf 14319978842160) (lf 200993) (lf 200993)))) (node (node (node (lf 22720877191) (lf 205711) (lf 7331843665856572) (lf 22720877191)) (node (lf 8200149517) (lf 8948808938970142) (lf 8200149517) (lf 8200149517)) (node (lf 14112034373) (lf 16795920558136) (lf 14112034373) (lf 14112034373)) (node (lf 64872167) (lf 8316450967156756) (lf 64872167) (lf 64872167))) (node (node (lf 7259959083474570) (lf 12529536101416) (lf 7259959083474570) (lf 7259959083474570)) (node (lf 32528492194) (lf 27693980716) (lf 32528492194) (lf 32528492194)) (node (lf 32132931271) (lf 6626912288924680) (lf 32132931271) (lf 32132931271)) (node (lf 29153897) (lf 8598065532402724) (lf 29153897) (lf 29153897))) (node (node (lf 79499) (lf 83576) (lf 79499) (lf 79499)) (node (lf 16257413687) (lf 8950600208781376) (lf 16257413687) (lf 16257413687)) (node (lf 111303) (lf 14316489167884) (lf 111303) (lf 111303)) (node (lf 9024756340341950) (lf 17616926699562) (lf 9024756340341950) (lf 9024756340341950))) (node (node (lf 86569) (lf 27686662222) (lf 86569) (lf 86569)) (node (lf 34275684015) (lf 28366627852) (lf 34275684015) (lf 34275684015)) (node (lf 48719) (lf 8596275873204238) (lf 48719) (lf 48719)) (node (lf 207147) (lf 16799258171440) (lf 207147) (lf 207147))))) (node (node (node (node (lf 99979) (lf 215361) (lf 8316592432643122) (lf 99979)) (node (lf 14107824649) (lf 23393754136) (lf 14107824649) (lf 14107824649)) (node (lf 34544647865) (lf 14525353983012) (lf 34544647865) (lf 34544647865)) (node (lf 120549) (lf 8316450161850382) (lf 120549) (lf 120549))) (node (node (lf 7048439728771716) (lf 213375) (lf 8177093504442430) (lf 7048439728771716)) (node (lf 6589011471) (lf 14040011151390) (lf 6589011471) (lf 6589011471)) (node (lf 31329723081) (lf 34423809652) (lf 31329723081) (lf 31329723081)) (node (lf 120427) (lf 8385310030842916) (lf 120427) (lf 120427))) (node (node (lf 40184467) (lf 23396675630) (lf 40184467) (lf 40184467)) (node (lf 16009749) (lf 7895066622332974) (lf 16009749) (lf 16009749)) (node (lf 28105874121) (lf 17618528405512) (lf 28105874121) (lf 28105874121)) (node (lf 125557) (lf 6274522836128806) (lf 125557) (lf 125557))) (node (node (lf 7824008685366414) (lf 14040017442846) (lf 7824008685366414) (lf 7824008685366414)) (node (lf 25818393752) (lf 27701320776) (lf 25818393752) (lf 25818393752)) (node (lf 31765065) (lf 34406425612) (lf 31765065) (lf 31765065)) (node (lf 220075) (lf 13492926047280) (lf 220075) (lf 220075)))) (node (node (node (lf 43330181) (lf 213327) (lf 8597930777802808) (lf 43330181)) (node (lf 15967659051144) (lf 13764327936024) (lf 15967659051144) (lf 15967659051144)) (node (lf 5840188786643076100) (lf 16246161070122) (lf 5840188786643076100) (lf 5840188786643076100)) (node (lf 28627557) (lf 8314801699702804) (lf 28627557) (lf 28627557))) (node (node (lf 18427031853572) (lf 30115962976) (lf 8389849811308612) (lf 18427031853572)) (node (lf 14914706959) (lf 23397948456) (lf 14914706959) (lf 14914706959)) (node (lf 105037) (lf 8595175556261896) (lf 105037) (lf 105037)) (node (lf 12814616116631596) (lf 16239836553252) (lf 12814616116631596) (lf 12814616116631596))) (node (node (lf 48049811) (lf 25812594752) (lf 48049811) (lf 48049811)) (node (lf 5588619561984091158) (lf 30110433326) (lf 5588619561984091158) (lf 5588619561984091158)) (node (lf 109267) (lf 19876816908) (lf 109267) (lf 109267)) (node (lf 64868023) (lf 17616925650982) (lf 64868023) (lf 64868023))) (node (node (lf 84517) (lf 45162540) (lf 84517) (lf 84517)) (node (lf 50428588) (lf 28508203086) (lf 50428588) (lf 50428588)) (node (lf 63051) (lf 15968447265804) (lf 63051) (lf 63051)) (node (lf 206095) (lf 14318905096240) (lf 206095) (lf 206095)))) (node (node (node (lf 52240007) (lf 218459) (lf 8600954434801720) (lf 52240007)) (node (lf 8200149547) (lf 6766965536346142) (lf 8200149547) (lf 8200149547)) (node (lf 20746823) (lf 14524552343602) (lf 20746823) (lf 20746823)) (node (lf 62245541) (lf 34398560276) (lf 62245541) (lf 62245541))) (node (node (lf 27824824975) (lf 13423424854046) (lf 17624190737512) (lf 27824824975)) (node (lf 8737021485) (lf 28498241576) (lf 8737021485) (lf 8737021485)) (node (lf 16247378252996) (lf 7330049980126216) (lf 16247378252996) (lf 16247378252996)) (node (lf 34288293551) (lf 17616925126692) (lf 34288293551) (lf 34288293551))) (node (node (lf 29173822101) (lf 54085198) (lf 29173822101) (lf 29173822101)) (node (lf 8668436978558118) (lf 28501911606) (lf 8668436978558118) (lf 8668436978558118)) (node (lf 8600134121530516) (lf 16377276024844) (lf 8600134121530516) (lf 8600134121530516)) (node (lf 13449173917023294) (lf 16790399770666) (lf 13449173917023294) (lf 13449173917023294))) (node (node (lf 24607806119) (lf 50405440) (lf 24607806119) (lf 24607806119)) (node (lf 33324575) (lf 66649208) (lf 33324575) (lf 33324575)) (node (lf 8811378329097370) (lf 34423760908) (lf 8811378329097370) (lf 8811378329097370)) (node (lf 199973) (lf 16793889441840) (lf 199973) (lf 199973)))) (node (node (node (lf 27022135943) (lf 216433) (lf 8177093236006972) (lf 27022135943)) (node (lf 14645746213) (lf 24469072926) (lf 14645746213) (lf 14645746213)) (node (lf 10890807817) (lf 16246165788732) (lf 10890807817) (lf 10890807817)) (node (lf 60657319) (lf 17617726241812) (lf 60657319) (lf 60657319))) (node (node (lf 38083720) (lf 14044989790248) (lf 38083720) (lf 38083720)) (node (lf 16020019) (lf 17477865631788) (lf 16020019) (lf 16020019)) (node (lf 8389164252632262) (lf 17616112477192) (lf 8389164252632262) (lf 8389164252632262)) (node (lf 29151793) (lf 8387371615160356) (lf 29151793) (lf 29151793))) (node (node (lf 58030741) (lf 66684542) (lf 58030741) (lf 58030741)) (node (lf 17068585) (lf 7895481355115584) (lf 17068585) (lf 17068585)) (node (lf 126675) (lf 23903887372) (lf 126675) (lf 126675)) (node (lf 34560918209) (lf 8316591358901290) (lf 34560918209) (lf 34560918209))) (node (node (lf 14103629349) (lf 30102581344) (lf 14103629349) (lf 14103629349)) (node (lf 17480567057582) (lf 67216908) (lf 17480567057582) (lf 17480567057582)) (node (lf 114383) (lf 17614503431182) (lf 114383) (lf 114383)) (node (lf 203057) (lf 34423760944) (lf 203057) (lf 203057)))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x67d807e65d995a021801667684ae3579a4613d8fd5178c45e6908f260db9a4e17899f643a9a223f9864666f90ee65d45e31179a42320844266b8cd63c983ee4dd836e17885de188997601f83a632f8cca6919a3a21790ee66fa25635183b230d8fd244b90dd43be1d601f836e12ba30e57250eb3c9a27e3c987261df4f27676836e43a99be69499f63c99a061179a423f990ee6884fe71d49a321a185ee17a8e2a0879a4e19199753c9da5267d836e3c99a46145a3153c9da5267d90ea66f84b64dd836e351a2ee688995a052a2ea693863a65d821e17aa3021248fe63c98fd28be62eb69499f60e4a2d5694d0ea66f84b64dd85de1d59a22145995a691814a351a2ea681860a693937612d90ea17799be1d59a22656814a1459a461d69a320e499da8bf99be35183ee66ba2561248fe63c98fd239283b20eb8c523178cda0279a4a694996d8bad9be0fb844211799ae8959a4233583b28b4849143ad9da143850a6919a228bb99f68c4a2e93cdcf3643a62ef676a2ee087997618aa2e98bbd9da0dba29e8bb62df44a8fcd4ddc36e0d883660da99ae66f99f64dd8442681a2de142a317688862a18b9976693a2e7087a29d8b7c36a67d83668b799bd876d97601f821e87683a54ddc36666f836e4dd8cbe14383994ddd21a350a31669349b769189b66764d7f0db808633283a1323cc8e2648d7d350da46676836e0e689b732ca2e50e5d21a6939a460db8d3e3508d4669299be8c5921e0e59a3a00584aa65689b616589924dd63170db850a688861619199f665d807e08783a2876cc4217d521b3319a466768e0a8769a423378d293f5da3a6569a4626d89924864f2f3cb8fd5572c36e0e98cca68e8cbe69199da65689b626495c98c3c4b6676836e00583a66568cbe13d9a458a0c36e181860a65da30e69350ef145a2813edd0ee3ed63130db85fe181860a6889976693850a8c3c07e33183a527ec86a02f89fa33c88e1694c5a63768ee2694630b362a3073558d5a2ef630366f99da895853a1aa9a318bec21e0db85f638d8c6a17a807e0fb99da8bea2ff112a2e58bec6625f297ce66b83ae023809e011996e8bdc15a054a2f30bf8bbd8bbda4e18ba2eb681845e8b9ce0a69062e33f3912a3fd62df0dba2de30f8c4217d803612b62df0db83a6005801a17d8c5e12b62db693a2d738a8e498a1c36e8a162d33f4a2cf44b8fe58b2c36e00583a58b1c36e0e962c38ac8f5d89fc36e89f62bf219808633288ad3c4cee23c462bb219808633288b18adc36e32c83998acd12a3f849c32bd86c926dc9c22e589b58abe22a0c450e735f817a4398f6f4308f6d8aacb4e8a9cbe22af4f1f3c78fe18a2cf66416d10a4164f1f3c7a2898a8c2260c0629f38a85f58a6c14a13781798a5c36e0e5521f0db8086332839d3f0d10a3f0521b48786061869a0666583a60e699da11784424869a418a3cd7205884ad8a1ccc638a85f600683a5572d21e8a183a5486d5ca66b840a3358532486921e006804a65693768a399be1658dfe69262933578d998a3c14a8a28f1e3f383b219885de17a99f58a2cf5e05e55cb66b921e572a256152854e65b9a4a0558d6a12a628732fa2833829a4589fc5ea17b801a31083a54ddc2024dd4d9f2f48b4a3064d973658c3e367627b0d9809e15883b53e6d13a3e662773378d2507cccae34941ef07b802607c5ceb38a8e51509d42628c9ce9509dcea28793c91c6c71a1bb871e50962730dea26f0ba85f589ae26a8705ceb4f78a264f15c7b73a9c7a1919dcd73ac6421929ce9578c09633583b555bd56e34595e189ae1ca37ba1cd899c37a88a80460878305898caea2b9952f0bb81622ef54c32ba8ae605490730568bbd40fc15635784b13cfd116446903d34ecd3a5308d1254b4f3b44791223ce8f3e41c8f922448ada0a9625f447a25b4409071895d9ae676853666f62532fe8b562988c19532c1ae8914d3b3458d0e5324d3734e8c3a34d624f2fe8a7e2d28b19666c40a0fc9999892cbfa290896a28062470b9832d890cbfe884623f16298a735a8ddd628d8a66288b1988ee23a3848e0e82e623b7d88e067d962373588dd5880e2020cf895f0bd8045254c95e2bb895188cc8662ac8cc222d4d670db8cca0e94d633598d622ef622f2d782d188ac2ea0bb8045889cb5e0b56223432a21f44c909511dc36e0dc8475886cc022c68ece2ef508b3cf9089885cbfe233896a28f8a01884c8ce2824c172fe8a562f58c15883ce3617d620b66999ce10499dd379cd6a12c4de33798c4e37842db39e88050b1c2da2bd82c5881c15e12b620309e82f20cf61ff32a8d2587ec6d61e1a1f7177867d87cc12625561ef2d186fa3a461eb0b282ce0468739877d3ba4ff834a4d24b672d9951a5c583465194b67877955a0d094a52b2ca7a2b28b662a761e70b98331878e1e21c086de5a561e351986d651361df0d3834a50761db6929a4637d99d9875cc6630fa1d301f83a56abc35e0e259576ab806201599556abdaae0139991) (ReplayFast.packedGroup 6 0x17dc37a17d45f30de85f117bc37a17b433b30183390cbcc060cb433330183313bbcc023bb4ef73008ef590bcb5690b4e3b39b8e398a3c3768a34c172d58c15929c0468d3826a0b264a32f68c1f2fe8b56307649f01e89b1926c2e60a187ea0cfcc060cf61e7301a1e5925cb9a0c264932f98305923c8ce2938959922c02a09564878d680450cdcc060cd64838f38e9191ecc0291e647f3148d2991ec2861fca1e58cfce768cf64772f882520c164732c582cd8d6cc068d6646321c894d90bcbfa918506f90b906d91bccb234b646b4258909919c1a206b8045918cbd62958c19917cbfa3c18c1d916cbd629089ad915d1123a24f3f3cf8831914ca3a386644f446906d912c26e04782c9911ce9a443913744e8bf244d8ebd8e9cea68e946f71bda4433998e998c7cc061fca31d884cc06077a2112a6ca7a2a6643f2fe8c1d90ecade3a6643721da18190cc8be244642f44690f990ac8762424f3300390c23cc443f10f99a1909c2c6908c2ca09d87393e3e25a3e3641b906911d427d0da427641f2fe8b5a307507b44e907943dcbf239890f58d5c3768d550f736a8e1a3b1a35243d4ab729f8ab58caca7e8ca641b38690ff44090fd905de5610fa209904e3fa3a4640f3438911902cb122c386c11afc96a2ef46bb1ae8b161af640709282762d482cd900c18207f63ff047a2258fee21e44463f788a83058fcc10203a80458fbc70620c63eb1c1a3e73908e918f8cc060b9832e53281a207ea34e0b262ab29fa2a98f7c76a8f6d01a40ad13240a501f446901e87d501744e90158f5cbda0b98c0609b8b5a8798c1e20e830d36fcdbe8f263d33a49a3368c90158f3e35244350a744e90a62b863cb39b8e7631d63c7300a3861f98b163bb62a729fa2a5412d04e41263c34519087440908587dce661b8a1f58efcb3e3438e998d8c2e68d863bb2cc8a3a30363b733a8d2d8ecc07203aa3af88a830d8eac1c601163a72fc8e6a1ec8ebd8cccc061f5a3628cc82f201162ef29fa2ed3ead04e3ea63a32f58a5e306639f07e82d58e6c642768639719fa393446901d8e3d03620c638b30087e63bb8bba0cc638730087e687963833ab8eaa31d4e3b2a18eaa38e4abf29f8abd2adc88a2ad637f2f98a4625a89b18decca6363637729f8ab5435d0da435413f2358b1904ec13a004813d8dcccde8dbcca634b636b36f8dca31d63671b7867d8d8cc061f582860cc635f0b9830d532c282532635b0bd81a20cb635735784a98d4d13a44d634f091823e011634b17786558d1c916425d09644c90698d0c26e0b3633f3378ee93e9d0da3e9633b43590da448633709d8e7a1b04d9f2fe8d9d8ccc2f60cc438b01b83898cbcb4e2f88ab98cacbde2228ab98c9c0de3f3cfce44a8f4533fccfe33e8b198c8cd6a376631f39e8eed691c37233f9a458bac3721ce86a62c68cfe8ba626f3178c6689b631b4488f934368f91694ccc269463173298d298c4ccb6363630f3148e498c0cc5e392597733a9975693c15e2ef4fe30de8fe1681cc5e363597702e83e9178c5e26818396665863218d9976693a2e70dea2e515bcd4a15b814e12462ff02d8b198bec21e17ac37a17a4563053856212462ef2f48abd8bac0c60f862db095a2832f8830d895c37a38a85f1874cca63625a4b8b78fb9690cb960c359af32d8e4965bccaa392595b23580455f3c14a05e57cb2178a9222045e3676839666585e20fc99ae0fb868a0de84226908cea0f980c2031802a5f297ce17c8c4238c8b1a1d08b5e34c4f2732984523c945fb0de8c4e31783ea00a85f9178c5e21a2a2d93f8c02600d83ea31485f9178d9da0de99ae3f88532152a256153996e1789a493f8d9da0e599960d78fe244a8fba8baa1d20e280626564fe366b99da3f8a2d966fc14605a4fe33f88fce0de8396665835e198a2820eb8c32336800a0279a4a65ba2ea12499be35a859605584b18bac39666584e665662db0de85ea0e5999608799760de85ee38a864a69362830e599960d786621a299ae0fc83b188cccaa8b561db2d38b19874c3966658c7a327a2d9694cab23965a4703183e568ec08288c4f6344b8f6168cd13a4434feb3fa8f2e89e55cb3178dd93c6cf1a003537716180ba12a8c4e0fa521b3f3912a3fd85d93c8cf2200350ef32f8d8d43ac80e1cf50df35b8bbd326c85e3268a922214f970dba1d126ac9aa2678bbd3d0cf423e543a30db8cb20e84fe732f8fd70db83a13c9ccea34a48b721988b53c7c0c62c64d4302e83e126dcf6244b8ff9178c15637943a7331839b0db83990e5c36e0e985e226d83a20068396693921a8a7850e14599f666f875668843970e9836e26d83a201f9976656804a00685e212d8d7e68e9376188864667d9a2217a850a145a30266f9a460e5814a2648f1e12449b732f89b5178c3a60db839a32f8d410e9c36e3c983a6681a28267da286693863a87643a73c9836e1788cc60e9801a01fa29e65d99f61849a223f599be1d69a3220d877d3f5c36e33183a6006a29e)) (q (ReplayFast.packedGroup 6 0x81c63972f9830d634c6d2634604b210a43d634e39652b509f29e8b2a42796d652d8e66098a1ee177a5224439122634a04a2f18bce4298f925ee977a947a42e23c9755427cb2a398a5223a48bc62f3910e44491228d4a21e3e48ebe2a8a35229ea64a8e987822fc96c65ab87be90b94fe5aa8332096a61e0a9500f427900d997c7b287d665b39096bd995ce4252864972eea495994e43e20d8af60cc664f8f3a3a55ebd7ae527664b51494ae52d8e662ca8e4298f63975b3a3965ef57af5ae97ae8e5e3a61ec82621778e6a8e5664752896be5ec97aa0988e668e987b2177a3978e591418b3e2ce3fe66432ee8b9a0c1663f920a3a598ec84220d9cfd98dc1261cb827688966332258252891513744d90c598bccea0fa662b005812d989cb262656623055804542cc15642c661f23c90a543bcd5e43b661b94189d9985c6061da661321b8bbd23bc8ee3a5660f1f88dd23bd660b2c5833d981c3d201165031eea501980ce623a465ff0ef846d97ecd1e3488c7597dcd5231d65f30ef847997bc5a237765eb8a2887d1c8c7223448e9d979d05a21f65e31079f713f2d05e3f265df7f08a9272f4dc72d6a5d136ecdc636e8c75976ccba22b41cb0bd81ca0cb65d72388b19974cbda90f65cf2a5a5ab8fe8e89244d0aa9138ae23a6891209686d296a65cb3e09121971c0be23865c332aa30e87f65bf967a22996ec96e26f65b73898e4996cc27204c65af1b88e9196ac0ce0b565a723389fd968c2760b5659f03da59b09c82c9965cd121c38e9d964c596629658f04782c5962caf22c582c9961c8be44b64c32f18b2228b8876930658306d804595fcbe68df896a95ec8b232e89b995dc33e95cc1c6074804595bcbe6937656b04682c5959c26e8d694ca8d3656304682d5957c96a283655b33288b5955c26e88f65532e48309953cb160b5654b42190d1951c73a0b5654309ca4a594fc8ce29b653b3688ef98f8c26e8f8653702b846d94cc87238fa37594bcb0e283652b1fc8331949d0864518ec58d1c8762f3a3462a665239048a9d947c2621b782a58f0c9ce8f08eb9946cbda0c365172c58331944cbb226f650f39e87f23be650b029812d93fce6293f65074218fa104fc0b604f4b3b2ce8232888650336a8ec193fcda63ae64fb3988eb93caca7a256895222e88723caa21e2a564f701c812d425d0962a551034408bbd3c6cf1a3ee64639188a95910c6fa91064f32338a0193bc96e26c64eb01e88a9939cbda89450bf0a290bd41dcbe68fd499721d8a9a265907642664e3405a1f5930e4c22a6646b2f3887691a8a992e2cb8a45264df0b98305422d08a44164db2f6a3f5935c27a01164d32bda23d933ccc222b64cb8fe8a95396c96a27f4e4f3968c4239364c72f68c19888cbc6390a221930e21e4328be9888cbea8888a9d92fc2e692ecbe20c164b709e82298ccccf60fa62033588ddd3cce21e2a64c373cc8c35666cea63af55e339e8eed4ddccae22b513b0ef86c944cd1323a24d670218d6544ccad6242512f25989cd44ac08222b511b0ef86b9445c99a2ef510b36989cd440c96e011400f0038f6543ccfc63db817d438c07201e8ab9436c28a430c0b22c650bf09f804542ec2868cc4f3b2d08f3942dcc06880438b328838942cc3764dd45630d88561413c4066664c0f10595e10ebc3620eb43b70d883b50ecc3620ec44930d9849121fc85e21f48832178881221c85e2214aa329e8aa1274cbee2744a9f29e8a9d2a5ca7a2a54beb2fa8c0d3afcbf23af43232fd83213b0cbf23b04ebb2fc8eb93b2cbf23b249df2fb89dd276cbee27649cf2fb89cd275cbee275501341390112e2d0da2e24f834368f81003d10a0034f4f4428f4d3c8d12e3c8505744b90553efd12e3ef507744090752b8d11a2b850ab4469115418d132418421344c8211402d132402503344e90a9409d13a40948cb40c88c942bd03243c505f40c905d3dfd0c23df4f574308f553c6d12a3c64f7744a8f7530dd0e230d4b8b42f8b8942ad0b62e2506342e8b892b8d0ae2b84f8342c8ae13cad0aa2b848cb41888c9084cf82084400f3ca800d92cccd60eec3620ee63bb2faa3b992bc4a631784a292ac03617d4ab72d38bde2ad644b0b9a3a309b83313b1cbf23b161ef399a1ed8cfcc028cf632f2fea3a18a7cb5e912624729fa32d326c06a32659770dc997515bc36615b4d430dc8d41532cc06532623f301a24540fc37640f620f0dea29d881ccf688f59f70dea20d379c37637948a721988a522cc86622c59970dda20508aca8a08a439f0db839d0f9c3720f943eb0dc83e9128c3761284c232fe8c21306cbfa30643e30dc83e10f7c3720f743db0dc83d92b1ca7e2b14abb29f8ab92b0ca7e2b0497b21b897922ac86622a48af21988ad280cbfe2804c272fe8c25238c86a23844b30dd84b1129c37612944af0dd84ad12ac37612a4a072ff8a0527fcbfe27f4a0b2ff8a09283cbfe2834efb3008ef93bacc023ba4ef33008ef10e5c39666545e317899f5) (ReplayFast.packedGroup 6 0x17a82223148c5e00a80360bc83321f79cba0fa84b27229ca214d967d92dc2f292d66f71cc865652a66f33939fa59b6c7ae9b666ef0b983019b6c2663e282e24088fa60c8665f0b98309994cf8a5b1663f139850272d663b1779451986c9f629b49d725989d5972cbb23bc651f3698ec5935c282935510b28c896622f9109945c1ba0cd49972f589958f7c5de1eba3de3e2638b2948c2151dcb2a2cf9475309cefe3096043399a63d5e0d78236b9675607c7de06e8339309cc2690f8af22bda3894b7e5ca3a6500714b903e1464f832d58a622564c272e78b9a1f9a5161f98eed2b2cb562988c25265ca5e308467f0778335195c7261cc818619f8aca4b78b2a39989962f686d239085de3e082320988e4e6079cd219588ee17a90060ba90160c2a1f621087ae30795313e0ce422ca8e661b4a0423e08bce9478876904e4122a5634b5088f8b0998f893e0cbda3088b2a29e89968d28e6650894922fd82661eb8a4287d949640888be3e0651f2f6a0428d2cc1e52060433bfa6494b7c67e06187264fe8bda26583162f68bfa21088361de8c2290f8a5e2948ae64b785ee17a8c5e38d80367d1c2ea25e8bbd4b7cd96177955657c97661eb8d7a80f52d70ba85e9427cd0e7d14f1b9b6a65d2b2d7aa1cc81862b2867d2cbe61a0c84acb2658bda52b823255987ae98e8315195dcd219585ea1db82ea0c2467f1c996ce1c98186265867e5af4aa32f68305265cbda0b9830a210a65119fce422ca8bda1cc87261b494fe2fd945208c825e4e8a2525aa88ee3438ad69a08efe3088a12297a46a5ab418719f8b2e1c9818653f87261cc8186084c2125b1465b1de852d084c34651441871cc899623d8b2e4278e4e1c9a2fa08b86d22b281865e8834652841871cc86d20fb809b29e82662fd8e669bb92d652a92de39085de0b887ae87da04240690221f8900a88782123e48fa63e0967e8d2865a2a8a51e0c881860e2805a0268f199bbcbc60998e422a790924058f8b1eba1f52b2c8f65558e663e2955d19fd09e3bf87322f6a43e2c78c1e2cb89961c9822e1b4867e4d393264e893fa399825e2fd8e4223b93d519fd09e3bf87322f6a43e2c78c222848c1e2cb899639387268be822e1b48a5e294a6ee9bc867e55095325558aca55266f399585de81c66ef5af96aa5ab96b22b2cd0e2b2467f399825e08b82e217787ae19f90223e48fa60a983229bac0ce90066e707d8a5207863c78f18b9a8d7666f12884ae165900f3ab8ef92cbc73242787e60b983368e18b1609e825601f8b2e0208072008801e2bd89963938e961c9a2fa08b86d299ba3c62e68eae8d7a43e12b876e23d900e9b995f22f195f5403e6e657495f21778e422a7900e19566e73bda6e67b38e426ef9ffe1399e357b3d6be59c85de7b366e72ec8b9a07781ba37285a28e084723488ca629c89be509a69386ba05a1879e1199be38609e825601f8b160b987e60cd8e9608b86d22108efe8d788f62e68bc23bea66e9b8a67716584a199bd5d299d95f1634cfc23d94b2f1de851a14b830e40f8b9a1658ef9265d09e1cc87268be97aa5b394ae1778b2e265a66e5ed8346559a38609e825601f98d17b3c7aa1219ecd634c2e61f98336060a3862c598d20c38b9a2f98efa5dd940a3688a3606f8bea5e490c6259907a27558d3210877a7d49b3e76884e657e49971cc94ae5ea8b2e1c996ce177909e8be822e2f68efe3088c1e28497525028a5e29497765e48bce25988be7d48996382a469427c7321c998d239387268be873208b86d2991909e9a0ce6639896d5427e64a3908b2a9488e922db910e44490168d4a21e2a8887242782e69a096d655a85de09887ae19f66833afa3a61ef94fd99acaf690f501f9a08e669a0901e991a66a557668399196c699acbc69a0501f09987ae9a48b6e40791423afa6699b8e6e29baa6e67a984fa6b666eb12e84e61389ae59b9c4ca1339b059b8e6e275a9a9e1359d459b8e6e26a684ee75466e313084be6aa428f085828d922c01292266df01fa6d7331a2c53a5c01600d825523dcb369b548ef29e88ee42490a288790a63d091120a988f63a54f8b390a6ad2b2c8be91a48f302088b523bca7a2b28aa223c82a63e28f42429912623b48f323c8902429910e3a566db8e491428e966d72ca8b4652666d32f38a9d249c93e2498b19338cce63388b199b3cdd616c634b1dda3499b2ca328d166c73318e519b0cbce9afe3fa2a766bb1779399987ca3e26c639b987a6ba8e6a0319aec6161879ddd987de36987a1319adce6a44dd1362fa66b33018c0220266af2f1a5219aac26287d66a75af95561f297b19a8c21e095669f2caa69b3908bce948669721d8a995e7c87684e5553527979e0d195519a4e6829a3d7a29a2d4a29a1c34655564839208ebd9a0cb2a9a0a677399a6759a0cb2a5b58e42398a52199fce9299ee33a2fa54573988e665156677390a52199cce6239996c999bd7aa2f197b599ad7b22f197b9999d7b652ba6630d19565987c60e))) (q (q (ReplayFast.packedGroup 6 0x21d9505a1bc78e4d4686b1eb9521a19cceaa18c0ae0f9685f3518491a16e8461ee8c0230187b654868570d294e9a14cda6599684f33d83dda12c0ba0f668471e28c02301878e1e494eda10c07204c683f02b83e1a0ec0ae0f6683733a83e1a0cc092035682f6348169a0acc023018801a09cf6e05a68233008c0653687be58d6813025a81119bccf60f843b319b83b1a07cd4a124681b027857aa0468170a880d5a04ccda0ed680f352a15da02cd8231d680733583b5a00c15637967ff02981e54c1d32a4d983464c162cf053853e857e2ce1765f2b33d8d417c0c0ba07d45571559fa67af856a7fd5de776ea0be1089f6d19edde618da14d155c55685785427c0455714e85567ca467719e8ade19d67fb108842e67367f70aa828d9fcc15616184a99fbc06621fa28a05b67eb0159aad97bcd5233d89f697b67e70189aad9f8c9328af62cf8b384919f7d05e3d667db052853612467d71f7a5159f4cb5a8cb67cf36c8ec19f2c8be28889d19f1cb5a0b346b72c58eea3bb8cf616786b60fa67c3314a1fd0cac32a21567bf18c860675867af9eb976e28d8a325d267bb9ee86321819d999eeddb2186a0095caca365ca572f2878a265cb572b28a8a3a5ca67b73548d899ecc1fa29d67af28d8a3a5cd493b24e8cae01e88b19eacb322888be99e9c21a0548045940cea694067a30a187d60ce679f451914a42190d62738ace2fa6527369910a39aa5259e6cb52040824e0b26797092a4b99e4db0675a85027e1678f14b84a59e2c07a32b893a22b678782a9f5e382a0a55b0cd5e32f850e36454a7143a71d512d44a52986de5b0544b1b887125124ebb3988eb99e0c24a2ae67372398d25669d9a6108840a10e9985669e73610b83fe66967379cd99897b2dd8a13e9b2555bd572344956d6cbc07204d44cb9e084ca7b284fa6b744cb13284ce6cb67837529d921359aa1754e7827549ae61349aa9754c4de75467836db9dd21339ef59dfe77e13584fa755677f6bc84ca6ae677b2cd8a3699f52974b48d0e4a551f734180320088866484812a2558d0e47d677700b80328f2574334597419dcddca6d984e67df5d531409d519dbc09a1d0676b1309b299d9c58a9cf67637d49f7218286061809ffe72fa6de762675f7cc9f5a1d69ea1404d0a2404865d9d6dd5a78984c676167576b09e2613d9d859d4c61e747674f7629ac613d9e299d2e28e35aa7476658bbd9d0df067ea84c26e1667b99e8e999cfcd6a129673b04380f601167371059d219ccc5de53e672f9cba7327d284ba766673313184d2758672f7b59e9e13a9d499cac6da7635cc3730a72a767863a71b672b18d86327345cc38049cc21929d8d9c9e7266a884ba6bf672713384c275867236b79e9e1399d499c7ccbe0e6671b6349aad9c5cbd22d2a43d9c4ca364c5670f0b9a47653299f220d9a49666ce62666670b2f28be99c1cc4a31b8e499c0cc4631a8e499bfc7e667c66fb2f28a362fa66f70dc836e11c66ef01f8ac59a2c07e0218ab939dc3ea39d8cf63be66632f8a375992ca1208266472dd89cd919cb7e27363d338a99ad8eac5ee38d8e323bb634b73ea4be87982e60cd82520a0a3a98cace4a3308ab93aece928f38eb98a8c9760115ecf2d3a3290c5cbe20948315732cbe28d759f373e99f166ed9ba0a59c91722cca611c5a4b88aa28167ce466257dcfa0ce83360a0895d5aee3ca3bd555306981b201154570bb82ea4b2c10603b80450c0c3022e783154b1ca5a0824ef38e08dbf3bb8dbe3bc4f4331085ed2cec1be08146572f98309061caf62c48955026d2c64b28e420618232026873219588f62f18a9e8879112554872687b88f63908bc608c8a9e4288f421b4834688794560a980ce44494fe8798af62c48b3a3a78a12341890625696a9515c25a098a1e653f4e5f3229aae69283b5061c09a4b292c61cc865623d81861c986d239788425148bc63908e663a491224358bea44390168d282e60c28a362f99491397c7261cc92c619588f64b28e4e55481865ae8e5e515a6423bb56bb39087321c986d23a4910e405945298ea34a81c9cfa17a555320f92ca4b1873206187261b49552992872606186564b1873223d92ca20f95521f996ba51457af3178e515aed4221b48e66390966f8f48f89554ce4208c8e4e74752cb1cc809a1c992ca55487e69a255531b4a6454fdc2663c652cb02681861cc8726528834655593fa0b99cfa0cd81ba06883021de95f212885ea7b352c772287261cc81865ae949e4b192ca1b495520b985de4fd94ca5eb87e673e833617a81ba068966e01187aa0419cca0a599f1554dc8a1cc86565545cfb0bc827a0cc5c8b02681861cc872652b96ce08ca6620b985de9bb88360cc833609e85ea73287aa50281ba5a1409b19597b6195809a5e8501f3f2887d026c3ee1c9873206186569bd9c8a393823223d86d24079cfa55796c6026a2a217a5cfb390883673e96c61eb955d722c6561c996c69bd8232390865606187261778e4e73485ee) (ReplayFast.packedGroup 6 0x91c68a7235a8a5908cb5e047a42296369eb2eba22a2c68c5a23869e70bb897605969e36a29a7613a9a7da77c37a0dc86c5a76cafe2a185f61b1607781da0df209882e7e460777dc882a8205f77a75a075686df76686843a83769d7209881a20b9f7581de9d67d6882a81d69d720788167d5693b047a93aa3b55031e39501a74c95a2538cae22d69cf2d782ca0b381261ce69cb0ba837a17c8c6a88a69c7500a9c30d2934d8f9cb2a8f9669b2d7a78209289320b2646328d8a1e4fa509744f902a1da506329e8bce41840e74258909038cb2a390a69a3a4822e44482ca8878b12918400303880020394e8f3a38ad23a769bf28c8d0e8d169bb3988706a6dcb2a390a9b33a4910e8d4a961a6acbce2caa9a9906ce422ca85d6344a41a96569afa69a3df5d18d0e2cf8bf61c1977e5af88be1dc8e66099a3de2de92dda69c7062ca8bce390a9a6a6acd0e21da4cb9328e9da69c706a68ce422ca96aa59bce6659b699f1e39f99a66e782a61a79a933699709d811a1cb82d544ec7ee39e82761cb9139a64d1da4778045a63c27203e82c9904cb3e2f38876390a411a62c10203aa4d9a61c24a8a9666b0cd833a2e7a669a60cf1a5b157af30f97ad93cc1c2293a4f1a5fce623a98da68f0697b2d1a3be3439112447a21e8968a9a0a58915a5dcb562928c19a5ccb4608ca69994ec8be2598a7a2f38876242906641e90322738ea294e696f91d85ba0f483be04d81fda5acaee306625f2af8b8638f88723a7a25e24269670a187ea87968bf2948c1a2bb8af62808bb60cb68232f3a6954e9c7861e493a550bcd12343942d540c7861e495019fed3020d2931d9e1c1b203b81fd88ee23a9e163df0b8a3dd99bc15699b66cb2c9a6c91c8cb461c862232cda2218d1cb268d1646b2c9a4699fde7f6a0867db130a7d95cbca2a5cb644310aa7f9232cb46910486321888c98e2cbda8e2685b2f1a8bd1d9ccc21d967f714ca8591adc0c21ad652b02aa7f551dcb4651d64ef2f9a4ed0e2c28694a435f0d783892e1cb4a2e169633a987923af695f1ca82769f14ebf3988ebd8a8ca0a28188de8a861db29fa1d9248c0b224888e1a56c26e0b5a35a8fc68e32198c6a3118be2a3865170b9a515a55c2e69f569531de8525a53c20607f81222996943a50a94e18b864276c694f81ea12618d9dd1a4fc77a2166917a4f877aa458301a52c30e2f68f01a4fe93ea45a569a4fc8669e0a93a4bc8c4631a8e56a4da93da51d22a35e92b9a50e0ca7898626849693f4858c46008a2c61c39de5a4ecc563118d29a4dce424b369330468d2da4bcc623118d8ea41691708b88669e092cea4b8bc6a4592e1a4be92e21992f23908a9e88790caa4592e2a2f8a12a3692a2930a7aa4aea37e4b069179f48bda37192ba8948efea45692f2c88b2a2c992d2a46929da41cbe6a41692731a8c4639567832f8a781a44e912464645b219886e91669233439171a44d176a448efea48a925a4acb4a2f4a375a3ec86e318886a3158a52a3e8a01a49e91aa4792baa4592cda48c86621b8bd629789ada47c86631a8c462d28bd2a38691b219886a3158c462d58a62252894e0488d29a45d2fe4bc88663188c563118d264a88a3221d8d0e85a8a524b08dd6369a17da44c8663158c469c589962b28d264bc92ce4ae92a290dcd0e90d690f2f5a43da42c86631a8c462d4a8e3392a375a34ceb22ef51773118c62362886621b8be626c9176297919145dd1760d192e145dc8663188c463628be621b8d8e26c877aa3891768df8a5a46e877a0c080223158c4600c831a349a8d21f888460ad87321ca8fd60f9904e48568d30088c6200f8c4600c84b207d851a07f811a3f551770c0822e219a8d29e091764b868e33188c463628be6363877a0c38ba20c08c6a3158f02216a8e246e6907219886e26f6903049a8eda3fe1927f18df686568fb0708dda27f517b29689b145dc86621b917a4618b2a8888a1228d89b245d68f77309cde1809c81a3ccdda28368e30afa8e1a34d17e0d191519decbca9de504f669a8d24139d3a10799b1a3bc86621a8b5e25568eb061a225a39c37e75484fe9df68e32a0886a1ca82ae3a08b19a32cc022a0886a4aace7aa3252934aa8a1a28b92914aad2aa288928d9e0cb529e068df0b98bbda36c86621a811e2d7894da35db026d484c66b868d366999de75e83fa79568cf2f88ab9a32c2762c668c70d191b19cac5de9ca68c39ed8d8a3558ee9a2fcb222fa4b872f48ab91d9cab222c47631d98b861d86677055a675993cb46993a441517c34651768bb1eb93a5a2dc01200581f5a2cd2464928c75a2bd71a547834651a689b12884a6005a899a2ac34650a4c0f0d88c0da29c3c203268a32c28aea0b2689f0dd84ae3188045a26cc3e0e7689762684f663a68931a58cea0f7688f10884e655c688b62e98021309889a21ccb211880760e76867115a865a20cf563f1687f3138d91576c992576687b16a8cf637568772518131a1cc7d22116607125a605544d512)) (q (ReplayFast.packedGroup 6 0x294a4e6284a7163bf8b4a2f8897e8bb8b86aa48cc2abc9a3222b8d7a438aad577ac97e2d28d9ea388be20c69dea87b82529eba872920aa1eab2a92a4ddaa6a1c491b61c3aa3250d83caadd8479ab2c8461f4a30212c8525a9ae0ca7db8e0a82f687309082529c58efe2d2a8e23678be2ac78d96a4a8cbaad78d8a35fab659ebc97e1deab02920d326ae8937d87bc30225f8b4a9c58a7e2f88bfa8bba8e22e1aaf2330877a20e8e4a0c18c6e38a8e220bba40a2c690be9a290e298caa6a9f0a1ee683d43a50d8d7a1c39a0d87bead635e937d77ac97e9c58efe3678a122f8831a9398a5287b8252ad39deaa1c8de29cb87129208d7a68ca952a87ab2e8c084b19cbd4b6520aa2a5256483831a5c28325deb9c58efe3678a1225fa4e6294831a87b8252ad38bfa2f88a7e1de82fa20e9a3235ea4828b9ab56ac6a6dea9a8bbe07ea28e70ba72e1c4860252d87be77a64837fb9bb2a4a84e68afa75587bcd9e294a4e6284a7163bf8b4a2f8897e8bb8b86aa48cc2abca2be22b8012005801a0c590e2883883a07faa6a1aea6e634d85a268c8d7aab5a0c61c3943568cd602579aa2a57b4723ab4825208b897e920aba6aea92e24b694aa69287225b18f8a68ca1ed1c8c6d2300872639e828a570ab921c8974a9ebaac9aeac97e1de8842ac095f635e9ff26eda1ca139a6de9d36ba7920aad2ae9944b21688461f887da3b8967e512a2fa5b185de803e6da7cc855a8036ba725f877aac094aa57daba31c4ab9f35e9b52832a6de7d984e676c6b9b2d1825e0a96b9705884b1ae4c8d68766b8f8a38bbd715e14e0c79c55ae2cd5e12b6b8703b83ca11a6b830db8376146648352a87129206ad3ab49401ad0d6c61c995c1ac0c77a3656ad3ad0ab02ab48301adfd5f65b18d7a1dd85de80a6ad3aa4884220d94aa57d8d7a7459ff2856831e0a59c5aab49a59920d4aa5ee8b463988ea61efa481ab5d97aab56b43ac09402aa4897e52a95f61c48d7a1ddab4281ea09b20ea099ac0c97eac06acb034aac943dcd121ef90f5ac3cbbaac356771ed87be59d6b7b21688461f68f01addd3769f8893294d537724b9375ad7cd961deab5dadcc4b20f4c3d21b36b471f68d961deab45adbcca6acca315adac9ea2ef6b3f32eab3dad9cd5e1466b6332e8d5a3626b5f32eaa1e36288ae2118c6624b8932ac18045ad6dbb2a239e25ad5e302ac68bbe25e80260569b2e07f6b5314ba952a87836e12ca7860116b4f365ab1eaa7a929ad2e78612c6b4739e8d96ab6900ea8785f630f8c463128cbe0c390be1468bba1b384b21628ef9ad0e0ceac7a0d9acfc51aacecd5e3626b373298d26acccc4e3626b2f25faa9e6d589928276a9f1dea4e622ba2be32e852d1b0caf22bd86c1a9ac46aa9a847d1b1caf62bc86c6a77aa9dacace263ac6b2729489798c0cc3e8c06b2331784b1ac7eada66b6b1b3898eb230fa5b5a2ec7bea2e6b170298129ac4e3fa9656b0f3bf87da5786b0b744829a83255933998e625645a0f82e9db210b9a0d65ec29a0a8997970be08a0c79c2dac1c47a0f283c220260c77d9a0ba37fa0c5ac0ea923656affab6aab1abee04a0c06af79ee9cda71f86027336af3330aada3926aef39e8ef5abadf728358dfe8306ae72ba8bbdab8ce2aa9c6adf32d8cba2b16adb3108c5e3626ad773682966836ad325f81fa6eda1a62628e12861a78a86e679f210830182ae6423be609b25f9cda82282960c79a0e70b81fa6d4a23a82aa78a262a0993b1c9662868db29e78ec5ab3cd5e1296acb3468f39ab1ccbe8b1658306aa581ab0c1c20816abf3318fd5aaec7be1ed9681aadcbe2a97e2aaa976ab332d8e45aabc8de2836aab2f88bbdaa9c712a5c6aa32f8a32b8caa2a5aa7c3ca0116a9b05585b9aa5c1da011653794d847daa4c77a0c049c32bc89c194de53604b6a8f1ef9999981c5ba98185b58a7e5668a76a8b06fa23daa1c6fa399a971aa0c7e606f8335a9fe636908653f255a53e2546a7b32e88f196bce6696b6a7702b8131a9cccc63926a6f2818a0e2338a75403e7b64038d89a9ac3ce87f49173468915a99c24a0c06a6308b8301a97e2be2b1566f1b8966da96ce3ea95cb52a616a533908a9d97cc72697c6a4f092aa02a92d0e20b26a47175936d410c5ca1e28dae20c8e1a43f9041a90ce42a6a535f3438d124d76a3f36b89d5a8ec5d61749571a8dc5f61b36a3309082520116a2f2cf8bce21d8e429736a2b25988bea5f6a270dda4d9a88ce425c466cf3168376319a6cda87c2ee0c36a1ba869efe80f87568386a1ba869ef61d39ed5a86c75a1d4a029a85c4ae30fa2c5a84c86a2a08b197d1c0362a29f45a83cc4a3168d269bd64cb2caa4c9a1fe316329a87da82d556a81c34a5e86a039e08b52933a985950caf695069ff2378a65a7ec45e24b8089a7ddbbe1879b3da7ccaf22c58e7a87a675b9d6a9f213a84ba7c869f37fb84d27af5013404a6d1a7bdb222a49a7d7abdeae13d84c27c25eaf7ed84de7ab422b09a822991ccaf2) (ReplayFast.packedGroup 6 0x210aa6543dd852608861a6364b8b3928c6e8fd4963092a782a80aa6601e88420b14723092a7821cc82c6049807aa80429b1c890f60a68bda5288b2a2588efe308a43e3078a122bc948234382e22e294968e293253e9c09a2164b8b21d8bf622fa53a24287e2419943e41e8dae06289d9258c72243d829a258a4e64c949631c890f60a694b639894a25208d0ea8b429b2588bda0a68c1e2e2813a34daa9d2e2c09aa23429b2588efe0a686d25038e62a5c93f90a6cefe2588bda0a6a9763e988464fe8a7a2f387825038bf62e293f1826c93224b847e77ac0869564fa73bf897e1deab0220e87124df8d7a826a0890a6d3d628c93fa2f388760a6a97a398940d258e4e625f8fa634d9dea9b0aafa21688521b48782acfa43656c8d127f985c659187e22586b3f34d95beacf8d121f89fe61719671acfcb4656f97b2344a78d9b0c8aa020830177ae4e63e98d362d1877aabe9deaac1a6c256c5deb56f95f234485ce7f94fa7939897e026aafa216a93eac08fa6ac19dea5794fa777a95f1258d7563988a7a0978b462fd82e23a98ebe44f914245290622b88fa6258896622e83225cf81822948a01abee4e63bfaaf9acbcd5e12c429b0a682a2a6f6afbabe97465d58e62aa96afb343aafaac1c712a906afb2d197b2ab4c7129e36a9f4dbaa9e4f54b8b0b88ea62598b8a3af6a9f34680d2695688f1c48e4e836a87339093f943dd0f652a678f3988ea61efa44543dc72243d809a23d97a2570a6c339082329b0a59587bc07e3f55c7b237804568cc94634d5a0f0488479512c58e40f537701faac543dc7225e88e42ae947231c8944a38fa92a2d2a2a6683897ea1ca71643d9a3220f86d236780824dd8efea388bfa2f8a1eea879c7a52d8e621ef8ea63af914242aa3928ef8f8a520945224c8726acb8d7e413943571ec25e71e8d7e1c9a88d71ecbe2a87a2a60209376a388a7e1479c7a0dd872642faa329e38932acb904e4db61ef4df8d7aab4a09b1ef940d71ec25ea235a330208d9e284a7163bf8b4aa38897e9398a52aa7aafa22b9a3230f8c4a692802612ba6e143dce3e683897ea1ca92a2d2a2a671ea716acf8d9e02093763bfa8e22f8831a87baa1e82690f64c9609b02093760dba7e235fab06a8c50f70978be2a87a71638f8b4a8a9a92a0208d9e2848efea38851e0ddaa32a23a09a1f4936e43d85c64e461ef87b932571ecb4a8a9a92a0208d9e284a7163bf897e9398a52aa7aafa71e9a31acfda0e21150f7503936e43d9391a1cce3e2d2a2a6a4a80829c58efe367ab4e32eaada3658d8a22b8c4e246a872acf8fe61c98e82893825aa23d40e3c693a1a1cc31aa1c5a0f25f8d9e2d2a7163bf8be21dea04aac0883a38f8b4a8a982fa25fa92a02093762f88a7e6838c3a3328892a23943a52d94821ef8d7a343a145a23ca122fe8712ad08a5294da88dad0da3288d8d7a8315a0f25f80824dd8b4a2f88f9622ba482939847e683a88f1c4937e35e9f666d49db2a23a0b9a60cc3e3108eb1a50e08a7d684f66d162ab08785f5826e53603f847d71ecd7aa50544b500944a52a825e2d1872270ba09a5ee92e24b68316692802a009897e71ea2aaa60ab421d08fd63f987da39e828a30f8c42a5485f6adc6b431c9845a5b181fe060a6d9a60c97e365a2961c9a2faadf62ab4b892da0c59a4a00a80262f8897e8aa852e146ab46357ab4a1d062ab25f8d9657d8d7a1dd9dd27e1a23b1399b6d71ece3e2f88ac68aaaab622b974a32b8d0e71e609b1b48e623a987be3af914242a8e9a34495c21c9a98170bc97e1de884220dab0257d8d7a8569ff21eb85cead0544b50094aa25f872238f87122f8ab523c0a09aaad8252512877aac0883a57da2c635e8cca32c9c2e8dda23a8318b4e27d8a65826cf0252a897e1c4a09a512877aac095f635e9f6676c84e66d4609b25faa9236595f60c08d7a8266b5325f885aa4fab0257d9deb35e8712833472377a8721acbc3721a886a6ae4aa31abee6deabce2bea4a67af0f683de0308cfd789d376970a92977ae7163bf8b4aa388d9e2fe8be229f831a25f9dea812ab2eabe82529eb8726789aa1eabca92a35fab3e1478376a8c90be9e3a976224891a24cab921a98e7e39c80ca31d849a07b678f29a88ae04e88de30f8b1a9e386a607680c9abcc252ac7aabe14b5e2725f8d968a5937e35eaaf28499e267fb6af32f8aaf1abecbe22d2aafa77a6b2f9c58efe2d2a8e22f8897e9398316ab58242ad3ab2e14baa9ea4aa302ad4aabdacbcd9e294a4e6284897e68c8d7aacba92a8499fee8af9e271389e25acbe4e60c5aad62f8a6deabce3020c399969b86ad72d2a2ee9338b85ab4c77683861ef1c4937e35e877681e5deb9c58efe77aa1ee9ebe7ae514aacb4fd94b59ebe6822d187123a4a72f44390163e293a1920c93243888ad87be7163bf9dea9a0897e3678a120c6a4e6294a72e2d1a1ee08b8252ad387123a491223e4ab9a033a4821dea95221181fe1638809920ca12ae79a3187bcd9e)))) (q (q (q (ReplayFast.packedGroup 6 0x3a3497b35c8979956c9ce51a6533274a6ea90c652334388c9941c68e2c664572d2a2ed656c86a65648630ed88623f763af2f38d0e9a5a46a8878ad6444a3bd897cf623d261b742aa44e3a7a53224249cf0d089cd789ce7a1fb8ef9419c8be89749cf78987124a1928a2d18bda4efa4e686d96ea343ab0628c97122d28d9e294970225988be8978242094a4563a788ca38f969a8dd8872242906641e9a1a273a3ae274645722f896628c92864a2910e405907a3e29a1a27389d25a6a3af58c8da206087ee981630f2948d9d8a9eb1e8dda2a6020a5d9789d5d61df897e4ef877693996ea3658d7aac18d0e28c9712844a1020c59e2586dd7268468e62a5c9711846cf069c560bb39986ee3a460873298d25817c5ca7ea603b30380968c95d0b17285d655e592f64b80456dfcf163bb5b4f3438a323865a1b287818aa8f592f42f83ca03b81b623780c963eca1e0628322941aa3d638cde6ae582ee2ef44770788475608ccc696d559308289f607f4b8b89c83051c8cc3a8c3467b42fab9111dd4aa0a6c3425c641e30a68b8a3718476608883e21087321b481e22f68efe19e822e8be82b61c8a2524fe8b2a2f38e429a78a9eac495911c8ce4e34d96761c895be9489a1a80e86168534723a90a9a119ecdc69e784772f6847619e822e092a1b61c84b0f33f83e51c8cdc63bf867a09284760789b4e09187222f68b5a8beaa1e59d8bfa0aa8d3608f8b0d3a0cc3aacc4b0f65d8e4e2c3836e3f5804630e8c4202c8e822c698fa64b862e6385b4f3718efe11d867a09282461c88d36078a2fa2f68b5a0b58272a879b4e59d8e4e2c35b4f0db8fd6311a4a52c3e086817a11a1839e19258cf1a580472325f88aa34d8e4e1deab028a59b4d19ec4760788bda2d68c1a0b382c609a85ea19ea25224c8946044a7820c08e4e25f877aac08722a1c9cba7448e0a74247238a58b0d19ec302371847634d897e2588b5a0b382720b1877aac0867a04c807601e8e4e6d3467b25f8dc6ac0883a1de8962393847634d81e22d682ce09a85ea0b180ce3bf810222aa2962c39b7d11dc1e22f68b5a3718efe2fe867a1c8847604982aa65d80f6091846e8eb59773158c6a3a0aa1111dc722078867a091897e2f68b5a3718efe0c682d609c8476894a976a8781e6211880a645a91292959170dca6cd637cc6a318886ea3444772d682d609c82462f6847660fa3ae3128c5a349583f3118c5634944772d682d609c8b120918dc63bf8bda3068476a87a4a6211847a21ba9162028a6a166859e283472319e824608b897e1c88e4e0788dc63bf8bda2d68c1a2fe883aac082fa65d82aa049811a03d88aa29a846e84d80ce6df846282e8bbe60fa52239097fa647899264d583f64598de18d983d84dc86e25da34d82ecbaa82e60973388d256dfdb7e390a9bea9a86e25aa5b7f5d1a522343a14684d89926df597719e82fa25f8dc61de81e208b87222f68b5a3068efe2fe82d665da096826818634193fa2ca8e429b4a21e9a0a455948c31a9a960970918a6a11ba0968b1846a11f8cea349609709c8b02311a9828d389762ef59772d682d609c8b020be8dc61de82463bf8bda2fea4e6a4581fe11ba34e05681a62efa9828b1846a65d847d19ecb5a0b1a59e043812611b86792c3ce4e7308606188aa6919ee91293641e33718efe1caa406a57822e8258b5a2f68c1a19e88462fe82760b587d20c3a52239f8b0e0bb8bb6091823e078a1b7894a1b5078ce4e0c6897e9b08d3695681e229a8a0e3768c3e3548fd614b9b4d956c97ea45a3f2312836e0dd8c66362a9526d365230bb8bae09da9dea8490da8d361b74fe8b2a390a6d28879112965936d825cb5a3718bda3068efea57867a09182761ca82d60c6897e98da99603d8a6a211846e1f4a0960c360bb338a98234960970bba22a9b99c57315886a318886ea3c467b091823e08b872a9018e4e09d82d625f877a20eab0290d80ae19ea29671589322519b4f9489b4e1c3957256f8d7a390a1b56d3e0ba6d389928256523344957235e95be390ab5a7fb5c573938d36a1081fa59d9c56821ce425d18b3e56f870e9e397b159dcd0e34495b119ec2760b580ce393a6360ef8446115a086343a9be59d8679821d7462ca8e429b490928d49646940975519ec67a821643f0708a6511bcc4a31683720db8d2611b5c2f2caa5212e2cb8a5e88b2a70b829a390a43e08ba6d2424a21e405911296595c21ccab7a994653b09d86c990fdc2e0c041e302981e170bcb8a0a68e4e70ba43e1ca88365e896c639087ae859643f70b8b8a393829a25f97a2390a0da1c386e257096c698d974a21da18e22a824604382c570bdc2e50064371b286ba39c85f570bc83a2108b8a393877a0a6897e5e895f63909c2e5eeab0235ea0ca855870e1b887b657096c644e967d70bce422ca8ea61efa08e3af870e44f95c2887a56a08ba6d12e2c29aa99829a70ba7822d4a9863308be2a42824a0b182ce01e82722e263f798ca98e2e2cbe22e25823) (ReplayFast.packedGroup 6 0x922a4f5896cb5a917611b1c19062203a11a447a7d20d094b65288e62a6d511f203906211d83425248f0637150630d0834a11d831a418a9c64b692e25db94aa419a6ce5e88b2a44796c6399826682e942f443901687e511f0d290620c6a9c64b692e211d976e0d094aa419a6ce39387062038f16836872e1e3877257088a21758f3d419e7962d4824a9e082ee0ba889a011a3f296650631c1834211d90663938bda50b93e64fe932690b8b2a3908b5a4f58c1a2848a424fc8d0e3a390624478276896a43203382d61cbaa46850cd367f8542f11d83422f687064198e4e203a2529068a5e9f48996995948250b8d0e3a39126412a1421cf945282c879a289a08e5258ee239661430d0a7d21dca65250f87ee850641b0d08bda89487064198bf652497665cd8b5a29e8b2a3438c1a294975e22fa41a5ab8e66973641b1c1834241997663908bda89494922d68c1a294975e284a99656ea41a36ba67e59550673678b4a2f48a129cb93e64c9a42e290824a4f590664fc672f3678a122f48b4a8cba25229494925cd975e09290672cf8d0e41966972228b4e65680f2253614f04792c5850e32e2bd8a5e39e83be1b2878e8509fa6384a14e119820950bc74a50b8d3682f667f1fb913a34d878e85395a73448d0e56966531e785ca20c65cf09992dd396cbd6290a96a396658f2908c19938ca62367467b98c867aa8c64cb2cda67d418cb3e2fd93fa4e893f229e8e6609990618f7ce423a362ef248a24f936827289361b739e83d1426ca5eac94ea327b8b19224cd0e2cf90aa86d8ad68ef44770d28891078ca3242640e311d80e22d68ea2092897e9e08bda306a2ee330a4820b282760b186d238f8892078a3de5ba8d0e3a3910e4058f8a5a663df2d6824a25fa7822f68c1a8bb8cc2920886698c8b5a0b282729734ea32248ea207897118a9cd0e24248a31c3a651224c70693880e22f684762d681e225fa58e224a3de9e0aa02092a2ee8a9a2be004807a228830238f8722349877e90893d62cf8d0e9cb8e9d908c47207f852216183e98f7c8929388ea211d80e22d68bda306a422294a3dd224e58e11d80e22d68bda932a6329e0824a8bba90a224a59e973ce4a31ba4d9932c0e22f6a4c9963e4e211d80e22d68bda30681e225f873a963a5969088a52a6b65979e0aa02092807a0b1658f078a4e21ce84760388b5a2f68c1a894a4229e0824a24c82c5938c70625f80e22f684762d68276938aa4e3a8a58ea6593f9963c97e0388bda11d8b5a09da4e2a938ea2306a58e29493f9963e4e211d80e23718b5a2f68c1a34d81e23c1897e09daa4e3a88a125d195be5df8d0e175877241096721fba99d938c4760388b5a2f68c1a09da69a932e252908d3fa3a8cea211d80e237181e23c155b31b893953a8c1e22a380e211d8ea2a888b5a2f68c1a28493be298909a5ba4ea33908ea1418c8be4b74ea31c184760388b5a2f68c1a3a89062298a9a5418cb2a4e88e661e682663a4a4e24434ea339080e211d8bda2a38e4e2d68c1a284909a3a893d6a658d3656c85d63449fe13a8cb2a2d68c1a2848bf6894a636a5d936e4fca41a96589663688dae44493927898ea20b89061426cbce42663f71b896998d4c272ae4509b21d8d0e42661eb32e88a5426cb3e42640e30389401428c2761cb82d1404cb5e092a632a63a782219a3513e7d01697340e3038a69611d8f9e08b824a87aa6ce1c197a22ca8bce2a7a69e428a21e399904a4448e8e5b1a636570878e1dc8832108901187ac97e11d8f9e091824a22a8e4e9b381e25e8a8d25d24f9f11d81e225f8f9e2d7811e963a3f6908aa7e87aa6ce3938f1609a9d1e17aa072184861a84c9e361df845e0e4838e22d81853e7c1e211d897e3e7a6ce5e88706a3c96c6947974a2f3887693295c1a3cce6690497493e7e9f21c1a7822f88b52a61a99aa80a7968af8e3e1c8825a09d827243882de2ee82c61e3873a07f81820c88f9e42a8e8e34184720fa859a6df68d321d8f16863688f2338a4ea7466a76568955947c72e95a635388aa795038c4769a9a6961c1974a5008b5e047a3f65ee97a239887a62f3a3e6038910e293a35294797898fde7822f88b52092a986a428cc28fd66d30008f4e3ec66a79a9a695932cd1a93266a723981e23c284760c6897e1e3a6d2a81a7822d4824aa61a6a68af8cc2392827638aa79f200a6eb8119cfe1869df19b4e9ba5ee66cf39097a19a9cbe22d4aa4d9a5c1e25c665cf443a3e594ccb2a973490b39882e21ef8ea69e38ebe44f914240a90aa3a2862e182876911dc1e2242847591ac16a0eda42b3cb8f65686c8be91a51330ef8471273ca3290a490b2739326273a4e65208a32343a53238f8b3e9568bda1c1a6562d2a11a8c3a92a525887225988be242a1b689690824479a1a274912e8ef943e0608da2399945278987ee2eea96d426ca96426a21e896911244c6533273a4e65208a323438b3e9568706a6a8e8e528910e447a30e41ea25a525896622fa531994cd12)) (q (ReplayFast.packedGroup 5 0x39081e13b1cbca3b148a32cd8bc6390a6be22869bb390a779a6dc24a0b169b33a9a445953caf295346f734486f5a6bce3e98069ab28c910a369896622f90828f08b7a2b869a70ef8469a68ccba22d699f3e4822e0a969871c4870e50a657f939a57da5ecb529678aba2268045526c87652668d32d6a99595fca5e8e58bb695e47670208765032c3ca03262e38b883ad914cd0e91464cf2aea4ce2af6447398a44594cc07e8a5651f291a57d8fdc1fe0828a4e07d48972d7824e2254f9f0de83721b34f8b3998f9e3e249d307f820a0608a12274566f2ca8e4259b546f038946d448ce62a6c50a7101a8113cacd121758e193a4c07eaaf4b2f1a58eed23ac4762cb946a3ca97123a496ea23aa7d294796f923ac4763a496ea34390a65a68e660998f2a5c48bf65c68bc6a8888e93a4c476429969a3ca97122cb946a448a2522f0aa223a451232cb847651a811e429969a3998f2a5c6aa228fda77a4b196f9429c4763ca97122cb946a448a7d25be8bce42996ea947ea2207851232cb847651a8f2a5c4971a2f18f1642996ea3438a3a393aa22888a1c208ba51e34d50a709d97122ca811e2d7a6368ff82ca56886d2a88822e344a6be3a34f2b2cb847651a8f2a302a7d23e0c0e25be4f2b2cb847651a971a2d492864a28be2419a986404aa4e5be8e3e5baa59609d8bca28b86d2a34969923acb2a29e8e8a94c910e44890a643588ea2fa4e930478a622ca8a7a2d68bf60998e663ca8e92341a9793a4c11e3a48e8a1b48d068ff8b123e0490f22f8a16243698f30280e1a5ee532443887242988ba253697302e83e5956ca1e5bf4e9f32e8cb68dd4b2f11d825e0d1971a2cb871290b96ea343a32e2d297122978b46a8882323a791223e482a603382093e3c2a63e3a4312cbc4760d1971a0a4a55a5be418b28988be0628b2d4b7cb461be8e664b756231ed96351f3c7ce588696f0d19459a5acc4e3634d1b1c38d19a3ccd5e66568d3399a4c9927cbe62eda49e88a672f2ed830d2cbc7b636b8b2d99fcd76a3584de13d9ea1994c88a26c62ff02fa2fd8ebca328eb65cf4fe93d621d93e595ee57a26c659b1729391961c11a0b5847e11a827298b645f2978d9d896cc460115b7f39e87ee6df489722590e29a28089846ca16961511f8da9e25418c3be39e87ee1b2447741884760c68706447a11a0d2a9c65ee92da4b8976e4198e62a6daa09346cd1a3a3611b447834a0d094a9447d062203911e2f5a25a84683424c9641b) (ReplayFast.packedGroup 4 0xae8ce7a12c8d6e3ba68bf06fa8be2e58b9eae7ca02ae6cb120cb6b9709b8339adfccaa1c88d31ad8c696ad86b77006801614284ae31785f5adcc90221f6b67143aac5ad8c59a11083d9ad7c0b602f8b1a0af873dad6c5ea17b802a31483e9aabca32a8a68a735c84a994bc6e294b484f3bf884da11c1daaab511f8e0911d9dbe76e1cf682303fa8a5267c99ead867f72c9a8219abe8469fd4fe335cab9517ec6aa1608fe217e84b1244cb3e24448ef2d088ed47dc86a47d5a4b0c59a4994bcb2a9ab4ef794b8ef53b2cad63b25c7b21a9c79ad5c5263f98519ad4c4f66aa6b4f01080220956b4b32c8f95acfcab2acf6b4793baa31aabc96aaab56db28e96d9ad0cbc65ea6b3f8c489bda90cb36a9042d304982d1510c7121b89441acce0a2240a0c10b4cb5e06182d1ac9caf61b36b1338faa56a8866132a0a611ac1c4d67b06afb28895edaa7ce425df6a9788a8bbd4eaca3a4ea6a7f7579e2a1379ac5a94d0da04c6a4f25a8a05a91ce4296b6a432f1aa511afcbfe1af6a3f7b3a2e62ad6a2f073aa95a82cbe6361852e33289bda81c96a28fa5a5a7ccd125634d1b390a85a8ce8d1996ad55207f4a9f96a8a9da77c1a68d356db28a96d9a6fcbb60c166bf))) (q (ReplayFast.packedGroup 2 0xcd623bad4a792138a2399e4eb526c684fa9e46b5313f850213a9b05774ddd2ad49a9e141a791ad4c4f2ad45dd375f9aba13b9dd1af1ccfe9756bc32038706878468339a8681aefcd6e1296bbb09ba225aeddd1e836863278d6bb329f8a863956baf20388e9aeace7a3be6ba70e38471) (ReplayFast.packedGroup 1 0x2bd3142ab7617d8036a856bcf142a295af2c4229f96b53027854a0ed413702b844604d5daf7599dae1029d2571cdc721889db99e4c2e6))))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(0,18151616032777),(3,4848197706489269252),(38,28504847017),(50,3573301278731210887),(56,16265550367),(57,548755403131451269745732),(77,7048372756222596),(78,13766483845257),(79,4439367835581750919),(97,15969947823752),(98,2784588233192470),(114,27824827531),(120,8330648263241),(123,14179607584911),(124,31333126341),(132,15417630288927),(138,12252776573075),(163,6414433838246534),(166,15418957774361),(177,24736245896),(180,4186426006747558548),(182,8703759729122462),(192,96404),(197,55933061),(200,10066995192540174),(202,9020486851571343),(203,21381065870),(204,25543128214),(205,25543128206),(206,25543126158),(207,13078081645710),(215,20075359784997),(226,34273574554),(229,14311925762056),(230,30646816933),(231,15691170269828),(232,31316855428),(233,32928518309),(235,10347922430381574),(236,5299826304730288167),(237,10351220965264902),(238,10351222039006726),(244,4438239663630396551),(246,12530342776454),(247,15829952975015),(248,15828877659782),(249,15829951401606),(250,15829952974470),(271,4617465615406617124),(283,26891866787),(285,31752735),(292,10492233332577802),(296,23399061130),(297,31452649643),(298,16103756617354),(299,31452124810),(300,31452649098),(306,6626916879590445),(341,8601367571130415),(344,10492233063878159),(347,20493313791503),(376,14311925769224),(378,47802002),(379,63532211),(380,32528492178),(381,63530642),(382,25682597543),(405,27563996308),(406,31726066340),(411,16447352950406),(413,10911423485731878),(414,1163753587530411975191178),(415,14250479009434),(416,5588936221332884502),(429,17626477186711),(430,13081444705446),(431,8811239547181722),(432,14937676148402),(433,1026546182058183462818948),(445,25854786694697),(454,6415121025106489),(456,125671),(472,21586252948522),(473,32935873173),(499,1848139302702573190687),(531,8987502718843064),(536,942191609002984492550),(543,11406618723912196),(544,11406619797654020),(545,11406619798702596),(548,3887010409665827738168),(549,15146926027397),(552,8328098107924),(553,15696548434117),(554,14595962014340),(555,15695473642116),(556,15696547383940),(557,15696548432516),(562,25854790888985),(568,15833181032070),(570,25807876639),(571,293118359199224309131521044),(572,15696548432533),(573,15421656855129),(578,8743641198623),(579,5911824375046506504),(580,521695736133447875720623723078),(581,3027448872040131482120),(584,15833180768905),(585,4439755275993715350),(590,31328406153),(596,15970888681608),(599,6838846670838916),(600,8948666515347478),(606,14183645927050),(613,34418825873),(615,62232261),(618,4511953607518947994),(621,156429),(624,14937676148390),(627,5912387944550011462),(628,11761562876154950),(629,11759150178277902),(630,11759150178274318),(631,11759150042745870),(638,32130567823),(639,16383207118022),(640,14321487285390),(641,16383207117966),(642,16383207115918),(643,16383071587470),(677,11970670340647492),(678,11969020535539732),(679,1118157804029905775124),(680,59061396),(685,32805067465),(686,15147331848340),(687,16797136956052),(688,16796599290004),(689,16797136160916),(690,34418823825),(696,7588219999861902358),(707,2051487103507484191878),(715,4620675246245375655),(718,27971632785),(729,15418974089336),(737,30254925972),(738,32538453652),(762,24202299093072),(771,20217631100425),(773,34418825929),(774,30256771280),(775,34418833609),(776,34418833616),(777,34284602015),(781,276136600307031751799606276),(803,6561365133653989389),(806,22280833894933),(824,8213862748890262),(831,8142874722520726),(838,4263986241507881),(845,61182120),(846,13766485398046),(848,15828877659791),(856,8425243860378778),(857,51730597),(863,51728549),(869,62232748),(871,59091664),(878,4602202692574348450),(879,2365785724841891552930),(881,67224217),(888,34154060974),(889,32123737738),(910,34289608370),(915,125652),(918,32002907853),(919,496790094862269765913604),(925,4602480794114018950),(928,62246604),(931,25854794059832),(932,32927468181),(933,28494080651),(935,16317309628629),(936,2273262788112292355734),(942,2292129434753871928),(943,26267917808190),(944,26267917802558),(945,2291987043023354927),(946,13449173914914366),(954,17626477227246),(955,17626477227198),(956,2365785021154449776290),(957,4620674416381623438),(958,17557085609150),(964,17693042376895),(966,17077399062),(967,4439367835572841607),(968,7081983121665035268),(969,31870775975),(970,12956178770330153),(971,203559),(972,14678217186379796),(973,208749),(974,3479087575113048270856),(975,13268983380734000),(976,60124339),(979,203529),(981,207625),(984,201485),(987,207629),(989,199439),(991,207631),(992,7190822311198751),(994,8326479900191),(995,251872878025808138563233800),(996,219929),(997,30646815381),(998,211743),(999,16930540701334),(1001,17620690892969),(1002,221983),(1005,204577),(1007,201509),(1008,203557),(1010,166693),(1011,151305),(1013,30645766788),(1016,53304491),(1017,31853726340),(1018,10527142423055887),(1025,12942660946063),(1026,213813),(1027,8988951743404222),(1028,28641150105),(1029,211767),(1031,10315903189158404),(1033,211771),(1034,213819),(1036,7444245549811274778),(1039,31855302287),(1040,1876317632331804719),(1042,222017),(1043,15965241806889),(1045,201541),(1046,203589),(1047,208709),(1048,8984683874177686),(1049,7508384828437137),(1051,189257),(1052,4511425704485265035),(1053,7226149638835332),(1054,211791),(1057,217935),(1058,189263),(1061,13484006623437850),(1062,8248633055847050),(1063,8175022650975280),(1064,7612422758410376),(1065,10351839844781577),(1066,215929),(1067,208751),(1068,12530075127439),(1069,1792762621681473227908),(1070,3501596492101913732),(1071,6838365632402564),(1072,4439367835568378503),(1077,220001),(1078,4439367835577029255),(1079,4241209726855632538),(1080,15147331818117),(1081,1007260601924973761540),(1082,24878067777),(1083,31854778021),(1084,20145018771972),(1085,17622163343508),(1087,217969),(1088,310022813746488111755692674180),(1090,22969371630153),(1093,2310120247737570400922),(1094,6697699689193129),(1095,2356327461936969899682),(1096,4476745904325176),(1098,15695473642133),(1099,11759150178277958),(1100,8175373521340552),(1101,1173570163732780195902),(1102,17548074373785),(1117,31860818463),(1118,7754676517046417),(1149,3897982595916419624),(1158,10383794401466408),(1159,26486067365),(1188,7262026318266961),(1189,15420057506400),(1194,4601497422166322841),(1201,27567399560),(1202,3500750621911618697),(1205,47802011),(1207,1117904826879797113366),(1217,7892865466310696),(1239,13766481736297),(1245,31854774933),(1257,17479212499519),(1258,7050087910122048),(1277,17077399071),(1289,14183645126737),(1291,25923097488918),(1296,6767926818668601),(1298,31859758735),(1301,6837403560780425),(1303,3717731950794407967),(1307,1885176131572788641304),(1309,14595412521561),(1318,2069859743371461167640),(1321,31854514341),(1328,17209454042763),(1330,41755271),(1344,17479216169535),(1348,1958964517782580133918),(1355,8811378329081483),(1364,3500961728144154244),(1371,13767024890412),(1380,32132375176),(1385,7191378381820492),(1388,6767925744926777),(1394,17487424769198),(1398,1885176834432374691853),(1400,17626477198519),(1416,4582424594966674975),(1435,16262655519),(1437,26887647849),(1454,2365785303046307806370),(1456,31863166629),(1462,7261750340919872),(1482,14183645102673),(1483,15420595675727),(1488,7472846911875113),(1504,4583130487890435668),(1511,2180253315269414654526),(1515,64345812),(1522,5840788570236004868),(1523,9434640316897796),(1543,13286388870289),(1544,65923749),(1551,61182147),(1576,4439155490506180656),(1577,16454879108267),(1588,150285),(1591,8952115817449114),(1592,2310156698885835807915),(1598,1425850945823847446),(1605,17482441901710),(1611,979322498721404693058692),(1621,13491064834053),(1622,7085755747341444),(1627,64349417),(1629,8952115276639382),(1630,8313700577473049),(1637,31452124827),(1638,51304526398),(1641,11429480550953),(1643,64349421),(1646,5991532003873817),(1647,18422729284100),(1660,6838846670840452),(1661,65889938),(1665,32677152940),(1667,8176611679882385),(1670,1876493624795238932),(1676,31327604873),(1678,32936921749),(1680,53311642),(1681,26757124263),(1682,14663336150150),(1683,4511425704497862283),(1684,64326293),(1707,10280714513697284),(1739,7048439730082438),(1747,12956178769547824),(1759,8989224867032751),(1803,2183901959383445524),(1813,17482581367950),(1820,4401998450651063844),(1822,7296861979874436),(1826,8354455671621768),(1840,8597655107217458),(1842,55933087),(1850,32943220915),(1854,49888915),(1858,7893279110627889),(1876,8316453934626861),(1899,4185825808123712036),(1908,16243072457252),(1913,4403688677064077353),(1914,28507736741),(1929,17557083483823),(1963,8317003665267213),(1970,17614213767213),(1971,28642218644),(1984,7259960295104138),(1994,16447352950415),(2001,4511848055745124499),(2013,25550745665),(2051,1125623534201856235953695),(2062,1894048284760871428),(2064,4476745904320567),(2066,7931631046589113),(2071,17617704483887),(2077,34409115713),(2081,31870799048),(2085,4205392174315573398),(2086,3826420063579500713),(2090,17556546616468),(2094,13237654554444343),(2097,8390129540454456),(2103,34409054777),(2118,22967089928777),(2125,7297136859622022),(2128,8598753264062512),(2131,27567403665),(2135,978832084612458237962),(2157,4600369250215734407),(2164,31871062732),(2165,31586339477),(2166,8670639898856598),(2167,15418974085240),(2168,13218607067193),(2169,49888918),(2170,16315023724741),(2171,30645766805),(2172,4186954117812408985),(2173,21319294414358),(2174,21318892547606),(2175,32944540872),(2176,2208537054542600690842),(2177,32132126375),(2178,4185825804363518472),(2179,64317074),(2180,8388202044153503),(2181,27836912270),(2182,1216004116748851499054230),(2183,213845),(2184,8328098127892),(2185,13837351070856),(2186,13353362459780),(2187,7084723748284552),(2188,64344755),(2189,2347050046295766572186),(2190,16243072457253),(2191,41757838),(2192,16383207117454),(2193,28641167508),(2194,15489719176334),(2195,1163781257540966602320004),(2196,30256763537),(2197,32931145362),(2198,8068373395606660),(2199,137993),(2200,17209454057099),(2201,7753917499247748),(2202,9023998812868724),(2203,61695643),(2204,63530651),(2205,32139233480),(2206,10351220562611727),(2207,24474638501),(2208,55933082),(2209,32930355365),(2210,166669),(2211,53303467),(2212,16317171194027),(2213,23129574020),(2214,9436912354597380),(2215,7085412153373329),(2216,2198916836179791387780),(2217,8743636996639),(2218,63530645),(2219,3970006381315034244),(2220,199467),(2221,31317905573),(2222,28506688165),(2223,27432946341),(2224,153357),(2225,30646815364),(2226,30646815371),(2227,1911781414990008335),(2228,153383),(2229,64342195),(2230,6625265192346756),(2231,199463),(2232,10734950523358726),(2233,64317077),(2234,1050361397348844802494102),(2235,156206295061494311594704107541124),(2236,4511425016225936533),(2237,4511425014470614667),(2238,47802005),(2239,8670640303840903),(2240,125675),(2241,8354875116201114),(2242,4277449768890374298),(2243,30254931601),(2244,32945591468),(2245,31870799016),(2246,193305),(2247,17626477194911),(2248,17486885510315),(2249,10384342939601924),(2250,16659698002580),(2251,30255717009),(2252,16448428265094),(2253,8985096327357593),(2254,193377),(2255,17626477220583),(2256,14868144796308),(2257,1876493624525727752),(2258,7507628380734623),(2259,6836921314907270),(2260,8670639898833543),(2261,16309915047562),(2262,21380014731),(2263,57768095),(2264,50687647),(2265,5588619561848549910),(2266,4602202692570930850),(2267,16317849112744),(2268,16455825723560),(2269,16797136956100),(2270,31871062700),(2271,27836909713),(2272,8989294401258658),(2273,34276195990),(2274,34418826897),(2275,14500436403843120),(2276,215863),(2277,53835930),(2278,17624984544420),(2279,3898476276773102223),(2280,25543128217),(2281,100204087),(2282,17626461465779),(2283,2182844295900590100),(2284,2032643267233972560521),(2285,16042292236455),(2286,47270115401),(2287,25854794568248),(2288,1173570164624520418374),(2289,17626462255263),(2290,8989020060222626),(2291,196473),(2292,64346803),(2293,30249664153),(2294,161591),(2295,25854790904376),(2296,3898476965178192529),(2297,25854794574392),(2298,13237654822890049),(2299,11267322865547312),(2300,3500503712831706249),(2301,3627027058324476038),(2302,193365),(2303,13837351070865),(2304,38080527),(2305,28636704409),(2306,13700725567154),(2307,5912986078203382792),(2308,4265429349732920),(2309,2143142811835331269158),(2310,7472851218407561),(2311,34418833561),(2312,571710700542418265487773830),(2313,7613041099483272),(2314,151309),(2315,59087561),(2316,5912387943879447048),(2317,6697699686034578),(2318,13237652943826967),(2319,4042592845553279631),(2320,12662664876581),(2321,2292129433137478712),(2322,49888921),(2323,215881),(2324,12956178774790704),(2325,32808217236),(2326,16248049867459),(2327,30254930577),(2328,15420849431117),(2329,11760047558270534),(2330,482106450409990239292420),(2331,16042560671909),(2332,33200091796),(2333,55915653),(2334,66940575),(2335,32676104360),(2336,2106899606564699736713),(2337,1792258112351080090756),(2338,28494080647),(2339,8177645567419016),(2340,53818516),(2341,65894548),(2342,24607800974),(2343,3754221039612924550),(2344,67224265),(2345,1995748863672387177604),(2346,63530635),(2347,24070674603),(2348,10351428197436934),(2349,23932512403),(2350,55915668),(2351,55918228),(2352,6677217972756),(2353,59093200),(2354,2183901960056381496),(2355,3970782161138690180),(2356,56966798),(2357,6836922120737924),(2358,7929837080611972),(2359,57753236),(2360,30254928529),(2361,59085457),(2362,14595962014345),(2363,27971127435),(2364,14252096446097),(2365,7047339814490758),(2366,26267917808238),(2367,26267917808207),(2368,100204079),(2369,2272956331817464852147),(2370,7047339143139972),(2371,17557083483807),(2372,17280321821380),(2373,25547325073),(2374,59078810),(2375,7473339381654148),(2376,25854782762521),(2377,4473854447877175),(2378,12528190827145),(2379,2183901960054533652),(2380,23129574037),(2381,2143431677812311924868),(2382,8668436978551961),(2383,2143865151686605611144),(2384,3500503713500958852),(2385,3897878007022693512),(2386,181071),(2387,33200091784),(2388,28369302676),(2389,41759374),(2390,4042486453819972160),(2391,16383072373902),(2392,7612491477888145),(2393,6836922121267857),(2394,12667106699409),(2395,53821076),(2396,3500961729889246852),(2397,917894696594268122326148),(2398,3970641080187719812),(2399,4060994822586049156),(2400,3735817411837107844),(2401,1995569424822011245201),(2402,33191962760),(2403,15491466895053),(2404,16454879106703),(2405,14664681484441),(2406,23391666737),(2407,14866129954951),(2408,14868151087752),(2409,16383207118025),(2410,3500961728144150660),(2411,25854794051639),(2412,3608801210791957124),(2413,65923812),(2414,16247378249867),(2415,1995749110583753255044),(2416,64344776),(2417,15833181032079),(2418,17626474059454),(2419,14595961987141),(2420,67224280),(2421,1163827537165161588665478),(2422,16313948932740),(2423,9020688167119408),(2424,9019851165420041),(2425,13975077886396932),(2426,9471478259026436),(2427,16455819415183),(2428,8176061791425160),(2429,4367909821669803170),(2430,4367733621030212258),(2431,8175443316134564),(2432,13238067549745208),(2433,576366584977731303340842116),(2434,16999253881998),(2435,9024755793232559),(2436,17209723291290),(2437,5660817894047757333),(2438,8424486197076111),(2439,7754814358917828),(2440,3500820990655270020),(2441,997784500822728020500),(2442,7047339142091398),(2443,16036111404678),(2444,55939717),(2445,27025822361),(2446,24467498520),(2447,8313688345028621),(2448,128660),(2449,11759150581194310),(2450,38080593),(2451,8743641181721),(2452,7755227079218377),(2453,14588961942040),(2454,14592988473910),(2455,29577264788),(2456,32805857988),(2457,30106267768),(2458,17622434922126),(2459,8988945420473999),(2460,8952248132759136),(2461,32123213455),(2462,1118157381336404369464),(2463,12667229335597),(2464,34139075191),(2465,14589760940057),(2466,15147331832453),(2467,15421658443860),(2468,9023994771097680),(2469,515986545802140491084009092),(2470,14665352819350),(2471,4265429349724180),(2472,14592593963652),(2473,1097584900187107843707012),(2474,21319294414361),(2475,29980974143),(2476,29980716206),(2477,1173569424516829969463),(2478,15417628213299),(2479,16262666825),(2480,14595962014396),(2481,32946890917),(2482,3665026206672904),(2483,15421648726624),(2484,19869602951177),(2485,32928516740),(2486,16254778894),(2487,32928516757),(2488,25277581357),(2489,4060605176832922758),(2490,9020279889143870),(2491,8600133714397829),(2492,14594060876848),(2493,31182898824),(2494,47270113357),(2495,4600510672747176580),(2496,125635),(2497,125603),(2498,24202298040397),(2499,3843905938436734609),(2500,7188076619407896),(2501,67224277),(2502,9471473955654148),(2503,31854776485),(2504,6274522567694890),(2505,12254091696683),(2506,6486178557350436),(2507,57775804),(2508,12528182650398),(2509,31333140553),(2510,3500750622851404937),(2511,32123738283),(2512,17617732009005),(2513,2310066204542040103083),(2514,4512023977606600875),(2515,17623904442916),(2516,9023986684676628),(2517,8601226628323876),(2518,8601227446249517),(2519,6697699015946288),(2520,17616928856112),(2521,32123213479),(2522,3320915998990948907),(2523,28502748312),(2524,7331290688813101),(2525,17556679805063),(2526,4265433515727416),(2527,8315216164059693),(2528,55937177),(2529,23532479111),(2530,31326309001),(2531,4476744293707807),(2532,49888910),(2533,55915673),(2534,14657823253125),(2535,1211272021292313948530750),(2536,25952075406),(2537,3500503850672786564),(2538,24202299088457),(2539,4006810749039628455),(2540,7895689151454857),(2541,32140282060),(2542,8316180130486293),(2543,12254093533205),(2544,32947163848),(2545,15486618512532),(2546,11758256689549838),(2547,13449173906783279),(2548,30252806801),(2549,13286388872337),(2550,10492233734966797),(2551,166665),(2552,14389802781321),(2553,10280714513697293),(2554,10280714513697289),(2555,3523669570886154),(2556,16103487917711),(2557,23376050819604),(2558,7892177464099352),(2559,7258857692533897),(2560,32123737743),(2561,10351427123695110),(2562,2236333553466789681826),(2563,1024948944796732117002),(2564,10351839440555529),(2565,9292596612697092),(2566,20218434833935),(2567,10492576929961482),(2568,7084107420474503),(2569,27837297071108),(2570,29980982966),(2571,20140715676676),(2572,9291426235683332),(2573,16035036089990),(2574,12530342776457),(2575,15828877659785),(2576,7048439326118534),(2577,16383072362119),(2578,12530342776463),(2579,16448428265639),(2580,14179599441454),(2581,11978420814382),(2582,47270111824),(2583,10492439491008010),(2584,15829951401609),(2585,31320526473),(2586,4582423495455047223),(2587,8947707548303935),(2588,28491969141),(2589,4204719950711295108),(2590,2347050185929707574414),(2591,16317842282664),(2592,150281),(2593,31317904009),(2594,34418283565),(2595,1996074709655453241476),(2596,8211108992733351),(2597,8318860967041549),(2598,11980319314085),(2599,6063482661833860),(2600,29970737288),(2601,13973452838538),(2602,3464685946727845919),(2603,15418974089280),(2604,8530729332988974),(2605,14179607584389),(2606,17479212498463),(2607,15489853898385),(2608,9024755801114828),(2609,13420730565151),(2610,17552508808857),(2611,29046966420),(2612,15486488490641),(2613,8316179028400652),(2614,14320680120977),(2615,8811378329097375),(2616,56732355),(2617,16243074030117),(2618,8176613294420616),(2619,15969947562632),(2620,31854778011),(2621,4401999414895372308),(2622,17485000443537),(2623,8390129546743888),(2624,15969947570841),(2625,61971139),(2626,29583836825),(2627,34418831565),(2628,30250205727),(2629,13426250298001),(2630,30251779729),(2631,59091651),(2632,13770105614953),(2633,64334019),(2634,32808217284),(2635,53839532),(2636,4205462953214157449),(2637,28505338485),(2638,13838831399569),(2639,34410426541),(2640,8316593225887789),(2641,27431622765),(2642,34560637082),(2643,7895482984899214),(2644,31726066346),(2645,25949978257),(2646,1995749638349871457425),(2647,15487834337940),(2648,51304526401),(2649,48062111),(2650,31870273708),(2651,3681703153774919711),(2652,15829951401615),(2653,30256766665),(2654,532935118983306249382208650),(2655,4476741070132294),(2656,66713317),(2657,6766964745994297),(2658,4060076585948095113),(2659,30230747679),(2660,5569182390880286),(2661,14868013200017),(2662,3898618394960014481),(2663,7733425486845717512),(2664,16315023723140),(2665,6486523661076616),(2666,1173497261093589127702),(2667,13246177254617144),(2668,4476744293710904),(2669,28636689032),(2670,4265430962444856),(2671,57775764),(2672,21244199489),(2673,30106263617),(2674,12531010440324),(2675,7085277397200020),(2676,1996074744839839223940),(2677,25550684729),(2678,7436571499900050),(2679,1792492405291380711046),(2680,8314801683179532),(2681,27827707019),(2682,595841864575970895617133700),(2683,8595168698851340),(2684,12529525117494),(2685,17624981850636),(2686,2152817778670259212421),(2687,7895689151483527),(2688,14664681468548),(2689,31998188233),(2690,15764327856301),(2691,26887931528),(2692,16934844335766),(2693,11842744554628),(2694,8316593793225836),(2695,57768075),(2696,14594330651200),(2697,7929838288571524),(2698,4476741070133833),(2699,3735818307338051204),(2700,7507624615810182),(2701,4440069732684082322),(2702,23129522737),(2703,28642218675),(2704,23380887906836),(2705,25854786710071),(2706,3970782154280478853),(2707,16383207119502),(2708,595841864648027735484076676),(2709,64072345),(2710,55915125),(2711,8600133716494996),(2712,96277),(2713,55933081),(2714,8601235772991544),(2715,4295322396969738382),(2716,64349349),(2717,7048441742037636),(2718,16315023723157),(2719,9023439911279140),(2720,8986265760117905),(2721,8326485405209),(2722,27824827537),(2723,51304526367),(2724,50682516),(2725,1182643179879890703420548),(2726,8386960790736011),(2727,14596209699406),(2728,32537422484),(2729,8330916698649),(2730,8811377389573274),(2731,8743634639433),(2732,32946903764),(2733,16796194261652),(2734,8952247052434975),(2735,32927468164),(2736,27971640977),(2737,31854774916),(2738,8947292125806104),(2739,31855302827),(2740,4476744293695001),(2741,7931148401453188),(2742,63822540),(2743,16317309627028),(2744,64317093),(2745,8811240487490714),(2746,17624190775352),(2747,17626474052791),(2748,8600477313896613),(2749,8316180130506860),(2750,7259813440688684),(2751,32945580236),(2752,31863177917),(2753,9018889765673485),(2754,4403829412404975641),(2755,17553716244123),(2756,13214706625088),(2757,5921439236297348),(2758,66713333),(2759,64346828),(2760,32660608650),(2761,8670293209736358),(2762,34157226730),(2763,31855302282),(2764,4619862286484664329),(2765,31870785736),(2766,31869474987),(2767,2263949273507314620565),(2768,28485665373),(2769,1968332465031415933574),(2770,31317904021),(2771,28505354389),(2772,10351221367918095),(2773,12942525943940),(2774,24474639527),(2775,1163753533169938485026439),(2776,6732950629850758),(2777,31854512772),(2778,2309849960703854457999),(2779,31870785704),(2780,5840366358307803652),(2781,13012050987653),(2782,15419116187831),(2783,32944525480),(2784,49371811),(2785,6486522854449799),(2786,31854777994),(2787,4511425704489997978),(2788,8670639898832007),(2789,25543127694),(2790,26751087758),(2791,7332601479902350),(2792,4620674413153048202),(2793,8174685520466053),(2794,17557083487415),(2795,19493323295),(2796,64342227),(2797,9023991546194036),(2798,13837352645256),(2799,33734351019),(2800,24467505721),(2801,1163753641891093769170054),(2802,5263905602373962253),(2803,13010976459396),(2804,16655527532197)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s34646,get4 s34646 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s34646 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xa328b1a3e78ee23b59c1a0938e4e9a69c1e7008daea948276602aa9e23789e22ef82ee8d39bc20b386861889c05a94d7922949409700c3720dd9bf61599c01093c24aaa88c6e093669b3939c1e58bd686581ce4259c4f9f09da23e6029c123e7824e3939c1e581a69aa88962d9a6c78e53a56071e2aa22581424f09da69a901824a63e824e1cbaa520b256071ed951915dc576703830208f824a17a8e4e70186167074e7753687ae58145773718efeaee980a2d68bda300abf670685766fdab962ee82fa39d6b97602a7aeaee9c120c1823e092877e17a9c06ae5856a7008fe21428bbe35b84b200983ea33f8cea0ab82aa11f6b973939c1eb03866670284421879bd115dcbda3718efeaeeabf67069c1215dab960c1823e09285ea3939c067078672b03e65a5856b973718efeaee9c122f6abf67068576ae58bba0ba8efa39b85f27018672581878e5356bf77048c023b4abf60ba82ee3799c021d685ea7014e773008e76967a7adafdd80a0c18d628be98e2701875a7006bbbadaa23e1fe6b6b09d826e1fe6a5b08f82460ad812603d846e011a13625b8a69a74ce628f969b30c9ab69a68c7d617c60031909d8d769c616afa5d93769860a18d9d91769dda6187a001a66cb3e8a962eb9eb86a28ba695b32585029f94e8b3988e89963cbd6963509717790968e968bfa2fa95a20d9f71a56dfaaa2fc84220e9f59a23e31e2ee8389931cb5a93167a70a1a1e5889c27203ea225982e60a3be6697438a4cd80bcbd2438aad5776c2860cc5d9f1eea9b13facfea1585cf33b885a63785cd31618cea3505cc732b88b1364c4b63645a472bd86a2030da460f980c22c65c83143a88571bc2b60c04613184a02e73186421839cd1184dc6e1849dda1889d91184c6121919d9d71bdc6e71d86167205cc780b9cc61879cf180bc64a18f861a80b5d539a59d519dfd572afda8e69a5e77e14184da6a6493f24f8d353fcc05ab0680dd3f7cfde3fca4ef0ed800a12440f308282060c3830204280f29e9488b296a6327b3888a93b82429a5aa319fec77a8d7467f1f7867d068ea3206881fd95fca5e95fa3960c08bb602089b11f2c7ca949657f917a57d9a9c26e0b5a95a07e82f20cb65b3077a499961ca52a2f41af09c81ae0cb653f0b3a5b20b164cb2108836811648fa95a782330824a2f88b520b1a4823675cf73008e7a43658fb2d49012419a9995e1c24a92f536b11d93695dac8361cf57631a185e9556d55a18c861a805555b738860273543fb0fe841e798554f94f8a75482e7fa4c35203480920a7218612768520b18f860e73552037779cf6186a03147eda2e240a0f947bc8d2255497325c8a0d403c02a00d81e9348cdfe382a1c52f0c5ea8be82220b24a9faa48a9e1cca93a47e82ae04781fe1de824608f920aad5955240f4a9f47e811e2d7a22609c8a9ea4ea48d2a7c11e0b1822e889827609c8b12096abba48091fa47b92c62d78d2296183920e388f2a23a9d20618a621dea91688a830e34188462f087822a7955a5e1976ab0396792a7e6ce2a7954e03897612a7cb2a2a78e665b14d2304792c647ba22609c826a953920247e81fe08281a6298a09a0618d22403838e4b88045480d20204792c647b809a8898272096abba2d791fa0828a4e93298f9403c46a1668586215900e14864cb2cd820a28481fe06082c6932877aa45824688a830e2118bc21e08bea4318f9a0b88321932c22e888955563ec09aa65956609a825a07fa91663e520347e811e2d7a93a4808272923c1feaa4877a091a48e92958fb5b397925dd82e21eb98fa5a19552483c246aa452030478b5e0b28246a4e91fa47b811e4b18b5e480920ea688956235877a92981fe923c156ad5520f47e920b0478b5e0b2865aa54823e07fac160559959480d20232c8ca6196520304792c63f592023a08659403d00e3c0520304792c62d782ca47b88f247e877a08f81fead58d2a055a6a547ec36e0dd877a14651ef0479012480a4e247b91f9480c36e0dc873211a51fb0db83723168c4a4828d2a41351ef404836e0dc8c5a312811e4b18b5ea6d86d21cc872a34aa48e413920247b920e47e8a1e3998bcaa96a4c9b07c002b06e8820d7667b2cda679b05cd7e3f58cb22556c1305584b1b03c2e263e67df3218902000a7de21f6c0b00f803a0099a498cecfe6149a295793c5c67934e8b2cd8d0e8eea33a3a26c0709ba385896c36e8968fd5b00c0760e86bff05584a1a92ea4a7f98dfa7f56a4b3808dfe867424f2d4824ea926bfb38a85edafddd5214a9571afcc09288ec04e03750573218c0e21f90563f4544b88e852e512851988ec07e3f98fd61498c3e055858e12c5dd388e9dd1aa6c4a6aa684ad0ecc4020ec6bef35b84adafaebea767a02e189a011afaebea776860281f6beb17f860e76e6a970b182d60918b022c28272aa56be730182e69845e671b683aa1779e659cac3829ca6be31dd85de0e09d91af7c2460c06bdb3bfa715af5c72a9016343912a65e20da341) (ReplayFast.packedGroup 6 0x7f80bea7a50af34d9fe276199e634e842e57188ea4d74fdf62c989e190982d15bcb5a3718efe03ea42609282462f6a4c6939a42e15ba8ca39e827630081120c3857e24982ee235a4a631283720dd8c66413851a362a77d15be42e9398e7a09d8b5a3718efe03ea4260928e4e9318c0a30082fa0e28112249856e7f89d86679842e36d456f3718efe2d680fa909824a093e4e63e141133938f8662c40fb2f6824e08b83062d6824e08ba4c615b89328918e4e04480fa24a8dc63bf8bae0bb82ea896857e1ce85ea08b9cc29ef861a71c457f30092a915bc24e08ba4c668c8b5a2f683060bb82ea15b80ea9f4810280b857e8968e4e75e864a7f8457f3718b5a093856e9f4822e80b810222aa4c607e80c65698efe2f683060b98d3a23a831e15f95c603a82ea0bb9a328968e4e3f79d727618a925d04fdf10a864a1869de65d89f4d15fc22e0c09b0a7e589927e78d96abf85167e9864a75b456f093822e2f683062eb8dc63bf8b5a15b813294f9cf61ce456f15f80c6093822e2f683060b98fde34e831e2d68c0a438807a42b95a615b9f964fe8a929bc50af03895c634593d1248d70e21d96e515bcdc63b8807a2d68bda438804a093822e0c182e63f7857e03182ee2ed83029908efe931897e29089be2488c3a3138d8e12d8c52391856e3fb8f6e3e1817e6c849233b78ee201d807a43880122eb8c021858b1a09dab6a24880c214485b115bcc3a3138c523638e4612d85123e19ebe15b9ff53f7c57e031824e08b8bda0c18bae9318dc668c8b5a0a48c0a3009b16017814642b897e05b8f6a3ed83560c79f9a3b7929a04c90e201e8fde4fe529b09c90c142bc22e80b93fa93a8fdf7ec8a923939fe136dd5c64ca80e24d8457f093822e2f683060b982ee2eba4c63719a323bf8b5a3028c023ad80a655ba6e604c89c627d8a4227c853201d857e3b7858e1668b1a0ac929a5cc9b167d89e567f79eb60fd8cda35284ce36d90ae3f7573334e95a603895c60ff842a79255a756995c634597314a6dd7a7599d2234e84125718e8703895a515fc22e9909e263be873a91c424f093857e15dcbda9318b5a092aa56aa890e2a8087223888a4215d457f093a4c63719a323bf8bda393857e3a19cb20c182e63e18d3a03a810223a92f2571a4da34592993a1cdc63bf8e4e15f8d720938e869319a320aa82b688f988e1c19f6234e88ea3e1588f3bf8d7268c95c61bf9f62345975156ccd7223aa65a34e86ee7d8457f0938e86031a4c63719a323bf8b5a30098b27f89cba09182aa0ada23e7db8d3a0c79fa63b78b1a02c813223a8a52571abc61049e5d093e4c63718efe2d68c02939892a24ca782393824e2eb8f8672e82aa0ad82fa2c6857e7db8e7a56c93b9093cb5a93189329e0892a9398e860318dc63bf8bda0c18e4e0aa82b66238f86093457f3009f763b78b1a6258826627424f30098b27dba21a2c68bb23b78e7a3b69fa60939ff60c7881a15f94d93a1e4c63719a323bf8b5a2f680a607e9b1e24a8932292a78255b8e4e0c182aa0ad988e079815a88698aa62598b23a18d721bf95c5623c2b60aa8c020e2a1e68be8ede2c6988e625860a62c5b1f029a84204c90e23938f8672e556f05482e607949e3264a7ed248cd3a55b89e26a79c6a75c93fa2a49d865eb892212b9d7e426c4de75149e32eb8c02278909a14084d26b6a74a602cdee6c7509b7ed9b1a72d84ce4fe9eba2a499965eb9fed278e8f227887fa3b885b20f98cfb30ea969278c9e2133831e6c249e30c79ea9248d7ae8c4424f3be85ba33ea861031c24e3718b5a9318c020319c1a3b88dca3748eda278909a9e0a8e209282ca248a63222681fe29a509b3008dc609380c67068dca3748eda2788e4e7078f9f07f8f87a1c940935cea225c849e3602a4c62d686162c682b270282aa6f08576393863a707492309c823aa89837216a461724a80b223845772f68b5a9e0a8e2aa890e22488c6e893423b09ca4d9031c24e14c8dc63bf8b5a2f6a4c636885760319c1e1c88e4e9c08a8e9e0824aaa88cc23888e2a701823a438a482290a2ed08edbc2083829265aa4260b180520fb823a3e1a2dea049bf6110861a6f440c70938da215d8dc63bf8b5a38faa56031a936ac4861627887ee44e9c129098816091823e703a6061df49e338faa569968bc21779c05185cb5a0938e3ea9580c63718efeac489e2702a93615d82b69909e2618549e31bb881a99687ee70440c703182763718efe5c896ce1b59c0a50282b207f40c709385764bc80c515dc3720dd85b1031e4c62d68dc62f6824ea9489c66028c0215d8bb22ee8ece3b5a21a16e80c627845772d68dc63bf824e78985760b382ca185c73a967810e93645770939e262f6980a300a2fa70185762ef82fa1859c0d15de4c62d68dc6093aa52271980a3008576009816216c85b63b789e3af1a4e650245779318b5a3718efe093a34e15d85b235c909a50245770f080ae951424f6028dc63bf8b5a2f6a4c6300857609d8e7a)) (q (ReplayFast.packedGroup 6 0x3b5a6110acc5d200e41ef0bb82ea056e3f296a4113488847646f40db175936a4ca40c71fda44900ec0da3718efe2d68bda300803a0318e4e04482aa0ad815a21a8a8231a886ea32857ea84a21a89c9f6e3b782fa7d3a9d67e98666494415b37180da00e812604482b611b82aa08f8b5a0318e4e046810e03d8efe2f6a4c6300a22aa9681ee62c9f6e2ef815a3b599f67e99f4e20686665a641ef00e80da04680c63e1415b3008bbe8868ed667da409044cb5a37180da00e80c6393811a049810e03d8efe2f6a4c630083060c082ee1df8112936a266a898c4a0db8c6611b85220ac8d8a290a9ea3b78f867d39ebe1d69fa5044ce4e31aa27215f9cba7d386067db845a1869d85031c12615d403b0368dc63bf8b5a2f6856e00ea8e2092aa56aa8a59e0c183028c0ab1e31b82ee88a877e9a28896148a5c212c8472160858a246403b15b80da9318dc63bf8b5a302815a00e80c6294a9960448d7207b8db65dd96ce5e497525ea86d61e6896622f89d241f908e887904a9fd864620c411339383ee0a49b22679804e23c88ea0d58fb23eb8f4e3d880d6002816a05b84b604448f35dd8e4e679a9960448bc27d388f27fb8e8287aa0867ef9fe224085de5a948f36c88d762649fbe22a88a68af8012205cc3a32ba421044db223659fee2649fbe1dfa6c1031c0da393856e0fb829204480c63e19b22679814601380920358f4a3d8816a05b84b63658d7a7fb4113056856e302940a04481ef36d8e420389765044d40a371856e00ea4c629a89f607b89ea27c81120568efe30288164cd80e24eb48172d68e4e2f68dc61c19f6e23c9fa62059f8e24682ae0bea219246e58a82a48f337180da00eaa0e0568b5a3938efe2f6a4c63008ede3b58b1a2ef82720ab82ee88a83023d6a6e61df859aae948d3022a4d907bce4e3118c6260f8d8a07b857fa4d92f107bdff67f88dee7fb41e74a3929e03891c500ec15a03683ee931829230288e69398a4a23c80c600e803200f81e500ecc0a0a480da0fb815a239a4e69318a4a23c80c6044856e2f681ee09c8c02079956e15f803a0c18eae3aa82ae97ea09aa3a41ef2d680da93981129318a4a239815a393856e0fb8dc63bf8bda0a48c0a30082ca09188f203181ee2ec8bba3b3830e88689261df891a234a6f612da3820e48f866799fbeb079d8523cce4e3e19b226798146013abf23d28f523d88fb605b8356038940907bc1120fb8c0207b857e009802e023813e23583c239b8ede3b685ae25ea21a0be88f29dda5faaa6839211c48f32398e4e30f849a35788f28b19dd23e199e67ef8ff2761457f079956e41c415b15b80da3718efe2d68bda9318c020b9a44a09b832e0c1838a1fd8ede3b582d6a84857e9398a4a044ab5e2ef815a07a457f09b82e60cba44aa83a3e2044a9b229a456f0368dc63bf8b5a2f6a4c63008a569f4aa0e15b82e6912826e0cb83060e28ede3b582d6091823e092aa12044ab5e440456f9318a5615b857e970aa5515fe4c62958dc615b983e036aa0e3bf8b5a2f68c0215f8e4e6c899e63d682467318ce20b58272950a22a25b830e26fa0861df8cea1458469338c04e62c83ee0a482ae114845e3389e5e761a0860259fee035a882a564f5b0b282c64289cba09a845e76185ea1869f4d15fe7d23e1456f036a4c6295a7d20fb829215b8246092857d36dd566390955515fce4e25f8f866c89fe2679804e9f79fbe26888b27fb8cca761850243ca95915bc0da9318a56a83a7d22d68bda0b282c60c190a209a86d20bb85ea15b91864e7a97a1778e4e3e19f4d15bc56e4cc933a177909d15bd1924e8a97a3e293f9093c78e1e1878a53540fb7e69fa237b9f9d036c0fa3718efe300824e2d6873a0b5826e2c0a4260928e4e08f82460a480da3e18d721cea4e607f8d3656c92f2571857e15ba20915fc372554a7ad15bc6fe7d8841679240db6c89f6e679856e35f8fe67ef80da7fb456f6798c0a42b9d86939a42e1098db5036c04e324899215ba7ee21f800a4178f5a036456f2398902850424f2d68dc63bf80fa909824a393823e091856e0db8fd635f8fe631e857e239ac1665681420939b227ef89e27fb48e38a28179093cdc63bf8b5a03ea426092824e15fcdc63bf8b5a03ea426091856e09d823e2f6857ea87a25aa878fd63108c3e0c3a33a89c84b21fba1b515fcdc63bf8b5a03ea426091856e3f58c7a30e8fe635f83a20928e4e08fa4c6af38fde044857e4aa8a6a238897e02f80c63e19b227f88e4e0518f866799fbe4d7c9029fb52ab27ca9e6237a2593f7c0fa9318b5a9f48a5207fa5c639e827615f98a25fa98aa62b8992569456f3718efe2d680fa909824a15b8d363f782fa0e292aa15f982e5f1811262a842e34e88ea57152ab2d68dc63bf80fa909824a393856e3f782fa0e290aea3282469318f869f48a5207f80be2388c5a3a0877e92981561484fdf371856e2d680fa09da8ca39e8efe909824a39382462f6a4c63008fde15f830e0b990ae3e18a52) (ReplayFast.packedGroup 6 0x36682fe9ee9cd9193c04231aa9a2af844cb0108c6aa6887de00f84a2a458836132422b19887de53282e61f987c6193826e25ea23e63ea5668a7a35aaa2abfe406a296011822a17b8c423178d9a39387829d696065a29642598a526594501baf7810220d82c5193c2e61f787821f195ce39a901a91d943e55f96721dd85de1b78b320e082324d8864d406d5ce39a86621f782e61e087c68a595d21db883650f957e1b78b3217783824069d8e759902a17ba2fa1d88c42317a49213184c23669ab9574e2960b987de1f1a282574943e55f96721dd838208c9c75574c2e68a0a29619887de1f18e968be84a2132c5de13255cf1f787e65a355731069e61534c46a98b847d50ec7b250bce6a55c537f4519086846522b343a445489c8be2898da6919a4f9245c3f67d8471f1f195d2245943a48994d21c795f60d3a362575471f57e956e2cf87c65749226534891650ea362a59a47a57595ce580871e3439d9d489c91650e83460d095f6575937e55b95fa2cf80e257a8d0e2658efe24296011f1c91650e87c653483460d095f6575937e55b95fa2cf86fa03895ea34389963bfa78e580496329e92dd1f1c7c657d95fa399956e245943a0988962575942e245943a94895f9258c7c657d95fa245943a0988c2625847c7245943a48a92260d395d60b9937e1f196029bfa47657c823262747c70b9a7d6573891650e8e6a1f195738e991428e48b3309885de8d949174df973257595ee5748916af595f1245d73257595ee574872a5f195f65f295e62cc98a257a8a2e21da4c2a16822e57e90ce0b1a56a91380ce2459571628ca8e5cc95d657b95d21ca97ca57997c657d95fa62882c608b8246888a51eabe58a35f195f648a922603a811a040957241d822e22855ef57e86625f295ee5349732575922a489966e57c891aa959066af7abfa96587ae177a4c95f2d7ca08b97325758b5e04797ea57497c657d922640495f2627d5fa623ce42399a52d5fac72a96857cb04795ee534973257592260b186d21ca95fa57490123e295f157bc26e5cc95d657ba38658055ef5cc95d609b981e57387ba5f195f648a922688fa29eaa2818257995ee28895f95f1ceda55b95fa3438b3e00ea3d6580890a53457432449141422c8be28585ca36b9b4e422912d5ccc80e3b695f61df922648a834a534a5660c056a706e87fd56cc7f6945556f579a4e64df54d72f5a41d3c7cf1eaf140e72c9887628588be039539f09c82d54dac5de80453634029019225c05a225533379d8422792532f29689b94aacbba0cc527f1a5a84d49cc2ea49bc07209548ab02088a949ac7de8d24d333148d31494cbda308522308c908d484cf7e3f65207953a539415c9020168d7a415406b01a97c90eec09633584160ee51572f791552e2e2aa2e251ff01ea5d9473e30236651bf26293c5460c2e62a84fcb3f2835d458e4f60c1508f423a7f5455c0869bb513b0e28bba943510306ea49942be4d62c650a31ca8e7a1b24ebf04681fd2dacea69ad4a232cd8a222daa7ca41e908643191462fa8b6e3af4b6b2cd8e622df8b6a44d509f2f8824a2d4a341424c2e63018a82637508f424907a8464ef79728ef541ccbd629089b13f7c0760b14f5b13d9a293b1c7a23b14edb3718ce300e8f052c3ea06169a215036c0daa954a4b2f9a7f927ae5420b5497b2f982e69598305246d066404aa0123cc9f637848d32f9a72e26f4897321ab71206ccda352856693b45638b7a2b289e8c32158481728c8a1e58e479b016995515dc7f60778efa2ec8bba2838b120cf43db02e85860f6456f390871270b446f8a38d5e9d142b329b8ab629c42ab180a065036e4c62958b5a393a70209280da31baaa108ecd4605281ef05ea2c212440db2d680d9079c26e0cb40db9e0824a15d889a08e82c900ec0da00e8dc63bf93bd036c03a3718efe2d68bda931a7d293980da11b81135c888ea54740db007926a49f926ea80a6be49c403b0ac80da312836e0dd8c6600ea7d23628522489403b036803a172918245884760319155036c03a04480da91287f696640db00e81122d68bda30280da172940a0aa913a07981ed0aac4764cb41ef11d9331079c706464934e0388f8a4f993fa9e0824a226a5be0c141132d68bda3718efe00e82b2931846e15b81e6044aa3a046a78607f81a68d3877e0c041e72d68bda3718efe00ea4c611b856e30081e644e8e7aa3287ee07b81fe90981b2a7741ef09da4c6294a4e62d6810207e80eaa6281ee08f82b68d3a436125abc62e98165079c03a1758c0a2d68bda3718efe9f4a4e6931846e15b8c021e6811a15d810207e80ea07981ee93682aa8d384960598ba62c385b23b885a91e6e4e69f48b5a30281fe06c81a61e6a426092a34e079c1e647f92129af92051e6cbda939a7d22d68c0a1e6881692981e620688ea4bc481b47291d69af91cd205e4e69f48022091838e23488a687a88151e6ea56a80a68a1c8ab1e970a42115bc5ca53a88ea5a1446f30082e6912a3e2))) (q (q (ReplayFast.packedGroup 6 0x47de1e63c08b1699b51f31de91eaaff81ba4db51eb9e487d71de822a1f787d620d883a129abfe128a73e30f8c5e005803617c955a8b1857b15e9d421539e3115edd22760857a6f451c70fc85da3ff8fc23cb8c2b6ab8c2aad451c33dd8f5d469e2e2176519f165a8013bdcc4291f457737485753b3c7f637481de3bd85763b3a609466c8ea11d916d465cbdeacf517703892b145cd082450922544dcd0e99e4f8b3e291c144bc7329584ad32868bca2b48ad62faa54a44b4fab431a8593e2c34e4664e9b219886e2978bd626c4d1b0d191d504ac12a4bc49af3a9a4fd258c7e68e8412b26b812a3a68d1a04a896203891764ac4e9b0d191b9346c12aa44896126bc12a258a912219a7822589192a458732a4e872a1b4812a4b092e24b38f8a47c925628a8d190cac45e87b412b2588a8204a8bfa2f691de309917104ad1de258a3623a691c60ca87e6a38812a026884631a8c46391804217c80221dea2c6ad3923504ac9620ca87e68d8812a1d0885504acc463158d2a258832a44d87e68e191c60108c6a8d885f2219802200c8faa04a818629c89ae509919684fa192813874ea51877a83f519734491f53eac9620ca9136471a8e21f9804231aa36217c8c6200fa95612c8fa944dcc623118d8a2928d8d3eacc4631a8e462588022a41a952a51839ea868842ad3857eac2a75a467432b315832a3118c064718c623758c6a0b98a82637a8e23918be6469432b471a8e2258a36230191c665d8c623158dd631a82e60088a8231180320268e523c0924e6378be63629136a55a93e0fa832a8b18faa11a82062518d2544dc09a23d92c2215878245f8a2a4658e6244d8bc64fe51c7258a3620088c6200f8c5631180322bda38688fa1e637587de0fa81ea47191e22d8809a048846a3c0a93e8b151e32bda3860b98c062a091e1471c2e63018a8247191e32f898dd471e9260b99292469cc463158d2a3188f023628fab15fa2693a6c04231a89628d885f230188660088c469e0a44a09b8faa1f9a91665d809a20d82be3f58e5218449632588e9a4b8a91a4644e9b258928a4698e9a4548b5e47195e5454c34e4544e9b46992f24a2896257a917a2cd88669e0811e47aa8ee341870647890ce42a8e8e3a68e423999259478e70aa1692ad469d28a258834e47891a646e51e348f95e5471c03e00c8c0609ba44a88f91c665d51cb2d3a661471c7f607a51a72d7a996a4e518709ba3fd258d2f231a8c46258928a3c59186391983e4a88d0e15fa1c1461cbe248ea90a46e516b09892dd258cbfa2a08bda258916a45cc2e6637516b258928a4b0916a4a792f64759242451908644283424ad91b29f4918545acc623158962375983e4b0916a47191e22898d0e369aa2a86591ca297915945ad28a258916a23a83424b091523438a2622f8bee2198b5a9e091964fea9623988a7a5d0516b30280e24a38342469a7d245c49634a8928a258916a4bc88ea47755f778a9bb61339f2545ac03aa478bdaaf98022010825699049634b088be00e8bda2fb803e00c95f648fabe6a4795fa07a87f6879825a45491864fe916a343896157ee23e9e48af63b5a5d157dc03a454834245655f306e81e557bc34e46c55eb0d391b9579c34a45655d77be9f92131a129574c1ba95555cf2f7a9092e1cb869b7a929062c2e2062523748d9cc2182861e71c517b219886e2f991794a4cc062a0929155fe1e65a9a23d45dd176a41484b1f8884950be8e67544fab09b8fa94d8ebea4d8a0027645363afa862e764522f0bea2f13eac03e00c922d3e8c4321039e613b2cfaa4538fa24218da61ef8eca27652932f998dd493cea64bf52431e48ec148fc28600f8032a5981ea88f4ec33a98da63b049af219886e2f989ad48ec34e4b85237730a8f6181861a76e5233118ac0148be44a88f87de07a51eb284a8da4a451e7357a7f1468c78a5a050935c18dae58d4c831399b5501acc82240806917fe0ce17fa069406c9926dd4f43116aabd366cd469f648172caaa4508ac7de08a93911f1db026a984ba6b846f322a830508ac22a1f7943e1f987de5a386f21e0942d1bcc7d61f7961908acf4209b87d61f787e61e0822a587961648ca23eaa2a29e8f58182583960a288961108acf4236687de1f9878208a968a39a8ea61f18bc62c888161bc9135205c7de490873295988151f1c7de8f5967908ac7de1f9968e3a9826e88f87c620d873208a944aaa447c73998d9a2ca87821bc87c62f191353d0cd9a1f587de1f9924e48b923e2caa3a68f3aa45366c7de427967125ec83e37147c709b87de88fa9161f19236959a56a205ea9208a47c72d6a39e93146f309ba3fe1f787c61bc881648d923a58f965e285897a59348171f1826e8ff87de28e8a2a58e47c709baa891bcc26e8ff87de9f48816595464f3d08fd5132c2e68e5422b1f787c6132822a0de836e479abe20db837a20da729132c7de1f987c6311803e0108c6a318802247a839e128a9a213291a21bc864e20d909299fa92e) (ReplayFast.packedGroup 6 0x2e4987a32698725f8905e62190ea704845a6038fe62a4987e26f899256d840a1889856619868a17c50eb05c9826417988661a9ae21829865417ca8629fa6c5326ca7e05c98268ae806a24c9dea6c78ba62e489ba1458d6501ac1726099b1e43a986a01a8cb26d3845e4dc98868ad8d7e87b804a5f884b61459872603987e2648c9a16fd05e3dc817d01ac1726099b1e617987a61d987a05c98265f08afa2b98d6661c895624085be6379376621806a60345bf61c97e26178ba62e4987e26f84f6576406b5f0817260990ea61a8d6661c8902617843a29f8a9201a95aa577905202684428b796de61585be30358771458e0a61f50eb05c98261b490ea6039ae21819865601d0a61538406486537311783a143aca7e2a28b022b9807e0b582553c9ccea32c8d292a0ccd6ad4437f2eba55105cdbc261a81727049c0105cd85e05c98760df8e02620437f05c98760df8e1261e437f5f0817261d80561079a9a3f18f5629f8cde71c8a820dc801e615809603788e623f9cc661c41735f080561079a9a3ef8ffa3f18f563eea2de0df88e6706987a05c980602480d63c99c566154f270a49c0612d9bc261a854a0eb85da19890e905cd7c20df8f2623980561079a9a3f18f6e05c9c0612d89f6299897e05f97e13c9d7c20df9c1a61e88e670b98810dfd7c2015841e6a68fc63d59c066f0986a0df9bf6601852203780966159cc23c9987905cd7c261781724dc987a7069cb1730d85e701837e148a5ee37f9881706dc060df9c1a1485cb35f08056617841e6a68fc63d58f6e70184b65f89c77037986f00281694dcd85e05c80561079a9a3f18f563eea2de7019bc261a837e2ea8b922b99c766fd980672c988242998561148cea02e83e60f88696789986e7308a62146a04a4d687924dc5cc370b985d72cc41e0159a9a3f18f566fd98066f0986a72c985602580dd72cc4524a45c77239985e70b9882337a08671cdc060df8521715dbc261a845234d5c2f015841e6a68fba8b79bc261a90a6615845233aa36e37d987d429c54e4294173015841e6a68fc63db8fba8b79c0612d8ba629f8b9261d8e1261e9c2e23988fe61c8cae229897e26e97e282181723348cea337800a615988215383b570bdbc261a80561079a9a3f18f566fd80de6018096615845233a92928c5988237c987d706ca7e239890261c89a287a4e533308e516a6dc0612d9a9a6ab5c1329f8a8a702c2b649b5c07617871e13997e12a0ca862a08ca697d5c032eb8b920c15bf702480dd6f0ca8618c8602603a2aa6195b4f32aabb16c7cbae2e4830d6b8ca862a285f56a6cc7a327abb26215a832b9aae5691cf6205b5a0b3f68f7e06559fb12f9b6d67cc4b61318f9669e59cf67399f26b684da6c159f314184de7a959cf6c69eba1359f8566ce67ea3584c27b959ab99f9f6565fd97e13984f61309d5565fd9766ae84ba6bc597713184ea6a6584313984f661058e38af8e928dd42ab18d82a9637ccb6aec58af30e8c3e37658ab29faaa9628cbe695e589f4f18a364f349872619b8e85e898e86151bf23f91bd60fcba627f4987261a1a62629bb5261c9862649b9d4d8d362764abe94d8dda64d842db0b687f95f2cd4a159814aa04a2d212457c71aa859aad657af17293895d0e9ee6c347c71f1974275984c2753574313984ce7a8573308ba4c15c1c22a912516745b85ca45956a7240888159ecb166914e770938e75598c05a9f7501f01b901d594c04ea0c48f316988f12f3c50a47c40e72f380e5428c276428517b139abc9222d17a22252df2a292dd4accca24ac525b131925943bc50e43b527f167927d590cd528de563f1a185ed1e6c0ce1e6413701d813558ec452a245637388996d587c59237956177158129583e8fa04a4f4301d8f41582c512a3c5603058a8a557ee45a04a4c4f1618d42313a7f1579cbf2a6a4f8f2d08f8d509cd6a63853332caa3ad4bdc466a7e52df2c0a9d94b0cbce98952b71c1a9854acc06e22143d70f586c94abc26e9e699f122dcbe62f888b5407cca2407835d4a7cb5a3c552931689f294a3cc966ab525b14f814ea1748f33b888f1089c2268835257186862278d52379779ffd42eca6aa438a71104ddb213d9aa5103c40e104a41610d843266c441310399aa792843a79d440f1038412101840a682441310399ce1059f61103c402104840e677491742e891676b84021049d7942ed0ba4cc841a10a9e5542edd26748843674e49170fc83fe24547d73018bbe2c0833115ee4be1de90ba1f583ee47c925a48d857a20e925515ed0ba215822a1f7abfe9cf955a15e525b20da362912a76d495d2265eb84ad493e7124c752270dd801600f815625750bb0dd90ba12884ae1f78c5e47ddcfa17d50bb009801600d803e42e85e947cc39a8a58c3e00584ad47aebfe12882f60cd47d71dea28e1f591ea055abee47c9226aff8376077812a49a809a47d8855490da1265f860667e523f6a19a8e1829a8148ecc969fa522730182e68798bda2c08bbd)) (q (ReplayFast.packedGroup 6 0x3c7c11ea4c46473a997b10fdc3f6245462b18a86469804b7b28381292ddcb7a2dd459b1668d413b0c52e1468e9eace4b772dda3c12b6c6a61a88f1d26bcbd22d2a5c232b91291f2cd9e294abda917a4e226b97525ef97765e487ca52b8b423b096ce39a8ad93b0ebda5efa45e5dd8d9e2949792938975244290864518ec2559910294096853b0cd9e93897522949792af697be9179776442908645187be3b047cb26babda5efa45e5dd8d9e294979293897527e9960e9c58b4a4ab95661f2abd65b34b3f2cf979a36b968d2cfcdaaa144adb09895e5275e68a638aabea9749af938a45e7e98bd2af6960e3678a529c58b4a30289ae275977a2b694b642780e255a4adbaf6a45e9388b4a2f4a7163678a525839fa626b89d65de8c0a03892b255a49d73438b3e2849ff624287125b48892767926a45c966526bcd9e2948a12af6a45e9388c0a5d597365cf8da626b8966a5f91462b690863c689d65aa81829e880e254c5ff73438b3e24296d24ab9492aab94957e9cc4a9c191294abd2ae20fa6a55b4d5425a2eaae55255ff2d2ab1e3a791294accbdaa5582e60c3a3621db877a4ac96d25a295fe1b787aa170a8bd4acc71e5b5968e09885de1ea848687da3da1d84fcb3f292b1184c37a0db86117e8da2e777842e8475f9772b9f6e1889f3150cd2b61c086fe50c5f8f2edab997d8d2b68785f3b7ff9e361079a5d0aadf3a76684ea0aa5f3b180860a9d5471b1c6a016768863681c5d9b6a89d6213d9d9934ccc4234c5f2b1cca5691c6c71a76f861e8365ef79c9a721624c7c66249cb17b9e84aa0e81fd624c60218298917a2cb962e7816555cd5727be84ee6be557313084be6dd44031009e8a14e9e45100c5361519f050fdc4027b9a8660fd9f720fc9e7d0fdc3f655c440376f9d8a10c8402668a8667505ee77b99a1610699e97b9c4269785ecb21a886e27f81296d0db427b29b0213c9b517b2c50613b9f656d0df566d084f681e5ae76b99eca13884ee6b15ae76dd9dde1399f9167eeaba53987ba55859cf6739ae67b984c267e5ee76b99ef613b9af16b9c4f213d84c66b95ebf3148e7ea8d5eb78a5807607f5d8f7cc9d8e13aa0097aae5722575ea70e085ce7595ea309d911a0efa4361b2821e91c597f8a5a53274847b765f87b579dc4c272a9cba1829cad728c076111a295726c4f67a75c977259c9a7ba86227b15c977259ca21819ed9725c63a1829c9572dc60a6bd5a7b72484f669e5af77af9af613d9f216a2da8a13084de72d5a8b69f84c66a25e5f3e58c428aa5e5712984a230fa2c966cdda6adda2c566ad9b266a58cb80fa08a182a15512ec4ba1399af9426dd8a7b084ce6c947b71ed98ca1409099632da9e1349ad9624dac21309d59620de5662497dd556d55a6209c85626c4ea6cd86026d4589362484ea632860263a589362686026245e57a259e56611d84613d9831795c60214098c978ade2a60e5e4b7929e5672b861a7cc5e5718c860272a5e4b759a7be71a5e2b6129ae260dc60a60d5e276b19d8a1309d5d625c4f66255de71049d6576cc4f676c5dafaed9ce3738863618e9c85738dce21929dbd769cc3e310a4aa12b5d93177a045761df5a7e9860a7ce5d83112a2b5755c0768a55d5317b85ea317803612b52c325992c1751e74e13a84e66ed50a31f690a13beceaa3888ef933fccfea0f5cc79c58dc609542f72f78c060bd896e7318bbe360ab29572cc525725d3b03895c5749c07e8aa8c423f55d2304082c573dcbb23b98a0d737cf063085cc72f7a5b93aecb6e3ae54fb1cca73a0b1544f09b82c939dc22a8e847b765f9d7e7ae84ce6c647a31e3878653e471b180860a78d4717665ab8d093c24e39d87aa1ed94f11b9c7a21c687161b9944d72cdcb27319f4e1809d85731c6361829d61730dafe1829b2172cdf6e759861e7cc564b7d09f5e1829fd1537ce2a58f542b0a187ea95d512ba4a912a915520b482942a0d383424d1542b4ed83464cd41eb16580a627d81fa07a47a7324806621f41eb05581e91e8c7a250a871a50c47a31e895821be959d1e8c6ea1c695891e7c79e1e887a6537479f592879e54d4fcf0358fcea045a476918f49722cc8a10b9aad71cc04e80e5c572f786bd70bc69a2c64ef304a8dde3bc8dd5706c44a4a45c0732f85163e55c0316181fd6f0ceaa3aba36a5ae5a9b83aa0321d69ef9621c2b6413588376f8606768587fa9caaf106bc26e06ba48561ee166823884283950631c9906161dc71208c8e427374caf32b8caa8dd58731b796cd61acb362c897a9619e3f20b2585f2d4a3290e8c07e0e8585732f9c890cfc28606e833d609c58eaff580f24ca4e95f8cba629f8b9277aa2ba24b89b95f0c58aa0f4a831028a8149fc44249f56df102a42a2a055df164850a9cf55db15292190ecc5460ec43eb33d859e0fa55b7111a83d56acc329f650eb07b8d4ba098fed326c542a0341ef150a81d05cc54235281ed01ac172609806a48c8172609806a01d985e2e98a8629f8a8a) (ReplayFast.packedGroup 6 0x2798aa9b08aca83e84b66dd8066051816a4708191028c0a296c822a0a046f74f88a3262740a336a822a1bda10e4ed912e077a55614c89c60b980a228c93e11bdc22a36a8a76239918621881de955a5b214c89c60b980a3711990664383360cb93fe1e0825a99c931e2d194064e6a96245090aa8e48ae202886f5218c1de955a5b25a4946250e971d1bdc2621be88ca1bd86823428861461cdaa08a82e644b82860cb946e4e2512f1ffa0ea468912e1ee962936ac22a0b98ece0a0d71a5eb9f9108ac282a55822a8f18b77378a12e0fac3ea36aa2690fad78e36b968108ac282a5594ca8d882e606faa829e496160fa8a4e08a867f4b99772692a6c255ea0f90fac1beaa28b122808b968d7428351f8b768d8a3c60a0a10e493949a50142838f182e619fa362501822a83a87ba461422b08a8daa84b89f6711832e0a083ea7a1854a7e4549b50e9399461c7b2584512f5b287aa5a04b778d882e6642a44a5c1826e25887de500aa8a378a12e2dda10e44b977236c975944bca1e36a978d2ddc26e2998b5e461912e2dd547f29ba10e91893e151be61a84b8daa501474751b947d1b9c6e61d1a08151ed48a526947955ed7a621d974d544c87653853174c880e24c5534b4ce8d0e4d2549f80b9709523c73e82051c73578fe269384b13e9e26e2ef413704d8fa604d8dc634f4fa7371955d248c8ea5ed429b77aa0fa019899243aa12904dc29a2488fa604d955d3e9c9220a6813634fd76e03897b52b2cd968b4a12904de716928a5d22bc813634fa12aacda8c22b28fa632f95792b2eb363e991c524fca768434923248893e5578aca9c5a6c283e9542523901b406a129523e716abf8db684c493f24f892223a83425238b6524fc92224f9512545493f24895125bc80e25c5492324884774d3834211d9321248d20a9c58922928a6c256b49234eba716928a6c283e80e2248429b0a6893e5698aca544949e8e2954255a95325a29565527c8ea0d0948f2b2a7169b0a0fa51f948e21d949d544caca9c5a6c25b9a0fa23a95115b9caca9c5a6c283e96e65bd88765c355af544a0f9569c29a9c5a4a29b0a5ce83e557b847813a34e9fa274e51c7569a11d24fc29a47181377e4885a1f2809a2b28bda9748c2224fa11e34e95a603895c610e84221029a2e77781367a151c70a68d3e84a9f929c58fa6928a6c2acd813a8479a2e34e95a647e843a03895ad34fe7163e9a4a29b08d3683ea11e40695a50a6c29a8b28d962149f9212d880eaa49b7655e853247196c232f90ea7be8d8a87b800634f83ee85751c714c9b767e484b6777851a018858e1609c464719e8555ec85a2149f92365880a1c98696adb944a7a1a11e711840a15295798b2c29a84aa2ca8b450df3f890dd8b4d2ae5db62cb7e4a12aa4f865aaa4807e8b250eb36584b65b08cbe7bea7b605290ea84b62c38b081ed8b2d3728a8ce0a847429b52a829a5575a073109a058a4cd6e3ac6283489ab89544d512542627b1019d4189acda65975db31399db17fddd568a5807e0b14e7f12d9ff50f5ce7e0f5624f4fc89124f5624754c8912552621b35e9491882e65652b613f1809afd6aedaba1879b357fdddd29b88e9e8a456273f5852d2afcb5284f8abd45ccb5a5fa80cea57822e502a7d2939a8d25dd97527fd95c52fccdaa36996252ddcc0608a87de20fa7ae7e49e8615285361539c467be919e84b49133988da624488be2dd49133988bf2343917222f891186dcdd627d85a9865c5027fc564f172964d82ec3ca11c53831e19381599ca7eae4a9fe2c6510f599910d3cfc74a4a486c91bbc6ee3cfa0b94e3d38e4ee50973a990957b2deca8a8543320394311b9c80e1b9597713d99755a9cc865a9567b2c096794acc7da4ac5c8b0159c891e9c9921e9433f1fa833d85ec0baad8517b3229179855cbde9944ecb3a98ec9850cbfea6c50971ec9095468c79246851cf32d91cd15bc23215b447711d930184fce2a61760e732ba09582acdf68564b873598b85826c7f636f586709ba35a61946eb52b86ea5b35bc321a886e2de4dbf6f08dbd358e26e358537f38e968d3b1cdb24dfa7cd2b4cdb22b48ec5812ca7e3a7a30980fe306363541f1c0941d80ecda6423603304a955180bc87683e601709c80ea0b55ddb1fa9dd9800cf7e063566740590265995ff7345a6c92dfcb7e1da5eab361a809767cd7a5dd538f172938d638ccba2544117045847115dc7f615d9cfa04a9ea915dc7f615d81de2c583395e6c512ab352ab2bc8af64aa578355c9f915b4c02a09aa5d54aad2aa3bb41d731481d552ec5ca17594b95a3cdd204aa3694e0c78a4e0566719d85361d8565b72fa2fa7d455e71e194fd44ec5ca4e041d73178ddd072c1ca0758045303e2de3034c132fb8e661be8d0e289a3be22f910e45a907a99149fb1fc828639e8c02295838a44e833a2eb8bba27ea31e3048b1949ad26a378a1c54acc72a8cd52af35e871d49ad7823698daa5965147a9b8a6d44acdfa7e05087343a64d)))) (q (q (q (ReplayFast.packedGroup 6 0x8db88e621f8c2e1e994a67be48c30159a2e7e4807a25fa12a6dd804e13d817e3d98f5e3db8f4e8ac90022629efa2308e0e843498b13d8d461e9a2a1230c4f637da12e8a8875f3dd804e337867e7118092051875e7a1840615280d61768342063475f3378cb2881844a8858d2d015da2e7e4807a25f9dde015841e1d79b766b98ae283e817e2688f668438fc245ea7ea8478c9e84c88c2260ce02590a12d230c9a284388667e4ab82380a12e3379eaa38a9a52480475f68b9f92777841e015807a25fa12a13a928e3f18f6e05f9b751a9c05623040df32489e1028c6a62c6407b1d7a0fa028a78a847807a24ca10e3849f91028c75e83e898a26080867e4ab6655c9b7601e898a1d7a0fa2608086ad99efa0529a2e7e4804e23980a2843892e847816a0378f65028c98a260875e83e80867e48a1e0288ca3384a11d287c3ee3f940a368b9b761d7a0fa2608086013898a01e88e60288a1e3d98f4e88e80963f9844a7a14a1f28d817d260db7668b804e1d7a0fa2628cba01e88e67779f926b9841e2609dde6ab8c9e84c9a3a4808e2a89c83122f88e55263d9be8979bf5262c75e83e807a84a898a24ca78a287a10d262e12a1d7a0fa01e9f92262a10e24ba2a1262da2e6dd807a1d7a0fa84a898a7e484f63289c46332808622d9dea0db804e21988e6263817e3d98f4e3f58d660fb852688e8156023aa328ab4d4312d8d65328c75e83e8cca0219b76013807a23999be3d98f4eafc83ee3f5498b68b804e2399dde1409f92107923a260cfc63db8f5671d475f01e9b763508ca201d9f92468a12a406807a35088e63289b767e491a284a898a251a11e28480a230296c27be9186321814a23889822f28066641990e66f853e3d98f5e3cb905a8ac8a82220849207b9e86a168d4e84b844633da83e431859e40c875e83a498b7e49b7684390ea262806644b817e30b8c863d7a11e8ac9c821e99ef9468c8e616f4ca33509b76019807a23980a23029dde3289f926b9912e8438946847917a3f18f6e66f918737f9c4684b81fa986512f019898a97a817d238c066238887d43ad6c25e040df10e8f4e37f80de6fda12e0259c4697b9e85350db7601e9f922399a2e44b85be84a806643a47a7052a7da1249e8614c853e33a844a3509c4516fc06613d899216f87a544bdb767e480667779ae6107835e3fc8fc6002a8252b2c07e0c048c3a0b9c89064c98a9fb407b6dd9f920648aca83ea2be93a807a9e29dde6b9aa02847806245e8fc63db99be2309c4684381fa942501b12daac539ac1462a0809e6824dab07e813135bdefa05281ed342cd0a7774acb2b29b7601981927e490ea6dd80667e480a23029dde6b98d0a3f18f6e66f9c46230a7b284348c3230817d342c35e45e83ee0fca11e7a18ca68ed4acb84a9f920648df684b893e8a88873337887124fdb767e4a12a13d88cb14b871d21cc46291b4193064a0fa2b29a2e7e4819283ea2be777841e6b988662329b76013a12a14b923a3f18f6e66f816a71181420529efa0c0a6c20dd8082090955212841936dd9f9268b893e064a12a843804e0288c0a29989c621c96c27be9572052816a3d7a2b23dd81ee84b89f6711809214f819521cc8726dd9a2e0139f927779ae61078ca26ab8fc63db8f5605a800a05280de7be91fa357a1d28474ae36dd804e7e49dde6b9841e328a71a05f4193843804e0288c0a13d899205f8f663d7905a3d38f762258df6847a12e29989c627d9c460248146064819614c854a1549e8683a963a82084320d1965124fe64a232da2e0288c0a232893e6dd91be2b848c728d88c5232db7602888ca84a4b772e5a72d2d0cc7e264935d2c5c4b63654ae383e8acb87a83169764a1f381a11d232cc0a29da10e26388c728e93c5230c98e262a12a47fa0f9218cd8a87498e11f3c706507474754187ce5bb46e71d194111add69258a83aa566468394c830119fc9f6964438b742959a17196290d5cc3e87b429ba58914e412a3ed0a0c1ba1fda66904dd01a83e40a304d82e694680a108acd6eb0440a304d822a028947e0a0829a2dd833f06e82050a6d47e56ca10e0a69f92172964e287965d0cdd72e5ce8a325d6429b95696f10a0c1360b980a251f82820cf838a2dd42830288a6604d947e532812a08a82e60a0957e2dd827a06e99160c381fe2b2810a01184967a24283028813651f82e656c83366dd830e7e48be22b28282593829a4014337028947e04d8a6608a831a955828223986e60fb812268b83360a8948d0cde6d20d5428308a9719028c1360b980a2aa281be2c49a42280813602881be0b983361e09c46aa2827a0a1826e09694ca271822a0c699066438a4e0a0912e14c86b619f88622328b428379f92175868253292624979586692830207f8106095468339aa3a6450a3922b8868223088c6ad4921206748cb50e96a1218d1ae46a9a4a9b0947a83e467f4ba867d1add6f249d927a5b89a4a9b0949d0a0ca4e7118b162c489c66449cf61ad8eea7a189e6) (ReplayFast.packedGroup 6 0xb5827208f82461de93c68cb81feac0871e66a8156a2753c70b1824a2d697ea2f0936907cc47e11a892e33a81f14ebc7b253c514f0b98306532a35a1ba504b0a187fd1bae04aa8c836e0dd852115dc5762038ed915dd42615d876e4f1a47a5b386ea1e1940a939a58656c97525e4968622f8a261728dae20c903641e89da84681825dd8a5e4d7470350393ae453904a1c094614ebe5028e993ad518c7921db8832966a96650e93a1509d42615d9389509c57652b51271a79c2d420d6aa5ab96b24229619410e4e6302949250993fd15dc80e3c18bda410870651888920b9a47a15da4e6532a58656c812a0c189d2068dfa606849d32598e661db830608b89ae9489126412878620c85ca595a69e59c49af5cda69e5d149675aa96ae9af96bd15dc80e224a47a1cf82e61c194622f6896615d89ae0c1a2fa4f593a234385de801457791e876e98c918a4e88576399826287e878696690168e3496791e93e64e8aa864fe48931c18bda203847693988ea550953228ca6be5558b4a8c38892552908225988be274546330294924ff9326939942796195b25209496422943d4ffd4920389421410d3c61c18bd61db93fe2d2a32e50982e690b8d9e963830628482524f5918a4fc8d0e15d90424e454274ff8b4a8cb84754ffc80e4f187062f593fe0b9a47a0c1873e8be94124dace4e4e88f864da541f393a65698ea0114ffd3fe0d0934e504ca5e08253ff508abae4c953c72038f0548acea648a4f833e0951d4ebd3a2a5993914e6d482528a412524538b0d095654decbda8798af6306535f2f6a4d230653170d0934d4bad3164c052e7240a1754a4dbe669b8502714528f28d93ad498d21a0ed4b2f39e8b2d42bd0ae49840a31a880a149ec05a5a949cb33d837237489c940ccdd204a837640c52773008ee6509527332f8d89088c22217a526383f9a22240a0ed0cdd72a0cd525f01d8fd5493c4c26d9523b0b98801484c02698a520300685e947fea9249ca39547eccf6162a32122bc8ae75a99d210b9f81479c44a2518076a9d4d0b30e8c3e34283e1470ccde27d98a5430c0aa43051bf01daabd46bc09688e51ab2e6a511468ccde62951872f9aa1e37947a731a886e5a387a543cc63684250af42ba0f22419a1d43ac14a23850af23e88fe689470b4ad94321c29465429d8aa39550331648dbd3fad2ae5d94fc726488e13abc90216f4a3f28f8d25129c4b61294dab35988d135be23e4824d4f30190ad34be4d688f492b24a89422c64d0b00984a9328d8aa3934c9f389a29105dc08626f400705d800605f4aff2bf8baa3ba4c333aba3825ae83ce0f187f930ac7eeabb4b7b2f68dc60c0830e9c58ae30ba8255206e2b2206498396d8ee924fc4ea84448af22b998e10e9dcd22bc4221079a25225c58258e486b1a2a2551e9c86a2de44cf23988ad01ec4ce01e445701e98d20d741eb35184de3fa417b057a39501ec0625f340577e4817a8438ca22609ae67779f92015a11e01e897e2254057777893e07a805612d9641015df9201e805624f81ea1159e860fc897e1e99efa6dd806205f8f663d78fc28ac9aae287cc2e9f644573378ca63548372115a372a0f929288589c91e9c1ea0159f9201e897e6dd806205f8f663f08f2e4679c461e99e860fc8c291e9ccde11597c107ac17a8439f92380a12d05ec0561e9893e01d901a24f87a632f805601d807a6dd89a283e80667e4897e287a12e35488728478c8607a9efa052817a2388f662398f2e2b89e862a09c4607e89f694294d629c4ae301d836e02b844633da83e04c859e2918ef107ac0561e98a1e84b8872847893e32f807601e9b76268a0fa0199f9214381ea0e79c4611199be5b79e85287c93e1e9805601e9b76268a0fa0199f9225f81727be9c8237fa11d05cc14a05c47a724f807a6b99dde6dd89a283e80667e4897e28787a68474a1f24f807a6b99b76268a0fa01980567e4897e25190f2342493f7e4a12a24fa2a1262c4b68a5493f24f898348c8055230c0a636a48732518871225db7601887a743c91791d7c2b66cb40577e4807a25f9a2e01588c21d784b61e9a10e6dd95723578896847843a2418982711a6769fca12e7a1854e71c49830138146691abf1225da2e7e48056230875e12d87a6260a10d1e9c4b632f836e01e897e268a0fa6dd95720168d5e1e9a12e99d9c46024814605b8f663d7905a3dd88968478a1e3379e8615281962718ef21648ddd1e9cd5e37fa37a847475f230805668b9f921d7a10e1e98ca121fc4424a447a701e80562309f9268b875e6dd804e25f817e3d98f2e3d7a2b221f898a7be87a630c8a1e7a1809610185360ed4a1f3378d5232f836e706844a8dca21637789cb1678ef1262c8c243b805521fdb7668b9f9284b90a67a18d6e84ba10e14391e67118202a9389ca4de475f01e897e268a0fa6dd805a05f8f663d78f6e3cb905a3d3a2b24008896847887e7a1809610190a684b875e7be87a614d8c320ed487f6dd89a283e897e33a844a)) (q (ReplayFast.packedGroup 6 0x22aa47a00b969a2d586fa3998c1a24caaa65c4a8cea4a822e38f87cd007c12e02a817e0b5a4e69178a5e3a6801e01ca51e9398bda73796ea5c49722044970222f8d0e29ea47a2fb916a5a642d704b80aa4ef412f02a891204b82d63b68add0b5c12e244817e1b289ae0b58caf41094ad2b7d422aeb94ad09ec2e609ea23d1f3c2622d18db104bc3420a4891205f812e1f386eb9398bda033956654c8d0e1ba95429af8a325558b4a8c3a696552822e3e38f3a2b7a3bd1bad566939953234391de0338a5e917801e36d822e01c8e8e9478f3a289954904bc29226b8912961812a532817e04b82e69398bda02a80ce2fe8f0656ca47a3b5873eaf0877e0c1822e8be8cae2d295fe1ba98aa453816209685228afa92a38f8dda5a196ce17785ca7cc4ddb2d1908236cc2a68c6a5ad32bc292af089d25d497925dd96865ea8dae48849af244a58605f812e93980aa9178a5e4d781ba73c8f06393a47a1cfabc226b97525e4968628985ca7d749af32b85ca26b960682c4caf7db9f6a5818daeaa749af1728e02581a0d1007e4920078bb600498a1244c2d600e891211d49474ff94ad244c2d600e93260b5817e00ea47aaf080ce4e8940a09887862d1a1f6460a99e408401f9248bb6927801e62846cb93181fa9554647125a9e515be87a16d42d702a8f0509ec30609e926d07cce623ad870626b939a07c86465df96723b1976507cce6207caaa60688db25d741f3aa9965500bc2e600b8032458402f0b99162484801200b80a634b41a32d18e6215b8e423ae40ab3bf884220e817e02a97be06894b6503a4e61f2812e5d597b2393956a9af966e61d977a5b580729a886c28cb41a35ef8c0a931a44a55a80e25de8a5e503413b7fb84e66ec40ab1de884220e817e02aa4e61f28e4e04b871e04e81f251d8dda1c4946e1db8e42068987907cc13a1de871e05f883a02a812e939884204681022d6a4c69f49a3265f88c259d8a12294ab020b592920c7a24504ec77a1c7817e20e80aa04b87ca9398efe210876e5d497aa55982e21ef90965b3917252b825e04eab0293a9776767979d04ec7be93997522f68a5e1b282065e481822898ec904be79207e9379036c0729a840ab1de8efe210883a05f8c0a1c780da502813aac0812e39381f28d8a1e64de80aa0888946197aa6a507943a996465f1c48fad07cd3fe4fe8712390a942068c65e7db413b2f68bfa90b81a204e93f9068e42e02a8a8e0688e4e9069875068cb2a2a3a42e32b81f1036c84220e8c0a912940a06880da923976615dc0e255540db9318a122d6a42e036a58e5d189125df41a3502a4c6284883a9128efe210817e3028a8e39381a2ac08e4215d8126251aa6a1c38f8356e80e253345773908b2a15d9542078953115dc0e22428d0e5cd41a32d6a42e96381a104bcbda2fe8a7e2d28d9e2e1812e239893255ba92a8c0ab1a1c587b504ecb4a2e1812d02acbda0b9a1e602a916104bd0e229f813a04ba53602aa0e50b5e1467e68d7a17395b907cd482519922905fc2d607c817e15d8f063b6835a91e8111396d7265c496ea5c0a03a5be48ab3e097210b5d09207cc17e20e8efe1de82d61f29412ac081f222a496755a80e25de41f350486d230289669e981f21c493fd259d412939896522ad7be504a4e61b48e5a9e981f252b97525dd871e5ea956635e88761ef997a22aa139396c6d2396987252b4e5b5048e4e2d68bc25dd871e5b38d7a1ec98c90b5c83a05f82d650287121b48c0a396a7a607c93fd396c6e24e849671b889650b5c77a3bf817e0b5871250242d71b482d64c94caf90b8cae9e9932251d94b6376d4828a994211b2cbfa9638e5a2b98aee2bc8af61b0a24a1b28d6233d85a23764caf32b93213ebc6e25144caf1b893090b5e42e2f68bfa2d6a4c6a6d82c60b5a58e0be82462c0812a32ba28e266896e27a836e1ed915d32bcbbea6088b280f89bd0d6d44287841f32d6a5a1068e24e503417f51ea4e607c857605f8b4aa38a45e04482e653281a292e417f51ea4e632b803a07c8bda15d8c0a35c8e4e51f831a0b9a47a1cf9a120d68fae3d8948e1bc877e82784b60169b5605a817e264814a83285127ba548f25f877e6d584b6001547f15d81f2044947b07c909315d93bd1eec7be1ee94d92fccbf24245463a609f45509c5869b953c705585867c04c83320a86a5a753af47a93c13b2c2e23b283214cdd00217651eb1ef933532bc1f23c14c831ef93ad07cc83a2108efe1de8c821f28b8607c871e7a9936d07ccb863678b4a29f8bda2fe81f211f8caea4a8e4a8c0ab1a9709a061c588e666a956d320c77a5098c82a55937a47a8a5eac099aa1c74c834f194269398e4e518947632097b251bd5568a99745320c77a1c7a4e61db8e4261e9f6e19797569af94125de465f390876ea749112402946608c8c8219754671ef9421518c77a1c795665ef87bea2f820a6d18a5e13dab0282254271db94268d8a1e60889369509ce4e3e1987a50387be4d353c70b18b5a) (ReplayFast.packedGroup 6 0x2d18c0a1de934e0388d124f9890a8e5ab0e50343db0f682622cac72a4c943db3719401098c3da2ca826236b87ca9994daf50282632ca83da1de8262aa4ac0a1f2ab82090874230494fe0f682621de8b2ab0287caae0aa920908742084c212304c3163ae8b463a6955e477a9924b2a78607f94ea96087aa552a6aa36b902230490d654ca6fa22295413a6c3469b692e23a64ebb50891ba9b68e9b4b2a401098d3a22ca8e9a3ae8262af68f1a5034ebb0f694222caabda0f6aac93a6d40237183da4c94b2b0f6a76d03ccbe629680f11f0d33254c43db1deaa661cc877a1b483da2f6803aa8787c2aa4abde583ab8208f82b6ad5815a07f84b20d590051f0d40a1f0a9f253f96be5b58b2a24247c31f08db6555956a2caa0411f0c26659b8f1a5ec43db1cc877a3a68e6eaa4abdeae0822e08f82b6ad58d6207f820a05581820f68a123ae96ce57195664bc87c205696853aee2225afa6da5554e9b5ed8e8f5b1955e59b97a139bd40a4e8934e59b93f9184e706184464f480864d1d5e0461d59f05396eada17b410b04281fe0828a4ea2d43fb39b8e5a0fea27939bce5a66883f266d4e5b67a83fa762452f268852d34fcd3e5574ddb195ab5601f8519371c3464d347c31f083aa7934db33d699d11e9c12a07087a50f5c3d64474da713d9f7d1e9cc461e942f30bc9865259cdee7f342f309b8c060bca4b60cb85ee06f8c5238c8965358d44a07f4ce32bc8e6e8ca4caf29f9c55320c6d2a6b4c270e394d1308ca2a28e9471305ca3a44d4bf71e491e92fbc44a3c94adf16492751c2c3ee1c241731308171273cb26273490f13d890d29ee482603435baf0835929ac59647040cb0a280c9290c01e3c5484f007884d27ecc2aae849d32c2967926bc01e0c049972f495fd0bdca7e0bd49672a296d1244c72e7a8490f67c997523bdae235848ab1059c71224c1de04aa5711f3e6e2ae29dd11eed1c614646f30d194fd1bae2922ef46cb0d0953915edd469d3a1966c944bb42684ba78944771e487b90b5dafa1409d5d0a0e23e412a791097d39207793f1096c6ca0a08129062cbe61afa20104bc34e50840e70079209034c4c27c940ab42c8579007c12e1de871e034812e1de825a36580aaaf68e4e007a4a2371818a0b5825e525948252880e652b425f00780aa04b877aaf68e4e0968d96034818a0979d9e87242d79748af22f6a38a98382d64e48d7a1219f21097c01e04ba4a24948c0a02aabda3098a1203480e2555934e54c95668e28d0e08c9a1a552418baf68dc63e1a20aaf68d7a8e29252284a4a206297525ea86f25e4418b309abdaa638db5034c0aa04babda09697660079252284a5d22bd8c269288dc65dd954252497364f9871208c8e422fd825e343a38a23b975e399818a3e396ae59580d241895b90b5c4a2aefa261039cd0e03942833748c2904bc2d65c8825a02a801e371812e11d82821f382d70a0825a30288aa0078dc61c180aa04b84760968cae0a088ea1ba88910a0c01e04b84768e2a4e62f680aa09682e60a0830608b82d65d497925dd97aa5a18dae42342d7007812e02a8dc6a238e4e0b587060078dc604b847602a825a32b801e02a8282a2382e69398bda09689d111dc90e4ef801e3718475243d40a2f6825a02a801ea2392529288a6a97492aa2b98af688fa1423aa85ee371873e393890e0b5cd720b5490f1c193691f3d38a32b41f36c981f27fc470368f99622649a5907cc9927f040ab007825a02a81f29c5a38a93997be1f387025ea47cf37194ad1c0d77608c979280e975107cd40a02ac0aa07c46f308c92c102ac01e9c58e4e9748af61dea4a2371825a30286f28e2ab021c080aa5d5a6be5de47035d980e24aba1ca36d981e49a40ab9c58e4e398871e02aaaa6390a21a87240ab52480aa5d746f34fe940e39893e6aa9932507cc01e9c581f20968c0a25981f20078dc60968c0a1bca4e623a811251d870636d91211bcd2ea4c593bd07cc2e62f6801e974830608b8b560968b4a07c977a5c987065ec93325d541f30b98bda007a5d21bc830608ba38a2d58b4a0968e5a1bc82e62f6801e9748af60cb830608b81ba8e283321e08b562d28dc609681f11bcc01e97482e62d5825a2f68b4a1bc8e4e3e1a5ce86346fb0a5890d096c01e2f5a41e00789962f5801e305825a3088a122909326007a7163e193fa9748af61be940a4d393d64fc8bf60978d0e1c4823202a818a3e388ee50393920348e664db90624e846fb007a7169748af68d882e60cca23e5da87de40385ea50287124da425b4ef932611d801e9748b4a49486fa27e8e4e3e182591bec7024c546cb1fb8dbd0b5e76e0d6a0d9096c73eaf0a0d9068d502320412f007a71502ac71236981a1007c0aa04b801e338946905fca5285b401f007812e2f680aa05f80ce5be82d693996ea28c86ca2d2a30e4388d9e933970207e822e5c88112343871288f825a3e346cb5bea4e65ba97129af97210b5c12e02a801e5be82922f6817e0338c0a5c88f06))) (q (q (ReplayFast.packedGroup 6 0x2778b822df465f4288f01196d03641190264358bea2dc8b6e1da46135329a49171c01ea99451f2f6801e8d744272f6801e95f426309882650ead5d612f84f27c94323092a65d0a3c2727f19fda37c9fdd09cc2723818dfa7fa42732599fc9099e8fe3808e0e86c426337f8e12868421b1a283f9084c5067fc41f71379ec104fcbde32b88ee377410b32ca27503cde7a7db83f2101840a76e9a1248ca0bd02cc77a03c80b221187e621682e6a5240f752a97ba50e96c5033c1c280c40b303380b2999810a03d80f2211885a3c087e21f680b2ae0aa92af7a91608f813e07d811a3af820a9608a6507de2fa7b996ce5a19e66571413f03daa9203c88462168f021f6824aa45abde1f880b21e0ab822f984268e5aa1e8ec8ebe0b789ea99281822c797b6559ab422fa90c63e6832209996cd042c0f603c88462168f023b787e21f68c02aa48a9e04281f69228e96147410b03d80f221187e2042885a3b787da300ab82aa48a7eb02813d07ddb1e922828e0ea40b302c80cf03c80f6aa4ab822168efe5838bda0c38bb62ee80ce086a4e61f28846095807e01c865a5048d62acd847d033cbda2d6a3b2aa540b309c80f603c88462168f023b78ee21f887da300aa92ae09b1e0338316b02824204f80b207d8c1253f41f703daa9203c88462168f021f88ee209c80ce0c5ac0aae08c021f68ede6c7813e02c824208440b3098944a358ab560819b2e12c8a6602c897104fc2422d3995aa38a1daa8ca52a04f81fd033c61203d82726c780f2211885a3c08ede1f887da300aa9223da48a3a597a20a383aa14785c62d897662c68a3622ea6fa433a44e07d80ce903974507dc1fe08289f207d461303d82726c780f2211885a3c08ede1f887da300aa9208b8a8e9228e960a383aa14785c6184865e1f09541184c0f603c88462168f021f687e209c8a8eaa48c023b79b1e922828e0ea85c68be865e2d1834650745c7aa4a48aad3ab8203ca39647f8c2688a451f048a3f50ead44a358820624a9b2d09cc0f2211885a3c08ee21f887daaa4824a8be827255596725af85de1b8a00d09cc0f6aa4824a03c88462168f021f887da08b8272046820a284a2223a3427308b82625128b460818a1288841e323186f503dc0f68d8934e07880f203d8272302940a50380e24f9a42ea6693d509cc7da21342632f9a3960c084262eb8ba22ee808201f87ba23441e31de80f2212877a03d80f21f6884503dd3a21718bda1dea35e50280f61718c0a4d380e24f9a42e20293d6421940d03dc77a1718bdaa8780f207892ee4bc94ae4838b5a93183aa27a8a12923977603397aa098a22609c80f65d4a7c65718d1608ba345098e34e18441e317180f209894220ea95429239556147953236d81e1098c5c630280e24fd85c63028262251803a5de426317182620ea94b5214ea629fd46132a8861288a451f03ca48e1de8bdaa87a976889812a147823e8d385ea393836e4d8451f483877a2a8a22aa898c4a0db8c66362851d0eac77a17183020928e4e2d6a58e04a877a8e582ea17a8302092920e2eda42e03caa0aae088b288a88d203d8fe64d842631de80f20ea8261202c77a1718efe03c8859171c5c62f8877a8d79402371880a4c945c7171877a03c884b3c08859171c77a03c85c5202c77a03c885a212880a3c0484b1deaa65202ec0639b475f1f88f011d0e6ce5ed45c721187e639b44272f9a396a87ab562ed84b2357aa0a58943db43784b10f4c2162c640f703d939d0eac0f23bf88490a9de1e8308426695426300788462168efe20240f309882a603c8a4a0ea92f24bb95c6026a70e50243ab0b9a3620fb8742912909e25887825b397765ed97be2f28a3661a8b690a9c26203c83aa292a3621de82a60b9a3621b48732427896257095ba56fa682a6e43ab03c83ee8d88742912909e5c1a55620f87de393a84a1719ffe79883aa996426303c82621de80f28d882a7732a76d098c97a91240f3098872a1c980f20a995c6502877a2f6aa1eaa487ca939ab820c3ab4e9228d3688a875e01f81fe082851a509904d0a9c0f2098872a99940f32b682621c9872a03c94ce570834650d40f32b683daaa4822e1deab82098872a6c787261b480f22f88316b02830ead5890a2e88bba0f4865a35d91c61f488523c08e7aaea87a6368919e3749a4a07f820603390da2848b1e0a994825258d12385906e90c40f32b683daaa4822e098872a03c8b2a2288b4755780e25db48a3228a6852cad4aa22894a12b6c3daaa4877aae082621c9872a30287ca2f6a4e63a5ab4e922830e34da22a1d7941201f81fe082851a9b985864138f810a9cd120a943d3090872635faabe87ba25a749a66230f828a2bc84b21f483d10a9cb4635d91c61f488523c0abaa368919e07f82060338a12385910643e8f9242aa43a0a9490b2f8ab822228b4e3b08d7eaaf91c903cc72aaa4a48aad3877aae09b1e1c9a39647f80f22e8a22a0828b6234d807e2918ada41343db09887264db82620f68b2a) (ReplayFast.packedGroup 4 0xca91e4b488669e091b200f92823468032478a8e100fc032219a91e4b4a78257b403300c857e3118c621368d8900cc57e57e857e3028022010803e00c92f24ae80e2147a99115fc80a4a2857e49292e24bc88f604a886e31c91921e9a4f223b92fd15fc84e36892e24bc8b3615f92ba9be8a3617290d243f8f2a386a4524858d064a8a90257a484f4bc880a6f0919204a8022010803e00c81be23aa99115fc12a219a37e213857e4bc8c6a3118e463158d262028f16a48a1c123dcbc64b3480b02c803e0088c623118d8e0108032a27880923bd2a215f8e8922ec8ee22e456b7b09ffa15a9fa923bc8ee23a8f8923be8c647547e71f99781231c782578824d22ed2d245d91d1228c1f248d9765209c82620a882e81e48277e188267d9484f04a886621b8be6987484b6348079202c0b21c78022311a2c61ed47e755cab066c9452767385261c744db04a886621b90710eac3aa5759ec21369ff114ac52a50b871d1f0c78e1e294ed1bbc6d61778772390881644386ed1efc0ce07f47bb0c589191dee96245090aa398a3e918ace622c88ea60b887beaa3913e450902a88790aaa90a3e618aa6151dac01e94646f717786de405902641e8b3219d87622b58566)) (q (ReplayFast.packedGroup 2 0x4548022202916d008c022202803204a88669e0a8e2a478af6aa288b9008c032a38886604aa37e5738af6a47880a35b886604aa37e202916e1368032a388b4e219812a8dfa91e573880a00f80220108c7215f9166224919a456457f3118c563499fe64549295136c032a47880a3c5403f) (ReplayFast.packedGroup 0 0xcc77642540230088032a47917e00c88669e08022)))))
set_option maxRecDepth 524288 in
private def tab1 : List (Nat × Nat) := [(1,35990296589),(7,115389),(8,195),(11,7754327135428745),(12,17060092442),(14,66962073),(21,67205180),(26,55399466),(30,18427031603725),(40,4006810751190003367),(42,1783521939829726980239),(44,98989),(48,2273100658525699920039),(49,34271477401),(50,6979104057921671),(51,6168417304649348),(52,4620001227059780109),(54,14592593963657),(55,7500104735242),(57,13219548180624),(60,8597653483974697),(61,17484859650144),(62,8390129542003760),(66,32139219109),(68,25811296832),(69,8176609665828997),(75,10878103880222),(77,9023443407247932),(78,8601220183775781),(79,1182800157771472189611162),(86,1792492405290978055300),(92,3910694570039812),(93,8318657665518213),(94,27564005003),(95,2180776337015890288708),(98,2310156558147003964570),(100,3524013168269834),(104,17480564685887),(107,1792258112626897789572),(114,1912738515754624294532),(117,32677665966),(120,15420595707985),(121,21381067406),(122,1967161203803037197),(123,10492577332614666),(124,17623912847920),(125,9018896208124429),(132,9023425251138061),(134,4618207726996099113),(136,47802007),(137,64317083),(138,33734350479),(142,1966246616825076228),(147,13218612853823),(150,9024753371012770),(151,10945761680430),(152,8390129546745905),(153,8390129546743857),(156,16386965426736),(158,7755151769148553),(160,17480562589326),(163,16386971770928),(166,4476739052402736),(169,4619861459183128617),(170,4403829002220102189),(172,8600408595733648),(181,9018903606090282),(182,16999530716318),(188,1021879335915234817026193),(189,2347157533381035900555),(200,15146922622617),(202,16042288302741),(205,15420865220689),(207,27963244177),(213,31585290901),(214,25817591865),(223,55408788),(226,7894516885405745),(232,31316855445),(234,17623910798381),(236,10351223251427879),(238,20217633197577),(244,4439367835580967571),(245,617697087122630746658653334),(246,4006951485453448330),(250,8952251367874144),(253,9019868109686825),(254,17614509248553),(256,9020278815875631),(259,15967658250281),(260,4257883250225338916),(265,59087505),(277,1371525037833603597),(283,4511953608862423211),(285,13217534901823),(297,31452649005),(302,34404386861),(306,53835935),(307,15695472822345),(327,115359),(329,61962410),(330,31724754084),(331,7367647749560996),(344,13689750181400079),(346,9023580036161583),(347,4583904546236748942),(349,7469960825710669),(350,34421688365),(358,15831159361167),(367,7500104753677),(369,59091609),(383,9023441794029629),(388,7507628108889745),(389,15833585258121),(394,8743639362079),(401,14248465210507),(403,24474636453),(406,5786040863703988274),(407,9057802741697689),(415,16454879893135),(416,25278107813),(425,3697387695772681),(429,2069500516304773218343),(434,4042413748612268569),(441,3681985048455712792),(442,2347103807877535061658),(443,2182844294287093295),(444,12528176622617),(445,3810677974264903905806),(446,3026854080023811338773),(448,9023443393616392),(450,25809678889),(453,4511848055746156715),(454,17624983495844),(455,88108),(464,30120405600),(465,2346346144440864768063),(469,9020279890672701),(471,17691020983983),(474,115354),(478,8743637002817),(486,26349670917),(487,4582706074240451135),(488,12528182657599),(493,31720032301),(494,7507628108886673),(495,6168417304645764),(496,8948808938979903),(497,12667243753517),(498,30254924433),(499,12942390137901),(501,8811238468959898),(505,34409108525),(517,50497628727),(518,7017952859361398823),(521,16243077732417),(530,20145018522125),(532,23389877344841),(536,8354804513477256),(538,16861149089426),(540,16455282543241),(543,16448829082255),(546,14664815953041),(548,6168419049741956),(549,16037322249895),(552,2365587072778910115888),(554,3699313055898121),(555,8175715633625129),(557,30659676804),(560,7367300248048260),(561,4620675238994721855),(562,31724750892),(564,31729223868),(568,1804118820301838858),(572,17693038444175),(579,8033733789899284),(580,13081308385945),(581,15967658264617),(584,15418970652703),(591,2180901762968771123749),(593,14040019550232),(608,9024755803217124),(609,17623916054605),(610,22591899693),(611,1298587555850359300),(613,16316770916552),(619,115348),(626,4620674488731786919),(627,11547632299446854),(628,15830354054807),(629,3970782161138700453),(632,3841978187127306),(634,1995749638349062213764),(638,9024754713187978),(647,10491890137583117),(648,2292092596138572814),(655,8213794832883405),(656,67469501),(666,16455282546319),(670,4115038293533493897),(672,20217631886863),(687,15146920260244),(690,49367685),(692,4475091667943983),(695,8988468420640427),(696,14589372738180),(703,34426707155),(707,14252499107503),(709,62232621),(715,9024756324331175),(719,34145393775),(720,3842321367176201),(733,104124),(734,34418817156),(737,30254913701),(738,63551667),(752,14867881603720),(755,25412063397),(763,61165221),(764,8951012538244672),(765,13215383748159),(771,26745981390345),(773,4265430964277816),(776,7261744972210712),(778,17626474049199),(780,317530389738324678150874547358),(787,11842745355919),(800,13246185040835160),(806,2001853407537418250),(807,34157226667),(808,17212810826906),(811,17208511928986),(824,17556676127380),(830,62246572),(831,2051487102957728377993),(834,8069201527656615),(840,17624191783473),(843,6836922118378628),(844,32676090024),(847,30118329440),(848,51726893),(850,20553032537092),(851,1163698193149439382459524),(860,28504549952),(868,16317982808109),(870,10492439893397005),(873,3753617053101087245),(874,16245360515237),(876,4258022064104151560),(877,28495637022),(879,4620673727438872226),(886,7225738804154522),(916,32946890949),(918,31863172275),(922,1894259597957144077),(925,13284240077358),(927,3970782161135552557),(929,3681985731492102175),(939,3842321376614921),(943,22722978446),(944,3970782161135557284),(947,17551295594138),(950,59080857),(956,2365496931657792978082),(957,63820456),(958,17556413734078),(967,8213794818171529),(975,1163910006164883784150159),(976,32931924617),(993,55648373),(999,28491452533),(1000,17614481150473),(1001,4511883240118260915),(1002,55323175504),(1009,1967092831817308682),(1010,2960719208271909),(1011,1024624368480483019780),(1015,12666569828485),(1018,14595954629204),(1020,1299467443392221702),(1030,31852922925),(1031,2678969353654309),(1036,9024754859204267),(1045,1967268544432590345),(1047,64333477),(1058,4262748215345711),(1061,17061408282),(1065,4512236459305571482),(1067,4186672297880359484),(1070,9022070767325328),(1072,8670640303837831),(1082,1804118820301854221),(1083,62215845),(1084,4402844515722883621),(1088,24607800977),(1097,4006810751191577271),(1098,8175708505667632),(1099,3524013168285709),(1102,6415532253539377),(1105,4295322534408691854),(1109,16796194523781),(1118,20080192932365),(1121,16451518946475),(1125,4421775442708093077),(1127,62740111),(1128,16455281761451),(1129,591270315079462047238),(1130,33750620868),(1131,9293627412716041),(1135,32927468169),(1137,4511953608862424235),(1138,32805065412),(1139,32945576108),(1145,8212343525023881),(1147,8178677567555720),(1148,23130362021),(1149,32530589343),(1150,34154043047),(1153,6697699686036104),(1154,15418974089360),(1161,25546276491),(1163,8811376984816277),(1164,61164169),(1166,17480567057563),(1167,8597655102957580),(1168,4401999412744742920),(1171,3753615057549023787),(1173,17624978187797),(1174,20493046666767),(1175,30645766793),(1176,941938596465038347782),(1180,31871047845),(1182,22279225379337),(1183,16449639108261),(1187,7190825398477376),(1190,4439367835569164935),(1191,34550939801),(1196,17549418652825),(1197,13216728019513),(1200,1948551218833166868),(1207,28368268966),(1209,2254256676005040132617),(1213,4204722223965350021),(1221,21244183065),(1227,8318657665536657),(1229,14218890959149096),(1234,13765139550750),(1240,16792833582244),(1244,31321311876),(1247,4602273061310914210),(1248,12530336432703),(1251,13217531228209),(1259,8950045894279231),(1265,14179207298191),(1290,1792636978496113550468),(1292,22588457529),(1294,33320473),(1298,6733157594376847),(1299,14864787777672),(1304,2346959939118846023827),(1318,7893825653358617),(1326,6133646839013918),(1335,32933507763),(1342,1792816911374168958090),(1348,1958494941585868086302),(1363,2143865152030605648008),(1366,17616928852116),(1375,8950049119480977),(1386,10492027576536589),(1388,34271477393),(1389,15828877396617),(1394,34155126446),(1396,23529861777),(1398,5316502733281316367),(1399,16449640158885),(1401,12528168238622),(1404,12047289496209),(1405,9023439911311405),(1408,27291900075),(1410,31859234459),(1415,32128194186),(1419,28499831342),(1421,64875241),(1423,32530854579),(1424,32140284588),(1426,8599305183600688),(1428,9291426235685385),(1430,17616626802708),(1432,3699591021080585),(1433,1163772196933147022142599),(1443,8988677133917858),(1463,18499644968463),(1484,10252243475017),(1488,8598475693645836),(1496,25684174482),(1498,13150835797144),(1505,55918233),(1510,31859236011),(1515,7893275889402417),(1521,25682595471),(1522,2001149307240847881),(1528,16249124653733),(1530,14869359047304),(1537,3909869936594441),(1538,16369892745228),(1545,25680762511),(1549,7436156620010020),(1551,16383610035910),(1552,8318033647131149),(1553,8318858279798797),(1557,16317296233608),(1559,16659697185428),(1563,18422728756740),(1567,8530108569718949),(1568,8318860999084077),(1569,4185860992521284137),(1571,8328098115092),(1572,4401999415704839725),(1573,7436561538898445),(1574,4257884211357436428),(1578,17209721459866),(1579,34154072750),(1591,64346835),(1598,7507624616864913),(1631,6485766806254225),(1642,16242537164845),(1644,13012051252901),(1662,8952247068704831),(1665,63822508),(1694,5991528379208724),(1696,17209454072986),(1698,16237672551956),(1702,9020281235002428),(1710,8315765922256908),(1720,108211),(1721,34409105453),(1725,8601227433630250),(1735,108220),(1744,16243077705773),(1747,64344787),(1789,9293627406422532),(1792,12048903512712),(1793,31859231381),(1794,14593398482057),(1796,28368513673),(1798,16455271533199),(1819,25281507977),(1829,8597655108790314),(1830,3212551775088563213),(1832,23129311881),(1836,16792295131184),(1837,4403828438101416490),(1840,16791458045964),(1841,17622424167556),(1844,16034633436815),(1848,17616925173877),(1864,12664957903493),(1865,24069098133),(1873,17623904444973),(1876,24474638507),(1877,23129574025),(1888,31317905061),(1889,8598068233010224),(1891,4257884226795365421),(1892,17617734106167),(1894,8315765904661028),(1897,30782871723),(1899,17624983488660),(1900,4257883250225338893),(1908,31724750893),(1910,24607800986),(1913,8316178223094308),(1930,16795920582692),(1938,12668317542448),(1941,23399061157),(1943,24070146709),(1949,2253823699313075431437),(1962,4367838968524921506),(1965,11842341905038),(1967,8140671258537106),(1970,4294759441364491396),(1981,12254926890029),(1994,13285581990033),(1998,9023988854482985),(2008,13218611277881),(2019,27298446990),(2021,8597655102976048),(2045,12667513293465),(2048,14252835822375942),(2053,14868143219335),(2066,4277238524682803354),(2086,4620673727434933407),(2090,9023442581748785),(2094,8175372714709127),(2127,12239729871372),(2133,14665219675337),(2142,13150294198927),(2157,1201689696041742892881062),(2178,28494064152),(2182,14039202945560),(2185,27026076295),(2208,16312062531231),(2212,34157225131),(2224,9472230542038538),(2228,15420588350048),(2234,2051487104196962504871),(2254,12942122764932),(2537,49901215),(2662,17077408287),(2706,34420662383),(2725,1182624660796196881248904),(2726,8389986461243046),(2798,6768549334430350),(2805,28639063705),(2807,49361541),(2811,33733826186),(2814,64318643),(2815,23399061135),(2820,31452649103)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check1 : fits4 (runProg 6 (evenMask 217) (after0,get4 after0 0) part1).1 tab1 = true := by rfl
set_option maxRecDepth 524288 in
private def after1 : Store4 := carry4 6 after0 tab1
set_option maxRecDepth 524288 in
private def part2 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x177866727c84c61379cc1197c0b209f82d279780d21c7883a210801e8b486ba1b0a36272897ea127c8ee22e42d303480b21c7823220e8842007a2d21c4827e0b4a27e8d888ba0d1a21a0b19ca219742d372584c6761a75e1d69caa18e9f4d08cc02220e88421c480d209f829a02c871e47c99b2795911a25eaab60b48c3e127a2c600694fa08c42d31c4827e25eaab602c91f221099b220e9e5644680d21c782d208cc23288642d309f80b212b80168b18cb225e871e03491f221099b220e9e5644683821c48d660079f2a0b4866525ec0b21c780d209f91f221099b220e9e5644683821c48d66007a1d6ad2897a12b86664728e96049a8e9199c1e229d964a13d9b7a6d286666cc45672929af61598a9269e4a4b13184de5d049db03480b222e871d1c4c022034827e0a680b21c783a69b7a6d6005801a53e8712886490f27689f2181890e72449f37269add276da8a13184de1819afd1c4eb0209f80d202ca6de9b58076331871e2769a8a1c4890e66e49db02ca6d601da6de1c787120a589da66e84f665249db13184de653471302ca6d60058711270deae1309f9e79699e27f6855e259486f7ae9f0a7bf9e426709f1621b9af1259c90222a491329299a9034c0b209f8d66ac089c2861896683388367fca15a034845e1168911270c0b209fab021c78842270a6de9b5a286005a30212b850366a89de1818501270c84209fab0202c89c227c99b2136c4da276a00a188a0c927cc84202cab021c799aa27080b2ac0871e27c863a14049f302cab0227c871d276c4da18e860681949c309fab0202c871e79789da2708a4b277860a27cdfee6ec84c27c849df7d29b361309ed5270c27e02cab4a8759e5e210ab02007a28e79584ae055897a270aa6e4518676868964a37fa191270c01e3c0801e3008dd23b48a6e19d992648b497b02c827e87584ae0559e56ad2a53220e884200789c2081aa9a683897a29949db09f80b2ad282fe8758f96210ab021c798ea63999aa1c5a9823b4a0c5270dca2700497b3748f01259c966872a6de8a18973745860681a496718e860a7459e5e81a40d302c871e47c80d1244c4426ed9a5a86e9e9621bc90215188a9034c0d26ed45036a29c9d136dd12733860a736423302c871e0e082321b7923e13d9cad104dd9a7d284e66cd40ab02c82e69e4a36248984da0bf80a90e0cd7a5ab427f10480b2259a4ae02c84122599d5221b827eac080b2754886e76985028b580b2754a3621c78382769a28e007813a18d864a246a2aa0be82fe2448c5e38d9a82092a37612b930605581fe29e8205246e63ea78491302c9d528a39ae21c7a2aa0be82fe3178e362ef84ae3a5872a219e8965fd450300880b20a6871e1c983be97fa9a6270a78a140a2e60878072244a66290d8e9642f4503a339cea04e8636192891a1409a8504ec8661408139246c6361929cd921bc0b21f4a4ad179cb8e2e883050f5d22e61197dd09fc02210480b22599da6754ab020a6801e1c7886e2108f02779891a00d827e17983d6128491b30080b28a39ae21c7a20e67da75648b863a2469c69259eb02258c0b21ed871d24ae4ba39348ef0d1a219104c0b21c7ab0210487b508cc0b21c7a21a08c8fe9104c412210886f02cab0215e871d1c4e30212b4413ac080b21c788ee104886e02ca28eac0871e24a82fe68e82fa62088f62158bbeafb8e2605592268a4996e3b48e4e9e09de62589d7e75b9bd26a79d72886831e264871254f4963ac080b21c7896213d9abe37b9ab5258de2237f9e1524ac0b21c79e4a246a7ba13d9aa21819aa5246c0b21c7890b71f84f6a7848ef23b890a140a13e6c0490b7d286027d948ef1399899104c83621b80b28a3ab021c788ee104890a6208ca1242c2fa79284e613aa7baa78441321b88ee02c883620eab021c79882766890a0bf9c867928606104490b02c871eac088f68c0871523bc0b2aef87e2327486f02cab021c782aa21b88ed23dd82e61097d923beb0202c871e210a74d22ecd7a550486f02c871eac0886e13985027fb861e7d2486f2199aba18784ea6bf48676ec84ea6c842ab72c82aa7639db26d5861e6a9484f7659e0e1829da9202dc063f7aac51f5e76a7cc47a76249ef519de46219d8a2a4f8467791893dd196de3a13d9ac9159deae6ba45237f89ba61309f19136e28e609abee1f5448700894ca8d6aa310dec5221c7429b12192861368c6e3198c5a312880a0b9829aa2c834e46d95f2462429b1e985ca1e28566499837a4bb829a4be4567955818209b85ca1e287721b585de20c90364629016409907aaa286761d892be1598a2a2768ace196480b476834a13647a70d391b50dece7a0dc837a1fc82861b3429b1dc8299136c4da4b6457f495a75272144db00783760dbab8211a44873198c4a02c8d8e02c871e0dd836e1ed446b9b8871d0b7c0220dda62104ae71e149404311eab4a11a403f0089f2a046823e091a5a900ce3a644f902a1ec80b21c7877617780321d882de1218e75) (ReplayFast.packedGroup 6 0x2c98a3202c871e35e86fa4b04387007823641f910a21d8a3202c871e35e87ca007a4e6109a6c2365817e5e442378878851040c7ca5ea851e1f28c0a15d40eb93984265cd851e939953230280e29399751010c0ea1cc804103ac0ea04095c503ac10203a80421ca958d03ac0b21c7823603a801e939a7d28f5abde34d8d3a365a29612040eb04080ea570423704080ea57080b21c7801e939a7d2af78d36365a2963a1848103acb361b88e660a480b21c7880e03a8bc6205988e3908c1644482369de900a8878a961dd85de59b86520d483869798fb103ac29a03a810256f40eb008906602a87b9010c02202c84fe08f82460a6804203aa22a8e58d9602c846a1c740eb0108846216a0162d6802613f824602c8f021f884a214980b21c7aac61f3404300885ce03a802613f829a091823e02c871e05681fe12880ba010a53200f87b5173c0aa00884fe0a6a34e25b84fe0bf824609280b21c7803e4cb89be8ae88b21d987b676982a913fc02274882c603a830202a829a41d446b77485267fd82de3af443f02c86810f9c0b236542a70a983e610a842e68543e710f9dbd040c0b204083ee173a71e1ca846a02a884213f871e12e8d5e5828d8e92483e662145cf040846a21080b21c7857a040872a11a80b202a884213f83ee1c79eb6755839a30ea97217399ea79884167f944ff0fba14e34d446b0fb80b211a8d3604784fe4b1a87d13fc3ee11a80b28ad8a7911ac3ee02c8aa211a44831209dce24f9f81120c48213884fe7f6448378584f275e446b11a81020fb80b271b904e31381fd11ac3ee02c812a11a41030fb80b27fd81010f7dfda7e085066c5427f3b898ad040c10202c871e77481020fb80b233e8d969f4827e1208916ade83dd120ccfa8c5427f02c8d969f48102211875e21641030088ace20e829a0fb80b265f827e1c790662f984821eda28e60989be4cb81fe040893a22c89161608d092b3c0220a683ee02c997e09f801e1c7885600f8ace24590662f987b68a38c4e26f932e07f810222c83e676992b23c04acf00f83ee02c997e09f80b21c78be61eda28e4cb8d3504ec13a9d54aa3af7a2950f9cc3a30f84ae00983e52a7c0b229eddd21c74a4b07f824608f80cd276c01e3c3470f7d59f6e1909d651b6c6da1c3969525ec97a43c9dc925ec62618b9e0d23bc4765889521221e8aa52f480b0d294b91f5d6da5b88a265bf47c73c395591e9ccb673a47430078c023c38e4e11f46c74ad9432567447f11f98f51b0d3aa4ed466776f901e828465f3c38719155c55660e98ee18798bd155c55660d9849155c60218d98cd148d8f66148602636447f614863665041e3784863686b40d37629f7218d9ffd00fc0b2681848202a8be62e2803e8de8d5e65b964220e871e1e99c062029232197847e725924215586660a5943d00fc0b268180aa1c7803e2f98b8a14887c67bd87a6034860232da3120be8d5635690a607886c65f7452302c9a0612080aa2f98b8a00f883a25f871e359aac69c78cbe701880aa9c8076363830635482e611f9c96148924215586660a583ee50f942297c945298e96621eba03511fdc961b0866505bc01e1d0403f02c8d5e3638cba31ea31258290ee12080aa25f871e0078f02300ab8a8a39da6050803e2a398aa3b49cb223b84e611f806605ba28a221447f77e8dfe77f403f02c80aa3578d8eae284825828be60c18156769979a20ea2820078f028c490ee33e871e0a68e968cd87d600f847e0499cb223b84e63e19bee77b9e1a0c7934923bc7da6a89ac21829aa51f6c7da6d5861e6ca47db18086366ce47d7ae280263008d5e0f9aa9a3b4846e72c9e2a13997f218097ed120c0b268199ae12047472ef86be3008dd5159d85260084e662e448302a80b22f98482681871e12e960a1d18305120c0b268180aa43b8cbe7018d8e3558d5a02c871ea228be6159a76212084c26ef86c26a4479f01a98b613097fd1d8c71a8aa9dad1d1e2aa1c647132f799ae2b146c71309831034def679287c6180860603446c318e86221f5466779d923d197dd8216b45672f9849f6b88fa5120c06a2ef922e89c9c950e0c3827ba86027b6438318d861e7b142331e78745078d7e660a84e661840d371984c269d40ab00880b21c7801e09f8d6603487128b4823202aa36222e83821c988561f68346886a78298d81e27caa9963e5807e0bf9e5e08fa9823af94c21b141e33e181e229da1ad0e0c71203480b209f8d66ac0871e94c91f212040ab1c480d202c827e359ab021c780aa0e0a532120eab61598fe90e0c0d202c871e0e08836007a2d21c4827e359809a1cca6628868af60d1a1e627640ab0e0883602c871e034801e8b4827e47c80aa1cc849d0e0c0b21c780d20e085de09fa27e08c801e8b48712359ab020a6876e2158782197848247ca28e795982657787621f7902e22e90d60d1a21a9e0803e4feaa6e19da859197c0b21c782d319999a908cc0b21c780d21c4827eac0884208c82d279799aa1978382)) (q (ReplayFast.packedGroup 6 0x1fa949a4c746472488a1a28b93ca4ce81de955834e4c4433f02c801e06482160cdc33e0cd86c10cfca364ed43370cf8336a81928d0cfd6f2a818335085c2160cf80b215bc01e5c6433f0858a120078922218421728480b228a820607082162489701085ca2a284833e5524193064856e02c893619989da3738a12145829a252896a2a88be626caac208593aa24886460c182e6223ca3a4ce46472f9896a020a57a0908b261919c7a28042172a18be625a829a8858b0e855888e16881da2c984821af8e2e38d8e261c68306085823e1b3a76d252ca12252aac24a3494b24895422848b3a077a5560d3a71124dc66602c856e284801e24d8dfa2ce93e124dc0b2284856e007971a25a893607782e6ae749372488917007955d199ca1228d801e02c89165c6456f064856e1994917007892236e88630cf955d20ec01e558833e50146673548e82375456f0648d523758c523ac81923548dd600780b23c38a12145856e16982061698c521d087ea17ba5561c8976a1c6456f0648d5202c8532144856e199874236e8a2a097474300783362488dde28a9341199c5120648d5215b8dd633d8cf23378cee00780b23c3897e284851606e83f61c88ab61d0820a2d78af623980b204889363cf874a0d68916199474306c829a252895a223812204780ce1d28a8a1d0883a26a419302c8a42064476300797890cdd3b628a93b1064cdd23548a12145801e02c8192310883e32d88620cd8676048811e1d28761064cdd20a6801e02c8ace27a85a60fd81922898a1238582063774e172848a2a4ec8202047945d289d51628a950d064c0b2374829a2b383f627a85a60968a12007892228994f61b58dde064820204781221cd4a272848a2a4d08202047834e50643f700787d6248801e0fd8e1628995290fdca3a28a9525064cdd23548512145829a0079b5a7bb814a0fd8c7a20f8cba0cda0a223981910fdddbe018825a27a89ca0fd85a679f9c361588f5e66f486320f88620cd4e17007954624896fd37ec01e54e89225bc4ddf007934624893b5376e96e5bc4dc72e0830536fc3be16c4dbb007940136bc01e59f4dab1a585b1205e9e620542372e08235365c24a61749230d2880e00789225004d8f7a69d421879e6d361c11a1ef45bb20085b9360cd4226f4d7b173830535be30212b4d672d689bd2b6c25229f87ca2b580be2b6427b09e81fd358ce3ea958db5277e9be26f428f6bd9fee1379b21099de9e27784de6bf42630a382623828265355db3e6a486226ef44b772f9f521889ffd04ac4b604a471f12d99b1040c4b60404647191871d1f3c4b61f34d4f401871d34ecdda1c7452f14b871d02cc0b21c74d2f12d9a052e1c4b62e14aa32a8871d349c4b68d54d1b12d9d55344c4b67694d0b12dab4933ec4b67974c9f12d9e5531dc4b676042f70bd871d31cc4b69d94c6f12d9d511c5c4b61c5446f12d846d31ac4b66094c6712dab89318c4b694c4c5b12da2b5315c4b647343a712d83a5313c4b6aef4c4b12dabfd311d44a1c74c3312d9601309c4b64654c1712da6d5304c4b68c44c0f12d93752fac4b6a854bdf12da8852f2c4b699d4b8f12da71d2e0c4b69b74b7f12da4ad2dbc4b63e54b6b12d921d2d6c4b68a34b47360871d145c5161c7438f0e3871d2ccc4b68b1493f12d9995144c5121c7450f143871d142c50a1c7449b126871d125c4961c7439b12d83990e7c4b60e744a312d84a112bc4b612b44ab12d84a920fcd861c743930e4871d146c51a1c7477f12d877d1ccce7e3b0871d0bcc6820bc46f31fb95e10bcc93e0bc43ab117845a11084b61cc809a1c98d6689f8a8e0ea883e1dd8b322f8a35e12d8b862d185de1bca6392d1c5de5b14b337cda01a80799ee79aa02649e854630390510eac30212d937601f8be20eaaa16057830d21bc4c221b43830e09d4a756860a75347df02ca2821f79799206e2de206412ba2681291eec0b21ee871d2cacd6a0e147bb2469c85008c0221ee461300886112c9c022a8b41af00881ad0bcc0220bc4b1f0088c312b6c0223534ad70088d2d2b3c022826415b00881592a8c0227aa41cb00881c92a5c02253e4a7b008942927ac02236f49cf00892c9257c02227a4947008a58124fc0228a7493b008aa9522fc02263e485b0089075214c022515483b008a49d19ec02219e4817008992d1f2c022a8c47670089a491d7c02225746fb008a5f91a0c02295946530088db9173c0228d34577008a3c913fc0228e044d3008a265120c02288a446b00890b50e1c02231d404700880450b5c0220a68e4e2acab4508dd5f6a9f84d20b5417f02c8d66701a71e00f9a061c48099040c3024dd8da903ac426040977a03a87ca10981025d98b261478c0a01095422519776343aad1040c0ea14787ca007a4e6109a6c230280b21c78d7a28c810221d823641a838634389ce22f80e2365817e552438700780ea02c871e35e810208d906a21d8a321f2a4e6109a6c2010838652c846a5e58a52365a16d11ac876) (ReplayFast.packedGroup 6 0x8781da0308b4620f85120a680b22f982fa6b8a2aa8be97623148e3628686be0b2ca423bc41db05480c225f819214c851214580b20b28326155a2e607645571559daa7d79b4a7b883c682945571559ab275d9e0620b843600189b617645571809f426cc9ed281383c721291790e0c9da0789e1282da2e6180a0590c9c0c20548b46064851602c899a0c989da0e081da1c6438327698de8b983810c9c0c226681522d1883e14580b229082fa0a6825a27aa2fa1c68c022608ee632842cb05480c20be8b4620f851602c82ca637a2e629083262668382300a5b6061438314888390c9c0b20b28a42054a2e606485168169e12180a0b50b2c0c2054883e25f819214485160a6801e02c81da0e09cb2197937e38e8aa21fd82ca21387da018817282b860281442cb007865e30085560be81863b58719076c2fa6b8a2aa8be8e3607689da11f818607841db0079b7d054c0b22908151061c9a644541530308b4620f8512145829a02c8a26269899a0c983c68b59dae0548c522a18e3606192d61d141871a2825a1a1a1b5054c0c228989a6268883e02c85161448b460c983c68b58ac676b829a0078aa258f8cee33d8cde3738cf216a815230181ba29c85ee1a381861d28a2e0458b1a2a28891061c29a191415317b8ac6007868e06181521d281da44c41530b281fa9ff81520c1418728b82c20614a2f007874a2d8894244c43c726989a20a6801e556857e3928c523888e4e2ae8af62d4874a1cf825a0ef8dd61b38a461fa9209061c47206143270308a2626689a6268883e144851602c83c6556857e43d98de3928e262ef801e3939ece2aea7c22d4874a1cf83be279913216b832607643c70308a2626689a6268851214580b20f18c522a18e3638a8e323ba9dae2868a2e16b85b602ea9721cf844e022a8a2a728bbd28bc802301a8dd0f1c0c220f8512145829a02c8aa23929dae286963e0f185ad289c0c220f81921459e12741864a186a1ae8b5a059286c68a1a185ad0f1c3c61ce41e3078a0b5285c1a29e749830a6857626049e736a85b5073c1fa16d85b236f81ce200474344c87491bcce4e3e19f3a16941db07e9209073c5762c78ee9030c0b214581921bc80c2ac78a429a441a7276a691061d04e16940c31d080c28748d5a06186f2145801e02c81a629b914607681ce290829a173a30215f41a7030ab3602c80c21bc85160a690122908ca63a08f1eab6829aaac8a4a15f40c31bc85160a6801e02c80c21d08f16ac78a16279857e0af82b6a9e84720f0954e07f81a617349e7ac7aa551d0c74224dc0b20f4c9e654794220d38915030c1861bc851214580b20f485b616c80c224d8a42285eb1e1c649371a58735030c18614483d216c85b61bc80b224d929e0304937ac78935030ce8200789da3b78c021fb80c2a188ba625ac1fe451493714580b21c6869625a43d31bc851600780b20f48f16218eb1e15f45a7533892256843d30f4801e24d86f2145829a02c886206981b21f2aadaaac8a4216949e7007892251a83465c648630beaada0078a6e2ff8216aac8f16169c74a1c643d30a6801e08f82460338b2629b41873a086f2144851600780b2354a7b68748cba32d83d297b85a624d89f698681fa3758862061894a25ac01e3c5873a1c6494b39e86cd0f4e7b632d8e821bc8742144851600780b20f486663748a6629b894a3b885aa07f8122a18494b1c6873a1cf812607f466714580b2185c9da252457f15f86650f4e7b632d86f214580b218583d2290857d0f4e7b632d8d523a0aada00782fa0f489da1978dd63ac8bfe279922e62a9c123e7993d185e7b632d8d523a0aada25a83d22768dd63ac98da63589e648b43d30be8e820078c0239e8dd22998a6e08581fe185807204789420958a8a0f4496b2908667768866681c494b06888028599df2187a04524de43e29d47f73378cea16b46f33968192144851602caada3a0a2aa89ca4ba99089361e98a421bc9dae1a285aa16b8d5237581c227d87f524dc7ee1a189daac79dad223e16677c864a73f486316b98569ed47431d0aadaa5985ed1fdcf8686b474302c8a421d0819214587f50b3cc06a59873e0d698f220e410f07181d20a6826ea5985ce92d82ce0b2810e224483b556871aaca922d1fdc1de06e801e29b9e12816861eac7a1ad1d0c0b21458c0692682e6955a23e9e487f62c0801e276873e197955a32d82fe8c246c37849d06186a059199c64a735410f0438739191c2e619142172f88b4e8124193064821636e433f2248ad5064c21602c81921d08192085801e19d81920cf82160a68a2a2f982e60d3931a191e55607481c635e41930648a1219181de2819f8e2824647191833e2488216064888ea81933d191c33e24882160648a120a6864619986c2890a5a688481da2e58bb60d3930284d83051b0c66628682164fc4667191897e0858192284801e02c8dde8848675191c2160cf801e19189220648a1214480b237793ce28582e64fa8ece077883a16da556))) (q (q (ReplayFast.packedGroup 6 0x91874a0f4828606fa1e6299869e1a5811624980e7635984e187993d01ec29a095872e06b85a500bc0d214485160a6801e02c824a09482423c5873e1d280e6072802e06981da222808a01e8192082868603b82d69a441db300824209482fa007aadaac78216299a2aa064a691069c946205402f0a680b209280d21cf80e6072874a0078f160908252028851620181da01eab1eab6a2aa0a681ca09082520bf82fa007865e085a04a0648af2069802e299894607f407b0fb80b20078f160348512145829a25f888a02281920829e127f59b9e7c4844e1008079076c29a02c824a034873e03981ca0078f1609082520bf82fa1458af62c2868e0a2a04a222808a0b5819206941cb0a18485039c0d202c824a1cf801e3c5824209480a2145829a039a47a0a1a1e688f81ca1a7868637881da0ac81a60cd86762ad81865eb83ea7fe41db0a6ab1e2ab9a520bd8ad9039c0b203941cf3018c029ab880664641930a68a120fd894608141870d38c2104fc246173929a25740d3028851600780b23c580d22f8813e06481521c68e2266b415338ca2a9034c0b20078f1602885121458e4e76b871a034847e0be9ae28aa8e3605caada26aa0da7cb9e368639bbe25f841a115413f0078f162f8815206482fa061871a034847e8aa8e3662a8c52ab6813e32b899a82181e2aba882e1f541870078f162f881920be8a7e0a68cb6ac7a5b666ba2d62ab8cae14881d662a81863ba896e0e08ada0fd419376b955aab7a2d5054c01e3c5815276b9eceac741532f88b4e3a7801e3c581523928b8a1c641530928be22d38e9e29f801e3c5829aab68ab6a8f888a96d852248b896e2b6920901ec06201e408b268897e028851214580b20228e4e043815205ca18e7cb9e361159bbd05ccd72172962d054dd8a6c99ec21159fc1043ce4e0fb874a1ce810e7629ffe192861e72f9f520ad8219043ce4e04385d635c410f0fb9e367ce842268ca1c1030c3ee393801e30198ba650838a2028d71022c9a6268897e02885162a3808a2ba98ba61484928dd841e0fc83ee1c897d2a0f9859022ca7e02c89a626880a2145808a0fb874a2d48aba8ba82b60fe408b26880b2022a7821d2408b02c899a26989a220f85160308ac61c48aba7b3a5b62d49a829f0873e0a6801e0b9920a214808a11c83ca21640c30908a7e2a380b226689a6268883e25f8512145829a092922e1cfa5b68dd8aee2bc8af603084fe0f39ebe3b98d02119810e3f29d5e6b19e3275097ca66840c326889a620fa5b68dd8af62bc8ab602c824a1cf8a8e0078b4625f80a214485160a68eb231495ca38da08600b84721a5a1e6482a37e0308fca043d9567f09f0e86281726e340c32cf9e3100bc24a11386ce201848600b40a314485160a6801e02c80c225f883e2d18152076819226889a626680a201c82b670482fa04382562a38a421cf874a29e825a0fb849248b8eb2314920a8dfa236073410f02c8a4205481da02882b603081922668b4620f851602c810e0b28c2a1cf410f08780b20b38935028c0c206489a20f1a78207681520f182be0288326030819226689a62688b4614485160a6801e02c810e08f82461918bc21ef84522a88a8616a8a722558b0648b8eaaaca861516ac24608fa8462c9a9e617344530a6801e47b8a722368b26957410f145851202881da28680b200783c63c581520a689e60af810e1cb823e09180ce1bc43c707680b21cf8326076851602c8741028c1da02c83c61d285160c983c6028904e07681520ab82be02c80c220f8b4606482ca27689a20a6873a16a8aa23758a8639c845116ac0b237391ee42e910216944936148fca64844532ff8ea10b2c99a0a68c025a38dca13f8a8648b40a307681520af81920308b4620f829a02c859e33d8aa20b28a862ff89ee02887390f1c32606481da05480c22d1883e145829a00780b244c84721678cf61688aa22a183c60af82ae3c5833a2728ef22ff89ee2c68e3238886650f1c1da02c873d01ec14a01e8f663d78fc28ac9aae30b84910c9c0c202c883e2d181520768a420c9819214485aa0f18a1a8be43c7030883e2d1819202c81520768a420c985aa14483c61cf874a11485ae1fa89350f1c51602c80c20768a4220f8b46054832606485aa14482b60af83c61cb89e634a810e33a83fa169465f6369852187994116accde28f8dd50f1c1da02c873a11480c2290883e2d181520c982be14485b216b810e20043270a68c02096a2fa1ce873e09282be0ab8e4e4df8e3a2bf86fa825419307681520308b4620f819214485160a680b20c98be60be83c629085aa3008576096a6920b58722393a1fe8d4873d16aca4225f81a67849b9e7c49fd664aab2a01881721af8722375a1a90f1c0c225f8192144851602c85aa2769e126e79f127f583c686745ab05480c20c981da20f829a02c855609685aa38e8e4e092873d16ac5560a680c220f8b4615d8be60c9815206485165a38eea2ec89b29a48ab2aac455702c8a410c9c152) (ReplayFast.packedGroup 6 0x24893ba2cd999a0d191424c390aaa958c82901421736ea3624d3940a18a83464feabd64c9406b01a8216350802e5f880b20078f1664c993a38298b5085c06a29f9dea2eba395049c53e49680928008fed01ac1260c4807601a8c1640681e2085851214397d618e97f901ac1262398a862a2837e417802e142806a17d847613f84fa324899243a416705980450dfc1260df43132b98afa2558cb2253812612a8bae2c08b920c485022cc8c5a31d92f688b80aa14582164b78359145c0aa5b08a421e74513085981a18e9935143cd7613d8216604863a62c45032e48bae04983122b98afa2558cb22398a8629f8a8a00b850a17d8e5601a847613e8c9213f814a27844ff5f597fa18897ed13ed81a64d86226314477647981618898c1049c36e2ea8ba629f8a8a2be8b922b9807e0958126255937224e41272a28a7e01f8256239836e04982b60478c6246f8fe63f5847631e814213e991e5fe8fc664d44fb29f8f8512ac4fa12a8a562e98afa2e48ae626f901a3038b8e01d89564bd837e00f90ee3c5879d13ec36e2eb8ba62e489be00b850e2d1865601f8bae1958a8629f8a8a2be8ae634e82561bea1f112acba62e489b10d9c5c225943630d883660da9e3d128df7e13e9d75124def24939f7d05be76e8d8816d122c962121c84200f416f36d816e0d1a20911de22617340eb3bf80e9115e3960bb84a10e7caca0e744530c0a396106c0721204403128815e1da43fb141994d0fdcc323139a4e12842137e482126c943eb30383010f1c15634943ab1e395e50e9e33a0b2438f0ea80b10e2c54a39a43831df802d0cdc0b2a0a433338da291081c37608143271c785090c8cbe20c842f731c80b10bcc7b60de42d7304802d0b3c4ae02c42cb9b885190acc4820c3428b77488c9079c29a0b981e63a58ad509ec526303a6e1099c0a60b742330e388c9088db9613c9b1105fcd422e08e4ea338aea2f88cc696da302ab8abb208882321b487161408c561df86d205f8501088c22235d82322e08cc6ab8890d096db3e1819a9108cc1761df41db2bcab2505dc3a607681762e0a4ba02641db07699aa088cc160058d6d085d7f262598e5076ccc60768be68c08d91076cdc605dc17634baa7105dcc1600680160e98b820db877e2a5877e3058b9e2ed8176089807635083a62e0a30224f99aa11088421c9845e20da74208581da0999eae08889c27ae4223137865a26499ba19c9445085c216086dbb61319af9085c4f621b42073378b29076cc1601d994e2e09a7e01280160e98d426c3885e6c68c92a9c8c5e3878e2a6bf836a181820e6c0845e1109b166b381da0258cd614c84aa6b68d461228c35078c45a34641db3d08d4265390566c341cb0be8286a59832e3f8822a48b41af1c286c5069c1a63808e0e87141a78698df686a41938119cfe181a091062c28608841871aaab59043ddfe240999d034caae39340a323e8c8644b408b23b84761e2892253b402f02c8a42145810e00b88622f9a4de02c8516028802e04380d2218a6ea15f8cb6007808a66ba5b639386c23888eee7b399fa28e8231034c516043802e15f98de43d80d2028829a02c808aac799ae39386c22f98e227b381862ed82e626c87fa0fd8aa6226869a2c688de120418700b8516043892a15f410f00b80d2028851602c9ae2155810e8f481861a1963e1ffa6b23148e3238daada0628ee9061c10e2238186912873e1a38331061c10e09386920618305043cbba0ba82e64b582265d886923bb810d061cb9a2f88eee1e9810f043888e20788ed05ce82e6ab411758f91f5043dd8a72f864a7ff408b02280d101edd8a7ff861e7d4402f043855601ea2fa00b822e03480a2145829a02c82b60af81160bc820a09387fa77ca046187a166022c08aac74117028801e02c8e4e3e19ffe81c938e4fea6ba623913a4e5410f01ea2fa00b82fe08b80d21b480a202c810e0458186064834e24880d21b480a2245827a06081be1d88dae172801e1db878a5b1817220c419300794aa028943e03480b21cd83ee1b485161db85ca064878a20c41932f18b2240e904688790d62a6a6fa8eea63a4079d61061d4a2248801e1db834e24596b659a827a1e585ca06081be20c876205cc6f640d41175c4946a15b8346547827a06081be1db969a58c97021ea8a2a1bd8fa9043c0b2030d3be4c9834e36e407b02c8a4201e802e3e180d2043872e02c8516028802e0308e4e01e85120079f2e7ff9e366ef814a018920a05a82868798f663d786963f0a2b27a68a1e9f9410f02c851602880d200b80c2393807a3e1810e7ff40e76b880e5030ce4e0fb80c21d282b60af83fa7cea2ea05c98b5043d356172935901ec02e0bf82fa03480a2145801e02c8f16393807a08f821e1d2810e082a69211981220f4a47a2ce8de21f5818605baa4a873410f2a2851602c801e3c58e4e197a306034808a24da30a91e827a06f946101ec02e39380b20078f160be80d21459c0a08281fe022810eab6a2aa197807a)) (q (ReplayFast.packedGroup 6 0x2278555058c0ea9c58c1e0078bfa34d809a211816214a421308682110fdc58a19b43df1fe824e9ba439f0a38a150e3dbb60bdce0a6ea42cf3829f1d09ee186382a181097c28e09741930a38191067cbb246aa6423098e51066c0ea3c2416330f82ce057816202c83f62ef87e2a6040eb03a828e09e843e0a24197066800a06740eb0bd828e09e80ea116828903ac3ee0bd848a0a3827a02c88460e38bde111839e14c858e164840e03a80ee048850e09883fa0f784026c69c167969fea051809ea068fda3df81962718452299440f0a38846122839e16487d20bd838e11180b22f7827a6d083fa0f783028be840e100cdee1009f89103df4a4e8866a796440314198090fec3fa13d84f23829b690fec3fa13b846d0fedbae37f9ba10e7c0b21228c9e0e3c28e09e82890bdc28e09e828a0bd80b2318828e0c042f70a3838e122828e02c88460bd8c6a07f42f70a380b209e839e4c982c634282f50e7db420a8839e0a883fa13584ee65743fb13c83f90e7cdb265442f70bd847a103936d0bdc0b20a382f632c844a0e742f7122828e211858202c8456122828e211858202c8402122827a0bd8262122828e211865602c858230c82f625a465731a80b1148cee237844d767882a27d9448b0a3827a149446f7e1a11237fa12109ec28e0f980b20c0a3962f98bae2e88bba11b8279121deb21359b11104ce063849f850f5e2720c342e302c82fe359428f0b88a4221080b20bf83d6350817e701807e33e828e2faa5ba02a43d70f580aa29043d729080b21228b5a0f582e20bf884210489be69482a9104c48629043d70b88a4221080b28b9848a2d6803e0f542e3290884200f80aa02c82e2290884202c848a10480b234482261b081390b8cd421a340fb03e82e23828df685242e30b8a14504bc12e557422773a822692e43336b883310f8eabea9c801231483e1131c9221e294e9044c1124ef446b38faa5619c433f89b84b10b4c9ce82e428f24482d266a84c618284f60a34327025a3260ee42e337fa1510aecb5a0b842878cc87f20a1846904fc13e1a7802e0c985221c68caa694abb296d8e4e9e0922e0de824209480b20a68fe2058833e0f4413f1a782fe00b80b20c9829a007a2fa8b981528aa9ae238d847e04faa560de865607287ca19e920aae18d3104fc69e8aa8e366b881528b9a2fa0bf82fa0c9847e2ef86be3f88162036a9a63bd40db0a680da0ae813d1afc02e0de469f0c99dae88c8326556418300781821cf4327290832602c8842121869e0bc82aa62084122d68caa6d3a5b648b469f121869e02c432788c8a4202c884212186be0c98b5a0f5dae204e86c28aa8e3648b83d618d88651b0c65a779863a2429c691afca4212180b20bc869f3428d421a6c0aa1a3cbe627746772a493f919ccd622488d71199c4820c1465b1928919195d52e0de462b01380d5185c066324899243944ff0138169136c4da13f84f618a9f95104c41279244ff185923d13ae3de8feaa410d9c80e96685ca49185d213f967e0d9943e0c08682a154367172880e96685d213f834e59f421b75183660869bb619684f26ee9b762f295de05f9a726e18d426ef865613a85526e38b323108cb2af49baa6cf860a6d681e211099624159ad50d9c4f613b84c284a9f2605fa1ca0d9807eadd825d0d9c4f613ba12a350a18605fa1ca1309f262cc898a3108cb2af4a1ba81a860a83381e21109a5a0d99e95196cdf66ed44eb01f84e9195c98a31884ebadd8d55104c412abd9de676684f6181a9e1104c4e613a9b52180841118ac62a18e86067d3462b72e860a72a44c766a891273084c672d89f1185c6166ce86066d5461718e86226ca45f70078f0e15f45c724893bd170d0323ba43d723d83d516be16282a9fa9069c1a67fc9ffa37c9fd500cc1fe00c892207745ab1108e910b5e3021b482d616a80b2210817615e45ab8c082d61278e4e007829a3c5873e1d28252090a96616a857a0de84961f2a78648245ab0a68f421ef920915bcdda54245570078b7913fcbda0078bfa0c38bae2ee85162b284fd146c782aea824d145c51a4718289144c00a3fc44ff0078bda0c382ea26b8eda095801e13f450f0db837614a43330cc8bbd140c446a1844a31289b1113fe45e2f4a2520c5829a1d98026265802aab585c62d2a2da1cc8526275987e21487beac844fb00787c512acbf6a1b93ad127c24a39344772d686e90dfc37e1bf87061b595890dfc6da56786e256042e31278715097e06a1889d15085dede72986227cb403300c93c1077c0324d441d31e8951a1eb9695071dcc60ba8769060e47a48240c3430848100cc76e03080320b890964e8403303093a24d3818200c943a4c9403300c877d060d43a4c980b28e9914a435876e4258b721ec80c236e829a3ad826e912a5561ff853207781d207185cea7381824fba7aa4f441830608dba0978a224f540c308593be36e80c24fe8b220c4c77a50240c308583125e180c10d1c34e4c943130858bf64d38dba) (ReplayFast.packedGroup 6 0x56d859e856881e1d685da81a84361a280f5074c14a00b828e35181d207641cb26481c9076c28e07740a3068814a01d816e3f58c7a35faabe060802e48c828e0769ff286ea1ca8618066028816a8698f663d7905a07a88e62208a8e3e141eba9d88c27a59c5a1028561076c1a2052816e35f8076060828e35181da077c6167f041db068828e48c8076060802e05b8d7eaaf81d3072899209e41cb00b828e0018f723cd827a0a38d463828c8e87041a301d818200b9232067c0160a3819d05bc076060802e48c80160a3816e067df1e7c98e0a7b0416f01d816e060d01a00d416f111828e05b9e6248c9fe6335814a0fb801e00b9ff20738c7e07a8e067089fd607e89f69868a7225f88e624c88e27f0416f11680f60fb92320a384c202c802e05b853620b81823828e1286985da3fd856271681fa4ef418314d84c200b814a0a3a1ba351a15d05bc4c200b844648c828e7a48e0a7a540f7005828e7dc9eee130802e0dea0ce48c80d9039c28e6a4863a6d640ab116925d01ec63a7dc4037005828e0869ff207d9b25005c07a248803600580b20a3801e03980f60ea955e53f834e1779422811846a8eaabfa02a40f7039807a00d828e007a44a05b80f65b1a3aa1e19d9105bc07a0d3807a0398036912801602c828e51486d61e1873e82440e7039807a2488036007955e06095562c8819e05b956a1de9565067c9220a394ea131a05d05bce7a00d828e3bb8eaa2e6aaee05b858a2e28949060c16e007807a248955e0a6934e0d388be508416f00580b209d83d101ec03600580b201e969a9e9811104fc14605c40e700da7a501ec01602c801e5c6807a1b782921988016142802e02c828e1cf813e10340db382a0c101ec66200580b201e946a00d801614280b20a6828e91297122f8824aa958abe9e083de0e78cc227a407b1988036005850a02c828e2a3807a9128e4e35ca16602a81d28ea988e08b857d01ec01602c946900dc182005850a02c828e39380e600d819e0be82fe01e847e1c6816e07286ae125858e1fb80da00c407b005850a02c81823938036067828e03986961a18d8e197807a072813a0f49e361cb83f2169419f0a39dae1a1857d00dc182393801602c850a0a3850e067857e17a963e17e80363108c5e38d8e3258784b2170858e13585b9067c01602c850a143873a9db828e03982fa0bfa2fa197819eaee81560f6419f0ab824608f82fe08b86d200580b20a6801e125858e0678d86173a1de17193faa08934a13a9345060c01614280b20a3818216481a230a81da092873e0d6813e13c41db00580b22f8850a0a38ce23ba8eaa17b985e1cf9559068c01602c81820b4858e2f8850a04f819e00c84661d28ef6365419f0a686461fa9769060cbe229f801614280b23f8819e06087fe20182e607298aa05b81a1060cbe229f8ade060801600b828e073c48a86fa1ba37d9fe5067cc063008805060c01602c828e0738016142813e3f88a7e02c819e11984f61a1818220182e607298aa068eb1a17d4183005850a04f80b211984f61cb8be229f828e2b789fa05581fe060419f1d28042a9541730188171057c15e0cf416f3f883320f68bbe3aaa4a904ecd722488db502ac28e20081a2859404339396361d2ab7e1cea78209d891e87640171df80aa0f9960a0a38be65e68c6604e88361f783060b5816e0058e961ca80423e181dea2ea165005c16e02a960a0f98be63198016ad9828e29f856634b847505bc0aa319813a58283e62f983065e682d620d828e0a689ea3448cba05b8ca631e87de005ab66055814225f807a06781da7879df26b19e026fc831e9cc8d0e9fb41db0a384e6a7d419f6cf84e6768416f20d828e1caaaee3a58c72076a66104ec03e02ac16e04e883606787d231b82aa1368d420b880a9067cb7e32782a905bcb5a393a30229f8be224f84ae1298036883816e0fe98aa3aa819e02a416f05f98820b585e504ec13a0bf816e14a80a905bc28e15e413b0a3885604e8d422f3868eaad809904ec5e6990828e04e87ba196862223d9d9a31b82ba1ca8be205b452b2d68d81143c28e1c6a2fa76b44fb4e093bd0f7c28e0f744f72f8828e1cf824a2d4944e2af83dd13cc02e0a3840f7dca0c2382a0cd0b4c29a0a3850a164858e125840e09082521f2824a2b588020b4a5fe13c42d30a6801e1d282d2482440f00b8592163850a2f884d620084f61a1828e103848a818861a78744f70a3a5fe13e8abe13cc1aeaba44d70a3a5561fa976a13eabfa76b448b3489ff237b8e0a7fe4457382a06110fc07e4dc440f7459d1a37b9d0d100df7e44a9f890f5c01e0a28b860f543fb12bab2a2d69a4d0f5c1620078eda2f68aca071c3022b8830d058c16202c801e0718b6e0c041c703aa71639380ea007a39a00780b207183e634b8bd60f541c70078a9d058c0ea05889ae01f81c5058c3fa05883e63108bd600783d50fec16232d80ea007a399058c0ea0fea7162f6801e6c78e4e0588ccd0fee7162f68c1e007a6c2)))) (q (q (q (ReplayFast.packedGroup 6 0x5379f51061c45e067413b1df80f600b80da0a39b2604e845e0e3413b1df80f60a39b2600b9bb6600801a036815201082f500cc0da03d80160a384421ce868a1a580326be9b861d69b3d00cc0da03d84421ce801a1df81520f885321a586a20a398222cbaabe0128d7e028813a06185a20ce803104ec02e02880160a399c604e9a59061c01a036877e03d815211083e214c8d7e00b80160a381866229f267b09f0e01081e9061c14a0619ff2871a2c20684187052a85e3fb8f6e068415300b80a2005828e7cb9a5e6ef9ffe872814a0688f5e8ac925a36681ee7189e9a21fa1cd04ec70208e4127005828e7c7814a6ea40db1df80d9045c4c27ff40db03d802e036801a005828e04981da0968152061813a04581921819ede05281a23d7a2b236681ee79b9c1a81b419304e802e005828e7299cd6072844a33a875a1668191045c43200b8152005828e078860672981166f241e3005828e7b79c2a045cd4604589228b341db00680da04981da32c8225076c02e02880160a39d1e7cb9a5e7ff9bbe872829e05281a210c8f663d78f4e8ac965236681ee7189e9a706a1cd049c02e0a381267ffa1c2382a1c9049eae200b81260548e0a061413b028828e04e9981061c28e72f86067d441530a38971049c28e0499d0d036c01a02880160a3a0da6859eee1df802e8339b5a05281527dc81a23d7a2b2366925a07b9e7e0369c35054c28e00ba0ce76f8c9655680167bb9b5a05280a20898caa0a98171006c77e006414f0a3808a72f84c2039408f01f8181022c0160a39eee18e86361829ca67578cfa7b7401b00680a2005828e02299c67bb9afa18e86361829ca67579ede0879d2667d9ec20a8882e054808e3d48fb60d4831a0534153054a2fa005828e1aa86b20ef9f0687981e1022c01a00b80a20a3808a6859962696863a18d860a0528d4666099a267f9d260fb99ea20ba15e14c853a14d9a3606199b5072dcbe74581d2723408b006808a00b828e07281f6052804e05a8f663d78f4e8ac81da023dae203d828e18e8fa20a8862a594808e0259bfe6169c8e01f82fe08784d267da2f507dc1ca0a39b5a0399b266b58fa28be882e025853619891a5072c28e0729b5a1829b3d072c02e0a3814a013816a3d98f5e3d3a2b207281db7dc9e7e366a0cd072c28e3e8860a0a89e6e0258629022c02e006828e07681f635181ca6d680e66c9882e10c860a0bfa2ce6cf8b8a69ca2fa749815238d97c60ef8eee9e9808a6e141f7006828e833863a1829d1681aa2fa0879d2605486aa67d83be9e9a15a078ceee02241db0068e3e0a39ce21c6a2fa1aa81e1072c04e05280f60728d4aa1741cb351814a00680160a6828e14c81ca62e98b67dc863a18281da72f9f52596808635f821e8aa815206183ca0f399f60118c5e15a922e3bb897637a41cb14c801a150853e072ab5a06181e39e9814d072c28e0729c361829c29072c28e072a06e7068455072c28e18280db8359c1a03641a305284fd062db267fc9faa052855ea17416f02583ae0ee85367f9401b03d801a701803603d801a10f9c060a3816e35f8442062822e02880160a381a27b099ea7f99e62052804e05a8f663cb83ba19885de59641a3028828e0689a563829a59068c3ee005828e013819e7c9a1ba7a5814a0258cd614da469067c04e005828e3829f1e0689e9105bc0f6006843e701828e067816e09e9fc1067c01a03d9c0610f828e062c38e6c9416f00680f6701843e067814a028828e05b99ea7fc8b427f9416f00680f6701843e067814a019816a3d7a2b23d98f4e416807e38f80a20a381ca07b9a5a86ea1c6240927a10e80022a381e20a482560f4927e73e401b03d8e3e02880160a3877e00b814e0b9a4be95b9dea05b818a228a1e60cb97621a1a17a006864e4dc83ee0789f266719afa7c381eb3ab9f1d078c02e38f80a20a381de0e3802e028828e052806605a8f663d381ca696a1ba7a5890246b41df68f9e8e6e3a186074c04e068cd9a0528d4905bc0f61df814e92fa56e77a82e600b8e3e005828e085825e35584b6351814a05b93721178012012873a05a9dda3d78f72a0da2b23cd8d9a3239e8d05bc02e097828e38f8d5600581d2085414f11a83d104ec0a20a39a1618199fd049c28e830860681841170538125026c3e64558099030c0a2005828e67184de69640a3028828e030807648c9b26060802e0e340c302880c20a39b5a6b1863618c86026ef9a928b99b3d030c1de028828e05b81a203080aa3d08d7e3109bbe355874a0b081162b08139030c0a2077828e6a49ac61929bbe068816e03040f7005828e03d41a3005828e06841df005828e0ad816e1d281a302c81e212e416f005828e11680f712e86bd028c01602880f61af40c30a6874a39382c229faaa22f890e292e85e638880c103dc0a2005828e12e40a302881a2052807605b8fd630e8d7eaaf818200b92320a381ce0749ff286ea1863848066869816a07e8f663db9c5a3cb900214f8a827a58502) (ReplayFast.packedGroup 6 0x26405700080b21dd80ea015409b05e8c6501fc00201f8da66d9407f141822101edfca13b9b9501dc0020b2405f000a395016c00201540530009ae5012c002084403f000aa65001c00200f8006848a12a3b880ea3c1403f000807a838804a00f81624ef403f000881e7e14007000800600fa101013c002149403f3809f85001c002013800668a9f86284803e022804a01d809a017935a4d9881e0d2834e838932a4c9a5560c8a17a4fe9e822c88bc6a16807e43280520168f31017c00228480060138076017809b0009a2a012a07a20982a24ed93260b1a9b608b93fa88893b901dc0020019a2a013804a01da07a0a88eda4c94077013803e01280764d68eda4c98342147932901dc002017c08a368845e11b404f00080ea84a4007000808a368800602c8bde11b400700085260009f8600f808a0139b6e0269e82336805e01d9c3ead481463f48f6200140770008076116aabe849804a230ab1625089320ada0f673b8ac219d409b000808a368804a479846d017c0020139b6e0178fd23d8809a70f8146001409b000808a01d8da201280a611b8462a1d405f0009f861538cda81e803e01283b2a06a0e270f858e2099385013c0020229f862f78dfe8444007000808a05a8006019897e9f8a0f500fc0027e1808a00f9a2a013a07a10d805d013c002022803e68a80aa000808a3688cb211b403f000803e70f9f866db852615683ee022809210c843a101804e81ea1127a08cb233a88960ca839a0009cee83883ee274803e70f9b6e051808a0db8da201280b2026849a0e180a21a2864d028c002838804a463a02a0da820e3c88f7a063831a12a8efa38e409b000a4960ce851a12a403f00083ee0269a2a7e1803e149409b022800201283ee01dab1602981322d798fe6409f8614982de09a809a7a0840a017409b1618cfd012c0020128289023c8e634d405f48ca111012c0027e1804a8488e0211ba1020239a32017408f118805d012c002022804a7a0852633d858a88195b6564408b0008289012c0020a2804a07f92320008526000a1120009f860129c3e2a08fda3df854a0279b6e051838a06389c60c7a0e21648de23b8a129017c1fe012c0027e1805e07e9a2a149804a022867e29a88f22f289f68818cd2844a0e27a0843a20780961519261022c00201781fa68a9b6e013828a7e1a12211b8cb22fb9e8201f82a20a5a07a0ca9ced01fc406025854e3f3405f017807b00c8049017c00284084128449f86380a122939810a0a2404b000a129010c002132403f000840610e9e82734a11100dc0029dc800212884e213b9ab100cc0ea3c5402f000a075007c0024d8401b0008309005c0022b2400f0c0800303d800202c800e1b48176007400f00080b2350800e2e0869a00f8001003c00e00080b2005828e00d8c0e00681167cb401b003800202c828e022814e1308079003c0f6003800202c801a007c036060809a2e3401b003828e6ef80f600080b202380e5003c0f6000817e02c4003005828e006800e0e080026ef8236003828e000801a6ef80166be80a26589a526e3805a03d802e3a4800a0fb9b260079b5a0a8882e0358f56123933500bc002003828e0069bbe12783826ed80166be8d465ff980202899620bf82fa03d8e920fb9b260079b5a1c882a220b9326326a15e07f820a6ee853227da201007c28e00380020e0843e0e3400303d80020e0800e00680a2005828e00799c669780c20528d46694861668f401f000801e003801a0a383a23a4a1c23829ffd007c3ee1df8002003801a005828e00b9a520079ec27f0814a00c401f1df800e00680020fb802e694804e005828e00780960749f0e26485be24080067c78f6610f8f4ea059eed007c77e003801a00083ee00b9a52005828e007814a7919f0e11285be2408125007c77e003801a00083ee00b9a520e080a2005828e0079e4607780333518615007c04e1df816a003801a00083ee00b9a520a385aa112801eacc80de828401f3da8fb6003849e00782a220b93260d488ea0c68b6500bc0160a39f2e7ff815205281a28368f663d782a220b8f4e8ac96523268d9a7188e0a8739e9a706a1c1000c382028828e6969ff2003801a005828e03d807e70181827c9a1ca69481a23a4a1863d98f5e0fb8f2e3d3a2b200b9e9616a844a833a1ba0a88902000402f0258536010400f02880160a3877e00b803204e800e6969f267fc9e96068853610180963d98f5e3cba2b2010d5aa0ed400f04e803200680da1df80f605480160a3816e35f805e003985a7919e8e010814a2d09e91003c77e00b80f600c813a00680da05b8d7e0178152aaf804aa9c8e2a00380160a381d2061988a010400f00583620a39ec272f81f27f09e627d4814a8a6885e025820e0034187005828e07482cd017c02e02880160a399c666099ea66d870214d805e08e416f11780a20a3816e67a8e0a695416f054845e0fb80160a3804e0619ec2798814a05a828e0059ec200b8f663d78f2e8ac816e06285de)) (q (ReplayFast.packedGroup 6 0x781864286641e71a4a50506fc2a212184ee12f9aed034c95200e81be07980d267641e723e890667541bf254803a7f199de23f9fb106ee1ba696890286141af1268075056c3a204a40ff6ad9a622a09a9501fc15a0db800e01f868291e826e056800e0b9814e2f8836e1a0807e91e876a00c835a00b80fd056c15a01f95b201082562c58c4a0bc415b079825e88f8b120568a0101fc25e01081aea5981ba94583622c4820e01f8a0d06bc2e61da82820538be206f81ae3938de206683520e0a1cd01fc592370807d056c15a071420f06e81e70b9876a010a94e00441af0b9876a1dc8301056c2e60538be2003807207e81e504cc2c68cf412f3398cde282412b0e387921f041270db8be6005829d034dfae2409fc5033ca6200f40c7034830e031405301483d6026c09a0a38075026c09a2c5401f036812e04c40130b380ce003801201c801e00c802e049823e09282660798111049c0ce00b801e0a681ae00f80fe09a802503fce4e0d4a0d903cc08a32d80a5034c31252240cf00482920c24013071829a003801208f82460b38156033815a00f40cf071800e0b380ce0958356b0440130c28011009c0fe0ae401300481c600380260b340cf04a83c6022402731a820d004c012071802602e837e48181ad009c1c60b38156004829a00385ce06b401300481f6071829a00381ee0338026173815608640cf00f820a284801e003822e00583523939a127db9dba107833e0c8a2220c540270a681ee07d800e12081ea0d48e4e0878126804874e823401300f81c6003801200a94ca03381b2009821a05781e9009c03e07181b202e802600481f60a6800ea6d895e034835279e9f6e03ca08e15182f9033c03e07180ba1ae81f600a8012007829a00380ce09382ca008a01603483520dfa08d0b2c6ba0b29a027d69e7210183a60da42c30e0a16107fc29a1ef82c1071c1fe00f4183060882a762401f071801e00f8426029401f071808a0038c428aa8cb60e7801d0d1dc0200f401f0c2801d071c00e0058e923f580160e78bda332a92a071433b33583fe397433315d81990c4c6ca0ce430f302834e0e6412f24081a103fc12e0d080fe52a42b325482b200e40ff0d2812d031d4160d2830d029c08aace8075015c0fe00e403f01593260e794020cca9c65e193fa2c8803e0c4940d015c3320d3805500fc33200f9409028c8ce00e4057500839e0eb932500fc0a60ec94020d1803e02880562cd93fa4e886ee4e440a70eca47aa7140a30318c0a0d3834a02893261c1a96635883b5028cc0a031819a0d393264e98772028837a9e58f8639380a5031e9c203183450edd3464d48b3644843b30e793260cc83af14793150eacb5600e40eb0e580ea18385e1015c05613e43a70158885044c056044437f015837d0e8c056146439f0158ed90e6c05615b41af01581ad0e3c05623b438701588c50a0c0560a0435b01583590e0c0562fc437b01592390dac0561ad43670158f11093c05609342db01582d90d8c05655f43530158d710cfc056566433b01596f10ccc0564ef432f01597210cac0565be432301595950c5c056567430f01594590c2c0561d2430701597250bfc05620142fb01595750bdc05654642e3015951d0b5c0561fe426f015873d01aca7e01aa2b9047c11e00e42232548039014c0563c5804b088804a43b805101fc04e49c807500ed3d600e95320a682f601f851e0b8407f01f948100ec2f60d2826e5d2803a0bd831a0d0974a0bf931109bc05609b82f60b583065d242d709b93da09b92a60bd82fa54d800e1a082d50c1ceda521834214795350c0c0563c380590bfc4261b9426f0bf805609b8eda0bd94820d095310bfc51e09bc26e0bd42fb0d282f701596e909bd3d65d2834a0bd9532574804209baa8a5cf96462b497350bdd74a0d394810b8c34e5d242d70d394850b4c0563c580590b3c21a00580750b2c0567d8407f1a0800d01ec07e01e80050b1cb9a2ee814d0b0c05648242bb015a8ad000c00210042b300090ad04dc00204d42af0008365071c00207142ab00083150a9c00214542a300084910a7c0020ac4297000845108cc00208c42930009c6d0a3c0020fa4103000810104ac00204a402300080210a2c0021c34277000897909ac002184425f0008b75096c0021f342570008d4d08ec00214b423700088ad089c002461422300087e5086c0020e942170009a99084c002234420f0008c4507dc0027dd41ef000876507ac0028b641e30009ad1077c00274a41db000a109074c0026d741cb0009b61068c0027de419f0009c39064c002841418f000a115062c0026dc41870009c41060c002777417f0009dd505ec0026aa41770009dc505bc0027704163000a021054c002739414f000830d04ec00283f41330009f81049c00281f41170009f7d042c0026d940f70009dc903ac00268840e70009bf9037c0026c140db00099d1035c0026f540c30009a6902cc00270340ab0009b75029c00284c40a3000a0e9026c002) (ReplayFast.packedGroup 6 0x57680fd02fc09600790ee026824e3d98f6e3cb90022a085da7509d2e14c80b302c8521025d0ee026804207e801e6fc80d66989bce20a806602485460259bda02cc29e0d940931768ffe3fe8f2e3d8986ea01406f010801204180ee04681fa343a20647e858a0a7828699940430078dfe02690ee341806e024803a04381c697b8041024c06e43b8d5e00a839624081b277d406f3578d0601b808706c822101bc01e02690ee341803a092808601ba206669809265999926519986027c0665b799bd024cd061e680926fc9a626f380962599bdd025c53215185226f640936fd8f463d2a2de3d899be03f406f37f9dfe6679bea6af806610e898d007c09a43b802a341801e75d803a75c806e662890209281c6021d0ee02f406f026801e43b802a75d803a75c98320dd8056004811a03b810601f84820b1825e1da98aa03188769a340570488011007c302026801e00a9b12015994e07e9a6600e9b0e01b80120d78fba8b780861139ace027833a92c853215c86626c2807e0b5408703786266c04057026801e00a9b1200e9b0e240842e0928ff202580926b380b2699401f3578d06021801e06c80d1007c08632290ee0268d0600e801e036814201540db3228d061a98172413a44218f860e190997267299e60878869015c09a021803a05181160368055045d0ee3578d0610b904e65a858612c40db051800a341809a43b8c8a021803a00780da24080f219099e5036c09a43b824a3fc996a02fc01211c80b301f93c5007c236036801e068851205c408743b80f232290ee026808605181720fb8d1610a811e0c28289021c02a02180b207e8115021c02a0218642707408707e86427f4402b38480be00a8d5e43b81b275c805706886421839fbe8f49f3d00ace1202f8e067ed802a02f8e123818a1209c9fb62f2808a33280862da8202015812102fca1223e80bd06cccba056405701584cd069c0560a340f301580f1031c05603140a701580a5064c05622e418f0158d3d059c056874415f015a7b5056c0563624157015832904cc056524412b0159541049c03e0468025040c29a004800e1da803e079841902fc2f200440bb06d87c901ec0565db403701581be00d96c201e408309d9da9017c4620224057015805e0bb81020964057004829a0558082004812a01c81260158471020c0be00e82122d1883e01782ee2e88bae0b1800e2f9807e04a82caacb82a6004829a005848203b81c602e808211e82be009412b04c8012118812a01c812504cc0be0228ca60b282560b480329cd813201f877203e8306a66832d055c0ee0a5412b0568cb201f80be0b282a209580120b1845e00ca73604aa33e00b8cde055415b2f980520178bae2e88bba0a9415706682fe0b040fb1dc82e1033e17e7ee8e1285c40cb23781b628040bf0a6801200f81e60a540b70d1804101ac6261909c31015c34601d403b00e824a09a802201f80560be8075015c03a09b826a008804311c801100ec02208e808a32e84ce0aa828d00ac022022400306480023848e020634023332808601084ce008826e9e2803d008c0ce02f80425b0836e0218cca22d9dea00a84ce0088d7e01aaada26780fa00e80b608b805603285f201f82d605540b7120816500ec0faab681ee08f822e01580b600e814e2e28ba20b996660b6815700c821503ec02a03e889205681fd03ee7b616c85b60f083be12083368c240cf0109dea332808613380cd02fccca02180421339dea0338d7e01381ea0db808633288b60109dea00a84ce08f806a08982de06c81b608b80b602e80be091826e00c98a606940bf013815601f847a02f814e03e8c020579126252422707a81c502fc19a02f402b00a824219941eb0109dea33280861338d7e0db815b01581ed010c04200340bf37881cd020c0ba8bf82da0cc80be0854043049802a332808622d802235f806a9228aaa07a80420b1825e2e88282268808203b807201381c6089a2fe05682da00c85ad0a0c12635f81e703b803d008c086332836e0089dea0a081e50c4ceea3bb968e0b5430f46782010c0c3ee004424f01999bd085c24e0854193000813a37f8191093c7561d4874e7b740fb0b5824e37980f90bed3c607141e7047825600f40bf6b8802a02f80b617a81e690d42f3048803d0adc21e0ad81e9086cbda08642cf2e5a9bd082c65227f40cf0338d9d01cc1b2071404701c80ee01140830b28d9e30689ba26c83aa20f80820a040a30288a0100fc20a00f4257095803d092c24a00f4123048803d047c11e00f42cb297803d0a8ca4600f429f294803d07ec1fa00f4107041803d070c1c200f40ef03b803d06cc1b200f41b706d803d06ac1aa00f407f01f803d0a1c3720a142931058325001c5fe001412b0e181290a3c8e6229428323988b100ec95a00e426f24b803909ac93200e42572968039092ca4e00e41230488039091cd1e00e423f2d3803908bc8d600e4023008803d086c03a894803d033c0ce00e411b046803d080c20200f420f))) (q (q (ReplayFast.packedGroup 5 0x2680a60598c7a0199e067f19b9204f82ae0709c49019c0420118a321758d167f140630c680120408125015cafa60f404b0d0804701f8111010c15601f812a010834201e839e04c40430d2812900ec76a00380120bb82ea011402f00c80fa016402b02d8075008c20e04e401f0338dfe85a4007012804e022802207c8986001827a8618df68628a6a21c81c5001c04a022802226181f2013829a0019bb63828df66ea9bba32c8cde007a736092401f3378d6a46885923bc40070048992012808a008813607c804e007870200a845e8338822001402b022802a007c01e116802d00ac99286e81ce012808a0e48066008898607c804e0a6807e1c081ba092a2067a588aa0a4853215286626298de20759c5a33b822a0c4400732c845e112a0ce0019e9618b9806872a1c638a8205007c07e0a68012046810603b84821da82b9002c09a0108c8a0078422002813e37f802a01a8056062810a02a803a072835e3ee8fbe8b78f763fe8a82078806288181d22718552065878e176406b43b80f1015c042189809a0108c8a0078422002813e00a806a6e6803a015406b1908041015c09a0108c8a0078422002813e18f860e6a39b566ce9b8a087835e5d88fbe6e08ffa015406316480b1015c81215485d9002c01e0108dfe43b805601b81fa002818603c8642717400b01b8056010806a015806e07e801e0108422322809a030806205c81420028de614c858a0ce80e501ad0ee03c801204180ee07e837618f860e190806a6f19c2612082b501bc1c6341801243b84720d1903d015cd5e3418056021804243b802a341806e0ac80f203a86424b9406f35781b1015c04243b802a0048106015826601090ee00a806e03c81da1928152087861e058406f43b863e183864203ca0560879d01015c19e03c864271340430108056357804206c801e37f809a43b802a01b9e0a6ac9df60209d36024809e6f8409300a90ee01b801e0108d167848dfe782808274d8d5e06c9df60269ab201980f6165882a0248546778827e056408343b80f202b83f6113808101bcd5e01081b20078dfe02690ee07e801201b9dfe05f9bea6af80f20939e2e3d98f2e2a09d3e113862e76d406f01081fa3458d5e06c801e43b809a01b809605d9d326f7882a152921a2a04097345806e0258042004810607e8d0e007837602f8782207831e1d782f502fc09600790ee02f882a060816e05e81de1648522271838902fc09601081fa007809a43b8d0602f9a96) (ReplayFast.packedGroup 4 0x2839e000807e001943e01294e9001c00a2f6814e0a680120088072120801608c81ae0598029000c07e000818e001802e000c00e006954a0a78001006c00e006801d003c39e302800e01294ad006c01a55940230a68039007c21a002c0320028059006c0424228045003c0e2010400b1dc8045001c34a0114003000821a01f8062476800e01e800300f8042018807e0408002001808a00982620198046533836611681f5000c042009806201f8a320158036008801a069801e00080f20024003010806628c805643b80027f39b127eb9eb221e887605294c605a84463d7881a7944003011882a000401f011804228c806208080d207085ca544801d008c036057400b010802628c8076002802100dccbe01a402700980360578036023804e017830d015c04602685d20649fc900dc04228c803601b801b0a6801a09082527b281aa02e401b2f880560a68bfe99082ce00680ca27f8a061208aee070a68a0a9406f011804202085ca040802601f80629cd806e23681c227f94e653897320b34083010810228c80260a69fd6066a73631488da0978209009cca632c8089003c1aa06d800e173802501ec25e028406f04ba73501ac0420118a320228076357800a)) (ReplayFast.packedGroup 0 0x52))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check2 : (runProg 6 (evenMask 217) (after1,get4 after1 0) part2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  have zu := m.upC
  have zp := m.poolC
  have zl := m.lowC
  have zb := m.bitC
  let f := assign z
  dsimp only
  have Z18:=zl 0 0 [1,2,4,8,16,32] (by decide)
  have Z34:=zl 0 1 [1,2,4,8,16,32] (by decide)
  have Z35:=m.sepC 1 (by decide)
  have Z87:=zl 1 1 [3,5,9,17,33] (by decide)
  have Z88:=m.sepC 2 (by decide)
  have Z139:=zl 2 1 [3,6,10,18,34] (by decide)
  have Z141:=m.sepC 3 (by decide)
  have Z161:=zu 3 0 [11,19,35] (by decide)
  have Z162:=zl 3 0 [2,1,7,11,19] (by decide)
  have Z163:=zl 3 0 [2,1,7,11,35] (by decide)
  have Z164:=zl 3 0 [2,1,7,19,35] (by decide)
  have Z166:=zl 3 0 [2,7,11,19,35] (by decide)
  have Z167:=zl 3 0 [1,7,11,19,35] (by decide)
  have Z172:=zu 3 1 [2,7,11] (by decide)
  have Z173:=zu 3 1 [2,7,19] (by decide)
  have Z174:=zu 3 1 [2,7,35] (by decide)
  have Z175:=zu 3 1 [2,11,19] (by decide)
  have Z176:=zu 3 1 [2,11,35] (by decide)
  have Z177:=zu 3 1 [2,19,35] (by decide)
  have Z178:=zu 3 1 [1,7,11] (by decide)
  have Z179:=zu 3 1 [1,7,19] (by decide)
  have Z180:=zu 3 1 [1,7,35] (by decide)
  have Z181:=zu 3 1 [1,11,19] (by decide)
  have Z182:=zu 3 1 [1,11,35] (by decide)
  have Z183:=zu 3 1 [1,19,35] (by decide)
  have Z184:=zu 3 1 [7,11,19] (by decide)
  have Z185:=zu 3 1 [7,11,35] (by decide)
  have Z186:=zu 3 1 [7,19,35] (by decide)
  have Z187:=zu 3 1 [11,19,35] (by decide)
  have Z188:=zl 3 1 [2,1,7,11,19] (by decide)
  have Z189:=zl 3 1 [2,1,7,11,35] (by decide)
  have Z190:=zl 3 1 [2,1,7,19,35] (by decide)
  have Z191:=zl 3 1 [2,1,11,19,35] (by decide)
  have Z192:=zl 3 1 [2,7,11,19,35] (by decide)
  have Z193:=zl 3 1 [1,7,11,19,35] (by decide)
  have Z194:=m.sepC 4 (by decide)
  have Z244:=zl 4 1 [5,6,12,20,36] (by decide)
  have Z268:=zl 5 0 [4,7,1,13,21] (by decide)
  have Z269:=zl 5 0 [4,7,1,13,37] (by decide)
  have Z270:=zl 5 0 [4,7,1,21,37] (by decide)
  have Z271:=zl 5 0 [4,7,13,21,37] (by decide)
  have Z272:=zl 5 0 [4,1,13,21,37] (by decide)
  have Z273:=zl 5 0 [7,1,13,21,37] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z314:=zu 6 0 [4,14,22] (by decide)
  have Z320:=zu 6 0 [14,22,38] (by decide)
  have Z321:=zl 6 0 [7,4,2,14,22] (by decide)
  have Z322:=zl 6 0 [7,4,2,14,38] (by decide)
  have Z323:=zl 6 0 [7,4,2,22,38] (by decide)
  have Z324:=zl 6 0 [7,4,14,22,38] (by decide)
  have Z325:=zl 6 0 [7,2,14,22,38] (by decide)
  have Z328:=zu 6 1 [7,4,14] (by decide)
  have Z329:=zu 6 1 [7,4,22] (by decide)
  have Z330:=zu 6 1 [7,4,38] (by decide)
  have Z331:=zu 6 1 [7,2,14] (by decide)
  have Z332:=zu 6 1 [7,2,22] (by decide)
  have Z333:=zu 6 1 [7,2,38] (by decide)
  have Z334:=zu 6 1 [7,14,22] (by decide)
  have Z335:=zu 6 1 [7,14,38] (by decide)
  have Z336:=zu 6 1 [7,22,38] (by decide)
  have Z340:=zu 6 1 [4,14,22] (by decide)
  have Z341:=zu 6 1 [4,14,38] (by decide)
  have Z342:=zu 6 1 [4,22,38] (by decide)
  have Z343:=zu 6 1 [2,14,22] (by decide)
  have Z344:=zu 6 1 [2,14,38] (by decide)
  have Z345:=zu 6 1 [2,22,38] (by decide)
  have Z346:=zu 6 1 [14,22,38] (by decide)
  have Z347:=zl 6 1 [7,4,2,14,22] (by decide)
  have Z348:=zl 6 1 [7,4,2,14,38] (by decide)
  have Z349:=zl 6 1 [7,4,2,22,38] (by decide)
  have Z350:=zl 6 1 [7,4,14,22,38] (by decide)
  have Z351:=zl 6 1 [7,2,14,22,38] (by decide)
  have Z352:=zl 6 1 [4,2,14,22,38] (by decide)
  have Z386:=zu 7 1 [6,3,39] (by decide)
  have Z400:=zl 7 1 [6,5,3,15,23] (by decide)
  have Z402:=zl 7 1 [6,5,3,23,39] (by decide)
  have Z403:=zl 7 1 [6,5,15,23,39] (by decide)
  have Z405:=zl 7 1 [5,3,15,23,39] (by decide)
  have Z429:=zl 8 0 [9,10,12,24,40] (by decide)
  have Z455:=zl 8 1 [9,10,12,24,40] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z475:=zu 9 0 [11,25,41] (by decide)
  have Z479:=zu 9 0 [1,25,41] (by decide)
  have Z481:=zl 9 0 [8,11,13,1,41] (by decide)
  have Z486:=zu 9 1 [8,11,13] (by decide)
  have Z492:=zu 9 1 [8,13,41] (by decide)
  have Z496:=zu 9 1 [11,13,1] (by decide)
  have Z498:=zu 9 1 [11,13,41] (by decide)
  have Z500:=zu 9 1 [11,1,41] (by decide)
  have Z503:=zu 9 1 [13,1,41] (by decide)
  have Z509:=zl 9 1 [8,11,1,25,41] (by decide)
  have Z512:=m.sepC 10 (by decide)
  have Z559:=zl 10 1 [11,8,14,2,26] (by decide)
  have Z565:=m.sepC 11 (by decide)
  have Z576:=zu 11 0 [9,15,3] (by decide)
  have Z577:=zu 11 0 [9,15,27] (by decide)
  have Z579:=zu 11 0 [9,3,27] (by decide)
  have Z582:=zu 11 0 [15,3,27] (by decide)
  have Z589:=zl 11 0 [10,9,3,27,43] (by decide)
  have Z593:=zu 11 1 [10,9,3] (by decide)
  have Z594:=zu 11 1 [10,9,27] (by decide)
  have Z599:=zu 11 1 [10,3,27] (by decide)
  have Z605:=zu 11 1 [9,3,27] (by decide)
  have Z606:=zu 11 1 [9,3,43] (by decide)
  have Z607:=zu 11 1 [9,27,43] (by decide)
  have Z611:=zu 11 1 [3,27,43] (by decide)
  have Z612:=zl 11 1 [10,9,15,3,27] (by decide)
  have Z613:=zl 11 1 [10,9,15,3,43] (by decide)
  have Z614:=zl 11 1 [10,9,15,27,43] (by decide)
  have Z615:=zl 11 1 [10,9,3,27,43] (by decide)
  have Z616:=zl 11 1 [10,15,3,27,43] (by decide)
  have Z617:=zl 11 1 [9,15,3,27,43] (by decide)
  have Z618:=m.sepC 12 (by decide)
  have Z634:=zu 12 0 [14,28,44] (by decide)
  have Z648:=zu 12 1 [13,14,44] (by decide)
  have Z651:=zu 12 1 [13,8,44] (by decide)
  have Z653:=zu 12 1 [13,4,44] (by decide)
  have Z703:=zu 13 1 [12,9,29] (by decide)
  have Z716:=zu 13 1 [9,29,45] (by decide)
  have Z718:=zl 13 1 [12,15,9,5,29] (by decide)
  have Z719:=zl 13 1 [12,15,9,5,45] (by decide)
  have Z720:=zl 13 1 [12,15,9,29,45] (by decide)
  have Z721:=zl 13 1 [12,15,5,29,45] (by decide)
  have Z722:=zl 13 1 [12,9,5,29,45] (by decide)
  have Z723:=zl 13 1 [15,9,5,29,45] (by decide)
  have Z724:=m.sepC 14 (by decide)
  have Z732:=zu 14 0 [15,6,30] (by decide)
  have Z750:=zl 14 0 [12,10,6,30,46] (by decide)
  have Z764:=zu 14 1 [12,6,30] (by decide)
  have Z767:=zu 14 1 [10,6,30] (by decide)
  have Z772:=zl 14 1 [15,12,10,6,46] (by decide)
  have Z773:=zl 14 1 [15,12,10,30,46] (by decide)
  have Z774:=zl 14 1 [15,12,6,30,46] (by decide)
  have Z775:=zl 14 1 [15,10,6,30,46] (by decide)
  have Z776:=zl 14 1 [12,10,6,30,46] (by decide)
  have Z783:=zu 15 0 [14,11,31] (by decide)
  have Z784:=zu 15 0 [14,11,47] (by decide)
  have Z787:=zu 15 0 [14,31,47] (by decide)
  have Z796:=zu 15 0 [11,31,47] (by decide)
  have Z798:=zl 15 0 [14,13,11,7,31] (by decide)
  have Z799:=zl 15 0 [14,13,11,7,47] (by decide)
  have Z801:=zl 15 0 [14,13,7,31,47] (by decide)
  have Z883:=m.sepC 17 (by decide)
  have Z894:=zu 17 0 [19,21,25] (by decide)
  have Z901:=zu 17 0 [21,25,49] (by decide)
  have Z906:=zl 17 0 [16,19,21,1,49] (by decide)
  have Z921:=zu 17 1 [19,21,1] (by decide)
  have Z922:=zu 17 1 [19,21,49] (by decide)
  have Z930:=zl 17 1 [16,19,21,25,1] (by decide)
  have Z931:=zl 17 1 [16,19,21,25,49] (by decide)
  have Z932:=zl 17 1 [16,19,21,1,49] (by decide)
  have Z933:=zl 17 1 [16,19,25,1,49] (by decide)
  have Z934:=zl 17 1 [16,21,25,1,49] (by decide)
  have Z941:=zu 18 0 [19,22,26] (by decide)
  have Z957:=zl 18 0 [19,16,22,26,2] (by decide)
  have Z958:=zl 18 0 [19,16,22,26,50] (by decide)
  have Z959:=zl 18 0 [19,16,22,2,50] (by decide)
  have Z960:=zl 18 0 [19,16,26,2,50] (by decide)
  have Z967:=zu 18 1 [19,22,26] (by decide)
  have Z968:=zu 18 1 [19,22,2] (by decide)
  have Z969:=zu 18 1 [19,22,50] (by decide)
  have Z970:=zu 18 1 [19,26,2] (by decide)
  have Z971:=zu 18 1 [19,26,50] (by decide)
  have Z979:=zu 18 1 [22,26,2] (by decide)
  have Z980:=zu 18 1 [22,26,50] (by decide)
  have Z983:=zl 18 1 [19,16,22,26,2] (by decide)
  have Z984:=zl 18 1 [19,16,22,26,50] (by decide)
  have Z985:=zl 18 1 [19,16,22,2,50] (by decide)
  have Z986:=zl 18 1 [19,16,26,2,50] (by decide)
  have Z988:=zl 18 1 [16,22,26,2,50] (by decide)
  have Z989:=m.sepC 19 (by decide)
  have Z990:=zu 19 0 [18,17,23] (by decide)
  have Z991:=zu 19 0 [18,17,27] (by decide)
  have Z992:=zu 19 0 [18,17,3] (by decide)
  have Z993:=zu 19 0 [18,17,51] (by decide)
  have Z994:=zu 19 0 [18,23,27] (by decide)
  have Z995:=zu 19 0 [18,23,3] (by decide)
  have Z996:=zu 19 0 [18,23,51] (by decide)
  have Z997:=zu 19 0 [18,27,3] (by decide)
  have Z998:=zu 19 0 [18,27,51] (by decide)
  have Z999:=zu 19 0 [18,3,51] (by decide)
  have Z1000:=zu 19 0 [17,23,27] (by decide)
  have Z1001:=zu 19 0 [17,23,3] (by decide)
  have Z1002:=zu 19 0 [17,23,51] (by decide)
  have Z1003:=zu 19 0 [17,27,3] (by decide)
  have Z1004:=zu 19 0 [17,27,51] (by decide)
  have Z1005:=zu 19 0 [17,3,51] (by decide)
  have Z1006:=zu 19 0 [23,27,3] (by decide)
  have Z1007:=zu 19 0 [23,27,51] (by decide)
  have Z1008:=zu 19 0 [23,3,51] (by decide)
  have Z1009:=zu 19 0 [27,3,51] (by decide)
  have Z1017:=zu 19 1 [18,17,27] (by decide)
  have Z1018:=zu 19 1 [18,17,3] (by decide)
  have Z1019:=zu 19 1 [18,17,51] (by decide)
  have Z1023:=zu 19 1 [18,27,3] (by decide)
  have Z1024:=zu 19 1 [18,27,51] (by decide)
  have Z1025:=zu 19 1 [18,3,51] (by decide)
  have Z1029:=zu 19 1 [17,27,3] (by decide)
  have Z1030:=zu 19 1 [17,27,51] (by decide)
  have Z1031:=zu 19 1 [17,3,51] (by decide)
  have Z1035:=zu 19 1 [27,3,51] (by decide)
  have Z1036:=zl 19 1 [18,17,23,27,3] (by decide)
  have Z1037:=zl 19 1 [18,17,23,27,51] (by decide)
  have Z1038:=zl 19 1 [18,17,23,3,51] (by decide)
  have Z1039:=zl 19 1 [18,17,27,3,51] (by decide)
  have Z1040:=zl 19 1 [18,23,27,3,51] (by decide)
  have Z1041:=zl 19 1 [17,23,27,3,51] (by decide)
  have Z1042:=m.sepC 20 (by decide)
  have Z1044:=zu 20 0 [21,22,28] (by decide)
  have Z1045:=zu 20 0 [21,22,4] (by decide)
  have Z1056:=zu 20 0 [22,28,4] (by decide)
  have Z1065:=zl 20 0 [21,22,16,4,52] (by decide)
  have Z1071:=zu 20 1 [21,22,4] (by decide)
  have Z1072:=zu 20 1 [21,22,52] (by decide)
  have Z1084:=zu 20 1 [22,4,52] (by decide)
  have Z1089:=zl 20 1 [21,22,16,28,4] (by decide)
  have Z1090:=zl 20 1 [21,22,16,28,52] (by decide)
  have Z1091:=zl 20 1 [21,22,16,4,52] (by decide)
  have Z1093:=zl 20 1 [21,16,28,4,52] (by decide)
  have Z1094:=zl 20 1 [22,16,28,4,52] (by decide)
  have Z1095:=m.sepC 21 (by decide)
  have Z1096:=zu 21 0 [20,23,17] (by decide)
  have Z1097:=zu 21 0 [20,23,29] (by decide)
  have Z1098:=zu 21 0 [20,23,5] (by decide)
  have Z1099:=zu 21 0 [20,23,53] (by decide)
  have Z1100:=zu 21 0 [20,17,29] (by decide)
  have Z1101:=zu 21 0 [20,17,5] (by decide)
  have Z1102:=zu 21 0 [20,17,53] (by decide)
  have Z1103:=zu 21 0 [20,29,5] (by decide)
  have Z1104:=zu 21 0 [20,29,53] (by decide)
  have Z1105:=zu 21 0 [20,5,53] (by decide)
  have Z1106:=zu 21 0 [23,17,29] (by decide)
  have Z1107:=zu 21 0 [23,17,5] (by decide)
  have Z1108:=zu 21 0 [23,17,53] (by decide)
  have Z1109:=zu 21 0 [23,29,5] (by decide)
  have Z1110:=zu 21 0 [23,29,53] (by decide)
  have Z1111:=zu 21 0 [23,5,53] (by decide)
  have Z1112:=zu 21 0 [17,29,5] (by decide)
  have Z1113:=zu 21 0 [17,29,53] (by decide)
  have Z1114:=zu 21 0 [17,5,53] (by decide)
  have Z1115:=zu 21 0 [29,5,53] (by decide)
  have Z1126:=zu 21 1 [20,17,29] (by decide)
  have Z1128:=zu 21 1 [20,17,53] (by decide)
  have Z1130:=zu 21 1 [20,29,53] (by decide)
  have Z1139:=zu 21 1 [17,29,53] (by decide)
  have Z1142:=zl 21 1 [20,23,17,29,5] (by decide)
  have Z1143:=zl 21 1 [20,23,17,29,53] (by decide)
  have Z1144:=zl 21 1 [20,23,17,5,53] (by decide)
  have Z1145:=zl 21 1 [20,23,29,5,53] (by decide)
  have Z1146:=zl 21 1 [20,17,29,5,53] (by decide)
  have Z1147:=zl 21 1 [23,17,29,5,53] (by decide)
  have Z1148:=m.sepC 22 (by decide)
  have Z1149:=zu 22 0 [23,20,18] (by decide)
  have Z1150:=zu 22 0 [23,20,30] (by decide)
  have Z1151:=zu 22 0 [23,20,6] (by decide)
  have Z1152:=zu 22 0 [23,20,54] (by decide)
  have Z1153:=zu 22 0 [23,18,30] (by decide)
  have Z1154:=zu 22 0 [23,18,6] (by decide)
  have Z1155:=zu 22 0 [23,18,54] (by decide)
  have Z1156:=zu 22 0 [23,30,6] (by decide)
  have Z1157:=zu 22 0 [23,30,54] (by decide)
  have Z1158:=zu 22 0 [23,6,54] (by decide)
  have Z1159:=zu 22 0 [20,18,30] (by decide)
  have Z1160:=zu 22 0 [20,18,6] (by decide)
  have Z1161:=zu 22 0 [20,18,54] (by decide)
  have Z1163:=zu 22 0 [20,30,54] (by decide)
  have Z1164:=zu 22 0 [20,6,54] (by decide)
  have Z1165:=zu 22 0 [18,30,6] (by decide)
  have Z1166:=zu 22 0 [18,30,54] (by decide)
  have Z1167:=zu 22 0 [18,6,54] (by decide)
  have Z1168:=zu 22 0 [30,6,54] (by decide)
  have Z1185:=zu 22 1 [20,18,30] (by decide)
  have Z1186:=zu 22 1 [20,18,6] (by decide)
  have Z1187:=zu 22 1 [20,18,54] (by decide)
  have Z1188:=zu 22 1 [20,30,6] (by decide)
  have Z1189:=zu 22 1 [20,30,54] (by decide)
  have Z1190:=zu 22 1 [20,6,54] (by decide)
  have Z1191:=zu 22 1 [18,30,6] (by decide)
  have Z1192:=zu 22 1 [18,30,54] (by decide)
  have Z1193:=zu 22 1 [18,6,54] (by decide)
  have Z1194:=zu 22 1 [30,6,54] (by decide)
  have Z1195:=zl 22 1 [23,20,18,30,6] (by decide)
  have Z1196:=zl 22 1 [23,20,18,30,54] (by decide)
  have Z1197:=zl 22 1 [23,20,18,6,54] (by decide)
  have Z1198:=zl 22 1 [23,20,30,6,54] (by decide)
  have Z1199:=zl 22 1 [23,18,30,6,54] (by decide)
  have Z1203:=zu 23 0 [22,21,31] (by decide)
  have Z1205:=zu 23 0 [22,21,55] (by decide)
  have Z1208:=zu 23 0 [22,19,55] (by decide)
  have Z1210:=zu 23 0 [22,31,55] (by decide)
  have Z1214:=zu 23 0 [21,19,55] (by decide)
  have Z1216:=zu 23 0 [21,31,55] (by decide)
  have Z1219:=zu 23 0 [19,31,55] (by decide)
  have Z1222:=zl 23 0 [22,21,19,31,7] (by decide)
  have Z1255:=zu 24 0 [25,26,28] (by decide)
  have Z1261:=zu 24 0 [25,28,56] (by decide)
  have Z1296:=zu 24 1 [26,8,56] (by decide)
  have Z1301:=zl 24 1 [25,26,28,16,8] (by decide)
  have Z1302:=zl 24 1 [25,26,28,16,56] (by decide)
  have Z1304:=zl 24 1 [25,26,16,8,56] (by decide)
  have Z1305:=zl 24 1 [25,28,16,8,56] (by decide)
  have Z1306:=zl 24 1 [26,28,16,8,56] (by decide)
  have Z1308:=zu 25 0 [24,27,29] (by decide)
  have Z1309:=zu 25 0 [24,27,17] (by decide)
  have Z1310:=zu 25 0 [24,27,9] (by decide)
  have Z1311:=zu 25 0 [24,27,57] (by decide)
  have Z1312:=zu 25 0 [24,29,17] (by decide)
  have Z1313:=zu 25 0 [24,29,9] (by decide)
  have Z1314:=zu 25 0 [24,29,57] (by decide)
  have Z1315:=zu 25 0 [24,17,9] (by decide)
  have Z1316:=zu 25 0 [24,17,57] (by decide)
  have Z1317:=zu 25 0 [24,9,57] (by decide)
  have Z1318:=zu 25 0 [27,29,17] (by decide)
  have Z1319:=zu 25 0 [27,29,9] (by decide)
  have Z1320:=zu 25 0 [27,29,57] (by decide)
  have Z1321:=zu 25 0 [27,17,9] (by decide)
  have Z1322:=zu 25 0 [27,17,57] (by decide)
  have Z1323:=zu 25 0 [27,9,57] (by decide)
  have Z1324:=zu 25 0 [29,17,9] (by decide)
  have Z1325:=zu 25 0 [29,17,57] (by decide)
  have Z1326:=zu 25 0 [29,9,57] (by decide)
  have Z1327:=zu 25 0 [17,9,57] (by decide)
  have Z1328:=zl 25 0 [24,27,29,17,9] (by decide)
  have Z1329:=zl 25 0 [24,27,29,17,57] (by decide)
  have Z1330:=zl 25 0 [24,27,29,9,57] (by decide)
  have Z1331:=zl 25 0 [24,27,17,9,57] (by decide)
  have Z1333:=zl 25 0 [27,29,17,9,57] (by decide)
  have Z1360:=m.sepC 26 (by decide)
  have Z1361:=zu 26 0 [27,24,30] (by decide)
  have Z1362:=zu 26 0 [27,24,18] (by decide)
  have Z1365:=zu 26 0 [27,30,18] (by decide)
  have Z1371:=zu 26 0 [24,30,18] (by decide)
  have Z1381:=zl 26 0 [27,24,30,18,10] (by decide)
  have Z1382:=zl 26 0 [27,24,30,18,58] (by decide)
  have Z1383:=zl 26 0 [27,24,30,10,58] (by decide)
  have Z1385:=zl 26 0 [27,30,18,10,58] (by decide)
  have Z1387:=zu 26 1 [27,24,30] (by decide)
  have Z1388:=zu 26 1 [27,24,18] (by decide)
  have Z1389:=zu 26 1 [27,24,10] (by decide)
  have Z1390:=zu 26 1 [27,24,58] (by decide)
  have Z1391:=zu 26 1 [27,30,18] (by decide)
  have Z1392:=zu 26 1 [27,30,10] (by decide)
  have Z1393:=zu 26 1 [27,30,58] (by decide)
  have Z1394:=zu 26 1 [27,18,10] (by decide)
  have Z1395:=zu 26 1 [27,18,58] (by decide)
  have Z1397:=zu 26 1 [24,30,18] (by decide)
  have Z1399:=zu 26 1 [24,30,58] (by decide)
  have Z1400:=zu 26 1 [24,18,10] (by decide)
  have Z1403:=zu 26 1 [30,18,10] (by decide)
  have Z1407:=zl 26 1 [27,24,30,18,10] (by decide)
  have Z1408:=zl 26 1 [27,24,30,18,58] (by decide)
  have Z1409:=zl 26 1 [27,24,30,10,58] (by decide)
  have Z1410:=zl 26 1 [27,24,18,10,58] (by decide)
  have Z1411:=zl 26 1 [27,30,18,10,58] (by decide)
  have Z1412:=zl 26 1 [24,30,18,10,58] (by decide)
  have Z1413:=m.sepC 27 (by decide)
  have Z1414:=zu 27 0 [26,25,31] (by decide)
  have Z1415:=zu 27 0 [26,25,19] (by decide)
  have Z1416:=zu 27 0 [26,25,11] (by decide)
  have Z1417:=zu 27 0 [26,25,59] (by decide)
  have Z1418:=zu 27 0 [26,31,19] (by decide)
  have Z1419:=zu 27 0 [26,31,11] (by decide)
  have Z1420:=zu 27 0 [26,31,59] (by decide)
  have Z1421:=zu 27 0 [26,19,11] (by decide)
  have Z1422:=zu 27 0 [26,19,59] (by decide)
  have Z1423:=zu 27 0 [26,11,59] (by decide)
  have Z1424:=zu 27 0 [25,31,19] (by decide)
  have Z1425:=zu 27 0 [25,31,11] (by decide)
  have Z1426:=zu 27 0 [25,31,59] (by decide)
  have Z1427:=zu 27 0 [25,19,11] (by decide)
  have Z1428:=zu 27 0 [25,19,59] (by decide)
  have Z1429:=zu 27 0 [25,11,59] (by decide)
  have Z1430:=zu 27 0 [31,19,11] (by decide)
  have Z1431:=zu 27 0 [31,19,59] (by decide)
  have Z1432:=zu 27 0 [31,11,59] (by decide)
  have Z1433:=zu 27 0 [19,11,59] (by decide)
  have Z1444:=zu 27 1 [26,31,19] (by decide)
  have Z1445:=zu 27 1 [26,31,11] (by decide)
  have Z1447:=zu 27 1 [26,19,11] (by decide)
  have Z1456:=zu 27 1 [31,19,11] (by decide)
  have Z1460:=zl 27 1 [26,25,31,19,11] (by decide)
  have Z1461:=zl 27 1 [26,25,31,19,59] (by decide)
  have Z1462:=zl 27 1 [26,25,31,11,59] (by decide)
  have Z1463:=zl 27 1 [26,25,19,11,59] (by decide)
  have Z1464:=zl 27 1 [26,31,19,11,59] (by decide)
  have Z1465:=zl 27 1 [25,31,19,11,59] (by decide)
  have Z1467:=zu 28 0 [29,30,24] (by decide)
  have Z1468:=zu 28 0 [29,30,20] (by decide)
  have Z1471:=zu 28 0 [29,24,20] (by decide)
  have Z1477:=zu 28 0 [30,24,20] (by decide)
  have Z1480:=zu 28 0 [30,20,12] (by decide)
  have Z1487:=zl 28 0 [29,30,24,20,12] (by decide)
  have Z1488:=zl 28 0 [29,30,24,20,60] (by decide)
  have Z1489:=zl 28 0 [29,30,24,12,60] (by decide)
  have Z1519:=m.sepC 29 (by decide)
  have Z1520:=zu 29 0 [28,31,25] (by decide)
  have Z1524:=zu 29 0 [28,25,21] (by decide)
  have Z1559:=zu 29 1 [31,21,13] (by decide)
  have Z1567:=zl 29 1 [28,31,25,21,61] (by decide)
  have Z1572:=m.sepC 30 (by decide)
  have Z1573:=zu 30 0 [31,28,26] (by decide)
  have Z1574:=zu 30 0 [31,28,22] (by decide)
  have Z1575:=zu 30 0 [31,28,14] (by decide)
  have Z1576:=zu 30 0 [31,28,62] (by decide)
  have Z1577:=zu 30 0 [31,26,22] (by decide)
  have Z1578:=zu 30 0 [31,26,14] (by decide)
  have Z1580:=zu 30 0 [31,22,14] (by decide)
  have Z1581:=zu 30 0 [31,22,62] (by decide)
  have Z1582:=zu 30 0 [31,14,62] (by decide)
  have Z1583:=zu 30 0 [28,26,22] (by decide)
  have Z1584:=zu 30 0 [28,26,14] (by decide)
  have Z1585:=zu 30 0 [28,26,62] (by decide)
  have Z1586:=zu 30 0 [28,22,14] (by decide)
  have Z1587:=zu 30 0 [28,22,62] (by decide)
  have Z1588:=zu 30 0 [28,14,62] (by decide)
  have Z1589:=zu 30 0 [26,22,14] (by decide)
  have Z1590:=zu 30 0 [26,22,62] (by decide)
  have Z1591:=zu 30 0 [26,14,62] (by decide)
  have Z1592:=zu 30 0 [22,14,62] (by decide)
  have Z1603:=zu 30 1 [31,26,22] (by decide)
  have Z1604:=zu 30 1 [31,26,14] (by decide)
  have Z1605:=zu 30 1 [31,26,62] (by decide)
  have Z1606:=zu 30 1 [31,22,14] (by decide)
  have Z1607:=zu 30 1 [31,22,62] (by decide)
  have Z1608:=zu 30 1 [31,14,62] (by decide)
  have Z1615:=zu 30 1 [26,22,14] (by decide)
  have Z1616:=zu 30 1 [26,22,62] (by decide)
  have Z1617:=zu 30 1 [26,14,62] (by decide)
  have Z1618:=zu 30 1 [22,14,62] (by decide)
  have Z1619:=zl 30 1 [31,28,26,22,14] (by decide)
  have Z1620:=zl 30 1 [31,28,26,22,62] (by decide)
  have Z1621:=zl 30 1 [31,28,26,14,62] (by decide)
  have Z1622:=zl 30 1 [31,28,22,14,62] (by decide)
  have Z1624:=zl 30 1 [28,26,22,14,62] (by decide)
  have Z1625:=m.sepC 31 (by decide)
  have Z1627:=zu 31 0 [30,29,23] (by decide)
  have Z1628:=zu 31 0 [30,29,15] (by decide)
  have Z1631:=zu 31 0 [30,27,15] (by decide)
  have Z1633:=zu 31 0 [30,23,15] (by decide)
  have Z1636:=zu 31 0 [29,27,23] (by decide)
  have Z1637:=zu 31 0 [29,27,15] (by decide)
  have Z1639:=zu 31 0 [29,23,15] (by decide)
  have Z1642:=zu 31 0 [27,23,15] (by decide)
  have Z1647:=zl 31 0 [30,29,27,23,63] (by decide)
  have Z1652:=zu 31 1 [30,29,27] (by decide)
  have Z1655:=zu 31 1 [30,29,63] (by decide)
  have Z1658:=zu 31 1 [30,27,63] (by decide)
  have Z1664:=zu 31 1 [29,27,63] (by decide)
  have Z1672:=zl 31 1 [30,29,27,23,15] (by decide)
  have Z1673:=zl 31 1 [30,29,27,23,63] (by decide)
  have Z1674:=zl 31 1 [30,29,27,15,63] (by decide)
  have Z1675:=zl 31 1 [30,29,23,15,63] (by decide)
  have Z1676:=zl 31 1 [30,27,23,15,63] (by decide)
  have Z1677:=zl 31 1 [29,27,23,15,63] (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1742:=zu 33 0 [35,37,41] (by decide)
  have Z1744:=zu 33 0 [35,37,1] (by decide)
  have Z1754:=zl 33 0 [32,35,37,49,1] (by decide)
  have Z1755:=zl 33 0 [32,35,41,49,1] (by decide)
  have Z1756:=zl 33 0 [32,37,41,49,1] (by decide)
  have Z1768:=zu 33 1 [35,37,41] (by decide)
  have Z1770:=zu 33 1 [35,37,1] (by decide)
  have Z1771:=zu 33 1 [35,41,49] (by decide)
  have Z1772:=zu 33 1 [35,41,1] (by decide)
  have Z1775:=zu 33 1 [37,41,1] (by decide)
  have Z1776:=zu 33 1 [37,49,1] (by decide)
  have Z1777:=zu 33 1 [41,49,1] (by decide)
  have Z1778:=zl 33 1 [32,35,37,41,49] (by decide)
  have Z1779:=zl 33 1 [32,35,37,41,1] (by decide)
  have Z1780:=zl 33 1 [32,35,37,49,1] (by decide)
  have Z1781:=zl 33 1 [32,35,41,49,1] (by decide)
  have Z1782:=zl 33 1 [32,37,41,49,1] (by decide)
  have Z1784:=m.sepC 34 (by decide)
  have Z1807:=zl 34 0 [35,32,38,50,2] (by decide)
  have Z1833:=zl 34 1 [35,32,38,50,2] (by decide)
  have Z1837:=m.sepC 35 (by decide)
  have Z1838:=zu 35 0 [34,33,39] (by decide)
  have Z1840:=zu 35 0 [34,33,51] (by decide)
  have Z1841:=zu 35 0 [34,33,3] (by decide)
  have Z1847:=zu 35 0 [34,51,3] (by decide)
  have Z1849:=zu 35 0 [33,39,51] (by decide)
  have Z1850:=zu 35 0 [33,39,3] (by decide)
  have Z1853:=zu 35 0 [33,51,3] (by decide)
  have Z1856:=zu 35 0 [39,51,3] (by decide)
  have Z1858:=zl 35 0 [34,33,39,43,51] (by decide)
  have Z1859:=zl 35 0 [34,33,39,43,3] (by decide)
  have Z1862:=zl 35 0 [34,39,43,51,3] (by decide)
  have Z1863:=zl 35 0 [33,39,43,51,3] (by decide)
  have Z1864:=zu 35 1 [34,33,39] (by decide)
  have Z1866:=zu 35 1 [34,33,51] (by decide)
  have Z1867:=zu 35 1 [34,33,3] (by decide)
  have Z1869:=zu 35 1 [34,39,51] (by decide)
  have Z1870:=zu 35 1 [34,39,3] (by decide)
  have Z1875:=zu 35 1 [33,39,51] (by decide)
  have Z1876:=zu 35 1 [33,39,3] (by decide)
  have Z1878:=zu 35 1 [33,43,3] (by decide)
  have Z1879:=zu 35 1 [33,51,3] (by decide)
  have Z1880:=zu 35 1 [39,43,51] (by decide)
  have Z1881:=zu 35 1 [39,43,3] (by decide)
  have Z1882:=zu 35 1 [39,51,3] (by decide)
  have Z1884:=zl 35 1 [34,33,39,43,51] (by decide)
  have Z1885:=zl 35 1 [34,33,39,43,3] (by decide)
  have Z1886:=zl 35 1 [34,33,39,51,3] (by decide)
  have Z1887:=zl 35 1 [34,33,43,51,3] (by decide)
  have Z1888:=zl 35 1 [34,39,43,51,3] (by decide)
  have Z1889:=zl 35 1 [33,39,43,51,3] (by decide)
  have Z1890:=m.sepC 36 (by decide)
  have Z1939:=zl 36 1 [37,38,32,52,4] (by decide)
  have Z1943:=m.sepC 37 (by decide)
  have Z1950:=zu 37 0 [36,33,5] (by decide)
  have Z1955:=zu 37 0 [39,33,53] (by decide)
  have Z1956:=zu 37 0 [39,33,5] (by decide)
  have Z1959:=zu 37 0 [39,53,5] (by decide)
  have Z1962:=zu 37 0 [33,53,5] (by decide)
  have Z1964:=zl 37 0 [36,39,33,45,53] (by decide)
  have Z1972:=zu 37 1 [36,39,53] (by decide)
  have Z1975:=zu 37 1 [36,33,53] (by decide)
  have Z1981:=zu 37 1 [39,33,53] (by decide)
  have Z1983:=zu 37 1 [39,45,53] (by decide)
  have Z1986:=zu 37 1 [33,45,53] (by decide)
  have Z1990:=zl 37 1 [36,39,33,45,53] (by decide)
  have Z1991:=zl 37 1 [36,39,33,45,5] (by decide)
  have Z1992:=zl 37 1 [36,39,33,53,5] (by decide)
  have Z1993:=zl 37 1 [36,39,45,53,5] (by decide)
  have Z1994:=zl 37 1 [36,33,45,53,5] (by decide)
  have Z1995:=zl 37 1 [39,33,45,53,5] (by decide)
  have Z1996:=m.sepC 38 (by decide)
  have Z2006:=zu 38 0 [39,54,6] (by decide)
  have Z2017:=zl 38 0 [39,36,34,46,54] (by decide)
  have Z2018:=zl 38 0 [39,36,34,46,6] (by decide)
  have Z2020:=zl 38 0 [39,36,46,54,6] (by decide)
  have Z2021:=zl 38 0 [39,34,46,54,6] (by decide)
  have Z2022:=zl 38 0 [36,34,46,54,6] (by decide)
  have Z2023:=zu 38 1 [39,36,34] (by decide)
  have Z2025:=zu 38 1 [39,36,54] (by decide)
  have Z2026:=zu 38 1 [39,36,6] (by decide)
  have Z2028:=zu 38 1 [39,34,54] (by decide)
  have Z2029:=zu 38 1 [39,34,6] (by decide)
  have Z2032:=zu 38 1 [39,54,6] (by decide)
  have Z2041:=zu 38 1 [34,54,6] (by decide)
  have Z2043:=zl 38 1 [39,36,34,46,54] (by decide)
  have Z2044:=zl 38 1 [39,36,34,46,6] (by decide)
  have Z2046:=zl 38 1 [39,36,46,54,6] (by decide)
  have Z2047:=zl 38 1 [39,34,46,54,6] (by decide)
  have Z2048:=zl 38 1 [36,34,46,54,6] (by decide)
  have Z2049:=m.sepC 39 (by decide)
  have Z2050:=zu 39 0 [38,37,35] (by decide)
  have Z2051:=zu 39 0 [38,37,47] (by decide)
  have Z2052:=zu 39 0 [38,37,55] (by decide)
  have Z2054:=zu 39 0 [38,35,47] (by decide)
  have Z2055:=zu 39 0 [38,35,55] (by decide)
  have Z2057:=zu 39 0 [38,47,55] (by decide)
  have Z2060:=zu 39 0 [37,35,47] (by decide)
  have Z2061:=zu 39 0 [37,35,55] (by decide)
  have Z2063:=zu 39 0 [37,47,55] (by decide)
  have Z2066:=zu 39 0 [35,47,55] (by decide)
  have Z2076:=zu 39 1 [38,37,35] (by decide)
  have Z2077:=zu 39 1 [38,37,47] (by decide)
  have Z2079:=zu 39 1 [38,37,7] (by decide)
  have Z2080:=zu 39 1 [38,35,47] (by decide)
  have Z2082:=zu 39 1 [38,35,7] (by decide)
  have Z2084:=zu 39 1 [38,47,7] (by decide)
  have Z2086:=zu 39 1 [37,35,47] (by decide)
  have Z2088:=zu 39 1 [37,35,7] (by decide)
  have Z2090:=zu 39 1 [37,47,7] (by decide)
  have Z2093:=zu 39 1 [35,47,7] (by decide)
  have Z2096:=zl 39 1 [38,37,35,47,55] (by decide)
  have Z2098:=zl 39 1 [38,37,35,55,7] (by decide)
  have Z2099:=zl 39 1 [38,37,47,55,7] (by decide)
  have Z2100:=zl 39 1 [38,35,47,55,7] (by decide)
  have Z2101:=zl 39 1 [37,35,47,55,7] (by decide)
  have Z2155:=m.sepC 41 (by decide)
  have Z2175:=zu 41 0 [33,57,9] (by decide)
  have Z2176:=zl 41 0 [40,43,45,33,57] (by decide)
  have Z2177:=zl 41 0 [40,43,45,33,9] (by decide)
  have Z2178:=zl 41 0 [40,43,45,57,9] (by decide)
  have Z2179:=zl 41 0 [40,43,33,57,9] (by decide)
  have Z2195:=zu 41 1 [43,33,57] (by decide)
  have Z2196:=zu 41 1 [43,33,9] (by decide)
  have Z2197:=zu 41 1 [43,57,9] (by decide)
  have Z2201:=zu 41 1 [33,57,9] (by decide)
  have Z2202:=zl 41 1 [40,43,45,33,57] (by decide)
  have Z2203:=zl 41 1 [40,43,45,33,9] (by decide)
  have Z2204:=zl 41 1 [40,43,45,57,9] (by decide)
  have Z2205:=zl 41 1 [40,43,33,57,9] (by decide)
  have Z2206:=zl 41 1 [40,45,33,57,9] (by decide)
  have Z2225:=zl 42 0 [43,40,46,34,58,10] (by decide)
  have Z2241:=zl 42 1 [43,40,46,34,58,10] (by decide)
  have Z2242:=m.sepC 43 (by decide)
  have Z2294:=zl 43 1 [41,47,35,59,11] (by decide)
  have Z2312:=zl 44 0 [45,46,40,36,60,12] (by decide)
  have Z2328:=zl 44 1 [45,46,40,36,60,12] (by decide)
  have Z2329:=m.sepC 45 (by decide)
  have Z2359:=zu 45 1 [44,47,13] (by decide)
  have Z2362:=zu 45 1 [44,41,13] (by decide)
  have Z2364:=zu 45 1 [44,37,13] (by decide)
  have Z2435:=m.sepC 47 (by decide)
  have Z2456:=zl 47 0 [46,45,43,39,63] (by decide)
  have Z2478:=zu 47 1 [43,39,63] (by decide)
  have Z2482:=zl 47 1 [46,45,43,39,63] (by decide)
  have Z2483:=zl 47 1 [46,45,43,39,15] (by decide)
  have Z2484:=zl 47 1 [46,45,43,63,15] (by decide)
  have Z2485:=zl 47 1 [46,45,39,63,15] (by decide)
  have Z2486:=zl 47 1 [46,43,39,63,15] (by decide)
  have Z2505:=zl 48 0 [49,50,52,56,32,16] (by decide)
  have Z2521:=zl 48 1 [49,50,52,56,32,16] (by decide)
  have Z2522:=m.sepC 49 (by decide)
  have Z2574:=zl 49 1 [51,53,57,33,17] (by decide)
  have Z2575:=m.sepC 50 (by decide)
  have Z2626:=zl 50 1 [51,54,58,34,18] (by decide)
  have Z2628:=m.sepC 51 (by decide)
  have Z2633:=zu 51 0 [50,55,59] (by decide)
  have Z2645:=zu 51 0 [55,59,35] (by decide)
  have Z2646:=zu 51 0 [55,59,19] (by decide)
  have Z2647:=zu 51 0 [55,35,19] (by decide)
  have Z2648:=zu 51 0 [59,35,19] (by decide)
  have Z2664:=zu 51 1 [50,35,19] (by decide)
  have Z2670:=zu 51 1 [49,35,19] (by decide)
  have Z2675:=zl 51 1 [50,49,55,59,35] (by decide)
  have Z2676:=zl 51 1 [50,49,55,59,19] (by decide)
  have Z2677:=zl 51 1 [50,49,55,35,19] (by decide)
  have Z2678:=zl 51 1 [50,49,59,35,19] (by decide)
  have Z2679:=zl 51 1 [50,55,59,35,19] (by decide)
  have Z2680:=zl 51 1 [49,55,59,35,19] (by decide)
  have Z2681:=m.sepC 52 (by decide)
  have Z2734:=m.sepC 53 (by decide)
  have Z2750:=zu 53 0 [55,37,21] (by decide)
  have Z2759:=zl 53 0 [52,49,61,37,21] (by decide)
  have Z2770:=zu 53 1 [52,37,21] (by decide)
  have Z2779:=zu 53 1 [49,37,21] (by decide)
  have Z2781:=zl 53 1 [52,55,49,61,37] (by decide)
  have Z2782:=zl 53 1 [52,55,49,61,21] (by decide)
  have Z2783:=zl 53 1 [52,55,49,37,21] (by decide)
  have Z2784:=zl 53 1 [52,55,61,37,21] (by decide)
  have Z2785:=zl 53 1 [52,49,61,37,21] (by decide)
  have Z2786:=zl 53 1 [55,49,61,37,21] (by decide)
  have Z2787:=m.sepC 54 (by decide)
  have Z2795:=zu 54 0 [55,62,38] (by decide)
  have Z2796:=zu 54 0 [55,62,22] (by decide)
  have Z2797:=zu 54 0 [55,38,22] (by decide)
  have Z2807:=zu 54 0 [62,38,22] (by decide)
  have Z2813:=zl 54 0 [52,50,62,38,22] (by decide)
  have Z2827:=zu 54 1 [52,62,38] (by decide)
  have Z2828:=zu 54 1 [52,62,22] (by decide)
  have Z2829:=zu 54 1 [52,38,22] (by decide)
  have Z2830:=zu 54 1 [50,62,38] (by decide)
  have Z2831:=zu 54 1 [50,62,22] (by decide)
  have Z2832:=zu 54 1 [50,38,22] (by decide)
  have Z2833:=zu 54 1 [62,38,22] (by decide)
  have Z2834:=zl 54 1 [55,52,50,62,38] (by decide)
  have Z2835:=zl 54 1 [55,52,50,62,22] (by decide)
  have Z2836:=zl 54 1 [55,52,50,38,22] (by decide)
  have Z2837:=zl 54 1 [55,52,62,38,22] (by decide)
  have Z2838:=zl 54 1 [55,50,62,38,22] (by decide)
  have Z2839:=zl 54 1 [52,50,62,38,22] (by decide)
  have Z2841:=zu 55 0 [54,53,51] (by decide)
  have Z2843:=zu 55 0 [54,53,39] (by decide)
  have Z2844:=zu 55 0 [54,53,23] (by decide)
  have Z2846:=zu 55 0 [54,51,39] (by decide)
  have Z2847:=zu 55 0 [54,51,23] (by decide)
  have Z2850:=zu 55 0 [54,39,23] (by decide)
  have Z2852:=zu 55 0 [53,51,39] (by decide)
  have Z2853:=zu 55 0 [53,51,23] (by decide)
  have Z2856:=zu 55 0 [53,39,23] (by decide)
  have Z2859:=zu 55 0 [51,39,23] (by decide)
  have Z2861:=zl 55 0 [54,53,51,63,39] (by decide)
  have Z2865:=zl 55 0 [54,51,63,39,23] (by decide)
  have Z2893:=m.sepC 56 (by decide)
  have Z2942:=zl 56 1 [57,58,60,40,24] (by decide)
  have Z2946:=m.sepC 57 (by decide)
  have Z2962:=zu 57 0 [59,41,25] (by decide)
  have Z2993:=zl 57 1 [56,59,61,49,41] (by decide)
  have Z2994:=zl 57 1 [56,59,61,49,25] (by decide)
  have Z2995:=zl 57 1 [56,59,61,41,25] (by decide)
  have Z2996:=zl 57 1 [56,59,49,41,25] (by decide)
  have Z2997:=zl 57 1 [56,61,49,41,25] (by decide)
  have Z2998:=zl 57 1 [59,61,49,41,25] (by decide)
  have Z2999:=m.sepC 58 (by decide)
  have Z3047:=zl 58 1 [59,56,62,50,26] (by decide)
  have Z3067:=zu 59 0 [57,51,27] (by decide)
  have Z3073:=zl 59 0 [58,57,63,51,43] (by decide)
  have Z3074:=zl 59 0 [58,57,63,51,27] (by decide)
  have Z3075:=zl 59 0 [58,57,63,43,27] (by decide)
  have Z3076:=zl 59 0 [58,57,51,43,27] (by decide)
  have Z3077:=zl 59 0 [58,63,51,43,27] (by decide)
  have Z3078:=zl 59 0 [57,63,51,43,27] (by decide)
  have Z3105:=m.sepC 60 (by decide)
  have Z3121:=zu 60 0 [62,44,28] (by decide)
  have Z3153:=zl 60 1 [61,62,56,52,28] (by decide)
  have Z3211:=m.sepC 62 (by decide)
  have Z3232:=zl 62 0 [63,60,58,54,46] (by decide)
  have Z3234:=zl 62 0 [63,60,58,46,30] (by decide)
  have Z3235:=zl 62 0 [63,60,54,46,30] (by decide)
  have Z3236:=zl 62 0 [63,58,54,46,30] (by decide)
  have Z3237:=zl 62 0 [60,58,54,46,30] (by decide)
  have Z3238:=zu 62 1 [63,60,58] (by decide)
  have Z3239:=zu 62 1 [63,60,54] (by decide)
  have Z3241:=zu 62 1 [63,60,30] (by decide)
  have Z3242:=zu 62 1 [63,58,54] (by decide)
  have Z3244:=zu 62 1 [63,58,30] (by decide)
  have Z3246:=zu 62 1 [63,54,30] (by decide)
  have Z3252:=zu 62 1 [60,54,30] (by decide)
  have Z3258:=zl 62 1 [63,60,58,54,46] (by decide)
  have Z3260:=zl 62 1 [63,60,58,46,30] (by decide)
  have Z3261:=zl 62 1 [63,60,54,46,30] (by decide)
  have Z3262:=zl 62 1 [63,58,54,46,30] (by decide)
  have Z3263:=zl 62 1 [60,58,54,46,30] (by decide)
  have Z3300:=zu 63 1 [62,47,31] (by decide)
  have Z3311:=zl 63 1 [62,61,59,55,47] (by decide)
  have Z3312:=zl 63 1 [62,61,59,55,31] (by decide)
  have Z3313:=zl 63 1 [62,61,59,47,31] (by decide)
  have Z3314:=zl 63 1 [62,61,55,47,31] (by decide)
  have Z3315:=zl 63 1 [62,59,55,47,31] (by decide)
  have Z3316:=zl 63 1 [61,59,55,47,31] (by decide)
  have Z3317:=zb 0 0 (by decide)
  have Z3318:=m.conC 0 (by decide)
  have Z3319:=zb 0 1 (by decide)
  have Z3320:=m.conC 1 (by decide)
  have Z3321:=zb 0 2 (by decide)
  have Z3322:=m.conC 2 (by decide)
  have Z3325:=zb 0 4 (by decide)
  have Z3328:=m.conC 5 (by decide)
  have Z3335:=m.conC 9 (by decide)
  have Z3337:=m.conC 10 (by decide)
  have Z3339:=m.conC 11 (by decide)
  have Z3351:=zb 3 0 (by decide)
  have Z3352:=zb 3 1 (by decide)
  have Z3353:=zb 3 2 (by decide)
  have Z3355:=zb 3 3 (by decide)
  have Z3357:=zb 3 4 (by decide)
  have Z3359:=zb 3 5 (by decide)
  have Z3372:=zb 5 0 (by decide)
  have Z3373:=zb 5 1 (by decide)
  have Z3375:=zb 5 2 (by decide)
  have Z3376:=zb 5 3 (by decide)
  have Z3378:=zb 5 4 (by decide)
  have Z3380:=zb 5 5 (by decide)
  have Z3382:=zb 6 0 (by decide)
  have Z3384:=zb 6 1 (by decide)
  have Z3388:=zb 6 4 (by decide)
  have Z3403:=zb 8 1 (by decide)
  have Z3412:=zb 9 0 (by decide)
  have Z3432:=zb 11 0 (by decide)
  have Z3436:=zb 11 3 (by decide)
  have Z3437:=zb 11 4 (by decide)
  have Z3439:=zb 11 5 (by decide)
  have Z3460:=zb 14 0 (by decide)
  have Z3463:=zb 14 2 (by decide)
  have Z3464:=zb 14 3 (by decide)
  have Z3465:=zb 14 4 (by decide)
  have Z3467:=zb 14 5 (by decide)
  have Z3470:=zb 15 1 (by decide)
  have Z3471:=zb 15 2 (by decide)
  have Z3472:=zb 15 3 (by decide)
  have Z3488:=zb 17 0 (by decide)
  have Z3489:=zb 17 1 (by decide)
  have Z3491:=zb 17 2 (by decide)
  have Z3495:=zb 17 4 (by decide)
  have Z3496:=zb 17 5 (by decide)
  have Z3498:=zb 18 0 (by decide)
  have Z3500:=zb 18 1 (by decide)
  have Z3501:=zb 18 2 (by decide)
  have Z3505:=zb 18 4 (by decide)
  have Z3506:=zb 18 5 (by decide)
  have Z3517:=zb 20 0 (by decide)
  have Z3519:=zb 20 1 (by decide)
  have Z3521:=zb 20 2 (by decide)
  have Z3524:=zb 20 4 (by decide)
  have Z3525:=zb 20 5 (by decide)
  have Z3545:=zb 23 0 (by decide)
  have Z3546:=zb 23 1 (by decide)
  have Z3547:=zb 23 2 (by decide)
  intro h8 h16 h26 h29 h56 h62 h64 h70 h78 h88 h90 h93 h120 h124 h126
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u14 := (R u78 (m.sepC 13 (by decide)) 78)
  have u80 := (R u16 (m.sepC 15 (by decide)) 16)
  have u43 := (m.pinC 42 0 (by decide))
  have u107 := (m.pinC 42 1 (by decide))
  have u45 := (m.pinC 44 0 (by decide))
  have u109 := (m.pinC 44 1 (by decide))
  have u49 := (m.pinC 48 0 (by decide))
  have u113 := (m.pinC 48 1 (by decide))
  have bk1 := C4Bank424224423x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk43 := C4Bank424224423x43 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u43 (@R f) m.upC
  have bk45 := C4Bank424224423x45 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u45 (@R f) m.upC
  have bk49 := C4Bank424224423x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk65 := C4Bank424224423x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk107 := C4Bank424224423x107 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u107 (@R f) m.upC
  have bk109 := C4Bank424224423x109 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u109 (@R f) m.upC
  have bk113 := C4Bank424224423x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have good : Claims4 f s34646 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.1.2.1,(zb 23 4 (by decide)),(zp false [24,27,29] [] 0 0 (by decide)),bk1.1.1.1.1.2.1⟩,⟨Z994,(R (R (R (zp true [7,47,61] [] 0 0 (by decide)) u8 8) u62 62) u126 126),Z994,Z994⟩,⟨(R Z1621 u93 93),(R (R (zp false [5,63] [46] 0 1 (by decide)) u64 64) u70 70),(R Z1621 u93 93),(R Z1621 u93 93)⟩,⟨(R u109 bk107.2.2.1.2.1.1 109),(R (zp false [6,20,23] [] 0 0 (by decide)) u88 88),(R u109 bk107.2.2.1.2.1.1 109),(R u109 bk107.2.2.1.2.1.1 109)⟩⟩,⟨⟨Z178,(m.conC 9 (by decide)),(zp false [29,39,53] [] 0 0 (by decide)),Z178⟩,⟨Z1114,(zp true [14,26,62] [] 0 0 (by decide)),Z1114,Z1114⟩,⟨Z1853,(zp false [29,53] [46] 0 1 (by decide)),Z1853,Z1853⟩,⟨Z2626,(zp false [9,39,57] [] 0 0 (by decide)),Z2626,Z2626⟩⟩,⟨⟨(R (R Z402 u70 70) u88 88),(zp true [19,38] [16] 1 0 (by decide)),(R (R Z402 u70 70) u88 88),(R (R Z402 u70 70) u88 88)⟩,⟨(R u26 Z1309 26),(R (R (zp true [21,61,62] [] 0 0 (by decide)) u62 62) u126 126),(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨Z2044,(zp false [3,27,30] [] 0 0 (by decide)),Z2044,Z2044⟩,⟨(R u56 Z2850 56),(R (zp false [17,33,63] [] 0 0 (by decide)) u64 64),(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨(R (R u78 (R Z718 u70 70) 78) u80 80),(R (zp true [7,11,14] [] 0 0 (by decide)) u8 8),(R (R u78 (R Z718 u70 70) 78) u80 80),(R (R u78 (R Z718 u70 70) 78) u80 80)⟩,⟨(R u26 Z1425 26),(R (R (zp true [31,38,61] [] 0 0 (by decide)) u62 62) u126 126),(R u26 Z1425 26),(R u26 Z1425 26)⟩,⟨bk107.1.2.2.1.1,(R (R (zp false [5,23,27] [] 0 0 (by decide)) u70 70) u88 88),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩,⟨(R (R (R Z3311 u120 120) u124 124) u126 126),(zp false [20,30,57] [] 0 0 (by decide)),(R (R (R Z3311 u120 120) u124 124) u126 126),(R (R (R Z3311 u120 120) u124 124) u126 126)⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.1,(zb 31 3 (by decide)),(zp false [24,30,57] [] 0 0 (by decide)),bk65.1.2.1.1.1⟩,⟨Z1017,(zp true [11,26,31] [] 0 0 (by decide)),Z1017,Z1017⟩,⟨Z1664,(zp false [17,53] [40] 1 0 (by decide)),Z1664,Z1664⟩,⟨bk113.1.1.1.2.2.2,(zp false [6,29,54] [] 0 0 (by decide)),bk113.1.1.1.2.2.2,bk113.1.1.1.2.2.2⟩⟩,⟨⟨Z194,(zb 62 2 (by decide)),(zp false [30,39,57] [] 0 0 (by decide)),Z194⟩,⟨Z1152,(R (R (zp true [14,37,61] [] 0 0 (by decide)) u62 62) u126 126),Z1152,Z1152⟩,⟨Z1881,(R (zp false [57,63] [46] 0 1 (by decide)) u64 64),Z1881,Z1881⟩,⟨bk49.2.2.1.1.2.2,(R (zp false [17,18,63] [] 0 0 (by decide)) u64 64),bk49.2.2.1.1.2.2,bk49.2.2.1.1.2.2⟩⟩,⟨⟨(R u78 Z492 78),(R (zp true [22,59] [32] 0 1 (by decide)) u124 124),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨(R u26 Z1325 26),(R (zp true [22,35,59] [] 0 0 (by decide)) u124 124),(R u26 Z1325 26),(R u26 Z1325 26)⟩,⟨Z2077,(zp false [3,39,51] [] 0 0 (by decide)),Z2077,Z2077⟩,⟨(R u26 Z2962 26),(zp false [18,20,53] [] 0 0 (by decide)),(R u26 Z2962 26),(R u26 Z2962 26)⟩⟩,⟨⟨(R u16 Z783 16),(R (zp true [7,14,38] [] 0 0 (by decide)) u8 8),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R (R Z1463 u90 90) u124 124),(R (zp true [35,41,59] [] 0 0 (by decide)) u124 124),(R (R Z1463 u90 90) u124 124),(R (R Z1463 u90 90) u124 124)⟩,⟨bk43.2.1.1.2.2.1,(R (zp false [5,27,29] [] 0 0 (by decide)) u70 70),bk43.2.1.1.2.2.1,bk43.2.1.1.2.2.1⟩,⟨Z3339,(R (zp false [23,24,39] [] 0 0 (by decide)) u88 88),Z3339,Z3339⟩⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(zb 38 2 (by decide)),(R (zp false [27,29,63] [] 0 0 (by decide)) u64 64),bk65.1.2.2.2.1.1⟩,⟨Z1042,(R (R (zp true [11,35,61] [] 0 0 (by decide)) u62 62) u126 126),Z1042,Z1042⟩,⟨Z1755,(zp false [20,54] [40] 1 0 (by decide)),Z1755,Z1755⟩,⟨bk49.1.2.2.1.1,(zp false [9,17,57] [] 0 0 (by decide)),bk49.1.2.2.1.1,bk49.1.2.2.1.1⟩⟩,⟨⟨Z300,(R (R (zp true [7,59] [16] 1 0 (by decide)) u8 8) u124 124),(R (zp false [33,51,63] [] 0 0 (by decide)) u64 64),Z300⟩,⟨Z1185,(zp true [19,26,31] [] 0 0 (by decide)),Z1185,Z1185⟩,⟨Z1950,(R (zp false [3,9,63] [] 0 0 (by decide)) u64 64),Z1950,Z1950⟩,⟨Z2770,(R (zp false [17,23,54] [] 0 0 (by decide)) u88 88),Z2770,Z2770⟩⟩,⟨⟨bk107.1.1.1.2.1.2,(R (zp true [31,59] [32] 0 1 (by decide)) u124 124),bk107.1.1.1.2.1.2,bk107.1.1.1.2.1.2⟩,⟨Z1385,(zp true [22,47,62] [] 0 0 (by decide)),Z1385,Z1385⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(R (zp false [5,9,24] [] 0 0 (by decide)) u70 70),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩,⟨(R Z3047 u124 124),(zp false [18,29,53] [] 0 0 (by decide)),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨(R u26 Z894 26),(R (zp true [7,22,26] [] 0 0 (by decide)) u8 8),(R u26 Z894 26),(R u26 Z894 26)⟩,⟨Z1572,(zp true [38,41,62] [] 0 0 (by decide)),Z1572,Z1572⟩,⟨bk45.1.2.1.2.1,(R (zp false [5,30,57] [] 0 0 (by decide)) u70 70),bk45.1.2.1.2.1,bk45.1.2.1.2.1⟩,⟨Z3403,(R (zp false [23,29,51] [] 0 0 (by decide)) u88 88),Z3403,Z3403⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(m.conC 4 (by decide)),(R (zp false [27,51,63] [] 0 0 (by decide)) u64 64),bk65.2.1.1.1.2.1⟩,⟨Z1098,(zp true [14,19,35] [] 0 0 (by decide)),Z1098,Z1098⟩,⟨bk43.1.1.2.2.1.2,(zp false [24,33] [40] 1 0 (by decide)),bk43.1.1.2.2.1.2,bk43.1.1.2.2.1.2⟩,⟨bk113.2.1.1.1.1,(zp false [9,24,27] [] 0 0 (by decide)),bk113.2.1.1.1.1,bk113.2.1.1.1.1⟩⟩,⟨⟨Z336,(zp true [14,31] [32] 0 1 (by decide)),(R (zp false [51,57,63] [] 0 0 (by decide)) u64 64),Z336⟩,⟨(R u56 Z1205 56),(R (R (zp true [19,47,61] [] 0 0 (by decide)) u62 62) u126 126),(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨(R Z1995 u70 70),(zp false [3,20,53] [] 0 0 (by decide)),(R Z1995 u70 70),(R Z1995 u70 70)⟩,⟨Z2829,(zp false [17,29,30] [] 0 0 (by decide)),Z2829,Z2829⟩⟩,⟨⟨Z611,(R (R (zp true [38,61] [32] 0 1 (by decide)) u62 62) u126 126),Z611,Z611⟩,⟨Z1409,(R (zp true [26,47,59] [] 0 0 (by decide)) u124 124),Z1409,Z1409⟩,⟨Z2205,(R (zp false [5,17,57] [] 0 0 (by decide)) u70 70),Z2205,Z2205⟩,⟨(R Z3235 u64 64),(R (R (zp false [20,23,63] [] 0 0 (by decide)) u64 64) u88 88),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z968,(R (zp true [7,31,62] [] 0 0 (by decide)) u8 8),Z968,Z968⟩,⟨Z1589,(zp false [3,20] [40] 1 0 (by decide)),Z1589,Z1589⟩,⟨Z2329,(R (zp false [6,9,23] [] 0 0 (by decide)) u88 88),Z2329,Z2329⟩,⟨Z3491,(R (R (zp false [23,33,63] [] 0 0 (by decide)) u64 64) u88 88),Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.1,(zb 25 5 (by decide)),(zp false [24,27,57] [] 0 0 (by decide)),bk65.1.1.1.1.2.1⟩,⟨Z998,(zp true [11,14,35] [] 0 0 (by decide)),Z998,Z998⟩,⟨Z1627,(R (zp false [9,23] [40] 1 0 (by decide)) u88 88),Z1627,Z1627⟩,⟨Z2478,(R (zp false [6,23,30] [] 0 0 (by decide)) u88 88),Z2478,Z2478⟩⟩,⟨⟨Z182,(zb 59 1 (by decide)),(zp false [29,51,53] [] 0 0 (by decide)),Z182⟩,⟨Z1130,(zp true [14,31,41] [] 0 0 (by decide)),Z1130,Z1130⟩,⟨Z1862,(R (zp false [29,63] [46] 0 1 (by decide)) u64 64),Z1862,Z1862⟩,⟨(R u56 Z2646 56),(zp false [9,53,57] [] 0 0 (by decide)),(R u56 Z2646 56),(R u56 Z2646 56)⟩⟩,⟨⟨Z429,(R (zp true [19,59] [32] 0 1 (by decide)) u124 124),Z429,Z429⟩,⟨(R u26 Z1313 26),(zp true [22,26,47] [] 0 0 (by decide)),(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨Z2049,(zp false [3,27,57] [] 0 0 (by decide)),Z2049,Z2049⟩,⟨(R u56 Z2859 56),(R (zp false [17,39,63] [] 0 0 (by decide)) u64 64),(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨(R u78 (R Z722 u70 70) 78),(R (zp true [7,11,35] [] 0 0 (by decide)) u8 8),(R u78 (R Z722 u70 70) 78),(R u78 (R Z722 u70 70) 78)⟩,⟨(R u26 Z1429 26),(R (R (zp true [31,41,61] [] 0 0 (by decide)) u62 62) u126 126),(R u26 Z1429 26),(R u26 Z1429 26)⟩,⟨bk107.1.2.1.2.2.1,(R (R (zp false [5,23,39] [] 0 0 (by decide)) u70 70) u88 88),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩,⟨(R (R Z3315 u120 120) u124 124),(R (zp false [20,39,63] [] 0 0 (by decide)) u64 64),(R (R Z3315 u120 120) u124 124),(R (R Z3315 u120 120) u124 124)⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.1,(zb 33 0 (by decide)),(zp false [24,39,54] [] 0 0 (by decide)),bk1.1.2.1.2.2.1⟩,⟨Z1024,(R (R (zp true [11,26,61] [] 0 0 (by decide)) u62 62) u126 126),Z1024,Z1024⟩,⟨(R (R Z1675 u80 80) u88 88),(R (zp false [17,63] [46] 0 1 (by decide)) u64 64),(R (R Z1675 u80 80) u88 88),(R (R Z1675 u80 80) u88 88)⟩,⟨bk113.1.1.2.2.1,(zp false [6,51,53] [] 0 0 (by decide)),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩⟩,⟨⟨bk65.2.2.1.2.2.1,(R (zp true [7,11] [32] 0 1 (by decide)) u8 8),(zp false [30,53,54] [] 0 0 (by decide)),bk65.2.2.1.2.2.1⟩,⟨Z1156,(R (zp true [14,41,59] [] 0 0 (by decide)) u124 124),Z1156,Z1156⟩,⟨Z1886,(R (zp false [3,5,29] [] 0 0 (by decide)) u70 70),Z1886,Z1886⟩,⟨bk113.2.2.1.2.1,(zp false [17,20,29] [] 0 0 (by decide)),bk113.2.2.1.2.1,bk113.2.2.1.2.1⟩⟩,⟨⟨(R u78 Z503 78),(zp true [26,31] [32] 0 1 (by decide)),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨(R u26 Z1329 26),(R (zp true [22,37,59] [] 0 0 (by decide)) u124 124),(R u26 Z1329 26),(R u26 Z1329 26)⟩,⟨Z2084,(R (zp false [3,39,63] [] 0 0 (by decide)) u64 64),Z2084,Z2084⟩,⟨(R (R Z2996 u90 90) u124 124),(R (zp false [18,23,39] [] 0 0 (by decide)) u88 88),(R (R Z2996 u90 90) u124 124),(R (R Z2996 u90 90) u124 124)⟩⟩,⟨⟨(R u16 (R (R Z798 u8 8) u14 14) 16),(R (zp true [7,14,62] [] 0 0 (by decide)) u8 8),(R u16 (R (R Z798 u8 8) u14 14) 16),(R u16 (R (R Z798 u8 8) u14 14) 16)⟩,⟨(R u29 Z1468 29),(R (R (R (zp true [35,59,61] [] 0 0 (by decide)) u62 62) u124 124) u126 126),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨bk107.2.1.2.1.1,(R (zp false [5,27,53] [] 0 0 (by decide)) u70 70),bk107.2.1.2.1.1,bk107.2.1.2.1.1⟩,⟨Z3355,(R (R (zp false [23,24,63] [] 0 0 (by decide)) u64 64) u88 88),Z3355,Z3355⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.2,(zb 41 0 (by decide)),(R (zp false [27,30,63] [] 0 0 (by decide)) u64 64),bk1.2.1.2.1.2.2⟩,⟨Z1065,(R (R (zp true [11,37,61] [] 0 0 (by decide)) u62 62) u126 126),Z1065,Z1065⟩,⟨Z1771,(R (zp false [23,24] [46] 0 1 (by decide)) u88 88),Z1771,Z1771⟩,⟨bk49.1.2.2.1.2.2,(R (zp false [9,20,23] [] 0 0 (by decide)) u88 88),bk49.1.2.2.1.2.2,bk49.1.2.2.1.2.2⟩⟩,⟨⟨(R Z322 u8 8),(R (R (R (zp true [7,61] [32] 0 1 (by decide)) u8 8) u62 62) u126 126),(zp false [39,51,53] [] 0 0 (by decide)),(R Z322 u8 8)⟩,⟨Z1189,(zp true [19,26,62] [] 0 0 (by decide)),Z1189,Z1189⟩,⟨Z1962,(zp false [3,17,33] [] 0 0 (by decide)),Z1962,Z1962⟩,⟨(R Z2783 u120 120),(zp false [17,24,29] [] 0 0 (by decide)),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z565,(zp true [35,38] [32] 0 1 (by decide)),Z565,Z565⟩,⟨Z1390,(zp true [26,31,47] [] 0 0 (by decide)),Z1390,Z1390⟩,⟨Z2175,(R (R (zp false [5,9,63] [] 0 0 (by decide)) u64 64) u70 70),Z2175,Z2175⟩,⟨(R Z3075 u64 64),(R (zp false [18,51,63] [] 0 0 (by decide)) u64 64),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z922,(R (R (R (zp true [7,22,61] [] 0 0 (by decide)) u8 8) u62 62) u126 126),Z922,Z922⟩,⟨(R u29 Z1576 29),(R (R (R (zp true [38,59,61] [] 0 0 (by decide)) u62 62) u124 124) u126 126),(R u29 Z1576 29),(R u29 Z1576 29)⟩,⟨bk109.1.2.2.2.2.1,(R (zp false [5,39,51] [] 0 0 (by decide)) u70 70),bk109.1.2.2.2.2.1,bk109.1.2.2.2.2.1⟩,⟨Z3437,(R (R (zp false [23,29,63] [] 0 0 (by decide)) u64 64) u88 88),Z3437,Z3437⟩⟩⟩,⟨⟨⟨Z161,(zb 47 3 (by decide)),(zp false [27,54,57] [] 0 0 (by decide)),Z161⟩,⟨Z1102,(R (R (zp true [14,21,61] [] 0 0 (by decide)) u62 62) u126 126),Z1102,Z1102⟩,⟨bk107.1.1.2.2.1.2,(zp false [24,57] [46] 0 0 (by decide)),bk107.1.1.2.2.1.2,bk107.1.1.2.2.1.2⟩,⟨Z2575,(zp false [9,24,57] [] 0 0 (by decide)),Z2575,Z2575⟩⟩,⟨⟨Z343,(zp true [14,47] [32] 0 1 (by decide)),Z343,Z343⟩,⟨(R u56 Z1216 56),(R (R (zp true [21,26,61] [] 0 0 (by decide)) u62 62) u126 126),(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨Z2018,(R (zp false [3,23,29] [] 0 0 (by decide)) u88 88),Z2018,Z2018⟩,⟨Z2833,(zp false [17,29,53] [] 0 0 (by decide)),Z2833,Z2833⟩⟩,⟨⟨Z615,(R (zp true [47,59] [32] 0 1 (by decide)) u124 124),Z615,Z615⟩,⟨Z1413,(R (zp true [26,59,62] [] 0 0 (by decide)) u124 124),Z1413,Z1413⟩,⟨bk43.2.1.1.1.1,(R (zp false [5,18,29] [] 0 0 (by decide)) u70 70),bk43.2.1.1.1.1,bk43.2.1.1.1.1⟩,⟨Z3239,(zp false [20,24,39] [] 0 0 (by decide)),Z3239,Z3239⟩⟩,⟨⟨Z979,(R (R (zp true [7,35,59] [] 0 0 (by decide)) u8 8) u124 124),Z979,Z979⟩,⟨Z1603,(R (zp false [3,63] [46] 0 1 (by decide)) u64 64),Z1603,Z1603⟩,⟨bk109.2.2.1.1.1,(R (zp false [6,17,23] [] 0 0 (by decide)) u88 88),bk109.2.2.1.1.1,bk109.2.2.1.1.1⟩,⟨Z3500,(R (zp false [23,39,57] [] 0 0 (by decide)) u88 88),Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(zb 26 4 (by decide)),(zp false [24,29,39] [] 0 0 (by decide)),bk65.1.1.1.1.2.2⟩,⟨Z1002,(R (R (zp true [11,14,61] [] 0 0 (by decide)) u62 62) u126 126),Z1002,Z1002⟩,⟨Z1636,(R (zp false [9,63] [46] 0 1 (by decide)) u64 64),Z1636,Z1636⟩,⟨(R Z2485 u80 80),(R (R (zp false [6,23,63] [] 0 0 (by decide)) u64 64) u88 88),(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨Z186,(zb 59 4 (by decide)),(zp false [29,53,54] [] 0 0 (by decide)),Z186⟩,⟨(R (R Z1144 u70 70) u88 88),(zp true [14,31,62] [] 0 0 (by decide)),(R (R Z1144 u70 70) u88 88),(R (R Z1144 u70 70) u88 88)⟩,⟨Z1867,(R (zp false [33,63] [46] 0 1 (by decide)) u64 64),Z1867,Z1867⟩,⟨Z2670,(R (zp false [17,18,23] [] 0 0 (by decide)) u88 88),Z2670,Z2670⟩⟩,⟨⟨bk65.2.2.2.1.2.1,(R (zp true [21,59] [32] 0 1 (by decide)) u124 124),bk65.2.2.2.1.2.1,bk65.2.2.2.1.2.1⟩,⟨(R u26 Z1317 26),(zp true [22,31,35] [] 0 0 (by decide)),(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨Z2054,(zp false [3,29,39] [] 0 0 (by decide)),Z2054,Z2054⟩,⟨bk113.2.2.2.1.2.2,(zp false [17,53,54] [] 0 0 (by decide)),bk113.2.2.2.1.2.2,bk113.2.2.2.1.2.2⟩⟩,⟨⟨Z750,(R (R (zp true [7,11,59] [] 0 0 (by decide)) u8 8) u124 124),Z750,Z750⟩,⟨Z1433,(R (R (R (zp true [31,59,61] [] 0 0 (by decide)) u62 62) u124 124) u126 126),Z1433,Z1433⟩,⟨bk43.2.1.2.1.2.2,(R (R (zp false [5,23,57] [] 0 0 (by decide)) u70 70) u88 88),bk43.2.1.2.1.2.2,bk43.2.1.2.1.2.2⟩,⟨Z3319,(zp false [20,53,57] [] 0 0 (by decide)),Z3319,Z3319⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.2,(zb 34 5 (by decide)),(R (zp false [24,51,63] [] 0 0 (by decide)) u64 64),bk1.1.2.1.2.2.2⟩,⟨Z1031,(zp true [11,31,47] [] 0 0 (by decide)),Z1031,Z1031⟩,⟨(R u49 bk1.2.1.2.2.1.2 49),(R (zp false [20,23] [46] 0 1 (by decide)) u88 88),(R u49 bk1.2.1.2.2.1.2 49),(R u49 bk1.2.1.2.2.1.2 49)⟩,⟨bk113.1.1.2.2.2.2,(R (zp false [6,57,63] [] 0 0 (by decide)) u64 64),bk113.1.1.2.2.2.2,bk113.1.1.2.2.2.2⟩⟩,⟨⟨bk65.2.2.1.1.1,(R (zp true [7,22] [16] 1 0 (by decide)) u8 8),(R (zp false [30,54,63] [] 0 0 (by decide)) u64 64),bk65.2.2.1.1.1⟩,⟨Z1160,(zp true [14,47,62] [] 0 0 (by decide)),Z1160,Z1160⟩,⟨Z1890,(R (R (zp false [3,5,63] [] 0 0 (by decide)) u64 64) u70 70),Z1890,Z1890⟩,⟨bk113.2.2.2.1.1,(R (zp false [17,23,24] [] 0 0 (by decide)) u88 88),bk113.2.2.2.1.1,bk113.2.2.2.1.1⟩⟩,⟨⟨bk43.1.1.1.1.2.2,(zp true [26,47] [32] 0 1 (by decide)),bk43.1.1.1.1.2.2,bk43.1.1.1.1.2.2⟩,⟨Z1360,(R (zp true [22,38,59] [] 0 0 (by decide)) u124 124),Z1360,Z1360⟩,⟨Z2093,(R (zp false [5,6,17] [] 0 0 (by decide)) u70 70),Z2093,Z2093⟩,⟨bk43.2.2.2.2.1.2,(R (R (zp false [18,23,63] [] 0 0 (by decide)) u64 64) u88 88),bk43.2.2.2.2.1.2,bk43.2.2.2.2.1.2⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.1 49),(R (zp true [7,19,37] [] 0 0 (by decide)) u8 8),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨(R u29 Z1487 29),(zp true [37,41,47] [] 0 0 (by decide)),(R u29 Z1487 29),(R u29 Z1487 29)⟩,⟨(R Z2294 u124 124),(R (zp false [5,29,33] [] 0 0 (by decide)) u70 70),(R Z2294 u124 124),(R Z2294 u124 124)⟩,⟨Z3373,(R (zp false [23,27,51] [] 0 0 (by decide)) u88 88),Z3373,Z3373⟩⟩⟩,⟨⟨⟨bk1.2.1.1.2.2.1,(zb 41 5 (by decide)),(R (zp false [27,33,63] [] 0 0 (by decide)) u64 64),bk1.2.1.1.2.2.1⟩,⟨(R Z1089 u93 93),(R (R (zp true [11,41,61] [] 0 0 (by decide)) u62 62) u126 126),(R Z1089 u93 93),(R Z1089 u93 93)⟩,⟨Z1777,(R (zp false [23,33] [40] 1 0 (by decide)) u88 88),Z1777,Z1777⟩,⟨bk49.1.2.1.1.2.2,(zp false [9,20,57] [] 0 0 (by decide)),bk49.1.2.1.1.2.2,bk49.1.2.1.1.2.2⟩⟩,⟨⟨Z328,(zp true [11,22] [32] 0 1 (by decide)),(zp false [39,53,54] [] 0 0 (by decide)),Z328⟩,⟨Z1193,(R (R (zp true [19,31,61] [] 0 0 (by decide)) u62 62) u126 126),Z1193,Z1193⟩,⟨Z1981,(R (zp false [3,17,63] [] 0 0 (by decide)) u64 64),Z1981,Z1981⟩,⟨Z2787,(R (zp false [17,24,63] [] 0 0 (by decide)) u64 64),Z2787,Z2787⟩⟩,⟨⟨(R u16 Z582 16),(R (R (zp true [35,61] [32] 0 1 (by decide)) u62 62) u126 126),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨Z1394,(zp true [26,35,47] [] 0 0 (by decide)),Z1394,Z1394⟩,⟨Z2179,(R (zp false [5,17,24] [] 0 0 (by decide)) u70 70),Z2179,Z2179⟩,⟨Z3105,(R (zp false [20,23,27] [] 0 0 (by decide)) u88 88),Z3105,Z3105⟩⟩,⟨⟨(R Z933 u90 90),(R (R (R (zp true [7,26,61] [] 0 0 (by decide)) u8 8) u62 62) u126 126),(R Z933 u90 90),(R Z933 u90 90)⟩,⟨Z1581,(R (R (zp true [41,47,61] [] 0 0 (by decide)) u62 62) u126 126),Z1581,Z1581⟩,⟨bk109.2.1.1.1.2,(R (zp false [5,51,53] [] 0 0 (by decide)) u70 70),bk109.2.1.1.1.2,bk109.2.1.1.1.2⟩,⟨Z3464,(R (zp false [23,30,54] [] 0 0 (by decide)) u88 88),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R Z166 u8 8),(zb 48 4 (by decide)),(zp false [29,30,53] [] 0 0 (by decide)),(R Z166 u8 8)⟩,⟨Z1106,(zp true [14,22,41] [] 0 0 (by decide)),Z1106,Z1106⟩,⟨Z1833,(zp false [27,51] [40] 1 0 (by decide)),Z1833,Z1833⟩,⟨bk113.2.1.2.2.1,(R (zp false [9,27,63] [] 0 0 (by decide)) u64 64),bk113.2.1.2.2.1,bk113.2.1.2.2.1⟩⟩,⟨⟨Z347,(zp true [14,62] [32] 0 1 (by decide)),Z347,Z347⟩,⟨(R u29 (R u26 Z1261 26) 29),(R (zp true [21,35,59] [] 0 0 (by decide)) u124 124),(R u29 (R u26 Z1261 26) 29),(R u29 (R u26 Z1261 26) 29)⟩,⟨Z2023,(R (zp false [3,23,53] [] 0 0 (by decide)) u88 88),Z2023,Z2023⟩,⟨(R Z2837 u120 120),(zp false [17,30,39] [] 0 0 (by decide)),(R Z2837 u120 120),(R Z2837 u120 120)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R (zp true [47,61] [32] 0 1 (by decide)) u62 62) u126 126),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u26 Z1417 26),(zp true [31,35,47] [] 0 0 (by decide)),(R u26 Z1417 26),(R u26 Z1417 26)⟩,⟨(R u43 Z2225 43),(R (zp false [5,20,27] [] 0 0 (by decide)) u70 70),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z3246,(zp false [20,27,39] [] 0 0 (by decide)),Z3246,Z3246⟩⟩,⟨⟨Z985,(R (zp true [7,37,47] [] 0 0 (by decide)) u8 8),Z985,Z985⟩,⟨Z1607,(R (zp false [5,20] [40] 1 0 (by decide)) u70 70),Z1607,Z1607⟩,⟨(R u109 (R u78 Z2362 78) 109),(zp false [6,17,39] [] 0 0 (by decide)),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨Z3517,(R (zp false [23,51,57] [] 0 0 (by decide)) u88 88),Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.1,(m.conC 5 (by decide)),(R (zp false [24,29,63] [] 0 0 (by decide)) u64 64),bk65.1.1.2.1.1⟩,⟨Z1006,(R (zp true [11,19,59] [] 0 0 (by decide)) u124 124),Z1006,Z1006⟩,⟨(R Z1647 u64 64),(R (zp false [17,23] [46] 0 1 (by decide)) u88 88),(R Z1647 u64 64),(R Z1647 u64 64)⟩,⟨bk49.1.1.2.1.2.1,(zp false [6,27,57] [] 0 0 (by decide)),bk49.1.1.2.1.2.1,bk49.1.1.2.1.2.1⟩⟩,⟨⟨Z190,(m.conC 7 (by decide)),(R (zp false [29,57,63] [] 0 0 (by decide)) u64 64),Z190⟩,⟨Z1148,(R (R (zp true [14,35,61] [] 0 0 (by decide)) u62 62) u126 126),Z1148,Z1148⟩,⟨Z1876,(R (zp false [51,63] [40] 1 0 (by decide)) u64 64),Z1876,Z1876⟩,⟨(R Z2678 u124 124),(zp false [17,18,33] [] 0 0 (by decide)),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨(R u26 Z475 26),(zp true [22,26] [32] 0 1 (by decide)),(R u26 Z475 26),(R u26 Z475 26)⟩,⟨(R u26 Z1321 26),(R (R (zp true [22,31,61] [] 0 0 (by decide)) u62 62) u126 126),(R u26 Z1321 26),(R u26 Z1321 26)⟩,⟨(R u56 Z2061 56),(zp false [3,30,39] [] 0 0 (by decide)),(R u56 Z2061 56),(R u56 Z2061 56)⟩,⟨bk113.2.2.2.2.1.2,(R (zp false [17,54,63] [] 0 0 (by decide)) u64 64),bk113.2.2.2.2.1.2,bk113.2.2.2.2.1.2⟩⟩,⟨⟨(R Z773 u80 80),(R (zp true [7,14,26] [] 0 0 (by decide)) u8 8),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1456,(R (zp true [35,37,59] [] 0 0 (by decide)) u124 124),Z1456,Z1456⟩,⟨bk43.2.1.2.2.2.1,(R (zp false [5,24,39] [] 0 0 (by decide)) u70 70),bk43.2.1.2.2.2.1,bk43.2.1.2.2.2.1⟩,⟨Z3325,(R (zp false [23,24,27] [] 0 0 (by decide)) u88 88),Z3325,Z3325⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,(zb 35 3 (by decide)),(R (zp false [24,57,63] [] 0 0 (by decide)) u64 64),bk65.1.2.1.2.2.1⟩,⟨(R Z1038 u88 88),(zp true [11,35,38] [] 0 0 (by decide)),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1731,(zp false [20,33] [40] 1 0 (by decide)),Z1731,Z1731⟩,⟨bk113.1.1.1.1.1,(zp false [9,17,27] [] 0 0 (by decide)),bk113.1.1.1.1.1,bk113.1.1.1.1.1⟩⟩,⟨⟨(R Z270 u8 8),(R (zp true [7,35] [32] 0 1 (by decide)) u8 8),(zp false [33,39,54] [] 0 0 (by decide)),(R Z270 u8 8)⟩,⟨Z1165,(R (R (zp true [19,21,61] [] 0 0 (by decide)) u62 62) u126 126),Z1165,Z1165⟩,⟨bk109.1.1.2.2.2.2,(R (zp false [3,9,23] [] 0 0 (by decide)) u88 88),bk109.1.1.2.2.2.2,bk109.1.1.2.2.2.2⟩,⟨bk113.2.1.2.2.2.1,(R (zp false [17,23,33] [] 0 0 (by decide)) u88 88),bk113.2.1.2.2.2.1,bk113.2.1.2.2.2.1⟩⟩,⟨⟨bk107.1.1.1.1.2.1,(zp true [31,41] [16] 1 0 (by decide)),bk107.1.1.1.1.2.1,bk107.1.1.1.1.2.1⟩,⟨Z1371,(R (R (zp true [22,41,61] [] 0 0 (by decide)) u62 62) u126 126),Z1371,Z1371⟩,⟨(R Z2100 u120 120),(R (R (zp false [5,6,63] [] 0 0 (by decide)) u64 64) u70 70),(R Z2100 u120 120),(R Z2100 u120 120)⟩,⟨bk107.2.2.1.2.2.2,(zp false [18,27,30] [] 0 0 (by decide)),bk107.2.2.1.2.2.2,bk107.2.2.1.2.2.2⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.2.1 113),(R (zp true [7,19,62] [] 0 0 (by decide)) u8 8),(R u113 bk65.1.2.2.2.2.1 113),(R u113 bk65.1.2.2.2.2.1 113)⟩,⟨(R u29 (R u26 Z1520 26) 29),(zp true [37,47,62] [] 0 0 (by decide)),(R u29 (R u26 Z1520 26) 29),(R u29 (R u26 Z1520 26) 29)⟩,⟨bk45.1.2.2.1.2.2,(R (zp false [5,29,54] [] 0 0 (by decide)) u70 70),bk45.1.2.2.1.2.2,bk45.1.2.2.1.2.2⟩,⟨Z3380,(R (R (zp false [23,27,63] [] 0 0 (by decide)) u64 64) u88 88),Z3380,Z3380⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.1,(zb 42 4 (by decide)),(zp false [27,39,57] [] 0 0 (by decide)),bk65.2.1.2.1.2.1⟩,⟨(R Z1094 u93 93),(R (zp true [11,59,62] [] 0 0 (by decide)) u124 124),(R Z1094 u93 93),(R Z1094 u93 93)⟩,⟨Z1781,(R (zp false [23,57] [40] 1 0 (by decide)) u88 88),Z1781,Z1781⟩,⟨bk113.1.2.1.2.2.1,(R (zp false [9,23,51] [] 0 0 (by decide)) u88 88),bk113.1.2.1.2.2.1,bk113.1.2.1.2.2.1⟩⟩,⟨⟨Z332,(R (zp true [11,59] [32] 0 1 (by decide)) u124 124),(zp false [51,53,54] [] 0 0 (by decide)),Z332⟩,⟨(R Z1197 u88 88),(R (R (zp true [19,35,61] [] 0 0 (by decide)) u62 62) u126 126),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R Z1991 u70 70),(zp false [3,18,51] [] 0 0 (by decide)),(R Z1991 u70 70),(R Z1991 u70 70)⟩,⟨Z2807,(zp false [17,27,53] [] 0 0 (by decide)),Z2807,Z2807⟩⟩,⟨⟨Z599,(zp true [37,47] [32] 0 1 (by decide)),Z599,Z599⟩,⟨Z1400,(R (R (zp true [26,38,61] [] 0 0 (by decide)) u62 62) u126 126),Z1400,Z1400⟩,⟨Z2201,(R (zp false [5,17,39] [] 0 0 (by decide)) u70 70),Z2201,Z2201⟩,⟨(R (R Z3153 u93 93) u126 126),(R (zp false [20,23,39] [] 0 0 (by decide)) u88 88),(R (R Z3153 u93 93) u126 126),(R (R Z3153 u93 93) u126 126)⟩⟩,⟨⟨Z958,(R (zp true [7,31,38] [] 0 0 (by decide)) u8 8),Z958,Z958⟩,⟨(R u29 Z1585 29),(R (R (zp true [41,61,62] [] 0 0 (by decide)) u62 62) u126 126),(R u29 Z1585 29),(R u29 Z1585 29)⟩,⟨bk109.1.2.1.2.1,(R (zp false [5,53,57] [] 0 0 (by decide)) u70 70),bk109.1.2.1.2.1,bk109.1.2.1.2.1⟩,⟨Z3471,(R (zp false [23,33,51] [] 0 0 (by decide)) u88 88),Z3471,Z3471⟩⟩⟩,⟨⟨⟨Z174,(zb 54 5 (by decide)),(zp false [29,33,51] [] 0 0 (by decide)),Z174⟩,⟨Z1110,(zp true [14,26,31] [] 0 0 (by decide)),Z1110,Z1110⟩,⟨Z1841,(R (zp false [27,63] [40] 1 0 (by decide)) u64 64),Z1841,Z1841⟩,⟨bk113.2.1.1.2.1,(zp false [9,29,57] [] 0 0 (by decide)),bk113.2.1.1.2.1,bk113.2.1.1.2.1⟩⟩,⟨⟨Z351,(zp true [19,26] [32] 0 1 (by decide)),Z351,Z351⟩,⟨(R Z1304 u90 90),(R (R (zp true [21,41,61] [] 0 0 (by decide)) u62 62) u126 126),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨Z2029,(zp false [3,24,30] [] 0 0 (by decide)),Z2029,Z2029⟩,⟨(R u56 Z2843 56),(R (zp false [17,30,63] [] 0 0 (by decide)) u64 64),(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨bk109.1.1.1.2.1,(R (R (R (zp true [59,61] [32] 0 1 (by decide)) u62 62) u124 124) u126 126),bk109.1.1.1.2.1,bk109.1.1.1.2.1⟩,⟨Z1421,(zp true [31,37,47] [] 0 0 (by decide)),Z1421,Z1421⟩,⟨bk107.2.1.1.1.1,(R (zp false [5,20,53] [] 0 0 (by decide)) u70 70),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩,⟨Z3261,(zp false [20,29,39] [] 0 0 (by decide)),Z3261,Z3261⟩⟩,⟨⟨Z990,(R (R (R (zp true [7,38,61] [] 0 0 (by decide)) u8 8) u62 62) u126 126),Z990,Z990⟩,⟨Z1617,(R (zp false [5,27] [40] 1 0 (by decide)) u70 70),Z1617,Z1617⟩,⟨(R u45 bk43.2.2.1.2.1.1 45),(R (zp false [6,17,63] [] 0 0 (by decide)) u64 64),(R u45 bk43.2.2.1.2.1.1 45),(R u45 bk43.2.2.1.2.1.1 45)⟩,⟨Z3525,(R (R (zp false [23,53,63] [] 0 0 (by decide)) u64 64) u88 88),Z3525,Z3525⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.1,(zb 25 0 (by decide)),(zp false [24,27,51] [] 0 0 (by decide)),bk1.1.1.1.2.1⟩,⟨Z995,(R (zp true [7,47,62] [] 0 0 (by decide)) u8 8),Z995,Z995⟩,⟨(R Z1622 u93 93),(zp false [6,20] [40] 1 0 (by decide)),(R Z1622 u93 93),(R Z1622 u93 93)⟩,⟨(R u109 bk107.2.2.1.1.2.1 109),(R (zp false [6,23,24] [] 0 0 (by decide)) u88 88),(R u109 bk107.2.2.1.1.2.1 109),(R u109 bk107.2.2.1.1.2.1 109)⟩⟩,⟨⟨Z179,(zb 55 4 (by decide)),(zp false [29,39,54] [] 0 0 (by decide)),Z179⟩,⟨Z1115,(zp true [14,31,35] [] 0 0 (by decide)),Z1115,Z1115⟩,⟨Z1856,(R (zp false [29,63] [40] 0 0 (by decide)) u64 64),Z1856,Z1856⟩,⟨Z2628,(R (zp false [9,39,63] [] 0 0 (by decide)) u64 64),Z2628,Z2628⟩⟩,⟨⟨(R (R (R Z403 u70 70) u80 80) u88 88),(zp true [19,41] [32] 0 1 (by decide)),(R (R (R Z403 u70 70) u80 80) u88 88),(R (R (R Z403 u70 70) u80 80) u88 88)⟩,⟨(R u26 Z1310 26),(zp true [22,26,31] [] 0 0 (by decide)),(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨Z2046,(zp false [3,27,39] [] 0 0 (by decide)),Z2046,Z2046⟩,⟨(R u56 Z2852 56),(zp false [17,39,51] [] 0 0 (by decide)),(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨(R (R u78 (R Z719 u70 70) 78) u80 80),(R (zp true [7,11,19] [] 0 0 (by decide)) u8 8),(R (R u78 (R Z719 u70 70) 78) u80 80),(R (R u78 (R Z719 u70 70) 78) u80 80)⟩,⟨(R u26 Z1426 26),(zp true [31,38,62] [] 0 0 (by decide)),(R u26 Z1426 26),(R u26 Z1426 26)⟩,⟨bk107.2.1.1.1.2.2,(R (R (zp false [5,23,29] [] 0 0 (by decide)) u70 70) u88 88),bk107.2.1.1.1.2.2,bk107.2.1.1.1.2.2⟩,⟨(R (R (R Z3312 u120 120) u124 124) u126 126),(R (zp false [20,30,63] [] 0 0 (by decide)) u64 64),(R (R (R Z3312 u120 120) u124 124) u126 126),(R (R (R Z3312 u120 120) u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(zb 31 4 (by decide)),(R (zp false [24,30,63] [] 0 0 (by decide)) u64 64),(R u65 Z34 65)⟩,⟨Z1018,(zp true [11,26,37] [] 0 0 (by decide)),Z1018,Z1018⟩,⟨(R (R Z1672 u80 80) u88 88),(zp false [17,53] [46] 0 1 (by decide)),(R (R Z1672 u80 80) u88 88),(R (R Z1672 u80 80) u88 88)⟩,⟨bk113.1.1.1.1.2.2,(R (zp false [6,29,63] [] 0 0 (by decide)) u64 64),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩⟩,⟨⟨bk1.2.2.1.2.1.2,(zb 62 3 (by decide)),(zp false [30,51,53] [] 0 0 (by decide)),bk1.2.2.1.2.1.2⟩,⟨Z1153,(zp true [14,38,47] [] 0 0 (by decide)),Z1153,Z1153⟩,⟨Z1882,(R (zp false [3,5,17] [] 0 0 (by decide)) u70 70),Z1882,Z1882⟩,⟨bk49.2.1.2.2.2.2,(R (zp false [17,20,23] [] 0 0 (by decide)) u88 88),bk49.2.1.2.2.2.2,bk49.2.1.2.2.2.2⟩⟩,⟨⟨(R u78 Z496 78),(R (R (zp true [22,61] [16] 1 0 (by decide)) u62 62) u126 126),(R u78 Z496 78),(R u78 Z496 78)⟩,⟨(R u26 Z1326 26),(R (R (zp true [22,35,61] [] 0 0 (by decide)) u62 62) u126 126),(R u26 Z1326 26),(R u26 Z1326 26)⟩,⟨Z2079,(zp false [3,39,53] [] 0 0 (by decide)),Z2079,Z2079⟩,⟨(R (R Z2993 u124 124) u126 126),(R (zp false [18,20,63] [] 0 0 (by decide)) u64 64),(R (R Z2993 u124 124) u126 126),(R (R Z2993 u124 124) u126 126)⟩⟩,⟨⟨(R u16 Z784 16),(R (zp true [7,14,47] [] 0 0 (by decide)) u8 8),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R Z1464 u124 124),(R (R (zp true [35,41,61] [] 0 0 (by decide)) u62 62) u126 126),(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨bk43.2.2.1.1.1,(R (zp false [5,27,30] [] 0 0 (by decide)) u70 70),bk43.2.2.1.1.1,bk43.2.2.1.1.1⟩,⟨Z3351,(R (zp false [23,24,51] [] 0 0 (by decide)) u88 88),Z3351,Z3351⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(zb 38 3 (by decide)),(zp false [27,30,51] [] 0 0 (by decide)),bk65.1.2.1.1.2.1⟩,⟨(R u29 Z1044 29),(zp true [11,35,62] [] 0 0 (by decide)),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1756,(zp false [20,57] [40] 1 0 (by decide)),Z1756,Z1756⟩,⟨bk49.1.2.1.2.2.1,(R (zp false [9,17,63] [] 0 0 (by decide)) u64 64),bk49.1.2.1.2.2.1,bk49.1.2.1.2.2.1⟩⟩,⟨⟨Z314,(R (R (zp true [7,59] [32] 0 1 (by decide)) u8 8) u124 124),(R (zp false [33,53,63] [] 0 0 (by decide)) u64 64),Z314⟩,⟨Z1186,(zp true [19,26,47] [] 0 0 (by decide)),Z1186,Z1186⟩,⟨Z1955,(zp false [3,17,18] [] 0 0 (by decide)),Z1955,Z1955⟩,⟨Z2779,(R (zp false [17,23,57] [] 0 0 (by decide)) u88 88),Z2779,Z2779⟩⟩,⟨⟨bk107.1.1.1.2.2.1,(R (R (zp true [31,61] [16] 1 0 (by decide)) u62 62) u126 126),bk107.1.1.1.2.2.1,bk107.1.1.1.2.2.1⟩,⟨Z1387,(R (R (R (zp true [22,59,61] [] 0 0 (by decide)) u62 62) u124 124) u126 126),Z1387,Z1387⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(R (zp false [5,9,27] [] 0 0 (by decide)) u70 70),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,⟨Z3067,(R (zp false [18,29,63] [] 0 0 (by decide)) u64 64),Z3067,Z3067⟩⟩,⟨⟨(R u26 Z901 26),(R (zp true [7,22,31] [] 0 0 (by decide)) u8 8),(R u26 Z901 26),(R u26 Z901 26)⟩,⟨(R u29 Z1573 29),(R (zp true [38,47,59] [] 0 0 (by decide)) u124 124),(R u29 Z1573 29),(R u29 Z1573 29)⟩,⟨bk45.2.1.1.2.2.2,(R (R (zp false [5,30,63] [] 0 0 (by decide)) u64 64) u70 70),bk45.2.1.1.2.2.2,bk45.2.1.1.2.2.2⟩,⟨Z3412,(R (zp false [23,29,53] [] 0 0 (by decide)) u88 88),Z3412,Z3412⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(zb 47 0 (by decide)),(zp false [27,53,54] [] 0 0 (by decide)),bk65.2.1.1.1.2.2⟩,⟨Z1099,(zp true [14,19,41] [] 0 0 (by decide)),Z1099,Z1099⟩,⟨bk43.1.1.2.2.1.1,(zp false [24,53] [40] 1 0 (by decide)),bk43.1.1.2.2.1.1,bk43.1.1.2.2.1.1⟩,⟨bk113.1.2.2.2.2.2,(zp false [9,24,29] [] 0 0 (by decide)),bk113.1.2.2.2.2.2,bk113.1.2.2.2.2.2⟩⟩,⟨⟨Z340,(zp true [14,35] [32] 0 1 (by decide)),(R (zp false [53,54,63] [] 0 0 (by decide)) u64 64),Z340⟩,⟨(R u56 Z1208 56),(R (R (R (zp true [19,59,61] [] 0 0 (by decide)) u62 62) u124 124) u126 126),(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨Z1996,(R (zp false [3,20,63] [] 0 0 (by decide)) u64 64),Z1996,Z1996⟩,⟨Z2830,(zp false [17,29,33] [] 0 0 (by decide)),Z2830,Z2830⟩⟩,⟨⟨(R Z612 u80 80),(R (zp true [41,59] [16] 1 0 (by decide)) u124 124),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1410,(R (R (zp true [26,47,61] [] 0 0 (by decide)) u62 62) u126 126),Z1410,Z1410⟩,⟨Z2206,(R (R (zp false [5,17,63] [] 0 0 (by decide)) u64 64) u70 70),Z2206,Z2206⟩,⟨(R Z3236 u64 64),(zp false [20,24,27] [] 0 0 (by decide)),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩,⟨⟨Z969,(R (zp true [7,35,37] [] 0 0 (by decide)) u8 8),Z969,Z969⟩,⟨Z1590,(R (zp false [3,23] [40] 1 0 (by decide)) u88 88),Z1590,Z1590⟩,⟨bk45.2.2.1.1.2.1,(zp false [6,9,57] [] 0 0 (by decide)),bk45.2.2.1.1.2.1,bk45.2.2.1.1.2.1⟩,⟨Z3495,(R (zp false [23,39,51] [] 0 0 (by decide)) u88 88),Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.1,(zb 26 0 (by decide)),(R (zp false [24,27,63] [] 0 0 (by decide)) u64 64),bk65.1.1.1.2.1⟩,⟨Z999,(zp true [11,14,37] [] 0 0 (by decide)),Z999,Z999⟩,⟨(R u16 Z1628 16),(zp false [9,33] [40] 1 0 (by decide)),(R u16 Z1628 16),(R u16 Z1628 16)⟩,⟨Z2482,(R (zp false [6,23,53] [] 0 0 (by decide)) u88 88),Z2482,Z2482⟩⟩,⟨⟨Z183,(zb 59 2 (by decide)),(zp false [29,51,54] [] 0 0 (by decide)),Z183⟩,⟨Z1139,(zp true [14,31,47] [] 0 0 (by decide)),Z1139,Z1139⟩,⟨Z1863,(zp false [30,57] [40] 1 0 (by decide)),Z1863,Z1863⟩,⟨(R u56 Z2647 56),(R (zp false [9,53,63] [] 0 0 (by decide)) u64 64),(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨bk65.2.2.2.2.2.1,(R (R (zp true [19,61] [32] 0 1 (by decide)) u62 62) u126 126),bk65.2.2.2.2.2.1,bk65.2.2.2.2.2.1⟩,⟨(R u26 Z1314 26),(R (zp true [22,26,59] [] 0 0 (by decide)) u124 124),(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨Z2050,(R (zp false [3,27,63] [] 0 0 (by decide)) u64 64),Z2050,Z2050⟩,⟨(R (R u56 Z2861 56) u64 64),(zp false [17,51,53] [] 0 0 (by decide)),(R (R u56 Z2861 56) u64 64),(R (R u56 Z2861 56) u64 64)⟩⟩,⟨⟨(R (R u78 (R Z723 u70 70) 78) u80 80),(R (zp true [7,11,37] [] 0 0 (by decide)) u8 8),(R (R u78 (R Z723 u70 70) 78) u80 80),(R (R u78 (R Z723 u70 70) 78) u80 80)⟩,⟨Z1430,(R (zp true [31,47,59] [] 0 0 (by decide)) u124 124),Z1430,Z1430⟩,⟨bk107.2.1.1.2.1.2,(R (R (zp false [5,23,51] [] 0 0 (by decide)) u70 70) u88 88),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩,⟨(R (R (R Z3316 u120 120) u124 124) u126 126),(zp false [20,51,53] [] 0 0 (by decide)),(R (R (R Z3316 u120 120) u124 124) u126 126),(R (R (R Z3316 u120 120) u124 124) u126 126)⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.2,(zb 33 1 (by decide)),(zp false [24,39,57] [] 0 0 (by decide)),bk1.1.2.1.1.2.2⟩,⟨Z1025,(zp true [11,26,62] [] 0 0 (by decide)),Z1025,Z1025⟩,⟨(R (R Z1676 u80 80) u88 88),(zp false [18,20] [40] 1 0 (by decide)),(R (R Z1676 u80 80) u88 88),(R (R Z1676 u80 80) u88 88)⟩,⟨bk113.1.1.2.1.2.1,(zp false [6,51,57] [] 0 0 (by decide)),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩⟩,⟨⟨bk65.2.2.1.2.2.2,(R (zp true [7,14] [16] 1 0 (by decide)) u8 8),(zp false [30,53,57] [] 0 0 (by decide)),bk65.2.2.1.2.2.2⟩,⟨Z1157,(R (R (zp true [14,41,61] [] 0 0 (by decide)) u62 62) u126 126),Z1157,Z1157⟩,⟨Z1887,(R (zp false [3,5,33] [] 0 0 (by decide)) u70 70),Z1887,Z1887⟩,⟨bk113.2.2.1.1.2.2,(zp false [17,20,53] [] 0 0 (by decide)),bk113.2.2.1.1.2.2,bk113.2.2.1.1.2.2⟩⟩,⟨⟨(R Z509 u90 90),(zp true [26,35] [32] 0 1 (by decide)),(R Z509 u90 90),(R Z509 u90 90)⟩,⟨(R u26 Z1330 26),(R (R (zp true [22,37,61] [] 0 0 (by decide)) u62 62) u126 126),(R u26 Z1330 26),(R u26 Z1330 26)⟩,⟨Z2086,(R (zp false [3,51,63] [] 0 0 (by decide)) u64 64),Z2086,Z2086⟩,⟨(R (R Z2997 u90 90) u126 126),(R (zp false [18,23,51] [] 0 0 (by decide)) u88 88),(R (R Z2997 u90 90) u126 126),(R (R Z2997 u90 90) u126 126)⟩⟩,⟨⟨(R u16 (R (R Z799 u8 8) u14 14) 16),(R (zp true [7,19,22] [] 0 0 (by decide)) u8 8),(R u16 (R (R Z799 u8 8) u14 14) 16),(R u16 (R (R Z799 u8 8) u14 14) 16)⟩,⟨(R u29 Z1471 29),(R (R (zp true [35,61,62] [] 0 0 (by decide)) u62 62) u126 126),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨bk107.2.1.2.2.2.1,(R (zp false [5,27,57] [] 0 0 (by decide)) u70 70),bk107.2.1.2.2.2.1,bk107.2.1.2.2.2.1⟩,⟨Z3357,(R (zp false [23,27,29] [] 0 0 (by decide)) u88 88),Z3357,Z3357⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(zb 41 1 (by decide)),(zp false [27,33,51] [] 0 0 (by decide)),bk1.2.1.2.1.1⟩,⟨Z1071,(R (R (zp true [11,38,61] [] 0 0 (by decide)) u62 62) u126 126),Z1071,Z1071⟩,⟨Z1772,(R (zp false [23,27] [40] 1 0 (by decide)) u88 88),Z1772,Z1772⟩,⟨bk49.1.2.2.1.2.1,(zp false [9,20,24] [] 0 0 (by decide)),bk49.1.2.2.1.2.1,bk49.1.2.2.1.2.1⟩⟩,⟨⟨(R Z323 u8 8),(R (zp true [7,62] [32] 0 1 (by decide)) u8 8),(zp false [39,51,54] [] 0 0 (by decide)),(R Z323 u8 8)⟩,⟨Z1190,(zp true [19,31,41] [] 0 0 (by decide)),Z1190,Z1190⟩,⟨Z1964,(zp false [3,17,39] [] 0 0 (by decide)),Z1964,Z1964⟩,⟨(R (R Z2784 u120 120) u126 126),(zp false [17,24,39] [] 0 0 (by decide)),(R (R Z2784 u120 120) u126 126),(R (R Z2784 u120 120) u126 126)⟩⟩,⟨⟨(R u16 Z576 16),(zp true [35,47] [32] 0 1 (by decide)),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1391,(R (zp true [26,31,59] [] 0 0 (by decide)) u124 124),Z1391,Z1391⟩,⟨Z2176,(R (zp false [5,17,18] [] 0 0 (by decide)) u70 70),Z2176,Z2176⟩,⟨Z3076,(R (zp false [18,53,63] [] 0 0 (by decide)) u64 64),Z3076,Z3076⟩⟩,⟨⟨(R Z930 u90 90),(R (zp true [7,26,31] [] 0 0 (by decide)) u8 8),(R Z930 u90 90),(R Z930 u90 90)⟩,⟨Z1577,(R (zp true [38,59,62] [] 0 0 (by decide)) u124 124),Z1577,Z1577⟩,⟨bk109.1.2.2.2.1,(R (zp false [5,39,53] [] 0 0 (by decide)) u70 70),bk109.1.2.2.2.1,bk109.1.2.2.2.1⟩,⟨Z3439,(R (zp false [23,30,33] [] 0 0 (by decide)) u88 88),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),(zb 47 4 (by decide)),(R (zp false [27,54,63] [] 0 0 (by decide)) u64 64),(R Z162 u8 8)⟩,⟨Z1103,(zp true [14,22,26] [] 0 0 (by decide)),Z1103,Z1103⟩,⟨bk107.1.1.2.2.1.1,(R (zp false [24,63] [40] 1 0 (by decide)) u64 64),bk107.1.1.2.2.1.1,bk107.1.1.2.2.1.1⟩,⟨bk49.2.1.1.2.2.2,(R (zp false [9,24,63] [] 0 0 (by decide)) u64 64),bk49.2.1.1.2.2.2,bk49.2.1.1.2.2.2⟩⟩,⟨⟨Z344,(R (zp true [14,59] [32] 0 1 (by decide)) u124 124),Z344,Z344⟩,⟨(R u56 Z1219 56),(R (R (zp true [21,31,61] [] 0 0 (by decide)) u62 62) u126 126),(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨Z2020,(R (zp false [3,23,33] [] 0 0 (by decide)) u88 88),Z2020,Z2020⟩,⟨(R Z2834 u120 120),(zp false [17,29,54] [] 0 0 (by decide)),(R Z2834 u120 120),(R Z2834 u120 120)⟩⟩,⟨⟨(R Z616 u80 80),(R (R (zp true [47,61] [16] 0 0 (by decide)) u62 62) u126 126),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u26 Z1414 26),(R (R (zp true [26,61,62] [] 0 0 (by decide)) u62 62) u126 126),(R u26 Z1414 26),(R u26 Z1414 26)⟩,⟨bk43.1.2.1.2.2.2,(R (R (zp false [5,18,63] [] 0 0 (by decide)) u64 64) u70 70),bk43.1.2.1.2.2.2,bk43.1.2.1.2.2.2⟩,⟨Z3241,(zp false [20,24,53] [] 0 0 (by decide)),Z3241,Z3241⟩⟩,⟨⟨Z980,(R (R (R (zp true [7,35,61] [] 0 0 (by decide)) u8 8) u62 62) u126 126),Z980,Z980⟩,⟨Z1604,(R (zp false [5,9] [40] 1 0 (by decide)) u70 70),Z1604,Z1604⟩,⟨bk109.2.1.2.2.2.2,(zp false [6,17,29] [] 0 0 (by decide)),bk109.2.1.2.2.2.2,bk109.2.1.2.2.2.2⟩,⟨Z3501,(R (R (zp false [23,39,63] [] 0 0 (by decide)) u64 64) u88 88),Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,(zb 28 0 (by decide)),(zp false [24,29,51] [] 0 0 (by decide)),bk65.1.1.2.1.2.1⟩,⟨Z1003,(zp true [11,19,26] [] 0 0 (by decide)),Z1003,Z1003⟩,⟨(R u16 Z1637 16),(zp false [17,20] [40] 1 0 (by decide)),(R u16 Z1637 16),(R u16 Z1637 16)⟩,⟨(R Z2486 u80 80),(zp false [6,24,57] [] 0 0 (by decide)),(R Z2486 u80 80),(R Z2486 u80 80)⟩⟩,⟨⟨Z187,(zb 59 5 (by decide)),(zp false [29,53,57] [] 0 0 (by decide)),Z187⟩,⟨(R (R Z1145 u70 70) u88 88),(zp true [14,35,38] [] 0 0 (by decide)),(R (R Z1145 u70 70) u88 88),(R (R Z1145 u70 70) u88 88)⟩,⟨Z1869,(zp false [39,53] [40] 1 0 (by decide)),Z1869,Z1869⟩,⟨(R (R Z2675 u120 120) u124 124),(zp false [17,18,27] [] 0 0 (by decide)),(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨bk65.2.2.2.2.1.1,(R (R (zp true [21,61] [16] 1 0 (by decide)) u62 62) u126 126),bk65.2.2.2.2.1.1,bk65.2.2.2.2.1.1⟩,⟨(R u26 Z1318 26),(zp true [22,31,38] [] 0 0 (by decide)),(R u26 Z1318 26),(R u26 Z1318 26)⟩,⟨(R u56 Z2055 56),(zp false [3,29,51] [] 0 0 (by decide)),(R u56 Z2055 56),(R u56 Z2055 56)⟩,⟨bk113.2.2.2.2.1.1,(zp false [17,53,57] [] 0 0 (by decide)),bk113.2.2.2.2.1.1,bk113.2.2.2.2.1.1⟩⟩,⟨⟨Z764,(R (R (R (zp true [7,11,61] [] 0 0 (by decide)) u8 8) u62 62) u126 126),Z764,Z764⟩,⟨Z1444,(R (R (zp true [31,61,62] [] 0 0 (by decide)) u62 62) u126 126),Z1444,Z1444⟩,⟨bk43.2.1.2.1.2.1,(R (R (R (zp false [5,23,63] [] 0 0 (by decide)) u64 64) u70 70) u88 88),bk43.2.1.2.1.2.1,bk43.2.1.2.1.2.1⟩,⟨Z3320,(R (zp false [20,53,63] [] 0 0 (by decide)) u64 64),Z3320,Z3320⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.1,(zb 35 0 (by decide)),(zp false [24,53,57] [] 0 0 (by decide)),bk1.1.2.2.1.1⟩,⟨Z1035,(R (zp true [11,31,59] [] 0 0 (by decide)) u124 124),Z1035,Z1035⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(zp false [20,24] [40] 1 0 (by decide)),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,⟨bk113.1.1.2.2.2.1,(zp false [9,17,20] [] 0 0 (by decide)),bk113.1.1.2.2.2.1,bk113.1.1.2.2.2.1⟩⟩,⟨⟨(R Z244 u70 70),(R (zp true [7,22] [32] 0 1 (by decide)) u8 8),(R (zp false [30,57,63] [] 0 0 (by decide)) u64 64),(R Z244 u70 70)⟩,⟨Z1161,(R (R (R (zp true [14,59,61] [] 0 0 (by decide)) u62 62) u124 124) u126 126),Z1161,Z1161⟩,⟨bk45.1.1.2.2.1,(zp false [3,6,17] [] 0 0 (by decide)),bk45.1.1.2.2.1,bk45.1.1.2.2.1⟩,⟨bk113.2.2.1.2.2.2,(R (zp false [17,23,27] [] 0 0 (by decide)) u88 88),bk113.2.2.1.2.2.2,bk113.2.2.1.2.2.2⟩⟩,⟨⟨bk43.1.1.1.2.2.1,(R (R (zp true [26,61] [16] 1 0 (by decide)) u62 62) u126 126),bk43.1.1.1.2.2.1,bk43.1.1.1.2.2.1⟩,⟨Z1361,(R (R (zp true [22,38,61] [] 0 0 (by decide)) u62 62) u126 126),Z1361,Z1361⟩,⟨(R Z2096 u120 120),(R (R (zp false [5,6,23] [] 0 0 (by decide)) u70 70) u88 88),(R Z2096 u120 120),(R Z2096 u120 120)⟩,⟨bk43.2.2.2.1.2.1,(zp false [18,24,27] [] 0 0 (by decide)),bk43.2.2.2.1.2.1,bk43.2.2.2.1.2.1⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.2 49),(R (zp true [7,19,47] [] 0 0 (by decide)) u8 8),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨(R u29 Z1488 29),(R (R (zp true [37,41,61] [] 0 0 (by decide)) u62 62) u126 126),(R u29 Z1488 29),(R u29 Z1488 29)⟩,⟨bk45.1.2.2.2.2.2,(R (zp false [5,29,39] [] 0 0 (by decide)) u70 70),bk45.1.2.2.2.2.2,bk45.1.2.2.2.2.2⟩,⟨Z3375,(R (zp false [23,27,53] [] 0 0 (by decide)) u88 88),Z3375,Z3375⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(zb 42 0 (by decide)),(zp false [27,39,51] [] 0 0 (by decide)),bk65.2.1.2.1.2.2⟩,⟨(R Z1090 u93 93),(R (zp true [11,47,59] [] 0 0 (by decide)) u124 124),(R Z1090 u93 93),(R Z1090 u93 93)⟩,⟨Z1778,(R (zp false [23,33] [46] 0 1 (by decide)) u88 88),Z1778,Z1778⟩,⟨bk113.1.2.2.1.1,(R (zp false [9,20,63] [] 0 0 (by decide)) u64 64),bk113.1.2.2.1.1,bk113.1.2.2.1.1⟩⟩,⟨⟨Z329,(zp true [11,35] [32] 0 1 (by decide)),(R (zp false [39,53,63] [] 0 0 (by decide)) u64 64),Z329⟩,⟨Z1194,(zp true [19,35,37] [] 0 0 (by decide)),Z1194,Z1194⟩,⟨Z1983,(R (zp false [3,18,23] [] 0 0 (by decide)) u88 88),Z1983,Z1983⟩,⟨(R u56 Z2795 56),(zp false [17,27,29] [] 0 0 (by decide)),(R u56 Z2795 56),(R u56 Z2795 56)⟩⟩,⟨⟨Z589,(zp true [35,62] [16] 1 0 (by decide)),Z589,Z589⟩,⟨Z1395,(R (zp true [26,35,59] [] 0 0 (by decide)) u124 124),Z1395,Z1395⟩,⟨Z2195,(R (zp false [5,17,27] [] 0 0 (by decide)) u70 70),Z2195,Z2195⟩,⟨(R u45 (R u29 Z3121 29) 45),(R (zp false [20,23,29] [] 0 0 (by decide)) u88 88),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R Z934 u90 90),(R (zp true [7,26,62] [] 0 0 (by decide)) u8 8),(R Z934 u90 90),(R Z934 u90 90)⟩,⟨Z1582,(zp true [41,47,62] [] 0 0 (by decide)),Z1582,Z1582⟩,⟨bk109.1.2.1.2.2.2,(R (zp false [5,51,57] [] 0 0 (by decide)) u70 70),bk109.1.2.1.2.2.2,bk109.1.2.1.2.2.2⟩,⟨Z3465,(R (zp false [23,30,57] [] 0 0 (by decide)) u88 88),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R Z167 u8 8),(zb 53 4 (by decide)),(zp false [29,30,57] [] 0 0 (by decide)),(R Z167 u8 8)⟩,⟨Z1107,(zp true [14,22,47] [] 0 0 (by decide)),Z1107,Z1107⟩,⟨Z1837,(zp false [27,53] [40] 1 0 (by decide)),Z1837,Z1837⟩,⟨bk113.2.1.2.1.2.1,(zp false [9,29,39] [] 0 0 (by decide)),bk113.2.1.2.1.2.1,bk113.2.1.2.1.2.1⟩⟩,⟨⟨Z348,(zp true [19,22] [16] 1 0 (by decide)),Z348,Z348⟩,⟨Z1296,(R (R (zp true [21,35,61] [] 0 0 (by decide)) u62 62) u126 126),Z1296,Z1296⟩,⟨Z2025,(R (zp false [3,23,57] [] 0 0 (by decide)) u88 88),Z2025,Z2025⟩,⟨(R Z2838 u120 120),(zp false [17,30,51] [] 0 0 (by decide)),(R Z2838 u120 120),(R Z2838 u120 120)⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(zp true [47,62] [16] 1 0 (by decide)),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1418,(R (zp true [31,35,59] [] 0 0 (by decide)) u124 124),Z1418,Z1418⟩,⟨bk107.1.2.2.2.2.1,(R (zp false [5,20,29] [] 0 0 (by decide)) u70 70),bk107.1.2.2.2.2.1,bk107.1.2.2.2.2.1⟩,⟨Z3252,(zp false [20,27,53] [] 0 0 (by decide)),Z3252,Z3252⟩⟩,⟨⟨Z986,(R (R (R (zp true [7,37,61] [] 0 0 (by decide)) u8 8) u62 62) u126 126),Z986,Z986⟩,⟨Z1608,(R (zp false [5,20] [46] 0 1 (by decide)) u70 70),Z1608,Z1608⟩,⟨(R u109 (R u78 Z2364 78) 109),(zp false [6,17,51] [] 0 0 (by decide)),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨Z3519,(R (R (zp false [23,51,63] [] 0 0 (by decide)) u64 64) u88 88),Z3519,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.2.1,(zb 31 0 (by decide)),(zp false [24,30,33] [] 0 0 (by decide)),bk65.1.1.2.2.2.1⟩,⟨Z1007,(R (R (zp true [11,19,61] [] 0 0 (by decide)) u62 62) u126 126),Z1007,Z1007⟩,⟨Z1652,(zp false [17,24] [40] 1 0 (by decide)),Z1652,Z1652⟩,⟨(R u49 Z2505 49),(R (zp false [6,27,63] [] 0 0 (by decide)) u64 64),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z191,(zb 62 0 (by decide)),(zp false [30,33,51] [] 0 0 (by decide)),Z191⟩,⟨Z1149,(zp true [14,35,62] [] 0 0 (by decide)),Z1149,Z1149⟩,⟨Z1878,(zp false [53,57] [40] 1 0 (by decide)),Z1878,Z1878⟩,⟨(R (R Z2679 u120 120) u124 124),(zp false [17,18,39] [] 0 0 (by decide)),(R (R Z2679 u120 120) u124 124),(R (R Z2679 u120 120) u124 124)⟩⟩,⟨⟨(R u26 Z479 26),(zp true [22,47] [16] 1 0 (by decide)),(R u26 Z479 26),(R u26 Z479 26)⟩,⟨(R u26 Z1322 26),(zp true [22,31,62] [] 0 0 (by decide)),(R u26 Z1322 26),(R u26 Z1322 26)⟩,⟨(R u56 Z2063 56),(R (zp false [3,30,63] [] 0 0 (by decide)) u64 64),(R u56 Z2063 56),(R u56 Z2063 56)⟩,⟨bk113.2.2.2.2.2.2,(R (zp false [17,57,63] [] 0 0 (by decide)) u64 64),bk113.2.2.2.2.2.2,bk113.2.2.2.2.2.2⟩⟩,⟨⟨(R Z774 u80 80),(R (zp true [7,14,31] [] 0 0 (by decide)) u8 8),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R Z1460 u90 90),(R (R (zp true [35,37,61] [] 0 0 (by decide)) u62 62) u126 126),(R Z1460 u90 90),(R Z1460 u90 90)⟩,⟨bk43.2.1.2.2.2.2,(R (zp false [5,24,53] [] 0 0 (by decide)) u70 70),bk43.2.1.2.2.2.2,bk43.2.1.2.2.2.2⟩,⟨Z3328,(R (zp false [23,24,29] [] 0 0 (by decide)) u88 88),Z3328,Z3328⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,(zb 37 3 (by decide)),(zp false [27,29,30] [] 0 0 (by decide)),bk65.1.2.1.1.2.2⟩,⟨Z1039,(zp true [11,35,41] [] 0 0 (by decide)),Z1039,Z1039⟩,⟨Z1742,(zp false [20,39] [40] 1 0 (by decide)),Z1742,Z1742⟩,⟨(R u113 Z2521 113),(zp false [9,17,29] [] 0 0 (by decide)),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R (R Z271 u8 8) u14 14),(R (zp true [7,37] [32] 0 1 (by decide)) u8 8),(zp false [33,39,57] [] 0 0 (by decide)),(R (R Z271 u8 8) u14 14)⟩,⟨Z1166,(zp true [19,22,31] [] 0 0 (by decide)),Z1166,Z1166⟩,⟨bk109.1.1.2.2.2.1,(zp false [3,9,39] [] 0 0 (by decide)),bk109.1.1.2.2.2.1,bk109.1.1.2.2.2.1⟩,⟨Z2734,(R (zp false [17,23,39] [] 0 0 (by decide)) u88 88),Z2734,Z2734⟩⟩,⟨⟨bk107.1.1.1.1.2.2,(zp true [31,47] [16] 1 0 (by decide)),bk107.1.1.1.1.2.2,bk107.1.1.1.1.2.2⟩,⟨Z1381,(zp true [22,41,62] [] 0 0 (by decide)),Z1381,Z1381⟩,⟨(R Z2101 u120 120),(R (zp false [5,9,17] [] 0 0 (by decide)) u70 70),(R Z2101 u120 120),(R Z2101 u120 120)⟩,⟨bk107.2.2.2.2.2.2,(zp false [18,27,51] [] 0 0 (by decide)),bk107.2.2.2.2.2.2,bk107.2.2.2.2.2.2⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.2.2 113),(R (zp true [7,21,37] [] 0 0 (by decide)) u8 8),(R u113 bk65.1.2.2.2.2.2 113),(R u113 bk65.1.2.2.2.2.2 113)⟩,⟨(R u29 (R u26 Z1524 26) 29),(R (R (R (zp true [37,59,61] [] 0 0 (by decide)) u62 62) u124 124) u126 126),(R u29 (R u26 Z1524 26) 29),(R u29 (R u26 Z1524 26) 29)⟩,⟨bk45.1.2.2.1.1,(R (R (zp false [5,29,63] [] 0 0 (by decide)) u64 64) u70 70),bk45.1.2.2.1.1,bk45.1.2.2.1.1⟩,⟨Z3382,(R (zp false [23,29,30] [] 0 0 (by decide)) u88 88),Z3382,Z3382⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.1,(zb 44 0 (by decide)),(R (zp false [27,39,63] [] 0 0 (by decide)) u64 64),bk65.2.1.1.2.1.1⟩,⟨Z1095,(R (R (zp true [11,61,62] [] 0 0 (by decide)) u62 62) u126 126),Z1095,Z1095⟩,⟨Z1782,(R (R (zp false [23,63] [40] 1 0 (by decide)) u64 64) u88 88),Z1782,Z1782⟩,⟨bk113.1.2.2.2.2.1,(R (zp false [9,23,53] [] 0 0 (by decide)) u88 88),bk113.1.2.2.2.2.1,bk113.1.2.2.2.2.1⟩⟩,⟨⟨Z333,(R (R (zp true [11,61] [16] 1 0 (by decide)) u62 62) u126 126),(zp false [51,53,57] [] 0 0 (by decide)),Z333⟩,⟨(R Z1198 u88 88),(zp true [19,37,41] [] 0 0 (by decide)),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R Z1992 u70 70),(R (zp false [3,18,63] [] 0 0 (by decide)) u64 64),(R Z1992 u70 70),(R Z1992 u70 70)⟩,⟨Z2813,(zp false [17,27,54] [] 0 0 (by decide)),Z2813,Z2813⟩⟩,⟨⟨Z605,(R (zp true [37,59] [32] 0 1 (by decide)) u124 124),Z605,Z605⟩,⟨Z1403,(zp true [26,41,47] [] 0 0 (by decide)),Z1403,Z1403⟩,⟨Z2202,(R (zp false [5,17,51] [] 0 0 (by decide)) u70 70),Z2202,Z2202⟩,⟨Z3211,(R (zp false [20,23,51] [] 0 0 (by decide)) u88 88),Z3211,Z3211⟩⟩,⟨⟨Z959,(R (zp true [7,31,47] [] 0 0 (by decide)) u8 8),Z959,Z959⟩,⟨(R u29 Z1586 29),(R (R (R (zp true [47,59,61] [] 0 0 (by decide)) u62 62) u124 124) u126 126),(R u29 Z1586 29),(R u29 Z1586 29)⟩,⟨bk109.1.2.1.1.2,(R (R (zp false [5,53,63] [] 0 0 (by decide)) u64 64) u70 70),bk109.1.2.1.1.2,bk109.1.2.1.1.2⟩,⟨Z3472,(R (zp false [23,33,53] [] 0 0 (by decide)) u88 88),Z3472,Z3472⟩⟩⟩,⟨⟨⟨Z175,(zb 55 0 (by decide)),(zp false [29,33,53] [] 0 0 (by decide)),Z175⟩,⟨Z1111,(zp true [14,26,47] [] 0 0 (by decide)),Z1111,Z1111⟩,⟨Z1847,(R (zp false [27,63] [46] 0 1 (by decide)) u64 64),Z1847,Z1847⟩,⟨bk113.2.1.1.1.2.2,(R (zp false [9,29,63] [] 0 0 (by decide)) u64 64),bk113.2.1.1.1.2.2,bk113.2.1.1.1.2.2⟩⟩,⟨⟨Z352,(zp true [19,35] [32] 0 1 (by decide)),Z352,Z352⟩,⟨(R (R Z1305 u90 90) u93 93),(R (R (zp true [21,47,61] [] 0 0 (by decide)) u62 62) u126 126),(R (R Z1305 u90 90) u93 93),(R (R Z1305 u90 90) u93 93)⟩,⟨Z2032,(zp false [3,24,39] [] 0 0 (by decide)),Z2032,Z2032⟩,⟨(R u56 Z2844 56),(zp false [17,33,39] [] 0 0 (by decide)),(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨bk109.1.1.1.1.2,(R (zp true [59,62] [32] 0 1 (by decide)) u124 124),bk109.1.1.1.1.2,bk109.1.1.1.1.2⟩,⟨Z1422,(R (zp true [31,37,59] [] 0 0 (by decide)) u124 124),Z1422,Z1422⟩,⟨bk107.1.2.2.2.1.1,(R (zp false [5,20,57] [] 0 0 (by decide)) u70 70),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩,⟨Z3262,(zp false [20,29,53] [] 0 0 (by decide)),Z3262,Z3262⟩⟩,⟨⟨Z991,(R (R (zp true [7,41,59] [] 0 0 (by decide)) u8 8) u124 124),Z991,Z991⟩,⟨Z1618,(R (zp false [5,27] [46] 0 1 (by decide)) u70 70),Z1618,Z1618⟩,⟨(R u45 bk43.2.2.1.1.2.1 45),(R (zp false [6,18,23] [] 0 0 (by decide)) u88 88),(R u45 bk43.2.2.1.1.2.1 45),(R u45 bk43.2.2.1.1.2.1 45)⟩,⟨Z3545,(R (zp false [23,54,57] [] 0 0 (by decide)) u88 88),Z3545,Z3545⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.1,(zb 25 1 (by decide)),(zp false [24,27,53] [] 0 0 (by decide)),bk1.1.1.2.1.2.1⟩,⟨Z996,(R (R (R (R (zp true [7,59,61] [] 0 0 (by decide)) u8 8) u62 62) u124 124) u126 126),Z996,Z996⟩,⟨(R Z1624 u93 93),(R (zp false [6,23] [40] 1 0 (by decide)) u88 88),(R Z1624 u93 93),(R Z1624 u93 93)⟩,⟨Z2435,(R (zp false [6,23,27] [] 0 0 (by decide)) u88 88),Z2435,Z2435⟩⟩,⟨⟨Z180,(m.conC 2 (by decide)),(zp false [29,39,57] [] 0 0 (by decide)),Z180⟩,⟨Z1126,(zp true [14,31,37] [] 0 0 (by decide)),Z1126,Z1126⟩,⟨Z1858,(R (zp false [29,63] [40] 1 0 (by decide)) u64 64),Z1858,Z1858⟩,⟨(R u56 Z2633 56),(zp false [9,51,57] [] 0 0 (by decide)),(R u56 Z2633 56),(R u56 Z2633 56)⟩⟩,⟨⟨(R (R (R Z405 u70 70) u80 80) u88 88),(zp true [19,47] [16] 1 0 (by decide)),(R (R (R Z405 u70 70) u80 80) u88 88),(R (R (R Z405 u70 70) u80 80) u88 88)⟩,⟨(R u26 Z1311 26),(zp true [22,26,35] [] 0 0 (by decide)),(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨Z2047,(zp false [3,27,51] [] 0 0 (by decide)),Z2047,Z2047⟩,⟨(R u56 Z2853 56),(zp false [17,39,54] [] 0 0 (by decide)),(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨(R (R u78 Z720 78) u80 80),(R (zp true [7,11,26] [] 0 0 (by decide)) u8 8),(R (R u78 Z720 78) u80 80),(R (R u78 Z720 78) u80 80)⟩,⟨(R u26 Z1427 26),(zp true [31,41,47] [] 0 0 (by decide)),(R u26 Z1427 26),(R u26 Z1427 26)⟩,⟨bk107.2.1.1.1.2.1,(R (R (zp false [5,23,30] [] 0 0 (by decide)) u70 70) u88 88),bk107.2.1.1.1.2.1,bk107.2.1.1.1.2.1⟩,⟨(R (R Z3313 u124 124) u126 126),(zp false [20,33,53] [] 0 0 (by decide)),(R (R Z3313 u124 124) u126 126),(R (R Z3313 u124 124) u126 126)⟩⟩⟩,⟨⟨⟨Z35,(zb 31 5 (by decide)),(zp false [24,33,57] [] 0 0 (by decide)),Z35⟩,⟨Z1019,(zp true [11,26,47] [] 0 0 (by decide)),Z1019,Z1019⟩,⟨(R Z1673 u88 88),(zp false [17,57] [40] 1 0 (by decide)),(R Z1673 u88 88),(R Z1673 u88 88)⟩,⟨bk113.1.1.1.1.2.1,(zp false [6,39,51] [] 0 0 (by decide)),bk113.1.1.1.1.2.1,bk113.1.1.1.1.2.1⟩⟩,⟨⟨bk1.2.2.1.1.2.2,(zb 62 4 (by decide)),(zp false [30,51,54] [] 0 0 (by decide)),bk1.2.2.1.1.2.2⟩,⟨Z1154,(R (R (zp true [14,38,61] [] 0 0 (by decide)) u62 62) u126 126),Z1154,Z1154⟩,⟨Z1884,(R (zp false [3,5,20] [] 0 0 (by decide)) u70 70),Z1884,Z1884⟩,⟨bk49.2.2.1.2.1,(zp false [17,20,24] [] 0 0 (by decide)),bk49.2.2.1.2.1,bk49.2.2.1.2.1⟩⟩,⟨⟨(R u78 Z498 78),(R (R (zp true [22,61] [32] 0 1 (by decide)) u62 62) u126 126),(R u78 Z498 78),(R u78 Z498 78)⟩,⟨(R u26 Z1327 26),(zp true [22,35,62] [] 0 0 (by decide)),(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨Z2080,(zp false [3,39,54] [] 0 0 (by decide)),Z2080,Z2080⟩,⟨(R (R (R Z2994 u90 90) u124 124) u126 126),(R (zp false [18,23,27] [] 0 0 (by decide)) u88 88),(R (R (R Z2994 u90 90) u124 124) u126 126),(R (R (R Z2994 u90 90) u124 124) u126 126)⟩⟩,⟨⟨(R u16 Z787 16),(R (R (zp true [7,14,59] [] 0 0 (by decide)) u8 8) u124 124),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R (R Z1465 u90 90) u124 124),(R (R (zp true [35,47,61] [] 0 0 (by decide)) u62 62) u126 126),(R (R Z1465 u90 90) u124 124),(R (R Z1465 u90 90) u124 124)⟩,⟨bk107.2.1.2.1.2.2,(R (zp false [5,27,39] [] 0 0 (by decide)) u70 70),bk107.2.1.2.1.2.2,bk107.2.1.2.1.2.2⟩,⟨Z3352,(R (zp false [23,24,53] [] 0 0 (by decide)) u88 88),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R Z87 u70 70),(zb 38 4 (by decide)),(zp false [27,30,53] [] 0 0 (by decide)),(R Z87 u70 70)⟩,⟨Z1045,(zp true [11,37,47] [] 0 0 (by decide)),Z1045,Z1045⟩,⟨Z1768,(R (zp false [20,63] [46] 0 1 (by decide)) u64 64),Z1768,Z1768⟩,⟨bk49.1.2.1.2.1,(zp false [9,18,57] [] 0 0 (by decide)),bk49.1.2.1.2.1,bk49.1.2.1.2.1⟩⟩,⟨⟨Z320,(R (R (R (zp true [7,61] [16] 1 0 (by decide)) u8 8) u62 62) u126 126),(R (zp false [33,54,63] [] 0 0 (by decide)) u64 64),Z320⟩,⟨Z1187,(R (zp true [19,26,59] [] 0 0 (by decide)) u124 124),Z1187,Z1187⟩,⟨Z1956,(R (zp false [3,17,23] [] 0 0 (by decide)) u88 88),Z1956,Z1956⟩,⟨(R (R Z2781 u120 120) u126 126),(R (R (zp false [17,23,63] [] 0 0 (by decide)) u64 64) u88 88),(R (R Z2781 u120 120) u126 126),(R (R Z2781 u120 120) u126 126)⟩⟩,⟨⟨bk107.1.1.1.2.2.2,(R (R (zp true [31,61] [32] 0 1 (by decide)) u62 62) u126 126),bk107.1.1.1.2.2.2,bk107.1.1.1.2.2.2⟩,⟨Z1388,(R (zp true [22,59,62] [] 0 0 (by decide)) u124 124),Z1388,Z1388⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(R (zp false [5,9,53] [] 0 0 (by decide)) u70 70),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,⟨(R Z3073 u64 64),(R (zp false [18,30,63] [] 0 0 (by decide)) u64 64),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z906,(R (zp true [7,22,47] [] 0 0 (by decide)) u8 8),Z906,Z906⟩,⟨(R u29 Z1574 29),(R (R (zp true [38,47,61] [] 0 0 (by decide)) u62 62) u126 126),(R u29 Z1574 29),(R u29 Z1574 29)⟩,⟨(R u45 Z2312 45),(R (zp false [5,33,57] [] 0 0 (by decide)) u70 70),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3432,(R (zp false [23,29,54] [] 0 0 (by decide)) u88 88),Z3432,Z3432⟩⟩⟩,⟨⟨⟨Z139,(zb 47 1 (by decide)),(zp false [27,53,57] [] 0 0 (by decide)),Z139⟩,⟨Z1100,(R (zp true [14,19,59] [] 0 0 (by decide)) u124 124),Z1100,Z1100⟩,⟨Z1807,(zp false [24,53] [46] 0 1 (by decide)),Z1807,Z1807⟩,⟨bk113.1.2.1.2.1,(zp false [9,24,30] [] 0 0 (by decide)),bk113.1.2.1.2.1,bk113.1.2.1.2.1⟩⟩,⟨⟨Z341,(zp true [14,37] [32] 0 1 (by decide)),(R (zp false [53,57,63] [] 0 0 (by decide)) u64 64),Z341⟩,⟨(R u56 Z1210 56),(zp true [21,22,37] [] 0 0 (by decide)),(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨Z2006,(R (zp false [3,23,24] [] 0 0 (by decide)) u88 88),Z2006,Z2006⟩,⟨Z2831,(zp false [17,29,39] [] 0 0 (by decide)),Z2831,Z2831⟩⟩,⟨⟨(R Z613 u80 80),(R (zp true [41,59] [32] 0 1 (by decide)) u124 124),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1411,(zp true [26,47,62] [] 0 0 (by decide)),Z1411,Z1411⟩,⟨bk43.1.2.2.2.2.2,(R (zp false [5,18,20] [] 0 0 (by decide)) u70 70),bk43.1.2.2.2.2.2,bk43.1.2.2.2.2.2⟩,⟨Z3237,(zp false [20,24,29] [] 0 0 (by decide)),Z3237,Z3237⟩⟩,⟨⟨Z970,(R (zp true [7,35,38] [] 0 0 (by decide)) u8 8),Z970,Z970⟩,⟨Z1591,(zp false [3,39] [40] 1 0 (by decide)),Z1591,Z1591⟩,⟨bk45.2.2.1.1.1,(R (zp false [6,9,63] [] 0 0 (by decide)) u64 64),bk45.2.2.1.1.1,bk45.2.2.1.1.1⟩,⟨Z3496,(R (zp false [23,39,53] [] 0 0 (by decide)) u88 88),Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.1,(zb 26 1 (by decide)),(zp false [24,29,30] [] 0 0 (by decide)),bk65.1.1.1.2.2.1⟩,⟨Z1000,(zp true [11,14,38] [] 0 0 (by decide)),Z1000,Z1000⟩,⟨(R u16 Z1631 16),(zp false [9,53] [40] 1 0 (by decide)),(R u16 Z1631 16),(R u16 Z1631 16)⟩,⟨(R Z2483 u80 80),(R (zp false [6,23,54] [] 0 0 (by decide)) u88 88),(R Z2483 u80 80),(R Z2483 u80 80)⟩⟩,⟨⟨Z184,(m.conC 8 (by decide)),(zp false [29,51,57] [] 0 0 (by decide)),Z184⟩,⟨(R (R Z1142 u70 70) u88 88),(R (zp true [14,31,59] [] 0 0 (by decide)) u124 124),(R (R Z1142 u70 70) u88 88),(R (R Z1142 u70 70) u88 88)⟩,⟨Z1864,(R (zp false [30,63] [46] 0 1 (by decide)) u64 64),Z1864,Z1864⟩,⟨Z2648,(R (zp false [9,54,63] [] 0 0 (by decide)) u64 64),Z2648,Z2648⟩⟩,⟨⟨bk65.2.2.2.2.2.2,(zp true [21,37] [16] 0 0 (by decide)),bk65.2.2.2.2.2.2,bk65.2.2.2.2.2.2⟩,⟨(R u26 Z1315 26),(R (R (zp true [22,26,61] [] 0 0 (by decide)) u62 62) u126 126),(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨Z2051,(zp false [3,29,30] [] 0 0 (by decide)),Z2051,Z2051⟩,⟨(R (R u56 Z2865 56) u64 64),(zp false [17,51,57] [] 0 0 (by decide)),(R (R u56 Z2865 56) u64 64),(R (R u56 Z2865 56) u64 64)⟩⟩,⟨⟨Z724,(R (zp true [7,11,38] [] 0 0 (by decide)) u8 8),Z724,Z724⟩,⟨Z1431,(R (R (zp true [31,47,61] [] 0 0 (by decide)) u62 62) u126 126),Z1431,Z1431⟩,⟨(R u107 Z2241 107),(R (R (zp false [5,23,53] [] 0 0 (by decide)) u70 70) u88 88),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3317,(zp false [20,51,57] [] 0 0 (by decide)),Z3317,Z3317⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.1,(zb 33 2 (by decide)),(R (zp false [24,39,63] [] 0 0 (by decide)) u64 64),bk1.1.2.1.2.1.1⟩,⟨Z1029,(zp true [11,31,37] [] 0 0 (by decide)),Z1029,Z1029⟩,⟨(R (R Z1677 u80 80) u88 88),(R (zp false [18,63] [46] 0 1 (by decide)) u64 64),(R (R Z1677 u80 80) u88 88),(R (R Z1677 u80 80) u88 88)⟩,⟨bk113.1.1.2.1.1,(R (zp false [6,53,63] [] 0 0 (by decide)) u64 64),bk113.1.1.2.1.1,bk113.1.1.2.1.1⟩⟩,⟨⟨bk65.2.2.2.1.1,(R (zp true [7,14] [32] 0 1 (by decide)) u8 8),(R (zp false [30,53,63] [] 0 0 (by decide)) u64 64),bk65.2.2.2.1.1⟩,⟨Z1158,(R (zp true [14,47,59] [] 0 0 (by decide)) u124 124),Z1158,Z1158⟩,⟨Z1888,(R (zp false [3,5,39] [] 0 0 (by decide)) u70 70),Z1888,Z1888⟩,⟨bk113.2.2.1.1.2.1,(zp false [17,20,57] [] 0 0 (by decide)),bk113.2.2.1.1.2.1,bk113.2.2.1.1.2.1⟩⟩,⟨⟨Z512,(zp true [26,41] [32] 0 1 (by decide)),Z512,Z512⟩,⟨(R u26 Z1331 26),(zp true [22,38,41] [] 0 0 (by decide)),(R u26 Z1331 26),(R u26 Z1331 26)⟩,⟨Z2088,(R (zp false [3,53,63] [] 0 0 (by decide)) u64 64),Z2088,Z2088⟩,⟨(R (R (R Z2998 u90 90) u124 124) u126 126),(R (zp false [18,23,53] [] 0 0 (by decide)) u88 88),(R (R (R Z2998 u90 90) u124 124) u126 126),(R (R (R Z2998 u90 90) u124 124) u126 126)⟩⟩,⟨⟨(R u16 (R (R Z801 u8 8) u14 14) 16),(R (zp true [7,19,31] [] 0 0 (by decide)) u8 8),(R u16 (R (R Z801 u8 8) u14 14) 16),(R u16 (R (R Z801 u8 8) u14 14) 16)⟩,⟨(R u29 Z1477 29),(zp true [37,38,47] [] 0 0 (by decide)),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨bk107.2.1.2.2.1.2,(R (R (zp false [5,27,63] [] 0 0 (by decide)) u64 64) u70 70),bk107.2.1.2.2.1.2,bk107.2.1.2.2.1.2⟩,⟨Z3359,(R (zp false [23,27,30] [] 0 0 (by decide)) u88 88),Z3359,Z3359⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.1,(zb 41 3 (by decide)),(zp false [27,33,53] [] 0 0 (by decide)),bk1.2.1.2.1.2.1⟩,⟨Z1072,(zp true [11,41,47] [] 0 0 (by decide)),Z1072,Z1072⟩,⟨Z1775,(R (zp false [23,27] [46] 0 1 (by decide)) u88 88),Z1775,Z1775⟩,⟨bk49.1.2.2.2.2.2,(zp false [9,20,27] [] 0 0 (by decide)),bk49.1.2.2.2.2.2,bk49.1.2.2.2.2.2⟩⟩,⟨⟨(R Z324 u8 8),(zp true [11,14] [32] 0 1 (by decide)),(zp false [39,51,57] [] 0 0 (by decide)),(R Z324 u8 8)⟩,⟨Z1191,(zp true [19,31,47] [] 0 0 (by decide)),Z1191,Z1191⟩,⟨Z1972,(zp false [3,17,51] [] 0 0 (by decide)),Z1972,Z1972⟩,⟨(R Z2785 u126 126),(zp false [17,24,53] [] 0 0 (by decide)),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨(R u16 Z577 16),(R (zp true [35,59] [16] 1 0 (by decide)) u124 124),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨Z1392,(R (R (zp true [26,31,61] [] 0 0 (by decide)) u62 62) u126 126),Z1392,Z1392⟩,⟨Z2177,(R (zp false [5,17,20] [] 0 0 (by decide)) u70 70),Z2177,Z2177⟩,⟨(R Z3077 u64 64),(R (zp false [18,57,63] [] 0 0 (by decide)) u64 64),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R Z931 u90 90),(R (zp true [7,26,47] [] 0 0 (by decide)) u8 8),(R Z931 u90 90),(R Z931 u90 90)⟩,⟨Z1578,(R (R (zp true [38,61,62] [] 0 0 (by decide)) u62 62) u126 126),Z1578,Z1578⟩,⟨bk109.2.1.1.1.1,(R (zp false [5,39,57] [] 0 0 (by decide)) u70 70),bk109.2.1.1.1.1,bk109.2.1.1.1.1⟩,⟨Z3460,(R (zp false [23,30,51] [] 0 0 (by decide)) u88 88),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),(m.conC 10 (by decide)),(R (zp false [27,57,63] [] 0 0 (by decide)) u64 64),(R Z163 u8 8)⟩,⟨Z1104,(zp true [14,22,31] [] 0 0 (by decide)),Z1104,Z1104⟩,⟨bk107.1.1.2.2.2.2,(R (zp false [24,63] [46] 0 1 (by decide)) u64 64),bk107.1.1.2.2.2.2,bk107.1.1.2.2.2.2⟩,⟨bk49.2.1.1.1.2.1,(zp false [9,27,53] [] 0 0 (by decide)),bk49.2.1.1.1.2.1,bk49.2.1.1.1.2.1⟩⟩,⟨⟨Z345,(R (R (zp true [14,61] [16] 1 0 (by decide)) u62 62) u126 126),Z345,Z345⟩,⟨(R Z1222 u8 8),(zp true [21,35,37] [] 0 0 (by decide)),(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨Z2021,(R (zp false [3,23,39] [] 0 0 (by decide)) u88 88),Z2021,Z2021⟩,⟨(R Z2835 u120 120),(zp false [17,29,57] [] 0 0 (by decide)),(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨(R Z617 u80 80),(R (R (zp true [47,61] [16] 1 0 (by decide)) u62 62) u126 126),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u26 Z1415 26),(zp true [31,35,38] [] 0 0 (by decide)),(R u26 Z1415 26),(R u26 Z1415 26)⟩,⟨bk43.1.2.1.2.2.1,(R (R (zp false [5,20,23] [] 0 0 (by decide)) u70 70) u88 88),bk43.1.2.1.2.2.1,bk43.1.2.1.2.2.1⟩,⟨Z3242,(zp false [20,24,57] [] 0 0 (by decide)),Z3242,Z3242⟩⟩,⟨⟨Z983,(R (zp true [7,35,62] [] 0 0 (by decide)) u8 8),Z983,Z983⟩,⟨Z1605,(R (zp false [5,17] [40] 1 0 (by decide)) u70 70),Z1605,Z1605⟩,⟨(R u109 (R u78 Z2359 78) 109),(zp false [6,17,30] [] 0 0 (by decide)),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨Z3505,(R (zp false [23,51,53] [] 0 0 (by decide)) u88 88),Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(zb 28 1 (by decide)),(zp false [24,29,53] [] 0 0 (by decide)),bk65.1.1.2.1.2.2⟩,⟨Z1004,(zp true [11,19,31] [] 0 0 (by decide)),Z1004,Z1004⟩,⟨(R u16 Z1639 16),(zp false [17,20] [46] 0 1 (by decide)),(R u16 Z1639 16),(R u16 Z1639 16)⟩,⟨bk49.1.1.1.1.2.2,(R (zp false [6,24,63] [] 0 0 (by decide)) u64 64),bk49.1.1.1.1.2.2,bk49.1.1.1.1.2.2⟩⟩,⟨⟨Z188,(m.conC 0 (by decide)),(R (zp false [29,53,63] [] 0 0 (by decide)) u64 64),Z188⟩,⟨(R Z1146 u70 70),(zp true [14,35,47] [] 0 0 (by decide)),(R Z1146 u70 70),(R Z1146 u70 70)⟩,⟨Z1870,(R (zp false [39,63] [40] 1 0 (by decide)) u64 64),Z1870,Z1870⟩,⟨(R (R Z2676 u120 120) u124 124),(zp false [17,18,29] [] 0 0 (by decide)),(R (R Z2676 u120 120) u124 124),(R (R Z2676 u120 120) u124 124)⟩⟩,⟨⟨Z455,(R (R (zp true [21,61] [32] 0 1 (by decide)) u62 62) u126 126),Z455,Z455⟩,⟨(R u26 Z1319 26),(zp true [22,31,47] [] 0 0 (by decide)),(R u26 Z1319 26),(R u26 Z1319 26)⟩,⟨(R u56 Z2057 56),(zp false [3,29,53] [] 0 0 (by decide)),(R u56 Z2057 56),(R u56 Z2057 56)⟩,⟨bk113.2.2.2.1.2.1,(R (zp false [17,53,63] [] 0 0 (by decide)) u64 64),bk113.2.2.2.1.2.1,bk113.2.2.2.1.2.1⟩⟩,⟨⟨Z767,(R (zp true [7,14,19] [] 0 0 (by decide)) u8 8),Z767,Z767⟩,⟨Z1445,(zp true [35,37,38] [] 0 0 (by decide)),Z1445,Z1445⟩,⟨bk43.2.1.2.2.1.1,(R (zp false [5,24,27] [] 0 0 (by decide)) u70 70),bk43.2.1.2.2.1.1,bk43.2.1.2.2.1.1⟩,⟨Z3321,(zp false [20,54,57] [] 0 0 (by decide)),Z3321,Z3321⟩⟩⟩,⟨⟨⟨bk1.1.2.2.2.1.1,(zb 35 1 (by decide)),(R (zp false [24,53,63] [] 0 0 (by decide)) u64 64),bk1.1.2.2.2.1.1⟩,⟨(R Z1036 u88 88),(R (R (zp true [11,31,61] [] 0 0 (by decide)) u62 62) u126 126),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(zp false [20,27] [40] 1 0 (by decide)),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,⟨bk113.1.2.1.1.2.2,(R (zp false [9,17,23] [] 0 0 (by decide)) u88 88),bk113.1.2.1.1.2.2,bk113.1.2.1.1.2.2⟩⟩,⟨⟨(R (R Z268 u8 8) u14 14),(R (zp true [7,26] [32] 0 1 (by decide)) u8 8),(zp false [33,39,51] [] 0 0 (by decide)),(R (R Z268 u8 8) u14 14)⟩,⟨Z1163,(R (R (zp true [14,61,62] [] 0 0 (by decide)) u62 62) u126 126),Z1163,Z1163⟩,⟨bk109.1.1.2.1.1,(R (zp false [3,6,23] [] 0 0 (by decide)) u88 88),bk109.1.1.2.1.1,bk109.1.1.2.1.1⟩,⟨bk113.2.2.1.2.2.1,(R (zp false [17,23,29] [] 0 0 (by decide)) u88 88),bk113.2.2.1.2.2.1,bk113.2.2.1.2.2.1⟩⟩,⟨⟨bk107.1.1.1.2.1.1,(zp true [31,35] [16] 1 0 (by decide)),bk107.1.1.1.2.1.1,bk107.1.1.1.2.1.1⟩,⟨Z1362,(zp true [22,41,47] [] 0 0 (by decide)),Z1362,Z1362⟩,⟨(R Z2098 u120 120),(R (zp false [5,6,29] [] 0 0 (by decide)) u70 70),(R Z2098 u120 120),(R Z2098 u120 120)⟩,⟨bk43.2.2.2.2.2.1,(zp false [18,24,29] [] 0 0 (by decide)),bk43.2.2.2.2.2.1,bk43.2.2.2.2.2.1⟩⟩,⟨⟨(R u49 bk1.2.1.1.1.1 49),(R (R (zp true [7,19,59] [] 0 0 (by decide)) u8 8) u124 124),(R u49 bk1.2.1.1.1.1 49),(R u49 bk1.2.1.1.1.1 49)⟩,⟨(R u29 Z1489 29),(R (zp true [37,47,59] [] 0 0 (by decide)) u124 124),(R u29 Z1489 29),(R u29 Z1489 29)⟩,⟨bk45.1.2.2.2.1,(R (zp false [5,29,51] [] 0 0 (by decide)) u70 70),bk45.1.2.2.2.1,bk45.1.2.2.2.1⟩,⟨Z3376,(R (zp false [23,27,54] [] 0 0 (by decide)) u88 88),Z3376,Z3376⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.2,(zb 42 1 (by decide)),(zp false [27,39,53] [] 0 0 (by decide)),bk65.2.1.1.2.2.2⟩,⟨Z1091,(R (R (zp true [11,47,61] [] 0 0 (by decide)) u62 62) u126 126),Z1091,Z1091⟩,⟨Z1779,(R (zp false [23,51] [40] 1 0 (by decide)) u88 88),Z1779,Z1779⟩,⟨bk113.1.2.2.1.2.1,(R (zp false [9,23,24] [] 0 0 (by decide)) u88 88),bk113.1.2.2.1.2.1,bk113.1.2.2.1.2.1⟩⟩,⟨⟨Z330,(zp true [11,47] [16] 1 0 (by decide)),(R (zp false [39,54,63] [] 0 0 (by decide)) u64 64),Z330⟩,⟨(R Z1195 u88 88),(zp true [19,35,41] [] 0 0 (by decide)),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z1986,(zp false [3,18,27] [] 0 0 (by decide)),Z1986,Z1986⟩,⟨(R u56 Z2796 56),(zp false [17,27,39] [] 0 0 (by decide)),(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨Z593,(zp true [37,38] [32] 0 1 (by decide)),Z593,Z593⟩,⟨Z1397,(R (R (zp true [26,35,61] [] 0 0 (by decide)) u62 62) u126 126),Z1397,Z1397⟩,⟨Z2196,(R (zp false [5,17,29] [] 0 0 (by decide)) u70 70),Z2196,Z2196⟩,⟨bk109.2.2.2.2.2.2,(R (zp false [20,23,30] [] 0 0 (by decide)) u88 88),bk109.2.2.2.2.2.2,bk109.2.2.2.2.2.2⟩⟩,⟨⟨Z941,(R (zp true [7,31,35] [] 0 0 (by decide)) u8 8),Z941,Z941⟩,⟨(R u29 Z1583 29),(R (R (R (zp true [41,59,61] [] 0 0 (by decide)) u62 62) u124 124) u126 126),(R u29 Z1583 29),(R u29 Z1583 29)⟩,⟨bk109.1.2.2.1.1,(R (R (zp false [5,51,63] [] 0 0 (by decide)) u64 64) u70 70),bk109.1.2.2.1.1,bk109.1.2.2.1.1⟩,⟨Z3467,(R (R (zp false [23,30,63] [] 0 0 (by decide)) u64 64) u88 88),Z3467,Z3467⟩⟩⟩,⟨⟨⟨Z172,(zb 53 5 (by decide)),(R (zp false [29,30,63] [] 0 0 (by decide)) u64 64),Z172⟩,⟨Z1108,(R (R (zp true [14,22,61] [] 0 0 (by decide)) u62 62) u126 126),Z1108,Z1108⟩,⟨Z1838,(zp false [27,53] [46] 0 1 (by decide)),Z1838,Z1838⟩,⟨bk113.2.1.2.1.1,(zp false [9,29,51] [] 0 0 (by decide)),bk113.2.1.2.1.1,bk113.2.1.2.1.1⟩⟩,⟨⟨Z349,(zp true [19,22] [32] 0 1 (by decide)),Z349,Z349⟩,⟨(R (R Z1301 u90 90) u93 93),(R (R (zp true [21,37,61] [] 0 0 (by decide)) u62 62) u126 126),(R (R Z1301 u90 90) u93 93),(R (R Z1301 u90 90) u93 93)⟩,⟨Z2026,(R (R (zp false [3,23,63] [] 0 0 (by decide)) u64 64) u88 88),Z2026,Z2026⟩,⟨Z2839,(zp false [17,30,53] [] 0 0 (by decide)),Z2839,Z2839⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(zp true [47,62] [32] 0 1 (by decide)),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1419,(R (R (zp true [31,35,61] [] 0 0 (by decide)) u62 62) u126 126),Z1419,Z1419⟩,⟨bk107.1.2.2.2.2.2,(R (zp false [5,20,33] [] 0 0 (by decide)) u70 70),bk107.1.2.2.2.2.2,bk107.1.2.2.2.2.2⟩,⟨Z3258,(zp false [20,27,57] [] 0 0 (by decide)),Z3258,Z3258⟩⟩,⟨⟨Z988,(R (zp true [7,38,47] [] 0 0 (by decide)) u8 8),Z988,Z988⟩,⟨Z1615,(R (R (zp false [5,23] [40] 1 0 (by decide)) u70 70) u88 88),Z1615,Z1615⟩,⟨(R u45 bk43.2.2.1.2.1.2 45),(zp false [6,17,54] [] 0 0 (by decide)),(R u45 bk43.2.2.1.2.1.2 45),(R u45 bk43.2.2.1.2.1.2 45)⟩,⟨Z3521,(R (zp false [23,53,54] [] 0 0 (by decide)) u88 88),Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.1.1,(zb 31 1 (by decide)),(zp false [24,30,51] [] 0 0 (by decide)),bk65.1.1.2.2.1.1⟩,⟨Z1008,(R (R (zp true [11,21,61] [] 0 0 (by decide)) u62 62) u126 126),Z1008,Z1008⟩,⟨Z1655,(zp false [17,27] [40] 1 0 (by decide)),Z1655,Z1655⟩,⟨bk113.1.1.1.2.1,(zp false [6,29,39] [] 0 0 (by decide)),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩⟩,⟨⟨Z192,(m.conC 6 (by decide)),(zp false [30,33,53] [] 0 0 (by decide)),Z192⟩,⟨Z1150,(zp true [14,37,47] [] 0 0 (by decide)),Z1150,Z1150⟩,⟨Z1879,(R (zp false [53,63] [40] 1 0 (by decide)) u64 64),Z1879,Z1879⟩,⟨(R (R Z2680 u120 120) u124 124),(zp false [17,18,51] [] 0 0 (by decide)),(R (R Z2680 u120 120) u124 124),(R (R Z2680 u120 120) u124 124)⟩⟩,⟨⟨(R Z481 u14 14),(zp true [22,47] [32] 0 1 (by decide)),(R Z481 u14 14),(R Z481 u14 14)⟩,⟨(R u26 Z1323 26),(zp true [22,35,38] [] 0 0 (by decide)),(R u26 Z1323 26),(R u26 Z1323 26)⟩,⟨(R u56 Z2066 56),(zp false [3,33,39] [] 0 0 (by decide)),(R u56 Z2066 56),(R u56 Z2066 56)⟩,⟨Z2942,(R (zp false [18,20,23] [] 0 0 (by decide)) u88 88),Z2942,Z2942⟩⟩,⟨⟨(R Z775 u80 80),(R (zp true [7,14,35] [] 0 0 (by decide)) u8 8),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨(R (R Z1461 u90 90) u124 124),(zp true [35,38,47] [] 0 0 (by decide)),(R (R Z1461 u90 90) u124 124),(R (R Z1461 u90 90) u124 124)⟩,⟨bk43.2.1.2.2.1.2,(R (zp false [5,24,57] [] 0 0 (by decide)) u70 70),bk43.2.1.2.2.1.2,bk43.2.1.2.2.1.2⟩,⟨Z3335,(R (zp false [23,24,30] [] 0 0 (by decide)) u88 88),Z3335,Z3335⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(zb 38 0 (by decide)),(zp false [27,29,53] [] 0 0 (by decide)),bk65.1.2.1.2.1.1⟩,⟨(R Z1040 u88 88),(zp true [11,35,47] [] 0 0 (by decide)),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1744,(zp false [20,51] [40] 1 0 (by decide)),Z1744,Z1744⟩,⟨Z2522,(zp false [9,17,51] [] 0 0 (by decide)),Z2522,Z2522⟩⟩,⟨⟨(R Z272 u14 14),(R (zp true [7,41] [32] 0 1 (by decide)) u8 8),(R (zp false [33,39,63] [] 0 0 (by decide)) u64 64),(R Z272 u14 14)⟩,⟨Z1167,(zp true [19,22,47] [] 0 0 (by decide)),Z1167,Z1167⟩,⟨Z1939,(zp false [3,9,53] [] 0 0 (by decide)),Z1939,Z1939⟩,⟨(R u56 Z2750 56),(R (zp false [17,23,51] [] 0 0 (by decide)) u88 88),(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨bk107.1.1.2.1.1,(zp true [31,47] [32] 0 1 (by decide)),bk107.1.1.2.1.1,bk107.1.1.2.1.1⟩,⟨Z1382,(R (zp true [22,47,59] [] 0 0 (by decide)) u124 124),Z1382,Z1382⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(R (zp false [5,9,20] [] 0 0 (by decide)) u70 70),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,⟨bk107.2.2.2.2.2.1,(zp false [18,27,57] [] 0 0 (by decide)),bk107.2.2.2.2.2.1,bk107.2.2.2.2.2.1⟩⟩,⟨⟨(R u113 bk65.2.1.1.1.1 113),(R (zp true [7,21,38] [] 0 0 (by decide)) u8 8),(R u113 bk65.2.1.1.1.1 113),(R u113 bk65.2.1.1.1.1 113)⟩,⟨(R u78 Z1559 78),(R (R (zp true [37,61,62] [] 0 0 (by decide)) u62 62) u126 126),(R u78 Z1559 78),(R u78 Z1559 78)⟩,⟨bk45.1.2.2.1.2.1,(R (zp false [5,30,39] [] 0 0 (by decide)) u70 70),bk45.1.2.2.1.2.1,bk45.1.2.2.1.2.1⟩,⟨Z3384,(R (zp false [23,29,33] [] 0 0 (by decide)) u88 88),Z3384,Z3384⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(zb 44 1 (by decide)),(zp false [27,51,53] [] 0 0 (by decide)),bk65.2.1.1.2.1.2⟩,⟨Z1096,(zp true [14,19,22] [] 0 0 (by decide)),Z1096,Z1096⟩,⟨Z1784,(R (R (zp false [23,63] [46] 0 1 (by decide)) u64 64) u88 88),Z1784,Z1784⟩,⟨bk113.1.2.2.2.1,(R (zp false [9,23,57] [] 0 0 (by decide)) u88 88),bk113.1.2.2.2.1,bk113.1.2.2.2.1⟩⟩,⟨⟨Z334,(R (R (zp true [11,61] [32] 0 1 (by decide)) u62 62) u126 126),(R (zp false [51,53,63] [] 0 0 (by decide)) u64 64),Z334⟩,⟨(R Z1199 u88 88),(R (R (zp true [19,37,61] [] 0 0 (by decide)) u62 62) u126 126),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R Z1993 u70 70),(R (zp false [3,20,23] [] 0 0 (by decide)) u88 88),(R Z1993 u70 70),(R Z1993 u70 70)⟩,⟨Z2827,(zp false [17,27,57] [] 0 0 (by decide)),Z2827,Z2827⟩⟩,⟨⟨Z606,(R (R (zp true [37,61] [32] 0 1 (by decide)) u62 62) u126 126),Z606,Z606⟩,⟨Z1407,(R (zp true [26,41,59] [] 0 0 (by decide)) u124 124),Z1407,Z1407⟩,⟨Z2203,(R (zp false [5,17,53] [] 0 0 (by decide)) u70 70),Z2203,Z2203⟩,⟨(R Z3232 u64 64),(R (zp false [20,23,53] [] 0 0 (by decide)) u88 88),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z960,(R (R (zp true [7,31,59] [] 0 0 (by decide)) u8 8) u124 124),Z960,Z960⟩,⟨(R u29 Z1587 29),(R (R (zp true [47,61,62] [] 0 0 (by decide)) u62 62) u126 126),(R u29 Z1587 29),(R u29 Z1587 29)⟩,⟨bk109.2.1.2.1.1,(R (R (zp false [5,54,63] [] 0 0 (by decide)) u64 64) u70 70),bk109.2.1.2.1.1,bk109.2.1.2.1.1⟩,⟨Z3488,(R (zp false [23,33,54] [] 0 0 (by decide)) u88 88),Z3488,Z3488⟩⟩⟩,⟨⟨⟨Z176,(zb 55 2 (by decide)),(R (zp false [29,33,63] [] 0 0 (by decide)) u64 64),Z176⟩,⟨Z1112,(R (zp true [14,26,59] [] 0 0 (by decide)) u124 124),Z1112,Z1112⟩,⟨Z1849,(zp false [29,51] [40] 1 0 (by decide)),Z1849,Z1849⟩,⟨bk113.2.1.1.2.2.2,(zp false [9,30,57] [] 0 0 (by decide)),bk113.2.1.1.2.2.2,bk113.2.1.1.2.2.2⟩⟩,⟨⟨Z386,(zp true [19,37] [16] 1 0 (by decide)),Z386,Z386⟩,⟨(R Z1306 u93 93),(R (R (R (zp true [21,59,61] [] 0 0 (by decide)) u62 62) u124 124) u126 126),(R Z1306 u93 93),(R Z1306 u93 93)⟩,⟨Z2041,(zp false [3,24,57] [] 0 0 (by decide)),Z2041,Z2041⟩,⟨(R u56 Z2846 56),(zp false [17,33,51] [] 0 0 (by decide)),(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨(R u78 Z703 78),(R (R (zp true [61,62] [16] 1 0 (by decide)) u62 62) u126 126),(R u78 Z703 78),(R u78 Z703 78)⟩,⟨Z1423,(R (R (zp true [31,37,61] [] 0 0 (by decide)) u62 62) u126 126),Z1423,Z1423⟩,⟨bk107.1.2.2.1.2.1,(R (R (zp false [5,20,63] [] 0 0 (by decide)) u64 64) u70 70),bk107.1.2.2.1.2.1,bk107.1.2.2.1.2.1⟩,⟨Z3263,(R (zp false [20,29,63] [] 0 0 (by decide)) u64 64),Z3263,Z3263⟩⟩,⟨⟨Z992,(R (R (R (zp true [7,41,61] [] 0 0 (by decide)) u8 8) u62 62) u126 126),Z992,Z992⟩,⟨(R Z1619 u93 93),(R (zp false [5,57] [40] 1 0 (by decide)) u70 70),(R Z1619 u93 93),(R Z1619 u93 93)⟩,⟨(R u109 bk107.2.2.1.2.1.2 109),(zp false [6,18,29] [] 0 0 (by decide)),(R u109 bk107.2.2.1.2.1.2 109),(R u109 bk107.2.2.1.2.1.2 109)⟩,⟨Z3546,(R (R (zp false [23,54,63] [] 0 0 (by decide)) u64 64) u88 88),Z3546,Z3546⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(zb 25 4 (by decide)),(zp false [24,27,54] [] 0 0 (by decide)),(R u1 Z18 1)⟩,⟨Z997,(R (R (R (zp true [7,61,62] [] 0 0 (by decide)) u8 8) u62 62) u126 126),Z997,Z997⟩,⟨Z1625,(zp false [9,20] [40] 1 0 (by decide)),Z1625,Z1625⟩,⟨(R Z2456 u64 64),(R (zp false [6,23,29] [] 0 0 (by decide)) u88 88),(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨Z181,(zb 59 0 (by decide)),(R (zp false [29,39,63] [] 0 0 (by decide)) u64 64),Z181⟩,⟨Z1128,(zp true [14,31,38] [] 0 0 (by decide)),Z1128,Z1128⟩,⟨Z1859,(R (zp false [29,63] [46] 0 0 (by decide)) u64 64),Z1859,Z1859⟩,⟨(R u56 Z2645 56),(R (zp false [9,51,63] [] 0 0 (by decide)) u64 64),(R u56 Z2645 56),(R u56 Z2645 56)⟩⟩,⟨⟨bk1.2.2.2.2.1.2,(R (zp true [19,59] [16] 1 0 (by decide)) u124 124),bk1.2.2.2.2.1.2,bk1.2.2.2.2.1.2⟩,⟨(R u26 Z1312 26),(zp true [22,26,38] [] 0 0 (by decide)),(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨Z2048,(zp false [3,27,53] [] 0 0 (by decide)),Z2048,Z2048⟩,⟨(R u56 Z2856 56),(zp false [17,39,57] [] 0 0 (by decide)),(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩,⟨⟨(R (R u78 (R Z721 u70 70) 78) u80 80),(R (zp true [7,11,31] [] 0 0 (by decide)) u8 8),(R (R u78 (R Z721 u70 70) 78) u80 80),(R (R u78 (R Z721 u70 70) 78) u80 80)⟩,⟨(R u26 Z1428 26),(R (zp true [31,41,59] [] 0 0 (by decide)) u124 124),(R u26 Z1428 26),(R u26 Z1428 26)⟩,⟨bk107.1.2.1.2.2.2,(R (R (zp false [5,23,33] [] 0 0 (by decide)) u70 70) u88 88),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩,⟨(R (R Z3314 u120 120) u126 126),(R (zp false [20,33,63] [] 0 0 (by decide)) u64 64),(R (R Z3314 u120 120) u126 126),(R (R Z3314 u120 120) u126 126)⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.2,(m.conC 11 (by decide)),(zp false [24,39,51] [] 0 0 (by decide)),bk1.1.2.1.2.1.2⟩,⟨Z1023,(R (zp true [11,26,59] [] 0 0 (by decide)) u124 124),Z1023,Z1023⟩,⟨(R Z1674 u80 80),(R (zp false [17,63] [40] 1 0 (by decide)) u64 64),(R Z1674 u80 80),(R Z1674 u80 80)⟩,⟨bk113.1.1.2.1.2.2,(zp false [6,39,57] [] 0 0 (by decide)),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩⟩,⟨⟨bk1.2.2.1.2.2.2,(zb 62 5 (by decide)),(zp false [30,51,57] [] 0 0 (by decide)),bk1.2.2.1.2.2.2⟩,⟨Z1155,(zp true [14,41,47] [] 0 0 (by decide)),Z1155,Z1155⟩,⟨Z1885,(R (R (zp false [3,5,23] [] 0 0 (by decide)) u70 70) u88 88),Z1885,Z1885⟩,⟨bk49.2.1.2.2.2.1,(zp false [17,20,27] [] 0 0 (by decide)),bk49.2.1.2.2.2.1,bk49.2.1.2.2.2.1⟩⟩,⟨⟨Z500,(zp true [22,62] [16] 1 0 (by decide)),Z500,Z500⟩,⟨(R u26 Z1328 26),(zp true [22,37,47] [] 0 0 (by decide)),(R u26 Z1328 26),(R u26 Z1328 26)⟩,⟨Z2082,(zp false [3,39,57] [] 0 0 (by decide)),Z2082,Z2082⟩,⟨(R (R (R Z2995 u90 90) u124 124) u126 126),(R (zp false [18,23,30] [] 0 0 (by decide)) u88 88),(R (R (R Z2995 u90 90) u124 124) u126 126),(R (R (R Z2995 u90 90) u124 124) u126 126)⟩⟩,⟨⟨(R u16 Z796 16),(R (R (R (zp true [7,14,61] [] 0 0 (by decide)) u8 8) u62 62) u126 126),(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R u29 Z1467 29),(zp true [35,47,62] [] 0 0 (by decide)),(R u29 Z1467 29),(R u29 Z1467 29)⟩,⟨bk107.2.1.2.1.2.1,(R (zp false [5,27,51] [] 0 0 (by decide)) u70 70),bk107.2.1.2.1.2.1,bk107.2.1.2.1.2.1⟩,⟨Z3353,(R (zp false [23,24,57] [] 0 0 (by decide)) u88 88),Z3353,Z3353⟩⟩⟩,⟨⟨⟨Z88,(zb 38 5 (by decide)),(zp false [27,30,57] [] 0 0 (by decide)),Z88⟩,⟨(R u29 Z1056 29),(R (zp true [11,37,59] [] 0 0 (by decide)) u124 124),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1770,(R (zp false [23,24] [40] 1 0 (by decide)) u88 88),Z1770,Z1770⟩,⟨bk49.1.2.2.2.1,(R (zp false [9,18,63] [] 0 0 (by decide)) u64 64),bk49.1.2.2.2.1,bk49.1.2.2.2.1⟩⟩,⟨⟨(R Z321 u8 8),(R (R (R (zp true [7,61] [32] 0 0 (by decide)) u8 8) u62 62) u126 126),(R (zp false [33,57,63] [] 0 0 (by decide)) u64 64),(R Z321 u8 8)⟩,⟨Z1188,(R (R (zp true [19,26,61] [] 0 0 (by decide)) u62 62) u126 126),Z1188,Z1188⟩,⟨Z1959,(zp false [3,17,29] [] 0 0 (by decide)),Z1959,Z1959⟩,⟨(R (R Z2782 u120 120) u126 126),(zp false [17,24,27] [] 0 0 (by decide)),(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩⟩,⟨⟨Z559,(zp true [35,37] [32] 0 1 (by decide)),Z559,Z559⟩,⟨Z1389,(R (R (zp true [22,61,62] [] 0 0 (by decide)) u62 62) u126 126),Z1389,Z1389⟩,⟨Z2155,(R (zp false [5,9,57] [] 0 0 (by decide)) u70 70),Z2155,Z2155⟩,⟨(R Z3074 u64 64),(R (zp false [18,33,63] [] 0 0 (by decide)) u64 64),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z921,(R (R (zp true [7,22,59] [] 0 0 (by decide)) u8 8) u124 124),Z921,Z921⟩,⟨(R u29 Z1575 29),(zp true [38,47,62] [] 0 0 (by decide)),(R u29 Z1575 29),(R u29 Z1575 29)⟩,⟨bk109.1.2.2.2.2.2,(R (R (zp false [5,33,63] [] 0 0 (by decide)) u64 64) u70 70),bk109.1.2.2.2.2.2,bk109.1.2.2.2.2.2⟩,⟨Z3436,(R (zp false [23,29,57] [] 0 0 (by decide)) u88 88),Z3436,Z3436⟩⟩⟩,⟨⟨⟨Z141,(zb 47 2 (by decide)),(R (zp false [27,53,63] [] 0 0 (by decide)) u64 64),Z141⟩,⟨Z1101,(R (R (zp true [14,19,61] [] 0 0 (by decide)) u62 62) u126 126),Z1101,Z1101⟩,⟨bk107.1.1.2.1.2.2,(zp false [24,57] [40] 1 0 (by decide)),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,⟨Z2574,(zp false [9,24,53] [] 0 0 (by decide)),Z2574,Z2574⟩⟩,⟨⟨Z342,(zp true [14,41] [32] 0 1 (by decide)),(R (zp false [54,57,63] [] 0 0 (by decide)) u64 64),Z342⟩,⟨(R u56 Z1214 56),(R (R (zp true [21,22,61] [] 0 0 (by decide)) u62 62) u126 126),(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨Z2017,(R (zp false [3,23,27] [] 0 0 (by decide)) u88 88),Z2017,Z2017⟩,⟨Z2832,(zp false [17,29,51] [] 0 0 (by decide)),Z2832,Z2832⟩⟩,⟨⟨(R Z614 u80 80),(R (R (zp true [41,61] [32] 0 1 (by decide)) u62 62) u126 126),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1412,(R (R (R (zp true [26,59,61] [] 0 0 (by decide)) u62 62) u124 124) u126 126),Z1412,Z1412⟩,⟨bk43.1.2.2.2.1.2,(R (R (zp false [5,18,23] [] 0 0 (by decide)) u70 70) u88 88),bk43.1.2.2.2.1.2,bk43.1.2.2.2.1.2⟩,⟨Z3238,(zp false [20,24,30] [] 0 0 (by decide)),Z3238,Z3238⟩⟩,⟨⟨Z971,(R (zp true [7,35,47] [] 0 0 (by decide)) u8 8),Z971,Z971⟩,⟨Z1592,(zp false [3,39] [46] 0 1 (by decide)),Z1592,Z1592⟩,⟨bk45.2.1.2.2.1,(zp false [6,17,18] [] 0 0 (by decide)),bk45.2.1.2.2.1,bk45.2.1.2.2.1⟩,⟨Z3498,(R (zp false [23,39,54] [] 0 0 (by decide)) u88 88),Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.1,(zb 26 2 (by decide)),(zp false [24,29,33] [] 0 0 (by decide)),bk65.1.1.1.1.1⟩,⟨Z1001,(R (zp true [11,14,59] [] 0 0 (by decide)) u124 124),Z1001,Z1001⟩,⟨(R u16 Z1633 16),(zp false [9,57] [46] 0 0 (by decide)),(R u16 Z1633 16),(R u16 Z1633 16)⟩,⟨(R Z2484 u80 80),(R (zp false [6,23,57] [] 0 0 (by decide)) u88 88),(R Z2484 u80 80),(R Z2484 u80 80)⟩⟩,⟨⟨Z185,(zb 59 3 (by decide)),(R (zp false [29,51,63] [] 0 0 (by decide)) u64 64),Z185⟩,⟨(R Z1143 u88 88),(R (R (zp true [14,31,61] [] 0 0 (by decide)) u62 62) u126 126),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1866,(zp false [33,57] [40] 1 0 (by decide)),Z1866,Z1866⟩,⟨Z2664,(R (zp false [9,57,63] [] 0 0 (by decide)) u64 64),Z2664,Z2664⟩⟩,⟨⟨bk65.2.2.2.2.1.2,(zp true [21,37] [16] 1 0 (by decide)),bk65.2.2.2.2.1.2,bk65.2.2.2.2.1.2⟩,⟨(R u26 Z1316 26),(zp true [22,26,62] [] 0 0 (by decide)),(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨(R u56 Z2052 56),(zp false [3,29,33] [] 0 0 (by decide)),(R u56 Z2052 56),(R u56 Z2052 56)⟩,⟨Z2893,(R (zp false [17,51,63] [] 0 0 (by decide)) u64 64),Z2893,Z2893⟩⟩,⟨⟨(R u16 Z732 16),(R (zp true [7,11,47] [] 0 0 (by decide)) u8 8),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1432,(zp true [31,47,62] [] 0 0 (by decide)),Z1432,Z1432⟩,⟨Z2242,(R (R (zp false [5,23,54] [] 0 0 (by decide)) u70 70) u88 88),Z2242,Z2242⟩,⟨Z3318,(R (zp false [20,51,63] [] 0 0 (by decide)) u64 64),Z3318,Z3318⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.1,(zb 33 5 (by decide)),(zp false [24,51,57] [] 0 0 (by decide)),bk1.1.2.2.1.2.1⟩,⟨Z1030,(zp true [11,31,38] [] 0 0 (by decide)),Z1030,Z1030⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(R (zp false [20,23] [40] 1 0 (by decide)) u88 88),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,⟨bk113.1.2.1.1.1,(zp false [6,54,57] [] 0 0 (by decide)),bk113.1.2.1.1.1,bk113.1.2.1.1.1⟩⟩,⟨⟨bk65.2.1.2.2.2.2,(R (zp true [7,21] [16] 1 0 (by decide)) u8 8),(zp false [30,54,57] [] 0 0 (by decide)),bk65.2.1.2.2.2.2⟩,⟨Z1159,(R (R (zp true [14,47,61] [] 0 0 (by decide)) u62 62) u126 126),Z1159,Z1159⟩,⟨Z1889,(R (zp false [3,5,53] [] 0 0 (by decide)) u70 70),Z1889,Z1889⟩,⟨bk113.2.2.1.1.1,(R (zp false [17,20,63] [] 0 0 (by decide)) u64 64),bk113.2.2.1.1.1,bk113.2.2.1.1.1⟩⟩,⟨⟨bk43.1.1.1.1.1,(zp true [26,47] [16] 1 0 (by decide)),bk43.1.1.1.1.1,bk43.1.1.1.1.1⟩,⟨(R u26 Z1333 26),(zp true [22,38,47] [] 0 0 (by decide)),(R u26 Z1333 26),(R u26 Z1333 26)⟩,⟨Z2090,(R (zp false [3,57,63] [] 0 0 (by decide)) u64 64),Z2090,Z2090⟩,⟨Z2999,(R (zp false [18,23,57] [] 0 0 (by decide)) u88 88),Z2999,Z2999⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.1.2 49),(R (zp true [7,19,35] [] 0 0 (by decide)) u8 8),(R u49 bk1.1.2.2.2.1.2 49),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨(R u29 Z1480 29),(R (R (zp true [37,38,61] [] 0 0 (by decide)) u62 62) u126 126),(R u29 Z1480 29),(R u29 Z1480 29)⟩,⟨bk107.2.1.1.2.2.1,(R (zp false [5,29,30] [] 0 0 (by decide)) u70 70),bk107.2.1.1.2.2.1,bk107.2.1.1.2.2.1⟩,⟨Z3372,(R (zp false [23,27,39] [] 0 0 (by decide)) u88 88),Z3372,Z3372⟩⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(zb 41 4 (by decide)),(zp false [27,33,57] [] 0 0 (by decide)),bk1.2.1.1.2.1.2⟩,⟨Z1084,(R (zp true [11,41,59] [] 0 0 (by decide)) u124 124),Z1084,Z1084⟩,⟨Z1776,(R (zp false [23,29] [40] 1 0 (by decide)) u88 88),Z1776,Z1776⟩,⟨bk49.1.2.2.2.2.1,(zp false [9,20,53] [] 0 0 (by decide)),bk49.1.2.2.2.2.1,bk49.1.2.2.2.2.1⟩⟩,⟨⟨(R Z325 u8 8),(zp true [11,21] [32] 0 1 (by decide)),(R (zp false [39,51,63] [] 0 0 (by decide)) u64 64),(R Z325 u8 8)⟩,⟨Z1192,(R (zp true [19,31,59] [] 0 0 (by decide)) u124 124),Z1192,Z1192⟩,⟨Z1975,(zp false [3,17,54] [] 0 0 (by decide)),Z1975,Z1975⟩,⟨(R (R Z2786 u120 120) u126 126),(zp false [17,24,57] [] 0 0 (by decide)),(R (R Z2786 u120 120) u126 126),(R (R Z2786 u120 120) u126 126)⟩⟩,⟨⟨Z579,(R (zp true [35,59] [32] 0 1 (by decide)) u124 124),Z579,Z579⟩,⟨Z1393,(zp true [26,31,62] [] 0 0 (by decide)),Z1393,Z1393⟩,⟨Z2178,(R (R (zp false [5,17,23] [] 0 0 (by decide)) u70 70) u88 88),Z2178,Z2178⟩,⟨(R Z3078 u64 64),(R (zp false [20,23,24] [] 0 0 (by decide)) u88 88),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨Z932,(R (R (zp true [7,26,59] [] 0 0 (by decide)) u8 8) u124 124),Z932,Z932⟩,⟨Z1580,(R (zp true [41,47,59] [] 0 0 (by decide)) u124 124),Z1580,Z1580⟩,⟨bk109.1.2.2.1.2,(R (R (zp false [5,39,63] [] 0 0 (by decide)) u64 64) u70 70),bk109.1.2.2.1.2,bk109.1.2.2.1.2⟩,⟨Z3463,(R (zp false [23,30,53] [] 0 0 (by decide)) u88 88),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),(zb 48 1 (by decide)),(zp false [29,30,51] [] 0 0 (by decide)),(R Z164 u8 8)⟩,⟨Z1105,(zp true [14,22,35] [] 0 0 (by decide)),Z1105,Z1105⟩,⟨bk107.1.1.2.2.2.1,(zp false [27,30] [40] 1 0 (by decide)),bk107.1.1.2.2.2.1,bk107.1.1.2.2.2.1⟩,⟨bk113.2.1.2.1.2.2,(zp false [9,27,57] [] 0 0 (by decide)),bk113.2.1.2.1.2.2,bk113.2.1.2.1.2.2⟩⟩,⟨⟨Z346,(R (R (zp true [14,61] [32] 0 1 (by decide)) u62 62) u126 126),Z346,Z346⟩,⟨(R u29 (R u26 Z1255 26) 29),(zp true [21,35,41] [] 0 0 (by decide)),(R u29 (R u26 Z1255 26) 29),(R u29 (R u26 Z1255 26) 29)⟩,⟨Z2022,(R (zp false [3,23,51] [] 0 0 (by decide)) u88 88),Z2022,Z2022⟩,⟨(R Z2836 u120 120),(R (zp false [17,29,63] [] 0 0 (by decide)) u64 64),(R Z2836 u120 120),(R Z2836 u120 120)⟩⟩,⟨⟨Z618,(R (R (zp true [47,61] [32] 0 0 (by decide)) u62 62) u126 126),Z618,Z618⟩,⟨(R u26 Z1416 26),(zp true [31,35,41] [] 0 0 (by decide)),(R u26 Z1416 26),(R u26 Z1416 26)⟩,⟨bk43.2.1.1.2.1.2,(R (zp false [5,20,24] [] 0 0 (by decide)) u70 70),bk43.2.1.1.2.1.2,bk43.2.1.1.2.1.2⟩,⟨Z3244,(R (zp false [20,24,63] [] 0 0 (by decide)) u64 64),Z3244,Z3244⟩⟩,⟨⟨Z984,(R (zp true [7,37,38] [] 0 0 (by decide)) u8 8),Z984,Z984⟩,⟨Z1606,(R (zp false [5,17] [46] 0 1 (by decide)) u70 70),Z1606,Z1606⟩,⟨bk109.2.1.2.2.1,(zp false [6,17,33] [] 0 0 (by decide)),bk109.2.1.2.2.1,bk109.2.1.2.2.1⟩,⟨Z3506,(R (zp false [23,51,54] [] 0 0 (by decide)) u88 88),Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.2,(zb 28 4 (by decide)),(zp false [24,29,57] [] 0 0 (by decide)),bk65.1.1.1.2.2.2⟩,⟨Z1005,(zp true [11,19,35] [] 0 0 (by decide)),Z1005,Z1005⟩,⟨(R u16 Z1642 16),(R (zp false [17,23] [40] 1 0 (by decide)) u88 88),(R u16 Z1642 16),(R u16 Z1642 16)⟩,⟨bk49.1.1.1.2.1,(zp false [6,27,53] [] 0 0 (by decide)),bk49.1.1.1.2.1,bk49.1.1.1.2.1⟩⟩,⟨⟨Z189,(m.conC 1 (by decide)),(R (zp false [29,54,63] [] 0 0 (by decide)) u64 64),Z189⟩,⟨(R (R Z1147 u70 70) u88 88),(R (zp true [14,35,59] [] 0 0 (by decide)) u124 124),(R (R Z1147 u70 70) u88 88),(R (R Z1147 u70 70) u88 88)⟩,⟨Z1875,(zp false [51,57] [40] 1 0 (by decide)),Z1875,Z1875⟩,⟨(R Z2677 u120 120),(zp false [17,18,30] [] 0 0 (by decide)),(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨Z459,(zp true [22,26] [16] 1 0 (by decide)),Z459,Z459⟩,⟨(R u26 Z1320 26),(R (zp true [22,31,59] [] 0 0 (by decide)) u124 124),(R u26 Z1320 26),(R u26 Z1320 26)⟩,⟨Z2060,(R (zp false [3,29,63] [] 0 0 (by decide)) u64 64),Z2060,Z2060⟩,⟨bk113.2.2.2.2.2.1,(zp false [17,54,57] [] 0 0 (by decide)),bk113.2.2.2.2.2.1,bk113.2.2.2.2.2.1⟩⟩,⟨⟨(R Z772 u80 80),(R (zp true [7,14,22] [] 0 0 (by decide)) u8 8),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1447,(zp true [35,37,47] [] 0 0 (by decide)),Z1447,Z1447⟩,⟨bk43.2.1.2.1.1,(R (zp false [5,24,29] [] 0 0 (by decide)) u70 70),bk43.2.1.2.1.1,bk43.2.1.2.1.1⟩,⟨Z3322,(R (zp false [20,57,63] [] 0 0 (by decide)) u64 64),Z3322,Z3322⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(zb 35 2 (by decide)),(R (zp false [24,54,63] [] 0 0 (by decide)) u64 64),bk1.1.2.1.1.2.1⟩,⟨(R Z1037 u88 88),(zp true [11,35,37] [] 0 0 (by decide)),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(zp false [20,30] [40] 1 0 (by decide)),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,⟨bk113.1.2.1.1.2.1,(zp false [9,17,24] [] 0 0 (by decide)),bk113.1.2.1.1.2.1,bk113.1.2.1.1.2.1⟩⟩,⟨⟨(R (R Z269 u8 8) u14 14),(R (zp true [7,31] [32] 0 1 (by decide)) u8 8),(zp false [33,39,53] [] 0 0 (by decide)),(R (R Z269 u8 8) u14 14)⟩,⟨Z1164,(R (zp true [19,21,59] [] 0 0 (by decide)) u124 124),Z1164,Z1164⟩,⟨bk109.1.1.2.1.2,(zp false [3,6,39] [] 0 0 (by decide)),bk109.1.1.2.1.2,bk109.1.1.2.1.2⟩,⟨bk113.2.1.2.2.2.2,(R (zp false [17,23,30] [] 0 0 (by decide)) u88 88),bk113.2.1.2.2.2.2,bk113.2.1.2.2.2.2⟩⟩,⟨⟨bk107.1.1.1.1.1,(zp true [31,37] [16] 1 0 (by decide)),bk107.1.1.1.1.1,bk107.1.1.1.1.1⟩,⟨Z1365,(R (zp true [22,41,59] [] 0 0 (by decide)) u124 124),Z1365,Z1365⟩,⟨(R Z2099 u120 120),(R (zp false [5,6,51] [] 0 0 (by decide)) u70 70),(R Z2099 u120 120),(R Z2099 u120 120)⟩,⟨bk107.2.2.2.1.1,(R (zp false [18,24,63] [] 0 0 (by decide)) u64 64),bk107.2.2.2.1.1,bk107.2.2.2.1.1⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.1.2 113),(R (R (R (zp true [7,19,61] [] 0 0 (by decide)) u8 8) u62 62) u126 126),(R u113 bk65.1.2.2.2.1.2 113),(R u113 bk65.1.2.2.2.1.2 113)⟩,⟨Z1519,(R (R (zp true [37,47,61] [] 0 0 (by decide)) u62 62) u126 126),Z1519,Z1519⟩,⟨bk45.2.1.1.1.1,(R (zp false [5,29,53] [] 0 0 (by decide)) u70 70),bk45.2.1.1.1.1,bk45.2.1.1.1.1⟩,⟨Z3378,(R (zp false [23,27,57] [] 0 0 (by decide)) u88 88),Z3378,Z3378⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(zb 42 2 (by decide)),(zp false [27,39,54] [] 0 0 (by decide)),bk65.2.1.2.1.1⟩,⟨(R Z1093 u93 93),(R (R (R (zp true [11,59,61] [] 0 0 (by decide)) u62 62) u124 124) u126 126),(R Z1093 u93 93),(R Z1093 u93 93)⟩,⟨Z1780,(R (zp false [23,53] [40] 1 0 (by decide)) u88 88),Z1780,Z1780⟩,⟨bk113.1.2.1.2.2.2,(R (zp false [9,23,27] [] 0 0 (by decide)) u88 88),bk113.1.2.1.2.2.2,bk113.1.2.1.2.2.2⟩⟩,⟨⟨Z331,(zp true [11,47] [32] 0 1 (by decide)),(R (zp false [39,57,63] [] 0 0 (by decide)) u64 64),Z331⟩,⟨(R Z1196 u88 88),(R (zp true [19,35,59] [] 0 0 (by decide)) u124 124),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z1990,(zp false [3,18,39] [] 0 0 (by decide)),Z1990,Z1990⟩,⟨(R u56 Z2797 56),(zp false [17,27,51] [] 0 0 (by decide)),(R u56 Z2797 56),(R u56 Z2797 56)⟩⟩,⟨⟨Z594,(zp true [37,41] [32] 0 1 (by decide)),Z594,Z594⟩,⟨Z1399,(R (R (zp true [26,37,61] [] 0 0 (by decide)) u62 62) u126 126),Z1399,Z1399⟩,⟨Z2197,(R (zp false [5,17,33] [] 0 0 (by decide)) u70 70),Z2197,Z2197⟩,⟨bk109.2.2.2.2.2.1,(R (zp false [20,23,33] [] 0 0 (by decide)) u88 88),bk109.2.2.2.2.2.1,bk109.2.2.2.2.2.1⟩⟩,⟨⟨Z957,(R (zp true [7,31,37] [] 0 0 (by decide)) u8 8),Z957,Z957⟩,⟨(R u29 Z1584 29),(R (zp true [41,59,62] [] 0 0 (by decide)) u124 124),(R u29 Z1584 29),(R u29 Z1584 29)⟩,⟨bk109.1.2.1.2.2.1,(R (zp false [5,53,54] [] 0 0 (by decide)) u70 70),bk109.1.2.1.2.2.1,bk109.1.2.1.2.2.1⟩,⟨Z3470,(R (zp false [23,33,39] [] 0 0 (by decide)) u88 88),Z3470,Z3470⟩⟩⟩,⟨⟨⟨Z173,(m.conC 3 (by decide)),(zp false [29,33,39] [] 0 0 (by decide)),Z173⟩,⟨Z1109,(zp true [14,22,62] [] 0 0 (by decide)),Z1109,Z1109⟩,⟨Z1840,(zp false [27,57] [40] 1 0 (by decide)),Z1840,Z1840⟩,⟨bk113.2.1.1.2.2.1,(zp false [9,29,53] [] 0 0 (by decide)),bk113.2.1.1.2.2.1,bk113.2.1.1.2.2.1⟩⟩,⟨⟨Z350,(zp true [19,26] [16] 1 0 (by decide)),Z350,Z350⟩,⟨(R (R Z1302 u90 90) u93 93),(R (R (zp true [21,38,61] [] 0 0 (by decide)) u62 62) u126 126),(R (R Z1302 u90 90) u93 93),(R (R Z1302 u90 90) u93 93)⟩,⟨Z2028,(zp false [3,24,29] [] 0 0 (by decide)),Z2028,Z2028⟩,⟨(R u56 Z2841 56),(zp false [17,30,57] [] 0 0 (by decide)),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R (R (R (zp true [59,61] [16] 1 0 (by decide)) u62 62) u124 124) u126 126),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1420,(zp true [31,35,62] [] 0 0 (by decide)),Z1420,Z1420⟩,⟨bk107.1.2.2.2.1.2,(R (zp false [5,20,39] [] 0 0 (by decide)) u70 70),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩,⟨Z3260,(R (zp false [20,27,63] [] 0 0 (by decide)) u64 64),Z3260,Z3260⟩⟩,⟨⟨Z989,(R (R (zp true [7,38,59] [] 0 0 (by decide)) u8 8) u124 124),Z989,Z989⟩,⟨Z1616,(R (zp false [5,24] [40] 1 0 (by decide)) u70 70),Z1616,Z1616⟩,⟨(R u45 bk43.2.2.1.1.2.2 45),(zp false [6,17,57] [] 0 0 (by decide)),(R u45 bk43.2.2.1.1.2.2 45),(R u45 bk43.2.2.1.1.2.2 45)⟩,⟨Z3524,(R (zp false [23,53,57] [] 0 0 (by decide)) u88 88),Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.1.2,(zb 31 2 (by decide)),(zp false [24,30,53] [] 0 0 (by decide)),bk65.1.1.2.2.1.2⟩,⟨Z1009,(R (R (zp true [11,22,61] [] 0 0 (by decide)) u62 62) u126 126),Z1009,Z1009⟩,⟨Z1658,(zp false [17,30] [40] 1 0 (by decide)),Z1658,Z1658⟩,⟨bk113.1.1.1.2.2.1,(zp false [6,29,53] [] 0 0 (by decide)),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩⟩,⟨⟨Z193,(zb 62 1 (by decide)),(zp false [30,39,51] [] 0 0 (by decide)),Z193⟩,⟨Z1151,(R (zp true [14,37,59] [] 0 0 (by decide)) u124 124),Z1151,Z1151⟩,⟨Z1880,(R (zp false [57,63] [40] 1 0 (by decide)) u64 64),Z1880,Z1880⟩,⟨Z2681,(zp false [17,18,54] [] 0 0 (by decide)),Z2681,Z2681⟩⟩,⟨⟨(R u78 Z486 78),(R (zp true [22,59] [16] 1 0 (by decide)) u124 124),(R u78 Z486 78),(R u78 Z486 78)⟩,⟨(R u26 Z1324 26),(zp true [22,35,47] [] 0 0 (by decide)),(R u26 Z1324 26),(R u26 Z1324 26)⟩,⟨Z2076,(R (zp false [3,33,63] [] 0 0 (by decide)) u64 64),Z2076,Z2076⟩,⟨Z2946,(zp false [18,20,24] [] 0 0 (by decide)),Z2946,Z2946⟩⟩,⟨⟨Z776,(R (zp true [7,14,37] [] 0 0 (by decide)) u8 8),Z776,Z776⟩,⟨(R (R Z1462 u90 90) u124 124),(R (R (zp true [35,38,61] [] 0 0 (by decide)) u62 62) u126 126),(R (R Z1462 u90 90) u124 124),(R (R Z1462 u90 90) u124 124)⟩,⟨bk43.2.1.1.2.2.2,(R (R (zp false [5,24,63] [] 0 0 (by decide)) u64 64) u70 70),bk43.2.1.1.2.2.2,bk43.2.1.1.2.2.2⟩,⟨Z3337,(R (zp false [23,24,33] [] 0 0 (by decide)) u88 88),Z3337,Z3337⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.2,(zb 38 1 (by decide)),(zp false [27,29,57] [] 0 0 (by decide)),bk65.1.2.2.1.2.2⟩,⟨(R Z1041 u88 88),(R (zp true [11,35,59] [] 0 0 (by decide)) u124 124),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1754,(zp false [20,53] [40] 1 0 (by decide)),Z1754,Z1754⟩,⟨bk49.1.2.1.2.2.2,(zp false [9,17,53] [] 0 0 (by decide)),bk49.1.2.1.2.2.2,bk49.1.2.1.2.2.2⟩⟩,⟨⟨(R (R Z273 u8 8) u14 14),(R (zp true [7,47] [32] 0 1 (by decide)) u8 8),(zp false [33,51,54] [] 0 0 (by decide)),(R (R Z273 u8 8) u14 14)⟩,⟨Z1168,(R (R (zp true [19,22,61] [] 0 0 (by decide)) u62 62) u126 126),Z1168,Z1168⟩,⟨Z1943,(zp false [3,9,57] [] 0 0 (by decide)),Z1943,Z1943⟩,⟨(R Z2759 u62 62),(R (zp false [17,23,53] [] 0 0 (by decide)) u88 88),(R Z2759 u62 62),(R Z2759 u62 62)⟩⟩,⟨⟨bk107.1.1.2.1.2.1,(R (zp true [31,59] [16] 1 0 (by decide)) u124 124),bk107.1.1.2.1.2.1,bk107.1.1.2.1.2.1⟩,⟨Z1383,(R (R (zp true [22,47,61] [] 0 0 (by decide)) u62 62) u126 126),Z1383,Z1383⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(R (R (zp false [5,9,23] [] 0 0 (by decide)) u70 70) u88 88),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,⟨bk107.2.2.1.2.2.1,(R (zp false [18,27,63] [] 0 0 (by decide)) u64 64),bk107.2.2.1.2.2.1,bk107.2.2.1.2.2.1⟩⟩,⟨⟨Z883,(R (R (R (zp true [7,21,61] [] 0 0 (by decide)) u8 8) u62 62) u126 126),Z883,Z883⟩,⟨(R (R (R Z1567 u90 90) u93 93) u126 126),(R (R (zp true [38,41,61] [] 0 0 (by decide)) u62 62) u126 126),(R (R (R Z1567 u90 90) u93 93) u126 126),(R (R (R Z1567 u90 90) u93 93) u126 126)⟩,⟨bk45.1.2.1.2.2.1,(R (zp false [5,30,51] [] 0 0 (by decide)) u70 70),bk45.1.2.1.2.2.1,bk45.1.2.1.2.2.1⟩,⟨Z3388,(R (zp false [23,29,39] [] 0 0 (by decide)) u88 88),Z3388,Z3388⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.1,(zb 44 4 (by decide)),(zp false [27,51,57] [] 0 0 (by decide)),bk65.2.1.1.2.2.1⟩,⟨Z1097,(zp true [14,19,31] [] 0 0 (by decide)),Z1097,Z1097⟩,⟨bk43.1.1.2.1.2.2,(zp false [24,27] [40] 1 0 (by decide)),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,⟨bk113.1.2.2.1.2.2,(R (R (zp false [9,23,63] [] 0 0 (by decide)) u64 64) u88 88),bk113.1.2.2.1.2.2,bk113.1.2.2.1.2.2⟩⟩,⟨⟨Z335,(zp true [14,21] [32] 0 1 (by decide)),(R (zp false [51,54,63] [] 0 0 (by decide)) u64 64),Z335⟩,⟨Z1203,(R (R (zp true [19,41,61] [] 0 0 (by decide)) u62 62) u126 126),Z1203,Z1203⟩,⟨(R Z1994 u70 70),(zp false [3,20,39] [] 0 0 (by decide)),(R Z1994 u70 70),(R Z1994 u70 70)⟩,⟨Z2828,(R (zp false [17,27,63] [] 0 0 (by decide)) u64 64),Z2828,Z2828⟩⟩,⟨⟨Z607,(R (R (zp true [38,61] [16] 1 0 (by decide)) u62 62) u126 126),Z607,Z607⟩,⟨Z1408,(R (R (zp true [26,41,61] [] 0 0 (by decide)) u62 62) u126 126),Z1408,Z1408⟩,⟨Z2204,(R (zp false [5,17,54] [] 0 0 (by decide)) u70 70),Z2204,Z2204⟩,⟨(R Z3234 u64 64),(R (zp false [20,23,57] [] 0 0 (by decide)) u88 88),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z967,(R (R (R (zp true [7,31,61] [] 0 0 (by decide)) u8 8) u62 62) u126 126),Z967,Z967⟩,⟨(R u29 Z1588 29),(R (R (R (zp true [59,61,62] [] 0 0 (by decide)) u62 62) u124 124) u126 126),(R u29 Z1588 29),(R u29 Z1588 29)⟩,⟨(R u109 Z2328 109),(R (R (zp false [5,57,63] [] 0 0 (by decide)) u64 64) u70 70),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3489,(R (zp false [23,33,57] [] 0 0 (by decide)) u88 88),Z3489,Z3489⟩⟩⟩,⟨⟨⟨Z177,(zb 55 3 (by decide)),(zp false [29,39,51] [] 0 0 (by decide)),Z177⟩,⟨Z1113,(R (R (zp true [14,26,61] [] 0 0 (by decide)) u62 62) u126 126),Z1113,Z1113⟩,⟨Z1850,(zp false [29,53] [40] 1 0 (by decide)),Z1850,Z1850⟩,⟨bk113.2.1.1.1.2.1,(R (zp false [9,30,63] [] 0 0 (by decide)) u64 64),bk113.2.1.1.1.2.1,bk113.2.1.1.1.2.1⟩⟩,⟨⟨(R (R (R Z400 u70 70) u80 80) u88 88),(zp true [19,37] [32] 0 1 (by decide)),(R (R (R Z400 u70 70) u80 80) u88 88),(R (R (R Z400 u70 70) u80 80) u88 88)⟩,⟨(R u26 Z1308 26),(R (zp true [21,59,62] [] 0 0 (by decide)) u124 124),(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨Z2043,(R (zp false [3,24,63] [] 0 0 (by decide)) u64 64),Z2043,Z2043⟩,⟨(R u56 Z2847 56),(zp false [17,33,54] [] 0 0 (by decide)),(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨(R u78 Z716 78),(R (R (zp true [61,62] [32] 0 1 (by decide)) u62 62) u126 126),(R u78 Z716 78),(R u78 Z716 78)⟩,⟨(R u26 Z1424 26),(zp true [31,38,47] [] 0 0 (by decide)),(R u26 Z1424 26),(R u26 Z1424 26)⟩,⟨bk107.1.2.2.1.2.2,(R (R (zp false [5,23,24] [] 0 0 (by decide)) u70 70) u88 88),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩,⟨Z3300,(zp false [20,30,53] [] 0 0 (by decide)),Z3300,Z3300⟩⟩,⟨⟨Z993,(R (R (zp true [7,47,59] [] 0 0 (by decide)) u8 8) u124 124),Z993,Z993⟩,⟨(R Z1620 u93 93),(R (R (zp false [5,63] [40] 1 0 (by decide)) u64 64) u70 70),(R Z1620 u93 93),(R Z1620 u93 93)⟩,⟨(R u109 bk107.2.2.1.1.2.2 109),(R (zp false [6,18,63] [] 0 0 (by decide)) u64 64),(R u109 bk107.2.2.1.1.2.2 109),(R u109 bk107.2.2.1.1.2.2 109)⟩,⟨Z3547,(R (R (zp false [23,57,63] [] 0 0 (by decide)) u64 64) u88 88),Z3547,Z3547⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part1) (a:=tab1) (depth:=6) (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) check1) part2 check2)
