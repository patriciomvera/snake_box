import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1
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
private def s31749 : Store4 := (node (node (node (node (node (node (lf 3589) (lf 211867) (lf 34409577532) (lf 3589)) (node (lf 31319216777) (lf 30115975264) (lf 31319216777) (lf 31319216777)) (node (lf 8177644761352328) (lf 7894514719031326) (lf 8177644761352328) (lf 8177644761352328)) (node (lf 8671741968485542) (lf 15349992946744) (lf 8671741968485542) (lf 8671741968485542))) (node (node (lf 27015844487) (lf 201017) (lf 27015844487) (lf 27015844487)) (node (lf 50684585) (lf 16521179750484) (lf 50684585) (lf 50684585)) (node (lf 30253883081) (lf 17350638237816) (lf 30253883081) (lf 30253883081)) (node (lf 8460567284127916) (lf 8385993467518984) (lf 8460567284127916) (lf 8460567284127916))) (node (node (lf 14455020267667) (lf 207213) (lf 14455020267667) (lf 14455020267667)) (node (lf 16257413687) (lf 17066895667254) (lf 16257413687) (lf 16257413687)) (node (lf 23374409) (lf 7472856570040384) (lf 23374409) (lf 23374409)) (node (lf 64349875) (lf 34422184972) (lf 64349875) (lf 64349875))) (node (node (lf 81561) (lf 26894737480) (lf 81561) (lf 81561)) (node (lf 101059) (lf 7190139271932952) (lf 101059) (lf 101059)) (node (lf 47270115408) (lf 67216908) (lf 47270115408) (lf 47270115408)) (node (lf 8777846451450040) (lf 17624978221092) (lf 8777846451450040) (lf 8777846451450040)))) (node (node (node (lf 99975) (lf 198933) (lf 34423760956) (lf 99975)) (node (lf 45438603) (lf 30109909059) (lf 45438603) (lf 45438603)) (node (lf 14654151237) (lf 8459663699918878) (lf 14654151237) (lf 14654151237)) (node (lf 33483510473) (lf 31197024316) (lf 33483510473) (lf 33483510473))) (node (node (lf 3938827) (lf 202053) (lf 3938827) (lf 3938827)) (node (lf 21043474884130) (lf 13764334227480) (lf 21043474884130) (lf 21043474884130)) (node (lf 7895689420968080) (lf 17068245184576) (lf 7895689420968080) (lf 7895689420968080)) (node (lf 63299303) (lf 17620139024392) (lf 63299303) (lf 63299303))) (node (node (lf 76421) (lf 203659) (lf 76421) (lf 76421)) (node (lf 65368729) (lf 14183630412876) (lf 65368729) (lf 65368729)) (node (lf 56988313) (lf 8881880731533376) (lf 56988313) (lf 56988313)) (node (lf 33484564181) (lf 8174888038719502) (lf 33484564181) (lf 33484564181))) (node (node (lf 26147) (lf 33328799864) (lf 26147) (lf 26147)) (node (lf 28641168005) (lf 8458013627158552) (lf 28641168005) (lf 28641168005)) (node (lf 118501) (lf 14523474927652) (lf 118501) (lf 118501)) (node (lf 13378667733375068) (lf 17624979793962) (lf 13378667733375068) (lf 13378667733375068)))) (node (node (node (lf 43324037) (lf 198949) (lf 8319482677219408) (lf 43324037)) (node (lf 62743211) (lf 17068650459190) (lf 62743211) (lf 62743211)) (node (lf 106063) (lf 14043244959798) (lf 106063) (lf 106063)) (node (lf 62248651) (lf 34421718636) (lf 62248651) (lf 62248651))) (node (node (lf 18558289187846) (lf 214357) (lf 18558289187846) (lf 18558289187846)) (node (lf 64320165) (lf 15414406987806) (lf 64320165) (lf 64320165)) (node (lf 6128983214411523092) (lf 16522784333920) (lf 6128983214411523092) (lf 6128983214411523092)) (node (lf 12955629021876304) (lf 14315683858444) (lf 12955629021876304) (lf 12955629021876304))) (node (node (lf 48049811) (lf 213375) (lf 48049811) (lf 48049811)) (node (lf 97855) (lf 17072532811872) (lf 97855) (lf 97855)) (node (lf 113355) (lf 8742245438120020) (lf 113355) (lf 113355)) (node (lf 126583) (lf 8390117441460238) (lf 126583) (lf 126583))) (node (node (lf 60119717) (lf 15413589083672) (lf 60119717) (lf 60119717)) (node (lf 60661447) (lf 8740313239693336) (lf 60661447) (lf 60661447)) (node (lf 30724709) (lf 14527771484202) (lf 30724709) (lf 30724709)) (node (lf 51303210046) (lf 8317829114798128) (lf 51303210046) (lf 51303210046)))) (node (node (node (lf 52236935) (lf 207147) (lf 52236935) (lf 52236935)) (node (lf 62750351) (lf 14595423774792) (lf 62750351) (lf 62750351)) (node (lf 8389164117101710) (lf 15420050423880) (lf 8389164117101710) (lf 8389164117101710)) (node (lf 34020383467) (lf 7328125834763272) (lf 34020383467) (lf 34020383467))) (node (node (lf 7258857692533894) (lf 218465) (lf 7258857692533894) (lf 7258857692533894)) (node (lf 8470160935) (lf 25814966336) (lf 8470160935) (lf 8470160935)) (node (lf 114393) (lf 7473130105772086) (lf 114393) (lf 114393)) (node (lf 34557254321) (lf 16379960389644) (lf 34557254321) (lf 34557254321))) (node (node (lf 40184457) (lf 51204240) (lf 40184457) (lf 40184457)) (node (lf 8740696625) (lf 23129567256) (lf 8740696625) (lf 8740696625)) (node (lf 59095757) (lf 29967784972) (lf 59095757) (lf 59095757)) (node (lf 13237654830231608) (lf 8174890991509540) (lf 13237654830231608) (lf 13237654830231608))) (node (node (lf 8104935117636742) (lf 15419376713758) (lf 8104935117636742) (lf 8104935117636742)) (node (lf 5912387943877872648) (lf 13217266434078) (lf 5912387943877872648) (lf 5912387943877872648)) (node (lf 64342725) (lf 14527773057072) (lf 64342725) (lf 64342725)) (node (lf 17694254547136) (lf 17617735679032) (lf 17694254547136) (lf 17694254547136))))) (node (node (node (node (lf 9735) (lf 206089) (lf 34411153468) (lf 9735)) (node (lf 8174891678910600) (lf 24472749622) (lf 8174891678910600) (lf 8174891678910600)) (node (lf 20748875) (lf 7191377027829790) (lf 20748875) (lf 20748875)) (node (lf 12674084653025352) (lf 15972897443896) (lf 12674084653025352) (lf 12674084653025352))) (node (node (lf 22722974341) (lf 203069) (lf 22722974341) (lf 22722974341)) (node (lf 63275697) (lf 16522790363232) (lf 63275697) (lf 63275697)) (node (lf 30253883025) (lf 14180684962870) (lf 30253883025) (lf 30253883025)) (node (lf 122479) (lf 17616917786632) (lf 122479) (lf 122479))) (node (node (lf 18969802318852) (lf 205711) (lf 18969802318852) (lf 18969802318852)) (node (lf 50688695) (lf 14182019800128) (lf 50688695) (lf 50688695)) (node (lf 31769177) (lf 7473131447949376) (lf 31769177) (lf 31769177)) (node (lf 16808995443) (lf 5851894829828110) (lf 16808995443) (lf 16808995443))) (node (node (lf 50675353) (lf 27686640707) (lf 50675353) (lf 50675353)) (node (lf 11428729413) (lf 8456776676568088) (lf 11428729413) (lf 11428729413)) (node (lf 67486417) (lf 15348102881294) (lf 67486417) (lf 67486417)) (node (lf 64123) (lf 17620146888742) (lf 64123) (lf 64123)))) (node (node (node (lf 68101) (lf 206101) (lf 17623374417982) (lf 68101)) (node (lf 23801976485) (lf 13218583964707) (lf 23801976485) (lf 23801976485)) (node (lf 5984022775292528652) (lf 24472801334) (lf 5984022775292528652) (lf 5984022775292528652)) (node (lf 8742248285587656) (lf 31999188028) (lf 8742248285587656) (lf 8742248285587656))) (node (node (lf 11279883) (lf 213321) (lf 11279883) (lf 11279883)) (node (lf 48064147) (lf 15413601681432) (lf 48064147) (lf 48064147)) (node (lf 43603) (lf 15420051472456) (lf 43603) (lf 43603)) (node (lf 16524813913294) (lf 17623897135112) (lf 16524813913294) (lf 16524813913294))) (node (node (lf 77335) (lf 215971) (lf 77335) (lf 77335)) (node (lf 8738943295639704) (lf 17069848457292) (lf 8738943295639704) (lf 8738943295639704)) (node (lf 47691) (lf 7262026287585352) (lf 47691) (lf 47691)) (node (lf 64349909) (lf 6908800389902350) (lf 64349909) (lf 64349909))) (node (node (lf 91811) (lf 33860679747) (lf 91811) (lf 91811)) (node (lf 7473132551373956) (lf 7473126079240216) (lf 7473132551373956) (lf 7473132551373956)) (node (lf 117411) (lf 16385209064484) (lf 117411) (lf 117411)) (node (lf 34560404205) (lf 17616928272432) (lf 34560404205) (lf 34560404205)))) (node (node (node (lf 51726981) (lf 207141) (lf 8390126299830352) (lf 51726981)) (node (lf 50160271) (lf 14044996081728) (lf 50160271) (lf 50160271)) (node (lf 14918915599) (lf 16517146140726) (lf 14918915599) (lf 14918915599)) (node (lf 62772907) (lf 9776422983688) (lf 62772907) (lf 62772907))) (node (node (lf 27821153931) (lf 210263) (lf 27821153931) (lf 27821153931)) (node (lf 32797451428) (lf 45174928) (lf 32797451428) (lf 32797451428)) (node (lf 7755433910044820) (lf 7050093003833398) (lf 7755433910044820) (lf 7755433910044820)) (node (lf 32409246417) (lf 13078996995084) (lf 32409246417) (lf 32409246417))) (node (node (lf 6414433838244998) (lf 221567) (lf 6414433838244998) (lf 6414433838244998)) (node (lf 16543263) (lf 17350631946360) (lf 16543263) (lf 16543263)) (node (lf 108235) (lf 8883534293954656) (lf 108235) (lf 108235)) (node (lf 61031) (lf 17615847186452) (lf 61031) (lf 61031))) (node (node (lf 20217230544418) (lf 17068642594840) (lf 20217230544418) (lf 20217230544418)) (node (lf 14112034373) (lf 8881875362824216) (lf 14112034373) (lf 14112034373)) (node (lf 28625477) (lf 16385210637354) (lf 28625477) (lf 28625477)) (node (lf 34560406241) (lf 8319478382252080) (lf 34560406241) (lf 34560406241)))) (node (node (node (lf 52252295) (lf 203057) (lf 52252295) (lf 52252295)) (node (lf 16380783056014) (lf 14183643782220) (lf 16380783056014) (lf 16380783056014)) (node (lf 15187877453) (lf 15420587294796) (lf 15187877453) (lf 15187877453)) (node (lf 34020383461) (lf 7328538151626760) (lf 34020383461) (lf 34020383461))) (node (node (lf 46473871) (lf 200035) (lf 46473871) (lf 46473871)) (node (lf 5588619561848556566) (lf 28499320916) (lf 5588619561848556566) (lf 5588619561848556566)) (node (lf 108231) (lf 7473267544726582) (lf 108231) (lf 108231)) (node (lf 32407659185) (lf 31703726092) (lf 32407659185) (lf 32407659185))) (node (node (lf 8140307) (lf 51206288) (lf 8140307) (lf 8140307)) (node (lf 50691769) (lf 14041361717272) (lf 50691769) (lf 50691769)) (node (lf 66435797) (lf 29975139340) (lf 66435797) (lf 66435797)) (node (lf 34559356601) (lf 14315683870756) (lf 34559356601) (lf 34559356601))) (node (node (lf 31317118629) (lf 17343522076702) (lf 31317118629) (lf 31317118629)) (node (lf 28104298121) (lf 17065557159966) (lf 28104298121) (lf 28104298121)) (node (lf 27577927) (lf 16385212210224) (lf 27577927) (lf 27577927)) (node (lf 199939) (lf 17618540988472) (lf 199939) (lf 199939))))) (node (node (node (node (lf 34315) (lf 203021) (lf 34414305340) (lf 34315)) (node (lf 40008172554) (lf 25814926912) (lf 40008172554) (lf 40008172554)) (node (lf 61710027) (lf 7473126884546590) (lf 61710027) (lf 61710027)) (node (lf 33483510503) (lf 16795920558136) (lf 33483510503) (lf 33483510503))) (node (node (lf 27022144137) (lf 209815) (lf 27022144137) (lf 27022144137)) (node (lf 32392960681) (lf 17074693664880) (lf 32392960681) (lf 32392960681)) (node (lf 28105347729) (lf 17066903007286) (lf 28105347729) (lf 28105347729)) (node (lf 15195754063) (lf 7331424369671176) (lf 15195754063) (lf 15195754063))) (node (node (lf 40184467) (lf 218023) (lf 40184467) (lf 40184467)) (node (lf 33470902967) (lf 17068237844544) (lf 33470902967) (lf 33470902967)) (node (lf 31765017) (lf 7895481355115584) (lf 31765017) (lf 31765017)) (node (lf 16808995413) (lf 8385169639098382) (lf 16808995413) (lf 16808995413))) (node (node (lf 115353) (lf 28505350228) (lf 115353) (lf 115353)) (node (lf 11428727301) (lf 7472301445513240) (lf 11428727301) (lf 11428727301)) (node (lf 58981) (lf 28357195790) (lf 58981) (lf 58981)) (node (lf 63083) (lf 8174891796815914) (lf 63083) (lf 63083)))) (node (node (node (lf 18092549) (lf 214297) (lf 8388200543854660) (lf 18092549)) (node (lf 23667758244) (lf 13770115551286) (lf 23667758244) (lf 23667758244)) (node (lf 31864494789) (lf 27694026830) (lf 31864494789) (lf 31864494789)) (node (lf 8742248285573288) (lf 67216956) (lf 8742248285573288) (lf 8742248285573288))) (node (node (lf 18427023725572) (lf 211277) (lf 18427023725572) (lf 18427023725572)) (node (lf 63794867) (lf 22590070814) (lf 63794867) (lf 63794867)) (node (lf 109267) (lf 15420588343372) (lf 109267) (lf 109267)) (node (lf 15195757105) (lf 12113699413004) (lf 15195757105) (lf 15195757105))) (node (node (lf 8138259) (lf 201607) (lf 8138259) (lf 8138259)) (node (lf 49898666) (lf 16520361074766) (lf 49898666) (lf 49898666)) (node (lf 63059) (lf 8458432923343948) (lf 63059) (lf 63059)) (node (lf 33484557013) (lf 7331837491841038) (lf 33484557013) (lf 33484557013))) (node (node (lf 20079518696452) (lf 13424765463576) (lf 20079518696452) (lf 20079518696452)) (node (lf 101959) (lf 8880500973279256) (lf 101959) (lf 101959)) (node (lf 124651) (lf 15348109172774) (lf 124651) (lf 124651)) (node (lf 17626208790748) (lf 16378886649904) (lf 17626208790748) (lf 17626208790748)))) (node (node (node (lf 10228231) (lf 202023) (lf 8390129521055848) (lf 10228231)) (node (lf 44912271) (lf 15418975371328) (lf 44912271) (lf 44912271)) (node (lf 11759150178276366) (lf 14044587137088) (lf 11759150178276366) (lf 11759150178276366)) (node (lf 16805844557) (lf 14311925749768) (lf 16805844557) (lf 16805844557))) (node (node (lf 54338191) (lf 221527) (lf 54338191) (lf 54338191)) (node (lf 93751) (lf 27424530508) (lf 93751) (lf 93751)) (node (lf 45639) (lf 7894517940256822) (lf 45639) (lf 45639)) (node (lf 32409244337) (lf 14317294477324) (lf 32409244337) (lf 32409244337))) (node (node (lf 7656974857) (lf 51204131) (lf 7656974857) (lf 7656974857)) (node (lf 50691767) (lf 6766277536267288) (lf 50691767) (lf 50691767)) (node (lf 113245) (lf 14522662278152) (lf 113245) (lf 113245)) (node (lf 65400503) (lf 34398566420) (lf 65400503) (lf 65400503))) (node (node (lf 48059047) (lf 26217626654) (lf 48059047) (lf 48059047)) (node (lf 14114132549) (lf 23129570334) (lf 14114132549) (lf 14114132549)) (node (lf 26511909) (lf 15348380230704) (lf 26511909) (lf 26511909)) (node (lf 34560393921) (lf 17623907620912) (lf 34560393921) (lf 34560393921)))) (node (node (node (lf 9804452357) (lf 199987) (lf 9804452357) (lf 9804452357)) (node (lf 79724593) (lf 17069861826636) (lf 79724593) (lf 79724593)) (node (lf 13040392777) (lf 16520367366222) (lf 13040392777) (lf 13040392777)) (node (lf 34020383405) (lf 7329637663262728) (lf 34020383405) (lf 34020383405))) (node (node (lf 54862473) (lf 199017) (lf 54862473) (lf 54862473)) (node (lf 6697699689188502) (lf 33868030076) (lf 6697699689188502) (lf 6697699689188502)) (node (lf 126687) (lf 8458842287417398) (lf 126687) (lf 126687)) (node (lf 9023792654426288) (lf 16381571008524) (lf 9023792654426288) (lf 9023792654426288))) (node (node (lf 81439) (lf 26220240950) (lf 81439) (lf 81439)) (node (lf 50688689) (lf 12530070088728) (lf 50688689) (lf 50688689)) (node (lf 129757) (lf 29978816524) (lf 129757) (lf 129757)) (node (lf 33484559033) (lf 8387371615160356) (lf 33484559033) (lf 33484559033))) (node (node (lf 24876765861) (lf 24471750198) (lf 24876765861) (lf 24876765861)) (node (lf 31329718981) (lf 7471615056047134) (lf 31329718981) (lf 31329718981)) (node (lf 27037223) (lf 34418286640) (lf 27037223) (lf 27037223)) (node (lf 204035) (lf 8599305167347768) (lf 204035) (lf 204035))))) (node (node (node (node (lf 75397) (lf 197903) (lf 16386939738172) (lf 75397)) (node (lf 20492642436106) (lf 27700058190) (lf 20492642436106) (lf 20492642436106)) (node (lf 14649955909) (lf 7895476791712798) (lf 14649955909) (lf 14649955909)) (node (lf 33483510501) (lf 29980392508) (lf 33483510501) (lf 33483510501))) (node (node (lf 7048439726935172) (lf 220481) (lf 7048439726935172) (lf 7048439726935172)) (node (lf 32392958609) (lf 22588497944) (lf 32392958609) (lf 32392958609)) (node (lf 32405562057) (lf 14182027140160) (lf 32405562057) (lf 32405562057)) (node (lf 12885191691914318) (lf 8177086256685064) (lf 12885191691914318) (lf 12885191691914318))) (node (node (lf 78485) (lf 200053) (lf 78485) (lf 78485)) (node (lf 50688681) (lf 15420044132424) (lf 50688681) (lf 50688681)) (node (lf 56994457) (lf 8740318608402496) (lf 56994457) (lf 56994457)) (node (lf 13096848487663700) (lf 6204150870201358) (lf 13096848487663700) (lf 13096848487663700))) (node (node (lf 15418974089360) (lf 32250060835) (lf 15418974089360) (lf 15418974089360)) (node (lf 28642218693) (lf 8879676339552280) (lf 28642218693) (lf 28642218693)) (node (lf 52803) (lf 14522665423892) (lf 52803) (lf 52803)) (node (lf 128755) (lf 34404333610) (lf 128755) (lf 128755)))) (node (node (node (lf 9710085) (lf 215327) (lf 17623375990852) (lf 9710085)) (node (lf 31721609892) (lf 15419383005238) (lf 31721609892) (lf 31721609892)) (node (lf 16245767640260) (lf 33331171448) (lf 16245767640260) (lf 16245767640260)) (node (lf 28628523) (lf 34415151172) (lf 28628523) (lf 28628523))) (node (node (lf 35990280708) (lf 216399) (lf 35990280708) (lf 35990280708)) (node (lf 47008405) (lf 13765139533854) (lf 47008405) (lf 47008405)) (node (lf 109141) (lf 15420856778830) (lf 109141) (lf 109141)) (node (lf 15195230801) (lf 13488899500044) (lf 15195230801) (lf 15195230801))) (node (node (lf 41759383) (lf 215421) (lf 41759383) (lf 41759383)) (node (lf 82870333) (lf 16521166381140) (lf 82870333) (lf 82870333)) (node (lf 63003) (lf 8741145121177678) (lf 63003) (lf 63003)) (node (lf 66448101) (lf 8599299530203150) (lf 66448101) (lf 66448101))) (node (node (lf 30781297317) (lf 14590446446616) (lf 30781297317) (lf 30781297317)) (node (lf 20745735) (lf 8739900922829848) (lf 20745735) (lf 20745735)) (node (lf 100003) (lf 14523476500522) (lf 100003) (lf 100003)) (node (lf 32300607) (lf 8317004481071152) (lf 32300607) (lf 32300607)))) (node (node (node (lf 18632199) (lf 197931) (lf 17624191786092) (lf 18632199)) (node (lf 62740111) (lf 17343120734272) (lf 62740111) (lf 62740111)) (node (lf 8389164252632262) (lf 17068244136000) (lf 8389164252632262) (lf 8389164252632262)) (node (lf 12815647716463716) (lf 5780013451320328) (lf 12815647716463716) (lf 12815647716463716))) (node (node (lf 41754247) (lf 211297) (lf 41754247) (lf 41754247)) (node (lf 8470687255) (lf 32256368752) (lf 8470687255) (lf 8470687255)) (node (lf 36375) (lf 7472855227863094) (lf 36375) (lf 36375)) (node (lf 34557254377) (lf 34405900300) (lf 34557254377) (lf 34557254377))) (node (node (lf 9857679021583368) (lf 21244184094) (lf 9857679021583368) (lf 9857679021583368)) (node (lf 50163359) (lf 7892177451498520) (lf 50163359) (lf 50163359)) (node (lf 24422989) (lf 29966235656) (lf 24422989) (lf 24422989)) (node (lf 127609) (lf 6907566392101924) (lf 127609) (lf 127609))) (node (node (lf 31052354215) (lf 13770109259806) (lf 31052354215) (lf 31052354215)) (node (lf 14114132489) (lf 14591119108126) (lf 14114132489) (lf 14114132489)) (node (lf 61196965) (lf 29976721456) (lf 61196965) (lf 61196965)) (node (lf 17694793523424) (lf 34406430770) (lf 17694793523424) (lf 17694793523424)))) (node (node (node (lf 9293625257364484) (lf 210231) (lf 9293625257364484) (lf 9293625257364484)) (node (lf 46488233) (lf 16520374444110) (lf 46488233) (lf 46488233)) (node (lf 28105874121) (lf 17345806399572) (lf 28105874121) (lf 28105874121)) (node (lf 31869737645) (lf 7330049980126216) (lf 31869737645) (lf 31869737645))) (node (node (lf 75283) (lf 209257) (lf 75283) (lf 75283)) (node (lf 8668436978551958) (lf 14180677622838) (lf 8668436978551958) (lf 8668436978551958)) (node (lf 126615) (lf 8741141899952182) (lf 126615) (lf 126615)) (node (lf 31255155) (lf 34414305292) (lf 31255155) (lf 31255155))) (node (node (lf 19662099985422) (lf 26222862400) (lf 19662099985422) (lf 19662099985422)) (node (lf 99907) (lf 15416288133144) (lf 99907) (lf 99907)) (node (lf 115297) (lf 31197024268) (lf 115297) (lf 115297)) (node (lf 33481405113) (lf 8599302482993188) (lf 33481405113) (lf 33481405113))) (node (node (lf 31321313957) (lf 26894749768) (lf 31321313957) (lf 31321313957)) (node (lf 31329718921) (lf 7050089782607902) (lf 31329718921) (lf 31329718921)) (node (lf 61197991) (lf 16383602121778) (lf 61197991) (lf 61197991)) (node (lf 208131) (lf 17623909718072) (lf 208131) (lf 208131)))))) (node (node (node (node (node (lf 5637) (lf 198921) (lf 14319978842172) (lf 5637)) (node (lf 31321313929) (lf 32263458928) (lf 31321313929) (lf 31321313929)) (node (lf 8177645701663880) (lf 8457464676646942) (lf 8177645701663880) (lf 8177645701663880)) (node (lf 119401) (lf 14526164535352) (lf 119401) (lf 119401))) (node (node (lf 22722974343) (lf 205113) (lf 22722974343) (lf 22722974343)) (node (lf 46486161) (lf 17345813477460) (lf 46486161) (lf 46486161)) (node (lf 32401366729) (lf 13218612281398) (lf 32401366729) (lf 32401366729)) (node (lf 8882986311850156) (lf 17615844040712) (lf 8882986311850156) (lf 8882986311850156))) (node (node (lf 76309) (lf 209261) (lf 76309) (lf 76309)) (node (lf 16255315481) (lf 17341773576246) (lf 16255315481) (lf 16255315481)) (node (lf 31765077) (lf 8458018995867712) (lf 31765077) (lf 31765077)) (node (lf 65922739) (lf 34423760908) (lf 65922739) (lf 65922739))) (node (node (lf 81553) (lf 27418204227) (lf 81553) (lf 81553)) (node (lf 102083) (lf 7260508016634904) (lf 102083) (lf 102083)) (node (lf 47270113360) (lf 67223052) (lf 47270113360) (lf 47270113360)) (node (lf 9024343482937528) (lf 7330466323521574) (lf 9024343482937528) (lf 9024343482937528)))) (node (node (node (lf 99979) (lf 199957) (lf 17618542561342) (lf 99979)) (node (lf 61692587) (lf 30115977312) (lf 61692587) (lf 61692587)) (node (lf 12502469133) (lf 8741138678726686) (lf 12502469133) (lf 12502469133)) (node (lf 33483510441) (lf 31703737916) (lf 33483510441) (lf 33483510441))) (node (node (lf 7084555) (lf 204101) (lf 7084555) (lf 7084555)) (node (lf 10774259140674578) (lf 14039212136472) (lf 10774259140674578) (lf 10774259140674578)) (node (lf 8459670569719952) (lf 17343123093568) (lf 8459670569719952) (lf 8459670569719952)) (node (lf 63299279) (lf 8319473013542920) (lf 63299279) (lf 63299279))) (node (node (lf 55913093) (lf 211321) (lf 55913093) (lf 55913093)) (node (lf 33470902953) (lf 14595947276364) (lf 33470902953) (lf 33470902953)) (node (lf 65385113) (lf 8742242753765440) (lf 65385113) (lf 65385113)) (node (lf 65399539) (lf 8597100506931214) (lf 65399539) (lf 65399539))) (node (node (lf 84643) (lf 33323806787) (lf 84643) (lf 84643)) (node (lf 30791801541) (lf 8739488605966360) (lf 30791801541) (lf 30791801541)) (node (lf 120549) (lf 15348108648484) (lf 120549) (lf 120549)) (node (lf 13378667733366844) (lf 7331017421516848) (lf 13378667733366844) (lf 13378667733366844)))) (node (node (node (lf 51712645) (lf 199973) (lf 8389851421921360) (lf 51712645)) (node (lf 50160295) (lf 17343528368182) (lf 50160295) (lf 50160295)) (node (lf 10892381711) (lf 14180683914294) (lf 10892381711) (lf 10892381711)) (node (lf 62248619) (lf 34422242926) (lf 62248619) (lf 62248619))) (node (node (lf 18564731638790) (lf 217429) (lf 18564731638790) (lf 18564731638790)) (node (lf 64320149) (lf 16513918623774) (lf 64320149) (lf 64320149)) (node (lf 6128982939130169364) (lf 17072540151904) (lf 6128982939130169364) (lf 6128982939130169364)) (node (lf 12955628752379952) (lf 15964957591564) (lf 12955628752379952) (lf 12955628752379952))) (node (node (lf 41758343) (lf 215423) (lf 41758343) (lf 41758343)) (node (lf 8740695583) (lf 17347410720864) (lf 8740695583) (lf 8740695583)) (node (lf 128733) (lf 8883532683341908) (lf 128733) (lf 128733)) (node (lf 62071) (lf 17623898707982) (lf 62071) (lf 62071))) (node (node (lf 8033879178167428) (lf 15419375140888) (lf 8033879178167428) (lf 8033879178167428)) (node (lf 54365831) (lf 8881050729097240) (lf 54365831) (lf 54365831)) (node (lf 27576901) (lf 15971283161130) (lf 27576901) (lf 27576901)) (node (lf 51302161470) (lf 8388197859500080) (lf 51302161470) (lf 51302161470)))) (node (node (node (lf 39657095) (lf 208171) (lf 39657095) (lf 39657095)) (node (lf 13080367549582) (lf 15420057501768) (lf 13080367549582) (lf 13080367549582)) (node (lf 107089) (lf 16519562059848) (lf 107089) (lf 107089)) (node (lf 32408721069) (lf 8383657005292552) (lf 32408721069) (lf 32408721069))) (node (node (lf 38084233) (lf 220075) (lf 38084233) (lf 38084233)) (node (lf 5588619561984091158) (lf 26888708168) (lf 5588619561984091158) (lf 5588619561984091158)) (node (lf 111303) (lf 7895342573983798) (lf 111303) (lf 111303)) (node (lf 32408707761) (lf 34408001548) (lf 32408707761) (lf 32408707761))) (node (node (lf 48575113) (lf 45162531) (lf 48575113) (lf 48575113)) (node (lf 8740172337) (lf 12529533217816) (lf 8740172337) (lf 8740172337)) (node (lf 66437853) (lf 29969360908) (lf 66437853) (lf 66437853)) (node (lf 13237654827085880) (lf 8385997225615396) (lf 13237654827085880) (lf 13237654827085880))) (node (node (lf 23800925861) (lf 16518888349726) (lf 23800925861) (lf 23800925861)) (node (lf 5912387943877871624) (lf 13767022252062) (lf 5912387943877871624) (lf 5912387943877871624)) (node (lf 64342693) (lf 15352406777904) (lf 64342693) (lf 64342693)) (node (lf 9059734283993280) (lf 7331843128985656) (lf 9059734283993280) (lf 9059734283993280))))) (node (node (node (node (lf 17927) (lf 208137) (lf 15970863194172) (lf 17927)) (node (lf 8175442375036040) (lf 26220255286) (lf 8175442375036040) (lf 8175442375036040)) (node (lf 54368971) (lf 7472852006637598) (lf 54368971) (lf 54368971)) (node (lf 12674634408839240) (lf 16246164740152) (lf 12674634408839240) (lf 12674634408839240))) (node (node (lf 27017941637) (lf 205117) (lf 27017941637) (lf 27017941637)) (node (lf 63267473) (lf 17072546181216) (lf 63267473) (lf 63267473)) (node (lf 32401366673) (lf 14593001826358) (lf 32401366673) (lf 32401366673)) (node (lf 29679211) (lf 14311925774344) (lf 29679211) (lf 29679211))) (node (node (lf 18977855382532) (lf 209263) (lf 18977855382532) (lf 18977855382532)) (node (lf 48590505) (lf 14594336663616) (lf 48590505) (lf 48590505)) (node (lf 25473561) (lf 7895343916161088) (lf 25473561) (lf 25473561)) (node (lf 16271074901) (lf 6203738553337870) (lf 16271074901) (lf 16271074901))) (node (node (lf 50675345) (lf 27700043854) (lf 50675345) (lf 50675345)) (node (lf 13576213061) (lf 8738251655375896) (lf 13576213061) (lf 13576213061)) (node (lf 9022690991124688) (lf 14523737596942) (lf 9022690991124688) (lf 9022690991124688)) (node (lf 32831091) (lf 17623904999462) (lf 32831091) (lf 32831091)))) (node (node (node (lf 3412485) (lf 208149) (lf 17623911290942) (lf 3412485)) (node (lf 31856089771) (lf 13218609922102) (lf 31856089771) (lf 31856089771)) (node (lf 5984586550283113484) (lf 25814978624) (lf 5984586550283113484) (lf 5984586550283113484)) (node (lf 8742248285587624) (lf 32002333756) (lf 8742248285587624) (lf 8742248285587624))) (node (node (lf 53302923) (lf 214345) (lf 53302923) (lf 53302923)) (node (lf 63794867) (lf 16513113317400) (lf 63794867) (lf 63794867)) (node (lf 42563) (lf 16519563108424) (lf 42563) (lf 42563)) (node (lf 123505) (lf 17624970881032) (lf 123505) (lf 123505))) (node (node (lf 8139287) (lf 219513) (lf 8139287) (lf 8139287)) (node (lf 50161323) (lf 17344726366284) (lf 50161323) (lf 50161323)) (node (lf 63069) (lf 8458294947518536) (lf 63069) (lf 63069)) (node (lf 34022484709) (lf 17616919359502) (lf 34022484709) (lf 34022484709))) (node (node (lf 84517) (lf 33874059388) (lf 84517) (lf 84517)) (node (lf 8036082504795268) (lf 7895338547451928) (lf 8036082504795268) (lf 8036082504795268)) (node (lf 120551) (lf 34418280484) (lf 120551) (lf 120551)) (node (lf 34560400093) (lf 14317294483504) (lf 34560400093) (lf 34560400093)))) (node (node (node (lf 13491068014725) (lf 208165) (lf 17623916009552) (lf 13491068014725)) (node (lf 62750385) (lf 14182435036224) (lf 62750385) (lf 62750385)) (node (lf 14918913551) (lf 17066901958710) (lf 14918913551) (lf 14918913551)) (node (lf 61707947) (lf 11288257239048) (lf 61707947) (lf 61707947))) (node (node (lf 38084231) (lf 213335) (lf 38084231) (lf 38084231)) (node (lf 32797451412) (lf 24471740470) (lf 32797451412) (lf 32797451412)) (node (lf 8600134121530516) (lf 7190830493237302) (lf 8600134121530516) (lf 8600134121530516)) (node (lf 32409246385) (lf 12117457523724) (lf 32409246385) (lf 32409246385))) (node (node (lf 78361) (lf 51191843) (lf 78361) (lf 78361)) (node (lf 50691767) (lf 11566118353944) (lf 50691767) (lf 50691767)) (node (lf 128723) (lf 8883536441438320) (lf 128723) (lf 128723)) (node (lf 60983) (lf 17616920932372) (lf 60983) (lf 60983))) (node (node (lf 20217226609670) (lf 17339225536536) (lf 20217226609670) (lf 20217226609670)) (node (lf 9816541705) (lf 8742237385056280) (lf 9816541705) (lf 9816541705)) (node (lf 28625445) (lf 16795916888106) (lf 28625445) (lf 28625445)) (node (lf 34560406209) (lf 8389847126954032) (lf 34560406209) (lf 34560406209)))) (node (node (node (lf 6977933276680327) (lf 207153) (lf 6977933276680327) (lf 6977933276680327)) (node (lf 16380783053966) (lf 14595960645708) (lf 16380783053966) (lf 16380783053966)) (node (lf 13040393801) (lf 17344732657740) (lf 13040393801) (lf 13040393801)) (node (lf 32408718029) (lf 5851894024521736) (lf 32408718029) (lf 32408718029))) (node (node (lf 54862479) (lf 202083) (lf 54862479) (lf 54862479)) (node (lf 24878343847) (lf 30109933664) (lf 24878343847) (lf 24878343847)) (node (lf 126675) (lf 8458429970553910) (lf 126675) (lf 126675)) (node (lf 34557239985) (lf 31972685836) (lf 34557239985) (lf 34557239985))) (node (node (lf 8140299) (lf 24465402915) (lf 8140299) (lf 8140299)) (node (lf 50691761) (lf 15415751262232) (lf 50691761) (lf 50691761)) (node (lf 113365) (lf 28366102540) (lf 113365) (lf 113365)) (node (lf 33485083321) (lf 16239836559396) (lf 33485083321) (lf 33485083321))) (node (node (lf 31319216807) (lf 45174947) (lf 31319216807) (lf 31319216807)) (node (lf 31325523593) (lf 17340435068958) (lf 31325523593) (lf 31325523593)) (node (lf 27577895) (lf 16795918460976) (lf 27577895) (lf 27577895)) (node (lf 201607) (lf 8177092699136056) (lf 201607) (lf 201607))))) (node (node (node (node (lf 4650039322884967428) (lf 204045) (lf 16248963387452) (lf 4650039322884967428)) (node (lf 40024692258) (lf 26222876736) (lf 40024692258) (lf 40024692258)) (node (lf 54367883) (lf 7895339352758302) (lf 54367883) (lf 54367883)) (node (lf 32407670473) (lf 34415145016) (lf 32407670473) (lf 32407670473))) (node (node (lf 5921439234722948) (lf 211265) (lf 5921439234722948) (lf 5921439234722948)) (node (lf 32397157037) (lf 17349571573872) (lf 32397157037) (lf 32397157037)) (node (lf 32405562061) (lf 17341780916278) (lf 32405562061) (lf 32405562061)) (node (lf 29679183) (lf 7331836686534664) (lf 29679183) (lf 29679183))) (node (node (lf 76435) (lf 219505) (lf 76435) (lf 76435)) (node (lf 24878338713) (lf 17343115753536) (lf 24878338713) (lf 24878338713)) (node (lf 59093717) (lf 8880643780942912) (lf 59093717) (lf 59093717)) (node (lf 16271067733) (lf 6203875992292366) (lf 16271067733) (lf 16271067733))) (node (node (lf 98961) (lf 30102568995) (lf 98961) (lf 98961)) (node (lf 5840188786643076100) (lf 7894513913724952) (lf 5840188786643076100) (lf 5840188786643076100)) (node (lf 51747) (lf 29967808526) (lf 51747) (lf 51747)) (node (lf 66451187) (lf 17615852953642) (lf 66451187) (lf 66451187)))) (node (node (node (lf 5511685) (lf 218393) (lf 17620154753092) (lf 5511685)) (node (lf 16241464267940) (lf 14044993460278) (lf 16241464267940) (lf 16241464267940)) (node (lf 31867642573) (lf 28499333204) (lf 31867642573) (lf 31867642573)) (node (lf 8742248285049000) (lf 67223100) (lf 8742248285049000) (lf 8742248285049000))) (node (node (lf 18427023725572) (lf 212301) (lf 18427023725572) (lf 18427023725572)) (node (lf 48588453) (lf 23126941726) (lf 48588453) (lf 48588453)) (node (lf 108227) (lf 16520099979340) (lf 108227) (lf 108227)) (node (lf 15195755089) (lf 14312731057164) (lf 15195755089) (lf 15195755089))) (node (node (lf 8138247) (lf 211325) (lf 8138247) (lf 8138247)) (node (lf 65633458) (lf 17070116892750) (lf 65633458) (lf 65633458)) (node (lf 42523) (lf 8880645391555660) (lf 42523) (lf 42523)) (node (lf 65399525) (lf 8387368662370318) (lf 65399525) (lf 65399525))) (node (node (lf 20079518696452) (lf 13426107645976) (lf 20079518696452) (lf 20079518696452)) (node (lf 20746823) (lf 7473263518194712) (lf 20746823) (lf 20746823)) (node (lf 120515) (lf 15349182918694) (lf 120515) (lf 120515)) (node (lf 17626208786652) (lf 34405906480) (lf 17626208786652) (lf 17626208786652)))) (node (node (node (lf 18616839) (lf 204071) (lf 17623922301032) (lf 18616839)) (node (lf 62740135) (lf 15419385626688) (lf 62740135) (lf 62740135)) (node (lf 11759150178274318) (lf 14594342955072) (lf 11759150178274318) (lf 11759150178274318)) (node (lf 16806894181) (lf 15961199482888) (lf 16806894181) (lf 16806894181))) (node (node (lf 41754251) (lf 212315) (lf 41754251) (lf 41754251)) (node (lf 8470687283) (lf 27692965966) (lf 8470687283) (lf 8470687283)) (node (lf 61017) (lf 8457467897872438) (lf 61017) (lf 61017)) (node (lf 34557255377) (lf 15966568210444) (lf 34557255377) (lf 34557255377))) (node (node (lf 9855475836790792) (lf 26220194851) (lf 9855475836790792) (lf 9855475836790792)) (node (lf 97975) (lf 7047752515075096) (lf 97975) (lf 97975)) (node (lf 25475669) (lf 15347295998984) (lf 25475669) (lf 25475669)) (node (lf 64874167) (lf 8388194101403668) (lf 64874167) (lf 64874167))) (node (node (lf 44387975) (lf 12528863702046) (lf 44387975) (lf 44387975)) (node (lf 10890807817) (lf 12529534790686) (lf 10890807817) (lf 10890807817)) (node (lf 62247653) (lf 14524551819312) (lf 62247653) (lf 62247653)) (node (lf 34559353569) (lf 17624176057392) (lf 34559353569) (lf 34559353569)))) (node (node (node (lf 18145165446148) (lf 202035) (lf 18145165446148) (lf 18145165446148)) (node (lf 40831582257) (lf 17344739735628) (lf 40831582257) (lf 40831582257)) (node (lf 15187876425) (lf 17345001093198) (lf 15187876425) (lf 15187876425)) (node (lf 32408705709) (lf 8385168833792008) (lf 32408705709) (lf 32408705709))) (node (node (lf 28097979017) (lf 201065) (lf 28097979017) (lf 28097979017)) (node (lf 8668436978558118) (lf 13218604941366) (lf 8668436978558118) (lf 8668436978558118)) (node (lf 114327) (lf 8740317266225206) (lf 114327) (lf 114327)) (node (lf 9023792653377712) (lf 34411153420) (lf 9023792653377712) (lf 9023792653377712))) (node (node (lf 8463857167) (lf 25807585315) (lf 8463857167) (lf 8463857167)) (node (lf 67470009) (lf 13217264861208) (lf 67470009) (lf 67470009)) (node (lf 115423) (lf 55343116) (lf 115423) (lf 115423)) (node (lf 34559349465) (lf 8177090014781476) (lf 34559349465) (lf 34559349465))) (node (node (lf 23800924809) (lf 24471701046) (lf 23800924809) (lf 23800924809)) (node (lf 29178038921) (lf 7893827524258846) (lf 29178038921) (lf 29178038921)) (node (lf 62771943) (lf 14524552343602) (lf 62771943) (lf 62771943)) (node (lf 205711) (lf 17620151607352) (lf 205711) (lf 205711))))) (node (node (node (node (lf 99973) (lf 200975) (lf 16799258171452) (lf 99973)) (node (lf 88747) (lf 28505364564) (lf 88747) (lf 88747)) (node (lf 14651005509) (lf 8880639217540126) (lf 14651005509) (lf 14651005509)) (node (lf 32407669417) (lf 28371355708) (lf 32407669417) (lf 32407669417))) (node (node (lf 7048439728771718) (lf 222127) (lf 7048439728771718) (lf 7048439728771718)) (node (lf 8457467242565776) (lf 23125368856) (lf 8457467242565776) (lf 8457467242565776)) (node (lf 30253879953) (lf 14594344003648) (lf 30253879953) (lf 30253879953)) (node (lf 32409245391) (lf 8317823746088968) (lf 32409245391) (lf 32409245391))) (node (node (lf 55915157) (lf 202101) (lf 55915157) (lf 55915157)) (node (lf 65372857) (lf 16519555768392) (lf 65372857) (lf 65372857)) (node (lf 59093705) (lf 8881056097806400) (lf 59093705) (lf 59093705)) (node (lf 13097123365570644) (lf 6486038165872654) (lf 13097123365570644) (lf 13097123365570644))) (node (node (lf 18979) (lf 32250060867) (lf 18979) (lf 18979)) (node (lf 30789702341) (lf 7261744967225368) (lf 30789702341) (lf 30789702341)) (node (lf 58987) (lf 15346766466084) (lf 58987) (lf 58987)) (node (lf 128747) (lf 7331841249937450) (lf 128747) (lf 128747)))) (node (node (node (lf 18098693) (lf 217375) (lf 17623912863812) (lf 18098693)) (node (lf 46487207) (lf 16517131430947) (lf 46487207) (lf 46487207)) (node (lf 16247379040970) (lf 33868042364) (lf 16247379040970) (lf 16247379040970)) (node (lf 29152811) (lf 34418303056) (lf 29152811) (lf 29152811))) (node (node (lf 73231) (lf 221519) (lf 73231) (lf 73231)) (node (lf 64317093) (lf 14040017442846) (lf 64317093) (lf 64317093)) (node (lf 15725791765) (lf 15421662085204) (lf 15725791765) (lf 15725791765)) (node (lf 15195230769) (lf 11429454825484) (lf 15195230769) (lf 15195230769))) (node (node (lf 40185479) (lf 219517) (lf 40185479) (lf 40185479)) (node (lf 42445340733) (lf 17070922199124) (lf 42445340733) (lf 42445340733)) (node (lf 12182188888462362) (lf 8881882610581582) (lf 12182188888462362) (lf 12182188888462362)) (node (lf 66448085) (lf 17620140597262) (lf 66448085) (lf 66448085))) (node (node (lf 44386949) (lf 14594741413912) (lf 44386949) (lf 44386949)) (node (lf 54366919) (lf 8880638412233752) (lf 54366919) (lf 54366919)) (node (lf 8530729332999330) (lf 14524550246442) (lf 8530729332999330) (lf 8530729332999330)) (node (lf 31252031) (lf 8387373225773104) (lf 31252031) (lf 31252031)))) (node (node (node (lf 37556871) (lf 199979) (lf 17624997095532) (lf 37556871)) (node (lf 50155151) (lf 17343530989632) (lf 50155151) (lf 50155151)) (node (lf 7825252091006094) (lf 17343122044992) (lf 7825252091006094) (lf 7825252091006094)) (node (lf 12814822679300172) (lf 5850382196022280) (lf 12814822679300172) (lf 12814822679300172))) (node (node (lf 27824823943) (lf 213345) (lf 27824823943) (lf 27824823943)) (node (lf 15988453943) (lf 33330110584) (lf 15988453943) (lf 15988453943)) (node (lf 60951) (lf 7895067696074806) (lf 60951) (lf 60951)) (node (lf 32408720081) (lf 13493731356684) (lf 32408720081) (lf 32408720081))) (node (node (lf 9857679021582344) (lf 26213949470) (lf 9857679021582344) (lf 9857679021582344)) (node (lf 98881) (lf 8455127409114136) (lf 98881) (lf 98881)) (node (lf 32815701) (lf 14311926571016) (lf 32815701) (lf 32815701)) (node (lf 16271600185) (lf 7329778860313636) (lf 16271600185) (lf 16271600185))) (node (node (lf 48057991) (lf 14044987168798) (lf 48057991) (lf 48057991)) (node (lf 14116229641) (lf 15415752835102) (lf 14116229641) (lf 14116229641)) (node (lf 64346853) (lf 15349990849584) (lf 64346853) (lf 64346853)) (node (lf 17694793523392) (lf 14318368225336) (lf 17694793523392) (lf 17694793523392)))) (node (node (node (lf 18151611830790) (lf 214327) (lf 18151611830790) (lf 18151611830790)) (node (lf 50684589) (lf 17070130262094) (lf 50684589) (lf 50684589)) (node (lf 30253883085) (lf 16522783285344) (lf 30253883085) (lf 30253883085)) (node (lf 34019318445) (lf 6908249828777992) (lf 34019318445) (lf 34019318445))) (node (node (lf 13380115) (lf 199021) (lf 13380115) (lf 13380115)) (node (lf 8668436843023510) (lf 14592994486326) (lf 8668436843023510) (lf 8668436843023510)) (node (lf 8670640303869078) (lf 8881879389356086) (lf 8670640303869078) (lf 8670640303869078)) (node (lf 32303731) (lf 34420609036) (lf 32303731) (lf 32303731))) (node (node (lf 19662099983374) (lf 26881331235) (lf 19662099983374) (lf 19662099983374)) (node (lf 35395) (lf 17065555587096) (lf 35395) (lf 35395)) (node (lf 24202299093072) (lf 32002333708) (lf 24202299093072) (lf 24202299093072)) (node (lf 9024343486091480) (lf 17620146364452) (lf 9024343486091480) (lf 9024343486091480))) (node (node (lf 31317117577) (lf 27431620684) (lf 31317117577) (lf 31317117577)) (node (lf 8177645701663940) (lf 7190827272011806) (lf 8177645701663940) (lf 8177645701663940)) (node (lf 62770887) (lf 16795918985266) (lf 62770887) (lf 62770887)) (node (lf 209815) (lf 17624178154552) (lf 209815) (lf 209815)))))) (node (node (node (node (node (lf 9733) (lf 200969) (lf 16244131530812) (lf 9733)) (node (lf 6486041818646664) (lf 33874071676) (lf 6486041818646664) (lf 6486041818646664)) (node (lf 8177645701662856) (lf 8738939655454750) (lf 8177645701662856) (lf 8177645701662856)) (node (lf 16270021193) (lf 15350798256184) (lf 16270021193) (lf 16270021193))) (node (node (lf 22720877189) (lf 198973) (lf 22720877189) (lf 22720877189)) (node (lf 63267497) (lf 16522768597027) (lf 63267497) (lf 63267497)) (node (lf 28105872017) (lf 13768368099382) (lf 28105872017) (lf 28105872017)) (node (lf 8882779749193900) (lf 7330599735944200) (lf 8882779749193900) (lf 8882779749193900))) (node (node (lf 11415071251) (lf 197999) (lf 11415071251) (lf 11415071251)) (node (lf 16257413657) (lf 13769702936640) (lf 16257413657) (lf 16257413657)) (node (lf 23374361) (lf 8739493974675520) (lf 23374361) (lf 23374361)) (node (lf 8813030826419378) (lf 6202639041701902) (lf 8813030826419378) (lf 8813030826419378))) (node (node (lf 98975) (lf 27431608396) (lf 98975) (lf 98975)) (node (lf 104131) (lf 7471614250740760) (lf 104131) (lf 104131)) (node (lf 67486429) (lf 15346492262414) (lf 67486429) (lf 67486429)) (node (lf 9024343214502072) (lf 16240104994854) (lf 9024343214502072) (lf 9024343214502072)))) (node (node (node (lf 99987) (lf 202005) (lf 8177093504442430) (lf 99987)) (node (lf 87691) (lf 33337202808) (lf 87691) (lf 87691)) (node (lf 14649952781) (lf 8881876168130590) (lf 14649952781) (lf 14649952781)) (node (lf 32407655081) (lf 31730751548) (lf 32407655081) (lf 32407655081))) (node (node (lf 11278859) (lf 206149) (lf 11278859) (lf 11278859)) (node (lf 21043474088978) (lf 14176651090968) (lf 21043474088978) (lf 21043474088978)) (node (lf 8459670569717904) (lf 14045661927496) (lf 8459670569717904) (lf 8459670569717904)) (node (lf 62772943) (lf 8389841758244872) (lf 62772943) (lf 62772943))) (node (node (lf 109205) (lf 213369) (lf 109205) (lf 109205)) (node (lf 33470902937) (lf 15420581003340) (lf 33470902937) (lf 33470902937)) (node (lf 8741146621743256) (lf 8882980243169344) (lf 8741146621743256) (lf 8741146621743256)) (node (lf 34021435093) (lf 17615845613582) (lf 34021435093) (lf 34021435093))) (node (node (lf 85667) (lf 33337188472) (lf 85667) (lf 85667)) (node (lf 28642216581) (lf 8880226095370264) (lf 28642216581) (lf 28642216581)) (node (lf 124645) (lf 15349182394404) (lf 124645) (lf 124645)) (node (lf 13378667731269692) (lf 8175442357940272) (lf 13378667731269692) (lf 13378667731269692)))) (node (node (node (lf 43330181) (lf 202021) (lf 8600957656027216) (lf 43330181)) (node (lf 46485135) (lf 13769707917376) (lf 46485135) (lf 46485135)) (node (lf 14919441935) (lf 14593000777782) (lf 14919441935) (lf 14919441935)) (node (lf 65920747) (lf 34423809652) (lf 65920747) (lf 65920747))) (node (node (lf 9505144613639174) (lf 218453) (lf 9505144613639174) (lf 9505144613639174)) (node (lf 64309909) (lf 17063674441758) (lf 64309909) (lf 64309909)) (node (lf 32939281045) (lf 17347418060896) (lf 32939281045) (lf 32939281045)) (node (lf 32409246441) (lf 16377276024844) (lf 32409246441) (lf 32409246441))) (node (node (lf 48053911) (lf 217471) (lf 48053911) (lf 48053911)) (node (lf 17071671) (lf 17074680295536) (lf 17071671) (lf 17071671)) (node (lf 114379) (lf 8742247048732768) (lf 114379) (lf 114379)) (node (lf 31780407) (lf 6203739358644244) (lf 31780407) (lf 31780407))) (node (node (lf 85543) (lf 16514591809560) (lf 85543) (lf 85543)) (node (lf 60657287) (lf 8459662894612504) (lf 60657287) (lf 60657287)) (node (lf 27576869) (lf 16246161070122) (lf 27576869) (lf 27576869)) (node (lf 26267245665342) (lf 8599304093605936) (lf 26267245665342) (lf 26267245665342)))) (node (node (node (lf 52240007) (lf 198961) (lf 52240007) (lf 52240007)) (node (lf 16380783056038) (lf 16519569137736) (lf 16380783056038) (lf 16380783056038)) (node (lf 10892384841) (lf 17344195786824) (lf 10892384841) (lf 10892384841)) (node (lf 34019333805) (lf 8594763239398408) (lf 34019333805) (lf 34019333805))) (node (node (lf 23794622089) (lf 221537) (lf 23794622089) (lf 23794622089)) (node (lf 5588619149531696150) (lf 27425579084) (lf 5588619149531696150) (lf 5588619149531696150)) (node (lf 126681) (lf 8458292531599414) (lf 126681) (lf 126681)) (node (lf 34557252305) (lf 26324531212) (lf 34557252305) (lf 34557252305))) (node (node (lf 56963721) (lf 45172368) (lf 56963721) (lf 56963721)) (node (lf 21998972991544) (lf 13216727990296) (lf 21998972991544) (lf 21998972991544)) (node (lf 115421) (lf 29973563404) (lf 115421) (lf 115421)) (node (lf 13237654558650424) (lf 8597103459721252) (lf 13237654558650424) (lf 13237654558650424))) (node (node (lf 24874667685) (lf 17068644167710) (lf 24874667685) (lf 24874667685)) (node (lf 31325523653) (lf 14591655979038) (lf 31325523653) (lf 31325523653)) (node (lf 60132005) (lf 15972895346736) (lf 60132005) (lf 60132005)) (node (lf 197891) (lf 8317005554812984) (lf 197891) (lf 197891))))) (node (node (node (node (lf 34311) (lf 198925) (lf 16245742149692) (lf 34311)) (node (lf 8175442375035016) (lf 25814925347) (lf 8175442375035016) (lf 8175442375035016)) (node (lf 61709003) (lf 8739489411272734) (lf 61709003) (lf 61709003)) (node (lf 12674635349150792) (lf 16383603694648) (lf 12674635349150792) (lf 12674635349150792))) (node (node (lf 27017945737) (lf 207165) (lf 27017945737) (lf 27017945737)) (node (lf 25950509737) (lf 17347415701600) (lf 25950509737) (lf 25950509737)) (node (lf 30253882057) (lf 15417635553334) (lf 30253882057) (lf 30253882057)) (node (lf 15195756111) (lf 16236078462984) (lf 15195756111) (lf 15195756111))) (node (node (lf 18977856170500) (lf 211313) (lf 18977856170500) (lf 18977856170500)) (node (lf 48590489) (lf 15418970390592) (lf 48590489) (lf 48590489)) (node (lf 31765065) (lf 8880506341988416) (lf 31765065) (lf 31765065)) (node (lf 16807945813) (lf 6907426000357390) (lf 16807945813) (lf 16807945813))) (node (node (lf 78481) (lf 28491950115) (lf 78481) (lf 78481)) (node (lf 10353936901) (lf 8878989144779800) (lf 10353936901) (lf 10353936901)) (node (lf 52837) (lf 15348371317774) (lf 52837) (lf 52837)) (node (lf 32831083) (lf 6486041923969066) (lf 32831083) (lf 32831083)))) (node (node (node (lf 5509637) (lf 211225) (lf 17624985036862) (lf 5509637)) (node (lf 31855040165) (lf 13218584756278) (lf 31855040165) (lf 31855040165)) (node (lf 31864494795) (lf 26888720456) (lf 31864494795) (lf 31864494795)) (node (lf 8460291869348008) (lf 32807643196) (lf 8460291869348008) (lf 8460291869348008))) (node (node (lf 27156618379) (lf 216393) (lf 27156618379) (lf 27156618379)) (node (lf 91795) (lf 17062869135384) (lf 91795) (lf 91795)) (node (lf 58963) (lf 14183637752908) (lf 58963) (lf 58963)) (node (lf 15195757161) (lf 11289062546444) (lf 15195757161) (lf 15195757161))) (node (node (lf 6565383) (lf 221561) (lf 6565383) (lf 6565383)) (node (lf 65896107) (lf 14596215711822) (lf 65896107) (lf 65896107)) (node (lf 47643) (lf 8739769926326344) (lf 47643) (lf 47643)) (node (lf 34022484693) (lf 16236883769358) (lf 34022484693) (lf 34022484693))) (node (node (lf 39201293316) (lf 13421544225816) (lf 39201293316) (lf 39201293316)) (node (lf 8036632260609156) (lf 8458288505067544) (lf 8036632260609156) (lf 8036632260609156)) (node (lf 124647) (lf 14522670142502) (lf 124647) (lf 124647)) (node (lf 9024618900871388) (lf 15966568216624) (lf 9024618900871388) (lf 9024618900871388)))) (node (node (node (lf 69127) (lf 197927) (lf 17624184446032) (lf 69127)) (node (lf 62743183) (lf 14594341644352) (lf 62743183) (lf 62743183)) (node (lf 11759150178276422) (lf 17341779867702) (lf 11759150178276422) (lf 11759150178276422)) (node (lf 121453) (lf 12112894105608) (lf 121453) (lf 121453))) (node (node (lf 27821153927) (lf 214359) (lf 27821153927) (lf 27821153927)) (node (lf 32795871380) (lf 25813917760) (lf 32795871380) (lf 32795871380)) (node (lf 8599858840176788) (lf 7261199237939254) (lf 8599858840176788) (lf 8599858840176788)) (node (lf 34557255401) (lf 12668020744204) (lf 34557255401) (lf 34557255401))) (node (node (lf 3361483273) (lf 42803267) (lf 3361483273) (lf 3361483273)) (node (lf 99007) (lf 11840996260888) (lf 99007) (lf 99007)) (node (lf 128715) (lf 29966211080) (lf 128715) (lf 128715)) (node (lf 65400563) (lf 14313536387092) (lf 65400563) (lf 65400563))) (node (node (lf 10351222038742022) (lf 17343520503832) (lf 10351222038742022) (lf 10351222038742022)) (node (lf 14114132551) (lf 8882974874460184) (lf 14114132551) (lf 14114132551)) (node (lf 30722629) (lf 34415137834) (lf 30722629) (lf 30722629)) (node (lf 34560402145) (lf 17623370747952) (lf 34560402145) (lf 34560402145)))) (node (node (node (lf 70153) (lf 208177) (lf 70153) (lf 70153)) (node (lf 16380781481102) (lf 15420594372684) (lf 16380781481102) (lf 16380781481102)) (node (lf 15187877449) (lf 14596222003278) (lf 15187877449) (lf 15187877449)) (node (lf 32408717997) (lf 6203737748031496) (lf 32408717997) (lf 32408717997))) (node (node (lf 28097979023) (lf 207203) (lf 28097979023) (lf 28097979023)) (node (lf 24878343831) (lf 32257417328) (lf 24878343831) (lf 24878343831)) (node (lf 108183) (lf 8880642438765622) (lf 108183) (lf 108183)) (node (lf 9023792654438576) (lf 67139596) (lf 9023792654438576) (lf 9023792654438576))) (node (node (lf 113301) (lf 24470429750) (lf 113301) (lf 113301)) (node (lf 34544647857) (lf 17065018716184) (lf 34544647857) (lf 34544647857)) (node (lf 66435789) (lf 29976715276) (lf 66435789) (lf 66435789)) (node (lf 34559355625) (lf 34402760740) (lf 34559355625) (lf 34559355625))) (node (node (lf 31321313959) (lf 51206312) (lf 31321313959) (lf 31321313959)) (node (lf 31327621829) (lf 7049402587835422) (lf 31327621829) (lf 31327621829)) (node (lf 29150791) (lf 16797529073712) (lf 29150791) (lf 29150791)) (node (lf 201987) (lf 8317830188539960) (lf 201987) (lf 201987))))) (node (node (node (node (lf 69253) (lf 206093) (lf 16386402865212) (lf 69253)) (node (lf 20492642436106) (lf 27425588812) (lf 20492642436106) (lf 20492642436106)) (node (lf 8247326714725514) (lf 8739764289181726) (lf 8247326714725514) (lf 8247326714725514)) (node (lf 33481412297) (lf 34418290744) (lf 33481412297) (lf 33481412297))) (node (node (lf 7047339141565572) (lf 215361) (lf 7047339141565572) (lf 7047339141565572)) (node (lf 32392960657) (lf 17350645315704) (lf 32392960657) (lf 32392960657)) (node (lf 30253882001) (lf 13769710276672) (lf 30253882001) (lf 30253882001)) (node (lf 29152847) (lf 8176261622958088) (lf 29152847) (lf 29152847))) (node (node (lf 55913107) (lf 214387) (lf 55913107) (lf 55913107)) (node (lf 33468804777) (lf 14045654587464) (lf 33468804777) (lf 33468804777)) (node (lf 56994505) (lf 7895893671979072) (lf 56994505) (lf 56994505)) (node (lf 16807938645) (lf 6907563439311886) (lf 16807938645) (lf 16807938645))) (node (node (lf 115345) (lf 30102569027) (lf 115345) (lf 115345)) (node (lf 5840189336398889988) (lf 8457463871340568) (lf 5840189336398889988) (lf 5840189336398889988)) (node (lf 54887) (lf 14312731877390) (lf 54887) (lf 54887)) (node (lf 66451179) (lf 17616926699562) (lf 66451179) (lf 66451179)))) (node (node (node (lf 9705989) (lf 220441) (lf 8389849811308612) (lf 9705989)) (node (lf 31721609898) (lf 14180660309027) (lf 31721609898) (lf 31721609898)) (node (lf 8318658068976836) (lf 30109945952) (lf 8318658068976836) (lf 8318658068976836)) (node (lf 120427) (lf 15352410447934) (lf 120427) (lf 120427))) (node (node (lf 35990280714) (lf 216397) (lf 35990280714) (lf 35990280714)) (node (lf 48588437) (lf 12528188943390) (lf 48588437) (lf 48588437)) (node (lf 124627) (lf 17069855797324) (lf 124627) (lf 124627)) (node (lf 15195755057) (lf 16374323223564) (lf 15195755057) (lf 15195755057))) (node (node (lf 14433815) (lf 212349) (lf 14433815) (lf 14433815)) (node (lf 65633450) (lf 17344994801742) (lf 65633450) (lf 65633450)) (node (lf 63051) (lf 7895895282591820) (lf 63051) (lf 63051)) (node (lf 65399509) (lf 17618529978382) (lf 65399509) (lf 65399509))) (node (node (lf 45437605) (lf 13770107686936) (lf 45437605) (lf 45437605)) (node (lf 19172871) (lf 7895475986406424) (lf 19172871) (lf 19172871)) (node (lf 120483) (lf 29974100006) (lf 120483) (lf 120483)) (node (lf 17419646130396) (lf 7331842055243824) (lf 17419646130396) (lf 17419646130396)))) (node (node (node (lf 10231303) (lf 207143) (lf 17624190737512) (lf 10231303)) (node (lf 50157199) (lf 16518897262656) (lf 50157199) (lf 50157199)) (node (lf 11759150042745870) (lf 15418976682048) (lf 11759150042745870) (lf 11759150042745870)) (node (lf 16806894157) (lf 16373517916168) (lf 16806894157) (lf 16806894157))) (node (node (lf 27824823947) (lf 215387) (lf 27824823947) (lf 27824823947)) (node (lf 7664854567) (lf 28498272340) (lf 7664854567) (lf 7664854567)) (node (lf 45591) (lf 8738942876680246) (lf 45591) (lf 45591)) (node (lf 34557255345) (lf 16241447165964) (lf 34557255345) (lf 34557255345))) (node (node (lf 9857674860046344) (lf 20438877720) (lf 9857674860046344) (lf 9857674860046344)) (node (lf 50163359) (lf 7188490004479000) (lf 50163359) (lf 50163359)) (node (lf 25475661) (lf 15349175054344) (lf 25475661) (lf 25475661)) (node (lf 64868023) (lf 17623900280852) (lf 64868023) (lf 64868023))) (node (node (lf 60641959) (lf 13424767036446) (lf 60641959) (lf 60641959)) (node (lf 14116229701) (lf 13216729563166) (lf 14116229701) (lf 14116229701)) (node (lf 64344805) (lf 15349185540144) (lf 64344805) (lf 64344805)) (node (lf 34559353537) (lf 17624981366832) (lf 34559353537) (lf 34559353537)))) (node (node (node (lf 9293625257364484) (lf 205107) (lf 9293625257364484) (lf 9293625257364484)) (node (lf 79749169) (lf 14596229081166) (lf 79749169) (lf 79749169)) (node (lf 15192072781) (lf 15421661036628) (lf 15192072781) (lf 15192072781)) (node (lf 34019330765) (lf 7329775102217224) (lf 34019330765) (lf 34019330765))) (node (node (lf 54878865) (lf 202089) (lf 54878865) (lf 54878865)) (node (lf 8668436978558102) (lf 13768360759350) (lf 8668436978558102) (lf 8668436978558102)) (node (lf 126663) (lf 8881054755629110) (lf 126663) (lf 126663)) (node (lf 9023792384942256) (lf 15970863194124) (lf 9023792384942256) (lf 9023792384942256))) (node (node (lf 19657937923086) (lf 25812607040) (lf 19657937923086) (lf 19657937923086)) (node (lf 67470001) (lf 13767020679192) (lf 67470001) (lf 67470001)) (node (lf 114383) (lf 58488844) (lf 114383) (lf 114383)) (node (lf 34559349433) (lf 8317827504185380) (lf 34559349433) (lf 34559349433))) (node (node (lf 31319216805) (lf 26220253238) (lf 31319216805) (lf 31319216805)) (node (lf 31325522569) (lf 8456777481874462) (lf 31325522569) (lf 31325522569)) (node (lf 64869095) (lf 29977245746) (lf 64869095) (lf 64869095)) (node (lf 206083) (lf 8389848200695864) (lf 206083) (lf 206083))))) (node (node (node (node (lf 71303) (lf 206095) (lf 34421659708) (lf 71303)) (node (lf 45438603) (lf 30109909027) (lf 45438603) (lf 45438603)) (node (lf 10891856397) (lf 7895889108576286) (lf 10891856397) (lf 10891856397)) (node (lf 33481411273) (lf 29981968444) (lf 33481411273) (lf 33481411273))) (node (node (lf 7048439728771716) (lf 198981) (lf 7048439728771716) (lf 7048439728771716)) (node (lf 91699) (lf 12527383637016) (lf 91699) (lf 91699)) (node (lf 32401363601) (lf 15418977730624) (lf 32401363601) (lf 32401363601)) (node (lf 63299307) (lf 8388192490790920) (lf 63299307) (lf 63299307))) (node (node (lf 40184453) (lf 205173) (lf 40184453) (lf 40184453)) (node (lf 48583321) (lf 17069311586376) (lf 48583321) (lf 48583321)) (node (lf 65389273) (lf 8459668263321664) (lf 65389273) (lf 65389273)) (node (lf 13097123769010260) (lf 6908250634084366) (lf 13097123769010260) (lf 13097123769010260))) (node (node (lf 20003) (lf 32263446640) (lf 20003) (lf 20003)) (node (lf 27567426181) (lf 7472851201331224) (lf 27567426181) (lf 27567426181)) (node (lf 54851) (lf 14522669618212) (lf 54851) (lf 54851)) (node (lf 129661) (lf 17620147937322) (lf 129661) (lf 129661)))) (node (node (node (lf 18106885) (lf 218399) (lf 17624181300292) (lf 18106885)) (node (lf 50160299) (lf 17066889341987) (lf 50160299) (lf 50160299)) (node (lf 16247378252996) (lf 13218611232822) (lf 16247378252996) (lf 16247378252996)) (node (lf 62773995) (lf 34420670056) (lf 62773995) (lf 62773995))) (node (node (lf 10611334667) (lf 211285) (lf 10611334667) (lf 10611334667)) (node (lf 64317077) (lf 14177456397342) (lf 64317077) (lf 64317077)) (node (lf 6128983214411523140) (lf 17070929539156) (lf 6128983214411523140) (lf 6128983214411523140)) (node (lf 15195218481) (lf 12116652214284) (lf 15195218481) (lf 15195218481))) (node (node (lf 48050839) (lf 210303) (lf 48050839) (lf 48050839)) (node (lf 82901053) (lf 17345800108116) (lf 82901053) (lf 82901053)) (node (lf 114397) (lf 8459670947676244) (lf 114397) (lf 114397)) (node (lf 64342741) (lf 8389842563551246) (lf 64342741) (lf 64342741))) (node (node (lf 60117669) (lf 15413589067288) (lf 60117669) (lf 60117669)) (node (lf 60658375) (lf 7895888303269912) (lf 60658375) (lf 60658375)) (node (lf 117349) (lf 28364535850) (lf 117349) (lf 117349)) (node (lf 51303214190) (lf 17618538891312) (lf 51303214190) (lf 51303214190)))) (node (node (node (lf 39654023) (lf 203051) (lf 39654023) (lf 39654023)) (node (lf 62750375) (lf 14045667956808) (lf 62750375) (lf 62750375)) (node (lf 8389164252632206) (lf 14045660878920) (lf 8389164252632206) (lf 8389164252632206)) (node (lf 12815647313021004) (lf 6202225919532040) (lf 12815647313021004) (lf 12815647313021004))) (node (node (lf 54337159) (lf 215393) (lf 54337159) (lf 54337159)) (node (lf 7664848407) (lf 33866981500) (lf 7664848407) (lf 7664848407)) (node (lf 12041175985327126) (lf 8458017653690422) (lf 12041175985327126) (lf 12041175985327126)) (node (lf 32408720049) (lf 14318368223244) (lf 32408720049) (lf 32408720049))) (node (node (lf 20574972553) (lf 44123792) (lf 20574972553) (lf 20574972553)) (node (lf 8740698681) (lf 8736602387921944) (lf 8740698681) (lf 8740698681)) (node (lf 32815693) (lf 14527762571272) (lf 32815693) (lf 32815693)) (node (lf 16271069753) (lf 6908253586874404) (lf 16271069753) (lf 16271069753))) (node (node (lf 60649127) (lf 14182426123294) (lf 60649127) (lf 60649127)) (node (lf 5912387943877872708) (lf 17339898198046) (lf 5912387943877872708) (lf 5912387943877872708)) (node (lf 62245573) (lf 14526162438192) (lf 62245573) (lf 62245573)) (node (lf 17694793515200) (lf 16242520913976) (lf 17694793515200) (lf 17694793515200)))) (node (node (node (lf 18151611830788) (lf 219447) (lf 18151611830788) (lf 18151611830788)) (node (lf 46488209) (lf 17345008171086) (lf 46488209) (lf 46488209)) (node (lf 32401366733) (lf 17072539103328) (lf 32401366733) (lf 32401366733)) (node (lf 8882986311862476) (lf 7330462296989704) (lf 8882986311862476) (lf 8882986311862476))) (node (node (lf 39660179) (lf 203117) (lf 39660179) (lf 39660179)) (node (lf 94777) (lf 15417628213302) (lf 94777) (lf 94777)) (node (lf 111193) (lf 8742241411588150) (lf 111193) (lf 111193)) (node (lf 30729779) (lf 16386939738124) (lf 30729779) (lf 30729779))) (node (node (lf 50151055) (lf 26886348872) (lf 50151055) (lf 50151055)) (node (lf 36419) (lf 17340433496088) (lf 36419) (lf 36419)) (node (lf 24202299093072) (lf 32804497420) (lf 24202299093072) (lf 24202299093072)) (node (lf 9024343486091448) (lf 8390120394250276) (lf 9024343486091448) (lf 9024343486091448))) (node (node (lf 24876765833) (lf 28505362516) (lf 24876765833) (lf 24876765833)) (node (lf 7614145052117128) (lf 7261196016713758) (lf 7614145052117128) (lf 7614145052117128)) (node (lf 62770855) (lf 28368205880) (lf 62770855) (lf 62770855)) (node (lf 215971) (lf 17624983463992) (lf 215971) (lf 215971)))))) (node (node (node (node (node (lf 5639) (lf 201993) (lf 16381571008572) (lf 5639)) (node (lf 8175442375036068) (lf 24472742947) (lf 8175442375036068) (lf 8175442375036068)) (node (lf 104011) (lf 8879677144858654) (lf 104011) (lf 104011)) (node (lf 12674635349150820) (lf 15352408875064) (lf 12674635349150820) (lf 12674635349150820))) (node (node (lf 27015844485) (lf 199997) (lf 27015844485) (lf 27015844485)) (node (lf 50684561) (lf 16522768597059) (lf 50684561) (lf 50684561)) (node (lf 32405562063) (lf 14043246008374) (lf 32405562063) (lf 32405562063)) (node (lf 8882986310277292) (lf 7331012052807688) (lf 8882986310277292) (lf 8882986310277292))) (node (node (lf 11415071237) (lf 201071) (lf 11415071237) (lf 11415071237)) (node (lf 21456599675446) (lf 14044580845632) (lf 21456599675446) (lf 21456599675446)) (node (lf 25473609) (lf 8880231464079424) (lf 25473609) (lf 25473609)) (node (lf 125557) (lf 7328538956933134) (lf 125557) (lf 125557))) (node (node (lf 115359) (lf 27686640675) (lf 115359) (lf 115359)) (node (lf 100933) (lf 7893826718952472) (lf 100933) (lf 100933)) (node (lf 59093713) (lf 14522663851022) (lf 59093713) (lf 59093713)) (node (lf 128635) (lf 34403285030) (lf 128635) (lf 128635)))) (node (node (node (lf 6836920372497540) (lf 205077) (lf 17620153180222) (lf 6836920372497540)) (node (lf 120491) (lf 33874073724) (lf 120491) (lf 120491)) (node (lf 5984586550283113540) (lf 8882975679766558) (lf 5984586550283113540) (lf 5984586550283113540)) (node (lf 33481396905) (lf 31733897276) (lf 33481396905) (lf 33481396905))) (node (node (lf 19667467) (lf 209221) (lf 19667467) (lf 19667467)) (node (lf 93875) (lf 14588967954456) (lf 93875) (lf 93875)) (node (lf 8459670569193616) (lf 14183100881992) (lf 8459670569193616) (lf 8459670569193616)) (node (lf 62770895) (lf 8390116636153864) (lf 62770895) (lf 62770895))) (node (node (lf 55913093) (lf 214393) (lf 55913093) (lf 55913093)) (node (lf 33468797593) (lf 16520092639308) (lf 33468797593) (lf 33468797593)) (node (lf 47699) (lf 8883529998987328) (lf 47699) (lf 47699)) (node (lf 66448115) (lf 7330600541250574) (lf 66448115) (lf 66448115))) (node (node (lf 87715) (lf 33865670780) (lf 87715) (lf 87715)) (node (lf 8036632798268098) (lf 7262019845134360) (lf 8036632798268098) (lf 8036632798268098)) (node (lf 117443) (lf 29973575716) (lf 117443) (lf 117443)) (node (lf 34560407277) (lf 8386548592046128) (lf 34560407277) (lf 34560407277)))) (node (node (node (lf 51718789) (lf 204069) (lf 17623379136592) (lf 51718789)) (node (lf 62743207) (lf 13770118172736) (lf 62743207) (lf 62743207)) (node (lf 10622897679) (lf 15417634504758) (lf 10622897679) (lf 10622897679)) (node (lf 62772939) (lf 34423815796) (lf 62772939) (lf 62772939))) (node (node (lf 38084235) (lf 221525) (lf 38084235) (lf 38084235)) (node (lf 24742807700) (lf 17338552350750) (lf 24742807700) (lf 24742807700)) (node (lf 8600134121530564) (lf 17074687635568) (lf 8600134121530564) (lf 8600134121530564)) (node (lf 34557255405) (lf 22295890956) (lf 34557255405) (lf 34557255405))) (node (node (lf 48049799) (lf 219519) (lf 48049799) (lf 48049799)) (node (lf 17071647) (lf 17349558204528) (lf 17071647) (lf 17071647)) (node (lf 128735) (lf 8882984538136672) (lf 128735) (lf 128735)) (node (lf 61043) (lf 7330463907602452) (lf 61043) (lf 61043))) (node (node (lf 20210784158726) (lf 16518886776856) (lf 20210784158726) (lf 20210784158726)) (node (lf 102985) (lf 8741137873420312) (lf 102985) (lf 102985)) (node (lf 30726757) (lf 16383600024618) (lf 30726757) (lf 30726757)) (node (lf 34560406257) (lf 17620149510192) (lf 34560406257) (lf 34560406257)))) (node (node (node (lf 43855495) (lf 201009) (lf 43855495) (lf 43855495)) (node (lf 16378902432910) (lf 17344202864712) (lf 16378902432910) (lf 16378902432910)) (node (lf 13040393805) (lf 14595953567820) (lf 13040393805) (lf 13040393805)) (node (lf 31871310509) (lf 17611280620552) (lf 31871310509) (lf 31871310509))) (node (node (lf 28089589385) (lf 197987) (lf 28089589385) (lf 28089589385)) (node (lf 5588619561984085014) (lf 27694014542) (lf 5588619561984085014) (lf 5588619561984085014)) (node (lf 111255) (lf 8880504999811126) (lf 111255) (lf 111255)) (node (lf 34557252273) (lf 27938289676) (lf 34557252273) (lf 34557252273))) (node (node (lf 7612489329617032) (lf 45162563) (lf 7612489329617032) (lf 7612489329617032)) (node (lf 21998972989488) (lf 13766483808280) (lf 21998972989488) (lf 21998972989488)) (node (lf 58043085) (lf 28364526604) (lf 58043085) (lf 58043085)) (node (lf 34559356649) (lf 17615851380772) (lf 34559356649) (lf 34559356649))) (node (node (lf 22726658697) (lf 17339227109406) (lf 22726658697) (lf 22726658697)) (node (lf 27030030985) (lf 15416289706014) (lf 27030030985) (lf 27030030985)) (node (lf 29151847) (lf 16246162642992) (lf 29151847) (lf 29151847)) (node (lf 199555) (lf 8387374299514936) (lf 199555) (lf 199555))))) (node (node (node (node (lf 9739) (lf 199949) (lf 16383181627452) (lf 9739)) (node (lf 87595) (lf 25814976064) (lf 87595) (lf 87595)) (node (lf 53843595) (lf 8880226900676638) (lf 53843595) (lf 53843595)) (node (lf 12674635349149768) (lf 16385214307384) (lf 12674635349149768) (lf 12674635349149768))) (node (node (lf 27022140041) (lf 208189) (lf 27022140041) (lf 27022140041)) (node (lf 23801975441) (lf 17347424090208) (lf 23801975441) (lf 23801975441)) (node (lf 32401365705) (lf 16517147189302) (lf 32401365705) (lf 32401365705)) (node (lf 29679207) (lf 34395420680) (lf 29679207) (lf 29679207))) (node (node (lf 40184467) (lf 216433) (lf 40184467) (lf 40184467)) (node (lf 65368759) (lf 16518482026560) (lf 65368759) (lf 65368759)) (node (lf 23368217) (lf 7473268886903872) (lf 23368217) (lf 23368217)) (node (lf 16808995429) (lf 7329638468569102) (lf 16808995429) (lf 16808995429))) (node (node (lf 98969) (lf 28496961620) (lf 98969) (lf 98969)) (node (lf 13578312261) (lf 7190826466705432) (lf 13578312261) (lf 13578312261)) (node (lf 54885) (lf 15349176627214) (lf 54885) (lf 54885)) (node (lf 63091) (lf 7330466860392490) (lf 63091) (lf 63091)))) (node (node (node (lf 9703941) (lf 213273) (lf 8177094309748804) (lf 9703941)) (node (lf 31856089765) (lf 13426115510326) (lf 31856089765) (lf 31856089765)) (node (lf 31863445189) (lf 27425591372) (lf 31863445189) (lf 31863445189)) (node (lf 8741766846058664) (lf 67151420) (lf 8741766846058664) (lf 8741766846058664))) (node (node (lf 35973764100) (lf 218441) (lf 35973764100) (lf 35973764100)) (node (lf 124595) (lf 17337747044376) (lf 124595) (lf 124595)) (node (lf 42515) (lf 14595954616396) (lf 42515) (lf 42515)) (node (lf 15195757137) (lf 11426502024204) (lf 15195757137) (lf 15195757137))) (node (node (lf 14430743) (lf 199555) (lf 14430743) (lf 14430743)) (node (lf 65889963) (lf 15420849438798) (lf 65889963) (lf 65889963)) (node (lf 42571) (lf 8458432386473032) (lf 42571) (lf 42571)) (node (lf 66450165) (lf 34396993550) (lf 66450165) (lf 66450165))) (node (node (lf 39217809954) (lf 26217623576) (lf 39217809954) (lf 39217809954)) (node (lf 8036632797480068) (lf 8739763483875352) (lf 8036632797480068) (lf 8036632797480068)) (node (lf 118467) (lf 15347303863334) (lf 118467) (lf 118467)) (node (lf 17626208790764) (lf 16241447172144) (lf 17626208790764) (lf 17626208790764)))) (node (node (node (lf 3936775) (lf 200999) (lf 17624989755472) (lf 3936775)) (node (lf 50157223) (lf 14594751899712) (lf 50157223) (lf 50157223)) (node (lf 11757088458443790) (lf 13769709228096) (lf 11757088458443790) (lf 11757088458443790)) (node (lf 15195231821) (lf 13487288883208) (lf 15195231821) (lf 15195231821))) (node (node (lf 27824824975) (lf 218455) (lf 27824824975) (lf 27824824975)) (node (lf 32797444244) (lf 26887659592) (lf 32797444244) (lf 32797444244)) (node (lf 8600133718083732) (lf 7472305472045110) (lf 8600133718083732) (lf 8600133718083732)) (node (lf 32409244369) (lf 13492657610764) (lf 32409244369) (lf 32409244369))) (node (node (lf 7656975893) (lf 26213893662) (lf 7656975893) (lf 7656975893)) (node (lf 50691743) (lf 6414433812757528) (lf 50691743) (lf 50691743)) (node (lf 17209723299018) (lf 15346490689544) (lf 17209723299018) (lf 17209723299018)) (node (lf 65400551) (lf 16237689075732) (lf 65400551) (lf 65400551))) (node (node (lf 10351222038742022) (lf 26216578078) (lf 10351222038742022) (lf 10351222038742022)) (node (lf 14112034313) (lf 8883524630278168) (lf 14112034313) (lf 14112034313)) (node (lf 30722597) (lf 14523746509872) (lf 30722597) (lf 30722597)) (node (lf 34560402113) (lf 8390122004863024) (lf 34560402113) (lf 34560402113)))) (node (node (node (lf 9804452359) (lf 197939) (lf 9804452359) (lf 9804452359)) (node (lf 90673) (lf 16520106008652) (lf 90673) (lf 90673)) (node (lf 15192072783) (lf 15420855730254) (lf 15192072783) (lf 15192072783)) (node (lf 34020383437) (lf 6907425195051016) (lf 34020383437) (lf 34020383437))) (node (node (lf 46473865) (lf 209251) (lf 46473865) (lf 46473865)) (node (lf 33200369331) (lf 33331159160) (lf 33200369331) (lf 33200369331)) (node (lf 114375) (lf 7895892329801782) (lf 114375) (lf 114375)) (node (lf 8495820645179568) (lf 14319978842124) (lf 8495820645179568) (lf 8495820645179568))) (node (node (lf 112788) (lf 24465409590) (lf 112788) (lf 112788)) (node (lf 67470015) (lf 17339896625176) (lf 67470015) (lf 67470015)) (node (lf 113357) (lf 28368203788) (lf 113357) (lf 113357)) (node (lf 34559355577) (lf 7331840444631076) (lf 34559355577) (lf 34559355577))) (node (node (lf 31317118601) (lf 24471694371) (lf 31317118601) (lf 31317118601)) (node (lf 28104297097) (lf 7190140077239326) (lf 28104297097) (lf 28104297097)) (node (lf 29150759) (lf 34415140912) (lf 29150759) (lf 29150759)) (node (lf 203659) (lf 8388198933241912) (lf 203659) (lf 203659))))) (node (node (node (node (lf 71301) (lf 208141) (lf 34420609084) (lf 71301)) (node (lf 20492642436106) (lf 27431622732) (lf 20492642436106) (lf 20492642436106)) (node (lf 105037) (lf 8880501778585630) (lf 105037) (lf 105037)) (node (lf 33481412265) (lf 28369779772) (lf 33481412265) (lf 33481412265))) (node (node (lf 7048438653193348) (lf 219457) (lf 7048438653193348) (lf 7048438653193348)) (node (lf 32397157033) (lf 10878116183064) (lf 32397157033) (lf 32397157033)) (node (lf 32401365649) (lf 14044588185664) (lf 32401365649) (lf 32401365649)) (node (lf 29150799) (lf 17618528405512) (lf 29150799) (lf 29150799))) (node (node (lf 40184453) (lf 199029) (lf 40184453) (lf 40184453)) (node (lf 33468804761) (lf 14595410405448) (lf 33468804761) (lf 33468804761)) (node (lf 65385173) (lf 8458843629594688) (lf 65385173) (lf 65385173)) (node (lf 13097123769017444) (lf 7329775907523598) (lf 13097123769017444) (lf 13097123769017444))) (node (node (lf 115393) (lf 30115962976) (lf 115393) (lf 115393)) (node (lf 5840189336935760900) (lf 8738938850148376) (lf 5840189336935760900) (lf 5840189336935760900)) (node (lf 58983) (lf 16797520160782) (lf 58983) (lf 58983)) (node (lf 129787) (lf 16240641865770) (lf 129787) (lf 129787)))) (node (node (node (lf 18094597) (lf 210207) (lf 8600956045414468) (lf 18094597)) (node (lf 31720821924) (lf 14182432414774) (lf 31720821924) (lf 31720821924)) (node (lf 15146256012484) (lf 32257429616) (lf 15146256012484) (lf 15146256012484)) (node (lf 29153899) (lf 16795923703876) (lf 29153899) (lf 29153899))) (node (node (lf 18427023725572) (lf 210255) (lf 18427023725572) (lf 18427023725572)) (node (lf 64320179) (lf 13215383715870) (lf 64320179) (lf 64320179)) (node (lf 108179) (lf 17344733706316) (lf 108179) (lf 108179)) (node (lf 15195742769) (lf 12114504722444) (lf 15195742769) (lf 15195742769))) (node (node (lf 40185491) (lf 213919) (lf 40185491) (lf 40185491)) (node (lf 65627306) (lf 15421654745172) (lf 65627306) (lf 65627306)) (node (lf 38427) (lf 8881882342146124) (lf 38427) (lf 38427)) (node (lf 34021427925) (lf 8177087061991438) (lf 34021427925) (lf 34021427925))) (node (node (lf 23264053893) (lf 14182424550424) (lf 23264053893) (lf 23264053893)) (node (lf 27041351) (lf 8458425944022040) (lf 27041351) (lf 27041351)) (node (lf 124611) (lf 16246160021542) (lf 124611) (lf 124611)) (node (lf 17626207213788) (lf 8176266991667248) (lf 17626207213788) (lf 17626207213788)))) (node (node (node (lf 18619911) (lf 208167) (lf 17624996046952) (lf 18619911)) (node (lf 62750379) (lf 17068653080640) (lf 62750379) (lf 62750379)) (node (lf 32132931215) (lf 16518488318016) (lf 32132931215) (lf 32132931215)) (node (lf 16805841485) (lf 34395396104) (lf 16805841485) (lf 16805841485))) (node (node (lf 54337163) (lf 207763) (lf 54337163) (lf 54337163)) (node (lf 8470687271) (lf 30108885088) (lf 8470687271) (lf 8470687271)) (node (lf 60999) (lf 8879680366084150) (lf 60999) (lf 60999)) (node (lf 32409232049) (lf 16378886643724) (lf 32409232049) (lf 32409232049))) (node (node (lf 9857679021583380) (lf 26212376600) (lf 9857679021583380) (lf 9857679021583380)) (node (lf 97951) (lf 7469964983286808) (lf 97951) (lf 97951)) (node (lf 32817757) (lf 28355622920) (lf 32817757) (lf 32817757)) (node (lf 17075645566134) (lf 17624974026772) (lf 17075645566134) (lf 17075645566134))) (node (node (lf 24606232199) (lf 13426109218846) (lf 24606232199) (lf 24606232199)) (node (lf 14112033289) (lf 13766485381150) (lf 14112033289) (lf 14112033289)) (node (lf 61196997) (lf 28366108720) (lf 61196997) (lf 61196997)) (node (lf 34557248193) (lf 16241715607602) (lf 34557248193) (lf 34557248193)))) (node (node (node (lf 18151607897092) (lf 207155) (lf 18151607897092) (lf 18151607897092)) (node (lf 40831582257) (lf 15420862808142) (lf 40831582257) (lf 40831582257)) (node (lf 15192072777) (lf 16521172672596) (lf 15192072777) (lf 15192072777)) (node (lf 34019330733) (lf 6907837511914504) (lf 34019330733) (lf 34019330733))) (node (node (lf 14317311564936) (lf 207209) (lf 14317311564936) (lf 14317311564936)) (node (lf 8668024526163094) (lf 14043238668342) (lf 8668024526163094) (lf 8668024526163094)) (node (lf 102039) (lf 8459666921144374) (lf 102039) (lf 102039)) (node (lf 124531) (lf 16383181627404) (lf 124531) (lf 124531))) (node (node (lf 19662099985430) (lf 25807586880) (lf 19662099985430) (lf 19662099985430)) (node (lf 17618139967664) (lf 14591654406168) (lf 17618139967664) (lf 17618139967664)) (node (lf 114335) (lf 29981968396) (lf 114335) (lf 114335)) (node (lf 34559341241) (lf 8388196248887332) (lf 34559341241) (lf 34559341241))) (node (node (lf 24874666633) (lf 26222874688) (lf 24874666633) (lf 24874666633)) (node (lf 31327621769) (lf 8738252460682270) (lf 31327621769) (lf 31327621769)) (node (lf 61198023) (lf 16246163167282) (lf 61198023) (lf 61198023)) (node (lf 207763) (lf 17623372845112) (lf 207763) (lf 207763))))) (node (node (node (node (lf 75399) (lf 208143) (lf 34422185020) (lf 75399)) (node (lf 61692587) (lf 30109943392) (lf 61692587) (lf 61692587)) (node (lf 14651005453) (lf 8458839066191902) (lf 14651005453) (lf 14651005453)) (node (lf 33481411241) (lf 29985120316) (lf 33481411241) (lf 33481411241))) (node (node (lf 71179) (lf 200005) (lf 71179) (lf 71179)) (node (lf 21035421025298) (lf 13214578409496) (lf 21035421025298) (lf 21035421025298)) (node (lf 8459670569720008) (lf 16518489366592) (lf 8459670569720008) (lf 8459670569720008)) (node (lf 32409243343) (lf 8599298724896776) (lf 32409243343) (lf 32409243343))) (node (node (lf 55915157) (lf 209269) (lf 55915157) (lf 55915157)) (node (lf 65368745) (lf 17344189495368) (lf 65368745) (lf 65368745)) (node (lf 65385161) (lf 8741143242129472) (lf 65385161) (lf 65385161)) (node (lf 34022484723) (lf 7330463102296078) (lf 34022484723) (lf 34022484723))) (node (node (lf 22051) (lf 33323806755) (lf 22051) (lf 22051)) (node (lf 30791799493) (lf 7895063669542936) (lf 30791799493) (lf 30791799493)) (node (lf 6381115388755739682) (lf 15347303339044) (lf 6381115388755739682) (lf 6381115388755739682)) (node (lf 16807942717) (lf 17623369175082) (lf 16807942717) (lf 16807942717)))) (node (node (node (lf 39129733) (lf 220447) (lf 17624986609732) (lf 39129733)) (node (lf 46487183) (lf 17066889348662) (lf 46487183) (lf 46487183)) (node (lf 16247379040964) (lf 13768367050806) (lf 16247379040964) (lf 16247379040964)) (node (lf 65919723) (lf 34421712492) (lf 65919723) (lf 65919723))) (node (node (lf 10611334663) (lf 212309) (lf 10611334663) (lf 10611334663)) (node (lf 48581269) (lf 14589773260830) (lf 48581269) (lf 48581269)) (node (lf 6128138514200037396) (lf 17345807448148) (lf 6128138514200037396) (lf 6128138514200037396)) (node (lf 15194169905) (lf 13491046991884) (lf 15194169905) (lf 15194169905))) (node (node (lf 41758355) (lf 211867) (lf 41758355) (lf 41758355)) (node (lf 42445340733) (lf 16522776993888) (lf 42445340733) (lf 42445340733)) (node (lf 113363) (lf 8741145926484052) (lf 113363) (lf 113363)) (node (lf 8883537143515348) (lf 17623361835022) (lf 8883537143515348) (lf 8883537143515348))) (node (node (lf 45435525) (lf 15415080173592) (lf 45435525) (lf 45435525)) (node (lf 52792967) (lf 8458838260885528) (lf 52792967) (lf 52792967)) (node (lf 28627557) (lf 14526160865322) (lf 28627557) (lf 28627557)) (node (lf 51303214142) (lf 8177091625394224) (lf 51303214142) (lf 51303214142)))) (node (node (node (lf 43848327) (lf 204075) (lf 43848327) (lf 43848327)) (node (lf 62738063) (lf 14183106911304) (lf 62738063) (lf 62738063)) (node (lf 8389164252630158) (lf 14595416696904) (lf 8389164252630158) (lf 8389164252630158)) (node (lf 12815647716460620) (lf 6905913366551560) (lf 12815647716460620) (lf 12815647716460620))) (node (node (lf 54345359) (lf 217441) (lf 54345359) (lf 54345359)) (node (lf 15986880039) (lf 24472789046) (lf 15986880039) (lf 15986880039)) (node (lf 111315) (lf 8739492632498230) (lf 111315) (lf 111315)) (node (lf 34557254353) (lf 16242520911884) (lf 34557254353) (lf 34557254353))) (node (node (lf 40185481) (lf 44113987) (lf 40185481) (lf 40185481)) (node (lf 8740698673) (lf 8877339877325848) (lf 8740698673) (lf 8740698673)) (node (lf 59095765) (lf 15352396292104) (lf 59095765) (lf 59095765)) (node (lf 13237654830239832) (lf 7330466055086116) (lf 13237654830239832) (lf 13237654830239832))) (node (node (lf 60640903) (lf 14594742986782) (lf 60640903) (lf 60640903)) (node (lf 5911824443228325896) (lf 12530071661598) (lf 5911824443228325896) (lf 5911824443228325896)) (node (lf 62245541) (lf 15350796159024) (lf 62245541) (lf 62245541)) (node (lf 17694791418048) (lf 34408003640) (lf 17694791418048) (lf 17694791418048)))) (node (node (node (lf 22720877191) (lf 220471) (lf 22720877191) (lf 22720877191)) (node (lf 63267501) (lf 15421668114516) (lf 63267501) (lf 63267501)) (node (lf 28105874065) (lf 17347417012320) (lf 28105874065) (lf 28105874065)) (node (lf 8882986311862444) (lf 8174887233413128) (lf 8882986311862444) (lf 8882986311862444))) (node (node (lf 47000211) (lf 204141) (lf 47000211) (lf 47000211)) (node (lf 8739122713) (lf 16517139849270) (lf 8739122713) (lf 8739122713)) (node (lf 25473621) (lf 8882978900992054) (lf 25473621) (lf 25473621)) (node (lf 6669628066400871474) (lf 34421659660) (lf 6669628066400871474) (lf 6669628066400871474))) (node (node (lf 15281266961550) (lf 26881331267) (lf 15281266961550) (lf 15281266961550)) (node (lf 38467) (lf 6767926803721240) (lf 38467) (lf 38467)) (node (lf 47270115416) (lf 32807643148) (lf 47270115416) (lf 47270115416)) (node (lf 9024343486083256) (lf 17623904475172) (lf 9024343486083256) (lf 9024343486083256))) (node (node (lf 31321318057) (lf 30108860451) (lf 31321318057) (lf 31321318057)) (node (lf 8177095005538440) (lf 7472302250819614) (lf 8177095005538440) (lf 8177095005538440)) (node (lf 60657319) (lf 29978818616) (lf 60657319) (lf 60657319)) (node (lf 222127) (lf 16243326221372) (lf 222127) (lf 222127)))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1b6e1a240645bb10ba17274385ae7489d160ce8bd616e8f3a3cf9d367508bbe3708cfe31a8c8673c8492730815285385bf4278fd642d842916ec42e85c9d0e2f58eba2e0887e7348d0e305878e4118e3a48b8fce10ba1727438eba2e0887e7348bd63438c161e3904638e923a3f9914630385be16e85ae38386da2a888427494aa31c080922f28755210c87e734878e411842e85c9d0e3ae8b823839ab66ae86f61c380761ea87921cb89ba464919a4008ffa46c92862a8910237d9d362108af665f9d423e4997537dd1ce3558bd62e0833a2ef8d0231a8b3e37d8f7d440c42e65e4aa3267899a2a88ad22af8a2e2be9a911b6c87e734882e1b69d261bd80761cb46db10ba17274385ae748887e6ae87020248bca1d68ace2658a2e2898d5675086da3f0504725c89767498f571c080922f28759343c42e85c887e73491e24798fce3f5909a411910e7459ca219f80667438bd60ce85fe08480120e5480b73a833a21f9cd210ba1727438d0e0fa9d322e08eba2f5880a25c897674987020248bca1d6878e3058f56478480b73a8d0e0fa9d322f5842e85c9d0e3ae8b82383887e7349aba8679d261c080922f2880a3038c16355878e1d687562b3899628b8a2665b860e4408fd648c8e3a3ce9d421ba8fc565bcd5673a9d322f59d0e3ae8b820ce86b67508fc63ce996e38e480b0ce91e24798fce3f5909a411880a000a1ad867cd0e0fa9d322f5842e85c9d0e3ae8b820ce887e73480768678d5630391e24798fce3f5909a411880a86bc012085619f21f9cd201d8d0e0fa9d322f5842e85c9d0e3ae833a3d5a19d869ca2e266619f1bd8b8244e91e248b872e3038e3a20b8caa3cea1ad343c87e734842e85c9d0e85a9d261bd8b9a01d89763439d323ae8bd68678e3a3cea1a64268fce44e91e21cb8c0e20b8d5632aa1af3419d35869cbd6414c33a0e44fef3fb9051867cbd60ce996f48b8f573f3909a0e44d0f21f9cd210ba16a74989762e6a19e7428e0e2ec9ca265b9d4286a8f568699cf23ce814a343882e86161ab7289d266ae9d3621c884a6578ad626761a710ba16a749887e73489762eca19e7429ca265b9d422e6833a3d59cf2052a18620b8d022d58c6a3158eb238e842a48ba1a349790b13d5cc8633f8f560b7596f7459ca27498e0e36e8dce74d88723cf884a65b995e2b58f6d867c33a21f9cd210ba17274381f637e85aa15190de3f3913a48ba19e85a9d261bd8b9a01d897638c872a3ac8eba1e39d327508dce318619f10ba17274385aa0ce8dfa21f9cd207d85464388fd642783ea74c8bd60e4487f10ba1727438346022887e74d8bbe0e183c60fa85721629cea74c9d0a74f833a2f585aa37e8392150a197427a18b49890e1856c486748596b0d08012026854616883c121fdca2022842e85c9d0e15c858a7459d0a74f8f3e0d08dfa2e3887e85a83c60fa9cea74c85aa3ae8e2e48b8fce42690de2028012151487f74f9d0a326842e85c9d0e0d19d2621c884a21f83860f183ea73a9d3216a8eba643996a3a885ee2738f0121fc42e0de985d21cc87e2a0887110be15a7498bca1179d367459ca21149cf20df814a31ca18a734842e742857674f8b8e74f8f3e73480660528c726aea19632e816e866d20240ad1ae40a61971c0882e1d5875e864ca2a863cad6265442f0198702052833e07d842e42c8fce406904205b821620b89721d7618b31c833e15f85721629d0e7429d3e2e38f3e37e842e42c90ba3f38fde442922e439867638b8602150615b728845273c814a1179d3631c833e212806e10b90b23f3a159861c06e1bd857215d9cd274f897605b872e860d02285fd24245061730f8a16a749a172014808a73485661609d0a74f834207d8dfa25da17b085a16e4106177052816d85cc3e285a9d260d1838615f85661608b7a2ef9cd27429d3e7459d3607d89760d08dfa3cf8e3648ba16f3f390de152616b0d180922f28385859d1fa858d242422615f2e580720d9615b406816d475cfde4758b3d855ccb642c925e47d61532f38c0d341cd062d18d0d853c33e02a8395751d27e41b5d2b180860a5b15ca774a9d462129ca5852c0a22f58395851c37e090859d456c1562a74c674889159318cc662d08c61850cae62588a2627d613f2b988f620588b5841caea84147e31f887ca27d613b3238d5184dc66e84ccf363cc8b75202cbd60e647ff20289c61ff612f1c0898a2f0875d323cc8e3228a9d84aca420b3612746d8c1f49b917d306cc1e2c68c19848d26e46d611f20988c1846c9b63df61172ba877620588f222d61133cba10f10d8669842cae6240a1071dd88bd840c7762b9890222d60ff2b9891a2b08b1583ecf2e3da60f7205886983cd06e49f905983bcf7e83ad07a471928d839cbce31d8d31838ccca33b8b75837c9ea272812220060db28886063b060d71a1a0cd834c9fe2a98afd833c26a0bb60cb74e9d363589cf9831ca162bd60c30cf842582fc3360d860bb82e806a0179c9d82edd7e0159cdd) (ReplayFast.packedGroup 6 0x86e8d561a0875e0de837648d8cbe743842e73e834647f84e673a90ce43483d20e983a212983aa3f58fde74c8dde44391ea85e85a674285767459d3e19d8b823d7617b505804e2dd855a85e61bb32f9d0e1d7842e3218c9274e8dde0f49cea0ce85ae2f7839186ad0ca86a61a71d7837a48d8c8633f8f3a86961ab10b84e273e61a719d9d1585ecf32199616f0ce85aa15052370da875d32ed1fe02a9d2232e83953f4cfd20094cbf48d8cbd854cbbe33f523b4129242444523748d875e0f29cea0ce858215f9d3e7348dfa07d854948dc75e0f29cea0fc9d322f590e23f5909e48bc33a0e4839617080aa74884aa7304cbb2f78cb947fc33a16b83920e38bde02a9d3a12c9cc13d7cf3a33f9d423558d8e36c9d3a74c8eba8544d0f1279ce9202d23249891e51cbc6f62e689761cb475f3439d3e2029d0e3d7875e0229cd23439d3e0249d2625d80522029d0e1599d0a0d081f685e50df49790dd440c6be19c506b0ac8fff3ff90691d7cd0e74f880a743875e3d7cdfa32f475f2029d0e1d78cbf1599d091d7ccbe734834214e81f685b875d32ec4ae74e47cb2a688751d7cd0e74f9d163d79d363cf8b8e32f9cd247d922e38d897225d9d261c08bca1d7882e1f28cba31c9cf13d7ccbe734880a7438d0e74f83462ef8386116856673c9d0a0cf8dfa07d854a44090e649090b932ccc6e2f38cb22cf91f649791cd32fc80a15f9d0d2c9cf5e2a18f6d202cd0e74f83466ae9abe7288cbe2ef880a2c78b222c98b822e69d32749a16a1169cf2052842a42c90ba3f38fde40690e647f9cd215c9d0a1509d4216885aa36c914273a51ff728814a409c066057480b32f8d0e74f9aba7509026024808a7499cd225d91fe74c8db26ae8d0e74f90260229cd20249d2625d880a3ce8cbe02280920df98663418ace26751ff02280923ae837e86951432fc83c231580ce0348ee63b389f5409dca232fa1ba1169cf20cf9d1610b9cfa1b188413f9d0b23f3a1c5202ccbe2ef9ca210b9cfa74586c63439d3e202914286e845a15c9cf2734833e052806619f910a44491163f38fde3f990b248d902610a816e2cd882e38d897225d9d26451c7021d7514332f842e73e9d161b18d0e74f8052024808a7499cd21bd897619f91123f7914248d872a38e878e3ac8eba74c9d4236c8c61202c5fa3439d0a202a1ba0228595202c34232f842e73e9d161b1845a2029cf132fd146024870210b9cfa74586c63439d3e74d8f3e86a83822e38cbe20b875e2a8897228a91fe15c9d0a37ea1ce38d51ff6aea18d32fc42e73e9d161b18d0e74f9d363cfa1aa0e08b8e19f91124458fde3f9923647f8cba32f8b3687b47cb1c08d0e74f9d1674d8f3e2e3842e73e83466ae9abe32e8cbe31a8d5635da0ca74c8be62dd8c563168e9a1f28e0a2a68d5212c88b5451c42e73e9d161b18d0e74f9d363cfa1aa0e08b8e7289d261bd806e212a1de73485727428dfa45187261e3923a3f991fe32f8d5635da0ca74ca1f32f98c5948edd363439d3e10b9cfa74586c63cf911619d51473439d3e7459d363cf8b8e10b9cfa45091463f78fe647e923a32fa1ef38b8d5635da0ca3ac9d3287acbe631561e7451a1e34849239877c84a01b86f63cf8b8e25d867e1cba17e44461ab3439d3e85aa1ba749808a734897686a480b440880a19d61cf48d8fde444867d86ec42e73e9d161b18d0e74f83460e18bb22ef9d3274d8d763cf986e61598763e78de9869d8668699871343dd168738bc610b8d0e116a1ba10b9cfa1609d0e1b18672443a1db3f590ce13961d7407a1d349890cd343c42e73e858a16085767349d0e74286c60d086724428fce4378d0e1699d221a69855873dcf20cf842e73e9d1644090b21608fce743910a872c6c619c61c7406815d870dd3a1309cc1481cff648161bf497909986edd3673e8d5635da0ca74c9d4286dcbe63b68c5586cc39602a9cc186bc82e05b619f3639d41861cfde42851df2cf8ff6477617331c8425856ccfa31fcc7e3208a9d6add09a49790c96a4d0ca13a596f3d49d41440dca2411c14a108500342785bb49890b510bc5ba85685ba10b833e400442f10b85ba85c9d0e7289d161ae84762109cf1400c47673c45bb16e9d15343c1f614f45bb10b9cea16e9d223439cf285c9d0e1ae85ae0ce848211f9d3a7308bde02a839e4268fce3fed10a19c4df73f990e9343c42e85c9d0e16e9d221ae9cea0ce887f72888430528672108880b868910916edcea0ce887e734842e85c9d0e2029d3611e9cf216e80520249ca2749814a2e4884a861816e742901a07d85aa3f390de14f45bb16e9d3e2f19cea0ce887e734842e85c9d0e0d183860fa857674c9d0a2f581f616a853e4388fd64278391202dcea16e9d3e7508bc60ce842e85c9d0e3708f5233f8c6a31e8c8674e9cf22f78492730815202a842a42d8fd6427839e16a857674245bb73a833a10ba172743834620285ae74885ba74c83ea2ec83860149ca211e849673c9d3a31d814a057842a)) (q (ReplayFast.packedGroup 6 0x42990be1369cc21269d3a31d8bde3f244db05480aa86e84310e7c3da742842674f8dfa0e49ce21ba9d220cd847e11d84827309cea74e85c202a8bde150a1960e744270e49ce232e84262de8b962e29d3674c8dba1368456321996e33f44db32e84261ba9d220f69d0a0e49ce273c84da730848a73aa19e17090ba4908b220cd8ff5136c6ea16f83927388cba1098b8a74c8b9674d8176136a12e87645bf32e84262c686ea74883da74283927388336120848e1269cf273a9cc217080aa05485be0e74cbb1ba9d220f69d0a0e49ce20cd8b2a1699cea1708cba74e84821269cf273080aa054839e427926242d842132ec39273883361699cea2ca83da74286ea74885c231d9cf211f9cc202a839e42792624388b3615045a711d848e32f9cf1109c6ea74883da7428392738833610990a217085a673a9d0e11d848e1229cf274e9cc22f3815274c84323b890ba876924274d908a32e50a30e49ce20cd90b274e8482123849a73c9cea73080aa054843242e9242428838d42ccb2e0f69d0a0e49ce20cd8bde73a84761229cf2730815210c90ba4908ff743985410d9c00a0d94fdf0cda171109e1aa0f69d0a0e49ce21ba9d220cd8366420925e42690b21099aba73c9cea11f85c26af9cc13f2cfca0e74cbb0e49ce20cd85868579cd11bac39273883361ba9cea12784ba12d9cf274e9cc2728a2011bac6ea3f79cf11bac3da74284ae74e8bde48b8ff642643db0e49ce20cd83da743835a420925e426a1a673a86ea748a1c273c84aa32e9cc1870c6ea748a1a673a8fdf0d6908249783927388fde87ea1c1869c6ea748835a420925e42c8392738833612784ba12da20673c46eb0d6908649890ce0f69d0e1ba9cfa1b084e148fc4e247fe1d242146eb1ba847a73c83927388486124a1fe73a46eb1ba9d2248f83da74391fe74586ba615612f3b69d4147fc392738833647f9cf28699cea3fda12d869d1fe73c839273883360f59d322e2848e8699d391bac6ea75051ff0d69082497909a47f61db36e8ba62fc83d631551ff0f691fe743523f0f69d0e0e49ce20cd923e8769cf148fc3da7438392738a20a48f9ce9882c39273883361229cc20548422728d0b23fdd25e3fd9ca1881dd3a730a20331d84290d6c39273883360d6523f48f849287fdcc287ec0aa0cda1fa0e58b1a2ca835e86c842987ec336426909e497926242090b60d78b1e10a523f0e49ce20cd9d2216b923e49790820d6e1aa0d661f703189f5445d212445442b054842987bcea2877ca3e3138f01876c45674d9ca22e5806a0d99082497909a47fc47611e9cea47f9d21873cae23d8523f42690b248f619f0e49ce20cda19d86ecb2a0e761b38689081867dca28678421452d1ae452619f052814273c847e73060cb86f90816afc0aa0e7523f10984222ca800e0e743db0e49ce20cd856e74f8b9e15a9cd201c8366420925e42c83da48f9ce90f6c3da6aec48e11d9d3a8719cf148fc56a7348392738833615b9d3e2e780720d99082497909a0f6923e6ae8bde1209d396aec392738833611fa1b148fc39273883368674cb33568cb1450c77e01351031bd89761ca45d70cd815210890ba490908a0d943db440923e73e910217583526ae9abe129849e74e9d22745a1ba355a0ca35a9d327508ba60f69141869cc7610990ba490908a0d7523f73ca1a6420925e42c923e0549cc212f9d3a871cc7683061bb86986be876908548fc39248f9ce1440d1024979082869c392738a1a615b9d3d86ac392738806a72861a70cd8b9e0d7510315a9102745619f84b9cf13f7cbde31d8fdd85ec14205751030e49ce20cd9cfa73480720d6908a490911273aa12e4409cf184bd0b242684261088b2a0038395440c6564409d2148fc33610852373558cf947aca2a27d511f3628c593fdd0820e49ce221fc06a1d7c3360d6467701a842f0cd8b8a0d940d303483c10e9c08e84b43931d7836a74583a673c887e31c9d362ef8c7674e8c6a2cd8b1e1d783920f49d320f29d0e10b9cfa1b1a19e33f9d423ce8f5219d9d3e4478eba38b8f0b3fd923d3becefa2728f0921fc87e7454fd74348fcf49091e921fc75e0de842e73e83920f29d0e1b183d274c83a673c833e10990b23f390ca44284e619d8d5635a8d763ce9d3a74d8c7a33f439321f85660e448430cf86be21043937429cea1d783a673c833e10b887e0fc9d322f5923642d8fd642783921709d228539cc242c8fce4329cfa1309d3a35a84e948ddcea1d7887e0fc9d322f583a673c833e10984222cd800e007839686585493f7c33e42690b20e58fcb00384293d7d262407487f7459d0e10b9cfa1b183a673c833e21f4d0f42ea1868534cbf31d9d390eacfca00943a710b9cfa32f9d0e0e986c674543a70e99d22343833a0e99d2232f9d0e10b9cfa12b84aa7308cba4268fce432910a1398d56869a0c90e9ccbe743a1aa3f3909a0e991fe73a43a70e984a21d783d274c923610b9cfa07b95da1298d6a74e43a7112a1aa3f3909a) (ReplayFast.packedGroup 6 0x89ece863b0461b153861a165517f260917e462926e471924a4a09276864cebe3de8d5a3d058673079249617ca1242dcaae42d50638829061614c96286457a3254871225e50f349f90f15b0d24a3b055930aba27a41651c38489245464d27e46489b9418e1ba41850a314e85c5418d85241e987261586023a2986a28490a25b08652097959261d8aae2bf91c246e91c64949256418a0da0ab8e0e388820661989622b5899e85a859d564d85261a90a25b08ae28a195925e8985641e868661a8fc23cb985e49f906e49ea0ce29c9d31617d07a61c8a123a2924646ca0da2bf8e0e2aa8f6a337985d8a1d85242896c241e987228498563a295925e886868938e0e8369246493927e494906e46ea246833618f258a18d89ed27e41b927a833a25b29c9d0d44dcae624c8a362c5513344d913188fd28a45cd22245c61c33498899742cade337892e21d5abf39d8ad23d8585b1a4a2794f6cf7e84b8afd4f5c53a18185c542cca1a3028ec541ed07a8704ed7153859616482423b5507b88290792bdca0e23b8af541ee23e41e98523a890b227386a639850b341e98523a88af242ca23e6af93d64f68f026168fbe30c8c2261be132742585b88f9abe41e98523a88f0261b985a30a8c3a4f593da3cb9d09886c96a2a75d0b1a9866619a8562742586f42c8f8e61b8ae288f9abe41e98523a88f0256497a242896c20958a16615868e1e388ee8868b0613791b249f906e49e82ee0bd8a7205d8f2e1a98f823da8d122e984d6894cbf2316621b42c8f8e61b8ae288f9abe41e98523a88f023018b0647091c64898d86326a0f941ed8561a2907a618d5925e850b3882a23e6af985642c986a28e8efe3a8a25a61450b36159abe88f8efa3018af289398763c4a2522ab98528868ea246c91ba3bf927e49489c227189fa2918a2e28f906e49e91565b09866616a2865e883321a382563df8f820bd89ae34481768a3986e34988ee61887ba22f871242c628f05d8d128a2986222287ba1c486a6617892e813628b24588bd8a1dabe88f8ea23bf89ce1aa8e618a0cf12743627f26c82a989ecf1283ae0ea83362772b48995884d12644b927e471906e470a2120bb627373a825647282ee41fd13641f626f1538ea21a985e988fc63688f626b17190f749490f5899d1ba898d25241862433a78e9a2dd623f61595925e8a23e1a3a1c241edabe8909d0e49e928e49f91c646c907a8868a5a833625f2b2a22d896dabe8939876894a1c183ae0ea74355930c19591895c22a013624f2b8a24d894dabe3c48aae74ca12e8864ff73fd82ed893cf2e3d8624b449912e49f91c641b91c20bba2472968afd890dabe29c8a56833a1aa8865cd31a29cd274c623f187985186ae1aa41b413b04e82ed88ec19e22d62372588ace26562332b782dd88bc962265622b1cc898d886e0d22bf986627e8a162588ad688662272b788fe205886d203c80e21e6223258898d887d1c6470621b5b0a0f308d899504ee0f20ab413704d802a04e62172b18f61447cbe62e9911d884c9aa2bf620f3918e662dd620b0c9959187ec54e19861d3153866586ad27e46c61a72bf91b2745d27e41b927a4385abf39a986674597a287e9abe5b08a463978e6661d93d608c832261aa15e614827a15382ce16380820e15abf6afa1aa615a1fa4f593da87485fe6148ea21538e661a9a1a5874ce6a6198ab674597a20958e0e874985247f8206881c54e0b78a8687fc6a619951ff282895247f61fb74597a239a9866397861e61d9852874e15e870d86a86ec32a56450ff44d90fd86ac63674597a239a98660cb986a4f593da3978e6661da15e61486963a8854e869c66617983ba84c619f28f8c423c1522f48b917d857cf128349d0e84bd1b2848d27e49e5d17745830a6155d3f2b68cde3d95d17745830e61a5d1739a986683491b249f927a39798763c49d1674c985274dcea20a2854e18785e974cce961a28f7d748d1b28345d171a086aa3df8e966145d0f3a586923df5d0b1138b7573aca162bf5ce33df9cd349e927e44986c908bd1b62bf421f08b821e0135cc31dd8805728d26e49a515345f926e4545abf3979875460d2524605abb25489fe260996f849a0d148bd26e4a051ff26082ae43ad17e49b905d438e11a0bb50b73d18afe848926942cc8fe6174e6315385e9323c9623988c8e2dd50a30c69591426ce3e3958b75422d1c641e50673b0901f47091c64954ff71b28fcb41b927e4494ef33c48f453b5cbb20e14cbf28b8efd0d8c07a0d84cbb28a8ad62644bff2b3873226446eb1828a220ac45a73c48f81136c0ee426925e40140d30d28bfe034442710f8b750f6d2560d9d1c6419435b0d686ea748836673e86be745439f2e98c550d6c36673e84e247f83590e4d262407a1790d9c3da742842674f8dfa0e49ce22e783360e79cf21369cea12285a6730815210c90ba490908a439836615245bf3b58ef227d44db0e79cf20f69d0a1099d3e37e839273886ea7488336170854243a9212))) (q (q (ReplayFast.packedGroup 6 0x25e8d060ea871e72991e23055d9b508941a20b892223f992a64c87668c9817e05e83aa40690ca05884e272640df5b98a16418942250699362a9a0c646c91b63079d9a64ba3528d5992a03780e21c4897e0a8820a18f9e528a29db58d5d16e418893a2428a3e313880264f99321d888128706353418863e8d3841a3138bae1d3634f0de83764515d9b5b98aa683191be48791b630791b245b9d46285825620b8ade24888fe24b992a64c993e03780e21d9a32605e9d9a25f870e1eb8d262035d9b41896e6508941a0a8820a0ea863e40690ca05884e2766526349889960d6d6e60ca993a28583065f08256418942250699362a9a0c646e915689882aa081820a083a23264b835a071810a047875264a87121ef9dde798876b1daa28b85e814285ccfda4085abb40a8171498c32a64e83065f08996498526f3a88f01498d6e6285906264d8aa683191b246d9d4645b8c1e498992a49b992e1c4897e25e82060a88e0e18f9fc665acaa2167526f5b9926264a80e203780da095906220b926e25f870e1e5a22664ca32605d850607b526f5b98256418942250682a2082863e76e81724088fda0b581420ba526303696e60959062508941a1e38a3e313a32220187fe64c87621c3a32625f817a05f925f016820a03b8fd240252531dd87f5493c07e0218991490c0c227d52332af8b1548ace0e3268f41488c51637752170a0804d484ccaa2134c8f3908c8d1cfc9621cf520b0d2996947ccaa66ae51db2baa2890d8cba20d8442b0ce8429411c33e41151c70cfa1710e3c33a0e345470d08545150c342150454b0d0854914fc34214f43970ce8395108c33e10844330cf84311c9c6f61c9472b1bd8729261c952261435f0cd835d260c952260497b2548979465d1c6465515f471915d3f6d2423f6504b4909049403d24240351a349891a13f4d2623f451d3498923144fd26244f510f498910d421d262421516b488916937fd25237f519b4949199473d252493519f49b919d459d26e4595123448921546bd12247c514f448914d40ed1ae40e501346b9011441d212441504f484904d2cfd25e2cf43ab49783a946ad25e4825033497903137fd22a37f4b3f4738b3d469d1da2cf51a34748b3d29dd1aa29d519f4698a7526ed1a226e519b46689b9465d19e26e4ff346589b9009cff20094fe33f880253f6cfda009634b2f5839b0ce839988aca2a2b3a229836ce8a83662d3291a2d132ec96232e472f01d872d880c33e88061ef18aa1ed847caea847474f1c0874d1d6c7021d64e0b25a8e09080c96e08043870d183850f0c34a0f04b172b98b15267c96226749932588991266c962266482b1c288291d4c7021d447571c0875522dcaea22d48bb2ba88b922ccaea22c48bf2ba88bd230caea23063471aa986183fca3683f631f8c7993d8d0ca3e3108f010bfcaee0bf633f64d899728b89958cecae228f8e5e3bf8efa3d88e9e30ea2e5265cad6258824a265633708182dd8ccc7121ef632f64f9946750892264b8d0632a9d518cac8ea32aa0958c9c2ea29b889d8c8c77624288058c7c8de8b181a264c499739a89958c6ca160aca2668314f5b8b98f5a1d56317205887541ad06a472631328f8f8e3108ef53dbcf8e2b88e5e8a68f623dba2e58c3d1c23b0630b3889936258a3092d6cbaa39f8b5a315630b2b58e0e09289958c1c25e17362872b58962092a2853dbccd239c8f6d8c0caea1dd89f58bfcc061fd518b46292758becbb2316626f190827a89b62f745487b98bcd26a3d162ef09582ed8b3c8d68b362eb081a22d8b9cf2a3c98b7514dc1ea14d515749491558b8cb764268e9a3bd62df334a2dd8aacac68aa62df3308b758b6c8ca658527f3b1924649ed27e49e8f7d439d24243962d789882a5869e1a626a89a683b62d33a8862e3c1480f360889a326880d88ecaee1dd890a88e60f33a28ec5263ca3283c497f254897d1cfc98e88a873e34062cf1d987c141bd06e49f92463b1627728ba2758b2c7121ee62c723a88ee237992e64aa11664c62b3164a2b21654feb00991ae3fa60f339da0f18b0c2560ab62bf1a4a0cd8aec6a687462b7254820626062b30228385462d1c6462516f49f916d8abcf2e3978f610adcbe635442a70ad89aa0a962ab3e691358a9e1224866277258a27588ac96288a4bff2588bfd487d22248762a327389f23bf4f5b3378f598a6ce9e3088ef589dce5a89d625744986cd83cc9622b4a0f1882cf8e74f61bb241a10549ae29a49a43db28883d9418e1ba41858776198ec1418e20a418587312985e161ac242013424f093a255618caee0a282fd615c9ee27a85e941ecf9e14486ed418e2a261a9856418868e618506341e98723a18a1241893da87498758a8c6a641853db2ab8f124f6629f29c8f7d45fcab645f43db0ab83da3b0629b49b9249179c66211d85e317889f2179517f3c48e862548a06388917d83be0ee0bb62971a5a1d33cba1d18a4ca86199628f2548e22260628739d89953f2c2ee3f286cd) (ReplayFast.packedGroup 6 0xb364132f29145903d17246f55c32339905037c0de0c695c1902e12245b8f123498f7a26b88a5901c0be10364032a68f698ffd1724a28f858fed87626063f74628f418fcc25e3a591964a38f7989fcd4622c50eb226a23e3de47c743a89811f0c7c61f0897689f63ef2b89fe18faca9a21e63e70ec8eaa30063e302181298f3cf2e8f363df02d81298f0cf123a1a3c18f6d28609791998f5c63e3c163d38b98a9d8f3cf663d88a9e2ed8c8234062b7383a2b58f2cf123de63c726d8ec18f0cd263de63bf27a8f058eeccde1f29d3d155cea61558e098edca6a3de62ff1c3a2fd8ecdd46848a25b896a2bd8ebca268a1523328992318eacb7634dc82234d88b18e9cd362dd63a33c4a39f3a18f798e6c6a68135d0f74391c28364ff325488061ff87621c38ff230789798e5c7c6454d15225e42830a0a32d323c6923239d0d037c0de57063932858c0a1f187c226c89ae0aa89763af638f3a18f7d8e2c70e21c62eb383a2e983cc60683c633f1dd88b58c8ca2a8a1630b8a6a2e63d862c71c4993d651c81e21b594309786060ac593b3a193d964dcc0e64cd1a2479592f021875164acbb633f56e72068a9d485c28e4854c8f4a3908a0bd40df0ca80dd1daca3a3e98b151d2ca3a3e48b15037c0de64e874a64b88e264a88c6418811e3238c4a23399321da99425b98a161ff870e8c88a2a64d993e651992e2aa8afe2b891b630794278cd897d1d2c0de64ea2c664a88d664c8c8e1da99425b988c61d2541f35188b91d2c816285941e5098ade88988761c38c9a33799462ab993e2bf993646d874a728a33e22d89c68c2a3873c48f418cfc19a064804e8c7c22a0b762c74188c8e14c876a650993a03788c65b9811e31287fe1c3873264d8aa6285993e6518cde3778d1283491b246d8e868488c1e3de897a2b68f0e849ce0e3da593f2a98e2283492638498979323d93a8c780dd1dad93a03788c64188c8e64f8c4614c876a6518f8e37a8cde64b88e2233992a8e19931323c8ee237992a64c811e498476b64e8aae5b98a1603788c6418876a64c8c8e8b1993e311a38664a88e264b88168cf80da07188ba3448f122bf91b246ea1228988f7a26d82a98cfd93a2ab876a64c80de418a2c664f906214c80de23181a207b62c78b188ee071992a498ca3e313a321323caea03788c6418941e5098206498993e311a38664a88e264b88162b7a2268cf8876071810a33588b622e875a2718782323a2358cfc8164188c468e1853203788c62b7a22621d8cd68cf906225c875a0dd863e10663870478a3e8c8526303788ea8df992d1dad6e628580de231906223588ce64a992e047876a498870e64da37e8e0c97e08bcc1e08b637f081a2318dec71225f884e45a91858ddc97e30791b62be62f72ac87128bd897d09fc27e01363731a0a36f3a1a36b3c48f7d8d9ca3e3139e5379488018d7cc063c0632f1548201619cbc21d556c3619897947fca0a3888ab626091fe30789b65b05fb7204889d7a6caa63889d9b2bea126260596b09f82015f0d96a26754233fa91a5506cec61e7919143ad0ea0aa4d1b7ed8ebd037c0de8d59935327ce0e8364b3f4739e9a7b4870e383899d0d6c3aa41040df0d681ea07896e60c197c2095832a64e80de6508a222a98afa46c91b646e9d4645b8c1e8988b3e0aa8206082820e766992e8d8993a2a999426518e2225e871264a893a3f1a32d2cfd6e60379942288832a64e8aa62be91be48791b630791b2254835a0c197c20959422506a35e0a8897e26080623ad8e163898eba46480a61e5992a03b893a2428922401993e64c992e1db8b3e3278d1a360635f5b980de6508a220ca993a2a98afa46ea26247383065f082560ab82068d7a3632b882dd8d7d6e66508a226518e2289e635b388a0d90d6c35a8d5cad67f8c24a0b75fb726b87b97b4cc0a3b25e9b45591ce30287ba26b8ec5641c812226435b5b983065f082560ca993a0379942288906264d835a2548aa60368afa46c91b646e8c1e473a2628d59fb625f89820ab870e0188e223ad860646499061d880a61e580ee64a900a1ff87fa421910e27289ce1d7867e7b49e9a15c83d217b5fb703699362a996e628890620a8805a7ed8e0e25e870e7f8992a1eb8ec97f8c7fe3018ec97edc20664d9fe238889767f19fb6167867e8d3911a20b902a05c9db98d5d6e60379942288832a64e99362a98afa46ea26247391b2254835a0c197c2095906217e82ae18599063a29192029a3561e78ec58d5c05a41880ee402901244390d619c84e21419f558d4c3a28a2c54e1785e5327a8f01729c08e1d55c9f3268875498c7321da51e31a08d230e885e11dacc4e1ff40df41896e6508941a0c1832a5f0993a0958a1649881d607881ea26599360378aa6831a31a46c91b646e85fa751916e307915689882aa082820e766992e8d48d2264a87127279cbe1da87bd348d92e3ac9422506878e24e890a28f8c4e200993e64c89ea1d888123c0a3262268e0e397817e05e8d22)) (q (ReplayFast.packedGroup 6 0x8364a6b29a88998bae2ea0ab65932a18669963c436119658b3c48ec24708f79961c8260134bff28a8bfd3fbc18e065804d257c8e22ab8a168c682ae016879e1eb9192297895e2138ca24698fee085658346b909595fc78606688b595ecb8a82fa0ca0e56547047a54595dce964f6422f2a9822d95cce9617150674198afd95bc43611a656b30480ee959d01247b656322b8945957c812228655b3388f65955c43619865533cb866509fc28609f61c323988121d9a1c161dce2261d654f03687f961dd87625e654b8589021951cc4a24e87fd07ec1fa0a4653b284a53904ec25604e6543023914594fca562bf612f84b8af994eca06288977994dcab226065332fb8bea27d652f2a98981949e52a9498a122888a1a5cf652b27f8a0a280973d949d7822859a7d929cbaa929652323c886d947c33e0d864d73a5a4d62be637b2aca379946c25e0ab65173a1a4e5944c71225f518b4628ef18c3cf128c38f7d943cec24078af9942ce228fe650728891ce8988ec626d82ad940c15210864ff2968a5683b64fb1a6a10d93dc43611864f310d866d93bc51a11c64eb43f9291939ca063888ab68fe626b3a5a26a4a145bb16e90cd938c7762418805937c68609aa24a1b264db24881ed923e48e2bf4cbb1d0824632e63bb22f89c62c5543f50f87f5867d20632d49272b189268ee46231888ea286764d749e91b121acada3378869934ce223b064cf28f8c421fd64cb24b81ed92fca028de647f3faa47d929cba62c9649b06f88c1925c696398647f34591a5854cc868544e633a88622398854e3c085e216585920228bb20f483850c5c0de0cb831591ec90e3518de591bca822c5431703783168a5a46d91cc6121a8907991be49691c646b834a3938ec91b165fc8fa22e597b2b8a2ad5f4c69a199543f0219145292c70a2a7431791ea47e0c580de5f4944650f8696153861292f8a495f4c0de91a80de0c995e22a980de83491b6307a46e388898208180de292c696184854e19985961638f322f18e7d0c5c0de0c283165bb96f25be969a85796e10c5e47e037830a0c5997666297ce64699863c48e22743431791f80de0c2a47a292997a5f297d60c5825e5f4597b91f80de0c9a47a8e4997e65e99163a2a4a58e4e39203757d32a98952037a0d246c91b646ea1225f49ca24738e2264f8e863c48f7a3bc91923af8bda19c8b861e48c123f3911191fc0de292a47a926a47d930c70e21b64873ea8622921649b18883265768faa921c512921647f037a47e926a4c1867cfaa86764c718d86ed930d97e65d99163a5a4a71a493d9926c0de0c9a391922c512920c69a1bb639391c95e2857a4817b4caa62be4a4b037832e0378a4a91c4ed730ba2e5292c0de9298a49329cf968ab4c3f30f8ef9292ca4a91c80dd292c0de3298ed6292a49a1888e613b5c0de3b5a48a037a46a037a47a329832683491b646e8c1e47391568988aa657895c638888ee2609ed20a8a39192fc6621788226090a4ab11293d70ed804d3b5ced692652cb1a58f47153a2920b74ed73b580dd179c6121794ed70c992ca4b4a46e1888ea21a5854e19985e23cd83a20eea20e3b58f01329c0de3d18ca692996f24f5991a1848e614f5d3d6927c6d21b9a49d329c0de91ca47a3d180de0c98a3e1e38ca5398c9ce27286963984ca7037a46a578a46e8348e223c48ca646d649b92580dd8cece2286457d35f499213d1cf46037a49a92a96f24f5a29664653d70c297ce0958ae250f94463a586923cba4b64f58f62383a33a661a4bb8369d0e4918a72751a2bd4f5cf2e1b78f9619993d666164b743e90f6422a4b34a1a25992ae4aa3d164af0e8840d92ac0de929e29692564a30de840d5f4e122751a25a5f4649791aa496748649b926a471927e24e3cb856f15b8665926e46a83491b2184a4978489d4691fa25a920649331e8b75923d01e8364f47037a46a0378f460c995e1179c69615385e61bb61933c48e86864647786087255f4c30a5f461ef1138669172d1ba89891b243c825e0ab82b208180da165841614e838a1724f47037a47a91d80de91ca0d246d878e3d1a46e388a1ed3d1c0de83491b69238f4692061ef3c48ca53d1c0de1e38f123298e0e87ba491329dca23078ab625e89823d18f4201d867232a8ca6444a17e1c964933a88f020c992ca3b5648f857a47d922c32654d64871a886ed920c32656f647f0c9830a559431756f83165ef647b91e96ee285997591eca0a27f96f191dc63241864730c995d591bc326577646b0c995d1919cc463be64632ee8755917c26a8a08e964669285916c70e21e64578878afd914d1de0278025913c77622c6417473915634641070418276905644b2f08759911c76664164432918c461938f0590fcaa627f88e21c4a37590ecc461938ef908bc22e26064372b7a226205a4331d68bba21d642f0bfa42b06981b2013541f23e881650763eb8fa8f6983dc8fa83d642735191d9908ce968da641f30f8b75906ce0e8936417291864e) (ReplayFast.packedGroup 6 0x5a5539f2a289de2b98aee29e89c23408b761c094024e793fa4faa5da2008aa694aa5a16bae65618590616b8c06a9c35ab33708a7a0b7857e6d59b0629e9ab216182dd6ace7167234dc3370a7329ae5aab40390b9505c8d697b4edb2ec9415370cdc270c81761ada6566b881423b69aea0d18bbe6aa9ab26d3a67a36c9bd29ada64e6f685726e8a2b237e83d26d89b4a6bc5b4f2efa6b29958a7a6f29b4e07880826f1838604782de9b6858a1d69bda6d99bbd6acdaaa05d9c323708eda2ef9ae205086b69aca65629e86c66ac9c426d381e20209c3e0e1811e0b7a6da162875a7169c3a6d9cb8220e87a298c5b4f9ac89e22b989c207ba64e36f858a3c08fc16acdaaa1b1817670c8dc23b68bbe0d186b6995a67a36c9bd29ad9c5a5059ab2027a64e15ca2b26fa83d237e9b6a99c9b4b427a18a85b5aab05d9c323708eda2ef9ae21ada6b29958ae66d29b4e99e8db26f48fc25059ae2050817699581ee6aa809e4188aea2b983d23139b6624fa67220b9c0b4279bab3d781656d3dbaa2ef81762788ae62709c126d381ee36f8fc29ad8f016d3c1e20209c0e0e18d7e0f3a60e6d95b4b9aca656014805601b83866aa9c0a047a6da1d65aeb3709ae26baa0ca6d25aeb3709ae26ba9b4e832c06a9c9887d6bac1421b19b4601aa6c221f4edb6b886b68328ed96b8dae26b686c66ba60cb9a4a6b2995a0ca3728bb207b94170fd9415832ca7a9928a8e2788ae629e89c23daa6a1505c0820e14edb1ada6929aca6569d081e23b6854e195941612e8dde0f7c3de9bd54171339062366840d3b6c6b69aca6569a4a742078858e089858e01f85921ada6929958a8e19b834e9d19bd23778eda12786a6112a0ca41880fe013944a18094159d1ca8e12b866d9d0c1ee372841a4184dc370c81761ad8a8e9d08dc211e866d370e6b207a81de2a389de2788ae62798a7a27083520b78242089857a3da8dc23f08f0212180d62e98a8a27789c211e8506056804e2d787021fe8c599d0c6b62b98fbe1ad85169ac5c339cc9c036eca7326eddbb670086c670c673f9cf90919ccc6b69cca6b19cfd012039673b03ba73740490919cce65614190619cbcb56340672b14c90619abc43e10ea7069ab83c19c9e54a85e6723015815d9c7c8123c4a5e99c6c7ee04b67172e7a71301a81429c3e6c282f670b071a6b199ee67a366a6919c1cb5e0ef804d9c0cbf20f066ff15c84619bec0be02d84cd9aee6ba71953d710e93d59bdcbf29bcc0be0f066ef31c8431446c67e057902a44666eb31b8cb5839c88a83966e701f812d9b8ca8e29ea5599b7e16221f66db29e9fe1995ca8e93ea6559b5c78e24f60cb6d29b1e6d9887e6ffe0ca6bc5bb36ff9bb21ae9ba993dc4f293d66d329ea6cf15a82dd9b2c4fa93d66c72839a01995e6b213ea65693d66c3952815d9afd02a85e66b329ea6b20b766bb70a86c66f866b72b98f523ef66b32b98aee08c83319abc0422dd5c5740a815d6f4dc566f486c670766ab3c4a1a59a9c0a299c66a33c08fb99a7c5ae414669b42190ce13a669705484310e6c0a20e666932a38ae629e8fbe3f08e5e3da668f1af84e16ffc6be1b09bfd9a2cc7610c668735a8bce304668335b84e96bfc00e03b5af302aa6716bbc0be0135ac702a838d6a6c3360d8875e0d7805e01c8b8a2e79af26bb9a9a6b19afe262a5f199fc0aa0e5667b2f98aea31e8d8a3545ab70039ab599de1860e566732f7839599bcd5697e666b3338b75999cce23f064af185a4ad998c0aa2f58395982c0aa982665710da655997c56619b665b15f82dd995ca8e993a65315c866d993ca7a0b7664b16282dd991cf063bf8c228835ed327f9ed1990d00e434663f46b90ad98ed5a623395a1985c15298584e186ce1b210c45d309a869292d85d198dca3e291813198cc06e98bc726860816198ac05e82f61672e5a6268598cb5986c14a986662701aa0bd988caa21d58086106661f1f78aa1986cc7613aa61716e8431983c0aa983661313aa1d6059660f2f5a60b13a9ab76ad8395981cb1a2ca8cb5980c0ee453901597fc14a10c5a631d988d62275a5f06fa345695da5e69588d66985a5323a88de23b9a51697c8ce2389a5d97ecc7a33e65cb073894d0aec0ba0aea5c997dca2e2b48e5a8884d3f34f878222c63d32b6a3d197cc7ea2eb80861d65e5328f9e5197bca0e2c14cb32df8cb197ac8de349a5ea3de89a626b8afa903889997ad28a4a39172887889a2688af9979cd268708e968ff65e30218bae1fa8755977cc862ef845a34065db078886d975c23626465d31e38c51973cbba2f08b25972c07e04c65c70de8e7216465c35458c0a53165bf0b0812596ed112858a0bd766c9fe76665b7952a0bd96cca522be65af312a4e106dcaaa2be41ab06d81aa01365ab37a88ae37665a7022809226464ff09a8e8a284869293fa5a38e48afd0d6c05a8bb82f629982d60b4809e46682161be83598bad1ce898a2e9967caae2be659b4138215965ca220ab62eb288a2ea)))) (q (q (q (ReplayFast.packedGroup 6 0x8c64d23348830a0c1961d348d7d29cb8d219d2cf122848aaa2bf993e61791b61c88c1e20ca28e48ec2d219c923a084672f0c6961d348d7d268e98065ca8d22692a72e669a6a246ca1223a1a6b29d1c682874672f5f4980668ea6d32848aaa9684d235f4980668e8aaa9b499a620b8d223838e2268b8ad609298ae185a22d348caaa9a891ba46ca6d266991ce8488a123a1a36e3b0868217e854e34898ad9b4ca1296865432eea541454c0be04b48337288c1e2ae8a06388897a20c9151498c8e21c492622be57d35f4a6d1419ce8641957d35f4a72d9d0c8ba2308776253672f0c9967d9c5e1228db57d39c5a72e5f467330daa4ed9cbcf3a3aca7073ec85e588be70688b483320c8f419c5c3269a4670b181a2c19c1ca2a5f057d35f483265a366f72a8899d5f4c31e5f466db0d1858d99ec8e258d62c728ca2c55f4e6d28a5a67a8a58f2e0958e869b699ee181a4b61a485c614e97d19b6ce869a8a4fe46ca1229ac86823cb866a10d991d1cfca2a1cf66d30c995859adcae20928e765f066b362f8f7d9a8caaa73a669393f95fd99ed78a93f9711996e2c2995e26673a4ecb3888ec9993cf6a9778591483ca362409cc1468d1a248365db751a12297664f33cba4f1738c68e3fd8a727385593097959149ec6a68444fcb3a1868e1b38fca4498a7249e65db1a3a5d78e38a728bb65c380e8b1280665bf7d18b127d4658b751a1220bc8a728e365871a9a28994aca221828ec5949c84a7da526b49a8f41933c8e6582641f1c1896627d634f8d384198dec39e2e9a72d8dddb1e28c98668b1426f7f49ff22129dc5080c55a09b82018cfdfd2771883a7f962f720981597fec3520d285ed7a5dffa7a589767f462d723a88d259751532548ab246740fb45487b903dc0f600080f988fcd4691356c33498f8688fa55d3b2cab22818c0a1c496c23b25a9b2819a994eac1ae84753a74e993aa01353cf4f393d201362c708da18d8a1c90a8cf61b7383a1cd85bcd46841614b2ae871261d60f3383a0872b28a26092a22d7a6cab29445d9b3a1a589249cf9a2495c8f283a2c5323c26a3235c5b280a2f56bacc866ba5ad318c9ad1695c34a9c15a536949a55710cbaa86d5c3f01fa5bd70ecaa67665c332e2835d64fc9fe64f5943288a0f137fca22650495b2568dfd63bcbc263b5c133c49d31651cade65143631aaa1d10cdc3360d85c0f27f8aa68dd474b2b187496facf2e6af4a6b3498a6a3e05bdb3c4868e8695bd322f88ba1e1a5856f2caf623b91be4878d856acc54e0de9ab147ac96247a4e03167858e3808e7d6efcaee3cb8ada2a749931c08ad60928991698c8126985bb7230893d6d8c7021c18b5e2d38a2a6d85bb33978b256e8ca1628294fd6e4cb662d39b5633f9b6b1c0870a2b7892e21b5b572b79b556c7cad66c75b672898abe8885b631fd87fa0478c556c6c9226c65b5f1c09b1d6a6ce226a65b571c0870a21e5b532ba9b2d6d3e0827df8d628215b4b248886d6cfc3e60e15b37970951126dc9b60bb5b2f2b8870a2598f2e2a7486b2319b0a21a9b276c988ce23894bd6c9d4d223594b921ac7021c288696c7ca329755b1b1c087060468a421fe5b0b1c087069335b0728b8ad62645af729189661c18ea209e89f56bac4563405ad30da851a1065acb52487125275ac3182a5956acc5e20eca1321995aa70da85916a7c19220988b56a6cab68fd8981494c90649458f70e886a617c58ef2628759637c4360e0846130bcc2e90758db2f98c8a2dd58cf2849e99174c53a17458bf2958a7289c540341f92923e053eb0c783154e7cd4234e8b75370cfc23d84db362c98a638898b533ac2a699580dd29ec3520d3866d174ce9617449df0cea149270c0be049447b27fa5a10a9c9c211e82a61ada73229ea64e6ed8a8e33a85722774ceb9c2a65641884b61024a7b6c79b261b19b11270c47a0a986b66eca6b20749b1e1ae9b2511ec9c22a38a7a11e49c329ea65a27049df12a866d270c6b60a989c26b09aca6a684aa13090826b49af6868a1c5270c9de01a8a7a270875e4209092437902a05782de9b4801e1619b1a6cb89e737e8549270c06a1d7908286fa1a212a84c212d90466d79b92270a6a66a949df6c284aa13084b66cf9b526cd904642ea186270a6a66a749c32b98aee0b181c60cc42a71ada6562b98dc26ac82a63ee863e41842a76ac8dc205d86b62a38a7a0a9847b0b7856a19942a79ac868217ea6562a38a8a27789e22b98a7a270a2860b7831a081858615a857e09082263828f6a3269aea19b834e11e849e12b844a11389e618f8fc236c9d0a36f8cd2300841295087f62dd80da9498cea4e782a689891ba2bfa0d22aa94d54e7caee4d8939293f935933acaea2b994da53194ee53f8812232a379279c5fa2ba89de2788ae627986523ba8f8e300939e2d38cea01380d604080da4fa98de63d988e634a5e663053eb4fa9882622a43e61f53eb2ba93ea63b98da62fa5e663353eb2b98aee2a9a52a834a5a246ea2d6) (ReplayFast.packedGroup 6 0x18c86e66fa4e775e4a4ba67d4d230c99685210c36a118463339da22d0a6c32e0a68842388832659b429b0cb8299146cba296e43db281a28d0a6c8420f6829a146820632a8f12348451b21086b6146a7320c5451b0a68caa3558aba3ce882e3ac8d063ec851a18c9519348da9a63a4b5b2ee8c8233e484309283d91b8cc8633e46d72d58cf90a6c6b60b882991b4c0b604946a33a18f1241e43db0cb83d9149ce8685243db34883da3ce86b60b8882e1618caa0c986d614986e61b486e2554a0b68109faa8168d061a8845a78188427d046a38109eae7fd9f01149c6d61ad82e21618caa34883da3ce882e14986a2167871e82d9ff23888eba82983ea63a471f1178d051a8c6b61bb859e1a8871e82d46a33ce8eb23418bbe0da8cfa97e8b560e792721a88f191c7ce229d398e91b5c6b60b8858632a8d2294e83da3ce882e3ac8e0e2d886d617e86e618c86e22d69fa28298d6a76646d73ac8d223ce882e0f68b6238386b60b8858632a8aba1499ff254686d681592ca1c75553388966d2d8cb629d44d230cb83da1ad82e220b858632a85265548d227aaa03a5f49efe7fdc07219c9112858875d348cf3a2b58d2233e8c8634197d21b884615f4cad6160a6f5554c5261ad82e21618caa2b583da2ae882e88b8e0e5549ff2179a4821b5a0561c7c71e1a4970d1c7c5021c755533ce8d0613d951b1bb86824fee716499a38549cdf527fd8d6a7fb4f1b1c796d5348cbb62ee899d2d8cb4a2d88cf91c7c60662345270f68eb23ce8fb10f6c6b60b88d560a6c32e348829a16185265f4871e0818f1a3a2860609783260f6958d3c6c326563a29655a471f0c98f12081824a55f98ce6a6883664f452708196b21498e8a181825e1c783da612471f1818e8a081a4e60929839149d7e6149a47261245272ae97e65ac8a2208183260928242184983a8a38e22307924a5f385263a18ebe30197b68c6871d161c5869b48f1906dc8ce06d4f1b55485861818a220a68206172c69256445870a68d2216185ca3c6832654e4f1b348829a16185ca3c686121a58226090854e8a58662178939a4e5a4a93c6c6123c6507b49a8ec13c6c6960928226090854e19885e20d38f1a3bcd37692a45cb28482069a891b246ea122898a2c217e85ca3bc8e869ac86820c990793bcca12081a6a246ea2628b085fa1a58226090854e8a58662178a3520d3940a92a45cb28482069a891b63078aaa8a385ca092832657d45cb9a891b63078a122aa82068a391ba898a2c217e86960928226090854e19885e28d4834e4fea4a9161c5865c38696153a75d161cd220a6822609085ca3bc99f63e7a72e161a4893bcc612153a2961a58662178951e546a4a9172c29a09082260928a220818aba1728bda677854e1a5866290185e12f6cf123a18aba0958a222548e228a39a9a45e8c1e4608cae328a122464924a49c8f7a2f68ebe3bc8672444910a3f391aa304876634c64070d394fe92a43db0f68e0e9cb45cb17e86123a1a50a677429b0a6a406172829a348a75a554675f19884365bc675b9d6826a1a4a4b2473a74a8368632383a72e63f675b181826a3a2882e1a4a2823c4928674390f63838e22171853a166832659ba7572b5a6f7614a6f59d4cbb639f64b341ca4b19d2c6063a291ce43da0da1718e0e93bc53a165648f1e188c1901c32656059332b58a9d5f0c43613455530c995515abc43613245cb0a692ca0c995f90a6c29a348993293f8a1217296a62aa88e22bea40620b97c25af8f9e9ad96ae90692615f0e40646d9ca220b97c25a696960da8f123d08c9a93b57c33838e225ab8ad65f0640718c9695172c32628485ca06d88e255c45cb46e91ce8368e0e6508c061818e8a28485ca5585c8f2b5899d64cc29a93f97d20c999328d8958d6b4caaa2bf59332848aaa9238e0e388985255f45cb14b863217257d30c9952d0a6c29a348541b3318b751c7dad20daa40604a429b0a6829f2b582dd0a6c29e0a692ca5f8429b0c9871e0a7952e2aa8a122bf91ba47391b23a1895255ca43e5f4829a0a894190a7c29e0c992ca57d429f0c98a122aa871e4b2a74a2be91ba4738e860a7993217e8ec2383a72e58159334b29c8e64c8f9e9225c8f2848aaa9d28afa46ca1223a1a6b21a0907b41e96050a7ce866339c8e0a7674b23895e91c7d2ca1c753d713593d613464af23396598c6cc4a0daa4ad1c7c3261c759335c68f1b388a7491c7ce862aa8a122bf91b284891ba1e3a31a55a95f64b592de54e8256254919a1c796069ac86823cba72e15bc56e41e471f2aa8a122bf91ba47391b67288e2264f8ebe1c788362f48f423048f163c699318c6d5f68c68aaa2848afe46e91ce46ca12255a960654ea72e9ac8e0e1a08ec217e90799d3c36a0c5672f3e7a24d88fc90688f631b1e398ce0a7caaa388993e1c789520a7a74a5a7429f2848afe46e91ce3af8ec246d9ca20a7919a2f48c12479910e19c8ef15f4ca122aa88e22be91ba898915649887121f087be3ae89b2)) (q (ReplayFast.packedGroup 6 0x491994217e860254e9532153a5c619b920e9938c066face0e3af59431dd890228d954e2818ec23b18e0e301994283e4ea73a1a1229628ea63e150b342c9183180a2ba54e50b33a190b2473953692c927a54e46330ca8d1a149882e8aa8f9a243954248c8a1a1a3954e2ac87128938632383a04625e918292c86a654e553f0a6953e02b4d1b1499c5a6fa4c9728d89022c5467f2a8867e1d54c6725e91863078c664928d1920acc9620a5c5b0ca953e149943e716954d743ccaa4fe5c5b2ae8aca6299282307a3360f659434838bba1fd58a71a3a36d627c54e6a953fb1a393f954fc5260ca953d41fc0da41f5383231a33d496cc0a65045db17689f5450ca26897507f28d877624087f9417c6a67c04ff30da86513b2c70645047c71539259149c5260958aca976905a8cd9ac11a8cf9a956467f2ee8465149c7c614985fa181943e19f832a2f6467f0ca8aca629a3363b245271f18526288943e1a88e860ca878e0958a224bb92e658589523fca26219f919a0ab82b2584877249788d205e907d3fce4b22f6e2ba57946a33a1832a2b296161a896251f1c5262888aca20b905e17e860650f87c63cba2aa68b99a6874854e1a0866e7bfa64e45e8e0e8cda5351f1c60617e943e2b298a61f18bda66b47c72b285fa181943e629854e3a18bda69298b624c8c4a1f18e0e6a980dd1f1cab228d825628893823fc820603687c52f6e3362f6505f149832a50f905e8aa961d496c616165505f28d8aca6278ab24178932692a33647f505f3a189520958a220b78206965905a4178ffe4648c1e496876225fa2fe3b1589f0ca96151a8cab28cda509149d43e2888aca149832a1a89c5a17e860689e82de081a39e6279992874854e03786828fe9aa5716c6a2933825628882de0819616716a596416a2628d45c5b2ac8c0a9449c5a30789ae49290b11a8c2de08186a217e86066298ecb45f96251a8ca225858ab23b29a0e32a8e221a84ecb3b29625149d43e288832a1498606743938208196168e79a066648f9a874a24e1a0a3fb3839efe45ea5358e7cab2288a51245e95e69d19efd743caca50f832a14985fa181a336743627b8ae999d743d8a62f69625629d8a6743999d149c32a50f8a22149961689e9a063e68e868938e0e3b09246473a3537bfa4b21a0a1d2664627b2ac871289e8e0e8938f9a587627b288897a307924a89e631b629a1b71859d0f0e8a585149c32a50f96265858e221498f127439992816c54e03786a69554527288852550fc24a4e0caca0b7537f49190b145dce86738507f349a55e45d917241f928a4dec2ea29ca39d483c9021dd8a3650f920d19fca22473a2623b182b230180da483451b146867d41ecf5e4024cb32138cb21ee4fe37f7912a1b34eab1828a223a1868e41e4ea705d8d128424e1738897a102bc29a38597264e1937e02b97923cb8ea68d5a3625de82422ac8fe217e86025c396d6153a5c66a9866e39384461108b764858eaa0ec85ed3f8cae28d5977a8d8820694e8f2e3aca2ba5c38e8a8fe8e0e86da66683e40af38593824de829a5c98aba5bca35694e977a2548e22816970e3a286021a1826a3b0a3fa61d924601d9d4646482ee0bd80ae0b482d63f8904e084605b388854e3a1868e8db92824a18c1e47383da3b0820617e858e0da96d5478ce8a1808ec13a9ce165bc4e773a9939d385c29a3ac8e762b88e1693ca36215ea0fa999a24d385ce16478868e3a18256646a05792c9fdf18291ce89890f6650a0da6b086ea17185ce37e81f67f75fc327780a21365593952875d478e2ba39dce167f0868e47899f63a2860a0958a2239d9efe47aa4b656492464168dfa07d85ce65086ea7f7c54a86589dd478c29a0b883323859fde10d84fa118836a4784e7b0928e797f0ce16182829a3aca0561a98fba47886167f05fdf50e9fdd815c68e3855f03153a5554ffca860b74e031678bb638051e363f93fe7f74e170a68e1618199a28ae829a385860666898aa17e9a4215391e22aea36e4a08c1e037a3560da9a2a16382060f64e170a6a0568ae99a23a28256288869247aa4b292d95927c081f6473a2621739a2a3b18ec20ac89de385909e8628549815c2560a6882e690a05a6688e8a3c491ea743853a815622f1a499a139ece7a863605b0a69a42288882e1538e868158ec2491a122037a36e1a0a555815ce0e3889a2a092a7561665ff73fa90a97f7c60a0958a223a1868e3c48f7e7bf92864a39246416908a3b086ea0ab8e220d65f431a984d57c0c2562889efe41682ae081829d7bfdd46848a5d57abc90a841477f485877d0a6c31e0a65eab2a488c11b5cb421b55d9b1158d056fac32a557429b0cb829963ae1223e15553024a411546c7521d38aa20218bae1064a774668a7518ce5ce1d3429b0a686321ad869a4b2e1120c551eb92d8692171507b3b09246751a1228a7a2ed348c36a167429b0a68d213c6cd6a7f746330cb824a18c477f1df91e91b9c3460d3846118ccad60a6882e0c99686) (ReplayFast.packedGroup 6 0x19885e23c38a9a88c82060908ef26a6939a92a43b30c986de0c783b28648f2e9cb869a15b61932bc86b60b88d56161a1920958e865959d0e59186960928f45864e4fe57b43b30ec86de74fcf9e3cb9d3d0eccaf20c786b60b886de35585860c983b28644c4b31287f5864cade0958e863558af25a19d0e7f8a5c50ecc3260c786de0958e862bc86b60b88d5616183b2743a0f61a5931e4c886120a0854e96183b6198a23261ac44a61a43b30c993564d386de1a586120ec95b965fc81665f5d0f28493fa46e91ce46d8c1e46c8e229638ebd6ace4721b743b315385e21998ade6ac83b2164a1322eda4b91b7c6de0c9a6922bc8eb27438f3a9c15d0f1b783268a5968d4dec81623ca5392cfca123029fb623b91ba7438b3d1b7c31e0c98eb22bc86de4de8f3a3ec85e6969537b0c786de3aca5ae811869a844a34d1b7c32696c86de8d58a124fe91ba47391b672891b28488aae86446df8d5937a96c83261b78af2971a4fe5a195ee23a92cb96e9c391b7ce0e96c831e0c986b62bc968689386de4b2537b96c8ade4de9fe228493fa46e91ce46d9ca246ca1222ab8326864e192388a5c793f95f54dee0f696c82560c9a5c623b88de93f95f657a95f2834917284591b23448176751a1224de65c796c831e1ad8a122c191b246e91ce971a0da7bf86824b299ea88c820670e65c796c8a122c191ba89891b220b83262bca4fe5a195f6029a5bb081a36196cceb296bcaf28a5a705969e4fe54e6597296a0ed916ccf688c8ade081a45a70364c327a80d51e5cade081a4c225f40a738989520958a128b082aa7038eb601891921e580a69808725963caae28489528a3993e46480762e18bd21e48c121c991e744f91e5956d10e42760f72b79fe10a0c2260a0517320588f291350772058ae233d8f662c9887623ca0f5227d076751917246ca5b222764bb2a68876247a0f72a6a4ba0b74d3723e881634f8aea1dd8d368868cd61cda0f5886cb7684ca21994ecade1cc886d943cade94365132b8a1ce383a50f8cd8981942c4fa8ff64df3018d816fadbea3d864572ee9145684e53a9379a1293f96fd684e2c289891ba915a0d268465075b2860661e64df02b9a15934c05e933cb9682f5f430e89f415c3c602182970d5dec7125de64bb21ea48302398ed915e6a202b537f3a1a5da4df5fb723b8b05495d2467ed9255911d1b297b413b04ea2c2296a65590dc4b2377643386f9a91909d12242b64131d9a5ee46c916e57058d302b98d1901cd128ffc6a65f063fb915912d49fce8649f63c723fa435088c1767ab420308882017ede1228879fb58ebc722508639f3128fc18d4c37e118634f93f96e18cfcec635a8f858bfc3520d38661460e0d646090718aac1a2909627b2bc80ad888cbba2eda22189cc69286d99ad897c36a147847187dc36a96358eb63a91b1727e36e48b994114cc11e312a54614ca34d032c0ca87d5a9b6339a9a2319c9d891caae89c61c32aba659865ca0693446333888631852ca1a852604793f97197ede53e8e356875a1a4fe5815f03222977538de43221b480b38d880a304454b28493fa46e91ce46c90f27518e8a180868609a90fa597a0d61738ec60bd8e120b480aa2f5854a8658395460c2564605d0f081a505722c0ae551524f05d82f11d0cba282f40971d0924e9698095716c8ca91159df284868e3a1825697698be46ca24683b59432ad83d95b0c7326c7553f861a6711dfc7322ff994632e877e09350fb3a2826a17190fa887908a54f565f47892464959d46887953f891a0d54fecaae2bf53272ab8a1294349ab26aa3c54a2ce8a180868609a85ce3b186ce98382f5483c93a37a46332398631461c43696451833a286867f7516b2339fb5099ca12180a4dd02bc0ae0c882653a9c7123a946332ac87123028631348c63a3484ea72818ab225e4e731c499dd393c6a60e8850a1354e17048a5ad186c2321864d1b4ff866d319cfc672247732ee874d18cca1a319426709980ae0a6c2328d84267099829a38586325a1966e59f8aba3889d0d18cc31a02b429b0a6863202b42670a680ae0a58d1a18c8e163938a420c696864c9932a59b8aba3a18f126298a0638892824a1928a4a393fa30788324739172422897a26082d20b58ebe1c3807620d8212301904249483aa59782661dc817e8c94e4f0c69631385c76e02b4d1b0a680ae18c876e3468a1a02b8aba1a3a36e4a08c1e0c68e1659b4d1b0c696851dbcad608d82dd18cc31a586452739c8e4e2dd40af0a680ae54f852618c832a5528d1a2b28e861a38ea6550a2aa55588d25b0817a05f943e460954e2ac88d23498e863e1928a45c99061db89a226c928643d91ce4a091662048ec2383a0fa8ae8c9a54e884e21585ce1c8815e0e590b386190213a9c68e3a1954a3a99556349a3fe8704ea755288ca28688122b28f9a8eb954e2ac87123cba24e383897a3d99186326916a213463334685260ca86325558f2e2b2882e3a1868e50f954e28190b25508ea6))) (q (q (ReplayFast.packedGroup 6 0x29588c62358f7e4d3966a4a3881634f908a0bc817665f8e528e942ef2848e864f691b246e9d46848a58a47391568e38f8605d8ec229c8d1217e82ee65f82ce26c80da1ef88d659a47472848e861a393da5b0963d094c0a60ec8eb22bc82e20cc82523f087461f38d362848e26293a0d27ed977d293c68e2b791b246d91ba8488c1e473a38e3c38a122bc8e762938c0a5df4e271a38e862848e262bfa0d22c18a5a295977e5ce88de3df97664a388168a1908a4934e271a38e8628491b246da1229628c1e3e181763898e778d8a24e0818e0e94b4e275df973a349a1165d94d3767780a52a2ca124fea0d238947cf28499de3a1868e4f68e265e6a0d21f398e91d1c3b23ac8af20948fc22a289620b88af20ec83320298a126778e861a38d362bf8b062968a562318f7e4a3908a0bc817639d9fb6235938e4e2976e2baa226205874622d87828f44e770298a1234d8b06677a3225d088de5cd90765ba4d371a391b2848a38e3c39abd2a2c2520b88af20ec83320298a126778e861a393da5e687ce3e1928e8878b067ed88de477937a5dd47cf3448d262029775094c2e22bc83b20cc80a60988a1234d93fa834a0f63899d0a3378a922a2881624b88722848afe2958a5a8349b6a6778e861a393725d9a0ee8e39416094928e5ce908a1cd82f205d851693687e697c87ce3778e7627d4e27677978534dc2e22bc83b20cc892e0298ade46c91ba4738d367428cde2a6a1222848f6a3838e861a38f863af8d12301922134dd1b284882e22bc83b20cc892e02982623ac8fba6298d3684899de3a1868e9628f8605d8d1265f9776235a39934dc3b22b780a60b88af20cc892e4a2a0f646e91b284891b66da8e26629a1226778e861a3a58a4e58f8634d9f01389ceb22bc83b23eea2620299df2307a1222b7882e28482de08198ee629978694b9c0e1a3a58a389814298c528b43e91df677974943ed1b284898a5415d056582506f3028d81252c87a21c8816252505723b961d1cec62663d40a746080a51b7c3529b640a709882820ec8a122bc82e20cc86de83d80a68348b067ed949a5279a0223188de687a226205877695f9a9e1ce804d293ceb23a18fc26fa40a70ec82620b88af20cc86de83d8a4e46ea26246d8c1e46ca0f63558ade20b8a123ac8af20b78fc2081a31a2a9898225f8e0e1c3a24e889973268988de0294a4f2b7a336262caae46d8c1e284a28e8c6480b06888fe1e6c81622e46df0ec8262284a0f61b793fa2bfa0d22968a565c89a36095a1d23a1868283b46df0ec82620b88af20cc879a83d86de86d98ad1b7c78e46ea26246d8c1e46c882e284892e88c8206090a31a8f18aa61b7898225f870e21c8cde5cc9a2623580a51e6d1b630783b20b88af20cca0f62b78a123ac879a6819a2e0b789222a987961b78fc22a6a512692479b46ea26246d8c1e0b88af20ec83320988a1224ba232081a31a2a986de260897e383870e21c8cde3358ce6683973252ca546153a2c217ea2b11b7caa63078a121b7454b33d8f69099c79a1808a1209a868689286ce099854a3a2880a2bf8b062968d7e41ba0d5202ce8a09a91b246e9d4643c91ce0bd85ce3b1867a02a8bd699d91111e6ca1259786021a190fa37e826a892854a3a2898a2bfa0d22c18a5a293a0d641c91ce4668ec61e68b822f48809262d1b246e9d4643c91ce4a2426393f82610f6c87221d898a90042634e6831a0988ade0ec8a126a6a232081824a47783da70e91b646e8c1e89898ee5c6970a33d90562a988c68e2897d6a6d39a0c682620eca232081824a4779a9a70ee0d26acd9de5c25a9b47791ba89896e263bc2566b043db28483da182a1c1161c5865c651df20b8a1266996fe6678aa683491b246d91ba307a262260897e029870e237a226666505733d8ade9169c3a2a6a12515bcaa625e426393f9a9a15b82620c69d0a2a68cde2b7a3ee3da82de383820667791f25c2457b742881e2a68cde24b88726da8ade8d88f6a02398ee29e822615e804e19b866604084aa3c8c51607b42630b88af20ec83326a6856e2b78cde3cb8f6a383898e0a58a123a1868e4b792d657d8aa683491f246c91b646e9d468488c1e473a38e3e1897a3af8a723c78f222f380762e182ee477826241582116a6e4fe15b8cde2b783b22849a9a24b9d0a21c8a9a8d88f6a081898a383822e6675a9b0ec95e515bcd560ec856e4e6831a8118ade6a683db1528a124fe91b63078aae0b79fe208183da5c25a9b2b7882e5bf826a3a29d0e7f897214e6c2e22bc83b20cc918308ca2313ade4fe579456f0ec856d1b7ce22943456f3558ade20b8a127f882de08185862ab93fa870856e46d860a1818eb6307a50e6674587284858689891ba2bfa0d22969a3646099e9161c2566b0a2c218199ad15bc2562849d0e870860a181999d0eccaf20b886b60c9831e1b78d5616183b2551939a6ac856d4e6c3b20c783269694ef38878b0515bc3260c783b296986968bf8ade0c786120a0854e83d8666) (ReplayFast.packedGroup 6 0x6da892e94b897e1e58e0e1c38a922a6881e206887229e804e3358ce634f80ba03f80c20e1907615a866619b84ae16f8de541dc5923be855e3088b753bccaae19c978285787965c58a9a1d14e6319c907628582562b79fe243e8ef2398a655195cade0b88af21ad83327f88fba44486565e189fe2a9a5a24439719195c2e22bc86b60cc91123ee8cea2b782de09082267f89b6a3bb910e1954eef24b8a0e27f93725ce8d3e3fb8102013881e3b4c44a05646571458aae2b782de09082260819fe26da892e4fe91b246da12230791a694b897e1e58e0e1c38a922a6881e21c8a7a0138cd63398d8e34f8fee03f80be03080ba9be838613586561648ed23bb89f5469e2825c251131ad8af23ee907643e495f416a26275191ba25750fb28582562b79fe23bc90fa443c61e3874ef32b782de08182ae0aa85fa17f8ef143ed05a898a12246ea0d273a99ea2959d3141dca160958ade0b782064fea1c246e85fa17fa2620aa8ef30368ade0b782420899b6a24b851634f8e1e0d2834610293e13b1c0da8d94d3f1458d3d3adc8169234e632ab8aa66a14ca7887908a257dcea296a2ed184ca1609586923a5a5a262fa595140c50219c8ca60c9a362184895e27f8aa6968a2ba5bf46138ae82568d8820683d8f2e2b78e62397a20a83e8c9a3ad8a5a2958aa6184999d3adca160959cea96891b646e91be66799a6307a262487897e8b082aa1c385fa036a22666688de3498d8230187ae7949991398ca1609599aa398a5a1329c5022b782e22bc8332329a29683d86723ad971691a97813adca1609582e22bc83328a5a0f619c8e629689601398ca5a2958aa667986131a48e9683b45031848501203ca2e88d46130c98ade19c82de08186122038e1f1538ade0b78242089905e1a9a5866e4a2fe92a8661203c5fa187972e6938a1687046132b79fe20c986721848ade0b78eb628582067f88e6246ea2628b085fa09082262bc8e1e3ef8e6246f921e46d8c1e46ca12245b9d462b7a25a66b999e6698aae3c4a52e25f8e0e1c38efa8898c0666688de9028d2697a888e2034e1f24b9b6a1458e1d3add732257a15e5bf4e1f2858e1e398e0d24fe9a35387c25646c91ba751a122898a25a0aa94560368d3f3fb81ed184d9aa693a15e68c450338782e22bc8332140869615386663cd8a9a1988612178a2fe0a08ade41783b6112847688c86ee0908fb20138e621c0992a21e450319c8d3e2658502557954e8579539140c67234f899628585020bb4e77038820e0aa42ef4fe82ed140c2e22bc833246c9d46848a25a565850256f84362104e1b3868e2a4694e1f38782e22bc83321a5854e1998f32198861217882828bf8512417a1b60ed844a370a23283d82420138b4e39fa2b1387c2e22bc833219c8e1d389c2560bd4e1f144869a3708d3f556969234f9601384ca164fe4dc33eaa4c534fcaae285a5a134dca124954ca309082dd2cfc256182a2c21ba82f61b2805a02780ee19e910e4024a8b18296d1262dfd21eb9fed256c17a34b942119cc5860a685868ae86722bc83b209985862b880a62848eb22628aaa2bf91b646e8c1e898895a081824a63b9ab239da5363f08e0e83e8ce25b8498b677970119cc67208ca2060ec86720c68eb519cc5860ec80a62bc82e20cc895a09282063cba2ba19c495b8d8858519cd07683491b63078d3e2b88a123ac8af2684a43e94b85fa9418d36383853237045870ec80a619c895a262820608c824a09985861538a8a46ca1221a3a38e3c3a1fd262ca122cf91b208c973262da2727bf495b20c8aae284867208193fa46d8c1e8a383b2256895f08c824a5c8495b28482064fe91ba89883b29c28aae284820646d8c1e8a3824a262999d1c8c36a163467319c8722099895a0c6895e5c6905e5be495f6778671256c83219cc3b219ca20638946731c883b2029831a19c83b2816467393f8d3e2848b3e46e91b6728916646c96fe89891ce25685fa19ca505256ce868488f123de8256514945a2848ec63b08bce3838e1e3888e12667895e6148d3519ccf123a196fe09594525168a128d590762548e224648aae4738a123af8f426178bd23288cae19c80de444836a475858e14e89591c8c7228818af25a1883328490fa4fe47230a7a2060b88af20ec83320298a122cf91b6307829634f8e263bc8f0e41d993e6508e221c8883248e985d41de4fe6674ef33a18a12037a10e1a093d9389e4fe66b4d3f93f999534de4fe6644b3f4fe8afe2aa9a19293c60a2cf4a4b237965926cc81e05647cf2598a49098caae3d242533bc928d029c0a68ae826108de31659640a708d826202982520c68a123a1868e4f682ee1a391b2848a38e3c38747153a1fd0bbe0d259e423709882520c680a608d898e8b18e0e5b08a123a1868e4f682ee58f9fb65a342ef2848e861a393da46e91ce3af82ee302968d0bbe1b66324237094898e094831a02982626c7870e1c0a2c62f08e0e08d8a3209e8a123a1868e4f687460bb8afe2c18a5a)) (q (ReplayFast.packedGroup 6 0x59b8aae57da4223a5928e88793da2c08a1623a954e46096452cfcea21ad8d563ef93224c782ee09e862e8b493762ea854e17b95d22fca136111a20d0bbd67a3c4966e5538a160bb91b28488f82349965a697833127ee2ba04545bf44985be884a122269a29d045d66e02996462aa95f63a58d3659c81165538a1609785fe1848afe55f91b243ca1221718f7e14e8f0e2cf411757d80a65918aaa2b883023b0957e92b88e2099a5a258b967627e8f8e3108f2e3d9a4e249481169154d3757d966e029964623a8aaa34d8a165538ec30c08b028e4957d34dc0a659188ea2aa8ae22be91ba89882de081a5a252c993d029c0a65744cdf1a398c92cfc6ae19942af09786060ab49270c2957d08dc5fe73440a708d8b3e59d892659b80a655f8302553830a3a1966e585997e34d937a3838cdd2cfcf8e64a42373ce9672650967608d966e0cb83220c39616553957e63d907265f860a4df8a227bf91264168b3d08dd672650967633d8ae20298a1208d957e2c1830a0c091ba3b0954d08dc8c6237823565fc68284459433cb8e5e152593f55f8302553592b33d9bb1632c30255f4ec358598ca473860a2888eb23a18ec238398f60c38fc289358f758591ce3a195aa1828a223b08e0e898957e09598ee1a382067f787c657d58cb47396161828a223a18ec238398ca337d6162b88a220a5966e0cc836283e95f6337924e6b49645632cf9a4958cde5918af24c8931e0c3957e02b967628e8f6d62bce662e98ef9343cd0e10a57832e69781617cc729a5579b20d87a61c9578325d91028798e395ddc976440a1e638c57732fc80cd5d9cce621c40cf03483c203389f55d2c7ea52657436ffa0bd00ec45a3b6402f00e802e0495737358a6e95cbcd5e9ba57231b480b60c081c15c5cb9a82f8976966908d5c2cdfa1514b2f0188b2e03b5707054a202061903a43056c300b843a0e1439b16a83995a1d0ae431965f0e5800e10c54b317fa519526cbae317547f1a4a5e547ace9647a547b36e8c6151ddd1e1eba011208c822230546b212a165407e64203d4b2f9cd83350e6e1be437839a2cb85452bdca123028af64078ebd516d45a7e68d667e3545b35b8d6a8235457027945301580ed505cb86277872644f909d4e6c2c6049409728a80954e5dfba16a9fad4e3cea218a98f5228d16e84888a14e2ce223aa537b288860a3b053772918efd4dcccb66ae92014d3c142059528b02f83ce04c45cf3a585cd495cae2294cf2e3d949a313f939e37648a7486922645ba21e2c08b0629489a222648a322988a226ba3b5493d1ba3a1825e1a29fdd48ec0562df884a477c7ae1c951a74709c1144bc68e0bc4eb706e8eb5152cade15242f38489d460bc51132ab8b012d6c9fe94b456f27f856d217c85e2d6510f2809e9943ecd9a71050770d2a6ad3fbc6068ba47c328787c13d2cae28f34f0b2ab9bd93bcca1a9054eef280a3953b2cc2a3bd4e6337988623764cbb1cc8cba2ff8a2a651820608a8eca95382a9387c9c68ef4dc31448dc134fc68e3498655335e2ba5804a4b2c0a0d22924a7b8ec8569009d18200949b708c82dd227c68e74542f30bc82f629ca119207cce62478875206cce610d84fe11a480b46c889e45ba3251e5cc463c14657751a1223e08f8629c89b516fc68e449912e892a122887a53e846457b17e8f0115ad1b22c0450386a8b01094c43613e846904ecf123d240270b88af214086b60cc856a19c857a2b782de0909fe2202802616f868e04e89fe2a9a0d296891b245ba12209445bf8ae910e5e742535c4970634988de3e189ae29a413b2b797865e08e5e83e8cf65bb402728582562b79fe20b7824220282061a3861204e98be25785fa0aa85be0948aa683491f286991b246d82d60b49d468488c1e0bd8f7e3e0897e0278e923a386f62e680621958e2e51a8f0a00945bf8ae8e1d094d9e216f99d23e088de094457b0b88af214086b60cc856a15e8f3a2b782de09082267f88796443880a2ab8f126f68a6e206a15e207480b20581a2202481f5c4a5ea5c1481b4dc977e4dda5ea3fb9766205880b8a1a3c51e5caae3ce8ade0b782067f882562859cea87091b246d91ba17e85fe751a122307a26238782aa2ab868e3c49bda4f68f820bd82d60b48e923a38d12027880a16f91f225f8e2a1bd806219599d651aa47d195cd2634a947650845bf6788d26674457b2ab82e22bc85021ad83322b79fe20b7856a19c857a5e597823c49bda27fa0d229b91b697a8c1e5dc88fe3bc457b2ab8f3a2b782de0819fe20958a1673aa1c246c91b646e85fa17f9d468488c1e8988e1e51e947e0aa99fa679868e3c49bda4f68f8247c897e0bd82d60b48e923a38d1638a8062914456b14082e22bc86b60cc857a0b88af21ad83322b79fe233a86721958e6216f979e5e189fe2a9a0d246d8c1e15a45bf0b88af21ad83321958e6233a8aae2b782de09082267f89b6a24b8eee4fe91b246da1223078ef215a910e469456b1458ade0b782420898206) (ReplayFast.packedGroup 6 0x498c9fe49854ef14d8b662d78d563498d52251a09953ad5024ee94c1534c7021c28ade6d254bf0c9932d525c70200d804a01180424efa5f64f3546f0ca92f11b6c1661b6a6ed50cca0246653bb24e9b091efc7662359a121ef8b8664d536f0c383064cb53170ca93551f3cae62b287cd14dc5360ca931514dda2652593ba53e85364db94ee28593fa46ca122704946e41794314eeda2652582a70a99b2d14dc5360c894ed14dc53653d830219c93b921ac6820d6453714d94fa689949621a946e49ec2a66bd486b1c09b1e53a89fe68994961a2a57514dc5360c093b914dc7026c794ea21a9ed246c9d468489a26525a25a1a3946e09e862e6bd94be1a9927a4e39c0214d9c6952fc62e3e3a2d29ae8dd271d423f39a823d28ccae66cb422f284822d08fca3208f486b21a94f223a88ee53494be6c69315689c3264c55a13283a2cd506ccda50650c744890c5683cb821eb910167fc45264a598b31ca5fd654d9521c0a5f5269d3fa269a369654ca2e65446cf34986cd3d6cf8e3d65893302927d5bdc5fe18096f51e5c30e0cb8796662899a0c8832a62459ef3a2868609aa055624d9ee56f99fe037512b624912967fce8a1a1826a815953567bcac65778f928ab4fe3181825e3a2868a3f8598b8ae8999649c32e03757d70c387970ca956518acea218a87955becea2311862a3c155e308198ed266d062266a1b6649499b578832a66299ee5f599fe18496f908fc23e2665a075fa9d2167fc31a57859fb09aa4b617359ef0c195e167ac68a8ec85fe895479728e8fa61e559e786d9061103c34a0d1840d232c9ea3a6a3a903eca021c488ca1d980f9571d5ca23895c5674cab667459e33a78c223c159d727ca0de04883a684a51df01891dd0a4c042012829290759d32808981672c92221d4f5b2b88a2e97d8e5a89da29a3bd8bae8c482463d6595397d8e5a2b4a5ce8c2594b65288d68b6594b65488ce65259bb89994b1669c18240e90a903cc2a201680f165fd1aa34c510301d91010e6c1f60e65943028a34964fc09a0e543d70f5a251279c1f6279593b2b98fc1585cbd6585592b0209b3d647c086918590727a8ef563dc05620e91dd632c24a9d558af20e9629479d1e630658933a29fdd1cec27a1ce4fef0978fed5fac68e195571374e87ae818567b8dd875159dc24e89d4cdf3379ed159cca06597ce223a1a30d591dbae3cf9bd5294cada33d8a51096c09e09682a908bce2208b49ab18289aa6b0480f39a880d57fcac223d886d4ddcc4e5914ed73a0937509cc2720b3c6ae0bf411304482cd3b1ce0e15b444711197ea0c195fd161ce5e2c9a1ce62b8ed63be44471618ec667b867267e844665e99fd161cec6597844667f8fc2161829a5c4458759799a61a38ec667b895e26599e28348aa646d8c1e624967216180266725673111a36267f4fcb095860a3f24ec70ca95fd25fc24a863444711195fd161c63e08182325c4825616144471119671161ca1625f444716199e20c6971228593fa46ea26246d8c1e2ab98920c197ea095867200999fa672863e111820625fc98290f897e0aa8e0e66e870e3b1444762483065fa867267e863e3ce8026647836a147846211c859e1118bb633e45873ce899667e830616197e959cc32a67b566f28fa301597c32657f565b2b68cf68fa564728f8805477cb86477562f2f78c76597442b86fa1a28538b2a10a43ff0ff8c59585c39698f8c0d57dde7a79987ae73155d37cd87ae73c55ab018a0b955fc67202b554f2e98cf94dfce5e4c8c63e919531f31c814a4c6c16e4a4c6da10c525302fa6e53dfd56e02b960d3bbdaca523427709d9241322c34a0d384cd2fac6aa74d47e32faa5321f8875a28b8c6130be0423aea02d27ec7123bb49272e5a6251b3d16e848990626b8f791a5ce862bd42ef28593d9029c0a658589260459676029961619c82ed045c0a658593224c786360458696153a28a198905e0ee844e883a495045d5f604586ce55346eb23a8b011b3c6ce59b80a6585830a184957d1b3c0a60cb96150bbc32e59b4117029831e58540a71b382ee02995f61a281151b3c2ee9d182ee02989f90d6ca1264e42ef02982ee59c967a3c4966e2ab835a55f8f7e57495f6206a3b2323a5a259191b205d8a0e2c0962e231a16e92b435b0c0954e59e80a659b8aae2858afe46ca1227048f7e57d40a70c3957e4c680a659e868e1b396763a198a60c892864a3954e898908a28882561ba835a6b0476b24387691b3c0a659e830e55f8f7e57da2824a491324a190f63a5826a3c4868e4c8931e32381760c8954e17f86ce17385c6137838a14e95d210d866e1338c8a3cc95aa18f836a30b840d3dfd05e5744f0f09aa4f23b0c53a47a40a7029967634dcf922b1a2ad029cd36029964534dc30e89e957d2cfc6ae8444a4b23d87990bbd67a0bb95f61a28d350bbd66e59e8aae1ad8a4a2cf82ed292c68e55fa34669781765968a4a34988de337c8a246c4b3f59b8302337957e2cf858659d4d37))))) (q (ReplayFast.packedGroup 6 0x1080460c493a60c793ae1409a324f445031a293c2284a5750c4c23e045861a0c49b2e8a58ce90c4ceb21c08b6e2d39b1e39f423f08f811605e8536012803601080464f0935a0c493d214093a653e850631282dd141caae2848afa46ca122153a3728a445032ab8a1253e8afa46e91ce1c0a35a83693be3839a110c4c3123e79a310c4db2e9b893a10bccd2606d423f08f853605e93c24f188de2d981162848b5e3548d267219b2e4f48aae84ba3c108fc17a045823e3ac831e3f0423f14d817a4f181163ac82f23f08fb2349a2966cb935a00d804a01180424e986069279c1d05ecae663a94f20cb93ae04593be2818f3a2db8eb22d38e7e00d804a011804205e965e1a293a641793a105ec0360128046010860218293a61869359045c1160ca823e05e92b508fc1160ca831208f92f10c4c32e045423f0c4823e41792d10c4c1160c4832a4b84313045831228c93150c4c1160c89c124a3908a4a1a2621a1826a4e485361bca2be0bd8a660b5817e08f92964ab899602985fe282a45e52c82b21d9925d08fc32a045c11608f94be529423f045817a4e4823e417944508fd3c251ca3b241689964cb823e2a182de0c682064e19ba252c423f09a94460c684364e1866e17f8ec105ed36e045c1160c18179070c8a215a417b045823e4e4853605e81c20c494de1918d26237870234f9a0646c94d6444a5f653943134e4823e045817a14d81c22d98b5e3548312140832652a45032338aaa2c091b244ba3b205d844650185067d043132d98b5e3548536070831214088ce2aa8b0246c8d3e2338aaa2c091b245ba55e05da3b2517a50a037450334985350c4cb662d78d5207085362338aaa2fa8d260c48b0246c850e228a3b205d94868ff944d0c4caf214d88ce1c087063e588a681ea09a078893e7808a3e212a4de20041c314d8b662d793b64f181c23548bea34993d23e581b5070c04a00d804201181c24e993b614d93c62338bea51242f32d98b5e35441c32d98b5e4f185364ed8d522338bea3499496337817694293a106ddc866cb417b045823e4e4853600d804a01180424ee9b26140862205e93b64ec88121d98a0e14581b646c91b646e916e84891664559a6205d81c24e9a3fe4e841c34ee93b22838aaa4a786f207093ae74c9c123c782f252541c3145869a0c4417b14d939208f81164ee9b2614086220c9817a070948e524945e1d98a0e09a86923a581b646c9d464648a6683341c308f939204593ba6c98d5614d81c219294ba5188aaa29e464b4ee9b2697b91b28ec831a4d842f31c48cb1070c68e34a8d2e1bc8a1618498be3298b0651992a6518928e46c91b646e88122aa87669ac912e22791664558e8e05f82d207087bd05ed3ba35582f2285864a05e8b0646c869e44b41c307080e21ee8716256469f05d8e4d05eca161bc8d2e34a868e62f8b0632991b246d91ba4a3912e2279166455a6b205f817a225889229682d23a393f64fc92a207087be03894221c587b9192c256285948e524876606d91b2751916e8c9817639393ed0bcc2f289b93650bcd3ba49e936a97b868e46c82f214581768ff935d188d3ba192832618894ba5238aaa1448b01188e4121889491192d3ba19245034ee9b2614d8d12140864b4eda4124ec45034ee850252e8d126c98622191c326524462397b85135fa91b1140d3ba6c985360c9899634493ba3558502144916e46c81b67b48a0e53a45133448d567169a0653a4503523949e716a40e7b4411708f81164e444d713fa3fd070d9362e18b7e21341174c2869e4ce81160c2930a14d88ce2aa85024c2869e4ce811614d88ce4ad8faa2aa81c234484d64b88e961a4a0ce29ca48a3e2864a4a392ae887a0c5135c8ce188a4124c041c3144869a010804607083131358faa2d78042922a48619183c1045c536233804601092f20c492b607081164d5911246c92d213fa3b25faa4064b84117233870297d8f8e045a24e38392c90c4c5364bc8aee2338aaa2c091b284883126cb93551a7c5364c2869e4d58beb2aaa71d1a7c5364c288ce2bc870297d811653b869e3e592f11a7cd2668192d22cf92b508fd392520823e00992b508fd48214d870a2599bbe4d5823e4ab8a166a192f24fe91b28488f121a78bea4b897c237093396a1c70a2599bbe08f92ae28593564fe91b284883132fa9c124b8423f4d58aee1c083126bd92f24b88e961a293da27f823e02958eb6cb93d15f0cd263a58f79520c30614d87021c28b662d79b6a5348ade354886e00981d607a88c64f193b21d9a5ee46c916e8488a6a4e886825f0544b3a593ae4f194961a28d2663a9ed14f2e12270453934d2831a4d2832a54583064f29392512905e5205a3333a9b2d520c61252058cf5408e2254954cf38894cd53ec8ce4ad9b6a4ed4c4b081824a63393bd24cc32a1c080361c1804228d8c4a24c94f9689d3c202b94d9684c24a723576724b97652b3cace6d754fb04987f953dce2252754f32898991312c7021c18a3624c8c49) (ReplayFast.packedGroup 4 0xa4ce2202941b70c781b651b94a506dc31e06d817a0b881160a4951e02b94da2b78e86629928647389b63ac83324e19b6a5349b3694a42930c7817a04580ae0c8832a05e82e20458eb253c8aca2b98b6e2d782a64178eae0a4930a2c387021c2886d0a9c1b605e8116513935e4e2943506dc17a04581b60a98a320ec867252943b374f83b255f942d141cce249543b33cba4f90bccac63cb86a106dc31e3cb81b61f3951106dcb662d78d520bc811614d8d2606d8eb264e9b2d0bcc17a04583b21418b662d78d520bc832e54442f30bc8535141c17a0458fa2140c3b252f431f05e867204543133a1919905ec17a0c285020c4817a2bb9b2e54781160c7938628894a6182850651c8e8a143856a53f91a6865456b2bb9b2e54787022b5899e38391a6478450f4e194723a294a6182951e081a4e6143450704583120c785024e194a6182817a2bb9b2e547828a1aaa346141820647f850f09294fd141c50626489ca153866212885f5141ceb200d8b6e2d38e7e153905e86d838616645030c381790c4c17a0c2831205e431f0c081790c4c3122bb81166cb83064d5835a1a292c286d92e10c4c3064bc423f53394c105ec11605e823e0128036)))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(9,53789215),(11,11565311006345),(14,16317833628297),(37,15146926024837),(41,55648340),(43,16265550367),(50,8670640303840903),(51,2273100658525699920039),(52,26757124263),(55,50419776),(60,9293629689696774),(61,35452366857),(62,2093335735418264137),(65,17133872687239),(68,3897595636678731909),(69,54101624),(77,13766483845257),(78,26130206734396),(94,54101534),(106,3735817413582200452),(109,54101696),(112,3876959088057870),(126,6414433838246534),(128,78483),(135,6836921314907270),(136,16383071298063),(139,8606200408596),(141,8392516070937),(143,4547101281371875912),(147,7507624615810182),(148,61954705),(150,9857674859519495),(152,13378667731272252),(153,8328092872223),(155,9023443406199352),(156,41759374),(157,4439367835569164935),(159,6836922120737924),(160,93843),(164,14587889250933),(166,129689),(167,109204),(171,9859951067148820),(173,16524813914830),(174,13766483585673),(179,41757838),(187,8605797743641),(188,34020377261),(191,25543126158),(196,14820947538775062),(197,28499324992),(205,76581413),(214,16808985150),(215,76597285),(216,66416287),(217,219929),(225,15691170269828),(227,39474187782),(228,52751505924),(229,39486770694),(230,13690644608068105),(231,8742248823245992),(233,32936921749),(234,7009925527627107332),(240,15829951401606),(245,8460291593560743),(246,4565961481639795349),(247,31320526473),(255,4331669437106188977),(259,15967660888739),(264,78140938),(265,4367592538999445154),(266,52221988367),(267,39219120644),(268,40024692234),(273,32260022326),(286,6678159584799),(309,16593385773710),(310,20281911675908),(320,15419385901599),(321,34426184365),(324,47407727135),(326,4367612388854276),(329,8918513877615778),(332,4348943173467329169),(335,41084806674),(336,41100536883),(337,21043474884114),(338,17419646114477),(341,33618519735),(347,23380216818244),(350,8777846451449913),(353,4620604801802130082),(361,51303996478),(366,156459),(367,11300861594860575),(370,3100080424628756),(371,10911423485725718),(372,24039410719),(373,6877728742916),(374,2272956331817464852147),(376,13081444705446),(377,67207863),(388,13033553433),(390,64056985),(394,17143555255977),(396,4406376756714057),(405,55460789279),(412,31769119),(413,39219120653),(415,3681987731756766340),(421,4265295674128457),(435,14539544636464717),(436,5921439236297348),(437,17349582638796),(438,3840325012689924),(439,48318100),(440,8882986310277291),(441,46226083),(442,24204447889485),(455,8882986303972005),(456,12668319912596),(457,11406618723912196),(458,11406619797654020),(459,22280833894933),(462,33065620121),(463,2254834587440967422636),(464,39209683460),(465,128183),(466,34022474448),(467,15696548434117),(468,14595962014340),(469,15695473642116),(470,15696547383940),(471,76564996),(474,17143555274959),(475,109209),(476,16315023724741),(479,1163753587777460918382242),(485,59070588),(486,16383207119502),(496,1551520861901215186039304),(497,32797184660),(498,17280321822925),(504,581386839519579392987704452),(511,15970888681608),(514,1667891623627816517250062),(515,33476156052),(518,63281837),(519,8494579525980845),(520,16386830994574),(522,14183645927050),(524,8606200398367),(528,23667758249),(535,17349582624453),(538,25668416097),(540,31730014916),(543,76565005),(556,16383207118022),(557,14321487285390),(558,16383207117966),(559,16383207115918),(560,16383071587470),(562,1178151776705787165770914),(585,39220169229),(588,16591645673112),(594,2217868583338583885968),(598,72393752322609996223789972327428),(599,19323208351257),(606,11970670340647492),(607,64073941),(608,11970670340647444),(609,11970669802981396),(610,4619862286484664329),(611,66431641),(612,56732355),(613,127701),(614,66148476),(615,16797136160916),(616,1211162225437074199763618),(617,26298117571134),(618,6783273794393092628),(620,27559271563),(621,112793),(622,15207769473322006),(624,5922471102452356),(631,39487557129),(633,41101321749),(638,1071787896534285455880),(658,16385488820878),(659,2032983180077932249625),(660,34426165933),(666,6893259586958822462),(669,577218729236978143343638),(670,6678158274079),(674,3680858732066013753),(680,27432946341),(691,28642215577),(701,2183901962205182025),(709,17622442815696),(713,34426185964),(715,4957073052166),(719,66411167),(726,23380216818196),(728,4548371017213782220),(758,17411835199542),(762,8605126663757),(767,28642218644),(774,24755147166280),(775,213845),(779,9023997977327673),(783,9024343213699241),(792,17074703667368),(793,2328765925627339309172),(799,16318115461330),(802,31990040206),(803,16388996622),(805,17622442811081),(807,25871438343705),(808,112773),(809,29493690908185),(814,1324230947668871358722582),(815,9024343486081720),(821,17419351420982),(826,114368),(833,17349582624940),(835,7297966034447),(838,46748820),(840,16790816371348),(845,66450145),(847,28396331237919),(876,4548368743010462272),(893,204595),(895,19257708261896),(896,4548370463685953684),(898,17212950832818),(900,47277457945),(901,8494304916230809),(902,3728498226572526126114),(903,17625667178168),(905,19662099984910),(909,3970641080187719812),(920,4620181838528613040),(924,2069860798902623832630),(925,5047133658358754309),(926,60141781),(937,11971017158466121),(938,8330642996761),(941,31998188167),(945,23397530905156),(946,4620463864878575817),(948,53025931),(949,9024343201886839),(950,31317904009),(955,3826243866034473536),(956,7588327066953617988),(958,17625670340792),(962,8602970766874),(963,17409261989407),(966,2198916021365287972913),(968,16589349264520),(977,49901204),(978,4620604187091769516),(981,28506688165),(982,4566420668942746786),(983,201485),(987,8918789691376802),(991,3681703572411826240),(1010,8323793436185),(1011,203625),(1012,7081983121665035268),(1013,185137),(1014,7154040715702963204),(1015,40025478693),(1016,8323795279897),(1017,40134513668),(1018,7298155903778819076),(1019,7591817206378556953),(1020,4474338967368845976),(1021,1173121464878773270),(1022,101744701),(1023,221977),(1024,153383),(1027,203529),(1028,207625),(1031,40955293705),(1033,35975862794),(1034,207629),(1036,199439),(1038,207631),(1041,78140941),(1042,203541),(1043,204565),(1044,39486778407),(1045,4330505730185798208),(1047,93869),(1048,88232),(1049,4265293525332024),(1050,12426138184068104),(1051,6633563740605292617),(1053,1144918902398055750640772),(1054,137993),(1055,15489718126601),(1057,201509),(1058,219935),(1062,4566420599288202402),(1064,5590769657777778198),(1068,151309),(1069,4406445881995324),(1073,188203),(1079,199475),(1080,13460100299111962),(1081,203571),(1082,2201915943963890758),(1084,211767),(1085,215863),(1086,17693851636392),(1087,222007),(1088,11407790176242197),(1089,204601),(1091,23376050819604),(1093,204605),(1094,4367268376220676),(1095,16455825723560),(1096,208751),(1098,5786883705668383254),(1099,55448976910),(1100,222017),(1101,17624591612105),(1103,201541),(1104,32808217236),(1105,15696548432516),(1106,207685),(1107,208709),(1108,7048441742037636),(1109,215881),(1110,8811378329081483),(1111,219977),(1113,213837),(1114,11758256690334734),(1115,211791),(1116,31998188233),(1117,4261783856496150),(1119,8606204602900),(1120,105113),(1121,58031277),(1122,23450149238844),(1124,14539266403634198),(1125,15102216357055510),(1126,14820741380344854),(1127,14680279306769434),(1128,6615302569379005474),(1130,199535),(1131,208745),(1136,196473),(1137,78174763),(1139,215929),(1140,201589),(1141,7155734524663464994),(1142,8495816743920270),(1143,22279223282185),(1145,22349965480520),(1146,3855685795350),(1148,15594727956),(1151,4406372990988820),(1153,208749),(1154,5520509916798281223),(1155,4620181701088600209),(1156,3064415298216466355268),(1157,6838365632402564),(1159,217969),(1160,8495820645179537),(1162,13386929507988572),(1163,196437),(1164,34418830032),(1165,8882779749193841),(1166,11407241090701833),(1167,76841009),(1168,4439367835568378503),(1171,24274232700441),(1172,7048441743351945),(1174,13237654147853849),(1175,402066423978864471970310),(1176,4088065321900617),(1178,13273114617108572),(1179,8777707397673143),(1180,4620075866645389880),(1183,4300822433266744),(1186,7048372756222596),(1188,36132378122),(1222,3734771896423428),(1223,7500634790404),(1224,17625670345385),(1225,2256065247200976952),(1235,18427024251396),(1244,2021455027325901316),(1245,8775229331034760),(1246,13237654830219801),(1247,17626208527017),(1248,9020692989516344),(1250,4406372993351193),(1251,33468273302),(1252,65111672),(1253,4257884219280223783),(1254,6520673071860868),(1255,8531211577296034),(1258,31998184587),(1266,55464722999),(1267,2327141174671534258206),(1269,576366584977766487712930948),(1270,8605797756990),(1274,28504840256),(1278,47277458008),(1279,128660),(1280,38552525886),(1285,1894190812847936004),(1286,4367980190405057186),(1287,32400841358),(1289,11977817166228036),(1292,7588219380578946070),(1295,115413),(1300,18151608947206),(1301,18151609473545),(1302,9023170136826479),(1306,3948154342099469),(1309,9020686553354812),(1310,8742042119266984),(1311,3981273238629919),(1318,8741766838717096),(1324,9857680237408788),(1340,59091651),(1341,3825926647516031552),(1350,3826243866300866729),(1359,53313555974),(1363,8882986311865036),(1364,28507736741),(1375,31758879),(1380,70535684),(1386,13491064803845),(1392,11759152459979334),(1393,7191378924716625),(1396,1921998196476869644842),(1400,9861879644306969),(1405,2199348791139014054414),(1407,15489719178436),(1413,4229835351150086),(1419,20517893199399),(1425,8599510254410288),(1430,17418830579885),(1435,8777841881485974),(1436,8606197251128),(1437,4566418394878383238),(1438,14045668520580),(1441,27914361394727),(1451,16380783057574),(1456,15691036052107),(1465,8812271953355981),(1469,8737564446192183),(1470,9024342807637673),(1473,7638342180358),(1474,21043877537298),(1475,4041639283470139961),(1476,2198916445158978658377),(1477,4121318149858308),(1480,3716886982298243716),(1483,12814753958240844),(1485,12814753958238257),(1488,3912342493732356),(1490,8741766837915785),(1497,16588959996561),(1500,2273154701721228365991),(1501,1108916346948230064644),(1502,2069859743371461167640),(1504,2238015589686979076),(1510,5840507096467247620),(1512,6128983214411520585),(1520,26267244338743),(1524,14664677542548),(1525,59070494),(1530,55460790815),(1556,32805065364),(1557,13700725567154),(1558,16791649818),(1559,40025478671),(1560,25549422222),(1561,16863704746628),(1562,6837540998161542),(1563,15836132241058),(1564,8422146373936299),(1565,1155105404916426115128),(1572,2202021704310750264),(1575,16792296446633),(1577,26267649081887),(1579,3681984076847286797),(1583,8465531026969),(1586,32805066917),(1587,4548087268424084080),(1588,7895340701499423),(1590,4530145099213014178),(1591,60121261),(1595,9859947973849620),(1597,11406962991569417),(1601,9024343214502087),(1607,16313948932745),(1609,59070528),(1610,15691842407049),(1611,14595962014345),(1612,17209721464010),(1615,39495453735),(1616,20217633197577),(1617,27971127435),(1618,7895345009828431),(1620,9024618765855394),(1626,23932512403),(1627,89440853),(1630,67238649),(1631,13694432249957454),(1634,40025478669),(1641,20276276106246),(1646,12426139399893524),(1650,8318657665536657),(1652,11971292036370964),(1653,2282594597558076658329),(1655,8328092859929),(1656,9024342811586744),(1657,93868),(1658,4474160561689),(1659,8323795271193),(1662,4268138187807),(1663,15691842144905),(1665,7572183876127),(1667,11407790846519817),(1673,7895344335090272),(1684,8458432946422353),(1685,15896651830404),(1687,54357663),(1700,101769265),(1705,16792295135913),(1706,153353),(1709,40963165707),(1713,39474187791),(1720,13431478794),(1722,8460566472516267),(1723,3500680253165605508),(1724,39489129999),(1725,17140997254809),(1727,18151608422916),(1729,33476151444),(1735,55937177),(1747,2199422119911302156368),(1748,66428611),(1749,61971139),(1752,4476029744871474833),(1753,32808217284),(1770,27016958317572),(1773,1135567161026332116225166),(1778,2039434103625912880),(1780,2198916836179791387780),(1794,20282449597444),(1795,6677218756628),(1796,51303973431),(1804,76599845),(1807,11564908352134),(1813,54361592836),(1826,3680295232362003992),(1831,8606197251092),(1832,213885),(1833,15695473642133),(1840,8177645703238280),(1848,4156230740229654),(1850,47270115353),(1866,6415121025106489),(1873,211743),(1894,8882986303972011),(1957,4620284498969406008),(1962,16383609769102),(1963,16383071298190),(1972,47270111824),(1983,28397400505881),(2000,16379843531406),(2029,24204447887433),(2032,7225218961924),(2040,112853),(2045,5316572067735800836),(2046,16929735394966),(2081,64078549),(2095,39217809924),(2096,78173227),(2098,9707021),(2100,92324437),(2102,25854794034713),(2104,4566173758381447842),(2105,6597218146120390159),(2106,8392112094746),(2108,59091573),(2109,109261),(2110,34021169372),(2111,34418825929),(2112,15489718391438),(2113,16383207117454),(2114,16385488818830),(2115,65633453),(2116,66419885),(2117,27836912270),(2119,16383070510219),(2120,211839),(2124,17279518606498),(2125,8108099706115234),(2126,4331880542538671310),(2127,15489719176334),(2128,16935246204054),(2129,32797448837),(2130,2256065243034980920),(2132,8882986295580325),(2133,10527838493526092),(2134,2328621563323759043788),(2135,8602976022047),(2136,203557),(2138,26486067365),(2140,4848197706489269252),(2141,18427031591428),(2142,35974289924),(2143,203589),(2144,166669),(2145,203559),(2146,201523),(2149,13237930111314488),(2150,187149),(2151,14327750679119948),(2152,199467),(2153,4299171548380698),(2155,18444337812484),(2156,39353603594),(2157,93865),(2158,16593392079502),(2159,199463),(2161,78175787),(2162,42428822065),(2163,34426189044),(2165,156429),(2166,17074301002407),(2167,8777846443307177),(2168,204661),(2170,8742249091680424),(2171,65656510),(2172,8460704588861608),(2173,31721609897),(2174,49901226),(2176,40026002959),(2179,8777776389260450),(2181,17626208790753),(2182,2162420405603339437218),(2183,220001),(2184,16317309628629),(2185,27836909713),(2186,32805067465),(2187,4041993185411497503),(2188,105108),(2190,14252096437905),(2191,32400839881),(2192,8777913827689634),(2193,4404720629986329),(2195,67238644),(2198,51346173471),(2199,31720821393),(2200,215833),(2202,13479882648216598),(2203,65367705),(2205,34022468244),(2207,16589365548230),(2208,51303968287),(2210,25549696678),(2216,17625670316183),(2217,196465),(2218,32400837777),(2219,34426188508),(2221,11979542804607061),(2222,129719),(2224,9857679023157780),(2225,64072345),(2226,3027142627610009571910),(2228,17625667169945),(2229,7895474917122637),(2231,4566174034208326818),(2232,620167079206041196209210530),(2233,8918925657080994),(2235,19662099985433),(2236,13273114617100348),(2237,27827707019),(2238,8460291861991589),(2239,97443),(2241,5588619561984085017),(2245,16247379041997),(2247,57780883),(2248,66431689),(2250,4620003840698401357),(2251,24601241747),(2252,3026854291336740506632),(2253,112661),(2254,1807455655650425610219605),(2255,1807414168243814549450801),(2256,8777846453801656),(2257,48053902),(2258,20217633197574),(2260,23667758213),(2261,213),(2263,8777846447239273),(2264,129684),(2266,51304000574),(2267,51304002110),(2269,14664681468548),(2270,4476031397495134376),(2271,104981),(2272,3419218117953556),(2273,26130208839772),(2278,17620151345214),(2279,4638442182970540201),(2280,51304002158),(2283,72387552951062552029847165080582),(2284,108293663),(2286,4620075390449327758),(2290,51304000622),(2293,9024343482937513),(2294,6903672443376266777),(2295,7047339143139972),(2296,7050432593597062),(2297,8389854532038313),(2300,2201632957424758297),(2301,12006477221910620),(2302,43109365848),(2306,14539750794894862),(2310,67238517),(2313,188199),(2314,6836922119429764),(2315,3501489495471629444),(2316,77389873),(2317,4349789523480237711),(2318,9024343216837273),(2319,6677217972756),(2320,9024343485272729),(2321,55323172937),(2322,16864778488452),(2323,16383207118025),(2325,16315023723140),(2327,4404104849288735),(2328,16313948932740),(2329,9024343216844969),(2331,17622441763019),(2333,9471478259026436),(2334,9023791846235824),(2336,32935873173),(2337,33483489975),(2340,4367909821669803170),(2341,17143949520556),(2342,16383071587487),(2344,8178535827067558),(2345,34426180325),(2348,110128671),(2351,997784500822728020500),(2352,8701967509033095),(2354,8493544826543240),(2355,39220169220),(2356,39220169225),(2357,2201175836273441847),(2362,196407),(2363,32797435955),(2364,66413741),(2365,45437604),(2368,78140943),(2373,8606197248020),(2375,39209686565),(2376,7754814358917828),(2377,1921998405724320063501),(2384,16315023723157),(2386,150285),(2388,66419890),(2389,49898669),(2390,162599),(2392,4331880128472752271),(2393,185097),(2394,1034912775658797272068),(2395,61956269),(2396,10911423485731862),(2397,8602976812087),(2398,3701373700148228),(2400,185125),(2401,48328358),(2404,58031274),(2407,24206058500176),(2408,6678160371231),(2410,4620181701090173071),(2413,36130802180),(2414,129557),(2415,7929151747026992),(2416,16248023851068),(2418,4331351331427131017),(2419,34426178245),(2420,8742248285587529),(2423,16524537583269),(2424,31326309001),(2426,4300271738986058),(2427,47270109257),(2428,31328406153),(2429,34022468292),(2430,8882986581084364),(2431,40024692237),(2433,25028950543948),(2434,7710284467727),(2435,7710687120911),(2436,3945878934262788),(2437,7292867335695),(2438,7711492429325),(2439,14389802781321),(2440,2143936786792760565929),(2442,39217809929),(2443,1804118820293710852),(2444,3523669570886154),(2445,8775843361131652),(2446,7262022009930321),(2449,1211226879289382419394722),(2450,64338085),(2452,33599081109),(2455,33603015845),(2456,39487557135),(2458,2236333553466789681826),(2459,8882917590800497),(2460,39489129990),(2462,4330502427355947597),(2463,39486770703),(2464,40831328817),(2465,12674015933009969),(2466,40026002954),(2467,40818735665),(2470,76865585),(2471,20217232912935),(2472,47270107673),(2473,39489129993),(2474,4404724664647194),(2476,13448552071577113),(2477,17414669570232),(2478,17622164922433),(2479,54362118660),(2480,39329207300),(2481,3826102565609973824),(2482,45435025),(2483,57766579),(2485,8459670569719881),(2487,104090125),(2490,12814822948522060),(2492,15829951401609),(2494,16378902418055),(2495,12324454093973),(2496,16036109831814),(2499,6876917142532),(2500,13431479821),(2502,4204719950711295108),(2504,35973764105),(2505,39329733124),(2506,32392960145),(2510,20144472722436),(2511,20138030271492),(2512,2217904611242115932302),(2514,3886359492452067062294),(2516,8883537143519956)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s31749,get4 s31749 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s31749 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x80f58770529292057586b5d596b202b978d608d98232a996153ac69283a4a5f2368a1e3a58d261d98a5d3fbcfee4a1512b5f994ea44a44130da8522104512b097860a44a86c9512c57651257d3212a0395e8d05e111579b1a499f9140cbde34c407701d85015e0c8b26f4536f2df936d2c3cb862c3450f050850d28cc1da28c5777359a0e550ac6e650a54df1c194dd5d4c05e10b536b21293694f4cf324f4535f3a6935d2eac9f22ea48a701888a51eec17e1ee572307297211f8cb421f848cb3a788c9161c63e1615743180860a5a757171569969537cb4e2db94dd521c7061c294855b5ca0e2bf566359896d55bdc40e4e784ba928537f3e3937d5b9ce9e890a1325b956db258a22285656cb22d8115598c5fe6234e173088de5185c6166274a432908e15597cce295b55db238a2c956ae24299154fb0a994ef3a78e9a50654eb1a2868e5f9537727a8c464dd99d5537d39e1c2a49a04551d3306a56603d45eb1ac85ea154a42d38bcb9a0618e2e474903508dc5fe08d473b3a88739163c36a6a9a2b6163484313c8841535c36a93d4ac32b0846e21e88762468f55534c6ae843427306f8271533c47e7cc54c34f29265462d18a260548333ca66908ee0021b09fbd044c23a04442f33ce82f21e550ef40490ed2bbce0e8d744c710d8aee0bf84d213189ce27c8d4252080cd52fca9a19954bb3599f59529ca862a6886d4ddc91e0489375521c8c204542371a28a161b2948608d546f51b9822525c3060295487295a3f9520d41a0a9546f520946e67054833d19a6a184975251cc31a0294f470ca80a5178c6a618782821788f4661aa1f951bd05e65750eb0558659297d0ea297a3f1519c1562a75463238a5ed517c83e337544f0288bd695a544b3cb866d4fcc70a4fc54472a0815950dcfd613b54231eb9319132d39e132541740e90d522cc7061c288b204549171c1870a045891689f54073508c263794eaf2719905392cab23ab4ad32b48f263928f614fdd94a65c995a238994d4fcc7064fc81154e7cd46045939d4fcc91622d45f33a885f14fbc9da27585e9315cbb2315500394090026b153d756c88ea56845e315383b617853d31578e094eec68a93553af8f2a2a636053a72ad8f121828e86388a2f286549a7848a21e26946f389886f208182ad4a7d29e5bd9921044c63a04453a32b8a0f94e6c5268b9a1cd4e1db6672991414dbcd5a9ba536b2e4806e1c953674d996ca74a96d94d9d36661e860662c536717f9d2a62553636ea9009059c7b2059907a514535f38f8e094c6c0567f053172ec83ea31652d32ec83ea31545bb16e84e92eac9ce2eaa2a100cc03204b4bab2ea8f054b2c4be7c352a76d481154a8e1d613a529f18296f65b84cb73588c6e2128cb54a5c84a05943ab2a4896229f95523d587da21d433b02a833a86f83aa2cca67d4a2d02a43b527b42ca661498c42a40650532f79051495e1a2108523f3f9a68947acc764c651e302083ee4e6437f453902e05c43770df837641843570d59b3a469ca969948965445c5aa61e511336f8cf9440c0869154fb32e28bd63044fab2e98db631644872f98485256c7ae256496729f82dd0d5c3566dd8a9629fa6ce19b475f9a9909e421875d0d5db7a0d59b721b1923e3ec448725a89662e9a4910d5c3566d684863ea4fa335f84e93aec09e03b43572588fb242490120d58ba22e78b8a6df9b966e1a5f26b39aa201a80a203b80e61e382a29209b310d5cfaa0d584923ec9b7a42391163ae43573ec9b7a42391160d58ebb8729b710d5cfb20d59b7e01e9b0e5d09b8e1258fa90d5d09646b9092404902a0d589626b3806a3e88eba6a880a203b878e1d4882e05c4ebb25a896297c9b862f591126e091021e38c123058d723ac8eba6e69b8a6e58f529d451032a4896229f9101444db7a2a5896229f87de1d4a44a2189b966e2846e3da8f3e2664fa3021808e6a89b320288fa1440ce361d44fb321f9acd3eaca9619a4fa301782a29cfa0bd3e7cbde6bca42634c4f976bc8f8b42a903a0614f1f375894d3b0c96264c4eaf28097a13a9d12e46c4e7729081227304d2f34b9de6819883e81d4e4f1e998ad370ca9222c4d2f34ba09620e9dfd34bc8362129df1337ddba76f883676d4cb31e3a461322cc769a9900210c465b1968a9d312ce223a94b0f1eb87292b1c7965768caa5724a3336ba56116fc68e16f49cb01d978101cc0725c5495b01894151aacab61aa42af28882ad24ccf8e65440fb2ac80f9229cb925e648a38c8a6b5227caaa4984897116a151224c32224c482b03695a91f3cb9a44047bf0209289055c15620a47bb34a89591c5cc8a4f546f3097a7490f6cad20f646ab28198751a8ca0a39d469f09a91e9192cab292f46472839fb5188ca168b045f709297d115acade2b59145143c50e14de54a249450f01a883e05945032e69775102c8ce59843b382f8b1a99f431f40c90190a9c4f287d41b70da863a102417b823a096356a099045c1b605e81160cb8501) (ReplayFast.packedGroup 6 0x2b58bba72982dd09ec0560589022858a17e63da0122a88279086c14a0508219076dd1e01580122bc8ba66ba83d67cc9f0e05280a2108a022253893e076888279781860e49035108c01210888ea2389636631851e65544237478ba60f59f0e6ba9f3205280560048162406828610a81d279743af7479dda004a03a0a383ae07aa0210ebe03a20f805605c9022858a17e229a0122a889267b6428f2bc894e808883e0a1d64e23b962909cc83e20ea03a647a011087c5e6406421b5339e5d080c83e212a022062c7de804411312c9e5d041c2a20864013004832a0048106044906213f84367d99f32355818a6a441134188aca10d811295b8202893a64a11842037189c668568bbe11841272fca2f9044c4367cc81121179dda7b6814a01a8fe610841137cc832280e91c642e90c2858a17e40a81121e3846e2b29dda0b7936a162a0128219551044c13674781129349ed9044caa2776a01205280564a5410700482020cb8112037801208081122b29c62719812631f81060879f3219a8f2e3428bba2efa0127b6a51e0629081087c50a7d9810608e8aca7189c6631f821e2ef83f2342a47a3cb9465087c1068008aca7b69c627198c7e14287963ce8d0a30d8bb62eea47a810a01205583362a7908219790de7ec8dfa1a28541041caca7189c6631f821e0418bbe342944a89341077cc9eda1e58f3a3428bba041421f12a84ae43a890e8ee4127004830e08081121429f662b29136355832280e821e049823a09c9eda2a883ee0f283f28049d1e7c3a02e2e480a251d96165ba91765f14273776a03a1429f66355a69a249421f80e9f667cc85ba47141277189c6643a888204941131429f6635584367cc811213990ca062e1a24119dd9044c4361429f66044a2fe08ea10e0628f3280e8cda13283ca11841131428aca44d8111084caa280442030049c6671894d63d28d062b1a039049c4aa12b9e5e80f8d62049418b7cc8c9a471846642e83ca0fc83ee8619f0e80b89de747412712b849e80f9f0e31b8f9d044c4360da8ca219f9f327b681078048ba20d7807a42085d68689e5e83084c231da03d014c5a2026828e0eb87867c380d610083e680b9eda8d2909e4219c31004c0120c1805241795d5014c0520049c620c2811204180dd044c6ae8009c62044810713f8105044c68a64641071aba2fe53794d295591863cc855a328a42a131405300480520c19a5e25140530048306608894622082e253486ae09c81be10d8a860bf9e5e7cc8286940815232890ba430a16240e818a000809e02a9d1e7c383de049a02e0da842e7b64013004805204185167d9820208481121a9861e08e411308482020148516087850617ca4667ef831a31189963998532988a012044973d17cc63e14145e78689045141d95a0c696627ef86ca44985068ec9919141c4369b2850315f840f1598d19087c05260997e65f38506094984a5309935084c202014980208498aa5be89ce4e34213145831a5c98eb27d98d5671799a209a8e9662a8c4613ba02e4348fce306878e287840e92c8aa24669eda2f48b8a303420308086a68008212087440f80494761e881e2808421f41797cd080c202014821e7ef831a5c3978e17f99f1087c20217e821e1409949087c052611831a44a96b1080d93a600413b20f883a1dc411317f8111041c0120c98053719821e0cc958201486a6800a2fe084862e291a2d26bd99e230c986d014d5820878332014995a80098ea56b864e90ea4424dd876e546a01204181136718e7266d41071938c46103a4428ec926604194da53e9961041e43a193a4424dd8e9a27a89f2311840e291997a08c820204496f60418de6376894232693aa04e951e013450309a8e96738421f1a6a00256085e61a495f9084c68e64e405313f95d5004dc6660880127768436094a6ca7cc8bbe0529046430902a0578052019805601b9ea2747a01272983a695087e615aa24e5b640130879f6617c833256b9582004a002656873a189823a64e40137d995ae60884367cc8946220801279784c212da03e7c38c768718bde5a190ba448a186140a6a635b9951004c2962518882054a50242e90c2412903a0618002004809e74782c20849ea117cc21e60884361a686ee198a5929b3427b5d49ed9087d82210d894613d833226da0028bfa59265781ae06e848a087995a1a3827a64e862e17c421f4f0821e0b7595f60889b68438a9a10da00213d9f322518882797a742054a50212390c27c3903a02a818a417995b1a3a22d26dc94612484969d08a8226d59538089d1e048894d608dc627198f4a608594f9839f0d5f4e0125f49dd95dec8e6592494759f8946808a2d65925177095860a45d573f5d5977a5cf58d363498f9652d9c602b99f164eda1602b9a3d64dcc9a338813a61259337b6887e7765907722955963ad68262cd57e5925823341982280e477380e8772804413b2ae8139608d82226658af12aa001627c1a2424a6be797523f9778bbe7cca5fa052923e)) (q (ReplayFast.packedGroup 6 0x80f81127cc413b04d9dda01b80521e380122bc9eda2e8813a80e82127d985ba80887ee80b8676424909640a91ae85ea686797a03e07385d7364a56116ec06e14bc83a91d8171084ddda014813604ea03a0869eda2e8878e0048af27189c6698c883a8088dc60849f3214ba03e31da1b20cd452f28c848e7979f0e10a90820cd42131158f4a766413b01b878e080821104dddda014878e04d9f66747806e04ea02e2e1837e408a17a0579e5e003814a03b9f3240584b246ba68680f437f3f3900e9a180ee3aea03e0a3c0a24b29e5d04eddda014878e747813a0a388c609ca03a2ef834601b80127189c663018db6977923e7cc8ae2052815e408901a85fa1a297fa68a2c7a03e1c9872a2f98aaa27f9ed246d91be307921e36082de08189823838f628b9a13a24293390a3c78e09ca03a2ef834601b870e80887fe20e8172408901a85fa1a21c98b1e2e6a04297f9f32321a5de1168d0a309942e149427301b884a084c37e4da413b776806e7b683362cb90920039c5504dddda0149c62719813a084845e2ef8136371871e3408ae231f4137117821a1c3878e80887fe04d8dba0fa8b9a1c7a37a397a041084ddda01b80521e3a03a212936a453902e85e816e797814a533413b7479dda01b9eda2e8821a0579022858a62904dc83a98c409b1229e5d014ddda04e80528048aa264b80869789eda8dda02e01a8676424902a85e8136797a022073a3dd014c13a0149f66776809a08482720a344c7050a66202a8f8909ccd5609ca02236d8d9280ba03e4a884c514ac1ce04b451f15d9fb1131cbce020806e85e9e5e02d81ce04b83ce7c3815e6ad84e909cc06e09c8136408901a85fa1a2131a02e2e187a21c944c7362803a80f83fb7cc814a9a2428f0848d5677680527d9a69a09ddeda2e8806e82f42130269dda04e80122bc82129779f3209da022078894d09dc14a01b8136108901a80ba1a2079a68a80f4213776806e0048af27b68336424902a85e9e5e04da5ca808413709c8171026ddda04e8052026a02204d8212078a03a2e49f6601b80122bc894209d9e5e85e902e4818cb6351a03d09dc08202da5aa0fd812d084c09a8089dda014813a11c81e280e884a5724137026a022776a03a2128b920149f6601b813a0048af225381ce05c9e5e408901a40ba16286892066178cb67cca03e04d81e680b8d7698384a67c341e72f981e504de0be7b6409b776a03a2128b920149f6601b813a0048af27189c6635e842e05ca03e408901a85f90324da88d61e8a02e2f9821204d827602083f60c6813202680b60a39e5d09dc47235193f504dc8c650a95c64c2964211c80820fd8bb204d8c5e04b8a462328275084d96611c81e70fda2f904eddda747805604e81e680882128048aa20759e5e9c983f9084c1e68089d1e0149f6677684c680e851e3558db6364a02e084a03d147ddda0149f6674781e6131a03a808813a01580122bc893e220851e9779f32052815e406a1a240ca68a80f88ae79785230278185147ddda74780567b68ba2627a0bd132ddda0159eda2e8a5b605c44c780880560048af22e4884a05c9022406902e85f903248191de32da02e80f8d9e24f888222b9e5e027828f0508185079c13a7769d1e015805200488c607b8306079828e8048aa20fe909240a901205c815e238800e51443fb21f9ed90a3cd561e9883a6048672696828e80b91e663d428f31198b9079c1a2694413b0149f667769d1e0048af204e81e6808894e36d8d92355a02e80f82128048aa27b682879a68675084e61a7cc80561eb8b869a1944e47b9f0e40494561289e5d079df667768e4e8048aa27b681da35584ea9b790d1076c28623aa67904eddda74780527d9801280e828e355813a80881da8048aa27b6a69a93441db0049d1e0a380561c3884a2e4962a05c947640ba02e4818d9e32da03d04eddda80e883e571962a11c87a6084405304e8052647a01204e9dda0768052371a02209c8dba80b821a01b87a22e1a62d014c1da355813a77680122bca03a131a0220798dae250a03e31b851e7b684ca804808659e986604da3de8f8852214b83fa01480de7efa4664a7451f0f9808204d812e03080b62308a82142c2c20b744cb51a9dd9131e03a09c84ca0729e5e05084c680b84228048aa21439ed9108c7a210844cb09ca03a132a02e58a87a2804808659e813614895c9141c49a79744cb09c84c7368a5e280fa01201b8b9210bc172866972d076c13a77680122bc827a8088272076427b079894d076c1de0a1413b776813a076a03a1458279108c83a0ebcb8698c427b7478dc68088dba80b87b2142959d076cd5674780122bc81da8088dd236ba03e09e8882250839314aa72909ecc6e80b8bce747827a8048aa27b6a4d265f908109ecbce2df87ae48e914a47b8c11076c83e076851658a41db20f8d5601587b21e9a02e8048da22a8a03e7b68c6e2e5937104ec0122bc813a80881ea253413b77683ae08681da80b9d1e09e883a04ea012) (ReplayFast.packedGroup 6 0x804806e20b812e7cc814a087816d04bc0f204b823a80f827a80b81122ef80820049dda218a01201b845a12c838679783ce85e927a7c3423b044812e2ef80f202080127768862804806e219885a20b9c62719818a7cc845a0e183ee1968239062c14a47a412f04480127768862804812e408a16209d412f04ba03e04480127768862804806e20ba17a05b9e5e052828d04bc1120049dda218a01201b882e09d9082424a1be40aa17a05b9e5e003814a7cc84a299c9f0d044df66004882e80e812e80b8d762df81128089dda0dfa03e06283390dfcb7e4db842e48080060aed02a05a428f12c9f31062c28e80e411380e812e80b8b7e7d98d7604480f2004882e062a03e0ae833b7c38bd60ce9f3212ca60e79742bb0f390621298469062e03a00480f2044812e776818a7d9a02e35d882e4db91f6480920686fa1a240a90da0ae9f0e998962e41484e67979f321a298ad0aec082004882e0f3837e797814205a418b03c8626062412f044834603c80122ec8eda0fd846a04b8be609e8c9221c870297c974a2dd8e422038a2e890857e3bf412f04480f20fd8bb202080127189c6680f812e378887297c87ea3168c621f882ba203412f80e9f6635880f204483f62ec808200487ee04b9f0e2f7837e9829e5d0dfc0b614a412f1fb80be2fc812e24b8c5909ec7ee09e433b31ca19e5a1428f12f84a67979f3231ca156617411380e9dda7b6806a7d98b96004882e82f90824249096868902a4818fde85e9736044418301581424d8945503cc0f20df9d1e7d9801220b81828089dda0158172408901a861900e868833a0e5a02e1ec94520c5828d0e5c0120df80f27d99d1e0609dda015882e05c9022861901a868833a0e79f3297f8b2a0e99f0e02883950e9cd8a2f98c7a12f83d2447a116354439f03c80120df9f667478182776805620ba02205c9022861901a868833a362903211684b22259e5e07b8f3a02781421e595d60c588d6061433b7769d1e80fa6a67c383fa80fa02211684a279781ee1e6888a5734183004882e218a012776806205c9022406902a861a17e403a1a243591de80b833a7c380a29a9a03e0609f320e6e5fe2ca83950cecdb67768862804834620b8bf20f48faa0e7878e23c87260458b1e2e6a5fe8109f32321a20d03cc37e7479f66004882e80e9dda0158172408901a40b902a439a186403a1a248190d66629f320ce88722f280f27768056004882e05c902e481901a408a186403902a435a1a26629f320cea02235ea6060e640f3808a03a80f8de25cba6a64db8b222e39f0e80ba0422fc83d2160858a15d8c5a7ef9ea27ec878e48280f10cec82e0e9a03e060d03201584b2797809e05084a67c3838e0ce80e6138818209782d217f86863fd43a75cda6a64db8b922e39f0e80ba0128108bf20f480921f6949a39aa44908edf6608e86ee037437f7479f66004882e7b6805e0df9dda132a01205c8862408901a40aa022858a18686890d698a8b1a2c7a68280f862e0e6c4b21299e5e99f9f0d0dfdd1e7b6805e004882e80ea4ce424902a05c9dd90a1cf3a0fa93164b4838685a878e3ac8e5e022a01281089ca7a84283017a6c25d4427b36781e5084d00e03a413b0188b863aea5669a1413737487ee09e4107102964d026e6863f584e9014c282013401377680521e38136804809a2ee801244087de978a02280b810604e9f3205285e67d98d7e13a90d24328fce86884322c78b2a30441077b681368048012978a02e77680521f7a0220419f6635f8285041cb8a776806a086a70d004ddda014809a04da0122ee8212024955204e9f320529d1e0419f6615a80561e3801280887da80b815e408837e2e0a0420e982dd04ecc86116a32234240137479dda0419f6604da012084955201580521e3801204e90d6175817223a84e9041c136804821255480927769d1e015809a2ee845e0e198ca0f183e204142137769d1e01580521e3821264c413b01581390c5c056080e17a41e8eb9026c13680480521e39dda80e83161f7808697882020e6a02e80ea02235c9dda7b6865e7c3809a11c8dea659409b1438099197cfb296089250c5c31680e439b2f2865d041c24a0419f0e7ef85767a890420e69fb10c5c1368049dda014831619fcbca024865f15a9fe255445d7408904a041c97217d824a7ef81067a8431774780561e39eda9348213424813b40a90126bf815d04dc05204d878e04e82127769f66189a03a19787ee80b8b860048af20c59f32052866a79781ce175a03e9a290ba3f3a68519ac06e85e901a868a5010c5c7ee1f48bbe0208346321a5de1168d0a2418d920e1a3224df811604883ee4e69fbe8f9929e0c5465f776a022193c83a01b85ba05c8b1e2e1901a80ba1a200e862f97f9f31189c78e09c421304e8136084a03a17ccbbe179c45e64a421304d80521e39dda080821280887ee80b936a45292022e480122bca6324db814280f8a3279744230508421084d36a45292022e4a6325cb814a0508113))) (q (q (ReplayFast.packedGroup 6 0x3d048a723486ce349921a36048971c0a226045487f2429b61219ccaa8fd8e49076c1da58c977a59f447b4cb92e24ad80a61f28479203c8c632e47db29594e91a6c996029422f081824a08b80a513dc4f61a6843695591861f4e6fe0b742ff1f489ee0bf47d3847816d1f2caaa2a9946d1e1ccca838a2423b2477362c95811dbd1fe029474328289811ced8d25ed472f3a18f12388926a865472b09a869289aa2811c7d56a02b95ed1c5ca16095906a73a45474d3928a15146373028ef246e459f31e8d51164e5a2648442711c846a0e0842500cc03e00c444f167922a11943bb1a686368a2905e87e83ba129a496128844e521a20d0c7c31e06143530d4834616446ef3569f85179c6ee23a85e51bbd75a237974d166cc4248345971668ff216546df081a4ed1b3c8d21b346db2ac89f9189c9d6189442f181842d1acc05685e468713f965d059c3ce05941f73a681f5197cb72537465b3c9935d193c9d65b945eb7fe85e918bd4861c5462726fa3d517dc1be045a42917ccf3687b45e7233976d161c68e16145d72fe8de516fd2662699275161d12616f9d468488a5a29590e114de0d25df452b18f8e6630f451f27fa6c5132ddb21329fa1143df7a20e9db1141dc7271f884a6c040fb3018e0e03e44e374b9cae2129d51132c84a7de41637fe9aee058440b102979d10ec43a8bd40c302e80c285044933df962111fca1a6244477254943110bce8a8c1442b1ac8445102d76202b96bd0ffce968f69c110fed1c24de43eb2818e222ad91890f8d90654b43d701787b29ce97510edc8ea58343b3116a169041c10659f43af2d583c10e9c0622c3439f1b7a20d0e5e2e6382a0e10e1c7061c296c904bc12e300437f0f487ee02091510ced0c65dd42cb27ca4c10afc0ba49042bb02894510a3ca861f242871628ef909dcbb287c423b3c9a4a6636421b0b282be27d42131598e0907dce4232f41732eca1e905bc27e0bf416b1eb8eb9059c082270416348585ed001c16a001817104ec5f6554412f2718ef5044c2fa0cc40f3868962d014c3b6014403b1e3875500ac7ae04e401300e802a03c8d96044845e2ef8c7a33f812e80b85f2747801220b9dda08680561239f0e028816221881668084163004882e00e802a03c811211785f27478d962ef8c7a33f812e80b848e0849f0d04bcbe60a141137b680f200a803a004882e0449d1e07d9f32776806a09d9022858a0be0cd8b8a804a02e10087ea44741137b6802a00e80f2365801220b81127c380a207d9f32776827605b9022406a02e861900e10a8ba62f99452797878e04b83fe7ef40f300e802a80e80f2058a02d084c95a80441631239f0e2f584827cc8c72343850503ce03a00a803a0048da22f99dda03c9316058803a00a84827cc814a004882e01586d907dc03a1208029058dd1e09e87ea21c412f028849280085ae0e3411300a848e00e402b00e801220ba03e044812e17c9d1e00a9f0e776821a0159c0a9a9402b00aa02e00e811204b85f2117801220b83c685a9dda804947608683ad00ac03a044812e17c9d1e2ef845e80f801220b83ea776838685a821a015808a8049ea208e9f3200a9f0e0288162427a6a5058c33e1bd913e3f4872e07d851e810402b04b811200e845e2ef83ea0e1808a7a8802a17c9d1e77680560868dba004882e122a1da0f5a702797861e1e3809e7ef81620a88212408423b04b811200e83ea7768dba17c9d1e004882e11f88967978ada8ab947a1e3818105bc01220b975208e909104bdeda80f803a004882e05b812d08ed02a09d9dd905bc03a0449eda80f801220b847e79784767c380aa776821a01a816e408901a40c823a8048862808888a061423b858874104bddda7cc821a31d929209d411380fa03a31b803a004882e044a02e2f38d5a4db91f686891aa08e828e74783e6020812e7cca2029a28d32797813e220972104bc3e604b428f80f801220b936e480902a47da1be0a389de7c3428f00e801220b84767cc9dda052805605b423b08ea03d09dc06a85d423b004882e4db91fa8589eda2499dd9044e03a80f803a004882e03c8bb2776811274799fe7cc814a09da689044c03a776801220b805604483ea04bc45241840f380e801220b9eda776806a03c81134c79f3103cdeda004803a80e9dda01a882e11f9e5e050853605b403b7d9812e808828e80b8d7e08e803a04480f2004882e77682ba7cc814a08781690aecbbe020845a12c838679783ce653428f08e803a04ba02204480f20fd911e776878e1fa864e804423b7b6801220b823a7cc9dda01a8172408901a858a1a282f8b1e97f423b00e801220b9dda01a8172408a16286184b279784a60ec9f0d00ee03e004882e0a3812e80f823a00e8de60448bbe03c80820d1a0227d98d6e22c845a225838616183ee6639fbe30b858a8d8403b04480f2004882e00e828f7cc8c76776a5fe05282770ae90c108ededa04ba0227d9a03e35b801220b9dda01a92a205c412f04480127768862) (ReplayFast.packedGroup 6 0x11980dd045deea7bc8f527bd404717f869d010e10e03740374a98036197871601187026c7804253c8331010c91600dc19e1c5818a0e181162d98b5e2d38cfa00d804231481be52394b652494aa2398c0a32aa08204aa0a506fc036010819e06280461c09b1e2b594f20c184fa19c935a4ec8a4e4f1412b2448fc5010c0460e1887e045403701187026c7804653c819e1c580460e18fc626480460e1870200d8b5e2d3804228a812a0768c52253a08e8198252750419f1c5804604587022b394f2889833206f80461c0811688987162b394f20cc899227382cd062c3864e4404706280460ca92a608f9355062c116011818a0ca832200d80422b28c9604a8b4e2d7819e0e18c522db92a639f870282b9d5681f82531eb9301062c18a1ad92a60e1819e3ed423f0e182924d2418b4a9818a1c594b5062c716062838653d94ad067c586011418b062819e1c59491067c6de011418b20b818a08f8716067423f2d392a62d98cfa01181161c2890284088b21268851067c38652b949e523863252a418b0118386045890e22c8d12062819e3eb94ae527948e8e8922e312419f0628116011890e20b8b6e0e18b4e4a98e7e1c08b6681fa09e20da0b634284f63bb418b22480474a98386045870a1c5819e062804652d94ae5279492388889e523a23e09440470678046094865e13c859220c823d164c1161c1a2aa22544f3067818a011825219785920458d4622c88c618891b672889fa13ca385164c38653888324ed44f30e192a61c58b6e2d38e7e3ee870281f884a781425303792a62d3818a2d98cfa0a982524b0404b13c80dd011d2a606280462d38b6633e92a603793568979409011d2a606294e60e1952a00d804a0118042197957e4f3423f38893bd062c5926d58c9a20b81161c080361c2a2262b788fa38d88c606288962db83862d392a639f8b5e31487163f1a0ae06789fa2848afa46d8c1e08f952654094ca8cd99d108fcc0a4c0418b2318b4e2d7838631487164a98fc606789fa1c0899a2258a1227c823e80ba07277d806e2be9bca46f921e41b8d1206294867cf84aa81486be53d94b527ed2a62a98aae54148970e19349067d2a653f951e4cb838654581161c2889613e94da067a23a4fc94c618c951127cd2a6302823d266d2a60e198ce5484587045890e16144fb0e19a26545447b13e80dd0e1c386225847a2d98b4e26692a633e499b0e1898309480dd11ec9160e1c47a0e181161da932d11ec38611e87164bc898219792b5260ca161a38ca662f928e3e08d1222c948623181763a98b0511ec47a4ab476b2b287690e1c47a4ab89820c387164bc92b64a98116260868e095838623d80de2d98b4e33e82a64b043870e188b21d2817634493560bd8f1250049834cb869a1c592f225082364b8494341780dd23ec1161c0870a2b7a521214c4b211a471713d80dd11ec3020c8918211e446b11a80dd1b7c1161c0870a57f447b0458aea1c09b1e6bd8479188c7ca2c0459304588fa161cd4622c446f11b80dd14cc6a687e432766ea0d1088c5861a386c9037c0de8d58941037c22203783020c68326559867289b95dd088c0de0c0831a0c989fe2a986de56f40df0c989fe2a999e603796e2968969a0c19535037d9e60c98982037823608895bd08dc9fe2a98afe46ea26246ca12243c868a3a582363e142230c19062679832627f8aa62bf91ba45591b28489d4626080de504940e5ef86721a3802644b85929aca2ee6438e8226b8a6e0b582d218f86221c582a2088990a238a331088c32627f8aa62bf91b226080de25c822214c991234f84451c5c32647ca43e383a1de642462327f8aa62bf91ba89891b645986221c5820e027925e3f688e21c490220578851088da0644b8d12088498325c86b64fa479746e91ce46d9ca246ca1228ce46df96895650c9c32664989821b783260ca95dd1b7c3260ca87961b783251e5c99a0c9879641892ce4b1899625089c286d95bd27be11645c81763449402389499b5f58325260c99a0c98796260938a5f5499b0c9832a1b7c32254d43271b7832657546df0c695d50c9c99a5f386de0c980dd266c30657546df418a1b61ad82e227c899a5bc991a67b998627b96f23978a0a418863e1b785fe27e46df8ae991a1a786de17249fb8ae991927cc0de5f396f250e9442679991a27099ee250899666149ef2658941270cf12282895217f979a0ff85ca6168c8e02c8be2082820e0b59ff699f49b77bf905a63b45cf87e854e187987108dca1695d825e17f823617382b219ea55a9a949830c3898225049a76298eaa4a18e0e89895e245049830c8832a0cb956654d80de256e0863838ea9251cfee70449432508f4665d494325094965f24943679991618494725bb480b1d988d62838256202a5ed23cc4de23c8905249d45a7e9a0aa35fa0991bbc6ee7df9f923579f951bbc6ee35c8d667e746ef1bb9f81241db4e35b8d7a82848f335a8d7e82448cb07a8b123c748c33c490b522bcaae3c485be)) (q (ReplayFast.packedGroup 6 0x1da8ae614a96fa56980fb3a8899618780a63bf80fa3c1452b14a930e4c495f2270869914aca1e1d984124b69596311852a4c8863e22586263918c7e19743fb2b283ea090832a44d8eb232d8a3a1da830e0c8881a55d95465908a1e1d983fa57b84136168a660ff43fb5be95a10fac3fa3a583ea0ca894258043fb0fe868e090832a2b291360fa8cb68da928e0ca830e0c8881a2bc83e2422868e090832a2878256389a2ee05d8a6624391961d996650fec32a1c183eb0908aca44d832a0c383222068af23a183e218289fa55d9572852829350f80a5090c2520c88af20fa872202b832a3e6830e5638af20ca8fa60c3881a0f882423c487222bc83ea02b86b63e9830e288860a251a36e49f9286301a2620fe86aa1bc829237f8c560e280da10443fb1c8894683c83f9251c72209083ea2bc80ae0c3868a50f86ab14c97e1090c3ea2ae87223a18af202b830e3888b12090860a4e983fa1aa872e1af8c9a20d84fe96f812a1609f89090c5325d082425a747230c885323e98f9a0c3832a1c8881a2bc93424d1933e5a483e25808f1267a89c217f979a32384de029838a05d8a2639ea0861338e524e747230ca8fa61c1c30e562454f1c184fe109440b2a1866d0fece860fea36d0fac3220c3881a251946e3e68fa60fa982a60b96aa18296721a28c490fac81a251946e3e68fa62bc895a0fa868e102938a59c86025c0440b10299ee67343eb0ca868e15396560fa967208185fa1c88a89256c81a3e9832a59449473e9881a0ca96520c8830e3e68fa62068af2251982e2568409251c3220c38a262af881a26996aa2518c4b25097dd269c3220ca830e3e9881a2bc89a60f8490f2438d463124cb70c3832258e957255092fa4bd92fe26580a62708c9717895e90fadc9e0fa86ba9454c7386d95e5317c36a11c4c5b28b8871175cbf21754c5714c865100ce10600c97810dbc36e11c42431a29671089c242089804d314c55e0b34bfb2ef8bf9312c8be22e89c691b4b371cf887114fe1a2437853e150801e2cd8431310c0a2136a6a51e1cbe61e14c3f02a8f9530dcc3635b8d7a82c4c378258d6282641331e3813130cdee21eb9ce530bc0a658287125834c277218d6a71e4907075833122cd61a2379611166cf8e5be45171458a3e310893a16694063348cc222c48c328488c123cc6ae95446ef1bb88f235d8905303c4ae05b4bfb2ec8ddd2f8cc020b34bd32e187ae513456f65b856d2e5c69e14e8b0d14de33647c426725084462e596b68ec91b21c5972a1f1826614d4b970c195552e3d28643d899914dd79626585352dfda9619c984d2ddcaf21f14b733a68e9e13e83863da4913493a0d100dcf9200d40df24480dd10ec43a037481f20780dd1f4c7d2037444f11380dd165c59603743970e580dd104c41203746871a180dd135c4d603747231c880dd2dbd4d6037484321080dd2b0cac2037489322480dd21fc87e037461718580dd2d9d4d20374b5f8d480dd06dc1b603747071c180dd2d3d7660374b3f59680dd294ca52037465f19780dd2cad6ae037481b20680dd2c8e6ca0374b1f46180dd2c6e55603742a70a980dd18bc62e0374b0f93c80dd2b6d8de0374ad36a980dd2b3d0760374ac785180dd2ace11203743870e180dd293ccce037445f11780dd0dbc36e037445b11680dd114c452037445711580dd10fc43e037436b0da80dd28cccc603744ff13f80dd28bcce6037447311c80dd28accf2037486333b80dd0dcc37203743830e080dd118c462037444311080dd163c58e037454b15280dd1cfccf6037403748c8abe289a276396a5f62b48a2a8858b260238f2a218a46200d873d28ae5ce39b9b65286ce5a97da5ce4e147c71c589a21f1832a0c895564cd9332587899634d80a65a3830e56189c2111a1b656c47c71c58a1a587968a268830e0c89586555868e3aa9efe56c8e0e41698ee08187c667b8445286c32a268442710980dd281e2ba11149fb4e289a602949a31c589a25e289fa61080de68e8a065e885fe3c34a07268978a27e984268e950a5439a8e250844667b9a8a26589c269e49fb0c1967d27ccb3e03749a30c6967d266c68a95c49931c59805245c77e3c0491308c8e5e34849032fc8c5523ecae23da40f386f80f11e1cc920b3403700d8785109c03610942ff00d82fd06ac03606a416300d81610e5c0360e5423b00d82390e7c0360e748b300da2e1014c036014416f00d816d225c03656a489300d94ed21fc03652045eb00d85e9193c03619345e300d85e11dfc036890470b00da42d1c1c036506470300da2dd1b9c0363d6452700d852509fc03609f46df00d9675197c036268463300d877d188c036886459300d9215161c03663644fb00da2e513dc0363db44f300da20d119c036426424f00d824d10dc03684c442f00da1350e1c03683842cf00d8b75013c03601342938dba4ea10b425310d80dd08fc78e31641bf4159619041c1068b581be237964906fe2d6590419f33880dd062c6e6037412b) (ReplayFast.packedGroup 6 0x25586fa1bf916e5fa919222692ee3a188de4d1a4864cd43ab073830a28589561be86fe20292fe0e0916e0d588a90e0c30a09581ce285929a41691b29a8a0d22c1930620380a50d5c25675191923dd8e250c2c1ce25586fa1bf92b20c293121c592ee0e093522ab8f1297a93360d592aa2858e120ff91b24b7916e8d1817645a881a4c1438327c92b10d5c3024ac430b4ac83560c292ed0d5c8824ac83564d483820ea83024aa43ab0738a1625586fa69792de3a585fe09789ba43f86650e0c68a18a435722092b207389561be83024aa8a160ff8629073d32a0d5932a07393460e08d364d443834a6932a1c592ee07393460c892aa26580a60d085e24b741cf1c592ee0e092aa07393524ca89fa0d543830c89329073d32a0e087164bb81ce4b78e8a18089561be825e28889ba43f899a14e99ee23c92b1073d32a07383830c892a9073d32a1c592ee07383570c392b1073ceaa38386164af4163107836a05881ce0ec8356258955221ea231073c1621c581ce3ce89625548bca2a489d629f89be0ea8876207891a0e0858a3c08fc617b8542004438305889620e045ef25a896239f8c65150cf3e71f41cf0738162258858a0e041cf073841f0588962554857e88c41cf05881ce25885720e0e23255441cf2a5841e073838114fc49e11a438325881625548a96152871625881625548a922758a7e26f83aa21d881e3c0891a0e041cf25881625548a9615287160738a922758a7e26f83aa67288762078f022468fc600486c658941cf0738a961cb9bce107c45a19b41cf25881625548a962a489d629f89be3268f6a0739ba61c584520ea881e2b08f020e0cfc670941cf29f82de0da871629f8c9a058809225895522a489d626f81ce11483aa6728ac23c082321ca84120cc41cf1c58a9629f8f6a25881625548a9227589be6f783aa21d881e3c0891a3f141631bc8966162836a1e181ce05883826ee9646635884a6b5438310781ce058836a1c5896616286f20e087226284383107878e259857e162878607381620e08c9a1b186c270d9c2e2e4846a1c8870298c814212a9b21107c78e259857e0da81ce05883821c5878e62d86c670d82726b9438370182726b741cf259858a15f8a9629f8f3a3da845a0d581ce6fe9ade052867a4959109073ca9625985721628a7e3da834625a83860da857e07389d627685ee1c5838230a87290e0c71627589be3c08729073ca96259858a29f8f6a116834625a838602289d226f8bf221f4163259857215f89d627689164fb85ee058849e0d5416327589da259857e15c891617b85a21e183820da858a02286f21e38346107853e0589c227059be637e81ce150848637d9c1a42fa1c514fdbd66ee9b9e6f38dfa2e6853e1509ad644e8df6052806e1c990be20e84326f79bc231a9111058c96615c841e27589da15f891617b836a162808a1e3834627489be2439c4a21f841e27589da17b93ee2a4896e12184b60568162225490f27585a21c5834625889be1b1891e6fd9bee2438f0236c490f27589da17b93ee1219bf212d8c76243491f1b1853e3fe491746987860e0836a1c5896615c857e022845a7129bce7059bee1b189164459b6d245c96a25b8acd073c9d226f88021fd81ce02f9c3d243e6166c5489770d9ae66ab9c526c8806e052a68a6aa8eb921ec57221e487f20087f60738232059487b2a5841e19b478725985721cbca96114866d1cac2324d947231c0884a71b8f3e70d47036b98f3e6be41cf2a4896e04081ce056804d1bcc6f2246891e24883462a4896a27489d62768a7e26f871621e873e21fa2320da823215f858a15c87222008f0205987011c8c9d62768bf230a870317b8fc64d99c251bcca9229f886d1bac0be08943bf0ef8c01175c8c6041a10607643eb4f595ad0f8c9c627380d504bc3e20fa8c2235085d604b43e338f8e560f8939e38543eb3d883ea2c946ab28599ba384466742888f1197ccaa31b8cae4688d31193caaa1ba462b4ac92de697931111dc26a11d462728395d904bce9e04b43530d48915145cf8e14545eb0188bd1173c6a6173459b2ad872d158c34e1e1443b06b843914ac6a68bf843619985f215882cd0e5c8620e544fb278864d014c34a01444130a285e90fec6be7e34343282841217f872a1be834227043eb3c987010f8c7020bcc4fa3d942430fe83ea0908aca44d832a0c3881a2bc83e20bc9656563963e02b825628796921da862a59a96061d9847711d8a6629894e913de35602944773a5919a92c43e32b291360ca830e0c8881a2bc955e0f8954254b876a28e859a286954a54e80a61d98e9609a847692c43fb0fe832a0fa881a2bc95ba56892ba02b95b628e84f50fec32a0c395610fac3fa2b283ea090832a44d8eb232d8a3a1da830e0c8852a54b957a287876618980fa55a46270ff89521a6452b0fe8aca0fa82420ca91363ac8cb628e876a0c8852a552876603e953a6168a66265a45e28080a514ac3fa2b283ea090832a44d8eb232d8a3a)))) (q (q (q (ReplayFast.packedGroup 6 0x14cc78e1eb875680244fb2d384fa14ca02683da5f114cc3927d7846a24b8d563018dde12c9e5a98384d913ec3927d7846a24ba03a746a4ca90d8d5636684a280c9f0a90ca6a513dc4a27c244db1299f09135c98e02942ff27582fd0d5c356568449313f9f5d01dde9e80d8076802439b028839911fc14a9c8433b0cea20111ddf5652e9f61112cb522da8cfa03e441f24d892a1d543ff4f482cd0eee07635da0710edd73260399ae1849a410ecdf5e8098d6a80c43ab7919e3a25d9e090e0cd7235f9f5d0c4c312690436312881ed0c2ccde20e945e7f242ff274896a2f842b302884da65042af0ab8d723599ef90abdeea3569eed0aaca7a29687d90a7d86a5d786725aa4063313a39d016c05a0189d710a2c056039422f0f48901070cf1232a88a506fc27e1c241b330d9fa27e98d5e7e341ab0038b2d05fcb9e2e8a06d03ec3460d3812902cc3ce9bc409702c80a6265962208b809502cc03658689fe2a98942579a5a255b830200d961a27f8aa625095e6968956e3a5a0d246ca12202581be589a5768f2868234480b22c78ca102cd2ea02c81a606c85f6089971502cd2ea0bf816e584844a05f84fe13440374ba81aa02c876a03e803658940fb06a80b21da961e28e80fa579830e07040fb06a92ea17840b3584869a28e80b25838aca254828a589817e0c38fa60c8956e44d81ae5828a0a1d9a45e03e95e50a2c32206f40b34ba881a0a2961205f803602c428b23d8322025874a5898f3a206817e58481aa28e830e58781c2579828a1878532128a5850a2cf3a206817e58485ce29241c30c881ae55b8f1261686923238a6605d81c227ba13e5828762287a45d070d56e6168a5a8ec926645e905a0c881ae0958aca3c4960e32a8f42383897e0298a0a50980a6282870e25d8c2e41f82a905fc17e5878d2622096263c4961a22c8aae2c081c297a8bea46c8176223960e45ba1225f08a6a57986820a2986255b417f58781aa250899602988820c3817d0a2c026586417f579956e589985a0b582d229b8a662968f123238aca28ea3b2499a4b2898826a3a592ea4b9801a5848d2605f832206b8a0a297a3f25828762221828a583891a0a78c9a0a995990a7cf123d093ae3838c061fd88061cd80da13e857a0ac428b4588caa215884e01ba17285e41ab0c8809702c80965898f1206b962255b828a587830a3ed8af2124a0fe582959a31c86061a4847d025d62206b830e586809606a8fba0ab829e02942af589962228893fa46e91ce46ca1228e88d1246d9ca22ab8f123a18e223d08ebe3268c0613f8dd902cd62208b82ad00dc0360c880b2029430b02582af02c84f50a2ceb20c2833102cc1be58881ae0a2956e0cc830a5878bda2828606172869e5e6a3b211d820e02c9246416a0da4968dfe03b90ee279428b06f962206b830e586a0d246ea2620d895e696e82ad08bc3020c8956e19c961906fcd363cb8b660cc41ab589822e5864097586962658780960298aae2848796834409758680960c0867255b40972b581be383961e58696262ab8a124ba81ae092838257986960cc960a2bf828a8d18bfe02591b28cb817606a83b690296110e0caae3a286062bd93265828bfe0ed41bf0e080a68b181bd0e0d61e58696262ab8a1245f82061e58afa587961a88c83b506fc38206b8a220928ad65879626586985226781be582870e18da59d0e0d62638884f50d5d59e23895ad0c4c672603430b0c3881a2bc824212442eb0d29a5618842e7120846d08cc1ae17f9595073c1ae097825655a41af2db9531008c02206b8942073956a1a2a5760d689fe1a69589073c23288c86b61a388323c282d20b582e65808996029a0d268191b244b95ee5808996029a0d246e915646d8c1e27f93da3a48e8e26b8e821908a4616f8aae07382ea57a889e2bb86250bac17634492d63c4801a8d0a1ba38395f23d0897a34a817e32ba3ad0b9e15e13d41cf3ce8af23ef81ce111968a8578699073c5be2ab8f1232a864e23a8f4246c8a7a383a122580a36a1908ed506bc0222bc86b60cc4023250830254e868a95d835a27f869a556401b073830a00686f6008934626580a62a989fe834a5a246d92de3078ec618640230c28672073401b07392aa0e0931206b8176006a6a24c1941e845933619192fd006d2aa0e0802200681ae061903e44881760c281ce18492de2bc8b3a2cc86f625586fe46c91b6459a2ba4d48aae3c4919e0b986563448d3235580264c185d648441af0e093122ba830a07386124b7929a25586fa06b82ea3a08e864d1831246c912e0ee92ed0c4c1ce285929a9a8a0d24fe8b064c180a64d488c618c86e64bf88ee4cd42eb0958a1646591924a391b23de8a5673a41af0e093120c282560738a164a689561be8d120d591b29a89cea83493fa2c1930629680a64d488c61e68eb60ba81ae1b790720c493450e0c30a07383820ea817618492de0ec8d1234984d64cd43830738a1646c83822c188d64bf43b30c281ce18492de0958a16) (ReplayFast.packedGroup 6 0x569409b80e800280c800a2b780b6252809a039c2e611c40b736a8da611c8c5a026e0f63d5403301a9592001402b00082e680c400300a800202d9f09000c0320399d1a020802a774809a806800a00084520f99f2e1b480f2406800613f832220b83e9000ddd2026a01a7d78d6e13a90d2433a1863d7a672000800e05740e7774809a806803201580e67c281127d78d6e31085421e387a620b8aa2802411300c84520469f2d039c02a02dc0b61229f5d02dc02a13780e500addd2026a01a00c8d120029e5a050888a30f9f0a00a9d1a02797067cb84527d78d6e13a9416148402b0d180820f38029026c09a7469dd2015812611a9f5e02d9fba1c5800a044959a1b09ffe12784aa7c29e5a9a990b285e41131c5800a02580b67ee87160269d1a0499f5e231803234486c29709ffe04d83b20f49f0a9a980a242790aa3d79012774800a1ac828a796829604441370499f5e02d9fba1b09ffe231a5c280e87160269d1a00c800a04d8dca0f49f0a9a980a242a9012774828a0a585fe10a833104dc1267d780b67ee86c27ff809a14f8415039c4a211a40b70269d1a049803234480b60fc83ca0ec9f0a9a9a1be43283dd02dc8c6970800a1c5959a17e88c600c95ae02d81ae2858b0646d91ca72891321b28f7216082624e895b902dc00a1c5959a17e83020889561026c12611a8032774809a7c28bde04d80b6796a67e050909e3d780e502dc00a02d91e1026c03202081267d78d1200283ce454837e1e387de80983b28028b86026413777481364278f5e0749e5a05080e5074c12600c813686f90ca7d79fba0208d1200280b612a9ffe1b084e60ec83f69c641372f79fba9a79af27ff84aa796412700c845200c9f2e04983e674683c60469f09049cc76774814a10c90ba430a18640a812674681d286b8716002a03a0499d1a31d8032774814a10c90ba3f38b12375a61e3c78136802878e8098b862f38c163ac8fc1074c00a000806601ba6727a7a00a7c287de49440e70398031049cc76774814a10c90c240a811a7c2848a1ac9e59046cc8a0529dd1039c15e001806e20ba61e802407788090c240a86b100cc25211b402b00c95a5002c47a11c802a7c281d279680aa7d7800a80c9af242790aa3d7901240e807635ba01a0789d1a80681d279681f27748142015945697081861e3888286b893d01dc1d2796800a80c8bde9829f5d00ac1d27969f5e07c9dd205081e6039802a63181268098076746831a1ef407701587ae8028aa220ba61100ac1e611a849e7ff81d27969f5e002a03207c9c460f283d20f383a27eea02674681ee111802a23185b616c807680287b61e780922f2841e464a44626840e7079811a0f480e5046c1d20029eae1e39dd2796a03207c98e2222a01a0788119079ddd20749e5a7d7800a80c81f235b83b280683d2049878e1fb811b0c59d19039c78e00283b28099f5e07c811e0f283a27469fba111807701d8602181901e13b40774748c1a17f9435002c00a1729f09002c1d279680aa11c846a002900686f838e12b9ffe17085ae7eb85667ee400b0ac807611a847277481e274680567d78be60749e5a02a81f23ae80e61e382760fc9fba0a89e9e0d8800901dc2b22f980fa07481f27129c4e07b847211a808207983f62ec8c921e3811a04087d61fc87ea05c85623ac877e13c8dee27d8076110827e16481f9002cbb20749e5a02a81f2162857280d9fae16a838e42790a642aa18a44190125c2860e0028eb29748eb90f7c4ea7d742b380982b27469f5e0749e5a998a1be43281e23e8a0190d8c6c212b9ffd0acc1d2796a66242a90124278f5e7748472015814251594221e3a00a86b8aa1074c1d60719d1a7748056074846a80682b280287a60d842b30719d1a7748056074846a0ac878e0f7a03231084f50f7c1d221442b3074846a0ac81d211a84722a8882e77481c6746a01a7d784f635b8056150436312884b27c28c4280c42b312ca03107cc49213783de07c83620ac43df0f7a00a07c9d1a173a03a8098dd63699f5e80c802a0759e590f7c1f20ac84fa0f7a02617583630d8846913ec4fa24ea03a2a885f50f7cc060ac83de79684be48843df07c81763c841f313f81e217a82b20d284fa8068dde2fca5e20f7a00a1689dd211c846a20e806e0208bfa12784a210f82ce18b85527968dee07c85467eb45eb0ac85cb12984690acc4fa7c282b274685ea802a5e213fa0267d78bd6355a60a17245eb7c285ea80982b274685ca2e18bd60ac9d1a355a66242b91ae30487a2078a01917ac5ce7c283927d79dd28068d5620e806e80e8d9a80c854398484ea003953e43442b313e85420ac878e17aa00a2a885ee80987b2806a03a17dcdd611c45ef13e8aa280e8dce11c45eb35585ea1e9a026173a019150c05677442b30288d5603b901646b85428098fb251382b27b58b8280d858215d9395175cdce80e45433108541173cdca80e45cb0719e5916fc3f20f2a0267c285320ae457b12f9e59150e032366a039)) (q (ReplayFast.packedGroup 6 0xf9848a06b80225a484d65a083e612280225a481ae0c0958a2a989fe9688cd5122c29602583310c2c4b21268461087c21e11f40370c280350c4c7160c443b71c583b5119c7164d9442b1c58905107c716165441b1c59959105c71652843331c58331104c7165fd43fb1c599950fac71668543e71c596210f7c71655b43c71c59a1d0efc7165fe43b31c599990e8c71668843931c5999d0e3c71668a43831c58fc50dfc716692436f1c59a410d8c71668d435b1c59a4d0d5c716686432f1c597a90c5c7165c743071c597250bec7165bf42e71c58fb90acc7163ef428b1c58fc109fc71660242771c59801098c7165ff425f1c5980d095c7165a842431c5865108cc71666a42231c59a4507ec71668f41f31c59a2d079c71666841db157866d06ec1ba08941d325881623d541bf1c58ce9069c7fe00b41731198f6104de44e00b404714e804504bc36a106411311a8462039cbbe33e402f044832a04b80e634d963e265817200b92fa02983423254113044809604d41830598445044c306044802e0608b6e01886125eb418305980e500bc12e060832200b41832db96cd05cc32a0c39571059c6a68bf85e1039c12e02581660ca831a04480e65d1981a184894266f416f2508445059c09604d8322550809604d8af204b957258e80ae046a37e58a41371c5812e00b833104bc71604b8306582412f1c597f204d89961c5812e0449a022a9851e522a5a2178999104dc71604b811219c9a0904bc7160ca960900bc1120a6813627fa0d246c9d46848830204b89425f6868e0c6802d04de35651c40e7039831a044813619c957104dc302039c71603980960cc40e7044867203983065a940e7044813603981126778306607413704499de0c1a2ba8d597da2449815025c6ae8bf86ae2d98b1a2c78a9a1568ca202581bd04bdc12896981d04ac63e163412770485fe0978b8d048e022776883a804411b1a389b5044c25221098c1041c3fa81340f738493ca46c40e703da35603940f7388835a2848aae23086ba41940e75ce8e8638482ee493868266c825287e40b713c8ef902ac78a0ef409b1108461025c1a63b44063565809a1c59596025988e02a8672625987a111806262680268d89882081864e46c97ea44b8d3e34481766219eae61fa43e6228e5a97d824691893a102ad596025988e018989a2b893e213f83065e986726258f8e24c851604b988a61f892e620a41a227409b0c197a5018c06262380970ca9595018d5961c5809a61e80b65e98832625806202a96c60bb8e8e3a08e1246c97ea7518e26265988a89182d2329927662f895e2ab825202585022c8409b1c5844661e80b65e988326258aae4f793e600998821938caa23a868e9aa91b246d91ba22b80aa29b82d20b597ea44b916689896c63458d1e215884e285809a386806e25d825a3fa40b70c1959502ac31a565409b2659889025cd120e4817609593de4f989820948c9a1338f420348e0e38a91da8d0988661f86a21ee40631c5868e61e40377f19fda2128cdd00bd63e58ca57657a402b1c5802d000c02a02586b60188001002c7163ed4003002802a0cb809a7ffa2fe00d8af21f1800280c82522c680427cb8e0697080aa126848e7969f0a1a2900102ac00280c812a0e0a0262ec8585026c00280c849612b8469025c00a022c7160254063002802f090803500ac716026a03a000a032002802a00ba01a369806256695ae55895a256c85121934063002800280ca03a00ba01a369802a0cc8fbe0378fc100bc00a00a8332026a03a231802e07683ea041806239d402f002802a0cc809a80e800280c8daa366a02600b83560db967a8dda00a0298c2e1e89572681963100bc00280ca03a366a026355800a0cc82961e3802e02295ae1dc81224749d19022c78e0a5800a98e812274691d219c957a233957500bc3320a58a4202595ae558867200895b63e395b900ac302002808a00a84720599f0a020846a03e9dd20b8800280c802e0fda02602a84b279640ab05080aa669a66100bc6d200b8c0d00ac00280c800a00a834602083e61b4802e125816d022c00280c80e6746800a06b809a0229e9e0b782a22b59fba02995528028976160a035022ddd27468056000a03202290221ac815e796814a12c9f2d022c00280c800a7469dd2026a03a403808a36a848e7c282ba1e388ca044408b403808a0819d1a774800a06ba03a000a03211a80b68098d9a15f9fba03d83d27c282ba1e3894e044c1da80640f7366959a05c82323b3841102dd00e8619d1a000a03200280b656695ae5688aaa2858afe46ea26252c994213640b73019d1a000a0320dc853216f945615e8415026c00280c800a20b809a1e380b62b79dd20019022858a18640386767b580f60cc811274681820ae9e5a12f9f09044c00a0599f0a2f5993e00291e27eea67e9a79e5a0be9ffd03dc78e0a580f61429d1902dc00280ca03a809809a0028ade0188d9a56c95ae43ea22a029a0d246f921e36088c6237a316) (ReplayFast.packedGroup 6 0x11d8d7e35ba0290a3ce62088c926059421371d9be235b9c85024c09219f41d304981ed065c5820844093024a23215c84d5031c4ea04082c1024c17610c801a0a3845e0f08bca0d184362a1836a06f809207481961f8822207b80c606382c1065cf2e0f082b210c801a0a3845e11681662a1892614f81ee1f4819514fc34604081c626c82c110cc0922f2a0f613a43c3142853d0b3cc6a10c415b0d28bbe0f0805205694462a68c820b782ce1628555168c4768058d6a807459b15c8461165c65a0a2411b23b88da02598320e89a720469769163c4b207b45870628ada31484d515ecb422d2854d15bc96e2a48ed201345677538d72752455b2f9823d154cdea059454b0af8131151c6ee3778165111c2a60df8445147cd265704267099851d150ca820b7453f28b828d00bc4da04e802d14eca2e378453702184e514cdf4a35b9fd5004cd56004412f012812d022c08a059452335181650c9c9fe0c944ff13f8165147c18213645170a988bd144c1a207b416702581650f8c2a622d401b0f880190dfc37e006410f0438019022c08a006411f0478019040c102006450b24b8019140c92a00644fb23f8019075c1d600641eb07a8019077c1de00641e30788019042c10a00641a3068801903fc0fe006419b0668019064c192006418f0638019071c1c600641cb0728019058ca92058430f27f830d016c056016417f2e2817d13dc4fe11844ef1e3874d13ac78e1d644e71e38751137c78e318402f201802d136c7f600b44471fe802d109c73200b43e3248802d0dfc90a00b410f043802d047c11e00b426730a802d08dcc3a00b42231fa802d07cc7e600b4103040802d060c77a00b416f28f802d03ec0fa10941672dd89a2060822228593fa46ca1220599c1205b4167268816607c42230c6826507cc99219c8221060c16608d8b7e268416726881f20598236613899660fa0d246ca1227048181059c9a20c682660598612111429b7099bde1b19c6107cc9a208d837e26581f2264a15e06042370a684da08d84de2688f9225084460f88b95137c29a09982361848a05136e24e1f1a35608d86722b88e0e39785366a04237264829a099a35660f87c608d8a0511ec47a00644d7094866d087c6c67719d120879f29102c55a102449b2749ea9124cc4e00b448f00b8936006431b0c68019107c4a207bc1ee006413b04e841e00681de11c444f17785d9107d1028c8991d0ffcd4e0b343e3111826617f860608843df57487a21ec9ced083c7fe00b83de0f8820e73e43e31e887b273d43df1ff802e7df9cfe1e99f6d04ed55204e88a10f6e0a675487ae81d438b0f882ca3c0435b10f84610cedd86756a66275d43130c483590cce65e11841db0b38436076432f13c877e0ff432b7c69e367d29f4e0ce9f450c8cbee2f988bd058c9d20589bb50c3caa68e042f70dd80510bbca8e0ac8e5a15242d37339e6a1eb9e7d0b0c2260b742932629d11035cd522fd80d5083df6a1eb9f7d073d7ba5a586aa0cb41b7200802d06bcae22a74197130866105dc32a006412b11c8bb612541270658019037cdbe0ac400b1df8009029cbd695e408b24e802d00ae00e20e9dd5009ddf279da0667bd81422e89ae1006c01a00a8af2009808900ac02a0a4801a34d801a27c833200a829200680de56b408b27c833100ac01a3cb81260c881ae0228a2200a8a521cfa2321528b1221c82060f68e0e1c380a6261918e3078ffe49289a900ac1260c881ae006808a1828a222bc802a1f1830e3cb8e8604a80428ae8b0e1a081ce1c7853a17190f243d92464a1a33d04ac01a3cb8fca3f8874655a412704989f200641270cc80270a68019008c73e11c401b008894202280960b0812655a801a0a488320e2401b25081264b5809655a80220a581ce02282c2006812a57e8e1246c91b67518c1e05da2460bd82d20bb97ea3a48e8e26581b60298e0e2d688ae15b820e0098b921ee865e57b41772508126025848e55a412b2508126025956a0088296073808a0b08af200a87c61238f1226581b60298e0e2ad812a75197ea34f82f634495f205da10a292802e21995ed04ac2c22ad8126008894245e92661d08f420818caa88c95ed049c02202280960b0868a7048e9604992824a182ee14e8c1e473844e560841e02983de2ad8a0a04a9561113c02202282c27049286473812614e834211341b7008829602584928218331008c08a0b0802225081ae0c895fa0b0809656081b656b449711c86e2118449312489422db9595124c0a602283420b0438b1c7860a0e2a231123c68e022444f029841f0a585a2265824a0a48c9e10740130ac80110e2c206092876d0b0cb6e56e42a71dd802d06dc36a18e985a2968f128ec9266094804a0a9844e32682c23d081b6383838a1748ad10f9d66e00b43df0c380a60c881ae00a829256183de182859a45f8caa081a23255d430328d802d0a4c3021c183020c881ae0f9894258085fe1a7853a2c396920d08291122c8c623981350c0d682))) (q (q (ReplayFast.packedGroup 6 0xe413b006813904ac03a0068129122c48a00e449700e801a1254113006811200e40130048039058c01a0588039039c03a00680e50abc2ae00e43bb0ee803908bc22e00e429f006829d112c03a0068449070c1c200e45331938039148cc2600e450b00687c9140c01a1ce44ff00698690e2c01a0e2803913ec6ce00e44f351f80390d6c35a00e44db2fa80390d2c03a00683490cac01a0ca8039055c01a05544b734f8039119c01a915430b00e801a0c242ff0bf80390bbc01a0bb8039110d27200e442797a8039107e32a00e441300e801a99b440b3458039100cd6a00e43fb34980390fac01a67343af35d80390e7cd6200e438332a80390dec01a48d80390ddc01a635437300697550d5c01a69943530069a6d0c5c01a5f742f3006946d0bac01a10442cb00698250b1c01a5c042c300683f90afc01a67142b700683e90accd7a00e429335b80390a2c8d200e42872398039099cd7e00e424f35c8039092cd6600e424323a8039088cd8200e421b302803907ec8ee00e41db0068355074c01a5b441bf0068315067c01a5d8419b00696a9065c1d200e40d70358039063cd8600e417f006982d049c01a32c40ab02a8275022c19a093408305fa71100ec01a13f803a25082520628b6e8d5819611a84625548376049819e07b808a0ad824a02082de15f858a0a48efa0dc408309484620dd818a2a1840a5118082161412706381260b0840a013419f0af81ed065c43e0ba846902ac01a02a83e9059c31a0c140d305d836d02dd6be19c979d02ac0ae07e40830139a560b280a900fcae20bc403b00e84fe06285e213f818a078803a071803e0598252110846a210841e0ba808209983820a280b615f93fe065403f13f803e13f81e200e81c60ac825211084ce0f3808302e84fe062841e11084ce9be808202c80d215ba63606f8222086854900ec1c607881da0a1819e2508372090835200e9fe677182c67f4435302483510b1de5605084fe7d4806e20ea611090c2c609043730c684650a1c4fe00f41db0d481e2071837214882660a184fe06283f60de846a2ef81d90dec01a10084fe062845a05585520b98ae62c2837a188437313f83520fd83ce151845a133435313f84310d1c8260b040fb02480fa2d083722f1926e13640fb02480fa0d4926e3c08b5627a80b206d40fb397809203e81a606d89ea0608e1e3c0839e10f802211a40fb02480fa078822103ec3ce02080be0eb8e4615d80920d180b213c84263a880fa10f8f06074848e0c0985612d81590ebc35249b83ad136c0d29bc81b50c0c30213644f7355859d13acd56156428f355828d137cd56165423f355823d130cd569b5416715e816512ecd5697444ab35584dd04acd5604a44973558495044cd5604441633558161039cd56039422f355822d112cd56112444313d8165109c54e059441f2248165100c686059419f06781650e2cd5617943834e781650d6cd56354434b355a1590cacd56553430b35586d50bfcd5621742ef3558b610baca3205942bf36f81650adcd9205942b336381650a2cd8a059428734e8165099cd42059424b36d8165074cd560ac40d73558289026c3f61008471014dcba78e87ae790404308d877d008cb12037401b01081ea00681d2008401b01081ea10c804200681ea00fc25211a401b010845e0c68ade07a818a07581e2026850213e850a006885a2ef8a4e11689b20ac8b5e0da82c200f805216480d6133403f00f81be0b782ea162857e0e284660a442277de9d061eb9f99074c0421178b3e162a231026c09a0da809a2ec847a010850a006823e15681d62fc8252133409b11e8431010c47a2b7809a21b881688c8266074881a0928c7a01082b606281a6046c102089404302694a6010882e074881a05d824a1cf8a2a026a2325298ade21b881604684ae130846207b857e0a382b20a1428f2f983f608f411b081816605d831a0e0804212e84ae130811a7c49df27ce9e764988005099d946026c09a88c424b0308871074c24a88c853a074809a65141d3092816606c843211682669be81d1099c18a089a23107ce6fa08940c703181f20ca424b05d80ba2cd8c5a0ac40cb0af80ca07b422305b8265084e06a7dd8d7e81841f335f8f19031c5327fa409b02e80c20248bba0628ade0c2809a07b808e09280c5030c09211c40bb11e8009021cde6088403b05d82e5002c34a2ca834a00e809211884420d6841e02484620d3845e14f808697c856a13a914615182fe07c802228b80ba2b98b1600282be0b040bb0ac828d00ec41e0218ad6024809a117853e0d6818a8c7804e02e803a04040bb062809211c845e14f802228b80ba48c800a03040bb024847228b80ba021845e03f82120a389960a242130598426258845e14f823e13787e20bb8211107c45e024846212a81ed0d2c092117834a021841e118434b117853e15a82de0248462128845e026834a1ba81ed14fcbba2eb854511dcc7a20841cf07397b5117c09207a843309484610f0c5a2) (ReplayFast.packedGroup 6 0x299fee086811e04b40a70258501023c0a602380163ce80960c684fe17f99f263e804a0da812a18540a7023801618280ae025831a5ac408f0238017029957e00580ba250823102ec0a609082a9005c0a61a3853246d916646ca1220908aba0e084da3c2912e8da97ea22b8a6e0b58e9237c840a21388561bd806e2e6815e408901a47590320058185029c0a63ce825211e811221a85f1029c2423ce82e62ae80960c6827e5ae825211e8a1600881123c493ba0c28b4614a97ed028cf3a021408f02580a9021c19601fc47a094844a0088ada0cc830a10d407b02384e501cc2da0d2405f0848402817405776c9f267a49f7a05287ce8609025010cbb60de403b2e98c7a1048be62b8823a05c84b9008c46a11c80921328d2e00883ba779a0760e7a07a12c827a00e9e6a138888200fc14208086b1008c47202497d234b84ca11a818a0089dfe0eb839e0e09df67808bb22f9856200f803a0df871213784ba0fc826e07d86c60d8403b2f98c920d6402311c80921418d2e11a818a01b884a31781d60789e8613886b20279022861900e00883da03b40237208bb20089f162fc822e5b0823e10f816e01082f65dc402399c82ba137a0b1002c00e07b9df2750805600880327bd84620018c86823832a3ce803a819846212c800900ec51a8084033750845a7ce814a11f9022406a186868839a9a29f1212fa099008c00e07b846a12c81b1003c1de078800d007cc0600180861188c7a15fa362039400f7e39df2003847206ca09602483ae819a08e09c8bb20a3400f00381c679d400f77c800e8329ef5003ddf2024845a819866a7ce400702e8b8a01480069c4840200e800e7759dce1179dca0cd908286fa6621299d8d003c00601480ba2e2803a9c4835e420908686f90ce998800e9a384ae1299d91003cb8a0d79092404a7121009dee1179de201e81e205a9ca9001c0060788006117805202e8402075801e00380221eb9752420a1be12989de78a4023001800e11581d61178c060b4845a030821a02e8b8a7249cbe73286764238032878871238e8f3a008400f014840202e800611781d60078b8a129805e7249cb601a9ae200380a5017cb8a5d4805e42490120bf80ee0289d5d007cc067319e6657d9d6a06a8281001c05202e8b8a100803a001807219d806a424901200782fe0609d39007c052100845600e801e1639711007c05202e840201c8676423904e2e29ae2007806a00e8bba04984ee023897206082167a9407300e818277b400702e845a321845600e834e04e807e03f811e04281c60868b8a3269d6679d9e6219d9ae2030908e424813e007814e79ca1e240a804e01c8006783864a07f8e3237e9e4d01fcc8604e80ba2e2845a1158c9a00e81c602581760c69d6679d9b2a79886766b880c2420908e424813e003801e053814679ca1be878902a01c8006783884601f80de08681321e487aa19280be38c8e3a78b8f1637c8f3a8d28a7609a81cd037c34e04640bb32180ba04e8052100845a00e80de7bb9d827b784a67ad81ca0559e1d072c1c602e40df07880bb014840211680ba037845e30c81d612981c9080c09e0c741cb05d801a22081ca1eb9cb272584c673541cb7ac9d7e1319e19037c052100845a00e80dd02ec052100845a00e80ba037c1827bb40bb014845a11781d602e84a60379cb27379c96735815701b927a85e40df301882a0379d5a784942278640df3ae9006402a1be3d7a17a0ce40bb1009ee27399e22762806e0804053116845600e80527af845e7ae80ba73687ae0df8156075845e7ae9cda1eb848e7b380c27b29d7a6d09b4678586b2408a17e6839e8a03782da2a740df7b38f4e03740bb1158052116803a0789ebd014c052115803a76880ba0789c9902ec456014803a768845e76787ae2cb809e0759d61014c456301824a014820e06080b9014c1ca115845e05080520759e39014c1420038c06115824a117824e0758051093c4562cb81d672e424b115806a00e81ca003814202981e278f84a27c141cb2e29ae1030cf5204a403b099803a0308456321845a072813a7679eba2e2a7120719e39072c0c21168456099824a231818276b9ec6740828200383d5060c45616340c3099803a09381820309f71060c452120824a09388c63019dfa0ab8b8a9c49ae27a0800e07283d614e403b301870e23187a206981de00e824e0998b861e885ba76a403b1e88b86099824a11585ba76b826611684562e187a20c0870e2318c0606080390c0ddb27b3806a14b403b11587a21c388c630184b210883020c28039108c26676c842279243030a983020654183060802e0c0816e035418306082a600e413b04e8bba0de42ff6bf9ae104dcbba0bf841204d403b13d8039137c4ea00e428f0a38039031c0c600e4213084803905ec17a00e41b306c8039130c4de00e423f08f8039006c03a00684c10f0c3c200e451f1478039139c01a1394537006853513bc01a13b453b159803900bc01a00b44bb12e803912ac4aa)) (q (ReplayFast.packedGroup 6 0x11802600080960a1847a00e801e00a803613b851201380c2001404f0118286116804e7e19da27da9f1e1c6871205297b205783ce40680f27c1404f00280460f082861b1805e1c481c65ec83ee031401f0029f8e808a08e1b1801e7f9402b11e803a00a400701180260a1847a118800677aa08a7b98b9e015403b2188bbe018402b0118c7a0a1847a009817606284122b8802a13083fd00ac7d2002800612ba0167df86be8124027011847a00080960a181760628aea301806a0098d122f984ba00a8c9a31e848600e8412088877e3b99226032a21e0d9915e10e81a2518831a1b781ee60e96b203687c21b6402b11e802600a846a026858d009c47a0098037062803608a82465e081920224027009803715081a222e4027011828611e806a13b806600a8c060628aea0b681a207b80fe02683f6042834a11880360098f4e013402b11e806a068802901acba62ec8471000c47a0004063011828611c84623218006125832a2de9ee677a80579c481a279b40030008431013caea019915a22f89ea01381fe1e0839500dc046002828611c8c9a118818a38380c204a81168089f8e77ca08e04186c601a803a7f9a09a3b8849e12a9f12101875e7504003024800215080a2011817655f800215093fe2598aea0da81ae01180160a180361c499026c198f100dc196819402b0c8823d000c00a0118176018807a0b6818a15f807e0ac829200086c600d802a20e80567f3402b0159dc1000c0460b68176000805600a407f0118176018807a0a182da0628086767883e01f9f71021c04605d806201e82860b6818a20d883a76a807f015848a145882606e407b0028046048857e01e86c6143407b4e08045018c04600280627e381221b1857e7f9406300b845a05d82da0628aea01881963d380662a7882606881f207b40672748dc1018c2da05d802e06280572ef84123d480d62dc8572353839500bc02e002804601586c615f8035015c062000402f00b9da1005c1760058f3a00440170118f3a0658086094847a11881120248c6a0059fd27719f2a01b9875005c0460028f3a0218016065825211e846a9ae84621128bbe0c2842e15d8efa0a6807202486c67ea80562db823d018c046773884a801403f14c804500bc0469499f81002c1760c68096002802e0038306095847a0aa80a60be402f0118242059400b011800a0a1824205d828a0e882a602580aa05b841623181a214583e23528a8200f80ba00b403f01181760028286090809602a82760a283a223181a20f88516353806200f928e422a2ee29c8a5a34486564998d4a10581960db83823d08e0e0cb823601f8ef9018ca920a98aea05b86821068ab252f8ea214a844e0658baa0f9403f011800a09081760a283a2231828606885163448f861698e9603780d1002c00a003e36211e82521668b0d002c00e8d58009003c06605d8196003809601e803e097806202f4067011803e05d809601e816e065800e0db838202383a20df844604da095002c176065800e025807a00f829611e80ae00283b60df808e0e883c685783b100fc176025803e01980e2098838e18480ae0e440e305d8096019899601ec0460058311019c03e8d5809605d82620e386128ae839100fc04605d89721c4803e07881c6003853679881968019dde0508f3a0398066446403f05d803e038801100fc0461c4809605d829601e842a117801a22080e20659e6a74b803e77940e396e80e501ec0461c4897205d807a749a06677780e206580d63ce80e608182a24ff9fc64468eea3b7814a81788fa00183dd039c0461c4809605d910e703917a09da3b2037e2ba079407b02484ee01e8bae2ee8bc24ff846e11c88fa120819605e40bf02383bd02ecf2e2f9852683e84d61578385028c1a20f8408f0118f122ae838205b881207084fa3019162499884e3d0870e3838eae06d4063011816e0df844604d841d011c06201181da02582ea05d82b60c681be184a2ba0b04047025804602381760b24047023804605d831a0dc4047023806205d83528ae8b0e01182bd023c08e01880a202e868e18498be32983ea4a38f8234483fa0d581a20dd804a7d040bb028808e28580621a399de62f895e329928e9ac8f823a383fa8d582f2142a0d2869a36246c82d6081912e0c391f20968e2d028c08e018817e8d582f2028a2ba0c540a396e8325023c0a2023831a8ae82c5028caf2023831a066829e0aa88c60e281fa07482a6124816e00b408f018831a06740630188096028806225080960c581760b280f602340af11e80a5018c94202380ae8d582f20d08b6e01840af0c682e205d829e0dc89962ab82f227f894296882c5029c2521a985f204440a30c68199023c9420b080960ba81760c681be18482b5005cf3a0e082e602880160239c2a7099ff20299dc68d59a7e0bb8ac61199fd27a5883a01c9fe607a8ad9029cf3a028801602382e60e09ff20299c2670a836a02b832a2e98f3632080723b08e0102bcf3a028801602382e6) (ReplayFast.packedGroup 4 0x6b69d627679c9a765807205486f6016809e0cf82ce75b90ba85f900e3f683a608280e901bc06a07581e2008845e010811231e805211881622ef80767929b1278e9cba78c82e601c806e4c6814a05b815e789902203ea17e3b783aa0e94077008806a11781d60788042044814201d901a86882ce0659f2501dc1421ac815e01b9cf5014df227909da673f80767e54043321845a014832a0109e4276980827b0406b00880060119f8e0b9806a32180520ca9f7d01aceb26f19bc20c2844a11880922ef9f6a01c842e7a3857602e9f89008c196008404701a807e01840230088045005c01602d40cb00596dd002c21e00240c71478045030c10600240bf13c804502ec01627240af12d800902ae43e01140a32048045026caaa011408f1b18009022c016676408700599f501fc28a011407b0a1804501ac242011406700598e5018c01669d405f00598fd015c0165e1404f00596bd00ec0165c64037005979100bc68e002402b0059849009c0165ee401f0059835001c37e000c47a06280021448ae2001810207183460f8400300580060258002144811e5ee400711e8002025800611c80262b8801d009c0460a1847a0018472024802e0b7401f005836a5ee4007))))) (q (q (ReplayFast.packedGroup 3 0x45b8021007c00600780231d980c5005c0160c68035005c31a001801601580aa081809601393fe001807a1d182aa00e40170258996005400705d847a09480220c284620448c7a001811e071810e040815a1334007008811231e84622ef809200f800606981d60588196004852202380721038441001c022118831a0258006011802610a819600c9df1009c0220448c7a118831a025800613384d20f486820328026017806602698be028842500fc0960088c9a00180460108c06063921a489a21e00f802a02b8061010c02201a845e07581e201084620448c7a0588bbe014806e) (ReplayFast.packedGroup 2 0x845e001801a2ba81a20298252065846a11881120c28d4a11d849a13389c627a80b203383d200483ca0028225000c096005802a0008062001807a06580be00ba39a02140170008016025800601e809a5b591b245b8196808801e0088066012861203086a60224023001809a5b591b2)) (ReplayFast.packedGroup 0 0xe05d847a)))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check1 : (runProg 6 (evenMask 217) (after0,get4 after0 0) part1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1.H2 := by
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
  have Z150:=zu 3 0 [2,11,35] (by decide)
  have Z156:=zu 3 0 [1,11,35] (by decide)
  have Z162:=zl 3 0 [2,1,7,11,19] (by decide)
  have Z163:=zl 3 0 [2,1,7,11,35] (by decide)
  have Z164:=zl 3 0 [2,1,7,19,35] (by decide)
  have Z165:=zl 3 0 [2,1,11,19,35] (by decide)
  have Z166:=zl 3 0 [2,7,11,19,35] (by decide)
  have Z167:=zl 3 0 [1,7,11,19,35] (by decide)
  have Z173:=zu 3 1 [2,7,19] (by decide)
  have Z174:=zu 3 1 [2,7,35] (by decide)
  have Z175:=zu 3 1 [2,11,19] (by decide)
  have Z179:=zu 3 1 [1,7,19] (by decide)
  have Z180:=zu 3 1 [1,7,35] (by decide)
  have Z181:=zu 3 1 [1,11,19] (by decide)
  have Z182:=zu 3 1 [1,11,35] (by decide)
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
  have Z315:=zu 6 0 [4,14,38] (by decide)
  have Z318:=zu 6 0 [2,14,38] (by decide)
  have Z321:=zl 6 0 [7,4,2,14,22] (by decide)
  have Z323:=zl 6 0 [7,4,2,22,38] (by decide)
  have Z326:=zl 6 0 [4,2,14,22,38] (by decide)
  have Z329:=zu 6 1 [7,4,22] (by decide)
  have Z330:=zu 6 1 [7,4,38] (by decide)
  have Z332:=zu 6 1 [7,2,22] (by decide)
  have Z333:=zu 6 1 [7,2,38] (by decide)
  have Z335:=zu 6 1 [7,14,38] (by decide)
  have Z336:=zu 6 1 [7,22,38] (by decide)
  have Z340:=zu 6 1 [4,14,22] (by decide)
  have Z341:=zu 6 1 [4,14,38] (by decide)
  have Z342:=zu 6 1 [4,22,38] (by decide)
  have Z343:=zu 6 1 [2,14,22] (by decide)
  have Z344:=zu 6 1 [2,14,38] (by decide)
  have Z345:=zu 6 1 [2,22,38] (by decide)
  have Z346:=zu 6 1 [14,22,38] (by decide)
  have Z348:=zl 6 1 [7,4,2,14,38] (by decide)
  have Z384:=zu 7 1 [6,3,15] (by decide)
  have Z385:=zu 7 1 [6,3,23] (by decide)
  have Z386:=zu 7 1 [6,3,39] (by decide)
  have Z387:=zu 7 1 [6,15,23] (by decide)
  have Z388:=zu 7 1 [6,15,39] (by decide)
  have Z389:=zu 7 1 [6,23,39] (by decide)
  have Z396:=zu 7 1 [3,15,23] (by decide)
  have Z397:=zu 7 1 [3,15,39] (by decide)
  have Z398:=zu 7 1 [3,23,39] (by decide)
  have Z399:=zu 7 1 [15,23,39] (by decide)
  have Z402:=zl 7 1 [6,5,3,23,39] (by decide)
  have Z406:=m.sepC 8 (by decide)
  have Z455:=zl 8 1 [9,10,12,24,40] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z463:=zu 9 0 [8,11,41] (by decide)
  have Z474:=zu 9 0 [11,1,41] (by decide)
  have Z480:=zl 9 0 [8,11,13,1,25] (by decide)
  have Z484:=zl 9 0 [8,13,1,25,41] (by decide)
  have Z485:=zl 9 0 [11,13,1,25,41] (by decide)
  have Z486:=zu 9 1 [8,11,13] (by decide)
  have Z488:=zu 9 1 [8,11,25] (by decide)
  have Z491:=zu 9 1 [8,13,25] (by decide)
  have Z492:=zu 9 1 [8,13,41] (by decide)
  have Z496:=zu 9 1 [11,13,1] (by decide)
  have Z497:=zu 9 1 [11,13,25] (by decide)
  have Z498:=zu 9 1 [11,13,41] (by decide)
  have Z499:=zu 9 1 [11,1,25] (by decide)
  have Z501:=zu 9 1 [11,25,41] (by decide)
  have Z502:=zu 9 1 [13,1,25] (by decide)
  have Z503:=zu 9 1 [13,1,41] (by decide)
  have Z504:=zu 9 1 [13,25,41] (by decide)
  have Z505:=zu 9 1 [1,25,41] (by decide)
  have Z512:=m.sepC 10 (by decide)
  have Z559:=zl 10 1 [11,8,14,2,26] (by decide)
  have Z565:=m.sepC 11 (by decide)
  have Z567:=zu 11 0 [10,9,3] (by decide)
  have Z568:=zu 11 0 [10,9,27] (by decide)
  have Z579:=zu 11 0 [9,3,27] (by decide)
  have Z586:=zl 11 0 [10,9,15,3,27] (by decide)
  have Z587:=zl 11 0 [10,9,15,3,43] (by decide)
  have Z588:=zl 11 0 [10,9,15,27,43] (by decide)
  have Z590:=zl 11 0 [10,15,3,27,43] (by decide)
  have Z591:=zl 11 0 [9,15,3,27,43] (by decide)
  have Z593:=zu 11 1 [10,9,3] (by decide)
  have Z596:=zu 11 1 [10,15,3] (by decide)
  have Z602:=zu 11 1 [9,15,3] (by decide)
  have Z608:=zu 11 1 [15,3,27] (by decide)
  have Z609:=zu 11 1 [15,3,43] (by decide)
  have Z615:=zl 11 1 [10,9,3,27,43] (by decide)
  have Z710:=zu 13 1 [15,9,45] (by decide)
  have Z722:=zl 13 1 [12,9,5,29,45] (by decide)
  have Z724:=m.sepC 14 (by decide)
  have Z738:=zu 14 0 [12,6,30] (by decide)
  have Z746:=zl 14 0 [15,12,10,6,46] (by decide)
  have Z747:=zl 14 0 [15,12,10,30,46] (by decide)
  have Z748:=zl 14 0 [15,12,6,30,46] (by decide)
  have Z749:=zl 14 0 [15,10,6,30,46] (by decide)
  have Z758:=zu 14 1 [15,6,30] (by decide)
  have Z776:=zl 14 1 [12,10,6,30,46] (by decide)
  have Z804:=zu 15 1 [14,13,11] (by decide)
  have Z805:=zu 15 1 [14,13,7] (by decide)
  have Z806:=zu 15 1 [14,13,31] (by decide)
  have Z807:=zu 15 1 [14,13,47] (by decide)
  have Z809:=zu 15 1 [14,11,31] (by decide)
  have Z811:=zu 15 1 [14,7,31] (by decide)
  have Z814:=zu 15 1 [13,11,7] (by decide)
  have Z815:=zu 15 1 [13,11,31] (by decide)
  have Z816:=zu 15 1 [13,11,47] (by decide)
  have Z817:=zu 15 1 [13,7,31] (by decide)
  have Z818:=zu 15 1 [13,7,47] (by decide)
  have Z819:=zu 15 1 [13,31,47] (by decide)
  have Z828:=zl 15 1 [14,11,7,31,47] (by decide)
  have Z883:=m.sepC 17 (by decide)
  have Z904:=zl 17 0 [16,19,21,25,1] (by decide)
  have Z905:=zl 17 0 [16,19,21,25,49] (by decide)
  have Z906:=zl 17 0 [16,19,21,1,49] (by decide)
  have Z908:=zl 17 0 [16,21,25,1,49] (by decide)
  have Z920:=zu 17 1 [19,21,25] (by decide)
  have Z921:=zu 17 1 [19,21,1] (by decide)
  have Z922:=zu 17 1 [19,21,49] (by decide)
  have Z923:=zu 17 1 [19,25,1] (by decide)
  have Z924:=zu 17 1 [19,25,49] (by decide)
  have Z926:=zu 17 1 [21,25,1] (by decide)
  have Z927:=zu 17 1 [21,25,49] (by decide)
  have Z932:=zl 17 1 [16,19,21,1,49] (by decide)
  have Z936:=m.sepC 18 (by decide)
  have Z957:=zl 18 0 [19,16,22,26,2] (by decide)
  have Z958:=zl 18 0 [19,16,22,26,50] (by decide)
  have Z959:=zl 18 0 [19,16,22,2,50] (by decide)
  have Z960:=zl 18 0 [19,16,26,2,50] (by decide)
  have Z962:=zl 18 0 [16,22,26,2,50] (by decide)
  have Z967:=zu 18 1 [19,22,26] (by decide)
  have Z968:=zu 18 1 [19,22,2] (by decide)
  have Z969:=zu 18 1 [19,22,50] (by decide)
  have Z970:=zu 18 1 [19,26,2] (by decide)
  have Z971:=zu 18 1 [19,26,50] (by decide)
  have Z979:=zu 18 1 [22,26,2] (by decide)
  have Z980:=zu 18 1 [22,26,50] (by decide)
  have Z981:=zu 18 1 [22,2,50] (by decide)
  have Z986:=zl 18 1 [19,16,26,2,50] (by decide)
  have Z1016:=zu 19 1 [18,17,23] (by decide)
  have Z1017:=zu 19 1 [18,17,27] (by decide)
  have Z1018:=zu 19 1 [18,17,3] (by decide)
  have Z1019:=zu 19 1 [18,17,51] (by decide)
  have Z1022:=zu 19 1 [18,23,51] (by decide)
  have Z1024:=zu 19 1 [18,27,51] (by decide)
  have Z1025:=zu 19 1 [18,3,51] (by decide)
  have Z1026:=zu 19 1 [17,23,27] (by decide)
  have Z1027:=zu 19 1 [17,23,3] (by decide)
  have Z1028:=zu 19 1 [17,23,51] (by decide)
  have Z1029:=zu 19 1 [17,27,3] (by decide)
  have Z1030:=zu 19 1 [17,27,51] (by decide)
  have Z1031:=zu 19 1 [17,3,51] (by decide)
  have Z1032:=zu 19 1 [23,27,3] (by decide)
  have Z1033:=zu 19 1 [23,27,51] (by decide)
  have Z1034:=zu 19 1 [23,3,51] (by decide)
  have Z1035:=zu 19 1 [27,3,51] (by decide)
  have Z1036:=zl 19 1 [18,17,23,27,3] (by decide)
  have Z1037:=zl 19 1 [18,17,23,27,51] (by decide)
  have Z1038:=zl 19 1 [18,17,23,3,51] (by decide)
  have Z1040:=zl 19 1 [18,23,27,3,51] (by decide)
  have Z1041:=zl 19 1 [17,23,27,3,51] (by decide)
  have Z1042:=m.sepC 20 (by decide)
  have Z1063:=zl 20 0 [21,22,16,28,4] (by decide)
  have Z1064:=zl 20 0 [21,22,16,28,52] (by decide)
  have Z1065:=zl 20 0 [21,22,16,4,52] (by decide)
  have Z1067:=zl 20 0 [21,16,28,4,52] (by decide)
  have Z1068:=zl 20 0 [22,16,28,4,52] (by decide)
  have Z1070:=zu 20 1 [21,22,28] (by decide)
  have Z1071:=zu 20 1 [21,22,4] (by decide)
  have Z1072:=zu 20 1 [21,22,52] (by decide)
  have Z1076:=zu 20 1 [21,28,4] (by decide)
  have Z1077:=zu 20 1 [21,28,52] (by decide)
  have Z1082:=zu 20 1 [22,28,4] (by decide)
  have Z1083:=zu 20 1 [22,28,52] (by decide)
  have Z1122:=zu 21 1 [20,23,17] (by decide)
  have Z1125:=zu 21 1 [20,23,53] (by decide)
  have Z1128:=zu 21 1 [20,17,53] (by decide)
  have Z1134:=zu 21 1 [23,17,53] (by decide)
  have Z1142:=zl 21 1 [20,23,17,29,5] (by decide)
  have Z1143:=zl 21 1 [20,23,17,29,53] (by decide)
  have Z1145:=zl 21 1 [20,23,29,5,53] (by decide)
  have Z1146:=zl 21 1 [20,17,29,5,53] (by decide)
  have Z1147:=zl 21 1 [23,17,29,5,53] (by decide)
  have Z1175:=zu 22 1 [23,20,18] (by decide)
  have Z1176:=zu 22 1 [23,20,30] (by decide)
  have Z1177:=zu 22 1 [23,20,6] (by decide)
  have Z1178:=zu 22 1 [23,20,54] (by decide)
  have Z1179:=zu 22 1 [23,18,30] (by decide)
  have Z1180:=zu 22 1 [23,18,6] (by decide)
  have Z1181:=zu 22 1 [23,18,54] (by decide)
  have Z1182:=zu 22 1 [23,30,6] (by decide)
  have Z1183:=zu 22 1 [23,30,54] (by decide)
  have Z1184:=zu 22 1 [23,6,54] (by decide)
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
  have Z1200:=zl 22 1 [20,18,30,6,54] (by decide)
  have Z1201:=m.sepC 23 (by decide)
  have Z1222:=zl 23 0 [22,21,19,31,7] (by decide)
  have Z1223:=zl 23 0 [22,21,19,31,55] (by decide)
  have Z1224:=zl 23 0 [22,21,19,7,55] (by decide)
  have Z1226:=zl 23 0 [22,19,31,7,55] (by decide)
  have Z1228:=zu 23 1 [22,21,19] (by decide)
  have Z1229:=zu 23 1 [22,21,31] (by decide)
  have Z1230:=zu 23 1 [22,21,7] (by decide)
  have Z1231:=zu 23 1 [22,21,55] (by decide)
  have Z1232:=zu 23 1 [22,19,31] (by decide)
  have Z1233:=zu 23 1 [22,19,7] (by decide)
  have Z1234:=zu 23 1 [22,19,55] (by decide)
  have Z1235:=zu 23 1 [22,31,7] (by decide)
  have Z1236:=zu 23 1 [22,31,55] (by decide)
  have Z1237:=zu 23 1 [22,7,55] (by decide)
  have Z1238:=zu 23 1 [21,19,31] (by decide)
  have Z1239:=zu 23 1 [21,19,7] (by decide)
  have Z1240:=zu 23 1 [21,19,55] (by decide)
  have Z1242:=zu 23 1 [21,31,55] (by decide)
  have Z1243:=zu 23 1 [21,7,55] (by decide)
  have Z1245:=zu 23 1 [19,31,55] (by decide)
  have Z1246:=zu 23 1 [19,7,55] (by decide)
  have Z1253:=zl 23 1 [21,19,31,7,55] (by decide)
  have Z1254:=m.sepC 24 (by decide)
  have Z1275:=zl 24 0 [25,26,28,16,8] (by decide)
  have Z1276:=zl 24 0 [25,26,28,16,56] (by decide)
  have Z1278:=zl 24 0 [25,26,16,8,56] (by decide)
  have Z1279:=zl 24 0 [25,28,16,8,56] (by decide)
  have Z1281:=zu 24 1 [25,26,28] (by decide)
  have Z1283:=zu 24 1 [25,26,8] (by decide)
  have Z1284:=zu 24 1 [25,26,56] (by decide)
  have Z1286:=zu 24 1 [25,28,8] (by decide)
  have Z1287:=zu 24 1 [25,28,56] (by decide)
  have Z1293:=zu 24 1 [26,28,56] (by decide)
  have Z1335:=zu 25 1 [24,27,17] (by decide)
  have Z1336:=zu 25 1 [24,27,9] (by decide)
  have Z1337:=zu 25 1 [24,27,57] (by decide)
  have Z1341:=zu 25 1 [24,17,9] (by decide)
  have Z1342:=zu 25 1 [24,17,57] (by decide)
  have Z1343:=zu 25 1 [24,9,57] (by decide)
  have Z1347:=zu 25 1 [27,17,9] (by decide)
  have Z1348:=zu 25 1 [27,17,57] (by decide)
  have Z1349:=zu 25 1 [27,9,57] (by decide)
  have Z1353:=zu 25 1 [17,9,57] (by decide)
  have Z1354:=zl 25 1 [24,27,29,17,9] (by decide)
  have Z1355:=zl 25 1 [24,27,29,17,57] (by decide)
  have Z1356:=zl 25 1 [24,27,29,9,57] (by decide)
  have Z1358:=zl 25 1 [24,29,17,9,57] (by decide)
  have Z1359:=zl 25 1 [27,29,17,9,57] (by decide)
  have Z1360:=m.sepC 26 (by decide)
  have Z1361:=zu 26 0 [27,24,30] (by decide)
  have Z1362:=zu 26 0 [27,24,18] (by decide)
  have Z1365:=zu 26 0 [27,30,18] (by decide)
  have Z1366:=zu 26 0 [27,30,10] (by decide)
  have Z1367:=zu 26 0 [27,30,58] (by decide)
  have Z1368:=zu 26 0 [27,18,10] (by decide)
  have Z1369:=zu 26 0 [27,18,58] (by decide)
  have Z1371:=zu 26 0 [24,30,18] (by decide)
  have Z1383:=zl 26 0 [27,24,30,10,58] (by decide)
  have Z1384:=zl 26 0 [27,24,18,10,58] (by decide)
  have Z1385:=zl 26 0 [27,30,18,10,58] (by decide)
  have Z1386:=zl 26 0 [24,30,18,10,58] (by decide)
  have Z1388:=zu 26 1 [27,24,18] (by decide)
  have Z1389:=zu 26 1 [27,24,10] (by decide)
  have Z1390:=zu 26 1 [27,24,58] (by decide)
  have Z1407:=zl 26 1 [27,24,30,18,10] (by decide)
  have Z1408:=zl 26 1 [27,24,30,18,58] (by decide)
  have Z1409:=zl 26 1 [27,24,30,10,58] (by decide)
  have Z1410:=zl 26 1 [27,24,18,10,58] (by decide)
  have Z1411:=zl 26 1 [27,30,18,10,58] (by decide)
  have Z1412:=zl 26 1 [24,30,18,10,58] (by decide)
  have Z1413:=m.sepC 27 (by decide)
  have Z1419:=zu 27 0 [26,31,11] (by decide)
  have Z1420:=zu 27 0 [26,31,59] (by decide)
  have Z1423:=zu 27 0 [26,11,59] (by decide)
  have Z1432:=zu 27 0 [31,11,59] (by decide)
  have Z1435:=zl 27 0 [26,25,31,19,59] (by decide)
  have Z1440:=zu 27 1 [26,25,31] (by decide)
  have Z1441:=zu 27 1 [26,25,19] (by decide)
  have Z1442:=zu 27 1 [26,25,11] (by decide)
  have Z1443:=zu 27 1 [26,25,59] (by decide)
  have Z1446:=zu 27 1 [26,31,59] (by decide)
  have Z1447:=zu 27 1 [26,19,11] (by decide)
  have Z1448:=zu 27 1 [26,19,59] (by decide)
  have Z1449:=zu 27 1 [26,11,59] (by decide)
  have Z1450:=zu 27 1 [25,31,19] (by decide)
  have Z1452:=zu 27 1 [25,31,59] (by decide)
  have Z1453:=zu 27 1 [25,19,11] (by decide)
  have Z1454:=zu 27 1 [25,19,59] (by decide)
  have Z1455:=zu 27 1 [25,11,59] (by decide)
  have Z1457:=zu 27 1 [31,19,59] (by decide)
  have Z1458:=zu 27 1 [31,11,59] (by decide)
  have Z1459:=zu 27 1 [19,11,59] (by decide)
  have Z1464:=zl 27 1 [26,31,19,11,59] (by decide)
  have Z1503:=zu 28 1 [30,24,20] (by decide)
  have Z1507:=zu 28 1 [30,20,60] (by decide)
  have Z1510:=zu 28 1 [24,20,60] (by decide)
  have Z1513:=zl 28 1 [29,30,24,20,12] (by decide)
  have Z1515:=zl 28 1 [29,30,24,12,60] (by decide)
  have Z1516:=zl 28 1 [29,30,20,12,60] (by decide)
  have Z1517:=zl 28 1 [29,24,20,12,60] (by decide)
  have Z1540:=zl 29 0 [28,31,25,21,13] (by decide)
  have Z1541:=zl 29 0 [28,31,25,21,61] (by decide)
  have Z1544:=zl 29 0 [28,25,21,13,61] (by decide)
  have Z1545:=zl 29 0 [31,25,21,13,61] (by decide)
  have Z1572:=m.sepC 30 (by decide)
  have Z1578:=zu 30 0 [31,26,14] (by decide)
  have Z1579:=zu 30 0 [31,26,62] (by decide)
  have Z1582:=zu 30 0 [31,14,62] (by decide)
  have Z1591:=zu 30 0 [26,14,62] (by decide)
  have Z1599:=zu 30 1 [31,28,26] (by decide)
  have Z1600:=zu 30 1 [31,28,22] (by decide)
  have Z1601:=zu 30 1 [31,28,14] (by decide)
  have Z1603:=zu 30 1 [31,26,22] (by decide)
  have Z1609:=zu 30 1 [28,26,22] (by decide)
  have Z1610:=zu 30 1 [28,26,14] (by decide)
  have Z1612:=zu 30 1 [28,22,14] (by decide)
  have Z1615:=zu 30 1 [26,22,14] (by decide)
  have Z1625:=m.sepC 31 (by decide)
  have Z1626:=zu 31 0 [30,29,27] (by decide)
  have Z1627:=zu 31 0 [30,29,23] (by decide)
  have Z1630:=zu 31 0 [30,27,23] (by decide)
  have Z1636:=zu 31 0 [29,27,23] (by decide)
  have Z1648:=zl 31 0 [30,29,27,15,63] (by decide)
  have Z1650:=zl 31 0 [30,27,23,15,63] (by decide)
  have Z1657:=zu 31 1 [30,27,15] (by decide)
  have Z1659:=zu 31 1 [30,23,15] (by decide)
  have Z1660:=zu 31 1 [30,23,63] (by decide)
  have Z1661:=zu 31 1 [30,15,63] (by decide)
  have Z1668:=zu 31 1 [27,23,15] (by decide)
  have Z1670:=zu 31 1 [27,15,63] (by decide)
  have Z1671:=zu 31 1 [23,15,63] (by decide)
  have Z1673:=zl 31 1 [30,29,27,23,63] (by decide)
  have Z1678:=m.sepC 32 (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1742:=zu 33 0 [35,37,41] (by decide)
  have Z1743:=zu 33 0 [35,37,49] (by decide)
  have Z1744:=zu 33 0 [35,37,1] (by decide)
  have Z1748:=zu 33 0 [37,41,49] (by decide)
  have Z1749:=zu 33 0 [37,41,1] (by decide)
  have Z1754:=zl 33 0 [32,35,37,49,1] (by decide)
  have Z1755:=zl 33 0 [32,35,41,49,1] (by decide)
  have Z1756:=zl 33 0 [32,37,41,49,1] (by decide)
  have Z1768:=zu 33 1 [35,37,41] (by decide)
  have Z1769:=zu 33 1 [35,37,49] (by decide)
  have Z1770:=zu 33 1 [35,37,1] (by decide)
  have Z1771:=zu 33 1 [35,41,49] (by decide)
  have Z1772:=zu 33 1 [35,41,1] (by decide)
  have Z1774:=zu 33 1 [37,41,49] (by decide)
  have Z1775:=zu 33 1 [37,41,1] (by decide)
  have Z1778:=zl 33 1 [32,35,37,41,49] (by decide)
  have Z1779:=zl 33 1 [32,35,37,41,1] (by decide)
  have Z1780:=zl 33 1 [32,35,37,49,1] (by decide)
  have Z1781:=zl 33 1 [32,35,41,49,1] (by decide)
  have Z1782:=zl 33 1 [32,37,41,49,1] (by decide)
  have Z1784:=m.sepC 34 (by decide)
  have Z1837:=m.sepC 35 (by decide)
  have Z1840:=zu 35 0 [34,33,51] (by decide)
  have Z1841:=zu 35 0 [34,33,3] (by decide)
  have Z1843:=zu 35 0 [34,39,51] (by decide)
  have Z1847:=zu 35 0 [34,51,3] (by decide)
  have Z1849:=zu 35 0 [33,39,51] (by decide)
  have Z1850:=zu 35 0 [33,39,3] (by decide)
  have Z1851:=zu 35 0 [33,43,51] (by decide)
  have Z1853:=zu 35 0 [33,51,3] (by decide)
  have Z1856:=zu 35 0 [39,51,3] (by decide)
  have Z1857:=zu 35 0 [43,51,3] (by decide)
  have Z1858:=zl 35 0 [34,33,39,43,51] (by decide)
  have Z1859:=zl 35 0 [34,33,39,43,3] (by decide)
  have Z1862:=zl 35 0 [34,39,43,51,3] (by decide)
  have Z1863:=zl 35 0 [33,39,43,51,3] (by decide)
  have Z1866:=zu 35 1 [34,33,51] (by decide)
  have Z1867:=zu 35 1 [34,33,3] (by decide)
  have Z1870:=zu 35 1 [34,39,3] (by decide)
  have Z1873:=zu 35 1 [34,51,3] (by decide)
  have Z1875:=zu 35 1 [33,39,51] (by decide)
  have Z1876:=zu 35 1 [33,39,3] (by decide)
  have Z1877:=zu 35 1 [33,43,51] (by decide)
  have Z1878:=zu 35 1 [33,43,3] (by decide)
  have Z1879:=zu 35 1 [33,51,3] (by decide)
  have Z1882:=zu 35 1 [39,51,3] (by decide)
  have Z1883:=zu 35 1 [43,51,3] (by decide)
  have Z1884:=zl 35 1 [34,33,39,43,51] (by decide)
  have Z1885:=zl 35 1 [34,33,39,43,3] (by decide)
  have Z1886:=zl 35 1 [34,33,39,51,3] (by decide)
  have Z1887:=zl 35 1 [34,33,43,51,3] (by decide)
  have Z1888:=zl 35 1 [34,39,43,51,3] (by decide)
  have Z1889:=zl 35 1 [33,39,43,51,3] (by decide)
  have Z1890:=m.sepC 36 (by decide)
  have Z1939:=zl 36 1 [37,38,32,52,4] (by decide)
  have Z1943:=m.sepC 37 (by decide)
  have Z1949:=zu 37 0 [36,33,53] (by decide)
  have Z1955:=zu 37 0 [39,33,53] (by decide)
  have Z1956:=zu 37 0 [39,33,5] (by decide)
  have Z1959:=zu 37 0 [39,53,5] (by decide)
  have Z1960:=zu 37 0 [33,45,53] (by decide)
  have Z1961:=zu 37 0 [33,45,5] (by decide)
  have Z1962:=zu 37 0 [33,53,5] (by decide)
  have Z1964:=zl 37 0 [36,39,33,45,53] (by decide)
  have Z1965:=zl 37 0 [36,39,33,45,5] (by decide)
  have Z1967:=zl 37 0 [36,39,45,53,5] (by decide)
  have Z1972:=zu 37 1 [36,39,53] (by decide)
  have Z1975:=zu 37 1 [36,33,53] (by decide)
  have Z1981:=zu 37 1 [39,33,53] (by decide)
  have Z1983:=zu 37 1 [39,45,53] (by decide)
  have Z1990:=zl 37 1 [36,39,33,45,53] (by decide)
  have Z1991:=zl 37 1 [36,39,33,45,5] (by decide)
  have Z1992:=zl 37 1 [36,39,33,53,5] (by decide)
  have Z1993:=zl 37 1 [36,39,45,53,5] (by decide)
  have Z1994:=zl 37 1 [36,33,45,53,5] (by decide)
  have Z1995:=zl 37 1 [39,33,45,53,5] (by decide)
  have Z1996:=m.sepC 38 (by decide)
  have Z2003:=zu 38 0 [39,34,6] (by decide)
  have Z2006:=zu 38 0 [39,54,6] (by decide)
  have Z2009:=zu 38 0 [36,34,6] (by decide)
  have Z2012:=zu 38 0 [36,54,6] (by decide)
  have Z2015:=zu 38 0 [34,54,6] (by decide)
  have Z2017:=zl 38 0 [39,36,34,46,54] (by decide)
  have Z2018:=zl 38 0 [39,36,34,46,6] (by decide)
  have Z2020:=zl 38 0 [39,36,46,54,6] (by decide)
  have Z2021:=zl 38 0 [39,34,46,54,6] (by decide)
  have Z2022:=zl 38 0 [36,34,46,54,6] (by decide)
  have Z2032:=zu 38 1 [39,54,6] (by decide)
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
  have Z2078:=zu 39 1 [38,37,55] (by decide)
  have Z2079:=zu 39 1 [38,37,7] (by decide)
  have Z2080:=zu 39 1 [38,35,47] (by decide)
  have Z2081:=zu 39 1 [38,35,55] (by decide)
  have Z2082:=zu 39 1 [38,35,7] (by decide)
  have Z2083:=zu 39 1 [38,47,55] (by decide)
  have Z2084:=zu 39 1 [38,47,7] (by decide)
  have Z2085:=zu 39 1 [38,55,7] (by decide)
  have Z2086:=zu 39 1 [37,35,47] (by decide)
  have Z2087:=zu 39 1 [37,35,55] (by decide)
  have Z2088:=zu 39 1 [37,35,7] (by decide)
  have Z2089:=zu 39 1 [37,47,55] (by decide)
  have Z2090:=zu 39 1 [37,47,7] (by decide)
  have Z2091:=zu 39 1 [37,55,7] (by decide)
  have Z2092:=zu 39 1 [35,47,55] (by decide)
  have Z2093:=zu 39 1 [35,47,7] (by decide)
  have Z2094:=zu 39 1 [35,55,7] (by decide)
  have Z2096:=zl 39 1 [38,37,35,47,55] (by decide)
  have Z2097:=zl 39 1 [38,37,35,47,7] (by decide)
  have Z2099:=zl 39 1 [38,37,47,55,7] (by decide)
  have Z2100:=zl 39 1 [38,35,47,55,7] (by decide)
  have Z2101:=zl 39 1 [37,35,47,55,7] (by decide)
  have Z2155:=m.sepC 41 (by decide)
  have Z2175:=zu 41 0 [33,57,9] (by decide)
  have Z2176:=zl 41 0 [40,43,45,33,57] (by decide)
  have Z2177:=zl 41 0 [40,43,45,33,9] (by decide)
  have Z2178:=zl 41 0 [40,43,45,57,9] (by decide)
  have Z2179:=zl 41 0 [40,43,33,57,9] (by decide)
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
  have Z2365:=zu 45 1 [44,61,13] (by decide)
  have Z2435:=m.sepC 47 (by decide)
  have Z2456:=zl 47 0 [46,45,43,39,63] (by decide)
  have Z2457:=zl 47 0 [46,45,43,39,15] (by decide)
  have Z2458:=zl 47 0 [46,45,43,63,15] (by decide)
  have Z2459:=zl 47 0 [46,45,39,63,15] (by decide)
  have Z2460:=zl 47 0 [46,43,39,63,15] (by decide)
  have Z2477:=zu 47 1 [45,63,15] (by decide)
  have Z2479:=zu 47 1 [43,39,15] (by decide)
  have Z2481:=zu 47 1 [39,63,15] (by decide)
  have Z2482:=zl 47 1 [46,45,43,39,63] (by decide)
  have Z2505:=zl 48 0 [49,50,52,56,32,16] (by decide)
  have Z2521:=zl 48 1 [49,50,52,56,32,16] (by decide)
  have Z2522:=m.sepC 49 (by decide)
  have Z2626:=zl 50 1 [51,54,58,34,18] (by decide)
  have Z2628:=m.sepC 51 (by decide)
  have Z2645:=zu 51 0 [55,59,35] (by decide)
  have Z2650:=zl 51 0 [50,49,55,59,19] (by decide)
  have Z2651:=zl 51 0 [50,49,55,35,19] (by decide)
  have Z2652:=zl 51 0 [50,49,59,35,19] (by decide)
  have Z2653:=zl 51 0 [50,55,59,35,19] (by decide)
  have Z2654:=zl 51 0 [49,55,59,35,19] (by decide)
  have Z2659:=zu 51 1 [50,55,59] (by decide)
  have Z2660:=zu 51 1 [50,55,35] (by decide)
  have Z2662:=zu 51 1 [50,59,35] (by decide)
  have Z2663:=zu 51 1 [50,59,19] (by decide)
  have Z2665:=zu 51 1 [49,55,59] (by decide)
  have Z2667:=zu 51 1 [49,55,19] (by decide)
  have Z2668:=zu 51 1 [49,59,35] (by decide)
  have Z2669:=zu 51 1 [49,59,19] (by decide)
  have Z2671:=zu 51 1 [55,59,35] (by decide)
  have Z2672:=zu 51 1 [55,59,19] (by decide)
  have Z2673:=zu 51 1 [55,35,19] (by decide)
  have Z2674:=zu 51 1 [59,35,19] (by decide)
  have Z2675:=zl 51 1 [50,49,55,59,35] (by decide)
  have Z2676:=zl 51 1 [50,49,55,59,19] (by decide)
  have Z2677:=zl 51 1 [50,49,55,35,19] (by decide)
  have Z2678:=zl 51 1 [50,49,59,35,19] (by decide)
  have Z2679:=zl 51 1 [50,55,59,35,19] (by decide)
  have Z2680:=zl 51 1 [49,55,59,35,19] (by decide)
  have Z2681:=m.sepC 52 (by decide)
  have Z2734:=m.sepC 53 (by decide)
  have Z2737:=zu 53 0 [52,55,37] (by decide)
  have Z2742:=zu 53 0 [52,61,37] (by decide)
  have Z2745:=zu 53 0 [55,49,61] (by decide)
  have Z2748:=zu 53 0 [55,61,37] (by decide)
  have Z2751:=zu 53 0 [49,61,37] (by decide)
  have Z2756:=zl 53 0 [52,55,49,61,21] (by decide)
  have Z2757:=zl 53 0 [52,55,49,37,21] (by decide)
  have Z2759:=zl 53 0 [52,49,61,37,21] (by decide)
  have Z2760:=zl 53 0 [55,49,61,37,21] (by decide)
  have Z2762:=zu 53 1 [52,55,61] (by decide)
  have Z2764:=zu 53 1 [52,55,21] (by decide)
  have Z2769:=zu 53 1 [52,61,21] (by decide)
  have Z2770:=zu 53 1 [52,37,21] (by decide)
  have Z2771:=zu 53 1 [55,49,61] (by decide)
  have Z2772:=zu 53 1 [55,49,37] (by decide)
  have Z2773:=zu 53 1 [55,49,21] (by decide)
  have Z2774:=zu 53 1 [55,61,37] (by decide)
  have Z2775:=zu 53 1 [55,61,21] (by decide)
  have Z2776:=zu 53 1 [55,37,21] (by decide)
  have Z2777:=zu 53 1 [49,61,37] (by decide)
  have Z2778:=zu 53 1 [49,61,21] (by decide)
  have Z2779:=zu 53 1 [49,37,21] (by decide)
  have Z2780:=zu 53 1 [61,37,21] (by decide)
  have Z2781:=zl 53 1 [52,55,49,61,37] (by decide)
  have Z2782:=zl 53 1 [52,55,49,61,21] (by decide)
  have Z2783:=zl 53 1 [52,55,49,37,21] (by decide)
  have Z2784:=zl 53 1 [52,55,61,37,21] (by decide)
  have Z2785:=zl 53 1 [52,49,61,37,21] (by decide)
  have Z2786:=zl 53 1 [55,49,61,37,21] (by decide)
  have Z2787:=m.sepC 54 (by decide)
  have Z2789:=zu 54 0 [55,52,62] (by decide)
  have Z2790:=zu 54 0 [55,52,38] (by decide)
  have Z2792:=zu 54 0 [55,50,62] (by decide)
  have Z2793:=zu 54 0 [55,50,38] (by decide)
  have Z2795:=zu 54 0 [55,62,38] (by decide)
  have Z2801:=zu 54 0 [52,62,38] (by decide)
  have Z2804:=zu 54 0 [50,62,38] (by decide)
  have Z2810:=zl 54 0 [55,52,50,38,22] (by decide)
  have Z2816:=zu 54 1 [55,52,38] (by decide)
  have Z2817:=zu 54 1 [55,52,22] (by decide)
  have Z2819:=zu 54 1 [55,50,38] (by decide)
  have Z2820:=zu 54 1 [55,50,22] (by decide)
  have Z2823:=zu 54 1 [55,38,22] (by decide)
  have Z2829:=zu 54 1 [52,38,22] (by decide)
  have Z2832:=zu 54 1 [50,38,22] (by decide)
  have Z2834:=zl 54 1 [55,52,50,62,38] (by decide)
  have Z2840:=m.sepC 55 (by decide)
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
  have Z2866:=zl 55 0 [53,51,63,39,23] (by decide)
  have Z2867:=zu 55 1 [54,53,51] (by decide)
  have Z2868:=zu 55 1 [54,53,63] (by decide)
  have Z2869:=zu 55 1 [54,53,39] (by decide)
  have Z2870:=zu 55 1 [54,53,23] (by decide)
  have Z2871:=zu 55 1 [54,51,63] (by decide)
  have Z2872:=zu 55 1 [54,51,39] (by decide)
  have Z2873:=zu 55 1 [54,51,23] (by decide)
  have Z2874:=zu 55 1 [54,63,39] (by decide)
  have Z2875:=zu 55 1 [54,63,23] (by decide)
  have Z2876:=zu 55 1 [54,39,23] (by decide)
  have Z2877:=zu 55 1 [53,51,63] (by decide)
  have Z2878:=zu 55 1 [53,51,39] (by decide)
  have Z2879:=zu 55 1 [53,51,23] (by decide)
  have Z2880:=zu 55 1 [53,63,39] (by decide)
  have Z2881:=zu 55 1 [53,63,23] (by decide)
  have Z2882:=zu 55 1 [53,39,23] (by decide)
  have Z2883:=zu 55 1 [51,63,39] (by decide)
  have Z2884:=zu 55 1 [51,63,23] (by decide)
  have Z2885:=zu 55 1 [51,39,23] (by decide)
  have Z2886:=zu 55 1 [63,39,23] (by decide)
  have Z2888:=zl 55 1 [54,53,51,63,23] (by decide)
  have Z2889:=zl 55 1 [54,53,51,39,23] (by decide)
  have Z2890:=zl 55 1 [54,53,63,39,23] (by decide)
  have Z2891:=zl 55 1 [54,51,63,39,23] (by decide)
  have Z2892:=zl 55 1 [53,51,63,39,23] (by decide)
  have Z2893:=m.sepC 56 (by decide)
  have Z2916:=zl 56 0 [57,58,60,40,24] (by decide)
  have Z2942:=zl 56 1 [57,58,60,40,24] (by decide)
  have Z2946:=m.sepC 57 (by decide)
  have Z2947:=zu 57 0 [56,59,61] (by decide)
  have Z2949:=zu 57 0 [56,59,41] (by decide)
  have Z2952:=zu 57 0 [56,61,41] (by decide)
  have Z2957:=zu 57 0 [59,61,49] (by decide)
  have Z2958:=zu 57 0 [59,61,41] (by decide)
  have Z2960:=zu 57 0 [59,49,41] (by decide)
  have Z2963:=zu 57 0 [61,49,41] (by decide)
  have Z2968:=zl 57 0 [56,59,61,49,25] (by decide)
  have Z2970:=zl 57 0 [56,59,49,41,25] (by decide)
  have Z2971:=zl 57 0 [56,61,49,41,25] (by decide)
  have Z2972:=zl 57 0 [59,61,49,41,25] (by decide)
  have Z2973:=zu 57 1 [56,59,61] (by decide)
  have Z2975:=zu 57 1 [56,59,41] (by decide)
  have Z2976:=zu 57 1 [56,59,25] (by decide)
  have Z2978:=zu 57 1 [56,61,41] (by decide)
  have Z2979:=zu 57 1 [56,61,25] (by decide)
  have Z2982:=zu 57 1 [56,41,25] (by decide)
  have Z2983:=zu 57 1 [59,61,49] (by decide)
  have Z2984:=zu 57 1 [59,61,41] (by decide)
  have Z2985:=zu 57 1 [59,61,25] (by decide)
  have Z2986:=zu 57 1 [59,49,41] (by decide)
  have Z2987:=zu 57 1 [59,49,25] (by decide)
  have Z2988:=zu 57 1 [59,41,25] (by decide)
  have Z2989:=zu 57 1 [61,49,41] (by decide)
  have Z2990:=zu 57 1 [61,49,25] (by decide)
  have Z2991:=zu 57 1 [61,41,25] (by decide)
  have Z2992:=zu 57 1 [49,41,25] (by decide)
  have Z2993:=zl 57 1 [56,59,61,49,41] (by decide)
  have Z2999:=m.sepC 58 (by decide)
  have Z3047:=zl 58 1 [59,56,62,50,26] (by decide)
  have Z3052:=m.sepC 59 (by decide)
  have Z3056:=zu 59 0 [58,57,27] (by decide)
  have Z3067:=zu 59 0 [57,51,27] (by decide)
  have Z3073:=zl 59 0 [58,57,63,51,43] (by decide)
  have Z3075:=zl 59 0 [58,57,63,43,27] (by decide)
  have Z3077:=zl 59 0 [58,63,51,43,27] (by decide)
  have Z3078:=zl 59 0 [57,63,51,43,27] (by decide)
  have Z3083:=zu 59 1 [58,63,51] (by decide)
  have Z3085:=zu 59 1 [58,63,27] (by decide)
  have Z3087:=zu 59 1 [58,51,27] (by decide)
  have Z3089:=zu 59 1 [57,63,51] (by decide)
  have Z3091:=zu 59 1 [57,63,27] (by decide)
  have Z3093:=zu 59 1 [57,51,27] (by decide)
  have Z3095:=zu 59 1 [63,51,43] (by decide)
  have Z3096:=zu 59 1 [63,51,27] (by decide)
  have Z3097:=zu 59 1 [63,43,27] (by decide)
  have Z3098:=zu 59 1 [51,43,27] (by decide)
  have Z3099:=zl 59 1 [58,57,63,51,43] (by decide)
  have Z3100:=zl 59 1 [58,57,63,51,27] (by decide)
  have Z3101:=zl 59 1 [58,57,63,43,27] (by decide)
  have Z3102:=zl 59 1 [58,57,51,43,27] (by decide)
  have Z3103:=zl 59 1 [58,63,51,43,27] (by decide)
  have Z3104:=zl 59 1 [57,63,51,43,27] (by decide)
  have Z3105:=m.sepC 60 (by decide)
  have Z3141:=zu 60 1 [61,44,28] (by decide)
  have Z3150:=zu 60 1 [56,44,28] (by decide)
  have Z3151:=zu 60 1 [52,44,28] (by decide)
  have Z3158:=m.sepC 61 (by decide)
  have Z3176:=zu 61 0 [57,53,29] (by decide)
  have Z3179:=zl 61 0 [60,63,57,53,45] (by decide)
  have Z3181:=zl 61 0 [60,63,57,45,29] (by decide)
  have Z3182:=zl 61 0 [60,63,53,45,29] (by decide)
  have Z3186:=zu 61 1 [60,63,53] (by decide)
  have Z3195:=zu 61 1 [63,57,53] (by decide)
  have Z3198:=zu 61 1 [63,53,45] (by decide)
  have Z3205:=zl 61 1 [60,63,57,53,45] (by decide)
  have Z3206:=zl 61 1 [60,63,57,53,29] (by decide)
  have Z3207:=zl 61 1 [60,63,57,45,29] (by decide)
  have Z3208:=zl 61 1 [60,63,53,45,29] (by decide)
  have Z3209:=zl 61 1 [60,57,53,45,29] (by decide)
  have Z3210:=zl 61 1 [63,57,53,45,29] (by decide)
  have Z3226:=zu 62 0 [60,54,30] (by decide)
  have Z3229:=zu 62 0 [58,54,30] (by decide)
  have Z3232:=zl 62 0 [63,60,58,54,46] (by decide)
  have Z3234:=zl 62 0 [63,60,58,46,30] (by decide)
  have Z3235:=zl 62 0 [63,60,54,46,30] (by decide)
  have Z3236:=zl 62 0 [63,58,54,46,30] (by decide)
  have Z3237:=zl 62 0 [60,58,54,46,30] (by decide)
  have Z3301:=zu 63 1 [61,59,55] (by decide)
  have Z3302:=zu 63 1 [61,59,47] (by decide)
  have Z3303:=zu 63 1 [61,59,31] (by decide)
  have Z3304:=zu 63 1 [61,55,47] (by decide)
  have Z3305:=zu 63 1 [61,55,31] (by decide)
  have Z3306:=zu 63 1 [61,47,31] (by decide)
  have Z3307:=zu 63 1 [59,55,47] (by decide)
  have Z3308:=zu 63 1 [59,55,31] (by decide)
  have Z3310:=zu 63 1 [55,47,31] (by decide)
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
  have Z3323:=zb 0 3 (by decide)
  have Z3324:=m.conC 3 (by decide)
  have Z3325:=zb 0 4 (by decide)
  have Z3326:=m.conC 4 (by decide)
  have Z3327:=zb 0 5 (by decide)
  have Z3328:=m.conC 5 (by decide)
  have Z3333:=m.conC 8 (by decide)
  have Z3339:=m.conC 11 (by decide)
  intro h8 h16 h20 h22 h29 h63 h64 h70 h78 h80 h87 h90 h93 h94 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := negOk (f:=f) (i:=29) (fun eq => h29 ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u14 := (R u78 (m.sepC 13 (by decide)) 78)
  have u23 := (R u87 (m.sepC 22 (by decide)) 87)
  have u26 := (R u90 (m.sepC 25 (by decide)) 90)
  have u43 := (m.pinC 42 0 (by decide))
  have u107 := (m.pinC 42 1 (by decide))
  have u45 := (m.pinC 44 0 (by decide))
  have u109 := (m.pinC 44 1 (by decide))
  have u47 := (R u63 (R u45 (R u43 (zu 46 0 [44,42,62] (by decide)) 43) 45) 63)
  have u49 := (m.pinC 48 0 (by decide))
  have u113 := (m.pinC 48 1 (by decide))
  have u77 := (R u109 (R u93 (R u78 (zu 12 1 [13,28,44] (by decide)) 78) 93) 109)
  have bk1 := C4Bank424224423x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk43 := C4Bank424224423x43 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u43 (@R f) m.upC
  have bk45 := C4Bank424224423x45 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u45 (@R f) m.upC
  have bk49 := C4Bank424224423x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk65 := C4Bank424224423x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk107 := C4Bank424224423x107 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u107 (@R f) m.upC
  have bk109 := C4Bank424224423x109 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u109 (@R f) m.upC
  have bk113 := C4Bank424224423x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have good : Claims4 f s31749 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.1.2.1,(m.conC 6 (by decide)),(R (R (zp false [29,30,63] [] 0 0 (by decide)) u64 64) u94 94),bk1.1.1.1.1.2.1⟩,⟨Z1034,(R (zp true [19,47] [32] 0 1 (by decide)) u20 20),Z1034,Z1034⟩,⟨Z1887,(zp true [14,31,47] [] 0 0 (by decide)),Z1887,Z1887⟩,⟨Z2626,(zp false [27,30] [46] 0 1 (by decide)),Z2626,Z2626⟩⟩,⟨⟨Z174,(zb 27 1 (by decide)),Z174,Z174⟩,⟨(R u87 Z1232 87),(zp true [41,55] [32] 0 1 (by decide)),(R u87 Z1232 87),(R u87 Z1232 87)⟩,⟨Z2080,(R (zp true [19,59,61] [] 0 0 (by decide)) u20 20),Z2080,Z2080⟩,⟨Z2783,(zp false [3,23,54] [] 0 0 (by decide)),Z2783,Z2783⟩⟩,⟨⟨(R Z455 u77 77),(zb 53 4 (by decide)),(R Z455 u77 77),(R Z455 u77 77)⟩,⟨Z1420,(R (zp true [7,26,59] [] 0 0 (by decide)) u8 8),Z1420,Z1420⟩,⟨bk43.2.1.2.1.2.1,(zp true [31,35,41] [] 0 0 (by decide)),bk43.2.1.2.1.2.1,bk43.2.1.2.1.2.1⟩,⟨bk113.2.2.2.1.2.1,(R (R (zp false [5,54,63] [] 0 0 (by decide)) u64 64) u70 70),bk113.2.2.2.1.2.1,bk113.2.2.2.1.2.1⟩⟩,⟨⟨(R u80 (R u78 Z804 78) 80),(R (zp true [7,35] [32] 0 1 (by decide)) u8 8),(R u80 (R u78 Z804 78) 80),(R u80 (R u78 Z804 78) 80)⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(zp true [11,26,37] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,⟨(R (R (R Z2459 u16 16) u47 47) u64 64),(R (R (zp false [5,63] [40] 1 0 (by decide)) u64 64) u70 70),(R (R (R Z2459 u16 16) u47 47) u64 64),(R (R (R Z2459 u16 16) u47 47) u64 64)⟩,⟨Z3102,(R (zp false [17,57,63] [] 0 0 (by decide)) u64 64),Z3102,Z3102⟩⟩⟩,⟨⟨⟨bk65.1.1.2.1.1,(zb 9 0 (by decide)),(R (R (zp false [29,57,63] [] 0 0 (by decide)) u64 64) u94 94),bk65.1.1.2.1.1⟩,⟨(R u93 Z1076 93),(R (zp true [21,47] [32] 0 0 (by decide)) u22 22),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1960,(zp true [14,47,55] [] 0 0 (by decide)),Z1960,Z1960⟩,⟨Z2671,(R (zp false [29,51] [46] 0 1 (by decide)) u94 94),Z2671,Z2671⟩⟩,⟨⟨bk1.2.2.1.2.1.2,(zb 33 2 (by decide)),bk1.2.2.1.2.1.2,bk1.2.2.1.2.1.2⟩,⟨(R (R Z1276 u26 26) u29 29),(R (zp true [7,11,35] [] 0 0 (by decide)) u8 8),(R (R Z1276 u26 26) u29 29),(R (R Z1276 u26 26) u29 29)⟩,⟨Z2097,(R (zp true [21,31,59] [] 0 0 (by decide)) u22 22),Z2097,Z2097⟩,⟨(R u87 Z2820 87),(R (zp false [3,39,63] [] 0 0 (by decide)) u64 64),(R u87 Z2820 87),(R u87 Z2820 87)⟩⟩,⟨⟨(R u90 (R u78 Z502 78) 90),(m.conC 2 (by decide)),(R u90 (R u78 Z502 78) 90),(R u90 (R u78 Z502 78) 90)⟩,⟨(R u90 Z1455 90),(R (zp true [7,37,38] [] 0 0 (by decide)) u8 8),(R u90 Z1455 90),(R u90 Z1455 90)⟩,⟨bk107.2.1.1.2.2.1,(zp true [31,47,61] [] 0 0 (by decide)),bk107.2.1.1.2.2.1,bk107.2.1.1.2.2.1⟩,⟨Z2975,(zp false [6,23,51] [] 0 0 (by decide)),Z2975,Z2975⟩⟩,⟨⟨(R u49 bk1.2.1.1.1.1 49),(R (zp true [7,59] [16] 1 0 (by decide)) u8 8),(R u49 bk1.2.1.1.1.1 49),(R u49 bk1.2.1.1.1.1 49)⟩,⟨Z1772,(zp true [11,35,55] [] 0 0 (by decide)),Z1772,Z1772⟩,⟨bk113.1.1.1.2.1,(zp false [17,23] [40] 1 0 (by decide)),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩,⟨(R Z3179 u64 64),(R (zp false [20,57,63] [] 0 0 (by decide)) u64 64),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,(zb 17 0 (by decide)),(zp false [39,51,53] [] 0 0 (by decide)),bk65.1.2.1.1.2.2⟩,⟨(R u87 Z1178 87),(zp true [26,59] [32] 0 1 (by decide)),(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z1996,(R (zp true [19,26,37] [] 0 0 (by decide)) u20 20),Z1996,Z1996⟩,⟨bk113.2.2.1.1.2.1,(R (zp false [53,63] [46] 0 1 (by decide)) u64 64),bk113.2.2.1.1.2.1,bk113.2.2.1.1.2.1⟩⟩,⟨⟨(R (R Z321 u8 8) u23 23),(zb 41 2 (by decide)),(R (R Z321 u8 8) u23 23),(R (R Z321 u8 8) u23 23)⟩,⟨(R u90 Z1348 90),(R (zp true [7,14,47] [] 0 0 (by decide)) u8 8),(R u90 Z1348 90),(R u90 Z1348 90)⟩,⟨Z2178,(R (zp true [21,47,55] [] 0 0 (by decide)) u22 22),Z2178,Z2178⟩,⟨(R Z2861 u64 64),(R (zp false [5,17,39] [] 0 0 (by decide)) u70 70),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨bk107.1.1.2.1.2.1,(zb 62 1 (by decide)),bk107.1.1.2.1.2.1,bk107.1.1.2.1.2.1⟩,⟨Z1572,(R (zp true [7,47,59] [] 0 0 (by decide)) u8 8),Z1572,Z1572⟩,⟨bk109.1.2.2.2.1,(zp true [41,55,59] [] 0 0 (by decide)),bk109.1.2.2.2.1,bk109.1.2.2.2.1⟩,⟨Z2999,(zp false [6,53,54] [] 0 0 (by decide)),Z2999,Z2999⟩⟩,⟨⟨(R u90 Z927 90),(zp true [11,47] [32] 0 0 (by decide)),(R u90 Z927 90),(R u90 Z927 90)⟩,⟨bk107.1.1.2.2.2.2,(zp true [11,41,59] [] 0 0 (by decide)),bk107.1.1.2.2.2.2,bk107.1.1.2.2.2.2⟩,⟨bk49.1.2.2.1.1,(zp false [20,39] [40] 1 0 (by decide)),bk49.1.2.2.1.1,bk49.1.2.2.1.1⟩,⟨(R (R u63 (R Z3235 u47 47) 63) u64 64),(zp false [23,39,53] [] 0 0 (by decide)),(R (R u63 (R Z3235 u47 47) 63) u64 64),(R (R u63 (R Z3235 u47 47) 63) u64 64)⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.1,(zb 20 4 (by decide)),bk65.2.1.2.1.2.1,bk65.2.1.2.1.2.1⟩,⟨(R u87 Z1194 87),(zp true [35,41] [32] 0 1 (by decide)),(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z2048,(R (zp true [19,35,47] [] 0 0 (by decide)) u20 20),Z2048,Z2048⟩,⟨Z2762,(zp false [3,6,39] [] 0 0 (by decide)),Z2762,Z2762⟩⟩,⟨⟨Z348,(zb 47 4 (by decide)),Z348,Z348⟩,⟨Z1371,(R (R (zp true [7,21,31] [] 0 0 (by decide)) u8 8) u22 22),Z1371,Z1371⟩,⟨bk107.1.2.2.2.2.2,(zp true [26,37,41] [] 0 0 (by decide)),bk107.1.2.2.2.2.2,bk107.1.2.2.2.2.2⟩,⟨Z2881,(R (zp false [5,27,54] [] 0 0 (by decide)) u70 70),Z2881,Z2881⟩⟩,⟨⟨(R u80 Z602 80),(R (R (zp true [7,19] [32] 0 1 (by decide)) u8 8) u20 20),(R u80 Z602 80),(R u80 Z602 80)⟩,⟨Z1630,(R (R (zp true [11,19,21] [] 0 0 (by decide)) u20 20) u22 22),Z1630,Z1630⟩,⟨bk109.2.1.2.2.2.2,(R (zp false [5,6] [46] 0 1 (by decide)) u70 70),bk109.2.1.2.2.2.2,bk109.2.1.2.2.2.2⟩,⟨(R Z3075 u64 64),(zp false [17,23,51] [] 0 0 (by decide)),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z986,(zp true [14,47] [32] 0 1 (by decide)),Z986,Z986⟩,⟨Z1862,(R (zp true [14,21,31] [] 0 0 (by decide)) u22 22),Z1862,Z1862⟩,⟨bk113.2.1.1.1.1,(zp false [23,39] [40] 1 0 (by decide)),bk113.2.1.1.1.1,bk113.2.1.1.1.1⟩,⟨(R Z3315 u127 127),(R (zp false [27,30,63] [] 0 0 (by decide)) u64 64),(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.1.2.2,(zb 3 4 (by decide)),(R (R (zp false [29,33,63] [] 0 0 (by decide)) u64 64) u94 94),bk1.1.1.2.1.2.2⟩,⟨Z1038,(R (zp true [21,26] [32] 0 0 (by decide)) u22 22),Z1038,Z1038⟩,⟨bk45.1.1.2.2.1,(zp true [14,35,37] [] 0 0 (by decide)),bk45.1.1.2.2.1,bk45.1.1.2.2.1⟩,⟨(R Z2651 u20 20),(zp false [27,51] [46] 0 1 (by decide)),(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨Z181,(zb 29 2 (by decide)),Z181,Z181⟩,⟨(R u87 Z1236 87),(zp true [47,55] [32] 0 1 (by decide)),(R u87 Z1236 87),(R u87 Z1236 87)⟩,⟨Z2084,(R (zp true [21,26,38] [] 0 0 (by decide)) u22 22),Z2084,Z2084⟩,⟨Z2787,(R (zp false [3,27,63] [] 0 0 (by decide)) u64 64),Z2787,Z2787⟩⟩,⟨⟨(R (R Z480 u14 14) u26 26),(m.conC 3 (by decide)),(R (R Z480 u14 14) u26 26),(R (R Z480 u14 14) u26 26)⟩,⟨(R u90 Z1440 90),(R (zp true [7,31,38] [] 0 0 (by decide)) u8 8),(R u90 Z1440 90),(R u90 Z1440 90)⟩,⟨bk43.2.1.2.2.2.2,(zp true [31,37,41] [] 0 0 (by decide)),bk43.2.1.2.2.2.2,bk43.2.1.2.2.2.2⟩,⟨Z2947,(zp false [6,17,18] [] 0 0 (by decide)),Z2947,Z2947⟩⟩,⟨⟨(R u80 Z809 80),(R (zp true [7,38] [32] 0 0 (by decide)) u8 8),(R u80 Z809 80),(R u80 Z809 80)⟩,⟨Z1742,(zp true [11,26,55] [] 0 0 (by decide)),Z1742,Z1742⟩,⟨(R u80 Z2481 80),(zp false [6,23] [46] 0 1 (by decide)),(R u80 Z2481 80),(R u80 Z2481 80)⟩,⟨(R u63 bk45.2.2.2.2.1.1 63),(R (zp false [18,39,63] [] 0 0 (by decide)) u64 64),(R u63 bk45.2.2.2.2.1.1 63),(R u63 bk45.2.2.2.2.1.1 63)⟩⟩⟩,⟨⟨⟨Z35,(zb 9 4 (by decide)),(R (zp false [30,51,63] [] 0 0 (by decide)) u64 64),Z35⟩,⟨Z1122,(zp true [26,31] [16] 0 0 (by decide)),Z1122,Z1122⟩,⟨Z1965,(R (R (zp true [19,21,26] [] 0 0 (by decide)) u20 20) u22 22),Z1965,Z1965⟩,⟨Z2675,(R (zp false [29,54] [40] 1 0 (by decide)) u94 94),Z2675,Z2675⟩⟩,⟨⟨bk1.2.2.1.2.2.2,(zb 35 1 (by decide)),bk1.2.2.1.2.2.2,bk1.2.2.1.2.2.2⟩,⟨(R u90 Z1283 90),(R (zp true [7,11,47] [] 0 0 (by decide)) u8 8),(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(R (zp true [21,35,47] [] 0 0 (by decide)) u22 22),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,⟨(R Z2834 u127 127),(R (zp false [3,53,63] [] 0 0 (by decide)) u64 64),(R Z2834 u127 127),(R Z2834 u127 127)⟩⟩,⟨⟨Z512,(m.conC 8 (by decide)),Z512,Z512⟩,⟨Z1464,(R (zp true [7,37,59] [] 0 0 (by decide)) u8 8),Z1464,Z1464⟩,⟨bk45.1.2.2.2.1,(zp true [35,37,38] [] 0 0 (by decide)),bk45.1.2.2.2.1,bk45.1.2.2.2.1⟩,⟨(R u90 Z2982 90),(zp false [6,27,33] [] 0 0 (by decide)),(R u90 Z2982 90),(R u90 Z2982 90)⟩⟩,⟨⟨(R u113 bk65.2.1.1.1.1 113),(R (zp true [7,61] [32] 0 0 (by decide)) u8 8),(R u113 bk65.2.1.1.1.1 113),(R u113 bk65.2.1.1.1.1 113)⟩,⟨Z1779,(zp true [11,37,41] [] 0 0 (by decide)),Z1779,Z1779⟩,⟨bk113.1.1.1.1.2.1,(zp false [17,54] [46] 0 1 (by decide)),bk113.1.1.1.1.2.1,bk113.1.1.1.1.2.1⟩,⟨Z3195,(R (zp false [23,27,63] [] 0 0 (by decide)) u64 64),Z3195,Z3195⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(zb 17 4 (by decide)),(zp false [39,53,54] [] 0 0 (by decide)),bk65.1.2.1.1.2.1⟩,⟨(R u87 Z1182 87),(zp true [31,37] [32] 0 1 (by decide)),(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨Z2012,(R (zp true [19,26,55] [] 0 0 (by decide)) u20 20),Z2012,Z2012⟩,⟨bk113.2.2.1.2.2.1,(R (zp false [3,5,6] [] 0 0 (by decide)) u70 70),bk113.2.2.1.2.2.1,bk113.2.2.1.2.2.1⟩⟩,⟨⟨Z330,(zb 42 0 (by decide)),Z330,Z330⟩,⟨(R (R u90 Z1355 90) u94 94),(R (R (R (zp true [7,19,21] [] 0 0 (by decide)) u8 8) u20 20) u22 22),(R (R u90 Z1355 90) u94 94),(R (R u90 Z1355 90) u94 94)⟩,⟨Z2203,(zp true [26,31,35] [] 0 0 (by decide)),Z2203,Z2203⟩,⟨Z2869,(R (zp false [5,18,30] [] 0 0 (by decide)) u70 70),Z2869,Z2869⟩⟩,⟨⟨Z559,(zb 62 5 (by decide)),Z559,Z559⟩,⟨(R u63 Z1591 63),(R (zp true [7,59,61] [] 0 0 (by decide)) u8 8),(R u63 Z1591 63),(R u63 Z1591 63)⟩,⟨bk109.1.2.1.2.2.2,(zp true [47,59,61] [] 0 0 (by decide)),bk109.1.2.1.2.2.2,bk109.1.2.1.2.2.2⟩,⟨(R u63 bk43.2.2.2.2.2.2 63),(R (zp false [9,23,63] [] 0 0 (by decide)) u64 64),(R u63 bk43.2.2.2.2.2.2 63),(R u63 bk43.2.2.2.2.2.2 63)⟩⟩,⟨⟨(R (R Z958 u20 20) u23 23),(zp true [11,59] [32] 0 1 (by decide)),(R (R Z958 u20 20) u23 23),(R (R Z958 u20 20) u23 23)⟩,⟨Z1840,(zp true [11,47,61] [] 0 0 (by decide)),Z1840,Z1840⟩,⟨bk49.1.2.2.1.2.2,(zp false [20,54] [46] 0 1 (by decide)),bk49.1.2.2.1.2.2,bk49.1.2.2.1.2.2⟩,⟨Z3302,(zp false [23,51,53] [] 0 0 (by decide)),Z3302,Z3302⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(zb 23 2 (by decide)),bk65.2.1.1.1.2.2,bk65.2.1.1.1.2.2⟩,⟨(R u87 Z1198 87),(zp true [37,38] [32] 0 1 (by decide)),(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨Z2052,(R (zp true [19,37,47] [] 0 0 (by decide)) u20 20),Z2052,Z2052⟩,⟨Z2771,(zp false [3,9,39] [] 0 0 (by decide)),Z2771,Z2771⟩⟩,⟨⟨(R u80 Z387 80),(zb 48 1 (by decide)),(R u80 Z387 80),(R u80 Z387 80)⟩,⟨Z1386,(R (R (zp true [7,21,41] [] 0 0 (by decide)) u8 8) u22 22),Z1386,Z1386⟩,⟨bk107.1.2.2.1.2.1,(zp true [26,38,41] [] 0 0 (by decide)),bk107.1.2.2.1.2.1,bk107.1.2.2.1.2.1⟩,⟨Z2885,(R (R (zp false [5,29,53] [] 0 0 (by decide)) u70 70) u94 94),Z2885,Z2885⟩⟩,⟨⟨bk45.1.1.2.1.1,(R (R (zp true [7,21] [32] 0 1 (by decide)) u8 8) u22 22),bk45.1.1.2.1.1,bk45.1.1.2.1.1⟩,⟨(R u80 Z1657 80),(R (zp true [11,19,37] [] 0 0 (by decide)) u20 20),(R u80 Z1657 80),(R u80 Z1657 80)⟩,⟨bk109.2.1.2.2.2.1,(R (zp false [5,20] [46] 0 1 (by decide)) u70 70),bk109.2.1.2.2.2.1,bk109.2.1.2.2.2.1⟩,⟨Z3085,(R (zp false [17,29,39] [] 0 0 (by decide)) u94 94),Z3085,Z3085⟩⟩,⟨⟨Z1019,(zp true [14,61] [32] 0 1 (by decide)),Z1019,Z1019⟩,⟨Z1870,(R (zp true [14,21,59] [] 0 0 (by decide)) u22 22),Z1870,Z1870⟩,⟨bk49.2.1.2.1.1,(zp false [23,54] [46] 0 1 (by decide)),bk49.2.1.2.1.1,bk49.2.1.2.1.1⟩,⟨Z3319,(R (zp false [27,33,63] [] 0 0 (by decide)) u64 64),Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.2.1.2,(zb 5 2 (by decide)),(R (R (zp false [29,39,63] [] 0 0 (by decide)) u64 64) u94 94),bk1.1.1.2.2.1.2⟩,⟨(R (R (R Z1063 u22 22) u23 23) u29 29),(R (zp true [21,31] [32] 0 0 (by decide)) u22 22),(R (R (R Z1063 u22 22) u23 23) u29 29),(R (R (R Z1063 u22 22) u23 23) u29 29)⟩,⟨bk109.1.1.2.2.2.2,(zp true [14,37,41] [] 0 0 (by decide)),bk109.1.1.2.2.2.2,bk109.1.1.2.2.2.2⟩,⟨Z2659,(zp false [27,57] [40] 1 0 (by decide)),Z2659,Z2659⟩⟩,⟨⟨Z187,(m.conC 5 (by decide)),Z187,Z187⟩,⟨Z1240,(zp true [55,59] [32] 0 1 (by decide)),Z1240,Z1240⟩,⟨Z2088,(R (zp true [21,26,59] [] 0 0 (by decide)) u22 22),Z2088,Z2088⟩,⟨Z2793,(zp false [3,30,39] [] 0 0 (by decide)),Z2793,Z2793⟩⟩,⟨⟨(R u90 Z488 90),(m.conC 9 (by decide)),(R u90 Z488 90),(R u90 Z488 90)⟩,⟨Z1446,(R (zp true [7,31,59] [] 0 0 (by decide)) u8 8),Z1446,Z1446⟩,⟨bk43.2.2.1.1.1,(zp true [31,38,47] [] 0 0 (by decide)),bk43.2.2.1.1.1,bk43.2.2.1.1.1⟩,⟨Z2958,(zp false [6,17,54] [] 0 0 (by decide)),Z2958,Z2958⟩⟩,⟨⟨(R u80 (R u78 Z816 78) 80),(R (zp true [7,41] [32] 0 1 (by decide)) u8 8),(R u80 (R u78 Z816 78) 80),(R u80 (R u78 Z816 78) 80)⟩,⟨Z1749,(zp true [11,31,41] [] 0 0 (by decide)),Z1749,Z1749⟩,⟨bk49.1.1.1.2.2.1,(R (zp false [6,29] [40] 1 0 (by decide)) u94 94),bk49.1.1.1.2.2.1,bk49.1.1.1.2.2.1⟩,⟨(R u63 bk45.2.2.2.2.2.1 63),(zp false [20,23,51] [] 0 0 (by decide)),(R u63 bk45.2.2.2.2.2.1 63),(R u63 bk45.2.2.2.2.2.1 63)⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.1,(zb 11 2 (by decide)),(zp false [33,39,54] [] 0 0 (by decide)),bk1.1.2.1.2.1.1⟩,⟨(R (R Z1142 u70 70) u94 94),(zp true [26,35] [32] 0 1 (by decide)),(R (R Z1142 u70 70) u94 94),(R (R Z1142 u70 70) u94 94)⟩,⟨Z1981,(R (R (zp true [19,21,38] [] 0 0 (by decide)) u20 20) u22 22),Z1981,Z1981⟩,⟨Z2679,(R (R (zp false [29,63] [40] 1 0 (by decide)) u64 64) u94 94),Z2679,Z2679⟩⟩,⟨⟨(R (R Z269 u8 8) u14 14),(zb 37 0 (by decide)),(R (R Z269 u8 8) u14 14),(R (R Z269 u8 8) u14 14)⟩,⟨(R u93 Z1293 93),(R (R (zp true [7,14,19] [] 0 0 (by decide)) u8 8) u20 20),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(R (zp true [21,37,47] [] 0 0 (by decide)) u22 22),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,⟨Z2844,(R (zp false [5,6,23] [] 0 0 (by decide)) u70 70),Z2844,Z2844⟩⟩,⟨⟨bk43.1.1.2.1.1,(m.conC 1 (by decide)),bk43.1.1.2.1.1,bk43.1.1.2.1.1⟩,⟨(R (R u93 (R Z1513 u77 77) 93) u94 94),(R (zp true [7,38,55] [] 0 0 (by decide)) u8 8),(R (R u93 (R Z1513 u77 77) 93) u94 94),(R (R u93 (R Z1513 u77 77) 93) u94 94)⟩,⟨bk45.1.2.2.1.2.1,(zp true [37,38,55] [] 0 0 (by decide)),bk45.1.2.2.1.2.1,bk45.1.2.2.1.2.1⟩,⟨Z2986,(zp false [6,33,39] [] 0 0 (by decide)),Z2986,Z2986⟩⟩,⟨⟨(R (R Z906 u20 20) u22 22),(zp true [11,26] [32] 0 1 (by decide)),(R (R Z906 u20 20) u22 22),(R (R Z906 u20 20) u22 22)⟩,⟨Z1784,(zp true [11,37,61] [] 0 0 (by decide)),Z1784,Z1784⟩,⟨bk113.1.2.1.1.1,(zp false [18,23] [46] 0 1 (by decide)),bk113.1.2.1.1.1,bk113.1.2.1.1.1⟩,⟨(R Z3207 u94 94),(R (zp false [23,29,54] [] 0 0 (by decide)) u94 94),(R Z3207 u94 94),(R Z3207 u94 94)⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(zb 18 2 (by decide)),(zp false [51,53,54] [] 0 0 (by decide)),bk1.2.1.2.1.1⟩,⟨(R u87 Z1186 87),(zp true [31,47] [16] 1 0 (by decide)),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨(R Z2020 u47 47),(R (zp true [19,31,37] [] 0 0 (by decide)) u20 20),(R Z2020 u47 47),(R Z2020 u47 47)⟩,⟨Z2742,(R (zp false [3,5,39] [] 0 0 (by decide)) u70 70),Z2742,Z2742⟩⟩,⟨⟨(R u87 Z336 87),(zb 42 5 (by decide)),(R u87 Z336 87),(R u87 Z336 87)⟩,⟨Z1360,(R (R (zp true [7,19,37] [] 0 0 (by decide)) u8 8) u20 20),Z1360,Z1360⟩,⟨bk43.1.2.2.2.1.2,(zp true [26,31,47] [] 0 0 (by decide)),bk43.1.2.2.2.1.2,bk43.1.2.2.2.1.2⟩,⟨Z2873,(R (zp false [5,23,39] [] 0 0 (by decide)) u70 70),Z2873,Z2873⟩⟩,⟨⟨Z579,(R (zp true [19] [16,32] 0 1 (by decide)) u20 20),Z579,Z579⟩,⟨(R u87 Z1603 87),(zp true [11,14,31] [] 0 0 (by decide)),(R u87 Z1603 87),(R u87 Z1603 87)⟩,⟨Z2329,(zp false [3,20] [40] 1 0 (by decide)),Z2329,Z2329⟩,⟨bk107.2.2.2.1.2.1,(R (R (zp false [9,29,63] [] 0 0 (by decide)) u64 64) u94 94),bk107.2.2.2.1.2.1,bk107.2.2.2.1.2.1⟩⟩,⟨⟨(R u87 Z967 87),(R (zp true [14,21] [32] 0 1 (by decide)) u22 22),(R u87 Z967 87),(R u87 Z967 87)⟩,⟨Z1849,(R (R (zp true [14,19,21] [] 0 0 (by decide)) u20 20) u22 22),Z1849,Z1849⟩,⟨bk49.1.2.1.1.2.2,(zp false [23,24] [46] 0 1 (by decide)),bk49.1.2.1.1.2.2,bk49.1.2.1.1.2.2⟩,⟨Z3306,(R (zp false [23,53,63] [] 0 0 (by decide)) u64 64),Z3306,Z3306⟩⟩⟩,⟨⟨⟨Z156,(zb 24 1 (by decide)),Z156,Z156⟩,⟨(R (R (R (R Z1222 u8 8) u20 20) u22 22) u23 23),(zp true [37,59] [32] 0 1 (by decide)),(R (R (R (R Z1222 u8 8) u20 20) u22 22) u23 23),(R (R (R (R Z1222 u8 8) u20 20) u22 22) u23 23)⟩,⟨Z2060,(R (zp true [19,38,55] [] 0 0 (by decide)) u20 20),Z2060,Z2060⟩,⟨Z2775,(zp false [3,17,39] [] 0 0 (by decide)),Z2775,Z2775⟩⟩,⟨⟨(R u80 Z397 80),(zb 51 0 (by decide)),(R u80 Z397 80),(R u80 Z397 80)⟩,⟨Z1407,(R (R (zp true [7,21,61] [] 0 0 (by decide)) u8 8) u22 22),Z1407,Z1407⟩,⟨bk107.2.1.1.2.1.1,(zp true [26,41,55] [] 0 0 (by decide)),bk107.2.1.1.2.1.1,bk107.2.1.1.2.1.1⟩,⟨Z2890,(R (zp false [5,33,54] [] 0 0 (by decide)) u70 70),Z2890,Z2890⟩⟩,⟨⟨Z724,(R (zp true [7,26] [32] 0 1 (by decide)) u8 8),Z724,Z724⟩,⟨(R u80 Z1668 80),(R (zp true [11,21,26] [] 0 0 (by decide)) u22 22),(R u80 Z1668 80),(R u80 Z1668 80)⟩,⟨(R u109 (R u78 Z2365 78) 109),(R (zp false [5,27] [46] 0 1 (by decide)) u70 70),(R u109 (R u78 Z2365 78) 109),(R u109 (R u78 Z2365 78) 109)⟩,⟨Z3093,(zp false [17,33,54] [] 0 0 (by decide)),Z3093,Z3093⟩⟩,⟨⟨Z1026,(R (zp true [19,26] [16] 1 0 (by decide)) u20 20),Z1026,Z1026⟩,⟨Z1877,(zp true [14,26,41] [] 0 0 (by decide)),Z1877,Z1877⟩,⟨bk49.2.1.1.1.1,(R (zp false [23,63] [46] 0 1 (by decide)) u64 64),bk49.2.1.1.1.1,bk49.2.1.1.1.1⟩,⟨Z3323,(zp false [27,39,57] [] 0 0 (by decide)),Z3323,Z3323⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.1,(zb 6 0 (by decide)),(R (zp false [29,53,54] [] 0 0 (by decide)) u94 94),bk65.1.1.1.2.2.1⟩,⟨(R (R Z1068 u23 23) u29 29),(R (zp true [21,38] [32] 0 1 (by decide)) u22 22),(R (R Z1068 u23 23) u29 29),(R (R Z1068 u23 23) u29 29)⟩,⟨Z1949,(zp true [14,38,47] [] 0 0 (by decide)),Z1949,Z1949⟩,⟨Z2665,(R (zp false [29,30] [46] 0 1 (by decide)) u94 94),Z2665,Z2665⟩⟩,⟨⟨Z191,(zb 31 5 (by decide)),Z191,Z191⟩,⟨Z1246,(R (R (zp true [7,11,19] [] 0 0 (by decide)) u8 8) u20 20),Z1246,Z1246⟩,⟨Z2092,(R (zp true [21,31,38] [] 0 0 (by decide)) u22 22),Z2092,Z2092⟩,⟨(R Z2810 u23 23),(zp false [3,39,51] [] 0 0 (by decide)),(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨(R u90 (R u78 Z497 78) 90),(zb 57 1 (by decide)),(R u90 (R u78 Z497 78) 90),(R u90 (R u78 Z497 78) 90)⟩,⟨(R u90 Z1450 90),(R (zp true [7,35,47] [] 0 0 (by decide)) u8 8),(R u90 Z1450 90),(R u90 Z1450 90)⟩,⟨bk107.2.1.2.1.1,(zp true [31,41,59] [] 0 0 (by decide)),bk107.2.1.2.1.1,bk107.2.1.2.1.1⟩,⟨(R Z2970 u26 26),(zp false [6,20,23] [] 0 0 (by decide)),(R Z2970 u26 26),(R Z2970 u26 26)⟩⟩,⟨⟨(R u80 Z828 80),(R (zp true [7,55] [16] 0 0 (by decide)) u8 8),(R u80 Z828 80),(R u80 Z828 80)⟩,⟨Z1768,(zp true [11,31,61] [] 0 0 (by decide)),Z1768,Z1768⟩,⟨bk49.1.1.2.1.1,(zp false [9,20] [40] 1 0 (by decide)),bk49.1.1.2.1.1,bk49.1.1.2.1.1⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R (zp false [20,29,63] [] 0 0 (by decide)) u64 64) u94 94),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.2,(zb 14 2 (by decide)),(R (zp false [33,51,63] [] 0 0 (by decide)) u64 64),bk1.1.2.2.1.2.2⟩,⟨(R (R Z1147 u70 70) u94 94),(zp true [26,47] [32] 0 1 (by decide)),(R (R Z1147 u70 70) u94 94),(R (R Z1147 u70 70) u94 94)⟩,⟨(R Z1992 u70 70),(R (R (zp true [19,21,59] [] 0 0 (by decide)) u20 20) u22 22),(R Z1992 u70 70),(R Z1992 u70 70)⟩,⟨bk49.2.1.2.2.2.2,(R (zp false [33,63] [40] 1 0 (by decide)) u64 64),bk49.2.1.2.2.2.2,bk49.2.1.2.2.2.2⟩⟩,⟨⟨(R (R (R Z273 u8 8) u14 14) u22 22),(zb 38 3 (by decide)),(R (R (R Z273 u8 8) u14 14) u22 22),(R (R (R Z273 u8 8) u14 14) u22 22)⟩,⟨(R u90 Z1341 90),(R (zp true [7,14,35] [] 0 0 (by decide)) u8 8),(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨Z2155,(R (zp true [21,38,47] [] 0 0 (by decide)) u22 22),Z2155,Z2155⟩,⟨Z2852,(R (zp false [5,9,33] [] 0 0 (by decide)) u70 70),Z2852,Z2852⟩⟩,⟨⟨bk107.1.1.1.1.1,(zb 61 2 (by decide)),bk107.1.1.1.1.1,bk107.1.1.1.1.1⟩,⟨(R (R (R (R Z1540 u14 14) u22 22) u26 26) u29 29),(R (zp true [7,41,55] [] 0 0 (by decide)) u8 8),(R (R (R (R Z1540 u14 14) u22 22) u26 26) u29 29),(R (R (R (R Z1540 u14 14) u22 22) u26 26) u29 29)⟩,⟨bk45.2.1.1.2.2.2,(zp true [38,47,59] [] 0 0 (by decide)),bk45.2.1.1.2.2.2,bk45.2.1.1.2.2.2⟩,⟨(R u90 Z2990 90),(zp false [6,39,57] [] 0 0 (by decide)),(R u90 Z2990 90),(R u90 Z2990 90)⟩⟩,⟨⟨Z922,(zp true [11,41] [16] 1 0 (by decide)),Z922,Z922⟩,⟨bk43.1.1.2.2.2.1,(zp true [11,38,59] [] 0 0 (by decide)),bk43.1.1.2.2.2.1,bk43.1.1.2.2.2.1⟩,⟨bk113.1.1.1.1.1,(zp false [20,23] [40] 1 0 (by decide)),bk113.1.1.1.1.1,bk113.1.1.1.1.1⟩,⟨(R u63 Z3226 63),(zp false [23,33,53] [] 0 0 (by decide)),(R u63 Z3226 63),(R u63 Z3226 63)⟩⟩⟩,⟨⟨⟨bk1.2.1.1.1.2.2,(zb 20 0 (by decide)),(R (zp false [53,54,63] [] 0 0 (by decide)) u64 64),bk1.2.1.1.1.2.2⟩,⟨(R u87 Z1190 87),(zp true [31,61] [16] 1 0 (by decide)),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2043,(R (zp true [19,31,59] [] 0 0 (by decide)) u20 20),Z2043,Z2043⟩,⟨(R Z2756 u22 22),(zp false [3,6,17] [] 0 0 (by decide)),(R Z2756 u22 22),(R Z2756 u22 22)⟩⟩,⟨⟨(R u87 Z343 87),(zb 47 0 (by decide)),(R u87 Z343 87),(R u87 Z343 87)⟩,⟨Z1366,(R (R (zp true [7,19,55] [] 0 0 (by decide)) u8 8) u20 20),Z1366,Z1366⟩,⟨bk43.1.2.1.2.2.1,(zp true [26,35,41] [] 0 0 (by decide)),bk43.1.2.1.2.2.1,bk43.1.2.1.2.2.1⟩,⟨Z2877,(R (R (zp false [5,23,63] [] 0 0 (by decide)) u64 64) u70 70),Z2877,Z2877⟩⟩,⟨⟨(R Z590 u16 16),(R (zp true [7,14] [32] 0 0 (by decide)) u8 8),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u87 Z1615 87),(zp true [11,14,47] [] 0 0 (by decide)),(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨bk45.2.1.2.2.1,(R (zp false [3,29] [46] 0 1 (by decide)) u94 94),bk45.2.1.2.2.1,bk45.2.1.2.2.1⟩,⟨Z3052,(zp false [17,18,33] [] 0 0 (by decide)),Z3052,Z3052⟩⟩,⟨⟨Z971,(zp true [14,35] [32] 0 1 (by decide)),Z971,Z971⟩,⟨Z1856,(R (zp true [14,19,41] [] 0 0 (by decide)) u20 20),Z1856,Z1856⟩,⟨bk113.1.2.1.2.2.1,(R (zp false [23,29] [46] 0 1 (by decide)) u94 94),bk113.1.2.1.2.2.1,bk113.1.2.1.2.2.1⟩,⟨(R Z3311 u127 127),(R (R (zp false [24,29,63] [] 0 0 (by decide)) u64 64) u94 94),(R Z3311 u127 127),(R Z3311 u127 127)⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),(zb 26 0 (by decide)),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u87 Z1228 87),(zp true [38,55] [32] 0 1 (by decide)),(R u87 Z1228 87),(R u87 Z1228 87)⟩,⟨Z2076,(R (zp true [19,41,61] [] 0 0 (by decide)) u20 20),Z2076,Z2076⟩,⟨Z2779,(zp false [3,20,39] [] 0 0 (by decide)),Z2779,Z2779⟩⟩,⟨⟨Z406,(zb 51 5 (by decide)),Z406,Z406⟩,⟨Z1411,(R (zp true [7,26,38] [] 0 0 (by decide)) u8 8),Z1411,Z1411⟩,⟨bk107.2.1.1.2.1.2,(zp true [26,47,59] [] 0 0 (by decide)),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩,⟨bk49.2.2.2.1.2.1,(R (R (zp false [5,39,63] [] 0 0 (by decide)) u64 64) u70 70),bk49.2.2.2.1.2.1,bk49.2.2.2.1.2.1⟩⟩,⟨⟨(R (R Z748 u16 16) u47 47),(R (zp true [7,31] [32] 0 1 (by decide)) u8 8),(R (R Z748 u16 16) u47 47),(R (R Z748 u16 16) u47 47)⟩,⟨Z1678,(R (zp true [11,21,47] [] 0 0 (by decide)) u22 22),Z1678,Z1678⟩,⟨Z2435,(R (zp false [5,51] [46] 0 1 (by decide)) u70 70),Z2435,Z2435⟩,⟨Z3098,(zp false [17,39,57] [] 0 0 (by decide)),Z3098,Z3098⟩⟩,⟨⟨Z1030,(R (zp true [19,35] [32] 0 1 (by decide)) u20 20),Z1030,Z1030⟩,⟨Z1883,(zp true [14,31,35] [] 0 0 (by decide)),Z1883,Z1883⟩,⟨bk113.2.1.2.1.1,(zp false [24,54] [40] 1 0 (by decide)),bk113.2.1.2.1.1,bk113.2.1.2.1.1⟩,⟨Z3327,(R (zp false [27,53,63] [] 0 0 (by decide)) u64 64),Z3327,Z3327⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.1,(zb 3 0 (by decide)),(R (zp false [29,33,39] [] 0 0 (by decide)) u94 94),bk1.1.1.1.2.1⟩,⟨Z1035,(R (zp true [19,55] [32] 0 1 (by decide)) u20 20),Z1035,Z1035⟩,⟨Z1888,(zp true [14,31,55] [] 0 0 (by decide)),Z1888,Z1888⟩,⟨Z2628,(zp false [27,33] [40] 1 0 (by decide)),Z2628,Z2628⟩⟩,⟨⟨Z175,(zb 27 3 (by decide)),Z175,Z175⟩,⟨(R u87 Z1233 87),(zp true [41,61] [32] 0 1 (by decide)),(R u87 Z1233 87),(R u87 Z1233 87)⟩,⟨Z2081,(R (zp true [21,26,31] [] 0 0 (by decide)) u22 22),Z2081,Z2081⟩,⟨Z2784,(R (zp false [3,23,63] [] 0 0 (by decide)) u64 64),Z2784,Z2784⟩⟩,⟨⟨Z459,(zb 53 5 (by decide)),Z459,Z459⟩,⟨Z1423,(R (zp true [7,26,61] [] 0 0 (by decide)) u8 8),Z1423,Z1423⟩,⟨bk43.2.1.2.2.1.1,(zp true [31,35,55] [] 0 0 (by decide)),bk43.2.1.2.2.1.1,bk43.2.1.2.2.1.1⟩,⟨bk113.2.2.2.2.2.2,(R (R (zp false [5,57,63] [] 0 0 (by decide)) u64 64) u70 70),bk113.2.2.2.2.2.2,bk113.2.2.2.2.2.2⟩⟩,⟨⟨(R u80 (R u78 Z805 78) 80),(R (zp true [7,37] [32] 0 0 (by decide)) u8 8),(R u80 (R u78 Z805 78) 80),(R u80 (R u78 Z805 78) 80)⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(zp true [11,26,38] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,⟨(R (R (R Z2460 u16 16) u47 47) u64 64),(R (R (zp false [5,63] [46] 0 1 (by decide)) u64 64) u70 70),(R (R (R Z2460 u16 16) u47 47) u64 64),(R (R (R Z2460 u16 16) u47 47) u64 64)⟩,⟨Z3103,(zp false [18,23,39] [] 0 0 (by decide)),Z3103,Z3103⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.2,(zb 9 1 (by decide)),(R (zp false [30,33,63] [] 0 0 (by decide)) u64 64),bk65.1.1.2.2.1.2⟩,⟨(R u93 Z1077 93),(R (zp true [21,47] [32] 0 1 (by decide)) u22 22),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1961,(zp true [14,47,59] [] 0 0 (by decide)),Z1961,Z1961⟩,⟨Z2672,(R (zp false [29,53] [40] 0 0 (by decide)) u94 94),Z2672,Z2672⟩⟩,⟨⟨bk1.2.2.1.1.2.1,(zb 33 3 (by decide)),bk1.2.2.1.1.2.1,bk1.2.2.1.1.2.1⟩,⟨(R Z1278 u26 26),(R (zp true [7,11,37] [] 0 0 (by decide)) u8 8),(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨Z2099,(R (zp true [21,31,61] [] 0 0 (by decide)) u22 22),Z2099,Z2099⟩,⟨(R u87 Z2823 87),(zp false [3,51,53] [] 0 0 (by decide)),(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩,⟨⟨(R u78 Z503 78),(zb 59 0 (by decide)),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1457,(R (zp true [7,37,41] [] 0 0 (by decide)) u8 8),Z1457,Z1457⟩,⟨bk107.2.2.1.1.1,(zp true [31,55,59] [] 0 0 (by decide)),bk107.2.2.1.1.1,bk107.2.2.1.1.1⟩,⟨(R u90 Z2976 90),(zp false [6,23,57] [] 0 0 (by decide)),(R u90 Z2976 90),(R u90 Z2976 90)⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.1.2 113),(R (zp true [7,59] [32] 0 0 (by decide)) u8 8),(R u113 bk65.1.2.2.2.1.2 113),(R u113 bk65.1.2.2.2.1.2 113)⟩,⟨Z1774,(zp true [11,35,59] [] 0 0 (by decide)),Z1774,Z1774⟩,⟨bk113.1.1.1.2.2.1,(zp false [17,23] [46] 0 1 (by decide)),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩,⟨(R Z3181 u64 64),(zp false [23,27,39] [] 0 0 (by decide)),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(zb 17 1 (by decide)),(zp false [39,51,54] [] 0 0 (by decide)),bk65.1.2.1.2.1.1⟩,⟨(R u87 Z1179 87),(zp true [26,61] [32] 0 1 (by decide)),(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z2003,(R (zp true [19,26,38] [] 0 0 (by decide)) u20 20),Z2003,Z2003⟩,⟨bk113.2.2.1.1.1,(R (zp false [54,63] [46] 0 1 (by decide)) u64 64),bk113.2.2.1.1.1,bk113.2.2.1.1.1⟩⟩,⟨⟨(R (R Z323 u8 8) u23 23),(zb 41 3 (by decide)),(R (R Z323 u8 8) u23 23),(R (R Z323 u8 8) u23 23)⟩,⟨(R u90 Z1349 90),(R (zp true [7,14,55] [] 0 0 (by decide)) u8 8),(R u90 Z1349 90),(R u90 Z1349 90)⟩,⟨Z2179,(R (zp true [21,47,59] [] 0 0 (by decide)) u22 22),Z2179,Z2179⟩,⟨(R Z2866 u64 64),(R (zp false [5,17,51] [] 0 0 (by decide)) u70 70),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨bk107.1.1.1.2.1.2,(zb 62 2 (by decide)),bk107.1.1.1.2.1.2,bk107.1.1.1.2.1.2⟩,⟨Z1578,(R (zp true [7,47,61] [] 0 0 (by decide)) u8 8),Z1578,Z1578⟩,⟨bk109.2.1.1.1.1,(zp true [41,59,61] [] 0 0 (by decide)),bk109.2.1.1.1.1,bk109.2.1.1.1.1⟩,⟨(R u63 bk43.2.2.2.2.1.2 63),(R (zp false [6,53,63] [] 0 0 (by decide)) u64 64),(R u63 bk43.2.2.2.2.1.2 63),(R u63 bk43.2.2.2.2.1.2 63)⟩⟩,⟨⟨Z932,(zp true [11,47] [32] 0 1 (by decide)),Z932,Z932⟩,⟨bk107.1.1.2.2.2.1,(zp true [11,41,61] [] 0 0 (by decide)),bk107.1.1.2.2.2.1,bk107.1.1.2.2.2.1⟩,⟨bk49.1.2.1.2.2.1,(zp false [20,51] [40] 1 0 (by decide)),bk49.1.2.1.2.2.1,bk49.1.2.1.2.2.1⟩,⟨(R (R u63 (R Z3236 u47 47) 63) u64 64),(zp false [23,39,54] [] 0 0 (by decide)),(R (R u63 (R Z3236 u47 47) 63) u64 64),(R (R u63 (R Z3236 u47 47) 63) u64 64)⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.1,(zb 20 5 (by decide)),bk65.2.1.1.2.1.1,bk65.2.1.1.2.1.1⟩,⟨(R u87 Z1195 87),(zp true [35,47] [32] 0 1 (by decide)),(R u87 Z1195 87),(R u87 Z1195 87)⟩,⟨Z2049,(R (zp true [19,35,55] [] 0 0 (by decide)) u20 20),Z2049,Z2049⟩,⟨Z2764,(zp false [3,6,54] [] 0 0 (by decide)),Z2764,Z2764⟩⟩,⟨⟨(R u80 Z384 80),(m.conC 10 (by decide)),(R u80 Z384 80),(R u80 Z384 80)⟩,⟨Z1383,(R (R (zp true [7,21,35] [] 0 0 (by decide)) u8 8) u22 22),Z1383,Z1383⟩,⟨bk107.1.2.2.2.1.2,(zp true [26,37,47] [] 0 0 (by decide)),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩,⟨Z2882,(R (R (zp false [5,27,63] [] 0 0 (by decide)) u64 64) u70 70),Z2882,Z2882⟩⟩,⟨⟨(R u80 Z608 80),(R (R (zp true [7,21] [16] 0 0 (by decide)) u8 8) u22 22),(R u80 Z608 80),(R u80 Z608 80)⟩,⟨Z1636,(R (zp true [11,19,26] [] 0 0 (by decide)) u20 20),Z1636,Z1636⟩,⟨bk109.2.2.1.1.2,(R (zp false [5,9] [46] 0 1 (by decide)) u70 70),bk109.2.2.1.1.2,bk109.2.2.1.1.2⟩,⟨(R Z3077 u64 64),(zp false [17,23,54] [] 0 0 (by decide)),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨Z1016,(zp true [14,55] [32] 0 1 (by decide)),Z1016,Z1016⟩,⟨Z1863,(R (zp true [14,21,35] [] 0 0 (by decide)) u22 22),Z1863,Z1863⟩,⟨bk113.1.2.2.2.2.2,(zp false [23,39] [46] 0 1 (by decide)),bk113.1.2.2.2.2.2,bk113.1.2.2.2.2.2⟩,⟨Z3316,(zp false [27,33,39] [] 0 0 (by decide)),Z3316,Z3316⟩⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.1.2.2.2,(zb 3 5 (by decide)),(R (zp false [29,39,51] [] 0 0 (by decide)) u94 94),bk1.1.1.1.2.2.2⟩,⟨Z1040,(R (zp true [21,26] [32] 0 1 (by decide)) u22 22),Z1040,Z1040⟩,⟨bk109.1.1.2.1.1,(zp true [14,35,41] [] 0 0 (by decide)),bk109.1.1.2.1.1,bk109.1.1.2.1.1⟩,⟨(R Z2652 u20 20),(zp false [27,53] [40] 1 0 (by decide)),(R Z2652 u20 20),(R Z2652 u20 20)⟩⟩,⟨⟨Z182,(zb 29 3 (by decide)),Z182,Z182⟩,⟨(R u87 Z1237 87),(zp true [47,59] [32] 0 1 (by decide)),(R u87 Z1237 87),(R u87 Z1237 87)⟩,⟨Z2085,(R (zp true [21,26,41] [] 0 0 (by decide)) u22 22),Z2085,Z2085⟩,⟨(R u63 Z2789 63),(R (zp false [3,29,39] [] 0 0 (by decide)) u94 94),(R u63 Z2789 63),(R u63 Z2789 63)⟩⟩,⟨⟨(R (R Z484 u14 14) u26 26),(zb 54 5 (by decide)),(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨(R u90 Z1441 90),(R (zp true [7,31,41] [] 0 0 (by decide)) u8 8),(R u90 Z1441 90),(R u90 Z1441 90)⟩,⟨bk43.2.1.2.2.1.2,(zp true [31,37,47] [] 0 0 (by decide)),bk43.2.1.2.2.1.2,bk43.2.1.2.2.1.2⟩,⟨Z2949,(zp false [6,17,23] [] 0 0 (by decide)),Z2949,Z2949⟩⟩,⟨⟨(R u80 Z811 80),(R (zp true [7,38] [32] 0 1 (by decide)) u8 8),(R u80 Z811 80),(R u80 Z811 80)⟩,⟨Z1743,(zp true [11,26,59] [] 0 0 (by decide)),Z1743,Z1743⟩,⟨Z2482,(zp false [6,24] [40] 1 0 (by decide)),Z2482,Z2482⟩,⟨bk45.2.2.2.1.2.2,(R (zp false [18,53,63] [] 0 0 (by decide)) u64 64),bk45.2.2.2.1.2.2,bk45.2.2.2.1.2.2⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.2,(zb 9 5 (by decide)),(R (zp false [30,53,63] [] 0 0 (by decide)) u64 64),bk1.1.2.1.2.1.2⟩,⟨Z1125,(zp true [26,31] [16] 1 0 (by decide)),Z1125,Z1125⟩,⟨Z1967,(R (R (zp true [19,21,31] [] 0 0 (by decide)) u20 20) u22 22),Z1967,Z1967⟩,⟨Z2676,(R (zp false [29,54] [46] 0 1 (by decide)) u94 94),Z2676,Z2676⟩⟩,⟨⟨bk65.2.2.1.1.1,(zb 35 2 (by decide)),bk65.2.2.1.1.1,bk65.2.2.1.1.1⟩,⟨(R u90 Z1284 90),(R (zp true [7,11,55] [] 0 0 (by decide)) u8 8),(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨(R u45 bk43.1.2.1.1.2.2 45),(R (zp true [21,35,55] [] 0 0 (by decide)) u22 22),(R u45 bk43.1.2.1.1.2.2 45),(R u45 bk43.1.2.1.1.2.2 45)⟩,⟨Z2840,(R (zp false [3,57,63] [] 0 0 (by decide)) u64 64),Z2840,Z2840⟩⟩,⟨⟨bk43.1.1.1.1.1,(zb 59 4 (by decide)),bk43.1.1.1.1.1,bk43.1.1.1.1.1⟩,⟨(R u93 Z1503 93),(R (zp true [7,37,61] [] 0 0 (by decide)) u8 8),(R u93 Z1503 93),(R u93 Z1503 93)⟩,⟨bk45.2.1.1.1.1,(zp true [35,37,55] [] 0 0 (by decide)),bk45.2.1.1.1.1,bk45.2.1.1.1.1⟩,⟨Z2983,(R (zp false [6,27,63] [] 0 0 (by decide)) u64 64),Z2983,Z2983⟩⟩,⟨⟨Z883,(R (zp true [7,61] [32] 0 1 (by decide)) u8 8),Z883,Z883⟩,⟨Z1780,(zp true [11,37,47] [] 0 0 (by decide)),Z1780,Z1780⟩,⟨bk113.1.1.2.1.2.2,(R (zp false [17,63] [46] 0 1 (by decide)) u64 64),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩,⟨Z3198,(R (zp false [23,29,39] [] 0 0 (by decide)) u94 94),Z3198,Z3198⟩⟩⟩,⟨⟨⟨(R Z87 u70 70),(zb 17 5 (by decide)),(R (zp false [39,53,63] [] 0 0 (by decide)) u64 64),(R Z87 u70 70)⟩,⟨(R u87 Z1183 87),(zp true [31,38] [32] 0 1 (by decide)),(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨Z2015,(R (zp true [19,26,59] [] 0 0 (by decide)) u20 20),Z2015,Z2015⟩,⟨bk113.2.1.2.2.2.1,(R (zp false [3,5,17] [] 0 0 (by decide)) u70 70),bk113.2.1.2.2.2.1,bk113.2.1.2.2.2.1⟩⟩,⟨⟨(R u87 Z332 87),(zb 42 1 (by decide)),(R u87 Z332 87),(R u87 Z332 87)⟩,⟨(R (R u90 Z1356 90) u94 94),(R (R (zp true [7,19,26] [] 0 0 (by decide)) u8 8) u20 20),(R (R u90 Z1356 90) u94 94),(R (R u90 Z1356 90) u94 94)⟩,⟨Z2204,(zp true [26,31,37] [] 0 0 (by decide)),Z2204,Z2204⟩,⟨Z2870,(R (zp false [5,20,23] [] 0 0 (by decide)) u70 70),Z2870,Z2870⟩⟩,⟨⟨Z565,(R (zp true [7] [16,32] 0 1 (by decide)) u8 8),Z565,Z565⟩,⟨(R u93 Z1599 93),(R (zp true [11,14,19] [] 0 0 (by decide)) u20 20),(R u93 Z1599 93),(R u93 Z1599 93)⟩,⟨bk109.1.2.2.1.1,(zp true [55,59,61] [] 0 0 (by decide)),bk109.1.2.2.1.1,bk109.1.2.2.1.1⟩,⟨(R u63 bk43.2.2.2.2.2.1 63),(R (zp false [9,27,63] [] 0 0 (by decide)) u64 64),(R u63 bk43.2.2.2.2.2.1 63),(R u63 bk43.2.2.2.2.2.1 63)⟩⟩,⟨⟨(R (R Z959 u20 20) u23 23),(zp true [11,61] [16] 1 0 (by decide)),(R (R Z959 u20 20) u23 23),(R (R Z959 u20 20) u23 23)⟩,⟨Z1841,(zp true [11,55,59] [] 0 0 (by decide)),Z1841,Z1841⟩,⟨bk49.1.2.2.1.2.1,(zp false [20,57] [40] 1 0 (by decide)),bk49.1.2.2.1.2.1,bk49.1.2.2.1.2.1⟩,⟨Z3303,(zp false [23,51,54] [] 0 0 (by decide)),Z3303,Z3303⟩⟩⟩,⟨⟨⟨Z139,(zb 23 4 (by decide)),Z139,Z139⟩,⟨(R u87 Z1199 87),(zp true [37,41] [32] 0 1 (by decide)),(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨Z2054,(R (zp true [19,37,61] [] 0 0 (by decide)) u20 20),Z2054,Z2054⟩,⟨Z2772,(zp false [3,17,18] [] 0 0 (by decide)),Z2772,Z2772⟩⟩,⟨⟨(R u80 Z388 80),(zb 48 2 (by decide)),(R u80 Z388 80),(R u80 Z388 80)⟩,⟨Z1388,(R (R (zp true [7,21,47] [] 0 0 (by decide)) u8 8) u22 22),Z1388,Z1388⟩,⟨bk107.1.2.2.1.2.2,(zp true [26,38,55] [] 0 0 (by decide)),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩,⟨Z2886,(R (R (zp false [5,29,54] [] 0 0 (by decide)) u70 70) u94 94),Z2886,Z2886⟩⟩,⟨⟨bk45.1.1.1.2.2.2,(R (zp true [7,26] [16] 0 0 (by decide)) u8 8),bk45.1.1.1.2.2.2,bk45.1.1.1.2.2.2⟩,⟨(R u80 Z1659 80),(R (zp true [11,19,47] [] 0 0 (by decide)) u20 20),(R u80 Z1659 80),(R u80 Z1659 80)⟩,⟨(R u109 (R u78 Z2362 78) 109),(R (zp false [5,23] [40] 1 0 (by decide)) u70 70),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨Z3087,(R (zp false [17,29,53] [] 0 0 (by decide)) u94 94),Z3087,Z3087⟩⟩,⟨⟨Z1022,(R (R (zp true [19,21] [16] 1 0 (by decide)) u20 20) u22 22),Z1022,Z1022⟩,⟨Z1873,(R (zp true [14,21,61] [] 0 0 (by decide)) u22 22),Z1873,Z1873⟩,⟨bk49.2.1.1.2.2.2,(zp false [23,57] [40] 1 0 (by decide)),bk49.2.1.1.2.2.2,bk49.2.1.1.2.2.2⟩,⟨Z3320,(zp false [27,39,51] [] 0 0 (by decide)),Z3320,Z3320⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(zb 5 3 (by decide)),(R (zp false [29,51,53] [] 0 0 (by decide)) u94 94),(R u1 Z18 1)⟩,⟨(R (R (R Z1064 u22 22) u23 23) u29 29),(R (zp true [21,31] [32] 0 1 (by decide)) u22 22),(R (R (R Z1064 u22 22) u23 23) u29 29),(R (R (R Z1064 u22 22) u23 23) u29 29)⟩,⟨bk109.1.1.2.2.2.1,(zp true [14,37,47] [] 0 0 (by decide)),bk109.1.1.2.2.2.1,bk109.1.1.2.2.2.1⟩,⟨Z2660,(R (zp false [27,63] [40] 1 0 (by decide)) u64 64),Z2660,Z2660⟩⟩,⟨⟨Z188,(zb 31 0 (by decide)),Z188,Z188⟩,⟨Z1242,(zp true [55,61] [32] 0 1 (by decide)),Z1242,Z1242⟩,⟨Z2089,(R (zp true [21,26,61] [] 0 0 (by decide)) u22 22),Z2089,Z2089⟩,⟨(R u63 Z2795 63),(zp false [3,33,39] [] 0 0 (by decide)),(R u63 Z2795 63),(R u63 Z2795 63)⟩⟩,⟨⟨(R u90 (R u78 Z491 78) 90),(zb 55 4 (by decide)),(R u90 (R u78 Z491 78) 90),(R u90 (R u78 Z491 78) 90)⟩,⟨Z1447,(R (zp true [7,31,61] [] 0 0 (by decide)) u8 8),Z1447,Z1447⟩,⟨bk107.2.1.2.1.2.2,(zp true [31,38,61] [] 0 0 (by decide)),bk107.2.1.2.1.2.2,bk107.2.1.2.1.2.2⟩,⟨Z2960,(zp false [6,18,23] [] 0 0 (by decide)),Z2960,Z2960⟩⟩,⟨⟨(R u80 (R u78 Z817 78) 80),(R (zp true [7,47] [16] 0 0 (by decide)) u8 8),(R u80 (R u78 Z817 78) 80),(R u80 (R u78 Z817 78) 80)⟩,⟨Z1754,(zp true [11,31,47] [] 0 0 (by decide)),Z1754,Z1754⟩,⟨bk49.1.1.1.1.1,(R (zp false [6,29] [46] 0 1 (by decide)) u94 94),bk49.1.1.1.1.1,bk49.1.1.1.1.1⟩,⟨bk109.2.2.2.1.2.1,(R (zp false [20,23,63] [] 0 0 (by decide)) u64 64),bk109.2.2.2.1.2.1,bk109.2.2.2.1.2.1⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.1,(zb 11 4 (by decide)),(R (zp false [33,39,63] [] 0 0 (by decide)) u64 64),bk1.1.2.2.1.2.1⟩,⟨(R Z1143 u94 94),(zp true [26,37] [32] 0 1 (by decide)),(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨Z1983,(R (R (zp true [19,21,41] [] 0 0 (by decide)) u20 20) u22 22),Z1983,Z1983⟩,⟨Z2680,(R (R (zp false [29,63] [46] 0 1 (by decide)) u64 64) u94 94),Z2680,Z2680⟩⟩,⟨⟨(R (R Z270 u8 8) u22 22),(zb 37 1 (by decide)),(R (R Z270 u8 8) u22 22),(R (R Z270 u8 8) u22 22)⟩,⟨(R u90 Z1335 90),(R (R (zp true [7,14,21] [] 0 0 (by decide)) u8 8) u22 22),(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(R (zp true [21,37,55] [] 0 0 (by decide)) u22 22),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩,⟨Z2846,(R (zp false [5,6,39] [] 0 0 (by decide)) u70 70),Z2846,Z2846⟩⟩,⟨⟨bk43.1.1.1.2.1.2,(zb 61 0 (by decide)),bk43.1.1.1.2.1.2,bk43.1.1.1.2.1.2⟩,⟨(R (R u93 (R Z1515 u77 77) 93) u94 94),(R (zp true [7,38,59] [] 0 0 (by decide)) u8 8),(R (R u93 (R Z1515 u77 77) 93) u94 94),(R (R u93 (R Z1515 u77 77) 93) u94 94)⟩,⟨bk45.1.2.1.2.2.2,(zp true [37,38,61] [] 0 0 (by decide)),bk45.1.2.1.2.2.2,bk45.1.2.1.2.2.2⟩,⟨(R u90 Z2987 90),(zp false [6,33,54] [] 0 0 (by decide)),(R u90 Z2987 90),(R u90 Z2987 90)⟩⟩,⟨⟨(R (R Z908 u22 22) u26 26),(zp true [11,31] [32] 0 1 (by decide)),(R (R Z908 u22 22) u26 26),(R (R Z908 u22 22) u26 26)⟩,⟨bk43.1.1.2.1.2.2,(zp true [11,38,41] [] 0 0 (by decide)),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,⟨bk113.1.1.2.2.2.2,(zp false [18,27] [46] 0 1 (by decide)),bk113.1.1.2.2.2.2,bk113.1.1.2.2.2.2⟩,⟨(R Z3208 u94 94),(R (R (zp false [23,29,63] [] 0 0 (by decide)) u64 64) u94 94),(R Z3208 u94 94),(R Z3208 u94 94)⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.1,(zb 18 3 (by decide)),(R (zp false [51,53,63] [] 0 0 (by decide)) u64 64),bk1.2.1.2.1.2.1⟩,⟨(R u87 Z1187 87),(zp true [31,47] [32] 0 1 (by decide)),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨(R Z2021 u47 47),(R (zp true [19,31,41] [] 0 0 (by decide)) u20 20),(R Z2021 u47 47),(R Z2021 u47 47)⟩,⟨Z2745,(R (zp false [3,5,51] [] 0 0 (by decide)) u70 70),Z2745,Z2745⟩⟩,⟨⟨(R u87 Z340 87),(zb 44 1 (by decide)),(R u87 Z340 87),(R u87 Z340 87)⟩,⟨Z1361,(R (R (zp true [7,19,38] [] 0 0 (by decide)) u8 8) u20 20),Z1361,Z1361⟩,⟨bk43.2.1.1.1.1,(zp true [26,31,55] [] 0 0 (by decide)),bk43.2.1.1.1.1,bk43.2.1.1.1.1⟩,⟨Z2874,(R (zp false [5,23,51] [] 0 0 (by decide)) u70 70),Z2874,Z2874⟩⟩,⟨⟨(R Z586 u16 16),(zp true [26] [16,32] 0 1 (by decide)),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u93 (R u87 Z1609 87) 93),(zp true [11,14,35] [] 0 0 (by decide)),(R u93 (R u87 Z1609 87) 93),(R u93 (R u87 Z1609 87) 93)⟩,⟨bk45.2.2.1.1.2.1,(zp false [3,20] [46] 0 1 (by decide)),bk45.2.2.1.1.2.1,bk45.2.2.1.1.2.1⟩,⟨bk107.2.2.1.2.2.2,(zp false [9,39,54] [] 0 0 (by decide)),bk107.2.2.1.2.2.2,bk107.2.2.1.2.2.2⟩⟩,⟨⟨(R u87 Z968 87),(zp true [14,26] [16] 1 0 (by decide)),(R u87 Z968 87),(R u87 Z968 87)⟩,⟨Z1850,(R (zp true [14,19,26] [] 0 0 (by decide)) u20 20),Z1850,Z1850⟩,⟨bk113.1.2.2.1.1,(zp false [23,27] [40] 1 0 (by decide)),bk113.1.2.2.1.1,bk113.1.2.2.1.1⟩,⟨Z3307,(R (zp false [23,54,63] [] 0 0 (by decide)) u64 64),Z3307,Z3307⟩⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u20 20),(zb 24 2 (by decide)),(R (R Z162 u8 8) u20 20),(R (R Z162 u8 8) u20 20)⟩,⟨(R (R (R Z1223 u20 20) u22 22) u23 23),(zp true [37,61] [32] 0 1 (by decide)),(R (R (R Z1223 u20 20) u22 22) u23 23),(R (R (R Z1223 u20 20) u22 22) u23 23)⟩,⟨Z2061,(R (zp true [19,38,61] [] 0 0 (by decide)) u20 20),Z2061,Z2061⟩,⟨Z2776,(zp false [3,17,54] [] 0 0 (by decide)),Z2776,Z2776⟩⟩,⟨⟨Z398,(zb 51 1 (by decide)),Z398,Z398⟩,⟨Z1408,(R (zp true [7,26,31] [] 0 0 (by decide)) u8 8),Z1408,Z1408⟩,⟨bk107.2.1.1.1.2.1,(zp true [26,41,59] [] 0 0 (by decide)),bk107.2.1.1.1.2.1,bk107.2.1.1.1.2.1⟩,⟨Z2891,(R (R (zp false [5,33,63] [] 0 0 (by decide)) u64 64) u70 70),Z2891,Z2891⟩⟩,⟨⟨Z738,(R (zp true [7,31] [16] 0 0 (by decide)) u8 8),Z738,Z738⟩,⟨(R u80 Z1670 80),(R (zp true [11,21,31] [] 0 0 (by decide)) u22 22),(R u80 Z1670 80),(R u80 Z1670 80)⟩,⟨(R u109 bk107.2.2.1.2.1.2 109),(R (R (zp false [5,29] [40] 1 0 (by decide)) u70 70) u94 94),(R u109 bk107.2.2.1.2.1.2 109),(R u109 bk107.2.2.1.2.1.2 109)⟩,⟨Z3095,(zp false [17,39,51] [] 0 0 (by decide)),Z3095,Z3095⟩⟩,⟨⟨Z1027,(R (zp true [19,26] [32] 0 0 (by decide)) u20 20),Z1027,Z1027⟩,⟨Z1878,(zp true [14,26,47] [] 0 0 (by decide)),Z1878,Z1878⟩,⟨bk113.2.1.2.1.2.2,(zp false [24,27] [40] 1 0 (by decide)),bk113.2.1.2.1.2.2,bk113.2.1.2.1.2.2⟩,⟨Z3324,(R (zp false [27,39,63] [] 0 0 (by decide)) u64 64),Z3324,Z3324⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(zb 6 1 (by decide)),(R (zp false [29,53,57] [] 0 0 (by decide)) u94 94),bk65.1.1.1.1.2.2⟩,⟨(R u93 (R u87 Z1070 87) 93),(R (zp true [21,41] [32] 0 1 (by decide)) u22 22),(R u93 (R u87 Z1070 87) 93),(R u93 (R u87 Z1070 87) 93)⟩,⟨Z1955,(zp true [14,38,61] [] 0 0 (by decide)),Z1955,Z1955⟩,⟨Z2667,(R (zp false [29,33] [40] 1 0 (by decide)) u94 94),Z2667,Z2667⟩⟩,⟨⟨Z192,(m.conC 11 (by decide)),Z192,Z192⟩,⟨Z1253,(R (R (zp true [7,11,21] [] 0 0 (by decide)) u8 8) u22 22),Z1253,Z1253⟩,⟨Z2093,(R (zp true [21,31,41] [] 0 0 (by decide)) u22 22),Z2093,Z2093⟩,⟨Z2816,(zp false [3,39,53] [] 0 0 (by decide)),Z2816,Z2816⟩⟩,⟨⟨(R u78 Z498 78),(zb 57 2 (by decide)),(R u78 Z498 78),(R u78 Z498 78)⟩,⟨(R u90 Z1452 90),(R (zp true [7,35,55] [] 0 0 (by decide)) u8 8),(R u90 Z1452 90),(R u90 Z1452 90)⟩,⟨bk107.2.1.2.2.2.1,(zp true [31,41,61] [] 0 0 (by decide)),bk107.2.1.2.2.2.1,bk107.2.1.2.2.2.1⟩,⟨(R Z2971 u26 26),(zp false [6,23,27] [] 0 0 (by decide)),(R Z2971 u26 26),(R Z2971 u26 26)⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.1.2 49),(R (zp true [7,55] [32] 0 0 (by decide)) u8 8),(R u49 bk1.1.2.2.2.1.2 49),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨Z1769,(zp true [11,35,38] [] 0 0 (by decide)),Z1769,Z1769⟩,⟨bk49.1.1.2.2.2.2,(zp false [17,18] [46] 0 1 (by decide)),bk49.1.1.2.2.2.2,bk49.1.1.2.2.2.2⟩,⟨(R u109 (R u93 Z3151 93) 109),(zp false [20,33,39] [] 0 0 (by decide)),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨bk1.1.2.2.2.1.1,(zb 14 3 (by decide)),(R (zp false [33,53,63] [] 0 0 (by decide)) u64 64),bk1.1.2.2.2.1.1⟩,⟨(R u87 Z1175 87),(zp true [26,55] [16] 0 0 (by decide)),(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨(R Z1993 u70 70),(R (R (zp true [19,21,61] [] 0 0 (by decide)) u20 20) u22 22),(R Z1993 u70 70),(R Z1993 u70 70)⟩,⟨bk49.2.2.1.2.1,(R (zp false [39,63] [46] 0 1 (by decide)) u64 64),bk49.2.2.1.2.1,bk49.2.2.1.2.1⟩⟩,⟨⟨Z300,(zb 38 5 (by decide)),Z300,Z300⟩,⟨(R u90 Z1342 90),(R (zp true [7,14,37] [] 0 0 (by decide)) u8 8),(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨Z2175,(R (zp true [21,41,47] [] 0 0 (by decide)) u22 22),Z2175,Z2175⟩,⟨Z2853,(R (zp false [5,17,18] [] 0 0 (by decide)) u70 70),Z2853,Z2853⟩⟩,⟨⟨bk107.1.1.1.1.2.1,(zb 61 4 (by decide)),bk107.1.1.1.1.2.1,bk107.1.1.1.1.2.1⟩,⟨(R (R (R Z1541 u22 22) u26 26) u29 29),(R (zp true [7,41,59] [] 0 0 (by decide)) u8 8),(R (R (R Z1541 u22 22) u26 26) u29 29),(R (R (R Z1541 u22 22) u26 26) u29 29)⟩,⟨(R (R u45 Z2312 45) u47 47),(zp true [38,47,61] [] 0 0 (by decide)),(R (R u45 Z2312 45) u47 47),(R (R u45 Z2312 45) u47 47)⟩,⟨(R u90 Z2991 90),(R (zp false [6,39,63] [] 0 0 (by decide)) u64 64),(R u90 Z2991 90),(R u90 Z2991 90)⟩⟩,⟨⟨(R u90 Z923 90),(zp true [11,41] [32] 0 1 (by decide)),(R u90 Z923 90),(R u90 Z923 90)⟩,⟨bk107.1.1.2.1.2.2,(zp true [11,38,61] [] 0 0 (by decide)),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,⟨(R u113 Z2521 113),(zp false [20,27] [40] 1 0 (by decide)),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨(R u63 Z3229 63),(zp false [23,33,54] [] 0 0 (by decide)),(R u63 Z3229 63),(R u63 Z3229 63)⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(zb 20 1 (by decide)),(R (zp false [53,57,63] [] 0 0 (by decide)) u64 64),bk65.2.1.2.1.2.2⟩,⟨(R u87 Z1191 87),(zp true [31,61] [32] 0 1 (by decide)),(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨Z2044,(R (zp true [19,31,61] [] 0 0 (by decide)) u20 20),Z2044,Z2044⟩,⟨(R Z2757 u22 22),(zp false [3,6,18] [] 0 0 (by decide)),(R Z2757 u22 22),(R Z2757 u22 22)⟩⟩,⟨⟨Z344,(zb 47 1 (by decide)),Z344,Z344⟩,⟨Z1367,(R (R (zp true [7,19,59] [] 0 0 (by decide)) u8 8) u20 20),Z1367,Z1367⟩,⟨bk43.2.1.1.2.1.2,(zp true [26,35,47] [] 0 0 (by decide)),bk43.2.1.1.2.1.2,bk43.2.1.1.2.1.2⟩,⟨Z2878,(R (zp false [5,27,33] [] 0 0 (by decide)) u70 70),Z2878,Z2878⟩⟩,⟨⟨(R Z591 u16 16),(R (zp true [7,14] [32] 0 1 (by decide)) u8 8),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1625,(zp true [11,14,55] [] 0 0 (by decide)),Z1625,Z1625⟩,⟨bk45.2.1.2.2.2.1,(zp false [3,39] [40] 0 0 (by decide)),bk45.2.1.2.2.2.1,bk45.2.1.2.2.2.1⟩,⟨Z3056,(zp false [17,18,39] [] 0 0 (by decide)),Z3056,Z3056⟩⟩,⟨⟨(R u87 Z979 87),(zp true [14,37] [32] 0 1 (by decide)),(R u87 Z979 87),(R u87 Z979 87)⟩,⟨Z1857,(R (zp true [14,19,47] [] 0 0 (by decide)) u20 20),Z1857,Z1857⟩,⟨bk113.1.2.2.2.2.1,(zp false [23,30] [46] 0 1 (by decide)),bk113.1.2.2.2.2.1,bk113.1.2.2.2.2.1⟩,⟨(R Z3312 u127 127),(R (zp false [27,29,39] [] 0 0 (by decide)) u94 94),(R Z3312 u127 127),(R Z3312 u127 127)⟩⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u20 20),(zb 26 2 (by decide)),(R (R Z166 u8 8) u20 20),(R (R Z166 u8 8) u20 20)⟩,⟨(R u87 Z1229 87),(zp true [38,59] [32] 0 1 (by decide)),(R u87 Z1229 87),(R u87 Z1229 87)⟩,⟨Z2077,(R (zp true [19,47,55] [] 0 0 (by decide)) u20 20),Z2077,Z2077⟩,⟨Z2780,(zp false [3,23,33] [] 0 0 (by decide)),Z2780,Z2780⟩⟩,⟨⟨bk1.2.2.2.2.1.2,(zb 53 0 (by decide)),bk1.2.2.2.2.1.2,bk1.2.2.2.2.1.2⟩,⟨Z1412,(R (zp true [7,26,41] [] 0 0 (by decide)) u8 8),Z1412,Z1412⟩,⟨(R u107 Z2241 107),(zp true [26,47,61] [] 0 0 (by decide)),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨bk49.2.2.2.1.2.2,(R (R (zp false [5,51,63] [] 0 0 (by decide)) u64 64) u70 70),bk49.2.2.2.1.2.2,bk49.2.2.2.1.2.2⟩⟩,⟨⟨(R (R Z749 u16 16) u47 47),(R (zp true [7,35] [16] 0 0 (by decide)) u8 8),(R (R Z749 u16 16) u47 47),(R (R Z749 u16 16) u47 47)⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(R (zp true [11,21,59] [] 0 0 (by decide)) u22 22),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,⟨(R (R Z2456 u47 47) u64 64),(R (zp false [5,54] [46] 0 1 (by decide)) u70 70),(R (R Z2456 u47 47) u64 64),(R (R Z2456 u47 47) u64 64)⟩,⟨Z3099,(R (zp false [17,39,63] [] 0 0 (by decide)) u64 64),Z3099,Z3099⟩⟩,⟨⟨Z1031,(R (zp true [19,37] [32] 0 1 (by decide)) u20 20),Z1031,Z1031⟩,⟨Z1884,(zp true [14,31,37] [] 0 0 (by decide)),Z1884,Z1884⟩,⟨bk113.2.1.1.2.1,(zp false [24,57] [40] 1 0 (by decide)),bk113.2.1.1.2.1,bk113.2.1.1.2.1⟩,⟨Z3328,(R (zp false [27,54,63] [] 0 0 (by decide)) u64 64),Z3328,Z3328⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.2.1,(zb 3 1 (by decide)),(R (zp false [29,33,53] [] 0 0 (by decide)) u94 94),bk1.1.1.1.2.2.1⟩,⟨Z1036,(R (zp true [19,61] [32] 0 1 (by decide)) u20 20),Z1036,Z1036⟩,⟨Z1889,(zp true [14,31,59] [] 0 0 (by decide)),Z1889,Z1889⟩,⟨Z2645,(zp false [27,33] [46] 0 1 (by decide)),Z2645,Z2645⟩⟩,⟨⟨Z179,(zb 29 0 (by decide)),Z179,Z179⟩,⟨(R u87 Z1234 87),(zp true [47,55] [16] 0 0 (by decide)),(R u87 Z1234 87),(R u87 Z1234 87)⟩,⟨Z2082,(R (zp true [21,26,35] [] 0 0 (by decide)) u22 22),Z2082,Z2082⟩,⟨Z2785,(zp false [3,24,39] [] 0 0 (by decide)),Z2785,Z2785⟩⟩,⟨⟨Z463,(zb 54 0 (by decide)),Z463,Z463⟩,⟨Z1432,(R (zp true [7,31,35] [] 0 0 (by decide)) u8 8),Z1432,Z1432⟩,⟨bk43.2.1.2.1.1,(zp true [31,35,59] [] 0 0 (by decide)),bk43.2.1.2.1.1,bk43.2.1.2.1.1⟩,⟨Z2942,(zp false [6,9,23] [] 0 0 (by decide)),Z2942,Z2942⟩⟩,⟨⟨(R u80 (R u78 Z806 78) 80),(R (zp true [7,37] [32] 0 1 (by decide)) u8 8),(R u80 (R u78 Z806 78) 80),(R u80 (R u78 Z806 78) 80)⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(zp true [11,26,41] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,⟨(R u80 Z2477 80),(zp false [6,17] [46] 0 1 (by decide)),(R u80 Z2477 80),(R u80 Z2477 80)⟩,⟨Z3104,(R (zp false [18,29,53] [] 0 0 (by decide)) u94 94),Z3104,Z3104⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.1,(zb 9 2 (by decide)),(zp false [30,39,51] [] 0 0 (by decide)),bk65.1.2.1.1.1⟩,⟨(R u93 (R u87 Z1082 87) 93),(R (zp true [21,59] [32] 0 1 (by decide)) u22 22),(R u93 (R u87 Z1082 87) 93),(R u93 (R u87 Z1082 87) 93)⟩,⟨Z1962,(zp true [14,47,61] [] 0 0 (by decide)),Z1962,Z1962⟩,⟨Z2673,(R (zp false [29,53] [40] 1 0 (by decide)) u94 94),Z2673,Z2673⟩⟩,⟨⟨bk1.2.2.1.1.2.2,(zb 33 4 (by decide)),bk1.2.2.1.1.2.2,bk1.2.2.1.1.2.2⟩,⟨(R (R Z1279 u26 26) u29 29),(R (zp true [7,11,38] [] 0 0 (by decide)) u8 8),(R (R Z1279 u26 26) u29 29),(R (R Z1279 u26 26) u29 29)⟩,⟨Z2100,(R (zp true [21,35,37] [] 0 0 (by decide)) u22 22),Z2100,Z2100⟩,⟨(R u87 Z2829 87),(zp false [3,51,54] [] 0 0 (by decide)),(R u87 Z2829 87),(R u87 Z2829 87)⟩⟩,⟨⟨(R u90 (R u78 Z504 78) 90),(zb 59 1 (by decide)),(R u90 (R u78 Z504 78) 90),(R u90 (R u78 Z504 78) 90)⟩,⟨Z1458,(R (zp true [7,37,47] [] 0 0 (by decide)) u8 8),Z1458,Z1458⟩,⟨Z2294,(zp true [31,55,61] [] 0 0 (by decide)),Z2294,Z2294⟩,⟨Z2978,(R (zp false [6,23,63] [] 0 0 (by decide)) u64 64),Z2978,Z2978⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.2.1 113),(R (zp true [7,59] [32] 0 1 (by decide)) u8 8),(R u113 bk65.1.2.2.2.2.1 113),(R u113 bk65.1.2.2.2.2.1 113)⟩,⟨Z1775,(zp true [11,35,61] [] 0 0 (by decide)),Z1775,Z1775⟩,⟨bk113.1.1.1.2.2.2,(zp false [17,27] [46] 0 1 (by decide)),bk113.1.1.1.2.2.2,bk113.1.1.1.2.2.2⟩,⟨(R Z3182 u64 64),(zp false [23,27,51] [] 0 0 (by decide)),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.2,(zb 17 2 (by decide)),(zp false [39,51,57] [] 0 0 (by decide)),bk65.1.2.2.1.2.2⟩,⟨(R u87 Z1180 87),(zp true [31,35] [16] 1 0 (by decide)),(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z2006,(R (zp true [19,26,41] [] 0 0 (by decide)) u20 20),Z2006,Z2006⟩,⟨bk113.2.2.2.1.1,(R (zp false [57,63] [40] 1 0 (by decide)) u64 64),bk113.2.2.2.1.1,bk113.2.2.2.1.1⟩⟩,⟨⟨(R Z326 u23 23),(zb 41 4 (by decide)),(R Z326 u23 23),(R Z326 u23 23)⟩,⟨(R u90 Z1353 90),(R (zp true [7,14,59] [] 0 0 (by decide)) u8 8),(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨Z2201,(R (zp true [21,47,61] [] 0 0 (by decide)) u22 22),Z2201,Z2201⟩,⟨Z2867,(R (zp false [5,17,54] [] 0 0 (by decide)) u70 70),Z2867,Z2867⟩⟩,⟨⟨bk107.1.1.1.2.2.1,(zb 62 3 (by decide)),bk107.1.1.1.2.2.1,bk107.1.1.1.2.2.1⟩,⟨(R u63 Z1579 63),(R (zp true [7,55,59] [] 0 0 (by decide)) u8 8),(R u63 Z1579 63),(R u63 Z1579 63)⟩,⟨bk109.2.1.1.2.1,(zp true [47,55,59] [] 0 0 (by decide)),bk109.2.1.1.2.1,bk109.2.1.1.2.1⟩,⟨bk43.2.2.2.1.2.1,(zp false [9,17,23] [] 0 0 (by decide)),bk43.2.2.2.1.2.1,bk43.2.2.2.1.2.1⟩⟩,⟨⟨Z936,(zp true [11,55] [16] 1 0 (by decide)),Z936,Z936⟩,⟨bk107.1.2.1.1.1,(zp true [11,47,55] [] 0 0 (by decide)),bk107.1.2.1.1.1,bk107.1.2.1.1.1⟩,⟨bk49.1.2.1.2.1,(zp false [20,53] [40] 1 0 (by decide)),bk49.1.2.1.2.1,bk49.1.2.1.2.1⟩,⟨(R u63 (R Z3237 u47 47) 63),(zp false [23,39,57] [] 0 0 (by decide)),(R u63 (R Z3237 u47 47) 63),(R u63 (R Z3237 u47 47) 63)⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.1,(zb 23 0 (by decide)),bk65.2.1.1.2.2.1,bk65.2.1.1.2.2.1⟩,⟨(R u87 Z1196 87),(zp true [35,55] [32] 0 1 (by decide)),(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨Z2050,(R (zp true [19,35,61] [] 0 0 (by decide)) u20 20),Z2050,Z2050⟩,⟨Z2769,(zp false [3,6,57] [] 0 0 (by decide)),Z2769,Z2769⟩⟩,⟨⟨Z385,(zb 47 5 (by decide)),Z385,Z385⟩,⟨Z1384,(R (R (zp true [7,21,37] [] 0 0 (by decide)) u8 8) u22 22),Z1384,Z1384⟩,⟨bk107.2.1.1.1.1,(zp true [26,37,55] [] 0 0 (by decide)),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩,⟨Z2883,(R (R (zp false [5,29,33] [] 0 0 (by decide)) u70 70) u94 94),Z2883,Z2883⟩⟩,⟨⟨(R u80 Z609 80),(R (R (zp true [7,21] [16] 1 0 (by decide)) u8 8) u22 22),(R u80 Z609 80),(R u80 Z609 80)⟩,⟨(R (R Z1648 u16 16) u64 64),(R (zp true [11,19,31] [] 0 0 (by decide)) u20 20),(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨(R u109 (R u78 Z2359 78) 109),(R (zp false [5,17] [46] 0 1 (by decide)) u70 70),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨(R Z3078 u64 64),(zp false [17,23,57] [] 0 0 (by decide)),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨Z1017,(zp true [14,59] [32] 0 1 (by decide)),Z1017,Z1017⟩,⟨Z1866,(R (zp true [14,21,41] [] 0 0 (by decide)) u22 22),Z1866,Z1866⟩,⟨bk113.1.2.1.2.1,(zp false [23,51] [46] 0 1 (by decide)),bk113.1.2.1.2.1,bk113.1.2.1.2.1⟩,⟨Z3317,(zp false [27,33,53] [] 0 0 (by decide)),Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.1.1,(zb 5 0 (by decide)),(R (zp false [29,39,53] [] 0 0 (by decide)) u94 94),bk1.1.1.2.1.1⟩,⟨Z1041,(R (zp true [21,31] [16] 0 0 (by decide)) u22 22),Z1041,Z1041⟩,⟨bk109.1.1.2.2.1,(zp true [14,35,59] [] 0 0 (by decide)),bk109.1.1.2.2.1,bk109.1.1.2.2.1⟩,⟨(R Z2653 u20 20),(zp false [27,54] [40] 1 0 (by decide)),(R Z2653 u20 20),(R Z2653 u20 20)⟩⟩,⟨⟨Z185,(zb 29 4 (by decide)),Z185,Z185⟩,⟨Z1238,(zp true [47,61] [16] 1 0 (by decide)),Z1238,Z1238⟩,⟨Z2086,(R (zp true [21,26,47] [] 0 0 (by decide)) u22 22),Z2086,Z2086⟩,⟨Z2790,(R (zp false [3,29,53] [] 0 0 (by decide)) u94 94),Z2790,Z2790⟩⟩,⟨⟨(R (R Z485 u14 14) u26 26),(zb 55 0 (by decide)),(R (R Z485 u14 14) u26 26),(R (R Z485 u14 14) u26 26)⟩,⟨(R u90 Z1442 90),(R (zp true [7,31,47] [] 0 0 (by decide)) u8 8),(R u90 Z1442 90),(R u90 Z1442 90)⟩,⟨bk43.2.1.1.2.2.2,(zp true [31,37,61] [] 0 0 (by decide)),bk43.2.1.1.2.2.2,bk43.2.1.1.2.2.2⟩,⟨Z2952,(zp false [6,17,33] [] 0 0 (by decide)),Z2952,Z2952⟩⟩,⟨⟨(R u80 (R u78 Z814 78) 80),(R (zp true [7,41] [16] 0 0 (by decide)) u8 8),(R u80 (R u78 Z814 78) 80),(R u80 (R u78 Z814 78) 80)⟩,⟨Z1744,(zp true [11,26,61] [] 0 0 (by decide)),Z1744,Z1744⟩,⟨bk49.1.1.1.1.2.2,(zp false [6,24] [46] 0 1 (by decide)),bk49.1.1.1.1.2.2,bk49.1.1.1.1.2.2⟩,⟨bk45.2.2.2.1.2.1,(zp false [20,23,27] [] 0 0 (by decide)),bk45.2.2.2.1.2.1,bk45.2.2.2.1.2.1⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.1,(zb 11 0 (by decide)),(R (zp false [30,57,63] [] 0 0 (by decide)) u64 64),bk1.1.2.1.2.2.1⟩,⟨Z1128,(zp true [26,31] [32] 0 0 (by decide)),Z1128,Z1128⟩,⟨Z1972,(R (R (zp true [19,21,35] [] 0 0 (by decide)) u20 20) u22 22),Z1972,Z1972⟩,⟨Z2677,(R (zp false [29,57] [46] 0 1 (by decide)) u94 94),Z2677,Z2677⟩⟩,⟨⟨(R (R Z244 u70 70) u77 77),(zb 35 3 (by decide)),(R (R Z244 u70 70) u77 77),(R (R Z244 u70 70) u77 77)⟩,⟨(R u93 (R u90 Z1286 90) 93),(R (zp true [7,11,59] [] 0 0 (by decide)) u8 8),(R u93 (R u90 Z1286 90) 93),(R u93 (R u90 Z1286 90) 93)⟩,⟨(R u45 bk43.1.2.1.2.1.1 45),(R (zp true [21,37,38] [] 0 0 (by decide)) u22 22),(R u45 bk43.1.2.1.2.1.1 45),(R u45 bk43.1.2.1.2.1.1 45)⟩,⟨Z2841,(R (zp false [5,6,17] [] 0 0 (by decide)) u70 70),Z2841,Z2841⟩⟩,⟨⟨bk43.1.1.1.1.2.1,(zb 59 5 (by decide)),bk43.1.1.1.1.2.1,bk43.1.1.1.1.2.1⟩,⟨(R u93 Z1507 93),(R (zp true [7,38,41] [] 0 0 (by decide)) u8 8),(R u93 Z1507 93),(R u93 Z1507 93)⟩,⟨bk45.1.2.2.1.2.2,(zp true [35,37,59] [] 0 0 (by decide)),bk45.1.2.2.1.2.2,bk45.1.2.2.1.2.2⟩,⟨Z2984,(R (zp false [6,29,53] [] 0 0 (by decide)) u94 94),Z2984,Z2984⟩⟩,⟨⟨(R (R (R Z904 u20 20) u22 22) u26 26),(zp true [11,14] [32] 0 1 (by decide)),(R (R (R Z904 u20 20) u22 22) u26 26),(R (R (R Z904 u20 20) u22 22) u26 26)⟩,⟨Z1781,(zp true [11,37,55] [] 0 0 (by decide)),Z1781,Z1781⟩,⟨bk113.1.1.2.2.1,(zp false [18,20] [40] 1 0 (by decide)),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩,⟨Z3205,(R (zp false [23,29,51] [] 0 0 (by decide)) u94 94),Z3205,Z3205⟩⟩⟩,⟨⟨⟨Z88,(zb 18 0 (by decide)),(R (zp false [39,54,63] [] 0 0 (by decide)) u64 64),Z88⟩,⟨(R u87 Z1184 87),(zp true [31,41] [16] 1 0 (by decide)),(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨(R Z2017 u47 47),(R (zp true [19,26,61] [] 0 0 (by decide)) u20 20),(R Z2017 u47 47),(R Z2017 u47 47)⟩,⟨Z2734,(R (zp false [3,5,23] [] 0 0 (by decide)) u70 70),Z2734,Z2734⟩⟩,⟨⟨Z333,(zb 42 2 (by decide)),Z333,Z333⟩,⟨(R (R u90 Z1358 90) u94 94),(R (R (zp true [7,19,31] [] 0 0 (by decide)) u8 8) u20 20),(R (R u90 Z1358 90) u94 94),(R (R u90 Z1358 90) u94 94)⟩,⟨Z2205,(zp true [26,31,38] [] 0 0 (by decide)),Z2205,Z2205⟩,⟨Z2871,(R (zp false [5,23,27] [] 0 0 (by decide)) u70 70),Z2871,Z2871⟩⟩,⟨⟨Z567,(R (zp true [7] [16,32] 1 0 (by decide)) u8 8),Z567,Z567⟩,⟨(R u93 (R u87 Z1600 87) 93),(R (zp true [11,14,21] [] 0 0 (by decide)) u22 22),(R u93 (R u87 Z1600 87) 93),(R u93 (R u87 Z1600 87) 93)⟩,⟨bk109.1.2.1.2.1,(R (zp false [3,5] [46] 0 1 (by decide)) u70 70),bk109.1.2.1.2.1,bk109.1.2.1.2.1⟩,⟨bk107.2.2.2.2.1.1,(R (zp false [9,29,39] [] 0 0 (by decide)) u94 94),bk107.2.2.2.2.1.1,bk107.2.2.2.2.1.1⟩⟩,⟨⟨(R Z960 u20 20),(zp true [11,61] [32] 0 1 (by decide)),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1843,(zp true [11,55,61] [] 0 0 (by decide)),Z1843,Z1843⟩,⟨bk49.1.2.2.2.2.2,(R (zp false [20,63] [40] 1 0 (by decide)) u64 64),bk49.1.2.2.2.2.2,bk49.1.2.2.2.2.2⟩,⟨Z3304,(R (zp false [23,51,63] [] 0 0 (by decide)) u64 64),Z3304,Z3304⟩⟩⟩,⟨⟨⟨Z141,(zb 23 5 (by decide)),Z141,Z141⟩,⟨(R u87 Z1200 87),(zp true [37,47] [32] 0 1 (by decide)),(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨Z2055,(R (zp true [19,38,41] [] 0 0 (by decide)) u20 20),Z2055,Z2055⟩,⟨Z2773,(zp false [3,17,23] [] 0 0 (by decide)),Z2773,Z2773⟩⟩,⟨⟨Z389,(zb 48 4 (by decide)),Z389,Z389⟩,⟨Z1389,(R (R (zp true [7,21,55] [] 0 0 (by decide)) u8 8) u22 22),Z1389,Z1389⟩,⟨bk107.1.2.2.1.1,(zp true [26,38,61] [] 0 0 (by decide)),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩,⟨Z2888,(R (R (R (zp false [5,29,63] [] 0 0 (by decide)) u64 64) u70 70) u94 94),Z2888,Z2888⟩⟩,⟨⟨(R u80 (R u78 Z710 78) 80),(R (zp true [7,26] [16] 1 0 (by decide)) u8 8),(R u80 (R u78 Z710 78) 80),(R u80 (R u78 Z710 78) 80)⟩,⟨Z1660,(R (zp true [11,19,59] [] 0 0 (by decide)) u20 20),Z1660,Z1660⟩,⟨bk109.2.1.2.1.2,(R (zp false [5,23] [46] 0 1 (by decide)) u70 70),bk109.2.1.2.1.2,bk109.2.1.2.1.2⟩,⟨Z3089,(R (R (zp false [17,29,63] [] 0 0 (by decide)) u64 64) u94 94),Z3089,Z3089⟩⟩,⟨⟨Z1024,(R (R (zp true [19,21] [32] 0 1 (by decide)) u20 20) u22 22),Z1024,Z1024⟩,⟨Z1875,(zp true [14,26,35] [] 0 0 (by decide)),Z1875,Z1875⟩,⟨bk49.2.1.1.1.2.2,(zp false [23,57] [46] 0 1 (by decide)),bk49.2.1.1.1.2.2,bk49.2.1.1.1.2.2⟩,⟨Z3321,(zp false [27,39,53] [] 0 0 (by decide)),Z3321,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.1,(zb 5 4 (by decide)),(R (zp false [29,51,54] [] 0 0 (by decide)) u94 94),bk65.1.1.1.1.2.1⟩,⟨(R (R Z1065 u22 22) u23 23),(R (zp true [21,37] [16] 1 0 (by decide)) u22 22),(R (R Z1065 u22 22) u23 23),(R (R Z1065 u22 22) u23 23)⟩,⟨Z1939,(zp true [14,37,59] [] 0 0 (by decide)),Z1939,Z1939⟩,⟨Z2662,(R (zp false [27,63] [46] 0 1 (by decide)) u64 64),Z2662,Z2662⟩⟩,⟨⟨Z189,(zb 31 2 (by decide)),Z189,Z189⟩,⟨Z1243,(zp true [59,61] [32] 0 1 (by decide)),Z1243,Z1243⟩,⟨Z2090,(R (zp true [21,31,35] [] 0 0 (by decide)) u22 22),Z2090,Z2090⟩,⟨(R u63 Z2801 63),(zp false [3,33,51] [] 0 0 (by decide)),(R u63 Z2801 63),(R u63 Z2801 63)⟩⟩,⟨⟨(R u78 Z492 78),(zb 56 2 (by decide)),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1448,(R (zp true [7,35,37] [] 0 0 (by decide)) u8 8),Z1448,Z1448⟩,⟨bk107.2.1.2.1.2.1,(zp true [31,41,47] [] 0 0 (by decide)),bk107.2.1.2.1.2.1,bk107.2.1.2.1.2.1⟩,⟨Z2963,(zp false [6,18,33] [] 0 0 (by decide)),Z2963,Z2963⟩⟩,⟨⟨(R u80 (R u78 Z818 78) 80),(R (zp true [7,47] [32] 0 0 (by decide)) u8 8),(R u80 (R u78 Z818 78) 80),(R u80 (R u78 Z818 78) 80)⟩,⟨Z1755,(zp true [11,31,55] [] 0 0 (by decide)),Z1755,Z1755⟩,⟨bk49.1.1.2.1.2.1,(zp false [6,39] [40] 0 0 (by decide)),bk49.1.1.2.1.2.1,bk49.1.1.2.1.2.1⟩,⟨bk109.2.2.2.1.1,(R (zp false [20,27,63] [] 0 0 (by decide)) u64 64),bk109.2.2.2.1.1,bk109.2.2.2.1.1⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.2,(zb 11 5 (by decide)),(zp false [33,51,54] [] 0 0 (by decide)),bk1.1.2.1.2.2.2⟩,⟨(R (R Z1145 u70 70) u94 94),(zp true [26,38] [16] 0 0 (by decide)),(R (R Z1145 u70 70) u94 94),(R (R Z1145 u70 70) u94 94)⟩,⟨Z1990,(R (R (zp true [19,21,47] [] 0 0 (by decide)) u20 20) u22 22),Z1990,Z1990⟩,⟨Z2681,(zp false [30,39] [46] 0 1 (by decide)),Z2681,Z2681⟩⟩,⟨⟨(R (R (R Z271 u8 8) u14 14) u22 22),(zb 37 3 (by decide)),(R (R (R Z271 u8 8) u14 14) u22 22),(R (R (R Z271 u8 8) u14 14) u22 22)⟩,⟨(R u90 Z1336 90),(R (zp true [7,14,26] [] 0 0 (by decide)) u8 8),(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(R (zp true [21,37,59] [] 0 0 (by decide)) u22 22),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,⟨Z2847,(R (zp false [5,6,54] [] 0 0 (by decide)) u70 70),Z2847,Z2847⟩⟩,⟨⟨bk43.1.1.1.2.2.1,(zb 61 1 (by decide)),bk43.1.1.1.2.2.1,bk43.1.1.1.2.2.1⟩,⟨(R (R u93 (R Z1516 u77 77) 93) u94 94),(R (zp true [7,38,61] [] 0 0 (by decide)) u8 8),(R (R u93 (R Z1516 u77 77) 93) u94 94),(R (R u93 (R Z1516 u77 77) 93) u94 94)⟩,⟨bk45.1.2.1.2.2.1,(zp true [37,41,47] [] 0 0 (by decide)),bk45.1.2.1.2.2.1,bk45.1.2.1.2.2.1⟩,⟨(R u90 Z2988 90),(R (zp false [6,33,63] [] 0 0 (by decide)) u64 64),(R u90 Z2988 90),(R u90 Z2988 90)⟩⟩,⟨⟨(R u90 Z920 90),(zp true [11,35] [32] 0 1 (by decide)),(R u90 Z920 90),(R u90 Z920 90)⟩,⟨bk43.1.1.2.2.1.1,(zp true [11,38,47] [] 0 0 (by decide)),bk43.1.1.2.2.1.1,bk43.1.1.2.2.1.1⟩,⟨bk113.1.1.2.2.2.1,(R (zp false [18,29] [46] 0 1 (by decide)) u94 94),bk113.1.1.2.2.2.1,bk113.1.1.2.2.2.1⟩,⟨(R Z3209 u94 94),(zp false [23,33,39] [] 0 0 (by decide)),(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(zb 18 4 (by decide)),(R (zp false [51,54,63] [] 0 0 (by decide)) u64 64),bk1.2.1.1.2.1.2⟩,⟨(R u87 Z1188 87),(zp true [31,55] [32] 0 1 (by decide)),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨(R Z2022 u47 47),(R (zp true [19,31,47] [] 0 0 (by decide)) u20 20),(R Z2022 u47 47),(R Z2022 u47 47)⟩,⟨Z2748,(R (zp false [3,5,54] [] 0 0 (by decide)) u70 70),Z2748,Z2748⟩⟩,⟨⟨Z341,(zb 44 2 (by decide)),Z341,Z341⟩,⟨Z1362,(R (R (zp true [7,19,41] [] 0 0 (by decide)) u8 8) u20 20),Z1362,Z1362⟩,⟨bk43.1.2.2.2.1.1,(zp true [26,31,59] [] 0 0 (by decide)),bk43.1.2.2.2.1.1,bk43.1.2.2.2.1.1⟩,⟨Z2875,(R (zp false [5,23,53] [] 0 0 (by decide)) u70 70),Z2875,Z2875⟩⟩,⟨⟨(R Z587 u16 16),(R (zp true [7,11] [32] 0 0 (by decide)) u8 8),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u93 Z1610 93),(zp true [11,14,37] [] 0 0 (by decide)),(R u93 Z1610 93),(R u93 Z1610 93)⟩,⟨bk45.2.2.1.1.1,(zp false [3,27] [46] 0 1 (by decide)),bk45.2.2.1.1.1,bk45.2.2.1.1.1⟩,⟨bk107.2.2.1.2.2.1,(R (zp false [9,53,63] [] 0 0 (by decide)) u64 64),bk107.2.2.1.2.2.1,bk107.2.2.1.2.2.1⟩⟩,⟨⟨(R u87 Z969 87),(zp true [14,26] [32] 0 1 (by decide)),(R u87 Z969 87),(R u87 Z969 87)⟩,⟨Z1851,(R (zp true [14,19,31] [] 0 0 (by decide)) u20 20),Z1851,Z1851⟩,⟨bk113.1.2.2.1.2.1,(zp false [23,27] [46] 0 1 (by decide)),bk113.1.2.2.1.2.1,bk113.1.2.2.1.2.1⟩,⟨Z3308,(R (zp false [23,57,63] [] 0 0 (by decide)) u64 64),Z3308,Z3308⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),(zb 24 3 (by decide)),(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R (R (R (R Z1224 u8 8) u20 20) u22 22) u23 23),(zp true [38,41] [32] 0 1 (by decide)),(R (R (R (R Z1224 u8 8) u20 20) u22 22) u23 23),(R (R (R (R Z1224 u8 8) u20 20) u22 22) u23 23)⟩,⟨Z2063,(R (zp true [19,41,47] [] 0 0 (by decide)) u20 20),Z2063,Z2063⟩,⟨Z2777,(zp false [3,18,39] [] 0 0 (by decide)),Z2777,Z2777⟩⟩,⟨⟨(R u80 Z399 80),(zb 51 2 (by decide)),(R u80 Z399 80),(R u80 Z399 80)⟩,⟨Z1409,(R (zp true [7,26,35] [] 0 0 (by decide)) u8 8),Z1409,Z1409⟩,⟨bk107.1.2.1.2.2.2,(zp true [26,41,61] [] 0 0 (by decide)),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩,⟨Z2892,(R (zp false [5,39,51] [] 0 0 (by decide)) u70 70),Z2892,Z2892⟩⟩,⟨⟨(R (R Z746 u16 16) u47 47),(R (zp true [7,31] [16] 1 0 (by decide)) u8 8),(R (R Z746 u16 16) u47 47),(R (R Z746 u16 16) u47 47)⟩,⟨(R u80 Z1671 80),(R (zp true [11,21,35] [] 0 0 (by decide)) u22 22),(R u80 Z1671 80),(R u80 Z1671 80)⟩,⟨(R u109 bk107.2.2.1.1.2.2 109),(R (R (zp false [5,29] [46] 0 1 (by decide)) u70 70) u94 94),(R u109 bk107.2.2.1.1.2.2 109),(R u109 bk107.2.2.1.1.2.2 109)⟩,⟨Z3096,(zp false [17,39,53] [] 0 0 (by decide)),Z3096,Z3096⟩⟩,⟨⟨Z1028,(R (zp true [19,26] [32] 0 1 (by decide)) u20 20),Z1028,Z1028⟩,⟨Z1879,(zp true [14,26,55] [] 0 0 (by decide)),Z1879,Z1879⟩,⟨bk113.2.1.2.2.1,(R (zp false [24,29] [46] 0 1 (by decide)) u94 94),bk113.2.1.2.2.1,bk113.2.1.2.2.1⟩,⟨Z3325,(zp false [27,51,54] [] 0 0 (by decide)),Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,(zb 6 4 (by decide)),(R (R (zp false [29,53,63] [] 0 0 (by decide)) u64 64) u94 94),bk65.1.1.2.1.2.1⟩,⟨(R u87 Z1071 87),(R (zp true [21,47] [16] 0 0 (by decide)) u22 22),(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z1956,(zp true [14,41,47] [] 0 0 (by decide)),Z1956,Z1956⟩,⟨Z2668,(R (zp false [29,33] [46] 0 1 (by decide)) u94 94),Z2668,Z2668⟩⟩,⟨⟨Z193,(zb 33 0 (by decide)),Z193,Z193⟩,⟨Z1254,(R (zp true [7,11,26] [] 0 0 (by decide)) u8 8),Z1254,Z1254⟩,⟨Z2094,(R (zp true [21,31,47] [] 0 0 (by decide)) u22 22),Z2094,Z2094⟩,⟨(R u87 Z2817 87),(zp false [3,39,54] [] 0 0 (by decide)),(R u87 Z2817 87),(R u87 Z2817 87)⟩⟩,⟨⟨(R u90 Z499 90),(zb 57 3 (by decide)),(R u90 Z499 90),(R u90 Z499 90)⟩,⟨(R u90 Z1453 90),(R (zp true [7,35,59] [] 0 0 (by decide)) u8 8),(R u90 Z1453 90),(R u90 Z1453 90)⟩,⟨bk107.2.1.2.2.2.2,(zp true [31,47,55] [] 0 0 (by decide)),bk107.2.1.2.2.2.2,bk107.2.1.2.2.2.2⟩,⟨(R Z2972 u26 26),(zp false [6,23,33] [] 0 0 (by decide)),(R Z2972 u26 26),(R Z2972 u26 26)⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.1 49),(R (zp true [7,55] [32] 0 1 (by decide)) u8 8),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨Z1770,(zp true [11,35,41] [] 0 0 (by decide)),Z1770,Z1770⟩,⟨bk49.1.1.2.2.2.1,(zp false [17,20] [40] 1 0 (by decide)),bk49.1.1.2.2.2.1,bk49.1.1.2.2.2.1⟩,⟨Z3158,(R (zp false [20,39,63] [] 0 0 (by decide)) u64 64),Z3158,Z3158⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(zb 14 4 (by decide)),(R (zp false [33,54,63] [] 0 0 (by decide)) u64 64),bk1.1.2.1.1.2.1⟩,⟨(R u87 Z1176 87),(zp true [26,59] [16] 0 0 (by decide)),(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨(R Z1994 u70 70),(R (zp true [19,26,31] [] 0 0 (by decide)) u20 20),(R Z1994 u70 70),(R Z1994 u70 70)⟩,⟨bk113.2.2.1.2.1,(R (zp false [51,63] [46] 0 1 (by decide)) u64 64),bk113.2.2.1.2.1,bk113.2.2.1.2.1⟩⟩,⟨⟨Z315,(zb 41 0 (by decide)),Z315,Z315⟩,⟨(R u90 Z1343 90),(R (zp true [7,14,38] [] 0 0 (by decide)) u8 8),(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨Z2176,(R (zp true [21,41,59] [] 0 0 (by decide)) u22 22),Z2176,Z2176⟩,⟨Z2856,(R (zp false [5,17,23] [] 0 0 (by decide)) u70 70),Z2856,Z2856⟩⟩,⟨⟨bk107.1.1.1.1.2.2,(zb 62 0 (by decide)),bk107.1.1.1.1.2.2,bk107.1.1.1.1.2.2⟩,⟨(R (R (R (R Z1544 u14 14) u22 22) u26 26) u29 29),(R (zp true [7,41,61] [] 0 0 (by decide)) u8 8),(R (R (R (R Z1544 u14 14) u22 22) u26 26) u29 29),(R (R (R (R Z1544 u14 14) u22 22) u26 26) u29 29)⟩,⟨bk109.1.2.2.2.2.2,(zp true [41,47,55] [] 0 0 (by decide)),bk109.1.2.2.2.2.2,bk109.1.2.2.2.2.2⟩,⟨(R u90 Z2992 90),(zp false [6,51,54] [] 0 0 (by decide)),(R u90 Z2992 90),(R u90 Z2992 90)⟩⟩,⟨⟨(R u90 Z924 90),(zp true [11,47] [16] 0 0 (by decide)),(R u90 Z924 90),(R u90 Z924 90)⟩,⟨bk107.1.1.2.2.1.2,(zp true [11,41,47] [] 0 0 (by decide)),bk107.1.1.2.2.1.2,bk107.1.1.2.2.1.2⟩,⟨Z2522,(R (zp false [20,29] [40] 1 0 (by decide)) u94 94),Z2522,Z2522⟩,⟨(R (R u63 (R Z3232 u47 47) 63) u64 64),(R (zp false [23,33,63] [] 0 0 (by decide)) u64 64),(R (R u63 (R Z3232 u47 47) 63) u64 64),(R (R u63 (R Z3232 u47 47) 63) u64 64)⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.2,(zb 20 2 (by decide)),bk65.2.1.1.2.2.2,bk65.2.1.1.2.2.2⟩,⟨(R u87 Z1192 87),(zp true [35,37] [32] 0 1 (by decide)),(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨Z2046,(R (zp true [19,35,37] [] 0 0 (by decide)) u20 20),Z2046,Z2046⟩,⟨(R Z2759 u22 22),(zp false [3,6,23] [] 0 0 (by decide)),(R Z2759 u22 22),(R Z2759 u22 22)⟩⟩,⟨⟨(R u87 Z345 87),(zb 47 2 (by decide)),(R u87 Z345 87),(R u87 Z345 87)⟩,⟨Z1368,(R (R (zp true [7,19,61] [] 0 0 (by decide)) u8 8) u20 20),Z1368,Z1368⟩,⟨(R (R u43 Z2225 43) u47 47),(zp true [26,35,55] [] 0 0 (by decide)),(R (R u43 Z2225 43) u47 47),(R (R u43 Z2225 43) u47 47)⟩,⟨Z2879,(R (zp false [5,27,39] [] 0 0 (by decide)) u70 70),Z2879,Z2879⟩⟩,⟨⟨Z593,(R (R (zp true [7,19] [16] 1 0 (by decide)) u8 8) u20 20),Z593,Z593⟩,⟨Z1626,(zp true [11,14,59] [] 0 0 (by decide)),Z1626,Z1626⟩,⟨bk45.2.1.2.1.2.1,(zp false [3,39] [40] 1 0 (by decide)),bk45.2.1.2.1.2.1,bk45.2.1.2.1.2.1⟩,⟨Z3067,(zp false [17,23,33] [] 0 0 (by decide)),Z3067,Z3067⟩⟩,⟨⟨(R u87 Z980 87),(zp true [14,38] [32] 0 1 (by decide)),(R u87 Z980 87),(R u87 Z980 87)⟩,⟨Z1858,(R (zp true [14,19,61] [] 0 0 (by decide)) u20 20),Z1858,Z1858⟩,⟨bk113.1.2.2.2.1,(zp false [23,33] [40] 1 0 (by decide)),bk113.1.2.2.2.1,bk113.1.2.2.2.1⟩,⟨(R Z3313 u127 127),(R (zp false [27,29,53] [] 0 0 (by decide)) u94 94),(R Z3313 u127 127),(R Z3313 u127 127)⟩⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u20 20),(zb 26 4 (by decide)),(R (R Z167 u8 8) u20 20),(R (R Z167 u8 8) u20 20)⟩,⟨(R u87 Z1230 87),(zp true [38,61] [32] 0 1 (by decide)),(R u87 Z1230 87),(R u87 Z1230 87)⟩,⟨Z2078,(R (zp true [19,47,59] [] 0 0 (by decide)) u20 20),Z2078,Z2078⟩,⟨Z2781,(zp false [3,23,39] [] 0 0 (by decide)),Z2781,Z2781⟩⟩,⟨⟨bk65.2.2.2.2.2.1,(zb 53 2 (by decide)),bk65.2.2.2.2.2.1,bk65.2.2.2.2.2.1⟩,⟨Z1413,(R (zp true [7,26,47] [] 0 0 (by decide)) u8 8),Z1413,Z1413⟩,⟨Z2242,(zp true [26,55,59] [] 0 0 (by decide)),Z2242,Z2242⟩,⟨bk49.2.2.2.1.1,(R (zp false [5,53,54] [] 0 0 (by decide)) u70 70),bk49.2.2.2.1.1,bk49.2.2.2.1.1⟩⟩,⟨⟨(R u80 Z758 80),(R (zp true [7,35] [16] 1 0 (by decide)) u8 8),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u49 bk1.2.1.2.2.1.2 49),(R (zp true [11,21,61] [] 0 0 (by decide)) u22 22),(R u49 bk1.2.1.2.2.1.2 49),(R u49 bk1.2.1.2.2.1.2 49)⟩,⟨(R (R Z2457 u16 16) u47 47),(R (zp false [5,57] [40] 1 0 (by decide)) u70 70),(R (R Z2457 u16 16) u47 47),(R (R Z2457 u16 16) u47 47)⟩,⟨Z3100,(zp false [17,53,54] [] 0 0 (by decide)),Z3100,Z3100⟩⟩,⟨⟨Z1032,(R (zp true [19,41] [32] 0 1 (by decide)) u20 20),Z1032,Z1032⟩,⟨Z1885,(zp true [14,31,38] [] 0 0 (by decide)),Z1885,Z1885⟩,⟨bk113.2.1.1.1.2.2,(R (zp false [27,29] [40] 1 0 (by decide)) u94 94),bk113.2.1.1.1.2.2,bk113.2.1.1.1.2.2⟩,⟨Z3333,(R (zp false [27,57,63] [] 0 0 (by decide)) u64 64),Z3333,Z3333⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.1,(zb 3 2 (by decide)),(R (zp false [29,33,54] [] 0 0 (by decide)) u94 94),bk1.1.1.2.1.2.1⟩,⟨Z1037,(R (zp true [21,26] [16] 0 0 (by decide)) u22 22),Z1037,Z1037⟩,⟨Z1890,(zp true [14,31,61] [] 0 0 (by decide)),Z1890,Z1890⟩,⟨(R Z2650 u20 20),(zp false [27,39] [46] 0 1 (by decide)),(R Z2650 u20 20),(R Z2650 u20 20)⟩⟩,⟨⟨Z180,(zb 29 1 (by decide)),Z180,Z180⟩,⟨(R u87 Z1235 87),(zp true [47,55] [32] 0 0 (by decide)),(R u87 Z1235 87),(R u87 Z1235 87)⟩,⟨Z2083,(R (zp true [21,26,37] [] 0 0 (by decide)) u22 22),Z2083,Z2083⟩,⟨Z2786,(zp false [3,27,39] [] 0 0 (by decide)),Z2786,Z2786⟩⟩,⟨⟨Z474,(zb 54 1 (by decide)),Z474,Z474⟩,⟨(R (R Z1435 u20 20) u26 26),(R (zp true [7,31,37] [] 0 0 (by decide)) u8 8),(R (R Z1435 u20 20) u26 26),(R (R Z1435 u20 20) u26 26)⟩,⟨bk43.2.1.2.2.2.1,(zp true [31,35,61] [] 0 0 (by decide)),bk43.2.1.2.2.2.1,bk43.2.1.2.2.2.1⟩,⟨Z2946,(zp false [6,9,39] [] 0 0 (by decide)),Z2946,Z2946⟩⟩,⟨⟨(R u80 (R u78 Z807 78) 80),(R (zp true [7,38] [16] 0 0 (by decide)) u8 8),(R u80 (R u78 Z807 78) 80),(R u80 (R u78 Z807 78) 80)⟩,⟨Z1731,(zp true [11,26,47] [] 0 0 (by decide)),Z1731,Z1731⟩,⟨(R u80 Z2479 80),(zp false [6,20] [40] 1 0 (by decide)),(R u80 Z2479 80),(R u80 Z2479 80)⟩,⟨Z3105,(R (R (zp false [18,29,63] [] 0 0 (by decide)) u64 64) u94 94),Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(zb 9 3 (by decide)),(R (zp false [30,39,63] [] 0 0 (by decide)) u64 64),(R u65 Z34 65)⟩,⟨(R u93 (R u87 Z1083 87) 93),(R (zp true [21,61] [32] 0 1 (by decide)) u22 22),(R u93 (R u87 Z1083 87) 93),(R u93 (R u87 Z1083 87) 93)⟩,⟨Z1964,(zp true [14,55,61] [] 0 0 (by decide)),Z1964,Z1964⟩,⟨Z2674,(R (zp false [29,53] [46] 0 1 (by decide)) u94 94),Z2674,Z2674⟩⟩,⟨⟨bk1.2.2.1.2.1.1,(zb 33 5 (by decide)),bk1.2.2.1.2.1.1,bk1.2.2.1.2.1.1⟩,⟨(R u93 (R u90 Z1281 90) 93),(R (zp true [7,11,41] [] 0 0 (by decide)) u8 8),(R u93 (R u90 Z1281 90) 93),(R u93 (R u90 Z1281 90) 93)⟩,⟨Z2101,(R (zp true [21,35,38] [] 0 0 (by decide)) u22 22),Z2101,Z2101⟩,⟨(R u87 Z2832 87),(zp false [3,53,54] [] 0 0 (by decide)),(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩,⟨⟨(R u90 Z505 90),(zb 59 2 (by decide)),(R u90 Z505 90),(R u90 Z505 90)⟩,⟨Z1459,(R (zp true [7,37,55] [] 0 0 (by decide)) u8 8),Z1459,Z1459⟩,⟨bk45.1.2.2.2.2.1,(zp true [31,59,61] [] 0 0 (by decide)),bk45.1.2.2.2.2.1,bk45.1.2.2.2.2.1⟩,⟨(R u90 Z2979 90),(zp false [6,24,39] [] 0 0 (by decide)),(R u90 Z2979 90),(R u90 Z2979 90)⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.2.2 113),(R (zp true [7,61] [16] 1 0 (by decide)) u8 8),(R u113 bk65.1.2.2.2.2.2 113),(R u113 bk65.1.2.2.2.2.2 113)⟩,⟨Z1778,(zp true [11,37,38] [] 0 0 (by decide)),Z1778,Z1778⟩,⟨bk113.1.1.1.1.2.2,(R (zp false [17,29] [46] 0 1 (by decide)) u94 94),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩,⟨Z3186,(zp false [23,27,54] [] 0 0 (by decide)),Z3186,Z3186⟩⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(zb 17 3 (by decide)),(R (zp false [39,51,63] [] 0 0 (by decide)) u64 64),bk65.1.2.2.2.1.1⟩,⟨(R u87 Z1181 87),(zp true [31,35] [32] 0 1 (by decide)),(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z2009,(R (zp true [19,26,47] [] 0 0 (by decide)) u20 20),Z2009,Z2009⟩,⟨bk113.2.2.1.2.2.2,(R (zp false [57,63] [46] 0 1 (by decide)) u64 64),bk113.2.2.1.2.2.2,bk113.2.2.1.2.2.2⟩⟩,⟨⟨(R u87 Z329 87),(zb 41 5 (by decide)),(R u87 Z329 87),(R u87 Z329 87)⟩,⟨(R (R u90 Z1354 90) u94 94),(R (zp true [7,14,61] [] 0 0 (by decide)) u8 8),(R (R u90 Z1354 90) u94 94),(R (R u90 Z1354 90) u94 94)⟩,⟨Z2202,(R (zp true [21,55,59] [] 0 0 (by decide)) u22 22),Z2202,Z2202⟩,⟨Z2868,(R (R (zp false [5,18,29] [] 0 0 (by decide)) u70 70) u94 94),Z2868,Z2868⟩⟩,⟨⟨bk107.1.1.1.2.2.2,(zb 62 4 (by decide)),bk107.1.1.1.2.2.2,bk107.1.1.1.2.2.2⟩,⟨(R u63 Z1582 63),(R (zp true [7,55,61] [] 0 0 (by decide)) u8 8),(R u63 Z1582 63),(R u63 Z1582 63)⟩,⟨bk109.2.1.1.2.2.2,(zp true [47,55,61] [] 0 0 (by decide)),bk109.2.1.1.2.2.2,bk109.2.1.1.2.2.2⟩,⟨(R u63 bk43.2.2.2.1.1 63),(zp false [9,23,39] [] 0 0 (by decide)),(R u63 bk43.2.2.2.1.1 63),(R u63 bk43.2.2.2.1.1 63)⟩⟩,⟨⟨(R (R Z957 u20 20) u23 23),(zp true [11,55] [32] 0 1 (by decide)),(R (R Z957 u20 20) u23 23),(R (R Z957 u20 20) u23 23)⟩,⟨Z1837,(zp true [11,47,59] [] 0 0 (by decide)),Z1837,Z1837⟩,⟨bk49.1.2.2.2.1,(zp false [20,54] [40] 1 0 (by decide)),bk49.1.2.2.2.1,bk49.1.2.2.2.1⟩,⟨Z3301,(R (zp false [23,39,63] [] 0 0 (by decide)) u64 64),Z3301,Z3301⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(zb 23 1 (by decide)),bk65.2.1.1.1.2.1,bk65.2.1.1.1.2.1⟩,⟨(R u87 Z1197 87),(zp true [35,61] [32] 0 1 (by decide)),(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨Z2051,(R (zp true [19,37,41] [] 0 0 (by decide)) u20 20),Z2051,Z2051⟩,⟨Z2770,(R (zp false [3,6,63] [] 0 0 (by decide)) u64 64),Z2770,Z2770⟩⟩,⟨⟨Z386,(zb 48 0 (by decide)),Z386,Z386⟩,⟨Z1385,(R (R (zp true [7,21,38] [] 0 0 (by decide)) u8 8) u22 22),Z1385,Z1385⟩,⟨bk107.1.2.2.2.1.1,(zp true [26,37,61] [] 0 0 (by decide)),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩,⟨Z2884,(R (R (zp false [5,29,39] [] 0 0 (by decide)) u70 70) u94 94),Z2884,Z2884⟩⟩,⟨⟨Z615,(R (R (zp true [7,21] [32] 0 0 (by decide)) u8 8) u22 22),Z615,Z615⟩,⟨(R (R Z1650 u16 16) u64 64),(R (zp true [11,19,35] [] 0 0 (by decide)) u20 20),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨bk109.2.1.2.2.1,(R (zp false [5,20] [40] 1 0 (by decide)) u70 70),bk109.2.1.2.2.1,bk109.2.1.2.2.1⟩,⟨Z3083,(R (zp false [17,23,63] [] 0 0 (by decide)) u64 64),Z3083,Z3083⟩⟩,⟨⟨Z1018,(zp true [14,61] [16] 1 0 (by decide)),Z1018,Z1018⟩,⟨Z1867,(R (zp true [14,21,47] [] 0 0 (by decide)) u22 22),Z1867,Z1867⟩,⟨bk49.2.1.2.1.2.1,(zp false [23,53] [40] 1 0 (by decide)),bk49.2.1.2.1.2.1,bk49.2.1.2.1.2.1⟩,⟨Z3318,(zp false [27,33,54] [] 0 0 (by decide)),Z3318,Z3318⟩⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.2.2.1,(zb 5 1 (by decide)),(R (zp false [29,39,54] [] 0 0 (by decide)) u94 94),bk1.1.1.2.2.2.1⟩,⟨Z1042,(R (zp true [21,31] [16] 1 0 (by decide)) u22 22),Z1042,Z1042⟩,⟨bk109.1.1.2.1.2,(zp true [14,35,61] [] 0 0 (by decide)),bk109.1.1.2.1.2,bk109.1.1.2.1.2⟩,⟨(R Z2654 u20 20),(zp false [27,54] [46] 0 1 (by decide)),(R Z2654 u20 20),(R Z2654 u20 20)⟩⟩,⟨⟨Z186,(zb 29 5 (by decide)),Z186,Z186⟩,⟨Z1239,(zp true [47,61] [32] 0 1 (by decide)),Z1239,Z1239⟩,⟨Z2087,(R (zp true [21,26,55] [] 0 0 (by decide)) u22 22),Z2087,Z2087⟩,⟨(R u63 Z2792 63),(R (R (zp false [3,29,63] [] 0 0 (by decide)) u64 64) u94 94),(R u63 Z2792 63),(R u63 Z2792 63)⟩⟩,⟨⟨(R u78 Z486 78),(zb 55 3 (by decide)),(R u78 Z486 78),(R u78 Z486 78)⟩,⟨(R u90 Z1443 90),(R (zp true [7,31,55] [] 0 0 (by decide)) u8 8),(R u90 Z1443 90),(R u90 Z1443 90)⟩,⟨bk43.2.1.1.2.2.1,(zp true [31,38,41] [] 0 0 (by decide)),bk43.2.1.1.2.2.1,bk43.2.1.1.2.2.1⟩,⟨Z2957,(zp false [6,17,39] [] 0 0 (by decide)),Z2957,Z2957⟩⟩,⟨⟨(R u80 (R u78 Z815 78) 80),(R (zp true [7,41] [16] 1 0 (by decide)) u8 8),(R u80 (R u78 Z815 78) 80),(R u80 (R u78 Z815 78) 80)⟩,⟨Z1748,(zp true [11,31,37] [] 0 0 (by decide)),Z1748,Z1748⟩,⟨bk49.1.1.1.2.1,(zp false [6,27] [46] 0 1 (by decide)),bk49.1.1.1.2.1,bk49.1.1.1.2.1⟩,⟨(R u63 bk45.2.2.2.2.2.2 63),(zp false [20,23,39] [] 0 0 (by decide)),(R u63 bk45.2.2.2.2.2.2 63),(R u63 bk45.2.2.2.2.2.2 63)⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.2,(zb 11 1 (by decide)),(zp false [33,39,51] [] 0 0 (by decide)),bk1.1.2.1.1.2.2⟩,⟨Z1134,(zp true [26,31] [32] 0 1 (by decide)),Z1134,Z1134⟩,⟨Z1975,(R (R (zp true [19,21,37] [] 0 0 (by decide)) u20 20) u22 22),Z1975,Z1975⟩,⟨Z2678,(R (R (zp false [29,63] [40] 0 0 (by decide)) u64 64) u94 94),Z2678,Z2678⟩⟩,⟨⟨(R (R (R Z268 u8 8) u14 14) u22 22),(zb 35 4 (by decide)),(R (R (R Z268 u8 8) u14 14) u22 22),(R (R (R Z268 u8 8) u14 14) u22 22)⟩,⟨(R u93 (R u90 Z1287 90) 93),(R (zp true [7,11,61] [] 0 0 (by decide)) u8 8),(R u93 (R u90 Z1287 90) 93),(R u93 (R u90 Z1287 90) 93)⟩,⟨(R u45 bk43.1.2.1.2.1.2 45),(R (zp true [21,37,41] [] 0 0 (by decide)) u22 22),(R u45 bk43.1.2.1.2.1.2 45),(R u45 bk43.1.2.1.2.1.2 45)⟩,⟨Z2843,(R (zp false [5,6,18] [] 0 0 (by decide)) u70 70),Z2843,Z2843⟩⟩,⟨⟨bk43.1.1.1.1.2.2,(m.conC 0 (by decide)),bk43.1.1.1.1.2.2,bk43.1.1.1.1.2.2⟩,⟨(R u93 Z1510 93),(R (zp true [7,38,47] [] 0 0 (by decide)) u8 8),(R u93 Z1510 93),(R u93 Z1510 93)⟩,⟨bk45.1.2.2.1.1,(zp true [35,38,55] [] 0 0 (by decide)),bk45.1.2.2.1.1,bk45.1.2.2.1.1⟩,⟨(R u90 Z2985 90),(R (R (zp false [6,29,63] [] 0 0 (by decide)) u64 64) u94 94),(R u90 Z2985 90),(R u90 Z2985 90)⟩⟩,⟨⟨(R (R (R Z905 u20 20) u22 22) u26 26),(R (zp true [11,21] [32] 0 1 (by decide)) u22 22),(R (R (R Z905 u20 20) u22 22) u26 26),(R (R (R Z905 u20 20) u22 22) u26 26)⟩,⟨Z1782,(zp true [11,37,59] [] 0 0 (by decide)),Z1782,Z1782⟩,⟨bk113.1.1.2.1.2.1,(zp false [18,20] [46] 0 1 (by decide)),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩,⟨(R Z3206 u94 94),(R (zp false [23,29,53] [] 0 0 (by decide)) u94 94),(R Z3206 u94 94),(R Z3206 u94 94)⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.2,(zb 18 1 (by decide)),(R (zp false [39,57,63] [] 0 0 (by decide)) u64 64),bk1.2.1.2.1.2.2⟩,⟨(R u87 Z1185 87),(zp true [31,41] [32] 0 1 (by decide)),(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨(R Z2018 u47 47),(R (zp true [19,31,35] [] 0 0 (by decide)) u20 20),(R Z2018 u47 47),(R Z2018 u47 47)⟩,⟨Z2737,(R (zp false [3,5,33] [] 0 0 (by decide)) u70 70),Z2737,Z2737⟩⟩,⟨⟨Z335,(zb 42 4 (by decide)),Z335,Z335⟩,⟨(R (R u90 Z1359 90) u94 94),(R (R (zp true [7,19,35] [] 0 0 (by decide)) u8 8) u20 20),(R (R u90 Z1359 90) u94 94),(R (R u90 Z1359 90) u94 94)⟩,⟨Z2206,(zp true [26,31,41] [] 0 0 (by decide)),Z2206,Z2206⟩,⟨Z2872,(R (zp false [5,23,33] [] 0 0 (by decide)) u70 70),Z2872,Z2872⟩⟩,⟨⟨Z568,(zp true [14] [16,32] 0 1 (by decide)),Z568,Z568⟩,⟨(R u93 Z1601 93),(zp true [11,14,26] [] 0 0 (by decide)),(R u93 Z1601 93),(R u93 Z1601 93)⟩,⟨(R u109 (R Z2328 u77 77) 109),(zp false [3,17] [46] 0 1 (by decide)),(R u109 (R Z2328 u77 77) 109),(R u109 (R Z2328 u77 77) 109)⟩,⟨bk107.2.2.2.1.2.2,(R (zp false [9,29,53] [] 0 0 (by decide)) u94 94),bk107.2.2.2.1.2.2,bk107.2.2.2.1.2.2⟩⟩,⟨⟨(R Z962 u23 23),(R (zp true [14,19] [32] 0 1 (by decide)) u20 20),(R Z962 u23 23),(R Z962 u23 23)⟩,⟨Z1847,(zp true [11,59,61] [] 0 0 (by decide)),Z1847,Z1847⟩,⟨bk49.1.2.2.2.2.1,(zp false [23,24] [40] 1 0 (by decide)),bk49.1.2.2.2.2.1,bk49.1.2.2.2.2.1⟩,⟨Z3305,(zp false [23,53,54] [] 0 0 (by decide)),Z3305,Z3305⟩⟩⟩,⟨⟨⟨Z150,(zb 24 0 (by decide)),Z150,Z150⟩,⟨Z1201,(zp true [37,55] [32] 0 1 (by decide)),Z1201,Z1201⟩,⟨Z2057,(R (zp true [19,38,47] [] 0 0 (by decide)) u20 20),Z2057,Z2057⟩,⟨Z2774,(zp false [3,17,33] [] 0 0 (by decide)),Z2774,Z2774⟩⟩,⟨⟨(R u80 Z396 80),(zb 48 5 (by decide)),(R u80 Z396 80),(R u80 Z396 80)⟩,⟨Z1390,(R (R (zp true [7,21,59] [] 0 0 (by decide)) u8 8) u22 22),Z1390,Z1390⟩,⟨bk107.2.1.1.1.2.2,(zp true [26,41,47] [] 0 0 (by decide)),bk107.2.1.1.1.2.2,bk107.2.1.1.1.2.2⟩,⟨Z2889,(R (zp false [5,33,39] [] 0 0 (by decide)) u70 70),Z2889,Z2889⟩⟩,⟨⟨(R (R u78 (R (R Z722 u70 70) u77 77) 78) u94 94),(R (zp true [7,26] [32] 0 0 (by decide)) u8 8),(R (R u78 (R (R Z722 u70 70) u77 77) 78) u94 94),(R (R u78 (R (R Z722 u70 70) u77 77) 78) u94 94)⟩,⟨(R u80 Z1661 80),(R (zp true [11,19,61] [] 0 0 (by decide)) u20 20),(R u80 Z1661 80),(R u80 Z1661 80)⟩,⟨(R u109 (R u78 Z2364 78) 109),(R (zp false [5,27] [40] 1 0 (by decide)) u70 70),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨Z3091,(zp false [17,33,39] [] 0 0 (by decide)),Z3091,Z3091⟩⟩,⟨⟨Z1025,(R (zp true [19,26] [16] 0 0 (by decide)) u20 20),Z1025,Z1025⟩,⟨Z1876,(zp true [14,26,37] [] 0 0 (by decide)),Z1876,Z1876⟩,⟨bk49.2.1.1.1.2.1,(R (zp false [23,63] [40] 1 0 (by decide)) u64 64),bk49.2.1.1.1.2.1,bk49.2.1.1.1.2.1⟩,⟨Z3322,(zp false [27,39,54] [] 0 0 (by decide)),Z3322,Z3322⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.1,(zb 5 5 (by decide)),(R (R (zp false [29,51,63] [] 0 0 (by decide)) u64 64) u94 94),bk65.1.1.1.2.1⟩,⟨(R (R Z1067 u22 22) u29 29),(R (zp true [21,37] [32] 0 1 (by decide)) u22 22),(R (R Z1067 u22 22) u29 29),(R (R Z1067 u22 22) u29 29)⟩,⟨Z1943,(zp true [14,37,61] [] 0 0 (by decide)),Z1943,Z1943⟩,⟨Z2663,(R (zp false [29,30] [40] 1 0 (by decide)) u94 94),Z2663,Z2663⟩⟩,⟨⟨Z190,(zb 31 4 (by decide)),Z190,Z190⟩,⟨Z1245,(R (zp true [7,11,14] [] 0 0 (by decide)) u8 8),Z1245,Z1245⟩,⟨Z2091,(R (zp true [21,31,37] [] 0 0 (by decide)) u22 22),Z2091,Z2091⟩,⟨(R u63 Z2804 63),(R (zp false [3,33,63] [] 0 0 (by decide)) u64 64),(R u63 Z2804 63),(R u63 Z2804 63)⟩⟩,⟨⟨(R u78 Z496 78),(zb 57 0 (by decide)),(R u78 Z496 78),(R u78 Z496 78)⟩,⟨Z1449,(R (zp true [7,35,41] [] 0 0 (by decide)) u8 8),Z1449,Z1449⟩,⟨bk107.2.1.2.2.1.1,(zp true [31,41,55] [] 0 0 (by decide)),bk107.2.1.2.2.1.1,bk107.2.1.2.2.1.1⟩,⟨(R Z2968 u26 26),(zp false [6,18,39] [] 0 0 (by decide)),(R Z2968 u26 26),(R Z2968 u26 26)⟩⟩,⟨⟨(R u80 (R u78 Z819 78) 80),(R (zp true [7,47] [32] 0 1 (by decide)) u8 8),(R u80 (R u78 Z819 78) 80),(R u80 (R u78 Z819 78) 80)⟩,⟨Z1756,(zp true [11,31,59] [] 0 0 (by decide)),Z1756,Z1756⟩,⟨bk49.1.1.2.1.2.2,(zp false [6,57] [46] 0 1 (by decide)),bk49.1.1.2.1.2.2,bk49.1.1.2.1.2.2⟩,⟨(R u109 (R u93 Z3141 93) 109),(R (zp false [20,29,53] [] 0 0 (by decide)) u94 94),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.1,(zb 14 0 (by decide)),(zp false [33,51,57] [] 0 0 (by decide)),bk1.1.2.2.1.1⟩,⟨(R (R Z1146 u70 70) u94 94),(zp true [26,38] [32] 0 1 (by decide)),(R (R Z1146 u70 70) u94 94),(R (R Z1146 u70 70) u94 94)⟩,⟨(R Z1991 u70 70),(R (R (zp true [19,21,55] [] 0 0 (by decide)) u20 20) u22 22),(R Z1991 u70 70),(R Z1991 u70 70)⟩,⟨bk49.2.2.1.1.2.2,(zp false [33,57] [40] 1 0 (by decide)),bk49.2.2.1.1.2.2,bk49.2.2.1.1.2.2⟩⟩,⟨⟨(R (R Z272 u14 14) u22 22),(zb 38 0 (by decide)),(R (R Z272 u14 14) u22 22),(R (R Z272 u14 14) u22 22)⟩,⟨(R u90 Z1337 90),(R (zp true [7,14,31] [] 0 0 (by decide)) u8 8),(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(R (zp true [21,37,61] [] 0 0 (by decide)) u22 22),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,⟨Z2850,(R (zp false [5,9,23] [] 0 0 (by decide)) u70 70),Z2850,Z2850⟩⟩,⟨⟨bk107.1.1.1.2.1.1,(m.conC 7 (by decide)),bk107.1.1.1.2.1.1,bk107.1.1.1.2.1.1⟩,⟨(R (R u93 (R Z1517 u77 77) 93) u94 94),(R (zp true [7,41,47] [] 0 0 (by decide)) u8 8),(R (R u93 (R Z1517 u77 77) 93) u94 94),(R (R u93 (R Z1517 u77 77) 93) u94 94)⟩,⟨bk45.1.2.1.2.1,(zp true [37,47,61] [] 0 0 (by decide)),bk45.1.2.1.2.1,bk45.1.2.1.2.1⟩,⟨Z2989,(zp false [6,39,51] [] 0 0 (by decide)),Z2989,Z2989⟩⟩,⟨⟨Z921,(zp true [11,38] [32] 0 1 (by decide)),Z921,Z921⟩,⟨bk43.1.1.2.2.2.2,(zp true [11,38,55] [] 0 0 (by decide)),bk43.1.1.2.2.2.2,bk43.1.1.2.2.2.2⟩,⟨bk113.1.2.1.1.2.2,(zp false [18,53] [40] 1 0 (by decide)),bk113.1.2.1.1.2.2,bk113.1.2.1.1.2.2⟩,⟨(R Z3210 u94 94),(zp false [23,33,51] [] 0 0 (by decide)),(R Z3210 u94 94),(R Z3210 u94 94)⟩⟩⟩,⟨⟨⟨bk1.2.1.1.2.2.1,(zb 18 5 (by decide)),(R (zp false [51,57,63] [] 0 0 (by decide)) u64 64),bk1.2.1.1.2.2.1⟩,⟨(R u87 Z1189 87),(zp true [31,59] [32] 0 1 (by decide)),(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z2032,(R (zp true [19,31,55] [] 0 0 (by decide)) u20 20),Z2032,Z2032⟩,⟨Z2751,(R (R (zp false [3,5,63] [] 0 0 (by decide)) u64 64) u70 70),Z2751,Z2751⟩⟩,⟨⟨(R u87 Z342 87),(m.conC 4 (by decide)),(R u87 Z342 87),(R u87 Z342 87)⟩,⟨Z1365,(R (R (zp true [7,19,47] [] 0 0 (by decide)) u8 8) u20 20),Z1365,Z1365⟩,⟨bk43.1.2.1.2.2.2,(zp true [26,31,61] [] 0 0 (by decide)),bk43.1.2.1.2.2.2,bk43.1.2.1.2.2.2⟩,⟨Z2876,(R (zp false [5,23,54] [] 0 0 (by decide)) u70 70),Z2876,Z2876⟩⟩,⟨⟨(R Z588 u16 16),(R (zp true [7,11] [32] 0 1 (by decide)) u8 8),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u93 (R u87 Z1612 87) 93),(zp true [11,14,41] [] 0 0 (by decide)),(R u93 (R u87 Z1612 87) 93),(R u93 (R u87 Z1612 87) 93)⟩,⟨bk45.2.2.1.1.2.2,(R (zp false [3,29] [40] 1 0 (by decide)) u94 94),bk45.2.2.1.1.2.2,bk45.2.2.1.1.2.2⟩,⟨(R Z3047 u127 127),(R (zp false [9,57,63] [] 0 0 (by decide)) u64 64),(R Z3047 u127 127),(R Z3047 u127 127)⟩⟩,⟨⟨Z970,(zp true [14,31] [32] 0 1 (by decide)),Z970,Z970⟩,⟨Z1853,(R (zp true [14,19,35] [] 0 0 (by decide)) u20 20),Z1853,Z1853⟩,⟨bk113.1.2.1.2.2.2,(R (zp false [23,29] [40] 1 0 (by decide)) u94 94),bk113.1.2.1.2.2.2,bk113.1.2.1.2.2.2⟩,⟨Z3310,(R (zp false [24,29,53] [] 0 0 (by decide)) u94 94),Z3310,Z3310⟩⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),(zb 24 4 (by decide)),(R (R Z164 u8 8) u20 20),(R (R Z164 u8 8) u20 20)⟩,⟨(R (R (R Z1226 u8 8) u20 20) u23 23),(zp true [38,47] [32] 0 1 (by decide)),(R (R (R Z1226 u8 8) u20 20) u23 23),(R (R (R Z1226 u8 8) u20 20) u23 23)⟩,⟨Z2066,(R (zp true [19,41,55] [] 0 0 (by decide)) u20 20),Z2066,Z2066⟩,⟨Z2778,(zp false [3,20,33] [] 0 0 (by decide)),Z2778,Z2778⟩⟩,⟨⟨(R Z402 u70 70),(zb 51 4 (by decide)),(R Z402 u70 70),(R Z402 u70 70)⟩,⟨Z1410,(R (zp true [7,26,37] [] 0 0 (by decide)) u8 8),Z1410,Z1410⟩,⟨bk107.1.2.1.2.2.1,(zp true [26,47,55] [] 0 0 (by decide)),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩,⟨Z2893,(R (zp false [5,39,54] [] 0 0 (by decide)) u70 70),Z2893,Z2893⟩⟩,⟨⟨(R (R Z747 u16 16) u47 47),(R (zp true [7,31] [32] 0 0 (by decide)) u8 8),(R (R Z747 u16 16) u47 47),(R (R Z747 u16 16) u47 47)⟩,⟨(R Z1673 u94 94),(R (zp true [11,21,41] [] 0 0 (by decide)) u22 22),(R Z1673 u94 94),(R Z1673 u94 94)⟩,⟨(R u109 bk107.2.2.1.1.2.1 109),(R (zp false [5,33] [46] 0 1 (by decide)) u70 70),(R u109 bk107.2.2.1.1.2.1 109),(R u109 bk107.2.2.1.1.2.1 109)⟩,⟨Z3097,(zp false [17,39,54] [] 0 0 (by decide)),Z3097,Z3097⟩⟩,⟨⟨Z1029,(R (zp true [19,31] [32] 0 1 (by decide)) u20 20),Z1029,Z1029⟩,⟨Z1882,(zp true [14,26,59] [] 0 0 (by decide)),Z1882,Z1882⟩,⟨bk113.2.1.2.1.2.1,(zp false [24,53] [40] 1 0 (by decide)),bk113.2.1.2.1.2.1,bk113.2.1.2.1.2.1⟩,⟨Z3326,(R (zp false [27,51,63] [] 0 0 (by decide)) u64 64),Z3326,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(zb 6 5 (by decide)),(R (R (zp false [29,54,63] [] 0 0 (by decide)) u64 64) u94 94),bk65.1.1.2.1.2.2⟩,⟨(R u87 Z1072 87),(R (zp true [21,47] [16] 1 0 (by decide)) u22 22),(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z1959,(zp true [14,41,55] [] 0 0 (by decide)),Z1959,Z1959⟩,⟨Z2669,(R (zp false [29,39] [46] 0 1 (by decide)) u94 94),Z2669,Z2669⟩⟩,⟨⟨Z194,(zb 33 1 (by decide)),Z194,Z194⟩,⟨(R (R Z1275 u26 26) u29 29),(R (zp true [7,11,31] [] 0 0 (by decide)) u8 8),(R (R Z1275 u26 26) u29 29),(R (R Z1275 u26 26) u29 29)⟩,⟨Z2096,(R (zp true [21,31,55] [] 0 0 (by decide)) u22 22),Z2096,Z2096⟩,⟨Z2819,(zp false [3,39,57] [] 0 0 (by decide)),Z2819,Z2819⟩⟩,⟨⟨(R u90 Z501 90),(zb 57 5 (by decide)),(R u90 Z501 90),(R u90 Z501 90)⟩,⟨(R u90 Z1454 90),(R (zp true [7,35,61] [] 0 0 (by decide)) u8 8),(R u90 Z1454 90),(R u90 Z1454 90)⟩,⟨bk107.2.1.1.2.2.2,(zp true [31,47,59] [] 0 0 (by decide)),bk107.2.1.1.2.2.2,bk107.2.1.1.2.2.2⟩,⟨Z2973,(zp false [6,23,39] [] 0 0 (by decide)),Z2973,Z2973⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.2 49),(R (zp true [7,59] [16] 0 0 (by decide)) u8 8),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨Z1771,(zp true [11,35,47] [] 0 0 (by decide)),Z1771,Z1771⟩,⟨(R u49 Z2505 49),(zp false [17,20] [46] 0 1 (by decide)),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3176,(R (zp false [20,51,63] [] 0 0 (by decide)) u64 64),Z3176,Z3176⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,(zb 14 5 (by decide)),(R (zp false [33,57,63] [] 0 0 (by decide)) u64 64),bk65.1.2.1.2.2.1⟩,⟨(R u87 Z1177 87),(zp true [26,59] [32] 0 0 (by decide)),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨(R Z1995 u70 70),(R (zp true [19,26,35] [] 0 0 (by decide)) u20 20),(R Z1995 u70 70),(R Z1995 u70 70)⟩,⟨bk113.2.2.1.1.2.2,(R (zp false [53,63] [40] 1 0 (by decide)) u64 64),bk113.2.2.1.1.2.2,bk113.2.2.1.1.2.2⟩⟩,⟨⟨Z318,(zb 41 1 (by decide)),Z318,Z318⟩,⟨(R u90 Z1347 90),(R (zp true [7,14,41] [] 0 0 (by decide)) u8 8),(R u90 Z1347 90),(R u90 Z1347 90)⟩,⟨Z2177,(R (zp true [21,41,61] [] 0 0 (by decide)) u22 22),Z2177,Z2177⟩,⟨Z2859,(R (zp false [5,17,33] [] 0 0 (by decide)) u70 70),Z2859,Z2859⟩⟩,⟨⟨bk107.1.1.2.1.1,(m.conC 6 (by decide)),bk107.1.1.2.1.1,bk107.1.1.2.1.1⟩,⟨(R (R (R Z1545 u14 14) u22 22) u26 26),(R (zp true [7,47,55] [] 0 0 (by decide)) u8 8),(R (R (R Z1545 u14 14) u22 22) u26 26),(R (R (R Z1545 u14 14) u22 22) u26 26)⟩,⟨bk109.1.2.2.2.2.1,(zp true [41,47,59] [] 0 0 (by decide)),bk109.1.2.2.2.2.1,bk109.1.2.2.2.2.1⟩,⟨Z2993,(R (zp false [6,51,63] [] 0 0 (by decide)) u64 64),Z2993,Z2993⟩⟩,⟨⟨(R u90 Z926 90),(zp true [11,47] [16] 1 0 (by decide)),(R u90 Z926 90),(R u90 Z926 90)⟩,⟨bk107.1.1.2.2.1.1,(zp true [11,41,55] [] 0 0 (by decide)),bk107.1.1.2.2.1.1,bk107.1.1.2.2.1.1⟩,⟨bk49.1.2.1.2.2.2,(zp false [20,33] [40] 1 0 (by decide)),bk49.1.2.1.2.2.2,bk49.1.2.1.2.2.2⟩,⟨(R (R u63 (R Z3234 u47 47) 63) u64 64),(zp false [23,39,51] [] 0 0 (by decide)),(R (R u63 (R Z3234 u47 47) 63) u64 64),(R (R u63 (R Z3234 u47 47) 63) u64 64)⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(zb 20 3 (by decide)),bk65.2.1.2.1.1,bk65.2.1.2.1.1⟩,⟨(R u87 Z1193 87),(zp true [35,38] [32] 0 1 (by decide)),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z2047,(R (zp true [19,35,41] [] 0 0 (by decide)) u20 20),Z2047,Z2047⟩,⟨(R Z2760 u22 22),(zp false [3,6,33] [] 0 0 (by decide)),(R Z2760 u22 22),(R Z2760 u22 22)⟩⟩,⟨⟨(R u87 Z346 87),(zb 47 3 (by decide)),(R u87 Z346 87),(R u87 Z346 87)⟩,⟨Z1369,(R (R (zp true [7,21,26] [] 0 0 (by decide)) u8 8) u22 22),Z1369,Z1369⟩,⟨bk107.1.2.2.2.2.1,(zp true [26,35,59] [] 0 0 (by decide)),bk107.1.2.2.2.2.1,bk107.1.2.2.2.2.1⟩,⟨Z2880,(R (zp false [5,27,53] [] 0 0 (by decide)) u70 70),Z2880,Z2880⟩⟩,⟨⟨(R u80 Z596 80),(R (R (zp true [7,19] [32] 0 0 (by decide)) u8 8) u20 20),(R u80 Z596 80),(R u80 Z596 80)⟩,⟨Z1627,(zp true [11,14,61] [] 0 0 (by decide)),Z1627,Z1627⟩,⟨bk109.2.2.1.1.1,(zp false [3,39] [46] 0 1 (by decide)),bk109.2.2.1.1.1,bk109.2.2.1.1.1⟩,⟨(R Z3073 u64 64),(zp false [17,23,39] [] 0 0 (by decide)),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u87 Z981 87),(zp true [14,41] [32] 0 1 (by decide)),(R u87 Z981 87),(R u87 Z981 87)⟩,⟨Z1859,(R (zp true [14,21,26] [] 0 0 (by decide)) u22 22),Z1859,Z1859⟩,⟨bk113.1.2.2.1.2.2,(zp false [23,33] [46] 0 1 (by decide)),bk113.1.2.2.1.2.2,bk113.1.2.2.1.2.2⟩,⟨(R Z3314 u127 127),(R (R (zp false [27,29,63] [] 0 0 (by decide)) u64 64) u94 94),(R Z3314 u127 127),(R Z3314 u127 127)⟩⟩⟩,⟨⟨⟨Z173,(zb 26 5 (by decide)),Z173,Z173⟩,⟨(R u87 Z1231 87),(zp true [41,47] [32] 0 1 (by decide)),(R u87 Z1231 87),(R u87 Z1231 87)⟩,⟨Z2079,(R (zp true [19,47,61] [] 0 0 (by decide)) u20 20),Z2079,Z2079⟩,⟨Z2782,(zp false [3,23,51] [] 0 0 (by decide)),Z2782,Z2782⟩⟩,⟨⟨bk65.2.2.2.2.1.2,(zb 53 3 (by decide)),bk65.2.2.2.2.1.2,bk65.2.2.2.2.1.2⟩,⟨Z1419,(R (zp true [7,26,55] [] 0 0 (by decide)) u8 8),Z1419,Z1419⟩,⟨bk43.2.1.2.1.2.2,(zp true [26,55,61] [] 0 0 (by decide)),bk43.2.1.2.1.2.2,bk43.2.1.2.1.2.2⟩,⟨Z2916,(R (R (zp false [5,53,63] [] 0 0 (by decide)) u64 64) u70 70),Z2916,Z2916⟩⟩,⟨⟨(R Z776 u77 77),(R (zp true [7,35] [32] 0 0 (by decide)) u8 8),(R Z776 u77 77),(R Z776 u77 77)⟩,⟨(R u49 bk1.2.1.2.2.2.1 49),(zp true [11,26,31] [] 0 0 (by decide)),(R u49 bk1.2.1.2.2.2.1 49),(R u49 bk1.2.1.2.2.2.1 49)⟩,⟨(R (R (R Z2458 u16 16) u47 47) u64 64),(R (zp false [5,57] [46] 0 1 (by decide)) u70 70),(R (R (R Z2458 u16 16) u47 47) u64 64),(R (R (R Z2458 u16 16) u47 47) u64 64)⟩,⟨Z3101,(R (zp false [17,53,63] [] 0 0 (by decide)) u64 64),Z3101,Z3101⟩⟩,⟨⟨Z1033,(R (zp true [19,47] [16] 0 0 (by decide)) u20 20),Z1033,Z1033⟩,⟨Z1886,(zp true [14,31,41] [] 0 0 (by decide)),Z1886,Z1886⟩,⟨bk113.2.1.1.1.2.1,(R (zp false [27,29] [46] 0 1 (by decide)) u94 94),bk113.2.1.1.1.2.1,bk113.2.1.1.1.2.1⟩,⟨Z3339,(R (zp false [29,30,53] [] 0 0 (by decide)) u94 94),Z3339,Z3339⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) part1 check1)
