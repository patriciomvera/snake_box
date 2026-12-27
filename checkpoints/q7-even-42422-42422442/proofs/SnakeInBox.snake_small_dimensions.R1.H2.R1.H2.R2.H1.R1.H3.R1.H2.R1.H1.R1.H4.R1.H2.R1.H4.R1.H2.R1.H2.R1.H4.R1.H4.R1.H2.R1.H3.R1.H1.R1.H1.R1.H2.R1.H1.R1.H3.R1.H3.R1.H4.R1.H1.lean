import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1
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
private def s38544 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3195139) (lf 8560172052492199690288) (lf 57349)) (node (lf 12550627475) (lf 116561320181844) (lf 12550627475) (lf 12550627475)) (node (lf 140200551833759) (lf 113261241024540) (lf 140200551833759) (lf 140200551833759)) (node (lf 1728715) (lf 9371810782835944980538) (lf 1728715) (lf 1728715))) (node (node (lf 9740205143286557491204) (lf 3162419) (lf 8781713156148537688168) (lf 9740205143286557491204)) (node (lf 15637733541) (lf 918841539252813888) (lf 15637733541) (lf 15637733541)) (node (lf 99135754527527676485877768) (lf 100066161770526) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 16443580645) (lf 14161182740) (lf 16443580645) (lf 16443580645))) (node (node (lf 113810124955787) (lf 3440993) (lf 113810124955787) (lf 113810124955787)) (node (lf 102816619602099) (lf 9664462864) (lf 102816619602099) (lf 102816619602099)) (node (lf 100949364644900102929465414) (lf 918834391085056054) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1135037413930598572) (lf 8560081958509419560968) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 117108257235091) (lf 1134996725959720976) (lf 117108257235091) (lf 117108257235091)) (node (lf 9076653869361651925142) (lf 102264782405656) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 134704470204565) (lf 116562057658446) (lf 134704470204565) (lf 134704470204565)) (node (lf 17114783987) (lf 97866467393556) (lf 17114783987) (lf 17114783987)))) (node (node (node (lf 1597575) (lf 3244301) (lf 134152364916786) (lf 1597575)) (node (lf 10671546511) (lf 13087752250) (lf 10671546511) (lf 10671546511)) (node (lf 1581233) (lf 837768490630152220) (lf 1581233) (lf 1581233)) (node (lf 6241755165) (lf 9298059838636526469184) (lf 6241755165) (lf 6241755165))) (node (node (lf 13490135177) (lf 3522875) (lf 13490135177) (lf 13490135177)) (node (lf 1044936280432230564) (lf 113262784675918) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 7969930299079227113608) (lf 9297969747952281223198) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 15638257863) (lf 1044957720505810986) (lf 15638257863) (lf 15638257863))) (node (node (lf 44531361882121) (lf 3441009) (lf 44531361882121) (lf 44531361882121)) (node (lf 64325255864371) (lf 7084387473004291375120) (lf 64325255864371) (lf 64325255864371)) (node (lf 8781650092566125297806) (lf 1144030865128407124) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 7449944145) (lf 7674485122781442850828) (lf 7449944145) (lf 7449944145))) (node (node (lf 3691192343) (lf 107212585041944) (lf 3691192343) (lf 3691192343)) (node (lf 106115288719541) (lf 810731502253277208) (lf 106115288719541) (lf 106115288719541)) (node (lf 1777875) (lf 819754094670823476) (lf 1777875) (lf 1777875)) (node (lf 8389615723) (lf 8781442902787499622436) (lf 8389615723) (lf 8389615723)))) (node (node (node (lf 4630814725) (lf 3490073) (lf 8781587028970692018232) (lf 4630814725)) (node (lf 417827) (lf 17046986878) (lf 417827) (lf 417827)) (node (lf 125908377247941) (lf 900822184887795740) (lf 125908377247941) (lf 125908377247941)) (node (lf 1585320401457348688) (lf 1135019264605683788) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 7453250302387237781643) (lf 3227975) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1053944578863022218) (lf 94567663894544) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 8634004080183119200394) (lf 7822284265248361283614) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 8255283307) (lf 15571083368) (lf 8255283307) (lf 8255283307))) (node (node (lf 9731940489) (lf 3219847) (lf 9731940489) (lf 9731940489)) (node (lf 101716973625493) (lf 10200776728) (lf 101716973625493) (lf 101716973625493)) (node (lf 6510223437) (lf 109963377180726) (lf 6510223437) (lf 6510223437)) (node (lf 16577880243) (lf 107761535320076) (lf 16577880243) (lf 16577880243))) (node (node (lf 31337759285257) (lf 116559171977244) (lf 31337759285257) (lf 31337759285257)) (node (lf 105015911276715) (lf 864774697781821464) (lf 105015911276715) (lf 105015911276715)) (node (lf 6510288981) (lf 918833286473154612) (lf 6510288981) (lf 6510288981)) (node (lf 16846250171) (lf 129753513033766) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 9597689991) (lf 3227941) (lf 130857453863016) (lf 9597689991)) (node (lf 99517413499013) (lf 918841538581725238) (lf 99517413499013) (lf 99517413499013)) (node (lf 15503794375) (lf 1144027563506122780) (lf 15503794375) (lf 15503794375)) (node (lf 1892515) (lf 950363984375562252) (lf 1892515) (lf 1892515))) (node (node (lf 918813498284261508) (lf 3457359) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 1062946280693858444) (lf 11543904272) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 114912724033677) (lf 13423181896) (lf 114912724033677) (lf 114912724033677)) (node (lf 1941613) (lf 6051162634893771505672) (lf 1941613) (lf 1941613))) (node (node (lf 12013756563) (lf 107214597963811) (lf 12013756563) (lf 12013756563)) (node (lf 93696104730989123407757334) (lf 7084261376612771282968) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 680003) (lf 112163071557696) (lf 680003) (lf 680003)) (node (lf 139104664576181) (lf 7674674275065304383502) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 12416393353) (lf 954870333990141982) (lf 12416393353) (lf 12416393353)) (node (lf 34638576148511) (lf 810734797835190300) (lf 34638576148511) (lf 34638576148511)) (node (lf 1007709) (lf 864791190456238134) (lf 1007709) (lf 1007709)) (node (lf 14093884496544902398014) (lf 8560118009296671146032) (lf 14093884496544902398014) (lf 14093884496544902398014))))) (node (node (node (node (lf 155655) (lf 3318163) (lf 8707800048277673082928) (lf 155655)) (node (lf 10478164980977407000588) (lf 139649520484387) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1144019871287656606) (lf 12080021532) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 1663131) (lf 918836585008037946) (lf 1663131) (lf 1663131))) (node (node (lf 110510650499207) (lf 3391797) (lf 110510650499207) (lf 110510650499207)) (node (lf 15637880999) (lf 954873085252239432) (lf 15637880999) (lf 15637880999)) (node (lf 110514274869385) (lf 112160789856286) (lf 110514274869385) (lf 110514274869385)) (node (lf 15906676933) (lf 14161313828) (lf 15906676933) (lf 15906676933))) (node (node (lf 927820697673220230) (lf 3539297) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 133603213615283) (lf 6862999522521609830416) (lf 133603213615283) (lf 133603213615283)) (node (lf 100949364644899552838074382) (lf 900822191598796858) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 8523735143) (lf 114358336749576) (lf 8523735143) (lf 8523735143))) (node (node (lf 117110136316053) (lf 94568200822808) (lf 117110136316053) (lf 117110136316053)) (node (lf 1515577) (lf 113259898847256) (lf 1515577) (lf 1515577)) (node (lf 9002984002601856041108) (lf 14227865684) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16577781943) (lf 114359142055956) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 1335443) (lf 3293455) (lf 104465953177656) (lf 1335443)) (node (lf 10671562897) (lf 13691805772) (lf 10671562897) (lf 10671562897)) (node (lf 1614019) (lf 98962489376796) (lf 1614019) (lf 1614019)) (node (lf 16980353229) (lf 9371864829330008408128) (lf 16980353229) (lf 16980353229))) (node (node (lf 2885787659) (lf 3375425) (lf 2885787659) (lf 2885787659)) (node (lf 1044936280432214152) (lf 138551552344160) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 8560262142083443753096) (lf 7600878300367170224158) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16040911015) (lf 1004407182319927344) (lf 16040911015) (lf 16040911015))) (node (node (lf 10035389090457605750796) (lf 3359091) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 31339638464533) (lf 9371783738148436525072) (lf 31339638464533) (lf 31339638464533)) (node (lf 44535523156041) (lf 100067638165556) (lf 44535523156041) (lf 44535523156041)) (node (lf 7315726385) (lf 7231862344203410636812) (lf 7315726385) (lf 7315726385))) (node (node (lf 10268893331) (lf 107212987154460) (lf 10268893331) (lf 10268893331)) (node (lf 106115288719513) (lf 7084369463003828371480) (lf 106115288719513) (lf 106115288719513)) (node (lf 1777815) (lf 7379535397975390371892) (lf 1777815) (lf 1777815)) (node (lf 8523833403) (lf 104464611000356) (lf 8523833403) (lf 8523833403)))) (node (node (node (lf 10000375941) (lf 3440925) (lf 8781713129760258621496) (lf 10000375941)) (node (lf 1466531) (lf 878301994975412276) (lf 1466531) (lf 1466531)) (node (lf 8412670172896167502018) (lf 102261024309276) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 942181) (lf 1144052852273938528) (lf 942181) (lf 942181))) (node (node (lf 15944059559941) (lf 3424585) (lf 15944059559941) (lf 15944059559941)) (node (lf 95119232770189) (lf 837748699420655632) (lf 95119232770189) (lf 95119232770189)) (node (lf 59928551661581) (lf 9371846796239801221150) (lf 59928551661581) (lf 59928551661581)) (node (lf 7449960491) (lf 16376291444) (lf 7449960491) (lf 7449960491))) (node (node (lf 11879456905) (lf 3416479) (lf 11879456905) (lf 11879456905)) (node (lf 828761849185206420) (lf 864774695634042904) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 53331750363153) (lf 12214599734) (lf 53331750363153) (lf 53331750363153)) (node (lf 8389566579) (lf 8560226075896518934540) (lf 8389566579) (lf 8389566579))) (node (node (lf 84628054252196339615170568) (lf 13087014940) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 1126004372998078634) (lf 7600977376260437671960) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 6510288969) (lf 9298113875234985246772) (lf 6510288969) (lf 6510288969)) (node (lf 1711436586065756268) (lf 7674674290458467172394) (lf 1711436586065756268) (lf 1711436586065756268)))) (node (node (node (lf 11208351879) (lf 3162407) (lf 8707746012778725933118) (lf 11208351879)) (node (lf 1324087979878400006) (lf 1135007169977540662) (lf 1324087979878400006) (lf 1324087979878400006)) (node (lf 8486430125394151096454) (lf 138546787385372) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1990851) (lf 1099000914021089292) (lf 1990851) (lf 1990851))) (node (node (lf 17043571204107) (lf 3424597) (lf 17043571204107) (lf 17043571204107)) (node (lf 12953460909) (lf 927836090902626320) (lf 12953460909) (lf 12953460909)) (node (lf 130306960629957) (lf 1409120) (lf 130306960629957) (lf 130306960629957)) (node (lf 8389501029) (lf 6051171642093026263048) (lf 8389501029) (lf 8389501029))) (node (node (lf 29138736029715) (lf 94567663951888) (lf 29138736029715) (lf 29138736029715)) (node (lf 101717107957911) (lf 9371657641756916432920) (lf 101717107957911) (lf 101717107957911)) (node (lf 1728707) (lf 138551351017536) (lf 1728707) (lf 1728707)) (node (lf 139104664330421) (lf 129751902421006) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 7969822186296669536392) (lf 1409059) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 11732696719620923932726) (lf 900806791724777500) (lf 11732696719620923932726) (lf 11732696719620923932726)) (node (lf 1007691) (lf 918834385984782390) (lf 1007691) (lf 1007691)) (node (lf 17114816751) (lf 104465416306736) (lf 17114816751) (lf 17114816751))))) (node (node (node (node (lf 1106053) (lf 3514795) (lf 8781713125362212110384) (lf 1106053)) (node (lf 1302559) (lf 13087703092) (lf 1302559) (lf 1302559)) (node (lf 175926223028280) (lf 13422362652) (lf 175926223028280) (lf 175926223028280)) (node (lf 6510321749) (lf 954865382027067450) (lf 6510321749) (lf 6510321749))) (node (node (lf 9731907717) (lf 3424567) (lf 9731907717) (lf 9731907717)) (node (lf 15637815461) (lf 1135017070347386952) (lf 15637815461) (lf 15637815461)) (node (lf 128107132035269) (lf 138549069316126) (lf 128107132035269) (lf 128107132035269)) (node (lf 15369543845) (lf 1004396186532397094) (lf 15369543845) (lf 15369543845))) (node (node (lf 1187857) (lf 3260771) (lf 1187857) (lf 1187857)) (node (lf 133603213598867) (lf 7600869285471334072336) (lf 133603213598867) (lf 133603213598867)) (node (lf 114912858267791) (lf 102266124894266) (lf 114912858267791) (lf 114912858267791)) (node (lf 1144045712696983758) (lf 8707718961494147710984) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 954862087250813074) (lf 10939990040) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 35737953558553) (lf 139648178307096) (lf 35737953558553) (lf 35737953558553)) (node (lf 974937) (lf 17046683744) (lf 974937) (lf 974937)) (node (lf 1693418338862825560) (lf 8707908119275567382548) (lf 1693418338862825560) (lf 1693418338862825560)))) (node (node (node (lf 872488965) (lf 3178773) (lf 130854232637496) (lf 872488965)) (node (lf 105563720712336) (lf 14227767363) (lf 105563720712336) (lf 105563720712336)) (node (lf 46734412161093) (lf 864791188308672540) (lf 46734412161093) (lf 46734412161093)) (node (lf 1040479) (lf 9371900858127027437632) (lf 1040479) (lf 1040479))) (node (node (lf 10403029131) (lf 3506497) (lf 10403029131) (lf 10403029131)) (node (lf 1342130965958639626) (lf 774702708455309328) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 5167996939) (lf 9371765731446508404766) (lf 5167996939) (lf 5167996939)) (node (lf 1908841) (lf 14161477688) (lf 1908841) (lf 1908841))) (node (node (lf 9731956877) (lf 3375481) (lf 9731956877) (lf 9731956877)) (node (lf 11363446580124630417428) (lf 864770299735310352) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 53331750412361) (lf 112162266251316) (lf 53331750412361) (lf 53331750412361)) (node (lf 1657385143260282928) (lf 91268860657676) (lf 1657385143260282928) (lf 1657385143260282928))) (node (node (lf 10671546515) (lf 98966985670684) (lf 10671546515) (lf 10671546515)) (node (lf 12416622745) (lf 9371765728147973521432) (lf 12416622745) (lf 12416622745)) (node (lf 1827015) (lf 9297996781644673400884) (lf 1827015) (lf 1827015)) (node (lf 17114833147) (lf 134151425392676) (lf 17114833147) (lf 17114833147)))) (node (node (node (lf 13221666949) (lf 3359007) (lf 134153170223166) (lf 13221666949)) (node (lf 1315106069256880132) (lf 918841538447507508) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 8412670172895966150788) (lf 105559559241756) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1892581) (lf 1004396184519131144) (lf 1892581) (lf 1892581))) (node (node (lf 9887797105876965343236) (lf 3293515) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 130304007577765) (lf 79171279880208) (lf 130304007577765) (lf 130304007577765)) (node (lf 100344827939109294114947084) (lf 954849988864278558) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 15906726091) (lf 1044951125986181200) (lf 15906726091) (lf 15906726091))) (node (node (lf 1204243) (lf 3539325) (lf 1204243) (lf 1204243)) (node (lf 1098977826827436180) (lf 83569326391320) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 114912858316945) (lf 109963645616186) (lf 114912858316945) (lf 114912858316945)) (node (lf 8389566549) (lf 7231862345302922264590) (lf 8389566549) (lf 8389566549))) (node (node (lf 84122774184073) (lf 94568603475998) (lf 84122774184073) (lf 84122774184073)) (node (lf 9224227823600260169882) (lf 954846690329395224) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 5973286937) (lf 7379535399074901999670) (lf 5973286937) (lf 5973286937)) (node (lf 16980599029) (lf 6789203556619568693296) (lf 16980599029) (lf 16980599029)))) (node (node (node (lf 7305658333200028598407) (lf 3162411) (lf 8781695118660283990078) (lf 7305658333200028598407)) (node (lf 12282290311) (lf 1144021519950659638) (lf 12282290311) (lf 12282290311)) (node (lf 57729259986953) (lf 837764099294576670) (lf 57729259986953) (lf 57729259986953)) (node (lf 7047258181) (lf 14966439950) (lf 7047258181) (lf 7047258181))) (node (node (lf 43432789794823) (lf 3359063) (lf 43432789794823) (lf 43432789794823)) (node (lf 105564995944592) (lf 98965710602256) (lf 105564995944592) (lf 105564995944592)) (node (lf 8707800064226900869260) (lf 837768498280611892) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 139104127639757) (lf 8781289765007005958152) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 46731190542357) (lf 819744752043212816) (lf 46731190542357) (lf 46731190542357)) (node (lf 105015642841239) (lf 900814493675225112) (lf 105015642841239) (lf 105015642841239)) (node (lf 64327135043605) (lf 13422559304) (lf 64327135043605) (lf 64327135043605)) (node (lf 1135041812513849524) (lf 8707800029585975410702) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 1946378251) (lf 98967589650467) (lf 1946378251) (lf 1946378251)) (node (lf 106115691405471) (lf 86867861291036) (lf 106115691405471) (lf 106115691405471)) (node (lf 1827037) (lf 1135007169977778230) (lf 1827037) (lf 1827037)) (node (lf 17114718399) (lf 129754184122416) (lf 17114718399) (lf 17114718399))))) (node (node (node (node (lf 1597573) (lf 3227913) (lf 107764085456946) (lf 1597573)) (node (lf 10551960982613777367054) (lf 13087719478) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 12953575601) (lf 786460) (lf 12953575601) (lf 12953575601)) (node (lf 6241820749) (lf 1144016568389992506) (lf 6241820749) (lf 6241820749))) (node (node (lf 13490004101) (lf 3277113) (lf 13490004101) (lf 13490004101)) (node (lf 12416589961) (lf 112156629106755) (lf 12416589961) (lf 12416589961)) (node (lf 128106595131529) (lf 7379508364282998194206) (lf 128106595131529) (lf 128106595131529)) (node (lf 7047274535) (lf 14966669354) (lf 7047274535) (lf 7047274535))) (node (node (lf 26939175854089) (lf 3309933) (lf 26939175854089) (lf 26939175854089)) (node (lf 8929061901273685835922) (lf 7084369458605781860368) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 131405532717199) (lf 109962706288712) (lf 131405532717199) (lf 131405532717199)) (node (lf 139654017630414) (lf 6124958620587021942796) (lf 139654017630414) (lf 139654017630414))) (node (node (lf 1237015) (lf 878307490654584856) (lf 1237015) (lf 1237015)) (node (lf 4362543157) (lf 7379508360984463310872) (lf 4362543157) (lf 4362543157)) (node (lf 974919) (lf 7379517383576880857140) (lf 974919) (lf 974919)) (node (lf 1693417238545760312) (lf 96768029491236) (lf 1693417238545760312) (lf 1693417238545760312)))) (node (node (node (lf 1409392645) (lf 3375385) (lf 8781505964177399201848) (lf 1409392645)) (node (lf 12886147216) (lf 786499) (lf 12886147216) (lf 12886147216)) (node (lf 117111747322053) (lf 954863182198259740) (lf 117111747322053) (lf 117111747322053)) (node (lf 1826975) (lf 954873078608461896) (lf 1826975) (lf 1826975))) (node (node (lf 11476787339) (lf 3195205) (lf 11476787339) (lf 11476787339)) (node (lf 129205167022219) (lf 6862873421732043227152) (lf 129205167022219) (lf 129205167022219)) (node (lf 13758980235) (lf 9297996769550045495326) (lf 13758980235) (lf 13758980235)) (node (lf 15638257865) (lf 14966833214) (lf 15638257865) (lf 15638257865))) (node (node (lf 114908697059465) (lf 3473785) (lf 114908697059465) (lf 114908697059465)) (node (lf 134702591025331) (lf 927820694518611984) (lf 134702591025331) (lf 134702591025331)) (node (lf 53331750412305) (lf 138550545711156) (lf 53331750412305) (lf 53331750412305)) (node (lf 111830139851395719213236274) (lf 7674638245168773726220) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 12282159239) (lf 107215269134364) (lf 12282159239) (lf 12282159239)) (node (lf 11585104751532957909018) (lf 837753100017549336) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1630359) (lf 7600959377255090946100) (lf 1630359) (lf 1630359)) (node (lf 17114816755) (lf 8781587017975575740452) (lf 17114816755) (lf 17114816755)))) (node (node (node (lf 1006706695) (lf 3490079) (lf 127557308317776) (lf 1006706695)) (node (lf 11611185285) (lf 1144021519816441908) (lf 11611185285) (lf 11611185285)) (node (lf 4899528711) (lf 954875276826345500) (lf 4899528711) (lf 4899528711)) (node (lf 1876131) (lf 1062972116733624328) (lf 1876131) (lf 1876131))) (node (node (lf 95117487743109) (lf 3457357) (lf 95117487743109) (lf 95117487743109)) (node (lf 1062946280693907620) (lf 6715326490739862650896) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 114912724082829) (lf 12081004596) (lf 114912724082829) (lf 114912724082829)) (node (lf 16040943787) (lf 1071984262045827155) (lf 16040943787) (lf 16040943787))) (node (node (lf 10403094675) (lf 3441023) (lf 10403094675) (lf 10403094675)) (node (lf 34638441930791) (lf 86871619387416) (lf 34638441930791) (lf 34638441930791)) (node (lf 114912791199888) (lf 12483035194) (lf 114912791199888) (lf 114912791199888)) (node (lf 7852433461) (lf 6789194530728616263694) (lf 7852433461) (lf 7852433461))) (node (node (lf 12416393365) (lf 878301993499017246) (lf 12416393365) (lf 12416393365)) (node (lf 69823350956091) (lf 1143997876692320280) (lf 69823350956091) (lf 69823350956091)) (node (lf 14564270233) (lf 9371783759039157452854) (lf 14564270233) (lf 14564270233)) (node (lf 16980484317) (lf 8781451916583824146480) (lf 16980484317) (lf 16980484317)))) (node (node (node (lf 40133852209157) (lf 3178801) (lf 8707908152260916215888) (lf 40133852209157)) (node (lf 1035927981061849222) (lf 1135009369000722467) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 57729796874249) (lf 94568603975710) (lf 57729796874249) (lf 57729796874249)) (node (lf 7852564549) (lf 1044957718626762766) (lf 7852564549) (lf 7852564549))) (node (node (lf 113809185431691) (lf 3490139) (lf 113809185431691) (lf 113809185431691)) (node (lf 92484965266054652776169490) (lf 109960827043856) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 1695823) (lf 1135006073687605300) (lf 1695823) (lf 1695823)) (node (lf 139104127590573) (lf 8781388844198808289288) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 46732801187861) (lf 864780748316999696) (lf 46732801187861) (lf 46732801187861)) (node (lf 105015642742935) (lf 1135001674298916888) (lf 105015642742935) (lf 105015642742935)) (node (lf 134705007239381) (lf 116561923440716) (lf 134705007239381) (lf 134705007239381)) (node (lf 1040503) (lf 96766955749396) (lf 1040503) (lf 1040503))) (node (node (lf 3959676955) (lf 109962706092067) (lf 3959676955) (lf 3959676955)) (node (lf 140200686117023) (lf 98967589650460) (lf 140200686117023) (lf 140200686117023)) (node (lf 1810587) (lf 7600923351756606799930) (lf 1810587) (lf 1810587)) (node (lf 17047716032) (lf 8560145030894435418160) (lf 17047716032) (lf 17047716032)))))) (node (node (node (node (node (lf 90117) (lf 3227907) (lf 8707746005082144538672) (lf 90117)) (node (lf 12550627467) (lf 13087637600) (lf 12550627467) (lf 12550627467)) (node (lf 864796144299327646) (lf 116559775957020) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 2056403) (lf 900822186498523194) (lf 2056403) (lf 2056403))) (node (node (lf 9740205143287027277830) (lf 3195187) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 12416589991) (lf 954870336271843392) (lf 12416589991) (lf 12416589991)) (node (lf 99135754527527676485861384) (lf 102265185058846) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 15638241477) (lf 1044957719029415956) (lf 15638241477) (lf 15638241477))) (node (node (lf 113810124955783) (lf 3473761) (lf 113810124955783) (lf 113810124955783)) (node (lf 100617462112403) (lf 138548129792016) (lf 100617462112403) (lf 100617462112403)) (node (lf 100948774286038799349235726) (lf 100067101638710) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1067481769849749676) (lf 8781442887394336833544) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 117110136283283) (lf 1135014318145765392) (lf 117110136283283) (lf 117110136283283)) (node (lf 9076626847213796245654) (lf 105563317338136) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 9003002018649834406084) (lf 13825212494) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16577880247) (lf 101165002326036) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 1204363) (lf 3293453) (lf 8707908135768241799218) (lf 1204363)) (node (lf 12819095695) (lf 12886237248) (lf 12819095695) (lf 12819095695)) (node (lf 1597507) (lf 864790088797028380) (lf 1597507) (lf 1597507)) (node (lf 8389369885) (lf 9371846814931498893376) (lf 8389369885) (lf 8389369885))) (node (node (lf 7379382255801213173892) (lf 3162431) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1044931881714614408) (lf 116561319559252) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 8560226109437932765320) (lf 9371756724247253647390) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15638257831) (lf 1099000916034355242) (lf 15638257831) (lf 15638257831))) (node (node (lf 44533509398541) (lf 3457393) (lf 44533509398541) (lf 44533509398541)) (node (lf 29140480991253) (lf 7379535378184181071888) (lf 29140480991253) (lf 29140480991253)) (node (lf 8781650092566125265038) (lf 138550008840288) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 7449944113) (lf 8781289767206029213708) (lf 7449944113) (lf 7449944113))) (node (node (lf 2080563219) (lf 1135014318682636312) (lf 2080563219) (lf 2080563219)) (node (lf 12416639157) (lf 9297969744653746339864) (lf 12416639157) (lf 12416639157)) (node (lf 1827033) (lf 9297978767246163886132) (lf 1827033) (lf 1827033)) (node (lf 8389615675) (lf 97867541135396) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 9463472261) (lf 3522841) (lf 8707908139066776682552) (lf 9463472261)) (node (lf 1351843) (lf 17047249022) (lf 1351843) (lf 1351843)) (node (lf 117111747289221) (lf 918836583665713180) (lf 117111747289221) (lf 117111747289221)) (node (lf 1585320401457315920) (lf 954876377143345230) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 1155085) (lf 3293511) (lf 1155085) (lf 1155085)) (node (lf 97318390292645) (lf 9663905808) (lf 97318390292645) (lf 97318390292645)) (node (lf 1679437) (lf 864777996316704798) (lf 1679437) (lf 1679437)) (node (lf 7315742795) (lf 15839420524) (lf 7315742795) (lf 7315742795))) (node (node (lf 114908697043081) (lf 3244411) (lf 114908697043081) (lf 114908697043081)) (node (lf 134702591025317) (lf 810731499300290584) (lf 134702591025317) (lf 134702591025317)) (node (lf 53331750395921) (lf 112162400469046) (lf 53331750395921) (lf 53331750395921)) (node (lf 16846315699) (lf 114358605185036) (lf 16846315699) (lf 16846315699))) (node (node (lf 10330428896601853558792) (lf 116553870237724) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 105015911276699) (lf 9371810764144247308312) (lf 105015911276699) (lf 105015911276699)) (node (lf 5973385289) (lf 9298077846437966217268) (lf 5973385289) (lf 5973385289)) (node (lf 9372081034555501134010) (lf 6789194546121779052586) (lf 9372081034555501134010) (lf 9372081034555501134010)))) (node (node (node (lf 11208302727) (lf 3260709) (lf 134155988795496) (lf 11208302727)) (node (lf 125906229502117) (lf 954870335600754742) (lf 125906229502117) (lf 125906229502117)) (node (lf 13490512007) (lf 116554675683356) (lf 13490512007) (lf 13490512007)) (node (lf 1990891) (lf 1004407179904008204) (lf 1990891) (lf 1990891))) (node (node (lf 918828891648401546) (lf 3539279) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 1450033) (lf 819749699845537808) (lf 1450033) (lf 1450033)) (node (lf 130306960662733) (lf 13691617356) (lf 130306960662733) (lf 130306960662733)) (node (lf 8389501035) (lf 6493884492663606050824) (lf 8389501035) (lf 8389501035))) (node (node (lf 7748434236364146507923) (lf 107215269134371) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 93696104730988573316399126) (lf 7822131139562495524888) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 942163) (lf 113262583201856) (lf 942163) (lf 942163)) (node (lf 134706483601589) (lf 107761669537806) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 14563877001) (lf 107212987695134) (lf 14563877001) (lf 14563877001)) (node (lf 69823216705591) (lf 819741997224149020) (lf 69823216705591) (lf 69823216705591)) (node (lf 761883) (lf 9371810780636921724982) (lf 761883) (lf 761883)) (node (lf 14093884496544365527102) (lf 8707691961886615994416) (lf 14093884496544365527102) (lf 14093884496544365527102))))) (node (node (node (node (lf 155659) (lf 3326211) (lf 8781587024572645507120) (lf 155659)) (node (lf 1279072873654468628) (lf 12080021539) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 1581121) (lf 12214255644) (lf 1581121) (lf 1581121)) (node (lf 2056347) (lf 9298077849736501100602) (lf 2056347) (lf 2056347))) (node (node (lf 10268778631) (lf 3506485) (lf 10268778631) (lf 10268778631)) (node (lf 15637733513) (lf 109957605818403) (lf 15637733513) (lf 15637733513)) (node (lf 128107132035271) (lf 113260301500446) (lf 128107132035271) (lf 128107132035271)) (node (lf 15906676901) (lf 14966620196) (lf 15906676901) (lf 15906676901))) (node (node (lf 927828394321764490) (lf 3162467) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 102816619585683) (lf 7084360451406527102992) (lf 102816619585683) (lf 102816619585683)) (node (lf 131405666967755) (lf 918836590108311610) (lf 131405666967755) (lf 131405666967755)) (node (lf 8523735119) (lf 127552476479496) (lf 8523735119) (lf 8523735119))) (node (node (lf 117110136283269) (lf 94568939978776) (lf 117110136283269) (lf 117110136283269)) (node (lf 35737953558581) (lf 116558433779736) (lf 35737953558581) (lf 35737953558581)) (node (lf 9003002017000365523092) (lf 138552693194836) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1144050111280365750) (lf 129752305074196) (lf 1144050111280365750) (lf 1144050111280365750)))) (node (node (node (lf 1597587) (lf 3457297) (lf 114361557975096) (lf 1597587)) (node (lf 12953313433) (lf 13826023502) (lf 12953313433) (lf 12953313433)) (node (lf 1630403) (lf 1135006070465789980) (lf 1630403) (lf 1630403)) (node (lf 138553297895628) (lf 927847082797678656) (lf 138553297895628) (lf 138553297895628))) (node (node (lf 5033271307) (lf 3408193) (lf 5033271307) (lf 5033271307)) (node (lf 1400875) (lf 139651063988320) (lf 1400875) (lf 1400875)) (node (lf 1663051) (lf 7822239229252087496734) (lf 1663051) (lf 1663051)) (node (lf 16577781927) (lf 950373882396278832) (lf 16577781927) (lf 16577781927))) (node (node (lf 10035389090457605750792) (lf 3391859) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 64325255864357) (lf 7379562399781945344016) (lf 64325255864357) (lf 64325255864357)) (node (lf 53331750412365) (lf 102266661453876) (lf 53331750412365) (lf 53331750412365)) (node (lf 7315529777) (lf 7674584201973245181964) (lf 7315529777) (lf 7315529777))) (node (node (lf 10671562903) (lf 13087637532) (lf 10671562903) (lf 10671562903)) (node (lf 12416639129) (lf 7527091320773662916632) (lf 12416639129) (lf 12416639129)) (node (lf 1728711) (lf 7527109350565335220276) (lf 1728711) (lf 1728711)) (node (lf 8255332411) (lf 114360215797796) (lf 8255332411) (lf 8255332411)))) (node (node (node (lf 11074117765) (lf 3473693) (lf 9003074058645175894072) (lf 11074117765)) (node (lf 1351717) (lf 864790095440904244) (lf 1351717) (lf 1351717)) (node (lf 7822338331541218279556) (lf 1135009369000722460) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 876647) (lf 1004379691844468744) (lf 876647) (lf 876647))) (node (node (lf 42333143965709) (lf 3457353) (lf 42333143965709) (lf 42333143965709)) (node (lf 130303739125925) (lf 900799095143366672) (lf 130303739125925) (lf 130303739125925)) (node (lf 100344827939109294114947140) (lf 9298077834343338311710) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7181262891) (lf 1004417078864248894) (lf 7181262891) (lf 7181262891))) (node (node (lf 14026940553) (lf 3441021) (lf 14026940553) (lf 14026940553)) (node (lf 1098979476296319140) (lf 900803493189877784) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 5436416017) (lf 138550679928886) (lf 5436416017) (lf 5436416017)) (node (lf 7852679253) (lf 8707800028486463782924) (lf 7852679253) (lf 7852679253))) (node (node (lf 10330573028832560988168) (lf 138551552344092) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 1126004372998078618) (lf 918817893310365720) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 794713) (lf 1135006070466150452) (lf 794713) (lf 794713)) (node (lf 1711436586065756252) (lf 129753781469226) (lf 1711436586065756252) (lf 1711436586065756252)))) (node (node (node (lf 13355835527) (lf 3211559) (lf 8560226103384309628990) (lf 13355835527)) (node (lf 1324114369164140578) (lf 1135014320695902262) (lf 1324114369164140578) (lf 1324114369164140578)) (node (lf 1646665) (lf 11544018974) (lf 1646665) (lf 1646665)) (node (lf 1990819) (lf 1004393985898496014) (lf 1990819) (lf 1990819))) (node (node (lf 17043571204103) (lf 3473749) (lf 17043571204103) (lf 17043571204103)) (node (lf 11879686289) (lf 94567664451600) (lf 11879686289) (lf 11879686289)) (node (lf 130305886822541) (lf 16912842876) (lf 130305886822541) (lf 130305886822541)) (node (lf 7315693645) (lf 6124958618387998687240) (lf 7315693645) (lf 7315693645))) (node (node (lf 46731190509587) (lf 9664225296) (lf 46731190509587) (lf 46731190509587)) (node (lf 135802102669491) (lf 11543969816) (lf 135802102669491) (lf 135802102669491)) (node (lf 1990867) (lf 139650862661696) (lf 1990867) (lf 1990867)) (node (lf 134705544077493) (lf 134149948997646) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 1269787) (lf 1409187) (lf 1269787) (lf 1269787)) (node (lf 11732696719620923899934) (lf 918821190502694940) (lf 11732696719620923899934) (lf 11732696719620923899934)) (node (lf 614427) (lf 9371873831031705026614) (lf 614427) (lf 614427)) (node (lf 17114816703) (lf 107763951239216) (lf 17114816703) (lf 17114816703))))) (node (node (node (node (lf 1138821) (lf 3547567) (lf 101167015591986) (lf 1138821)) (node (lf 10551960965571011592206) (lf 12214255651) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 175926223028272) (lf 13690830876) (lf 175926223028272) (lf 175926223028272)) (node (lf 6510321741) (lf 9298113878533520130106) (lf 6510321741) (lf 6510321741))) (node (node (lf 110510650499205) (lf 3506487) (lf 110510650499205) (lf 110510650499205)) (node (lf 12416491657) (lf 1144024269602144328) (lf 12416491657) (lf 12416491657)) (node (lf 114912455598217) (lf 139648580960286) (lf 114912455598217) (lf 114912455598217)) (node (lf 9003074085041038983332) (lf 1004410480183771174) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 9346855575561) (lf 3309923) (lf 9346855575561) (lf 9346855575561)) (node (lf 8929061901273753084066) (lf 810727104206766096) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 131405666967695) (lf 1135009372222488634) (lf 131405666967695) (lf 131405666967695)) (node (lf 139654017663206) (lf 8560226073697495678984) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 7822230218758660702340) (lf 13087473688) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 4362543159) (lf 6715425574329711493144) (lf 4362543159) (lf 4362543159)) (node (lf 729111) (lf 139654889193596) (lf 729111) (lf 729111)) (node (lf 1693418338862825528) (lf 8781695095570539806740) (lf 1693418338862825528) (lf 1693418338862825528)))) (node (node (node (lf 1409359877) (lf 3227925) (lf 134152767569976) (lf 1409359877)) (node (lf 10604445840) (lf 14228676692) (lf 10604445840) (lf 10604445840)) (node (lf 55531042054213) (lf 900819985864507420) (lf 55531042054213) (lf 55531042054213)) (node (lf 778271) (lf 918844281589432392) (lf 778271) (lf 778271))) (node (node (lf 11476770955) (lf 3522881) (lf 11476770955) (lf 11476770955)) (node (lf 102815948431499) (lf 83572547584016) (lf 102815948431499) (lf 102815948431499)) (node (lf 99740291179273090748661770) (lf 7084387480700872769566) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 860263) (lf 1004407182856798264) (lf 860263) (lf 860263))) (node (node (lf 97316511015053) (lf 3408249) (lf 97316511015053) (lf 97316511015053)) (node (lf 11363716797751741530132) (lf 9298023783451228373008) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 5436465225) (lf 113261777895476) (lf 5436465225) (lf 5436465225)) (node (lf 1657385142991847472) (lf 6789194529629104635916) (lf 1657385142991847472) (lf 1657385142991847472))) (node (node (lf 12282159251) (lf 107214463729692) (lf 12282159251) (lf 12282159251)) (node (lf 864792845495992472) (lf 7379535382582227583000) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 2023647) (lf 7379562419573154644020) (lf 2023647) (lf 2023647)) (node (lf 16980599027) (lf 7674728330355460833316) (lf 16980599027) (lf 16980599027)))) (node (node (node (lf 13221798021) (lf 3408159) (lf 114362363281476) (lf 13221798021)) (node (lf 10773348927598900822020) (lf 954870335466537012) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1630279) (lf 109957605818396) (lf 1630279) (lf 1630279)) (node (lf 1925349) (lf 14161084424) (lf 1925349) (lf 1925349))) (node (node (lf 95117487743115) (lf 3342667) (lf 95117487743115) (lf 95117487743115)) (node (lf 130304007577741) (lf 1134986279256293392) (lf 130304007577741) (lf 130304007577741)) (node (lf 100344827939109294114897932) (lf 9298113863140357341214) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 15906726059) (lf 1062972121565462608) (lf 15906726059) (lf 15906726059))) (node (node (lf 3422724115) (lf 3359103) (lf 3422724115) (lf 3422724115)) (node (lf 1098979476296204436) (lf 1134990677302804504) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 114912858284177) (lf 112162668904506) (lf 114912858284177) (lf 114912858284177)) (node (lf 8389566517) (lf 7674584203072756809742) (lf 8389566517) (lf 8389566517))) (node (node (lf 10268893321) (lf 10940039198) (lf 10268893321) (lf 10268893321)) (node (lf 1564735) (lf 9298113859841822457880) (lf 1564735) (lf 1564735)) (node (lf 729113) (lf 7527109351664846848054) (lf 729113) (lf 729113)) (node (lf 16980599021) (lf 97868346441776) (lf 16980599021) (lf 16980599021)))) (node (node (node (lf 1122313) (lf 3195179) (lf 8781713133058793504830) (lf 1122313)) (node (lf 15503646887) (lf 864793393975787578) (lf 15503646887) (lf 15503646887)) (node (lf 57729796874309) (lf 900814494077878302) (lf 57729796874309) (lf 57729796874309)) (node (lf 7047258149) (lf 1004407180038225934) (lf 7047258149) (lf 7047258149))) (node (node (lf 9961376916589078724614) (lf 3424599) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 1466419) (lf 100065222246416) (lf 1466419) (lf 1466419)) (node (lf 8707854109071898132620) (lf 900818893063913524) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 139104127639725) (lf 6125057697579801018376) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 46732801155093) (lf 878301992559493136) (lf 46732801155093) (lf 46732801155093)) (node (lf 135802505322675) (lf 918828892184739864) (lf 135802505322675) (lf 135802505322675)) (node (lf 102762974726248130400632900) (lf 138551887888456) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1103514964915290292) (lf 8781695092272004923406) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 3959660571) (lf 100067101294627) (lf 3959660571) (lf 3959660571)) (node (lf 140200686117051) (lf 1134993975837704220) (lf 140200686117051) (lf 140200686117051)) (node (lf 1810643) (lf 1144014369366736950) (lf 1810643) (lf 1810643)) (node (lf 9408965512754617893054) (lf 130853695766576) (lf 9408965512754617893054) (lf 9408965512754617893054))))) (node (node (node (node (lf 1138823) (lf 3293449) (lf 114361155321906) (lf 1138823)) (node (lf 10671579287) (lf 12482723875) (lf 10671579287) (lf 10671579287)) (node (lf 12953575601) (lf 16912449564) (lf 12953575601) (lf 12953575601)) (node (lf 8389369941) (lf 9372080998813587701818) (lf 8389369941) (lf 8389369941))) (node (node (lf 10268844169) (lf 3359035) (lf 10268844169) (lf 10268844169)) (node (lf 15637881009) (lf 112163273048140) (lf 15637881009) (lf 15637881009)) (node (lf 128107668971721) (lf 7527082316872943042590) (lf 128107668971721) (lf 128107668971721)) (node (lf 7449927719) (lf 1004407181917274154) (lf 7449927719) (lf 7449927719))) (node (node (lf 44531361898505) (lf 3342701) (lf 44531361898505) (lf 44531361898505)) (node (lf 1482805) (lf 7379517363785671557136) (lf 1482805) (lf 1482805)) (node (lf 131405532684431) (lf 113261241172046) (lf 131405532684431) (lf 131405532684431)) (node (lf 7449976937) (lf 6493893502061884063756) (lf 7449976937) (lf 7449976937))) (node (node (lf 1677910035) (lf 900827138058944536) (lf 1677910035) (lf 1677910035)) (node (lf 3825639449) (lf 7527082313574408159256) (lf 3825639449) (lf 3825639449)) (node (lf 581655) (lf 7527091336166825705524) (lf 581655) (lf 581655)) (node (lf 2056315) (lf 7010555471708161441828) (lf 2056315) (lf 2056315)))) (node (node (node (lf 2483134469) (lf 3408153) (lf 7674728341350577111096) (lf 2483134469)) (node (lf 303139) (lf 1597536) (lf 303139) (lf 303139)) (node (lf 112713432342661) (lf 100062001020956) (lf 112713432342661) (lf 112713432342661)) (node (lf 12986944728738600517712) (lf 1135017065582428232) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 13624270987) (lf 3227973) (lf 13624270987) (lf 13624270987)) (node (lf 837764100167843978) (lf 684626314640162832) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 15772278987) (lf 9371783745845017919518) (lf 15772278987) (lf 15772278987)) (node (lf 15638241481) (lf 14161576004) (lf 15638241481) (lf 15638241481))) (node (node (lf 11879456911) (lf 3506553) (lf 11879456911) (lf 11879456911)) (node (lf 99517816152213) (lf 1134986279256850448) (lf 99517816152213) (lf 99517816152213)) (node (lf 5436465169) (lf 139650057355316) (lf 5436465169) (lf 5436465169)) (node (lf 16577896691) (lf 8781442889593360089100) (lf 16577896691) (lf 16577896691))) (node (node (lf 6715326495144419672198) (lf 109964249595932) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 11585104751532957843482) (lf 9297996766251510611992) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 2023575) (lf 900818887963639860) (lf 2023575) (lf 2023575)) (node (lf 17114816747) (lf 96768163708966) (lf 17114816747) (lf 17114816747)))) (node (node (node (lf 2617319431) (lf 3522847) (lf 129756331606096) (lf 2617319431)) (node (lf 15369347237) (lf 864791188308672547) (lf 15369347237) (lf 15369347237)) (node (lf 6912860231) (lf 112156629106716) (lf 6912860231) (lf 6912860231)) (node (lf 1925351) (lf 1099000913752653832) (lf 1925351) (lf 1925351))) (node (node (lf 112711552868493) (lf 3490125) (lf 112711552868493) (lf 112711552868493)) (node (lf 8707655931444491223180) (lf 6862900443329807499280) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 130305886871749) (lf 12215222326) (lf 130305886871749) (lf 130305886871749)) (node (lf 16846250155) (lf 1099005867393450088) (lf 16846250155) (lf 16846250155))) (node (node (lf 12013707411) (lf 3506559) (lf 12013707411) (lf 12013707411)) (node (lf 34638307680295) (lf 6641539518842936737816) (lf 34638307680295) (lf 34638307680295)) (node (lf 114912791167120) (lf 138550948364346) (lf 114912791167120) (lf 114912791167120)) (node (lf 68727329169461) (lf 96766553096206) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 14563877013) (lf 837759151492251678) (lf 14563877013) (lf 14563877013)) (node (lf 35738356211743) (lf 9372080980121890029592) (lf 35738356211743) (lf 35738356211743)) (node (lf 119311240331416) (lf 7379562420672666271798) (lf 119311240331416) (lf 119311240331416)) (node (lf 1139548161054703836) (lf 101166881374256) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 40133852274697) (lf 3211569) (lf 8781695128555888640080) (lf 40133852274697)) (node (lf 11879637157) (lf 1135009369000796218) (lf 11879637157) (lf 11879637157)) (node (lf 99135754527527676485877828) (lf 1135001674701570078) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 7852564517) (lf 1062972117136277518) (lf 7852564517) (lf 7852564517))) (node (node (lf 87420906365063) (lf 3318163) (lf 87420906365063) (lf 87420906365063)) (node (lf 92487031319406406334308386) (lf 112159850332176) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 61028331806735) (lf 1144013272942362676) (lf 61028331806735) (lf 61028331806735)) (node (lf 130307497500845) (lf 96766150443016) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 83418980840614172431630340) (lf 900827137522073616) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 135802505322663) (lf 1144008873553674264) (lf 135802505322663) (lf 135802505322663)) (node (lf 121510599237781) (lf 13690994764) (lf 121510599237781) (lf 121510599237781)) (node (lf 974951) (lf 8560081965106489327636) (lf 974951) (lf 974951))) (node (node (lf 10671579283) (lf 112161729380387) (lf 10671579283) (lf 10671579283)) (node (lf 105015911309471) (lf 100067101294620) (lf 105015911309471) (lf 105015911309471)) (node (lf 1827019) (lf 7822284280641524072506) (lf 1827019) (lf 1827019)) (node (lf 2080960) (lf 8707718983484380266544) (lf 2080960) (lf 2080960)))))) (node (node (node (node (node (lf 286725) (lf 3252619) (lf 8781532981377116962864) (lf 286725)) (node (lf 837756402512576650) (lf 138550008840227) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 1144019871287689398) (lf 11543511068) (lf 1144019871287689398) (lf 1144019871287689398)) (node (lf 1728667) (lf 9298059835337991585850) (lf 1728667) (lf 1728667))) (node (node (lf 9740205143287027277828) (lf 3309875) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 11879637129) (lf 105564055797824) (lf 11879637129) (lf 11879637129)) (node (lf 114912455614661) (lf 105563719991326) (lf 114912455614661) (lf 114912455614661)) (node (lf 15638241445) (lf 1062972117538930708) (lf 15638241445) (lf 15638241445))) (node (node (lf 711647915559436422) (lf 3490145) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 133602945179827) (lf 139647641436176) (lf 133602945179827) (lf 133602945179827)) (node (lf 100949364644900102929465358) (lf 1135007173199233078) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1957999) (lf 101164197019656) (lf 1957999) (lf 1957999))) (node (node (lf 99516071190661) (lf 1144021517400522768) (lf 99516071190661) (lf 99516071190661)) (node (lf 9076653869361651826838) (lf 109961363914776) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 8117540287063797563540) (lf 138552290541646) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 17114783975) (lf 9002839851673342902292) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 1335435) (lf 3162383) (lf 8781695112063214223410) (lf 1335435)) (node (lf 105014032031887) (lf 13087801408) (lf 105014032031887) (lf 105014032031887)) (node (lf 565315) (lf 900818886352863260) (lf 565315) (lf 565315)) (node (lf 14832804045) (lf 918839883542921280) (lf 14832804045) (lf 14832804045))) (node (node (lf 1138699) (lf 3244351) (lf 1138699) (lf 1138699)) (node (lf 1044936279761125512) (lf 1135023667417153620) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 8560262138234951729288) (lf 6863008537417445982238) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16577847527) (lf 14161412144) (lf 16577847527) (lf 16577847527))) (node (node (lf 44533509398537) (lf 3482023) (lf 44533509398537) (lf 44533509398537)) (node (lf 64324987412517) (lf 837748701971038224) (lf 64324987412517) (lf 64324987412517)) (node (lf 8781650092016033906830) (lf 139649520484448) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7449747505) (lf 7674512144379207122956) (lf 7449747505) (lf 7449747505))) (node (node (lf 2080563207) (lf 1144021517937393688) (lf 2080563207) (lf 2080563207)) (node (lf 101717107974297) (lf 9371756720948718764056) (lf 101717107974297) (lf 101717107974297)) (node (lf 1777863) (lf 9371765743541136310324) (lf 1777863) (lf 1777863)) (node (lf 8523833459) (lf 101166076067876) (lf 8523833459) (lf 8523833459)))) (node (node (node (lf 10000343173) (lf 3375389) (lf 8781695115361749106744) (lf 10000343173)) (node (lf 1368227) (lf 819754091852234787) (lf 1368227) (lf 1368227)) (node (lf 125907840311429) (lf 927843783054671900) (lf 125907840311429) (lf 125907840311429)) (node (lf 843877) (lf 1135023662652194900) (lf 843877) (lf 843877))) (node (node (lf 15944059559947) (lf 3342663) (lf 15944059559947) (lf 15944059559947)) (node (lf 97318390292621) (lf 810727101253779472) (lf 97318390292621) (lf 97318390292621)) (node (lf 42336231399437) (lf 9371810767442782191646) (lf 42336231399437) (lf 42336231399437)) (node (lf 7315742763) (lf 15839518828) (lf 7315742763) (lf 7315742763))) (node (node (lf 11879456909) (lf 3375485) (lf 11879456909) (lf 11879456909)) (node (lf 134702591025301) (lf 819738698689249304) (lf 134702591025301) (lf 134702591025301)) (node (lf 5436448785) (lf 113261912113206) (lf 5436448785) (lf 5436448785)) (node (lf 9224480056519836713138) (lf 129751768203276) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10330573011789929414664) (lf 116561319460892) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 102816351084699) (lf 900803494800850968) (lf 102816351084699) (lf 102816351084699)) (node (lf 729173) (lf 927840485727911988) (lf 729173) (lf 729173)) (node (lf 2072701) (lf 96768432144426) (lf 2072701) (lf 2072701)))) (node (node (node (lf 13355786375) (lf 3309861) (lf 130857722298476) (lf 13355786375)) (node (lf 8412526040113556504708) (lf 107214598307894) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 13893165191) (lf 1135023662652096540) (lf 13893165191) (lf 13893165191)) (node (lf 1925315) (lf 1004410478438940684) (lf 1925315) (lf 1925315))) (node (node (lf 918828891648401540) (lf 3375445) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 4362477585) (lf 837764098355052560) (lf 4362477585) (lf 4362477585)) (node (lf 121510062301325) (lf 13825835086) (lf 121510062301325) (lf 121510062301325)) (node (lf 7315742797) (lf 76974940848136) (lf 7315742797) (lf 7315742797))) (node (node (lf 1220629) (lf 878285499884830736) (lf 1220629) (lf 1220629)) (node (lf 105015777091763) (lf 711652310450946072) (lf 105015777091763) (lf 105015777091763)) (node (lf 679955) (lf 116561118134336) (lf 679955) (lf 679955)) (node (lf 139104664461525) (lf 114358739402766) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 14564139161) (lf 1135014319085289502) (lf 14564139161) (lf 14564139161)) (node (lf 69823216705567) (lf 837756396002066460) (lf 69823216705567) (lf 69823216705567)) (node (lf 778315) (lf 900819987475267638) (lf 778315) (lf 778315)) (node (lf 14093884494345342271550) (lf 8781478938181588418608) (lf 14093884494345342271550) (lf 14093884494345342271550))))) (node (node (node (node (lf 286731) (lf 3350935) (lf 8707908134668730171440) (lf 286731)) (node (lf 1279072873654468620) (lf 12080930868) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 35738356228145) (lf 12482723868) (lf 35738356228145) (lf 35738356228145)) (node (lf 9224371956932425629850) (lf 9371864826031473524794) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 110511187370119) (lf 3359031) (lf 110511187370119) (lf 110511187370119)) (node (lf 12416589989) (lf 109957605818435) (lf 12416589989) (lf 12416589989)) (node (lf 114912455614601) (lf 116558836432926) (lf 114912455614601) (lf 114912455614601)) (node (lf 16443547845) (lf 1004407181514620964) (lf 16443547845) (lf 16443547845))) (node (node (lf 927828394321764486) (lf 3195235) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 133603213631667) (lf 7379508356586416799760) (lf 133603213631667) (lf 133603213631667)) (node (lf 114912858300559) (lf 927843789363068986) (lf 114912858300559) (lf 114912858300559)) (node (lf 140203773485263) (lf 129751499767816) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 810731505810817156) (lf 94568201084952) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 31339772813337) (lf 10201333784) (lf 31339772813337) (lf 31339772813337)) (node (lf 729171) (lf 139652204838996) (lf 729171) (lf 729171)) (node (lf 7986913337) (lf 134150351650836) (lf 7986913337) (lf 7986913337)))) (node (node (node (lf 7158066364012550996100) (lf 3522833) (lf 127555697705016) (lf 7158066364012550996100)) (node (lf 12953313425) (lf 14227767331) (lf 12953313425) (lf 12953313425)) (node (lf 1663171) (lf 1144013269854748700) (lf 1663171) (lf 1663171)) (node (lf 794719) (lf 954868680561950784) (lf 794719) (lf 794719))) (node (node (lf 2885804043) (lf 3440961) (lf 2885804043) (lf 2885804043)) (node (lf 1342104577679573002) (lf 1144052856904466556) (lf 1342104577679573002) (lf 1342104577679573002)) (node (lf 5302231115) (lf 819742000042917918) (lf 5302231115) (lf 5302231115)) (node (lf 15503777959) (lf 1071979318672736304) (lf 15503777959) (lf 15503777959))) (node (node (lf 10035389090457605734408) (lf 3178869) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 64325255864341) (lf 7527136352371890192400) (lf 64325255864341) (lf 64325255864341)) (node (lf 5436465229) (lf 105565196386356) (lf 5436465229) (lf 5436465229)) (node (lf 7047094321) (lf 8560027917512914272268) (lf 7047094321) (lf 7047094321))) (node (node (lf 10268893319) (lf 1335324) (lf 10268893319) (lf 10268893319)) (node (lf 12953526453) (lf 7822239225953552613400) (lf 12953526453) (lf 12953526453)) (node (lf 2023635) (lf 7600896326860307644468) (lf 2023635) (lf 2023635)) (node (lf 8255266875) (lf 129753378816036) (lf 8255266875) (lf 8255266875)))) (node (node (node (lf 13221601413) (lf 3490077) (lf 127556100358206) (lf 13221601413)) (node (lf 1315079680977813508) (lf 878307492533633076) (lf 1315079680977813508) (lf 1315079680977813508)) (node (lf 8412634141899923931268) (lf 927847081589604380) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 876579) (lf 1004380791356112904) (lf 876579) (lf 876579))) (node (node (lf 42333143932933) (lf 3490121) (lf 42333143932933) (lf 42333143932933)) (node (lf 130303739125901) (lf 918813493921284112) (lf 130303739125901) (lf 130303739125901)) (node (lf 100344237589254090412032012) (lf 9371864810638310735902) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16040960235) (lf 1071979319612260414) (lf 16040960235) (lf 16040960235))) (node (node (lf 14027202705) (lf 3473789) (lf 14027202705) (lf 14027202705)) (node (lf 1098979476296319124) (lf 918817891967795224) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 6510223377) (lf 139650191573046) (lf 6510223377) (lf 6510223377)) (node (lf 7852679221) (lf 7674512145478718750734) (lf 7852679221) (lf 7852679221))) (node (node (lf 10330573028832560971784) (lf 139648916504604) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 1126004372998013082) (lf 9371864807339775852568) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 6510288921) (lf 1144013269855109172) (lf 6510288921) (lf 6510288921)) (node (lf 1711436586065690716) (lf 8707800044979138199594) (lf 1711436586065690716) (lf 1711436586065690716)))) (node (node (node (lf 11208417415) (lf 3227943) (lf 8707800055974254477374) (lf 11208417415)) (node (lf 1324114368157466630) (lf 1144014369366392867) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 57729259987013) (lf 810742501530304542) (lf 57729259987013) (lf 57729259987013)) (node (lf 8929278100447367282850) (lf 1004399483456716814) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 43432789811215) (lf 3490133) (lf 43432789811215) (lf 43432789811215)) (node (lf 106114751766673) (lf 1135001673762045968) (lf 106114751766673) (lf 106114751766673)) (node (lf 8707854109071898132676) (lf 17047060606) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 8389501005) (lf 6493893499862860808200) (lf 8389501005) (lf 8389501005))) (node (node (lf 15944596496389) (lf 13087408144) (lf 15944596496389) (lf 15944596496389)) (node (lf 135802505339063) (lf 819749700382408728) (lf 135802505339063) (lf 135802505339063)) (node (lf 1728659) (lf 112163608428616) (lf 1728659) (lf 1728659)) (node (lf 1135041812513980628) (lf 8781532962685419290638) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 2080612379) (lf 1409091) (lf 2080612379) (lf 2080612379)) (node (lf 11732696719070832541726) (lf 927828389891653660) (lf 11732696719070832541726) (lf 11732696719070832541726)) (node (lf 1007643) (lf 9298113876334496874550) (lf 1007643) (lf 1007643)) (node (lf 17114783983) (lf 114361021104176) (lf 17114783983) (lf 17114783983))))) (node (node (node (node (lf 1204357) (lf 3178761) (lf 7674674294856513683506) (lf 1204357)) (node (lf 10551960982613777399830) (lf 12215148598) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1441187619047669808) (lf 13825064988) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 8389402717) (lf 9371900854828492554298) (lf 8389402717) (lf 8389402717))) (node (node (lf 10268778629) (lf 3522871) (lf 10268778629) (lf 10268778629)) (node (lf 15637880997) (lf 954875284275494988) (lf 15637880997) (lf 15637880997)) (node (lf 128107668906181) (lf 6715425577628246376478) (lf 128107668906181) (lf 128107668906181)) (node (lf 7449944167) (lf 1004417077253636134) (lf 7449944167) (lf 7449944167))) (node (node (lf 26939175854093) (lf 3178861) (lf 26939175854093) (lf 26939175854093)) (node (lf 8929043885775664726162) (lf 9297969740255699828752) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 131405532717255) (lf 1144016571477246010) (lf 131405532717255) (lf 131405532717255)) (node (lf 131407344877774) (lf 8707800026287440527368) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 954862087049461892) (lf 878300893584719896) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 3825655833) (lf 6862999526919656341528) (lf 3825655833) (lf 3825655833)) (node (lf 680007) (lf 6863008549512073887796) (lf 680007) (lf 680007)) (node (lf 1693418338862694456) (lf 8781713109969049321492) (lf 1693418338862694456) (lf 1693418338862694456)))) (node (node (node (lf 2483101701) (lf 3277077) (lf 7674701319752812838968) (lf 2483101701)) (node (lf 12886196376) (lf 786467) (lf 12886196376) (lf 12886196376)) (node (lf 97926681079912863791333380) (lf 918834384642424860) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1827023) (lf 7822347338732888768584) (lf 1827023) (lf 1827023))) (node (node (lf 13624254603) (lf 3547567) (lf 13624254603) (lf 13624254603)) (node (lf 129205167038635) (lf 6641512492847125954576) (lf 129205167038635) (lf 129205167038635)) (node (lf 13893214411) (lf 7379535385880762466334) (lf 13893214411) (lf 13893214411)) (node (lf 860261) (lf 1004417078461595704) (lf 860261) (lf 860261))) (node (node (lf 114908697059469) (lf 3424633) (lf 114908697059469) (lf 114908697059469)) (node (lf 101716973740197) (lf 918813495263854608) (lf 101716973740197) (lf 101716973740197)) (node (lf 44535523123217) (lf 116560312827956) (lf 44535523123217) (lf 44535523123217)) (node (lf 1657384043480219696) (lf 96766418878476) (lf 1657384043480219696) (lf 1657384043480219696))) (node (node (lf 10671546503) (lf 100066497314844) (lf 10671546503) (lf 10671546503)) (node (lf 1531963) (lf 7527109335172172431384) (lf 1531963) (lf 1531963)) (node (lf 1826967) (lf 7527136372163099492404) (lf 1826967) (lf 1826967)) (node (lf 16980599019) (lf 8781532974780047196196) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 7231862348606289805445) (lf 3440927) (lf 127556503011396) (lf 7231862348606289805445)) (node (lf 10773348927598900822020) (lf 107214464090164) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 5302198343) (lf 1135017065582231580) (lf 5302198343) (lf 5302198343)) (node (lf 1990885) (lf 14966390792) (lf 1990885) (lf 1990885))) (node (node (lf 112709673787531) (lf 3375437) (lf 112709673787531) (lf 112709673787531)) (node (lf 130303739076749) (lf 86871082516496) (lf 130303739076749) (lf 130303739076749)) (node (lf 114912724082885) (lf 9371900839435329765406) (lf 114912724082885) (lf 114912724082885)) (node (lf 16846282987) (lf 1071972723750453328) (lf 16846282987) (lf 16846282987))) (node (node (lf 82814444134824463330082835) (lf 3383707) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 1499191) (lf 1143997876691763224) (lf 1499191) (lf 1499191)) (node (lf 114912724066449) (lf 113262180548666) (lf 114912724066449) (lf 114912724066449)) (node (lf 7852564565) (lf 8781388847497343172622) (lf 7852564565) (lf 7852564565))) (node (node (lf 12416393367) (lf 13087522846) (lf 12416393367) (lf 12416393367)) (node (lf 35738356244535) (lf 9371900836136794882072) (lf 35738356244535) (lf 35738356244535)) (node (lf 14564368585) (lf 837769592691966006) (lf 14564368585) (lf 14564368585)) (node (lf 16980549869) (lf 8560090987698906873904) (lf 16980549869) (lf 16980549869)))) (node (node (node (lf 40133852209159) (lf 3244331) (lf 8560226106682844512324) (lf 40133852209159)) (node (lf 15503515783) (lf 900827140340645946) (lf 15503515783) (lf 15503515783)) (node (lf 44535120437257) (lf 918828892587393054) (lf 44535120437257) (lf 44535120437257)) (node (lf 7315693637) (lf 1004410478573158414) (lf 7315693637) (lf 7315693637))) (node (node (lf 9961593089371192508422) (lf 3359067) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 32439284441139) (lf 102264245534736) (lf 32439284441139) (lf 32439284441139)) (node (lf 8707854107422429315212) (lf 918833291573428276) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 130307900154029) (lf 90169080578056) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 29139004465157) (lf 837759150552727568) (lf 29139004465157) (lf 29139004465157)) (node (lf 100617327796375) (lf 954857689203769368) (lf 100617327796375) (lf 100617327796375)) (node (lf 102762089264516544363790356) (lf 139651399532616) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 1135041811574325428) (lf 9003056021156922195982) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 2080595987) (lf 107214598930486) (lf 2080595987) (lf 2080595987)) (node (lf 106115691372703) (lf 1144001175226662940) (lf 106115691372703) (lf 106115691372703)) (node (lf 1810635) (lf 7379562422871689527354) (lf 1810635) (lf 1810635)) (node (lf 17114833089) (lf 134152230699056) (lf 17114833089) (lf 17114833089))))) (node (node (node (node (lf 1204359) (lf 3178765) (lf 129754318340146) (lf 1204359)) (node (lf 10671579279) (lf 12483584058) (lf 10671579279) (lf 10671579279)) (node (lf 1581247) (lf 17046683676) (lf 1581247) (lf 1581247)) (node (lf 6241820701) (lf 7600959383852160712768) (lf 6241820701) (lf 6241820701))) (node (node (lf 110511187435657) (lf 3391803) (lf 110511187435657) (lf 110511187435657)) (node (lf 15637815433) (lf 1135019269370642508) (lf 15637815433) (lf 15637815433)) (node (lf 128107132035209) (lf 7822230222052832739358) (lf 128107132035209) (lf 128107132035209)) (node (lf 16040927463) (lf 1004410480452206634) (lf 16040927463) (lf 16040927463))) (node (node (lf 44533509398543) (lf 3285391) (lf 44533509398543) (lf 44533509398543)) (node (lf 31339638579237) (lf 819734303461523472) (lf 31339638579237) (lf 31339638579237)) (node (lf 8781650092566125297862) (lf 1144027566593523790) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 7449976913) (lf 6789041407241773760524) (lf 7449976913) (lf 7449976913))) (node (node (lf 2080579607) (lf 918841536568459288) (lf 2080579607) (lf 2080579607)) (node (lf 4362543129) (lf 7600869289869380583448) (lf 4362543129) (lf 4362543129)) (node (lf 974871) (lf 7600878312461798129716) (lf 974871) (lf 974871)) (node (lf 8523849851) (lf 7231916400593078714404) (lf 8523849851) (lf 8523849851)))) (node (node (node (lf 4630618117) (lf 3424537) (lf 8560226100085774745656) (lf 4630618117)) (node (lf 319523) (lf 16912769148) (lf 319523) (lf 319523)) (node (lf 125908377215173) (lf 1135007169977434140) (lf 125908377215173) (lf 125908377215173)) (node (lf 12986944728738600517712) (lf 9372081006510169096264) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 11476885643) (lf 3293509) (lf 11476885643) (lf 11476885643)) (node (lf 1053944578930204834) (lf 9297843639466133225488) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 13893197963) (lf 7527136360068471586846) (lf 13893197963) (lf 13893197963)) (node (lf 128108541542600) (lf 14966882372) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 14026940559) (lf 3539321) (lf 14026940559) (lf 14026940559)) (node (lf 134702322573477) (lf 9372080975723843518480) (lf 134702322573477) (lf 134702322573477)) (node (lf 53331750395977) (lf 102266795671606) (lf 53331750395977) (lf 53331750395977)) (node (lf 16846332147) (lf 101164465455116) (lf 16846332147) (lf 16846332147))) (node (node (lf 1253401) (lf 112163272884252) (lf 1253401) (lf 1253401)) (node (lf 11585104749883086422042) (lf 9371783742546483036184) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 9076798002143725928598) (lf 9298059832039456702516) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 17114816699) (lf 101166210285606) (lf 17114816699) (lf 17114816699)))) (node (node (node (lf 4764803079) (lf 3178789) (lf 130855843250256) (lf 4764803079)) (node (lf 12148056197) (lf 878307492667850806) (lf 12148056197) (lf 12148056197)) (node (lf 98531217785703672605851654) (lf 1144026463994478620) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1990887) (lf 1004384090159480844) (lf 1990887) (lf 1990887))) (node (node (lf 112711552835717) (lf 3359055) (lf 112711552835717) (lf 112711552835717)) (node (lf 1062946280693907596) (lf 711647912404434960) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 112713566560397) (lf 12483657786) (lf 112713566560397) (lf 112713566560397)) (node (lf 15772246187) (lf 1099008066416705644) (lf 15772246187) (lf 15772246187))) (node (node (lf 10403111059) (lf 3539327) (lf 10403111059) (lf 10403111059)) (node (lf 93696104730989123407855638) (lf 6715326495137909162008) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 114912656949392) (lf 139650460008506) (lf 114912656949392) (lf 114912656949392)) (node (lf 112434676543674628493180980) (lf 7674638246268285353998) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 101715094446217) (lf 918821190502735902) (lf 101715094446217) (lf 101715094446217)) (node (lf 69823350956087) (lf 94568603435036) (lf 69823350956087) (lf 69823350956087)) (node (lf 761939) (lf 7527136373262611120182) (lf 761939) (lf 761939)) (node (lf 2089087) (lf 7010591507102250238000) (lf 2089087) (lf 2089087)))) (node (node (node (lf 9739988966106397196292) (lf 3244337) (lf 8781713142954398154832) (lf 9739988966106397196292)) (node (lf 12416508069) (lf 900825483422728227) (lf 12416508069) (lf 12416508069)) (node (lf 99135164195684672269221896) (lf 1144008873956327454) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 6778560549) (lf 1071979316391034894) (lf 6778560549) (lf 6778560549))) (node (node (lf 113809185431687) (lf 3375457) (lf 113809185431687) (lf 113809185431687)) (node (lf 92487031301390908245950482) (lf 113259361976336) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 43435743043599) (lf 837769597792239670) (lf 43435743043599) (lf 43435743043599)) (node (lf 139104127393965) (lf 7231916385199915925512) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 83418980840616371454885892) (lf 918841536031588368) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 7010591510958326464662) (lf 98966247473176) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 134704738771141) (lf 138552156323916) (lf 134704738771141) (lf 134704738771141)) (node (lf 974903) (lf 8707655917696434176020) (lf 974903) (lf 974903))) (node (node (lf 10671579275) (lf 112163273670732) (lf 10671579275) (lf 10671579275)) (node (lf 140200551866551) (lf 102266124582940) (lf 140200551866551) (lf 140200551866551)) (node (lf 2056415) (lf 864793389479493690) (lf 2056415) (lf 2056415)) (node (lf 2064576) (lf 8781505959779352690736) (lf 2064576) (lf 2064576)))))) (node (node (node (node (node (lf 90119) (lf 3293443) (lf 8560226095687728234544) (lf 90119)) (node (lf 1279038238836817932) (lf 138550008840259) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 1144019871287689374) (lf 139649520484380) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 2056395) (lf 9371846811632964010042) (lf 2056395) (lf 2056395))) (node (node (lf 9731907719) (lf 3375413) (lf 9731907719) (lf 9731907719)) (node (lf 15637815463) (lf 918844288233209928) (lf 15637815463) (lf 15637815463)) (node (lf 128106595147973) (lf 109961766567966) (lf 128106595147973) (lf 128106595147973)) (node (lf 16443613413) (lf 950356289404665892) (lf 16443613413) (lf 16443613413))) (node (node (lf 7600770206283894702214) (lf 3514795) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 102816485367955) (lf 6715425569931664982032) (lf 102816485367955) (lf 102816485367955)) (node (lf 100949364644900102929432590) (lf 1144014372453990454) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 8523735147) (lf 107761266884616) (lf 8523735147) (lf 8523735147))) (node (node (lf 117108257235077) (lf 107212584484888) (lf 117108257235077) (lf 117108257235077)) (node (lf 9076653868811560468630) (lf 112160387203096) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9003002018649834406036) (lf 139651802185806) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 17114783927) (lf 104463537258516) (lf 17114783927) (lf 17114783927)))) (node (node (node (lf 1597579) (lf 3244303) (lf 8781713126461723738162) (lf 1597579)) (node (lf 8191210140077751713934) (lf 13423370312) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 614467) (lf 918833285130780700) (lf 614467) (lf 614467)) (node (lf 16980353237) (lf 9298077853035035983936) (lf 16980353237) (lf 16980353237))) (node (node (lf 1006739467) (lf 3350935) (lf 1006739467) (lf 1006739467)) (node (lf 1044936280432230536) (lf 1144030866671910996) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 8560262142083443769480) (lf 7084369466302363254814) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16040911047) (lf 14966718512) (lf 16040911047) (lf 16040911047))) (node (node (lf 10035389073414974177288) (lf 3506545) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 64324987412501) (lf 9297996761853464100880) (lf 64324987412501) (lf 64324987412501)) (node (lf 1712209) (lf 1144052855360962684) (lf 1712209) (lf 1712209)) (node (lf 7315726417) (lf 6125057699778824273932) (lf 7315726417) (lf 7315726417))) (node (node (lf 3691241495) (lf 89620801110044) (lf 3691241495) (lf 3691241495)) (node (lf 12953526455) (lf 6863008534118911098904) (lf 12953526455) (lf 12953526455)) (node (lf 2023641) (lf 7084387492795500675124) (lf 2023641) (lf 2023641)) (node (lf 8523833451) (lf 7674674287159932289060) (lf 8523833451) (lf 8523833451)))) (node (node (node (lf 13221568645) (lf 3391773) (lf 9003056044246666379320) (lf 13221568645)) (node (lf 1400995) (lf 819754092724666420) (lf 1400995) (lf 1400995)) (node (lf 125908377182341) (lf 954865381221548060) (lf 125908377182341) (lf 125908377182341)) (node (lf 876645) (lf 9372081013107238862932) (lf 876645) (lf 876645))) (node (node (lf 42333143932939) (lf 3408201) (lf 42333143932939) (lf 42333143932939)) (node (lf 130304007577771) (lf 819734300642738192) (lf 130304007577771) (lf 130304007577771)) (node (lf 44535388872717) (lf 9298059819944828796958) (lf 44535388872717) (lf 44535388872717)) (node (lf 7449960523) (lf 15973736558) (lf 7449960523) (lf 7449960523))) (node (node (lf 14026940557) (lf 3391869) (lf 14026940557) (lf 14026940557)) (node (lf 134702322458773) (lf 837753097467166744) (lf 134702322458773) (lf 134702322458773)) (node (lf 6510223433) (lf 116560447045686) (lf 6510223433) (lf 6510223433)) (node (lf 2007157) (lf 130851279847436) (lf 2007157) (lf 2007157))) (node (node (lf 10330573028832560988180) (lf 10939531292) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 855786745484361882) (lf 9371846792941266337816) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 5973385241) (lf 954862083492184116) (lf 5973385241) (lf 5973385241)) (node (lf 14020088513050675347548) (lf 101166478721066) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 10134610055) (lf 3326245) (lf 134156257230956) (lf 10134610055)) (node (lf 1368103) (lf 1135007169977434147) (lf 1368103) (lf 1368103)) (node (lf 15503777927) (lf 1144030862041055260) (lf 15503777927) (lf 15503777927)) (node (lf 1925283) (lf 1044957718492545036) (lf 1925283) (lf 1925283))) (node (node (lf 1171471) (lf 3391829) (lf 1171471) (lf 1171471)) (node (lf 167130062790672) (lf 900814493138354192) (lf 167130062790672) (lf 167130062790672)) (node (lf 130306155323533) (lf 14228488276) (lf 130306155323533) (lf 130306155323533)) (node (lf 68726792478797) (lf 7231754255613330292744) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 15944596496403) (lf 107212047613968) (lf 15944596496403) (lf 15944596496403)) (node (lf 101717107957927) (lf 9297870665461944008728) (lf 101717107957927) (lf 101717107957927)) (node (lf 1745107) (lf 12885688384) (lf 1745107) (lf 1745107)) (node (lf 139104664461493) (lf 127552879132686) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 119309428007049) (lf 1144021518340046878) (lf 119309428007049) (lf 119309428007049)) (node (lf 69823216672799) (lf 864777994168942620) (lf 69823216672799) (lf 69823216672799)) (node (lf 680011) (lf 9298059833138968330294) (lf 680011) (lf 680011)) (node (lf 17114816759) (lf 9002839867066505691184) (lf 17114816759) (lf 17114816759))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3482023) (lf 8781695110963702595632) (lf 77978150488493595035746308)) (node (lf 1279072873654419468) (lf 12080144436) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 1441187619047669808) (lf 12885426204) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1810525) (lf 9371873833230728282170) (lf 1810525) (lf 1810525))) (node (node (lf 13490004103) (lf 3408183) (lf 13490004103) (lf 13490004103)) (node (lf 11879620745) (lf 109964249792584) (lf 11879620745) (lf 11879620745)) (node (lf 119311039013061) (lf 10603986974) (lf 119311039013061) (lf 119311039013061)) (node (lf 16443547813) (lf 1071979317867429924) (lf 16443547813) (lf 16443547813))) (node (node (lf 927828394254614662) (lf 3228003) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 133602945163411) (lf 7527082309176361648144) (lf 133602945163411) (lf 133602945163411)) (node (lf 131405666967751) (lf 954865387127341114) (lf 131405666967751) (lf 131405666967751)) (node (lf 140203773452495) (lf 134149546344456) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 954846693886673028) (lf 107213927677976) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 3825655861) (lf 138548666662936) (lf 3825655861) (lf 3825655861)) (node (lf 729159) (lf 16912449632) (lf 729159) (lf 729159)) (node (lf 7852597305) (lf 8707800032884510294036) (lf 7852597305) (lf 7852597305)))) (node (node (node (lf 1089541) (lf 3391763) (lf 129754720993336) (lf 1089541)) (node (lf 12953264273) (lf 14228414548) (lf 12953264273) (lf 12953264273)) (node (lf 1613893) (lf 837769590141796380) (lf 1613893) (lf 1613893)) (node (lf 778319) (lf 9298113881832055013440) (lf 778319) (lf 778319))) (node (node (lf 9597722763) (lf 3473729) (lf 9597722763) (lf 9597722763)) (node (lf 1342130966965346338) (lf 684626310076760080) (lf 1342130966965346338) (lf 1342130966965346338)) (node (lf 7181279307) (lf 9297978755151535980574) (lf 7181279307) (lf 7181279307)) (node (lf 9076870068535266164902) (lf 14161428530) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 79724190736521) (lf 3252619) (lf 79724190736521) (lf 79724190736521)) (node (lf 64324987297813) (lf 7600923328666862616592) (lf 64324987297813) (lf 64324987297813)) (node (lf 44535523155985) (lf 109963242962996) (lf 44535523155985) (lf 44535523155985)) (node (lf 1657385143260479568) (lf 8781388846397831544844) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 12282175639) (lf 1597468) (lf 12282175639) (lf 12282175639)) (node (lf 106115288703129) (lf 819738701508034584) (lf 106115288703129) (lf 106115288703129)) (node (lf 1728663) (lf 837768493180338228) (lf 1728663) (lf 1728663)) (node (lf 114248139091603013227069498) (lf 130852890460196) (lf 114248139091603013227069498) (lf 114248139091603013227069498)))) (node (node (node (lf 11074183301) (lf 3522845) (lf 129755123646526) (lf 11074183301)) (node (lf 1315106070263537698) (lf 900827139937992756) (lf 1315106070263537698) (lf 1315106070263537698)) (node (lf 8412670170696942895236) (lf 954868679756480540) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 106994141370981130044981282) (lf 1004384089891045384) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 9887580933094851559428) (lf 3244363) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 97318390243469) (lf 927820693310242832) (lf 97318390243469) (lf 97318390243469)) (node (lf 100344827885064449117683724) (lf 9371873817837565493278) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 16846266603) (lf 1062972120760156228) (lf 16846266603) (lf 16846266603))) (node (node (lf 7674638247921714299016) (lf 3506557) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 9002839869819446395028) (lf 954846689523630104) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 114912858317001) (lf 105565599039546) (lf 114912858317001) (lf 114912858317001)) (node (lf 8389566565) (lf 6125057700878335901710) (lf 8389566565) (lf 8389566565))) (node (node (lf 10268893333) (lf 139651063988252) (lf 10268893333) (lf 10268893333)) (node (lf 1126002723126591642) (lf 9371873814539030609944) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 729161) (lf 7084387493895012302902) (lf 729161) (lf 729161)) (node (lf 1711436585663037532) (lf 8781587021274110623786) (lf 1711436585663037532) (lf 1711436585663037532)))) (node (node (node (lf 13356032135) (lf 3309863) (lf 8707908142365311565886) (lf 13356032135)) (node (lf 10847144912192639614982) (lf 1144014369366499382) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 40136939708425) (lf 819749700785061918) (lf 40136939708425) (lf 40136939708425)) (node (lf 1876069) (lf 1004403881503293454) (lf 1876069) (lf 1876069))) (node (node (lf 43432789794827) (lf 3539285) (lf 43432789794827) (lf 43432789794827)) (node (lf 12953460881) (lf 1144008873016803344) (lf 12953460881) (lf 12953460881)) (node (lf 8117504253868195217548) (lf 819754099771097140) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 13429788191944845590604) (lf 78074452492296) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 29139004497941) (lf 878300893047848976) (lf 29139004497941) (lf 29139004497941)) (node (lf 105015642841255) (lf 837764098891923480) (lf 105015642841255) (lf 105015642841255)) (node (lf 1744981) (lf 116561655005256) (lf 1744981) (lf 1744981)) (node (lf 1135041812513980596) (lf 8560226076996030562318) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 1946378259) (lf 1597612) (lf 1946378259) (lf 1946378259)) (node (lf 106115691405495) (lf 954849988058529820) (lf 106115691405495) (lf 106115691405495)) (node (lf 104576584825608356753915930) (lf 9371900852629469298742) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 17114783935) (lf 127555160834096) (lf 17114783935) (lf 17114783935))))) (node (node (node (node (lf 1335429) (lf 3211529) (lf 104465550524466) (lf 1335429)) (node (lf 10551960982613777399822) (lf 12214362166) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 175926222979120) (lf 14227767324) (lf 175926222979120) (lf 175926222979120)) (node (lf 6510321693) (lf 1135009369001033786) (lf 6510321693) (lf 6510321693))) (node (node (lf 110511187370117) (lf 3211577) (lf 110511187370117) (lf 110511187370117)) (node (lf 15637717129) (lf 112156629106723) (lf 15637717129) (lf 15637717129)) (node (lf 119310502109321) (lf 6862999530218191224862) (lf 119310502109321) (lf 119310502109321)) (node (lf 7047274567) (lf 1004403883382341674) (lf 7047274567) (lf 7047274567))) (node (node (lf 44531361898509) (lf 3244397) (lf 44531361898509) (lf 44531361898509)) (node (lf 8929061900174174208146) (lf 6863008529720864587792) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 113813078204559) (lf 927851485944463432) (lf 113813078204559) (lf 113813078204559)) (node (lf 139654017663182) (lf 6051171644292049518604) (lf 139654017663182) (lf 139654017663182))) (node (node (lf 954862087250813060) (lf 878301993096364056) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 35737953542169) (lf 7084360455804573614104) (lf 35737953542169) (lf 35737953542169)) (node (lf 679959) (lf 7084369478396991160372) (lf 679959) (lf 679959)) (node (lf 1693418338057388088) (lf 7674611236765148987428) (lf 1693418338057388088) (lf 1693418338057388088)))) (node (node (node (lf 4630585349) (lf 3293461) (lf 8560145035292481929272) (lf 4630585349)) (node (lf 12886196368) (lf 1335392) (lf 12886196368) (lf 12886196368)) (node (lf 97926681115943859833552900) (lf 927841584031383580) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 2089183) (lf 927851480844189768) (lf 2089183) (lf 2089183))) (node (node (lf 10403045515) (lf 3178821) (lf 10403045515) (lf 10403045515)) (node (lf 129204227498123) (lf 6715299469142098378768) (lf 129204227498123) (lf 129204227498123)) (node (lf 15772262603) (lf 837756398552432670) (lf 15772262603) (lf 15772262603)) (node (lf 860233) (lf 14161526846) (lf 860233) (lf 860233))) (node (node (lf 9731956873) (lf 3449251) (lf 9731956873) (lf 9731956873)) (node (lf 101716973740181) (lf 9298077826646756917264) (lf 101716973740181) (lf 101716973740181)) (node (lf 6510223439) (lf 12080382004) (lf 6510223439) (lf 6510223439)) (node (lf 7852679219) (lf 7231916387398939181068) (lf 7852679219) (lf 7852679219))) (node (node (lf 12282224791) (lf 107214597963804) (lf 12282224791) (lf 12282224791)) (node (lf 34638576115755) (lf 7822257240352062128152) (lf 34638576115755) (lf 34638576115755)) (node (lf 2023623) (lf 9298023803242437673012) (lf 2023623) (lf 2023623)) (node (lf 16980598971) (lf 8707800041680603316260) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 1105927) (lf 3473695) (lf 129755526299716) (lf 1105927)) (node (lf 12148121765) (lf 1135014320561684532) (lf 12148121765) (lf 12148121765)) (node (lf 6912811079) (lf 1144024264971190300) (lf 6912811079) (lf 6912811079)) (node (lf 1876163) (lf 1004407179635572744) (lf 1876163) (lf 1876163))) (node (node (lf 112711552835723) (lf 3391821) (lf 112711552835723) (lf 112711552835723)) (node (lf 792728653582860428) (lf 6641539514444890226704) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 130306155323595) (lf 1134993975838244894) (lf 130306155323595) (lf 130306155323595)) (node (lf 16040943819) (lf 1062977070374420584) (lf 16040943819) (lf 16040943819))) (node (node (lf 10134659219) (lf 3408255) (lf 10134659219) (lf 10134659219)) (node (lf 31339772796967) (lf 774706007527112728) (lf 31339772796967) (lf 31339772796967)) (node (lf 114912791199944) (lf 116560715481146) (lf 114912791199944) (lf 114912791199944)) (node (lf 7852564533) (lf 7674611224670521081870) (lf 7852564533) (lf 7852564533))) (node (node (lf 10268876937) (lf 819744752982736926) (lf 10268876937) (lf 10268876937)) (node (lf 35738356244511) (lf 1134990677303361560) (lf 35738356244511) (lf 35738356244511)) (node (lf 14564368537) (lf 9297996782744185028662) (lf 14564368537) (lf 14564368537)) (node (lf 16980549853) (lf 8707664940288851722288) (lf 16980549853) (lf 16980549853)))) (node (node (node (lf 13745036271621) (lf 3309867) (lf 8707800059272789360708) (lf 13745036271621)) (node (lf 127005875298439) (lf 107214866743354) (lf 127005875298439) (lf 127005875298439)) (node (lf 57729259970569) (lf 927836091842150430) (lf 57729259970569) (lf 57729259970569)) (node (lf 7315693605) (lf 1004417075643023374) (lf 7315693605) (lf 7315693605))) (node (node (lf 87420906365067) (lf 3391835) (lf 87420906365067) (lf 87420906365067)) (node (lf 63225878470707) (lf 105562780467216) (lf 63225878470707) (lf 63225878470707)) (node (lf 8707854109071898083468) (lf 98967590010932) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 139104127590605) (lf 7231862342004387381256) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 46731190509573) (lf 878304191582781456) (lf 46731190509573) (lf 46731190509573)) (node (lf 135801968418983) (lf 94568201322520) (lf 135801968418983) (lf 135801968418983)) (node (lf 102762974726248130400632852) (lf 113263388508236) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2023543) (lf 90169885884436) (lf 2023543) (lf 2023543))) (node (node (lf 2080595979) (lf 102266124582947) (lf 2080595979) (lf 2080595979)) (node (lf 140200686117047) (lf 1409052) (lf 140200686117047) (lf 140200686117047)) (node (lf 2056413) (lf 7527136375461634375738) (lf 2056413) (lf 2056413)) (node (lf 2081020) (lf 7674701315354766327856) (lf 2081020) (lf 2081020))))) (node (node (node (node (lf 1335431) (lf 3195149) (lf 130853829984306) (lf 1335431)) (node (lf 12819095707) (lf 12482797626) (lf 12819095707) (lf 12819095707)) (node (lf 1581241) (lf 819754091852234780) (lf 1581241) (lf 1581241)) (node (lf 8389369933) (lf 900825485033406528) (lf 8389369933) (lf 8389369933))) (node (node (lf 13490069641) (lf 3506491) (lf 13490069641) (lf 13490069641)) (node (lf 828759099600830600) (lf 1144026468625399884) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 8560262142083443769540) (lf 810734800788160542) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16577798375) (lf 1004417077522071594) (lf 16577798375) (lf 16577798375))) (node (node (lf 26939175837705) (lf 3375473) (lf 26939175837705) (lf 26939175837705)) (node (lf 31339638579221) (lf 9297978747454954586128) (lf 31339638579221) (lf 31339638579221)) (node (lf 8191291231262545068174) (lf 116559776055380) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 7449976881) (lf 78074720927756) (lf 7449976881) (lf 7449976881))) (node (node (lf 1677910023) (lf 954870333587488792) (lf 1677910023) (lf 1677910023)) (node (lf 11511056563710617616408) (lf 7822230218754297856024) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 103367511432038938879508502) (lf 7822239241346715402292) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 8389615731) (lf 7674638258362913259556) (lf 8389615731) (lf 8389615731)))) (node (node (node (lf 2483200005) (lf 3473689) (lf 8707800052675719594040) (lf 2483200005)) (node (lf 352291) (lf 16913031292) (lf 352291) (lf 352291)) (node (lf 117111478853765) (lf 1144014369366392860) (lf 117111478853765) (lf 117111478853765)) (node (lf 1585320401457348696) (lf 954875277631717452) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 13624500363) (lf 3342661) (lf 13624500363) (lf 13624500363)) (node (lf 1053936882281627786) (lf 9371630615761105649680) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 15772246155) (lf 7600923336363444011038) (lf 15772246155) (lf 15772246155)) (node (lf 7449976939) (lf 15570985064) (lf 7449976939) (lf 7449976939))) (node (node (lf 114910844559503) (lf 3187075) (lf 114910844559503) (lf 114910844559503)) (node (lf 134702322573461) (lf 711652306021744664) (lf 134702322573461) (lf 134702322573461)) (node (lf 5436448841) (lf 105565330604086) (lf 5436448841) (lf 5436448841)) (node (lf 16443662515) (lf 7674674273965792755724) (lf 16443662515) (lf 16443662515))) (node (node (lf 31337759301641) (lf 116553869975580) (lf 31337759301641) (lf 31337759301641)) (node (lf 94905178124557991190806554) (lf 7822284261949826400280) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1777753) (lf 9371846808334429126708) (lf 1777753) (lf 1777753)) (node (lf 16846315707) (lf 7674674288259443916838) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 2617368583) (lf 3195173) (lf 129757942218856) (lf 2617368583)) (node (lf 15369412773) (lf 900827140072210486) (lf 15369412773) (lf 15369412773)) (node (lf 13893181639) (lf 113256140750876) (lf 13893181639) (lf 13893181639)) (node (lf 1892547) (lf 14966423564) (lf 1892547) (lf 1892547))) (node (node (lf 774698310208405636) (lf 3440975) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1062944631225090188) (lf 9297870661063897497616) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 130306155323589) (lf 12886310976) (lf 130306155323589) (lf 130306155323589)) (node (lf 9224444023324234301610) (lf 5239505895649074839560) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 12013723795) (lf 107212584542232) (lf 12013723795) (lf 12013723795)) (node (lf 93696104703966975552176150) (lf 6862900447727854010392) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 696403) (lf 109964048269376) (lf 696403) (lf 696403)) (node (lf 139104664576213) (lf 101164599672846) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 119307280490633) (lf 918841536971112478) (lf 119307280490633) (lf 119307280490633)) (node (lf 69823350956063) (lf 10603446300) (lf 69823350956063) (lf 69823350956063)) (node (lf 761931) (lf 7600923349557583544374) (lf 761931) (lf 761931)) (node (lf 14093884496544902529118) (lf 7674674293757002055728) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 9740205138888510980100) (lf 3309873) (lf 9003074071839315427408) (lf 9740205138888510980100)) (node (lf 11208532105) (lf 900827140743299136) (lf 11208532105) (lf 11208532105)) (node (lf 99135754527523827993837576) (lf 98966650126366) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 15906709733) (lf 1004396185324437524) (lf 15906709733) (lf 15906709733))) (node (node (lf 113810124972175) (lf 3408225) (lf 113810124972175) (lf 113810124972175)) (node (lf 92487031319405306755432466) (lf 116557896908816) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 61028197523471) (lf 900819992575541302) (lf 61028197523471) (lf 61028197523471)) (node (lf 1135037413930598604) (lf 7674638242969750470664) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 99516071190675) (lf 107212048171024) (lf 99516071190675) (lf 99516071190675)) (node (lf 9076653869361651925158) (lf 100065759117336) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 134704738771093) (lf 139651667968076) (lf 134704738771093) (lf 134704738771093)) (node (lf 8523800631) (lf 8781442893991406600212) (lf 8523800631) (lf 8523800631))) (node (node (lf 12550660251) (lf 113261241024547) (lf 12550660251) (lf 12550660251)) (node (lf 140200551866527) (lf 109962706092060) (lf 140200551866527) (lf 140200551866527)) (node (lf 1826971) (lf 9298023806540972556346) (lf 1826971) (lf 1826971)) (node (lf 3162371) (lf 7674728336952530599984) (lf 3162371) (lf 3162371)))))))
set_option maxRecDepth 524288 in
private def p38544 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x46fa488c16f0415226644c864f123a2442903c59b038942c63ce90b1212147762e485490c7946f630b91bc90a322a44588955120e214448291dd042948168de819d1212085442dc8b510b5224649b8890a407185c2e691bd2403071c8ffc901107b24dc41e50b1a16246fa8c6d18d042947f645488b112aa241c4288905042a178c31f51b987ba46e48e05189a312254a8e9d1d310a147ee2898714a3f31eec3dc866ca39715ac3dc874490b321648e58412a3ef18dc3de83ff0fe547d607f851ea3e7159c3128586a3e3159c2c351ef8872160a8f6c5670b0547ae4838904a3d307cc10551e784164796423883aa30707b40ce9183042942e685c81c6a3c706748d751e188c616f28efc7050e6547762c9863ea343157c8d051db86020f1a8ecc7a30f95475e18083caa3ab0e341ae51a38c62468a8e9c95511f9468e31f88fd12aa21444a991a2a3a3241c426820aa34b171c2af91a4912b22d444a51cf8822473648291cb920e22c28e4c1ad0059471e47e91c592aa254a8e1c30107014706318877f07ba1f828dfc6310efe0f9c3f051bd8b9a18fa8ddc7e12373254c4aa88a9082146de0fc87a3236b18cc0d382f507c20ee444e894910a608528d9c45f094d46c64a48946a35f18cc1eb81f9042923a64a588e90aed239e47f9092918f239c4a488c691d324dc47451ad8abe17042bb91aba1aa424a8d4c6310f3a46143f091a7928e25244ab51a58aee071c47389491075468e10a859d0fc146862bb88e9126e2124105519f8f9618fc864d0c9128d46762f687caa337241c42c519987a608528cbd0cb0415211e4a48846a32b01cc09551938f2a464648289071275463e1ed90a1231b10448c5c851231325544545187835e1e1c1c051858f3a1f2a8c1c20b10a225544224251808209428c0c625087216128bfc39d0ba6072a434c07f10d224fc40a517d8d5a1aac2de517b8db21c4a8bcc6630cce058418b5177927621064838840a2eb1b6488f517385ce246e48d885ea2bf0d6434d915ea26f1a8c89b40e5817a1832071c0e3002603928b8c6d3057945be34184950d7945b634f874106e61fbc3c551638492458a8b5c68d0edd45a6364916090e7017c11d887304da1914325824f22ae4582439c23b10d221ac49f894110ba21cc127864722c1459e082916580ce16f28b1c15b067e441a8b0c0ad0561457e11d826aa2bb02e415f515b8d7e1bba8acc4c301a1455e438885ca2ab092419c873f062922f647d88bca2a721b442e515188c2129a8a7c15b229b01240c6514b8d8a1bba8a4c69f0cd9451e231802ca28b092432d866304f2007418c51438492006c01182790cba0c628a0c0a7022a033a89fc5d50b7944f60ad913b80a216040ca50db80a2436a89cc203040200b289bc06904f1207e4a0881ea26b21d440291008fff1ffc007513380d20afc32d8278a2630454173512f84020f2a88fc69d223d2006400800ea25b1a2c38046db8db61832228c42909d61142895c5d50b0d13a627484db0c1944a64188881927e2202421c1cb1027204c42144058fe21012893c60709e544962148450a24701bc2de491b928221ea406c80d123521b649f8868900b20144365121885601ac28d86a708d1447e3f887128d9f1b3c368860ca23b19b401682770cda00b43c4911b83720e1288cc02305660c5a88bc86b222b250443951138da60afa888c8711039443e21480530d221132886c7f10ff5442e21480530d22113a41bc17b1013202441b4871927e21c2441c86b09ef250444144f189ee17d427851098bb2129a411c8fb104522ee49788baa20f1cfc18b4917922e2186497886084ab19dc01f8254921f2014487864ea20b02e4881c6d9057d2456438893f1229440611f805f04d943fe4aa8850a1fb1a7485450fb8d3a1af2086c6830d79042e085801b021943e639f833d0ee543de19c8365076543d602d869904d943ce153829f0d0a1af2878c0bf0c1943be39f86810ed9232e05c86d30581204620a880f926a24dc45641c9927224ec407881111962104240859b039143b649288caa1d70084008868d089d42f631a90bc892b125424385bca1d31b6438a4e619cc2398c2de50e787820c6433182c0a1cb1b6c15f50e3a1c61cb43959042a1c73f843938fe2a1c31b5438850df879e43763e087bf0cd912a6856822703fa00b2251c4a90b4a128a86dc4290b021a3422850d98fde1fea36ac6d70daa183286bc5d903d1435647f90d39292239a868c209219f23a449b8848a19b185c104863d2197211c864c94911fd431e25684cca18b12f429250c38c6e16f43f3860ca1830ec40c481e8a17f18d422f84b50a9e147a85ec45f0a4542ee3db87da8e331b6416047178e32196c38b50b990a2255441c50b78f0e101a85ac63303f21ea410b90b38fc242c642c890712b542be0f983b887931b7430643c78792182c1e350ad836207ec11350ab8e1a0422854c6810d79429e1cc84108de31bc437b866ca14b0b942a290a3819604a2850c63303da425a84fc6f30df219b284ec2f506b9426e17a8332a133174c1ca8794a12f0f6c84850958e421c7482f50938c5a1704308863ea123069c10a508f8c26150c266508d8c5a15342e68642a117173431d5089816202d4306508782b60c52842c23b04a13b9e842803b006a3b9a842cf2900623bda841c04901c1) (ReplayFast.packedGroup 6 0x241c2f7484d920e2132466c90711991176497845c900724bc4014833925e20ca40cc92f103123464a088d09003250440048b9928222e242fc94110bd236649288d890572494415459f926e167a479c9371269235e4a488f2918b2524462415592920552467c94911ad22264a488888e73255439c48c192aa233a44dc9551135229e45388c09017229c40548bf914e22fa259c8fb096520be47d882e905323ec414481b91f6206a41ac91d1069193e49f864e8fff24fc3ff48a3927e228a412c93f10491ebe4a187ae8e7324a439c48f392561ce2327c90b0c9d234e489864e91a3243432745ef91f217ba467c8f50bdd231647b85ee8b3f23cc2cf44b391a212ca461c8cf0965230646984b288bb230422e482f91861172405c8c508b905564178154801f202c00748039006003a984c77924d71ea40fc926aa60f1a64137c23d04dd18ee316863aa60b069c10ac633042918f6316863ca6070f0415e86630576008c18b436986721cfc0af8369062947be2ea862523dd1f9631887e4a1331df484c50978c66425a21ec627087944de1229136a2d308fc8b4515d848e4572465c247119543e634790f8a20f092488353018d5243a2872c24721c9431631a90c48e33091c38c426584860992224c4290891113e214844e8e8b15ac3a241638ada058a13cc24504f10aee12382ba8b17159c2c545858ace16122c4c5670b11130621684c0889710a422552ff8162420a226c4290899147e31a851e88d310ac23442c1848e0b0215ec24705790afe12382be8a4318d4290451d8c6a1472291c6350a45149631a85248fe718dc3f9431784920c5a18cc24906310c5612483148627092418950878492421a930c3fb24c1472e3c091caa15b18e485642278c72089a97ec4610b794bee10985eb0a054be622f8553094d4bde25684caa117173431681cb23fe422a97ac4b509e5210e4218908a5e706841b0443d8ace1d9421e52f18c6a117c2de52ef865a0cbc7d252ed87f606dc1c048e98eb623a2975c62323d14b8e3ad92e2a5d307b485848db929e241c46d48e98abe188c47452e791da253a972c20b0ae211ea474c7cb02f223a2463c8c708f546f631691bca47b174c311923ca5c7188c954463f8c5a18fa970c7a3233d4b7e8f381c2a5bb18cc0ce8214a5b718740b891e8a5b314c495652d78a8e1cca96ac16523e14b4e3da87b30cd94b462fc860b0fb5232649b88c8a59f47fc0e152cd921247a4427c8b5109d48e631887a92471254e3cb893112aa18c44a987e0a59746443cb52c98f5218c41f1877f0fc14b1e30b87a9258b07cc1f291a3a346164c961c59121654b063d483e3242d4afe0a384eca57b172c3d483e5234547d631c845f0aa647d295dc77d0f2d48562eb9214a573030c26845758abe15d295bc0cb04194a0e0b79283082d4ad60b7861d0eb24692959c17123494ac62ce8796a55f211c45552ad88aa120292ac62124a9468630e91a0a557090c1a552a982f24682953c43108f54a96027818ea54705e410552a18bf21f6a94fc32704154a763a38586900f003c47d8806a4ef0ff493b529b8c2e07b4902c633240948563b49214a533080c881c24722054a5e33f866ca52b06740e345878ace189c2c351998c661ddc2ce919907014a4e8508cdaa5230594105528f86020d2a848c63307ce4242946c55f02ca15da945c16501860822944d0ed107d23b648388ec905b22d441648dd92aa2372943c0cb19c5444e3db91d6839b091c88941c3839a164c0e152858bda17841055283838e4a0641e88aca4ff157c2e281790eb218742bb51ef8ace47ba8c0c567230149f64598416a4f70f7420852798c5a48748e690a6924724944915277860249ca2c1c62d24ed10f621e8582a257159c3138769225544163c3910523ed487e2e3921ea42b159c3139214920b241448388b1082d49de911921ca4eb05c4105518d8c664632939c3a5230d49c62b39214928f1e541bfc37f128d462e1eb819d0822462c8d7526f8c4605bc488926da3ca071a882c7bd07fa07fc8829260a4d70f94859c631216549362e9924ca4d3174c311855f02e21d442bb9267a45a1e528ddc631237549963ce925ea47b157c0b8923ca4c7062c0c1802ca4c318e40db81ff044d497e3a9919ea4bb1adc240525b83e6244292cc5b90b6e0e0292bc6270fb549560658208a4a712d430652518c1213d2927c35306ce0d428c9c5cb21261d648c9524d838e45dc3ca524b82f218743ac91a086ff2524499437d86fa16ec1bf5249909a241c4a752478f4649163a987caa487482c3c850b3a1660852920c5f70bf20f2a91fc55f247b1d442bb523b8d6e1cca91cc77907b246ea91bd18b082948d6289810aa313462420952338bae47ca918c3fd238548be38d87c6a45b434c49951a98ef246a28cfc62d0b9618548cf522b86ba0ee4447c88f113b252444e488d92aa2232914c9330f29489e22a88f192aa23c42cf52258f021e143365223a39a10528dfc5ed237d161e2eb8586916722d445948e1924a2382910c6ed0196134290fc171038d42c631983e7216142763be838f213948762e586170c7d486e316877d0f520f8c3f091c70c7d441688283cca4330f54208521785ea42ba90ac1890b0d484e2e792118d6e1e5a31dc5c90a8e18ea907c0ff217d4836844802ca417166424052098f3a)) (q (ReplayFast.packedGroup 6 0x6641c0544d8c2218f2a25c4b509e951262dd8226a6df15349b7517780f61adc8bb544787c207e447e90ff2609511636e80bf057d22ee45d8434a38716a42d383ef23854dfe3bc937ea887224c448919b12b246faa20c1ff22254a961809113069a0d2c0ac92a4a87f1de43ca543d8d721aec336480b9016003aa1dc6cd0cd922ee45d88c2a873234c45e8434a86f0c04a1ac7bd079550ce3ce87790f8e1e4438d87dea77f03b49df8504a86317ac268542f81da084aa16c901107a23f444681a1038e072c0b28073069a0a9c179942b84ce0d7aa14c1a1033a2b8c1168c6ea84f509c5ba85cd1a3d509e2e385c116ed509645f8866a8471c3c386866ca8431a24226509183da4242a0fc1ed0429507623485bca653069c994522da45a1e42a0dc59d0f2150663b894178eb605e47c6541580c204229e3d3c70425504e34090a9282319743b748a1877222844a8540f897213d2a06d3f12817432c31f54099276501e8f5863ea80b1cf43b75403871e1e52a00c8f30f294ffe3de87f2a7fb1a8485453fb88be14729fcc8ff266b211c8d89334a7ef18948f985850e8e10bc94153f58bd213429f9c8f311924a0a9d5c6ed2756132a9f8c1ed04154fbe4a793eda3d619029f5c4ad11814fa630484f2a7cf1a3422753e588aa480a9f1c6110b8214f42189338a7c303f40165343a68615da9efc06904f14e7622a939ca7bb4ea43ed53db896212bc98d53d9a3a618f29ebc6e109e94f560f58226a7a7141c08c8732a7a30c343a253cf8b4a16e40f453cd914e003a8efc0e70232477c2925355919223cc9aa53cb8d224492877c34921de0d4a9e4c8e112054f1e2cd8502a78b14ac90153c387c207e498253c18e16141c282859b277f17ac10953bd88be15629ddc06305414ee6217874723d94ede4238208a71f032c9c7536f80f64dba9dac1a1072a487a9d9c39b0f294ec630387daa75f03b44865267a4ce15da985c07b26154eb6026844ca40f120c2408571240d4eae2f487c6a6e306dc3c38401070111f62e887470b1610bc241937108f94ea630384f4a74f09cc3c486aea74b030c27a53a38f0e10043f953a189a22364425532983f24ca29cfc06101454e4e3bc9392a73b03b484d539b803a06328f0c06723c14e66969860ca51b1d1c94653978736071c9cac59d0f294e4e38587dea723039c093538f8c42211c46782090bd613329c6d27f0eb2499a9c5c6f1271312dc27653878f060c143a253858bd21f7a9c1c099087e12829c0d0ff238a46fe8df9090a6ff0e6c3ac8173249945763a391f08f8307fc180926107960f1c3e0915ca6fb1de43ef537b88da1e428bbd35b22ee4aea9bcc1ff044d4dde011818ca6eb19743b651038172440a9b9d35b22ee42629b8c59b0f1e072a985c6b709061204217859b0b3207143c8816526154dbe2e686b7090612042cd8599038a4db62b88790a6d71b8439853698f524d9e3bc87e0a5ab1d1c96a53658daa146426052bb872a4aea9b1c45f0a3d4d863d887faa6bf1324398535d897213ba9adc1a1072a072a9acc4550a054d5e023844aa6ab1d44921c6b724854d4e25b860ca16b06e485a5351833a07b4109534f8c221d44849934da1aa15ca9a5c6170c7e07b447e9349a1fe084a9a3d1c70c7d4d162ba9343a1a623fc31f5341886215d426588d911d54cfe308875926454cf613382a2a677039c28253398aea434c99bc8ff0c79231e30c8431118e15d2998d3310fe506c60d8802ca66b4a143e553338dda1cc2998c7050a0d4cbe2e682fca65b01cc0e2532b8d1a11323bac4b50a391dc63ba86550ee148a62e387510c3615dc8d290d30b3a48a2994c7a907c242ca993c5eb0a054c963399084a64718f486a8576a64306c40b1531f8daa1c5298ec58b221e0d4a98dc80711a54c66341844ca62f1a743f953158e361402958c83d11e6174c958921ea627188c8ec5311826e0244254511b84e2446a987d25909414a0e9418790a61b1bb4397521d91e6487493d842f26171d1c2c548318ffe20c297dc75121314af6029869104c94aa68c882fca507166423d527b8d6e1e6290ec8c911e61adc23d85990f2d480e2568500a3fb211c49251dd8d620aa28d6c30106f9460e028844c89af135c30651719002205a8b0c45f093d44ce0b291f2a2331d1c3e350e7808a011c2c250cd837201942de50c18e8e05942c450b5836600b246ac4cb0a02237446a509b8c5e4bea4aac3972505252630e92a8928718b490149418c5a47f249fc633230521463168850839317440e444a98c7212a249bc62d219924d60fc92bc925f18448d6492b872649ea494c5cb243524963118910923b092487349138716426a486c3e52169242e31691dc84a319f412849078c46461247dc62d243923e6123913291ef091c8b848f5847a458245ac0252231095611d82548c87175c86042178c66085a134c23d04d10bf631686428483090417e42fb84820bea17fc24105fd0be612082f884db08f4136426b847a09aa158c23f05610ab611f82ac855f08fc1574435884a10d221bc425086d093e11d824e8a0718bc28145778abe15da2b9c55f0ae5190631686408fc318c43f042138c66084a10cc63304311f8e31887e28fbf18c43ef45098c5e1422283c62f0a0d140631785008a0b18bc28242538476094a126c23b0499228645a88a08bdf) (q (ReplayFast.packedGroup 6 0x348e32e87729a27013c683c68f04c934166828c8107ca34f2682c3e307ce320a67dc09f094531ee2e58c7a99f3067485c92dc99ef01448924c7b8b8a174c5e84c798936122c2de4c778d421a7c2de4c738c2215da5e9c8cf09a12de60d081c696ef10c42ba4b6f87ce351a5abc2e921c92bb63bc877d1bdd2b8e3ca91910c792ac63bc877d176128263bc877d1be5281e2e988f3107a1e5c2ce81c6940b1d0484342ad815a0ab20e6c2cd039927fe2f185e1216527ee17482e092bb0ad43364895912a25724fcc5c50ea2186c93349f7834249324f9c8ed111527c63ac875317a527463a88da2928f251c923488f83420bd41f1877f2582223c1ae498d82fa031c403498b83e6188c10649698a9a19024a0c5cb126d246630b85cb281523e630b93f091df0f6c0d389410821239e30b88fb21964fc2461c16f128522fe0b7945a91771e741f29313234e1f8245bc3ef06024902365c3e719b5193686a927e832f211c4734191832e00540c844c58a86032c49b44b182e2250a22ec7510f290fae351827883df1d443e540aba62646c442940778026028a002c00519cd00360b7839b128500165b58ce919be2fdca13807707d61fd4258822d0f8a424c47f90d324fe00143cf8cd8800b18740b8909311fe434c2bb85750cf21d2c45f878f0f1a1094484882d120220f446488f3108e23f48e2862d036e337c1fa855f0d9611740cd819f037e07bc0f987a90156082446087df000a0034326896901961c2c9b788ba83df2b944fb854d041607ac0f7822701924e4222ec61d02e2424c47f90d30aea1094480883d108e23f48e2862d0abe0714478846f00ba131466e81f30f52082446087df0196031438587090e0e117446141ef8bda07bc45b87090fbd131601b861d0abe25a403f8ae5102e07cc3d480ab103e0824460800b098a0342365c61d02e2424c47f90d30aee15d433c89031246240441e88c911e6211c5778d150a9a4dbc0f982090192032c21a88bd123223bc08f81c50336067c36548ef8e6a456c39948bfa12623fc869927f084a240441e884711fa471431681710c3a337c4a181c3256216740cd819f00e600dc35886b70d6623bc3cf8cfb13e222fa477c42f084a471430e86cb11de07cc3d480ab04121f7c4b489f901961c2c25189fb0a9e27fa477c9f7117f082c45bc5ed03e21f7c40394668d9710945778a091a2a07cc10480cb018a10d445f800e89632fdc66f83eb00ee1fd4a1382330d9633a4088817119be1fd430e855f0c5a424c47e88ff1202211c869883d0aee15d43a3867924fe1d2c258878d116e066c0cf819d13a231f463680ab18e20fbc95240ab884a471430e855f03e61ea410488c10fbe00f405584c511dd22de3168cdf0fea0714478803708de017403f8817117210d445b83ef27e24a9463648b78c5a23e49f88c7103e61ea445b48f9a7e231f245bc209098a2302258c42f084a424c480883d11fa237408881711286070c958859b0336067c0ce8073006e1ac435b86b313a231f4639807f0946205429385530aaa1ffc3278c7718ea12c438385008d970e241d086cb18f2349467b819d26fd1b2e0b89093128623fc0ce90d324fe31b203bc3eb284e2fdc365807716d51e8605c802c80ef337c6748077072a336a39cc7090e0e1b1e48788c280ef08b48498901107a1e840b887390fea1b1c30e88ff21a615d4212884711fa18b40e381c3033216740d0819b033e01cc03b89f325621ac447c8cfd07e222dc21082a691f3471430e855f03e61ea410488c10fbe032c06288ef8e161c1c9e648b78f6e07fc1e682270f8302e447c47a1a76a2b8a39cd093120220f41c481c7034250a42a6933f075a33ba365ccdf04661b2c5bb8c791a064ed441c90ff238a46fc3fa8d248d97424c47e91c521fe337c3658b5716da46fc3fa8b7a8d97044466f9429212605c447f861d1286211c1ca93f118dd1b1e9da8d0687d7509c5fb946319ce337c39c83eb16ee31e4691817128d61d4491e893310764e5c4778cf70f3e213c9758d1087d718742af8cdf0c5a424c47e88ff1202240c8e2884721a623cc464883d12461e845bc8a05140e31ec0b8927f045a0fd40db85770aea33e4576874b0eaa0eb42a6936f0f3e344c0f989370192032c0628435116e22f443888a307d6349c3bc87a90fbe2304363870911a50fae48c83550fba1e1c1c082f307d61e6c3d687f311a61bbc38286b30e5d0fae44d88c107d60efc36582b08f4346c430e946b13162d5c3a8943326262dec8828b6e8f3f0fd43e047398e722ddc6918d0302e2519239cd093120220f439c8d0516f11ce6849890111e623fc8d890d3119e23f48e2861d0abe51b44c4898d16ae2db41168751269e50cc3be8ab1262615dc5bd87910a9a2dbc0bb83f90f7a1adc35a86b303fe0f2c17987390bd21e7c3d0864f116e488239cc7c70e721bb43719438a8db424c47f946ba1a648f2910d221086951a6289855aa8cf1c1c469529986021ef4a1b8787078e4a643f9512d8da644b2a32c395245134169da8d04a8c7339c5fb946316d5349e69392eb1a29518e674919782e218740f691972379518686591bca8bf0e6c8c9545d8e7e1dcaa2dc38d038d51663a3945791e64262a2ac0b3057d4e069c088fca8a710b430653b38ea64ecaa28c68f0ed9511ea23863ea5f74bec8c89092a89f) (ReplayFast.packedGroup 6 0x20d415880a50006002c323818910f9392e18d87231c9e1b2401a8e4b22ae0932725c31b006a0934432881b0e46392c727cea109221c9474f4e4b88d6013415880a5000e01fc67bc11101c1333e31a86391d3a45a41588e75014a001ca9194431d25002e02684eb08a211342b7800b1ca21264750400b8c720ac4052800b02f606f443ec0e102220b9c337c40b046900be33d86730cfa19bc0178035007e3af4275844d0c8e436c76d94f91cb5191e72784991d05106e11d887d10f221844388251049a093c0018035007e19bc32386730cf619dc20d82cd05623a7473f8ea309d6160467b441b9cb23b5a203c5b10b6618dc2da85a3199e3a9c20382c51cc2106c3fd4deb80be548a203c31b2a5e3a9c725885d10e2333c31a8639080e398c74d95211d9a45a4a988e72880f106c31b8639080e1022667c2570bfe17f41e98deb079a0f2c1808ea7058e0b1431b86391cba333c64983dd1cd1333e1f383db199d397631b86391a9a32044fd83df1a7d37ae12b8e5d1d4e0b1c16286371bd635747338deb07be27ec6a74e679bd618e46414deb8c6e18e46f58e6707b239a64fd8c849ccf18dc6f58639192537ae1f283d7199f27ec6b54ca98c6a18dc31c8deb199e0f8c6544deb8c6a18dc1f283e11bd53976753952f063618d431c8ec71c96217443688712a6639748b48e7105d6042a72ece5d0e363a82732c7c50fed397614d82871d2e457c7484e4b84760944126824f006a00fc339867b0cee399c72c82d31cca392c72e95091cd1396672c8e851dba3b3ca84c5812a113b1ea908ec6aa6b017c1364e679dae0b4c73355339d8a0b4c72f55318266042aa91c69b04d9101ea9184068deb1bd4336552f84ae3a2aa96c05f0d3209b2a95c0b90e3154a60f686170411548e2ff85fd2a45549e2e582fcaa4b1704a26552386020f3aa90c6350c6e1c5aa8fc03b0499547631a86392a3702e4a21c069021d0d8e0d383e728860d8aa8cc3291f61545e1a585810691545601a9084a3f71b3435491faaa27443c226804705515446249910e911f0e34447550f88aa14c4281550d8e7e0c52a5cc043025e52e21b8c15f06e20c52a85c6cd0dfd4e663149398aa1312643418047089d541e0ac80b70059528e2e494a2aa0b172417e550380d2527aa80cd4525923552a7fc5cf0d6e4fcaa7ec617239e18faa7dc2bd058202cc17054f9808e1a0c24c844ca9ef40fc7ef8729207953d635b89baa1730e5485c54a58b96529417e54f39246240aa52d4a5120553c63138629224953be23586bca9db005407054eb86a6056c18c54e98026008c0c754e78b96150457154e5843a02dc08254e395ca2ff40658d0a951f1adc54754e189ce1562a6fc01f00424892550caa10a8e15045434aa1951e14cc55053238b824c8aa6ec82d12114f66065812c9fa34f641094fc39fa23f741db8fc2a66f211c99b54db8db20af2a6cd46124b5535e0118194a9ab422441780dea9a7534c1ca838f16f9534e5bf839b1a5153462e2924aa7bf01240ca420f8d524f7a103c2070bc6083aa67c69f0f1553363ee8ab0a9971d4c5dd54c98b9618fa5cccb990c79531e28285df0c7953160b28b9aa987184c31e54c18fa21832a5fc6130a8218f2a5ec103020200b2a5dc04d297302bc07054b781660382a5ac5cd0a9201ec17e91ff26b552ce1228243054552c6027858aa95f013c0298584a95b197c3328714a5974b2c31e54ab8d3a1af4a54c6530e29529e3a39486a93f09e43c286a90fe527fe0d3877d0b960f9c4ff9381a70218fa954c8f3107a527a8c0c5cb0a8e4aa490849f78baa47bc8c0874702ca27daa52c9230e612f4e5e988fea947185431e52898ba61adc03d81cb2512120a9dbc853019618849db54a18ba6071a8bbc5d322ed527e2e9949f213114062f48500a93f4b540e349f78efa27daa4ec6870edd525e8f6949723e1526e0ff8232a93347c48f6815b292f01440c654958bee17e41e65493a5a65012a48d17d04f1523e2ad8b9b0ab15236856948d044e12a430484650a3d52362dc81b50a3e2e7625e802c973717548c0498d8cb61af2417c049009a1612404c091010e00b22f3c0af021101762f384ad095e23c4469805d105d1b9e2e6863e88e314f430a85cd0c5a422c0e3803308e201d423b88f10bce159426684cb0dce234c404898c973318ec2a0854d0a6e2e645cd8ab5241e2e72a45c3f103fe0f2aa44c5a90b721292a43d099232246f2a42c46501fa147aa41c09f09414cf6358933ca90319cc842915304d9202e34684a48d2f198c3b9446d88da1a5c405547f8efa251a3adc75b125d4d0e3089342a8fb509421a532183f64c82a3dc19d118551e637e84f4a8ef23fc8de54758342230a936d26d24b551ce2898558a8e306844a1546f80860382a35c52b28cf12b4282538d8e8e49329b7c5c52719224e9b78893278551963db83caa8c7080418a545b8342067464a53418e860c520d8c1b503614c5629f84ad262a4d02960d2c1113a255c9645429834206745f154278efa1de461f53f184b200b2913c62f244d4ace30e81a125654f3637693918f461f329b7c1a726dd224e8cd8892a6ff1d4c970536f87c24272910c615128d42e60d390b9260927e63be89f8a34f1eec3f949f38aee27cc199515b90c22082872c2d711960b824a3c753128d349e3a987511b8d)))) (q (q (ReplayFast.packedGroup 6 0x33f4a924e8fa5c617b44744e8d83fe18e43db86290c193a1630885c128193a0e256950e9cf728941ea8a189cf310a421585d5290539d6817906706563eb2739ce7314a61d4452b4e738eb21d4c5524e638aaa32a272fc4290cd2195c2eb858523da06243b741d183a216f268dc0a11a35394683c90070e3e41ea692c7130a4934863858a429a3b184ca734d1b885210ac2ec84a49a2f07e43f0c3e50fc234462ce82149a1b53ec16c4d038c6e15a42158c6f8f0e31ba67ec8d9120532a6214842b013a17642504c6f835e16f2601c1b70709300612b82e905512ff680f9031063a3eba5fdca9f152610c45534aef873a5282575c37d04e209cc89c90dd07952ba612b834a95cf1de4a2f48e581f212f428f48c788aa18842e8843102e215d446388e511ba4c523e7c54526651f262c0844e8d971f242f087ce8be331bc6724451a37a471c9644363800618e46358e7515de2ba4088845100062fec0f6836315ce17c430b864111fa43fc3658ea91cc6045410b45f195de2ba408880030c6a18e45fe8d1a86c739d473d8aef1a2e2ba400186350bfe17f431b80a1053e099c2f88d251a3603b43bc890d1a2230041e58d0305e60d8a2f8c00315de345c05085b50c862fec0f68ae90be21b2c65445f19cea39ec57786370006345c05082a90fee0a7c12282670b6a190c2d181e917f607b457486350bfe17f42f892c718022bac1e683cb05e60cfc18483630fb627d4369943c95d7343c6868cfd15d530065778ae90222000c31a8639001634345fec6cb021603b47394bfb95de345c00186370b6a30146038c0117fe02843218c030c2227fc49a8bfd17f53006574863500062bbc60080ed180a14e431b8c072a0a23f487f88dd238a4e748df859d17f624345fec00b17f9345e7288ae8999f18e41194ca98c6a18dc68e8d2115d714e407685cb19525132574c4511cea2bbc3658e5f06363aa47468ccf1cc52b9e31a8ae715d2346c29a8d1895d314e42a48d1695cf18d45758ae90a622b9a72ec6411953474c10b4c6f81da2b825eec5e10bda4812228c45115df1074707445188a23a0a2d9c5d30efa068495d8395126222341af445188a239ec70780031cbe18d42fe85fb0b6a17c42d187db0ed21d9c002822f01c616cc0f480a10086156c22784ec8b67383c73d8e5f000617f42f884510fb61da4002822f0b66030c2ff85b502ca0cfc1c083cb17ba3ae431b863915de31f463883e318dd2bbe31b81ed19fa32a45778d250a72250267ec3e707ca33f2228ce751cf6383c31c8e830faa0d4c0248e5d05520a7c33f95210d461af42288233028e1b2c7548ecd0e4a3b2a228c5b10b4608bc90a8e7908a2128272ec1d71cb93a0e31b87f69cff0d4c3438e7d86921cfc3b64e7b883e383e0018e5f19bd32a631a86371952383a73cc63529c139de039812c947b28f451f866c9ceb108405246cb800618dc31c8c6b19da1b2c1f2800b19b939c619d83ca9cdf092412383ce839b02cc0e643638efe0d8a11ec23d21e939b63098934828b051411b42af8d920aba5eec6370c722ff45ee8c071caa2fea735c83310e939a60fc92dc9ccf01fc730c81b10c9397e20580a49cbb18e40a08232880f101c6624e5b87ca373a324c6490481395e36282b09c9b1c2c60a4335866a0f2a725c3df07ce34fa48dc3e517bd21ee5ef8c1d126a3032005c5ff0bfa475a001c003083a0292001c0a50816000c061831b04ae0ba41d682d72a42002c48d887b1d15246e48d8eac90f7029417480030816095c06182d7075a5484005831b2a3e217c43d8e5710ba21b472591311d4d002e05c800a9c9739bc7368e4b22be0b9c735811f0516393272bce8d1d52547c42f8e5710f602e48988e729cb3044c02c807c9caf18d431c8e8d2a3e217c43d913105ce39cc088811f020e018472b491b9d1e39f4a8f891b226139563bf9328801718d431c951d00160a7a728c6391c9f04441194e4b9cda39e43918e7c9c03454c6f54ccfa2e6547a659c3a3070122f61ef83dd07b2329243ed15b019d218e31c8236881318dc31c840884ef09dc1c1483587ce0f8c65946478c461e8c962441b80b6548a203c3e11c0109be02d826e814b18dc3fd402f88161fea001c0031d8d002e030810e800754bc2038e5f00060b340058e55005e02920a1d153049d00be0a1802e814b101ca978e5f0006002c72a84071cbe000c16686350e3e1c8c017855b093a3b5a005c2cd001600be392871f1da5002e18d8035049a219440d80b3059a002c235802f014a044409a807f0e3e016473d40a58c6a1562017c0350c6a18e406d80a500fe1c7c02b8059005d029601a86350c72046411981bd01021c7c02b802f820e39ea005c63510c6036c2ad4003863654bc2038e5f08360b8c12b82d900162174432886d10e222f440d8003005e19f40208647106a21f423a80a509ce218a052c6350c723a7c3649169056239dc05280072a46510c74a487d8c6a18e421a84c310c621f40888119024a39dc057810700ae01a4a918e9490fb01fc39280071d3e1b2415848638c6a155a41ac0730c6a16c42d184a109ce051c2ac46478c6a3a643649169056202947388e55025e5052017cccf0d923a72001c00b009a13ac344844d1c961c8c001400b86360934017824e80071a2402684eb089a393c3648451063618e442e886310e2) (q (ReplayFast.packedGroup 6 0x10c4aeb48eb96160e3c58c46198c3210c435b88eaabbb0ec4abe55db84ae0d42aecc25705c1575e2e286190ae5575612b82a8aba706b4ab855c9ab7e183297ed5c91a4e372a73ec78925f9202e2ec80a10762095c9e78e7d06a643bc40555d1a1ce07a2ae7c78707fa4ffa475c5cf11d550060d783ab03d141fe1ef877920fe10442c99401115957360d780a10756435aae5d1470949572618d8d270eb23912ae3c7670ec219b2ac1c77903f20f943d4958326ce255c4ac889d11e61e4419083b8ab8b201441055c3873248e2ad9c6b10e8e1e42953c53f254d48de91b8216a5730b6416b86e125714a0e88795b3089923ae2b988eb21a643b44999282ab8320443ca55bf8f7a4fd41e686dd098156f617284168a5f14bc86355bb86022ba2adcc6b71d9d56de7ed82c51f8d56d63a987511a69451e2159146ab671a2416c55b187360e546cb55af8746446aad6c77920fd4ee640f88168f3323cc4648799277211eaad5c25905b54cb60b2932cab531df41c98794a2ff027c448c67f0d79220e1d1825705d655ba17fc39d11e620f44488ecf21322bbc8bf835d06c21cdc0a982fe90d308f402d886885ff0bfc441823cab43568401655a790d613dc17f55a58eca47c2ad1c7650df21f6a375d0ff238a1baa85ec553217933ee2a98cfaab4342d4138808701fa1194038559f85560b5aacec8e111d555163f987b92a89566e1eb8d58ab33007413881b9220e0e1aa08c6512821565e7d2901306463e0a450c8a123b1565632b86690edd564e334876caaa71944aa955918cbe19a43c592baab1f196433086bcab1b195c32f86bcab1731dc35e5137853e44dc1544d258cbe10ac332842d1a49499e2e29266ab1301840825587870a0df43c18316ab0b47143f253cb80a64f2aac1c7790f520f944a95581813e0a9a132c04f04c955fe0b2957d84ae0d4aa75d4eb069555ee0ad8316aaf31e243c1909eaaef4eec04782a8a09736bc6e68e551b41411e23285bc9fcf412c7f38729208d55d638f9040aae702fc160557188c63a6aab7c08704e20a7aab6c243048e0b5aab5c3e71a91134e154943d2ac9133e26785df09a537ce4498df2aad355a41f283e11be555a670c83e71ba9559e3b4931caacb0aa414f86a32151558e1f28d8caac30aacaafc2f30779557612b89faa633124498c555b82b60f2a91fc5c5247d41267f190490e4a40faaacc50d0c191b4634486d10dfd555eaab8ba5072a3692aabc39b071e2ec2aaac6d30dfd554e32d86feaaa31b4c160554f8b4e16a41c0554d872a4932aa5c6530cc61dbaa4ed53d293955260ce839b0ef24932aa3c6530cc61db2aa2c37d070a06cc18b50439fc6410c3919048a7070a849c182a8aa87168c30655418e7e510aa9fc6870d12162aa9ec6550cc61bfaa9dc75328991a2e29594c284cb1a2c13253e181f24f82a9cc2b3079954de88d802caa671b8416e55319b220f946ac5457a8ae252aa97c3950efa23cc448909906ba1d1c179834caa3b1194292551984ce4d8a99cc7792671543e31a845f1d354eee9dd82a8aa13374403d8b16a9ef43248ec54e784c20b82a70cc0104ae4eee9dd80a2a8bf0f949b4544d8b9618fc48088f3107a4e5a9dec4a5277a128a472c45f11c9500e3be9402a69b14f4218934d0c79510e347876ea8831fcc30394378a42149422f855ca82b1a1ca06d50b234e1bfa9fac6370f7a43c41e653cd80f611f298ed31d23e14e763438d0ca63b175498e538380c609e234bc6530d2d4dce1218348a6cb1d642bb53638ba6072c3cb80730d620a9a12fc25f06a54d6e30986e6a69f4a548ff86e6a67f0b94581437f86fe1e4a99cc19d24d545ce1ed83d71bb122f645e9173197546363a38352a0ff0f7c8c685ed23753e3e83f8f8f0ae241da999c7cd265317849fa48d18ea61bb436546eba6ce17b496e46e58dd61b944685323a1fe471410b85ed26cd4c562e9839d0f2d4b161d18257053d4aee21585690b794ade309863aa4f718dc2b386270f624222918c0d301b200b2908c30723af06a40b151c3835a01c28dfc249048a0e0a8dac46300e145ce1eb91729673129c25089c18d0644924dac5450a8214b459c4085938227140164083936e26d401640018106000404247938f2616443cc49d986a60d2439f831893af275c4ec802ca347154c9b1519b8f0e1e0418a4b778c322dda8b9c3d507b232c28adc6172701438e87194f6a2af187c9e6513f83f246d2898c621256d22fe0d088bea1eb174c9b9507b8b92484274bc5f51d2d41e62e5933ea03f172493d4c01875a300241ac3dd10693ebe30893229dbb0cb4a8c4edb8baa4e0a76bc5c1269d3b4e1fe94369d9f174c95d48d78ba64d6a0aac56502a9158e2b188d68967109c25948a7884e229a3e4c68d0f913b363ce91c09d970e848e14ec787f65102128c23b04a13af63a086630cba1c543a187f29d73170430893389a270d1c689443d8baa10f2756c7a907b24d9a754c30923953a9e17983bd05560b72751c393231d3a862e28e8e9d0b05e47424d178f3a0f7c8d1489f8772227c44e919b12ae345a74fc859042d2e76291852108ca2e7274ec63b0a8e240c491873495d70c0412f825d15d53a6e2b3913e9d33183474bc0bb26c93a563c392309d2706bc05086429d230194244846891ab12b446a4e7d9cfa0d4a67ec54309a6) (ReplayFast.packedGroup 6 0x3b442d8504843303b429c82190c820f4c47e87f321fe237438293beac23584448456f782ca24bab7ac5492a09086629c8641043223f2900d20105f9344687f91c50fc61f942f68d10ade723f432056f1a3a61902689d4530c1a12e425b911c84cb344c13287daad4b0c2c1c0551d885a10a427a4f5d8f3a1f32790cf21023e3d72859c56d0ad60c5241cc839107a43fc48090b2a7db12d4a8e52dd8a8e5a9212fc3ad04bd42ce37385e325b92f762e6819d07ce1dfc9c08bdd0bc642ca9a7c5cd269d482630a92090a9a4fb44ad55b188be153c25353278042009c21581050a3d086646e90ff01da086410b859b264d4d962e59364a9130284a444b97ab622e5c1c78ba8abef473417e46eb97ba06742e587790dd657dab60c3b12d8147261d880a106a6435c12e91c891cb154c47254898bb252240f456af8b965abab77c25706915bb61d182a8add7095c67656e98c2a491a37bc6f728455b9e2a68afeadcb57346b754538ad2514ab71c78723e611042d4966523f15b860eb82a6a8a351441a44e07ab9a381ab6fc54d05f939de0618e76ab0b561447e56dd8a8e153459556db8d4e1c52b6cc6b70e5d5b5e2d0856d2da200b2b6ac4f509e212d42ad56d38cae19a43b956d181165002b67c56b0ee55b3618591d6a6e709249b956cb811a435ab64c6fd0fb55b1e3ac9402a6cb18449b256c5833a2bbab61d0c90f9915ce3088572acc30f5cb3043198ada15ac18c55fd896a57f429256c18142435ab5fc07303d1494e31a9252a78f14e407688dd21fe17b42f493c6ad7b110c2c253c181da4f029c6cb9b23de05949c656138b961adc6f985471202584c90e56b788420aa29d5c42f27554efeb5b8539277d5ae607696b8aa3354641af56bb82323d7a921c07b24854dae382936aad734efcb5bc59b0a0d5ad6358942ca45f48bc3c856b38ea21e42b58c4b50a9e4feab57c39b25295ab629c86130c7a23f487f88dd095a5aae07693c6a98f215c87f88e111fa531ab54c30b02c5592e30b964b0c795a9e93b87fa9d3b1adc74e540b8c2e502ca94522da45a15dab52c5371c395a8e3ac8618a41b16bc0d6920c8c9b193484956a18f2a1d1cb2191f0ad3f1e5c3c8832d04155a760b88576a56b067495a563f8dfa036cb1f569b8e0a1adc2a3872f0dc21f6a95ac39b25695a660b2912aad2f05c49f1538b8c52155404f91ef08721d7c25186b9271650f2b4ad1f10b16175488756938c2205cc3ac944cad231a24892568fa376598c208568d809e0652b45c86d04d95a2633b824ead0f0e745bf47c980a21f22b42c27100e15a0e84f9681a4620b72b3fc5470b9e189c90e567b8a8e59ea70ccc39086230d26f9c54705f9373670c8df31b9959f64ff8b44acf723f4a8252d78d6e4b5ab3cc16523d159de2c2932b23e159d622a950511fa23749e25407a80e22c2a04c77912a61e5c2f0940892a71de44a956178c52036c37e9616a42305fc9085673929234dab38c165126d59be0d383db043159b62ec818700a959ae94891f0acd306bc3c383fd2cca4ffc31b87b70ace189c2eb8d030b7a44e435384690a2a1832b33c3df24f159961248245070d598e4558847250959861ed8d3cacbf4284b2ed1d311f545ce1ef9172acb753cc399565990a21042b10cd7b108e5882b2bc75f27a1595613891b4aca7039c85f5651a8461fcab27c249048e0f1a9adc90126b5495e3b49256aacf189cab3564dabea592e47f9649908e23e2b23d48522715916344868723d9590e0b288f8ac831d4ca0148e38092063a42dc8e310b6084ab1fc25705d60b82b1ec6250c19492692487ccac771d1c2c4563987c24812b1bd461131538d62a385371c6958d649d91eb2bfd58ce35b8792ac631d44970516580d64592b17c763270d481630a9204a69f18549a7445d8b8a11729d5c61f275558b635b8b4aac57104c957820cac5300d41295627834e352a908c2012421589620587f8ac47082c9578412ac431884105561f87ae53f26c2cd8501da2c0a44fc1f9113d587630d961b8ea247628d0c5c50ea2468241bc153106d58663b584410b15585e25a855109e558563398252ac27059450356119166104ab07c2e50825583615983ce906f20dc442560b87463a52b04c7052b9d581e1ed8c0aac0b0bfc42a560380d20412b00c82f01c1015621f90e7105e52bc02a485990b20852999c6ed0c46032c2a2820d1096213c46c895126654f9629493e4a25305ec8948240abef23f4afb90b2abff172cafa523f8c3648faafec5ab0c1920464088792abf7186c8ec55f982ca239aafbc5e30c7d57d630a863eabe71854571c5cb15c549f693e893ca45305cc91455f18e2a4ffa9cac593272957be31b8787035e4ffcaf6c50f0b7945ae2c2916b23e157ae37695ad8c3e1f342f484caa6374924106507f85ca2bca3d3c2e515651e66a08954b0e291d5e264847a8e9b1adc2e788f30f3216649094695908e22acade41758c4207b41cc877907be41fcad690a723761d343ab81a3034a22a445588ad0f4e471442388f30fca082c10687970d2a05d498d46198a7e1862af4c6b71a5d4c6e063931a929317143ac8948a743032c9d09130a3cf479c57755e7981257960b88b7c929307b44a455e388161ff25c9c39307320e745c955e18eb234e2aefc3d7214d23be2e5839311dd396e1f38e5aabaf))) (q (ReplayFast.packedGroup 6 0x151c39a892723d637ca0e3c1a1072a071a8dcc391237146ee3bc839d237557de1cb85cd2bee10420c9c1cf02ae064aa24d4490fe549b60b7839724d95cb68739676aa7f035c06e802ca873593c3de8787079a446c89c5135884a50e2810d13511e93ec6a9f858b23e213ac2ea93ac9c031fc438b460b897e1b7c30580c084a73804129432f865e3ddc7d883271f450cbe1978f81064a3e32197c32f06464082b95c15302f51cde39b8240ae3f00dcb8f807e84db09b400382b0ab3b06dc689860b044d2de61c8921896ef0e445bc450396ee5674281535d80c2179a06ac09d0bb2189421c8b9b0aaa59b42508181228e03549ae572988c21292b93c33f210d1dbe340876eae4b12ec2925723803a008c084572182b2081262cc6110c26185c62c4a778c264b2a4f1ca7714ca2aa452a91b713c55c7e7308250ae3b0b643ed90bb0f6a0b02965c5cb25955c6e30b9529108e23fc320461f8c3e2f4a7e8c1ed0b96185c7e855f38ea657cab25c5cb2c955c666ac8d37236e363ab8bc5cb269539760f68e5c97a712b429586ed17a61902b8ad1c929bb537409457138f7a494c25a85ad09e6144c9ff5711a1964baab87c5cb0d6e18ec8c8d1910f215c362b6856703295c2e27784f523f61fcc3fb53378e7e0c4a45cc61f01964cdc4c5467180b200c4089807e886b19c411e8435117221aab84c0b905815c1e03080a300260422ae4c3ff03fe1ef431b95c8ae0b164c2cd8480ae0707fc3de91f722060f32b80d49f2a0606d411345d1ac161fe20dfc5d10b3606fc24052718bae49c202ac5d500a95bfe3ee87faad9b0fbcb5c8301078e0df41a4834b04e609c4931876b0ec60ae433656b987de2baab55cce900bb336c02e8c6aad4340847d8831d2065511ea9391c71d59141e46e91c50a0d51068649312a7d71474290846502094efe05380d0a75745f4a0e53858efe0d82910c16f127d474e46e90ff2d5545862a79160a393184c2a18640a31318bc30993ea9d1746247564e1f82b20632689c7870fe5141e28385050b324e124f5c30b06ce00b412c82a2917723f48e28ead12021de40d083dd05fd177e29c885711fa4efc2ef474f82225b742a58e1e8dcb0b9448289688be34b1c66e44718b96488202ec05d1176224c66e405d93fe33b402e846d8fea33aa02eccd917ee1df4aff88ff21a611b45b58395247a339c02e85d52302338202ecbf72bfe23fc8698cd908da2dac91e8ce7120220f40d3839529420594a43874f0e921d1c46b88f31d9e3b5c66e89ff19da0fcc46788fd111a185c2e5877d13d227b495491f30b124904671842f05e60d7c34c823d08e221ac02e86e50a82132a236cbf7034e07b4aff88fd21fe084c0738ed719ba27fc67683f3120223cc47f91b1119e27bc4f59211075e11b467385d70312344c3a38ea923e20d4c8f98589292a1a4488796c1239208bc2dd82b90be25104387866c9a2706242eb85cb0efa1e4435886b719c22e6c0508ce3045e4ef4474c541275522ee2e591d311d233acaff875324be24043ce88f319da500c45d48e997ee474c5b588e9063607b430b85cb13de27ac3db87f519da1de48ad863f0c9a336c47f890119ce06bc1d4884711e6159c2eb86272d3e511c1178ae12d42059419491450b0a47c40f495cd2da2011c346875f1a0e4cac89c8e8b1a255a8635885d70b962fdc30b87f519da18fc47f884711fa237487f81ed24aa338c35b854d19c24f04050843919ca117c2525447a3a62dac5fb87f519da172c30b863f120223cc3bc88ff108e193467386270bae5a828e9cbf7234306740064ed7a786474caff48e9837a08ac6358bf70c2e23a466e83ef07e6336c4ff8cec91d3172c49a8ced2342511c66d48bba342336a319c617125111b645d8cdb0efa069c3a881ed0c6617142af89e913da08bc5708ce921263b5c9a188fd120205ac0bb90ff11e223cc109879101da03a4075846c91771d443e285c50ade06f41d481af234233b43bc879d117623a466e8cd907de0c041c0878319d24d0c0b29451a8a20d32b26c7f519d94a1e30b863ea3432fdc67491a119b21fd46758753250e4b8466e528796d64a1c67483f70fea33ac2e591a119b2188c1d48787035e0e1431b89ef13d608ac3de8c6b0c9a57d467388ff0ace175c8d885bd03d208bc468806f15c2338c10c8625012a339489c9252a50f2dac3fa8ceb02ca33a42e5822b2c9a31aa8d0c3f716d60ea48c387f519d60c0466e8bf703e64a1c0b281892342339a943cce90b9608bc97095f515c21d1c3a888ff19ce211c2eb898b23e64a1aab9c751233d531e0b29323838211f2470c1f907ae085a42dc3df2645215e46e90ff2d71163e42b94c711c2163c28345df8c820bf42ef885aa7a318543205173883e0eca45ed17311793a5e3048e9698e71704639514584025b322b9c5c10ae51b463c193d089b7136c3684b778b862dda8a1c6dd2ae517961b783c122864514160405d8bca01729fbc5cf27ed4aa61ca92a8a40f174490353d38a764f4a8efc11b23bd48762e7921c95d7090c57554d58ace5352944c54b25114d562e19354a72f174c9cb4d178c2a345a4fbc39513ed4fce2e793f2918f14b446356fd896e1b7aa7bc61529ee57d2b7dc6152d851f860fc91c521fe1ea43f04d1187be1c2c68856f98d5245ea42dc59310b54efe2f1864090b7) (q (ReplayFast.packedGroup 6 0x5dd63148a3e93eb10a42168a6b14c252ec4fa5461a8c24b6aba3c62325d6213c4a891d8a57f5f5c8f640df945628943fe80df0c4e10a495f85d7242a16148f681650e8e5d1c2e585372eea56a4bec86b714be5f44a238a92afb356a43c9879107321de452c97d114915dd600c802b004e008449889331276471444491eb1d5a23ec4e789b32fa2244c04157478ffa037c3138429257e175c8f687470b0a059490a8a25151e29543fd83992fa21e4c53289331112244a95fca250ffa037c51d8a2b0b9614dc17e8a2b0a6e23fc423855702ca4afc5508986a57f189c1ce961313762a8630b91e88aaf240431384290b161d1c3b48aa1073a4874480883d11e6189cbba855713752a8631384290b161da44cd8995073259fa2abc16f2fb1037e06f8aa10aae563451384290d6e41d451484311465037e3fe80df0c5210a42169747257e13d206fc6290852006421680270ab6037aba3c6fd13dd59d629b95251202232447f88cf0c22172422a84ad08625d1cb3a57d9873a2954b098a4eafaf1da40c650c7919e431abeac6251cbd5f4e0f99130afa315a421597cf8bae1232be6c6270b095a860b8923eab3b1004ace534d8d621adc68d8a7e81bf13bc27686fd01bd4ab629d85cf0d6e115495651898b824d32298c53112f50c8619096a08b1b14dc54f8aad2f9a273c0f9918922ae163486448c7939e2a9c4638a92a2231e8c311898b25d61f3401c80a901a2444472b57cd8f521e8c55647e387b21ea438587e2a503174c90c928116ed5f2e3db97c6abf711743a88933236257eabe4c5d70b095f1e31c81ff28a55f16a5695ceaeef172cbbb57ab8bae5eaa95dc639036e4aea9dbc1ed276e507abe1c6030bfa16f296cc5c925b15376a6e863caf83200c452526f8ba60e6c93757bf8c4e47b2bdec7870ff558a61959628a7f346f40b793f8ab13088cac457bb89c20382b59d53d1a191b1e22a84570d8d4f4e2e186b72d654ab69e992aca3ff06841ca94a123fe53228e3c7a926ce471ca64488f9a92223c6c8554d83421dfcaa6488f971a34dc4478c18af733af418a43eb853e0fac15457b78c52494abdad1bd16d522561f1877f112a4b22bd9c6b712a55dce0b797728a031154299870b0a024df2bd8c16f0c3a5d4abd7c0e721494e1e3b09386913f1ea444f5239873a48e28eac60909d9225644a81a105ea4752bd6c783061a0e029d2c6e127495e8ebd191c8a197032c8e490cb040d5eae0c48588a5330fcc94c57a98c7e164c8d757a787b23a2a683d4af1a0d5e9630e9274a757448c9d557a3a19644c21e4c3c907a15c9e39f9726a43f0e440d092db23ca487abd0c2ef2b015e7e04d8236af3b084c47e85930c795e6e2aa84f2af33137ca1057978b9a22fabcac17326c949be0f6819d24dd33e60f68cf8a4571644915531989c24c62bc9c68327595e46436823caf1f175c8f6578d808e5082bc5cac50ea62b4abc4c39711855e1e05082a4a55306849545425a84a0942bc2c069021152c602994b0af0708e411b81ab26f15e060d885bcaeff0ea43c38384a4330e4c90c4503895a140a9c3c7b3270d5df60b88574aef756148de577980b2067c0e257778ea24d0a46dc8db0f9954ee311816f2a755a7630e969caeeb0e749ca8aeeaee7105c94081c2aee31d7c3db908707955dbe02180a32edb006c070576b885e4e3a9acc61d02e2082229ac53526b114be31080cb0a5d11f623e8165038607143c781beaed3189c3064d1783da345aafec6292bf95d9e04a81e8aecb10bc0b2938eaec70f1c1e682012a195d8637e82dcaebf059492a575da9ba1902b5fc41702560e24b5f409784ae025abadc83102f55d6636b84c09673156459c53dd8c521bf49ee54bb8c5251e2880c4e129753ede28987169e970924122837c91eb07fc3de83ff079909b634d86c904d90b4e1698fb7059e3d2a169c2d305a23caa325c86d10e2440432588f49ee73dcc7b684771de11f963bc87e49dcf00dc77357578cfe1bfabaac625087213b2a18c0cb286224da967d2cf0c7d4a3eb5c928eaea71d641cd9266a39f473c8de575182260712ba7c0b101c15d3600f8025021131be6698c6eae97092412383d0ae9315ac18b574789961c6c23d5661949a0e3c52e4c6f98de32827fec0bb0211334e3a9875919a53feeb308c8107aa320a7fccff91ffa1c6c7fd5651a3f25942637c7511939123631b8c6e80cb12340328468ac5319ecb1455e1ab6a57846c557459a9e32141f08d3eadb70edc1ad8d3caab316f436a96daa41b06a49064225844a5562ba1c54b0d6e401aba0c2e50829103e1ea840eae7f5cfc84ad09520b21c6c82d573fa0ba41843939064a5cf082492a80c5096548fe3a8931325ce48fa977d3391ab10c969778f8286430c94190832b1f450c967d2832520255cf676e92efa5de40ca04bc2e918020a84031c063293d023604680972a7300b489c9538a31f0e2c8c752a38c3a4a8a085c51b02155cee0f281d50b7909be01a826f22a64212b9cd7391f6e19d47d957398cfa19dc83b57378ef25c3aacfc2b3005955de01686b12aed530e0f9898b0776030cacf50c9a192530ab9ac19503d15cce3d190aeae630e2c208572fa62605941798747069d4d4e9a9866cad1f1dfc1ee968e96f318542e6940716f111c63be847091431e8c45053478b964d1c75649278b92) (ReplayFast.packedGroup 6 0x26924ccca9514fe28ac3bc85cb0c7200640158027004218ac4cc8aef137a0214345890111e64304ac889b703565b1c45d8986a1833b1c4d9839923252bbe51988fb11fe434c93f8901107a2bbc7638a1095df18e4ac8819903562bbc4c949998b9618e454089b915061a2c47f890121a620f493f8a4d1d8e56440cc81ab15de266254aca7f085a15a474687f8950f426486081c694ff1ff43de97c70b9610b42b48e8d0c4e29fc54089bd152a23ec47f890121a623cc41e927f14a23b1c530877d07264ed483d8797133a3a2c5434a7f8f7a0ffc0ff86650cbe29fc38a944895df05c49da8aef14b92a2654489bb14be4ed44cd4a7f9456172c3458909105a240441e88fd11ba14ac3de97c70c4e10b42b48e8d01ce3a0ca33870523ee4e8c2d3927514fe2a244dd8a5f276a42944cd822912f549d6214842b24ea04f409b84a0a4eb15649eb8238a3fb0c041d0945096ef07b410b4aab8a56184c2c885990c7a4f249014a91813a435a53bc3cb12260c5252bc0df1441280e0f68a330b1a264a4feca25135e286485085372de127960b88b76935747f447f48578ab23c922c7c61703da14e4076858f10ae5e724c7c0270042244e08492608d2b059486540df81be26ba207c019085608cc0db8e9b2b1a4eea06fca3b01be185c51585cb0a6e18f447e91c5257e103c3fa8a428b1b185c93a440f881e28ec30b8a2b01be172c29b863d11fe46c4423858d0d2a1e8cb7493130ea21f345008a530dc2262c061955c8d2b185c0f989a324ea2a922c6ca2b1476037c20786170b9614dc31e88ff2362163434a915713fa26741748a028d2b195c332858d0dfe185c2e585370c7a23fc42381f313462a7492d8a57041a44c4061898319d60bb4aec458d8c2e172c29b863d11fe211c0f9858d1346082c31286170b9614dc31e8901119229dc54886b725b20704b09458d8c4a185c2e5863d11fe46c40f987a3155627943e6898f12ca1b8406d951c881f28ac51d86170b9614dc31e88fd238a4afc47f91b1274a103c556858d26265f5434a440fa74a28ec30b8a2b01be172c29b863d11fa43fc2b4842b081e130cbea94ad0bb212344d593c30456244a4d5c9ab14d552b651580df147614dc9d2840f045e5f54ac6855b20b21adc54896311511103e9d28a3b0c2e28ac06f85cb0a6e18f447f91b1108e08bc2ac93d703e6103c72f94ad22622a74b188a94a95b260c8ab897c881f18acbe885d70c2e07cc214820b02ca162420787470efa4b84b878a90a7af1764214842b014212829d2c0df0fea28ec51586170b9614dc31e88fd238a290c95fc7a927252aae8de8aab11fd492e0b287472e8d398e33286690cbe195c51e470189da13bc06d87009557188c214842d108e46c410693a50f992a6e53093b5152929de0b2817117362a92501c61711fe211c92d91b1153a29443d1898b0f9a030c37095d913f9279630b85cb0c7a23fc8d88847085210b43d188b9131626743e680c30c4a4f5a4efc5d513af189c214801900564afc2c249abac62298a489c9df13ca5f54b1889e08d2b2a9c3a88aac881f10a42c285890c4e1d1c9708a6a81bf037c5128a2b003215a4015842b004e00842078a3b0d2a14dc48980831356261c2ec848d288e273a4d5c019005628ac51280df081e28ec34a8027004214dc48980830b9610ac17e944711fa23fc4e790ff236218dc3c391e3135206dc74d80850c22586c4e587b12959244e2e5877d07260f54489898703420bf4afb88fd120224244d9888d11e620f445983611d9e235c20a82670d6201cc17189ab1393095c151491387261df4214842b0bb2027473184a5137a1ac453b46958b9600640158027004207cc47d861711fa23fc48490ff108e22cc105921902ca1a5492592db1226265c52482292d82275c0cc91ae9227185c0f988fb11fe211c10581651326176404e94008d2b28cc30b81f311f623fc423820b02ca10a42ea85850b12189c3a392e1147d103e06f8a25081e244c4bf89c90c3a07cc2e28429085a0b9434a97a713422aac2ec8d0314ca1df41c983d52b8258ac3a880c301962aa454d94bb1405570e3be839307aa570234ac39d0d2a4b6aa3cc3d52c553a2e3588d1a9227103c55187fd01be289420780190baa10a43138585005647b43b4818d0e8e05947458aab0ad210ac246891314ca222445592189d170f64ae18e8b05ca25ba489c5690856123452a891314c9103e06f8a25145610a4207977511f6185c47f884723d20594bec94790baa5f32a3cd7d90f8a07cc30b88fb11fe211c106890911664d1c57f9479073a56f2becc61711f623fc42391e902ca46c451981f3085217545cd85890e8e4c4c4c1913115395dd62e589c512ce175429b96df288e23fc48089cf236223ccbba89cb22ae18548ec874723de26f2bbac5cb085200642b4802b0856009c01086270b0a47b43a387692b5206342468082881f289406f8a2b003200ac01380210c225dd44b3853705ca4d1c32089cf11fe24248d888b32c36272c3d897d901060e4c20757d98f0e28ac3088219135252b6a5693a2aeeb18442b4842b03e623ec9a3963111fe242442388b325b6083490c947912ca2614beb8972a8f3030c47d8909116648642b4842b019627d4bec89ef28f235fcbeb899ca8f310a4216977528f15f662b4842b155a268cbebc5d90919))))) (q (q (q (ReplayFast.packedGroup 6 0x26bc0f68e632162290a297ca57010601d427f8a6508b614bc19b44ff875e199433480270cae0fbc45b83011cbe0f1c3b684cb86022ba415f445b80ea08bc4d78a3b11f6240447988fd21fe185c2e58a570f7a01d419b81ed0106084451580270042041c22d84cb0c9a13fc4c18aff2c825f444b944ff91f623f487f861703da03b410c942f01be1e1c0d38a6a899725bc10c942f0f0e069c524445b91f6240447988ff236223f487f86170b961ef40f6927708b6163cb568219285e4f1c3bb81a714d6298491797d50ea2298a22dc5cb0852260c4b9877d08b65c3c3c88e8b12f5116e3a387512f562bfa06fc31b0ea656547b54075866e26bc04180190cd200ac32b80750eda063c22d841f06a6095c06f445b98f639cc22d84cb15462a94529861727f1132e4d292b514a9116e4d0899f0c9a2652211c25721dd037e03a80798816001203ac337042208cc52b84cb08b60fcc33280830852009c32f8657004201d435e85d51cf2027c20f82ef0aaa051c37f95d925320afc1f59495068d01d6214842b00ea175473c814b094901d652b845b07e61f740888337135e102c04180df145613f442b84ff0f0e28ec29b88fb1202232447e86170b9607b431784230a624b2c03a81a7072a5c5c4cd895f01e203bc22a847b090223c401b807d0aca45c203ac8dd21fe18bc2118a5f14d6265c4b084550902067490288f1213601e403a83e90aca03bcbe0453191f6240441e88fd21fe185c2e584230b3a1df43c69717283e0fa44cb896121164a5407880ef114a00cc280c167100513fe4d7808314ae215c3bb8a3b0b96464447d44fd8d6e289a265ca5708b60fcc04189c50b4e215a22dc7f7010728ec26587c514ae0cdc10880df145618bc21185cb046a14043fd853705fa23f447f89011206434c47989230106258c4dc81ed0c2e14c452e877d034e5c5c9a692cb0f22598490a8a830abe1d543a588f108b613fc27e872f118a1b0448787ae8a6349dcbe88a4d24fe2a0a041c33714ae132c3fd80190056009c01088ef0a625f140414531866e132c51587fb0c2e27f4be28a568a03132c19b85cb145614dc17e88fd1a222892265ca3b0cca197c52b87f50e220cdc51585cb0996264c117853705fa23f487f88dd0a02261469085de8a0314dc9e0896c8997172c3fa81bd033a14c44eb89df09964a1c00688fd120223748e288f30a02296454986b71d963b3c538450193fe140452f8ecb149d132eac6862f29ea273c4dd870b0ef211542658ed90b3d14c64d781bd0b964a1c47f8847140514be50c89ff14850cde19b8a3a8997237c4ac8500866f2754265822b01be288429785cb145610b42b4802700420fc411683370a620bf447e8901107a04249309379151206642dd891310ae3a343fa8a9f118e264a489c4550b9618bc3bc88f10abe28ca298c5390a610cde11680270042244c210892b045a0fc40ff852f0c7210a4013802102124de42d489c512fa0cdc8f685850e8e2bbc4c94337885200ac920898722aa0cdc2c449878042006405183ea92fb0d1c2fb92411ce20cf42c44347a3da0d1c2c248578cca197caf887f68a5f08b44de8a5707e207fc334802b004e008429788571ce61edc53b485792561a562ea89c48a5f14bc4de874714ae172c5158429003200ac0138021131e1a542ea91ef0b1247b40b2860f10ae18f448088f3107a25f45438a95010525f62e581c712e5215e29c852b12f91a56515853714ae14bc4de80190056009c0108695010a172c17e8901107a263c214842d0ad21d444db89cb072a071c7468571083e156481d469594ae263c29789bd003200ac8de818f120220f434a8aff276a25ca34ad1bd120220f4479898f0d2a215c5318ecf11ae1ac40398c011401215e3a893b514d51a564c7842d0ad23a3454d8019004e038406585591e4a107c0b88f3f072a298a297c9bd14ae28ac00c842d0ad200ac01389650a721a544cf87512a4a268c47f8e8d119e2674070818f130e14bc065857110ad1a563a384290baa47bc2c489870d2a26724deca57137a24ac2ea89c5132624ac2ea83f103fe172c31c8a2b085200640158027004208b44c78aa715de2e6c2c2860f0c7e24044799099010629ac4b98a6101962f4a577c165067e0d141a383c707961ef4ac8819915de26dcaa689ce95df172c01391bd290e240453888f3107a1de40e2879116ae01cc8ee4aa78baa172c21480190056009c01091ef0b1247b40b2860f0c7e24044799099010625cc54ad0cb14c12716214801900560634aca8588937b295c4c9822d138a263c4de4a7f82de51324e2c5cb134a424c480898f11e642644db49bd94c6521c4e249a582e24d0a265c4cb13a926669ea820c8997295c53f84cb0ff224ae31397ca8997132cbe3879b2f9628fcab98a32899729fc3fc8a25085a15a474689990c1e29fc51584cb14521de42e58a2b003200ac01380210d1623f446e892b143249840738e83134a430404249a59d8e26944c98a332f6228424d2c5d9144d24ae51585cb0d162424459892a899710b42b48e8d0b962a9c54f89cf095a14ac34588fd11fe240446e88cf21a623cc41e927f14b23b1c538877d07264ed43cb89a50bb22fec54984cb0e364f924ccca7f0b9618e45158a9513322a9c54f868b11fe2404869883d0c56273c93f8a591d8e564453881ab276a) (ReplayFast.packedGroup 6 0x197c3328075085a10ac2078713134204f428e440f9476289c2a3834713aa028c03a842d0856103c2a8851f135e039c7e8819d045e264a207ca27014601d4216842b0fea103c28e813d0a49103e3828a3b14524adc48189230a8e28fc37696d8868f08b4051c4fd081e197c32b8a3b068e289c42b890111e6028c52189ef0d7a1de4909822b071200644c9839b131e2842051c40f09fa197c32b83470d7a27bc4d78a3b0fea28fc00c80210456264c051953b18022842207c65f0cae28ec4b684fd068e289c42b89031246240441e88c911e6153403a842d0856009c0108105118e14944d0855d0e0a1fd451f840f0d7a1adc39987cf14c25f544c947cf8d6e28fc334865714661db43a8935502323dd2207ca3b12da215c2158075085a008401381050a4a1c1448189230a9a5b621a3c4fd0cae01d4216842b004e00841a381050a4a268485f89d714510d1e4b684fd1476153432b8075085a10ac3e78347081e28a407385251342275e3fa8a3f2a161bb452f47cf8c82185c4d7440f91fe434c27e89ef14760064015840f0bb217544c98a33083e5e545088257135e063c8c689a2881f28ec2e583471452184c484882d120223cc47f88cf12da27bc27e854d08520064015842b004e26bc07080cb024e01cc25286b1081e1fd4521877925961e441c487470456264c4eb839b031e55f4508440f9452199432b8a3f0dfe1bb4aae932924be28421a3c901107a23cc47f90d309fa1f3c1718a3b0cbe199403a86350852153cb588713135e1fd451f93d70b96264c91e953b1466284420f85d5150e18941a38a190fda103a3e7c4fd147625b42a680750852549c4848903105a248c4d78a3d0fea28fc3e780e70252030c0658a290a9e5ac49b584f0947b01d4332865f0e262684b5880e7214628a23e7c075085a10ac29290bf0e0a1f3c51444fd947625b451289af0c2e13f45138a3d13260e7437244fd947625b42a695271206248c27e8a2114b201d4216842b0d6e1ccc3828a6b0a3928f627e8a2114d64f5a27eca3b12da29642a68075085210b421595271212240c416892309fa28cc538851f0a3a039c382812b0e6601cc35886b70946289a27ec65f0cae19943348a3b12da153451295271206248c48488b311fe46c4a238a4314b21844b0d8a3d0f622894209841707a639ec1eb839d0f0e344c4ea899325761c142ec84fd0e6529c65128a3b0a4e511c5219527121222cc52c8413082e39ec1ce97d1132529ae3fe8527147625b45129527121220b42168569004e00844d78a6b1342039c08290a51d1a28a2535c7b70a4e28eca9389031246296403a842d0856009c0108a6b2f8e2994082854f0a4a289c382923a94d701d44d78527147625b451295271206248c484882d120220f447f90d314b210b421585f90c4e18a45198a290aba49fc85293d91422477c76986b11432346c9da899294cb28ec51485410c2601d431a89af0fea28943208903124623fc42388fd21fe1edc21685690c1a5f1c0f589d5214227bc50c95cf0e0a295c37090bb14ca29ac898896c94d71fd403a80190042154c11a966924ee5b4a532c3fd00ea10b4215851f118e0bac098823505ba0eac1e2918694af01d4214872f0e625b643588a5719f6289a380c075085a10ac28f80ff13aa197c32b86651476147438980e7085228fc38089af0bf2189451985c11d1e4d2c50881a71da62862531c0750aa21bb45144a618a4e174c03a86ed1452153c312930b144d297e382896d1476153432b86690c2a297c481892313de23fc8d887c508520064015842b0fd21cc43978a590d622984b6c8a271a36298c24f85d50eda28cc0c78f8e94c701d42a78a630032009c31580e10baa55744e24a63af8e08ca530ca3b0c2a4e445104a5f8c8228ea52cca2514af0b944b64a53885241a421680750856147c8d18a2708ee052c7884135815e04d42899784949b3fecba2443587fe5c0a01bc037086922e62a188b89493172ca0445df8082177a515c0311cb126962e089a4838f174c0e34a0381725622500c1af2efd27f62e3977c88e30e3c23849cb8cee452a4dec613231110de33e843693770b2c89649b980e63b9a4dbc1352201268e2e3969c8edf1cec3b748c7885a231a3d7c7bf0f5d1c460dc87109343349403a499f8c023a5a4cdc4292dc5265e2e79242932b0684a97498f85d253824c3cf4b223926162fa95be92ff151c90e497d8ad25b5a4bdc53b278125be2e2922c92c70ff4af7496187462baa4afc61319f925362e993b29227080c9fa48d98b8a5b1a463d32700e9215e2e48df28f5f1e0cb2b4711811e59521efc3df1cb510de02084368da30a840f082a2815702ac9e146c18a865c52322c6210c8a17ac2f492492261191631080cb09a24e8446c85ed129a1f32317c7bf0da1177e33e947d04a1167e33b90848b1f1894b5e45658cee5452298d0850c8a54d2297c8251039116e0db9586866f185c72e410785ea0f840fc81a7071a488467c85e1245503b630e80c902ee0822041c25707620a7a03ac08300ea1ff206fc211046901d603a822f010614bc22d8075135e0cdc1088a2b004e00840838531155225fc52a80ed01bd14c647d88fd0a6215944c1926512dd15960f688fb11fa172cb5693c71422193492f8a9d2faa2a92298caad14b226149e3925e8a5f14bc041845b066e)) (q (ReplayFast.packedGroup 6 0xef40688a5f0e6d326e0f986230f3617dc64f85d32d422b5c8cf95ff193a326c3a388ff120247bc42388c9107a32641058e438a8e531cb094e3f955a08ca71cc1f30c464c6c9894dc5864a55ec1904cd380224e6a668d37f171931be423929093e705e44f9437f86fe4c4a556c1c31a3623b45568aa4962315346374ad78a8243248ab4aad8f362b5c92f8ad7155a08bc2fb87b90f6233445518771282e2bfc2a2854b0a7638fc71c8b111c852b5e556822f04562b5c58985450a9614ec6e08dbb1b8a2c463f496b095af180c2a3854d0a6e2b5c5868b111dae176422f848d160d31be3118641153e23fa556c5f70f621ee41158c6f19a61ef469b964b02ca2ab2669c7b90f6217dc6688aa30ee2505c9bf8d8899a3188c0b2884f25d531be0f986230bee31bc0b281db25d6213c72c4c6f95461dc46688c9f18de4b82668ccd31f1a05e49bf8cd09cb31e6c64f9527233e23fc54f8c6e9ca721348984e45a2ae4442717c5c125c537ce13983849bdb2a7ca3b4da782f205bc5df4d2180264dda4a8c1af27560e1a197c32f0641213e4278951248d2a6e230973a91db070c54d87bd0f3623b46d3925f1bf923b63de8d2b0386346c31187b90f621ef43cd85f71a4237b41158cb70ea607b43e5894f109a23b493f8e1125222a8a6f6cd210c461ef43cd87530f96253c4a5884111e62ee40b793969a431e6c92f4d1b9a42346a692c5cb0ea658d4a014d219812070c9bf8c18865f07641974d1b8f7a3032688c173189d2fee0db83f70f0e107c1c04b5783f258e24a1c39b02e61d647c247e791262fca0e1c7b11836070c3f3822b1a351f9e3d8894315362d5c0e18bfb1ad207b43dc87b10f7a1e6c2fb87e70fd634840d783a9070255ec55194d11c892fee3d88cd692871ec44a18c9095271a0c34091ec9287070c5ab87b90f621ef42fb89430fd62a4c3c381af07520e04abd8aa30f62172c94388ff108e07b46884a9392321ee43d887bd0f3617dc0f688f9254605945518e13227e37b24a1c7b115362d5c0e187b90bee3a1471795f91545070e54981c31a4a2d5c1cd87b10f7a185c0b791bd128623fc0ce884724b632e20e1ca9b16ae3494549816f0f721ec43de85f70c2e51dc42390d324b637fc1fc839b26ca384c8de8901107a5e5c67e81c31bae06643c3822d083e2c9c1c0807b2af62fec7024d258f622e3a690ce1719ae44fc6f84d1b95361ec46b44d11a546362a67ec39b294133ee30b94d89953153458f4bfb8baa45aa5e9c5cd07220f54a7e4b578f6234e2577c3d50726172ca7e4aeb8722473a556caa31a6e34acb188d34906f054c01c88370e6d2aa61728af0954f1d4c922894f129621044799396954b1ec43fe4aa38bae45aa54fc6230f3617dc42391b104164b543e54a9d85ae33aa54dc7b12bc52a5612d82d705b21bec0704a938f62363a544c89b11512a1e2b6974895070e940f44a77844604f411b4a7186a61f5473f48cb876a232a535c571182d29965fb8ce716d65a8466e4a63848e15ac2b486d3252d298609b823894bf208c4424a57ab8a54b2529c2230469290e1ab8a3f8d3609aa51ec5670ada5a3251dc0472d2128ce09f946894531a74514403788ee00da514c56b0ad219fca1d4a278d9a1c52512c059023201fa510c04509f9286602f826894233a040e08e5293df1684aa149d789f637ac437882901e92756131834a935f19443298712932702bcb0141058042009c082498f8bb202848d9496d8c6a16ac28b860c864b0c9476e8f7706563e32463c4190276088c11b485b806a0934040ce6101011f3e40686ee8d9342dc20145c98d921722380c6c90152172620d91170561155e3c1914889fb056c0c7440f85ca2c021a3d6fb05f9085e0ff9434814701d421686650856197c51d80a3068e289410b87131342290c28e80e701fe154c4ea8a2710b659ea10bca3b014601d420780e701fe275427e80750146103c07f89d501ce28ec1a38a25085a10ac4d781ed11f65c5c09e88fd1202240c2ce851d27ae43fc47989230e0a289c10b85470d6e484c2068732881f26bc2e4899301460d1c5128a3b081e155c4ea842d00ea10ac28f865f0cae468c513885713de23f487f856921422864be8848d0d7a28cc0f181e5029a2524aea8a108b93028c1a38a251476103c2ab89d500ea10b48d18a2710ae23fc42388fd21fe10ac28f855123c6288453289af0c4e07b42c68a328aaf28ec03a842d2346289c215851f0aa228a43098527135e08a44c98557144224acb4b8a328aaf264c51d8a2710ae23fc42391e925b605942ab8a32881f28fc1a38a250146195c3328a3b00ea10b4215840f13aa03fc8fa85250a3e289c38285270aa2298c2e494a314521bfc47f89011206233c8d8883d1246455c3978731144207fc11483ff2bd6089c4c98a5308ee066420681ca881f0d1c51280a3147601d4216842b081e289c2a387cf14521544380851f135e288407383d7066d1f3e32b8665147628fc0518347144a103c51385472946240c49188ff236223f487f8075085a10ac26191570dda1bfc51087cf118e14943828a56918f01d407385132cde573c50c47cf80ea10a4216842b0a3e147483b8705026e1cbc23b8f14881f01d421687ce868f028c51d8075085a0d1c4ea840f0f9f154c8d18ca901ce13f64c985cd033a4d2c4d7440f8146) (q (ReplayFast.packedGroup 6 0x23f487f8501060222dc1d0837d22923d2c41c892513c233543de87872532244c74a8ed304ae0ba485a860906920374028970b254608ca492d35101ce0e841f7830122920df41e388b71b1a573c94c89131d2a1b6498084cb04ae0ba40d990bf0692063c022956490731f743fb4501971607d441c416d82da140241ccd35106332348de88ff108e07b44928d8a83eb2e2c0198d7903ea355c7638191083e34d40b78b1083eb355c3fa8d8d237a23f487f83ef2c9e18a430b817d06020e849c3911306fa4a94304874710624d4407380a32e6e35bc38896b904e644e41a486f1087607d2418c3ef222618241d0830106fa18a49c3964f13c25ae4139827106921bc489c805103eb012427a417d991a468469a403395da32ac5c58d0f1aae351c60b8d8b237a24244598901107a23cc47e91c5006607fc0d085cd02fa07d46b283910396105c6c687bd2e023b3c19ac2e300e61ac40fbc2a7066a0a8a0fac3d307fe2bac718417d9d9a3592019c1a10b9a0c6c8dc89bf138631946278bef2bea0e441ed883911fa4a540e5920521fe00cc0fa81f72cde05f402c8830a37346f447e90ff191a42846b24d0f9aae351c60b8b8b1a1e0fc40ff91bd120220f447987f70f7a5c04210841f21df06843be839526c5385627082e09a1f2e2c5dbd1bd120223cc2e6877d290e0e5476787470d62107ca1682ef04652eb620f82e904ae025c8778a21053d2bb66bc8aed1956305c5d68d47237a18a45db8dfb1a1e1bf48dc8e150f62529c3ed51b9863622ea5dbd4870e8e414467347a5a3825dec0e5938502ce0d743d295a708352eb65a78bad176e2efc30b8c7b0c7e240447995a90e8e41445ba4cab9956305a6f7c3dd0b9a104495a91b899572e2c633cd47237a240441e8bd5af2e34d2576caed1aad2d8e3a396b495db1edc3fa8b6303fe0fc41e582f325762f546f78c67034246f4576839511fa240444688f3107a32aa95dcb8b182e351c8de8901107a23cc47e888d07e21edc0ff83cb05e606843bf839519570d7c1338421083e4d8a5b1c7f51b1a2d8c95d8b6fa59a2dbc65552cd97ba323295dcc3913fe2fba5b7cb6f25352d8e5d689ff16c52f563fa8bd4a56f1e7c1f791db0566420c1f783012292002c76591ad03fe06dc1e5917d21ba4a3c343955ca56b1784a0352a387e6573c1d091db1da646b436c82b30c120804980880909965ae493ad1a32ac94736b6f91cd2e81496e3d194c2a493028415451bb85ca58428c5c2e512093c9604e8f24a253462cb02483783e65ccc311931325d6262c94f883682a7054c8944ffd8f3a46ea1bdc2e105ae5914aaa437986f20dec9d54da780d616ac306896d1ff910dea1284369a23369c6888b48a48b1734967524380ea18d4a29522f8efa4b2a0eec5d703ba5cb2916c809054548ae3db83ce818317d42fc80c090d311dc434451d885610b428e8074a4430c1c897521d97d627fc62e52179a42008c0098627292e47642ea9420802f005c014818f26e547d6a988c8e9fa71a3c140829504865b4c34b90f9216a155c1c14f799fb63de418f8fd28cd7159cbb4430f8cd61e0c016830f0e89077e66e8cd917ee2dac67d8ce8820f05bc08341d183be5c340e851ed82f21874868927ea3cf175c8ee51dfabce34d28eec627257a341cbdf51d98c4e162a8d9d1a11701462600994d6a2ab075c022818ca29316bc2d68380a27f1fd460e512d883e0aa288ec2e3024a046479051178ca24dd2880c77d2e1d43261fb8a00a18b12443e450c18e8e5cda85bc81b145542c63018d12868f1e8c1a347b98f721cec3f950a39cfe256284dc02329d941de08090c4a0d30f1c9a083cc94330ab488b8a18a0a31edc81dc6292d910cae8148fa920760cac194905122c63e1a81dd0291f520c7480b48a183e622827e8c1ad2d953e3e3be93149f0b1bf431496d48aef05e42bb4f758c2a455c2a093ee95130f5490b8a892e613dae312940e9e4b176497c4f15a362234469548db8a8a1bb446d4f118022107c177825d07d53b9e2a0930c9db30e4cade4e97873256f2745c1e9035608da3e3c5710f8d3a0e31191e69cff20f44ca8e7b82ca071a738c6b70a961cca731c617259a424a15fc19109fa0d2a15ec2bf288a0af4101860c9cc33a641134e5d8c4e569272dc3b12ecd39663bb8599266107e60fc83d72cb138fe3ac892e9bdb188c99a421787fe085a68dc0610a2604e4668c0b90211327631484f290d300c443441338266179a5cfc62524a52e6689c90b52d512ab655685471ad92ab629e854315f1236e2f585ed11b6134252fc1f3266523b63b591f0909f188c2e9926f073651fc65641c39a36297c55681c3109e23b2588c39b1f05213e311884f24b52ab652f8aad038633444764a5f94be2ab447681c31a36188c5888c9b193a2e7c2e5875128822e6264ec1f3237a23fc423858d1a69326e5d096a11b8d2c4669b85f7155a297c5528d1b038623b40f986231622326c8de8ded11fe24042ea88472362232441e820b23b208b4586c165161a151c991961299372ab4552822d15692c460f986230bee2c442a685bf0baa18f447f8901108e46c4464883d041647645be8165279a34ba52fcaad16fa38fc68d81c311da326c08881f30c461e6c0ce8d3716ae173456b91bd269623f447f889b108e46c4105820d23b244440b68167014e) (ReplayFast.packedGroup 6 0x1e460b45078f060e0203cc0790a0e20cc6c489611af22bfc0f697a295af07b41064a6581420faa500c2572aba2786a5b82d892c308bc03c48318752461a322c0112ed918ae6c6870b1b01164633086670e2901e603c8c1682fb032c36040799716164403c817d106635e46c4862b237a240441e8645237a240441e8d47290e071c20f874702ca55f4673462ba37a242441683f10f6e07fc1e683cb1cde4984185830d045a039c05c8aff0196150c360812700e601ec1718ce7014635bc15a841f287a0aa412c825b130d05f61198d8900f21fd43158d890b2201e40be83ef0fea20cc6bc862107424a943a382ef1b1a46f448088f30b9a1de4b9b87910d620fbc0518d6f013e25848964079971601e44188c671b1119165ea8d4689971bb42a2864480f3164426588310fee01e41f881ff0f7a085cb808bac90632e2c4198591099620c44f0822d15fe35e469a816f21952786419859109962994418c22d07e21e7c18083a12c9e4bb457482570f061db41a48657256d132e2658b8a8c572dbc6c646078c0e18241e544cb8fee3624419862b0b2220c426589e11b92367cada948693c31644419862b1b12132c5db8d46812f107c04b44cb906220cc69a83f30742476c94c801705660ad44f084cb0cae564a4f0c3a107de0c048a491db0f0e573c94c8e9512261b6485a84cb2d7250541a485d1809227ea2c8cd571b1216444f08c168b23305c5c58d8915ae28042e88a01074220cc6bc8c7b19ce16441168aff03e613140b280cb237a2424416890111e623f48e285411b1a1ea43bc87df2afa1d1c68e879119570704391812c8b23164494d8c8c95af2b5c6ab4c658e8e493a56bcd89106635e463d8ad697a31c847f74aed869a4a2c16e4aeb883a2baa532cc6317a206443b892fd1b8e05bc7c64969855654ca41bc6e12ab920ce26187e38a4a36222c8d563191914960198c1687b3172c8e6417b8fc223f4b6f85930b2249aa019c03307b214940bd87e30ffa359453287b127461c141148aff0c2e15344b482e511fe240c423892323d21ccc0b286b72dc9208630b89688fc700cc6a38aef0a4a35920bdcc8d00660f6429287e302f620dc6b2433782ca2a420bdcce700660f6429287e31aca32340d781bd03e6185c6bc81f907ae2bb4428838923d2083457f81650072585c5488e350c820cdc47e80a721fe03448d78821034620cc1cc817a8fc700cc29287e2962346ec4b447e39a8e2bbc3f18cc0906f0d540de861707ae2bb447d88fd11fe226c8d888371b1521460f9861707ae21442098aed041a048c08a833695db211442390ff11fe5ea2532c6171b1a4d1c6b2452599ce00cc0f9861711f623fc42391b1041a030c29287a326fe1f34370955d1a6914962928a018fea362a292c03307b208ac2924839830a09841a947e3acba4f0a292cc8d258e36321a7cea7069d0f660198d79107228041ec8787171633ec8de88fd121243fc4598d651a6a478c64681b7080214946c58cb30f4646f447f91b1108e07cc47e889b05e60ef48888111047114961ce95bd19ce58fc57f43d9971646f447e8909238a22cc6b28d8d07b21f8c7fe960f1b02362c2928ce6940320e4019861714021fd45c58d8b19f646f43d18d3511fe211c8d8898b0f9a030c370955d19cd28066bc8b8b1b1a173467d91bd0f524b1c69a88fd120232341d091c511e6232441e877926fa4e4c3828d81045a5ac457f96e71ade265c35b918100f606fc67387472afe071241cc0331072351c5008b8a9073351c41c8b8b237a240441e88f319f60ed469a8ecf11ae1fd435880731b1630045324aeb88423fa22e8c5d11a8d28065e98d6493c32e2c67d8d349073351c5c585d188a23632019cc170066355a0fac4010f0e446c0d582270952181404a8185279e1232019c03303ea174441c492581ba539a41cc9250ffa20e47638c8c9073359430b8c8d1a6a0e64114883893870e6420b49bf8e8e4142492c6171aca32346a38229072620e63728afe8ba307d40198d790ba21ff46b296a7035e07b430b88390f0e573c1fe88fb11fe242442388b31a6a0e6420b820d0dca0b8c0618ce715fe0eac37e9617070a4c0416e48399a6a599c6c645d19aca597c6a34525ac2e2bfa131cd8d1a2e362a0facd79006608ac64681f507520fbc7a581af0ba249dc18088b71d9646b492c9149078e0e04005917d0f0608bc29291fd09fe05940eb85cb2816030c67382b50cda098c37d834b0d021a3425296d48a4b2bfc1f78301078e444c8bd8609107214946c688fb11fa43fc46e897b1b0120e603494e48ba307d42e88d35045e2bfc3b881ed07520fbc30b87f71402108447d88ff108e362c3a99033041a23e47fa8edd023e09fc78745d18ba21fd46c645d183da185c1178aff0a9a190447e88ff120243fc46e884711e625ec69a8d810b961de4b4f86b10d6e35bc2a7898e83eb07d42838d471b1a1fd41f985d10f7a0ebc47d88ff108e339c04b9643084517466c687f51b16349469a41f5845607d46464507845632320fac9ff1a8d00ce60b8d5703ea2e2c0198507046a06dc2e888388a0f07d45c580330a0e4984763823901fe04f40c88d351b0205bc29b8f888a0f07d411a45018a6e141a0facd5703ea2e2c019850110720c045fd87f69073362c30b8d352b6a4fe2280c03307de07d45c58d79237a)))) (q (q (ReplayFast.packedGroup 6 0x20c25eac7bd17a94d3601a9324a68f0cf4aa04a03826e280a4fec61d13f9313e03c8c4e8b1f175c2c75319809a4c624cfc5fb133d48d609f923493d752cc4f5447d8b9e11f2046d64f01194b9e2f592e689a7343c26946c7884e1b1a9a1c7692ee14d061fe9438a66b0e8cb6649978a96265a906c5b52419089631a8224930b18044c253338c6a57f2998c1732ea54c9e1c996869d2f3a5c694532387262dfa98dcb7f019a34a2986d147094d4c2e8449600a5fb09cc1be47bf8f7e58ba91cd2391a552a0e0d78a82a5c70e4c1cc8c94960f1adc2a593f695b32c1caef8ad888ff1adc2e7847ea5b30e4c1cc8b06a5ab270c5be52cf9552105a966cffb08214b06a1191f6a577494c86552b983fe1ef49308e992b9d4ade396905a9d071ca436540cd873a1d4c066816f0bda37b4741893327291f3e3e78866a56b2a4c35e52a583024512950c30125d923b6476866ca52b19b43b284412f1d0ab643882ac920b46f41c88904a52748948fb528d8ace175c2468d030f0e06bc31b8c8d08021a9cb3292810ffa189c9458e130e2a146c23290ad0952441c0c391f0a51706bc1d58380a5031e1c0d784012cca159c2eb848d1a0606241d281e9014244840fa526d8ace175c2468787035e4bc42329668a4d71da4abe524b8eca42ea8fed09f24ad478e0b78a88a39b1974abd51c985ca2c12873c1310e2118ae41790e7295e18aa450c62311410f2686e83c90cd947068e08afea2671d1c89951c1af4600ca2c7c1870b1d46ee1e394630799341e31296fd0dea341a8dcd1390da946760b28cf8a3330674bc450cbae4642b284bc84723624674898508fa12e2e3a544c3d51512598cb9846e5a392432cbd186e511fe05942f6842f236258ec3e546e581964724bd188ff0bd6233c847438b8dca0e2c6954e13a2f21b5246dc0330196185c8e488ff108e22ec10688db1c2544a6035851b19a11e9686e93528eff14ac894946a87bb46f4480883d11fa471444685cd0efe0f741c881a10f4a3b728bdc5f903d659aa894d3c90c81425e67d8d389ffb147c03a4f8d82820b82292c6ed0a493c3e5cd924b23dd3b761c894709d9b00cc6c44ea9874656ea68bcd17069509de15a82b30cda00b43c4827693ab1d9c4ea4ea7af3e5002735c18504c20d2272dc09b280114a69748b7e8a07115429485029c9718141134e35948238c6051802c9c2345f41504def809e0b826e4cb13163a4b045924dc7a70234f26cfc40b07ba392c6404d8d898e4d7a6c5c397082d360604883ea9af3030cbb04d6fa2b6365269ac3911bdd347e12b8ae91a2f4a341a44a05940a16f2687c24504860a7a4f2c1b9216a44e4b0645c78b8e2792378c38b2d1d0cde47c8337082d111631486f1088a13b217fc853108e227417f46f58df61bd2673c7611d5133560c28e5a996706dcb054c038f0e10046014c8d8f0e10045524c6798ce47da552caa50fe5319e1ff85bb26f12f561ff81ff07a12f4e26c84e50c192ede00e81a928391b062b786c0945b1974516434f8dc20d3a17fd1b105fd0d6e8098fbd06b640a248bc91713952eb60b28b8ba3d223e46414aa7a52631aa518c1f31c8a1e8c1de475b82f21d6a517c3d5170128b633187148eaf44441de46c182f2477a292c5410e610bfeb99972f25d5098e1cb9772819b188c0b78aa6818f20cc17f80c71b1201e406688fb121220b445988fd21fe14946a38393214232341148aff2e8242941e980e72f0503366a38aef1aad031e41980c7019a2bfc1728d890a4a032c36080e704c64984646426391f6185c06588ff108e22ec6ab40cd818e0bfc1148c8c818f20cc17f8079042208dc0638d890a4a07b447d89091166240447988fd0b9603344e18d350756026c87f81af0602466467382eb04ae2ba40bad5b3055103360f688fb11fe211c48189231202232447985cb0c2e0b8c5168a3119ce033469a839911ce05d410681651b1a5734ae78d6f0e0a1d5a066c0a3145e0eac04d927724220c04441825704c648c457493870c55031e0de8d890a4a185c47d88fd11fe242487f88471166355c8d788bb23d2577c5168a310346069406380cd2eb525860f99478917707cc10640c9872656f44558847236222a444d862303e60f543d192eb248e262cb9980c907751f8e1ff97828ebb1ec420093a3270e1d7219bc389066d03263e680c90152395c735972a87b707b43be83910342463c84b83db225118ae16b82b509a50bfe5c58079047218ac3be8833072206841aa87e30c4231ec4b08bad076a1edc6c491bd0a82003484592cb11de240445d82ff00e61ac41e98c8d03fe36346738d352e020bac0fb4bad975a2f4c6ab4bad8efa0e440d086211c2248641ea928124da22a445681651b8e2234479835d21320bcc68f87472bb518ae5c588330fc636243158aff073a1884372462b9b121f8c5d68bb71a8e498407380ff17aa1c14ae7862a97ab46f447e88dd28d636025dbc07904692eb65c588331a8e1f8c6c48d57073a46f448488b311fe211c31081f319f647a4106841702ca030c1718d3519ce0e8c12b8a7105c12dbe98092b8925b1ec407f875d8e1e1c34113909f2b8e4a823abc5410d6e41ecb6c85990ead0bde45488ad111a23cc41e836106ba56a476788d700b60bdc35986b50eba5a2c496496180f21ff2419c0791ac912ee25d86de80f3) (q (ReplayFast.packedGroup 6 0x4f9a1fdc8fb11fe211c30b91e902ca2bbc8d8961d25c20fec6a341f58716044447d8903124606ac205844508021e1c1d292732cca0e1418280a319ba578c64682e50e0a1aa42a68733213e446c12b86b70eba354487485d905be179c0fa496180ea43a484f82df0186179c4cc445d8a9a48ea222c38b19ba34f422282e50f6223ec48088f30b9656a43a3838b2076354c06585430726185c0d585832eba0f4c073822703d6103c262444591f624044798d3d0726172c3be87970d62242445981ab0c72356c20b845d05c6355c1d882572706159c2eb8e108717044447d8903124623fc86988470c2e102c0e1838b23d2059422293a30e0a4a34063927f1552153439995cd2bd1111647d890911662bbc74b438b85ca070c1c593a30e0a1e1c20088fb1206248c48488b30356270c2a687330d6e0eac6d491870bb25734543957b25e23af21c5c617071634f21fdc74724650bc6064866f05e225841fd95cf24ee498411488fb121222cc47f90d311ea44a41d589f513862bc21fdd27711f6242441688b311fe434c4f983fb05ca23ec48488b3138633621fdc3fb2b9e49841d5918706160c34354806908161ff40ff87bd2e9649dc073822911ea22d415a912926021464289844513eb2aa41cc927f1d625f3c06344459386028c016866d214a111469849f3ab9e49dc930822911f6242445988ff21a6300c1c481e511ea44a42468567018e49fc9674961a4c2039c1fd822911f6242441688b311fe185c2e581ab12c247244f98ec706020e94aa788eb19d61534b5f816503125ddc06349f391f6242445982292392270c69d496184522c12475c3a50602434c75496ef1a3e1d1c0b281891bda391a178c1ff019219bc017822907fe1ef4b8088eb05e22bcc57088fb120223cc3be85cb07261e5c358921315f20ec412b978685e3578c47588f5242a339c3e2840b04521f8c07381ff0f7a0ffcba5970111f6242441688b30c2e172c4b082e50a9a4294ade812b29ba0e2403980c313ea0bc415a808304ae350c16382a50c524144a1e97132daa43ac66842f185e23404a228ea51d1923aeaf1840b04521f8c47d890111e623fc86985cb13e623ac54480c724fe2bc2544c7bd045207fc0d586390ace175c3138da70b7a085c3bb87810f2a421c8ae49f3abc608a44b0840b0fc6039c1ff81ff11f6242441688b30c2e172c172854d214a270ca6e8d9b19de030c31486fd20a25c4c7d2821692c323ec48488b31db12366312927090970764b70440f82ca5772064c66f0192103caf18d91045219bc46c840b251a031c30e8d5919d2100433783a50f0e446c0f987b12746300c35493870e0a06acb32825701462c0484f875d21d2360c16f82d9018604cc10681f5108a212442585d911ba232449192ad1ae123b685b88648ebb1ec49d183a518061aa42009273060606ac3c396650eba1c3408095c7107200b246cc40b251a031c20083ab230e0bcc69b861d0b8a0e644f947bb84463d7a21ac7bb0bee5f442eb818911d9103eaf19261005e1e1c21a95cf0452103c0ff83fb0f6e444c930863911ea0aac89483ab18064c0428985191a6e0e641d58fdb1d6240acadb827b050a12343068f3d1e0a076c3eb8121064a2c4a064c66f045236246c88d49081e19bc46c80c90f62485406385c50c3a33a45808d5912c2499c0658747207635ea064c3930efa2c046c78d592bf6032246cc3930efa103c3378417115222b444688f32bc634dc6ac921311b235c406385d90c4e2a227dec0c30d623dacae54d898cde08a46c44fa5a19654326c4cd89072635226c4cd49081e105c457882b115a23cc0ff866f08161df401783ff0f7a1f8cb8080e719d22c0490990a51ae235ec0508d891a6e0ec412b8fbd1e0a4e147d24d8987fe1df420b81ff26de362484b8b9b23de4d0c6c75097915a23cc45587532c82425c2e78d70a74347cc88750978c4637b484b8165173635ea9cdcb8527271754a4c53919d8e1fe24f9c75913e519be5b5866f0f4f1f7401745018e161402337c7a70cdd28be12c82d68f4f1e9c5c886372bc628bc3c38b8d036e102c646870527224b54200966511f623fc423861716fa4e1c9c988bb0186028c49682eb0746095c601930105ad4e4e3d38b80a72323ec47f90d3108e23f446e89010c2e0e6493f80c7170247a40b2967f170a2e6ca878e9b170e2e2422993c4945f1e9c517538580b6216a3d3cb91081608d4205821711ea0acc3d392612b9e08e407d80ff027604dc980807521d2300c34e89ea8f4f1e9c5c6522d85d648b23d3c8fb121222cc48088f3042e0ffc0ff87bd2e021e9c18388f5056639bc96a8b7f0b961df41c98797082e028c35882e304ae48b296ac40b04711e9e2058b9307662e3447d8901121223cc45992d50b960b8c3d38b7f0efa46043cb8b850d625602991c02d04b24c0434e82a2945f2e3447d890911664c8c5178b7ea6474c8c20853779a4a2d729bac7472afd4db61848ae8a55f0afcabe51a58c3a469223fc5c50d6e4db423f51a582e20e748d252678efa0e4c93e51a5a34a1674933527da4fa1e5284ec20b255e429a544c39907aa2a2484e816522ba4e529b5d2d323f94d8e4ae83cca6bf55e43ed535595de351a9a9c04d2f754a3e1d1928ea5b30e8cb5c49858c122612475d2d911d52e7628e8b9c827f04fca39483187ee) (ReplayFast.packedGroup 6 0xbac68786f70b3a46bc2098d3c8def034433783b10ad2026c12b82eb05521ac468795e30a66028c1bc88fb11fa43fc19b90a1120223cc47f88470c2e172c3c884130e8e34f4b3c95dc8a670344337837911f623f487f80c9005e49dc553837911f623f487f8337214219bc068802f24ee2854af18ce70762028c47f884704ae15a404d82eb05520a7c351909f05c20b6406182b52a52571c207445d8602347a19bc0d106f223ec481892311fe211c47e91c50c2e0324337840b066e0ed47568aef23d2059405189d3192632043c395cd0bce321c0639631192214cc1e98aa50e0a4b5c172845c8a6703241bc8337081619bc47d88ff108e185c8f4816515de32042f380c72c6232444e980a3076a0344588845d98d6104c56a43378192320c20596ff01a219bc1d8837911f6240447985cb0192102c19b83d308ba32043be83930f2e41ec63586b1190e095c05082a905d608da22ec0d10cde0ec41bc88fb11fe185c2e580c9035e49dc1808f4b235a279caa7827119aa44e488988eb18f90cde068866f07620de447d89091166240447988fd21fe172c0648c9324ee2a9c64082570efa0e4c3cb907b082a1ac464382e32491034619b845d06f223ec47f884711fa43fc30b80c90cde102c37b85331a56283c5058851117647a48d788e1007205940d181a5014e1ffc40195cd0bce20744138d2f018e0344b3a80f48a6714cc37bc37911f623fc869927f066e11744238617019219bc20580c7175a179a19bd5e30dee19bc22e81af075600bc1fe8787230e3d2c88d838506160c341398569066e028c66c9231213e5a0c17082b327e111fe12d82e0866f15a422e866f035e00bcae787050dee11fc1bc88fb1206248c48488b311fe211c171833725ae34ba2b4c0c90ad11bde23f866f08ba0de4064840b1292239c0b280c70bcf175c7534569881608da23fc5332bc619bc22e81af06f223ec48488b311fe434c93c927f13860f4c0178787018e599433797d10bae03241728ad511b6061c72d445d86f223ec48488b31202232447988ff108e23f487f86170b960324337845d0ad242842f38d95148a291c428961f117647a48d788e115b20e2401c81650332166c2ce81a3034a029c04d81e9152220042eb8d99102e4d54515847e8bcf0de40648ffb24f115a622e837911f6242445980c925c64b32299c0c918fd11761bc845d11ce0594af1837911f623f487f90a1121222cc48088f30c2e172c3378d29142a0e644a489c31a8e41fc2eb86270b0e59fc2c287471a8210bc3ca879301aa166435887230e5a1ca46a18f2511aa351222ec37911f6242445980c925c610446cf845d06f223ec06492e311fe434c6498c7f24fe031c64086270cde175c2b380c906f223ec48488b3082e0b9431b87b708220f4c48088f311fe211c30b85cb0efa56a43cb874715aa1ac48bd907b0c1a31ac64390511e4a261222ec0c906f231fc6488d25190111163b0936c86f3102cb7f837888270bac2994379888a19bcaf185e7035e11746c8878716020eac04d91bf06f2031c4a4841305c633a469b82571d2a0aa4299842b0ad25f5cac6453381364b1413983ab04ae0aa49c38883213e0b8468692310ca605fcae686bc88272c043378379018e252430e81af0f0e0eac8df809b03da1dd4acd875d02ca57349e785332ce64e1c05184131d3e2164b1588ad0b3616740d280c3014e23cc46486f702ee05ac4cc8a8b151a201c3ff8865102a3464126800104ae3bd24ccc5c50d6e11fc9538a2b15322a5c8b84961900211fc40b8a2a8ebb1874b114533ab3618742e281ed1b0635c420984550d6e14cc45588ad0eba211c46492e48eeb0de4063894924ee34da1bcd2151a6e06bc3c383ab237e5f442eb8e5b030e236cacd818102ca159c2468627242a026c31b81ed07320de41718ce90eea4f84a8784652c2e48c484e90a7029e188445685270e9a38ca3bac2e32b3605942b391bf03da1dd49c58d7b0c4242723bad3ab070647348794379873206bc3c383ab237e5f442eb8e5b030e236cacd818102ca485431b81ed082648dc45488ab115a039c87f889b108e23cc10a820b250a167431083792a1e1dd49098e328eeb585c2a891dd173a1fc41954379ab36159c8df8d59215e0bcc1c0838306f24e2c6bd46f78c52154497a86f70ee9236e2eb8567091a189c1d587870c6e0ff4ae7926d22361a9c3d3d1b90e291d7645488ad21fe23cca0d82148bcf11747518d4888bb032464744458192102c088823687f743046a840c98f4e03221c5c17f06064c82178cefb02263d6a071c0e30c4a53520fad42105c10326337840b0192185c47d88ff108e0bc401781f507160fec051844504522b8422e8b030bce323222ec22903e646c4b0e8aff2502175c54f93a2888b08a447d88ff21a6102c578927f251a2bfa1fdc66f07162bbc0fa822915e50e2e0fa822915e907d647d8903124623fc42386170356102c088838b03ea07cc8f497a3014605941fd8445191a1c14b6085e719c20b9422e45e7874a1e1c200911b03560e143549273060a599412b875d12c111161c581ab022207d447d81f32f460fec47f88470c2e47a40b289031246102cb60928d191a236c38296311ae64cfc22e43fb8c2e23ec47f88471176030c8f4816515de336c6a183b104ae5b041fd8d4b242a55f47c289d9002a))) (q (ReplayFast.packedGroup 6 0xbc13180cd18d6092c0e188fb121222cc4808617005e03241ce81bd0816230c93c816f05b6270c0cc83d3248a281c0f580730d6208e41b083791a261c141f6437983865d2c882436185c6102c1d99701054d033613180cd01920d8491c837886c323ec48488b311fe211c47e91c5120203241ce88c302de270c2ce8a07250a0de439187de819b098c0668337805e31aa066c02f019a3362125c02f19b103360ff863911f6242445988ff1112240430b802f01920e74461969324f205bc4e18199018e0f4c9228a0705c6089c03986b1019a58943db866b288a0f44179833104960a8c1b382a8819b0b8c064816f03fe18e4017839d037a102c1d980cd0f6e19aca2283d105e60cc4125913684c733a4017c0c9037a102c0178234833742d4a87402f8336578c0db80c90ba60e740de840b04c63b1c9c383d70c2e23ec19b88ff1202211c467883d005e1ec43c38c8d080240ecb32841305c64b54051892d06c24b6c8f480c702ca0e8cab343618146354c6aa825706c24b142a084ad16dd104e1eb88fb121222cc064839d082d0f5e0cd95e304c64e1c0db840b07ae00bc3c38c8d0802599420982e30746220c601838104e60c0c051892d26025a0a209c19b081600bc64687052bc61ec41318ec70192104c06391a50e8e40ec0648171073a105c45588af108e434c49192db040e27f46c68e088827066c01795e307ae098c06481b70f6210043c396650ba60e7420b88ad107a4e1c05191fd05d60d8413992c487b718e473042638336578c0db80c90816098c47d88ff108e00bc64684010e0a0f5c1ed83ed0826031c96d8d2a8827066c0db95e304c600bc200840b191a1c141eb83db07da1e1cb3286390c4e104c0f581fd03f623ec47f88470c2e03241ce820b02ca584c6978e9b00aa451a209d5e30c4e159c0cd81b704c600bc200840b191a1c141eb80c907b60fb43c387b12cca23ec4808639073a089c92186d501fe3a6438a938b0cba09cc1c3957b12fe34ba1f6c8fb11fa2374064839d118633ec16d859b03d617ac11380e701fe14246aa42db91f623fc423861712220322131c40b2dfe03246c88263018e46943ac8d3684c734dcaf18627081603240de819b07ae32341ed81b708021e1cb3287b1073a05bc13182e305b607ac30481fd03f6087438c83ed0c4235ec37e80db193a54740a58627036e599420994970b4a5a1425492312b55104eacc968087db03240b795e30c4e066c0db839d037a082c96f884900e623cc41e8a07272e1d1ca4b85a50baa5a1454784a9246228ba16dc6270ace06dc31c82270daa03fc098952b1d321c5437e827305b60e1c12582f30662221c445888911ba21044998cfd0b3616741f64263819205bcaf18627081606f40cd83d7191a0f6c0db84010f0e59943d885d3073a25544e182630b36167445488ab115a01cc93e88dd108e23cc5038747040e030c1f681fd03f6087438c94970b4a175454782eb2d0a28bc25443ed8c4e159c38281b72cca18e411392430c1a039c07f8e9909564e2c28492131c6d0f6e0db84010f0e59943d881ff24c20f2c47a80ff01ee04dc07d813b06160ad403a93230e290f5e06481bd25a90de606482f79aba33ec69d419b8192066c1ce82f70c2e23ec67d8aef11fe34a442392db23d2031c0b283791a96189c89596131a810de6064819b05ee23ec47f884725b6031c30b91e9120220f446491b115de4b848ab8d431e1e18947218d4085ef578c6a487c5033603242e9839d0efa478c0d0921f24320f5417b4337819207c63a38769134a031a0cdd5e301920e740de840b033600bc3d883d70c2e23ec480883d066e34f40f880c70962465c0b892b10332320492286b107fe01cc1bc41f1942a0e7431381f12c2632046a096992d890cde47d8901107a23cc3d880c90ba63b74a43833701a2171c46b81650e8e0f4c35880c700e64764895903b24ae443ca108011293e0a8c171890487af028caf1819b005e1ec406485d31ab2352451b83db191e0ffc47a81ff042e07c41599701060e031c9da91a5107e204c3a3882b127a414412b80d11af61ac4916840b16025ebc3f1437983fe4de4b808239027607da0f8c92b19ce1ec42b387690c4e495c8fe90510df21e1496095c8833f095c957419b819206f420583b32bc60e7401787dd0f620de430b88fb239e23fc42383d71a52284c50b88c3233205bc0cd819f07da49141058207114a00c40f8880287af03241ce88fb121222cc20b82e3120220f447985d3037a3b74a4380d1117e235c0b291df0e8e1ac4039862720765a541544379abc600bc06481bd08160ecc2e9839d1ab234dc6a4918f02de22fc3be81a1191e3e0c409924d042e064449e874702b6189ca4b92130baa35c21b0c073010e072c0cc9310866f032447d8901107a235c03985d311e6034435881a10efa23f4446839d0b060d8417182671391033606481bd019a0cdc98d8d4a866f23ec480883d0192174c69a88bf1a7503360648d37019a05bc72486f11be103463be83930f2d032619b8533082603241eb8cdc81930de447d88ff108e032430b853308262e2c19b81ed041a059433780d12bc6485447e90ff12022324479821516ee06642cd859d03460694b6080c7014e00e44f689e912c23382209c66f0ad2026caf1853301a20ec4051837911f623f487f83372142) (q (ReplayFast.packedGroup 6 0x355e30a87a31aad348e0c48d2291b31d1c3a888d89b3f05940c4923f00f136362e5928711fa351e87f8d469b1305940c488f9032e01e246cc8d900f13606b878b229af358c403c4d57ad8657fa6a3d3c31a9534d665795b9198d348e3129618932f152c03d88f3119220f44cb4d199c860704905970e88fb57fc970854900f62404464883d08f9265e23e89969347268c03c40cd8efa033267cd1e5038d33063288d22994f1e8c0f988c098fb075cb964af7805e2bda45ec02f05cd0f7e45e83de97df0e8c9504bd9a73e25a25d6c02f18192e2e0178c0896ef00bc60b4b6f998200bc5f74b21964200bc5644b2b965600bc5654b118b9e49724c6c1ed16ee084c1e9944e906b30ac1c78c3c8cdf194c4c644078cde35aa1efc3df080e378a1efc3df106907be8d881ee91cb0f941f38c2e8393152c35b807b0392484a0cdc8e5033520d641a8ca695df573c930870526752bae3be92f295b310bc46791b12b592aa60178c12954f04740918ede9547048478d41ef8c3607ba54fc02f18212a6601a84791cce4d32548c541165927264e48a90837706ec74d4a85830644aa4e3ca85138d2a5e194902a825f04bc9ae46c185420a7c34e917e82e7477c360817316812a4682c8f0908ee414a547d2d30e8a427a546ca91151e2a32542c02f150910b6215842d1ff92a465488f1e951b3d6c08b8fec91ef1b4c54688f695233cd408e8f4280ef006c03b4a8f824604547b24a8d8f6e0af249fc93f1df63cd40908fec95171ceca214a8980da0faa488c4e120ad0bc648882f0821b10e40864a47872a2e82522c46b0ab928de463904e945f2bdc0178ac28acb192c42e8564942b17e48ea4a118bee449a504c5f72751280e2fc93e893eb06ac11349f39ace00bc60c49ed94223ac24f4c99922cd274e03481329393272482a84791e0d272623984751e150c7618e8fa3063e3dda18ec31d06523e0229ccd7715f614e46bd42f185e23cd24b0c1e303a616f2496c92d0c1924fe4b0893e9387406c7d583231f11266631c978092d306c41134961824a047c7a14959a16a0e0a4aac04b00a613d24a4c03100fd24fe77281231e1124464888ee5022a3bba496c5790b79244608c811f1e3d241e08f8f44920b3b2475d85711d0109b6438826c91d7280c82748e188d6113246dc46b08ea5e4c82b48bb8db222ea46ac059023603d245dc2c528a922be07a84f90e2922b601a887d269922ae248910e913f01a4668488b800e01fa443c2c322052166325885d04a1214607282d690931a249d640cf814e044c067483f86b24c1a413c51321d120766078c0d07aa302a3e5cc0f05ca2b0a3c1ce4d18391dd635b8be881cb1b4c8a180e505811c0e8bc860c8db7450c36d46f7831a387caad46f1845e2e32367c7470c5705942c346218aa212d4b2392528a673eb418e901c876f056c9ef43358d9e1c0a06fcce91a6e14cc19a80df1b2218840b7821123ea0e6c1db46219b1e05bc0ce81ed2a9233f43a3883b20a25882299c33524de037a1dbc19d03da24fc67c85e12585037e06f8ce88497107c37840df84960cd406f967300f1037e12583350c56107c06f8d37076e3644117877903da35643d483e528be1f84486889f0de2255c4228533063e227431082070776030c15582e915d60b7408a86fd16690ede6c88775045e07b41db83e50ded0ede5928e170c461e743a987cb076e253c312884d226238223bad04b141255a46e686f1071e37543f0889f121a211418f8aeb040e08bc08a8dc881bf2f645dc87a903da0f94a2f8957113a0eec15583b91742037c5eb8847083e1bc4299831f0c420ba41038d79179518ae1258335171a1dd41f783a90f061ebc3db86272c9e08bc95281af0bae0ba416d80a3213e42ec3b2862b0b8e19b42ff860922720ad4b68911b04e2022c16e86df227616dc879850910271c5c2a784a08f071dd411783a91b2234dc0f68d8f16021d4c1db89070c4a253c7298d7a8eeb364469b956b083e1bc43aec38f1a911bde06f8d8e8de310748144327864e0cb41ae4533a8be25644798957108e07b4984929f23d20c7c9ca45098ace4c2a258c02f1ac512b60178d5e88271adc9fb43b78c46037c3a983d3120e0d844a7816523a10cd669b8c8f066a104c1258ce9096205bc20f839b045a2c040de8f831a4210847ed83f520523d2c29981b70a1212b48098381005655e48178d59076e1c7c7e38719206114ce1fa87b703fe0f2c20f839b0a6512c61cd84b10f6e0fc40ff83cb083e05bc299c5090a6519be3858d628bd712d4baa4413882634da2e3d0dd26c514260de84210a11160e06189688ad3004412c8d808a6708b458045099f06056c25644b1837a223c6ac44ad9f063f6c0c6915500923c1408f8f3c88270cd41bc8d8e87db01e40c8941887bb055ca4b43d7805e35a21e8c783061a4bb21bcc75302de37b4499883b272d0d862eb81af154647c43c1873f07010cde0178d2c866b092c5c682638456323a125c02f1acd037e3a98623235103361c7936e81932e0c017c0c9037a102c06f8337019a098c12588fb11fe211c4808617005e03241ce8cdd25b647a406381652bc6189c895897f19c10b6e3c48df2849707fc47d8901107a23cc01780c904960ffc3de8cb32e02336c7c788d7066a2412125c3b5063600bc064840b19da0f749c88cda819b) (ReplayFast.packedGroup 6 0xc0c18282db014639dc91e80c70dd237cc319802c868f17342a693d1120220f447f88470c2e262c1a3811f0e52072c2ce92ca8dd31dac0c583528b070d3c240858302511b8e12b83ad0c2e1b8c061955d0dc21f343658d0725091b8e30b820d040e17b40b2918d233d160e30b854d27a223fc42391b10d8e095c1d682e9120223cc08883f90b06028c4c88b7f1702172c3be81ff11ea1ef410b81b5056a0acc04b830919c91b1e4c587a30f9a030c41b45838a9a4f4447f91b1108e23f444d86170f0e06dc5f7838105e62e040f9898b0f461f342c183bc890304a42408b6b075a1b1c2108e6119b51b1e94c8cdc89030d3c4108901107a232447f91b1108e23f4094854d02220fe43fa861719d6297c3d1898b25d64c4c3e680c3018a05943a386e10dd21b8c2408033075a0d4c2ca84211cc23404787862516d916560888787036e300c16d827b04fe24fc178948f0a26543c3f9855d13362822240c62d13122dcc2e596310e922dd4787862516e25b5435b842f08f616543638ca6869f369c38591bd120220f446488f311fe434c2e6812907f208b417483ad04ae0d3c4a08e6112e225cc58b88f50f7a085c0da82b5012e0c2403986b1287a2c6c2a39705090207142cc8165231a1e424a0c3f904ae0eb417487f50f0e06dc6598f4b0702446c16d8977164e0c0c182923d1cee031c3b5825f0316498c6f98633895202bc16b434f84ae0eb417485cd0fea18cc1a78e61163d18ce0f983b507f2095c1d682e90fea1e1c0db8f4b18060e0488d863305b60c0c18289831cee194c686867f0dea1a1c1548b3704be15040b28045128237cc0618a9c9cef19b4733d1f91a261b6436682d89cc346f42e6877d290e384e3a38ce29b4f08b45704d078e8e05941a94ce5a87a1ac43c8874706a62f660228bd899c7240447983952d6a3b3a653c623194d31f62eb8c7c99c30e6c91441738ade05ca2e1c5c3254d27c62b789f098cb10b4a464b97805e581a575c39515d52e4e5c98b96819f00c406741b983725a125b7c07916dd212690a91e689d713ac4244bb78cb6341a13bc24704ed213ea9d884e96c715b45db41d1808a074257ec63925712bee5438e128eff184c3bf430f8cd20c3a237c5b11b4d06fe8de8901107a232447988ff21a623f42e6862d0a8e1adc90981bf08dd2bb6130835300920b5a520c6f505c118ce5ea94f702ca3192094c7f70c6604a2469d55d05ae1f4c07248c5805e0012319d1bd120223cc47f88470b9a18cc11688c52dd60ba446983ad1a9a42641ca8ecf0efa2d8a469c2e91482028c20e8ec7270e0e840db8d5d03e62bea462c0a3083a46f448088f30b9a1de446988c515da07fc3db964f07960f3418382b3075a0ba467281b4918b46f447f884711fa471448085cd0c2e0ed40f987a908a24afc73b937d142e284ca8083ad0e0a1c1c38488c500f249ac313899702ca350492a96b11a85234e30b80a3083a46f447f90d30b9a3b1c9c383a1036e3d2c174825705b6427caae8d0d0ca64dac03c89a51a2e1d1c18188e32af923168de88ff108e185c316855f02e226943aa874b118a4b9c4694afb85b6427caae8d0d0186194c9ac936b00f118ce116863319d91f7ea22866b00f118ce20e91bd120220f431c86330fbe2bb40ff87b7079a51143358079276a336a576d1bd120220f42e686171cee34f48bb81c7276a35440b2912b00f11f7e2288cda8c673b1c66e86170ef20e848de88ff108e23f48e289010b9a07cc3d492bf0fbe1c143198ae115da338c06584c526b20594ab3807895db20f4464862919c25cdc35b807b132e481c03c46338a8215342a38afb15fa5ac457c41298fee10740518b911322172c3bc812905c62dac1168ab31042240447983ad15da2dfc3198b8103fe1edc0da83cb079a0c1c1598ce599ca0114016806112d1339612b83ad24d655f4538874713f61e44021957695db1de41168ab304ae0eb4410890111e623f48e2854d0b962644051841d1d8e4e1c0db82db1702427c0f987a913f61f7c061872312824dd43c8470b845a2aca094cb9116d608b4559854d10422424481882d124604a45bf8633170207fc3db83ad05d2095c0da8e611cce01cc382870b27b22e249998b8682531de41168ab31042242441688fd238a15344c880a3083a3b1c9c383a1036e2e040f987a9257e1f7c5c4870505d2095c16d909f13f634340618129025a2504073807302ca5c94b76957d08be4ff21ddc79d03e65ccc8c28f5d07760bcc3a386e105562bb20dac3f104ae0ba40da4ce199ca5ac467041b587d644dc0da4e7795ea486c5794e6781ce465489b4e618e661cc435886e1055239dc17041b5836a4de2729c54d0a8e2c8a726c0dd1be5115629b85c10d6e115423d85712e1d392672485471be911be2af817113fa23c423781c49c9314dc2a08df9241e37da723cde1005e30ea662cbf5005e331271bc0911e2138462e08e109987330c0178bf09c6717e492843d787ae306a708c17117ab5c44afa42ff87c20bfc9e14a738492091c5ea8a729be7091c3d084a89b9b12a401680f7047100ce2c6803299ff33fc607458d83e616321a7c7a303e6185c8de88fd11fe226c42391b125d6262c98987cd02ca030c3a3834e99ff07cc8de88ff108e5e946b24427884e15846534b6d96da4f3467f4cf999f24baa6e4d4572625)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xfc43fa80c909a220842a688ff2362140428282170a1a14d45c785e991a234945d545358ace2e7a286d0cb2f711346266812903ee1fd40648abd156a349455b44cd88b207fc1f8812903ee070cba587f5019218e40db95cf0f0e49845fd830b083e441447a8c03056644a4034889f0a321334410854d11fe46c45be8b8f0a0a23442b3963d170d133655e8ab512ca1d6c01695ff0ea601e412c88ff1bda159c496973c83ef11641f881ff025214d43db83cb03ee13345d28bb1019a0e3c2e58ab111f601e4480862711e6500c3a394990baa46045e344cd899a07dc22c83f10a6a07fc3db83cb0252533441088ff1202434c4798b7d24fe01e431385cb16fe534ca0191810e8e4e6a0fbcb91099a153429a863908b207fc1f8926101ce140447d88ff21a649fc03c86270f6e0f3433584ab019211bc4958567119e02e41e5830b036e593c30b81f70206494c2868519005a2e1c065817d09a20b8c3708729074e0b6c76d87db2152394229ac5010a6a1b5c5ed8d25176114d6280845903fe032493080e70dae2afc5ed875b11f6497c3a9807911fa23fc2f685e90f3637b42b388dd2f4605945e686251736494c5e38535179d1b5e5c792650a01158e12d85c68a9307bc47d44b39a4a2e9a22cc0c90a0211643fa84b30c2e152455c8bbb2996497c26588fb0a9a17b45da88ff1202189442391b11bda0834365816501861b845cd96d51766158621794fe8a9311643fa86d6896701e40bc89f1125d11665c084590dae189c28081f30192185c26697a309662f3447d88ff1202211c8f4820d16f6059406186fd17365b545e3842f0a9225fc19694fe8967133422c86d70a021d543d4850103e65e8c31386170c5a208447e88ff1202226c8e2884711e647a41068165018a47c43a385cb0ef24afc9be943f0f221c24383831f0d6a0ef42b1823f056221d443b890f0966158446047558c2e16fc31f88ff108e47a42ea8b850ef25cdc19691808daf14049bf8b8e899b032455944598a020ece326807881ef05e473140c98eaa08b409484cd0386185c01780c917260ecc22c816f237a33ec4619471248a24040cc8dcf00e607fc1ff8a072e024de4358813b054d03261168129099a070c31c802f036e10043c393a32cca1fe40ff926101ee03fc03a80c9237a23f446e88370ffa19ac31384ab2eb21b5c9c5871525ba0b6c57783892c26387241bc22d0eaa03248de88ff21a605bc9b280c68ff304a426681c327461c143c381b70eaa08b4017845902de46f467d88fd11fe240446e90d311e620f4a9d839b001a5e549cb8dff0b3637ec3a385670c4e3924b098df523de17549788df7240637e23aac129045a0cda2c1c25907d500ce2618901107a232447f88471b2a366401992e125d618947214577898646f448088f311fe211c6ce8dad03420e5401995b90efa4e346dc450580f2141486a95248a7b150429b8bc88a0b185c03c8c7b13e215da280c12916f913362668459237a240441e85cd045a04a40178d2d117e34fa266c22d08b21fe48de88fd11ba00bc266926101ce04f407f8717080e12c429b94670a02141476a8e2909563a32266c129045a11640178d2d19f6353a22cc02f045a2e0a228c5470d6e4b2a1a8cd5519f634ca0fbcb890a6e1404b7941f1a37a240441e85cd117e33eca9d8dd6825304a411c83510b0624fc4b8883703e2414422880c708ae07da228cce707fe07fc3db8e6f0c7224ac2284457a37a240441e93b483ef160c4b88351106e07fc3db8e6f127e0ffc0f8905111ea0ad41598217060e3b1cb808ce7025218e40178a5d1bba07dc06384518cd647f44c287850e1e47da0fbc02f14ba39bc0b893e305d620246ed943d03ed0d46094802f1a9e04a411c84510b061ec441b91bd120220f447988fd111a25044b8812912e6031c3b486272076115c0d081c70efa0e5476788d702ca1ac4039969506a20bcc175942b0545115e4b884510b0604a44a081f3106e25cc06387690f6240ec92b86270ace173431c802f1bba150422b825705d6214222bc0c32ce23ec2228c983128204a422b91bd120220f4479802f08a2378cadc93b5038e388cb4c80c688af04a44a08617005e2ea44948bc283eb443c0fa4451805e114469f443181b629020b5c61727c610c429e89bd08ae11640b584cd0e961d549ed498382521fe24b9d1bd120220f401793b51a7d25c6094802f19bd25062c18837127e06dc1d1878718064dc420091bf22360c0c0db8129005e028c6a78dcd19fe004c12e876924c6493a49fc1290ff520de09480c88b0704a43fe450788ba4cd403c44818146498a182c3050a0d07be0f788fe877709741a9434f8f464d9c4ab8847113a46c41dd412982521fd42408583083e0d3c65982e9106d1ba62e58257024e24dc0398165180256cc1a9434f8b0612041a781290fea0ba43748837971e1c2e7308d4a8dd30fe441088ff108e095c17487f50f0e06dc7a58381060a0b6c0518d5b1cee07cc3298d0d0df61a1c6be975f06a5160e240834f022204a41fc87f5075a160cb2781ff11ea1ef410b8cb3036a0ad415980970612028ca1e8bd90c6723d415a8217061250f412b835308461dac87e92928b0704a41fc834f0902160c17483ad0c2e15349e888ff108e46c436386331cc234f2319c2570a9a4f4447f90d30f0e06dc7a583812236) (ReplayFast.packedGroup 6 0x193c89a885d0986032c994859f0aba03847954433884a1e4c3c8877d0ef6296c6ed839f0866226222bc617005e2cac8808b18867b01ec1a382f107624dcc30b85cb005e032417b96dd0c7a240c49181ab080232349c3937105b61c142218767067a115c96b8d5e88af10041718a591cee337a221c07b019200bcaee8cde868f03243fe42f7845201ea178c0c90ff5089e12492aa832f05940cb41fd93c20b820cbc6170416065c8e041f78f3a15220f8cdd91a4a386a0efc71b2015072632e911729d504a68a1860c819308ac03dc0c9047207dc0ef807b0fea17348de8901107a22fc0948d4b03be54ec0fb412983ee077c0b78129019201ec0e181c907f207fcba587f50c7206dcae7878724c22fec20f830d11ea441460191290d524c0428288270a6a159c74d8afd0b7a2ab42bd8f8883bf07dc094807b038607248de81df1a52240441e83f922e623cc0ff9701084243ba0efc1c903fe04a403d87f5038607dc0db95cf0f0e1c1420f8c0311ea4c0469c88ff21a648f403c85352a1e240c4918d311a5e1adc77341c9825201ec3fa81f7019246f447f8847039205bc0f88cfb03be07f4113953b1c160e9c92a937103d6110a113d69300f246f4480883d02de33ec47986252a764e5c3a391ef132e38120fed53b19d5077ea9d8458839307dc094807b0fea03240ef81c922e607f403c82f7044e0ba48de88ff23620bc442383471b625f4c6e14347872a132c7ed83471b550bc66ca8da322ae366a113d1bd0c2e089c0b28456806746f46ca8da31e1e00ca113c4210fea0fe40fe80790c4a46f447f91b1173600cc17884cf26261d1c8f985a9038610fc11387f2899f52d46de42f1a96a36a2113c70503fa01e4312854d0ace46f447e88dd0c720bc429a860d044e15dc255933a85e346f4480883d11fe211c30b81eb043a083406182f100e6235a019c0331b45115e480883d11fe211c10581f3038e365221fc5a70f0245aa0fed1bd120220f44d293b513a1072603d8129038607dc3fa80c903be4e8c0e482f708422fec21f844308ae17e40fe8e1f22c64bfc38c94b105ad115e21087f5088607ec88384568887070c21083f9036e1e1cb3293a30fea089c20f8c0300d254ac22184cf062e008c00a802b21562a5433644cf8cc654f475e82dd1a1a040402580e088af17e40fd91792d2a5acc18b443f825207dc03d87f5039210845fd8625087e458c0ad957b031a47bc32a865d2962011435e912c887f04a40fb807b0fea072409486250c7201ec0e193a317f62bec1fc81b70f0e599406484430e2a14d40fd81fd220e10fa221c65d0e1e432c18b443f8c4a162c2148443005a107c88d42f7a37a23fc8d88ceb19e24c4c8ab874719ea47bc31291bd1202265c67941df8ac62c520e4c07928da34e203dc1f7237a240441e81df02de23cc0e483f103fe1fdc3db83cd0c2e01ec17b862707364e5c50392450e8e1ac403990bb05960cd620f96b685ef5a4c03c407b80f607dc8de8901107a077c0b788f303920fc40ff87f70f6e0f341e581290c2e0e6c0069693272e281c922819900f21d1c3588073044e189ca4c87c1220616942d385d50d5e107c21090f283bf07dc8de8901107a23cc0e483f103fe1fdc3db83cd00f604a40ef82f722e64ed47679099038e01e4358874702ca189c954905123b242ec2ea8689058e544a17bc07b025234a20efc1f703920fc40ff87f70f6e0f3431c81df08ae1f7a0efc12900f633ba0e4c07b0fee07dc2e680c90c2e46f447f890111e620f40ef816f19f622fc6ec8b1715ce0e6c9cb8079248a1d1ca8491ef0baa374cbdf842f0a864e3a03dc07b07ea1fdc0ff87b707960c341e6964f03ee0bdc0db8129237a23fc86981c9056a0e9c16d835100f206444d28747064a096c05185c683930fd40ff87b7079a07dc31c87b7288a19ac21f407b87ea03240fb82f70fee185c094816f19f646f44808335074e3d2c0e482e9036e0b6c41e88f3099e189c1cd9397140e49143a386b100e601ec154825b04b217b4b4a818d0056056c969935f070117b681d91ef14ea4b4a267d1bd11fe434c21fd79500f107268de88ff02de240441e88f319f6185c68a8ae707361de49cb8a070392153403c92450e8e1ac4684807323de17549de976b1a150cd641e88f3036e0fd431c897712ea2ca4573839b0ef24e5c5038079242649143a386b10ace189c5918073074e0b6c8f785d5087a4ef49699497087e1f6c00e802303f60c3c84f8334899b42b418b42f783be0fd43fb81ff0f6e0f2c18683cd2c9e07dc0db8129083e0b6c17b82b506a201e469d91bd11fe434c4fe842f134a1d1c051909f0cda1de40df825b0d261aec69743519256189c84f924b0cd90bde31c94450cd623120efc4cd03ee1fdc09482f703be133c8de88ff108e23f48e289010b9a185c69581f30f524afc10484c526fa0d440618d310e0a18a437e96b1096a13d44fd8d2f132e442a267c54d237a23fc46788fd238a24042e6816502e201e431388f31a561ea43bc899726fa34bc2ea8b9b0b0a47c4698842f0e8e032c267871b0f21158e8de8901107a232447f91b10b9a2c245ea931322ae384458780791e1e18945864505ac9e01e40c88771134a0c9473985628a03096419244d1856641a2266c0c902522bc222ccb2719f62c520fbc45903fe133409481f70386)) (q (ReplayFast.packedGroup 6 0x424c8ad88ff21a60eec57941bf80ea08ca0bac25d012a05d40c24155845e0eb407a81bf05de115c03c8459212623f487f81ed02aa4c14730877d07a62e443fa8b8f0f7a01e4849890111e6170401787510959055603c909311fe434c480831b076a10cc3fa8b7f247a07bc5338a6902a910ce8498901176229b4537843287770e8418083ba88b308bc22c83ad00f20bbc23785c100ea185c017877d1cc22da41f987bd0fea2d9c3a8863f120223cc256c7910d62025c002446f80ea32c45ae87f502e25ddc657445980f201d430b83a10602170431f88ff21a6345c68f92d92532279a0dfc0f508b208bc22b807906360ed42e0915b1426285c5bf81550ef206fa22cc22f00f2170430b80f508ae18fc480883d00ea2d649da80f688af01e422ac5c10c2e110e18083a1212623fc86983bb9a2e028c96c438b8492090c68b417d89fa0d4a07bc075190103d607a87f500f203dc0be80f507160eec0f684431c5e34aa1ddc075045e2b6a1c5c7f5071607b41dd84438c9a36c21ddce2f28da2e521c5c075192e1d6c65c417d81ee05f407a87f5071603dc03c831b0776424c4808a7914f62eec219c1ef02a90eee03c909311fe434c91e8b80871701e407b807501ea2d7c0b897770fea32e21a3c07518fd0ce61178ade85f701d45b38cfb194103de07a87f505f601e484988fd21fe4f0c07b822f067258c458f433981ea03dc1178079212623fc42388fd113646c441882f314622c0a17dc0f50fea03dc03c8075045e58c456f42f180ea324207bc0f50fea01e4a3080792c622e3a07ac07901ee03d43268d2a81eb03dc07a8d5c82ab424c480883d11fe434c42388fd21fe07b42e08171134a06749a8935913fa071c0aa41ef8d6e26940df878d256103d607b80f502fb08bc57a40f580f203dc07a831b02fa11ac0f741558e960714bbc80a702aa19c20f7d09311fa17048ad8901107a23fc869884721fe07b45c08a1b143e05c44d2819d26a24d644fe874b038a5de4053894902ab00f440a88810ffe0bec0aa417d80f203dc3bc8b81037e354207ac0f501ef03dc0be822f258e2c120bec0f7045e040603a8ad481ef03dc03c9197258e2e4207bc079212623fc42380750b1a2d6207ac0751905023603a8b5880f714bc07a407580f601d42eb80c905e2040411487e3035603dc0178a73068e337c3de81ff0c7219ac313856708de23d42de86dd0f0a1e041a8407580ea03241dd854d018e170430b84430c7901d601780c905e201ec08082290fc6039c0d583bb19be0ffc90888f503de176403a81030ffa10cc0468cd51be502360178a5902fa2a0203ac5d9042e23d43de921104520ffc03a8cd1011a004423187fd0672414459c4339867e0ce47e841ef85e2040401780c900f608a43f181ab018e337c47a921103de1ff4267838b0867040c1ff81ff0c521bf4be58e4d2e2507be080802f01920bc403d82290fc6039c1dd854d0b82185c31e8cdf0f7a240446488fd11ba0ffc3fe84b11cb212b422a970f137e07ba1ddc07b045210ca0c2c18507750e2e03d80c9005e288c0518d651ac20e2c4de93e324221d1c0b294bd07620eea1c5c02f1aca3584696817927c50bde32f86650e2614720f7cd631abe140c6b041978c2e07bc31f41778c2e1b92080c02f0192353c07bc5cb03e6032403d8617005e065c17b838b01ee040431e88ff1202211c8d888f302ee491c22c84572f4647a46ee8e2702ca4a74a014457819207cc0cb82f7071603dc30b85cb005e01ec080863d11fe211c48088f302ee46c49238b191666115ca0144598c2e4a445cd41778c2e172c017807b0192065c17b80f7020218f448088f311fe211c1c5817703e606ac5858d970efa337c05084591b6a22e42628db702ca161c86b87470712347222cc02f149617640f98b9b087247bc2c78f0f02ca06043a38db704121e4437e8fbc81ef05dc064802f01ee031a1c5c2f7032e172c064807b0c2e00bc22c80c7020218f447f88472cf25732080c54d07162e6c2c78181020111660bb80c9005e03de07b8d2c832f172c0648617005e0bdcb6e863d11fe211c0cb81651541065e03d8197018e0bdc28285490d6e185c2e5802f01925b7431e8901119223cc0d587fd0c4e59fc1c4845882d705ac2e1419785ee185c0bb80c9005e172cb6e81968a93185c2e5802f01925b7431e890111e623fc8d890d3108e05dc03d8db31bb6491c93f94031c42031c3a3862b23d1141630b85cb005e032417b96dd0c7a240446488f311fe46c4869884702ee07cc03d81ab075634b4923927f018e133c35b96790bae00bc9fb84590c4e083459980cb1c4d133e01780c91abd11662eb81e927ee31f222bc6cf0415065e0cb863c888700bc0cbc8ff21a649fc696417785ee01ec0f98347242a065c0bb410192f214dc1c58101165e040c85f417780f605dc0d596c08867032457b41018a4e153429b838b27ae2cbc0168101217d0e2e2a68a9082ef05dc0b282f70c2e172c01780c92dba18f447f884715410cf61d884010f0e0e2ca9b417780f60d1c90a80c70abe0bc43d883b10c2e172c01780c905ee5b7431e890111e623fc86988cf11fa0c6c0f983b5037a18e4316833d08861d1c639857302ee115c66f82570692276418c8023002a07ec21988c109561f5c3064433884a00bc3d587ad08661acc35b86b514fa) (q (ReplayFast.packedGroup 6 0x23ec47f8847236223f444d87a30ead109622b8bbc868f2f544808b5b1932232441e8e4285e3071419f8073261d0976a7b913317a905c66d48bb31c0a05ae4d591bc81eb1f8469540c5832e1fd403c85c10c2e18fc47f90d3018a49fc69d80f500f2170430b863f11fe211c0cb80c505e207b407690d324fe23f412e845502e21edc48088c9119e237487f877912f6282c5be8a0f1a660d1c69880cb098a05ac0b295cd1a5d0d1e2e086170c7e23fc869927f120223cc66c903b0e8e5c3c3c885731a5e1ac421785d922c10bc62e086170c7e23fc869927f068d05c62e086170c7e23fc869807524fe03de1788c7e818b01e42e080f50c2e18fc07b845503da044406281970fea23fc86983bb120223cc0b8842527021df46768b912dd635fc1d782e902ea1314500816514e1109607a81ed2f46350a0b8c0790b82185c07a80c5032e1fd431f80f711fa07b487f81712702069c3be8ced269650bc82880e71b0e1d1c85f970f1ae905c60cb862900f2170430b80f50222031431f88ff21a60eec07b88fd0a9a07b44238cdb20a21bf43a38573085e2b5c0618f8509e213d42a784ab23a6351207bc0f50a9a01e430b85c10c7e23fc8698171125e1d1c03a8111018a065c1dd8901107a233c02e905101ee4ed45ac83af1072095c17481fd0dc2322430b943082e301d406280790b82185c07a863f11fe434c1dd817116b20ebc212816501ee1df4219805d08df0ebc12b82e907f510ce30b80750a9a05940888c870aba5c3c3a3857106a64f2c829442580f205c40b2861700ea170406281970c7e23fc86983bb16b20ebc23790510e8e15cc21780750c2e18fc5ac890111e603dc3be87912e1e1ac4a448c8687f73f4453240c5832e03d403c85c10c2e18fc47f90d3018a07b41fd892f281615d42628747018610bc21280c31aa64f7466e4425832e4b1c3fa8d7f27ba33b21fdc079032e031421287f508660ebc6ae81650b82185c3ee84ad19ba55f4ae683fa884b031421980790b82185c31f88fd21fe4f0c96381970fea065cb26816500f2170430b863f11fe434c1d78d4d084a35fcabe95cd0e8e18646ba442599da05942e083af0dfa5bacabe82e92b9a557468b89252aca035c181808b1c690316237861700f2170407a863f032e01d43fa84fd125e320c30b88ff21a617042ba8679085e10943a3884711fa47142af80750c5a07cc10484c5018603149ee8ccd13ba1d2c3d492bf11821ce49be44fd80ea320c219846f032e1fd40b283af00ea13f427f8c9282d71adc0b544ff81ea15340f980790b82185c31f8909105a240447988fd238a04442af80750c5a1ea495f8779191223049be8c8b019612ac382943701ce1ba227ec1970fea01e42e0861700ea324c31f88fd238a1ea495f937d19161c14b588c872e6e1d1caee446f80ea31aa1c5cc97192a486c65142f19a564b1c69d41f7acb618fa0cbc079032e3a1403c81970eb60bc20cbc1f71a7213fc0cb850300f203d40f684fd03ee0e2c3b885c10c2e18fc48088f30866578466c8d31125e05942828d29034e11bc9a596531a5d14160518a0d07e60ea4ae787870c5e451438794230dea446c12d953f13f5140e03c85c10c2e07dc31f88ff120223cc8d888fd238a1d44a198d3a832f01e42e0861701ea07dc31f84ff11fa34cc9e3819689ff0d1c0fbc0790b8203d40fb838b09fe10cc93b85030a0a07b428e81a72696039c2978d73217e35f42628165101633aa297c6170efa07dc219970f0e8e33ac6c495dc8a3b0e2c21984ff24ee07dc6a5450582223614b13934a8a0707dc17844ff80f217040fb84ff00ea185c6488d4b2702364a27fc433075e0e2c18083ef035e13fc182945102ca01e44978747251d07de1c5843303ee49dc1d7850280bb01d402e450380f21ef41f9807500ba5ddc0b281ee88df1df49e941f788de0e2c0fb850289fb15342e086170c7e23fc46784fc8a07185c03c85c101ea18fc47f90d30776233c47e90ff03da15342818d4d034e4d2ca1780e71b0e42fc6bf84fd81961bb499484fc8a0701e42e086170c7e24044798d4d0efa4f4c6ba41f783ee01e227ec5c10c2e18fc47f91b101961bb44af87c7098911be03c807503ee324a22cd2c71c790e2e1c58d391af234ac1c5c46f1ab611bc22c838b0865133ebe187f28717108403c85c10c2e03d431f88fd21fe4f0c6a592c71b2643241fb83af035e0c1441880a311fe33ac00181ed21a60e2c25895dd02ca076c19d940b098a030c6be82e10dea45f435490b088df01e42e086170c7e116448088f311fa43fc21984cf08de58c469e97770efa05949e9880b1aa1133e21980791af207dc6ae84cf1af20ba466e44cf80f20ebc0d78d7919ba0fdc182883109623374207c40f2eed12c6aa3876d21f24e72256cdc71ab911be66e93c319b5116603a8c9100ea35e464144578c2e4b1c9c08ba688ab240441e88ff108e23f487f81ed02e206749a8975126b110ce07a810180ea393a07ac0790c9a040407a8af0820308bc03c81011d0a01e4080909311fe592407a95e500f10ece06c80d3173248c212ecd3b037f456c69441558c76331a080c0f507660d1a07ac079212624044798155020206fc58287f501ea1df458193d32eee2be40b2880b15c103d607a815500f2115457941ef8846025a080c15501ea01e42e086170202) (ReplayFast.packedGroup 6 0x3acaff88ff108e46c40bb822f0a821bb40b380cb02aa49520bbcdab1a4a374a075c0c501aa175c01c80332bfe23fc8d880eb045e05dc0b3c8d1161103aeaff88ff2362211c06285d703da185c6d5875324ca083447c86cb1c1a030c0b286e11a164324a0082e904fe0b8206ac033007207b406a88fb1e2a23fa01cc03301d600e47ba8ed71a8500e60758039075e03140c485d703da00cc30b81f12bfe23fc423822f047e059c2a180cb041508fe42381ed0c2e2b94a718543041749540b6c6ed02ab46c44679329223205520b3cb1704ae57743be89d90e8e06a4b608d8081d700e40f68033018a08bc07780eb0c8e059cbd18b0482cf191c06280ef1afd03ae062803901d603be0c485d7150606bc1d785672fa20fdc864830504fe3a4c1a9876b04b903ae0f88039018a175c11795ff120223cc47f91b1108e23f48e285cb03da185c57a8d5d0a821bb492a8167286500e601980ef007203ac7ba8ed7175503ae30b8b57237a23fc7ba884723621b1c680403981de3dd401980ef170e1e8c0f686170c5a1734b1b819d237a2f54a7b934b11fa23fc0b28747014e226c2138847236200e43e682f3077a08fc72b887502da03ac72240ef970223ec0198d530fee1f7403a823319ba0bb407783ad1cc10716329865b1ccd03c62a9845f1db6066a077c11111fa43fc9a880e72536240c4918617005e1bb450f83e914362294451887901de355417385251d3a1c1485e8d5081df206437688fd21fe4d440ce85cd120220f430b802f0c3e03bc078816d05ce071474e894883e300cc6a941718a823b9ca7993d082cf1d1c0aac16515b21622080c0751a0903566d5816b176900ce06a8d5b01aa05540f6810100660314695816b02ce12cc2eb88fb0ea6349447f89011bda23cc46481650a9a2e6c2098dd082cf04040b380d502aa031431283f717020ea4afc836082cf03546ad80d502ce05c493281f082e305540f680d50066059c0b580c524ca2ef447d87530a9a175c47f89011bda23cc46481650826381a0b3c0d5020234aa06ac0c502e2175c06a8155020200cc30b8d3902ce082c5cd816523d2211c47f88208417044447d88931202379c65488f311921adc105964a82cf04040b38171018a189430b83a907ee0d840b2891923d105c608080d5211d059e06a8155258e364a06ac0c502ce03520aac075190601d4648815502ce03120aac1010066031431280751e1e4dfc64c847d16b504061788033018a189406a85d724e206242c28747173610bc08081711c09040630b807500660bc406280d50c4a49c43a381891736175c2c2842f02aa0ebc9b981110202090447d88fd120243fc9e18ca929fe379a080c61700ea055422c810112150556663810102a90bc601980c501aa175c0a988fb120203142eb81890c4a49c45cd8585085e1d1c2a694ff1aa1097631b83af26e60fdc3c3848d21922a0c86686ad2ca211a20b8c8fb0203153435b93f312010356080803382e2356c2e580d5250e240447988ff108e05c401980c50c4a08bc12e8b092c82499447c8b17165205941d483f706c109762eb862511b206245cd85851646394c2b040d582e200cc03a8adb197201d406289db01aa32d42eb86170c761adc2a388ff120223cc46493f702ca062464b87531bd905c606280330bae172c30b8171258e4a1c12e88fd11fe43fc42393c3045e189459e8981163e0fdc1d482412cf20d82120d0c90bae159c24686ad035e0ea441883f70c6e5f543128d2324e20c1421a9347084239dc0718d1329b62a72105c16527ed05c603a8c91018a00cc0b3c5d702a7172c12e403987420d32019c0391ab6054c0f6803911f6240447987f7018a082ca9d82411612059c01983472b7205c20b3c1ed038623ec47e90ff26a2039c94d83d3120220f446488ff108e189430b8d1305e2059c0b842f1a3de42fc3cc42418416054c01c88fb120223cc062824105e22c5c4fb95b916450bc647d8901107a232447f8847018a189430b834702ce0bc21a3c8fb11fa43fc9a880e7033a240441e88ff108e172c0628b9b0aaa0594a9481c5018601cc177814e85e3374420f82ef1cc109060a9820b007223ec480883d119223fc42380c50c4a185c12082f102ce2c8a178c0c52c862e6a120c3a125360f4c0ce88fb120220f42e580c504820bc46a8424191f6240441e88c911fe211c47c80c50c4a185c219420b80722e020a9c07500722d7c65c80752a76325c47d88ff2362211c03a86e318e100e62e5820b250e23f401c815319f6351c69c820b02a600e458183a125360f4c0ce85cb250e240441e80c504820bc62ea8b9b087247bc2aa816505e109062e59287120220f446488ff108e031431286171ae6059e21988f882a72e3c01cc20b0b964a1c47e90ff278623fc8d88847113607cc26180c50ade1e8c4c5937f25c22f5401c874902a64d440b39111077a09044428823277d054e01c87a311fe46c442388fd113607cc88881530779082e3fb80c500ea0d1c5b382fb15be23ec48088f3041632bc4fb8d348417031431283f70742082c2ea8b9b087247bc2aa833f24b2520a105c8fb120220f446488ff108e01d40f980c50c2e331c10584338a8e1adcb0985cb1a310d1e2e580c50c4a01d421988fb26fe3c3c1a392e08867172c26192e117aa1d1c0b2843305e6107c1a6443383e6)))) (q (q (ReplayFast.packedGroup 6 0x41c66b43338b9647ac42094bf2d5e531462e43319a920f846474207834205bc2b781bd0ba61df426d8cfd1076211c4448207019612b417a8cf906660cc47208747086e47bc9448e3a895b12b470b44db96762c94311894689a301d406f44b387ca0f8c5f144ad97720de46d744ab989630bc6928c2088fb303460d8459a6fe302222bcc0d07c6307222ac0df1831111e5f88c69187631248db8c28887f2c9459d8b1315ba46dc58e44358c1217e427782d509d910ce3db903b0c4e5e3c2c390bb09d610c602881f486830d04b4a442da6623022215c4df1c29109e101802309a10fa6bcb8c80877b2da4658947519450dee60e89ff181506ce09b814102960b5c170842d21d21bd428f85f506f5061602286f6804f009c00d80130046059a0bbc1b3030a05da1d7c5370a9a2b3a1d6cfa90646405a1d0c5cb0f2a24ec8f5863f0c26304a1b0c5cb069a30f49a795f50ea6584c0b288ff1866233c8d885d5173616144748c34869b349460d4347968a34945a9433983da35fc92a8b0485f749bc6c742f780ea0bc42e680750c2e18fc48088f305e205bc46194710b3a253465742f1a6ee2d9a12ec0750c2e29fc5ac420ba93244bca4b41b3ac020dea0c2c62524825254a8682b3002a03840fe8687041505de2eb8625248205dc2c48187210e54f40fe417782ee111c026820a82ef03840fe86890415041608289a082e3593c12d8259268e2a2ca0289e5070105ae06d82c9292a5a52024c033030a031403a87f707e61ef4b2782e9046605ac66986f7009e011400c804907d60aa414f82d705c21e1cae78273260203c4448416b818a00cc0c287f700ea0fcc17482330c6e05c4a08816b02ee4e0ca09876f013e0fac14f806d2ae105deaa594112b2a593c3de85670f0e573c88d8715076603c41709565293a0244312862082d7552ca0895952c9e1ef40f685670c2e0964a218a8b268e1ee41e392410c0e0f2c38a82b30c42080489c93e1290a2024ad091a30a4e43cc32082f711fe05ac12e4171818a00cc0c287f700ea0fcc17482330f7a05c4192817703664ffc2d38785055a16243419382836701d411987ed05ee0a7c3608f8c82ef1ef43c3911b0c5e05dc15481370296024421681b32d4a059a0bbd5cf2c9e1a740bb86570cfe0ecc17041779cee1a5435e4171818a00cc0c287f700ea0fcc174823304b609640b882ad27fe05dc17895ff11fe46c43a990631d063fd2178c3f327fe01d417482332c9e1ef431b80c50ace0bdcbd082a7026e052c043842d2272059c1e5815f0622171c35382f085ef18dc2b3949f00de01b4ab882f18b7a16fcafa890111e62df415ecd292b7234ba0bbc29702ed0ab6b2785a70f0a1e0421f89c50bf2171a0bbc6370ace1fb434e86bd0baa2e6c2c491f111561254920949502be0b240bb814e82e309643de863703da1e1cae7911b0e0a06cc1c0830b02ce10ac21489c51d36162c2df86252bea23fc8d8817102d623444ce4171949e294435b8170836716a40d989c502cd097e9a3873f09a509768d885e88483593c16e82e105660ad412c866d216a0b6a11fc7270e563fba0f8d2110312175c93897ab06a60d342fb842904c207c47e88166830b00840628033047e1fdc21080ef0f7a0fcc31b83af03124dcc2eb856701d61dac0c280950116074c050949f2b161b449a392410796397c89c418581d61ef431b85670c8616ec0d693ff07d64d1c1e392410db20af2075c7bd0312175cbd5835323e60614214910f1fa20284a4f80eb054d08fe21080c500421fdc07780330f7a0fcc00183af0312175c2b3846f2bba095c04b95650ed6074cac5419d9cc23532010c075004208ca0b3d64f2a71008620f8020807317340ce88430dcd008601c81ed006600841e983f302cd017634e93fe8043008401c805c81d74884b27802d22720f2c1e68309057250f2010c0330fee1ef491082ef007238dcb2782570042052c0a08137010e10b4acf82d6804300e401987f70f7a025c12b82ef018a44dc14f83eb04ea008435e95651122097caae81650186172ca05402180ae008412b829f00de01b413a86b10fee18dcb27811106360ed423585d50d7655c491287770f021fb415a8431217a0b5c0a384a101d6059411f853d1e12000442d88151f2e0ab47a9423f86a61d1c30b85cd23221b9a105c2d705c20ad437f41f186764e842c441bb85720f320b3d20502cd05de2b3848723c206ea0b3c529172105564d0813d05ed03ae16b82d90186051c06d81310d12542c26d971b281614842e6853c81ab13b40e684ee80730e8401983ef06020df430391db2c9e031403a82332bfe23f487f87f70f0e4a64ae78421131a4cd4754825704e643a4073842d2346052cab2403381aa07cc01c803300ea055466580eb2f460ce2075c075007205540758caf01aa0bec5b383ad1cc20ba4675415581d6035401c8d8c81d701d401c8c9100720354075822f03e600cc6be97a3160503ae0758039171e06740068d3881d701d411980390fee2e3c1d083f71e961e1c01c88fb19d60bb4480883d0b9600cc0ce80a304ae071468686ff2eae5054600932d04bd03566ad803981d6035401c807526fe31fa075c0d5007200cc7ba80752bfe23fc8d888470c2e1b1c63a40d580ea320c01cc0d5007200cc9bf8d311eea035601c81ed0066031430b80d50bae) (q (ReplayFast.packedGroup 6 0x2ac12b82e9083e07c4198824b02ca35241848cf917190c2665b8bb903da174c85c424b86920d4c4ec82f30e8e007445083eb1baa2ee403990f483e303ac04b8033015607c46cf81891baa1df40e441f18662095c20f95dd06921d1c17988a11ab1025e05581f10fee0fc4b27822b03fe095c174841f11ea13f43de82171da6025c0da82b506125c04281824b0c4a14d4be38633287a062cb8389688497288421141f18fee02ac07583f30f7a08cc93b805d00f2065c20f80970d62108c0b286230ea225bc3be8d4880bb49dc3de83f3083e159c2eb818903e2025c237876b00b902ae05587f6848311fc12040ab81d6092c0198d3701d602ac1258033083e0ba41bf822b06b50dfe1fb81c30f0e1fcc1199187150e34dc86481af0f0e18dc3a98ea1160201e42eb848d02163564ba38e3902ca030cae68a8d0a1e4eaa1adc3791719092e05583f703861e1c3f980eb083e13f41ad837f03fe08ac93088f51806092c44f85190a3634dc0db83f70f0e070c31b841f07da159c30685bd0af215ec19282cb059216521bfc35b07ee3d2c3c3911b0466461c185840f012b159c04a435b87ee3d2c3c3911b018a01d42b38233254a0256be885d7005a123404a8187279d02ae3fb80eb02ee116405584ad049610fc1ad824b095a0de47508753071e01e4265837f17961adc7878bc4887f36845d08c9b148e06848bb84cb0efa36ec9c68dc086b70de45d7424b8ac62aea055c0eb02ee02ac1e9824b0eba34da055c0eb02ee11640e1862305d2107c115843f08fa175c294835b1b42327c6d784cb03da02ac9e18dc10e8e214c63791f286b7188c3a9835b1baa132c92397471bd2253c4a581651e1e23344798b071bc90d6e1c78fdb20664cdc545835b0fe609fc10796bb1e0914a62948da1193e36bc9e183e110a6211c44e925a8a53175c31187530a5214f41c78de51baa132c2a592472e8e37a44a7894b02ca233447984128a7b40cc99b956503ae565a294c0a105521ac42948dd509963c3c6f445298ea60e3c1bf87931e0a3f6c65b8931023207b40d3934888fb01e47508da1193e36bc69380aa88b303ac0bb81c305d2107c1f984fd2c9e1164119949b291623d4859850d056a5c0423e85078a6a140c12d82590dee0ab49ff870f0a0e43cc2ae939f18c9141e2ea845f138a2662281c2a1053e5d5ca3782e088fb01e41f68d271b422e8452392b288b30ba420f83f309fa03ac0bb8063081f01e47508d3682ef0ba420f8033018a01d41f984fd0466018e2eb964f0ace070c31b806304b609640bb805d081e17e41008e5f02ce022c0d682a700de11642de41778bae159c23e81770d72103a23ed64f0c6e17e41008e5f02ce574c22cc781244a0ad48dd440f8796103c1e682b52c9e18dc91293ff08b21aa43538961054d11661e683cb2c9e171c874831102ce06b4823405d8c6e562c35e85bb00b905de1e58177081f00ac334831482ef0f3415a83cb2c9e18dc33692250622574c0b340638bae070c31b81770c4a103c22c82a100c60aa222cc5d70ace504c549958b039e47c2207c0a123de0aa41f5876f2ba50fee20f8506861b095c20f835302ca27e403c818b04ae0ba420f94eb23de54f4500430386a6056c1a541ef8efa2404a2c8ce282f705ec60640eb8fee306407581ef06060c341fcc0a307ee107c0db830504ae0b6c6018f4b0f0e446c17481c51cee343437d86870cfe493cb768045095252e4872430d88fa0c0e18180eb083e07bc60192611966573c47a822b113e144c60c841f0a9a30245a0839b20550c0e07583f7083e07bc0db82db26e2300c7a5878722360ba44b38ad1061a2b241fc8257060a0c0c0e28e771a1a1a1c33f924f2dda011401684a9015e43921fccad126fe2b12186c41f0f0e08ac5578c03036e18dc9308cb32b9e23d444f851b158a5e2caff839b2d26240403c88f31d36407c56541ef846630640f780eb061a1164606430d87ee107c8c381af05d203bc18280790962103a0f7cc19083e03ac1fb8787223613f4174918706160c343de95cf035e3a545618f4b0c2a2f7c0518c09043200b460a809504b21c34a1182a904be19fc2e8832481d71fdc60c8c0b158603ac0f7822b0a9a1854174841f0b961df431e890111e611f45a08e13213107be56180eb07f20ba420f81ff0f7a08acb80853d120223cc41e90ef168103ae5ef80eb183a140c56140eb81d614a45ef41c980f2186c12b82e9083e01e40e4875127061ac42a1842281d708cc0f78c190ace1ef41f9863705d2107c2e595ff120223cc2c4809704ae03ac0c486b107f61d1c3c893fd2aca1ddc4b041ef8f7a0fcc60c80790ea2107c497816503de16266058d25181115de85193668ac72c4c1bc8b3a8ac315841158b43168e2d4c9bf8b508ac32fc45f98be126fe2f922a4c22b1719150e0b2896e869f0d3c6c843318662356229ec54d27a10f961f28c0c8a5f1ac4ad84529983257fc47e90ff18164f0c60645259b220f8c6ac43e79b220f9c647451d80922e3a282c0331b1d140e60c9209181513fe0198d58869f188c1a744fd87e61ef401344ef9c2e224c6f844eb97722f5c5b291b7175d11c622384eb09de11c43f344db8fea136c61a8c3f1cda2f8a083c033095a213c08344efa6fe30f2275cc2f1a4a312a212cbb916be172c21244db912622545fa41079be2) (ReplayFast.packedGroup 6 0x3d2c0db82db06a201e4308842c81d3032489f400f82f605d411980cd01ea098c580805d0fea47d41198c8f0ef218c40de87f506aa102c0f68a39146a35643f0945f26121ea448693af1262211448f895712b6164c2cb81a3034a039c074889d01be0c6c90a80790c3a03b42f7800f1002200c403889710ea221413b8d7b095e0ac41df839f0e6e50fa13bcd83098642fc45383391ae1098e02e87f502ea08cc0bd8d9101eb033402e80c50fea107c082826304ee03d447d8901119223cc47f88470bae185c2a68c8303e647a40b297a32b9a32242098c8681eb23ec47e88dd21fe48542e581af03da4b1c07a8a1d0a9a25ec6aa82ab1aa20284a8790d72af2059418884c51aa50aae3bc861723025cdc196964a84ef23ec47e82ab15a9098e47d8901119223cc47f8847018a175c30b8b0504c632ec2a681f323d25e8c0b28ccd1736104c66442638c2e031447d88ff108e2c1448088c911e6175c0f68d5d0a9a47a4bd181651afe2e6c2098d7482f705d402e87f518323074561817b17bd05d621080cd046601743fa841f07de0414131830d02ea06bcbd6964f05b6427c12080c304ee01e464781ed23da34da13bc1af2f5a593c16d909f04821edc01386270bae4a9413b882f2c021d940b3837f130d0c362e58421018a4a942eb805d0c4e107c1f781af2f5a1edc013964f06f609dc29387d50eca0c340b389870cb60ad42e382d905ba5d3c21a85812da10dfe25b96d104e2022c88d82b50dbe160487985b710250dee06292a50bae189c20f83ef035e5eb43db80272c9e09dc3ea8765061a059c4c3865b056a171c16e80c32da205940f58936861b52bc41782e084ef4a9431381af2f5a1edc0138433217610f4b3686f3130d098e60c83090466108402e841f019a0fbc56185cb2dbe240447988fd0ef21fd408287b7004e098c3a387d50f221ac435b8bdf11ba43fc0d797ad12f6304460a82410142435c4c7854f2105098e0ba81af20a25eb43db80272c9e302416d909f04820384841850082eb06bcbd6830123b648444ea8e6b04ed033606681751a92032460541c5958e01d458e417582ea08ca0dac7470ed2268a066c17504c607141bd830d0466017420e8c191b22107c8bb8d71019a356429287a90aee223a066c0a3083e1edcb27948b004e0dfc3a380cd244206d4abe8099011e498c0c740cd9a6e033403c862727250dfe1ca877d0342107c87a924d00e605bc0da8d36861b05d411980c906f6098c1ca85d30efa071402e841f0842107460e830d08ae29247ee96df0e465612186c41f0f6e522c179839506190dee0ba8233060a2c02131c17504662e34103c0c9168105d6103817504c50ce636187070a965b620bac2071a920ce40e2820700ba05d490a80de82eb081c0e281751b2239546ac4175867207b40e2822b040e01741f381a7042a01e4580841d08422154479841f019a17141bd8d370efa069c6bd93b702ca095c0ba8a7103f90dee0d382150b8a1df442a88f30dfa41443a387911fd21ca482743399832081e115805d0fea081c56a854d17be320464985cb11f6031430b892911fe240431392150bae31fc64188f328061d1c82891f12f1e5d94644420780ba1fd41158105083a0dfc103833906f6185c41088fd21fe0fb46a689351a790fb684893c31ab90ce62eb92152c9e0dec0f68617104223f447f890121fe237442388f3067235343bc897b1a8a0fb48988d4287db172c3db85d70c4e159c828858f24a61d1c89c970f0f22022c2978d408673189c8488d3b0b96500c3a3905123e2059419c437f818a0dea1a7c7790b964b2c2f089528623153c2f54309a27e0172182c0c915850afe34b82c085571f8457a420795e62c044ff8b04838b1fd402e41778cca071204bd5d71a0e4f8a031c3e12786265442a405d82ee0aac0318207012e1fdc02e81971b1d018e03182ab812e0afa031c1770fee018c1f7841f1e96025c3c3918709fa446c18580951b1e025c15542bf8a0a306a103c097183505de04b8233183603246c7406380c61fdc0bb82bf012e0ba420f8309060a31a46f88bd7071e081a182c305042200cc2558ad3187a20d42b082f5061b15343be9527034223f4480888d11e620f4a8c43098386159c174841f07e613f4119949b2c9e522c47a850d2e020ad428340638fee018c15f4305860a13bc66b406380c60c22182c033060905de04b8c2b02ee372a184c09704560c140bb8cd709de372a182cc3d18562fcc4498c4a80c70ba420f83f309fa018a15fc0971b1e0aae0628c1a849730ac0cb8dca83e31b6c16041c984ae0ba420f8353060653a415f88e315da5544aae40d58c0e03541e340cb884e02ae86e9139005a0f2c18885c6812f02ac04b81f101960fe43fb416d8f4607cc12b82e9083e557416c80c3055638e44c58747108a0d2c44d955e81d733e46838dc8819703ac04b80331a92032c0f880ab045603ac04b80330efa07245808b8d14be45dc0d083951af64e346b840cb83e202ac11580eb012e00cc3118dd5164a2ee43be917703420e547019269061a01e43a3938d0baa42649268e091266032c2a2816c83e303ac04b80ab03e200cc8fa82e9083e0d3c27f41f1812e02ac12b82e9083e07c41fb8f4b0466432407781af230e09cc18284b12bba076c0eb8d03180239dc0e2867f1a1907c607580970066))) (q (ReplayFast.packedGroup 6 0x1fd44e7800f05da107c3db83ef0f5e082c3a387d50f2a1ddc88d80ec8093003c11680190fea0122065c7f5003101260ba8019001e2d5461f80492d2650a41c6942700f24e3431385d518ba4aa49ad40878a8e0d3a031d13f0031012661f8bf518ae069ca1385cb071e114490985dd0c2624c462e92272c2e318200cc00f045a006201cc8e517c900865a0802117bd00ae00a802b02b62562010cbdd181500663fb8039009200840658d8f00720124010800f05da032c00c8257083e188c0318cb703e6021a031c62304ae003c176841f03da018c043c7a302da1b843e68945129e226c426898b25d6030c0b282d72ac20d22031c0190196356200cc00f05da08bc20f83f71e963b4c74a91ad23b60c0476595cf010e095c75482010b7209ccb7793010cd20064031818e8197107c1fb8f4b001e0bb401981971d2a46b48ed8ecb2b9e021c3df82571d5216e4139930100c706ccab285531cf1008601c80490042032c07a8063195a37c46ea86230f4605b437087cd128a43fc1988e6880c7095c20f806319ae03ac65b4063872a174c20f8063083e095c0758d5880c7385c1f0919d00c503d60108c8f0196008401c8049001e107c12b822f17722ebc17f8bd68197008401c80cb01460fcc3de9221083e003c17684fd2c9e095c4048c01053e1ac41338d491d9e16cc49d82f3108239ecb7740cb8de2003a010c0390092032c010841f001e0bb47308c808043003c1178021001e0bb420f870a819700e4024800f045e2d640108b8e809330640248c1a810f003c176841f1d2a0c0476584fd25464a3c12b85b9216a5bbc09b813d00a21284ab240498b96185402495ff11fa23fc87f90d3010e107c1fb8f4b0072003c176825702ee095c00782ed1a1a1b846ab8c0c810f107c1fb8f4b0072003c1768ed31d2a46b48ed8ecb2b9e0eec12b8ea907f607ac30481990b7209cc87480790ec626a410981b301ce49d2024c1752bfe00e460585cb001e0bb420f81ef168100e605187f70072021c0248c09006634da043c7f70072012404380331b1e003c117835a810f012460c81c307ee344c382800f083e08bc7a587871836172c9bf86150ea657fc5a3944d120233841cd816511e601e480f8795188203c45cd8c451556310a024c3f70386344c3c380871a6e003c176841f045e30240cb88fb1206248c06580f5009234e207ad11b0e0a3d2c31780ed0dc21b3407a8c9901e247bcaa9871481eb151cb6c40ed9e9603a41d98240810f003c176841f07ee08bc0e18d130f0e021c065d4112a961c543b880271e96446c0b880f12aca024440481851731021e00782ed083e0fdc11780870c5e070c6898f4b0196061437b80e904b21b0436682a904e64a5a065c62f064a05ac12c824105964d02043c62f001e0bb420f83f7045e3d2c3c38191064a446c12c83b3268226ec12040398fee00e406589e30066021c4d940cb805619a418a800f2b2a10a400c81c3083e0fcc11786f72482162c73980cb01da2952065c0f5019500e601c810702f63684b8c8c9e82f7003c0198c2b17c2307c6108b57045e2d0a083c039010e111c0ba810709d505d6117800e810f00cc23840398fee003c1f9822f010e1d1c01c8d3701db30240da948702f500e6007822f019603b4aa58771068e003c176841f07360d3461e8be30c2a0d8401c924100e6097a043c00f045e021c69b80cb98322e341bc82fb19ad021e007822f0fee05d40d2841f001e0bb40e183f3045e068cb278c09036a516c8de88fd1202223447980cb04ce527c043827502f60e54767877d06be1ac4179833523960f1c12d895c82f7107c64a80491b45032e007822f036a46f448088f30ace0fcc176841f039209640b5825b055a1fcc0bd82dd01965e8415e41c9853e0a840a082e10d8219fc15687f2836b107c5d1804916b506961258079032e307c97d8b4282eb107c00782ed03860fcc11781a302ea03d20d1ccd3030a160c37b417587e6003c117841f05da05d4076c0ed001e08bc20f851d05e105d6192816b0386159c12c825b055a05ec3f98637068e17340ba949f050209fc036820f2ae2053c29382fd120223cc1cd81a3187a56e462a41a38ea63f9a0bdd64f059650348dd9495078e188475e417585ba032c153814b0736438a065c25b04b2593c14b869d21e6032c874855301fa053a07ac0790322065c4a1834681db0e6ca3d82f681d31bdc06c8dee819b180c2fe8c7725a5017656680751669003e07a80ed019a003c074841f07ea3d2c02e81b7045605d49c382db18320ba412b8d5903e6028c84f955d1a1a030c329936b00f207249ac90cf036905d6074805d0fea115207ac05d0f6e033400783f503fe0f3415a841f07a23b1c07680e91e9606dc3fa82db06a201e460c8d910ef25ec469b40ed801e1524074c0cd001e032402e83f5036e08ac182820701da03a402e93870b96107c7a5854d211a23f44808909238a23cc41683090ef20ba416d82570146303484f87a92aba34349be80c30ca64dac03c81c90e8e50fc3c88cab125d03a611580c9083e0fd47a581b70c7203a416d8c0905d21de4846890111e623f48e285cb07365a4ca1f91810f2e01e43a385670c4e028c6068c110f52175421e937d29324b4c3918fc301ca1f6a076c05d0456107c1fa820701d21de43db81ff079a0ad41e88ec70192) (q (ReplayFast.packedGroup 6 0x5949cb8b6a80670a7c13982a90f5e189cb2787b7078e0f3418583770c1200cc3ed94970baa2242019c7d52aca134c078803280c7189cb2787b70122027c0a58141030a44e419283cb079a1f5401c9445193a59da024c00d00921fd40018cea8093000c024879f010e018c119408dadee0d22031d21500f217043088442809301241f780870f6e000c205949b04660f3431c94450cd60012024c06318121084115808700c6000c5608c070092153403c90790c221d640b297372b9a2ffa043c063001a306a031c0750466031403a8017084201261d481af0c4e003c00188490f6e0fbcbd68f4b254a175c16d81050092075c0458e5d227200b40dd866c80930fbc7a58335053e4ad4a1e8271227206ec016400f8bae003a00bc00319d600363e28017032e003201cc3c5288a27ba00bc0170033032400640178f8a000c00b801900064a643fb401780062fdc00b80032f6a23fc4238cd9007205bc5b5403991f24a1492f8c6c80671c5c36f40218d0a43ea00cc03317ed005e11785d70006399431b80ef0386038c5fb83f71a2643243c385d7035e159c3e28033002e4bc498092a52192159c2eb848d00de0ea41fb8f4b012a042c0608912802f1f1401983f71a2643242b385d7091a1e1c31b81af00064eac890896308422a34570400f830e5742006cbf70007000c0658175001a003c6c88017045a323a00bd2ef171900360068019001e0bb420f87f50f6e005c9c383ef0602009c91091db02aa275415a898701b2098417087d50695005e00680170032107c3fa800f05da10743db80270c4e1da4828931d0306062c113815502ce111412b91fd101209d414f401780321fd420f800f05da00340ba801702aa15a40cf841d04ae006420f84450f6e003c176802724421f5440482d9056a134a006c00300321fd406f8c190007012400c800f0072008400687f5045a031407b800f05da006420f8769044e000c31385670fea0554441825724d6498c06988d28093021c0318049001e006411685cb007202345f2936912b647aca5f963f17d502360438063009205d400780190b9600e43758b470fc223f4a5f963f1699021e031800f045a00e41f2891b17c9008620f800f05da00e404381750196008404681010c2e01d4a6491c71202109473f929b194902360ce8b90810f172c01c800d0032021c3138175019603a403a8617071623ec04680eb120103a600680cb02ea021c01c8019001e172c6168c21183e26cc4d88b430f524b241f183952f66256c612938b23d652fc613408da58e35ba043c0c5009100e604680c50032107c01c80e900321fd404680c5001e0bb420f803907de05d4b278155010d00e6076808d018a00643b490510c4e107c98e8165007205d44738b59237a240441e81c7190103b6006808d01da00e42e581bf18fd03b600c87f502ea02340628627001a107c47d890101d61da4828931d02ca23ec480883d1722071c6a640ebaaae2e946d29613255217546df408d8032107c0468021009203a6180876915d102362e5841f00f21844010909311fe434c22e8049801a3022010c063007205d40104039845a003a006c00d02ea00e40248075011a33ec6414049809200340ba8039258e46ca043c7af0f6e021c3ea824101da04c40a081b90b6e446a043c7af0f6e189c083400d8072031400c817500921f743138617001e107c04383ef0f5e593c0aa80e9011a05bc006944d03321d1c16d909f217503a601c808711f6240447985cb009205d406280e923422e142a382aa81d31f7400782ed083e055400c87af07de1de43db831b0baa05ac3a387d50f221ac407682712f41021e01c88fb120220f4024817500ea021c1f48b58810f27fc8d08b7e809301240ba801900721fd40438cfb1721021e03a8bbd234232ea024c0190072031400781750fea01243d78155083e0bb420e80872c9e1edc313831b01d203ac07a8107841642ec2d482db213d03d63ea824081d7593c18d813101b2050437b9677076616940dc40e9807205d400c87f5018a003c02487af02aa10743db831b05da107c2ea816b0faa03b48738240809301d418d804923422e42043c7b70c4e0c6c06d86fd20a2547407487470ebe2e6c120825d0c2e4684558970f178d0126aab83bc807300e42e580490ef2003c1168175010e03ac1cd918118824ce45f440eb967e2d1cb169582810f00e4024800f003208b43ee8175010e5a4c03c89df01d6269c9c580f517d503ae1f286ea810f172c00782ed045a2cfc5a387e111fa52fc5a680db0c521bf416e91432f3500e6024877902ea00e45a0839b2302304201cc0190f6e00e41f7800f05da01243bc817506362d041cd969300f217540b587470faa03a45cd83a08073003c116804902ea05b40758087096600e2075c175009205b43bc801901d6041c03c942907364e3426d8be511ca1baa0b6c0490ef205d40b68107073646045f48bdd1865021e0b8839b0dd61dd40438be882e32d14b168b4b071e021a0b6c0490ef21f740ba831b0032003c176841f013e343c075807913be17549c58107073605ac3a38d1d243a30d20b5c6270f6e10741054107acfa2cfa075d1932d260e3c5a2404982ea0c6c00c800f00921fd411689cf139a2d545fa96930b9a0e6c03c86272c26315c2ea8333127603ac9c58c5d01eb184c43d40eb8c4e) (ReplayFast.packedGroup 6 0x52f20cdc0a30335081e0518a8e83df028c4f441df814625620e4c0a31331071e0518968837f028c3d241bb81462eda0dcc0a3079106d605185568367028c9f041b18146571a0d2c0a30361068e051920c833f028c4f5419d814655e20cbc0a32461063e05190b48317028c9cc4185814644e20c1c0a3292505ee051942282eb028c9694171814648920b7c0a3095105b605190de82d7028c84f4167814619b20aac31b064a0c840ad818d039e0c92091ccbd005e2faa020c67d008211cca3e961482172a1c38141078b9652fa082c9b50a7104068c596de81ef1e1c1228249080206dc1c340f581e200bc4d640f18006288a077d56d000903b616c80048007000c00240eba0a20012074c6512951038e05182470f41037e19b8c088197458cabd87430fb5032616e8004816f0b7c002405587aa0bd402a8410812b0f5490c82f500ab22a4458889b23d6015431f4033871a51ea002cbf700662fdc002802f2d56337a002cbf7005e001466f40558bc617841dc403380ea33a2016c77d20f5006e17180330071002e3c381af00160eac8df400b8c4e159c2eb848d0f0e18dc0d7801b005a0ff420087f100160154b9085870b0a1f5424a84852e7d015601684010fea08dc2b385d7091a006c31397d1001e002c05e802d0fe202dc93d80cb2f1e12143c381af2a1e3a4431b84950b0e0ff43fa9215029e076402a91cb07060bac13d8dc519be00bc5fc405586de0252005c02d0fe210041fe8787035e006ca87843d0bae5f4400787b10fea002c3138567091a18dc335914300aa451c93d80bb097e032c336978f0e8a1254748848506ca0dbc11b814f012b0bac42482a4810f38940178c5a80d714dc2a08d7680ab003c31381af0bae06040b1858506ca3a440f4402d8f0e18dc00d95d3035e543cbe8800f0f62002c31385671a261e9c3c3801b035e543c3d88d13001e485431386370e2a2bec04a401b8bae5f4400787b10fea002c90a86270ace123431b81af256a006c232966900d600b43f8850f0a2a183404a805502c2021a02ac6370ace1ec4313860d242a0604b90927b220e55ecbc7865500aa460a04ac7872515015631384f30882015466f802f012a03242a38bfe819300bc6024095a0b21adc5ff402d803606bcbe885670bae123400587f5001e119403580950f62189c31b80c9030200b45ce927b097a183405e80cb2f1e5e6431397d1001e006c0d785670bae123400587f508ca01ac04a80c9030200b493d86370f6212f430680bd0fb6032e3b2875f0faa182c33640c9803606bcbe885670bae123400587f508ca01ac2f340958016159c2eb848d08ca59a43d8800f0c4e5f4428d85110a2e25b4a8380b727d6161c72e96770ebe1f54b0b866d05761b7a035cc8d08024484254401b801e48542b385d7091a1e1c31b81af16c611a49d5806b003649842008c0312a20764043d1070b0d006e00d83ab0129006e2b385d7091a003c234801b0c6e1e1c5b197d10f62189c102866b010e130494a85670bae12340078469003618dc3d8878716c608143358627010e13043af978f09d21f6a043c6370f0e175c2b3800f035e4eac5b192150cc60c5c04340958f0e06bc8df86270ace4a941fe8385122609c404a40c58c4e568a060c36d06d60f1a048c24712b9005e1e683652455003e00b85670bae06bc73e80a5001e06bc1d483ef05b5003e00b87890cba06bc90a800f07525734abd82730705003e2b385d7035e003c00b408d93e601d46044017802e06bc1d582db0832023400b81af0182485432e83ab05b61e2413983830122022c00585e72af659a43fd40c1875609cc60187fa8123175ca00957b118e498411b408d802e1e2432f865d001606bc2eb921505d60bbc1d5827305b6396c1c1957b26064d043fd40558c4e1f5437e844d2f1d005e0d785d70ace005c42483ab04e6015463b82a080ab18dc3fd8005800a33a200bc7890cba06bc2eb92150c4e159c00b80552176161c3ed957b0bfa45f4043c3ab0705015600180a50ace175c0d787890b7a119c8be8c770cc2197c32e92150c4e0eac1c182a70136015404381812af654fc3db8508810f06bc2b385d70f1216f42338e7d0cc2197c00586270b0a59dc26e953f02c25302031c07513e501562eb81af0ace45f41d5878907060b6c00b865d0cb6485416e83c1116a0b02024c049200e403438e900e809301243938721202101260ef900880733944392872b210100ce391872d20f9006600c8115023a3cfa00ccf6102463c7200bc6fd0006002c0d785d70c4e159c00b82cd0faa5e3c0079282802f1f5437e8003035e175c31385670b0e5e3c218800f814a39f2006c14d0ab9002e31381af0756003a002c0190006005c3fa800517ee31ac2f88cec800b0014001800d08d9001602483ef00061fdc3db83a7000a0c048ed800b116e452447b815524ae42ec96c80790e8e0232002c0490fee08bc3db8003000a4af4019862723ba09942c585d50e8e33645fb861714fe2decb9b8b708067012411780c500f22d04b498c08800b01241d387f707de0bbc11787b70006102cab780050c4e055466c8063006600e402a890111f62fda01cc3210072082a02ac83d11e60aa435887af0c4e55bcb2787b70e8e559426982b9010e0f2c89c805502ca172c9cb87910ef22dea043c83d11e6189c185802d00aa))))) (q (q (q (ReplayFast.packedGroup 6 0x862158001028e09b47a2814b1e1a00c47f880ab1ed22894235802085cf05440c640cf902e206c40f887f117a033a000c42b015600040a7829704d9000682d842b01563da47f8811102823c3406d88db08623eb415b8fcb0c96205443c800105ce0a54817839704ae2e2a218c05f006a01fc40a881710da217c298442d8d020922215d05f08563c347f8814b256d10ae7f880ab1ed254b443788291036017c08882e901e73d140538a2b01e606f41fac21104690ba60a392b6815704f482d81311e8a0fd482b84c7026e3c3423a84f10276032405c826d1fe20ee46bd8d6d0a6e1c942518d7720ca1a1407e952b0d3a45d417480aa8853416c3928ff087eb04ec09880c9017209b482d8ff10772014c348872507ea419482f869d0db254ac874911f01fa02aa213c14704d910960a0826c846b000c11a44238e4a416a20fcd830a5a35ea1b2c32106c910762eb882f034510660ec8238882714ac5558ae2871b010c057838c87cf1cec3b9430580760c1205ec0bd07cd0c7e26c831e8823197432a840f82ea092a205cfed17a23fca063c0c707962dbc63188ef189d102635f8fce87f753940b743f98ebe1d940b3423f847e41643948fec87ef3fc482f872320c90fd6393872d1fe101767fc805d0e521c7c838405d80ba41ba1f9c2c10e32469a1f8c7270e3641021edc5cd240106e612c82a280ab01544f9417382e6305a02ec72320e501561cc802f02022b1c3be805523022caa02ac3990ffa1fec08080a50bb201740178ac70efa172c02a919316422bfc1ff81ff037104061cc81008373189cbdf93432f9101761cc802f158e1df42e5831b038603d40d5805523262c8457f83ff03fe159c313843d08720f6c02e87f31a3a1e043c287470372421c2c343ef969201d45e043ed9ace0bb603a8c0e830f061c17643e9813651ba1f3d17905810f96309922e87c705649ef43e182e21fca1cdc39907362d221ebc399071e30c21e8d26109990f3e0638c168797031c61c42e981b20ba21b0cf091f923efc7d38f610aca40fa177c361005e0bba1e4c0bd21e1003e3b2875f001e059a1dfc3d31a262932072c26101ca09b21dec0072e3d020601a80812a290eee85d80ca8773090c12380ec87674e1c0b543af801e1dca1d4c7d10f850e9e23391c2806f417c01b9056863b0c74acb43a19fd63bec7f780371f750e7e19e83958db21b3407643239d5e3a241918e80871b0184718407980f20e1e3e2838280f30e1c03c85670d2215ac12b87728717092c1c143878ace01e49e5860304960e1600183d680f3095c2b5856700f21a3c3b94079947a01e42b38293070a2414419438597160e6475840798b4216ac25286850ad6159c3b98a3d0b5e0e1486b8567120a27b403c43858b4216ac14a84a48707000c3fe437f80ea1f2a03cc079177e00bc5a7437b8ace5b3a1bcc5410a9a2b321bbc32101bd0dce1a9836a86db0dcc3c5436b864a037a1b2c34b01bd0d861b083af0a76317a1b0c3af15a10d6e5c58c2286a314ac97b434f8722488a06fc00301bd0d36530926085b7194c16d402b804600aa00bc7b7002d0d1ead79598867b53ec0764339800610220c1c0f5030508ae123822a8493092439f81668377199c0dd42d387460b4a103c263040d0c0600187fa824b0374174401980323ccc7ac81171fbd04760928f090602047477642e984b209b2092c2e902490cde12284f0866b06141e74301860244747844301a23a2a9a115c69d04550016180800486670e641c7832d9bc201d4618431f8a165d6218ac315065a3f8c7eb831f1ef90cb61968331063e3dfc38d8f7a86633f8438d8fe4865b3f6438d8fd4862b0c5438f87291f26409418f9044862b410c18a831f1f221c8c7ca4315a0461c8c81343119ad634fc64292e91ad10c360eb823886133ed423b8ef8848318e4120411d823a045c77142e982360ba2092cf21024a2a8a182c87d21090bfe31a95ec85f7138c26b42f783b208d2178c5410a8a2cc2177c2ef1c5614ec59842ef8a9a14dc59741018b9604020fcc61303f10bb60c08e3082530ffc3f5812885d700d412642e9a23a3c840898f3885c337f40178c4885bf41b47fb872b0e5241aa16ec6752295012639a8039a9e60bf200dc04900361ca401c42db8cb612dc0c5422da35615ca002c22d0009031606280048123024400240ab815600120bbc1770009084e109800485b3249400241fd83fa001216bc42b0009009e013800485ab576c00241f583ea0012103c20700090b4e22e800485a3577400242cf95d20012166d57d00090b2e21180048107020c00242c985a60012163d3dd0009067e0cf8004858b5c74002419d833a00120cbc19700090b0e45a800482d705ac00242bd8de6001215dc2d500090ae6168800484b3096400242b78592001215ac2cf0009037606e800485670b2c00242b185860012156c2c700090aae162800484ef0ad40024273856e001206bc0d70009095e12b800484db0b8400242658df60012131c6f90009096e12d800484c30b5c002425f85d60012069c0d30009036606c800484bb0acc002424ba0760012122c6fd000909060db8e7c81b7036c0024233a05e1e3c82f422f90da09b2116c25707460d22115c6d902cd03360c783848147028c066409181460242055c0a30155089e051833c8427028ca9f420b8146) (q (ReplayFast.packedGroup 6 0x415c17c8047203a038c18380de808b01047a280311f82017c0898f0d051e00348328f451f5a02dc01d829d0532417c81780ab10ba21b441f9307209e0d541ab901d07821012020c0411e1a01f40188fc1205e016c006906511763f2c15a8fad008a417c0408f69118e413c1ac826910d6217c1758251063639d4194853320ae3e2c2c083b68103216408d90572632416a03ec29b00823c341468fad00623f0482f8045a69a5e4442e4041801a419445d8fcb00623f0415a8fad053a0a6482f902f0d3219cc020904f118e3da4439831b065214cc7c581d7229d01068178fad00820d647b4826b0382050a020cfad205e0d644398a191cea0ca429983b522c63e2a01fc545008100c60069065050a3c34210803104f600fc7b481131e8a003483282851e1a000413d803f1ed201647d6828720be19cc11c81bd010211ac23b89110ab900fe3548135104e02da018c421050a3c3482d812102363d147b489d3050e417c23c905b000208e44c7854d0e9e00bc629400d807e3fc4211800d0e0a00fc0188fc105020fda018c0451e1a00fc7f8803102323da403e80a9800629da03ec03f1fe200c4172803f1fe20114786841b209e099c382800d0062047c7a282b710d644547e582af076a095c00183f7052a40bc1ac8d3f2f7a55143fd4045801a00fc7f882970e46417a01fc00d056200347e5828f04f63c347e0800d056a17240548f44801b01140568fc1001a09b401f8fad00fa26dc82b8001000628bc061852701ce3c3409394b91056130c48185df10ae27ca056c0451fe20034000826d1326000c000837f13e501f6022826d007e3eb420d91530159011603e8f45007e3eb4022905f050e0a6c7e0902f02a221ac42f951f04a239d41949057218a3e2a0a8d02f001a066c7d64045800601147868fad269a217443686b100fa02dc0228f0d007e00343828151047a3f020a8c7fd0ff61ec405c80011d86580c44f8283191a08cca8190670fae089203ec0451e1a00fc0068fad0e0a00047618003015a0aac42e8fcb045e3f0414389d313260a0c11990670ffa1fec3eb87d1191a0894a814045853a417c7d68673001a0a6481781c1049e217443682851f8208bc8af88eb1f9500fe03e8f0d007e0a64214403f80fa3c348178fad008a3e2c01f8151212a02ac03e8f0d001a0a2c7e08fad10ba21b48af88ea82a301f4786870504a65cfa022d02f00fa3c34126905f02d22174129807d1e1a011400681c100c20a2c0718fc102a2056c80e8357147e21ac11d84f70c9105a6126905f00fa3c34006902f038221b41458fc101be0114817800d02d20cfc521901c84a70a74076416980c203d41818168849b1c8482d423b849e3eb20e0c0611f5a14cc19480f51f1601140ad816981c60e3405b40aba05e3eb41289325049a415c82f8e7506521264055407d801a3eb401a84231fe24254143807d1f8240bc34d81690cfa19ec82b90670382093418d8533065244f47c541c19f5a003442e886d0337457c51b416984de0d6451b407d88460a6c7f84031800200860018a2e801b00847f884231ed200847f880311e1a04647d6803500b200340b481bd00fa205c42f80ac82d3000408bc003047102b69a6825120be4c6482b403180423fc4211800d004203b40598f691f5a00040188fc100be548c435885f04a24d4c82b403180421c1414583f6804300347b480311e1a0aac7e5916910ea20141428020806300347b48fad05563f2c056916910ea21dc4308829269a417c12890572632416c27d88d4801b3da47a2826d0062003478684210226033e0008a2e801b09b414e800d20ae417c7d68f45019e3c34089805908ee5c7a067c26d050a3eb482f8f4500763f046f5886b10be4c92006d05f04da003406782991e19033e13680cf102a21b46f58168819f00047a2811312d63eb402c867304da28ac0678f8b022e05a61418fc0822f00ec053823b1bd6094c43581691001033e7d68f45145606f40898059007600044b58673014e08ec02880cf1f8237ac129886b06360b9c40040cf850609b2006cfad20be19cc7a2803b014e09b4000902f019e3c34089805912d6045c7c5819b00fe11ac00687c920cd066e7d68f45007608ec40a88170ffe217c0a89615063644ec73a411780760ca40e088ed2c290036089902f0076029cb1488651046456400640f388d61f22067d02f1f5a124c1428fc104a60ca473a80ab8f923e2a018cf6920b63d1408b80a70e42417c82d8f6900620a1c7e0400184be0002018c05f13ad00866f58fc0800302ac7b48ff1000241940678fc11bd621ac42f803100423eb407982a30e4a416c98c825120ad03ce2128021819e00847e04031819e00c47e040cf9fe20004832872507ee416c1408426806309b4010c0ab1ed2017c7f8800120ca37ac437881b10521c941fb905b052e051c78680ab1ed20444079400180023f040108281004200047e08ff101563da4088905f04fe3c3402c82e91e8a053c06493010aa61544887905708ee033c4a440219f5a09b4010905f01563da40888141028e3c3482d8059153100860008fc101da09b406c80db26025be41ca8fad077202ac7b4811105163c3402c814720b6236cb8f90570d064494bc981712a1e066c1448a88800310ac34e80ab1ed2017c0888001028e3d1406480a70db2008440a8825115d) (ReplayFast.packedGroup 6 0x3a92183c4771fd50c0e12b917285f309b4aaa826085ef0ae4278429d858202da139c45f023d08ce1f982732e1108be14e82330a9a08ba112c225005e2fb217aca8302ca0624bbb8ecc85e31a2c29590c711fd0bbe55481ee808b0ed419e400380060112176c0031d150bae001839a85d3000c1eb42e780060fba170c003077d0b76001835a8593000c18642b180060bda091c00302450abe0018cc2853b000c17840878006021a145c00310c50a260018e46850b000c662428380060f7a13fc003080d09be0018a5284d7000c40e426980062a9212ac0031919094e0018d10849f000c886424d80062932125c0030d9108f600197bc8477000c70740a58006029211cc00321ed08c60018230846f000c6ee423380063892117c0031659089e0018c4c844b000c65f42218006377a0f9c00318a107be0018d6083c7000c6b341d380062e0a0e2c00317cd07060018c848373000c5b0419b800635aa0bfc13101c105a60018d6280f3159c03c910a813b027408f415184ae0e8c1a941459392050e251811e827f000c188413b8142047a09ac00300161fea01cc4b527f6047a01bc257055100b600187fd0236000c4f9811f0d6e000c017811f005a151c01c80372a4a240c4918c0b1682323411487050f961cca01bc03716ed00e608f80370a8e173c017839d2302215c2cc890111e62324503901f14d611ea016c11f0b9e04ec01640378006047c0168135017204fc1da8143028a00e496b8705191a00da01cc5470b9e00e20a2c5470c4e1ec4206885723022404481877712fe1d3449187f30afe5a6a0a1c11f005a04d409f87b1209a563c33780c502e24c5c35e413f805e100460585cf027703444079218826b1adc08f402d800627cc0168547023d00b60018135027e08a408d821711ea047ca82890111e6050c0169261069a0c2c07f80fb0276038ca559301037100b60179327005a302a0a1c00304520ffc64693ff264e1ddc8c0413f8006046c09a811f0b9e00bc09f86b70a8e54143e58901120623cc49180d10e6658240e2413f823e046c001802f0f965bd44818923120223cc2e786b71ce203443828c8d181504d65d6811a825f044408b412780062eb46a74121869e4cba08fca9f0006357a08dc00307d904568a180c88207000c69f40f7800635a2067c1ad2245032e0d4817f03d102e600189f2815b000c11b40ab8006303a046c0030805021687480b680c71c7c38d8fee80ab33041d381868083098427380ec801f000c12280b701da036c06b80dd001e015402083010f62092c0a282390356021407a80811a261e1c00580630d2e1c544be834707f65eda040c003011a4cdc01b8080810b1ec4314808507620d244ec831902c24aea042c0f7044d02061d68f8680c7194432e83ae80bf1afc3e7404180aa003c12280b701b6000c31484c30f8a017c18d836300820c043d884010fe2018c1a489d9063207ecbdb860d17a65c8c26e82ef01023d347b88f571ea6245c12a4081ae7202dc06180ed01023ee47cb82c91f6645a448a82dc8103093c42e886710e220340408fcd22d241f2040c9cb08121bba031c245016e036c001805f076208e202fc24501da02dc00181450c7201540078245016e036c0768003118e087c18087b108021fc4046824b266e4ccc19182ef17a6270a02ac245016e000c076814511ea0c0201fca971f55003e12280b701ba00fc020863900be03d40ca914d2e1a015407581ff05b648ac007972680ab017c1228003008202dc01f808d01ba06548a680db00c60c04005805480c7000c1768629048a032c001808d0ade130c1708c5109a21ec4005824b065a44ec17a9019086e3e8a02fc041007e059412280ed05c602dc06e80d701b6030c00180430e8e1da41a287670ec20cfc180821726e2017c109807d05de018c04082e11c5a31440f9861d0b8a434468b408180ea3ebc627406380c600bc1708c631c8e1714ae1407d820605ec9f64063805e24bc1e58c470b96570a02fc01f138e01d44978084808b0f4c1e38a4c8087000c9b0824a8083091400180b701b608da01fc1590ada091405b80d701b6000c18086370f625edc5e9823700060c3431b81570ada007400181092196100420c823903b652440bf82ef011a0ccc1b0403780c62072006c3ff038d0026160817123ed000600180cf001a41940008ec300120ee47f88003007e00dc7b48119022a3c347a28043047208dc0e981e30142022c2ad816f21b20bfa01bc00d20ca00fc00480010a2651cc2ad84c308d600dc7d6826d09c2017a01bc03f00123fc40069065006e346c78682b7120d00de01f8001001a4194a3980090192138409a8fc10a26130c0208037025e3c32020c03f00020034832947309b21394289855b00063b0c762869d0916126c11b821d0442430c870403fa0b600c6001854d13e5002621080311e1a0a74004905e8063003483280451ed201047a2803100023b0c762812120b6144c91a88c71f6e28b4ba69723007e221c05c912919a23eb43f68011146604fc0f7846b0986123c02fc5df20ad00fe8278fc11f9602dc47a8257051a116c18b96db203900260228f690082003483280091a360a3c05b4009808a3da403080311f82003483280411e8a416c463904f051e3eb405b803b264a54ac42e83b510da220414c902f06b2070441f803f0012))) (q (ReplayFast.packedGroup 6 0x14c12180b50469021e03688ab01120174029869129e2443c9e5824300325a5412b86b9050205d405287db057a0aec159816b017e028c0da81710e82021c70f866a810f534c4cf80871e123efc7e490410e023cfa043c2bd01761304304922b133e021c07f81df05063f7439290388147014c887869127960294a78805d0baa01e41b18494811f1cac38e8fe480db090c34893cb00a653c488785d50112017403c8019011e1f543e8806d22a20fe405185d5094e16c4844930d00361b540fd823481470d6c064406d8032022404782a727961da4121869100a653c488785d500ba01e424280e100da028ca6980b1014a16f2058c1b7046901b63ea86a907f2029436c86d51d360324058815d00da38c2051c7d5014503863ea876906021fb43c380c5a9a6028e82183310e3e1ca4822408f84861a4402994f101120064051808f0fb605d435582a6811f090c15e808e8147006402993cb221e1a44a78805d2d2a0ccc05280a30baa090c8a882070676526205fc11d015f053c01040a3a796443c2428e9b00a61a44a7885d500ba095c1b1408980ba097c08b405da796443c2ea801901120174146825f05d9017600c805300f24f2c887869129e2022405196950baa090c02e81e91fa216d40d48e31031a02fc064405d8032090c029869100f24f2c88794f101125a54051829504fa02bc02e8300816b086c10e91b480bb03240ea875f0baa500490a86370f620f2405a91b51c620384062809106264c8402e40e18c6e1b643f68a9b07f102d63d88637016a1fb474c952b2ba6061205ac7b10c6e1d7c06283f901221b74335821d00bb0b84046805c815f02d4057817e818b11843c286ae816b075413e9695052a028c2ea9401048646d405a8023018a0fe484d8229028e4be488485b1003601ac36a824f030a093416f40c58baa45440a380e0816b38c40cb974f016a0a2c3e8866a817f1f4420e40a38faa5a52050c6370f0a16f2044c1cf2796436c029869129e2443c2ea80790486022405187db057a029424a808f82e20c02044d3cb21b6014c34894f1221e01e404482b906650226180832d057a212c1218135039e1754052830102e2574ca484077814a19aa00cc01900ee0284887403f807e3e2203bc019008e01dc050932a80ef006403b81e103ae0d4a03bc01900ee28ec0eb858680ef0064050801926ae189c0ee858707760d9200cc047003202240628077224a112c3468191020a0daa03bc6270ace031407a8089003253e40238141004207f414c80770926125c244843d011e333c0a487b72176061428490db0ebe183405b80bf012238c41b0819d0616057ca6985bd207e40f435283f0833b4c8411841498112011c00c81410c4e01dc667808f092e03140a480b70a12426c3e894968293189c667856701ea05240ce8e3103e207ec118419d8c4e333c2b3818d8fa20f220a4c6270ace4b448f88d2103e101de0448019008e1134995976f00ee194c85d829c8283011c04f825f028207d2062c0890032011c11d8149089a4cac9ab80c525a2159c31387b7031a097c212418daede01dc0f880b682fb08f42de4149811200640238149224a04143b3817d0695052624b823b01120064a7c8567087a495c3b487b70f66063407a951729d605d412081491cf906360448019008e041604f829903f9022651d978d020a011c13194f1003202220a4c37504620524150408981ea2a14895823b0ace1f4c08b8089032e12041e4814904c10416bc68489008e098ca788a3b00321f5407a85d50ace47c40829173033a485c0e482b0820b17540824155864205545024105a9320dda00cd4f9008e090c34880792796443ca8894f10912063416482570526006466794d3033a3a6c0c787d5242d006600c8635020a3ad21b1c3dd2d29006601082b905760064043903d1fbe1f4c3ea87232d2a410470f8e9886c3151417742c9813e443a0c6d10f013e0a3c0c6910f008e1a44a7893cb05921f4466785d50a110b26023869129e24f2c1649694831b443c023869129e254449e58079048653e40c6829321c61f443b494d30192175405283c9031e39f41fc835b8db2006a0c6c5d504861f6cb4a85fd02ea095c0c6829302ae39f4a6990e286af180403c84ec867f128c08f835706b60cfc77f435b88e611e477e435789460d6c08f421b84360d5a1add0071e0211d4800435989be5a421abc21d043e05ba1aac5af1c9508be1218247001d021e010822f0a8a00bc1bc8086819b08f4066434f84d20c021a6c4630e22470c8b943479e5a3c5ca968f26868b176408f43438d421a74291418b831600bc59f402d860200b43f78c78868318449a2433f9ffe11dc803431f8fe60c02186cf3d0f76044c7824169982a00bc0b4427f8f0600bc13f42e7894a047a035c06b083d06e62a58fec83170b9c0dc411980ea08d2031c2b50097051c151804b056e0aec00080631fde3eec7e286990d8a40847ad80af136e0cfc0704063828e0a8c15d800100c60c3412180210e523b0478581191ece02bc2899473063e156c2708117015a0a9c12d81e5043a0e0cb94818a867f130c1d0433386020cb63d887da80c7018c7f9872920c10c1e77d83071fdd0ca61a18340863309b434382f883bf023412581de862f1a64a404311862e1cac18843179fda1c7c82e43118e3a3fca186cebf0e52) (q (ReplayFast.packedGroup 6 0x1df49bd88f0822b0e9474a81272c620e141228629044a13d40a6811481ef00bc0f1811b0232074c06185c1024203dc74780df02f20bd409f4179805e078c2e0811b01ee3a3c06f80c303de04640e9822302ca092a090c02f03c6046c08c81d3018607bc06d812102ca05e412580de83db14dc0b440c3805e078c2a0802f023607040f681e30c2e04640e9864111fa23fc87f8847018620cc01985d7024e23e4bd193c302ca021ca008102818700bc08d81c103da078c30b864111fe211c481892321a6130c08c81d301ea1704106927f01be0ec412b8d17012e0d1409d8f090496059410492550aea030c0ef82150282132414f826d04c21ac408e81230bca1cbc17c816b1d7a09fa106c073005e078c30b811b0c8223fc8698847038204640e980f50c9a083406f424b84ae0ec454181e9015a06b40ef83ea841b0ec42b781ed0c2e23e410697a302ca030c10a825703be0b441658349012e09b439f812302d5046605c81bd0231090e0ec812e848314ec0b4423f81c2047a11cc245070508de26f88e0816702cc67b423184e605040be417f82fe006408f4229831e072a112c0db066d088e036892e844309cc0a08522842b077c01b420581b60662100c68d0315072e07185bc824324bc0dd8747085e0b1a04acbad0402072c06d83d50b9a02545c5839103420bbca5f86130a82048484582e300e6095c10a41cb840a17341c881a10442072c41e8901297e4cbc31f85270a6e088a110c2050b9a0f541c882210242105429385370a8222c48f5863f0447183c0b482ef048a4bd2110c20500e6173404a8b8b07aa0b8c12b826d048a0bbca5f821591fa240444688f315d64cf47c7420596f20e12100c02f0a9a0b9409083d5181907f6075815d0b0907d608f89c102f907ae139851e8223044452241978222065a0a4c1110ab104260888108815b04440564021829200820a0c1410041024e0498020813f027c010409d813a008206dc0db004104f609e8020828f051c010414d829a0082098c131004104e609c80208297052c01041df84be008207dc0fb004103f607e802081ff03fc01040d381a6008206cc0d900410776114802081f303e40104137826e0082004c24700110756309841280fb007c03e400d83fe00320ddc5c1068106d639e83a88367184c1a840758e820db2015c66705b500a6014802a806701d4019419d8be60d5a05ec3c5017906661228c9c832f11ac2ad419188d6176a0c6c46b0891062e235844e830711ac225411f894e047a0bfc49f023d05f6250811e82ef153c08f416d8922047a0b1c493023d057621c811e829f10ec08f41498aaa047a0a0c553023d024e049811e8253121408f409f813e047a04cc099023d048e35c811e823b1aec08f41178936047a085c499023d041624e811e81e3123c08f40eb8baa047a071c463023d0386230811e81ab03d40b340c1846e00bc61a40bb844200bc61b40b58cc606ea058c6370251028ea90931e8137490406a40338136185c01780f1020607040d381ed0146037c01981d30bae172c47d877d13fe5c5c692838f11fa23fc480819b01ce0e1487f888d108e23cc3de8627260a500c3cb83d30e8e4a7c35886b7004e03acbc791f106be047c00c8017030e099c1a682a4814700bc0e08387070a48541fa409b8706026c180800b07e9026e01781c0811305dc19e408781360082042ca27010901b63a38751070a019e3148245065901760ba806c802f014c03393cb0d220a5402e910f0baa01e41218303010e1ebc04480c1002e17fc1018185031e55c2044c2430122097423093a7031e548473e4087814a019c02e83032796443c0588087047a55c2043c0190486014c03c93cb221e1a44a78805d00ce0ca41468303011205d4043969507f21d7c0b580b1085e028c2db845f090a02d406190891c620fd405d82af0316048c11285cd0c260bc205dc1fb26421b5411c831e816b032405f83c90dba038c0859321021d028e2ea817c81134f2c02e910f0baa01e41208234810f4f2c029869129e2019c194805d221e175403c824321b6348466983631cfa05d4187806d82d61f6a035c23f0001019e02e93cb221e1754029869129e201e41218019011201b435888ab090e021c3af87690d720a040b581670306029403382b7014616f405d806b0c1245e436f87ed299e0df405a824a80d700641218053221e01b404382810d724f2c3af816b0d22059c3b4818300ce0adca78805d01121ac445584870146175403c80a50b7a02ec84490db0daa12ec070806b047a0c4a035c2b706fa534c035837d1f7e3f2480a96db206903869e5910f0baa121c03c80a50b7a014c12187ef06da058c71891b50446092a05dc0bb245645b41e640bb8c12061410086df0c8a46d43f681b30e2d028e03c80a50d22060c84482b70486059c3a38053033206940c794d301465d8c1e9837102da07ac30487930dbe24c438287f121fe471410a87e50509028e03c80a52112014c121818f29a6069405186d5011a09347ee90390e4a40d2051c053048606940ae820480cf4f2c043910f00da1a4412186b9014a1da40c1875f02d622ac044805329e201e400c80c9017e0f2404881f10146019c0ae8e3081474f2c043910f00da1a4412186b9014a1da402994f103061d7c044816b0192024403c83c903e20064140805d221e) (ReplayFast.packedGroup 6 0xc0409a8217043e09ac195407184fe1c5c5fe40698c5209140cb80f328950196017852700861d1c16e8003056e019401080690d6e01e400e86290fa2029418083c900e21e4c1c482e9230e002c1fe82be80e301940108527127647ac036c5cf05fa02e2034c02f0d6e0bac0a94065808601a41228003056e18a403684f5096a18242fd940f04b21a3c00e812f01ea022c71891d7030233043b980650e760742034c24500060adc314806d09ea12dc25a86090bf6503c12c807900861a3c07a812f00d20d1403180d506021cec0198109015a02c40e3406980060adc034806d805e096400182b700f2010c34782dd0a4e03d426a806d00e2062c2be82b700f21d1c03e812f04b20adc03c808b0c5202b431c821b298101f601785cf025e500417480ad1d1a049cb19802f127624f48f588b305fa07cc90c828880e303c40ae8129025e02b431c81ab07ce16f2036c4d500060adc03c80430c5203cc89d80f10252055c0ac90c30601012e1a285d70315000e0018042805300bc0554003801e00a4347800304b2062c038806d009604ba038c06d00d318a412280688097003c347800319821dcc39d837b00960ad4017800f04b203d4314817503460b7403680030052007412280a5060253bc0cb8bd30b7a0bfc1f184650fe60c5419a8213075607ec046405585ca02aa025c2450c52003c014800300aa1a3c12c818b00da03d4660817500960ad4034c4f5096a065a025c02f000600a40c885a90b4e168c2d0800f003a09140648bd305ba0f8c18086b700d240b40f3827d009501a6017838905d20c543f8838080ab1a3c66094ee8007000c2eb80a08007010c01786290ace00a4007801d01ea1a3c05082dd00fa035c2708585030e06b4001805529de029463b4003805e1f4407a8187048a18a408a82dd001e1d7c2b3827d04ea09c41fc82e9017a01bc06781c900060ce47594055805e01a400780a101ea0074014862905ba01f406b82b509c216140c3808b0fa206b403687470a4e0a9c0388055071211941fc80b50e0a1adc3a6879311be248449c8e7121da0b94956822680d300bc314800f014203d400e802905ba01f415a80d709c216140c38069109502f63c587ed016901f6036800f048a0324146828f052200bc35b800f0d1e091431481150fa201f40d681ab035e0cd4001808d05d240da03ec75f0c5209140f48581030202b4a078e31032e01f418040a1825e01b612280db03be0322014c02100520c04052812f01d60574bdf87d1001e18a40fe8567048a03d409d818100c60fe405a84b70fda13d4019821280c7038409182e6805300a41a2812f004100a6010801d005248ac0ff80ac805300bc0bb8021001e0914031804f00861a3c0d383010c6e1dcc660837b0e76064c2de806505ba06540ac8bd301920a3413d8a2d00521fcc05682e90619018e021800f04b203d434b800f0d1e008418081710ee61f440bb852700c60a341478a2d005e1fcc1e982dd00da0e6403bc3d9017101b601781f3189e089c30890790432094c0e281ab03d1018e0178021001e00742938629048a03d406482dd00da09f414a829300c501b60178f7905ca07cc627907904a6068c036401d819a05dc021873f0c52091400e85a10b46169c18080eb01e21dcc87c800f058601dc27a860903e203a409040778086033400e80eb21f2003c2d185a10fa202f45e9401d80861f44066817700420284007801d09b2046c03b819b17a642cc543823d0e7e0f04180877301d21fca00ec11900861cfc050800f05860334314824509ea12dc00e815f06d204fca86837501320a94091842c803b0914314811909ea17ec30080a1001e010c0668177004200742db83012286058630485fb0c020f04aac93fe803b1cfc16185bd047a0c4ca868301003a1fb40848c67015904fe07a815f031e543208cc043019a1cfc0ae8118814303340218629048a04fc05084f502ba43e2050c13f00f2010c34780cd0e7e18a407a84d5096e12e40b380e1060243e405094af0b0a063cb9340798c520914300807909e904fe02187d1019a136408d807721f1046e06e80d701ea18142ff81612a1a084c11e8228819b010c314824501ea04fc0bc86050bfe18240b091072a1a080c1e283c3001e25540c2818f04e208f406685bd051a119408d80c882f3010c0bc87b7034f1ed43d881b482f305e426a807700861a34a2e4179827e010c2938629034e1614b93813502f1069e0218245014a1a5c66090f90d6e10b475f97b717a6065c0a6826c833718e4056413f80861cfc293813f0ee6175c0bcc02f05ba0bac3a386b702a71e4c49d91eb005e2d0499780b8827f010c3e885a70b46168439f86510ca61a3c00782c3027e05841e29106827f18a4bdb830103e21c54090c3c104d1046e0cb80da82331a343b94115a95e20bc05b40cb874a04ec12b8083019609b41388212806f0ec409d803682070aac15a800e81ef0c4400040c38bea4ec2036c13b03d100ce0d681ca805f046401781e3023607040e980c303de01b441980330bae049c963819b01ee0e1490a800b01be224c08140f78066054c093406d805e046c036811903a602b4043406d805e046c056802f0236078c849890111e623f42e0855f018607bc316811903a6070407b85a9068a193406f830100da08b421781210206036c08a4121834e)))) (q (q (ReplayFast.packedGroup 6 0x15402540138026000c27380d704ae139408182c5003e1d8418d822f0f8a002402584c3060200b40cb817b006e3e6433e825110ce203400086ef0d7e3fca01bd0031f3a4014b44867700bd00b600182570026040c27380d709ca0b143e8801f0ec2010411d831b045e0374004804b098600dc0828123022e024406481bd0106068c065827900e2015c056802d10b6177c77e402d9d0e00b47cd40c9825e012a01bc0130006040c0258037025d02261da8088812b0ed404a400d801a049a062c3b5073d00160028126817b519409340918122049a013c027024d02d65f7812680e30ed403840b385a6049a054c62f024d018647a81268067067c093402ba28a049a012d261024d008e1da82c08027004c004826514120e2c0098383003f1d9c00140138602004c00f804b025e02b4004819707060d140d58639045e09140018629058e38cc27a89f50c0212dc3f785bd01c206c200fc013009602b400f87f10fd6087c9998382803f012c09780ad001227d411c8e328027012c05680a9043a004c289801f0f620e0a00fc7f3070616b4bdb40138152012c09780ad035618e4004819700261ef401388f50212009413b94de8027012c0978197068a007c05480ad035618e40048023047a08cc0128239002500961a2804b003e042401980e3099d007e00f80248047012c0978197015a087405481ab0c720024011823914121fcc1f083830b5a00aa011c071068a00243f487ed2a5600cc0098eb705f5004e01180130012032405b8f6b051a0a3c12b973480670d14025810900c2038c01982e70be6180451484f48163070c153951b26024e8c062404b8472077c06d826d04ae012c1c140ab83c208d2052c1ed0171026604682f680eb0d1404e817c8087010c278405188ca03f428f4043811a09b2010ca8301bd0026021808d0012026405c8029015a06ac0b180f10a4e172ca93890111e60084a0081e900d20e241d8877d2b52037caf991930e8e0e142c383ce804303d405681ab0c7205b4094816301e210bc0b2805103b206ec15283cf0ace05740c48581030216f48be814901be0cbc8cd87410416008403a83d081472e5c01f4099825e0022036c10101bd008618d815506490026021816d02c602340a682a3008605040468147029a0984980826d004202643ea8689057a03bc0b68009006e0c0406f817104d217941974009846a010c0a0808d028e0534130930104da008404c87d90fa61a2415e813d0c720c04633800901ca004c2b38358808702340218147029a09b4051805100260b5c344818d04c204f4aa880990c4e1f54180858723e208d42d483ff26f1010e0888527085e010c35b874727e6240403640a38d1208da050c68d040223843b48002813709b4076804d0165018603081088133051c0a6826d0d120be2007c00f08161cb43929060811f31dca77408d84ae0e0c00180168117085c093404380860e0a040c345046900960128108805f00bc70c407d805e0c1203cc02f02e501de01788ac80e300bc135406b805e4502034c02f1815019e0178c6280bb00bc5a0403f805e2f7a007c40b20b21c8c82e4003848a000c007803f00d5014e314841100ce26bc02e403f801e012c0018629048a040c0cc92f5096e030c01f8cc10e2a5cfa01fc33702ba1adc2a59058801f00bc02582dd000618a412280f500a6040c148829b066e0664501800f0d0618042fd84b70972030c160803f024605740a78249037e0c7439d819322dd00fe2a580f3007d014e001824500a6019634e80f680a700bc16e8069052a012c02a80711ef2096c0018245033a049431480f5081e05d40328697032a46240ac8fd324a60ba438a805280e301a412d804b000603d4038854b0246103c03290f880e3012c02a80031fd901a6122804b00aa000c13681b900d10156017805480d300bc06b8629048a0b14340837b0e8e0494358804b05ba000c07a812302ea029403286970ee60cf4124873b00d245bc0c981a3031e45cc18e4069805e13b450a809b096a028c1e9807d07120ba4ae7807080cb18a412283f9021a4e22029d049011e55d47ef404b8602000c12280db0096077c01782dd04da0a4c14b808705d6438a025c0f500060894122820501861a3425b8171097218a406d92f503be032413680af2286014c032857d009643e4137860680cb450c2fd860122ca043c10b81a502c1007609d823e800700bc03282dd00861d1c001801d0a4e18a412287d100f20aac0ef8081060201a40bb808b0002023404c870501420f4c03b8399015501de03b8028814300bc16e80430e8e00742938d1305d21e4c49d893d23d622cc0569527042e07cc1359740813300bc171873317fa248470090e911e64bf41748792811b00bc05282dd0d621c6c5fe80e926021b64700837b054a0f2404c813b0dee0b02045c08100f2090c0ef4081805e01e405280430fa2019416e8003003a18a419183c9060200bc16e801d00ca0c7419181df0086000c314812f075602b410b8081043e07c203cc04300ca0074314824504da049406d84d900f2022c180808d075604ba046c065048a09b406d82d70086007431491732f921a5c05682170679022e314801d00860194122826d024a036c26c8079014a1f44b86860d03b2387a03ec02905ca204203cc02f014a1f4416e831d2e1a18341f18e1f015a) (q (ReplayFast.packedGroup 6 0xaa00ec38701da0e149688373018601442908e31072a45d40ad80450179005e1c3801f070a0aec131802b055100461c3800f042203bc00b826d04c20e1401988cb0022007411a8087005a0aa414f91370d4602a40b5402d870e00141c282b107560ec42c380c72d46037a008c387001e084400b803304da0e14131826101de18d41398011046a00b4091816b14c6098413688cb0da603bc00e8301015205c4b9d9136806709b405782350156075c00e837280570d0ca774017870e00ac00b83848057003c1088235005609cc03a402b842208d40158005071214fc1d586b701720f94034402b8066084411a800f010e084411a80ef001e02fc07c80fd000a00a4108825904ae38c406f81a903d2175cb518399018e019c0fc802a806703bc00782110c6a013c019823503ae073c0ed80bf01f203f4718856d04b6023c0a24033801e0844040809f046100c60838004805f001408388fd11ba15043bf920301ce114c1aa85bc805b0d1409d8009823e00241734023868a00da00dc033016100661d9836f0111005691780688027095c06f400f800600a2003c01b0ce6008c003802d0e46073400c8f471e8600247a0825110ba21b4a968f312602050423b814b1dc9001e007814b001e002409e8007002611dc7b14013801e04f47774007839a008c391801b001e002409e80150ce6050498080131dbe3bac01d807d000e0c5a009c673269a00d4432881b002601fc02d8f18802b1ac47788f6d1ee63c8c1de8076801f00c43588145039a0ab405786d30d621a2400a802f001d00c600c81371ec9006e00c801b05663eaa00dc14b00461c8c0e682b3055a1ac4018801b00120c2401e8041260213e477a847713723ca47a8806b014e016403d40418d620a8a01ed1fb0545006e01880230e46073415986d3055a00643588f09015e3ee423b802f00363eca018c0230e46073415986d3055a00643588031015e3ee40a1802f003500c601181cd056600240a0813d00624c040208ee91dee3b84779803d14ae01aa020c6b11372010478b8f4f10d23d42020ca25102a205c436881f00d60d1a018c7231f6a3be47aa8f2f007a28949dc806a80470acc1568f99039a008c15680191e7200c40a58ee280630ab401181cd00323ce40048f3708ee5c7c02c813d1e35008e15680191fda008c33982ad0d62002477d83071fd60ef403e40238ce6008c016c0a700f9008e15680191eb604e47f6401d8faa00b200cc72d003a008c15686d3006200647f540318046073415986d3055a1cb439085270d620cfc3448015006202bc0178f3b1f423c0c03b8007153100be15982ad048e0a8c15496f90d52083c3f687d506ce081a011c7270001007601884730a4e1ac4217809f0285006600c801b8d120052009c88b00f9000e09780ad0172153417280030b7e0d142eb81e505fa1adc00d88ff120207dc86988f30e0a0344009839901be095c00e8022802704bc1a286b70172153417283d907a6011a001c0ad0172153417295271206248c001839300261ac43998705060209540344023805e025c1e54013825e02b40d580030732037c66a825707260e2405c854d2a4e240c49189011192010c17280130092012c08f86430d6e01041808ed120ea1234011404b8a9a549c484882d120223242e582e500e604ec095812d0d6e249c24180e706021324ace802e8093114c0248073162204ea024c2a500de1ab413c801d84aa0c02009ccd50e0a4b5c09d811f0286190c13980e90025000e05c854d2a4e240c4918043025e02b40d582e507b20f4c02386b10d6e007409d811f028616dc13980e3011a0d3c38287310dc2000c0428591026601340b74047aa4e240c491890111e6172c39987970e0a0152021c12f01721534023804b001209cc1a2813b05ce1ac42e59527120223cc0688069001204bc0258345008e09cc09d82e700860a1c056829b18060c02021c04b008e09cc0568009025e0d1409d82e70d620b9405c854d0356549c48189230e661c1483b85cb00921b84036825719aa010c13640558eee0d3a029c2f305aa037a001c0030135012e0018110808f000c0a44043800633da020c003030500e6001817e806f000c0fa40178006005a00cc003003100be00180c0805b000c18c4023800600ba00fc00307d1006e0018c58802b000c37f401380064492008c09d0469001617780038706004c0258003045e18a4122801b05c6040c04c84f3066e284497a80b7096e12e4061842f0d1a06c43a3876100221ac4115869f00460a6c091854b014203cc9f98015000a0d24490891d1ce21fcc13f4011848a004c314801b020613cc06184b925ea0cdc025801f0a96028435b8011008e3d24789811302123dba00fc245002618a400d810309e6030c1178003096e06c40708337029e12e4300804b06021e1401680ac8037004c122801b00ca006c00982450086035c314822f003e0b14342840e803f0914009804b00aa00dc00d8003063618a4117801f036253bc12b84b7007213b40858301048202b40978f9f1dfe09540de83b110b6015c1f54037845e0104001401b848a08bc0018013003600dc020c0530362095c1ca4037848a004c00d804b00aa0104ba1803680831c3c18040378d4e1a9400982450086012c02a80d700060b641178241015a3aac016c12f068a0722009c3830026) (ReplayFast.packedGroup 4 0x3c00e803111fe434c04385cb00760c040b480f500d2002c1e78037068a077c1d5940102ca3ebc75c8e3f0e8e10bc06f82cf00c6095c04180190165007e02e8301001e000c0a0801f0bae02e402283ab079e00ac01a81db0e8e0b3406f401f8706003c00181410172021c022800b079e007c01a81650041011601d80688053028c0144043812a00a2020cd8b005100160ea8004807b06cc002403b91de00a201ccaab000900deb3a8004806b5a8c0024033ab5200a2016d3c5000900ae4de800480474c54014401fa7c6001200ec6130009005e1ce8028801b105c01440038052000c0064011800a02e41e7807927c500361808005003a1adc29f90590022007400b81df0056194c32c867f0d0a09b402280d301b2003200ec011002e07ac25e86090442077c00f80af0126007200fc011002e07ac25e86090442036400ec24f01ea071a008c011007d005e00880ff007d0046008800f03bd0046008801704e608441c1801d010200e200ec00f013e0e0c06c83010f6209cc1088635023a08d41a28075004604c4a788567044203d43f6841d0b79005e1c38005001e004406c8385042208d400b83ab0762037cb5180c7005a0ac431380a12f91005e007801101a6084411a801f01b204c400b801d04b602340158144803b343c154801d0d02))) (q (ReplayFast.packedGroup 3 0xc448488b30019004600581650e8e1df40d0801706ba0c9c0294005803208d405c800b0706006400b8031120223cc00286b7203e281c3a381652cfe054400840058706004c3d893a30e0a06dc2008787000618dc00f800b0062240447988ff119e23f446e801702d200bc0168005007203ac2cd8023079e0f6c39485710079004e1c1800b00321ec49d1870508021e1c0ef80030ba602e400e94a503ee1b8435886b7003e027c00d800b0062242445980c50082004a00dc0b5004a0184045802701f6006a001c5270006029200cc1bd001701740058019007d007e0a080028033003c0ee400b803e017405c8383014a) (q (ReplayFast.packedGroup 2 0x4b2c8c086b1013e0022000c0050006000405c800b0d6e005c00e80148003002c38280050006005c00f80010172007491792cb007202ea000c0b9001600142e98031120223cc0348033001600c447e888d003a0034394800523fe010c0088001000e0184014400d801a02e2004c5a70b6e0022006c00b002e) (ReplayFast.packedGroup 1 0xc04007800b0ba6001400080b900160f4c00e803111fa240444688f300d247fc00880328003002c001801700020d3c3bb80b9003a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38544 : (runProg 6 (evenMask 217) (s38544,get4 s38544 0) p38544).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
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
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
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
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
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
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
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
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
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
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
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
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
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
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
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
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1597 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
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
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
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
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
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
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2009 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2034 := (m.upC 38 1 [36, 34, 54] (by decide))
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
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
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
  have Z2193 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2194 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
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
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2501 := (m.upC 48 0 [52, 16] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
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
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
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
  have Z3869 := (m.bitC 60 2 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3898 := (m.poolC true [11] [16, 32] 0 1 (by decide))
  have Z3926 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3934 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4061 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4165 := (m.poolC true [13, 41] [16] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4193 := (m.poolC true [14, 21] [16] 0 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4221 := (m.poolC true [14, 37] [16] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4321 := (m.poolC true [21, 26] [16] 0 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4325 := (m.poolC true [21, 28] [16] 0 0 (by decide))
  have Z4333 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4337 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4341 := (m.poolC true [21, 38] [16] 0 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4365 := (m.poolC true [21, 62] [16] 0 0 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4371 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4373 := (m.poolC true [22, 26] [16] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4377 := (m.poolC true [22, 28] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 28] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4397 := (m.poolC true [22, 41] [16] 0 0 (by decide))
  have Z4398 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4399 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4421 := (m.poolC true [25, 26] [16] 0 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4473 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4505 := (m.poolC true [26, 61] [16] 0 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4509 := (m.poolC true [26, 62] [16] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [28, 61] [16] 0 0 (by decide))
  have Z4547 := (m.poolC true [28, 61] [32] 0 0 (by decide))
  have Z4553 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4601 := (m.poolC true [35, 47] [16] 0 0 (by decide))
  have Z4603 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4629 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4631 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 33] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6376 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6380 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6576 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6608 := (m.poolC false [30, 39] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 51] [40] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [39, 54] [40] 1 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6677 := (m.poolC false [51, 54] [40] 0 0 (by decide))
  have Z6684 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 30, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 24, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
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
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [30, 33, 53] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [30, 53, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h16 h22 h23 h30 h56 h60 h64 h78 h80 h84 h87 h94 h112 h120 h124 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s38544 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3319,Z7668,(R u1 Z3 1)⟩,⟨(R u109 Z663 109),(R Z4348 u22 22),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1617,(R (R Z5095 u22 22) u78 78),Z1617,Z1617⟩,⟨(R u109 Z2322 109),Z5716,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨(R Z165 u20 20),Z3553,Z7843,(R Z165 u20 20)⟩,⟨(R u84 Z1019 84),Z4560,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1862,(R (R Z5223 u23 23) u87 87),Z1862,Z1862⟩,⟨(R u113 Z2550 113),(R (R Z6198 u30 30) u94 94),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z341,Z3760,Z341,Z341⟩,⟨Z1281,(R (R (R Z4821 u23 23) u87 87) u112 112),Z1281,Z1281⟩,⟨Z2017,(R Z5446 u22 22),Z2017,Z2017⟩,⟨(R Z2782 u120 120),Z6824,(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨Z489,Z4042,Z489,Z489⟩,⟨Z1409,(R (R Z4968 u23 23) u87 87),Z1409,Z1409⟩,⟨Z2201,(R (R Z5566 u23 23) u87 87),Z2201,Z2201⟩,⟨(R u107 Z3037 107),(R (R Z7239 u30 30) u94 94),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3375,(R (R Z7703 u30 30) u94 94),(R u65 Z27 65)⟩,⟨(R u80 Z755 80),(R (R Z4380 u23 23) u87 87),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u128 (R u80 Z1671 80) 128),(R Z5116 u78 78),(R u128 (R u80 Z1671 80) 128),(R u128 (R u80 Z1671 80) 128)⟩,⟨(R u45 Z2338 45),Z5759,(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨(R u84 Z187 84),Z3596,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u84 Z1037 84),(R Z4656 u112 112),(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨Z1885,Z5245,Z1885,Z1885⟩,⟨(R u113 Z2604 113),Z6432,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z366,Z3828,Z366,Z366⟩,⟨Z1311,Z4849,Z1311,Z1311⟩,⟨Z2046,(R Z5498 u22 22),Z2046,Z2046⟩,⟨(R u56 Z2846 56),Z6895,(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨(R u43 Z522 43),(R Z4104 u112 112),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1440,(R Z4986 u112 112),Z1440,Z1440⟩,⟨(R u107 Z2226 107),(R Z5593 u112 112),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u45 Z3113 45),Z7431,(R u45 Z3113 45),(R u45 Z3113 45)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3437,Z7756,(R u1 Z45 1)⟩,⟨(R u49 (R u1 Z850 1) 49),(R (R Z4418 u23 23) u87 87),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1774,(R Z5139 u78 78),Z1774,Z1774⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z5830 u112 112),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨Z244,Z3645,Z244,Z244⟩,⟨(R Z1094 u87 87),(R (R Z4753 u22 22) u78 78),(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z1939,Z5271,Z1939,Z1939⟩,⟨(R u49 Z2686 49),(R (R Z6584 u30 30) u94 94),(R u49 Z2686 49),(R u49 Z2686 49)⟩⟩,⟨⟨(R u80 Z390 80),Z3868,(R u80 Z390 80),(R u80 Z390 80)⟩,⟨Z1347,(R (R (R Z4907 u23 23) u78 78) u87 87),Z1347,Z1347⟩,⟨(R u56 Z2063 56),(R (R Z5523 u23 23) u87 87),(R u56 Z2063 56),(R u56 Z2063 56)⟩,⟨(R u113 Z2934 113),(R (R Z7002 u30 30) u94 94),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z579,(R Z4166 u78 78),Z579,Z579⟩,⟨Z1503,(R Z5016 u112 112),Z1503,Z1503⟩,⟨(R u43 Z2243 43),(R Z5627 u112 112),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u109 Z3151 109),(R (R Z7535 u30 30) u94 94),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3491,(R (R Z7788 u30 30) u94 94),(R u65 Z115 65)⟩,⟨Z926,Z4484,Z926,Z926⟩,⟨(R u107 Z1818 107),(R Z5177 u78 78),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2514 113),Z6070,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R Z295 u78 78),Z3684,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R Z1147 u94 94),(R (R (R Z4799 u22 22) u23 23) u87 87),(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨Z1982,(R (R (R Z5422 u22 22) u23 23) u87 87),Z1982,Z1982⟩,⟨Z2734,Z6716,Z2734,Z2734⟩⟩,⟨⟨(R u65 Z449 65),Z3926,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1385,Z4927,Z1385,Z1385⟩,⟨(R u45 (R u43 Z2113 43) 45),(R (R Z5543 u23 23) u87 87),(R u45 (R u43 Z2113 43) 45),(R u45 (R u43 Z2113 43) 45)⟩,⟨Z2979,Z7131,Z2979,Z2979⟩⟩,⟨⟨(R u80 Z608 80),Z4232,(R u80 Z608 80),(R u80 Z608 80)⟩,⟨Z1584,(R Z5060 u78 78),Z1584,Z1584⟩,⟨(R u45 Z2300 45),(R Z5667 u112 112),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R Z3234 u64 64),Z7647,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3326,Z7674,(R u1 Z9 1)⟩,⟨(R Z693 u16 16),(R Z4365 u22 22),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R Z1623 u87 87),(R (R (R Z5102 u23 23) u78 78) u87 87),(R Z1623 u87 87),(R Z1623 u87 87)⟩,⟨(R u109 Z2326 109),(R Z5727 u112 112),(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z174,Z3564,Z174,Z174⟩,⟨(R u84 Z1024 84),Z4600,(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨Z1867,(R (R Z5227 u23 23) u87 87),Z1867,Z1867⟩,⟨(R u113 Z2554 113),(R (R Z6314 u30 30) u94 94),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R Z349 u87 87),Z3764,(R Z349 u87 87),(R Z349 u87 87)⟩,⟨Z1287,Z4827,Z1287,Z1287⟩,⟨Z2022,(R Z5455 u22 22),Z2022,Z2022⟩,⟨(R u56 Z2792 56),(R (R Z6850 u30 30) u94 94),(R u56 Z2792 56),(R u56 Z2792 56)⟩⟩,⟨⟨Z501,(R Z4061 u22 22),Z501,Z501⟩,⟨Z1413,(R (R Z4972 u23 23) u87 87),Z1413,Z1413⟩,⟨Z2205,(R (R (R Z5572 u23 23) u87 87) u112 112),Z2205,Z2205⟩,⟨(R u107 Z3045 107),(R (R Z7259 u30 30) u94 94),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3388,(R (R Z7733 u30 30) u94 94),(R u65 Z31 65)⟩,⟨(R u80 Z808 80),(R (R Z4392 u23 23) u87 87),(R u80 Z808 80),(R u80 Z808 80)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z5122 u78 78) u112 112),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u109 Z2363 109),Z5767,(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨(R u1 Z200 1),Z3614,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u84 Z1041 84),(R Z4704 u112 112),(R u84 Z1041 84),(R u84 Z1041 84)⟩,⟨Z1889,Z5251,Z1889,Z1889⟩,⟨(R u113 Z2614 113),Z6464,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z377 u16 16),Z3833,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1321,Z4858,Z1321,Z1321⟩,⟨Z2050,(R (R Z5509 u23 23) u87 87),Z2050,Z2050⟩,⟨(R u56 Z2853 56),Z6939,(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨(R u107 Z542 107),(R Z4124 u78 78),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1445,Z4992,Z1445,Z1445⟩,⟨(R u107 Z2230 107),Z5599,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u45 Z3121 45),(R (R Z7453 u30 30) u94 94),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3454,Z7763,(R u65 Z66 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4424,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1778,(R (R Z5143 u78 78) u112 112),Z1778,Z1778⟩,⟨(R u49 Z2492 49),(R Z5868 u112 112),(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z258,Z3654,Z258,Z258⟩,⟨Z1127,(R Z4757 u78 78),Z1127,Z1127⟩,⟨Z1962,Z5284,Z1962,Z1962⟩,⟨(R u49 Z2694 49),(R (R Z6594 u30 30) u94 94),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u80 Z396 80),Z3875,(R u80 Z396 80),(R u80 Z396 80)⟩,⟨(R Z1354 u94 94),(R Z4911 u78 78),(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨Z2067,(R (R (R Z5527 u23 23) u87 87) u112 112),Z2067,Z2067⟩,⟨(R u60 Z2947 60),Z7022,(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨Z589,(R (R Z4172 u78 78) u112 112),Z589,Z589⟩,⟨(R Z1514 u94 94),Z5029,(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u43 Z2247 43),Z5641,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R (R Z3180 u30 30) u64 64),Z7591,(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3498,Z7799,(R u65 Z126 65)⟩,⟨(R (R Z957 u20 20) u23 23),Z4507,(R (R Z957 u20 20) u23 23),(R (R Z957 u20 20) u23 23)⟩,⟨Z1833,(R (R Z5185 u78 78) u112 112),Z1833,Z1833⟩,⟨(R u113 Z2518 113),Z6096,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z302,Z3710,Z302,Z302⟩,⟨(R u84 Z1238 84),(R Z4806 u22 22),(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨Z1986,(R (R (R (R Z5426 u22 22) u23 23) u87 87) u112 112),Z1986,Z1986⟩,⟨(R u56 Z2745 56),Z6733,(R u56 Z2745 56),(R u56 Z2745 56)⟩⟩,⟨⟨Z462,(R Z3989 u22 22),Z462,Z462⟩,⟨Z1389,Z4936,Z1389,Z1389⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R Z5549 u23 23) u87 87),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2991,(R (R Z7141 u30 30) u94 94),Z2991,Z2991⟩⟩,⟨⟨Z615,(R (R (R Z4313 u22 22) u23 23) u87 87),Z615,Z615⟩,⟨(R Z1594 u23 23),(R Z5064 u78 78),(R Z1594 u23 23),(R Z1594 u23 23)⟩,⟨(R u45 Z2309 45),(R Z5682 u112 112),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u128 Z3239 128),(R (R Z7652 u30 30) u94 94),(R u128 Z3239 128),(R u128 Z3239 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3337,Z7682,(R u65 Z19 65)⟩,⟨Z724,(R (R Z4372 u23 23) u87 87),Z724,Z724⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z5106 u23 23) u78 78) u87 87),(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,⟨(R u45 Z2330 45),(R Z5738 u112 112),(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨(R u84 Z179 84),Z3575,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R u84 Z1028 84),Z4616,(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨Z1875,(R (R Z5233 u23 23) u87 87),Z1875,Z1875⟩,⟨(R u113 Z2558 113),Z6352,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z353,Z3771,Z353,Z353⟩,⟨Z1299,Z4831,Z1299,Z1299⟩,⟨Z2029,(R (R Z5459 u22 22) u112 112),Z2029,Z2029⟩,⟨(R Z2834 u120 120),Z6859,(R Z2834 u120 120),(R Z2834 u120 120)⟩⟩,⟨⟨(R Z508 u78 78),(R (R Z4066 u23 23) u87 87),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1419,(R (R Z4978 u23 23) u87 87),Z1419,Z1419⟩,⟨(R u43 Z2213 43),(R (R (R Z5580 u23 23) u87 87) u112 112),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R (R u60 Z3073 60) u64 64),Z7283,(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3412,(R (R Z7738 u30 30) u94 94),(R u1 Z36 1)⟩,⟨(R u80 (R Z824 u78 78) 80),(R (R Z4399 u23 23) u87 87),(R u80 (R Z824 u78 78) 80),(R u80 (R Z824 u78 78) 80)⟩,⟨Z1742,(R Z5128 u78 78),Z1742,Z1742⟩,⟨(R u45 (R u43 Z2394 43) 45),Z5778,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩⟩,⟨⟨(R u65 Z225 65),Z3618,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R (R Z1065 u22 22) u23 23),(R Z4736 u22 22),(R (R Z1065 u22 22) u23 23),(R (R Z1065 u22 22) u23 23)⟩,⟨(R u45 Z1899 45),Z5257,(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨Z2628,(R (R Z6534 u30 30) u94 94),Z2628,Z2628⟩⟩,⟨⟨(R u80 Z381 80),Z3858,(R u80 Z381 80),(R u80 Z381 80)⟩,⟨(R Z1328 u30 30),(R Z4863 u112 112),(R Z1328 u30 30),(R Z1328 u30 30)⟩,⟨Z2054,(R (R Z5513 u23 23) u87 87),Z2054,Z2054⟩,⟨(R (R u56 Z2864 56) u64 64),(R (R Z6950 u30 30) u94 94),(R (R u56 Z2864 56) u64 64),(R (R u56 Z2864 56) u64 64)⟩⟩,⟨⟨(R u107 Z551 107),(R Z4138 u78 78),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u84 Z1453 84),Z5001,(R u84 Z1453 84),(R u84 Z1453 84)⟩,⟨(R u107 Z2235 107),Z5606,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u109 Z3134 109),(R (R Z7459 u30 30) u94 94),(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3460,(R (R Z7774 u30 30) u94 94),(R u65 Z70 65)⟩,⟨(R (R Z906 u20 20) u22 22),Z4440,(R (R Z906 u20 20) u22 22),(R (R Z906 u20 20) u22 22)⟩,⟨Z1782,(R (R Z5152 u78 78) u112 112),Z1782,Z1782⟩,⟨(R u113 Z2506 113),Z5980,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R Z270 u22 22),Z3668,(R Z270 u22 22),(R Z270 u22 22)⟩,⟨Z1134,(R (R Z4763 u78 78) u112 112),Z1134,Z1134⟩,⟨Z1967,(R Z5298 u112 112),Z1967,Z1967⟩,⟨(R u113 Z2713 113),Z6654,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z406,Z3879,Z406,Z406⟩,⟨(R Z1358 u94 94),(R (R Z4916 u78 78) u112 112),(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨Z2079,(R (R Z5533 u23 23) u87 87),Z2079,Z2079⟩,⟨(R u60 Z2958 60),Z7075,(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨Z593,(R Z4193 u22 22),Z593,Z593⟩,⟨Z1518,(R Z5042 u112 112),Z1518,Z1518⟩,⟨(R u43 Z2251 43),Z5654,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R u128 Z3185 128),Z7633,(R u128 Z3185 128),(R u128 Z3185 128)⟩⟩⟩,⟨⟨⟨Z139,Z3517,Z7809,Z139⟩,⟨(R u84 Z970 84),Z4512,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1847,(R Z5211 u22 22),Z1847,Z1847⟩,⟨(R u49 Z2525 49),(R (R Z6136 u30 30) u94 94),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z318,Z3716,Z318,Z318⟩,⟨(R (R Z1251 u87 87) u120 120),(R (R Z4813 u23 23) u87 87),(R (R Z1251 u87 87) u120 120),(R (R Z1251 u87 87) u120 120)⟩,⟨Z1992,(R Z5432 u22 22),Z1992,Z1992⟩,⟨Z2768,Z6745,Z2768,Z2768⟩⟩,⟨⟨Z472,Z4002,Z472,Z472⟩,⟨Z1398,(R Z4957 u22 22),Z1398,Z1398⟩,⟨Z2175,(R (R (R Z5554 u23 23) u87 87) u112 112),Z2175,Z2175⟩,⟨(R Z2995 u124 124),Z7159,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨(R u45 Z627 45),(R Z4317 u22 22),(R u45 Z627 45),(R u45 Z627 45)⟩,⟨Z1601,(R (R Z5068 u78 78) u112 112),Z1601,Z1601⟩,⟨(R u109 Z2313 109),(R Z5700 u112 112),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u128 Z3246 128),(R (R Z7656 u30 30) u94 94),(R u128 Z3246 128),(R u128 Z3246 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3353,(R (R Z7698 u30 30) u94 94),(R u65 Z23 65)⟩,⟨(R Z749 u16 16),(R (R Z4376 u23 23) u87 87),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u80 Z1659 80),(R (R (R (R Z5110 u23 23) u78 78) u87 87) u112 112),(R u80 Z1659 80),(R u80 Z1659 80)⟩,⟨(R u45 Z2334 45),(R Z5746 u112 112),(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨(R u84 Z183 84),Z3585,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u84 Z1032 84),(R Z4631 u112 112),(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨Z1879,Z5238,Z1879,Z1879⟩,⟨(R u49 Z2579 49),(R (R Z6416 u30 30) u94 94),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z359,Z3816,Z359,Z359⟩,⟨Z1306,Z4839,Z1306,Z1306⟩,⟨Z2038,(R (R Z5476 u22 22) u112 112),Z2038,Z2038⟩,⟨(R (R Z2838 u87 87) u120 120),Z6887,(R (R Z2838 u87 87) u120 120),(R (R Z2838 u87 87) u120 120)⟩⟩,⟨⟨Z512,Z4084,Z512,Z512⟩,⟨(R u60 Z1426 60),Z4982,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u43 Z2222 43),Z5589,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R (R u60 Z3078 60) u64 64),(R (R Z7425 u30 30) u94 94),(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3432,Z7745,(R u1 Z40 1)⟩,⟨(R (R u80 (R Z829 u78 78) 80) u112 112),(R (R (R Z4403 u23 23) u87 87) u112 112),(R (R u80 (R Z829 u78 78) 80) u112 112),(R (R u80 (R Z829 u78 78) 80) u112 112)⟩,⟨Z1768,(R Z5132 u78 78),Z1768,Z1768⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z5802 u112 112),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩⟩,⟨⟨(R u65 Z232 65),Z3633,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1088,Z4740,Z1088,Z1088⟩,⟨(R u109 Z1925 109),Z5266,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u84 Z2664 84),(R (R Z6572 u30 30) u94 94),(R u84 Z2664 84),(R u84 Z2664 84)⟩⟩,⟨⟨Z386,Z3862,Z386,Z386⟩,⟨Z1337,(R Z4884 u112 112),Z1337,Z1337⟩,⟨Z2058,(R (R Z5519 u23 23) u87 87),Z2058,Z2058⟩,⟨Z2916,Z6976,Z2916,Z2916⟩⟩,⟨⟨(R u107 Z558 107),(R Z4152 u78 78),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R Z1489 u30 30),(R Z5007 u112 112),(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u107 Z2239 107),Z5618,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u109 Z3143 109),Z7476,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3465,(R (R Z7782 u30 30) u94 94),(R u1 Z89 1)⟩,⟨(R u84 Z921 84),Z4468,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R u43 Z1793 43),(R Z5166 u78 78),(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨(R u113 Z2510 113),Z6016,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z285,Z3675,Z285,Z285⟩,⟨(R Z1143 u94 94),Z4772,(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨Z1973,(R (R (R Z5418 u22 22) u23 23) u87 87),Z1973,Z1973⟩,⟨(R u113 Z2720 113),Z6677,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u65 Z437 65),Z3883,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1365,(R (R Z4923 u23 23) u87 87),Z1365,Z1365⟩,⟨(R (R Z2099 u112 112) u120 120),(R (R (R Z5537 u23 23) u87 87) u112 112),(R (R Z2099 u112 112) u120 120),(R (R Z2099 u112 112) u120 120)⟩,⟨(R u60 Z2962 60),Z7108,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨(R u80 Z603 80),Z4208,(R u80 Z603 80),(R u80 Z603 80)⟩,⟨Z1576,(R Z5050 u112 112),Z1576,Z1576⟩,⟨(R u107 Z2277 107),Z5662,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R u128 Z3198 128),Z7640,(R u128 Z3198 128),(R u128 Z3198 128)⟩⟩⟩,⟨⟨⟨Z156,Z3545,Z7833,Z156⟩,⟨(R Z988 u87 87),Z4545,(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1856,(R (R Z5217 u22 22) u112 112),Z1856,Z1856⟩,⟨(R u49 Z2530 49),Z6152,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z330,Z3739,Z330,Z330⟩,⟨Z1275,(R (R Z4817 u23 23) u87 87),Z1275,Z1275⟩,⟨Z1996,(R Z5441 u22 22),Z1996,Z1996⟩,⟨Z2778,Z6790,Z2778,Z2778⟩⟩,⟨⟨Z478,Z4010,Z478,Z478⟩,⟨Z1403,(R Z4964 u22 22),Z1403,Z1403⟩,⟨Z2193,(R (R Z5560 u23 23) u87 87),Z2193,Z2193⟩,⟨(R u60 (R u43 Z3005 43) 60),(R (R Z7229 u30 30) u94 94),(R u60 (R u43 Z3005 43) 60),(R u60 (R u43 Z3005 43) 60)⟩⟩,⟨⟨(R u45 Z634 45),(R Z4333 u22 22),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1608,(R (R Z5089 u22 22) u78 78),Z1608,Z1608⟩,⟨(R u109 Z2317 109),Z5710,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u128 (R (R Z3313 u112 112) u124 124) 128),Z7662,(R u128 (R (R Z3313 u112 112) u124 124) 128),(R u128 (R (R Z3313 u112 112) u124 124) 128)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3321,Z7669,(R u1 Z4 1)⟩,⟨(R u109 Z664 109),(R (R Z4352 u22 22) u112 112),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R Z1619 u87 87),(R (R Z5096 u22 22) u78 78),(R Z1619 u87 87),(R Z1619 u87 87)⟩,⟨(R u109 Z2323 109),(R Z5720 u112 112),(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨(R Z166 u20 20),Z3555,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u84 Z1020 84),Z4568,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z1863,(R (R Z5224 u23 23) u87 87),Z1863,Z1863⟩,⟨(R u113 Z2551 113),Z6216,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z344,Z3761,Z344,Z344⟩,⟨Z1283,(R (R Z4824 u23 23) u87 87),Z1283,Z1283⟩,⟨Z2018,(R (R Z5449 u22 22) u112 112),Z2018,Z2018⟩,⟨(R Z2783 u120 120),Z6826,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z495,Z4044,Z495,Z495⟩,⟨Z1410,(R (R Z4969 u23 23) u87 87),Z1410,Z1410⟩,⟨Z2202,(R (R (R Z5567 u23 23) u87 87) u112 112),Z2202,Z2202⟩,⟨(R u107 Z3041 107),(R (R Z7248 u30 30) u94 94),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3378,Z7723,(R u65 Z28 65)⟩,⟨(R u80 Z758 80),(R (R Z4382 u23 23) u87 87),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨Z1678,(R Z5117 u78 78),Z1678,Z1678⟩,⟨(R u45 Z2339 45),Z5760,(R u45 Z2339 45),(R u45 Z2339 45)⟩⟩,⟨⟨Z189,Z3606,Z189,Z189⟩,⟨(R u84 Z1038 84),(R Z4676 u112 112),(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨Z1886,Z5246,Z1886,Z1886⟩,⟨(R u113 Z2605 113),Z6444,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z369,Z3829,Z369,Z369⟩,⟨Z1315,Z4850,Z1315,Z1315⟩,⟨Z2047,(R (R Z5501 u22 22) u112 112),Z2047,Z2047⟩,⟨(R u56 Z2847 56),Z6898,(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨(R u43 Z525 43),Z4116,(R u43 Z525 43),(R u43 Z525 43)⟩,⟨(R u84 Z1441 84),Z4989,(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R u107 Z2227 107),Z5596,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u45 Z3115 45),(R (R Z7435 u30 30) u94 94),(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3439,Z7759,(R u65 Z62 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R Z4420 u23 23) u87 87),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1775,(R Z5140 u78 78),Z1775,Z1775⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z5838 u112 112),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩⟩,⟨⟨Z247,Z3649,Z247,Z247⟩,⟨Z1122,(R (R (R Z4754 u23 23) u78 78) u87 87),Z1122,Z1122⟩,⟨Z1943,(R Z5272 u112 112),Z1943,Z1943⟩,⟨(R u49 Z2687 49),(R (R Z6586 u30 30) u94 94),(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨Z392,Z3869,Z392,Z392⟩,⟨Z1348,(R Z4908 u78 78),Z1348,Z1348⟩,⟨Z2064,(R (R Z5524 u23 23) u87 87),Z2064,Z2064⟩,⟨(R u113 Z2937 113),(R (R Z7003 u30 30) u94 94),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R Z586 u16 16),(R Z4167 u78 78),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1504,Z5020,Z1504,Z1504⟩,⟨(R u43 Z2244 43),Z5630,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z3153,Z7568,Z3153,Z3153⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3493,(R (R Z7789 u30 30) u94 94),(R u65 Z117 65)⟩,⟨Z927,Z4492,Z927,Z927⟩,⟨(R u107 Z1819 107),(R (R Z5178 u78 78) u112 112),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2515 113),Z6072,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R Z297 u78 78),Z3688,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1201,(R Z4801 u22 22),Z1201,Z1201⟩,⟨Z1983,(R (R (R Z5423 u22 22) u23 23) u87 87),Z1983,Z1983⟩,⟨(R u56 Z2736 56),Z6719,(R u56 Z2736 56),(R u56 Z2736 56)⟩⟩,⟨⟨Z455,Z3934,Z455,Z455⟩,⟨Z1386,Z4931,Z1386,Z1386⟩,⟨(R u45 (R u43 Z2114 43) 45),(R (R Z5544 u23 23) u87 87),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨Z2982,(R (R Z7138 u30 30) u94 94),Z2982,Z2982⟩⟩,⟨⟨(R u80 Z609 80),(R Z4236 u112 112),(R u80 Z609 80),(R u80 Z609 80)⟩,⟨Z1585,(R Z5061 u78 78),Z1585,Z1585⟩,⟨(R u45 Z2301 45),Z5671,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R Z3235 u64 64),Z7648,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3327,Z7675,(R u1 Z12 1)⟩,⟨(R (R Z694 u16 16) u30 30),(R (R Z4369 u23 23) u87 87),(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨Z1625,(R (R (R Z5103 u23 23) u78 78) u87 87),Z1625,Z1625⟩,⟨(R u109 Z2327 109),Z5730,(R u109 Z2327 109),(R u109 Z2327 109)⟩⟩,⟨⟨(R u84 Z175 84),Z3569,(R u84 Z175 84),(R u84 Z175 84)⟩,⟨(R u84 Z1025 84),(R Z4601 u112 112),(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1869,(R (R Z5228 u23 23) u87 87),Z1869,Z1869⟩,⟨(R u113 Z2555 113),(R (R Z6316 u30 30) u94 94),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R Z350 u87 87),Z3765,(R Z350 u87 87),(R Z350 u87 87)⟩,⟨Z1292,Z4828,Z1292,Z1292⟩,⟨Z2025,(R Z5456 u22 22),Z2025,Z2025⟩,⟨(R u56 Z2795 56),(R (R Z6851 u30 30) u94 94),(R u56 Z2795 56),(R u56 Z2795 56)⟩⟩,⟨⟨Z505,(R Z4062 u22 22),Z505,Z505⟩,⟨Z1414,(R (R Z4973 u23 23) u87 87),Z1414,Z1414⟩,⟨Z2206,(R (R Z5575 u23 23) u87 87),Z2206,Z2206⟩,⟨(R Z3047 u124 124),(R (R Z7261 u30 30) u94 94),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3395,(R (R Z7735 u30 30) u94 94),(R u65 Z32 65)⟩,⟨(R u80 Z809 80),(R (R Z4396 u23 23) u87 87),(R u80 Z809 80),(R u80 Z809 80)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5125 u78 78),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R (R Z2381 u78 78) u112 112),(R Z5769 u112 112),(R (R Z2381 u78 78) u112 112),(R (R Z2381 u78 78) u112 112)⟩⟩,⟨⟨(R u1 Z201 1),Z3615,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1042,(R Z4708 u112 112),Z1042,Z1042⟩,⟨Z1890,Z5252,Z1890,Z1890⟩,⟨(R u113 Z2616 113),Z6470,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R Z378 u16 16),Z3835,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1322,Z4859,Z1322,Z1322⟩,⟨Z2051,(R (R Z5510 u23 23) u87 87),Z2051,Z2051⟩,⟨(R u56 Z2856 56),Z6940,(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩,⟨⟨(R u107 Z545 107),(R (R Z4132 u22 22) u78 78),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u84 Z1447 84),Z4994,(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨(R u107 Z2232 107),Z5600,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u45 Z3124 45),(R (R Z7455 u30 30) u94 94),(R u45 Z3124 45),(R u45 Z3124 45)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3455,Z7764,(R u65 Z67 65)⟩,⟨Z883,Z4430,Z883,Z883⟩,⟨Z1779,(R Z5146 u78 78),Z1779,Z1779⟩,⟨(R u49 Z2495 49),Z5956,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z262,Z3656,Z262,Z262⟩,⟨Z1128,(R Z4759 u78 78),Z1128,Z1128⟩,⟨Z1964,Z5290,Z1964,Z1964⟩,⟨(R u49 Z2700 49),Z6608,(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨(R u80 Z397 80),Z3876,(R u80 Z397 80),(R u80 Z397 80)⟩,⟨(R Z1355 u94 94),(R Z4912 u78 78),(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨(R u56 Z2068 56),(R (R Z5530 u23 23) u87 87),(R u56 Z2068 56),(R u56 Z2068 56)⟩,⟨(R u60 Z2949 60),Z7023,(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩,⟨⟨(R Z590 u16 16),(R Z4184 u78 78),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R Z1515 u94 94),(R Z5031 u112 112),(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u60 (R u43 Z2248 43) 60),(R Z5645 u112 112),(R u60 (R u43 Z2248 43) 60),(R u60 (R u43 Z2248 43) 60)⟩,⟨(R (R Z3181 u30 30) u64 64),(R (R Z7601 u30 30) u94 94),(R (R Z3181 u30 30) u64 64),(R (R Z3181 u30 30) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3500,Z7803,(R u65 Z127 65)⟩,⟨(R (R Z958 u20 20) u23 23),Z4508,(R (R Z958 u20 20) u23 23),(R (R Z958 u20 20) u23 23)⟩,⟨Z1837,(R (R (R Z5208 u22 22) u23 23) u87 87),Z1837,Z1837⟩,⟨(R u113 Z2519 113),Z6116,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z305,Z3712,Z305,Z305⟩,⟨(R u84 Z1239 84),(R (R Z4808 u22 22) u112 112),(R u84 Z1239 84),(R u84 Z1239 84)⟩,⟨Z1988,(R (R (R Z5429 u22 22) u23 23) u87 87),Z1988,Z1988⟩,⟨(R u56 Z2746 56),Z6734,(R u56 Z2746 56),(R u56 Z2746 56)⟩⟩,⟨⟨Z466,(R (R Z3995 u23 23) u87 87),Z466,Z466⟩,⟨Z1390,(R (R (R Z4952 u22 22) u23 23) u87 87),Z1390,Z1390⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R Z5550 u23 23) u87 87),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2992,(R (R Z7143 u30 30) u94 94),Z2992,Z2992⟩⟩,⟨⟨Z618,(R (R (R Z4314 u22 22) u23 23) u87 87),Z618,Z618⟩,⟨(R Z1597 u23 23),(R Z5065 u78 78),(R Z1597 u23 23),(R Z1597 u23 23)⟩,⟨(R u45 Z2310 45),Z5692,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u128 Z3241 128),(R (R Z7653 u30 30) u94 94),(R u128 Z3241 128),(R u128 Z3241 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3339,(R (R Z7688 u30 30) u94 94),(R u65 Z20 65)⟩,⟨(R Z746 u16 16),(R (R Z4373 u23 23) u87 87),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z5107 u23 23) u78 78) u87 87),(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨(R u45 Z2331 45),Z5741,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z180,Z3578,Z180,Z180⟩,⟨(R u84 Z1029 84),Z4620,(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨Z1876,(R (R Z5234 u23 23) u87 87),Z1876,Z1876⟩,⟨Z2574,Z6376,Z2574,Z2574⟩⟩,⟨⟨Z354,Z3773,Z354,Z354⟩,⟨Z1302,(R Z4833 u112 112),Z1302,Z1302⟩,⟨Z2032,(R Z5462 u22 22),Z2032,Z2032⟩,⟨(R (R Z2835 u87 87) u120 120),Z6869,(R (R Z2835 u87 87) u120 120),(R (R Z2835 u87 87) u120 120)⟩⟩,⟨⟨Z509,(R (R Z4068 u23 23) u87 87),Z509,Z509⟩,⟨(R u60 Z1420 60),Z4979,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u43 Z2214 43),(R (R Z5586 u23 23) u87 87),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R (R u60 Z3074 60) u64 64),Z7284,(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3415,(R (R Z7739 u30 30) u94 94),(R u1 Z37 1)⟩,⟨(R (R u80 (R Z825 u78 78) 80) u112 112),(R (R Z4400 u23 23) u87 87),(R (R u80 (R Z825 u78 78) 80) u112 112),(R (R u80 (R Z825 u78 78) 80) u112 112)⟩,⟨Z1745,(R Z5129 u78 78),Z1745,Z1745⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z5791 u112 112),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨(R u65 Z226 65),Z3619,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1076,(R (R Z4737 u23 23) u87 87),Z1076,Z1076⟩,⟨Z1913,Z5258,Z1913,Z1913⟩,⟨(R u60 (R u56 Z2633 56) 60),Z6540,(R u60 (R u56 Z2633 56) 60),(R u60 (R u56 Z2633 56) 60)⟩⟩,⟨⟨Z382,Z3859,Z382,Z382⟩,⟨(R Z1330 u30 30),Z4866,(R Z1330 u30 30),(R Z1330 u30 30)⟩,⟨(R u56 Z2055 56),(R (R Z5514 u23 23) u87 87),(R u56 Z2055 56),(R u56 Z2055 56)⟩,⟨(R (R u56 Z2865 56) u64 64),Z6972,(R (R u56 Z2865 56) u64 64),(R (R u56 Z2865 56) u64 64)⟩⟩,⟨⟨(R u107 Z554 107),(R Z4140 u78 78),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R Z1462 u124 124),Z5003,(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u107 Z2236 107),Z5608,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u109 Z3137 109),Z7468,(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3462,(R (R Z7776 u30 30) u94 94),(R u65 Z71 65)⟩,⟨(R Z907 u20 20),Z4448,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1784,(R (R Z5160 u78 78) u112 112),Z1784,Z1784⟩,⟨(R u113 Z2507 113),(R (R Z5994 u30 30) u94 94),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z276,Z3670,Z276,Z276⟩,⟨Z1137,(R Z4766 u78 78),Z1137,Z1137⟩,⟨Z1969,Z5301,Z1969,Z1969⟩,⟨(R u113 Z2714 113),Z6660,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u1 Z414 1),Z3880,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z1359 u94 94),(R Z4919 u78 78),(R Z1359 u94 94),(R Z1359 u94 94)⟩,⟨Z2082,(R (R Z5534 u23 23) u87 87),Z2082,Z2082⟩,⟨(R u60 Z2959 60),Z7076,(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨(R u80 Z596 80),(R (R Z4198 u23 23) u87 87),(R u80 Z596 80),(R u80 Z596 80)⟩,⟨Z1572,Z5045,Z1572,Z1572⟩,⟨(R u60 (R u43 Z2252 43) 60),Z5655,(R u60 (R u43 Z2252 43) 60),(R u60 (R u43 Z2252 43) 60)⟩,⟨(R u128 Z3186 128),(R (R Z7634 u30 30) u94 94),(R u128 Z3186 128),(R u128 Z3186 128)⟩⟩⟩,⟨⟨⟨Z141,Z3519,Z7812,Z141⟩,⟨(R u84 Z971 84),Z4514,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1849,(R Z5213 u22 22),Z1849,Z1849⟩,⟨(R u49 Z2526 49),Z6140,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R Z321 u23 23),Z3719,(R Z321 u23 23),(R Z321 u23 23)⟩,⟨Z1254,(R (R Z4814 u23 23) u87 87),Z1254,Z1254⟩,⟨Z1993,(R Z5434 u22 22),Z1993,Z1993⟩,⟨Z2769,Z6779,Z2769,Z2769⟩⟩,⟨⟨Z475,Z4004,Z475,Z475⟩,⟨Z1399,(R Z4958 u22 22),Z1399,Z1399⟩,⟨Z2176,(R (R Z5557 u23 23) u87 87),Z2176,Z2176⟩,⟨(R Z2996 u124 124),Z7164,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R u45 Z628 45),(R Z4321 u22 22),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1602,(R Z5071 u78 78),Z1602,Z1602⟩,⟨(R u109 Z2314 109),(R Z5701 u112 112),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3263,(R (R Z7657 u30 30) u94 94),Z3263,Z3263⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3357,(R (R Z7699 u30 30) u94 94),(R u65 Z24 65)⟩,⟨(R u80 Z751 80),(R (R Z4377 u23 23) u87 87),(R u80 Z751 80),(R u80 Z751 80)⟩,⟨(R u128 Z1660 128),(R (R (R Z5113 u23 23) u78 78) u87 87),(R u128 Z1660 128),(R u128 Z1660 128)⟩,⟨(R u45 Z2335 45),Z5752,(R u45 Z2335 45),(R u45 Z2335 45)⟩⟩,⟨⟨(R u84 Z184 84),Z3589,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u84 Z1033 84),(R Z4632 u112 112),(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨Z1880,Z5239,Z1880,Z1880⟩,⟨(R u49 Z2588 49),Z6420,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z360,Z3817,Z360,Z360⟩,⟨Z1307,Z4840,Z1307,Z1307⟩,⟨Z2041,(R (R Z5489 u22 22) u112 112),Z2041,Z2041⟩,⟨(R u56 Z2841 56),Z6889,(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨(R u43 Z516 43),Z4088,(R u43 Z516 43),(R u43 Z516 43)⟩,⟨(R u60 Z1429 60),Z4983,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u43 Z2223 43),Z5590,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z3105,Z7426,Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3433,Z7748,(R u1 Z41 1)⟩,⟨(R u49 (R u1 Z840 1) 49),(R (R (R Z4404 u23 23) u87 87) u112 112),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1770,(R (R Z5133 u78 78) u112 112),Z1770,Z1770⟩,⟨(R Z2456 u64 64),(R Z5809 u112 112),(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨(R u65 Z233 65),Z3635,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1089 u87 87),(R Z4746 u112 112),(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨(R u109 Z1930 109),Z5267,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u84 Z2670 84),(R (R Z6574 u30 30) u94 94),(R u84 Z2670 84),(R u84 Z2670 84)⟩⟩,⟨⟨(R u80 Z387 80),Z3863,(R u80 Z387 80),(R u80 Z387 80)⟩,⟨Z1341,(R Z4896 u112 112),Z1341,Z1341⟩,⟨(R u56 Z2059 56),(R (R Z5520 u23 23) u87 87),(R u56 Z2059 56),(R u56 Z2059 56)⟩,⟨(R u113 Z2921 113),Z6979,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z559,(R Z4156 u78 78),Z559,Z559⟩,⟨(R Z1490 u30 30),Z5010,(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨(R u107 Z2240 107),(R Z5620 u112 112),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u109 Z3145 109),(R (R Z7503 u30 30) u94 94),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3467,(R (R Z7783 u30 30) u94 94),(R u1 Z91 1)⟩,⟨(R u84 Z922 84),Z4473,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R u43 Z1801 43),(R (R Z5167 u78 78) u112 112),(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u113 Z2511 113),Z6024,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z289,Z3677,Z289,Z289⟩,⟨Z1144,Z4773,Z1144,Z1144⟩,⟨Z1975,(R (R (R Z5419 u22 22) u23 23) u87 87),Z1975,Z1975⟩,⟨(R u113 Z2725 113),Z6684,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3885,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1371,Z4924,Z1371,Z1371⟩,⟨(R (R Z2100 u112 112) u120 120),(R (R Z5540 u23 23) u87 87),(R (R Z2100 u112 112) u120 120),(R (R Z2100 u112 112) u120 120)⟩,⟨Z2965,(R (R Z7109 u30 30) u94 94),Z2965,Z2965⟩⟩,⟨⟨(R u80 Z604 80),Z4210,(R u80 Z604 80),(R u80 Z604 80)⟩,⟨Z1578,Z5056,Z1578,Z1578⟩,⟨(R (R Z2294 u112 112) u124 124),Z5663,(R (R Z2294 u112 112) u124 124),(R (R Z2294 u112 112) u124 124)⟩,⟨(R Z3209 u94 94),(R (R Z7643 u30 30) u94 94),(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩⟩,⟨⟨⟨Z159,Z3546,Z7834,Z159⟩,⟨(R u84 Z1016 84),Z4547,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1858,(R Z5220 u22 22),Z1858,Z1858⟩,⟨(R u49 Z2531 49),Z6156,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z331,Z3756,Z331,Z331⟩,⟨Z1276,(R (R Z4818 u23 23) u87 87),Z1276,Z1276⟩,⟨Z2006,(R Z5442 u22 22),Z2006,Z2006⟩,⟨Z2779,(R (R Z6820 u30 30) u94 94),Z2779,Z2779⟩⟩,⟨⟨Z483,Z4016,Z483,Z483⟩,⟨Z1404,(R Z4965 u22 22),Z1404,Z1404⟩,⟨Z2194,(R (R (R Z5561 u23 23) u87 87) u112 112),Z2194,Z2194⟩,⟨(R u60 (R u43 Z3007 43) 60),Z7233,(R u60 (R u43 Z3007 43) 60),(R u60 (R u43 Z3007 43) 60)⟩⟩,⟨⟨(R u109 Z657 109),(R Z4337 u22 22),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1610,(R (R Z5090 u22 22) u78 78),Z1610,Z1610⟩,⟨(R u109 Z2319 109),Z5711,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u128 (R (R (R Z3315 u112 112) u120 120) u124 124) 128),Z7663,(R u128 (R (R (R Z3315 u112 112) u120 120) u124 124) 128),(R u128 (R (R (R Z3315 u112 112) u120 120) u124 124) 128)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3322,Z7670,(R u1 Z6 1)⟩,⟨(R Z665 u78 78),(R Z4361 u22 22),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R Z1620 u87 87),(R (R (R Z5097 u22 22) u78 78) u112 112),(R Z1620 u87 87),(R Z1620 u87 87)⟩,⟨(R u109 Z2324 109),Z5723,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨(R Z167 u20 20),Z3560,(R Z167 u20 20),(R Z167 u20 20)⟩,⟨(R u84 Z1021 84),(R Z4570 u112 112),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1864,(R (R Z5225 u23 23) u87 87),Z1864,Z1864⟩,⟨(R u113 Z2552 113),Z6220,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R Z347 u87 87),Z3762,(R Z347 u87 87),(R Z347 u87 87)⟩,⟨Z1284,(R (R Z4825 u23 23) u87 87),Z1284,Z1284⟩,⟨Z2020,(R Z5452 u22 22),Z2020,Z2020⟩,⟨Z2787,(R (R Z6839 u30 30) u94 94),Z2787,Z2787⟩⟩,⟨⟨Z499,Z4048,Z499,Z499⟩,⟨Z1411,(R (R Z4970 u23 23) u87 87),Z1411,Z1411⟩,⟨Z2203,(R (R Z5570 u23 23) u87 87),Z2203,Z2203⟩,⟨(R u107 Z3042 107),Z7255,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3382,Z7724,(R u65 Z29 65)⟩,⟨Z764,(R (R Z4384 u23 23) u87 87),Z764,Z764⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5118 u78 78),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u109 Z2360 109),(R Z5763 u112 112),(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨Z194,Z3609,Z194,Z194⟩,⟨(R u84 Z1039 84),Z4688,(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨Z1887,Z5247,Z1887,Z1887⟩,⟨(R u113 Z2612 113),(R (R Z6458 u30 30) u94 94),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z372,Z3830,Z372,Z372⟩,⟨Z1316,(R Z4854 u112 112),Z1316,Z1316⟩,⟨Z2048,(R (R Z5502 u22 22) u112 112),Z2048,Z2048⟩,⟨(R u56 Z2850 56),Z6911,(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨(R u43 Z530 43),Z4120,(R u43 Z530 43),(R u43 Z530 43)⟩,⟨Z1442,Z4990,Z1442,Z1442⟩,⟨(R u107 Z2228 107),Z5597,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u45 Z3117 45),(R (R Z7444 u30 30) u94 94),(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3451,Z7760,(R u65 Z63 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4421,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1776,(R Z5141 u78 78),Z1776,Z1776⟩,⟨(R u49 Z2490 49),(R Z5855 u112 112),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z249,Z3651,Z249,Z249⟩,⟨Z1124,(R Z4755 u78 78),Z1124,Z1124⟩,⟨Z1950,Z5276,Z1950,Z1950⟩,⟨(R u49 Z2688 49),(R (R Z6588 u30 30) u94 94),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u80 Z393 80),Z3873,(R u80 Z393 80),(R u80 Z393 80)⟩,⟨Z1349,(R Z4909 u78 78),Z1349,Z1349⟩,⟨(R u56 Z2065 56),(R (R Z5525 u23 23) u87 87),(R u56 Z2065 56),(R u56 Z2065 56)⟩,⟨Z2942,(R (R Z7005 u30 30) u94 94),Z2942,Z2942⟩⟩,⟨⟨(R Z587 u16 16),(R Z4168 u78 78),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1509,(R Z5024 u112 112),Z1509,Z1509⟩,⟨(R u60 (R u43 Z2245 43) 60),(R Z5633 u112 112),(R u60 (R u43 Z2245 43) 60),(R u60 (R u43 Z2245 43) 60)⟩,⟨Z3158,(R (R Z7569 u30 30) u94 94),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3495,(R (R Z7791 u30 30) u94 94),(R u65 Z118 65)⟩,⟨Z934,(R Z4496 u112 112),Z934,Z934⟩,⟨(R u107 Z1828 107),(R Z5181 u78 78),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2516 113),Z6076,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R Z299 u78 78),Z3707,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R u56 Z1221 56),(R Z4802 u22 22),(R u56 Z1221 56),(R u56 Z1221 56)⟩,⟨Z1984,(R (R (R Z5424 u22 22) u23 23) u87 87),Z1984,Z1984⟩,⟨(R u56 Z2737 56),(R (R Z6722 u30 30) u94 94),(R u56 Z2737 56),(R u56 Z2737 56)⟩⟩,⟨⟨Z459,Z3976,Z459,Z459⟩,⟨Z1387,(R Z4932 u112 112),Z1387,Z1387⟩,⟨(R u45 (R u43 Z2115 43) 45),(R (R Z5545 u23 23) u87 87),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨Z2989,(R (R Z7139 u30 30) u94 94),Z2989,Z2989⟩⟩,⟨⟨(R u80 Z610 80),Z4248,(R u80 Z610 80),(R u80 Z610 80)⟩,⟨Z1588,(R Z5062 u78 78),Z1588,Z1588⟩,⟨(R u45 Z2303 45),(R Z5675 u112 112),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R Z3236 u64 64),Z7649,(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3328,Z7678,(R u1 Z13 1)⟩,⟨(R (R Z695 u16 16) u30 30),(R (R Z4370 u23 23) u87 87),(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨Z1630,(R (R (R Z5104 u23 23) u78 78) u87 87),Z1630,Z1630⟩,⟨(R u109 Z2328 109),Z5731,(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨Z176,Z3572,Z176,Z176⟩,⟨(R u84 Z1026 84),(R Z4603 u112 112),(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨Z1870,(R (R Z5229 u23 23) u87 87),Z1870,Z1870⟩,⟨(R u113 Z2556 113),Z6320,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R Z351 u87 87),Z3767,(R Z351 u87 87),(R Z351 u87 87)⟩,⟨Z1293,Z4829,Z1293,Z1293⟩,⟨Z2026,(R Z5457 u22 22),Z2026,Z2026⟩,⟨Z2827,(R (R Z6852 u30 30) u94 94),Z2827,Z2827⟩⟩,⟨⟨(R Z506 u78 78),(R Z4063 u22 22),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1416,(R (R (R Z4974 u23 23) u87 87) u112 112),Z1416,Z1416⟩,⟨(R u43 Z2210 43),(R (R Z5576 u23 23) u87 87),(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨(R u60 Z3056 60),(R (R Z7263 u30 30) u94 94),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3399,(R (R Z7736 u30 30) u94 94),(R u65 Z34 65)⟩,⟨(R u80 Z811 80),(R (R Z4397 u23 23) u87 87),(R u80 Z811 80),(R u80 Z811 80)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5126 u78 78),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z5774 u112 112),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩⟩,⟨⟨(R u1 Z206 1),Z3616,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R (R Z1063 u22 22) u23 23),Z4732,(R (R Z1063 u22 22) u23 23),(R (R Z1063 u22 22) u23 23)⟩,⟨(R u45 Z1892 45),(R Z5253 u112 112),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2617 113),Z6484,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R Z379 u16 16),Z3842,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1323,Z4860,Z1323,Z1323⟩,⟨(R u56 Z2052 56),(R (R Z5511 u23 23) u87 87),(R u56 Z2052 56),(R u56 Z2052 56)⟩,⟨(R u56 Z2859 56),Z6941,(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨(R u107 Z547 107),(R (R (R Z4134 u23 23) u78 78) u87 87),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u84 Z1450 84),Z4996,(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u107 Z2233 107),Z5601,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u45 Z3125 45),(R (R Z7457 u30 30) u94 94),(R u45 Z3125 45),(R u45 Z3125 45)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3456,(R (R Z7771 u30 30) u94 94),(R u65 Z68 65)⟩,⟨(R (R Z904 u20 20) u22 22),Z4432,(R (R Z904 u20 20) u22 22),(R (R Z904 u20 20) u22 22)⟩,⟨Z1780,(R Z5150 u78 78),Z1780,Z1780⟩,⟨(R u49 Z2501 49),Z5960,(R u49 Z2501 49),(R u49 Z2501 49)⟩⟩,⟨⟨Z265,Z3658,Z265,Z265⟩,⟨Z1131,(R Z4760 u78 78),Z1131,Z1131⟩,⟨Z1965,Z5291,Z1965,Z1965⟩,⟨(R u113 Z2708 113),Z6620,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u80 Z399 80),Z3877,(R u80 Z399 80),(R u80 Z399 80)⟩,⟨(R Z1356 u94 94),(R Z4913 u78 78),(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨(R u56 Z2069 56),(R (R Z5531 u23 23) u87 87),(R u56 Z2069 56),(R u56 Z2069 56)⟩,⟨(R u60 Z2950 60),Z7047,(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩,⟨⟨(R Z591 u16 16),(R Z4186 u78 78),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R Z1516 u94 94),Z5035,(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u43 Z2249 43),(R Z5646 u112 112),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R (R Z3182 u30 30) u64 64),Z7619,(R (R Z3182 u30 30) u64 64),(R (R Z3182 u30 30) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3501,Z7804,(R u65 Z128 65)⟩,⟨(R (R Z959 u20 20) u23 23),Z4509,(R (R Z959 u20 20) u23 23),(R (R Z959 u20 20) u23 23)⟩,⟨Z1840,(R Z5209 u22 22),Z1840,Z1840⟩,⟨(R u113 Z2521 113),Z6124,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z309,Z3713,Z309,Z309⟩,⟨Z1241,(R Z4811 u22 22),Z1241,Z1241⟩,⟨Z1990,(R (R (R Z5430 u22 22) u23 23) u87 87),Z1990,Z1990⟩,⟨(R u56 Z2748 56),Z6736,(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩,⟨⟨Z470,(R (R Z3996 u23 23) u87 87),Z470,Z470⟩,⟨Z1393,(R Z4954 u22 22),Z1393,Z1393⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R Z5551 u23 23) u87 87),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R Z2993 u124 124),Z7155,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R u45 Z622 45),(R (R (R Z4315 u22 22) u23 23) u87 87),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R Z1598 u23 23),(R Z5066 u78 78),(R Z1598 u23 23),(R Z1598 u23 23)⟩,⟨(R u45 Z2311 45),Z5696,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R u128 Z3242 128),(R (R Z7654 u30 30) u94 94),(R u128 Z3242 128),(R u128 Z3242 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3351,Z7691,(R u65 Z21 65)⟩,⟨(R Z747 u16 16),(R (R Z4374 u23 23) u87 87),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R (R Z1650 u16 16) u64 64),(R (R (R Z5108 u23 23) u78 78) u87 87),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u45 Z2332 45),Z5742,(R u45 Z2332 45),(R u45 Z2332 45)⟩⟩,⟨⟨(R u84 Z181 84),Z3579,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u84 Z1030 84),Z4628,(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z1877,Z5235,Z1877,Z1877⟩,⟨(R u49 Z2576 49),Z6380,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z356,Z3810,Z356,Z356⟩,⟨Z1304,Z4836,Z1304,Z1304⟩,⟨Z2034,(R Z5463 u22 22),Z2034,Z2034⟩,⟨(R (R Z2836 u87 87) u120 120),Z6870,(R (R Z2836 u87 87) u120 120),(R (R Z2836 u87 87) u120 120)⟩⟩,⟨⟨(R Z510 u78 78),Z4072,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u60 Z1423 60),Z4980,(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u43 Z2216 43),Z5587,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R (R u60 Z3075 60) u64 64),Z7287,(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3417,Z7742,(R u1 Z38 1)⟩,⟨(R (R u80 (R Z826 u78 78) 80) u112 112),(R (R (R Z4401 u23 23) u87 87) u112 112),(R (R u80 (R Z826 u78 78) 80) u112 112),(R (R u80 (R Z826 u78 78) 80) u112 112)⟩,⟨Z1754,(R Z5130 u78 78),Z1754,Z1754⟩,⟨(R u109 (R u107 Z2419 107) 109),Z5796,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩⟩,⟨⟨(R u65 Z227 65),Z3620,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1077,Z4738,Z1077,Z1077⟩,⟨(R u109 Z1918 109),Z5259,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u60 (R u56 Z2639 56) 60),Z6548,(R u60 (R u56 Z2639 56) 60),(R u60 (R u56 Z2639 56) 60)⟩⟩,⟨⟨Z383,Z3860,Z383,Z383⟩,⟨Z1335,(R Z4878 u112 112),Z1335,Z1335⟩,⟨Z2056,(R (R Z5515 u23 23) u87 87),Z2056,Z2056⟩,⟨(R (R u56 Z2866 56) u64 64),(R (R Z6973 u30 30) u94 94),(R (R u56 Z2866 56) u64 64),(R (R u56 Z2866 56) u64 64)⟩⟩,⟨⟨(R u107 Z556 107),(R Z4142 u78 78),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1466,Z5004,Z1466,Z1466⟩,⟨(R u107 Z2237 107),Z5609,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u109 Z3139 109),Z7471,(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩⟩,⟨⟨⟨Z87,Z3463,(R (R Z7777 u30 30) u94 94),Z87⟩,⟨(R Z908 u22 22),(R Z4452 u112 112),(R Z908 u22 22),(R Z908 u22 22)⟩,⟨(R u43 Z1789 43),(R Z5163 u78 78),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2508 113),(R (R Z5996 u30 30) u94 94),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z277,Z3671,Z277,Z277⟩,⟨Z1140,(R (R Z4770 u23 23) u87 87),Z1140,Z1140⟩,⟨Z1970,Z5302,Z1970,Z1970⟩,⟨(R u113 Z2718 113),Z6662,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z429,Z3881,Z429,Z429⟩,⟨Z1360,(R Z4920 u78 78),Z1360,Z1360⟩,⟨Z2088,(R (R Z5535 u23 23) u87 87),Z2088,Z2088⟩,⟨(R u60 Z2960 60),Z7079,(R u60 Z2960 60),(R u60 Z2960 60)⟩⟩,⟨⟨(R u80 Z597 80),(R (R Z4200 u23 23) u87 87),(R u80 Z597 80),(R u80 Z597 80)⟩,⟨Z1573,Z5046,Z1573,Z1573⟩,⟨(R u107 Z2270 107),(R Z5658 u112 112),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u128 Z3195 128),Z7638,(R u128 Z3195 128),(R u128 Z3195 128)⟩⟩⟩,⟨⟨⟨Z150,Z3521,Z7818,Z150⟩,⟨(R u84 Z972 84),Z4520,(R u84 Z972 84),(R u84 Z972 84)⟩,⟨Z1850,(R Z5214 u22 22),Z1850,Z1850⟩,⟨(R u49 Z2528 49),Z6144,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R Z323 u23 23),Z3733,(R Z323 u23 23),(R Z323 u23 23)⟩,⟨Z1255,(R (R Z4815 u23 23) u87 87),Z1255,Z1255⟩,⟨Z1994,(R Z5435 u22 22),Z1994,Z1994⟩,⟨Z2770,(R (R Z6784 u30 30) u94 94),Z2770,Z2770⟩⟩,⟨⟨Z476,Z4006,Z476,Z476⟩,⟨Z1400,(R Z4960 u22 22),Z1400,Z1400⟩,⟨Z2177,(R (R Z5558 u23 23) u87 87),Z2177,Z2177⟩,⟨(R Z2998 u124 124),Z7165,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R u45 Z631 45),(R Z4324 u22 22),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1604,(R Z5072 u78 78),Z1604,Z1604⟩,⟨(R u109 Z2315 109),Z5708,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u128 Z3294 128),(R (R Z7658 u30 30) u94 94),(R u128 Z3294 128),(R u128 Z3294 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3372,(R (R Z7701 u30 30) u94 94),(R u65 Z25 65)⟩,⟨(R u80 Z752 80),(R (R Z4378 u23 23) u87 87),(R u80 Z752 80),(R u80 Z752 80)⟩,⟨(R u128 (R u80 Z1661 80) 128),(R (R (R Z5114 u23 23) u78 78) u87 87),(R u128 (R u80 Z1661 80) 128),(R u128 (R u80 Z1661 80) 128)⟩,⟨(R u45 Z2336 45),Z5754,(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨Z185,Z3591,Z185,Z185⟩,⟨(R u84 Z1034 84),Z4644,(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨Z1882,Z5241,Z1882,Z1882⟩,⟨(R u113 Z2602 113),Z6424,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z363,Z3823,Z363,Z363⟩,⟨Z1309,(R Z4844 u112 112),Z1309,Z1309⟩,⟨Z2043,(R Z5493 u22 22),Z2043,Z2043⟩,⟨(R u56 Z2843 56),Z6891,(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨(R u43 Z519 43),Z4092,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u60 Z1432 60),Z4984,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u43 Z2224 43),Z5591,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u45 Z3108 45),Z7427,(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3434,Z7754,(R u1 Z42 1)⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R Z4414 u23 23) u87 87),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1771,(R Z5136 u78 78),Z1771,Z1771⟩,⟨(R Z2457 u16 16),Z5816,(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨(R u65 Z237 65),Z3639,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z1090 u87 87),Z4749,(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨(R u109 Z1931 109),Z5269,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R (R Z2675 u120 120) u124 124),(R (R Z6576 u30 30) u94 94),(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨(R u80 Z388 80),Z3864,(R u80 Z388 80),(R u80 Z388 80)⟩,⟨Z1342,Z4903,Z1342,Z1342⟩,⟨Z2060,(R (R Z5521 u23 23) u87 87),Z2060,Z2060⟩,⟨(R u113 Z2924 113),(R (R Z6992 u30 30) u94 94),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z565,(R Z4160 u78 78),Z565,Z565⟩,⟨(R Z1491 u30 30),Z5011,(R Z1491 u30 30),(R Z1491 u30 30)⟩,⟨(R u107 Z2241 107),Z5623,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u109 Z3147 109),(R (R Z7522 u30 30) u94 94),(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3488,(R (R Z7784 u30 30) u94 94),(R u1 Z92 1)⟩,⟨(R u84 Z923 84),Z4476,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨Z1807,(R Z5171 u78 78),Z1807,Z1807⟩,⟨(R u113 Z2512 113),Z6036,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z292,Z3680,Z292,Z292⟩,⟨(R Z1145 u94 94),(R Z4779 u112 112),(R Z1145 u94 94),(R Z1145 u94 94)⟩,⟨Z1976,(R (R (R Z5420 u22 22) u23 23) u87 87),Z1976,Z1976⟩,⟨(R u113 Z2726 113),Z6696,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u65 Z443 65),Z3886,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1383,Z4925,Z1383,Z1383⟩,⟨(R (R Z2101 u112 112) u120 120),(R (R Z5541 u23 23) u87 87),(R (R Z2101 u112 112) u120 120),(R (R Z2101 u112 112) u120 120)⟩,⟨Z2971,Z7112,Z2971,Z2971⟩⟩,⟨⟨Z605,Z4221,Z605,Z605⟩,⟨Z1579,(R (R Z5058 u22 22) u78 78),Z1579,Z1579⟩,⟨(R u45 Z2298 45),Z5664,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3211,Z7644,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3547,Z7837,(R Z162 u20 20)⟩,⟨(R u84 Z1017 84),Z4553,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1859,(R Z5221 u22 22),Z1859,Z1859⟩,⟨(R u49 Z2532 49),Z6160,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z333,Z3758,Z333,Z333⟩,⟨Z1278,(R (R Z4819 u23 23) u87 87),Z1278,Z1278⟩,⟨Z2009,(R Z5443 u22 22),Z2009,Z2009⟩,⟨Z2780,Z6822,Z2780,Z2780⟩⟩,⟨⟨Z484,Z4020,Z484,Z484⟩,⟨Z1407,(R (R Z4966 u23 23) u87 87),Z1407,Z1407⟩,⟨Z2195,(R (R Z5564 u23 23) u87 87),Z2195,Z2195⟩,⟨(R u60 (R u43 Z3009 43) 60),Z7234,(R u60 (R u43 Z3009 43) 60),(R u60 (R u43 Z3009 43) 60)⟩⟩,⟨⟨(R u109 Z659 109),(R Z4340 u22 22),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1611,(R (R Z5091 u22 22) u78 78),Z1611,Z1611⟩,⟨(R u109 Z2320 109),(R Z5712 u112 112),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u128 (R (R (R Z3316 u112 112) u120 120) u124 124) 128),Z7664,(R u128 (R (R (R Z3316 u112 112) u120 120) u124 124) 128),(R u128 (R (R (R Z3316 u112 112) u120 120) u124 124) 128)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3325,Z7673,(R u1 Z8 1)⟩,⟨(R (R Z692 u16 16) u30 30),(R Z4363 u22 22),(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨(R Z1622 u87 87),(R (R Z5101 u22 22) u78 78),(R Z1622 u87 87),(R Z1622 u87 87)⟩,⟨(R u109 Z2325 109),Z5724,(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨(R u84 Z173 84),Z3563,(R u84 Z173 84),(R u84 Z173 84)⟩,⟨(R u84 Z1022 84),Z4592,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1866,(R (R Z5226 u23 23) u87 87),Z1866,Z1866⟩,⟨(R u113 Z2553 113),Z6302,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z348,Z3763,Z348,Z348⟩,⟨Z1286,Z4826,Z1286,Z1286⟩,⟨Z2021,(R Z5453 u22 22),Z2021,Z2021⟩,⟨(R u56 Z2789 56),(R (R Z6849 u30 30) u94 94),(R u56 Z2789 56),(R u56 Z2789 56)⟩⟩,⟨⟨Z500,(R Z4052 u78 78),Z500,Z500⟩,⟨Z1412,(R (R Z4971 u23 23) u87 87),Z1412,Z1412⟩,⟨Z2204,(R (R Z5571 u23 23) u87 87),Z2204,Z2204⟩,⟨(R u107 Z3044 107),(R (R Z7257 u30 30) u94 94),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3385,Z7727,(R u65 Z30 65)⟩,⟨Z776,(R (R Z4388 u23 23) u87 87),Z776,Z776⟩,⟨(R u49 (R u1 Z1697 1) 49),(R Z5119 u78 78),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u109 Z2361 109),Z5766,(R u109 Z2361 109),(R u109 Z2361 109)⟩⟩,⟨⟨(R u1 Z195 1),Z3613,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u84 Z1040 84),Z4692,(R u84 Z1040 84),(R u84 Z1040 84)⟩,⟨Z1888,Z5248,Z1888,Z1888⟩,⟨(R u113 Z2613 113),(R (R Z6460 u30 30) u94 94),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R Z375 u16 16),Z3831,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1317,Z4857,Z1317,Z1317⟩,⟨Z2049,(R Z5508 u22 22),Z2049,Z2049⟩,⟨(R u56 Z2852 56),Z6932,(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨(R u43 Z531 43),(R Z4122 u78 78),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R u84 Z1444 84),Z4991,(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u107 Z2229 107),Z5598,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u45 Z3119 45),Z7447,(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3452,Z7761,(R u65 Z65 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4423,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1777,(R Z5142 u78 78),Z1777,Z1777⟩,⟨(R u49 Z2491 49),Z5862,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z256,Z3653,Z256,Z256⟩,⟨Z1125,(R Z4756 u78 78),Z1125,Z1125⟩,⟨Z1956,Z5283,Z1956,Z1956⟩,⟨(R u49 Z2693 49),(R (R Z6592 u30 30) u94 94),(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨(R u80 Z394 80),Z3874,(R u80 Z394 80),(R u80 Z394 80)⟩,⟨Z1353,(R Z4910 u78 78),Z1353,Z1353⟩,⟨(R u56 Z2066 56),(R (R Z5526 u23 23) u87 87),(R u56 Z2066 56),(R u56 Z2066 56)⟩,⟨Z2946,(R (R Z7006 u30 30) u94 94),Z2946,Z2946⟩⟩,⟨⟨(R Z588 u16 16),(R (R Z4170 u78 78) u112 112),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R Z1513 u94 94),Z5028,(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u43 Z2246 43),(R Z5638 u112 112),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R Z3179 u64 64),(R (R Z7588 u30 30) u94 94),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3496,(R (R Z7792 u30 30) u94 94),(R u65 Z125 65)⟩,⟨Z936,Z4505,Z936,Z936⟩,⟨(R u107 Z1830 107),(R Z5182 u78 78),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2517 113),Z6084,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z300,Z3708,Z300,Z300⟩,⟨(R (R (R Z1222 u20 20) u22 22) u23 23),(R Z4804 u22 22),(R (R (R Z1222 u20 20) u22 22) u23 23),(R (R (R Z1222 u20 20) u22 22) u23 23)⟩,⟨Z1985,(R (R (R Z5425 u22 22) u23 23) u87 87),Z1985,Z1985⟩,⟨Z2742,Z6724,Z2742,Z2742⟩⟩,⟨⟨Z460,(R Z3980 u78 78),Z460,Z460⟩,⟨Z1388,Z4935,Z1388,Z1388⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R (R Z5546 u23 23) u87 87) u112 112),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2990,(R (R Z7140 u30 30) u94 94),Z2990,Z2990⟩⟩,⟨⟨Z611,Z4252,Z611,Z611⟩,⟨Z1591,(R Z5063 u78 78),Z1591,Z1591⟩,⟨(R u45 Z2306 45),Z5678,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u128 Z3238 128),Z7650,(R u128 Z3238 128),(R u128 Z3238 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3335,Z7679,(R u1 Z18 1)⟩,⟨(R (R Z697 u16 16) u30 30),(R (R Z4371 u23 23) u87 87),(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨(R (R Z1647 u30 30) u64 64),(R (R (R Z5105 u23 23) u78 78) u87 87),(R (R Z1647 u30 30) u64 64),(R (R Z1647 u30 30) u64 64)⟩,⟨Z2329,Z5737,Z2329,Z2329⟩⟩,⟨⟨(R u84 Z177 84),Z3574,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨(R u84 Z1027 84),(R Z4604 u112 112),(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨Z1874,(R (R (R Z5230 u23 23) u87 87) u112 112),Z1874,Z1874⟩,⟨(R u113 Z2557 113),Z6340,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R Z352 u87 87),Z3769,(R Z352 u87 87),(R Z352 u87 87)⟩,⟨Z1296,Z4830,Z1296,Z1296⟩,⟨Z2028,(R Z5458 u22 22),Z2028,Z2028⟩,⟨Z2830,(R (R Z6854 u30 30) u94 94),Z2830,Z2830⟩⟩,⟨⟨(R Z507 u78 78),(R Z4064 u22 22),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u60 Z1417 60),(R (R Z4977 u23 23) u87 87),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u43 Z2212 43),(R (R (R Z5579 u23 23) u87 87) u112 112),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u60 Z3067 60),Z7279,(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩⟩,⟨⟨⟨Z35,Z3403,(R (R Z7737 u30 30) u94 94),Z35⟩,⟨(R u80 Z820 80),(R (R Z4398 u23 23) u87 87),(R u80 Z820 80),(R u80 Z820 80)⟩,⟨Z1731,(R Z5127 u78 78),Z1731,Z1731⟩,⟨(R u45 (R u43 Z2393 43) 45),Z5777,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩⟩,⟨⟨(R u65 Z221 65),Z3617,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R (R Z1064 u22 22) u23 23),(R Z4733 u78 78),(R (R Z1064 u22 22) u23 23),(R (R Z1064 u22 22) u23 23)⟩,⟨(R u45 Z1898 45),Z5256,(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨Z2626,(R (R Z6498 u30 30) u94 94),Z2626,Z2626⟩⟩,⟨⟨Z380,Z3854,Z380,Z380⟩,⟨Z1327,Z4861,Z1327,Z1327⟩,⟨Z2053,(R (R Z5512 u23 23) u87 87),Z2053,Z2053⟩,⟨(R (R u56 Z2861 56) u64 64),Z6943,(R (R u56 Z2861 56) u64 64),(R (R u56 Z2861 56) u64 64)⟩⟩,⟨⟨(R u107 Z548 107),(R (R (R Z4136 u23 23) u78 78) u87 87),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1451,(R Z4997 u112 112),Z1451,Z1451⟩,⟨(R u107 Z2234 107),(R Z5603 u112 112),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3127,(R (R Z7458 u30 30) u94 94),Z3127,Z3127⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3458,(R (R Z7772 u30 30) u94 94),(R u65 Z69 65)⟩,⟨(R (R Z905 u20 20) u22 22),Z4436,(R (R Z905 u20 20) u22 22),(R (R Z905 u20 20) u22 22)⟩,⟨Z1781,(R Z5151 u78 78),Z1781,Z1781⟩,⟨(R u49 Z2505 49),Z5964,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R Z268 u22 22),Z3665,(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z1133,(R Z4761 u78 78),Z1133,Z1133⟩,⟨Z1966,Z5297,Z1966,Z1966⟩,⟨(R u113 Z2712 113),Z6640,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z402,Z3878,Z402,Z402⟩,⟨Z1357,(R Z4915 u78 78),Z1357,Z1357⟩,⟨Z2076,(R (R Z5532 u23 23) u87 87),Z2076,Z2076⟩,⟨(R u60 Z2957 60),Z7068,(R u60 Z2957 60),(R u60 Z2957 60)⟩⟩,⟨⟨(R u80 Z592 80),(R Z4188 u78 78),(R u80 Z592 80),(R u80 Z592 80)⟩,⟨(R Z1517 u94 94),Z5041,(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u60 (R u43 Z2250 43) 60),Z5653,(R u60 (R u43 Z2250 43) 60),(R u60 (R u43 Z2250 43) 60)⟩,⟨(R (R Z3184 u30 30) u64 64),Z7620,(R (R Z3184 u30 30) u64 64),(R (R Z3184 u30 30) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3505,Z7808,(R u65 Z130 65)⟩,⟨(R Z960 u20 20),Z4511,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1841,(R Z5210 u22 22),Z1841,Z1841⟩,⟨Z2522,Z6132,Z2522,Z2522⟩⟩,⟨⟨Z315,Z3715,Z315,Z315⟩,⟨(R u84 Z1244 84),(R Z4812 u22 22),(R u84 Z1244 84),(R u84 Z1244 84)⟩,⟨Z1991,(R Z5431 u22 22),Z1991,Z1991⟩,⟨(R Z2759 u22 22),(R (R Z6739 u30 30) u94 94),(R Z2759 u22 22),(R Z2759 u22 22)⟩⟩,⟨⟨Z471,Z4000,Z471,Z471⟩,⟨Z1397,(R Z4955 u22 22),Z1397,Z1397⟩,⟨Z2155,(R (R Z5553 u23 23) u87 87),Z2155,Z2155⟩,⟨(R Z2994 u124 124),Z7158,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R u45 Z625 45),(R (R (R Z4316 u22 22) u23 23) u87 87),(R u45 Z625 45),(R u45 Z625 45)⟩,⟨Z1599,(R Z5067 u78 78),Z1599,Z1599⟩,⟨(R u45 Z2312 45),Z5697,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u128 Z3244 128),(R (R Z7655 u30 30) u94 94),(R u128 Z3244 128),(R u128 Z3244 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3352,(R (R Z7697 u30 30) u94 94),(R u65 Z22 65)⟩,⟨(R Z748 u16 16),(R (R Z4375 u23 23) u87 87),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z5109 u23 23) u78 78) u87 87),(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z1651 u16 16) u30 30) u64 64)⟩,⟨(R u45 Z2333 45),(R Z5745 u112 112),(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨Z182,Z3582,Z182,Z182⟩,⟨(R u84 Z1031 84),(R Z4629 u112 112),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1878,Z5236,Z1878,Z1878⟩,⟨(R u49 Z2578 49),Z6412,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z357,Z3813,Z357,Z357⟩,⟨Z1305,Z4838,Z1305,Z1305⟩,⟨Z2035,(R Z5474 u22 22),Z2035,Z2035⟩,⟨(R (R Z2837 u87 87) u120 120),Z6886,(R (R Z2837 u87 87) u120 120),(R (R Z2837 u87 87) u120 120)⟩⟩,⟨⟨(R Z511 u78 78),Z4076,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1425,Z4981,Z1425,Z1425⟩,⟨(R u43 Z2218 43),Z5588,(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R (R u60 Z3077 60) u64 64),Z7417,(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3418,Z7743,(R u1 Z39 1)⟩,⟨(R (R u80 (R Z827 u78 78) 80) u112 112),(R (R (R Z4402 u23 23) u87 87) u112 112),(R (R u80 (R Z827 u78 78) 80) u112 112),(R (R u80 (R Z827 u78 78) 80) u112 112)⟩,⟨Z1756,(R Z5131 u78 78),Z1756,Z1756⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z5797 u112 112),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩⟩,⟨⟨(R u65 Z231 65),Z3632,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1078,Z4739,Z1078,Z1078⟩,⟨(R u109 Z1924 109),(R Z5263 u112 112),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u60 (R u56 Z2645 56) 60),(R (R Z6570 u30 30) u94 94),(R u60 (R u56 Z2645 56) 60),(R u60 (R u56 Z2645 56) 60)⟩⟩,⟨⟨(R u80 Z384 80),Z3861,(R u80 Z384 80),(R u80 Z384 80)⟩,⟨Z1336,Z4881,Z1336,Z1336⟩,⟨(R u56 Z2057 56),(R (R (R Z5516 u23 23) u87 87) u112 112),(R u56 Z2057 56),(R u56 Z2057 56)⟩,⟨(R u49 Z2902 49),Z6975,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u107 Z557 107),(R Z4144 u78 78),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1477,Z5006,Z1477,Z1477⟩,⟨(R u107 Z2238 107),Z5615,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u109 Z3141 109),Z7475,(R u109 Z3141 109),(R u109 Z3141 109)⟩⟩⟩,⟨⟨⟨Z88,Z3464,(R (R Z7778 u30 30) u94 94),Z88⟩,⟨(R u84 Z920 84),Z4464,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R u43 Z1792 43),(R Z5164 u78 78),(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u113 Z2509 113),Z6000,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z283,Z3672,Z283,Z283⟩,⟨(R Z1142 u94 94),Z4771,(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨Z1972,(R Z5305 u112 112),Z1972,Z1972⟩,⟨(R u113 Z2719 113),Z6676,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3882,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1362,(R Z4922 u22 22),Z1362,Z1362⟩,⟨(R (R Z2096 u112 112) u120 120),(R (R Z5536 u23 23) u87 87),(R (R Z2096 u112 112) u120 120),(R (R Z2096 u112 112) u120 120)⟩,⟨(R u60 Z2961 60),Z7101,(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩,⟨⟨(R u80 Z602 80),Z4206,(R u80 Z602 80),(R u80 Z602 80)⟩,⟨Z1575,(R Z5049 u112 112),Z1575,Z1575⟩,⟨(R u107 Z2272 107),Z5661,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R u128 Z3196 128),Z7639,(R u128 Z3196 128),(R u128 Z3196 128)⟩⟩⟩,⟨⟨⟨Z152,Z3524,Z7819,Z152⟩,⟨Z982,(R Z4536 u112 112),Z982,Z982⟩,⟨Z1853,(R Z5215 u22 22),Z1853,Z1853⟩,⟨(R u49 Z2529 49),Z6148,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z328,Z3735,Z328,Z328⟩,⟨Z1267,(R (R Z4816 u23 23) u87 87),Z1267,Z1267⟩,⟨Z1995,(R (R Z5438 u22 22) u112 112),Z1995,Z1995⟩,⟨Z2777,Z6786,Z2777,Z2777⟩⟩,⟨⟨Z477,Z4008,Z477,Z477⟩,⟨Z1401,(R (R Z4961 u22 22) u112 112),Z1401,Z1401⟩,⟨Z2178,(R (R Z5559 u23 23) u87 87),Z2178,Z2178⟩,⟨Z2999,(R (R Z7193 u30 30) u94 94),Z2999,Z2999⟩⟩,⟨⟨(R u45 Z633 45),(R Z4325 u22 22),(R u45 Z633 45),(R u45 Z633 45)⟩,⟨Z1605,(R (R (R (R Z5088 u22 22) u23 23) u78 78) u87 87),Z1605,Z1605⟩,⟨(R u109 Z2316 109),Z5709,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u128 (R (R (R Z3311 u112 112) u120 120) u124 124) 128),Z7661,(R u128 (R (R (R Z3311 u112 112) u120 120) u124 124) 128),(R u128 (R (R (R Z3311 u112 112) u120 120) u124 124) 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3373,(R (R Z7702 u30 30) u94 94),(R u65 Z26 65)⟩,⟨(R u80 Z753 80),(R (R Z4379 u23 23) u87 87),(R u80 Z753 80),(R u80 Z753 80)⟩,⟨(R u128 (R u80 Z1670 80) 128),(R Z5115 u78 78),(R u128 (R u80 Z1670 80) 128),(R u128 (R u80 Z1670 80) 128)⟩,⟨(R u45 Z2337 45),(R Z5756 u112 112),(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨(R u84 Z186 84),Z3595,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u84 Z1036 84),Z4648,(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨Z1884,(R Z5242 u112 112),Z1884,Z1884⟩,⟨(R u113 Z2603 113),Z6428,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z365,Z3826,Z365,Z365⟩,⟨Z1310,Z4847,Z1310,Z1310⟩,⟨Z2044,(R (R Z5494 u22 22) u112 112),Z2044,Z2044⟩,⟨(R u56 Z2844 56),(R (R Z6892 u30 30) u94 94),(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨(R u43 Z521 43),Z4100,(R u43 Z521 43),(R u43 Z521 43)⟩,⟨(R Z1434 u20 20),Z4985,(R Z1434 u20 20),(R Z1434 u20 20)⟩,⟨(R u43 Z2225 43),Z5592,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u45 Z3111 45),Z7428,(R u45 Z3111 45),(R u45 Z3111 45)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3436,Z7755,(R u1 Z43 1)⟩,⟨(R u49 (R u1 Z849 1) 49),(R (R Z4416 u23 23) u87 87),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1772,(R Z5137 u78 78),Z1772,Z1772⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z5823 u112 112),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨(R u65 Z239 65),Z3641,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1091 u87 87),Z4750,(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨(R u109 Z1936 109),Z5270,(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨(R u49 Z2682 49),(R (R Z6582 u30 30) u94 94),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z389,Z3866,Z389,Z389⟩,⟨Z1343,(R Z4904 u78 78),Z1343,Z1343⟩,⟨(R u56 Z2061 56),(R (R Z5522 u23 23) u87 87),(R u56 Z2061 56),(R u56 Z2061 56)⟩,⟨(R u113 Z2928 113),Z6995,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z573,(R Z4165 u78 78),Z573,Z573⟩,⟨Z1492,Z5015,Z1492,Z1492⟩,⟨Z2242,Z5624,Z2242,Z2242⟩,⟨(R u109 Z3150 109),Z7525,(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3489,(R (R Z7787 u30 30) u94 94),(R u1 Z100 1)⟩,⟨(R u84 Z924 84),Z4480,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R u107 Z1815 107),(R (R Z5173 u78 78) u112 112),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2513 113),(R (R Z6068 u30 30) u94 94),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R Z294 u78 78),Z3683,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R Z1146 u94 94),Z4782,(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨Z1981,(R (R (R Z5421 u22 22) u23 23) u87 87),Z1981,Z1981⟩,⟨Z2731,Z6713,Z2731,Z2731⟩⟩,⟨⟨(R u65 Z446 65),Z3898,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1384,Z4926,Z1384,Z1384⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R Z5542 u23 23) u87 87),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2978,(R (R Z7128 u30 30) u94 94),Z2978,Z2978⟩⟩,⟨⟨Z606,Z4224,Z606,Z606⟩,⟨Z1582,(R (R (R Z5059 u23 23) u78 78) u87 87),Z1582,Z1582⟩,⟨(R u45 Z2299 45),Z5665,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R Z3232 u64 64),Z7646,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3550,Z7838,(R Z164 u20 20)⟩,⟨(R u84 Z1018 84),Z4556,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1861,(R (R Z5222 u23 23) u87 87),Z1861,Z1861⟩,⟨(R u113 Z2549 113),Z6184,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z335,Z3759,Z335,Z335⟩,⟨Z1279,(R (R Z4820 u23 23) u87 87),Z1279,Z1279⟩,⟨Z2015,(R Z5445 u22 22),Z2015,Z2015⟩,⟨(R Z2781 u120 120),Z6823,(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨Z488,(R Z4032 u112 112),Z488,Z488⟩,⟨Z1408,(R (R Z4967 u23 23) u87 87),Z1408,Z1408⟩,⟨Z2197,(R (R Z5565 u23 23) u87 87),Z2197,Z2197⟩,⟨(R u43 Z3018 43),Z7235,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R u109 Z660 109),(R Z4341 u22 22),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1614,(R (R Z5093 u22 22) u78 78),Z1614,Z1614⟩,⟨(R u109 Z2321 109),Z5715,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3317,Z7667,Z3317,Z3317⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38544 ok38544)
