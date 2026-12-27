import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H4_R1_H1_R1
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
private def s33176 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 3457359) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 24741897609229) (lf 7822194198753371848744) (lf 24741897609229) (lf 24741897609229)) (node (lf 1062970472298791052) (lf 1071979317867429924) (lf 1062970472298791052) (lf 1062970472298791052)) (node (lf 16846250155) (lf 855780696961564720) (lf 16846250155) (lf 16846250155))) (node (node (lf 11476770955) (lf 774708756708950046) (lf 11476770955) (lf 11476770955)) (node (lf 62126769446953) (lf 9371873825534146887724) (lf 62126769446953) (lf 62126769446953)) (node (lf 9003002017000365523092) (lf 1062977069569114216) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 132506789224625) (lf 134151425392676) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 116558232961156) (lf 1116991674574110772) (lf 116558232961156) (lf 116558232961156)) (node (lf 12819194011) (lf 9371900858127027437632) (lf 12819194011) (lf 12819194011)) (node (lf 9224371956932425629850) (lf 101165808320524) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 1693419988130267224) (lf 8781587024572645507120) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 125905692598437) (lf 1144052856904466556) (lf 125905692598437) (lf 125905692598437)) (node (lf 117111478853765) (lf 1004407179904008204) (lf 117111478853765) (lf 117111478853765)) (node (lf 16443613413) (lf 1044913185855340558) (lf 16443613413) (lf 16443613413)) (lf 3195149))) (node (node (node (lf 1089541) (lf 3408225) (lf 1089541) (lf 1089541)) (node (lf 90673421238059478307651596) (lf 8265006128515753967656) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 8781650092566125265038) (lf 101166881595440) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 139104396091565) (lf 1310780) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 5301854223) (lf 1080950779504255006) (lf 5301854223) (lf 5301854223)) (node (lf 16308936883) (lf 7600923348458071916596) (lf 16308936883) (lf 16308936883)) (node (lf 2023647) (lf 8781289765007005958152) (lf 2023647) (lf 2023647)) (node (lf 68727597867109) (lf 11140562982) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 10671579283) (lf 1080969471201902627) (lf 10671579283) (lf 10671579283)) (node (lf 8389107757) (lf 9371954905720602493000) (lf 8389107757) (lf 8389107757)) (node (lf 1040479) (lf 91268860657676) (lf 1040479) (lf 1040479)) (node (lf 16980599027) (lf 1071961177267748926) (lf 16980599027) (lf 16980599027))) (node (node (lf 1035920284480454790) (lf 8264916051025648255006) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 40136939708425) (lf 116008006680590) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040911015) (lf 90169885884436) (lf 16040911015) (lf 16040911015)) (lf 3440927))) (node (node (node (lf 11074183301) (lf 3342701) (lf 11074183301) (lf 11074183301)) (node (lf 4228259883) (lf 9298167911833444024360) (lf 4228259883) (lf 4228259883)) (node (lf 15101206735) (lf 1071979318672736304) (lf 15101206735) (lf 15101206735)) (node (lf 132507192090831) (lf 8560036937906308562980) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 11879424137) (lf 1008913530189774888) (lf 11879424137) (lf 11879424137)) (node (lf 101716973740197) (lf 8265096207105371308084) (lf 101716973740197) (lf 101716973740197)) (node (lf 15101272277) (lf 8560036922513145774088) (lf 15101272277) (lf 15101272277)) (node (lf 139104933028021) (lf 11408998442) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 1288081174635470862) (lf 954876383787122766) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 17114325151) (lf 9298239993616737894484) (lf 17114325151) (lf 17114325151)) (node (lf 1013431976446263456) (lf 1062926485121630220) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 14020088509751603462204) (lf 1071984262045827132) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 128104447402149) (lf 8265006123018195828766) (lf 128104447402149) (lf 128104447402149)) (node (lf 128106595131529) (lf 96767761440816) (lf 128106595131529) (lf 128106595131529)) (node (lf 132506789404841) (lf 8560226080294565445652) (lf 132506789404841) (lf 132506789404841)) (lf 3326257))) (node (node (node (lf 7305658333200028598407) (lf 3219847) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 7449403407) (lf 7379562415175108132908) (lf 7449403407) (lf 7449403407)) (node (lf 1728707) (lf 122609505796156) (lf 1728707) (lf 1728707)) (node (lf 62129856913457) (lf 97867541135396) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 3422773267) (lf 1135001675037114412) (lf 3422773267) (lf 3422773267)) (node (lf 1396180759832051750) (lf 7822320312737077985344) (lf 1396180759832051750) (lf 1396180759832051750)) (node (lf 1007643) (lf 936823494652952584) (lf 1007643) (lf 1007643)) (node (lf 8523817079) (lf 1044936280431722544) (lf 8523817079) (lf 8523817079))) (node (node (lf 319523) (lf 1080987068958376032) (lf 319523) (lf 319523)) (node (lf 106115624206496) (lf 1004399483054063624) (lf 106115624206496) (lf 106115624206496)) (node (lf 8929278100447367282850) (lf 87970460172302) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 1148555360443547838) (lf 130857453863016) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 128105521160329) (lf 9298113863140357341214) (lf 128105521160329) (lf 128105521160329)) (node (lf 13893197963) (lf 1310803) (lf 13893197963) (lf 13893197963)) (node (lf 8855486620552901755048) (lf 91270203015206) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3506497)))) (node (node (node (node (lf 1335429) (lf 3375445) (lf 1335429) (lf 1335429)) (node (lf 59926403964941) (lf 9297933724652820332584) (lf 59926403964941) (lf 59926403964941)) (node (lf 43435743043599) (lf 122607895887910) (lf 43435743043599) (lf 43435743043599)) (node (lf 68727060930605) (lf 11812470832) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 7453250302387237781643) (lf 878300893987373086) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 132503030833321) (lf 9298113870836938735660) (lf 132503030833321) (lf 132503030833321)) (node (lf 974931) (lf 15838576723) (lf 974931) (lf 974931)) (node (lf 1085498367919390896) (lf 792724797909237798) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 116560313360516) (lf 1135014320561684532) (lf 116560313360516) (lf 116560313360516)) (node (lf 137451705614506) (lf 9371954901322555981888) (lf 137451705614506) (lf 137451705614506)) (node (lf 794717) (lf 1044923083876270092) (lf 794717) (lf 794717)) (node (lf 1121531563521933528) (lf 127555160834096) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 6641602578041397330052) (lf 7379454321087469649950) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 8412670170696942895236) (lf 1062965519932293132) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16443547813) (lf 104463134605326) (lf 16443547813) (lf 16443547813)) (lf 3408153))) (node (node (node (lf 4630585349) (lf 3514795) (lf 4630585349) (lf 4630585349)) (node (lf 95119232770189) (lf 9371810772940340330536) (lf 95119232770189) (lf 95119232770189)) (node (lf 62127843434569) (lf 855780691794182192) (lf 62127843434569) (lf 62127843434569)) (node (lf 15906676909) (lf 12751994942) (lf 15906676909) (lf 15906676909))) (node (node (lf 13892706439) (lf 1134993975837745182) (lf 13892706439) (lf 13892706439)) (node (lf 1482805) (lf 9150449850652492824628) (lf 1482805) (lf 1482805)) (node (lf 9076798002143725928598) (lf 855771899257929736) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 68727329169461) (lf 8781713119864653971494) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1269899) (lf 1116999922857476160) (lf 1269899) (lf 1269899)) (node (lf 4362592287) (lf 9298113889528636407886) (lf 4362592287) (lf 4362592287)) (node (lf 2089183) (lf 7010528436916257636364) (lf 2089183) (lf 2089183)) (node (lf 17114816747) (lf 15839199340) (lf 17114816747) (lf 17114816747))) (node (node (lf 22542605918217) (lf 9371720695450234617886) (lf 22542605918217) (lf 22542605918217)) (node (lf 57729796874309) (lf 950349691261059092) (lf 57729796874309) (lf 57729796874309)) (node (lf 1908841) (lf 828759098391920660) (lf 1908841) (lf 1908841)) (lf 3195173))) (node (node (node (lf 1105927) (lf 3178869) (lf 1105927) (lf 1105927)) (node (lf 3288653839) (lf 9372026945722454507560) (lf 3288653839) (lf 3288653839)) (node (lf 1712329) (lf 14966718512) (lf 1712329) (lf 1712329)) (node (lf 140203773485263) (lf 765702100633337892) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 14027202701) (lf 810742501865848876) (lf 14027202701) (lf 14027202701)) (node (lf 134702322573477) (lf 9371900851529957670964) (lf 134702322573477) (lf 134702322573477)) (node (lf 16711950553) (lf 8560054936911655288840) (lf 16711950553) (lf 16711950553)) (node (lf 139104664461525) (lf 8560172049193664806954) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 105014166282383) (lf 1144027568137027662) (lf 105014166282383) (lf 105014166282383)) (node (lf 1441187619047702576) (lf 9372081013107238862932) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1990885) (lf 7674728317161321299980) (lf 1990885) (lf 1990885)) (node (lf 139105000128732) (lf 15972810812) (lf 139105000128732) (lf 139105000128732))) (node (node (lf 101716168335497) (lf 9371810767442782191646) (lf 101716168335497) (lf 101716168335497)) (node (lf 7969930299079227113608) (lf 14161281084) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 136905372803301) (lf 134150351650836) (lf 136905372803301) (lf 136905372803301)) (lf 3326259))) (node (node (node (lf 9740205152082650513412) (lf 3441021) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 11142328850567661961230) (lf 8855301941074556616748) (lf 11142328850567661961230) (lf 11142328850567661961230)) (node (lf 64327135043605) (lf 130856849883196) (lf 64327135043605) (lf 64327135043605)) (node (lf 62129722499121) (lf 12349374500) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 12013723795) (lf 864790088797028387) (lf 12013723795) (lf 12013723795)) (node (lf 106115288703145) (lf 9298059838636526469184) (lf 106115288703145) (lf 106115288703145)) (node (lf 1810635) (lf 114358336749576) (lf 1810635) (lf 1810635)) (node (lf 1040503) (lf 1044931877553012784) (lf 1040503) (lf 1040503))) (node (node (lf 1368227) (lf 1117015865977405536) (lf 1368227) (lf 1368227)) (node (lf 581699) (lf 950340894631034892) (lf 581699) (lf 581699)) (node (lf 7047258149) (lf 10738581518) (lf 7047258149) (lf 7047258149)) (lf 3162371)) (node (node (lf 8560118009301034123400) (lf 9298167906335885885470) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 15906463885) (lf 950356289404665892) (lf 15906463885) (lf 15906463885)) (node (lf 7449976939) (lf 792727003643379754) (lf 7449976939) (lf 7449976939)) (lf 3195205)))) (node (node (node (node (lf 1335431) (lf 3490133) (lf 1335431) (lf 1335431)) (node (lf 33538393350157) (lf 8264952085320225423400) (lf 33538393350157) (lf 33538393350157)) (node (lf 100949364644900102929432590) (lf 1071979318001647654) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 132507057873069) (lf 1507488) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 11610988683) (lf 900827138461597726) (lf 11610988683) (lf 11610988683)) (node (lf 12953460905) (lf 9298167914032467279916) (lf 12953460905) (lf 12953460905)) (node (lf 1827033) (lf 15973736558) (lf 1827033) (lf 1827033)) (node (lf 7852679219) (lf 101166210318374) (lf 7852679219) (lf 7852679219))) (node (node (lf 18790645768) (lf 900827140743299136) (lf 18790645768) (lf 18790645768)) (node (lf 1126004372394033306) (lf 9298276011418640646208) (lf 1126004372394033306) (lf 1126004372394033306)) (node (lf 15101305045) (lf 6493992581253686394892) (lf 15101305045) (lf 15101305045)) (node (lf 1121531562716496056) (lf 134152230699056) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 8412526040113556504708) (lf 9150341752166807830558) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 13893181639) (lf 1098994316951322636) (lf 13893181639) (lf 13893181639)) (node (lf 7047274567) (lf 134149948997646) (lf 7047274567) (lf 7047274567)) (lf 3522841))) (node (node (node (lf 4630814725) (lf 3309923) (lf 4630814725) (lf 4630814725)) (node (lf 130304007577765) (lf 9371873823335123632168) (lf 130304007577765) (lf 130304007577765)) (node (lf 1513271053890756680) (lf 1004410480854859824) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 69826572574799) (lf 13959954512) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 10805698701) (lf 1144021518340046878) (lf 10805698701) (lf 10805698701)) (node (lf 29140480991253) (lf 8265042163909842763828) (lf 29140480991253) (lf 29140480991253)) (node (lf 8120901717) (lf 828752500516749320) (lf 8120901717) (lf 8120901717)) (node (lf 139104933028083) (lf 96768432144426) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1279072873453092876) (lf 1135014321366990912) (lf 1279072873453092876) (lf 1279072873453092876)) (node (lf 69823350956063) (lf 9371954909019137376334) (lf 69823350956063) (lf 69823350956063)) (node (lf 12986944728738600517712) (lf 792710504258076684) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 2072701) (lf 936856480001851452) (lf 2072701) (lf 2072701))) (node (node (lf 57727112241161) (lf 8264952079822667284510) (lf 57727112241161) (lf 57727112241161)) (node (lf 99135754527527676485877828) (lf 116008409333780) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 66528037642313) (lf 101165002358804) (lf 66528037642313) (lf 66528037642313)) (lf 3326245))) (node (node (node (lf 4764852231) (lf 3252619) (lf 4764852231) (lf 4764852231)) (node (lf 7449485327) (lf 7379508371979579588652) (lf 7449485327) (lf 7449485327)) (node (lf 132506252353737) (lf 127558315606120) (lf 132506252353737) (lf 132506252353737)) (node (lf 1144046262788374734) (lf 93469494558756) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 14027202721) (lf 878307491996762156) (lf 14027202721) (lf 14027202721)) (node (lf 134702591025301) (lf 9371954894725486215220) (lf 134702591025301) (lf 134702591025301)) (node (lf 761931) (lf 7231916385199915925512) (lf 761931) (lf 761931)) (node (lf 9298276040563618513108) (lf 114360618450986) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 8191210140627843072142) (lf 1117009263874179139) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 175926223011888) (lf 9298276029010826690656) (lf 175926223011888) (lf 175926223011888)) (node (lf 1990887) (lf 8707800028486463782924) (lf 1990887) (lf 1990887)) (node (lf 2089087) (lf 134153170223166) (lf 2089087) (lf 2089087))) (node (node (lf 97318121808009) (lf 9150485867354883948574) (lf 97318121808009) (lf 97318121808009)) (node (lf 8560262142083443753096) (lf 122608298491966) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 136904835899561) (lf 855774099891798052) (lf 136904835899561) (lf 136904835899561)) (lf 3424567))) (node (node (node (lf 11342520453) (lf 3408255) (lf 11342520453) (lf 11342520453)) (node (lf 4362477613) (lf 7822320301741961707564) (lf 4362477613) (lf 4362477613)) (node (lf 119311307415701) (lf 1826876) (lf 119311307415701) (lf 119311307415701)) (node (lf 132507192107217) (lf 1044925280483246116) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 172037) (lf 954862082686615587) (lf 172037) (lf 172037)) (node (lf 105565532881064) (lf 8855365002464456196160) (lf 105565532881064) (lf 105565532881064)) (node (lf 2056415) (lf 7010402336126691033100) (lf 2056415) (lf 2056415)) (node (lf 17114783987) (lf 7231979457584931782704) (lf 17114783987) (lf 17114783987))) (node (node (lf 29140078370853) (lf 1135030264486920288) (lf 29140078370853) (lf 29140078370853)) (node (lf 1613893) (lf 1004392886252634124) (lf 1613893) (lf 1613893)) (node (lf 7852564549) (lf 765690006005432334) (lf 7852564549) (lf 7852564549)) (lf 3350935)) (node (node (lf 15772000427) (lf 9372026940224896368670) (lf 15772000427) (lf 15772000427)) (node (lf 15906513037) (lf 122606552842276) (lf 15906513037) (lf 15906513037)) (node (lf 7449960523) (lf 855777398426681386) (lf 7449960523) (lf 7449960523)) (lf 3342661)))) (node (node (node (node (lf 1597579) (lf 3391835) (lf 1597579) (lf 1597579)) (node (lf 59927477723173) (lf 9371756729744811786280) (lf 59927477723173) (lf 59927477723173)) (node (lf 131405532684431) (lf 1004407181917274154) (lf 131405532684431) (lf 131405532684431)) (node (lf 139104396091621) (lf 127554087092284) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 1417357) (lf 1008895937332641822) (lf 1417357) (lf 1417357)) (node (lf 1080969475564863656) (lf 9298276000423524368428) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 1728711) (lf 7674476113383164837896) (lf 1728711) (lf 1728711)) (node (lf 16846348531) (lf 855775192826740774) (lf 16846348531) (lf 16846348531))) (node (node (lf 18791202824) (lf 954868679756505152) (lf 18791202824) (lf 18791202824)) (node (lf 4362575917) (lf 8855392028460266979400) (lf 4362575917) (lf 4362575917)) (node (lf 16980353237) (lf 7674584201973245181964) (lf 16980353237) (lf 16980353237)) (node (lf 8389615723) (lf 134152364916786) (lf 8389615723) (lf 8389615723))) (node (node (lf 843815) (lf 7084324430306089467934) (lf 843815) (lf 843815)) (node (lf 13893165191) (lf 122606285078542) (lf 13893165191) (lf 13893165191)) (node (lf 16577798375) (lf 87970862825492) (lf 16577798375) (lf 16577798375)) (lf 3473693))) (node (node (node (lf 13221568645) (lf 3309929) (lf 13221568645) (lf 13221568645)) (node (lf 1062946280693907596) (lf 9298113868637915480104) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 1712335) (lf 1044951123838697520) (lf 1712335) (lf 1712335)) (node (lf 8523735143) (lf 16375873652) (lf 8523735143) (lf 8523735143))) (node (node (lf 11879587983) (lf 864783498371137576) (lf 11879587983) (lf 11879587983)) (node (lf 64325524299813) (lf 8265069185507607035956) (lf 64325524299813) (lf 64325524299813)) (node (lf 794713) (lf 90169080578056) (lf 794713) (lf 794713)) (node (lf 139104664576181) (lf 882798990016872490) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1279072875734794252) (lf 1080973874818842696) (lf 1279072875734794252) (lf 1279072875734794252)) (node (lf 8523341855) (lf 9150593983432754987092) (lf 8523341855) (lf 8523341855)) (node (lf 1013431976714764496) (lf 801717703512834060) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 14020088513050675347548) (lf 1062963868517138492) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 57727649128457) (lf 9371756724247253647390) (lf 57727649128457) (lf 57727649128457)) (node (lf 99135754527527676485861384) (lf 122606553661476) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 108807751488355205487820840) (lf 1098959680723976212) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3211569))) (node (node (node (lf 13355786375) (lf 3449251) (lf 13355786375) (lf 13355786375)) (node (lf 4228210703) (lf 8855247897879028072492) (lf 4228210703) (lf 4228210703)) (node (lf 696403) (lf 1728696) (lf 696403) (lf 696403)) (node (lf 62129856946281) (lf 8707655926492527198244) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 936845490254889100) (lf 954870334929666092) (lf 936845490254889100) (lf 936845490254889100)) (node (lf 1098979476296319124) (lf 9298276004821570879540) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 1007699) (lf 1044936277747367944) (lf 1007699) (lf 1007699)) (node (lf 9298262528114529304756) (lf 129753781469226) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 123708011454623) (lf 1135023667417153620) (lf 123708011454623) (lf 123708011454623)) (node (lf 106115288670369) (lf 9372063014101892137072) (lf 106115288670369) (lf 106115288670369)) (node (lf 1925315) (lf 130851279847436) (lf 1925315) (lf 1925315)) (node (lf 14093884494345342271550) (lf 8781713142954398154832) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 128104447385737) (lf 9298086841542593069086) (lf 128104447385737) (lf 128104447385737)) (node (lf 1695947) (lf 129756533358700) (lf 1695947) (lf 1695947)) (node (lf 132506789159081) (lf 1071946882005975076) (lf 132506789159081) (lf 132506789159081)) (lf 3350935))) (node (node (node (lf 1006739467) (lf 3539327) (lf 1006739467) (lf 1006739467)) (node (lf 7583834161) (lf 9298059827641410191404) (lf 7583834161) (lf 7583834161)) (node (lf 9003002018649834406084) (lf 1044951125986181200) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 132507191877809) (lf 114360215797796) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 5704687637) (lf 1008905279020367907) (lf 5704687637) (lf 5704687637)) (node (lf 1116998273120764072) (lf 8265096213702441074752) (lf 1116998273120764072) (lf 1116998273120764072)) (node (lf 1728667) (lf 81373255860236) (lf 1728667) (lf 1728667)) (node (lf 13872496543863466164312) (lf 8560172052492199690288) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 88255274378863047984037892) (lf 1135039060579942512) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 14295834821) (lf 101164465676300) (lf 14295834821) (lf 14295834821)) (node (lf 15906709733) (lf 96766553096206) (lf 15906709733) (lf 15906709733)) (lf 3227913)) (node (node (lf 33538393350187) (lf 6641602578033813061672) (lf 33538393350187) (lf 33538393350187)) (node (lf 15906611341) (lf 1004417077119418404) (lf 15906611341) (lf 15906611341)) (node (lf 15906726059) (lf 1098971778305130538) (lf 15906726059) (lf 15906726059)) (lf 3424585))))) (node (node (node (node (node (lf 1106053) (lf 3539279) (lf 1106053) (lf 1106053)) (node (lf 59926403964965) (lf 8264916056523206393896) (lf 59926403964965) (lf 59926403964965)) (node (lf 1062970471896088716) (lf 14161313828) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 15772246187) (lf 936845490254381104) (lf 15772246187) (lf 15772246187))) (node (node (lf 11476787339) (lf 774706001822973982) (lf 11476787339) (lf 11476787339)) (node (lf 11216124835161333661736) (lf 8265096202707324796972) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 729159) (lf 15571083368) (lf 729159) (lf 729159)) (node (lf 1085498367919587536) (lf 765703200144965670) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 116560313360530) (lf 1116999922052169780) (lf 116560313360530) (lf 116560313360530)) (node (lf 16845889707) (lf 8855446067257749012544) (lf 16845889707) (lf 16845889707)) (node (lf 1810525) (lf 87970325954572) (lf 1810525) (lf 1810525)) (node (lf 136905775554793) (lf 114361021104176) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 99517145063557) (lf 6346436652957855711262) (lf 99517145063557) (lf 99517145063557)) (node (lf 15369674949) (lf 950373879980359692) (lf 15369674949) (lf 15369674949)) (node (lf 15906676933) (lf 1062927584633257998) (lf 15906676933) (lf 15906676933)) (lf 3244301))) (node (node (node (lf 872488965) (lf 3440993) (lf 872488965) (lf 872488965)) (node (lf 97318390292645) (lf 8855301938875533361192) (lf 97318390292645) (lf 97318390292645)) (node (lf 8781650092016033906830) (lf 116010826203184) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16175177901) (lf 936853186835775550) (lf 16175177901) (lf 16175177901))) (node (node (lf 10671480971) (lf 1080971123556745246) (lf 10671480971) (lf 10671480971)) (node (lf 133602810945683) (lf 7822284277342989189172) (lf 133602810945683) (lf 133602810945683)) (node (lf 2023623) (lf 738678308946083848) (lf 2023623) (lf 2023623)) (node (lf 68727597867093) (lf 8781505954281794551846) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 10671579275) (lf 1080969474624847936) (lf 10671579275) (lf 10671579275)) (node (lf 11658900736126696718380) (lf 9372026963314640552008) (lf 11658900736126696718380) (lf 11658900736126696718380)) (node (lf 778271) (lf 6494019602851450667020) (lf 778271) (lf 778271)) (node (lf 16980599019) (lf 12752191550) (lf 16980599019) (lf 16980599019))) (node (node (lf 126455045701766) (lf 8855211861385427648542) (lf 126455045701766) (lf 126455045701766)) (node (lf 57729796874311) (lf 1004407180038225934) (lf 57729796874311) (lf 57729796874311)) (node (lf 16577781927) (lf 828753600833699860) (lf 16577781927) (lf 16577781927)) (lf 3473695))) (node (node (node (lf 13221666949) (lf 3285391) (lf 13221666949) (lf 13221666949)) (node (lf 3288686607) (lf 9371954888128416448552) (lf 3288686607) (lf 3288686607)) (node (lf 16174948559) (lf 1098994319367241776) (lf 16174948559) (lf 16174948559)) (node (lf 140203907735783) (lf 91270471270436) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 14026907785) (lf 1080956280485314600) (lf 14026907785) (lf 14026907785)) (node (lf 101716973740181) (lf 8855392017465150701620) (lf 101716973740181) (lf 101716973740181)) (node (lf 14564368585) (lf 765686707470549000) (lf 14564368585) (lf 14564368585)) (node (lf 136905641205973) (lf 8707718980185845383210) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 10551960982613777399822) (lf 1008919579315667022) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 139650863194270) (lf 9372026969911710318676) (lf 139650863194270) (lf 139650863194270)) (node (lf 106994141370981130044981282) (lf 1071933684510588940) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 139105067245805) (lf 15570108476) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 101716705222823) (lf 8855301933377975222302) (lf 101716705222823) (lf 101716705222823)) (node (lf 128107132035209) (lf 122607358967856) (lf 128107132035209) (lf 128107132035209)) (node (lf 136904835915977) (lf 114359142055956) (lf 136904835915977) (lf 136904835915977)) (lf 3162419))) (node (node (node (lf 1122313) (lf 3375485) (lf 1122313) (lf 1122313)) (node (lf 7449600015) (lf 7600923344060025405484) (lf 7449600015) (lf 7449600015)) (node (lf 1990867) (lf 129756532932668) (lf 1990867) (lf 1990867)) (node (lf 62129856716849) (lf 101166076100644) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 10134659219) (lf 1135014320024813612) (lf 10134659219) (lf 10134659219)) (node (lf 170432221659186) (lf 8265042170506912530496) (lf 170432221659186) (lf 170432221659186)) (node (lf 104576584825608356753915930) (lf 1044909887320457224) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 991351) (lf 12349472816) (lf 991351) (lf 991351))) (node (node (lf 352291) (lf 1117015860944044067) (lf 352291) (lf 352291)) (node (lf 869299194036617376) (lf 122607895642120) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 7315726437) (lf 855771899660582926) (lf 7315726437) (lf 7315726437)) (node (lf 1148555359906676926) (lf 130857722298476) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 6789194545579406164104) (lf 9371900839435329765406) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 14027415749) (lf 1728672) (lf 14027415749) (lf 14027415749)) (node (lf 9150634525732254580904) (lf 855775199403425830) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3522881)))) (node (node (node (node (lf 1597573) (lf 3391829) (lf 1597573) (lf 1597573)) (node (lf 33538393350181) (lf 9371720700947792756776) (lf 33538393350181) (lf 33538393350181)) (node (lf 100949364644900102929465414) (lf 116009617293350) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 13429734148749317144620) (lf 12349341756) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 1155085) (lf 864780749256523806) (lf 1155085) (lf 1155085)) (node (lf 12953460909) (lf 9371900847131911159852) (lf 12953460909) (lf 12953460909)) (node (lf 974919) (lf 15839420524) (lf 974919) (lf 974919)) (node (lf 1085498367650955440) (lf 7010555472807673069606) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 10671546515) (lf 1144013272338382900) (lf 10671546515) (lf 10671546515)) (node (lf 137451705614490) (lf 9150666030031676768320) (lf 137451705614490) (lf 137451705614490)) (node (lf 8389369941) (lf 1098966279404814348) (lf 8389369941) (lf 8389369941)) (node (lf 1121531563521933496) (lf 8781713125362212110384) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 8412526040113757855906) (lf 7822176178857304195102) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1630279) (lf 1062972117002059788) (lf 1630279) (lf 1630279)) (node (lf 15369543845) (lf 8781532962685419290638) (lf 15369543845) (lf 15369543845)) (lf 3424537))) (node (node (node (lf 2483134469) (lf 3539297) (lf 2483134469) (lf 2483134469)) (node (lf 130303739125925) (lf 7822320299542938452008) (lf 130303739125925) (lf 130303739125925)) (node (lf 62128917192783) (lf 855780692599488560) (lf 62128917192783) (lf 62128917192783)) (node (lf 16980484269) (lf 1044949473497514064) (lf 16980484269) (lf 16980484269))) (node (node (lf 13892837519) (lf 1134996726899245086) (lf 13892837519) (lf 13892837519)) (node (lf 33538661834789) (lf 9298023803242437673012) (lf 33538661834789) (lf 33538661834789)) (node (lf 1777753) (lf 10738532360) (lf 1777753) (lf 1777753)) (node (lf 112434676557187077582389300) (lf 134151559610406) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 4093861909) (lf 1135012667535654947) (lf 4093861909) (lf 4093861909)) (node (lf 8523358271) (lf 9371900865823608832078) (lf 8523358271) (lf 8523358271)) (node (lf 1826975) (lf 7674611223571009454092) (lf 1826975) (lf 1826975)) (node (lf 2089211) (lf 15973417070) (lf 2089211) (lf 2089211))) (node (node (lf 57727112241189) (lf 7084360459103108497438) (lf 57727112241189) (lf 57727112241189)) (node (lf 44535120437257) (lf 1004392886789505044) (lf 44535120437257) (lf 44535120437257)) (node (lf 66528037642343) (lf 96766955749396) (lf 66528037642343) (lf 66528037642343)) (lf 3227941))) (node (node (node (lf 1006706695) (lf 3195253) (lf 1006706695) (lf 1006706695)) (node (lf 7449485351) (lf 9298275998224501112872) (lf 7449485351) (lf 7449485351)) (node (lf 16175079633) (lf 12348710972) (lf 16175079633) (lf 16175079633)) (node (lf 9372026984762366017742) (lf 7674611236765148987428) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 11879587977) (lf 864785690750451747) (lf 11879587977) (lf 11879587977)) (node (lf 134702322573461) (lf 8855446060660679245876) (lf 134702322573461) (lf 134702322573461)) (node (lf 16711885001) (lf 93467615510536) (lf 16711885001) (lf 16711885001)) (node (lf 139104664461493) (lf 107763548586026) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 8191075032088930599054) (lf 1008922877850550356) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 175926223028284) (lf 9150666047623862812768) (lf 175926223028284) (lf 175926223028284)) (node (lf 1876163) (lf 8560172032700990390284) (lf 1876163) (lf 1876163)) (node (lf 139105000063196) (lf 16375513148) (lf 139105000063196) (lf 139105000063196))) (node (node (lf 128105521160359) (lf 7822320294045380313118) (lf 128105521160359) (lf 128105521160359)) (node (lf 8560226109437932765320) (lf 14966587452) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 132506789388489) (lf 765702107344224292) (lf 132506789388489) (lf 132506789388489)) (lf 3391797))) (node (node (node (lf 11342520455) (lf 3506557) (lf 11342520455) (lf 11342520455)) (node (lf 11142328850567661928462) (lf 9150449846254446313516) (lf 11142328850567661928462) (lf 11142328850567661928462)) (node (lf 102762974726248130400632900) (lf 134154579509308) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 62129454063665) (lf 855774093315112996) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 7748434236364146507923) (lf 864790095440904244) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 136902151184565) (lf 9371846814931498893376) (lf 136902151184565) (lf 136902151184565)) (node (lf 2056413) (lf 6051171644292049518604) (lf 2056413) (lf 2056413)) (node (lf 16712130803) (lf 1062946276330930224) (lf 16712130803) (lf 16712130803))) (node (node (lf 1400995) (lf 1135030259721961507) (lf 1400995) (lf 1400995)) (node (lf 1614019) (lf 116009215295500) (lf 1614019) (lf 1614019)) (node (lf 7852630117) (lf 738668408241160206) (lf 7852630117) (lf 7852630117)) (lf 3285391)) (node (node (lf 8560118009301034107016) (lf 9371954882630858309662) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 15906513093) (lf 1004399484933111844) (lf 15906513093) (lf 15906513093)) (node (lf 7315742795) (lf 801734202898137130) (lf 7315742795) (lf 7315742795)) (lf 3227973)))) (node (node (node (node (lf 1597575) (lf 3359063) (lf 1597575) (lf 1597575)) (node (lf 59927477755949) (lf 8855247895680004816936) (lf 59927477755949) (lf 59927477755949)) (node (lf 100949364644899552838074382) (lf 14966636582) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16980484331) (lf 104464342564924) (lf 16980484331) (lf 16980484331))) (node (node (lf 1155211) (lf 927848736225869854) (lf 1155211) (lf 1155211)) (node (lf 132504104607913) (lf 9371954890327439704108) (lf 132504104607913) (lf 132504104607913)) (node (lf 1777863) (lf 16376389748) (lf 1777863) (lf 1777863)) (node (lf 16577896691) (lf 855785095410728998) (lf 16577896691) (lf 16577896691))) (node (node (lf 153937533632520) (lf 927848738507571264) (lf 153937533632520) (lf 153937533632520)) (node (lf 35738221977645) (lf 9372062987713613070400) (lf 35738221977645) (lf 35738221977645)) (node (lf 1843421) (lf 6567779557548658819084) (lf 1843421) (lf 1843421)) (node (lf 1121530463204868280) (lf 101167015624754) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 1368103) (lf 9297915704756752678942) (lf 1368103) (lf 1368103)) (node (lf 15503794375) (lf 9395920908) (lf 15503794375) (lf 15503794375)) (node (lf 7047274535) (lf 747685509006147604) (lf 7047274535) (lf 7047274535)) (lf 3375389))) (node (node (node (lf 9463472261) (lf 3342691) (lf 9463472261) (lf 9463472261)) (node (lf 130303739076749) (lf 8265096200508301541416) (lf 130303739076749) (lf 130303739076749)) (node (lf 14027448521) (lf 936845485086998576) (lf 14027448521) (lf 14027448521)) (node (lf 8523751535) (lf 15570567272) (lf 8523751535) (lf 8523751535))) (node (node (lf 11879440525) (lf 774711505823563816) (lf 11879440525) (lf 11879440525)) (node (lf 64324987412517) (lf 9298059832039456702516) (lf 64324987412517) (lf 64324987412517)) (node (lf 729173) (lf 738665109706276872) (lf 729173) (lf 729173)) (node (lf 136905641320661) (lf 801734196187250730) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 1279072875734843412) (lf 1144019869408149568) (lf 1279072875734843412) (lf 1279072875734843412)) (node (lf 516127) (lf 9298239990318203011150) (lf 516127) (lf 516127)) (node (lf 1585320401457348696) (lf 7010555458514021908492) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 68727732084845) (lf 1044942872669356092) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 26940786647049) (lf 8855247890182446678046) (lf 26940786647049) (lf 26940786647049)) (node (lf 99135164195684672269221896) (lf 14161182740) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 66528037642281) (lf 855785094202769428) (lf 66528037642281) (lf 66528037642281)) (lf 3457325))) (node (node (node (lf 9597689991) (lf 3375481) (lf 9597689991) (lf 9597689991)) (node (lf 4228210727) (lf 7600869300864496861228) (lf 4228210727) (lf 4228210727)) (node (lf 15101206729) (lf 129756533555308) (lf 15101206729) (lf 15101206729)) (node (lf 1144046262788341966) (lf 828759099465662500) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 792721504878035080) (lf 900814494413422636) (lf 792721504878035080) (lf 792721504878035080)) (node (lf 134702322458773) (lf 9150666023434607001652) (lf 134702322458773) (lf 134702322458773)) (node (lf 1007709) (lf 7674638242969750470664) (lf 1007709) (lf 1007709)) (node (lf 9298276040563618513076) (lf 8707908131370195288106) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 8191210140077751713934) (lf 1117009268907638868) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 106115691389105) (lf 9372063005305799114848) (lf 106115691389105) (lf 106115691389105)) (node (lf 1892547) (lf 114358605185036) (lf 1892547) (lf 1892547)) (node (lf 14093884496544902529118) (lf 8707908152260916215888) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 128104984289445) (lf 9298059819944828796958) (lf 128104984289445) (lf 128104984289445)) (node (lf 1663051) (lf 114359947386960) (lf 1663051) (lf 1663051)) (node (lf 128108474212521) (lf 936838893184614436) (lf 128108474212521) (lf 128108474212521)) (lf 3506487))) (node (node (node (lf 13490004101) (lf 3441023) (lf 13490004101) (lf 13490004101)) (node (lf 7583703085) (lf 8265042159511796252716) (lf 7583703085) (lf 7583703085)) (node (lf 134704738771093) (lf 1071979319612260414) (lf 134704738771093) (lf 134704738771093)) (node (lf 132507192107185) (lf 1062939679261163556) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 434197) (lf 954862087988478004) (lf 434197) (lf 434197)) (node (lf 136352328261812) (lf 9150512907644345892928) (lf 136352328261812) (lf 136352328261812)) (node (lf 1826971) (lf 8707502790911056789516) (lf 1826971) (lf 1826971)) (node (lf 17114783975) (lf 7674701315354766327856) (lf 17114783975) (lf 17114783975))) (node (node (lf 55528894341157) (lf 1144037461594194016) (lf 55528894341157) (lf 55528894341157)) (node (lf 11953940559313576148996) (lf 950350790235832332) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7852564517) (lf 7010528438015769264142) (lf 7852564517) (lf 7852564517)) (lf 3547567)) (node (node (lf 1053936882281627786) (lf 9298275992726942973982) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 15906611397) (lf 1004407181514620964) (lf 15906611397) (lf 15906611397)) (node (lf 16040960235) (lf 882798996190953514) (lf 16040960235) (lf 16040960235)) (lf 3162439)))) (node (node (node (node (lf 1335443) (lf 3440987) (lf 1335443) (lf 1335443)) (node (lf 59926403915789) (lf 7379562412976084877352) (lf 59926403915789) (lf 59926403915789)) (node (lf 8781650092566125297862) (lf 1071979318270083114) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16175177957) (lf 129753110380604) (lf 16175177957) (lf 16175177957))) (node (node (lf 1171471) (lf 1008893184392585246) (lf 1171471) (lf 1171471)) (node (lf 1466419) (lf 9372062976718496792620) (lf 1466419) (lf 1466419)) (node (lf 2023635) (lf 8559919828922833928200) (lf 2023635) (lf 2023635)) (node (lf 9224480056519836713138) (lf 882796790993616934) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1269787) (lf 954870336271843392) (lf 1269787) (lf 1269787)) (node (lf 8389140541) (lf 9298113886230101524552) (lf 8389140541) (lf 8389140541)) (node (lf 2072797) (lf 8707601870102859120652) (lf 2072797) (lf 2072797)) (node (lf 8523833459) (lf 127555697705020) (lf 8523833459) (lf 8523833459))) (node (node (lf 92370185240710) (lf 7379472335485979164702) (lf 92370185240710) (lf 92370185240710)) (node (lf 15503777927) (lf 1004392886386851854) (lf 15503777927) (lf 15503777927)) (node (lf 15638257863) (lf 936836693356052500) (lf 15638257863) (lf 15638257863)) (lf 3490077))) (node (node (node (lf 10000375941) (lf 3342697) (lf 10000375941) (lf 10000375941)) (node (lf 1062944631225090188) (lf 9371900844932887904296) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 132505178595529) (lf 1044957720908464176) (lf 132505178595529) (lf 132505178595529)) (node (lf 7449927759) (lf 6494001601647080685604) (lf 7449927759) (lf 7449927759))) (node (node (lf 14027071631) (lf 878307491728326696) (lf 14027071631) (lf 14027071631)) (node (lf 64325524299797) (lf 8855364995867386429492) (lf 64325524299797) (lf 64325524299797)) (node (lf 8120901705) (lf 6494001586253917896712) (lf 8120901705) (lf 8120901705)) (node (lf 134706483601589) (lf 936842186350624810) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 1302559) (lf 1117002671837872200) (lf 1302559) (lf 1302559)) (node (lf 12953575583) (lf 9298167936022699835476) (lf 12953575583) (lf 12953575583)) (node (lf 8302034753247350751392) (lf 12349177868) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 14020088513050675216444) (lf 1071971067906097212) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 97318121824421) (lf 7379562407478526738462) (lf 97318121824421) (lf 97318121824421)) (node (lf 114912455614661) (lf 122606956314666) (lf 114912455614661) (lf 114912455614661)) (node (lf 108807456308923179341512744) (lf 9932603412) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3244337))) (node (node (node (lf 11208351879) (lf 3506553) (lf 11208351879) (lf 11208351879)) (node (lf 7449436175) (lf 9150395803058917769260) (lf 7449436175) (lf 7449436175)) (node (lf 942163) (lf 1827000) (lf 942163) (lf 942163)) (node (lf 62129856946257) (lf 96768029491236) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 936845490254889096) (lf 1008900885470511148) (lf 936845490254889096) (lf 936845490254889096)) (node (lf 1098977826827436180) (lf 9372062981116543303732) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 679963) (lf 12349145096) (lf 679963) (lf 679963)) (node (lf 9298276040562678857908) (lf 130853293113386) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 15101075617) (lf 1144030866671910996) (lf 15101075617) (lf 15101075617)) (node (lf 869299194036617376) (lf 9372081028500401651824) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 1925283) (lf 134149814779916) (lf 1925283) (lf 1925283)) (node (lf 115457101795695841518534718) (lf 129756331606096) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 101716705222793) (lf 8265096195010743402526) (lf 101716705222793) (lf 101716705222793)) (node (lf 1925323) (lf 129757338665068) (lf 1925323) (lf 1925323)) (node (lf 136904835670185) (lf 11007164452) (lf 136904835670185) (lf 136904835670185)) (lf 3375425))) (node (node (node (lf 2885787659) (lf 756691601501478942) (lf 2885787659) (lf 2885787659)) (node (lf 35737416605737) (lf 9371846803936382615596) (lf 35737416605737) (lf 35737416605737)) (node (lf 8117540287063797563540) (lf 1062963868517163088) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 132507057856721) (lf 8707908128071660404772) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 117110136283283) (lf 1008905283517022260) (lf 117110136283283) (lf 117110136283283)) (node (lf 12819259563) (lf 8855392024062220468288) (lf 12819259563) (lf 12819259563)) (node (lf 2056395) (lf 738678309214519308) (lf 2056395) (lf 2056395)) (node (lf 1693419988264583256) (lf 107763951239216) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 88255274414891845003001860) (lf 1144046259834699888) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 15369576645) (lf 116010825908236) (lf 15369576645) (lf 15369576645)) (node (lf 16443580645) (lf 101164599705614) (lf 16443580645) (lf 16443580645)) (lf 3293449)) (node (node (lf 26941055131661) (lf 7084324435803647606824) (lf 26941055131661) (lf 26941055131661)) (node (lf 1062970472298791108) (lf 1044957720103157796) (lf 1062970472298791108) (lf 1062970472298791108)) (node (lf 16846282987) (lf 11409817642) (lf 16846282987) (lf 16846282987)) (lf 3457353))))) (node (node (node (node (node (lf 1138821) (lf 3211601) (lf 1138821) (lf 1138821)) (node (lf 33538124898317) (lf 8855211866882985787432) (lf 33538124898317) (lf 33538124898317)) (node (lf 1062970472298741900) (lf 14966620196) (lf 1062970472298741900) (lf 1062970472298741900)) (node (lf 1941613) (lf 1044931881311469616) (lf 1941613) (lf 1941613))) (node (node (lf 11476885643) (lf 878296495940796446) (lf 11476885643) (lf 11476885643)) (node (lf 106114751766697) (lf 8855392013067104190508) (lf 106114751766697) (lf 106114751766697)) (node (lf 974937) (lf 1071986468652433516) (lf 974937) (lf 974937)) (node (lf 1085498367919587504) (lf 93469628776486) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 954862087049461892) (lf 1135006070465789987) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 16845791403) (lf 9150593972437638709312) (lf 16845791403) (lf 16845791403)) (node (lf 6510321749) (lf 882793497290637324) (lf 6510321749) (lf 6510321749)) (node (lf 136905775456441) (lf 8707908134668730171440) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 125906229469349) (lf 6641584558137745408030) (lf 125906229469349) (lf 125906229469349)) (node (lf 14295801989) (lf 1004417075508805644) (lf 14295801989) (lf 14295801989)) (node (lf 15906676901) (lf 9529950222) (lf 15906676901) (lf 15906676901)) (lf 3293453))) (node (node (node (lf 1409359877) (lf 3473761) (lf 1409359877) (lf 1409359877)) (node (lf 97318390292621) (lf 9150449844055423057960) (lf 97318390292621) (lf 97318390292621)) (node (lf 1712209) (lf 116010288382000) (lf 1712209) (lf 1712209)) (node (lf 16980484325) (lf 1044939577892864062) (lf 16980484325) (lf 16980484325))) (node (node (lf 13892706443) (lf 1116982328389730334) (lf 13892706443) (lf 13892706443)) (node (lf 16308920467) (lf 8265006135112823734324) (lf 16308920467) (lf 16308920467)) (node (lf 1630359) (lf 765699906710355976) (lf 1630359) (lf 1630359)) (node (lf 68727597867061) (lf 104464745218086) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1302683) (lf 1080971125838446656) (lf 1302683) (lf 1302683)) (node (lf 1564735) (lf 8265096221399022469198) (lf 1564735) (lf 1564735)) (node (lf 1843423) (lf 6567806579146423091212) (lf 1843423) (lf 1843423)) (node (lf 2072827) (lf 13960151120) (lf 2072827) (lf 2072827))) (node (node (lf 1384489) (lf 9150359766565317345310) (lf 1384489) (lf 1384489)) (node (lf 44535120453641) (lf 1071979316391034894) (lf 44535120453641) (lf 44535120453641)) (node (lf 15503777959) (lf 91269397528596) (lf 15503777959) (lf 15503777959)) (lf 3490079))) (node (node (node (lf 13221798021) (lf 3457393) (lf 13221798021) (lf 13221798021)) (node (lf 7449485355) (lf 9150666016837537234984) (lf 7449485355) (lf 7449485355)) (node (lf 15101206729) (lf 11811840048) (lf 15101206729) (lf 15101206729)) (node (lf 132507192058063) (lf 6494019616045590200356) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 11879587981) (lf 1080971124227833896) (lf 11879587981) (lf 11879587981)) (node (lf 134702591025331) (lf 9150539922645040398388) (lf 134702591025331) (lf 134702591025331)) (node (lf 16711885013) (lf 7231889363602151653384) (lf 16711885013) (lf 16711885013)) (node (lf 136905641205941) (lf 104465013653546) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 88521357615255) (lf 1117005970372755534) (lf 88521357615255) (lf 88521357615255)) (node (lf 1581121) (lf 9298276022413756923988) (lf 1581121) (lf 1581121)) (node (lf 1892581) (lf 9395732492) (lf 1892581) (lf 1892581)) (node (lf 1139548161054703836) (lf 1071986461069115452) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 97318121824393) (lf 9150449838557864919070) (lf 97318121824393) (lf 97318121824393)) (node (lf 128107668906121) (lf 12349341779) (lf 128107668906121) (lf 128107668906121)) (node (lf 136904835915945) (lf 127553281785876) (lf 136904835915945) (lf 136904835915945)) (lf 3277107))) (node (node (node (lf 4899020807) (lf 3391869) (lf 4899020807) (lf 4899020807)) (node (lf 11142112670088564097038) (lf 7822284272944942678060) (lf 11142112670088564097038) (lf 11142112670088564097038)) (node (lf 1728659) (lf 129757338239036) (lf 1728659) (lf 1728659)) (node (lf 62129722695761) (lf 1044936279626416164) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 10403094675) (lf 1144008874291871788) (lf 10403094675) (lf 10403094675)) (node (lf 170432221560870) (lf 8855337980866691924032) (lf 170432221560870) (lf 170432221560870)) (node (lf 1827037) (lf 1071931485487333384) (lf 1827037) (lf 1827037)) (node (lf 8523800691) (lf 855780690384879664) (lf 8523800691) (lf 8523800691))) (node (node (lf 417827) (lf 1117015863829921888) (lf 417827) (lf 417827)) (node (lf 106115221553312) (lf 14966390792) (lf 106115221553312) (lf 106115221553312)) (node (lf 7852597349) (lf 1062937482520002574) (lf 7852597349) (lf 7852597349)) (node (lf 1148553160883421374) (lf 134156391448686) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 8560118009301034123428) (lf 8855446048566051340318) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 15906463941) (lf 1826976) (lf 15906463941) (lf 15906463941)) (node (lf 9150666052579047833768) (lf 1062940782262845478) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3547567)))) (node (node (node (node (lf 1138823) (lf 3424597) (lf 1138823) (lf 1138823)) (node (lf 26941055082509) (lf 7084360464600666636328) (lf 26941055082509) (lf 26941055082509)) (node (lf 100948774286038799349235726) (lf 1004407181648838694) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 139104396091627) (lf 104465953980478) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 3020005387) (lf 878307491057238046) (lf 3020005387) (lf 3020005387)) (node (lf 132504104607917) (lf 8855446056262632734764) (lf 132504104607917) (lf 132504104607917)) (node (lf 12618104422856315781190) (lf 15839518828) (lf 12618104422856315781190) (lf 12618104422856315781190)) (node (lf 1085497268139327664) (lf 8560081975002093977638) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 10671546503) (lf 1144021519816441908) (lf 10671546503) (lf 10671546503)) (node (lf 137451705548954) (lf 9298239982621621616704) (lf 137451705548954) (lf 137451705548954)) (node (lf 761941) (lf 10738565132) (lf 761941) (lf 761941)) (node (lf 1121531563521802424) (lf 129754184122416) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 8412490009117514285188) (lf 8264898036627138740254) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 5302198343) (lf 1071972719187050508) (lf 5302198343) (lf 5302198343)) (node (lf 9003074085041038983332) (lf 8781695092272004923406) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3473689))) (node (node (node (lf 4630618117) (lf 3162467) (lf 4630618117) (lf 4630618117)) (node (lf 130303739125901) (lf 9150485872852442087464) (lf 130303739125901) (lf 130303739125901)) (node (lf 62128917192777) (lf 1004407182319927344) (lf 62128917192777) (lf 62128917192777)) (node (lf 9298240007368016167084) (lf 1062963872007028816) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 927828394254614662) (lf 1134993975838007326) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 33538661834773) (lf 9371810779537410097204) (lf 33538661834773) (lf 33538661834773)) (node (lf 6510288981) (lf 6125057697579801018376) (lf 6510288981) (lf 6510288981)) (node (lf 112434528969722038816768052) (lf 792726996932493354) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 4093812749) (lf 1135012670153392192) (lf 4093812749) (lf 4093812749)) (node (lf 4362592287) (lf 9150593980134220103758) (lf 4362592287) (lf 4362592287)) (node (lf 1843297) (lf 8707628891700623392780) (lf 1843297) (lf 1843297)) (node (lf 2056435) (lf 1044939574134423612) (lf 2056435) (lf 2056435))) (node (node (lf 26940786663433) (lf 7379508364282998194206) (lf 26940786663433) (lf 26940786663433)) (node (lf 57729259970569) (lf 950356288330924052) (lf 57729259970569) (lf 57729259970569)) (node (lf 66528037642341) (lf 828760197903564820) (lf 66528037642341) (lf 66528037642341)) (lf 3260709))) (node (node (node (lf 2617319431) (lf 3277173) (lf 2617319431) (lf 2617319431)) (node (lf 4228259855) (lf 9372080988917983051816) (lf 4228259855) (lf 4228259855)) (node (lf 1843409) (lf 14161477692) (lf 1843409) (lf 1843409)) (node (lf 1144046262788374758) (lf 8560054952304818077732) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 14027071625) (lf 864785697394393132) (lf 14027071625) (lf 14027071625)) (node (lf 101716973625493) (lf 9150593965840568942644) (lf 101716973625493) (lf 101716973625493)) (node (lf 1117015867454554312) (lf 828759097586614280) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 139104664330421) (lf 8560226092389193351210) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 8191210140627843104918) (lf 1117009263874179107) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1441187619047702576) (lf 9298240000213807661152) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1876131) (lf 107761535320076) (lf 1876131) (lf 1876131)) (node (lf 1139548161054703836) (lf 114361960628286) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 128104447402121) (lf 8265042151815214858270) (lf 128104447402121) (lf 128104447402121)) (node (lf 8560262138234951729288) (lf 104464342736958) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 132506789388457) (lf 792723705108496420) (lf 132506789388457) (lf 132506789388457)) (lf 3359031))) (node (node (node (lf 13490004103) (lf 3359103) (lf 13490004103) (lf 13490004103)) (node (lf 1450033) (lf 9298023798844391161900) (lf 1450033) (lf 1450033)) (node (lf 102762089264516544363790356) (lf 679996) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 13577312604388730732592) (lf 882795691481989156) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 1220629) (lf 864790088998453300) (lf 1220629) (lf 1220629)) (node (lf 136901614280873) (lf 7822347334334842257472) (lf 136901614280873) (lf 136901614280873)) (node (lf 1810587) (lf 6272532573176966791180) (lf 1810587) (lf 1810587)) (node (lf 17114800375) (lf 1071953475719888944) (lf 17114800375) (lf 17114800375))) (node (node (lf 1466531) (lf 1135030262339436640) (lf 1466531) (lf 1466531)) (node (lf 1630403) (lf 122606285062156) (lf 1630403) (lf 1630403)) (node (lf 7315693637) (lf 8707601871202370748430) (lf 7315693637) (lf 7315693637)) (lf 3293443)) (node (node (lf 1400875) (lf 9150666011339979096094) (lf 1400875) (lf 1400875)) (node (lf 14027366541) (lf 122607895871524) (lf 14027366541) (lf 14027366541)) (node (lf 7315742763) (lf 101166479573034) (lf 7315742763) (lf 7315742763)) (lf 3260741)))) (node (node (node (node (lf 1204363) (lf 3424599) (lf 1204363) (lf 1204363)) (node (lf 59926672416781) (lf 9150395800859894513704) (lf 59926672416781) (lf 59926672416781)) (node (lf 131405666967755) (lf 122607895920682) (lf 131405666967755) (lf 131405666967755)) (node (lf 139104127639725) (lf 107762877497404) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 11610988677) (lf 954870333990141982) (lf 11610988677) (lf 11610988677)) (node (lf 16174686377) (lf 9150666019036560490540) (lf 16174686377) (lf 16174686377)) (node (lf 2023641) (lf 630578718649188360) (lf 2023641) (lf 2023641)) (node (lf 16846332147) (lf 1044936279760633894) (lf 16846332147) (lf 16846332147))) (node (node (lf 18791202836) (lf 954868679756480547) (lf 18791202836) (lf 18791202836)) (node (lf 4362575925) (lf 9372081002112122585152) (lf 4362575925) (lf 4362575925)) (node (lf 16980386013) (lf 738667308729532428) (lf 16980386013) (lf 16980386013)) (node (lf 2056315) (lf 1098979476094484530) (lf 2056315) (lf 2056315))) (node (node (lf 335911) (lf 9371702681051725103134) (lf 335911) (lf 335911)) (node (lf 13490512007) (lf 14161117196) (lf 13490512007) (lf 13490512007)) (node (lf 6912794663) (lf 765699907515662356) (lf 6912794663) (lf 6912794663)) (lf 3391773))) (node (node (node (lf 10000343173) (lf 3506533) (lf 10000343173) (lf 10000343173)) (node (lf 792728653582860428) (lf 8855392010868080934952) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 15101206735) (lf 950373882396278832) (lf 15101206735) (lf 15101206735)) (node (lf 7584211023) (lf 15839002732) (lf 7584211023) (lf 7584211023))) (node (node (lf 10805698697) (lf 878296496611885096) (lf 10805698697) (lf 10805698697)) (node (lf 64324987412501) (lf 9371846808334429126708) (lf 64324987412501) (lf 64324987412501)) (node (lf 6510288969) (lf 7231862342004387381256) (lf 6510288969) (lf 6510288969)) (node (lf 136905641320629) (lf 12349423658) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 1279072875734843404) (lf 1144021520621748288) (lf 1279072875734843404) (lf 1279072875734843404)) (node (lf 1040447) (lf 9372081009808703979598) (lf 1040447) (lf 1040447)) (node (lf 1585320401457315920) (lf 8707655913298387664908) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 68727732084797) (lf 13153894460) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 57727649128485) (lf 9150395795362336374814) (lf 57727649128485) (lf 57727649128485)) (node (lf 99135754527523827993837576) (lf 14966489108) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 62129453998121) (lf 1098979474081218580) (lf 62129453998121) (lf 62129453998121)) (lf 3440943))) (node (node (node (lf 10134560903) (lf 3408249) (lf 10134560903) (lf 10134560903)) (node (lf 2886000655) (lf 7822230229749414133804) (lf 2886000655) (lf 2886000655)) (node (lf 16174948553) (lf 134154580066420) (lf 16174948553) (lf 16174948553)) (node (lf 1144045712696983758) (lf 792723698397610020) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 936836692953890952) (lf 900827139401121836) (lf 936836692953890952) (lf 936836692953890952)) (node (lf 828761849185206420) (lf 9298239976024551850036) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 761883) (lf 8560081958509419560968) (lf 761883) (lf 761883)) (node (lf 9298276040563618382004) (lf 127554758180906) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 12953329823) (lf 1135023662652096547) (lf 12953329823) (lf 12953329823)) (node (lf 106115691389089) (lf 9372081019704308629600) (lf 106115691389089) (lf 106115691389089)) (node (lf 1892515) (lf 127552744914956) (lf 1892515) (lf 1892515)) (node (lf 14093884496544902398014) (lf 8781695128555888640080) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 101716168319113) (lf 9371846796239801221150) (lf 101716168319113) (lf 101716168319113)) (node (lf 7181295691) (lf 116012436684880) (lf 7181295691) (lf 7181295691)) (node (lf 136905372803273) (lf 1044925284241702948) (lf 136905372803273) (lf 136905372803273)) (lf 3522871))) (node (node (node (lf 13490266249) (lf 3473791) (lf 13490266249) (lf 13490266249)) (node (lf 4362477609) (lf 8855337969871575646252) (lf 4362477609) (lf 4362477609)) (node (lf 134705007206549) (lf 14966833214) (lf 134705007206549) (lf 134705007206549)) (node (lf 132507192074449) (lf 11006345252) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 696341) (lf 954862082686738484) (lf 696341) (lf 696341)) (node (lf 136351858458792) (lf 9298086860234290741312) (lf 136351858458792) (lf 136351858458792)) (node (lf 1728715) (lf 78074720927756) (lf 1728715) (lf 1728715)) (node (lf 1144050661371822310) (lf 104465416306736) (lf 1144050661371822310) (lf 1144050661371822310))) (node (node (lf 88253503491431971867082756) (lf 1144037463741677664) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 97926681115941660810297348) (lf 1004393985764278284) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 6778560549) (lf 792711603769704462) (lf 6778560549) (lf 6778560549)) (lf 3178761)) (node (node (lf 1417261) (lf 9372062969021915398174) (lf 1417261) (lf 1417261)) (node (lf 14832672909) (lf 1004410480049553444) (lf 14832672909) (lf 14832672909)) (node (lf 16846266603) (lf 1044928582776586282) (lf 16846266603) (lf 16846266603)) (lf 3293511)))) (node (node (node (node (lf 1597587) (lf 3318163) (lf 1597587) (lf 1597587)) (node (lf 59927477723149) (lf 7600923341861002149928) (lf 59927477723149) (lf 59927477723149)) (node (lf 8191291231262545068174) (lf 14161362986) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 132507057823917) (lf 130852622024764) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 2080497675) (lf 1008913529518686238) (lf 2080497675) (lf 2080497675)) (node (lf 11289920812058490978322) (lf 9372080991117006307372) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 1728663) (lf 76974940848136) (lf 1728663) (lf 1728663)) (node (lf 2007157) (lf 1044926379994873894) (lf 2007157) (lf 2007157))) (node (node (lf 253979) (lf 1008911880586788928) (lf 253979) (lf 253979)) (node (lf 4094074925) (lf 9371900862525073948744) (lf 4094074925) (lf 4094074925)) (node (lf 794719) (lf 90169349013516) (lf 794719) (lf 794719)) (node (lf 8523833451) (lf 134152767569980) (lf 8523833451) (lf 8523833451))) (node (node (lf 126455112851618) (lf 7600833264370896437278) (lf 126455112851618) (lf 126455112851618)) (node (lf 8486430125394151096454) (lf 1004393985898496014) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15638257831) (lf 10738630676) (lf 15638257831) (lf 15638257831)) (lf 3359007))) (node (node (node (lf 11074117765) (lf 3178861) (lf 11074117765) (lf 11074117765)) (node (lf 1062946280693858444) (lf 8855446054063609479208) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 14027448521) (lf 1062965522348212272) (lf 14027448521) (lf 14027448521)) (node (lf 8523735119) (lf 828753601907441700) (lf 8523735119) (lf 8523735119))) (node (node (lf 14027202703) (lf 927848736896958504) (lf 14027202703) (lf 14027202703)) (node (lf 64324987297813) (lf 9150512901047276126260) (lf 64324987297813) (lf 64324987297813)) (node (lf 729161) (lf 828753600028393480) (lf 729161) (lf 729161)) (node (lf 139104933028069) (lf 1044928579018129450) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1288081172555055118) (lf 1135017070347386952) (lf 1288081172555055118) (lf 1288081172555055118)) (node (lf 17114341567) (lf 9371954912317672259668) (lf 17114341567) (lf 17114341567)) (node (lf 1013431976714764448) (lf 882782497342455820) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 14020088513050138345532) (lf 13959299132) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 101716168335525) (lf 7600923336363444011038) (lf 101716168335525) (lf 101716168335525)) (node (lf 128107132035269) (lf 96767761342512) (lf 128107132035269) (lf 128107132035269)) (node (lf 136905372803303) (lf 104463537258516) (lf 136905372803303) (lf 136905372803303)) (lf 3260721))) (node (node (node (lf 11208417415) (lf 3539321) (lf 11208417415) (lf 11208417415)) (node (lf 4228177935) (lf 9297969755648862617644) (lf 4228177935) (lf 4228177935)) (node (lf 679955) (lf 122608297689148) (lf 679955) (lf 679955)) (node (lf 62129856946225) (lf 828760198977306660) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 936845490254872712) (lf 1008913530458210348) (lf 936845490254872712) (lf 936845490254872712)) (node (lf 4228276263) (lf 9372080995515052818484) (lf 4228276263) (lf 4228276263)) (node (lf 1007691) (lf 855758700152324104) (lf 1007691) (lf 1007691)) (node (lf 2023543) (lf 134151828045866) (lf 2023543) (lf 2023543))) (node (node (lf 123158188531870) (lf 1080987063388209187) (lf 123158188531870) (lf 123158188531870)) (node (lf 106115624272048) (lf 9372081032898448162936) (lf 106115624272048) (lf 106115624272048)) (node (lf 1990851) (lf 81373390077966) (lf 1990851) (lf 1990851)) (node (lf 140204310388927) (lf 130855843250256) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 128105521225897) (lf 8855392005370522796062) (lf 128105521225897) (lf 128105521225897)) (node (lf 1663115) (lf 130852622024787) (lf 1663115) (lf 1663115)) (node (lf 9150666052579048063176) (lf 792724804620124198) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3408193))) (node (node (node (lf 80396297311661228071944203) (lf 756691603313459230) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 62125695672361) (lf 8265069181109560524844) (lf 62125695672361) (lf 62125695672361)) (node (lf 9003002018649834406036) (lf 1062965524495695952) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 132507057856689) (lf 127554355527716) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 117110136283269) (lf 1008905279020490804) (lf 117110136283269) (lf 117110136283269)) (node (lf 12819259547) (lf 9150539929242110165056) (lf 12819259547) (lf 12819259547)) (node (lf 1663131) (lf 765699906978791436) (lf 1663131) (lf 1663131)) (node (lf 13872496543863466164312) (lf 8560226095687728234544) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 99517413531813) (lf 1135043458626453624) (lf 99517413531813) (lf 99517413531813)) (node (lf 13490495621) (lf 116007872462860) (lf 13490495621) (lf 13490495621)) (node (lf 15638241477) (lf 855761998687207438) (lf 15638241477) (lf 15638241477)) (lf 3326217)) (node (node (lf 59926672416811) (lf 7379472340983537303592) (lf 59926672416811) (lf 59926672416811)) (node (lf 990906280788394124) (lf 1062965521542905892) (lf 990906280788394124) (lf 990906280788394124)) (node (lf 16040943819) (lf 101166882226224) (lf 16040943819) (lf 16040943819)) (lf 3359055))))) (node (node (node (node (node (lf 1204357) (lf 3244369) (lf 1204357) (lf 1204357)) (node (lf 59927477723179) (lf 9150359772062875484200) (lf 59927477723179) (lf 59927477723179)) (node (lf 61028331806735) (lf 1004399485067329574) (lf 61028331806735) (lf 61028331806735)) (node (lf 68727060930667) (lf 1062946279820984368) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 13624500363) (lf 810737553727979550) (lf 13624500363) (lf 13624500363)) (node (lf 11879686313) (lf 9150539918246993887276) (lf 11879686313) (lf 11879686313)) (node (lf 680007) (lf 1099008065611399276) (lf 680007) (lf 680007)) (node (lf 8892402629997261095088) (lf 828759099599880230) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 954862087049461892) (lf 1135006070465912884) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 104465551409306) (lf 9298167925027583557696) (lf 104465551409306) (lf 104465551409306)) (node (lf 8389402717) (lf 936836692819181580) (lf 8389402717) (lf 8389402717)) (node (lf 136904835801273) (lf 8781695110963702595632) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 125906229502117) (lf 7084306415907579953182) (lf 125906229502117) (lf 125906229502117)) (node (lf 125908377182341) (lf 1044951121422778380) (lf 125908377182341) (lf 125908377182341)) (node (lf 16443547845) (lf 8781505941087655018510) (lf 16443547845) (lf 16443547845)) (lf 3375385))) (node (node (node (lf 2483101701) (lf 3490145) (lf 2483101701) (lf 2483101701)) (node (lf 130304007577771) (lf 9298023796645367906344) (lf 130304007577771) (lf 130304007577771)) (node (lf 53331750412361) (lf 122607358148656) (lf 53331750412361) (lf 53331750412361)) (node (lf 139104127590573) (lf 1071961175657136190) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 10671480967) (lf 1116999920575774750) (lf 10671480967) (lf 10671480967)) (node (lf 1089970077883973778) (lf 8855301945472603127860) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 2023575) (lf 87970057519112) (lf 2023575) (lf 2023575)) (node (lf 66528305913909) (lf 114360350015526) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 1269907) (lf 1116998271643877440) (lf 1269907) (lf 1269907)) (node (lf 532543) (lf 8855392031758801862734) (lf 532543) (lf 532543)) (node (lf 1827023) (lf 765688906493804556) (lf 1827023) (lf 1827023)) (node (lf 17114816755) (lf 15570763880) (lf 17114816755) (lf 17114816755))) (node (node (lf 26940786663461) (lf 9297933719155262193694) (lf 26940786663461) (lf 26940786663461)) (node (lf 57729259986953) (lf 14966439950) (lf 57729259986953) (lf 57729259986953)) (node (lf 9076870068535266164902) (lf 93468420816916) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3522847))) (node (node (node (lf 7231862348606289805445) (lf 3482023) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 4228259879) (lf 9298239969427482083368) (lf 4228259879) (lf 4228259879)) (node (lf 16174948553) (lf 14161412144) (lf 16174948553) (lf 16174948553)) (node (lf 140203907735759) (lf 6567806592340562624548) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 14027071629) (lf 1116999921246863400) (lf 14027071629) (lf 14027071629)) (node (lf 99517816152213) (lf 9298113875234985246772) (lf 99517816152213) (lf 99517816152213)) (node (lf 15101272265) (lf 7674611221371986198536) (lf 15101272265) (lf 15101272265)) (node (lf 136905641074869) (lf 7674728333653995716650) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 105014166282391) (lf 1135020368882270286) (lf 105014166282391) (lf 105014166282391)) (node (lf 1441187619047702576) (lf 9372062998708729348180) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1925349) (lf 104463000387596) (lf 1925349) (lf 1925349)) (node (lf 139105000128748) (lf 15838576700) (lf 139105000128748) (lf 139105000128748))) (node (node (lf 128104984289447) (lf 9298023791147809767454) (lf 128104984289447) (lf 128104984289447)) (node (lf 8560262142083443769540) (lf 14966784160) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 128108608430249) (lf 130851816718356) (lf 128108608430249) (lf 128108608430249)) (lf 3309875))) (node (node (node (lf 4899282953) (lf 3416479) (lf 4899282953) (lf 4899282953)) (node (lf 11142328850567661961254) (lf 8265006130714777223212) (lf 11142328850567661961254) (lf 11142328850567661961254)) (node (lf 1744981) (lf 130856044576828) (lf 1744981) (lf 1744981)) (node (lf 62129722695729) (lf 1098979475154960420) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 12013707411) (lf 1144021519279570988) (lf 12013707411) (lf 12013707411)) (node (lf 170432221659174) (lf 9150485886046581620800) (lf 170432221659174) (lf 170432221659174)) (node (lf 1810643) (lf 9127297032) (lf 1810643) (lf 1810643)) (node (lf 8523800679) (lf 936845484885508144) (lf 8523800679) (lf 8523800679))) (node (node (lf 1351843) (lf 1117015860944044099) (lf 1351843) (lf 1351843)) (node (lf 565315) (lf 1004380791624548364) (lf 565315) (lf 565315)) (node (lf 7047258181) (lf 1071944681774759950) (lf 7047258181) (lf 7047258181)) (lf 9408965512754617893054)) (node (node (lf 8560081976655523119240) (lf 9150593953745941037086) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 13624713357) (lf 1004393987374891044) (lf 13624713357) (lf 13624713357)) (node (lf 9150666052578913616040) (lf 11141382182) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3178821)))) (node (node (node (node (lf 1204359) (lf 3473749) (lf 1204359) (lf 1204359)) (node (lf 59926672416805) (lf 7822230227550390878248) (lf 59926672416805) (lf 59926672416805)) (node (lf 100949364644900102929465358) (lf 1044957720237375526) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16175177963) (lf 129754721419372) (lf 16175177963) (lf 16175177963))) (node (node (lf 1206988890263601156) (lf 900809546275553310) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 16174686381) (lf 9150593961442522431532) (lf 16174686381) (lf 16174686381)) (node (lf 1777875) (lf 15972810835) (lf 1777875) (lf 1777875)) (node (lf 1990771) (lf 96768163708966) (lf 1990771) (lf 1990771))) (node (node (lf 86871553228934) (lf 900825489529700416) (lf 86871553228934) (lf 86871553228934)) (node (lf 137450900242586) (lf 9372026958916594040896) (lf 137450900242586) (lf 137450900242586)) (node (lf 1024093) (lf 6272631652368769122316) (lf 1024093) (lf 1024093)) (node (lf 9187586568371679461560) (lf 130853695766576) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 8412526037914533249156) (lf 8855193846986918133790) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 98531217785703672605851654) (lf 1071979316256817164) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7449944167) (lf 130851414065166) (lf 7449944167) (lf 7449944167)) (lf 3490073))) (node (node (node (lf 4630683653) (lf 3260771) (lf 4630683653) (lf 4630683653)) (node (lf 97318390243469) (lf 9150512894450206359592) (lf 97318390243469) (lf 97318390243469)) (node (lf 1513271052884099144) (lf 950367285326413872) (lf 1513271052884099144) (lf 1513271052884099144)) (node (lf 1957999) (lf 1071971071261786192) (lf 1957999) (lf 1957999))) (node (node (lf 9597722761) (lf 1135014319085289502) (lf 9597722761) (lf 9597722761)) (node (lf 64325524299827) (lf 7822320306140008218676) (lf 64325524299827) (lf 64325524299827)) (node (lf 5973385289) (lf 6493992579054663139336) (lf 5973385289) (lf 5973385289)) (node (lf 112434676543674628493180980) (lf 8707655929791062081578) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 1279055281267048460) (lf 1135012667535679552) (lf 1279055281267048460) (lf 1279055281267048460)) (node (lf 8523358271) (lf 9298167932724164952142) (lf 8523358271) (lf 8523358271)) (node (lf 12986944728738600517712) (lf 93467883945996) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 2056427) (lf 12751192124) (lf 2056427) (lf 2056427))) (node (node (lf 57727649128487) (lf 7822230222052832739358) (lf 57727649128487) (lf 57727649128487)) (node (lf 57729796874249) (lf 1004399483859370004) (lf 57729796874249) (lf 57729796874249)) (node (lf 66527500738633) (lf 97866467393556) (lf 66527500738633) (lf 66527500738633)) (lf 3309861))) (node (node (node (lf 4764803079) (lf 3342709) (lf 4764803079) (lf 4764803079)) (node (lf 7449600049) (lf 7084360466799689891884) (lf 7449600049) (lf 7449600049)) (node (lf 1974481) (lf 114361557999696) (lf 1974481) (lf 1974481)) (node (lf 1080995317913796814) (lf 8707628904894762926116) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 14027202697) (lf 864785690951942188) (lf 14027202697) (lf 14027202697)) (node (lf 134702591025317) (lf 9298167918430513791028) (lf 134702591025317) (lf 134702591025317)) (node (lf 761939) (lf 7010555456314998652936) (lf 761939) (lf 761939)) (node (lf 134705544077493) (lf 8707800044979138199594) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 8191210140627843104910) (lf 1117009266760155220) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 175926223028272) (lf 9372026976508780085344) (lf 175926223028272) (lf 175926223028272)) (node (lf 1925351) (lf 8560226075896518934540) (lf 1925351) (lf 1925351)) (node (lf 139104597410012) (lf 127556100358206) (lf 139104597410012) (lf 139104597410012))) (node (node (lf 101716705222821) (lf 8855337962174994251806) (lf 101716705222821) (lf 101716705222821)) (node (lf 8560262142083443769480) (lf 104464342835262) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 136904835899593) (lf 90170691387428) (lf 136904835899593) (lf 136904835899593)) (lf 3408183))) (node (node (node (lf 110512261111943) (lf 3383707) (lf 110512261111943) (lf 110512261111943)) (node (lf 3288703017) (lf 9371810775139363586092) (lf 3288703017) (lf 3288703017)) (node (lf 102762974726248130400632852) (lf 1728572) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 132507192107241) (lf 936838887815741476) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 172051) (lf 927848737702264884) (lf 172051) (lf 172051)) (node (lf 136902151184553) (lf 8265069192104676802624) (lf 136902151184553) (lf 136902151184553)) (node (lf 1827019) (lf 639588116927201292) (lf 1827019) (lf 1827019)) (node (lf 16712130791) (lf 11811651632) (lf 16712130791) (lf 16712130791))) (node (node (lf 1351717) (lf 1135030259721961539) (lf 1351717) (lf 1351717)) (node (lf 1663171) (lf 950349690724188172) (lf 1663171) (lf 1663171)) (node (lf 7315693605) (lf 747675607495917582) (lf 7315693605) (lf 7315693605)) (lf 3326211)) (node (node (lf 11611234443) (lf 9298239963929923944478) (lf 11611234443) (lf 11611234443)) (node (lf 15906611409) (lf 116009483075620) (lf 15906611409) (lf 15906611409)) (node (lf 8255299691) (lf 93469226270762) (lf 8255299691) (lf 8255299691)) (lf 3293509)))) (node (node (node (node (lf 1335435) (lf 3490135) (lf 1335435) (lf 1335435)) (node (lf 33538124849165) (lf 9297969753449839362088) (lf 33538124849165) (lf 33538124849165)) (node (lf 131405666967695) (lf 122606955495466) (lf 131405666967695) (lf 131405666967695)) (node (lf 15906726061) (lf 114359947362364) (lf 15906726061) (lf 15906726061))) (node (node (lf 1155205) (lf 1008893184392323102) (lf 1155205) (lf 1155205)) (node (lf 16174817457) (lf 9298239971626505338924) (lf 16174817457) (lf 16174817457)) (node (lf 1777815) (lf 7231754255613330292744) (lf 1777815) (lf 1777815)) (node (lf 16443662515) (lf 12349390886) (lf 16443662515) (lf 16443662515))) (node (node (lf 153937533632520) (lf 954868685058244672) (lf 153937533632520) (lf 153937533632520)) (node (lf 68723839311925) (lf 8265096218100487585864) (lf 68723839311925) (lf 68723839311925)) (node (lf 1810645) (lf 7231862344203410636812) (lf 1810645) (lf 1810645)) (node (lf 8523849851) (lf 11945869362) (lf 8523849851) (lf 8523849851))) (node (node (lf 319495) (lf 6641602572536254922782) (lf 319495) (lf 319495)) (node (lf 15503843527) (lf 14966423564) (lf 15503843527) (lf 15503843527)) (node (lf 16040927463) (lf 101165808386068) (lf 16040927463) (lf 16040927463)) (lf 3440925))) (node (node (node (lf 11074084997) (lf 3211625) (lf 11074084997) (lf 11074084997)) (node (lf 1062946280693907620) (lf 9150539916047970631720) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 16174948559) (lf 1004417077924724784) (lf 16174948559) (lf 16174948559)) (node (lf 7449960527) (lf 15973220462) (lf 7449960527) (lf 7449960527))) (node (node (lf 11879440521) (lf 810740302842593320) (lf 11879440521) (lf 11879440521)) (node (lf 33538661720085) (lf 7822347327737772490804) (lf 33538661720085) (lf 33538661720085)) (node (lf 8120967257) (lf 8560027915313891016712) (lf 8120967257) (lf 8120967257)) (node (lf 139104664576213) (lf 855777391849996330) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 10478164998019837231116) (lf 927851487487967304) (lf 10478164998019837231116) (lf 10478164998019837231116)) (node (lf 8523341855) (lf 8855446078252865290324) (lf 8523341855) (lf 8523341855)) (node (lf 123709622460577) (lf 96766418878476) (lf 123709622460577) (lf 123709622460577)) (node (lf 68727329366077) (lf 1044949469739221052) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 57727112224777) (lf 9297969747952281223198) (lf 57727112224777) (lf 57727112224777)) (node (lf 99135754527527676485877768) (lf 116009483894820) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 66527500509225) (lf 12349243412) (lf 66527500509225) (lf 66527500509225)) (lf 3457327))) (node (node (node (lf 11208302727) (lf 3424633) (lf 11208302727) (lf 11208302727)) (node (lf 7449436199) (lf 8264952087519248678956) (lf 7449436199) (lf 7449436199)) (node (lf 16175079633) (lf 1507411) (lf 16175079633) (lf 16175079633)) (node (lf 1974385) (lf 8560081973902582349860) (lf 1974385) (lf 1974385))) (node (node (lf 936845489046913160) (lf 954857689941966892) (lf 936845489046913160) (lf 936845489046913160)) (node (lf 1098979476296319140) (lf 9372026952319524274228) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 680011) (lf 96766150443016) (lf 680011) (lf 680011)) (node (lf 9150688575524852891828) (lf 8781713122063677227050) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 15100813471) (lf 1135023662652096579) (lf 15100813471) (lf 15100813471)) (node (lf 106115691323553) (lf 9298276037806919712880) (lf 106115691323553) (lf 106115691323553)) (node (lf 1990891) (lf 129751768203276) (lf 1990891) (lf 1990891)) (node (lf 14093884496544365527102) (lf 127557308317776) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 128105521160357) (lf 7822347315643144585246) (lf 128105521160357) (lf 128105521160357)) (node (lf 5302214667) (lf 127557510103144) (lf 5302214667) (lf 5302214667)) (node (lf 136905372803241) (lf 1062939682751217700) (lf 136905372803241) (lf 136905372803241)) (lf 3277117))) (node (node (node (lf 900812293645844612) (lf 3506559) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 7583703081) (lf 9150485875051465343020) (lf 7583703081) (lf 7583703081)) (node (lf 134704470204565) (lf 936856480203276356) (lf 134704470204565) (lf 134704470204565)) (node (lf 132507192074417) (lf 8707800041680603316260) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 5704687637) (lf 954870335466537012) (lf 5704687637) (lf 5704687637)) (node (lf 136352328261800) (lf 9371873836529263165504) (lf 136352328261800) (lf 136352328261800)) (node (lf 2056403) (lf 720657313635139596) (lf 2056403) (lf 2056403)) (node (lf 2039929) (lf 7674728336952530599984) (lf 2039929) (lf 2039929))) (node (node (lf 88255274414894044227608610) (lf 1117024662070427760) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 11953940565910645915652) (lf 950356287794053132) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 107598678076773038304034852) (lf 7010555459613533536270) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (lf 3211529)) (node (node (lf 26941055131685) (lf 9372080983420424912926) (lf 26941055131685) (lf 26941055131685)) (node (lf 15906414733) (lf 950373881590972452) (lf 15906414733) (lf 15906414733)) (node (lf 15906726091) (lf 1062942981286101034) (lf 15906726091) (lf 15906726091)) (lf 3342663)))) (node (node (node (node (lf 7158066364012550996100) (lf 3375457) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 90673421238059478307651620) (lf 7822284270745919422504) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 8781650092566125297806) (lf 14966669354) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16980517101) (lf 134151156957244) (lf 16980517101) (lf 16980517101))) (node (node (lf 2080497671) (lf 1080950779503992862) (lf 2080497671) (lf 2080497671)) (node (lf 12148170899) (lf 7379562419573154644020) (lf 12148170899) (lf 12148170899)) (node (lf 1827015) (lf 639585917903945736) (lf 1827015) (lf 1827015)) (node (lf 68727597867123) (lf 1071947978161750054) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 221195) (lf 1008913531800387648) (lf 221195) (lf 221195)) (node (lf 8389107765) (lf 9298167929425630068808) (lf 8389107765) (lf 8389107765)) (node (lf 778319) (lf 747674507984289804) (lf 778319) (lf 778319)) (node (lf 17114833147) (lf 1507388) (lf 17114833147) (lf 17114833147))) (node (node (lf 1035920284480454790) (lf 7822194193255813709854) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 1646665) (lf 1004399483456716814) (lf 1646665) (lf 1646665)) (node (lf 16040911047) (lf 828752501322055700) (lf 16040911047) (lf 16040911047)) (lf 3408159))) (node (node (node (lf 13221601413) (lf 3244397) (lf 13221601413) (lf 13221601413)) (node (lf 3288686631) (lf 9150593959243499175976) (lf 3288686631) (lf 3288686631)) (node (lf 132506252353743) (lf 1062972119417978928) (lf 132506252353743) (lf 132506252353743)) (node (lf 140203907735787) (lf 747687702123823140) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 10805682313) (lf 954870334661230632) (lf 10805682313) (lf 10805682313)) (node (lf 11363716799950764785684) (lf 9371873829932193398836) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 991321) (lf 747672308961034248) (lf 991321) (lf 991321)) (node (lf 139104933028053) (lf 1062942977796046890) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 1288081174635470874) (lf 1144024269602144328) (lf 1288081174635470874) (lf 1288081174635470874)) (node (lf 140200686117023) (lf 9150666041026793046100) (lf 140200686117023) (lf 140200686117023)) (node (lf 1013431976714698912) (lf 936825693676208140) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 114852565098911132447113276) (lf 1062977062656868412) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 92919941079177) (lf 7822284265248361283614) (lf 92919941079177) (lf 92919941079177)) (node (lf 114912455598217) (lf 116010289201200) (lf 114912455598217) (lf 114912455598217)) (node (lf 132506789404873) (lf 107762072190996) (lf 132506789404873) (lf 132506789404873)) (lf 3309873))) (node (node (node (lf 13356032135) (lf 3187075) (lf 13356032135) (lf 13356032135)) (node (lf 7449600039) (lf 9371756731943835041836) (lf 7449600039) (lf 7449600039)) (node (lf 1745107) (lf 116011630624828) (lf 1745107) (lf 1745107)) (node (lf 62129856913489) (lf 801730897652367396) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 3422724115) (lf 1116999921515298860) (lf 3422724115) (lf 3422724115)) (node (lf 170428463464486) (lf 7600959383852160712768) (lf 170428463464486) (lf 170428463464486)) (node (lf 614427) (lf 882780298319200264) (lf 614427) (lf 614427)) (node (lf 8121147507) (lf 855785096081817648) (lf 8121147507) (lf 8121147507))) (node (node (lf 303139) (lf 1080987063388209219) (lf 303139) (lf 303139)) (node (lf 106115624272032) (lf 1004392885984198664) (lf 106115624272032) (lf 106115624272032)) (node (lf 1990819) (lf 738678309348737038) (lf 1990819) (lf 1990819)) (node (lf 1148555360443678942) (lf 8781713156148537688168) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 128104984289417) (lf 9150539910550412492830) (lf 128104984289417) (lf 128104984289417)) (node (lf 15772278987) (lf 130856850292846) (lf 15772278987) (lf 15772278987)) (node (lf 9150666052579048063144) (lf 101166211137574) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3440961))) (node (node (node (lf 9597722763) (lf 774706000279396382) (lf 9597722763) (lf 9597722763)) (node (lf 62126769446957) (lf 9298086849239174463532) (lf 62126769446957) (lf 62126769446957)) (node (lf 9002984002601856041108) (lf 13959323728) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 132507057660081) (lf 129753378816036) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 98966046916740) (lf 1008913530995081268) (lf 98966046916740) (lf 98966046916740)) (node (lf 16845889715) (lf 9298113881832055013440) (lf 16845889715) (lf 16845889715)) (node (lf 2056347) (lf 792721504743063564) (lf 2056347) (lf 2056347)) (node (lf 1693419988264484952) (lf 8707800048277673082928) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 95119098552453) (lf 1144050657881211000) (lf 95119098552453) (lf 95119098552453)) (node (lf 125908377215173) (lf 122604942229516) (lf 125908377215173) (lf 125908377215173)) (node (lf 15638241445) (lf 882783596854083598) (lf 15638241445) (lf 15638241445)) (lf 3522827)) (node (node (lf 33538124898341) (lf 7600833269868454576168) (lf 33538124898341) (lf 33538124898341)) (node (lf 1062963874826322060) (lf 1062972118612672548) (lf 1062963874826322060) (lf 1062963874826322060)) (node (lf 16040943787) (lf 96767761154096) (lf 16040943787) (lf 16040943787)) (lf 3440975))))))
set_option maxRecDepth 524288 in
private def p33176 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x425631f86430ac1424e28e908f1ecd42462908533211f207c845c86f0f3a04fa82dca010d7e2822826c829102211ba820c50f2081412e09180a30295410e82d8a012096260c82689fb211627e43608a090636410a846c4b3208f1164823508ba09a27ec18a908a8fab1f943ea508ba096260c82689fb20b6410c50050898696421e413908590521f82827c4cb0baa1c42824d04910154136827904d140641fe29284c920b14136825898320b6280482680f913f21b0483f8a08a107207c840c86f10d9413682d904d1401413e825898320b62804840904f141142060ad8a0320ff1c5c7b3881f20ab21bc4369078a09f416c500904f02b6280a827c6c113f203e4826c50d08b21a74827504ba0b6280422c869d209641544fd81591406141425680f5209941f6392907b8a36187c3a55055a096416c50084590d3a12cc28680f508de2044414886b20f62824360905513f141ee18d9018a0c71c5c828c5210dd20cac3aa504b8a56416c500869d20c6412c50486c1206e27e450180f920a141c6092852b1ede0c2c08582a6a097416c50090630d3a412c19a8e28a0970cec4fd831b2095416e35f8a0920b6280c38b86c713f2148434e831f20e141e629086e9066e1d5283bc339027d41c62839070a0eb03b4805505b8d7e282436389f90d3a143c18f905b209627ea820c3312081416e18f850f0a4a1c5c835815913060474079905aa0e70bc4388505b8266416c3cd50718e762194433882120d941be2ea868aa0db12e4299506b898a144429e50698eaa419e436886f0fb60d2a832c6330ead412e374832b2095418e28585051412280c830c525206d417e4338864a0bb204482dc82910d61cea82cc5130a79203642c880ca0870cc482150578a1a414282ac0f90a1a4144829c1571405414622c904f895a41362378f951ecd412e290871720321d54432904990ce21c2823c46f022a411640588670f11410e290850d0d3a04748208a090d8227e407c903f826640fc3ca50418a424064432903f90ce1e7c09f503d8f3a21bc40f8532a0771cac37690398a520cf43b050378992409a81ac46f101a21643cb8132a067165c3af4f898e7614cc7c48864a0631bb429485bd0ac21ca431f875ea05f1a7439d502d8d621af42b0502b90521e92814c8670f29409e28a853ca04b209c414885aa0470ca431390218696407e3ce901d90de1f6a80dc5290dda1d8280cc7170e75405e08e8627202b04cc809c79d10de1e4a7dcc5251f71404628c84c508f9403e363900d898a1c32805c51706f211ea804c4bf0231401e0408fba8b4b16942d184a8a00b17fc32650039fde1a5c00e8560834305a42d281a0a003216c7ffc8290f1d3ff62bc85de9ff715ec2ef4fcb9f961ea27f3c59d1fcd10162d085ff080a068a7fcc67d0af216740e385de908716740e38fcc8a6f124c24a85368f5b1eb419187d790861f5a7fbc5970c993fd6288847c9fe7132c2ed870e9fe3020c0f94fef82da0b1434b82a68fdf20743f74fed87d20fe4280484f87260f3a2b9c395003d0dd61b3846906e905de0af8573057205da3b8c66f0bc1068602f81a08e271dc4427470b8e1612543894feb8be618b27f4c129024e007a7f3c05b03451e0643087809fcb146c3a44fe390de214a3b4c76900013f8602d81f30a9e068a7efc12706153f762c2862c86ef0d9c2b8846906ed3f6e261847c9fb30fcc1f285008f87217c3e147738ee61e427ebc4fb08011d1e3a384eb0e9d3f562cb85e09fa7165c2ef4fd186ce0ddc3578fcf8fda2136421884c9f9b016c0cf4fcb90c21ee2420c77110813f260b380450b16063a41ec83d0c1520ce2a18771106517de2fa85f70a013f1e0b385890d2e064400382a69f8706ec0b38fc7031a15142a38fc29f8f000c002819f0a9e07ca3e2c5f903e51dae3b587c49f8b0dac022858b07113f0e0cf8405801a07ca1ffc40509d20ffa7e0c3dd08011e1640e87848fd721443f54fbf82ce01142c5818c907f20fc3d5c8510f553ef60418fbb8bfe07ca7dcc511098214ea7dbc86f0f393ed62be85dc9f6712343d0885910293ec634b82c90dad3ebe04385009f5b16842f986549f571b8437f89d1869e273e42b88590fbd14de29285370ebe13ec20d45e78bce26244e885b3139d3ea642387fa9f4f14942638fa588a614ea2f3c5e7132216c44c745e78b6a16dc4f645e58bce15142f24cb7835e069c65b4fa38a4a132429e4fa18a4a10d41ec841c9f3f149c7c14f9d8bfe193a300c60103e53e6e397872d0ac13e667ba815307a3048c00f43cb87a2124c1e54f978bfa17ec2804f9590423e4e433880a9f23048c0444f8f8a1a11b40988f8d901a21643cb4f8b8f2a3e2643388209f0f0c541a34f858a4e0e441ec843308393e0e1c884209f031cac3b14f7f8a4a111428985389efb1c943a6465387b20fea328c6530a9e19427bdc523097e05047bcc1191eef1e744378786900b1d54218c7a5105221da184c3ab06e610c43f4886110090c1e18484ff060d3dd6085812102a53dce2bd85dc9ee3184c31285608c4f148c08e8f6a8c2b185431385609edf04940a64f6d897e1bea7b5c329027d3da632f865b1e7d3d9e28e84ad0a0a14ca596c51d0a3e2cb2297c4b90a5d345e2ad85470082064265ac0e7054d05e60af8178992f32d40158027192d32d668b80231969) (ReplayFast.packedGroup 6 0x1f8e3f287e2916721d4400c84710011e9645a8a07116627ec0aa89832206280c3d289f9141213042878a01141703d4351908c93f322d450391031406047429186e30f4a28247fa88590f4243fa3d2c8b5140e12fc37185150f4a282c38f89f9022a1e3c414885b1eda1a7486547a5916a281c25f811d0a460cdc09f879d0f4a21bc414878710ee045483c871513f1433e38f876093f303cc07a89f91402414e36685190e9127ee45a8a0713f61b8c82989830c4e0ca43ce87a110de216442987870fa20b8c14d9023062a27e445a8a070dc60bdc25f81151eda03b434e82d8a0a722cc86790529feb22d450384bf10ae1e2c37d81150d3a1a8c7fa845f14014416193834aa19f27ec19388b5140e27ec87a8a0b06820bdc79148b3916a281c4598983220a442450184c1140203d4286908d0d3a1a8c86751098956440608e85232201441e07a8114a20b440c82c8a02a183148c19b90c0a207047429188b5140e12dc880c5090a66207c437879d21ff0ccc09f50f9896e142429950598a4a4162459c8b3092e438487c50b98eaa420c2994fbd88ae14fa459d0f92172282c19f852b11661cac09290e3029e42dc7de830ca17314ac87c90ff1406409c5048717220221bc43690b8a2031e1c42988b5140e1b8c870849d097e3db408a869d1fe943fe29088b5140e12dc2848533103e21bc3e6886d066a148445a8a070dc61d5438a8125067643f618590fb85360b8a87cc8b521ef0bdc70850f58656148437184b70a1214cc40f882710de20a43e6886d0fc21d6485ed0bd069d43ce29583411edd43c625d90ef8b621bfa832c52106724192873c4630a0142fe31890438ca22f7a7a8c443084122d645a8a0b0a4242fc7a890e7140605644c1811d066e04fc3d2882910ee410c50490ed8e2e41e2821d04321d7146c8654ff581da03d47fa8a00a1d303cc18f8132a1cf22d4505852121d2260c86f811d116a282c29090e6a1d33d440aa90bea1cf207c437879d20ed42e629086e9217143962bf818aa1c314ac87050c18e2e430409f50e38942129c870c33b1edd404622f901088fb146423e50df8a1241b2845d08b0fb5437622f8ff4a11f423c83647a78fca1e9a7a8cf511c2142e619a8754a0d70ae47304f51a17e42e445a8a0b0dd20bac4fc8521208641ac1aa90d9140605644c18337023a3d44797813f055e436e3d082e3213f21643e8506ba17e42e417589f9116a282c29090431c722f9486c8a0320d640dc84f8a00a1b3142425c906d21af045486ac82321a721643c550d18dde1bac2b050c1886241e2810d021027d42fe85f90c113f643440ae50bfa17e280c86889faa0cf1c5c18d9066a1a322d4505904321a2419c38a871720e62822868c31b219f2824866c51521971c943a450c9891a1e1c4378812a18f0c54855c32f215542fe28489fb116a282c29086e9065642ac836831b103e209c504886f1052049439287cd10da1f8417190bf05360c2a862c7db0fc221bc414879d104e04fc26a8532a1870abc43787cd05c543064fd88b5141643044c18331023a148409f879d10de1f6c1a5831b1412207c8218be5206e1c943a48a030a0641b2833c32b20ce414280ed01d10d942ae29085092155430629589fb116a282c8608a03206e282418d8e20a183148428484b90a66207c413886f10521f3443687e1217e0cac71450bf8a420c941a786e90eb242f612582e6a17714a419f814d09fe1d82394c7290e4e158284cc4630e4e1a6a45ac8b5213142e617580f313f142163d29085069942de294872b06821d9a85ac0ab083942ce22f851708f942c622f847ca15b0de423c50a588720f641fe509b8af218b282dc2991bf93a9e13c8350940b117c23c49ff9052209a4fec38d096a109c28f85070a663a9c781881f049221bc3fe8410916b22d445990430dda426c384905b130642c48568a01214a0c9422f811d0a4614a4395875f0c5e165c7b5879d0f4621bc42387db10020d1c13c8a050baa18fc32385c913fa15844ff869b071a028420982fd07a6145c28050b186362824857c72b1fc942b607a850d202d416e82186ed21361c2445988b520b628041a090a4a15712e48448532a14b117c29487610eca13ac39487270b2e11e42be8560a0b71bb425980f520b61e563ca88670f12045284fc6a91411416e2868529213e282438f905aa1371bb482184c509922804501909b214a2824854c71f0e9140fe08e903ea14f3ddc08a50a58a0a3d9c41088670f2a427e294831b01ea04cc08e89830e56416a84dca03140214a427587610a363d9c41388290fc22824192831b069541ce28a8748a0b70d043b050318b9240c23b8c5970af21dc2821d09b13f6410c505852920b6280c26490731412427c50086c70a2227e429c83170896281414c82791ddd427e07a909ea147112c29c509fa0e6282428590978d3a4232839d0431416416c50184c921361bb429488b3116a1b0438f85150e961d7c2f9902d0b2e41ca82dd0970a0a141c82d509789721474299881f104e21bc414879d0fc2425c8218a0b213627ec39585290dda281484f8760a1431ad43628560a13f0c9484ec279069d425e28e904314161bb4294872b0ec21d7c192864713fe0d044c180a102811af637685290d621af438f9096a06b03d422c9034a137410c81d8a0aa13340ec4fd50978ebe)) (q (ReplayFast.packedGroup 6 0x2a1c079850d207d1ff629290a28fa31e8442c87d122751e762d98f0885bf0b8428a852503da1c943d2879d14d6132429c845308ae298453484bd0b6a29cc3fe82de8f3b047429184bf05be1e1c3c6878f10de211c414879d0ff6216c09f8325097e456c28a852514e612543b0898314dd29ce2928539084a114c2208a6114c6019c1c683b685c307b4170913f207a189c3ce886f0f0e45b425584bd096629cc8a38a82a2db441c08a8a8301da11f6262847ca07b12e481e516b8652455a81ec1ed207a44fa8b4c16705ad40f6284811d2079459e83b8708a2cb1bb4386503d8a4640f47b5513f85c207b408e85230e4a299c284906d103e21bc3ce913ea2c703e4099513f8a46416c09f8a6f064a406a87fc42d085629847c28a6285c307b43d282e121fe2a3c196811d0dc6458a88ec3310dc2148c25f913f2239458e2918f6b0f3a1e8443788590fb61e1c3e8834f05ce06b480450ff83da0b843d290ff20fa2a541409161865a457a3b6c001103a1db28afc11d2217148c885515d903e21bc3ce8626a2af142408e908f8a46423a7ddc16b1f75452609483dd0a0143fe0f682e10f4a0cb48a450778cde1d1a82dc52320ed413637186fe8bcf142408e85230bce267640f88b590de1e743c8c52321fd179e25b853283db1e940f685250a2a1e442f384c9206e14e44cb842508ae110422989a3133a266c079838d00ce12f42da8111076e1ff67d4878c8bcf07b43c889a50a2a12fc4cc87a50e4a179c3fe89a3050216cc45a82f90e921a743668701133e216c22c850d01ea4132408c829102122d62928ee31e4e034445a85e48ffb12fc28a85250e4a114422b899b0a72019c260899f08b2143407a81110f12219c405912d08dd179e292853f1f4e115c2f385e51c651f3643787fc8f2314943e68790a06f1c9436087488f231e4417b81570a2a14947de87a504ea416a3e2c16b0f891e46292879114d61f360ab90368f23049428a85250e4a1e9425f87cd22ae29bc3b08763092a129c24d862f0a72054c2808425082e026c1e982df14c61e4428f840f0fca200a8abd15b097e1b848ab86fea2b714542d985b714d211445305159866a44ea8abc85b10521e3c16f49838dc214544c147cd897e0c941a08a6f0dc2065417387cd10de1e1c16f51558e124264818515389c2134c0995151822a434c3ef447d88be11f28a7c459096203e4353850d08dd42b622f90aca29b117c805514b8fc60d428a0c1150f1621643ef9140a10f147487c9087223d452613a8a7a908b211c42251458a3644f630f8744a2731bbc2de87089fb712a438485d507392a0628e80f321b11ed628d874483db07b43da89a102ba1c94540901b21ed2a064cc87a5110a22042948725064a09d40ca8a7b134a1bb43af8a8105323822540c6bd0c861d1c0ce86731bb929ee28e91388f6b1ed4392834120360494185816d061a0bdc3d28529064e065474984051f011ed6392834120360b865338a6b0a3a1e9425b82df0f16216441190de85bf045408c80ed01e603d40338a4f14ca2984133c45f0a321b347ed42658a3614020f6c2e1135229bc3d28a93024a1424392913d06160c3414d81ed0972147413a8327032a0b7c3e687d110de21643c3881f0f6a0464297826504ce019c212809b0c5e101c53d8f9f150144f653787a50a121474836908722790b868a282e0a28f117c35f8519215911f635f847ca28b1e94808c32b2021450e2599106a0231ba489b42e185c229ac3d28a670dd20cd40ca84b905ce1f344378787022a03b407980f5149e2994360901087bf146c3a542e18e4a1e941ef8a6f152626a428e90f9024a209c41487e1227a0b84185514184ea0d42170c4b70a3a43e440f886f0f9a209c41487e110b60c9c14d834f0dc60b8289ec3251f050f7e3d283df227a45041978521134243e441388290fc23e0a8a0c725024a0c2c14d832f0f4a1b8425f82e30f9a44fe43787db10a61e1c1a786ff03720462170c6ff035e0b8289ec3250f4a1b8489bd13710de1f3489dc19505cd44e64fd90f8a26f1f6c7c1c275069d1ede42387b687bf299c1ef899888770b940d8811887bf049428484b70a421c94299881f10de1f341ef830b05361b840ca833505c10f7e413882910b6207c437886d0f9a049429588cd0dc2148419287590c5e18f4319819514c629a437f82e10b6e0a6c530830f08763e0c1c8808308360f7c0f9513581ea04ca810c5232041446637d8865a23221923cac50f01e61e5487448058a422012899c0f30d4a446e25f911aa26312fc287845901ea1a8c237912fa2061bea834c52120d144b634e8748a21f116407a910ea2571aec3678560a25303f407d801e9f130c7c3528f88a24f16c41db51258a321d32891c69d0e8d44861ec8500a23f0c541a550b98a3a141c38b90b8a23b1e74436813f09c21d5288dc11520021bea88cc86710a9445e3cd882910d5445628680f521192016402813ea19f14a4867511389d613b4185511188b2443e351846ea21b143c25f86a32069442e09f901f069d44262928fbca2073e4c42a5079852e0d927c4c51d096e141c7c44a0994120b8a7fac86f0f993f8e086807f003d28267f187cc940f42044294a03871a204e43788130919280637886f30ac127ee843834e93f3138483c49838e921a7437d44518a4a114445ac4c70a71) (ReplayFast.packedGroup 6 0x4f20a0c52302811d5e29087568ea714843a944138a421d6a208c51f0825103e28f84108817147c205417b8a3e103a0afc15f02f505d60af817480fb1f9403e47f390521fca3cdc8290f351de642887789033218442547e990c21fa23d4c8610f511ece42387b2891b216424647f590b2215a3ecc8670fe91f2e43387ca8edf1f643b748178fb220ea3f8c7d90fe11dfe40e877e8ef720743bd481590be20521c7c85f071d1da642f87688aef20d42bb4543905e150a40ac82d0a851fde418854289c7206c27147f59032138a246c81509191fce40b848c871f1fcc1c7477f8fea0e3a3b7c7f7071d01f63bf807c80031dbc000519f897214c628e853081d30b1434b80e9054d42b6261851721591d662908758a33b1b8c7b64f6b8a463daa819c5292065466e0ad9108a04f14a48134377805e0dda7f3c1691fcd3fc60b58ff09f9b05a47e6500782d6401a7d8c5891f613f1e1648fc6a33316847ce460182d618027c0c5291f0106460b38190831f059c0c7438986d60e2234dc4630d3503ae23280ea8317059c0c5418d82ce06320c4c1670311068e0b481a28a7f149429f453d8a4a14f229dc5250a7514e62928538833f05a40cf419d82d206720cdc1690335120622f848088f7117c23d447f88be11fa20ec527083915062928540873b0db41ce41f382d607ca20fc527083d106e293841a8843149c21044238a4e108a3b3c5290ecd1d7e294875e8ec714a43b142a782da0a9a65ac16d196905462958150829714ac0a54f6f8a563dba0a6c52b0299053e295814e8ec314a43b047658a521d927d2c4c71f49406e38f901aa1331bc484c484382d2210a7e1c2231f853dfe2638f7e9eeb14ac7ba5197807201da8cac4cb0baa1c3a0a9c52b02a5464e7348f2703563a5a8c8c3930951463e2248ce8a31b11241e7518b872210f41e74a518856294487f452f8972147408c90d50a5d46261ec8400a30f17543845185940e1bea8bbc063022d40ce3799032a2071b2435b9094876b16dc1da50df8c1a28023a7c6190d961d3a86cc527072212a215ec2bd1cc5412e295904a90170b8440590d909963dfa621c46918853e9629285131f4943665328a6720eb03d4836c51d21b1202e53282e103da29b428787a514c2202c2648a6701ea019c3c5c51d0f15202e532880b2017144c469c52511a52046408886a9017298453387a500ce03d428e81ed14da143c3c5d06d104621643c581108ff715fc2f04479832a3a82170c1ed14da143c3d28a6b05c211e453284c10986299c530878f8a3a41b441188590f1645f223cd10f1016219c410847914c2131c533878d8a3a437a23cc06723090b8653587a503da29b480582e114d216cc23c878d14ca14448bb878d14ca117c25f870110b620a43c7907502291e3625f86a3221e440c380447994d61e941708a690b6607b4536900b14c2019c8c28a650a220ed622f8067097e209c24581190f1a1e3c42388290ff6216c1da870106e21a7423c5185897e03d488790a39016219c3c4811685c3402c53581ed14da143c17084510a22282c53242e194d61b8c80582e10f4a14a40f68a6d14c216dc8c28a650a22428a8c2c4bf0d46443c88186fca30716cc826500ba016299a8c0c51d01da43628bfc0a3014e007a805c1ed14da29ac28e90df1042219c405910f14ca208c42c878b21b203b422f87a514d645f48058a60a21f12fc287910ea2fb12fc8bdc067023145e628987fc8a6714742994f7b823a1e42437c6e30df50b8653581ed14da1e9453785210dc212fc8988a6505c213042618a6714c23dec86f42e194d629bc43782e0a2ef1a74856486f83da29b437090590e2e055c4cc811d10db0ce44024827897e019c2db811920021bfa170c7a514d607b45368a6f0e2e14843708a6721be207c437886d0ea618bc25f88271052216c37f85b314d20b842db8a610b5242e419290f702ba115406580b90a5604941e784a502a545d608e90c0a2331b8438b850f063e1a9488c873aa2e70cd485c413f8a4604fa872c16721c945c6360870ca2df40741a7516d81da42c28adc7230e4215828a8c43907f5451e0ca8e868ff321643fc5077a0ee1c2a848c619212144fe3c588590fbe0d2a85ac51514e542463068560a1171454228503d8dfe214c7dec86f0a4221b43aa4f878a4a409a7bdc5b7152b409437f4a77a12212144024a738a4a055c7de4a538a560e4421e90b494a302ac5314983884a14ac46688d1084e298c30f80ab07b2052c20e84010242048c1cc88d5812e007a236c45908d90b862d485b70d16111c53041ed85c2149428a81ed0992234e22685388f3b0c5407982dfa2a20d420f6c1ed0f4a0b7c170851511a6235426385e50f3a29dc54a85b505ee0a64770479d83da0b8428a82df11a6235426382990f39235629287a50a7a14e406880cd08a617943ce8a77152a019c2da8cd48f3b17943d2879d14ea16dc17b8ee091a709d43d241ed8f4a0b7c0f682e10a2a149439284510ffa1254260903d04ea260c3a4874b0d3a1ae43658a73227e1d7c17b866f0ce63b842db88d511a642524c1c32d0e4a260c7c38a5f14a21d7c03386471ef602845294f87823a148c8458f86a27f4454545511d81e61434353908ca07b0b840f685150ffa13043d282df0e4a44748968a729307296c18a898294e7445454349838a46))) (q (q (ReplayFast.packedGroup 6 0x400c88188230fea0eea8d6c10b003d46ae37091a18e2e1d52801ca67200646828cbc125029545668a9873a9f33132c2ed8f990799400e5358fcb81ea400c532486990d21cea7c7c6cd09013e261ec841a8db718d420746d58db6152436a4ce98d46142c8464c7b8992150263bc0f514c9233e0bc8fcb050501960328e3081d7042c07548cb8b42068a31bcf970c9d0ede07b919680cb019422683b688b71c7c3b143b780ca0edc5358a67119643e441190d3097e450c08a8a650c6e116a465c3b714d629b45058a6514ce43e441190d30fea019406684bf022a03b41ddc4bf0dc6467437f869d0b520eec53085b108b7113c53443bb898611fc1dd918c80cb232c03283b714d6055c4cc84bf08b60462465ca670a1214bc032c0650b5f055c2d78998916b04fc815887710db18cc3ac45af8b5e1c0622d91428c77131c29c445b823a22d43c3406580b218ec14a865700ca3e3c5328a6721f2208c86987f5103e147439883b714d612fc0d2811501da03cc8d4845b14c11b7e1d3881288b71b8c25f919d0dfe15941d3881308b630cc35782830e261f0231dcf8f14ca299c03283b714d629a487c882321a612fc08a86378a3212fc07680f30e02293c53086cd098642c2032ca6d076e29ac5058a650aee0194536850f19d116be2bb8a6480cb29b41db8a6b1416299403285778a22130429c440d8dc21c5c436406594da0edc5358a6721f220848148065149e3e24270882c80cb01641db8a6d00c629ac5058a6514ce43e440f88230fea456414a82a921a627fc28e815d097e069408a80ed01e203bc8d48a6100ca103404590f910461fd44109029103e147428784bf0dc6467437f83ad074e204c26d8c77026a1cdc1fb8c7a881b1f3446788cb01ae026c0558a63071a103c31b863b081a0f4c26b83d710261db436f851707fa10043d787f706e218140ba86a10b5e15da8d4c4c3229945665358a670a3a12fc5348c7f0dc61bfc40985a90b620e2c53084c32319282e2878a0a8e031fd48ac870106e21a7424051a78d4646728d2c0450b1606428d1d0250a691c062d88700a2b31fe43fa85b10762122c37f5103897e14d2430d1030ebd0ede1db8860a1f314248cf4f9989461c3a430c86122b243e4262852f1f3143e687c83b7876e218480191a1897214248cbd0d7233d400e28b9002a31f128c38850f990c2456403180592082298425e90f8a2b313142848f98a1f321842628f9910c2467c41190d30a2e400c08a50e987b21072862c633066a1d62820c37905c1400e26280ed01e6400c858503f904640d6869811290c32994430844d1f1f217c533486190c2299c2648f518a2614e2430ca6510bf14348cf880b90460ee6869914285c3176c1e5405983da29b428787a510c229840338059084a3d4417043b38a2214f2170c1ed0f4a0b844058a6d0a1e2184530806700b212f41dc405987661e944308a6100ce07b4536850f10160b842628fb914ce217c2138a630a2e0f6402c83fd1f1e281423d808b0f121b1c0769029149e0c7c09c40598766202c7dc8a6710c2298442f842714c60f643d28067070a32ac03b805300b2107242fc3b310163ee453387a510c2298403381ed14da143c29743b390c229843d2806703da29b428783b3084a217c7a8c45719d314bc533485f8766218453084bd0f4a019c0f68a6d0a1e202c17083b994d216d41dc8371084a145c2268f8f14ce434c411919e877310941dc87f9104614c41dbc44d14cd0ece4308a6110160b8426281ed14da217c1d98f5114ce05742138a6301560f6420f862f0c8e29bc38b878d103e420465b43b390be218453084bd0f4a019c0f68a6d0a1e202c17084c519d202d40658f5114ce467c41187f921a60ecc2d483b707720e2c1c6837114c63e3c274841c8767298425e80670d1a0ecc28b8f8f898a3e3c23d43b394c20dc41d9838b071a0f9420e8a62a0071b1c5274ce980ce33a242fc7a510c22984033880b14d2217c05a80bf200610a42168a6314ce3e8428b83d900b2465c1fe500390c21e94530806710be02fc40582e1098a3d445338d5310ce3cf27f0c035007211ea7e8c0590951217e5308a6910160b84262885f085a3e667a88a669e4b0e0c502485f94d2217c3d2486188923c9440582e11f72299c43085d510b2018c3c6882321a613148a68f8f81da0442430c80b1f72299c0f682e114d23e3c7188a6921fe02bc4304f8f9f72299c2628e310856298c1bc839107913c96224880b05c2131446688d11e4a17547c780cb0d161a342f98f9906f242b41e386b3072615827ccc5810b061c2425183c69f1f175442c4f2590160b842628f5103da3c9405f88609ea3144429c4f2594d207b440582e1098a1e94533815d14a2463c42c85cf1e4a3c0c06288609e4b06cc73c8f25031a062c7df82cf008211fa65bc6e90ea5219e096906c90c3145c1bc90ad07fe0ff42c083db0c59217e14c827719a521661bc83ca86130d9c18448578a3a4312428c523207d212e2869034908f15c47e8483b8a563e6241ac4591f1d20c63749158905f0c6c820482d8a1e43a2414c16d20050af615d82bc903b149c7a8481b8a3a43e23f2c16b1fc110160b584048eb706b465b45358a3a14d214ec16505390dce1b38372881b147c206446f88b211ba235c45908d51d5629087548287148c0a1413d8a46) (ReplayFast.packedGroup 6 0x82c7584e819d023c648358f169e330abc1598e749d033a0478c8f4aa537161411981909023204480c51858e2e46143aa5227897e489a94cc30b0c020c1a94bc00503e54a562859278a52710fc29f422d845a1f12918c08124614a4626a84d310093c661558f18a51f0a1411e528d83e215823eac7d510f1489e28386a5244e14ca945c7610ec61bc486f909525131b2c3a351bd81e60452845d08b0a2a112c30f91bd20f54a1e38f907a9f2b3e548a752858a36187c1fd410981ea36da081c109000e040a941c33b06b94a0686988231ecd49fe07a850d23da423293ec6a30df549ee26585d5078d49e6354908ca4ef0cec19a8f22a4eb16740d1440d823a1032938c6e1116b0ce445a50ff80b2056c87f521ba0b640ac43b83370dd221b284bc0f50a2a143484b90ca9eef450c7bb905aa1ff43fc938921b1506142493a8a870a66208c3fa9261233949d65419267150229523f2c0830fc949ce2bc8746a4e343fc937c50d01ea425c875526d81ea11ba933c6c121d5498634e90eaa1ff016493090ff24ce05544cf50ff80b243fc5418a89243640ec91f8a8aa1ff016483a8a9101ea40ec549921b0dd21c5c87f8114a4d720543f35261a4c2499c08e9263150549a6148835c9fbb17e47ee526781ea41d45488ce9151d498602c92611506455c81d83391515498602c903b24c203d48368a92a4cb0474931c7911f6e207c3c65261823a430419b91571521497e2649178a4bb064c0f4525b810207ca92cd1b3103d495e17192559fea1e1a929c437083d49461b78500a49f1a9437d524d85d207a2925c29306b94926050813ca48f0dc41fe52458c8e106a921c4310eb149062e8870aa47f1ba48b9523d8e521d7a301c30d010f180c04381f2a4773d9c41187f5234d48e63e9909f205627e643989f8a46f0cd41715235807a0642919c6e10df548c62a381f28ba7171c2e98560a45f1dbc000522d8b021b5a915c581245317cc2b05227a04a4672912c72b0615488e2ed8710a443208c869881f1fea045408c80ed00c60b640f4829b03260b9290fc18d0006067a90ec1b31dc5486e25984b91505486677d84691b55485e3af87610c5e0c94401c803081d416e08e905aa42b047409f521381f236ea401c8030f4e050a908c7f310b5483e28a9036a41b1544369520b8f4e2172900d20124133e2c299520790b627fc29946958d2a1b4a902c3910835480e4109159a052417c8ac5201823a04ca86fc61921bd47fe30f91fd889e1a328fdc4fd080147e62c38388a3ef02a400f5003a00611ba8fac3890b0610028f9c05b034547c62db904ca3df187c7be51ed8d3a47ae30f87468ca710dc329483d902a20f28f4c71f23cf1bb43af51e58dd246828f1c5d10ac11b6e1c686daa3c3200441251df8a2a44221d9c4c1076547768148130a3b7175c38551d98b2e193a897d12f08dd475e34e846ea393148437491c8a3ab102c4598752a3a7129c0a651d18bae0bb43854a6b94d6450a8dfc7170dc246fa8e7c3412389473600780fea3971b1c176870ca3931d4c8e3c48d10e547163958760a3871c9428051c18e2e1d4a8dfc6310ea546f627d840107f600fc1c451bb8a2a14e28dbc7cd210246da8dccf7107b60fea8dbc40b236b13743a951b39f6e42044fcc9f920b546c635380f7223546be25f9118a317144c228516d8e2e44ae3708752a24f0464800904ca1ff1e1c8408a6f866a1d52536c01501fd29ae3b9887894cf15443684a6581063eea531d00123392986370875494a318f43ac4a4f86e20ffa4ccc69d22d9260e1c8841c91a344e48ad87488b5f1b8485c406587b6140202cc05900ca109428985af0a7d20ee81581408b5f019421285af00b11e2e264853880b30164528829514ce019421290ff14c2109c53183d9107629ac031878b14da187c28d8401015e107420f84a50c8e260c5378999119b0ce48ab478b8a120f6425c88cd11a21e2c29980ed01ea03cc40f8a65149e3edc893841d083e124c1cb8641225642ca893c09b01562664809c11d027929ae28484b901b6026c0559013133120ee0328a6721fe29842138a6307b2294441d8a6b097210940ae85090156107420f84a50c5e191c53786e10a66207c8408759064a440e0928152a1ff01645288a6700ca109403a85d907960dc41bc8a650a0a12e47b388211f2629a607a846c88d714143518f671f2a11aa528ca670972019453490ff14a2026c4cc90418a12404e299811d1f97207c7db813c9077299c032842500b2410453485d7052a20ec5368c778c3e1a3241dca670a0e20ec63b80631f961e2e283878a98ef0164032904114d20a5421280dd01b6022c04d8c7714c602ac4cc8fcb023a04c4809813ca08310b42158a6114c640fe03a90409077299c28384b91f9620ec031903f0a6520ee533850718ee298c0328059220629a41ec82950972109446688d102ba02ac06b841d083e025c25283990c5e191c41d8a6f064a1c5c3ab90830a65440e87f842d016a2984820c4cb0bb6462a63bc4b900ca109402c842714c201d4170904106e2299463b846d20073e4c410853298ef016403a8065084a410463b43bb8326079a032c065089a0eec533900322061fe625c90d68777400c03280590776018c03a8a670972440c41187f914c210e42278a6314d20e3489343bb81da03d45328a6700ca)) (q (ReplayFast.packedGroup 6 0xbbc56686e3097e23f447c802101a60d540aa89b10a460ccc08e90a7027e03bc3d090d3213e0464173819703321fdc6148ee5091a04b469980b1007e031c6bb8ef11de6028404e83ab245d1fde17482ef159a1b8c069815513620ccc08e813f0f42427c17384bf214e0d54125823f04921fdc41980bb11e333c40968d7c9067034c1aa82e902aa26c419982ef159a12fc08e90a70dc604fc3d0909f05ce08fc12582490fee20cc3fa8005052223c40bf92e90b521bfa478ca570ffe21861398aca906734a40968eb68fff07cc2ff85f90d111fde00280b1012a361c7dd8d7281a701c414882e905de2b3404b800500061b8c25f80d301ba026c3fb89b1015a0ccc21e844302822ac456587a10b624ae23fbc0d30136037437184bf01561c6655c8425089e11245658ab10c6a16c41c6840f25721ffa350c03b007e11ea34fc5b11ec110ce0a684328c0f16a497345ab8e3e437c43045418c7a110c55c445d8af2079a219d17f07a10f568e992c5219e11ec8588727070e1b4a1e8c14d02a2053c08683d0825701c4035801e80fb00f494d40019b7a1504174800105de2b34560926f14162b3a000cdbd05d2000417792ec800341d425c926f1b7a0ba456385070a660ba46de86e324de2b1c47a88f3097214740d2881f10461fd486990ef233a413434f86a10b56046408a802500fa135c409804f00020e3c3ba80688003013c01288f511e20f541eb883301de000203ec2e91b7a12e447988f111ea49bc56386e3103e208441187f521de467434f86a1209a16ac869905f155e046408a80250f9a3fd441585070a3a069409588150fee150c3ba876b00fa204c027806880fb0ba46de926f158e23d447884db09b2121c22e807d0e7a182432c86650cce29542058285156e10cc619407d804a04b414e82e305ca013412e825300fa1db2095c2e91b7a49bc563905f0a0e147438c86070e7a04ac096832114aa0a146228c89172619ac1f88c7e825704ac3ec48f3897241d484688230fea23cc826508d9b7a0ba49378ac70a0e23de25c853291e716a41748dbd20ea2b0c149926f158e141c37188f311ee12e497c8aaf088e14cc8b988231592434c08c868d0d16018c2f9861b0c860f2c500872907ee1d841aa806321194be66de82e924de41d45638ac30a0e1b8c25c851d0a66207c41190d302320e9c1d78813089e31fa81cc72b20714bde03a80daa5eb04744ce8f66a127047419b9092a57b055495e52f389f60fea978c125029d4bbe56586e3218a2b42961cfb71ef549be17492c30a8236f49378ac0a58736f417782e925864bb683a8ac4a5874b0c975c69d204b4674812878ca5870ba46de90750dc612e4975878d103e208c7fa87f521a6046403192ed15920cec86592c322254bb637f85a911e623dc38f833f258a1d1c3b184950946437c2f98ac3140243bc2c183cd155d4bae1748dbd20ea49944d740a9873202a420e52e9a1a6427c08c82e725cf018c1dd52e585ce16a41dd52af80ea4aba85cc6e921710536090810b0299415e3549056a00714148015279855e0b8a846c45501b903ae09080ea90cb042c87047418df621943a04a63897e298c08a4dbd85de36f4079854120da2ce42869279211a49845a852e38a364b52961c29b246d36f66de835525854ac62dd80690ef620e2916c72b21c61d828a7c1210a0136f617482ef256215046de914f25c60c7c5408b3b0a3648b2971c0f31b754b86153830aa29f36f495882ef05d212fc353850d01f244bc6e486dd219e1b526dec541256212fc8de87891f26453c079906d1b7a0cd459e52df8d3a446a96ec6210e954b6e08e84bf01e60ccc85352d98c621d622a0c15b0a81430e8618786a11b143484652d78e4a4b56315874aa45b433c38f86f10e9248b43a552b3863e36628d6c10d2359150617482ef2562150495992c115894ad628992b4a5a703d425992d1823a429a967d0e1259b125c82c52cb871a0ccc40152c98c6a2caa29ed1d30a7a4b1e24a90bb892e42ea908d2110dfd15069618540a3a713b4275833f23a64b1619f8760a5874ac4960c0f31b394afe24a87609407147c50152bb8f720a0a884c513221115062a092b3a5624a8e07a8d9ca1db1a7488a454185d2150456192a30fea12fc959904c8a834a8c86982e9097e0a4c8cd84570a2a1504563849721c226bc08e811900c6036c04d813d0f4e21e41b0833d21da2b22951c2e90f424a8c9598ac305264aec56483610676416c4d752bd86760d82959c5b11f4a2aba951c87305d20bbc95e92a3158e4acc564833d0e561d8424a9058a5671b8c95952a38e4a14543a48fa7254638ca95ec8730f420ba495d92bd0a2a466a95ecac90dc64acc56352bb867a1cac3b090e31ef626ba95cc7f50dfd4ade3108746a56b113429f52b38e2e29ba898c6e122614a5607b92949007028440152b185d2040a82ed05d08dd1e0e3d58782a55f176422a83caa55b1a943518ac0a54f188411e4d119a224ab49538ead042e348a956c1f7041a082c69352a783fe08046984d11a54e395468882051c894a9e9538d0f04223922955c1f7041e082c75f52a983fe080c77552a783f607e468a52a581c6043a951d06b0bba154436b52a180824a7e2c48190a5034a0408a50a7a14e04fa2cdc59b0b3212a294ec3bb05cd49ce25c8b38a0d715ec9394f1983fe) (q (ReplayFast.packedGroup 6 0x3452657cd391afa3bba443c887195d35f672d82171a6d34e669c8e75041a351269cc20b04223472692c51b0c4a1d2a689cd131a723acc10b8d249a7307fc1008d389a27391c72f82051a2530ae6158e511a5e085c7604c2b985608140ff8d1c985730ac73a4d199a3239bc1008d3e9a3308140ff8d189ae73aec69582171c953456867871f0ec635cc5004bcd9afa2f3469382031a292f361048bcc9afb350473982011d7d346e68d8205042e393a68dcd2d03fe346a6bbc2091e7135ce2f985ff01a61d2a6b1c0d30e91351e2c287469a6702cc064841c9a53001400a810099fb000c007810099e319bc7fe4ccf85d249a2622c29b0e3e3114654d1130e95311638f87630be60a6c62288f2991316140c64c458e3e311496a4c7785d20a141ae4c458536444a619c4350a7130ae6a282011d8130a62c4818a979f33f40ff8cfa979b086c7244bc1807a06225dec00105e92a5601082f4935b396c68e82151cfd240e6868e35041237ea47ac1951d2d221e0d88e3a907312dc2d98a950a6520660e881888e3316140c541398b4247ca097c12f09aa04e2364c4b70a651a5628c86190d921d12268c17b09a214c22c8c7630eca1bcc39443bb867e10ca1c7c4d709190e1e41c85ba80e305a40b381e680431c6401084b911ea000417782e905220e3c038835502aa26d41c390250f1a41b434e881f104603b47fa87f521a61bfc08c80630b2216a417482ef11ea0e1c443888900021cac1858f81061a4afc3b0829b0bfe11fc50082e50b160eea2c8c9b509da13fc95f854087ab01042404071871e23d438c802100020bbc17480710dba0e1c19f8591120624041ea45918dc601c21eac43320da03b485d83d4870f1b8c4da40718e32008425c88f50a3a000417782e900e226d4812878d0d3a208c3fa90d30dfe046485689ad074e2ef2038c38f05221c64010800105de0ba419f814d21c2125c253810d219e0e1c40c855f0b2201c45c981e703460f5c2a286952162010c5024b938082011423d4819a3a60e3a3bac5530ab2193a1c3c38f23a60e3c19f90cf029a1c64010800105de0ba42af85910eea15ec1c38a048eeb000419f90cf05de0ba43ba8043140a1a549624775867e0f522afc54d0012157c07f86d321611da62a3864e8b23053421980ff06d6240c975848087af068c37985a10ecd0e3e14888f50e32008417782e9071e26d456d81550f1a1ba440f8ff521020cec19a82e70eb2092c700438f8e32008425c8001034a2e4c836838f0232434c411878c871f119c01286e30972147428490250f1a03bc40f882110463fd484087f502c21bfc2b28bc1091a0da42c8804f074e01a43ba87770efa0e3c3b48819102e047c1eb85bb0fb246fc38d86ae978313645374b938dc61c6401084b911ea147400082e9137205543c688230fea434c37f811917262ef65f0848c97270e9c0b28ab4956f0de495749998dc612dc19b929111fb496429945ab8e9616ac3a448fb888e31da2a0c7f521a6150247cc4b7085a468c8774165898642b48a6869d01da298a0b0c16102ca0b9247ac11d066604fc7db881f0e321e3401048f3860e0c2c09481f28e33056c38c48f1a4164672419c16d02d60c1a3fbd1dd0f3d1dbe25f81148e330ecc0004541897e15048ce46fd89ba102a2a0c99902290726260851102be1a5c65a81c8874713042888141940a050485841c98da6161c23d415fa16228140738141808603fa069c4eb09da0c3204fc3372486416a04ec4550bb20f3a028c4a5021a10741f0801e80430ba447f88fb0042027c0288333136205542194051813e0274010829105d20bbc56686e3097e23f447f88fb034a034c2198e01179a2f3c4d883a305ce378c3e981bd0396072481587f31ba23894654814100a2009c2b4815f0b220e9c050876f0f610e8e12582491c4e358c20b871881a7055406380bb13620474853813f01a61e8484f82e7049223c204fc09d05d20bbc56680010676027c19e8ad0813f26c429183250dc612fc3a8809f09c2136438b813f159e1e843d3851921961fd4869848d10f21a7408c92ef0dfa11541d38ab0813f1d4404f88772056416a04fcad10dc64bbc2a08412813b0ba41d1809d067626c204ec3a3064a027c04e829105de0ba456686e3097e1fdc06d81d503c24ba43d092148fef0c94371809b02821e843d3909f10f20b9c12586e3064a0cf43ac8ad08747027c01082e911fe23ec21989b10666027417482ef159a1b8c25f83a3022a1e1c347cfb71fea050412482e687470ba41778acd097e1b8c04e809f00022f3c5e68e2311fe23ec0d2811d01de03c409f87a121a6427c246811905ce0b8c1c5804f074a018c125823f156201a47138df109860f3c3ba85ff0ba61f0c347829c813f027417482ef159a1b8c25f835502aa26c4199811d214e04fc3d0909f05ce0924797812d1a8e02c46c4409d85220ba41778acd097e027404f815513620ccc08e90a706aa034e699812d1dc9027e06e809f1c05027601082e911fe23ec04e8325066626c40aa886521c23f8c1e8409d85220ba41778acd0dc612fc0d2809d06aa382204fcbbd17821b8c25f806303c201d408c8e0515621e1c1d18812813b23f447c8c291de638046158155017e02c44d88ccf1aee047404f809d214e04fc07880ef0f421da42468775074a01a2010c29105d2) (ReplayFast.packedGroup 6 0x149c2948651052619dc3d287ad093e095460a47ad97da49bc5b1449f9826149c29485a1093d098e12f82631831127e0cf8655000645fa131c32323460164293852904b609546398c0d0ca20a4c61d425fa3460c8c15484f11716482c12f8e470bf247cc47981f30542003400280190102098c24f8bf318ba2e8c6398b81042e098460681a3033615140d282930c5a05d439887ac96cf2e3c10b8c00893f097c6388b8b17ca0c8c8f985f909e223cc15081f3000a0064131808118b62e5a131c585093e074c0c6425f98e232341318c7517ca0c8c10e821904bd098e5c58c7517ca482c19185270a56020c7f880ad0166151c6678003031a2dc212fc26317362d9c7e19007173a097c5d2426384c60974976900716e94bb66008fc3182131d65c58c7497cb0c8c19985290a560cd44d44b9f962618f4579449f8bf205ac24f84a11f8616142d38560971714a42958be506ae0d0a5b8cb9f16fe2dc410c8b8aa5cf2f2c5ed821917714b560b6816b061d08b6040822c974f090c5d3526997862e641218bbaa3470d149054c658a9e07ca628c34f203a1d62613cc65184e083c5f84c0998e2307c1038c8c97db302462881ab17d9322601e8c88a2ff151c0c651738afe42ee01e818c9d6f1a4414e4cfd801a07ca649c7130f61316e10b8c04986f31245cb81fb183d2f1e2bf8bc697f71e040474bc783b228c601b818c839b07345184b9f973e086c10b8c6496c72fb45b181b718a12ebe3bd87ae973f2fc410e8bfe96c31f0c14e47bd834a30140d381b5173d0c8e1918c5b058214a429587bd09e613c41854b5f858e0c3a3ded2e706850c8e5e3826d06461ef45af8b61034e2eba5b0c323178e304c5afc1a5033a066c2ce805716c22fec0dc8b5e96c306940da81b316c12f1e61b8c490a4e14a45e3828f0ca1320e58a863d15e931065ad863d16652f1e648922f18ea098c5e34c3b8b42067261bc28b189130c61ab8bba981f0b041854c0785421a6a5fac59d03392f9e02d819a978f2e9c05c8be4976b0d5c5e34bab80ae066a5cfcc831462304a5b0cb6500ae067c2ce8c829463015c3ebc59d033d1ef63eb823722e6468c3de47d78a4e14a48ee8fad0f7b1ef43eb8be7036a303a3ebc1af034e2fea3decbeb187606ac6034323a4163adc5cf834503ea149c2948c7106461f5c3de8a3118910c8e9058b9f16c20d140fa82a9176a0b1c1698c9306462e7c5b084f309e21cdc5d58c8c976b42ec0968bb4975708ac1874b9f8516482a5b0ceb71882482c1a290bb011607d429385290a5608d45cf8083015a49a417d8b61175628c614186570ca23244293852914612ebe5f3824b18012eae02482a90f761eac3bc817517e22d7c0118069025a2ee45d58355017633f416b8bf908ee0eac5fa4b6180920aa45f58c2716c200ac0ba87af0ef601a40968bc3175e0d5405d8cfd05ae30dc23b83ab18612e7e85d808b046a3adc905834503ea0aa42938529173e4b5464886512346195c8bf81750f521ee41418c48a5ab07d45cf825118912e7e1a28b9b173e05d43d487b90a4e14a414186570ca22e94518c63514613ade90590bb011607d4154817d050a0ba411a8eb7174e30140ba87af0f0a00ac95f529b819a1a2a75bceb7010649a40f14c41a41642ec04592ed02fa4a3c14282e9046a0d6c94d92d518814bb6294852b18ea4ba619a8333132945c61759170a5cf0d545f252d59d6e02d40f152bf80f2023a905d2b917c931069058c40a53747748d181e4a4174a6c127920aa5374a6c6164c41974a31cc1268c40a5731494295815c946318cc5184a778e2e29da94dc25104962e8c75b8c0ca5230714937c0570b42067a6c3c6e11b0d2dd68d18b74a4d3149c29580530159490e29385290ca1163e2c785baa45f14a42958342a417097c6038eb704c62e7a8f9c5270a5219cc32851dd8a4e14a43378650a36f185c2b051a38a4e14a47f1517f97ce09245f54fe38bfe3f8a8b9c5270a5217fc2cb8654a29b04742848130a17702645cb508d864a0c32823c7110e1a16f48504fe38b421952779c7790f753bc62d08fcc82eb00ac0ba4eb78a4e14ac0418eb380b602b2749c2d708ee0b5272fc02702f1391e2fc82271fe138ee2b78e25107f20fc3054e25805605e2711c7f10ef936b67118dad056e3972711c2ad0556367a702c63d0ead380e34b82a69c03131428c86bf140937c632283970835378e28b83d9086e186c1c183fa80730f042be8039071137462bc85810e1136f625a84270a61361e25a838d084e18f429a91b7103d35f602d83d690eb10ac31888750ea61214245853123c2102a43ac87510ee20044ff840b090614c269ccd311caa086c77545d18ba21c3a68ac0bf019a0ff2689c195066a3a4a414c8290e3e0f7a414c51b105132ee7328cd903523a52414c8331a2a156400c862b03e620a2622d115129520a6315871f0e9220a47e38306905318ac38f88331a2a433c3a485590a961bcc6228cbb10520d7a65dc0c506ba20a64148306988b1c7c4198d1506de433c3a4836b0ab2152c62286f307fa32ec6898d11105203441af4d25897e143407a9046997720cc68a90cf0e3e1d242ac801d0a961bcc3788345060e20a4153835f20a643fa656c5830b0e1d1a515ca33145623e451a4887910e06d40d781b91959221e44381b7035632ea68ac71f1a4a))))) (q (q (q (ReplayFast.packedGroup 6 0x4a4c29b8538a64742543af5321888202a298fc5d90d0d2f7e07b8bdea63b07dc73a531b8af2177298cc27904e22a3292bc27504f228f289bca410dc644da504cc330f411d9e379876685770ca4989834b0dc6282415d82af24ae1dba504c6e3233a282488d531790ee4c5681592149ae73edc8408d72a1b7429c09f82ad21b54c4e37184bf0fb61f7c7fa87f521a60b8c8ce82b502293e7e21e8f9ea62309e4565530f87320182986c74b0e921adc30a530b80ea0f3a906c54524194c2678e82b71ccd36b66d68e631e260ac46d853078a96157436953058b4207a237ac5530aba1bd43b553038a96154c2ee530183c63f9c0f544238aa60db42ac836f084515562a685550bbd44be258912e94130ab450452ff80020a141b252fda1021d6297dc6710ebd4be616692f78082063a977c3c30bc94bb603a81e8a57701048fb52b98336067402e85a4a5531c94187822d0e954a864299285a102307a93dc20b1cfd49ce0b3816b046949be0be928ea22312c488852698b0a063a92cc589045e42ea7dec1e51f7a07aa917c4910a0148b634b9042872b0e541e751f78b0a064272bc3371cad029605291f686c70a5c1b144e58dc20ce4272521f8b12063a905c6050479480641389cc8a870b8c173829d0b2a150a4fcc7a113f147ce37187f5213e4674171869d05360b628f1cec11d62082c72851cb86aa38823bfc71f0e950e1e3bf8386a24f0cf47c050efa13e43ea862c26f1ddd42fe1c985a6a1330a341ae46118c221582846c1f91bf54176174835aa0ab0cf41ae50438b121b4a7d7c5290e563ebc1864fbd80ae068a7aac16705a93d4e25f81190dfe018c2d481e889cb13943aa4eb38b121d32628c2790dc218cc1978c5085030a0413f87a49c773edc8408e3a986705f437187f5213e30cc8ce8e9385c603b434e8e8d85360b6a72bc115214e1e1c27090549c831b84198834f22161f6c2708fbc9c770cc46b9ca611a33138409f4cf1897e1bfa660ce5918323aba648cc910d4a1a8c5514c9195561a9c57f476b86da118425440918122025400f45438ed6150a646c8ab115e007a4c1c43d1305321637882a698eb115497b4c738a42420440984d914c1316e220853b0926125c20e8c3f89fa052a619c6e3097e1bdc3fa90d3213e304c08b82e70b52018c0c981e703d205f41794c31843638ea41cc6e3107130b625a90ee984f12fc8934ba585de2e92425c2e91095307e37490c498370d049164c1983ee4aa260ac4bf24e511ae256846a982712fc826477f86d21dfa417c11d105d30462cb8cf0981b144c6194819806e20623dec4c10f7914f60ac853c98130b4c950478b8a2a1e2a600c72520a52ffe150909897db03e45f64bf38de61bc439490950ec5102e213838d08150996092852b0e4a09925f6c505095a48025dcc36b06da154c2a584c317712fae360874697cb113c1fe4bdf8d5241725edc4c10a2228125e8c36b06de144c22683fa97770dac1b685530a96131c2298bb9878e0f2403a85de976b0a2c1b24b659ea63bf432e8f5488471934211488783a206323adc6350c7a25ea0d9c88716ca1d6c72081b319812e9e68c8d72974b0a4c2eb81e8971f113c5c7416f82de2f3410c8d1a97470c042804b9d8e4a1d2a5cdc437171d2e662128b8f86d60dbc9424b8188860dbc1b6924496cb221c66a8e5703523a3253fc36b06da49ea53ec1d322e5287e262847a909705f414281ea87c302941f0841c8e7f40a482f91530e7d1ef6288847a8f5317148f141758966212a03fc323143e14a4295807f135214945498be522ad01fe03f825f189101fe5c0807f23460c8c50f8b6521fe1ef4154852709e214a48298a7d0c7a30145cb8c9102ea19443d48657257529f6293852514fe29f25c0c07f143e1ef412f8b8f17ca468c15485270a5230b45f98b8102ea1ea43dc82830cae18cc3288c72971f0c8c292852b143e268425c91a316ca43fc3de87a509e21284248832520a6472c4d385af13492d9603f8a1f16ca1ef4479825f064614a4295835b064a2e3c5cc89a8971f455c5c74b99a3460aa4293852916da2ee45e181750f521ee414186570c66410a5c7d1a306460aa429385290a4a2a4c53e8b6d17722f0c0ba87a90f720a0c32b90be9717142447e4a77823a29da5b8d259233d29fe25c8a7f0a0e23f2277c7a710f22942272c4d309c2423a03fc3230f7a287c3d28b6504be149c29584e5015e01fc75981e289cb139412f832309de401c5e18b9904a22f7a277c25f24d213961918a1f234643fc05880c709ca2dc45b284ef17160bec1168e9307f52e2e12f8c49174e307a5bac38907f52dc612f8b6506ba23ca50fc25f143d2d963de88f305d2097c1918a1f0f491ef612f87bd180a2d940d98c488f7b097c3de8c4896c7309c5b1820b043230fa5b1cbeb04262ffa50fcc0518e2082c62448f3a5720c8c8d1805904be2f0c5e588f303f2084c5dd822d17b523ce5e18bcb04222db224fca25143e1a8c51342639892307c0fc8c7084bf13cc278825f211a098c24f88f3176a48ba24fc263093e23ce5d180b917a1127e1a9922e84c7098c12f832311e6127c12d8c19186248ba479c26304be47cc604449f983631a412a820503fe081c6088b8f180232140dd8c8884c7097c8d1832300b2098c1a9849f1922096c60f47ad8b3a06ec2bf921e893f) (ReplayFast.packedGroup 6 0x3e222dfc5cb0b7d4d760be82d48b7f16fc2b0533f87ba0222928c46124a14cd61028eb0a5fb4bf440f4f5582da3d5298dc43924c70f6420f524b8c561d32922c3d924a544862939120a4130e1423d46538a4e0f6421b8df10ca6186c30790e6a3c3008492551dfa35242b48ebc0ed25bd17767c285dca373149c6f890e6a29b1d7c3b0862f064a13440a184d509be14c48f0817aa1cf15847cd90e689a31e8c7db8801103e13428a2c447079d44f62219244a277031c062868ca0670e5c40e5001885a267608e8509133a14c27cac42d20653dce284920922992ade2158ade8d2b3e547b344e580860f221d2c6e32275099e95a8695023a099c55b8b090dc24c6c1338ab70d2a2c2437084e515f203d41d2851b0c3e4b7c7be4ab7874a146c54fc725225a4092272c695074a146c133935d153e13945528b0901e61b8488d90010d3a1c9489e8b0289cb1e34540881f09ca2ab254fca9f15c62a9458490ad01e61b8496f4a9f95022a7c8c091a88d2b3dcc13386950e022be234ac2670d2a3dcc3c688230fea434c55b932b22862bea55bc78d10423e4c28483a51ee61c7c25f8ab7228a03d48eb4f738dee4d748134bb98c56026490846958d2a1c0455bc26724ca2be234ac267074a1bdc34a8ab7089246a48568bb90d9a43dc8dc8f72a1ef002400d80fe956f04749318ae28d2b0e9438f826721ee1a5455b91dea00312fc079900102294c6e45a8b02a40f1c7c34a8bf29ee71bdc7b951df95c624444879157064a2fca8dcc51b089201d485683790d6e0f2c2e391b90ba5457e246882297e72fcc3b0506987b202a2819c42715e13dce17c8e1089cb42042724a09840637ba47dc69d10dd0aee834915f0695099e1d288fb05760474133832d266a0cb48ef8a09023a12ec71d90a701e62b5a504c32d23be047425d8e3b214e03b407a8ab1168523ee15d90f704ce0cb408e91571c7640848858cab063209b45048a9291e340cc98d8f730e890aee9b183a50576145447d83250e3e04743a4813f0d3a23c215dc11d21ee457490382bb2046291c565831904da28245464e3b8976148c37083311c764c9c429878709b6138499f86fe8a6b10b429a5001a00243c299fd00914c20e9c8e35207a50e0e9281ec6e1207a1bfc2699206a07b1b8481e53278976148c3708e3b066220144298787027e136437f9009264e1e8287bc6f721ed32ae9988ad0835332ac6ed81a91bcd457e3ee902922a5099e95a8266a04f0bcc7084ab18d9a437247dd027092a433a133d16b1562099c1d2832d0dee23ec8af826d24ae4c6403a933ea6cf047407990a684cf0e948b584bf156241f4196826704f2457a133c11d214e03b407a8267166d4d96330875898eb0a5463a48fb9c220be414a85d911f54cfe224933e9fc30c647f051258d9a44929b1c11d266d4d861898fe0956312fc558811d01ea2c5e19690a695632c5c8ae82bb15612c5e1d2916b18022c5a9afc71f22894d7660083a4a6b7194471b53598c460a3c11e53578a4e0f646f18df11f3614049aac0a91fd14d4e19c8142a6a31d7c5ff9094a2770ccc89d47d186661f443c843a580d60e9493292b5160d4d3601d8100874b4ad41d253498b0618b2908c17d050e08f21d2d34924ca01ac2918b0317c20e9421c844915de2b8c1c685b1184f12fc3719210874b49949a4806b1c620e945058af8874b2f845818523097e1b8c0b28ae30b620e946134a09823a28229a4d109089e047493284bf00d61b8c5058af902ca2b8c4138a21052a1e44287879f0f4240a48699349269a0462504c33314114d3e8d482d121594d3603180dca1d310e48745349811602649a4534b8d3a11fa9a4c135064201629a3c5b10b6e288a824c54f0c592ace8d590491565156e2ad862c9ef30e141fe4bdf9ef204f2285c50b17bd4d16224837907f9423e283908ea4fb0a2c1ad51f5896249f28f8c4bb23e130ce22780dc952f47d41fe406b986604740358a478652442a035c11d265e01ac1a2826d065a44245238a0904f22a5a504ca09027d2a5e54b83192045291e13c8275148d44de3e487130d5d205640a884885030a04523827b152d30ce8ae932f065201ac08e90230c4e442c18c87a104da2a441948345186644da8bfc03d010208a48bf81f2a2bb457440d534388720f829a0c44f07fd4cee0ca8de6a2230f6421c8400a10b144c225853a9fc309fc1a84b9380ea0372350c3811fc21a845c9804695ab421409f45378a6e191c21f84e909d6106c251875e9567142c888485789321402347c379098615cc03683c880d74cc499786e306524ad456784b710ae0d3c0358ac71ece1a3c40f406ba6624cbc95a8acf065212dc99d869d10ae0d3c371813b0a2e42b455988f900d62b521d2c3a5242101ae227826d04ea09c450b806b14b94cfe04c80dc80d7188c04c840101ba03641ee83d900d602b299ecfe90a010e0e1c18bdaa67721bc429885b1f6e27fc7b584d50a654ce62838532a66f0cb499ac2792215452e8a5885ca66711543465331862a408a997c31b20454ab62d985b114353ea699792ad159d0ec67d483b0a65f0aa495686a716751b2e36586b90ac1485e0509216a65b09c41a449d193a21bea995c5b11825437626090dca65305f417b457386da15ca993c3a709194c9607687bca61b456c98652938fbe0d3a29bc647087e)) (q (ReplayFast.packedGroup 6 0x3ade75b8de99bd2084c6f74eb78c0a030448140df81be3adaa1bcdcb1bae081c6e75435a86a282610c8a08a86b37dc0ff8e1a910f00dc4435433a866372c10b8deea86708141008dcea863155c36c542f9bea081470c542d9a1a38240fd8dfaa85718d471b502f8e2a40ba1eac04507a950a619492d2a84f46b425451558dda45528c2c6a30dc24612996c3192659509628c942388be1afc3a2ce011fb21d12a10c15d04cd507e1989156a5fb4bf43c6541d8d46400aa0dc32528331bb48e2541782b60ecaa0ac2471d41504e145941182aa0d6aa07c28b257949b6076940a90d31434936480d901a1384434540d86360d42a05c6c726d5502628680f50261501e2ed93fca80b05647c354038c7a104aa00d12921614ffe28c8500a5af146c96b5345823a0cc418d81350f263edc90a5293a1a64a4a86cc4cb21b11a3e9ff84fd09da11248d4934501ca4e44049868f22514ffe27e84ed08920df404b83fca7fb132c1e753fb882e194297bc58925ed36d62b38db49b1b049439583410619362e0ee85e0994336346c583ad19413b1e3708758998f3b1c1d68cc6992f00a464b4767833a30ec3b353f98a2e0de41fd5031a0621a0a9fbcf491d82095c75045238f4620043d08523071a02841c78410a62f0ce498b906484d709dc31a826aa7eb1a7486653f38d824742844d0890f194d968409364a7e3146486553efa1a646f29f6d161134d412619291c49ed341247b453eb82da05ac1885309a09226d27b4cf69136d412682489f30d52277a824c6a50d4e27827b4c6a3135d3d162a29048992332445888afd0d522aa2267d1bd01e60c543c38789102640a426d84cf026539ce7398f691e6e196479c4e739e763d043328f449cab0314059814a983339549558c191d59395672a8e7303fa392272ec4b3023a03e48534599898a14642cc4d9f8cee40c215ecd9f057a4c2215cc2b91cb90abe1578e669e27398c1598f12a1cb074c87252899c8e1d1a414c33d1051186630c9288a2c714348b153e98a3618ac7be50df862a142480b4e258ade086c71246bd8a2a1af23a7c71f0a2a4e643a5874f0d72437c99143a5a4720e929b6c50f06424db29f3c6d90e1d4f960818dba90070e3440153e38b2e19342a385dea7c33c7c77783531e5d4f7e3c69285103d406e1a0901aa7bb18845f545af896e16ba243c79f0f461f64400848708211af635e878aa7b70c6c88253d9a2f212548e753d780ca15829eac0f327a70c549e8c6e906560aea97dc6ed239d1af638f86ed25f61af43a253cf8dda1d7a818d0310e4e479a9e6c82b27971f8c84e53c98c661d5a2ccc7490e161c342cc915aa1173d1c73a82031d81215e225861f0a2a1d2c3a3908b09f6215a9e3c5150c422e729e2c61b0ac14f0e2bc870aa7830fdc24053bf8afa0e227e7c3ab06e51ab623483751f9e1ab2217c65b080e10ba9dec54f0bc14eee31183fe80bb06840cf805d09514ee633e8ffc9a3704743e84d0f878236ba5e6cbcd1a3608741038d0e9cc30cc44284daf8afa178a6d0c4530c75316e19f8828908f04840a542b78882316a158c67d0bc90ab6348884685570ac41558da1055a3982155c2b7055636ba158ce751b760ac478b53b799ce0eb479a470387260f32369c57b0e061b4a7e5c11d1f96467a9dac6e30fa14ece25b9040a763055c7d353afa05e43729d6c341024a47147c084a714ca054a9d5ce2306e54ea601b818f8afe063a9d3d3a71e12197c78153a78cc619847ab52f785a64bda9d2c04b1a73008c03445bb8ac6164c1d786650b7526b669c89ac9e3b049439590b714ca0c3278ac3d71afa04340a946a189861a82733cf151e3a0aac73353a38662047418d8ad482f71f34840817aa7430654135539f8c8e47a29cec2cf243d4e6e02b81bf00ed394e7298e65035e38f269cd39b1a72082c1068d409a734e6c69a82171a714e6e10c821b041e34c29ccc71f20e54e5e37482e6a72b03cc42853938a321c7c3a2539181ca03fa9c7c45f08c61b628dac32f10d94276193909c952b2a54179417b881e05ec24591b498b702ac62d815709d213b420e938d894a052a459c759116610429c5c81f210220ac3f18ff50dc20cac173875904960d3a751c335032a3a8a3afc72b0ebd36d61d683729b6308ac8fb4d9f9b6236d415c8d9ea713146435f90caa70f17e47f853858a1214ca9afc0f510a1173e35e935e89a3173c2e1872889071e8c26888010906103a792c6c3098a3c925decbbd05e5316e0ab8c5a9fb744e47ed455f8036157a39fc50f0e7d01460858050a0e320cc838430980520c229a4d34907f946e634583eb0d09463e35f90ac8d2f0b2434b86d88e5f124c8c7458787b21c9496a85868ca7168480245878c3e10dc39786530e9a161c8dc53838c46111c20053818b860e4c1e34d1989b6204a634c61b0d191d5e7db90811a321d5a5b3cb6718d14dfe1b7836b08054df638b873ca6eb0ce49ba537b919a2d729bcc46508c60a9a40ac8150d554dde37691650e12175c17853758e2e4dce702883b90ee028441d44d58f0e434c7db882309a94dc61cb841c9f2b3e5c3264ab7956e3e545724ab7885a2ada9b7c7a9050e07aa26ac8f709aa04fa402c6e910094db6304873ca6d71314859452f80ce14ba42bc58707f51cbe397864110ad4da6175835c90af149c1ec843710ae) (ReplayFast.packedGroup 6 0x24de45e894706d61464366848117b603b48368942917b4cec41190d30fea03dc4a29203128612dc91d894125fa1a7435288ef2752130c49b917d0dc6304c45e85a900424f2e1489220a7530dac07b894508fe4d2e076876ea67703dc4a292031036250a97ec0f7128a480c4a184b710dd48ee07b8945240648ec4a15281896e5072901d12d01ee25141b586e324064b7c5ed520381ee2514895ca0b1281420e0ec93a881ef420c4a080f71286132490188ef252a251ca028893207644ac72e40f7a106480c4778941095a03dc9405275a86a50da074c15501d1480e17590831282002c00e81010211420e1b58e01098a251c84182eb0d8e2f6c8b28943129244be25c923ea10744bc4a1836b1c02251c2629082a25f0dac005801d01fe1ef2841c50711de0dac005801d01fe4d2c8414a77867229da896c36b01da03d43de8940a2570cdc4a450fd89ee13c425450d5812e01cc06e4ca98e4a32a257bc63515ed37ae25f8dea8c2318743084dbf9e6a36fc0968d4ca1070c7c3c680f324051a5e2c48696a0bb02d41b250498446221a75bc1d5273938ee19e8bf29bd350bc6844db78ede435436448d191a20dac7004d478c42448a468c4c511a12f160798d96953b0b3c6a3818c9533188c3444a918f4a0cec548815507a24cea548c01702da049419d929895134a848c141e383c649d40f54a858522417253cc51b224103a6092872521c20cec0a7835f06160c3407492bc94e3420c3c649a7983e4f2c43c48f1852a175c34646bda8ae1af246bc7df21391ff639294248d7b4ad40ad86bd0ffa4d8c02c47fd8d7a0a0402c87fd28522a149988c0114b11ff602c82810d7a14543fe8a09099229e447888d7134e50a454548d7850214543fe849511ae433a478c2f314e11af614085150d7a36844cd46bda56a056c1408a8913521af454889a30e3e0e7c28a86f70dc643c42d888f110b63c9c7ff82f32286414c4cf46bd85024ad40ad8a891352221444085150d7a1ff450489a5092a267c37190cf2362235c4cb4a8980b22a2483e89a295132a24548c9a5089a1e2a544c6e321e2214c84091b494f350a454348f18e3e23c253ac3cf07960df42b94a719d6e040c6db46fd871a10a431886fd2255238607986e111c1269e62885151b42269c50486e114e2267c07a850d0e4a44b48974a71823a50a49938a70934f268c71d8a74902b21a453485711029238618a82ba870313f41fd428191c24ad41c089a711c20a040ad8a9900b237a431384c10a2229762a087a091c351641c0c38114ba2384548828114f20164179945c94f32384548828115321b8c1c08a5d23622a24471c159076523861c08a8114b90e061c0815702aa2a4402c812511c22a74395834114f2238c3719049153129e61c08155064e0162471c78d103e3fd487e48e189721e3441190d3023241b40769075151220ac3f1881f1fea1ba49c5832b272e0b8c54c834f035a0a6c36387a505da0b621c0c8e311c20e04219832514f22a443c6881f10563fd43f1946100b20d3c1a08a9d0dd24bf412593968703517c1c083b315210e061c0805909721e3440f882310563fd43fa90d30fc604640318327069e4124136827515321e943718c1303064b921c0d45f14f22a443c68381103d29e61d9945e870303f4284878d10461fd48698bc514f2130c1c0847f0d3a1b1c8128a98978b12e428e82a928162a643c786df0f4a00845e246df8dc6304c36f9008a8bf2a2495a945ea8c3238c470833b0865517e83a8a909f173e2c097545d862a3c7aa2dc1a90f4951664d3926515211d5e1288756a8ab48e49cb5049a8aa1bb482494550dda0a045489157239e269aa2aca9d05022a449f6c32b217b1ba43c692fd103e20ac7fa87e321790a0614090dd82b641fa140c05921ba0a047088157134e0474a2a92d3214e2a2425e85111b4229e2140d45905da515c6f493ed14120a02a2cca5d28ae269ca2a9452a8af055c95a50dd81da03cc07a8a5d15121b1c86e5455864a506454e94550672269aa2ac32528322a7483f8159065e0162a29c11d062a4082a28c513086a14faa27c0210f4951360818d9ca4e30474938544b934626942d8899aa29f11948a754498dde16f4388522b8dde1bac346922b0d15511e26292b8a88b1c847f25411852e5042976c29125d94e4e366939298d3172c634476b80260074087876aa887131438841b59d2a06d4743544188921002744c333287935d67448d7504aa3ab2a1fc52918764ae427b91e6a51312e48de48d19c021afc28c8cad11a103a60749288a87b143c18f93948b47067461d85a30ec905460a8814f094e13fc96243d1833a2f9c0cd855300060f42a1dc6e91a3550e638c8c290e8d3ade0798eb687ab30a41ea8188a6bf14349af4eb781ea29526f5c11d0f2923669d68d8c91af01641a18a091bd2433434e911511ae23643a74de9934e50a45444a0988ae15da2d5c5190e3e16aa267c38d099d21360008355076520de28b848086eb0dd41038e2086eb28246e58de906ea073c6f647ed906e1fa46da43759412372c30281f506ea37d48b9890286eb28246e581f506ea01040c482cd1bd90dd675b8ca51412372c0fa8fbf1be60eb40148de90c0a36544818fbf1be615b401e9259031237e4154846906ea1fb44268def0e6e1abc3488ded058237aa6dac0291b69))) (q (q (ReplayFast.packedGroup 6 0x2242469c90d11a622ba486c9091146119c08386f701ee002c2ac801d0aa620a40808f7f0c963712484c5132335234e505810689c32f44a0288c6820f041c28984e0912702846b344e189c2041c26488d2906b14941b784610a2a470a083c835020e138444e890912ea40ec48f890d064a244c39894291125244e81d891f12e2227408e831b2041243608384e1121250644ba4909820e242441a9175113924260838835113a13844498971023a499c47f905b0f3e40a48b1831d11bb4b5c46e48e786ea381a45eca6b0eb120d608384e101ee15642a98013106a21d448f833b207625d432a81a30c7a0cd475188c105de3c82444c15720b120d608384e1106a0dbc23088bd02ae222245ec36f08c241fc444c26520ce25c241ac10709c220d44ba88758a26055c7d14835a5f61382083c10709c11fe61958a508eeb0dac28b8a05205e1a523b5c631196d102639a915282f702849a94107820e10240bd88cd130222f428d903725ae2434473831d17d905ee083852d1282102407b937514fe02847e541078a5a2504204817b01ee147c45886e9020e1dac4518913089e22441c684b5084e36f463f915e8ed718c453891c0820f22c407b836b0016156400e8553115e2514700851b171e40dc32588a31112041c31880f91b8d1b5e1b5800b003a131428b8a050dae145c50f44098e5605ec07b836b0ab200642a9801323ce068c32780ad240610243399341018a1dac0508d688ed700642ac81f3110a0dd449d44098aa6156439591e70c9e05ec07b844f171e244c39591e70c5e506419280130aa6068c8ab88af13fa22420bdc0f70ab2154c0bd92fb0caa0dbc23082650eea1dac204893106760cd431e8e268ed71dac83644098e2e0cd45388e0482f715642a9883502f61bb432790b682f720d40aa852d12820dbc230826501ee15642a9864b081224c449a89250f1a12e438b842b02f510261b7846104ca1fe44848979085618c43c68f5d103e11243e69081127a102c26e905082f718c443a881f191e05ec20491c892131fe446fc9430f191fe6296894114fe1dac3fc919e906b4bec227836b24060554296894106de11841328775126a24c402c87170f1a0c84410902920be1cf4302934107f6022c28b812f01ea246a3cbc31b26f91dd697d836f08c2099425c878d1046434c08a80ed01ea03cc3b587752816419c4ac4775a0ce24223b5c0f30ed62432270c36b06de11843cb88a704ca25f4287883502ae05544b489290f1a0c6c410902920be1dd4227913509c21cf4302934107f6022c28b812f01ea254a3bac797114e20d40ab896902aa24a407b897708561dd413c86351e1e03447ae483581ee0dac41a920312ee1dd4a1548c786d60dbc226851307f920d63cb88a7106a231c95a8968918f00642ac81f311be004c2a981a306de118413281250a560dd4463893b9bee379412a823f1aca02cc70348c792fa11847f6872b225e25fa41ac0130aa6068c1b780f706d6002c00e8835089e2f941fe89530a2625a471884271276040495780f5118e06546c948358f2e229c00c855903e6237c009855303460dbc230826512fa03dc1b5854b12ee18b43ba86350c1209cc1ff8ea91dae3c2c22480bd04aa033c49d930319411e5ea1b836b00160dbc00e811d249225a422690590a260ecc7d284ab07fa254c080893b011603d441a94091b361e5c1d59034a26b14241b5920311be0c6489a813512a6022c5f2543781ee50dc4b494358a1250d42415437823a0dac1b7844d0a26056c1fe89290116026446f8319286e1e4ca2ccfb7090550de1b5940912a64c9409752498a124924a1acfb7103e23da924c0f709070474924413d890604f2a12c15b256944d628491349b8b4c0c07a8dc51b8e16c4318893ea83b1a8c4a54d8f8142363aa02c0990c592f961b5836f0a2e2f929ddc4c324a314641b5800b003a494423d53a982fa079a928d25114094cee1b5800b003a1ef45ed92518d9a03fa911cec11dde07f47a35203889e02649dd512d8d46246a895c1570765398622b81571f71200e31a8802979b132c17792228ed70dac07680f50ed6256a53fc427085624fc489897a92930cfca08494782de2f3215cce6705723c4a4a2c36b0016007400c8013112a380464649418a12143c28688929227115453f48ef85b623740be88c0917b0dac4ad8e011301224e1b589711c02252a36bc6c701fd03de45e852511de252407b894509921bb436b40f781ee224c4778949117a1cac34a85150a2244ac4a340f7897e03dc48988bd065244b496848ef917a49443c388ef128a44b43b748efa676224c45e9203128e145407b891306d638044a0903711de0c5407c850d1cc14cee45e9203128e145497e5251917a480c4a3851524a2224c97ec7250d2949467db80f7122648ee1989214a40703dc8338912a0c712cc18b850a9287207c8409062917b250c45e894301ee244c4a38f8f863624de193908880d7057403548bd86d641d4540906d128223bc07685191f1d1dae26286c708fd1b5e8e7876a8d2b14ac092925081ef03dc4a288bd128e24dc47786d70a2a14644a1869512811b5e07b88bd128e24dc36b8943150223ba36bc72506d6002c2ae801d0a961d2407f87bd0dad24de49b8941240643b491d5203926e250445e89470a2a480a91dc8bd2196251a901d0751285) (ReplayFast.packedGroup 6 0x1a4c3694423884601aa492c0371d6d244e1178a7c922308cc644490d8a2e3c92484cb8100d523ee0358fda91df1cac9a845879736161a46ec6e118e5234e25f924e918304a47d748b181324d6229ac4b50a69027603a809c915f15142a886ef0b8a510c36c48a383ae4e72449c041059a06223c1c8930f063892449c02b011d20ee73281b11c7920d628b92088f7b486478846ad8ae21ab23adc75b197a3a1c0dc8e948eb71d6c0d681af19b11d6e66681b11dc106d60da875b1ca506d60da8e3c8eb7069c0d58ee08df3151ca1846f58ade397a34fcd531eb6086c73c45319c6e38c432d8e348a070ecc2898fa516e90d2687984a7216d0b2e19d810781564bc207bc319069901ae07b810705960d2408382cb0a0614c408e806b0d3e24c437a942912b11bd625f836b0f7a03b458b469f820e0b2c281853100d60dac37c932f059501ae09d806b123d14c607b81070596140c34f811d0a620d244b890c112e9192e19c93728a6303dc08382cb0a061a7c325833d0dea047437b9039092a1b7429882a9069225848f087d111811bd637a83490e7350744b846f59a4a40944a5464b8cae1ce42ac86570aa6192c165813b01ee006400980ad0eb6363a353c717262d1a7e281890909c315642a584e08a0741f434f88290a060b2c13381068d3f140c2ac85530c960b2c09d80f70032004c056875b1125140e08382cb0a061a7c353883b114620d408d8f6b0f421fd437a8939097623ec9cc48a3906a046c99b483ba6c6258234fc69f0d4e258441a811b0a06041c4bd82cb0dea4c9c49c480ba5ae1af237acf7f12c11a7e2ac85530c96140c35382cb020e03dc34f863112ea113407b810705961a9c28185590aa6192c34f863112ea1bdc005801d17764c0c49f84290b624cec080895b01ea370234fc6f512ea3dfc37b93030d3e24fa37ac6e1066220ec96c45038d4e140c08380f7123e1bdc28f86e317764cec488891b097e0e3422c90c922851a9e16581070a061a9c8ae89248d4f0b2c08384b701ee10ac4ce4503820e0b2c28184b701ee4e14a2c881e8a0715642a988290c961a9c281815b12e91a9e0ad89608a07056c07b86311e920b2c6c780b901623c3c6ac821111b90d2605093b28597140c37a8349020e0b2c405891f106e252c07a800b003a040425f8c450dc6045434e86a70f0e434c47f8ff50fbe0c9c17382e3265a065414d88ee9017041c28186f506920b2c41b894b01ea0494392833b06160a6c62d89750dc212fc08a87871fea48da165c6f50a06041c4b882cb1416252a165c6f50a060d2440588a3020e0d2437b82ca9147140c37a834902aa202e4b8891f20ce202c4ba46f586921bd40ab92cc8dfb129c8e746f98dc6282c48d87bd23ae2f6a37ac3490dea055c87946f58692049441a852b020e1bdc37a84ab09821be40ab90e11ede24c448d8935064a461237cc34902ae041c37b83490a561bd426084c70956049441a80f71ede0c9437e8125106a419c37c46fd8a3e2564371893d1302116431e838d091a21cc763450386921bf428148918dc6204a37ec1550df91dd616382c909011bf619d92f101d20dac1b785590032152c1b080b305160a5c0f9862d01a6100a165c12521c2125c19d836b0ab2007400c8837059614c234ac297257911ee2348cf885971a54165847b01a6444c0f98fef24f90b2e16582d124fa4a6234ac36b0ab2006423f8a0501a6444c0f982c324f914c61b5800b003a03fc983847e8a0f03d480145038692041c07b85030a62141c49a88370f1a207c840863d0d29141e28181070a6220dc09280f70ab2154c37e89810636206c41587e3281a0d2c1928507092e130c7b78153127e195405d8427049e3d72283c81b106e260418d882120be141c3ba48378a324bf237ec1070dc220dc07b45318a06041c07b85310df21bf437088379036207c84087f88dfb03dc08385030a621be42ae86f70a961b442ac8553123624c435186550c7a3d9237cc95b1416260234ac6e122da1d6419789308a071be439586950a06041c25b853310561f8c29886fd10171cac28b86948dfb25649ed891a8df31cac34a8503020e12dc40585328a630dbc230826486931be40838349113a03dc37e8531115d1cfe31e916c8a63141c25b873f0a62208c3fa919d0d3a469c44a836b20da03b441b473f86d60dbc21284271122480c3c6888510420c845058895215a46a49fc869d01da181439f46fd9732227425b851f0dfa22c441488d302ba2244371881b17c20e348af46fd8016007437e88912776225408080f508aa370a37ecd8711391be61a4889d020e1bdc07b88a308561be44868891260616c487c881f1c661f34840815d0dfa20a4458490d8df203dc1a4889d114610ac469d3bb10be225237cc0f706922274451842b020e12dc45785070a62208c3fa86e3234e467487888950d3a42b44484349869222bc99d909711290d2637c888d06d6002c00e83490f7a2f6c07f831b05a23c7a1a4c6f9111a2254083831b0d4612c4398855d0dee152c36880190aa6004c437885d0fc602b40d18d91064e3aac12483488df3234c44a86f9267622ba37cc8d3112a13048bc88d3112a041c28780f711461ce437c88b08e7315642a9864f224d1be625f836b17b61a74288836f0dc21c5c8df887110e6417c3fa87390df218142d883fb088a)) (q (ReplayFast.packedGroup 6 0x19040e6803302aa396422182b703c60bc4354881d0c8e19bc61d8317012a0af445b8f131dd641dc3589090903b02ac92242bd85e20af47018dac8d5303fc713803b01ad02560b3809524d119063229032812b1c6401b8094862f06d43ad803724d10be65568aa5225e2aaa0f1c0ab0ce649120e6c033015630fc0f181cd0cee49120e6c4430d120734055844301ae063c0aa8e590c8a190473289430f4a401c6938e4f05f23b9418b418f807a063a18bc6450c8e05540558443056e39944a187a520d20164140819f11be09d418b41cd82aa032c05f9083135a08f417881cc83c730fc01980ab1cb20a540f18e270256420c0f0816d1b5a3c620f1cc3f0bae0a540198155056e1aa40b3816b03c6306411b88c911ca236c86380588d530a54055844301ae30fc2e68e590d52070404a92348d530a54055844301ae30fc2eb803302aa078c4a186a883c70a5405581e28d530a54055844301ae30fc2eb85a90066055472c82b707b202a404888e087331aa452a41e38c8e20741cc82f303c5250e0fa8c19010e401c20f48e180b2250c5408a93151e0cbc470494394ae297c52d832f12853c6605f812b135a08f44644e65851e02ac72c8443047a08dc05f816b1e32025218bc3171ae930fe019815508860adc89d86830d1a191c065828f052a3eec7328c3f128e1e9446f8f21062e0a040928e851c061d1a790cce71cea06dc7a148df83da295c52f88df05013b8618d9088841335147a382091d81399602c8947187f46941ff40338156110c7708645187e000c0048f211e3a0a5c14786730cee3eec0cf8e6500653b9681687469ccb3c8440c803d01a900ce01982f11cc900ce019927528b5399606a8037128e464c3d24c3f815639642218c3f1dca129473284fb09fa4b52790c0db0066036278ece59052a04ac06d40958156035c04a809100a24c3a78ccc3b03422072789ca171432419c5064eeb942a286450690f514213b9605591969dc302ac221841f103a13f49c64c3f8156007c0288c3f01510b2e0aa82ca9daf1c9466d90ca839b07343d24ec5a3ee4a7c3a34ebf92220ba403e4eb7809a164c9584eaf8256079a2d3c493092a169a742c725061d3a0e4bc8eef266a34da72cc36f1d05336e276830e92f325e476082111a5d090666d8ea504823a1266dc23f048e3b120e6ce6919b6073477181a71d2d393e7348cdba43a336a722d1e31c8a4c747774e459e3207e472d4cc186da0dbc20d806a983330646608e4503f2084c7274e459cb2081c7224cc198324aac10c8cc09d33075c8b946e78dce3a62756c29f1fbd3aae2ff86549d534a5c0c64ea38b82158274cca3325a6263274ac4bf26cd3a1e34485970d191c8628c87210d6e1d22741c36d1cca01aa696c5191739349e0b68bbb119125e60fd81f91a8925de4bb8d271a5a07ec4bc4d2d9a4e3afc1088d2c9a4f084c10a81fd1a4d39ae1248e829ccf117c9ff4e65888610726fbc3751bed397e05592529ca7040c9514e3d806e2f1c94f870a9c6714642404e318be619bc7fb4e27806a03fa702c5892469299e2a28a669bcb0cf41b04a05859e30a22efd03b067a177c7e986f30ec920f619e8e28905f144c29f47d98a36492a3cbc86b0f3604ba373c33313191b96686812d1b3917ae28b84c5140915ae19891a10dca1b9c24487170a42143c08e882f274648ec9a2879f20be1f643cb85eb0ad6085441e4dc5866a16ba6e1cf9310d12fce3958bf29b830a5c6194c5798ae1b7a6dec3d922a1366e869934b23e5364e8a586fe825307cc04381290a011e0e10d8782918323040f94d9189961bb48c34d8f89363e5c8684d8786760d7a6b4c50f22b1359e08a88d7a1a6235a4adc34112b50dce164921e805b15b401683729acb19dc33c83ce9a831614118888707d608c47e28fbf03a60f3a0bcc569036e05e269ac7791a7134c625480b917c5348e28d840099f313141c44cdd8a2e462266cc57f03a61782666c51b07f932de26583c8982b12cc60a42bf8d4a0afa535ca6b0bc932867778d85192f09247504c8f80064732644c62318e702642004c458bca3d0a536c00514d914be213852e8a1712cc285457b8afa15ec5024bed896a40025f0cfb7103e4e125edc15d1c412eee87b82aa974704e4750445d8b0a11725cdce991dca069c0d781ad1cd63cb466e803714f92e660819212970308546314b7589ea117c2738fc5077a1002230c16b08c611842fc85850ac12c5e58b8bb2919707940f5805780ae232a58bc12d18dd2a1e0a4815c94ff13d42014a7d83ae063a1e6c499091e0f341f683ce94e300dc082c45f08ca0b340824a698b2e29a2535c57d07911aa635486a5150d295652d86a314a929a623184610af248a250fc67313fb17cc327498188be11949a6497b891e48ba4bcc1f91a8125de4bb89791a46081c6984979843a082475649779a6a3abc1028eea8ebb15142a3864c8573128c3ae841a855f0abc7898e66855f0abc15c480786062e8a217c93d07561fac403842e92c3039c080495b824a48924acd08122d9252e5658171147925161a08f1c877705541dd45878a36161a4a1c4b72079141e25685068f2f143c3cb4941889243520a8c33f02a124fe2598a688b9f2e3c2e7493d8ada3f3a15ac22b1fb9037e15a80de9277018c64b4869896621a249cc03727351b4e0e58bf48d27) (q (ReplayFast.packedGroup 6 0x27749c58b43122f256c14d89169e2730546ef8b41093e2ce43718279064e37744e883190d3a4fa45414eeb983e2c02727c4291c5d2d066ef8b41168a393c8338b470636408c4ef8e6582ae4b348794e4f893e2ce25a0cddf1c9e2d0418d86e3265e419c4ee8b43064e3b948824e4f9bbe393c73286e318a242741938b491dcb1f6c770cff5166939969b189e093c70c6c811906713c5393e6ef831b1bbb12fc371909d04f20c9c3ed87df13a2364c7fa90d30b6616c417382e30ede40240cb80f11bb938ee24f8e27a0ce2cf26efc35b1bbe380e24f8af89bbf515c1ad8afd0dc612fc57d89bf023a0ccc7bd87d1214e1e8407887f521a6427c878919d20120b9c17181971bbb037c3e38db98ef601a26d6c0b91de936760dc904c9acb175c0be8fbc9a2309dc78445cb8c3a172c3464c1b983618f43198b2698374b245a14bb582b62ed246fc4fb09fa0c2a46ac2eb20f10d6e1ad92b502b60d6a0f1c4bd071a18c437481e28d53165c388435b893e235446f907d16761aa483e8b3b0c822cf438b86e906760cd43aa8873213e20c4519800105260d6a354c9db0d5245d459e48df91aa127c6888c1b02062b0407988df25662cea60dc49f11aa3444870849721c60cec59b8c1b167240ec1759171167a0d6c59d86e90e2e0cd4436887120be4db41458a829837127c46a8d11166e12fc60d8d87167a00045448a329a23127c59b849f11aa359424f89db11aa1aa459e8d111b722ce2688d271167923560aa849f11aa41f44ed811d167634448608b3c9a23276c08e903b067a40e46ce8d1091ab055424f8b371b5a2cf424f89db24e22ce46dc8103158203cc6dd831d063e235459d4db9893e36e49338b3a9b73127c35389da9b5b05546d64d1196762b0418f8d109b5b127c81d8b3910522cec4ed811d1bd62b0419e90391b3b333c36e87d1146529ae53583ce9acb040c9608ac09a4f3bbc1ab8f2e9a232ce408186d51f522b040798db8997b13ac27d83fc8073113c311920300721a3262bc60f2789303e34e93e881ef0c9c07b901d183d2b1e34e8d68955f0c5418d8ac694ef32bc51bc22d1c8928ae223931e93973f1445849afa4561c2a470c9bf04ce2bf2464c9df1192278a46ac34525ae43fc6ce483d889e23c22c6c50914ed127e41e89af0b1a127a45fc09311a9127e45f8f8f112a22fc25c878d247e238441190d30fea0494580872b1e2a127c57d941915fa1b8c609900921e247142d4806315c21254251918c893f1cac3c6882321a61fd409292fb15fa304c80485a900c6127c4c5c29511eb07a460781e6893f2bf4812849f05ee23d2470c32506823b8458048bf95fe1e3441587e3064e4cb484e834f05022d0413a8aaf147122563c6881f1f6e315c7bd8f8f137d163644a833b1316283c2c6461b8dc63d4a2c6c58d0f1a208c86987f5103e3fd425c861b13961b8c60988bf230610ec4708b42917f1e3441190d32012018c3fa8c130b521b8c19d88330a5a22fc5158155086611241be83ca93970cec0928b47146e1cac0ca8f1502aa379a30dc33b106640ec1758a3b032a05541e88dde8b1b0cec15491e1067620cc3c6882321a61fd465e90251826402434e85a90b1a06540dc89ca8b1b0cec4198a3b117e1cac6c68e3b275a186c0c3858d051a1a341f6823c997b31a419d8833168e254c3958d8d1c764eb40c388b098d30cec175941093170cec3c68823103e42047fa84b9247e262a4e5c155052e0f446ee498b9062307c19a8a39168200041498d9b26d22d1244ac78d103e3edc1548c57225e22547bd878d10461fd428484b913ba278c81d89df0dc6409441c8c130d3a262c2d480012795225665e878d1046207c7db8f7b1066434c44a89e3207647844ef91c517e63e044c5917d2012125425189cb00c611246b28c68997b0c9419e915713c5315e7bd89e0955f05f44584a0f82aa2a124d7c83d0f1a208c8699289158e26bc7c78aa2935f1e3441190d325121fd42848c5715864f7c564903b067a1cac5de8ac50dc643c441c8c13155e283c2d49265135e049478a92ec98af1e3441190d325121fd440f84b90a3a44bc564903b067a2ef456291c518ae304c804849509462abc2d48063228930fe942886291830cd4797483d907a230259ac2e311c30a6c4ad48c98dc23db2460c78d10561f8c83e88c911824274470878d103e3fd45a1901b12b62cfc52ac29b12871b8c48bc32705c523863c6881f1f6e189c41587e3213a2772460d07d1192146c48b891b1602238480d83411b1a2bf4812869d1efa4fa4312861314022514460849d220523863c6881f1f6e3dec4df48c98f1a207c9f69081183e2bea07bc27f01ed22de1938f22907b22dc28d88c9153e20f2464c78d103e420428d907d183e40dc54f8b3e916f20a446488b711bf0cec392812506164de413283db061a146c96b90cb1c063fc47ba48c995022b2245bc4b90f1a208c86988cd237a26ba41ed03710522d1a40ec33927911bf6319809e8d530ccc41e46418dfa43ca26bc4d711650c5e8b79050857b06ac65e41e3a3aa135c8e441cd8c6618d459a40958a264482019c4430156396401981cd012a0a540f18317103a19bc0558e5902560a5415e81e6862f0a540b58317017e344411a8d26862f0a54038866f24890af6320844320d2068a0f1c16700fa04ac06b40958156) (ReplayFast.packedGroup 6 0x133e063823c822b186408a846702060d141798108822b133c31b88d70a6e01ac39580f509661864a149115022a229434e878921a60c9c5ff90cd20521f7c99689f3134a0c6c1a39141025e09b44c8808b02fa08d422b81f11166280499148d78c6e03d425986192852045446b89ec8c6f18dc9ec84ce8c6f133c31b8a389477144c21a9188947303d42598619145e359c5ab4a2f863628b607a84b3142b0c9c26b499f851222ca267c3450c32133c1798467020603d46cb815d146a0d1430c8467099e040c17980f51b520d14233810305e6365c0ae872b068204946d98f15048e368a267c99f068203d4267861908ce3054286872b024a4fac50a90d70a6528564b4832709ae0c6c9458b50899f133c4cfc619064e119c60a80f525a241d44f344cf946a133a4c5c50d2286411449f4765819602dc97844cf824a0d04395898b0c32119c60a834514760bcc78a8a390eca0d244cf849509461b7405580bb016a2cb41e781e90eb628b451784cf142928e65238619068228e451dc12506821cac4c58619068a3c5451d8aaf148a0d244cf80b503d21d6c83a8a3e955f0bdc0ea88f4948f275c8e780ab0de63e7251dc341024a1cac1a2861913163c5451d82f711ea29141a480b5133d29161a08d8d148a3e7437991c4948b02ac88184a5123128ee0da81e5148a09e41938ede947304943958f15068a0bcc1208ee2946b190405c89d6940f366470a84691c3d267e4cf90b693c7165c3b48fd293c325e477749df80c202424c5c98b13bb0d047c0498b931602ac4ebd1cf133f0d04253910286230d0409283109317165c44acf9d1b19063e11b818f0471186644a925f0c3122ae05084272299186630c846702061bb41a291cf02ba4a8a30cc6190dda217e8e2832525a5186644a86ed279e473c323863f0c8601ac30c898b063627a44ec88ab2142217c6c8842713a518669e7864700d61cac37686c1206e186427692d511dd262e37691c5064a255e25980f509ad2556606864e92a71ca48f349518c4e1d7c753494f81f2415a4a6c0ab2635225697d8894923302ac874491581ea12cc286811508121e243028f9307fe0dc449f4409863603d4259850d022a44543c4902920be102439e4895912a2386264900a912b50a4291907513c9102e31a840a8ebf0c5418d89b68e9f0c5418d8ace8a4712cc07a8d6689af44fc08a438f8b5a135c1c7852313be1d7c1968953129e455c59c902326620c6c562874f16891d7e29184d7071e277c31387a710f225344a885ad0cae2d1c2b5907d1689148e1c7835b0a46057426b85ad04ce276c40d882b0fc62254193932d204a351c4cf452389ae0e3c2d6875f0a4522ce30e85cd0d191d7e29b83270ebe22cc99688c98e624f1c35e48b3897e1d7c1a7932d06963e0c136831b155e28e44f08b290d7a047431380a10dc605f43d08bdf0fea427c03192e518251d7e25f86570fb61f7c7db8ff50fea434c3138c1310de045480489d70dc61594078851f05ce065475b8457075e31fc36f45238a461cc49e386bd063209c41a887db0fbe3edc3fa862727ea2322291c3270dc6278c5a489e11c82027c1259454871f1d7c1a0872b071e16b426b85231672254c4a7878d1046434c9448937158a0c6c9458b448ebf0e3c2d684d70a462ce49f68b468a47148c9ec8b468a47419c85a8b44871f0494291872b06824fac2d6838f08b619048e786470c7e190c25386f100d628048819091017202ec835868c871f148c2d684d7071e0d043958125064e1b8c78a875f10363b8440f475f8dc60c9c59d831b22660d2c56087db0fbe3fd43fa90d305ce304c80481950b52018c4c58a328a47148c2d684d7071e16b419386e30ebe2cf440d8937204a421c53d906d103e0c6434e8ac904ea03b47fa8a8b14760b8c0be8e8c8ebf1b8c19384bf024a42f428d861f0b0e3df4592869d0ff2281c91945238b5a135c1c78e3b16762d244aa89570c0d0e3e73290b50dc60adc0ab84571f4a421424b8f6f232e0c9404d84bf0a462d245948b1b0a4218f43fc838d11660e3c4394523897e0c6c833834b16562c743ed87df0a3e0e3440987f521a62f4c67883af2011135e2d6835b15fa135c4df89150a460574470452386b612fc29b8aed09061b8c29b8aed231645e457084950a4618bc3af491586b626fc5808339242a1e9c43c91ab20fa2bfa26bc35b1c06135c9ec85ac89af0d6c57e8919122a2c0426b8af90c0f1e3441190d30fea207c8408ff50dc212fc19a90252512304c3b78a6105c62374348856501de1c742a144d78b5a42d41ad85ad16022bf457f8717024a1b8425f8157056e2bb431e83351f4a42145708497071a052c8e4809b09ad16b63038ddf0b5a2cfc25f8b411e2614544ee8b430dc22d0c29093b102ae0adc58c8b270ca2306c1c687f917ba471a4eec607168218dc78946079bbe16b459f8b411e26277408e87310dc63dac1949331148e1e8413887d1158609b43fa90d3213e1af451a8cf120120b9c0be86068b5b3c4c6ef8b410b5a3c6484e87db2102307c31b8b469e3316b46ef936313bd16b66ef8b410e6212fc37185ac8c6f049428a85250682433c7c0849509361bcc60686368b5b427413c83270fb61f7c98989d11fea1fd486982e319e21dbc06f86910b5a44da789cddf1e262cfc59b878d103e3edc7fa86e30c4e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1e762e48b3713b6486c59e45c98e3e1b047f240ad898a1b0c2e48708802303dc056881500221e72477c44f1911004600888ef22d60ca44ab943d12bd23be00b875f2156235e54089b8815b205407b879d015a45ac0088937063625ba3aad26d20d902b607b88150f3a004400b86c7098a408c18d88d716a9005e3aa89ea80230d1447793cf0c86191c48486ed0a52131422f815d26ee1acc36190950022005c00d80ad021e12a41ce904f18ea0bc2477c9090dda14a4262845f0d8e1c242e488ef0022006c08788fb1397191c9e7495fa2ea2b424abd331159d254619894528f3b03dc4af88150f3a45ac3ce87fd150226ca3cec79d0e9e408a3cec9e5136203cc4f4879d0d3a255c3cf87dd12a11e764d890ad139a12f413c879c92df4fb44fb495f81ee257c8b58f8f0ffa27ba4afc95f023a4cbc99b8b4c92bf205407b834502ba27a418d91a3098a117c4af82ed131a4ae40ca8de092bf27a418d8e0a92bb127c4ed93311581205607080f71029255e18d8d68929f42848e84815893e205499789da869b1314363940082c30cac0b0834c91cb191c8f344138d7e47aa1f0c45f121a145c15dcf9b27ad019637790d11f36019207bc87501ed05863ed87dd210240a420940f782c24fb4070816101ee239415d831506321d3c52b86bf27d10aee15d80f680670f8401942bb8dd20cac83382bb01da03cc23e8ace91cb03840b080f7098a1b1c472874511ad245685982cd11611d16363812508be14ac39285190e89235e18d88d7081215c48088a4091cb03dc374832b24da0aea07bc0f7093e4f5456040f7893e239459d907d0d822cdc9f480f71505239624f87511c4d22f602283ca8ae3175c17685710e1d22ce12a8ec0914b09547504867832a28f23fed3cd0f191c8e20e806a86ff0dfc23f416190ea0582071c72308fa1afc262845f028243dc071915b21a2166c38445238c562faa264c52b024a1ff20b0c0e102c2148c30f92fb09921afc3a34523a5f6132443388a52352148c83680f31f1e2b72291cad101e6148a452c0ed20da2d54568874f0a460c9c88f90ad158e1f72433d40b0d8e03b4856906d0a472d54590831b064e12f426b416181c2058428d852b203604943929423099112b6224938082c3038497d84c902c2049422f8517095a148a301c31506362b72291c0990ca2148c18d8b5516b607344338d588a4724dc3288b4f166218d47a44161824a132422f8517095a1b5c0b044ad8a5602ac21c891924c6167c7ca41618a560494264845f121a145c44488a508120584192908882c314ac09284c908be243428b8889114a12e4328840902c2001400b809307ba10cc20080d11e5e3d241278eee82c314ac09284c908be243428b8889081205840a98f6f016202ec20084fb0c05058626484c5021a042c29184ad02c122963288b5515262d3c59886350c123d8a444c5f70c59205624f8b3a9023026405183dd03de3e42291c0ed01e6502c41a890b003d132624f8b3c895b0b7c13f906d169d058654588e51526007c8c08834822b480c7d289ca81c3038426480e120ce0582070c4ad01c20454516831b068e2d749e3852316b110c619384308b2b055c1798d968b0f211c01944ad914a20442c388890959161e4528889102a3d9c40f908101c2045418a8adb06362b640928595183e161c56945958b2a2af2452c0e111122b3408a84c916a512b625680e109922e2c4da48899022205418d82a902c12056408832b12ad204608a80e120ea2d4a406c623089e0a3c45892030d0e17547e2427b8c4e407c13d4755a0ce27a22cac6e90ff115c637782891ac906660ca8a4281c3066492f80e082c314842598459222a450c374832b13161e1c3c490d310260d9c2b88ff521023e4c9cb81610b2a0b8a070c0e124fe0662399c0f51b75038607081150e6613244068907120a1d52406d0670e671ccc5aa8a8115b91cce18d8733129e2292399cad10e66418a070c1150552038451788b281c3419c83a896f12d60382204c31906360a020ccc115081206643c590610882194406880bb08ce483c08180f51b5635741288dc6833341d429181150812204440640e1865e1ba48a191150f0e1e24869898b1fea42047c98571272e0b8c0cc80e0902325744af87310ea9203683a8b4e813f1ba404f45958b2a0382355c3150632295a2f8c51b2149138e30287468827454c828429d886a3e220bac50d02e9038634884b30a42143422c88150d561c7442484130f8617c414e80e109c51d56290845909661ba48a1878710260cac7fa93970b2a445417186910f123e4c840850d099228e48284431a526450a0bac175101a21a209fc331090a04fc21891b488df204423745ef8dd214847d9905a899303e49e94409822a10242648a4506561ba42f79429228627bc3c382b72102294459945ef8dd2045452287550dfa17ba3aac6e906560adc0e688bc8bdf1ba419585210a1a116445488ad0966445488389570f0e1e2418a8ff52102204c7c9939705c61d543ac85950d2217bc40a44c98a462d6a204ca4520ce0454a1484c9111227c420486091352113404c8914948b0454516831b116641d446b4a398e3a205246bc9a7169922ce83a8b54914b255c83a832b15a11cce2048733222918de2ec93328c5318a48db434786320c6c35e427b84f60d1a30cc3271f05) (ReplayFast.packedGroup 6 0xc540d2804703ea2d541978c51169a18341448177062e1f6c4298787009e33c480488730b52018c84f929c862f3fd484082e704963b1a0bbc4bf062e12c47d58e5b0e3615a40bb8c930d5d005e49b801692bb3d245d18d84802f011c0709023002e1b8c13a9105064e38843ed8f2f1fea052414387fd05cd09d60088345008e038417b89a70636180c13a8895104603841938d9a84eb2d54520827512b9180e023860327da1d3a4d3c34500220bdc78f496f9f7e4d024b3c4690b5907960c981e492cb18847be496380d602ac72c842292bb0cbc1a787db210246ac7fa88311481255e227861f0d0d24fe38b936c832f065c17347e18e3e19044eb92b7146a04942098341061602c47d892a68b930a3c04c8c328b2b275c8e789dd1b1a02ac37981f10c9d0ee61a29026808f004409f804728520e3a023c3b9134e011a1dcc13f00220e3c3068046868f3e4c0f6c37111e9011e3f08047068e004409f85ad222a1a749cc4047808e04fc00887e10b5a27c488a869d068e1cc41dc87df27d207b2023c13f00221f842d68595068e1f8409f80110b5a0d1488a80470d3a1722023c15720b2125c8cb80a70e4a1454092897b07b6412c24792d5056e01ac39885251c160bdc5dc86bd02520dd47428e1b053e0b0c1608fd91fda007c09580468b2b04fc0088345020603d42ca47e1a0fa0d1a258c6e313a111be25886a308dd0d1e0088347027e0e3c0708c510c1b03848a1878721a642043ef804e868f0d1ca14893e868f255c1a387e1127e450c86987df1cca18324abc7e128ae27da1a3c7e1127e11640708957068e257429b8e6513b210c413a91431316147c4c9878706e218e4957838d13a525763f0813f13ee055c08a4957945a24fa3f0c31b0fc1254637189508fc324fc3f080e092a3452c37d47e18d4612c43f0493f802204fc1c74783a51a0c321a5c34b139e3db2356ca9d031100be01786ac870f0e1c9844533812614ca31bc2950c6d10be014842e80f301e43c145bb836216ea49eca7b01c10c46395831082f3009c0bc49018e5a301a47dc2c9245923d6286893e916f00a449e489590360382008c6f700212246321863f0c8e01ac2b0486fa3d218fc321939f00d640b22a1c48b0a851b7e25f86de8b331afc2cc4503889a140a3fcccc1206118e625f889087a305a41e843878dee3da2195c873009f414426c86e106561d641a78521097e3e0c3fc863904964e5c3e98ff51ffe1fcc4299009009e33c47b683a70aca0e1a088c0630221205668c87868ffb36141248eee8fc321bc42e87e322091b3e16283068c1b42744f741ed9fc21af2070c1ed01c200441c743838d9e0e0a2e4d3e9068d16ae14f80ea83db04fc0f640fd81fa20d204ac44d0a22117c1ec80952642049c45f8f791fd115ae22085768a67113c7e04413824a1cac1a093eb106e481a198c2431d8109fe600838e83db09fc008841303da0cc4a0f90c713690cc60f6841304fe0044566895113cd07b620993ed082609fc0708011071e07b432b896712c6279c19892150f4e21e42b5853316a1104e13f8413002227d48b58b528a671464299427f84fe14ac20981ed024a16ac3c6882321a61724944801127da2b6a2e4c72501c200441c7851908be1b347be860d0c4204a4186832521120c649f68a9a8b570384008838f0a32104c0f68b5327aa2b34299c6cd23dd09fe209827f00222d4c8338b50882717240f6841312120c9c84480e100220e3c18a831b0f3a30042d5441383da0c9c2e48509146a104c25c89fb0a65104e1a080e100220e3c484872b024a4fac9038f1504ea24dc18d84090826292c38ac3410e5604949f589091b1a256c0f781f1053e0a8409587148b5724042d5479da2ae27ca38ad3eb11ea173475145c9802217244f380e1071e408c008896512d207b418d85ab16a11726008896512d203841c781ed0682481c5a8831b06820c9c797453596a6279c8ba8b508827004418a831b15b107b620981ed0f1a20ac3f1881f1f6e0044313909d13d9104e0f6801116964d8c4f34329868222da0f6c32903da00443fe8a8115a50ca607080110b5a300413d81ed04ff00449f68f8f16b909ee8e789d713ba1bcc055889483db00445a581ed04f20c9c1a08e29068236b44eb41ed81c200442d68b5320ce4f545a88c01159902b637680ad0d6642549e741618e2a419209fc44d0aed03de03a82e080232384008813f0826004409f80f701c2127c0b083451582276c18a811d06522b541368ac102ba040c5e282f10bae47fa0b0c34527ba4fcc0f6849f0632276c519832904f504fe07b801101c217243ce88fb02c21c9413f847d0a1203b435f90df202e0c6409f93e914b104fe5c5811d027d09fe40a850908fa03b435f851921be405c18c874d0c56297a0b0c47d01da14d40b093d313650586392847d01da1afc28c93d302c20c643a6862b132d058623e80ed27a61afc0b0827f27d2265a29ac8150d7e26e44f8853527d226a229ad3610fc227fc29a918f13a923ee40a847d01da23ec40a8cab065211f407686bf12ae0c5418c93e914ad255e08e901709a6201247dc9b127a627aa40ac6bf0a3242a23cec95d0b9317243ce918108f91e7624f85c98b921e7440a832911f6047492b910a91f720541768329068a05741a18e0c902b11f407686c113d64f4418c93e91341)) (q (ReplayFast.packedGroup 6 0x31bc6dd87211e3e14649c48c8f254a32d417a92dd173a432c4f38f17050a279430a869d08e63bbc2d2919d0b363a844298f4305ba4d92195c111023e03cc392833b024a0c2c0238dbb0e4232d2194c2431b0905fe398880a823f0444008805902fe2a944d58011155a047c18cc1030e662a8a08fc4c900222aa4260851500224f1c08f417f80220444079817f13823c7c17984c927c90c5e319863d15e105fe28a80f30e4a3c7c17981778e9236ec35f8102822304440bb817f159e26c456883170042284418c88c0864f3e6c3c14317a4ee2b4214ec0ed01ea4dac1ad417f822205dc0bf89e9062e2d520bfc17f022205dc14e89a113d61c5c285835b08be13141458f1f05de263418c898d066a317495c8b9a86330c948f28873213e20c214ec29d062f0cec46043159e3e0b7e1ac8e20853b503c549417f822205dc0bf828993d227ac8d789e682ff05fca07828082ff05fc8d7940f151d05fe2878a9312e625d45a984bf0d4a0a2c19d817f05ea504a0bfc155067643844328433021a1b8c048817f24161d0213cd1df163d09c61ad81030e6505de86e8176832f18cc31e8aba82ef05dc0cb89b5136e26e4287941706b603d4237419781e605dca0b81030daa0e1c6e4417782b2238c729835a8223004418d8197138200445528b0716121c5c2858af90a1e05dc856869d0e7621ac3cd8fff215a1acc1bc890d0a2e131422f852b01e6004448f891d105a046c15d85c302221c0a0bbc011154a05dc58341e38852078a0bbc01115c609c425e8177161109c61c5838d12322bba0bbc5210dd205da0cbc01110ea271c4e480111356065c7bf89ba832f004492f89c3097a148438b80110dd21e548de84db0f0e420440991c10ed60e2c317829d137905de8de88150f2904d635280f31ad21e243b7411f954e15044398c1e821303cc3528a6281c3022c527408d8a1e4062027d08319cd011e5cc835a802300440708345008e005e09d942080230424027801704f2023444a88231056434c3f1811f026a0c6484e8011134504d649b808c823f05dc046c109009e0aa400b80e1097e011c4d0889711360c6413886e3064e441426b84311b2625443ed87dd01de15947fa9029032e0b8c348808d0d5e2d84424408d81e203bc18c850f01be1f1c3b6808d023e04d213cc109002e09e4193908906324fb44d4427982120d141a1804702ba005c4d082790632384a008c01122860e3c30f9392821304240928895234605dc41190d3103e3fd407086e3051105de00b8409126d04260278109002e2362084c12502120c641388351021209c4154817685131c9400b801122860c9c1c782e31cce0a6c043830e82ef038402386e30fbe1fd47b68cf10aca434c3ed8ff5063212fc16f9143064e05dc17180df0d221f2438986af20ce37745a741778cae038425f831905be03c43ef90d320121fd47b68cf10aca1f6c7fa8047064e0b9c0ca8eb7074e0ebc46e8a43052a113c781410981c2011c37191a3002e0044549832f20ce31443068281071e1c9473380871d0a0a6c1718ff5213e1f6c195404f8022013c0848177008e0d141dc4177912a207c7fa80e114aa256a084c04f15020384008834505e61b8c258404f82ee0a2402380e10212013c4d89105064e4c4a084c011068a0bcc1c781030211013e0278289002e038402384132632256c1a8829b0fb63fd44a1417782ee0a2600b80470d5509e6196832f13d509d60be828903cd005e18a8275002e0c5418b832701c21b8c194804700220d2c1c79429228610c43c382791fea2cd44f2434b8d9a4fa2194c71f06510c5e18a8275002e0c5407086e3064e03840238011069630041c7914308621e1c13c8317169d0d2e392832980221884892838f181e445218ac01706960ca418a834f112a20ac3f1882321a61fd440f8ff500220d1417980e1097e1b8c812909d064e413480491430c321a7449e82e70b52018c1c7826d032607a428c896514250d3e18a80e1008e004437183270c064c448b0834f1dca26c2301c3450fc20ee60ae83b88697038419483150dc600441a282f3002e0d2c258c0e1112a208c3fa8cf10b5220ac3f190d3103e3fd49f683272012186449e82e700c62864136925c8697038418a86e3097e011c0088ad1065e31443068acb071e14644b2869d233a12c418b8852865300441a2831b85e63c7a0bbc177034a038437180e1097e011c88283270fb61f7c989834b09ae3fd484087f521a62b4407882e7183e413480488dd0aca0e9c75b4177926e011c0709105064e1f6c9898ff515a220c45084017802e05dc13ac327112a208c86980e12012018c25f87f5209a16a4371881f1fea00441a2893d05ce366c136819327520bda00bc177002e225440f8ff51f6e03843718627126e245c3af4177802e013c0708047002205dc18d82750652180c5a6827b04f245844f44603868a180c0ae826713d1180e3958341024a3c5438a4329808e09b4144916104f627a213ac327068a0bdc5208d9b0fbe18620bbc017009e0384008817702fa1b8c25f9105064e1f6c1a584d71fea3a4a0bbc34505ee44141938d9b0fbd013e023874f01c212fc0089023009e03cc50a404f868a0bcc19489b0802f038413a80170c061b8c0be804f01c2225441187f51eda1a7440f8ff520da03b419390fb05b5013e070831b0dc6) (ReplayFast.packedGroup 6 0x443138d451d423d1c73a821b1c4a1e943d7877b0516289440a88051057013469c481580220e7c9a38c44901711e43138d451e8e202c73a828f12dd202e10d828f0f4920161dc8ce68ff715fc3a7904927ed167e0438651200a29942cf47e7831606242a392968fcb13ac7eb47e389da47ea389c7470d8250e2313c6270e263a823f0c01114451f7e0088b028c4f1afc75086271e911f761a982eb25c11f6e2bf8fd48f8f1afc893459f8b3e1072397c72f280d1e6e3cd8f1a8f871f0c3e347c98d6a22423e3cf33075e337a3e1c3a90756338a3c4c7891e7d1e6e3cd8e908f071e0c79c479b8356398a3cbc19d03361514001818c8f2b360c677821b1ad51e4e0cd819d001a31923c4ce7104063af23c1cebb040639ba3bfc5ff23b11db6006800500ed1dae66e8fc48ebf1acc806474f8afe3f4a3a0c8af0e151cee5838aa5252a2be2399c52b284d1c863908d71047e35ba390c2431cd51a662cb857f0bc5185634c90fc86ef2c5c5be436798d6317c2348bb086a315bc41f86f482c702c41b240df82d63e6a024c5f30ce6089c09487250e561d7431640298ac61afc76081630bda1c8473a803d045e00a40d2925903123efc7a58f3506ce012467392911d42164c1bb4049834a3efc79a8db51e3e1f9c44982c10f8636ec06f8f1680531afc760802919ce4a4475082550c2900a63908e75045e0d4403185a10376067c7df80491e6a4edc6da80290fe21df403447218d7e3b042f682030c16339c948835186a23a82389cec104aa02cc6c2460b8ac605e43d787b10fde21046da860b1e6a19941f68f3c8e07088c2ff8ea88d870e7c69a43518d7e3b0427783508d7f17fc35546b784c2361472393f68d5f2f9c6c243779e3e224c16083771b75189e05986268d57089492d43779e2e0ddc348926a8d4b071c5fa462784c2361230cc0b51c4118560578d84886308a480343c3878610c2301c24b1e92299426d456787ee244479a81a500520eac3018f430cd6159c75b8ea10c1b06f478f46039d323c7a2cdc1c117e9142e123850a8b1f1f946c24557847e3b02285c8071e5d13262648ec089df02e471044db84923612218c6750861135e05d8e20899308fc75044b18cca3cf223ac6590b1d11ce2c28231110d11be0668e208863165c0ec87fa88270e1c79e4409816238821dcc0cb1c410e9e1288f488717096c7a4438781a23882073c0e71d810d4612a8d848687105c7ce432fa4ae288413b8b02863309847a44309a76e3d0a156c5150efd09c63288f4902e718cc31a8b30809f06bc0d381ad1e86013c73a413781723612081c2011a8903fe11f8243048a2572073c2451e91011e67b8d0508d2342a01dc5490aae18b2018c04703ea02343988c7118de03fc0b9810314da323c87b84670a3204fc47f8137007622fc762939101ce39d478b8b9d07ee3fb479a874300620ab47a5417381fe02346dd80f502e604fc5688dbb01ea05cc09f8011154a41f4565847d159a1b8471081550dfa26c20b9c01104e22a8a07fc08d008e03cc6dd810314da146409b803b01fe4e4407392a8826f07d46a281372576184c73a820103e63b0209bc1f51e8e1d1c10d832e826b0dd470d4111841a373a046c047011a04441389417026a3bbc430808d022209c4a0b8695023d04d65678ad103ea0a5c56586330c123d247a3875d1fd504460468011154a04fc18c408d98de31c402381f501e636ec08183a7026e05cc04681111dde0e2c73a8caf041e00ec7a38517121a4e44444411194da040c6378c7103ea0a4418480ff272206240738e751d0205c44a586c308ea29043048342811b05cc09b804701e636ec1d3808d1dde0d4495e8135022227a209ac0f31b7607d409a871716960e1c3048e7525763d1a046c137008e03cc6dd83a714da07d4148830901fe062407383b91cea023478b43b981fe0554432430983ea00ec02083b91a8905ce09b804701e636ec0818657052e3bbc1c58e75195e05cc1078f470a2e113c1fb83e91e7a388479a8d150612339a1c5ca6d03ea4aec68b81f324450d4609b804701e636ec1d381f516a62d541a886a502aa3d2c1c58c09007632ba1dcce75043608047a387c51d8104de02380f31b760e9c0818c6f18e207d40088b071612143c8d78717160a0ee4581860926da3d1c43592bb0f3639d428b890d0c5a22242fc811b1d82080409b43b9802203cc6dd83b914da07d414a85d71dde3d0c78f84091cea391410787c51e8d10268d281d5255e4edc57143b983ea28840b88e7511263c7a1d3c13f02050e2e43280fe85671c5c61f936c811b0acc0b88a41131a290c08e808c870f143c107820d0f2e1cf21a8cb5313d637ac5aa408d811a20b208fc11f13610d3e392833b10ca438483884970d6e05021a5c43907b24d548904345867213bc0bd434391123d1a197cc091ce905de80a9012808f011c0bb832d866605fa18dc33926bd05de023817700220c6c8ba811101da03cc07a8aab065711f45514177808e00445848aad01e60cac5898e89162a145439281768657004496d8aac85bb4b5c08f417f9e3e472c797411f92be2b3a088c11d01c646cc3c9915281c70cdc402408da22e0232023c111023e05fc02389b10a5623fc13885191e3e2a5470086bf195a038c3a440478222047c0bf832b134227ac44e889901e61ba43928c71008e))) (q (q (ReplayFast.packedGroup 6 0xba40108d2d0346483474040ff80a600940148eef1e9209442c7407b81ce39d40298029004a03fc2d08057200a04e44eb8bda80af06947a38eef041e15bc008865700ae01ea07fc053002239d47a38eef041e016411e8f4904a20f12073c0531dde009461d8f4904a21aba03dc02f19cd014e73a80531e8e00a403d86bf1a8a00940e28ce7034a039a03dc291004a071c7a18f471e9219642f481a500520a5409b8f490cb200441128087016603246c28f3d083e101c5784053804a30ec18a805280bf086c6a240539e9200940148e751e8e01ec0298f471e9217a40088a2300be1a0c07f8059044a04de6188d4481ff086c0648d4480bf3d2400888430fae1a046c2805f1e7a10842038a1c80f7009478f86d317563c82014cf47004a01ec01481371dde199c2cd8f4280a719645fa8f42805301ec7a3802500523bbc3338f4306623f9c6c240299cea01ec7a3802500a606940e381c51e86339c32c8f4900523514073c1a7033d01ee7608011004a03fc07381a502c606ec0df81bd1dde488c6738365066236140588d4500f6008c1418bfb0f71058e0738f471d8217b40128e750406058c77782451e920cc40cfc1391b09058e0d281c506a2339a09bc31501ff004401280e701fe06ec911805906620f1411c40ff81ce3d1c76085ed0022009473a820300b208ec11b81c7038a3d0c3058ce681cf3b0401280531dde039c778832881cf014c0738eee80a7009461d8ec11e92388412d8136805b15142a38cfd033d009601281a51e8e3a8407f846f1dde11e40b18d45005a3d0c2b18667049236141e08053073d00b67a38eef1a8a085400881a5049236141e081d903ae339c1ae824b1e92165c2ff833d200a195432b85d90cea0a0c79e876b0f763cd43f583ab00590f06777823d0811058e7778ea102c609246c284131dde3a8438281e682c73bbc7a381630cae19743348f491e7a165c1a187fc83c307d40f941639dde06941248d8502c639d41e08ce703c241720b1c1d702c511e623784c91ddd11be07f829100490f8e28d8b9c87873a84136825384a64f8207fc0111d423d1c01281a501fe3d0c2b1846f1dde199c1e18d45042a016411e8239073e075478f439f98e231bc67380231d6e0e7c9db83af1f8a3cf428b83e30a150f0e1e1846f1dde1c1475043c381fe11bc7778ea1004a079c1e182290c0511be012846f03b63c7a237c02519ce11bc0e78f1e88df189c6a280ff1e863a847a38025034a39d471287b1102e069c2dd8d85017a3cf2198c3311ddd104e114840994ca01da07fc01101fe3bbc7a384091a8a08540128059047a075c78f440981fe3bbc7508249078b10246c243c38aae3bba1e0c56f041e004401741a79c4a1ebc3c2821b004e4afa07fc02503ba3c7a029c1d520b9013e75d8d771a7d00ae38f92e2804b00ac7508053004a3d0c02785e31ddd013e77781af1e8e199c46280111446230c2b18ce7009e03fc3d2824b1e92069c6a28239004617fc1248eb71b0a0ebc9db8f3d0b164fec5009038834f06bc0d340ff9dde3d1c0fa9223042a351491890ba809f339c7a385631dde199c0088e75041e00be01388ce804b00ac75080531dde3d1c008802f01fe0094673804f21060f0451182eb20ba136a1e0c6690cba3cf41e18f48809f00946738f471dde11bc029802f0f4a1c1411e402580a63bbc0178f47009e009479e824b1e921f6c1cf83bd1e6a0f046a2882b1c4600b21e0c46f005e069e23c87a4804b0134017846f002219a451e824b05063d243dd87db0ef21b0c1cf8069004a3e2c3c6404f9e8e3bbc237802f0f4a39d411b804f0dea0e7c3d787ef04963d242cb8fd50afa3cd445b8f3d0686136a07fcf471dde11bc01787a50bca03fc67392ef078202641ff40ff8bca0e7c7a38eef08de00bc027874f00ef092c7a4404f809a3d1c73a80270dea36e43d7402f834e06b40278e7519ce3c7c154857f124a4be41608f4b1b763c5c34880770dee12c41cf83c1005e3cd203bcdbb1e9617941e083c51e6a11fc4b340539dde3d1c32b84130dee014c7a186850b26158c0d782490b72361440b87c11dde06bc00880ff1d8229940fa828280a73bbc7a380110baa11bc25887a50c32339c383823d006e09246c2805300ed1c1e7778705815e136a30cc5d5096211bc32b824b1e9219d479e82830f761eac3f586f5116e39d479a8fc51f921b1c9b582cd1e3d12c66388c6f034e06b473a8ce71e3e00dc383870500ee01547e84413a3fa3bbc7a38011082612c467385e3849218646c244b188de1e9432b804d04963d2414187bb0f561bd473a86990d86351423cc2290aad11be0fa8215041e35148b98e7488273bbc0d381ad009e39d46738f1f059a15fc4928dbb1e9611bc7438d0f0bc63cd41e2846908fe0e3a1c0c7211ae9023e01b921e80f313b41c0402b8c4e3d1c7508d4508f2023c405802b1cea01e41458fbf070e0ffa03ccf47005639d40088a23144201e40fa82231d8201ec12a8d85016e339c011841317f61dda03cc0590e261824513402b8022086c0158e250f4a1ebc145877b144628842098ce7016e01e46c24413809a01a42168412811f11e400886271a8a3a847a3880b100a0c54511808f19ce1fec06784b11e85023e0118011144a205441587770f021fa40168f351f7e07d41118ec100f6023a402c80b08f2) (ReplayFast.packedGroup 6 0x30041ad92610a0d07360e6826d257907360e681551c120a2c20a419b97ce066c0869102882b0a445484413864238820e6c15505960cec95e86510eca00941908e37039a31021d0c45901ea23d440983a1022510261ec8439222202a445f44078c460264202c44f0fc50fbe008891e878b00444e443c3889e1a2434585bd18ad0e9e00889c08717004458a4387802224bc495860686ff0bb43629240866305b40b58310865341d424f4319832609d2173c44f15310a0e1ba8e3484a327bc99589d2849f130c1bf424b894612545354177823a05da121c0671062495408c423f80222c42113c01115e908960088b0c83cf00444e341c3892a40e20dec4b301ea044a0dcc011137d06b600889ba82f322fc1ff4169a48e23d2073c31715ed01de906864e80e3111442c40498dc60b9a017c64b15e5009e4318959137a18f44e44025805e13bc024802f00ae0a6467380711e7a01dc7a183af005e36140258049004a07d41188e751e4205e45d7802680ef00bc0248057053200946c282271d822fd44524071870e00ba024c04909de00ba024c02f00923a840e18f1e8093361418c8d85005e015c012804904aa3b0411386bf0b3e03544eb815c80933614017802518e231bc13080491e9100be0178eef00ae339c008807100ee3a847788f4901ce3d0c0dc8661144501de038802f1dde015c6738011035a288c03b8f430cd6135c79e407780ae00440178ce71dde06b445c8a21144622ec03880250af2135c79e824b08563d2450e85f30b2e30441ec856104a2434411f8e3107e60ca4760402f80e206947778ce70022009403b8f3d01ce3d0c335816903ce01dc79e8eef01ce3d0c33581a519ce004411281bd1cea3914017422581ce01dc79e8eef1e8619ac02b801119ce0ebc57283cb06e22c0c012872f062a0fdc1bc89790b5a0164235862b1619079e01280e700ee3cf477780570022339c0388ea103ce092c7a4841300b208fc1158ec081cf01c47f380711dde015c75082471e5e2a1c710407789ae01c66c28eef074e361401287fd1d4201c4198822d01ad01c60128eef18de0cc43299199082a093479783ef0449015e02b829700ae01c46388c6f004a01dc0e58ec101ce210c1e28e751e4202cc1458d4504021e92073c02518de31c4038805700ee072c0738ec0839717e4113802d0c5a146c07f40e79b0a0e2c03b8c3b00e101de148805799ce0094777805700ee06e47a1866f1e92093c0bf407780ee01c4357807700ae3bbc0388ce701ce0e9a09cc22b1f7d039e025865700220094338866f1e7a3d0c1d780270ef61efc141824303ea1014760407782723d2403b81a500ae195c7778ce70022009407381cb1e8504e603b813900e101de02b8eef00e2339c6c283a71b0a3bbc03b8f43034a195c00880250ce23cf41d783c31d8208b46a293a50ef61efc14181f508090f0e6c282431ddd01de012866f00ed094e0aa898f00bb12e4820405780e2017467380571e863bbc01281391e9219840dc8011039709147608169a70e05a40fa802f1ce901767778d85074e3bbc6c28071004a17cc2d0824d082e193202bc0710b3a017402b8fcd01cf01c40e081cb2601015e7a480571b0901de02b8f4880bb009402e81cb06ba0cf47184071804a3a8403880770ce60f0a03bcea11dde01dc7508ce700e23bbc1298f43035a195c0268011004a19c479e83af049236140738283047e1eec7608779045a1062129c0250cde01da038cea1004a01c412983c38d6e3d22129c26d004a0f0c72382531d810f0e13680251b0a101c12a825d1d82349c11680d480e33a8477780771d4201c43fe8ce71dde06b40268011004a0f0c7a180e708123cf433583af05063bcc0134409848e105c9fd40e783ea299472280e712f10f0e01285790bbe38c2013c0251a7201a46a28027122239d2038c40900e2009472383c31d81106669c8d4480e310240d28ce71d42013400880251dde01c479e824b1e92104c20c8f4303ce19ac1d780e70506351469a87ba88333bbc0128e31048e105e19e8f2e88273bbc01281f514ca39142b3897880e3009422e8eef08123a84209807100ee00942f9841700d64fec500872b0ec20c940bf44139dde009403b85f3082e4762204cea11b0a328414284090826097412a8f2f1d820cf42cf441386323612204cd851d420c647508ca11b0a101e6388c6f004a01261f7804911650f5e2bc85970bba287a1e2c1bb04621e5a101c7c3040505a6115938680bb1f5c009859d1ffa15e42f084cb02d217cc53491dd21a201721e0c5f904561614754439f9ae208046b541c5838a32521a8c49309463742194c4630e4e08943b0431580222c2a15cc011160909462f985970ee2193c20c8cb6844b14a440342039e6e33841d68f30838b330c1008cb2805f15a401741bf802224720d3c10b108d067e1b6836f0e4503fe2fc80fe82c717e4754413797de30941068b7c81ff1c9409440e780fa4934488407b88360ae41cb923c80b71ac4a2240538b024f0a014d4331a05009602980250c1a009461d802500a600a47a486af1f86015e1288eee80a700a4012805301ce01ec02d85a100ae4014202833d0e5640e463b835d07ae00840078c8f190a0aaa02bc0571ce9016e03d80e700a63bbc01480251e9203fc947824f04a23cbc6c282fb00b602c41b292ff05de)) (q (ReplayFast.packedGroup 6 0x820afd3f1000105060af8fdf02810a360ca83331d49061e146833d0e5624243b391c5224e20cc7568361094e128c37986f1112218440c3823d016202fc4ef432b88f2130c95c4329823a0ca2161c4c305d60ba42ef85450af60cac16191128657177c7fd824e86530ccc8474319858e42ca17cc423017607aa179c3fb045a0ff2078c44f01320c8c93988b10c46480c5f280f102fa1a3474383791b5d0b6e47e8a9a859748fc4f8427da09e17544d7426fa1024792123c5b31a2107ae2a985590c9a33020e6d2ad268e2b920a8c16d22d1053e32c8f00829b1bbc8c841198c36064c02440bda3b6175c1498fbd0b12064471e800303462e9203bd22705010196540806500ee004408c8aa9017a1e3441187f521a6402460980630b520bcc1a081250e56004451a8f150eb607a45064119a5f602f203bc065017a0cfca0c811902aa053462d852b024a0d2487982cb092e127403b847482330cfca0c8155029a316c3958909052e25248e992c502a24b1c17a8bbd0de2028c6be81410abe410c3498eae80ef145c7cb8077028102f625c878d1046434c8de8065017a12e43c6882321a604640a7801111da23a40e68607155107360e6906c829f2a0403280bd0a5a004417c40bd9502019405e878d1046434c4108f9302aa00cc035907d0676438424b814f03d62b6c56e890b221e1dbc219835b01da20d20f5c4b9247e2b6448389050c0d053e0aa90e1093a125c19d82970a560d8c7148e0905de4ae41238de68067110c0a784a5021600ca0a7c0ab2096161a05ec4b9017a01943c6882321a604649ef814e839b004407680f50655053e00891bd154d046600891bd155902f60aa8065024a0cec165814f017a04620cbc6e9066a500a08cc4b90ca21e3471b882321a646f408c40bd897219440aa878d103e208c9f780bc8233065c56b40bd813601ac3e6928512162afc21986350856103c717838d017a250455a4113851e242431180992406113c3468e8724e648446d7837b06822fca078c4c50d8e117c20382e7121a145c48a84171f2e411a032c0650f1a208c86980f11802450c1c740f18226148c032c065039a07ac51a92fb0cae044c6c681f112b60a8414d872b024a0d0478a801106621e3441190d30fea207c7fa84b90a3a1c5448482f702322894609876f2012366c37190250aca03c41728419048e308436f41198232018c033875b0b5216fc8268ae683d7044c2ca806583d60734032878d1046434c3fa881f1fea12e4089801104fa2c4c371902518261dbc804869d0b5203b4031827f053610ec1728319145107ae0e680650f1a208c86987f50022450c1c7827d16262c3c995816515d5019608982db0f1a207c7fa81cd0022258c0f586c7098a15c4137893300c909be25c8831247e289a0f5c28f0f1a208c869881f1fea12e4008826f106248fc51381eb15fd0b6e25c8113039a004416d8329126648fc496432992c6019216dc78d103e420425c81cd002209bc91f8c1f161909be00890751601019626286c708be0494295881126d6243428b80fd04de44a4032839b0e6509fe16d932905b107ae2eb82ed02fa03d48bb81ea82272364089426f8d8e117c28b890d00ca240415d411384de044c00881cd00b20ca413f91ed0a0d0ca63c6882321a61fd440f851d0022450c1c7827d162a2c4c19086e318da477c36f8aea84fb12e413e912f070d09f691f823e84df1d5419441f384de4e82089c1f30226135a0f9c8d904f9044e264901b0e8a1b040f982ed039a147400884b90f1a207c41088231f26434c26d8b0f15f61ba407a88f502260e841b880631f322b9226dc78d104a211441190d310423e4c25c86c105da004402c93df160209cc07a88f502260dc40318f9915d610b41d684e30cd9132697d827d89720734008827d161e48fc586427d839a07cc008805909920c8413e44c98022016429680251c4202d403a80cd019602fc79e89e1156e167c93141f383e6132426bc78d1046434c60091430b5913260f9901b039a00443c6881f1fea13243c6882321a6207c84081f320361d140e6801122863baa264cb0f1062288a126c71f20a507ce0f98011039a0934586834104fb4f7c58a424d839a0a6425c81f30022016419093391042417c264834104f907ce00881cd00b20a6412684d7161a289c13982f703360654745833503e62c5226bc24d039a0a6425c801100b20c8499c882120be132413e81f305ed09360e68299002201641268b0d144e09cc0cd9146849b073400880590532093213ecb0f145209f477741f38dda42dc4a28d8d0bfe440c80381f3094a001448c8f9d0a8a3d140c689ac849b14b41908f2f004a3bbc71080b5049a3612264c321002224fc8628a2289630a3495e44ad832a0cd475241cd8d2a073223fc95b20aa40e416282c3092a42ca23cd009182611bc0d88e8e88eb41d41ad446f9b3a402216fc2df1ddd07360e6846f0f1a208c869833f02aa50648a185ad1066363416590f303de01ac24b80fd235911ae3c684b90dc6409434e846a88df23640e6446b90461fd460985a92441073629681cc81cf195c073445d8b8a1d02028c19f00a10b9e14782e6888b158c23a4421899612b20dcc35b0371106e375875e86d30da42a140658936019220cc1b11d6d105e2508d8e822b0ecc08a4039851e00e20e6c1cd082b) (q (ReplayFast.packedGroup 6 0xa2c04c92730002061c0be926f046a185c0f782a105ae1a74363830a830f056c1918187048e117c26292b9051a056c0008386848f0d6c380824686570b2c08f875508e90a860be82a1053e04ac9b742cb88d60cc40ad82cb02be0cac5a6921b13d10cae0ad840702bd0b2e23584b90f1a208c86982cb237a119a165c46b065649943c6881f210212e460f82ca81ef0de422480f688d740ec08f4467882e2b72161c9f706660b0a210c3790841101e0d9871713624c5c565437b8d8e17aa195d26511ad0b0e8ab89f684ef13549444247858606f6146898c82b306f490a411f823e06d4145800102b20d6ca0b853506ba12e4192840f2172455c4fa4159823e06d42338475074614d208fc3a3051600040da835d064a047c145800102b2091c371827708d627a213bc11d22ae2d3445a8b54848f0a2c0008247023211ac4f54247880e48520acc00102b2091c0c391571325091e25f837b22ae0cac123415982b2061c2d783291329056625f828b00023b8c13b85af22ea056213bc277169e0ca44f844798666101c3c843a380022ed208fc28b00020d741b2815b08f206d4192811f22ae0e8c4db4479851600041ae832506ca056c23c847f0f3a2d4223fc001063e3c7a23cc28b00020d940ad8a8108f106d614581b488f3042496d89e888df1bbc35444339412215a211c5192619079623a8974809301242d481e4882f23344db440fa6f627ca1cac5510b8a1bbc9f343278cca3ba2185d11506b501be0378394854b3e6c7f4801f06160a9419344079b361e821d2d2c3101104668f288730fea434c84f8118874726d42d789b8836b0cf4000835c811f1c2c3ad808f03690e8620d8610829b132c0a6438783323a5a0bfc17f00610dee5aa8b4d0b6618cc79393e31e550d8e7db83390eae4d4a0dec7a121a606f21b0c33506870ccc4f5433180023842195ca8913dd0bbe3958fe906190b0e23a89ea854f35640968dc684f3107420f83972009056654489e4811b28444c288cd1431000696b8001011a05649674001811a0004145815b1bca0a9c83f941706b64ba413c42a7811a056c83f808d282e0d6c145815b1bca0a9c1618f7710621f3c84f8f9310e623d460f8371240627ba161c70113ed0a9e1468701141627d2144c31f006109e607a92d3132233a44c9424b94024712120c549054d070e14689f4811b503c046415f84f200c2046c15f000209040c381c305d602320bfc31f02fe26c2120c15f000209049749157132a44bc4c9424184820bac0af824b05122a044db424ba25e0a2446b424182be0004125815f0482091c16189f3115222b430342c393324dea123c28913ed0906120832308ea057c0008329225e0a2c123428d90620cd43ea91e4851304743e88f7b090a2f820e1c28913d6279c0e189e885130a148ba83a516a10a1608e93b516a509e65aa831f15a1092e1258991132a21ec43e860684970ca44668a4c848f117c28489f5096e206c3c7882313aa1fd4869832a838720c419a909f10e646aa046c08d0386023468d817f090a122c24485ef16a907268ba89e683670c7c0464187948626348ba8a4082ff0c7c4af415fa81e0cf48e286f10de61254395815f106640ec000876703920a2c1b082f5030e05fc123824b036628fc129d2651321092e05a80bf019a08f40cf8628848f0b3416782c1222642c20e4c001067a1cac0e4424180020bd20e4c76702be40ec0e441f180ca28fa0e4c475147e0a344f3415fa81e057c81d872b067a000414581c9030e07c43b191c506c21b7412082470bca177c2bf89e3182210f411e80bf0495090623a8d1b13c907c623a86e68393057c81d8bbc82bf40ec000815f05ea11fc1ac8640838726c418f89e882bf40ec00082f50e560cf41458767030e05fc0af81f1097e070c4f2898f0f1a065441181c91d1d070e0e18247131907c6000903b05ea0cf43958767051607c41998ef51d4a09240ca825310cd07c6000833d05164714379872b0ec605fc1998ef51d4a3d3c335824104923d341a18d8883931fd4869846e83871b8c47c8509204a20e434e90ad131105fe81d833d058617920afc33d05160d82000c001282e00040bf85190e4a4b7441481c30662008417482ef02be0cec4f381c90061057e000817f0a321c9496e882903860cc4177815f16962d4c4f38c1f0dd20cd4092887321de0c2a0afc17f00421b8c07992df02bd072637189eb13ca0cd460f88730fea427c93c919c82ff070c198802105de05fc19d833d109a0a220bfc1c306620a1401082e900020bbc0bf81c9060e07c41b1808d063e0d840ac89f301e61b8c13c815910ca4b7c1d142798dc609e44fb436389821444395836302821d8c906895482ff0cc401082e905de05fc046831f16aa2d4437180f304f30cd43b790c3223505fe1b181c306621cac010800105de09e44f38b51024a3c5418f82df282a05fa13cc0f302122d34371876f0ee62174878827883874b5c198802105d20bbc0e1833d109a00c418f811d06f50d8e419836283870474198802105d2000417781c3011a0c7ca0b837b96aa2d4419b86e9097e436a0e1c3310042000417781c30a224b6c1c341c38662000401082ef03861a74a0b837b070f3a245a8437b81e6298a0e1c72b05d2070c000436392120a145f98361133e18740c084ce8387070c0a043319502) (ReplayFast.packedGroup 6 0x1e2c27042bf80d610e40cf809b06da246400883ef0503017444641e5a4be24244b1801103ca0a04000805920fa1b5c1ad8475113a25c419c832126bd0a06140891e83cb004448489350dae0792140c88d0b1a2e3c49842778432396a127c277026909369bf83fd086e18b211cc9770472016211dc32b24463ac41038f0c81f308ec4a3805880ef47449e7837f0f9101661a1807705b60afc46d824f00b2093409280f914ae0dac807841b09421bbc1f0424d86860afc03b805905b6236c126824f062211ac140431186d632b42cc4059802243fc1278343057e0934549801100b2361c18840f9857e093403b82a901f1093e15f824d00ee004402c82eb01f3093c9c480f8857f004402c807708ea4e24140903b057d0b6e03b801100b240ec16d833f01f30d0c008805908ea0e1c52b80f9289a004487f433f80220b6c87f82db0022016423a834315261214188c343134245d4374833720b60a043d3907d10f221b454642db80ee380416d837b049d0b6e03b8e0105020afe0328329225e26a2127c281068606cc52b424d8022016481d8077857e0934008805900ee505c008828121fe1b541cc8e3880ef01dc12782bf049a0a045478deb14ad0afe0088059105201dc12687310d7a295c547824f15260cdc74a424f80ee09340088059049e0b6c15f8467151d0afe127828100220164126807705b60d3c371911d0742268423c801100b20cfc18f92f10692299407988d30622215414d87cb057d0d3e52b853d132d0b6e14081b314ae101c52d424f80ee093400880590e621af45478a57134244741c384790a320d3a03bc24d002201640328475049e0b6c4cb80770a322a7a16dc5e7049f09345408a5a849b004402c8343049e2a3c03284750a12269423f824d09720b6a127c3430022016412783a308291216548833b150911e6008815500b110564d0811d0dc60aa423c87d1289d093e154801100b2019423a881b10461fd4371841508fe2214440919d20da304c34e80ed090a26a419e848923c21e945f98827049e266a244c0ed0022016423a80652352512a242c065082a11fc43f88830c0d1056008841500b111fe194828088d726848ba8a92880f0e8435e840710aa3e4c88744078d7a469c1d043438686101a233c53d1349101e00890ff25690e8e00880590676283c54843a1870e0d0e1d9815b06850e1e1ad834380220162198c6e318590a8613682a105950cae91181f904263b62191d08b064639fc1038e50864707fc10c8ed88633019448e430b8022248a17cc01111d50b8e04983dd1a450b769d38f0f1ec219ac7ae414f829e3bf4782865b1e0d053e0a786650cbe3c2a0a7c14f1dfd0b2e5b286630cd23d7a150c6610cd63d62145cc9d1a3a06dc6aa4289851233ac10e8d6c8513086410b8cf2850b081475a427791ce07e46fb42438486082c10c8e06848737341098dd68393087478641b599fe340c1058cfa8107020c04386010a01065e8d2844f26821a342e6923482ff117c28b80972679047e16483188093032c0124029a8662f3c01440339bb638d410d8d0c800305fc08f907d07460124019828b00024da41928c6913d248543d090d312e225b40cb8b1f038606d452041c3897a45ea000c049074605fc08f907d281e27a40bf811f20fa0e8c024811d16a200cc0008478809301240da8033023e31a40bf83a3038645d40de41c380660004145811f20aa05fc63483a3036a4da4192832313d64b4c0cc835b1d2e3164a23404982fe00cc1d1828b00024154a0781c303920d8402441c393d62d4c1a192150dc612fc3d092d1050a427c0768a4305c60a6c9ae40498e2e298443988770fea427c8159215037a05f402441b58002047c0199079051605f42eb81b5109501260248c1282ff00cc08f828b02fd06d6465929a832f047c145800108aa09f20bfc0f108e900cea0781b5032e0e8c01982dd136100ce0cb83a3023e41f40e182f9032e070c1d1811f20fa06d45aa897112da00cc00083370486117472e817f07422cea121c1970746047c83e8b55066e3a545a841c3832e047c83e828b000241540d94197823e41f414580011502065c82a82a0832f2a0403284b900020a2c82a9265059505fe000811f20f2175c145905511e244ec34280cd088608e47f18ba4811f0ce45594033811e047c1d1907d02fe2b3c50881b515a21c5c41883350fa6427c8158873242a065c4d88ab902aa00ca0bfc08f023e0e8c83e817f14823a24258898c82ff023c08f83a320fa05fc0da8b55096220c419a89e9262a1f4a0bfc1b50512023e08f907d036a01940e1808f136e285ca1d8adc811f070c08f800120fa42641928065011e09dc4c9408f8386047c0bf828b20fa000423a84c52892067484c832500ca06d404785d509724d9c4fb824313a5070e03281b524ca11fc4dc828d130905fe1d1811f20fa070c0bf8b51023e41f41d18acf25b60be6a0789e882ff06d40e183a305160004941817e8543019423341c3823e41f4000828b20aa070c0328a8108cd070e000828b20aa019493282a103862642150c00124ca0a2c82a8065096e0a84165d23f13710a8625b80652232235a123cadb119a26d208fd2d705160004941811e83df0a3451e4187823a1fdc90a411f86560cc40ad811f2076061c4f48b4d24362d520c3c11f20760cc416582f90656))))) (q (q (q (ReplayFast.packedGroup 6 0x57e07794250672057c5a88b4d0c6605cc269931682e7509490a87a30f6e000402c8b4d04e605cc18e8acf020e061c0458205043a09a404d80a1165e10e41ec926304f21d747f5890304720d5c761410781da03d40834173a42a1e7c814811d26be04cc9ca835b053a1b1c567415f8672000402c850f064246cc431893f10a24d7c5a5943d033e03b4083d40b06b503bea12800100b203bc5a98b5513d6057c190815518d22d3c19d8a0f020e19440b983d103323a7a077c00100b20074a1280ef089e05fc0cd8b5118d22b3a0cdc155052e50940008059070e23541d1828d03e105fe14b800100b2279c4d889e911320bac13e88d506423bbc02b80bf016a32bc6c28939192d03be07794250002016408c89e913ca24fc1b0826f10c504660008059003a0084148928281df000402c942501de29041598a3c81df000402c801d284a03bc5a88acf13d20bac19d819b1a2503be0008059064250940de81ef02aa24fc431908123ca0c94083827080930944a128119052e03bc0008059064201247104119a84a0b0c37080ef02fe0cdc898835b023226340b29200823305fca1282c301de101c174836102310cde0779175058505fe077815507dd03be20382c3284a03bc0aa833b150a29041e884ac81df50944b5840705520b0c4f480e3823a12fc3708521066e038c8d989f924724b4426c871d0e36214c077848d0df61bfc2b283688017002c0bf44238016108a152c00b0549024600580908497002c125427d801609f2204c00b08110f0e00583c280f7002c03d44e18016164206fc00b01bd0d2e005834a89b7002c4a944d78016253a15dc00b057502560058094815b002c05644d5801618a21a6c00b06990f8600583e089a3002c45f44cf8016315a264c00b21a112de0058bf28257002c09540a580160292258c00b0d1d128600586ca893f002c8d6449180164552244c00b1b3d0eee00583ba890b002c268447f8016439a23dc00b0f5111e60058fe888d7002c2e944678016456a21fc00b214110de005902c886b002c894441b8016280220cc00b0e51105e0058f9a882b002c7b844138016158200fc00b003d101ea12800100b2101c000838700b1101e00e8ace84a3019412843298016113c28b845f26ad09461618dc515020b0c20b881b1046434c3fa881f0a1211d425b86e10a421bec37f869d215a23344e982510f1e1b7c804844f13260ebc1748c4e85870ca4a128b5500ca0b0a194c32907de0554a1289eb00020164190832c87df0004209805887470ba41b243298a3a000402c8329074611d43c6832100ca207c41187f521a6059460989d50b6e1b7c4ca82e918950e8e03288d687431f0c670439999c2197c6714387864200c21bfc54d0ab50dee1bd8e7b03fe3b4a1bdc219040e39321bac22d19910bbe00582ee82f3002c0bc401d855200721b7cab715c62bbc2148b0286db30bc6218bac86d73ac476886631db508366028b97041a31220fdc7bd06d607ec6ad847b1a990dae76e8da708d23b2a1a7cc1d0693311c0fd8b948687355473e82011da90cfe24884a10e190cae1d7856308310b6e1178fbe82070b6c0ff810285b739d41028d1c80bf017c73a8d1d043a39fa02fc2db00be3d1a16dc21905b50c4671082f99bb607fc6fd42db842e355a15fcbf717f2140201ac03509c90a061ba8e2c82db188402c401380260be40b3816d177509360928e84846f4b5c02c41e5846e306402c40139066000402c816b02ce39141a98012833f067c0f29425159507ae2a2876883cb019493289b2833f0044553409f89d64bca00cc719031200f411c4013800201647348f1f03fe3ad2005c0130016027c0f5836b003203b49758e3280d71fd49954019a0da004e0f5800b002620a416d836b12ea006444e806b0d9a494471984ab01da395a035c00b002620a416d800100b223fc00ec31d006100660f588370015004e0f5800b0a32004c00892fd1119004e005809f00d60dac13382bf0be1002e0f5806b0ad607ac28b806b06d60dbc005843907f9002e009800b07de0fc40cf809b00220194140401383d6145c035836b1b79002e005800100b207ac0f282bf282e104c4b8400b813e12dc005801d0032004c126806522023232126c52d000201640358321049a10e40cf80af00ad093600081e583d601ac1b5836f0ab2152c28b824c813f0794188809f12d10c4619f941703d5027e0f2809f12fa019419488a6813f079404f82db12d1027e0f2833f00ca142441488a712fe2dc404f84250c5e330216dd33b03d7004416d832b062207ac498800105b615642a5862d17a10c461888343000215642a581eb0c5a2f4416d431186220794896892886870b6c195c8c7057e4422188c2db0aba07942a581eb0da201ac1b5836f062210fc660851317a20bcc7a58edd0c4619cc02c81f91e210c4616d81eb09c10b6e18881e503d60b6c2ae854b0da20cfc008893112360cac71c9281057e3d2c0968d5a867f0794008892886570c4416d81eb03ca004424f89310d4624a2188c3ef05b7000402c81eb08ea25c419081e512d21ce42ae854b0da23d2a0f5c2db20fa07ac21c806a85b720a4008806b1236146c18888c7086a0b6a188c01107de019497a888c85b714fc15fc0c70162067a0f2c2bf03ca01ac2ac85530872330481d864c857f07940358439057e) (ReplayFast.packedGroup 6 0x4a1c15180eb0d35065e2e093048303113c04482951d0e0224227825d032e060414a80ab02ce195434684b7210605242a24197852a065a261c089107912062278559073b11a41fd425d8146029c2fe85fb023d022614a80a3014e059c30f808904ba13142eb839d03060bb400f81e90e150e7605182590a6a0b4a12ec0a304b214d414a825d05a701f4741425d8c3e028c05381670306007c075808905a60fdc05892af04ba120488484cc84bb03ec12e42d38146096429a824881d70b4c47d80ea84bb29cc2664249852a3a0a0f4c2d30d2e03aa044c0a70112028c12c860f03c2113c14a81e9023e0fa474141e98146096430781e1052a054e1fc8e82823f14ac8a7809d82ce007c26881e881130a54307858502ce13ec0448a53255e176404e8393083219548dc4089889e10d427d829504b2059c044866f062e170472f839d093e024c05180d6811309642278435052a059c044849f0126028c06b80d91272051c650811f1dea35e412e8e8e823f084467a82491a41022612c858509fe13ec275860f02ce14ac23f844f086a13fc27d84f709d60a5429585a5023e024c0518089100e054a21ac4fb09d600f40f4c04507f9047e27f84fb09d6059c0c8801f059a07a408f8fc5152e3454057814a823f059c21a811f01d50b3616682c101d50e76267839d0c2907d6710908d1c1107be0ae80d88017145c6f1844307b202a46f88527082e0ca40058f7882331274094408f811e0464000847500ca07bc19081f5113e22844f889ef2712181c4f641f5811e0464466808f023200040f7831d033e0c8428484750a3a2d6c47b851927121b347be881f10462d643fa90d30a821dbc26180ed025a2c8c9e091f10dbe29240108b7883df023c08c9265011e046403289f10dd21e3440f8821210240a40f780ed22a629ba0f7c08f023201940f7819f08ea502c4f68c01009107be0478a810231023e00881ef03ea270c466808e83eb0194047415f83ea057a2afc1f51fd50dfe0fa837e803307d400c455d83ea2f02041c1f501050f560fa83d480b331cc02c4423884601620cbc1f5032d156e9c18058854b0a9402c4091812201622acc8ef00b103c607880588003000402c427f84fe016205ec1f50179155e90880588227044c02c42e785ce01622a9c1f51e8915460fa87e6805b07d401640ff83ea03fa2a6c1f51461152e0fa90ba8a9307d43c9402b8056016201dc1f5007509d613a80588a8b172402c44d589aa01622a1c1f51111045608a80588a7b203402c453583ea1f12291c1f51d51063e0c780588a23172c02c450b933e0162283d2e300b100e601c805889cb07d4702412983ea04a2271c1f5213513660fa934889a707d49c344ada4060162246c1f5110d11a60fa91a4880f07d487243ef83ea30a21e8c1f524690e8e0fa93ac810f07d40434369916201621b0c1f5253d0cde0fa91f6866b07d495d432d83ea1eb218bc1f5178d0b160fa9172858707d453242b383ea3eea154c1f510310a760fa8718853307d43ff428f83ea3022143c1f5200d0a160fa8fbe84fb07d47e3427183ea1802119c23300b108c61188058832307d40c8422984520162117c22f00b108ae11580588447088c02c417d82fa01620c5c1f5031506360fa818c831307d40c4426f83ea0a62134c28f00b109663118058847b08f402c418183020162128c61d00b108d611a8058848707d43164221850e016210fc7d900b107ee315805883db007411b414180222bea047c08f11c200c2079c1ed05c1038e7c98168811f023c08c803103f60044587851502ae270c18a86e10e4a03cc49082a901c503ce18a84bf033e46c40799367223616b4192869d098205020fdc031023200440fd4099813201620fdc31504ce14547d389c3161e2b9415b85210dc212ec578838d225616b422c8317066a1fcc43b8758811f04640188225062a023c0f7c011161d023e95a8157011e04fc2d6408f802203d404789c2837b43b41c74119a84a00c63ef800100b200c45a6832102320cb44f241198fbe00c45a681bd169e04640f741bd8fbe000446c419b85920b1c0fd4199a1960b141ae40318fbe146c018903716963004865835b02e71a7469240318fbe000402c819f063a20a4018416f89921c3a0adcc1d02b607e40fb8bee82b730940ff8be8808f05cc00080470b1242ec518816f00b2056c02b8163850a34ea0adc001008e162485d81731852058c36686c11f62056c6868357060d056e0b781730332056c710419980020a1402c417f99ce332c1028c9c82e700040238589031a00140b985150f8a2e720b9c001008e30a436686c11f621624518805702c6063400290bb0f8a000402c8ca906ae343410e8e3482c70f8c00080470b12063400290bb00b21f147414047808e00047df87470b0a06340208e33000a244402c835b0f8a07ea023c0011f7e1d1c2c2818d008238cc48880590e4a0d6c0b1804706ae358a0b1c0010e8e16140b1416f800228140b787190e8d05be00086ad0002281400287470f8a0b040008a051dad011e5038047040a37cc6ca84691bf1057e3f380188267090c70d8dcf041e37fa083c0ef284a057c5a9813301e6041c5684133823a000402c9425169e09cc5aa86090642143c42881770266026c12c80a10f322cc43d9843907b2498c110821f04f21d747f5808b02dd)) (q (ReplayFast.packedGroup 6 0x10cc0d985132336112c73081790022222c14a80db001626f438b850f064204540768027275d045619087170a1e144c39f88712052417c097873d0116181411c40fd849a00bc25f851323361484008843308b203f44e380f527620adc0f48227071a18e461387871012045c1d688f481fb00bc898824c81b7096406d402f8a26466c12680110366497c219823f0e2e00bc4e293b122560adc0f6838f15e612bc1c68459056e2e7c8e4402fa4be0044289919b086608fc08a8321049a1c5c49381b30a5a0c6c1c784c1070e03f4194802e822b144c8cd801124be04540ab89c504b2026451d8af3049a10cc9ba823e849b00440d9851324be093c126919b1625093e0d985130866466c1c5424d802206cc289925f049a000408a84ad06d2055c1e28deb155a05f45148a0b071e13041bc83b515d509360d9851324be466c190824d078a04748868a09071d08e62008087047109362898a728493004456f41fd983a07f40fc8207187907f661281fd18c507ce0088321063a2aaa0bcc01102f107b60088ae683d3004457441d980c2007a0dac2c7066906ce0d9844b0aee497c8bc8011071e144c539919b092a10cc505885f138d06ce225857724be00441c7851308a2065c539919b0a6e10cc11f8af3138a143c19080f5014205da0cbc4ad1f8a0da20c0c18117d22ff41098bee83030604105821918790606631820f184905e60d989aa822305e40da8211022105e60da8dff042e37320a9c479061d053e0328b048297343471a82151c110436210810d09620f820a4c4d301ad051670b8d07042e374a09dce8f04ae3c3a092c0111c05048e28f8486823f0044510411380220dba086c6b32159042e0ca826a81e302840f940ef88d2100a075c0130b9d02f6010845d017903a6337877e810700942468eee80f300e403c8083087202ac1ec89190152294c252839704f2193409185f30bf6047c276851702963f141ff8099018a08ea041c0790072194203cc07928ae00e4047801100ca2c2407480831e920c7c1908aa5013205f415392f71eca1cdc7b1832f04623c3a074c62f0c62253457740e18b0a157a06dc0990aad020ea2b8079014e515c008807900ca020c0f68aa48107020c28d87250e920b2412640d985da11ec385408998de2e541088c46810708dc28d80870e4a09943a4874b18de0a3c1168bb3025a2e5203cc0e90276019402480ee80cf019457c4055829e0a8433382ca8073113c041805504d2096404c80d700ce015413484ad1f9200e40788fc48073015404c8269095a020c22780d706f200e2033c1d90d190156041844f00aa187c033807901ae4d043f28469050a4494044407980aa1c9402a80d908d2113c30f808300ce052403c83e702ce0b8c24f80eb017e44947e285d9079a099206cc44f00aa187c0418067029201e40b382e3093e03ac05f851b07f6027c1ed874d00ce059c27282cf094217040cb895680f3146c142818d013e3aca033c51b0c3e113c14a828507fe027c92c874c80ab113c02a8295050a03640338e55122201e2033c055052e020c14a8285089e4d04239867d01aa0f2c0ab801100ca28845838ae30642019c1d040d980aa0a541428083089e059c086810b02f2134409083c108e610d406a8145028e0c3202ac083089e059c0708155034e036406d805501d5038608994570c5e113c04180dd02ce14ac008806516122c1c38b850f06420494374875310e240a47c9905f26fa18141468a2102a6060457c80f511ea0384097418188be002c28b8f9703c219542d0838082a7113c0b3800d002a024c299817901ae145c04440eb889e020c0a4816701d6052c142812100f1048e0498123267d015602a84d08227113c041814901ba059c931811301d6055c0aa86890c0a054c06b81d500ea004403280a716122bbc571850f06424df437484bd10c6312c50141538106059c227814902260494344860f0b0a14ac1fc83e908fe170434540eb889e036404980ea829300f401b80d6822704840c6857f0d0d03ae0d38f1c81bb0e8c6c6408980ea3f12041c0a30112096429a808301ba02e40a940dd8146022412c853501060fe4124808301120fcc1fc82590b0a144c22781210a9a010406e8dc10cfa03aa044c0830a2e022408980b101724d0411c82851f8a0b0c51541138112020c28b844f02260fd41428fc5052a2e4a089c44f01120ffc05986890586093a053c01100ca2c1a044c0830a2e12b47e286370146029c0b384ad008a007c04185171f8a162c04c82690a3602ac7e482cd03d208e4044811304d2113c1738e871d5502268ca853d0bfe1322041c083011206042ac84ad09f63f2475685ab029203ec0c1c0390a8906060418089000e04842278285031a0ffc2bf80b30d1904862c2818d04b1022605180a7089e059c00f84d10082011401b83ff01120a5c33e80b914e603ae00883cb00ca1b946df8e1915c60ea479e4089889e059c05384d10146007c02284ad07fe028c29a8e828107028c053844f02ce0224041801f008a05e2041c16701120a5422780eb0d0e17042bf808303b2028c0538007032215140a482a48107029c051808902fa060c0b3801f024214ac2328083052a05f411c80b1049d03ae2618089052a02ac05180a7089e059c12e818102fa06140c182c3003e08e416680af032e1954209841b0832) (q (ReplayFast.packedGroup 6 0x1e21b3cc1d06ce07e41b6401d803a2b320cdc19b00010e1e1088bc283370e1c0cd835a870f145c3ba4381881e2d4201bc037066d0dde343808e86e703141414195832a06ba1a4c03d0afe064219ac01115f9067e010819e842b0cd410a82111e8d0cd66ab82131a890b6e8938531011d0b464348f8d28110a762148e2a848b059c0b581e483d3089c21481e884673e043b0822f8be6106a115c037117908a634686990d1106ae6aa8d1d0356348210fcf29043a34ea105c4cb0e1242fc21f41fd8e220b4438441d7842e2e520eac2d7004106be0328a2082fb39f472181b1197104e601e8334826f082c09b8211042e2fa2090c801082104164e192d3028102d6008892c80df074c137406d98b201b40e7822f0aba0b0401e818d0a8e13e427b86ab061d01b60e7806f00da024614e823080df073c27c84f7058201b41e0830e80db139c22f80591f8a29fa02cc06d00b2073c0484059846601b405a8059050a07540eb83cd00de0e7202cc06d020a0b0427c84f709ea139c02c83a10ab501660368105058213e427b83a1016a0ddc02c8bad025a2dda02cc06d020a0b3c05a838f00b20ddc39b823302fa01142c5833502ce118c58b8b8907d604e426a8c1d048a2e342cb85a1170e2dcc1ff81af0fc10416119804500da3f2453e83d6816b08cc022810500db08cc27c84f700da3f2405a813916be08cc05a83f7070102d60368233050a026427a84e728810246119845f09ea1264273848f1a820b6ca20406d80da074c1eb406d80da02d41c3406d80da0164398823308be162c231849b02fa1b647f98090816b01b402c87310466117c2c5816708c6123c037817d09aa1b641ca80918022324462a406f84660fdc044406d846600041da823300020164398845f0b16118c24c849b091e350424681d305260f347bf8bcd004a1b440368737191501b65c8821d190d016622f82330b16059c27a846309ce01b403783bd016a024436885c309aa016205ac23302420a140fe81d3189a308c1098c52812313dc283406f80da08cc022816709f213dc27a8465091e087c11580b503f6348c114809100de0dcc18740b5816a08ca115c48f00da0484119845f0b16118c24d822a843f01b4090845f0466162c231849b091e087c115c7110da1087e11983eb09ee0f7a090c233008a162c27b8499091e249416788a3079e4e3c1f583de80db08cc02284f909ee31640368a7d03ae0b041428349061d01b6119806d016b0f5c142406d8466011462c839f077e07541f0806d02421a32036c23318b213dc10f839f077e0f8453880450b160cd4112806d187231e458b8669170e0fdc640406d846601141df858b066a08941ed80b507c2059c27c846507f60fdc115933f00da007a1ffcb170cd62e0a1fdc3fb0cce19ac63e43fb986a199461e43e188be13d424c84e7091e3504117840087b7117c24c848f17aa2f5c3358665177e35045ec439f8932123c8c6439d873a0e7c1bb41fd8932117c24782331a820a140fe85c708c10d26114822b16e907f660e81fd07ee0d221dacc23189a084c1da83f718a50f5e24c848f08924c2a1dacc4d04222dea1d0c229061d0e7e5c4821316ed0e761ce8b8118490e76108821d18790e5e164830e871f2c5c5c84387991631bc1098c4687032c5c5ca4233889213d424c84e7091e0fec1fe83c9078e0c5c119420b841604da0cdc19b01b50dee5ca80fe86a3300c602850084172ddc1058b6e866b00040c882e903190cbe19e830686530a1c20f431f866e0e720bac00100920d6c23a8b51064205d218dc2fd1fd90a861508e1885db2f645db821917910b9e1d783ab1a950b4e7058ded040a34020e4c46501ca3f62077c087039203ba166c25f01fd0b2e6ea8d09042e38620ecc49d093211940ec42a78926125c03042a58f060a9410382191c950a9676781ff1ced0a8e6a882051d9d0a361cf828c854350bc6fa8d0903fe24446ea410382063ad214ccc631712085c5fe428d99da33ac0ff8cee8513021c403426b86f61e2212ec51512f646ea120c2071aad05a62fc816883170a243ca41898312062c003824083eb0a6472241c98a6a00146d8415f9dde072469b40bd994a07fc6514021804200440af89ab017a115c2bb8701154502f60088021154a057c4d580bd155a005c8ab941b1551057e0108011017a2ab40328e65154902f60088021017a002c55240bd8022008400980651356163455580bd154623444cc8aa8817b00440108065212626aa010c1f5284a0a5c83e8001051a057c0109055017a0974135429985a608ea146c297000229dc14b800103ca00bc0638081053109ae1c38ace84bb0194024824683eb0a5c1b280210002057c0888133045a07d212cce211c6a08646ed407b91ca13ec3238443227a1fe41a8807a84af1154837424f898e3032126d1e922ca11bc3248436847b412c0d3812a847305440b741b388521b6a0bcc087000105a60f0800082a3054400941179eaa004a08ac71f10de479c376916681fb19cc1eb407b80f6138206dce83046900be4d6823c804f13ac66d400b849a0044289925f089610cc8cd802f0016009c504838f01ea143419c81870116047437083451ae62bd440483d902d1009e126802f081a002e126802f0a26466c008925f086603f41c784c11cc2079c0058987076a05940d6400b8a5a) (ReplayFast.packedGroup 6 0x7e409d408d8522183c1e184d7174a19147d6407f802a01f41fc903712223afc1fb8585007a00042f582d923a20cfc080898101ca150a029d425002a24441488ebf06ca0fa41fc83f71a2a007401d805700f2014c76b807e80a7509400a891105223afc1b283e907f20fdc68a801d00ae01f403c8053180201fe0248061a84a0004190838080a71a7400a83f9003a022c1ad8053023608da029d42502e900ee00a891105220fdc03e83e907f200040da82c90eea0e741ad82fd05fe0d9c1318500803b00540b3833d003a1614119401d8e560cf418684fd002a034c197801d052e12041609054803b0cf400a803d02ce0bbc395830d09f2034c1a5800f065e0cf400091c51f0232140f58ccf0a95005614c8291002a0cf43958829238a3e042d18833094e128c379801d0f8e0304059830d00c2049c268401d852e000400e80f9061a034c2f98a1f09fa10e426c401d852e000415993431f3900560008015003a002428d822d04bd00b65b482171751007614c8297011e000410a80c5019249d435f8530802b0a6400080150676055497880b3014600a429a8032802b0a64000802d00fe005412c80c500bd005614c8001010e0a5c148803b003a17e4116853500a6023400a80850fb901fe000841906210076024942505320a5c000855305224ee40f8801d048e067417a82410f3500b6a128299052e0a44000807f039603140658215009230ac2fc82a300a6138c01682bd03e1072e14c82970002072c93a8033050e032416d41cb86be0a6414b80010622000417d83b505ad01fe03f8299052e0a44136800105d60d4c1ac82df04b2376c5f18e2906224ba42a98217039608b49dc81aa85530f8c024429980020a4e53b81dc851f146c12fc25f06f631c213ec725045a0f7a13bc5472779097e00480ff06f631ba107c2171cf9077612f81dd041e39d20eec1dd24f5097e77781dd1e19014e0298242846f0004742827d2195088e1ab80011a1a08741028e35044637ea104ce83010e117c28b8501046e2e5c1088c70808f011c39288290002082430f86130a36023c7418273046f311c624812884130824023c3e3008e062414982e90336000428d82cd060e0d5c169419b83120b24875800103120b040cd821f1e3d066e0c482c1058e066c12f8473044609dc1af80d3046d09de02b83570dc9066e160800106ba0bec17e82ff069e30dc7ec819a84671cac11942238b0a0ad42fc8293044508de11b84fd04ee03441fe42778002094e6678284846f1614069806d00020c342a184fb052619fc14283fc831308dc1478189000108de129823700020aa402b827700020f542a88026851f08dc00082a904ee015a129c23700020aa402b8253008e09de0e78293000210441028d3a84a708dc00082a900ae11d418e8321159d090618e8000846f00041048337000a05a40fa420f841e3d1a104c15f000107fe11d800083bb084c13b41bf848208220ccced1040a354a0adc51b08ce056c35c874882b7119c20a83de801300241888236801308dc615800905f2146c865815b06aa1b3a0adc0090a360be420d90cb0e4a01fc11b81bf03ba056c18d819883bb002428d82f921961a74600835b0e4a022c1ab830d0237046c16841bf85aa0c1c1ab828e80130be4933800882a30194571411782ba00a200dc01100ca2bba004c2371c8a106c191823703fe0c2c0d4800918560fc41fb80c1018a0f2c95a81bf04a6099c2168065111d00260ff83230036002417c855503ba054408b86cd020107fe20d861306460be403f82370a361c943a484a1185607fc1f883e907ee104c04b80c1018a3fb412992b508f20e6c2198ff905320f24089443384a60f2c0894323846e187c19144278996170c427442187b24dc2209c0971a6612641a542f985f208dc1918c2b1c8a187c06292b5063a104a17cc2370a361c941ef82f9185639141f880c50a7d0be611b80211856391420980c505f1106e191823683ff07fc60e44138826009220cc0c51855104e06080cb005106a60088926811b30ac18283030e5613c427b84eb1c8e17e41da84d9039611340248e81019e03441af92f1011a0bac0d481f0811b06a4046437b985614d404280870a361c941a88217172e0dea208c001039e087c00085851d6a0a8c28d82cc881b3b541028d54859b01b42c282a3059a03ba200c401081a0eac66581f919ad103e200840d07523c240fc8ed4881b3bec0fc8eca88033c0c0fc8ed087ff057c218823a8447148c11143fb810e48121f0c3ab27564e920f7c2c303dd0a3e1478caf051e28da157cba118ce098460541ff980607fc63742998166030415342539cf23cf40ff8ed083e328fc0f8825284330a6410c821d16dd075615781d487b70a1c34343cd818a0962120c2411db208746974241840a09021dbc427076d0af665d83cd057a32c21e6c1b710750a0e0688282877f073c70841f79bf6376c0fb8e08877b0194018439f800a0e7a1ddc51b01dd092e03c815c846317fc125406f80de08c21dac58105450e8600a808704e2049c280439f8df20782151c5f90485085602f800082fb085c0be420787d615da0afc21502bd013e02782a3043a081c69540d9a1b213d44c1405b8c26016c36080d8873b3afc1ae4327873a19a4193439d9e6e199c773439596d62efc1088bc8871f3e947e2436d8776)))) (q (q (ReplayFast.packedGroup 6 0x339c7a18f471e7a008c19540dd801a014c02b815f039e087a029c05700bd00362278001001a41ec142805701ba021c069805311e6039602f83f31fb20d440eb8c6e80a7008402981711ce9037602b8c2a801b0a1402b8c2b00ae1f9406e86730cfa187c2c184f709e213ac2fb828502d614d414483a1001a001420b872d060a039407785490b4d03be00087e50b06105c33e861f050a03bc53382f703a903be1bc808d09e213dc14280d300ba4ae40d585b7041e3d0a072c4c901c244e407280ef28160aac01040ef81c244e48fc884f029a1d9408740e583fa11dc36c40e1899633e206ec2850525015e1fa83f700ae14cc06e828501c20314138927481bb0fdc1f6829501ba162c2be83db03c9038613881e481bb0fdc02b83ed052a1a342e080df0475015e02b80dd00b3117c02c8fc481bb0fdc0c080c505d9015e00083f707ce0fd428088f308d2015c5b140a180020c62038c00100ca2c2202ec011000201c402e89c5089a053a02ec00100ba038403880a10c6a113c18a40a180ba0384050811d00e2109407780dd08a60392077c11d027901c6000805d01c203bc5898b9f00e2053c07c89c480e3000402e80ef173e01c40708515020e27140ab90b527620c543288e4f0119041e000805d01de2e7c58980e101f30474050864b02f60d1426e87a309160482077c00100e20174070871f01de14548dd853f1b4212540ab808d001627141c68315023a10a490b4071800203bc03889c502ae20ba038c00100ba038424187a30f6e200411f8e8915520ccc05080ef0a4a06a40058513062a06cc085808d01a601d407c845f096201c485683830b8e1aec15d40f980020ccc969833481df000402e80e101ba053ca1a89c480bb0004083805d01f22714058c4410a260f64a288f510926107404d80b120260ff41a3879e80bb000407c89c500ba499406e405d80020174046843d0aee0cd202ec001066a000425e805d01f227142b5899d01b9017600080f9138a0174046810701de04fc19a40ef866648540ac879f075603ba083c05d011a037425a800101f244044e2405d800203e44e2824f01ba01747c24101806a1a8207cc001056e053a02ec09b00b903be7c988f481cb4b2c04640e18002004457940dd80020ae205dc00104cd006e000801a804f4bec4eb827b146a0d04419864101ba009c05880bb04a2142c114802e811b004400080e515d2143c046800b0a26113457280ef035a040457080f501f20dc407083fd01160ccc0c340e181ea047428783d307b2038405084830c6a048c0bb879f0e6a370a080c00101de06b4046800b15ca039457486a715d6000407781ad011a23840f684c10a26243c395809501c2297424140f9800203bc0d683a511e903bea2b808c81cb000404680e5027e2b82072c001011a03944708ae681cb0234392817320e50236000808d035a499407240eb8e560d2a072c00100222b8a070c0010491034e008800101a606bc4c39265023d034e00080e10a2a0044005844d0fc21e2c51280d3130e0adc0ab93b1143a286c2f281cd0539034e00080d300220384226878b144a1b8400586fd0fc1038600080d30022289c38b800b0a2611343f0853f02ae4c5c4c340d38002004451480010022002c4708e65027e261c38085ac815b1c940a940a78002029a046c00102a1007679a8ce707563cf200cd419279e034c04686ed0026007438484910bae19bc17d81e50032063a00ec00111c2007497d8bda803b004c0468115015a5064470801d00a6060a069c001011a1bb400984890e220a54178408da5f6023426584c511c200840518313032d028e0008bda811b132c26284ab0dda238401092fb0e562394075800101a60234570929515d10236051808c81a7000439d40a380021cac94a8aed115626fa046c001160e2bfc57a8505076d020e6c886430c7e10fa03fc00104dd01860008c8280af03149734055876a17441514053800207ca024c0010225011e0c98274807b32bc000803d11e61624741815f054617e428d8743011204a201ec1f5007a145c077403d83ea0eec1cf8360807704b45b5402793ba0d041188d8c803b00041a0815c802b3e7407c4001a84a005400e819b000213ec27e8179061d000601d9425002a00740238001007a161401382b512f23a0c1118082804f00f401d9425002a00740cd818900020a5c227860f004e0ba47418301060605a4104835b1a5243b416c4027807a509400a801d0336000414283c1004e0ff201ec01d0002057c01d833d284a005400e8047009200041488297050a041c201851708e900eea128015003a066c46f83072226011c0c4800100760ad4227825307f900eea128015003a066c889800111be06241298402803b005401e8001003a45fc218822d01020a440f0854702720d9405f80c7007640ec029805506ed014e00a8001003a02040f0854707a208b401e917f086204e41488365017e031c058803b17d640ec37b8087083e059c1b6808b0bae176c047810708ea1b1c9b580ed0002014c3c68509103e20843e69029025e04c419084df13b2102c4e9405389723dca01dc3e3002a059c1b69425224e0aa40308056803b000400e837303fe007600e801502ce509400089111d7e0fe41f4807d07ee0fc414883651a2a00ec02b8053206e01fc35a808d01c2023c16e836b0382) (ReplayFast.packedGroup 6 0x13407d80b92865013600e804d19de02e468140698012157a026c01d02f2339c0118d3d0096050400e81451a7e0eac046809b00fe1a942ed8d1f01fa09846a1404b8282339c01180fb127600747a3815f014a051434f88b707561fc43be8183009a062c025814900d10136421807f1a3e0694026806883073d1c45b87f10efa0eac10d81830316210c03f8e3f034a20aa0c1c56d02920f82052c0fb014a00720bcc0d11a05057e69e821b1cd9050607d805f0207008c0a0801c81f7008c00e80fb0206050633f867d0289040e0118103028a0504224808c820703ec037801c81f703ec08180248293069403f41038046040c0a2814908a602320a4c1030283008c0a2801d01a2063a07dc0230206051400e86791e8e03ec673818903063cd47a18f490fda1112081c1bf01f600742bf81d30e063a847a4826109de361207dc01d1f8603ec08180d10269040e00e8023065a051207dc01d0376008c03f832d0cfe051202cc0d102bd00fe0c980fe804700740118059003a027407d803f019203140128141020615f41f3850282073d1c73986bf054a199413540fb80b2017c0128f7f027e3f12052c0d10065016602c8103033e05241fb8583003a0fac1bc83850012184c046818d0322073c0e986cd013a066c23880fb047201742d88f37014a46ec0bc40a582ce03540a080a50091066e046847d156201740bc85b11c31040e0cf814900b20fdc2c1801d0aa60f941bf855f04860fac1bc83850bea023408181ad0356066c66c819d174e07240d48207009106a6052841e833700740d681a90376073c012819b1e760ebc7a0419b813a0ecc05c819b11c20172073c01101cd066e2d8819b1af506b60d6801c8207052402c838507d6160c2af819f07ee007408181ad838a33940c681d307320272081c14900b20de4046838507d6160c121855f0aa6067c1fb801d035606b466c8102835b00740d481910376502c01283b3013a017405c85b11e823a741308d8083570234142827703532e9c1d78342833f05242c1801d00b20de41f283eb0546064c723845f01fe149429480ff04f20124630414980b20fdc2c181491f8a0e2400283eb0a6a040e046801d174e00240e283af0aa60d0c6c5810282930fac0a4419d96fe305c1008bf0829301641f98148803f007c1538a748337098474e41958932118c23583ce829318ec0124059804600760a4805907ee0072090c011024105ee116800880b33d1c0a481950336067404e817b064e165c04b8093003a15f49df83f51f6a067c1a48058833f3d1c193817b0b2e1824122834d0d8e41a40cf817504e63b9a00ec195033a0074046419d833606720cfc4670f6906767bf8024833706540a4800d003a0a4c0468145255e0b120cac44f0329057e95a8024829305240af419785860fea0bcc179004e04c20c9c515004905267418149032a065c0c980d705861a2a0cbc4d301ae19ec0cac44d0049064e1f5867b088e0c24046418f994e38641d68e1483133d0c67381b11d41060e0118308830332fc6728261193d05ee0bd86690cb63bb20bdcee70cba3cea0b4cd6104b637ba0a7ce0f0426382a0a2c3cb0406023202acc7b1f4a1792000c09d011a030405b80cf019608840ed81df0596000401981450b62021c024805d083a09e43768493049a01520a0cfb9071d04de1d6808c81b7036c106813701fd04b6856808c824700440914117804e0d0408b41278baa364437684cb287e020c362820b0a9e136a08bc833013a11546c68a35096e0e8c2884105855a4e642c090cf045e116a054c0a9020a3a54366819e81530044083409d822e027409f8140813b05ec046808f022e05a40a7812d07b21134054872b0a2614a429f900b091e124c24a897b22920d2c7d087610602049c04b80b9013a036a0a7c8e1029e1b8c22c84bf1406214c0c0412d802204b20c0c08f11c2053c371919d23ea1a749cc815482f73dfc08bc1170302049208bc011077a041c08b808f0a5205a40bd418180220ef408392f5006105ee0868017029d045e0088031011a12d404780272202041a07cc0f902a10006000811682f30004125406f800201ba0bbc001032904960008124820b00040824175800207a205ac001016905ce000838a80cf0004033417180020e9a0a0c001028105a6000830a82c700041b7415d800209fa0acc00107890556000822482a7000411340178002005a0a8c00103cd039e00080e6829f000418a414d800223ca09ec001144104ee000888a8273000448e413180020572097c001154104b60008af0824700044de412180022bba08fc00115f1046e0008b06822b000457f411380022a92087c0011629042e00089c0820f00044e140ef8002271a06fc001135503760008afa80af0004584400d80ae183c1fb8023001a13fc27984f909da04a474140578046015c0af4059850e079202bc02300ae07941f682870d11015e1f6802307fe1a22011c05700b2008c1e64059804610140064023801a0fdc307802300af0a54142402389e613e427f84ed025230aa006c02300ae0034000846900b223cc7ec400d801a008a02bc02300ae003653b82950019015e011858307d6003402b800b052a00e406e91b90b82037c74140dd80020a540f78e8280a7058c78f4023889e015c029858b001a195c0af81bb03a6123406e8d451d42)) (q (ReplayFast.packedGroup 6 0xfdc00f800f009215e400f802902ce244403e85c702b5012600f83f1079500a600081f6803f00040a5801f0002146c014942d072a03fa022c0750a9900de000851b011200b607f8e82805300040a68037003a0e1c5b6401f80020442007c0810a69000683e801f0002003c0148055009d00a600f80010505007e000800900de007c000800908e6003c22483cb07ee01a200fc08d005a00040048473003a0184007809d003e00a402d805d0b6210341f88f568077009c03c4029803e0274014808d0002002406989110b6a37a200fc001003d00a6000800908e6184c31280610a36027406880c50076074c14282b1197a00a43a4403b811a003c029805f0b620114142805900ba073c024402d80020024239800f080e01f4234802d011a017c068800100120efc048402d800200242038337089208aa014c6c107dd000613e851b07c60b3428d872507c6000400e80870a6a02142fc809d00da020c007802901a201fc0948e671a5200ec016407f8a52039c5b340298a6a021439280870a360afc0148217170a03fa000c0870a6a02144bd85f91c8e01fc0b580cf0196074403a853b000214ac08c823c80db003c28d86bf0bfe490c392812900da022c34f8219019e0072045d2430a361c942ff812900da1afc12f40838872020c045872500fe003c28d8095017202dc7238197003a1a7c3b581d3009a08747164095810e149c13c841d083e192424c81288117021c05980c90651020e03f851b010602cc064806107b2025c0048421063e06140ad4083887201fc0078ba703a201a60cc801c80bf0074029804d040a331a029cf371a9e0814766404981c205ba007c00f07c5007e0378008801f1c9400784250a363f9400f84f909e613f402492b50aee031454b8ccd008a014a024c061001a003c28d805f012e0d2c024405f801e1094666828f00b33f143668468803f3f940308425003e149c53c906907b2119403684d100b2333200fc00d001e3f9421280490f1609742bb83dd003e021c7d8830e80a703fc004401f8a6a0022007c425001a01fc03a805f001e00240e983cb07ee014a007c05f0012003403f8075084a074c1e584690a360b8c00787e50fc60e5c3a6400f80be0024006807f00ea10940e983cb08d208ac0dd80610166007c007829f0159017e006809d00fe01d400e805f00c2109428d808705e60df4034848f093a126c24c83d7032a34c40e385f905c60762034c4250a36021c179837d001a027403f8075003a017c03083a101fe1024171944104ca15cc06294071f4e017405d8123085605c202fc5250a4e053402f406182ce05ac004405f80220c74097842b022501663a180e480a7073c0294055818a0a02026cd491932353c1e5813680970044026800b02aa012c0b98011016a01540a982b70882054428983d90672485402c87a7022a21e40b0809480b303d42869215030e1e7c04580e280ab002c0aa804b02e618c402a887501f10156025801100aa046c02c800b011d016602586570022015408d805d02e618cc938815102ae0adc9ad4055809605cc02e86e100ca14240a886c9023a207c02a8339103a0d8c047800d1de901568408fb70022012c0b9806502a204741928759028618bc030809b103a4914047404b80960044026c0a702a2499408d404b9efe0234470805d0022002c0aa85b1004e054425d804b06e204fc08a80b111ea054c0ba880f071a0ec2025cf7f0016055404688e100ba4cac42d8fff22861dbc99285ac807312cc851846c8033003400c808304ad00ce297808c80532e0c10b82be801b09a4006829501a600a41348039006600fc190811d0f224ed419987a300ba1edc9e789cb0c5e03c40a9403f8642054201cc269006600a4008829501a609a4190810f287603ba019c3b90039003630f800d089e027c1ef4029807200cc01480c500be09a2019c2950052034c06280cb04d219f401983c10a9200740be828a806719f413480290196007414a80c501a200cc14283cb011a10340cc83af02fd00ce1348419005309a414a8039006619cc33e803f00520304059801d01a602f402581b70541012e6af8dd904b6372a014c03f007200a4134403f806619fc01c826909a608b401f403384d200e401983cd04d100fe06a80b7018219fc33e8269052a465c24b84a5185614d43b683c7001a0da2012cef7075a3bf2011c0d709a63a0a00ec023003a00fc01289130095009600e803f004a1afc026867700aa031409a40558af201a2026c01d007e008c0254025803a00fc0118025009703240a24025807e007401281030799009600e803f018a02cc0648025038e0604025801d007e03240628025045a071c0598023009a01546bf82611d3501567a380c50166032470b842f1ac1013600e804d007d012e01f801d009601360628e1c809700fc00e80b3018a05a2012c055004900fe07d80a501d235ac01f8e490096095471f404b8046012c0a286a50039012e07d803f009a03f400e403f8282007402c804b0bf203ec0748bef17e2008c0a08145007e138a074c141003a01fc0a08023003a03a402c814481d30524025801d0a6a021c2fc80a50282008c27181c703261c942f88ccd01d203441578bcb229105260a0801d0292013467380a501f60a3410080231d7215d449d801d07c22e9c07ec0d128650296025801d1c8e) (q (ReplayFast.packedGroup 5 0x1a74856914300cd0016007801100e2307c43987f50006017437190f10119000e00780650022000c0388c1f10e6427c0028831027900160078003002201c460f8871000a417c046801100e2195c01d800700961c5c49f81e30442026400d823501560f6421c8278800f00040fd8221013200ba002cf93002201d407b844901e6019a001c00f004e0044050852b021a003c0138449001e0194008811f01ea14340138003000a05dc00a801f17ea001a00fc4cb27fa0f1c031837100710056008817700ca047c07a81a1000f36944b0895a800b003c0328011023e009c03a82e106e2262a001c011003e009c26580a10cae001400380730006176c53a40038006009c21381a3000e0194008811f01ea02840bb8da500864d3402083cb090a479c4fe8014803f009c26586ed00ca004405080ab087a0e44529903f1f3e03642748177187601440808035023e03d46d2400f80460ccc007801f25a6049200fc02500ba007c0258529005a1b1c009803717da043404640378d8e00447448112805b145c22f802500ba0ccc00890ad0bd602341c28bed027203ac046811d0cae00440908163100500961998f7b0f423edc40f881b004900a634e86a3215e012a012d0d30fea004474a932b2286044c046811f269e366a011c1710a12008c3c688231b6e40943fa80f50d3a0cc409681b8803b000400e402382e20174008906d150203b407a80df281606e200fc0010055007601f801c801f003c0ac93df02e1003e90d83330022455c02b40098a521bcc254400187c6187c00080090a3600f4865400987c6003c1fb808d001202fc0638001045a100400e400f87c6003c00f85c7122205ea00fc3e3001e15e4030801f02b601f200fc17b07c5003e1f1801f07ee002400f80bf003a0004063800f03f20f2c04683e30046009401483ab045a3b32014c22d1d91009605f801d03f20dd2011c0bf003a07e406383cb011a008c1d483af045a3312011c0bf018e08b4663400f879602340078023004a334a011c3a9075e3342007c3cb001e023200fc001003e146c06d83e2803f0f8c2c2801f008a007c22483e30002008a00fc3e30c3e00b4014809d089a0234000878b0aee01747e285b1003d00b6014852507c60004004851b019a14e4247802c80530f8c00481310a5600da00fc01d003e0844007cefd001e335200fc04d05ce326a007c3ab1df100260008009001e07743a382cf029e37f2007c01f0002025c004874706c204ca004c01f012614d400f83f70126003c05780c300c200040048911062e04ac03a81a7011a4ad420780a2801f007c007801f00520fdc046801d00020fc42004029803e) (ReplayFast.packedGroup 4 0xc00080050016023c013800d00960024003400d811e238402e80270022282c0b280dc8017002c002c0050002000c008811700e1001600080030ea2023c03c800d05260da2000c00111c2000400180050096000c008800f006204e408591751d123dec02b80210f4201dc869813d024e070c046400f8096000c3c6881f10463edc869809d1ef612e42878011027648fc9448159004201ec03b8019024600cc0694005a0fa0272000c00f0002005c02e4001801e0014000805d00060044083817102da448c812400f800a00040018011001e2324083400f800a0004001833311920174008808f01524e62002c04b0a1e0174001809d000a005c0848171097236dc01086e30f1a4094076881f10461a747fa87f521a6304c80485a900c600740ae829b08760b9402380d2800b000c005809c8007195c0018005001e005402e85ad0026282c02540138002006c046802b0026017200dc5151b41005647080028027004c7bd815925424caa009c06b0f41003e09f800280130ab49cc8581098e3e1c000845f0d9a004c0828423028e0e4c0044007a73223840de4005a8ae000e0078005004e000c02e80650022059408f802922290016007801100e2307c43990d30fea000c02e8005233a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33176 : (runProg 6 (evenMask 217) (s33176,get4 s33176 0) p33176).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H4_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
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
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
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
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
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
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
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
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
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
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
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
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1539 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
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
  have Z1777 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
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
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1843 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1844 := (m.upC 35 0 [34, 39, 3] (by decide))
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
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1883 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2009 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2075 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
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
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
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
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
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
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2548 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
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
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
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
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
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
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3370 := (m.bitC 4 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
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
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4189 := (m.poolC true [14, 19] [16] 0 0 (by decide))
  have Z4191 := (m.poolC true [14, 19] [32] 0 0 (by decide))
  have Z4193 := (m.poolC true [14, 21] [16] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4233 := (m.poolC true [14, 47] [16] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4237 := (m.poolC true [14, 55] [16] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4245 := (m.poolC true [14, 61] [16] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4329 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4429 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4445 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4461 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4581 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4681 := (m.poolC true [41, 59] [16] 0 0 (by decide))
  have Z4682 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4685 := (m.poolC true [41, 61] [16] 0 0 (by decide))
  have Z4687 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4697 := (m.poolC true [47, 59] [16] 0 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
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
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6061 := (m.poolC false [5, 27] [40] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 54] [40] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6097 := (m.poolC false [5, 63] [40] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6245 := (m.poolC false [15, 23] [40] 0 0 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6247 := (m.poolC false [15, 23] [46] 0 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6253 := (m.poolC false [15, 27] [40] 0 0 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6261 := (m.poolC false [15, 30] [40] 0 0 (by decide))
  have Z6263 := (m.poolC false [15, 30] [46] 0 0 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6269 := (m.poolC false [15, 39] [40] 0 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6281 := (m.poolC false [15, 54] [40] 0 0 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6324 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6453 := (m.poolC false [23, 27] [40] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6461 := (m.poolC false [23, 30] [40] 0 0 (by decide))
  have Z6463 := (m.poolC false [23, 30] [46] 0 0 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 39] [40] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [40] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6533 := (m.poolC false [27, 29] [40] 0 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6545 := (m.poolC false [27, 39] [40] 0 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6565 := (m.poolC false [27, 63] [40] 0 0 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6629 := (m.poolC false [33, 39] [40] 0 0 (by decide))
  have Z6654 := (m.poolC false [39, 51] [40] 1 0 (by decide))
  have Z6657 := (m.poolC false [39, 53] [40] 0 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [40] 0 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6697 := (m.poolC false [53, 63] [40] 0 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6705 := (m.poolC false [54, 63] [40] 0 0 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 30] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h12 h14 h16 h23 h27 h28 h64 h72 h76 h78 h87 h93 h94 h102 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u91 := (R u27 Z1360 27)
  have u29 := (R u93 Z1466 93)
  have u38 := (R u102 Z1943 102)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u11 := (R u43 (R u27 (R u12 Z522 12) 27) 43)
  have good : Claims4 f s33176 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),Z3684,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1101,Z5321,Z1101,Z1101⟩,⟨(R u102 Z1993 102),Z6340,(R u102 Z1993 102),(R u102 Z1993 102)⟩,⟨(R u113 Z2725 113),(R Z7335 u16 16),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u65 Z226 65),Z4194,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1219,Z5493,Z1219,Z1219⟩,⟨Z2206,Z6674,Z2206,Z2206⟩,⟨Z2885,(R (R Z7488 u64 64) u128 128),Z2885,Z2885⟩⟩,⟨⟨(R (R Z507 u76 76) u78 78),Z4458,(R (R Z507 u76 76) u78 78),(R (R Z507 u76 76) u78 78)⟩,⟨(R u93 Z1506 93),Z5778,(R u93 Z1506 93),(R u93 Z1506 93)⟩,⟨(R u109 Z2328 109),(R (R Z6922 u16 16) u28 28),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R (R Z3078 u28 28) u64 64),Z7675,(R (R Z3078 u28 28) u64 64),(R (R Z3078 u28 28) u64 64)⟩⟩,⟨⟨Z922,Z4732,Z922,Z922⟩,⟨Z1772,Z6072,Z1772,Z1772⟩,⟨(R u113 Z2553 113),(R Z7140 u94 94),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3373⟩⟩,⟨⟨⟨Z35,Z3759,Z35,Z35⟩,⟨Z1119,Z5377,Z1119,Z1119⟩,⟨Z2047,(R Z6453 u28 28),Z2047,Z2047⟩,⟨Z2775,(R (R (R (R Z7369 u16 16) u64 64) u94 94) u128 128),Z2775,Z2775⟩⟩,⟨⟨(R u23 Z320 23),Z4239,(R u23 Z320 23),(R u23 Z320 23)⟩,⟨(R u93 Z1287 93),Z5610,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u107 Z2236 107),Z6745,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z2957,(R (R (R Z7538 u64 64) u94 94) u128 128),Z2957,Z2957⟩⟩,⟨⟨(R u109 Z657 109),Z4573,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u14 Z1539 14),Z5810,(R u14 Z1539 14),(R u14 Z1539 14)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R (R Z6958 u64 64) u128 128),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨(R u109 Z3137 109),(R Z7745 u28 28),(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨(R Z986 u91 91),Z5217,(R Z986 u91 91),(R Z986 u91 91)⟩,⟨Z1841,(R Z6134 u94 94),Z1841,Z1841⟩,⟨(R u113 Z2614 113),(R (R Z7201 u64 64) u128 128),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3463⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3817,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u23 Z1150 23),Z5410,(R u23 Z1150 23),(R u23 Z1150 23)⟩,⟨(R u72 Z2084 72),Z6484,(R u72 Z2084 72),(R u72 Z2084 72)⟩,⟨Z2816,Z7406,Z2816,Z2816⟩⟩,⟨⟨(R u72 Z391 72),Z4296,(R u72 Z391 72),(R u72 Z391 72)⟩,⟨Z1335,Z5638,Z1335,Z1335⟩,⟨(R u107 Z2269 107),Z6801,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z2985,(R (R (R Z7604 u64 64) u94 94) u128 128),Z2985,Z2985⟩⟩,⟨⟨(R (R Z749 u11 11) u16 16),Z4652,(R (R Z749 u11 11) u16 16),(R (R Z749 u11 11) u16 16)⟩,⟨(R u93 Z1614 93),Z5858,(R u93 Z1614 93),(R u93 Z1614 93)⟩,⟨(R Z2486 u128 128),(R Z7005 u94 94),(R Z2486 u128 128),(R Z2486 u128 128)⟩,⟨(R Z3184 u64 64),(R Z7788 u94 94),(R Z3184 u64 64),(R Z3184 u64 64)⟩⟩,⟨⟨Z1019,Z5272,Z1019,Z1019⟩,⟨Z1879,(R Z6247 u16 16),Z1879,Z1879⟩,⟨Z2661,Z7278,Z2661,Z2661⟩,Z3551⟩⟩,⟨⟨⟨Z139,Z3868,Z139,Z139⟩,⟨(R u23 Z1167 23),Z5464,(R u23 Z1167 23),(R u23 Z1167 23)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z6580 u94 94),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2847,(R (R Z7443 u64 64) u128 128),Z2847,Z2847⟩⟩,⟨⟨(R u1 Z423 1),Z4362,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R (R u27 Z1382 27) u28 28),Z5755,(R (R u27 Z1382 27) u28 28),(R (R u27 Z1382 27) u28 28)⟩,⟨(R u45 Z2311 45),(R Z6850 u94 94),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R u43 Z3005 43),(R Z7647 u28 28),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4696,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R Z1675 u94 94) u128 128),Z5984,(R (R Z1675 u94 94) u128 128),(R (R Z1675 u94 94) u128 128)⟩,⟨(R u113 Z2521 113),(R (R Z7059 u16 16) u94 94),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨(R Z3260 u128 128),(R (R Z7847 u64 64) u128 128),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨Z1035,Z5301,Z1035,Z1035⟩,⟨(R u109 Z1931 109),(R (R (R Z6289 u16 16) u64 64) u128 128),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2677,(R (R Z7311 u16 16) u94 94),Z2677,Z2677⟩,Z3618⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3707,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1105,Z5325,Z1105,Z1105⟩,⟨Z2009,(R Z6364 u28 28),Z2009,Z2009⟩,⟨Z2749,(R (R (R Z7342 u16 16) u64 64) u128 128),Z2749,Z2749⟩⟩,⟨⟨Z244,Z4204,Z244,Z244⟩,⟨Z1240,Z5497,Z1240,Z1240⟩,⟨(R u43 Z2217 43),(R (R Z6697 u64 64) u128 128),(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨(R Z2890 u128 128),(R Z7503 u94 94),(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩,⟨⟨(R (R Z511 u76 76) u78 78),Z4464,(R (R Z511 u76 76) u78 78),(R (R Z511 u76 76) u78 78)⟩,⟨(R (R u93 Z1514 93) u94 94),Z5782,(R (R u93 Z1514 93) u94 94),(R (R u93 Z1514 93) u94 94)⟩,⟨(R u45 (R u14 Z2333 14) 45),(R Z6927 u16 16),(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,⟨(R Z3099 u128 128),(R (R Z7681 u64 64) u128 128),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨Z930,Z5199,Z930,Z930⟩,⟨Z1781,Z6086,Z1781,Z1781⟩,⟨(R u113 Z2557 113),(R (R Z7151 u64 64) u128 128),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3433⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3763,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1127,Z5381,Z1127,Z1127⟩,⟨Z2055,Z6461,Z2055,Z2055⟩,⟨(R u102 Z2779 102),(R (R (R Z7376 u16 16) u64 64) u128 128),(R u102 Z2779 102),(R u102 Z2779 102)⟩⟩,⟨⟨(R u72 Z333 72),Z4245,(R u72 Z333 72),(R u72 Z333 72)⟩,⟨Z1307,Z5614,Z1307,Z1307⟩,⟨(R u107 Z2241 107),(R Z6771 u16 16),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z2965,Z7561,Z2965,Z2965⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4580,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u27 Z1578 27),Z5841,(R u27 Z1578 27),(R u27 Z1578 27)⟩,⟨(R u109 (R u107 Z2420 107) 109),Z6963,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨(R u109 Z3145 109),(R (R (R Z7765 u28 28) u64 64) u128 128),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨Z992,Z5221,Z992,Z992⟩,⟨Z1849,Z6174,Z1849,Z1849⟩,⟨Z2628,(R Z7228 u28 28),Z2628,Z2628⟩,Z3489⟩⟩,⟨⟨⟨Z88,Z3842,Z88,Z88⟩,⟨(R u23 Z1154 23),Z5414,(R u23 Z1154 23),(R u23 Z1154 23)⟩,⟨(R u102 (R u72 Z2088 72) 102),(R (R Z6492 u64 64) u128 128),(R u102 (R u72 Z2088 72) 102),(R u102 (R u72 Z2088 72) 102)⟩,⟨Z2827,(R Z7414 u94 94),Z2827,Z2827⟩⟩,⟨⟨(R u72 Z395 72),Z4318,(R u72 Z395 72),(R u72 Z395 72)⟩,⟨Z1342,Z5642,Z1342,Z1342⟩,⟨(R u107 Z2274 107),Z6813,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z2989,Z7613,Z2989,Z2989⟩⟩,⟨⟨Z758,Z4672,Z758,Z758⟩,⟨(R (R Z1647 u28 28) u64 64),Z5862,(R (R Z1647 u28 28) u64 64),(R (R Z1647 u28 28) u64 64)⟩,⟨(R u113 Z2508 113),Z7016,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨(R (R Z3207 u94 94) u128 128),(R (R (R Z7795 u64 64) u94 94) u128 128),(R (R Z3207 u94 94) u128 128),(R (R Z3207 u94 94) u128 128)⟩⟩,⟨⟨Z1023,Z5276,Z1023,Z1023⟩,⟨Z1885,(R (R Z6258 u16 16) u94 94),Z1885,Z1885⟩,⟨Z2665,(R (R Z7292 u64 64) u128 128),Z2665,Z2665⟩,Z3561⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3876,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u23 Z1172 23),Z5469,(R u23 Z1172 23),(R u23 Z1172 23)⟩,⟨Z2175,(R Z6592 u94 94),Z2175,Z2175⟩,⟨Z2856,(R (R (R Z7452 u28 28) u64 64) u128 128),Z2856,Z2856⟩⟩,⟨⟨(R u65 Z446 65),Z4429,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1450,Z5759,Z1450,Z1450⟩,⟨(R u109 Z2315 109),(R (R Z6873 u64 64) u128 128),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u43 (R u27 Z3018 27) 43),(R Z7655 u94 94),(R u43 (R u27 Z3018 27) 43),(R u43 (R u27 Z3018 27) 43)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4700,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u49 (R u1 Z1694 1) 49),Z6034,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u49 Z2526 49),(R (R (R Z7067 u16 16) u64 64) u128 128),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3317⟩,⟨⟨Z1040,Z5305,Z1040,Z1040⟩,⟨(R u102 Z1979 102),Z6302,(R u102 Z1979 102),(R u102 Z1979 102)⟩,⟨(R u49 Z2682 49),(R Z7320 u16 16),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3713,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1109,Z5347,Z1109,Z1109⟩,⟨Z2021,Z6392,Z2021,Z2021⟩,⟨Z2764,(R (R (R (R Z7361 u16 16) u28 28) u64 64) u128 128),Z2764,Z2764⟩⟩,⟨⟨(R u72 Z276 72),Z4220,(R u72 Z276 72),(R u72 Z276 72)⟩,⟨(R u72 Z1244 72),Z5501,(R u72 Z1244 72),(R u72 Z1244 72)⟩,⟨(R u107 Z2227 107),(R (R Z6708 u64 64) u128 128),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u49 Z2902 49),(R (R Z7522 u28 28) u94 94),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R (R (R u12 (R Z586 u11 11) 12) u16 16) u28 28),Z4556,(R (R (R u12 (R Z586 u11 11) 12) u16 16) u28 28),(R (R (R u12 (R Z586 u11 11) 12) u16 16) u28 28)⟩,⟨(R u93 Z1518 93),Z5786,(R u93 Z1518 93),(R u93 Z1518 93)⟩,⟨(R u109 Z2356 109),Z6934,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R Z3103 u128 128),(R (R Z7687 u64 64) u128 128),(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨Z934,Z5205,Z934,Z934⟩,⟨(R u107 Z1815 107),Z6094,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2578 49),(R (R Z7172 u64 64) u128 128),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3439⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3773,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1134,Z5402,Z1134,Z1134⟩,⟨(R (R Z2075 u8 8) u38 38),Z6468,(R (R Z2075 u8 8) u38 38),(R (R Z2075 u8 8) u38 38)⟩,⟨Z2795,(R (R (R Z7387 u16 16) u64 64) u128 128),Z2795,Z2795⟩⟩,⟨⟨(R u72 Z381 72),Z4252,(R u72 Z381 72),(R u72 Z381 72)⟩,⟨Z1315,Z5620,Z1315,Z1315⟩,⟨(R u43 Z2245 43),(R Z6783 u28 28),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z2973,(R (R Z7577 u64 64) u128 128),Z2973,Z2973⟩⟩,⟨⟨(R (R u14 Z693 14) u16 16),Z4584,(R (R u14 Z693 14) u16 16),(R (R u14 Z693 14) u16 16)⟩,⟨Z1582,Z5846,Z1582,Z1582⟩,⟨(R Z2457 u16 16),(R Z6973 u94 94),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3158,(R Z7776 u94 94),Z3158,Z3158⟩⟩,⟨⟨Z999,Z5242,Z999,Z999⟩,⟨Z1858,(R Z6198 u94 94),Z1858,Z1858⟩,⟨Z2645,(R (R Z7248 u28 28) u94 94),Z2645,Z2645⟩,Z3496⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3854,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u23 Z1158 23),Z5434,(R u23 Z1158 23),(R u23 Z1158 23)⟩,⟨Z2092,(R Z6552 u28 28),Z2092,Z2092⟩,⟨(R Z2837 u87 87),(R (R Z7422 u64 64) u128 128),(R Z2837 u87 87),(R Z2837 u87 87)⟩⟩,⟨⟨(R u72 Z399 72),Z4332,(R u72 Z399 72),(R u72 Z399 72)⟩,⟨Z1349,Z5646,Z1349,Z1349⟩,⟨(R u45 Z2299 45),Z6822,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z2993,(R (R Z7622 u64 64) u128 128),Z2993,Z2993⟩⟩,⟨⟨Z775,Z4683,Z775,Z775⟩,⟨(R (R (R Z1651 u16 16) u28 28) u64 64),Z5866,(R (R (R Z1651 u16 16) u28 28) u64 64),(R (R (R Z1651 u16 16) u28 28) u64 64)⟩,⟨(R u113 Z2512 113),Z7023,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3211,(R (R Z7817 u64 64) u128 128),Z3211,Z3211⟩⟩,⟨⟨Z1027,Z5282,Z1027,Z1027⟩,⟨Z1889,(R Z6264 u16 16),Z1889,Z1889⟩,⟨Z2669,(R Z7299 u16 16),Z2669,Z2669⟩,Z3575⟩⟩,⟨⟨⟨(R u72 Z179 72),Z3882,(R u72 Z179 72),(R u72 Z179 72)⟩,⟨(R u23 Z1203 23),Z5475,(R u23 Z1203 23),(R u23 Z1203 23)⟩,⟨Z2196,(R (R (R Z6600 u64 64) u94 94) u128 128),Z2196,Z2196⟩,⟨Z2869,(R Z7456 u94 94),Z2869,Z2869⟩⟩,⟨⟨(R u14 (R u12 Z470 12) 14),Z4445,(R u14 (R u12 Z470 12) 14),(R u14 (R u12 Z470 12) 14)⟩,⟨(R (R Z1460 u76 76) u91 91),Z5770,(R (R Z1460 u76 76) u91 91),(R (R Z1460 u76 76) u91 91)⟩,⟨(R u109 Z2320 109),Z6893,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u107 Z3037 107),Z7660,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨Z894,Z4704,Z894,Z894⟩,⟨Z1731,Z6044,Z1731,Z1731⟩,⟨(R u49 Z2530 49),(R Z7098 u94 94),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3328⟩,⟨⟨(R u93 Z1077 93),Z5309,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u102 Z1985 102),(R Z6316 u94 94),(R u102 Z1985 102),(R u102 Z1985 102)⟩,⟨(R u49 Z2693 49),(R Z7324 u16 16),(R u49 Z2693 49),(R u49 Z2693 49)⟩,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3735,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1113,Z5351,Z1113,Z1113⟩,⟨Z2041,Z6420,Z2041,Z2041⟩,⟨Z2771,(R (R Z7365 u16 16) u94 94),Z2771,Z2771⟩⟩,⟨⟨(R u102 (R u72 Z289 72) 102),Z4234,(R u102 (R u72 Z289 72) 102),(R u102 (R u72 Z289 72) 102)⟩,⟨(R Z1249 u87 87),Z5506,(R Z1249 u87 87),(R Z1249 u87 87)⟩,⟨(R u107 Z2232 107),Z6725,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u113 Z2930 113),(R Z7531 u94 94),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨(R (R (R u12 (R Z590 u11 11) 12) u16 16) u28 28),Z4567,(R (R (R u12 (R Z590 u11 11) 12) u16 16) u28 28),(R (R (R u12 (R Z590 u11 11) 12) u16 16) u28 28)⟩,⟨(R u14 Z1533 14),Z5803,(R u14 Z1533 14),(R u14 Z1533 14)⟩,⟨(R u109 Z2361 109),Z6940,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R u45 Z3113 45),(R (R Z7732 u64 64) u128 128),(R u45 Z3113 45),(R u45 Z3113 45)⟩⟩,⟨⟨(R u27 (R u23 Z954 23) 27),Z5212,(R u27 (R u23 Z954 23) 27),(R u27 (R u23 Z954 23) 27)⟩,⟨(R u107 Z1828 107),(R Z6108 u16 16),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2603 113),(R (R Z7179 u16 16) u94 94),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3455⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3799,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1145 u94 94),Z5406,(R Z1145 u94 94),(R Z1145 u94 94)⟩,⟨(R u102 (R u72 Z2079 72) 102),Z6474,(R u102 (R u72 Z2079 72) 102),(R u102 (R u72 Z2079 72) 102)⟩,⟨(R u23 Z2805 23),(R (R (R Z7397 u16 16) u64 64) u128 128),(R u23 Z2805 23),(R u23 Z2805 23)⟩⟩,⟨⟨(R u72 Z387 72),Z4274,(R u72 Z387 72),(R u72 Z387 72)⟩,⟨Z1325,Z5633,Z1325,Z1325⟩,⟨(R u43 (R u12 Z2249 12) 43),(R (R Z6792 u64 64) u128 128),(R u43 (R u12 Z2249 12) 43),(R u43 (R u12 Z2249 12) 43)⟩,⟨Z2979,(R Z7598 u94 94),Z2979,Z2979⟩⟩,⟨⟨(R (R u14 Z697 14) u16 16),Z4608,(R (R u14 Z697 14) u16 16),(R (R u14 Z697 14) u16 16)⟩,⟨(R u23 Z1592 23),Z5854,(R u23 Z1592 23),(R u23 Z1592 23)⟩,⟨(R Z2482 u128 128),(R Z6983 u94 94),(R Z2482 u128 128),(R Z2482 u128 128)⟩,⟨(R Z3179 u64 64),(R Z7783 u94 94),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z1008,Z5246,Z1008,Z1008⟩,⟨Z1863,(R Z6236 u16 16),Z1863,Z1863⟩,⟨Z2650,(R Z7263 u94 94),Z2650,Z2650⟩,Z3546⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3861,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u23 Z1162 23),Z5439,(R u23 Z1162 23),(R u23 Z1162 23)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R (R Z6566 u28 28) u64 64) u128 128),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2841,Z7430,Z2841,Z2841⟩⟩,⟨⟨(R u72 Z403 72),Z4348,(R u72 Z403 72),(R u72 Z403 72)⟩,⟨(R Z1356 u94 94),Z5650,(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨(R u45 Z2307 45),(R Z6843 u28 28),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z2997,(R (R Z7629 u64 64) u128 128),Z2997,Z2997⟩⟩,⟨⟨Z813,Z4688,Z813,Z813⟩,⟨Z1668,Z5870,Z1668,Z1668⟩,⟨(R u113 Z2516 113),(R (R Z7035 u64 64) u128 128),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨(R Z3236 u64 64),Z7837,(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩,⟨⟨Z1031,Z5296,Z1031,Z1031⟩,⟨(R u109 (R u102 Z1918 102) 109),(R Z6278 u16 16),(R u109 (R u102 Z1918 102) 109),(R u109 (R u102 Z1918 102) 109)⟩,⟨Z2673,(R Z7304 u16 16),Z2673,Z2673⟩,Z3613⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3886,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u23 Z1210 23),Z5479,(R u23 Z1210 23),(R u23 Z1210 23)⟩,⟨Z2202,Z6654,Z2202,Z2202⟩,⟨Z2876,(R (R Z7478 u64 64) u128 128),Z2876,Z2876⟩⟩,⟨⟨(R u14 Z478 14),Z4449,(R u14 Z478 14),(R u14 Z478 14)⟩,⟨(R Z1465 u76 76),Z5774,(R Z1465 u76 76),(R Z1465 u76 76)⟩,⟨(R u109 Z2324 109),(R (R Z6916 u64 64) u128 128),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R Z3073 u64 64),Z7668,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z906,Z4716,Z906,Z906⟩,⟨(R u102 Z1768 102),(R Z6061 u28 28),(R u102 Z1768 102),(R u102 Z1768 102)⟩,⟨(R u113 Z2549 113),(R (R Z7117 u64 64) u128 128),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3353⟩,⟨⟨Z1097,Z5314,Z1097,Z1097⟩,⟨(R u102 Z1989 102),Z6328,(R u102 Z1989 102),(R u102 Z1989 102)⟩,⟨(R u113 Z2714 113),(R Z7330 u16 16),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3654⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3688,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1102,Z5322,Z1102,Z1102⟩,⟨(R u102 Z1994 102),(R (R Z6346 u64 64) u128 128),(R u102 Z1994 102),(R u102 Z1994 102)⟩,⟨(R u113 Z2726 113),(R Z7337 u16 16),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u65 Z232 65),Z4195,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1227 u8 8),Z5494,(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨(R u43 Z2212 43),(R (R Z6688 u64 64) u128 128),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R Z2887 u128 128),(R Z7492 u94 94),(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨(R (R Z508 u76 76) u78 78),Z4460,(R (R Z508 u76 76) u78 78),(R (R Z508 u76 76) u78 78)⟩,⟨(R u93 Z1507 93),Z5779,(R u93 Z1507 93),(R u93 Z1507 93)⟩,⟨Z2329,(R (R Z6923 u16 16) u94 94),Z2329,Z2329⟩,⟨Z3080,(R (R Z7677 u64 64) u128 128),Z3080,Z3080⟩⟩,⟨⟨Z923,Z5193,Z923,Z923⟩,⟨(R u102 Z1774 102),Z6078,(R u102 Z1774 102),(R u102 Z1774 102)⟩,⟨(R u113 Z2554 113),(R Z7141 u94 94),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3375⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3760,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1122,Z5378,Z1122,Z1122⟩,⟨Z2048,(R Z6454 u28 28),Z2048,Z2048⟩,⟨(R u102 Z2776 102),(R Z7371 u16 16),(R u102 Z2776 102),(R u102 Z2776 102)⟩⟩,⟨⟨(R u72 Z328 72),Z4240,(R u72 Z328 72),(R u72 Z328 72)⟩,⟨Z1290,Z5611,Z1290,Z1290⟩,⟨(R u107 Z2238 107),(R Z6764 u16 16),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z2958,Z7543,Z2958,Z2958⟩⟩,⟨⟨(R u109 Z659 109),Z4574,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R Z1541 u29 29),Z5813,(R Z1541 u29 29),(R Z1541 u29 29)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6959,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨(R u109 Z3139 109),(R (R (R Z7747 u28 28) u64 64) u128 128),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨(R (R Z988 u87 87) u91 91),Z5218,(R (R Z988 u87 87) u91 91),(R (R Z988 u87 87) u91 91)⟩,⟨Z1843,Z6140,Z1843,Z1843⟩,⟨(R u113 Z2616 113),(R Z7205 u28 28),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3464⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3823,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u23 Z1151 23),Z5411,(R u23 Z1151 23),(R u23 Z1151 23)⟩,⟨(R u72 Z2085 72),Z6486,(R u72 Z2085 72),(R u72 Z2085 72)⟩,⟨Z2818,(R (R Z7410 u64 64) u128 128),Z2818,Z2818⟩⟩,⟨⟨(R u72 Z392 72),Z4298,(R u72 Z392 72),(R u72 Z392 72)⟩,⟨Z1336,Z5639,Z1336,Z1336⟩,⟨(R u107 Z2270 107),(R Z6809 u94 94),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z2986,Z7608,Z2986,Z2986⟩⟩,⟨⟨(R Z750 u11 11),Z4656,(R Z750 u11 11),(R Z750 u11 11)⟩,⟨(R (R Z1623 u87 87) u91 91),Z5859,(R (R Z1623 u87 87) u91 91),(R (R Z1623 u87 87) u91 91)⟩,⟨(R u49 Z2505 49),(R Z7006 u94 94),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3189,(R (R (R Z7790 u64 64) u94 94) u128 128),Z3189,Z3189⟩⟩,⟨⟨Z1020,Z5273,Z1020,Z1020⟩,⟨Z1882,(R Z6248 u16 16),Z1882,Z1882⟩,⟨Z2662,(R (R Z7282 u64 64) u128 128),Z2662,Z2662⟩,Z3553⟩⟩,⟨⟨⟨Z141,Z3873,Z141,Z141⟩,⟨(R u23 Z1168 23),Z5466,(R u23 Z1168 23),(R u23 Z1168 23)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z6586 u94 94),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2850,(R (R Z7444 u28 28) u94 94),Z2850,Z2850⟩⟩,⟨⟨(R u65 Z434 65),Z4364,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R (R u27 (R Z1383 u11 11) 27) u28 28),Z5756,(R (R u27 (R Z1383 u11 11) 27) u28 28),(R (R u27 (R Z1383 u11 11) 27) u28 28)⟩,⟨(R u45 Z2312 45),(R Z6851 u94 94),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u43 (R u27 Z3009 27) 43),(R (R (R Z7651 u28 28) u64 64) u128 128),(R u43 (R u27 Z3009 27) 43),(R u43 (R u27 Z3009 27) 43)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4697,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R Z1676 u128 128),(R Z5992 u28 28),(R Z1676 u128 128),(R Z1676 u128 128)⟩,⟨(R u49 Z2523 49),(R Z7060 u16 16),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨(R Z3261 u128 128),(R (R Z7850 u64 64) u128 128),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨Z1036,Z5302,Z1036,Z1036⟩,⟨(R u102 Z1970 102),(R (R (R Z6290 u16 16) u64 64) u128 128),(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨Z2678,(R Z7312 u16 16),Z2678,Z2678⟩,Z3619⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3708,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1106,Z5326,Z1106,Z1106⟩,⟨Z2017,(R Z6366 u94 94),Z2017,Z2017⟩,⟨(R Z2757 u38 38),(R (R (R Z7353 u16 16) u28 28) u94 94),(R Z2757 u38 38),(R Z2757 u38 38)⟩⟩,⟨⟨Z247,Z4214,Z247,Z247⟩,⟨(R u72 Z1241 72),Z5498,(R u72 Z1241 72),(R u72 Z1241 72)⟩,⟨(R u43 Z2222 43),(R (R Z6698 u64 64) u128 128),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R Z2891 u128 128),Z7504,(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨(R u107 Z551 107),Z4466,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R (R u93 Z1515 93) u94 94),Z5783,(R (R u93 Z1515 93) u94 94),(R (R u93 Z1515 93) u94 94)⟩,⟨(R u45 Z2335 45),(R Z6930 u16 16),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R Z3100 u128 128),Z7682,(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨Z931,Z5202,Z931,Z931⟩,⟨Z1784,Z6088,Z1784,Z1784⟩,⟨(R u113 Z2558 113),Z7155,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3434⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3764,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1128,Z5384,Z1128,Z1128⟩,⟨Z2057,Z6463,Z2057,Z2057⟩,⟨(R u102 Z2780 102),(R Z7383 u16 16),(R u102 Z2780 102),(R u102 Z2780 102)⟩⟩,⟨⟨(R u72 Z335 72),Z4246,(R u72 Z335 72),(R u72 Z335 72)⟩,⟨Z1312,Z5615,Z1312,Z1312⟩,⟨Z2242,(R (R (R Z6778 u16 16) u64 64) u128 128),Z2242,Z2242⟩,⟨Z2968,(R (R Z7566 u64 64) u128 128),Z2968,Z2968⟩⟩,⟨⟨(R u14 Z677 14),Z4581,(R u14 Z677 14),(R u14 Z677 14)⟩,⟨(R u27 Z1579 27),Z5842,(R u27 Z1579 27),(R u27 Z1579 27)⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6965,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R (R (R Z7767 u28 28) u64 64) u128 128),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z993,Z5237,Z993,Z993⟩,⟨Z1850,Z6176,Z1850,Z1850⟩,⟨Z2633,(R (R Z7237 u64 64) u128 128),Z2633,Z2633⟩,Z3491⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3843,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u23 Z1155 23),Z5415,(R u23 Z1155 23),(R u23 Z1155 23)⟩,⟨(R u102 Z2089 102),(R (R Z6533 u28 28) u94 94),(R u102 Z2089 102),(R u102 Z2089 102)⟩,⟨Z2834,Z7417,Z2834,Z2834⟩⟩,⟨⟨(R u72 Z396 72),Z4329,(R u72 Z396 72),(R u72 Z396 72)⟩,⟨Z1343,Z5643,Z1343,Z1343⟩,⟨(R u107 Z2276 107),(R (R Z6817 u64 64) u128 128),(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z2990,(R (R Z7617 u64 64) u128 128),Z2990,Z2990⟩⟩,⟨⟨Z772,Z4676,Z772,Z772⟩,⟨(R (R (R Z1648 u16 16) u28 28) u64 64),Z5863,(R (R (R Z1648 u16 16) u28 28) u64 64),(R (R (R Z1648 u16 16) u28 28) u64 64)⟩,⟨(R u113 Z2509 113),Z7017,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨(R (R Z3208 u94 94) u128 128),(R (R (R Z7796 u64 64) u94 94) u128 128),(R (R Z3208 u94 94) u128 128),(R (R Z3208 u94 94) u128 128)⟩⟩,⟨⟨Z1024,Z5279,Z1024,Z1024⟩,⟨Z1886,(R (R Z6260 u16 16) u94 94),Z1886,Z1886⟩,⟨Z2666,(R Z7294 u16 16),Z2666,Z2666⟩,Z3564⟩⟩,⟨⟨⟨(R u72 Z173 72),Z3878,(R u72 Z173 72),(R u72 Z173 72)⟩,⟨(R u23 Z1173 23),Z5470,(R u23 Z1173 23),(R u23 Z1173 23)⟩,⟨Z2176,(R Z6594 u94 94),Z2176,Z2176⟩,⟨Z2859,(R Z7453 u94 94),Z2859,Z2859⟩⟩,⟨⟨Z455,Z4430,Z455,Z455⟩,⟨Z1452,Z5760,Z1452,Z1452⟩,⟨(R u109 Z2316 109),Z6886,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u107 Z3028 107),(R Z7656 u94 94),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4701,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z6038 u16 16),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2527 49),(R Z7073 u94 94),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3324⟩,⟨⟨Z1041,Z5306,Z1041,Z1041⟩,⟨(R u102 Z1981 102),Z6304,(R u102 Z1981 102),(R u102 Z1981 102)⟩,⟨(R u49 Z2687 49),(R Z7321 u16 16),(R u49 Z2687 49),(R u49 Z2687 49)⟩,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3716,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1110,Z5348,Z1110,Z1110⟩,⟨Z2022,(R (R Z6400 u64 64) u128 128),Z2022,Z2022⟩,⟨(R u102 Z2768 102),(R (R Z7362 u16 16) u94 94),(R u102 Z2768 102),(R u102 Z2768 102)⟩⟩,⟨⟨(R u102 (R u72 Z277 72) 102),Z4228,(R u102 (R u72 Z277 72) 102),(R u102 (R u72 Z277 72) 102)⟩,⟨Z1245,Z5502,Z1245,Z1245⟩,⟨(R u107 Z2228 107),(R (R Z6712 u64 64) u128 128),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u113 Z2921 113),(R Z7523 u28 28),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R (R u12 (R Z587 u11 11) 12) u16 16),Z4564,(R (R u12 (R Z587 u11 11) 12) u16 16),(R (R u12 (R Z587 u11 11) 12) u16 16)⟩,⟨Z1530,Z5787,Z1530,Z1530⟩,⟨(R u109 (R u102 Z2357 102) 109),Z6935,(R u109 (R u102 Z2357 102) 109),(R u109 (R u102 Z2357 102) 109)⟩,⟨(R Z3104 u128 128),(R (R Z7688 u28 28) u94 94),(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨Z936,Z5206,Z936,Z936⟩,⟨(R u107 Z1818 107),(R (R Z6097 u64 64) u128 128),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2579 49),(R Z7174 u16 16),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3451⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3774,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1140,Z5403,Z1140,Z1140⟩,⟨(R u102 Z2076 102),Z6469,(R u102 Z2076 102),(R u102 Z2076 102)⟩,⟨(R u23 Z2796 23),(R (R (R Z7391 u16 16) u64 64) u128 128),(R u23 Z2796 23),(R u23 Z2796 23)⟩⟩,⟨⟨(R u72 Z382 72),Z4254,(R u72 Z382 72),(R u72 Z382 72)⟩,⟨Z1316,Z5623,Z1316,Z1316⟩,⟨(R u43 (R u12 Z2246 12) 43),(R Z6784 u94 94),(R u43 (R u12 Z2246 12) 43),(R u43 (R u12 Z2246 12) 43)⟩,⟨Z2975,(R Z7579 u94 94),Z2975,Z2975⟩⟩,⟨⟨(R (R u14 Z694 14) u16 16),Z4586,(R (R u14 Z694 14) u16 16),(R (R u14 Z694 14) u16 16)⟩,⟨(R u27 (R u23 Z1589 23) 27),Z5848,(R u27 (R u23 Z1589 23) 27),(R u27 (R u23 Z1589 23) 27)⟩,⟨(R (R Z2458 u16 16) u64 64),Z6974,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3163,(R Z7777 u94 94),Z3163,Z3163⟩⟩,⟨⟨Z1001,Z5243,Z1001,Z1001⟩,⟨Z1859,(R (R Z6230 u64 64) u128 128),Z1859,Z1859⟩,⟨Z2646,(R Z7249 u28 28),Z2646,Z2646⟩,Z3531⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3858,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u23 Z1159 23),Z5436,(R u23 Z1159 23),(R u23 Z1159 23)⟩,⟨(R u72 Z2093 72),(R Z6554 u28 28),(R u72 Z2093 72),(R u72 Z2093 72)⟩,⟨(R Z2838 u87 87),(R Z7424 u28 28),(R Z2838 u87 87),(R Z2838 u87 87)⟩⟩,⟨⟨(R u72 Z400 72),Z4334,(R u72 Z400 72),(R u72 Z400 72)⟩,⟨Z1353,Z5647,Z1353,Z1353⟩,⟨(R u45 Z2300 45),Z6823,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z2994,Z7623,Z2994,Z2994⟩⟩,⟨⟨Z776,Z4684,Z776,Z776⟩,⟨Z1656,Z5867,Z1656,Z1656⟩,⟨(R u113 Z2513 113),(R (R Z7026 u64 64) u128 128),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨(R Z3232 u64 64),Z7833,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z1028,Z5283,Z1028,Z1028⟩,⟨Z1890,(R Z6269 u16 16),Z1890,Z1890⟩,⟨Z2670,(R Z7301 u16 16),Z2670,Z2670⟩,Z3578⟩⟩,⟨⟨⟨(R u72 Z180 72),Z3883,(R u72 Z180 72),(R u72 Z180 72)⟩,⟨(R u23 Z1205 23),Z5476,(R u23 Z1205 23),(R u23 Z1205 23)⟩,⟨Z2197,Z6620,Z2197,Z2197⟩,⟨Z2870,(R Z7457 u94 94),Z2870,Z2870⟩⟩,⟨⟨(R u14 (R u12 Z471 12) 14),Z4446,(R u14 (R u12 Z471 12) 14),(R u14 (R u12 Z471 12) 14)⟩,⟨(R (R Z1462 u76 76) u91 91),Z5771,(R (R Z1462 u76 76) u91 91),(R (R Z1462 u76 76) u91 91)⟩,⟨(R u109 Z2321 109),Z6897,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u107 Z3042 107),Z7661,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨Z901,Z4706,Z901,Z901⟩,⟨(R Z1754 u38 38),Z6046,(R Z1754 u38 38),(R Z1754 u38 38)⟩,⟨(R u49 Z2531 49),Z7099,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3339⟩,⟨⟨(R Z1091 u87 87),Z5310,(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨(R u102 Z1986 102),Z6320,(R u102 Z1986 102),(R u102 Z1986 102)⟩,⟨(R u113 Z2708 113),(R Z7325 u16 16),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3737,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1114,Z5373,Z1114,Z1114⟩,⟨Z2043,Z6440,Z2043,Z2043⟩,⟨(R u102 Z2772 102),(R (R Z7366 u16 16) u94 94),(R u102 Z2772 102),(R u102 Z2772 102)⟩⟩,⟨⟨Z300,Z4235,Z300,Z300⟩,⟨Z1254,Z5507,Z1254,Z1254⟩,⟨(R u107 Z2233 107),Z6726,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z2942,(R Z7532 u94 94),Z2942,Z2942⟩⟩,⟨⟨Z618,Z4568,Z618,Z618⟩,⟨(R u14 Z1535 14),Z5805,(R u14 Z1535 14),(R u14 Z1535 14)⟩,⟨(R u109 (R u102 Z2363 102) 109),Z6942,(R u109 (R u102 Z2363 102) 109),(R u109 (R u102 Z2363 102) 109)⟩,⟨(R u45 Z3117 45),(R (R Z7736 u28 28) u94 94),(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩,⟨⟨(R (R Z983 u87 87) u91 91),Z5213,(R (R Z983 u87 87) u91 91),(R (R Z983 u87 87) u91 91)⟩,⟨(R u107 Z1830 107),Z6112,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2604 113),(R Z7182 u16 16),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3456⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3800,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1146 u94 94),Z5407,(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨Z2081,Z6476,Z2081,Z2081⟩,⟨(R u23 Z2806 23),Z7399,(R u23 Z2806 23),(R u23 Z2806 23)⟩⟩,⟨⟨(R u72 Z388 72),Z4276,(R u72 Z388 72),(R u72 Z388 72)⟩,⟨Z1326,Z5634,Z1326,Z1326⟩,⟨(R u43 Z2250 43),Z6794,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z2982,(R Z7599 u94 94),Z2982,Z2982⟩⟩,⟨⟨Z724,Z4612,Z724,Z724⟩,⟨(R u93 Z1601 93),Z5855,(R u93 Z1601 93),(R u93 Z1601 93)⟩,⟨Z2483,(R (R (R Z7000 u28 28) u64 64) u128 128),Z2483,Z2483⟩,⟨(R Z3181 u64 64),(R Z7784 u94 94),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z1016,Z5268,Z1016,Z1016⟩,⟨Z1864,(R Z6244 u16 16),Z1864,Z1864⟩,⟨Z2651,(R (R (R Z7264 u64 64) u94 94) u128 128),Z2651,Z2651⟩,Z3547⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3863,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u23 Z1164 23),Z5440,(R u23 Z1164 23),(R u23 Z1164 23)⟩,⟨(R u45 (R u43 Z2114 43) 45),(R (R (R Z6568 u28 28) u64 64) u128 128),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨Z2843,(R (R Z7433 u64 64) u128 128),Z2843,Z2843⟩⟩,⟨⟨(R u72 Z404 72),Z4350,(R u72 Z404 72),(R u72 Z404 72)⟩,⟨(R Z1358 u94 94),Z5651,(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨(R u45 Z2308 45),(R (R (R Z6847 u28 28) u64 64) u128 128),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z2998,(R (R Z7631 u64 64) u128 128),Z2998,Z2998⟩⟩,⟨⟨(R u72 Z823 72),Z4692,(R u72 Z823 72),(R u72 Z823 72)⟩,⟨(R Z1672 u94 94),Z5871,(R Z1672 u94 94),(R Z1672 u94 94)⟩,⟨(R u113 Z2517 113),(R (R Z7036 u64 64) u128 128),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3237,(R (R Z7839 u64 64) u128 128),Z3237,Z3237⟩⟩,⟨⟨Z1032,Z5298,Z1032,Z1032⟩,⟨(R u109 (R u102 Z1924 102) 109),(R Z6280 u16 16),(R u109 (R u102 Z1924 102) 109),(R u109 (R u102 Z1924 102) 109)⟩,⟨Z2674,(R (R (R Z7306 u16 16) u64 64) u128 128),Z2674,Z2674⟩,Z3614⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4189,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1212,Z5480,Z1212,Z1212⟩,⟨Z2203,Z6657,Z2203,Z2203⟩,⟨Z2878,Z7479,Z2878,Z2878⟩⟩,⟨⟨Z495,Z4450,Z495,Z495⟩,⟨(R u93 Z1503 93),Z5775,(R u93 Z1503 93),(R u93 Z1503 93)⟩,⟨(R u109 Z2325 109),(R Z6917 u16 16),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R (R Z3075 u28 28) u64 64),(R (R Z7672 u64 64) u128 128),(R (R Z3075 u28 28) u64 64),(R (R Z3075 u28 28) u64 64)⟩⟩,⟨⟨Z907,Z4720,Z907,Z907⟩,⟨(R u102 Z1769 102),(R Z6062 u28 28),(R u102 Z1769 102),(R u102 Z1769 102)⟩,⟨(R u113 Z2550 113),(R (R Z7128 u28 28) u94 94),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3357⟩,⟨⟨Z1098,Z5317,Z1098,Z1098⟩,⟨(R u102 Z1990 102),Z6332,(R u102 Z1990 102),(R u102 Z1990 102)⟩,⟨(R u113 Z2718 113),(R (R (R Z7331 u16 16) u64 64) u128 128),(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3656⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3690,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1103,Z5323,Z1103,Z1103⟩,⟨(R u102 Z1995 102),(R (R Z6348 u64 64) u128 128),(R u102 Z1995 102),(R u102 Z1995 102)⟩,⟨Z2734,(R Z7338 u16 16),Z2734,Z2734⟩⟩,⟨⟨(R u65 Z237 65),Z4196,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1238,Z5495,Z1238,Z1238⟩,⟨(R u43 Z2213 43),Z6692,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R Z2888 u128 128),(R (R Z7500 u64 64) u128 128),(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨(R Z509 u76 76),Z4461,(R Z509 u76 76),(R Z509 u76 76)⟩,⟨(R u93 Z1510 93),Z5780,(R u93 Z1510 93),(R u93 Z1510 93)⟩,⟨(R u45 Z2330 45),(R Z6925 u16 16),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3087,Z7678,Z3087,Z3087⟩⟩,⟨⟨Z924,Z5195,Z924,Z924⟩,⟨(R u102 Z1775 102),Z6080,(R u102 Z1775 102),(R u102 Z1775 102)⟩,⟨(R u113 Z2555 113),(R (R (R Z7144 u64 64) u94 94) u128 128),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3378⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3761,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1124,Z5379,Z1124,Z1124⟩,⟨Z2049,(R Z6458 u94 94),Z2049,Z2049⟩,⟨(R u102 Z2777 102),(R Z7372 u16 16),(R u102 Z2777 102),(R u102 Z2777 102)⟩⟩,⟨⟨(R u72 Z330 72),Z4242,(R u72 Z330 72),(R u72 Z330 72)⟩,⟨(R u93 Z1299 93),Z5612,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u107 Z2239 107),(R Z6766 u16 16),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z2959,(R (R Z7545 u64 64) u128 128),Z2959,Z2959⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4576,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1572,Z5838,Z1572,Z1572⟩,⟨(R u109 (R u107 Z2409 107) 109),Z6960,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R (R (R Z7758 u28 28) u64 64) u128 128),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z989,Z5219,Z989,Z989⟩,⟨Z1844,Z6160,Z1844,Z1844⟩,⟨(R u113 Z2617 113),(R (R Z7214 u64 64) u128 128),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3465⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3829,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u23 Z1152 23),Z5412,(R u23 Z1152 23),(R u23 Z1152 23)⟩,⟨(R u102 Z2086 102),(R (R Z6489 u64 64) u128 128),(R u102 Z2086 102),(R u102 Z2086 102)⟩,⟨Z2819,Z7411,Z2819,Z2819⟩⟩,⟨⟨(R u72 Z393 72),Z4300,(R u72 Z393 72),(R u72 Z393 72)⟩,⟨Z1337,Z5640,Z1337,Z1337⟩,⟨(R u107 Z2271 107),Z6811,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z2987,(R (R Z7611 u64 64) u128 128),Z2987,Z2987⟩⟩,⟨⟨Z751,Z4664,Z751,Z751⟩,⟨Z1625,Z5860,Z1625,Z1625⟩,⟨(R u113 Z2506 113),(R (R (R Z7008 u64 64) u94 94) u128 128),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R Z3205 u128 128),(R Z7791 u94 94),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨Z1021,Z5274,Z1021,Z1021⟩,⟨Z1883,(R (R Z6253 u16 16) u28 28),Z1883,Z1883⟩,⟨Z2663,(R (R Z7286 u64 64) u128 128),Z2663,Z2663⟩,Z3559⟩⟩,⟨⟨⟨(R u12 Z150 12),Z3874,(R u12 Z150 12),(R u12 Z150 12)⟩,⟨(R u23 Z1169 23),Z5467,(R u23 Z1169 23),(R u23 Z1169 23)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z6588 u94 94),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2852,(R Z7448 u28 28),Z2852,Z2852⟩⟩,⟨⟨(R u65 Z437 65),Z4366,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R (R u27 (R Z1384 u11 11) 27) u28 28),Z5757,(R (R u27 (R Z1384 u11 11) 27) u28 28),(R (R u27 (R Z1384 u11 11) 27) u28 28)⟩,⟨(R u109 Z2313 109),(R Z6853 u94 94),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u43 Z3011 43),(R Z7652 u94 94),(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4698,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R (R Z1677 u94 94) u128 128),(R (R Z6028 u64 64) u128 128),(R (R Z1677 u94 94) u128 128),(R (R Z1677 u94 94) u128 128)⟩,⟨(R u49 Z2524 49),(R Z7064 u16 16),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R Z3262 u128 128),(R (R Z7852 u64 64) u128 128),(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩,⟨⟨Z1037,Z5303,Z1037,Z1037⟩,⟨(R u102 Z1975 102),(R (R (R Z6292 u16 16) u64 64) u128 128),(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨Z2679,(R Z7316 u16 16),Z2679,Z2679⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3710,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1107,Z5342,Z1107,Z1107⟩,⟨Z2018,Z6372,Z2018,Z2018⟩,⟨Z2762,(R (R Z7354 u16 16) u28 28),Z2762,Z2762⟩⟩,⟨⟨(R u14 Z255 14),Z4216,(R u14 Z255 14),(R u14 Z255 14)⟩,⟨Z1242,Z5499,Z1242,Z1242⟩,⟨(R u43 (R Z2225 u11 11) 43),(R (R Z6700 u64 64) u128 128),(R u43 (R Z2225 u11 11) 43),(R u43 (R Z2225 u11 11) 43)⟩,⟨(R Z2892 u128 128),Z7507,(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨(R u107 Z556 107),Z4468,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R (R u93 Z1516 93) u94 94),Z5784,(R (R u93 Z1516 93) u94 94),(R (R u93 Z1516 93) u94 94)⟩,⟨(R u45 (R u14 Z2336 14) 45),(R (R (R Z6931 u16 16) u64 64) u128 128),(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,⟨(R Z3101 u128 128),(R (R Z7684 u64 64) u128 128),(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨Z932,Z5203,Z932,Z932⟩,⟨(R u43 Z1789 43),Z6090,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨Z2574,Z7164,Z2574,Z2574⟩,Z3436⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3765,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1131,Z5387,Z1131,Z1131⟩,⟨Z2066,Z6464,Z2066,Z2066⟩,⟨Z2782,(R Z7384 u16 16),Z2782,Z2782⟩⟩,⟨⟨(R Z352 u87 87),Z4247,(R Z352 u87 87),(R Z352 u87 87)⟩,⟨Z1313,Z5616,Z1313,Z1313⟩,⟨(R u43 Z2243 43),Z6779,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z2970,(R Z7569 u94 94),Z2970,Z2970⟩⟩,⟨⟨(R u14 Z688 14),Z4582,(R u14 Z688 14),(R u14 Z688 14)⟩,⟨(R u23 Z1580 23),Z5844,(R u23 Z1580 23),(R u23 Z1580 23)⟩,⟨Z2435,Z6967,Z2435,Z2435⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7771 u94 94),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z995,Z5238,Z995,Z995⟩,⟨Z1853,Z6186,Z1853,Z1853⟩,⟨Z2639,(R Z7238 u28 28),Z2639,Z2639⟩,Z3493⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3847,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u23 Z1156 23),Z5417,(R u23 Z1156 23),(R u23 Z1156 23)⟩,⟨(R u102 (R u72 Z2090 72) 102),(R (R Z6534 u28 28) u94 94),(R u102 (R u72 Z2090 72) 102),(R u102 (R u72 Z2090 72) 102)⟩,⟨(R Z2835 u87 87),Z7418,(R Z2835 u87 87),(R Z2835 u87 87)⟩⟩,⟨⟨(R u72 Z397 72),Z4330,(R u72 Z397 72),(R u72 Z397 72)⟩,⟨Z1347,Z5644,Z1347,Z1347⟩,⟨(R Z2294 u76 76),(R Z6819 u28 28),(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨Z2991,Z7618,Z2991,Z2991⟩⟩,⟨⟨Z773,Z4681,Z773,Z773⟩,⟨(R (R Z1649 u16 16) u64 64),Z5864,(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,⟨(R u113 Z2510 113),(R (R Z7021 u64 64) u128 128),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨(R Z3209 u94 94),(R (R Z7807 u64 64) u128 128),(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩,⟨⟨Z1025,Z5280,Z1025,Z1025⟩,⟨Z1887,(R Z6261 u16 16),Z1887,Z1887⟩,⟨Z2667,(R Z7295 u16 16),Z2667,Z2667⟩,Z3572⟩⟩,⟨⟨⟨(R u72 Z174 72),Z3880,(R u72 Z174 72),(R u72 Z174 72)⟩,⟨Z1201,Z5471,Z1201,Z1201⟩,⟨Z2177,(R (R (R Z6597 u64 64) u94 94) u128 128),Z2177,Z2177⟩,⟨(R Z2866 u64 64),(R Z7454 u94 94),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨Z459,Z4431,Z459,Z459⟩,⟨Z1454,Z5768,Z1454,Z1454⟩,⟨(R u109 Z2317 109),Z6888,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u107 Z3031 107),(R Z7657 u94 94),(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4702,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z6040 u16 16),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2528 49),Z7078,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3325⟩,⟨⟨Z1042,Z5307,Z1042,Z1042⟩,⟨(R u102 Z1982 102),(R Z6312 u28 28),(R u102 Z1982 102),(R u102 Z1982 102)⟩,⟨(R u49 Z2688 49),(R (R Z7322 u16 16) u28 28),(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z3637⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3719,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1111,Z5349,Z1111,Z1111⟩,⟨Z2025,(R Z6412 u28 28),Z2025,Z2025⟩,⟨Z2769,(R (R Z7363 u16 16) u94 94),Z2769,Z2769⟩⟩,⟨⟨(R u72 Z285 72),Z4232,(R u72 Z285 72),(R u72 Z285 72)⟩,⟨(R u72 Z1246 72),Z5503,(R u72 Z1246 72),(R u72 Z1246 72)⟩,⟨(R u107 Z2229 107),(R Z6722 u94 94),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u113 Z2924 113),(R Z7526 u28 28),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R (R (R u12 (R Z588 u11 11) 12) u16 16) u28 28),Z4565,(R (R (R u12 (R Z588 u11 11) 12) u16 16) u28 28),(R (R (R u12 (R Z588 u11 11) 12) u16 16) u28 28)⟩,⟨(R u14 Z1531 14),Z5788,(R u14 Z1531 14),(R u14 Z1531 14)⟩,⟨(R u109 Z2358 109),(R Z6937 u94 94),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3105,(R Z7695 u28 28),Z3105,Z3105⟩⟩,⟨⟨(R u27 (R u23 Z941 23) 27),Z5207,(R u27 (R u23 Z941 23) 27),(R u27 (R u23 Z941 23) 27)⟩,⟨(R u107 Z1819 107),(R (R Z6098 u64 64) u128 128),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2591 49),(R Z7175 u16 16),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3452⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3782,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1142 u94 94),Z5404,(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨(R u102 Z2077 102),Z6470,(R u102 Z2077 102),(R u102 Z2077 102)⟩,⟨(R u23 Z2797 23),(R (R (R Z7394 u16 16) u64 64) u128 128),(R u23 Z2797 23),(R u23 Z2797 23)⟩⟩,⟨⟨(R u72 Z384 72),Z4256,(R u72 Z384 72),(R u72 Z384 72)⟩,⟨Z1317,Z5624,Z1317,Z1317⟩,⟨(R u43 Z2247 43),Z6786,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z2976,(R (R (R Z7596 u28 28) u64 64) u128 128),Z2976,Z2976⟩⟩,⟨⟨(R (R u14 Z695 14) u16 16),Z4588,(R (R u14 Z695 14) u16 16),(R (R u14 Z695 14) u16 16)⟩,⟨(R u27 (R u23 Z1590 23) 27),Z5852,(R u27 (R u23 Z1590 23) 27),(R u27 (R u23 Z1590 23) 27)⟩,⟨(R (R Z2460 u16 16) u64 64),Z6978,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3165,(R (R (R Z7781 u64 64) u94 94) u128 128),Z3165,Z3165⟩⟩,⟨⟨Z1002,Z5244,Z1002,Z1002⟩,⟨Z1861,(R (R Z6232 u64 64) u128 128),Z1861,Z1861⟩,⟨Z2647,(R Z7255 u28 28),Z2647,Z2647⟩,Z3539⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3859,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u23 Z1160 23),Z5437,(R u23 Z1160 23),(R u23 Z1160 23)⟩,⟨(R u72 Z2094 72),(R Z6562 u28 28),(R u72 Z2094 72),(R u72 Z2094 72)⟩,⟨(R Z2839 u87 87),(R Z7425 u94 94),(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨(R u72 Z401 72),Z4336,(R u72 Z401 72),(R u72 Z401 72)⟩,⟨(R Z1354 u94 94),Z5648,(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨(R u45 Z2301 45),Z6824,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z2995,(R (R Z7626 u64 64) u128 128),Z2995,Z2995⟩⟩,⟨⟨(R u72 Z811 72),Z4685,(R u72 Z811 72),(R u72 Z811 72)⟩,⟨Z1657,Z5868,Z1657,Z1657⟩,⟨(R u113 Z2514 113),(R (R Z7030 u64 64) u128 128),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨(R Z3234 u64 64),Z7834,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z1029,Z5284,Z1029,Z1029⟩,⟨(R u45 Z1904 45),(R Z6270 u16 16),(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨Z2671,(R Z7302 u16 16),Z2671,Z2671⟩,Z3579⟩⟩,⟨⟨⟨(R u72 Z186 72),Z3884,(R u72 Z186 72),(R u72 Z186 72)⟩,⟨(R u23 Z1206 23),Z5477,(R u23 Z1206 23),(R u23 Z1206 23)⟩,⟨Z2200,(R (R Z6628 u64 64) u128 128),Z2200,Z2200⟩,⟨Z2872,(R (R (R Z7460 u64 64) u94 94) u128 128),Z2872,Z2872⟩⟩,⟨⟨(R u14 (R u12 Z472 12) 14),Z4447,(R u14 (R u12 Z472 12) 14),(R u14 (R u12 Z472 12) 14)⟩,⟨(R (R Z1463 u76 76) u91 91),Z5772,(R (R Z1463 u76 76) u91 91),(R (R Z1463 u76 76) u91 91)⟩,⟨(R u109 Z2322 109),(R (R Z6900 u64 64) u128 128),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R Z3047 u91 91),(R (R Z7666 u64 64) u128 128),(R Z3047 u91 91),(R Z3047 u91 91)⟩⟩,⟨⟨Z904,Z4708,Z904,Z904⟩,⟨Z1755,Z6048,Z1755,Z1755⟩,⟨(R u49 Z2532 49),(R Z7109 u94 94),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3351⟩,⟨⟨Z1095,Z5311,Z1095,Z1095⟩,⟨(R u102 Z1987 102),Z6324,(R u102 Z1987 102),(R u102 Z1987 102)⟩,⟨(R u113 Z2712 113),(R Z7327 u16 16),(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3649⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3756,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1115,Z5375,Z1115,Z1115⟩,⟨Z2044,(R (R Z6446 u64 64) u128 128),Z2044,Z2044⟩,⟨Z2773,(R (R Z7367 u16 16) u94 94),Z2773,Z2773⟩⟩,⟨⟨(R u23 Z314 23),Z4236,(R u23 Z314 23),(R u23 Z314 23)⟩,⟨(R Z1279 u29 29),Z5508,(R Z1279 u29 29),(R Z1279 u29 29)⟩,⟨(R u107 Z2234 107),(R (R Z6730 u64 64) u128 128),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z2946,(R Z7534 u94 94),Z2946,Z2946⟩⟩,⟨⟨(R u45 (R u14 Z622 14) 45),Z4570,(R u45 (R u14 Z622 14) 45),(R u45 (R u14 Z622 14) 45)⟩,⟨(R u14 Z1536 14),Z5806,(R u14 Z1536 14),(R u14 Z1536 14)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R (R Z6945 u64 64) u128 128),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨(R u45 Z3119 45),(R (R Z7739 u28 28) u94 94),(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩,⟨⟨(R (R Z984 u87 87) u91 91),Z5215,(R (R Z984 u87 87) u91 91),(R (R Z984 u87 87) u91 91)⟩,⟨Z1833,Z6116,Z1833,Z1833⟩,⟨(R u113 Z2605 113),(R (R (R Z7187 u16 16) u64 64) u128 128),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3460⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3810,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1147 u94 94),Z5408,(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨(R u72 Z2082 72),Z6478,(R u72 Z2082 72),(R u72 Z2082 72)⟩,⟨(R u23 Z2807 23),(R Z7401 u28 28),(R u23 Z2807 23),(R u23 Z2807 23)⟩⟩,⟨⟨(R u72 Z389 72),Z4288,(R u72 Z389 72),(R u72 Z389 72)⟩,⟨Z1327,Z5635,Z1327,Z1327⟩,⟨(R u43 (R u12 Z2251 12) 43),(R Z6796 u28 28),(R u43 (R u12 Z2251 12) 43),(R u43 (R u12 Z2251 12) 43)⟩,⟨Z2983,(R Z7600 u94 94),Z2983,Z2983⟩⟩,⟨⟨(R (R Z746 u11 11) u16 16),Z4616,(R (R Z746 u11 11) u16 16),(R (R Z746 u11 11) u16 16)⟩,⟨(R u93 Z1602 93),Z5856,(R u93 Z1602 93),(R u93 Z1602 93)⟩,⟨(R Z2484 u128 128),(R Z7002 u94 94),(R Z2484 u128 128),(R Z2484 u128 128)⟩,⟨(R Z3182 u64 64),(R (R (R Z7786 u64 64) u94 94) u128 128),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z1017,Z5270,Z1017,Z1017⟩,⟨Z1875,(R Z6245 u16 16),Z1875,Z1875⟩,⟨Z2659,(R (R Z7271 u64 64) u128 128),Z2659,Z2659⟩,Z3548⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3864,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u23 Z1165 23),Z5441,(R u23 Z1165 23),(R u23 Z1165 23)⟩,⟨(R u45 (R u43 Z2115 43) 45),(R Z6572 u94 94),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨Z2844,(R Z7434 u28 28),Z2844,Z2844⟩⟩,⟨⟨(R u72 Z405 72),Z4352,(R u72 Z405 72),(R u72 Z405 72)⟩,⟨(R u27 Z1371 27),Z5652,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R u45 Z2309 45),(R Z6848 u94 94),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z2999,(R (R Z7632 u64 64) u128 128),Z2999,Z2999⟩⟩,⟨⟨(R (R Z826 u76 76) u78 78),Z4693,(R (R Z826 u76 76) u78 78),(R (R Z826 u76 76) u78 78)⟩,⟨(R (R Z1673 u94 94) u128 128),Z5872,(R (R Z1673 u94 94) u128 128),(R (R Z1673 u94 94) u128 128)⟩,⟨(R u113 Z2518 113),(R (R Z7052 u64 64) u128 128),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3255,(R (R Z7841 u64 64) u128 128),Z3255,Z3255⟩⟩,⟨⟨Z1033,Z5299,Z1033,Z1033⟩,⟨(R u109 (R u102 Z1925 102) 109),(R Z6281 u16 16),(R u109 (R u102 Z1925 102) 109),(R u109 (R u102 Z1925 102) 109)⟩,⟨Z2675,(R Z7308 u16 16),Z2675,Z2675⟩,Z3615⟩⟩,⟨⟨⟨Z218,Z4191,Z218,Z218⟩,⟨Z1214,Z5489,Z1214,Z1214⟩,⟨Z2204,Z6658,Z2204,Z2204⟩,⟨Z2879,(R (R Z7482 u64 64) u128 128),Z2879,Z2879⟩⟩,⟨⟨Z505,Z4451,Z505,Z505⟩,⟨(R u93 Z1504 93),Z5776,(R u93 Z1504 93),(R u93 Z1504 93)⟩,⟨(R u109 Z2326 109),(R Z6919 u16 16),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R Z3076 u28 28),Z7673,(R Z3076 u28 28),(R Z3076 u28 28)⟩⟩,⟨⟨Z920,Z4724,Z920,Z920⟩,⟨(R u102 Z1770 102),(R Z6066 u94 94),(R u102 Z1770 102),(R u102 Z1770 102)⟩,⟨(R u113 Z2551 113),(R Z7137 u94 94),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3359⟩,⟨⟨Z1099,Z5318,Z1099,Z1099⟩,⟨(R u102 Z1991 102),Z6334,(R u102 Z1991 102),(R u102 Z1991 102)⟩,⟨(R u113 Z2719 113),(R (R Z7333 u16 16) u28 28),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3680⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3691,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1104,Z5324,Z1104,Z1104⟩,⟨Z2006,Z6356,Z2006,Z2006⟩,⟨Z2736,(R Z7339 u16 16),Z2736,Z2736⟩⟩,⟨⟨(R u65 Z239 65),Z4202,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u72 Z1239 72),Z5496,(R u72 Z1239 72),(R u72 Z1239 72)⟩,⟨(R u43 Z2216 43),Z6694,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨Z2889,(R Z7502 u28 28),Z2889,Z2889⟩⟩,⟨⟨(R Z510 u78 78),Z4463,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R (R u93 Z1513 93) u94 94),Z5781,(R (R u93 Z1513 93) u94 94),(R (R u93 Z1513 93) u94 94)⟩,⟨(R u45 Z2332 45),(R Z6926 u16 16),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3098,Z7679,Z3098,Z3098⟩⟩,⟨⟨Z927,Z5198,Z927,Z927⟩,⟨Z1777,Z6082,Z1777,Z1777⟩,⟨(R u113 Z2556 113),Z7149,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3432⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3762,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1125,Z5380,Z1125,Z1125⟩,⟨Z2054,(R Z6460 u94 94),Z2054,Z2054⟩,⟨Z2778,(R Z7374 u16 16),Z2778,Z2778⟩⟩,⟨⟨(R u72 Z331 72),Z4244,(R u72 Z331 72),(R u72 Z331 72)⟩,⟨(R Z1304 u91 91),Z5613,(R Z1304 u91 91),(R Z1304 u91 91)⟩,⟨(R u107 Z2240 107),(R (R Z6770 u16 16) u94 94),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z2962,(R (R Z7556 u64 64) u128 128),Z2962,Z2962⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4578,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u27 (R u23 Z1577 23) 27),Z5839,(R u27 (R u23 Z1577 23) 27),(R u27 (R u23 Z1577 23) 27)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z6962 u94 94),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨(R u109 Z3143 109),(R (R (R Z7762 u28 28) u64 64) u128 128),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨Z990,Z5220,Z990,Z990⟩,⟨Z1847,(R (R Z6168 u64 64) u128 128),Z1847,Z1847⟩,⟨Z2626,(R (R Z7226 u64 64) u128 128),Z2626,Z2626⟩,Z3467⟩⟩,⟨⟨⟨Z87,Z3830,Z87,Z87⟩,⟨(R u23 Z1153 23),Z5413,(R u23 Z1153 23),(R u23 Z1153 23)⟩,⟨(R u102 Z2087 102),(R (R Z6490 u64 64) u128 128),(R u102 Z2087 102),(R u102 Z2087 102)⟩,⟨Z2821,Z7412,Z2821,Z2821⟩⟩,⟨⟨(R u72 Z394 72),Z4304,(R u72 Z394 72),(R u72 Z394 72)⟩,⟨Z1341,Z5641,Z1341,Z1341⟩,⟨(R u107 Z2273 107),Z6812,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z2988,Z7612,Z2988,Z2988⟩⟩,⟨⟨Z756,Z4668,Z756,Z756⟩,⟨(R (R Z1646 u16 16) u28 28),Z5861,(R (R Z1646 u16 16) u28 28),(R (R Z1646 u16 16) u28 28)⟩,⟨(R u113 Z2507 113),(R (R Z7015 u64 64) u128 128),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R (R Z3206 u94 94) u128 128),(R (R (R Z7793 u64 64) u94 94) u128 128),(R (R Z3206 u94 94) u128 128),(R (R Z3206 u94 94) u128 128)⟩⟩,⟨⟨Z1022,Z5275,Z1022,Z1022⟩,⟨Z1884,(R (R Z6256 u16 16) u28 28),Z1884,Z1884⟩,⟨Z2664,(R (R Z7291 u64 64) u128 128),Z2664,Z2664⟩,Z3560⟩⟩,⟨⟨⟨(R u12 Z161 12),Z3875,(R u12 Z161 12),(R u12 Z161 12)⟩,⟨(R u23 Z1170 23),Z5468,(R u23 Z1170 23),(R u23 Z1170 23)⟩,⟨Z2155,(R Z6590 u94 94),Z2155,Z2155⟩,⟨Z2853,(R Z7451 u28 28),Z2853,Z2853⟩⟩,⟨⟨(R u65 Z440 65),Z4368,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R (R u27 (R Z1385 u11 11) 27) u28 28),Z5758,(R (R u27 (R Z1385 u11 11) 27) u28 28),(R (R u27 (R Z1385 u11 11) 27) u28 28)⟩,⟨(R u109 Z2314 109),(R (R (R Z6855 u64 64) u94 94) u128 128),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u43 Z3016 43),(R Z7654 u94 94),(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4699,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z6032,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2525 49),(R Z7065 u16 16),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3263⟩,⟨⟨Z1038,Z5304,Z1038,Z1038⟩,⟨(R u102 Z1976 102),Z6296,(R u102 Z1976 102),(R u102 Z1976 102)⟩,⟨Z2680,(R (R (R Z7319 u16 16) u64 64) u128 128),Z2680,Z2680⟩,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3712,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1108,Z5346,Z1108,Z1108⟩,⟨Z2020,Z6384,Z2020,Z2020⟩,⟨(R u102 Z2763 102),(R (R Z7358 u16 16) u28 28),(R u102 Z2763 102),(R u102 Z2763 102)⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z4218,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨(R u72 Z1243 72),Z5500,(R u72 Z1243 72),(R u72 Z1243 72)⟩,⟨(R u107 Z2226 107),(R (R Z6705 u64 64) u128 128),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z2893,(R (R Z7511 u64 64) u128 128),Z2893,Z2893⟩⟩,⟨⟨(R (R Z559 u76 76) u91 91),Z4554,(R (R Z559 u76 76) u91 91),(R (R Z559 u76 76) u91 91)⟩,⟨(R (R u93 Z1517 93) u94 94),Z5785,(R (R u93 Z1517 93) u94 94),(R (R u93 Z1517 93) u94 94)⟩,⟨(R u45 (R u14 Z2339 14) 45),Z6933,(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,⟨Z3102,(R (R Z7686 u64 64) u128 128),Z3102,Z3102⟩⟩,⟨⟨Z933,Z5204,Z933,Z933⟩,⟨Z1807,Z6092,Z1807,Z1807⟩,⟨(R u49 Z2576 49),(R (R Z7171 u64 64) u128 128),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3437⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3771,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1133,Z5400,Z1133,Z1133⟩,⟨(R (R Z2072 u8 8) u38 38),Z6466,(R (R Z2072 u8 8) u38 38),(R (R Z2072 u8 8) u38 38)⟩,⟨Z2787,(R Z7385 u16 16),Z2787,Z2787⟩⟩,⟨⟨(R u72 Z380 72),Z4248,(R u72 Z380 72),(R u72 Z380 72)⟩,⟨Z1314,Z5619,Z1314,Z1314⟩,⟨(R u43 Z2244 43),Z6781,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z2971,Z7574,Z2971,Z2971⟩⟩,⟨⟨(R (R u14 Z692 14) u16 16),Z4583,(R (R u14 Z692 14) u16 16),(R (R u14 Z692 14) u16 16)⟩,⟨(R u23 Z1581 23),Z5845,(R u23 Z1581 23),(R u23 Z1581 23)⟩,⟨(R Z2456 u64 64),(R (R Z6970 u64 64) u128 128),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R (R Z7775 u64 64) u94 94) u128 128),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z996,Z5241,Z996,Z996⟩,⟨Z1856,Z6188,Z1856,Z1856⟩,⟨Z2642,(R (R Z7247 u64 64) u128 128),Z2642,Z2642⟩,Z3495⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3849,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u23 Z1157 23),Z5433,(R u23 Z1157 23),(R u23 Z1157 23)⟩,⟨(R u102 (R u72 Z2091 72) 102),(R Z6545 u28 28),(R u102 (R u72 Z2091 72) 102),(R u102 (R u72 Z2091 72) 102)⟩,⟨(R Z2836 u87 87),Z7419,(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨(R u72 Z398 72),Z4331,(R u72 Z398 72),(R u72 Z398 72)⟩,⟨Z1348,Z5645,Z1348,Z1348⟩,⟨(R u45 Z2298 45),Z6821,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z2992,Z7619,Z2992,Z2992⟩⟩,⟨⟨Z774,Z4682,Z774,Z774⟩,⟨(R (R (R Z1650 u16 16) u28 28) u64 64),Z5865,(R (R (R Z1650 u16 16) u28 28) u64 64),(R (R (R Z1650 u16 16) u28 28) u64 64)⟩,⟨(R u113 Z2511 113),Z7022,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨(R (R Z3210 u94 94) u128 128),(R (R Z7811 u64 64) u128 128),(R (R Z3210 u94 94) u128 128),(R (R Z3210 u94 94) u128 128)⟩⟩,⟨⟨Z1026,Z5281,Z1026,Z1026⟩,⟨Z1888,(R Z6263 u16 16),Z1888,Z1888⟩,⟨Z2668,(R (R Z7298 u16 16) u94 94),Z2668,Z2668⟩,Z3574⟩⟩,⟨⟨⟨Z177,Z3881,Z177,Z177⟩,⟨(R u23 Z1202 23),Z5472,(R u23 Z1202 23),(R u23 Z1202 23)⟩,⟨Z2178,(R (R (R Z6598 u64 64) u94 94) u128 128),Z2178,Z2178⟩,⟨Z2867,(R Z7455 u94 94),Z2867,Z2867⟩⟩,⟨⟨(R u14 (R u12 Z460 12) 14),Z4444,(R u14 (R u12 Z460 12) 14),(R u14 (R u12 Z460 12) 14)⟩,⟨Z1457,Z5769,Z1457,Z1457⟩,⟨(R u109 Z2319 109),(R Z6892 u94 94),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u107 Z3033 107),(R (R (R Z7659 u64 64) u94 94) u128 128),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨Z883,Z4703,Z883,Z883⟩,⟨(R u113 (R u65 Z1723 65) 113),Z6042,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2529 49),(R Z7086 u94 94),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3327⟩,⟨⟨(R u93 Z1076 93),Z5308,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u102 Z1983 102),(R Z6314 u94 94),(R u102 Z1983 102),(R u102 Z1983 102)⟩,⟨(R u49 Z2692 49),(R (R Z7323 u16 16) u94 94),(R u49 Z2692 49),(R u49 Z2692 49)⟩,Z3639⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3722,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1112,Z5350,Z1112,Z1112⟩,⟨Z2032,(R Z6416 u94 94),Z2032,Z2032⟩,⟨(R u102 Z2770 102),(R (R Z7364 u16 16) u94 94),(R u102 Z2770 102),(R u102 Z2770 102)⟩⟩,⟨⟨(R u102 (R u72 Z286 72) 102),Z4233,(R u102 (R u72 Z286 72) 102),(R u102 (R u72 Z286 72) 102)⟩,⟨(R u72 Z1247 72),Z5504,(R u72 Z1247 72),(R u72 Z1247 72)⟩,⟨(R u107 Z2230 107),Z6724,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u113 Z2928 113),(R (R (R Z7530 u28 28) u64 64) u128 128),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R (R u12 (R Z589 u11 11) 12) u28 28),Z4566,(R (R u12 (R Z589 u11 11) 12) u28 28),(R (R u12 (R Z589 u11 11) 12) u28 28)⟩,⟨Z1532,Z5802,Z1532,Z1532⟩,⟨(R u109 (R u102 Z2360 102) 109),Z6939,(R u109 (R u102 Z2360 102) 109),(R u109 (R u102 Z2360 102) 109)⟩,⟨(R u45 Z3108 45),(R (R (R Z7704 u64 64) u94 94) u128 128),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨(R u27 (R u23 Z953 23) 27),Z5209,(R u27 (R u23 Z953 23) 27),(R u27 (R u23 Z953 23) 27)⟩,⟨(R u107 Z1827 107),(R (R Z6100 u64 64) u128 128),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2602 113),(R (R Z7178 u16 16) u28 28),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3454⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3794,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1143 u94 94),Z5405,(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨(R u102 Z2078 102),Z6472,(R u102 Z2078 102),(R u102 Z2078 102)⟩,⟨(R u23 Z2803 23),(R (R (R Z7396 u16 16) u64 64) u128 128),(R u23 Z2803 23),(R u23 Z2803 23)⟩⟩,⟨⟨(R u72 Z385 72),Z4262,(R u72 Z385 72),(R u72 Z385 72)⟩,⟨Z1324,Z5632,Z1324,Z1324⟩,⟨(R u43 Z2248 43),Z6788,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z2978,(R Z7597 u94 94),Z2978,Z2978⟩⟩,⟨⟨(R u14 Z696 14),Z4596,(R u14 Z696 14),(R u14 Z696 14)⟩,⟨(R u27 Z1591 27),Z5853,(R u27 Z1591 27),(R u27 Z1591 27)⟩,⟨Z2479,(R (R Z6981 u64 64) u128 128),Z2479,Z2479⟩,⟨Z3176,(R Z7782 u94 94),Z3176,Z3176⟩⟩,⟨⟨Z1005,Z5245,Z1005,Z1005⟩,⟨Z1862,(R Z6234 u16 16),Z1862,Z1862⟩,⟨Z2648,(R (R (R Z7256 u28 28) u64 64) u128 128),Z2648,Z2648⟩,Z3540⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3860,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u23 Z1161 23),Z5438,(R u23 Z1161 23),(R u23 Z1161 23)⟩,⟨(R u72 Z2095 72),(R (R (R Z6565 u28 28) u64 64) u128 128),(R u72 Z2095 72),(R u72 Z2095 72)⟩,⟨Z2840,Z7429,Z2840,Z2840⟩⟩,⟨⟨(R u72 Z402 72),Z4346,(R u72 Z402 72),(R u72 Z402 72)⟩,⟨(R Z1355 u94 94),Z5649,(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨(R u45 Z2306 45),(R (R Z6828 u64 64) u128 128),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z2996,Z7627,Z2996,Z2996⟩⟩,⟨⟨(R u72 Z812 72),Z4687,(R u72 Z812 72),(R u72 Z812 72)⟩,⟨Z1659,Z5869,Z1659,Z1659⟩,⟨(R u113 Z2515 113),(R (R Z7033 u64 64) u128 128),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨(R Z3235 u64 64),(R (R Z7836 u64 64) u128 128),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z1030,Z5292,Z1030,Z1030⟩,⟨(R u45 Z1905 45),(R Z6274 u16 16),(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨Z2672,(R Z7303 u16 16),Z2672,Z2672⟩,Z3602⟩⟩,⟨⟨⟨(R Z191 u76 76),Z3885,(R Z191 u76 76),(R Z191 u76 76)⟩,⟨(R u23 Z1208 23),Z5478,(R u23 Z1208 23),(R u23 Z1208 23)⟩,⟨Z2201,Z6629,Z2201,Z2201⟩,⟨Z2873,Z7475,Z2873,Z2873⟩⟩,⟨⟨(R u12 Z475 12),Z4448,(R u12 Z475 12),(R u12 Z475 12)⟩,⟨(R (R Z1464 u76 76) u91 91),Z5773,(R (R Z1464 u76 76) u91 91),(R (R Z1464 u76 76) u91 91)⟩,⟨(R u109 Z2323 109),(R Z6901 u16 16),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3052,Z7667,Z3052,Z3052⟩⟩,⟨⟨Z905,Z4712,Z905,Z905⟩,⟨(R Z1756 u38 38),Z6054,(R Z1756 u38 38),(R Z1756 u38 38)⟩,⟨Z2548,Z7110,Z2548,Z2548⟩,Z3352⟩,⟨⟨Z1096,Z5312,Z1096,Z1096⟩,⟨(R u102 Z1988 102),Z6326,(R u102 Z1988 102),(R u102 Z1988 102)⟩,⟨(R u113 Z2713 113),(R Z7328 u16 16),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z3758,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1117,Z5376,Z1117,Z1117⟩,⟨Z2046,(R (R Z6448 u64 64) u128 128),Z2046,Z2046⟩,⟨(R u102 Z2774 102),(R (R Z7368 u16 16) u94 94),(R u102 Z2774 102),(R u102 Z2774 102)⟩⟩,⟨⟨(R u23 Z317 23),Z4237,(R u23 Z317 23),(R u23 Z317 23)⟩,⟨(R u93 Z1286 93),Z5608,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u107 Z2235 107),(R Z6739 u94 94),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z2947,(R Z7536 u94 94),Z2947,Z2947⟩⟩,⟨⟨(R u45 (R u14 Z627 14) 45),Z4572,(R u45 (R u14 Z627 14) 45),(R u45 (R u14 Z627 14) 45)⟩,⟨(R u14 Z1538 14),Z5809,(R u14 Z1538 14),(R u14 Z1538 14)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z6950 u94 94),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨(R u109 Z3134 109),(R (R (R (R Z7740 u28 28) u64 64) u94 94) u128 128),(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩,⟨⟨(R Z985 u87 87),Z5216,(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1837,Z6124,Z1837,Z1837⟩,⟨(R u113 Z2613 113),(R Z7192 u28 28),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3462⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3813,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u23 Z1149 23),Z5409,(R u23 Z1149 23),(R u23 Z1149 23)⟩,⟨Z2083,Z6480,Z2083,Z2083⟩,⟨Z2815,(R Z7402 u94 94),Z2815,Z2815⟩⟩,⟨⟨(R u72 Z390 72),Z4292,(R u72 Z390 72),(R u72 Z390 72)⟩,⟨(R Z1330 u28 28),Z5637,(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨(R u43 (R u12 Z2252 12) 43),(R Z6797 u94 94),(R u43 (R u12 Z2252 12) 43),(R u43 (R u12 Z2252 12) 43)⟩,⟨Z2984,(R Z7601 u94 94),Z2984,Z2984⟩⟩,⟨⟨(R (R Z747 u11 11) u16 16),Z4620,(R (R Z747 u11 11) u16 16),(R (R Z747 u11 11) u16 16)⟩,⟨Z1608,Z5857,Z1608,Z1608⟩,⟨(R Z2485 u128 128),(R Z7003 u94 94),(R Z2485 u128 128),(R Z2485 u128 128)⟩,⟨Z3183,(R Z7787 u94 94),Z3183,Z3183⟩⟩,⟨⟨Z1018,Z5271,Z1018,Z1018⟩,⟨Z1876,(R Z6246 u16 16),Z1876,Z1876⟩,⟨Z2660,(R (R Z7277 u64 64) u128 128),Z2660,Z2660⟩,Z3550⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3866,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u23 Z1166 23),Z5442,(R u23 Z1166 23),(R u23 Z1166 23)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z6574 u94 94),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2846,(R Z7435 u94 94),Z2846,Z2846⟩⟩,⟨⟨(R u1 Z414 1),Z4360,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R (R u27 (R Z1381 u11 11) 27) u28 28),Z5754,(R (R u27 (R Z1381 u11 11) 27) u28 28),(R (R u27 (R Z1381 u11 11) 27) u28 28)⟩,⟨(R u45 Z2310 45),(R Z6849 u94 94),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u43 Z3002 43),(R Z7644 u28 28),(R u43 Z3002 43),(R u43 Z3002 43)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4695,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R Z1674 u94 94) u128 128),Z5972,(R (R Z1674 u94 94) u128 128),(R (R Z1674 u94 94) u128 128)⟩,⟨(R u113 Z2519 113),(R Z7053 u16 16),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨(R Z3258 u128 128),Z7843,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨Z1034,Z5300,Z1034,Z1034⟩,⟨(R u109 Z1930 109),(R Z6284 u16 16),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2676,(R (R Z7310 u16 16) u28 28),Z2676,Z2676⟩,Z3616⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4193,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1216,Z5492,Z1216,Z1216⟩,⟨Z2205,(R (R Z6669 u64 64) u128 128),Z2205,Z2205⟩,⟨Z2882,(R (R Z7485 u64 64) u128 128),Z2882,Z2882⟩⟩,⟨⟨(R (R Z506 u76 76) u78 78),Z4452,(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,⟨(R u93 Z1505 93),Z5777,(R u93 Z1505 93),(R u93 Z1505 93)⟩,⟨(R u109 Z2327 109),(R Z6920 u16 16),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R (R Z3077 u28 28) u64 64),Z7674,(R (R Z3077 u28 28) u64 64),(R (R Z3077 u28 28) u64 64)⟩⟩,⟨⟨Z921,Z4728,Z921,Z921⟩,⟨Z1771,(R Z6068 u94 94),Z1771,Z1771⟩,⟨(R u113 Z2552 113),(R Z7138 u94 94),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3370⟩,⟨⟨Z1100,Z5320,Z1100,Z1100⟩,⟨(R u102 Z1992 102),Z6336,(R u102 Z1992 102),(R u102 Z1992 102)⟩,⟨(R u113 Z2720 113),(R (R Z7334 u16 16) u94 94),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3683⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33176 ok33176)
