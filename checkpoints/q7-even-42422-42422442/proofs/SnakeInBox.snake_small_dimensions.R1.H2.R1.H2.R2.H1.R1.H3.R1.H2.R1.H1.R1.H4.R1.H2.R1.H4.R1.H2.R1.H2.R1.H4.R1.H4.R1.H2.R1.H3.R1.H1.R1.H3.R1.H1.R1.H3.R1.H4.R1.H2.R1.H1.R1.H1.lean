import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1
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
private def s34334 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3440975) (lf 57349) (lf 57349)) (node (lf 8412490009117514285188) (lf 756691601501437980) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 119310502109321) (lf 6789041407241773760524) (lf 119310502109321) (lf 119310502109321)) (lf 7449976939)) (node (node (lf 9740205152083120300036) (lf 3473791) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 59926403964965) (lf 7527136360068471586846) (lf 59926403964965) (lf 59926403964965)) (node (lf 53331750395921) (lf 140747018469390) (lf 53331750395921) (lf 53331750395921)) (lf 1990771)) (node (node (lf 113809185431687) (lf 864790095440904244) (lf 113809185431687) (lf 113809185431687)) (node (lf 134702322573477) (lf 140752454746120) (lf 134702322573477) (lf 134702322573477)) (node (lf 679963) (lf 747687701318516772) (lf 679963) (lf 679963)) (lf 1711436585663037532)) (node (node (lf 1946378259) (lf 15033171996) (lf 1946378259) (lf 1946378259)) (node (lf 35738356228145) (lf 1044957721445335096) (lf 35738356228145) (lf 35738356228145)) (node (lf 106994141370981130044981282) (lf 140749836845104) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3375389))) (node (node (node (lf 1597587) (lf 3391835) (lf 1597587) (lf 1597587)) (node (lf 26940786663433) (lf 1008898681950502940) (lf 26940786663433) (lf 26940786663433)) (node (lf 13758980235) (lf 91268860657676) (lf 13758980235) (lf 13758980235)) (lf 13429788191944845590604)) (node (node (lf 2885787659) (lf 13087522846) (lf 2885787659) (lf 2885787659)) (node (lf 12819194023) (lf 9371810772940340330536) (lf 12819194023) (lf 12819194023)) (node (lf 102762089264516544363790356) (lf 765702107344224292) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 8389566565)) (node (node (lf 44533509398543) (lf 927853686511222860) (lf 44533509398543) (lf 44533509398543)) (node (lf 4228177943) (lf 950350790772703252) (lf 4228177943) (lf 4228177943)) (node (lf 2056395) (lf 8560118002699601379364) (lf 2056395) (lf 2056395)) (lf 1720444884831944766)) (node (node (lf 10551960982613777399830) (lf 105564391079976) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1614019) (lf 140751649882174) (lf 1614019) (lf 1614019)) (node (lf 8929278100447367282850) (lf 101167015591986) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3326245))) (node (node (node (lf 13221568645) (lf 3309929) (lf 13221568645) (lf 13221568645)) (node (lf 92919941079177) (lf 1135012667535654940) (lf 92919941079177) (lf 92919941079177)) (node (lf 112713566560397) (lf 130851279847436) (lf 112713566560397) (lf 112713566560397)) (lf 139104127590573)) (node (node (lf 42334217805837) (lf 13826023502) (lf 42334217805837) (lf 42334217805837)) (node (lf 26941055115281) (lf 9298023803242437673012) (lf 26941055115281) (lf 26941055115281)) (node (lf 12617996333166321254422) (lf 1310768) (lf 12617996333166321254422) (lf 12617996333166321254422)) (lf 1135041812513849524)) (node (node (lf 87970662154376) (lf 138548129792016) (lf 87970662154376) (lf 87970662154376)) (node (lf 12416614568) (lf 129756533358700) (lf 12416614568) (lf 12416614568)) (node (lf 15101305037) (lf 828753594659766310) (lf 15101305037) (lf 15101305037)) (lf 17249050849)) (node (node (lf 123705863954577) (lf 109963242962996) (lf 123705863954577) (lf 123705863954577)) (node (lf 8412670172896167502018) (lf 90169080578056) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15906676933) (lf 1044936275599687736) (lf 15906676933) (lf 15906676933)) (lf 3309873))) (node (node (node (lf 13355786375) (lf 3424633) (lf 13355786375) (lf 13355786375)) (node (lf 10994736873683535806474) (lf 1144027563506122780) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 100949364644900102929432590) (lf 91268994875406) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 1958119)) (node (node (lf 7527046280383705464964) (lf 112161125400604) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1482805) (lf 9371900858127027437632) (lf 1482805) (lf 1482805)) (node (lf 1777753) (lf 15570567272) (lf 1777753) (lf 1777753)) (lf 8523833459)) (node (node (lf 117110136283283) (lf 9297915697060171284496) (lf 117110136283283) (lf 117110136283283)) (node (lf 1564735) (lf 14161330214) (lf 1564735) (lf 1564735)) (node (lf 1585320401457348696) (lf 1153052357631524902) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3293449)) (node (node (lf 1351717) (lf 138551887888456) (lf 1351717) (lf 1351717)) (node (lf 8486430125394151096454) (lf 9002839845076273135624) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16577781927) (lf 15838576720) (lf 16577781927) (lf 16577781927)) (lf 3178821)))) (node (node (node (node (lf 1106053) (lf 3293521) (lf 1106053) (lf 1106053)) (node (lf 10847144904496058220550) (lf 918821190502694940) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 972888033719779464) (lf 81373255860236) (lf 972888033719779464) (lf 972888033719779464)) (lf 7449960491)) (node (node (lf 92918464454789) (lf 9664225296) (lf 92918464454789) (lf 92918464454789)) (node (lf 59926672416781) (lf 9298023791147809767454) (lf 59926672416781) (lf 59926672416781)) (node (lf 12396644407632368042000) (lf 93468420816916) (lf 12396644407632368042000) (lf 12396644407632368042000)) (lf 16577896691)) (node (node (lf 10671480971) (lf 900827140743299136) (lf 10671480971) (lf 10671480971)) (node (lf 134702591025301) (lf 882782498349154316) (lf 134702591025301) (lf 134702591025301)) (node (lf 104576584825608356753915930) (lf 8707610890496253411364) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 141304224719085)) (node (node (lf 1302683) (lf 94568603549726) (lf 1302683) (lf 1302683)) (node (lf 175926222979120) (lf 14161576004) (lf 175926222979120) (lf 175926222979120)) (node (lf 1876163) (lf 15570108464) (lf 1876163) (lf 1876163)) (lf 3490077))) (node (node (node (lf 1409359877) (lf 3440993) (lf 1409359877) (lf 1409359877)) (node (lf 57727112241161) (lf 918828887084204060) (lf 57727112241161) (lf 57727112241161)) (node (lf 1679437) (lf 9395634188) (lf 1679437) (lf 1679437)) (lf 15906726093)) (node (node (lf 11476770955) (lf 11543273516) (lf 11476770955) (lf 11476770955)) (node (lf 16040583339) (lf 8265042157312772997160) (lf 16040583339) (lf 16040583339)) (node (lf 119311307415701) (lf 882795697656070180) (lf 119311307415701) (lf 119311307415701)) (lf 7852564533)) (node (node (lf 44533509398537) (lf 1144037463741677664) (lf 44533509398537) (lf 44533509398537)) (node (lf 1515577) (lf 122606553661476) (lf 1515577) (lf 1515577)) (node (lf 1810525) (lf 107763145932836) (lf 1810525) (lf 1810525)) (lf 140204310388927)) (node (node (lf 88521357615247) (lf 138549740404776) (lf 88521357615247) (lf 88521357615247)) (node (lf 46734412161093) (lf 720654014831771656) (lf 46734412161093) (lf 46734412161093)) (node (lf 7047258149) (lf 134152364916786) (lf 7047258149) (lf 7047258149)) (lf 3309863))) (node (node (node (lf 11074183301) (lf 3244397) (lf 11074183301) (lf 11074183301)) (node (lf 128104447402121) (lf 954873077803057180) (lf 128104447402121) (lf 128104447402121)) (node (lf 130305886822541) (lf 882782498147827724) (lf 130305886822541) (lf 130305886822541)) (lf 1957999)) (node (node (lf 81000834017453136398098442) (lf 16912449571) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 1369129474381414440) (lf 7822320312737077985344) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 2023641) (lf 129753110380592) (lf 2023641) (lf 2023641)) (lf 17114783987)) (node (node (lf 12013707411) (lf 864770297587531792) (lf 12013707411) (lf 12013707411)) (node (lf 12819259547) (lf 122606552743972) (lf 12819259547) (lf 12819259547)) (node (lf 16980353229) (lf 97867675353126) (lf 16980353229) (lf 16980353229)) (lf 1157564759124213952)) (node (node (lf 123156108132496) (lf 123157382692916) (lf 123156108132496) (lf 123156108132496)) (node (lf 8412670172895966150788) (lf 747672308155727880) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15369543845) (lf 12751339582) (lf 15369543845) (lf 15369543845)) (lf 3277107))) (node (node (node (lf 11208417415) (lf 3187075) (lf 11208417415) (lf 11208417415)) (node (lf 11611234443) (lf 1135030259721961500) (lf 11611234443) (lf 11611234443)) (node (lf 999912930287337614) (lf 78070694674446) (lf 999912930287337614) (lf 999912930287337614)) (lf 17114718443)) (node (node (lf 1171471) (lf 123158389325852) (lf 1171471) (lf 1171471)) (node (lf 29140480991253) (lf 1004379691844468744) (lf 29140480991253) (lf 29140480991253)) (node (lf 6510288969) (lf 2097312) (lf 6510288969) (lf 6510288969)) (lf 2072827)) (node (node (lf 116560313360530) (lf 9297969740255699828752) (lf 116560313360530) (lf 116560313360530)) (node (lf 8523341855) (lf 14966669354) (lf 8523341855) (lf 8523341855)) (node (lf 141302345441441) (lf 104465013653546) (lf 141302345441441) (lf 141302345441441)) (lf 3244301)) (node (node (lf 88255274378863047984037892) (lf 138552156323916) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 57729796874309) (lf 9127460872) (lf 57729796874309) (lf 57729796874309)) (node (lf 7047258185) (lf 129757942218856) (lf 7047258185) (lf 7047258185)) (lf 3293509)))) (node (node (node (node (lf 1597573) (lf 3424597) (lf 1597573) (lf 1597573)) (node (lf 15503515783) (lf 1134993975837704220) (lf 15503515783) (lf 15503515783)) (node (lf 1044953874296242312) (lf 87970325856268) (lf 1044953874296242312) (lf 1044953874296242312)) (lf 15906726059)) (node (node (lf 756683911430455428) (lf 878296495001272336) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 130303739125925) (lf 8264952085320225423400) (lf 130303739125925) (lf 130303739125925)) (node (lf 1745107) (lf 101165002326036) (lf 1745107) (lf 1745107)) (lf 16577880243)) (node (node (lf 13892837519) (lf 1008911880586788928) (lf 13892837519) (lf 13892837519)) (node (lf 1098979476296319124) (lf 1099000914021089292) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 2056413) (lf 828752495148138532) (lf 2056413) (lf 2056413)) (lf 9445872513900345131228)) (node (node (lf 10478164980977407000588) (lf 112160789856286) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 141300197695649) (lf 15570985064) (lf 141300197695649) (lf 141300197695649)) (node (lf 1892547) (lf 2097200) (lf 1892547) (lf 1892547)) (lf 3440927))) (node (node (node (lf 2483134469) (lf 3539297) (lf 2483134469) (lf 2483134469)) (node (lf 31338833158153) (lf 864790088797028380) (lf 31338833158153) (lf 31338833158153)) (node (lf 59928820162573) (lf 828739302619283468) (lf 59928820162573) (lf 59928820162573)) (lf 130307900154029)) (node (node (lf 13624270987) (lf 12080144436) (lf 13624270987) (lf 13624270987)) (node (lf 16040386703) (lf 9298167911833444024360) (lf 16040386703) (lf 16040386703)) (node (lf 134704470204565) (lf 140748495519780) (lf 134704470204565) (lf 134704470204565)) (lf 139104664576181)) (node (node (lf 79724190736521) (lf 94567664025616) (lf 79724190736521) (lf 79724190736521)) (node (lf 532537) (lf 14966587440) (lf 532537) (lf 532537)) (node (lf 6510321693) (lf 134151425392676) (lf 6510321693) (lf 6510321693)) (lf 9445881518900173848766)) (node (node (lf 105014166282383) (lf 109962706092076) (lf 105014166282383) (lf 105014166282383)) (node (lf 117111747322053) (lf 738678308946083848) (lf 117111747322053) (lf 117111747322053)) (node (lf 7852564549) (lf 12348686392) (lf 7852564549) (lf 7852564549)) (lf 3244331))) (node (node (node (lf 1105927) (lf 3285391) (lf 1105927) (lf 1105927)) (node (lf 128105521160329) (lf 927853678659469340) (lf 128105521160329) (lf 128105521160329)) (node (lf 1062962225558880396) (lf 1153051256375050252) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 1648378493627318350)) (node (node (lf 112709673787531) (lf 17046986878) (lf 112709673787531) (lf 112709673787531)) (node (lf 11215908654132547092496) (lf 7600977398250670227520) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 1728663) (lf 12349341752) (lf 1728663) (lf 1728663)) (lf 7047159865)) (node (node (lf 1220629) (lf 1008885487810871312) (lf 1220629) (lf 1220629)) (node (lf 12013887643) (lf 950363985986175012) (lf 12013887643) (lf 12013887643)) (node (lf 1040479) (lf 107763280150566) (lf 1040479) (lf 1040479)) (lf 3252619)) (node (node (lf 303139) (lf 112163071557696) (lf 303139) (lf 303139)) (node (lf 4899528711) (lf 1153012773199069192) (lf 4899528711) (lf 4899528711)) (node (lf 7449927719) (lf 134153170223166) (lf 7449927719) (lf 7449927719)) (lf 3506487))) (node (node (node (lf 40133315338247) (lf 3416479) (lf 40133315338247) (lf 40133315338247)) (node (lf 1400971) (lf 7084306415907579953182) (lf 1400971) (lf 1400971)) (node (lf 44535523156041) (lf 828740402130911246) (lf 44535523156041) (lf 44535523156041)) (lf 17248936173)) (node (node (lf 9961593089371192508422) (lf 864783498371137576) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 64325255864357) (lf 1004392885984198664) (lf 64325255864357) (lf 64325255864357)) (node (lf 14564368585) (lf 140750643003460) (lf 14564368585) (lf 14564368585)) (lf 2056435)) (node (node (lf 188435) (lf 11274616860) (lf 188435) (lf 188435)) (node (lf 12953575583) (lf 1728560) (lf 12953575583) (lf 12953575583)) (node (lf 1153045214564941984) (lf 129753781469226) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3244303)) (node (node (lf 95119098552453) (lf 138552290541646) (lf 95119098552453) (lf 95119098552453)) (node (lf 57729796874249) (lf 134149546344456) (lf 57729796874249) (lf 57729796874249)) (node (lf 15638257833) (lf 17181802604) (lf 15638257833) (lf 15638257833)) (lf 3424585)))) (node (node (node (node (lf 1204363) (lf 3359063) (lf 1204363) (lf 1204363)) (node (lf 31338833174565) (lf 900812289282998300) (lf 31338833174565) (lf 31338833174565)) (node (lf 5167996939) (lf 140748226920460) (lf 5167996939) (lf 5167996939)) (lf 15772246187)) (node (node (lf 900812294115631238) (lf 1335324) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 129753983303844) (lf 7600923341861002149928) (lf 129753983303844) (lf 129753983303844)) (node (lf 1744981) (lf 129752305074196) (lf 1744981) (lf 1744981)) (lf 8389566579)) (node (node (lf 26939175854093) (lf 1144021520621748288) (lf 26939175854093) (lf 26939175854093)) (node (lf 3825623079) (lf 14161133582) (lf 3825623079) (lf 3825623079)) (node (lf 1826971) (lf 140748494602276) (lf 1826971) (lf 1826971)) (lf 1139548161054703836)) (node (node (lf 1279072873654419468) (lf 138549069316126) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 1153027620231119008) (lf 15973638254) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1925283) (lf 17180524592) (lf 1925283) (lf 1925283)) (lf 3178789))) (node (node (node (lf 4630814725) (lf 3342691) (lf 4630814725) (lf 4630814725)) (node (lf 57728186064937) (lf 1144013269854748700) (lf 57728186064937) (lf 57728186064937)) (node (lf 100344827939109294114947084) (lf 107761535320076) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 16980484301)) (node (node (lf 1155085) (lf 12885450816) (lf 1155085) (lf 1155085)) (node (lf 130853293572238) (lf 9371756731943835041836) (lf 130853293572238) (lf 130853293572238)) (node (lf 9002984002601856041108) (lf 140748629737510) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 139104664330421)) (node (node (lf 720655664502898824) (lf 112159850332176) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 4362543145) (lf 116011631378500) (lf 4362543145) (lf 4362543145)) (node (lf 8389369933) (lf 1062939679261327396) (lf 8389369933) (lf 8389369933)) (lf 141304359002305)) (node (node (lf 8191210140627843104910) (lf 123156845821996) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 117111478853765) (lf 140748226887688) (lf 117111478853765) (lf 117111478853765)) (node (lf 16443580645) (lf 134152767569976) (lf 16443580645) (lf 16443580645)) (lf 3506477))) (node (node (node (lf 4765048839) (lf 3424627) (lf 4765048839) (lf 4765048839)) (node (lf 1044936279962468488) (lf 1144026463994478620) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 61028331806735) (lf 10738581518) (lf 61028331806735) (lf 61028331806735)) (lf 16040943823)) (node (node (lf 112711552868493) (lf 98966985670684) (lf 112711552868493) (lf 112711552868493)) (node (lf 16308936883) (lf 8265069192104676802624) (lf 16308936883) (lf 16308936883)) (node (lf 2023623) (lf 140749837697080) (lf 2023623) (lf 2023623)) (lf 1693417238545760312)) (node (node (lf 46732801187861) (lf 7379454313390888255504) (lf 46732801187861) (lf 46732801187861)) (node (lf 137451705614490) (lf 140752454975524) (lf 137451705614490) (lf 137451705614490)) (node (lf 2089183) (lf 130853024677926) (lf 2089183) (lf 2089183)) (lf 3350935)) (node (node (lf 1351843) (lf 138551351017536) (lf 1351843) (lf 1351843)) (node (lf 13490512007) (lf 1044909887320358920) (lf 13490512007) (lf 13490512007)) (node (lf 15638257831) (lf 129755526299716) (lf 15638257831) (lf 15638257831)) (lf 3440961))) (node (node (node (lf 9740205138888510980100) (lf 3359103) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 26941055131685) (lf 6641602572536254922782) (lf 26941055131685) (lf 26941055131685)) (node (lf 44535523123217) (lf 129751902421006) (lf 44535523123217) (lf 44535523123217)) (lf 15973843176)) (node (node (lf 9731956875) (lf 878300894926897196) (lf 9731956875) (lf 9731956875)) (node (lf 101716973740197) (lf 950357387037261832) (lf 101716973740197) (lf 101716973740197)) (node (lf 1007709) (lf 17181179984) (lf 1007709) (lf 1007709)) (lf 1711436586065756268)) (node (node (lf 10671546503) (lf 13422362652) (lf 10671546503) (lf 10671546503)) (node (lf 2089151) (lf 14161428530) (lf 2089151) (lf 2089151)) (node (lf 942181) (lf 11945787440) (lf 942181) (lf 942181)) (lf 3178773)) (node (node (lf 99517413499013) (lf 139652204838996) (lf 99517413499013) (lf 99517413499013)) (node (lf 128106595147973) (lf 1098953083654373384) (lf 128106595147973) (lf 128106595147973)) (node (lf 128108474212521) (lf 140750239694910) (lf 128108474212521) (lf 128108474212521)) (lf 3457357))))) (node (node (node (node (node (lf 90117) (lf 3457359) (lf 90117) (lf 90117)) (node (lf 8412526037914533249156) (lf 774706000279355420) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 128106595131529) (lf 78074720927756) (lf 128106595131529) (lf 128106595131529)) (lf 7315742763)) (node (node (lf 92918464454791) (lf 3506559) (lf 92918464454791) (lf 92918464454791)) (node (lf 59926403964941) (lf 7600923336363444011038) (lf 59926403964941) (lf 59926403964941)) (node (lf 53331750363153) (lf 738678309751390228) (lf 53331750363153) (lf 53331750363153)) (lf 7852679219)) (node (node (lf 10671497359) (lf 954870335466537012) (lf 10671497359) (lf 10671497359)) (node (lf 134702322573461) (lf 1004384090159480844) (lf 134702322573461) (lf 134702322573461)) (node (lf 1007691) (lf 6789149506826970382372) (lf 1007691) (lf 1007691)) (lf 141304224768245)) (node (node (lf 1946378251) (lf 16912449564) (lf 1946378251) (lf 1946378251)) (node (lf 175926223028280) (lf 1062965522885083192) (lf 175926223028280) (lf 175926223028280)) (node (lf 1892581) (lf 12751192112) (lf 1892581) (lf 1892581)) (lf 3391773))) (node (node (node (lf 7158066364012550996100) (lf 3318163) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 57727649128487) (lf 1134999473395925020) (lf 57727649128487) (lf 57727649128487)) (node (lf 15772278987) (lf 6789167508031340363788) (lf 15772278987) (lf 15772278987)) (lf 13429788191944845590572)) (node (node (lf 2885804043) (lf 13087604776) (lf 2885804043) (lf 2885804043)) (node (lf 11476983951) (lf 7527172394363048755240) (lf 11476983951) (lf 11476983951)) (node (lf 102762974726248130400632852) (lf 90170691289124) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 8389566549)) (node (node (lf 26939175837705) (lf 1008918479804039244) (lf 26939175837705) (lf 26939175837705)) (node (lf 1396149973103820822) (lf 950360686377500692) (lf 1396149973103820822) (lf 1396149973103820822)) (node (lf 1663131) (lf 8707691955289546227748) (lf 1663131) (lf 1663131)) (lf 1720444884026638398)) (node (node (lf 10551960982613777399822) (lf 112161460944936) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1630403) (lf 140753059438696) (lf 1630403) (lf 1630403)) (node (lf 7315726437) (lf 104465550524466) (lf 7315726437) (lf 7315726437)) (lf 3162407))) (node (node (node (lf 10000375941) (lf 3342697) (lf 10000375941) (lf 10000375941)) (node (lf 128104447402149) (lf 1144019866924613660) (lf 128104447402149) (lf 128104447402149)) (node (lf 130305886871693) (lf 134149814779916) (lf 130305886871693) (lf 130305886871693)) (lf 130307497500845)) (node (node (lf 80999653353768227677749252) (lf 14228414548) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 35737416605713) (lf 9371810779537410097204) (lf 35737416605713) (lf 35737416605713)) (node (lf 1777875) (lf 107762877497392) (lf 1777875) (lf 1777875)) (lf 1103514964915290292)) (node (node (lf 3422724115) (lf 139647641436176) (lf 3422724115) (lf 3422724115)) (node (lf 12886417576) (lf 134154579869812) (lf 12886417576) (lf 12886417576)) (node (lf 16980386013) (lf 11140464678) (lf 16980386013) (lf 16980386013)) (lf 17249050817)) (node (node (lf 123708011454623) (lf 112162266251316) (lf 123708011454623) (lf 123708011454623)) (node (lf 7822338331541218279556) (lf 8560027915313891016712) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15906676901) (lf 1098979471933440056) (lf 15906676901) (lf 15906676901)) (lf 3326257))) (node (node (node (lf 10134610055) (lf 3449251) (lf 10134610055) (lf 10134610055)) (node (lf 10994736873683535806474) (lf 1008922871206674460) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 131405532717255) (lf 93468018163726) (lf 131405532717255) (lf 131405532717255)) (lf 17114718415)) (node (node (lf 918828891648401546) (lf 112163272884252) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 31339638579237) (lf 9372081002112122585152) (lf 31339638579237) (lf 31339638579237)) (node (lf 6510288981) (lf 15839002732) (lf 6510288981) (lf 6510288981)) (lf 17114833147)) (node (node (lf 117110136283269) (lf 9371702673355143708688) (lf 117110136283269) (lf 117110136283269)) (node (lf 4362592287) (lf 1044951123167608870) (lf 4362592287) (lf 4362592287)) (node (lf 1585320401457348688) (lf 828755793683021866) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3326217)) (node (node (lf 29140078370853) (lf 139651399532616) (lf 29140078370853) (lf 29140078370853)) (node (lf 1646665) (lf 1153022668803866632) (lf 1646665) (lf 1646665)) (node (lf 15503777959) (lf 15972810832) (lf 15503777959) (lf 15503777959)) (lf 3195205)))) (node (node (node (node (lf 1138821) (lf 3342673) (lf 1138821) (lf 1138821)) (node (lf 11342766215) (lf 927828389891653660) (lf 11342766215) (lf 11342766215)) (node (lf 1044945627757707400) (lf 1153002877862707212) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 16040960235)) (node (node (lf 110510650499205) (lf 13087408144) (lf 110510650499205) (lf 110510650499205)) (node (lf 59926403915789) (lf 9371810767442782191646) (lf 59926403915789) (lf 59926403915789)) (node (lf 696403) (lf 9932505108) (lf 696403) (lf 696403)) (lf 16846332147)) (node (node (lf 13892706443) (lf 918839888039215168) (lf 13892706443) (lf 13892706443)) (node (lf 134702322458773) (lf 1004410478438940684) (lf 134702322458773) (lf 134702322458773)) (node (lf 1827037) (lf 1153012775078117412) (lf 1827037) (lf 1827037)) (lf 141304224719069)) (node (node (lf 1269907) (lf 98966650126366) (lf 1269907) (lf 1269907)) (node (lf 106115691389089) (lf 14966882372) (lf 106115691389089) (lf 106115691389089)) (node (lf 1876131) (lf 15838576688) (lf 1876131) (lf 1876131)) (lf 3522845))) (node (node (node (lf 2483101701) (lf 3473761) (lf 2483101701) (lf 2483101701)) (node (lf 31339370061861) (lf 927836086473162780) (lf 31339370061861) (lf 31339370061861)) (node (lf 59928551710789) (lf 140746883989516) (lf 59928551710789) (lf 59928551710789)) (lf 15906726061)) (node (node (lf 13624254603) (lf 13087637548) (lf 13624254603) (lf 13624254603)) (node (lf 16040419471) (lf 9298059825442386935848) (lf 16040419471) (lf 16040419471)) (node (lf 134704738771093) (lf 90170691551268) (lf 134704738771093) (lf 134704738771093)) (lf 7852433461)) (node (node (lf 10035389073414974177288) (lf 9663905808) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 4362543157) (lf 116009618112550) (lf 4362543157) (lf 4362543157)) (node (lf 6510321749) (lf 11006509092) (lf 6510321749) (lf 6510321749)) (lf 9445881521099734106334)) (node (node (lf 105014166282395) (lf 139649252048936) (lf 105014166282395) (lf 105014166282395)) (node (lf 97926681079912863791333380) (lf 78074452492296) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7852630117) (lf 17181327410) (lf 7852630117) (lf 7852630117)) (lf 3326247))) (node (node (node (lf 13221666949) (lf 3309933) (lf 13221666949) (lf 13221666949)) (node (lf 101716168319113) (lf 1008916274136809500) (lf 101716168319113) (lf 101716168319113)) (node (lf 130306960629901) (lf 1153029266142167052) (lf 130306960629901) (lf 130306960629901)) (lf 69826438324303)) (node (node (lf 81000834017453136196747268) (lf 16912769148) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 1369121227708629008) (lf 8265042170506912530496) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 1777815) (lf 134151156957232) (lf 1777815) (lf 1777815)) (lf 17114783975)) (node (node (lf 12013723795) (lf 900799095143366672) (lf 12013723795) (lf 12013723795)) (node (lf 16845889715) (lf 1004403882979688484) (lf 16845889715) (lf 16845889715)) (node (lf 1135030266232471756) (lf 101166210285606) (lf 1135030266232471756) (lf 1135030266232471756)) (lf 3162371)) (node (node (lf 123158188531870) (lf 138550545711156) (lf 123158188531870) (lf 123158188531870)) (node (lf 1630279) (lf 6789149491433807593480) (lf 1630279) (lf 1630279)) (node (lf 1892455) (lf 127556100358206) (lf 1892455) (lf 1892455)) (lf 3391797))) (node (node (node (lf 13356032135) (lf 3219847) (lf 13356032135) (lf 13356032135)) (node (lf 15772000427) (lf 1144037459110920220) (lf 15772000427) (lf 15772000427)) (node (lf 1071978770998050958) (lf 140747018207246) (lf 1071978770998050958) (lf 1071978770998050958)) (lf 17114718439)) (node (node (lf 43431850270731) (lf 138549404860444) (lf 43431850270731) (lf 43431850270731)) (node (lf 64324987412517) (lf 950340894362599432) (lf 64324987412517) (lf 64324987412517)) (node (lf 794713) (lf 140750240350270) (lf 794713) (lf 794713)) (lf 17114816755)) (node (node (lf 954862087049461892) (lf 9371756716550672252944) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1581247) (lf 116010825220144) (lf 1581247) (lf 1581247)) (node (lf 1153045214564942040) (lf 107763548586026) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3293453)) (node (node (lf 88255274414891845003001860) (lf 139651667968076) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 44535120437257) (lf 127552476479496) (lf 44535120437257) (lf 44535120437257)) (node (lf 7047028777) (lf 17181769832) (lf 7047028777) (lf 7047028777)) (lf 3342661)))) (node (node (node (node (lf 1138823) (lf 3473749) (lf 1138823) (lf 1138823)) (node (lf 1035920284480454790) (lf 1144001175226662940) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 1663051) (lf 10738565132) (lf 1663051) (lf 1663051)) (lf 16846282987)) (node (node (lf 900799099506311300) (lf 900827137522073616) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 130303739125901) (lf 9371756729744811786280) (lf 130303739125901) (lf 130303739125901)) (node (lf 1728707) (lf 9002839851673342902292) (lf 1728707) (lf 1728707)) (lf 16846315699)) (node (node (lf 7600770206283894702214) (lf 1008913531800387648) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 1098977826827436180) (lf 116009215311886) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1810587) (lf 11006246948) (lf 1810587) (lf 1810587)) (lf 1153060609606975724)) (node (node (lf 1279072873654468628) (lf 113260301500446) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 106115624272032) (lf 15571083368) (lf 106115624272032) (lf 106115624272032)) (node (lf 1892515) (lf 107757508788272) (lf 1892515) (lf 1892515)) (lf 3473695))) (node (node (node (lf 4630618117) (lf 3162467) (lf 4630618117) (lf 4630618117)) (node (lf 57728185999397) (lf 954862082686615580) (lf 57728185999397) (lf 57728185999397)) (node (lf 59928551661581) (lf 9002839847275296391180) (lf 59928551661581) (lf 59928551661581)) (lf 16980484325)) (node (node (lf 11476885643) (lf 13087703092) (lf 11476885643) (lf 11476885643)) (node (lf 16040583311) (lf 9371954888128416448552) (lf 16040583311) (lf 16040583311)) (node (lf 9003002018649834406084) (lf 11141382182) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 134706483601589)) (node (node (lf 88520417992845) (lf 98965710602256) (lf 88520417992845) (lf 88520417992845)) (node (lf 466985) (lf 116010826072120) (lf 466985) (lf 466985)) (node (lf 6241820749) (lf 17181212708) (lf 6241820749) (lf 6241820749)) (lf 9408965512754617893054)) (node (node (lf 105014032031895) (lf 112161729380396) (lf 105014032031895) (lf 105014032031895)) (node (lf 125907840344261) (lf 87970057420808) (lf 125907840344261) (lf 125907840344261)) (node (lf 7852564517) (lf 127555697705016) (lf 7852564517) (lf 7852564517)) (lf 3260715))) (node (node (node (lf 1006706695) (lf 3342703) (lf 1006706695) (lf 1006706695)) (node (lf 828755251310133384) (lf 954875276826345500) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 1062970472097464460) (lf 1153055654421626892) (lf 1062970472097464460) (lf 1062970472097464460)) (lf 1648386740300103758)) (node (node (lf 112711552835723) (lf 17047249022) (lf 112711552835723) (lf 112711552835723)) (node (lf 1466419) (lf 8265060184905422045248) (lf 1466419) (lf 1466419)) (node (lf 1827015) (lf 855785095008075832) (lf 1827015) (lf 1827015)) (lf 206715971502168)) (node (node (lf 46731190509587) (lf 1134986279256293392) (lf 46731190509587) (lf 46731190509587)) (node (lf 16845791403) (lf 1044951123033391140) (lf 16845791403) (lf 16845791403)) (node (lf 778271) (lf 11140726822) (lf 778271) (lf 778271)) (lf 3260675)) (node (node (lf 319523) (lf 113262583201856) (lf 319523) (lf 319523)) (node (lf 5302181895) (lf 93467615510536) (lf 5302181895) (lf 5302181895)) (node (lf 16040927463) (lf 17181425726) (lf 16040927463) (lf 16040927463)) (lf 3350935))) (node (node (node (lf 40133315338245) (lf 3441021) (lf 40133315338245) (lf 40133315338245)) (node (lf 1925291) (lf 7379454321087469649950) (lf 1925291) (lf 1925291)) (node (lf 53331750412365) (lf 1153022669206519822) (lf 53331750412365) (lf 53331750412365)) (lf 17248936169)) (node (node (lf 9961593097067841052682) (lf 900812295390167080) (lf 9961593097067841052682) (lf 9961593097067841052682)) (node (lf 64325255864341) (lf 950350789967396872) (lf 64325255864341) (lf 64325255864341)) (node (lf 15101272265) (lf 127554087092304) (lf 15101272265) (lf 15101272265)) (lf 2056427)) (node (node (lf 253975) (lf 11543085084) (lf 253975) (lf 253975)) (node (lf 17114341567) (lf 1826864) (lf 17114341567) (lf 17114341567)) (node (lf 1153045214564909216) (lf 130853293113386) (lf 1153045214564909216) (lf 1153045214564909216)) (lf 3293455)) (node (node (lf 125905692598437) (lf 139651802185806) (lf 125905692598437) (lf 125905692598437)) (node (lf 99135164195684672269221896) (lf 17180983304) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 128108608430249) (lf 17181818990) (lf 128108608430249) (lf 128108608430249)) (lf 3457353)))) (node (node (node (node (lf 1335435) (lf 3408215) (lf 1335435) (lf 1335435)) (node (lf 22542605918217) (lf 918826688060915740) (lf 22542605918217) (lf 22542605918217)) (node (lf 5302214667) (lf 6789140486433576091660) (lf 5302214667) (lf 5302214667)) (lf 9224444023324234301610)) (node (node (lf 900812294115631236) (lf 1597468) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 129753983303820) (lf 7822284270745919422504) (lf 129753983303820) (lf 129753983303820)) (node (lf 51132995510293) (lf 134150351650836) (lf 51132995510293) (lf 51132995510293)) (lf 7852679253)) (node (node (lf 44531361898509) (lf 918844288233209928) (lf 44531361898509) (lf 44531361898509)) (node (lf 4228325415) (lf 14966439950) (lf 4228325415) (lf 4228325415)) (node (lf 1728715) (lf 97867541135396) (lf 1728715) (lf 1728715)) (lf 1153060609204256988)) (node (node (lf 1302559) (lf 139648580960286) (lf 1302559) (lf 1302559)) (node (lf 140750441873568) (lf 16376291444) (lf 140750441873568) (lf 140750441873568)) (node (lf 1990851) (lf 140753058463792) (lf 1990851) (lf 1990851)) (lf 3195173))) (node (node (node (lf 9463472261) (lf 3178857) (lf 9463472261) (lf 9463472261)) (node (lf 57727649128457) (lf 918839882200645660) (lf 57727649128457) (lf 57727649128457)) (node (lf 100344827939107644646129676) (lf 9395896332) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 16980484269)) (node (node (lf 24740957921293) (lf 13087801408) (lf 24740957921293) (lf 24740957921293)) (node (lf 130854635782286) (lf 7822338316140471222316) (lf 130854635782286) (lf 130854635782286)) (node (lf 9003002017000365523092) (lf 93469226172458) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 134705544077493)) (node (node (lf 79724123619464) (lf 113259361976336) (lf 79724123619464) (lf 79724123619464)) (node (lf 106115288703145) (lf 14161281104) (lf 106115288703145) (lf 106115288703145)) (node (lf 6241755165) (lf 1153049058962374692) (lf 6241755165) (lf 6241755165)) (lf 17249067233)) (node (node (lf 8191210140627843072142) (lf 138550008840236) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 125908377247941) (lf 6125057697579801018376) (lf 125908377247941) (lf 125908377247941)) (node (lf 15638241477) (lf 17181376568) (lf 15638241477) (lf 15638241477)) (lf 3178801))) (node (node (node (lf 9597689991) (lf 3252619) (lf 9597689991) (lf 9597689991)) (node (lf 1044936279962452104) (lf 954876376337989660) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 100949364644900102929465414) (lf 87970460336142) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 1958123)) (node (node (lf 112711552835717) (lf 105564055535644) (lf 112711552835717) (lf 112711552835717)) (node (lf 133602810945683) (lf 9371873836529263165504) (lf 133602810945683) (lf 133602810945683)) (node (lf 1630359) (lf 12751994942) (lf 1630359) (lf 1630359)) (lf 206715166064696)) (node (node (lf 10182836931262867980292) (lf 7527028265980833103888) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 137451705548954) (lf 122606686961702) (lf 137451705548954) (lf 137451705548954)) (node (lf 1826975) (lf 17181229094) (lf 1826975) (lf 1826975)) (lf 3178761)) (node (node (lf 1368227) (lf 139650862661696) (lf 1368227) (lf 1368227)) (node (lf 15503843527) (lf 140746615554056) (lf 15503843527) (lf 15503843527)) (node (lf 16577847527) (lf 130855037943876) (lf 16577847527) (lf 16577847527)) (lf 3506497))) (node (node (node (lf 79791760605864921497911300) (lf 3383707) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 26941055131661) (lf 8264952079822667284510) (lf 26941055131661) (lf 26941055131661)) (node (lf 53331750412305) (lf 134149948997646) (lf 53331750412305) (lf 53331750412305)) (lf 17181819116)) (node (node (lf 113809185431691) (lf 918841537910636588) (lf 113809185431691) (lf 113809185431691)) (node (lf 101716973740181) (lf 1004403881100640264) (lf 101716973740181) (lf 101716973740181)) (node (lf 761883) (lf 1062977066146562152) (lf 761883) (lf 761883)) (lf 1711436586065756252)) (node (node (lf 86871553228934) (lf 13690830876) (lf 86871553228934) (lf 86871553228934)) (node (lf 17114325151) (lf 14161477688) (lf 17114325151) (lf 17114325151)) (node (lf 876647) (lf 12348489776) (lf 876647) (lf 876647)) (lf 3195157)) (node (node (lf 125906229502117) (lf 138553498501216) (lf 125906229502117) (lf 125906229502117)) (node (lf 110514274869385) (lf 1153049057083326472) (lf 110514274869385) (lf 110514274869385)) (node (lf 15638012073) (lf 1153049060707205182) (lf 15638012073) (lf 15638012073)) (lf 3490125))))) (node (node (node (node (node (lf 90119) (lf 3211601) (lf 90119) (lf 90119)) (node (lf 8412526040113556504708) (lf 810734797835190300) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 128107668906121) (lf 639588118269378572) (lf 128107668906121) (lf 128107668906121)) (lf 8255299691)) (node (node (lf 110510650499207) (lf 3539327) (lf 110510650499207) (lf 110510650499207)) (node (lf 26941055082509) (lf 7822284265248361283614) (lf 26941055082509) (lf 26941055082509)) (node (lf 12396576851988690042896) (lf 10738630676) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 8255332403)) (node (node (lf 113810124972175) (lf 1008913530995081268) (lf 113810124972175) (lf 113810124972175)) (node (lf 101716973625493) (lf 14161117196) (lf 101716973625493) (lf 101716973625493)) (node (lf 614427) (lf 91270471270436) (lf 614427) (lf 614427)) (lf 141304224768237)) (node (node (lf 10671579283) (lf 17046683676) (lf 10671579283) (lf 10671579283)) (node (lf 175926223028272) (lf 1071972722139840568) (lf 175926223028272) (lf 175926223028272)) (node (lf 1925349) (lf 13153894448) (lf 1925349) (lf 1925349)) (lf 3440925))) (node (node (node (lf 1089541) (lf 3375457) (lf 1089541) (lf 1089541)) (node (lf 31338833174537) (lf 1144006672784883740) (lf 31338833174537) (lf 31338833174537)) (node (lf 13893197963) (lf 93467883945996) (lf 13893197963) (lf 13893197963)) (lf 13429720636300764741676)) (node (node (lf 9597722763) (lf 11543085091) (lf 9597722763) (lf 9597722763)) (node (lf 16040419495) (lf 7600959370658021179432) (lf 16040419495) (lf 16040419495)) (node (lf 134705007239381) (lf 828752502127525924) (lf 134705007239381) (lf 134705007239381)) (lf 8389566517)) (node (node (lf 44531361882121) (lf 1144026468625399884) (lf 44531361882121) (lf 44531361882121)) (node (lf 1396146674166186006) (lf 14161182740) (lf 1396146674166186006) (lf 1396146674166186006)) (node (lf 2056347) (lf 1153022670682914852) (lf 2056347) (lf 2056347)) (lf 141304358953151)) (node (node (lf 10551960982613777367054) (lf 116559507521576) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 1663171) (lf 76974940848136) (lf 1663171) (lf 1663171)) (node (lf 7852597349) (lf 11946033202) (lf 7852597349) (lf 7852597349)) (lf 3211559))) (node (node (node (lf 11074117765) (lf 3178861) (lf 11074117765) (lf 11074117765)) (node (lf 101716168335497) (lf 918844280247222300) (lf 101716168335497) (lf 101716168335497)) (node (lf 130306960629957) (lf 17181016076) (lf 130306960629957) (lf 130306960629957)) (lf 139104127393965)) (node (node (lf 81000833945388945089052676) (lf 14228676692) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 35737416572945) (lf 7527172407557188288576) (lf 35737416572945) (lf 35737416572945)) (node (lf 1827033) (lf 10738073648) (lf 1827033) (lf 1827033)) (lf 9298262528114529304756)) (node (node (lf 10134659219) (lf 756683904920027152) (lf 10134659219) (lf 10134659219)) (node (lf 105565532881064) (lf 950350791846445092) (lf 105565532881064) (lf 105565532881064)) (node (lf 14832804045) (lf 1044926379994775590) (lf 14832804045) (lf 14832804045)) (lf 141304224555201)) (node (node (lf 123708011454609) (lf 113261777895476) (lf 123708011454609) (lf 123708011454609)) (node (lf 8412634141899923931268) (lf 8707601867903835865096) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16443547845) (lf 140749837041720) (lf 16443547845) (lf 16443547845)) (lf 3162419))) (node (node (node (lf 11208351879) (lf 3506553) (lf 11208351879) (lf 11208351879)) (node (lf 1342130965958639626) (lf 1135023662652096540) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 131405532717199) (lf 828740400520232974) (lf 131405532717199) (lf 131405532717199)) (lf 2089199)) (node (node (lf 918828891447050372) (lf 116561319460892) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 31339638579221) (lf 8265096218100487585864) (lf 31339638579221) (lf 31339638579221)) (node (lf 5973385289) (lf 15973220462) (lf 5973385289) (lf 5973385289)) (lf 16980599027)) (node (node (lf 98966046916740) (lf 7600833256674315042832) (lf 98966046916740) (lf 98966046916740)) (node (lf 8523358271) (lf 140752454991910) (lf 8523358271) (lf 8523358271)) (node (lf 1585320401457315920) (lf 11408900138) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3178765)) (node (node (lf 88253503491431971867082756) (lf 116561923440716) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 57729259987013) (lf 104462731952136) (lf 57729259987013) (lf 57729259987013)) (node (lf 9076870068535266164902) (lf 16375513168) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3227973)))) (node (node (node (node (lf 1204357) (lf 3375445) (lf 1204357) (lf 1204357)) (node (lf 15503532199) (lf 954849988058529820) (lf 15503532199) (lf 15503532199)) (node (lf 8560262138234951729288) (lf 738678309214519308) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 16846266603)) (node (node (lf 110512261111941) (lf 107212047613968) (lf 110512261111941) (lf 110512261111941)) (node (lf 11068532857727317475340) (lf 9298167906335885885470) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 942163) (lf 140747420860436) (lf 942163) (lf 942163)) (lf 16443662515)) (node (node (lf 10671480967) (lf 918841539252813888) (lf 10671480967) (lf 10671480967)) (node (lf 828761849185206420) (lf 76971384635404) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 1810643) (lf 6789167521225479897124) (lf 1810643) (lf 1810643)) (lf 141304224653533)) (node (node (lf 1269899) (lf 105563719991326) (lf 1269899) (lf 1269899)) (node (lf 141300197744825) (lf 1728592) (lf 141300197744825) (lf 141300197744825)) (node (lf 1925351) (lf 15972810800) (lf 1925351) (lf 1925351)) (lf 3359007))) (node (node (node (lf 4630585349) (lf 3490145) (lf 4630585349) (lf 4630585349)) (node (lf 26940786647049) (lf 954857684640038940) (lf 26940786647049) (lf 26940786647049)) (node (lf 59928820162629) (lf 97865930522636) (lf 59928820162629) (lf 59928820162629)) (lf 139104127639757)) (node (node (lf 10403045515) (lf 12080021539) (lf 10403045515) (lf 10403045515)) (node (lf 12819161231) (lf 9371846801737359360040) (lf 12819161231) (lf 12819161231)) (node (lf 134705007206597) (lf 1044925284241702948) (lf 134705007206597) (lf 134705007206597)) (lf 68727329169461)) (node (node (lf 10035389090457605750796) (lf 86871082516496) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 466997) (lf 122606687879206) (lf 466997) (lf 466997)) (node (lf 6510321741) (lf 127554355527716) (lf 6510321741) (lf 6510321741)) (lf 9445881521099733975230)) (node (node (lf 88521357582479) (lf 98967589650476) (lf 88521357582479) (lf 88521357582479)) (node (lf 97926681115941660810297348) (lf 81372987424776) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7315693637) (lf 104465953177656) (lf 7315693637) (lf 7315693637)) (lf 3162411))) (node (node (node (lf 13221798021) (lf 3342701) (lf 13221798021) (lf 13221798021)) (node (lf 128105521160357) (lf 1135017065582231580) (lf 128105521160357) (lf 128105521160357)) (node (lf 1062970472097464516) (lf 1098955282677628940) (lf 1062970472097464516) (lf 1062970472097464516)) (lf 69826438291535)) (node (node (lf 81000834017453136398098436) (lf 16912449603) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 1369129474381414416) (lf 9298059838636526469184) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 1728711) (lf 17181179952) (lf 1728711) (lf 1728711)) (lf 139654554599654)) (node (node (lf 12013756563) (lf 918813493921284112) (lf 12013756563) (lf 12013756563)) (node (lf 12819194011) (lf 14161313828) (lf 12819194011) (lf 12819194011)) (node (lf 794719) (lf 8560118003799113007142) (lf 794719) (lf 794719)) (lf 3187075)) (node (node (lf 1008911880453079184) (lf 139650057355316) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 5302198343) (lf 91268592222216) (lf 5302198343) (lf 5302198343)) (node (lf 7449944167) (lf 129755123646526) (lf 7449944167) (lf 7449944167)) (lf 3359031))) (node (node (node (lf 7305658333200028598407) (lf 3375485) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 11611234443) (lf 1144052852273938460) (lf 11611234443) (lf 11611234443)) (node (lf 1071978770998018190) (lf 97866064740366) (lf 1071978770998018190) (lf 1071978770998018190)) (lf 17114718415)) (node (node (lf 43432789811215) (lf 139648916504604) (lf 43432789811215) (lf 43432789811215)) (node (lf 64324987412501) (lf 116009215262728) (lf 64324987412501) (lf 64324987412501)) (node (lf 729161) (lf 107762877595716) (lf 729161) (lf 729161)) (lf 17114816747)) (node (node (lf 116560313360516) (lf 7527136352371890192400) (lf 116560313360516) (lf 116560313360516)) (node (lf 12953575583) (lf 122607894986800) (lf 12953575583) (lf 12953575583)) (node (lf 1013431976714764448) (lf 11409162282) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3326221)) (node (node (lf 88255274414894044026257412) (lf 116562057658446) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 48933166948361) (lf 129751499767816) (lf 48933166948361) (lf 48933166948361)) (node (lf 13282128667113555558440) (lf 130857722298476) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3375433)))) (node (node (node (node (lf 1204359) (lf 3490133) (lf 1204359) (lf 1204359)) (node (lf 1384489) (lf 810740295393411100) (lf 1384489) (lf 1384489)) (node (lf 5302231115) (lf 87970326118412) (lf 5302231115) (lf 5302231115)) (lf 16040943819)) (node (node (lf 7379454313395251101828) (lf 918841536031588368) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 130303739076749) (lf 7379562412976084877352) (lf 130303739076749) (lf 130303739076749)) (node (lf 1990867) (lf 1153022669609173012) (lf 1990867) (lf 1990867)) (lf 9224480056519836713138)) (node (node (lf 1187857) (lf 1135012670153392192) (lf 1187857) (lf 1187857)) (node (lf 1098979476296204436) (lf 950349690858405902) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 1827019) (lf 1044925280483147812) (lf 1827019) (lf 1827019)) (lf 1153060609606975708)) (node (node (lf 1279072873654468620) (lf 116558836432926) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 140750441922744) (lf 15839420524) (lf 140750441922744) (lf 140750441922744)) (node (lf 1990891) (lf 140750642249776) (lf 1990891) (lf 1990891)) (lf 3490079))) (node (node (node (lf 2483200005) (lf 3228003) (lf 2483200005) (lf 2483200005)) (node (lf 57727112224777) (lf 1008905279020367900) (lf 57727112224777) (lf 57727112224777)) (node (lf 100344827939109294114947140) (lf 1153022669072302092) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 15906676941)) (node (node (lf 13624500363) (lf 12885426211) (lf 13624500363) (lf 13624500363)) (node (lf 104465014505614) (lf 9372080988917983051816) (lf 104465014505614) (lf 104465014505614)) (node (lf 8117540287063797563540) (lf 91270203179046) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 139104664461525)) (node (node (lf 88520417992841) (lf 105562780467216) (lf 88520417992841) (lf 88520417992841)) (node (lf 4362543157) (lf 1728672) (lf 4362543157) (lf 4362543157)) (node (lf 8389369941) (lf 1153025969217847332) (lf 8389369941) (lf 8389369941)) (lf 17249067261)) (node (node (lf 8191075032088930599054) (lf 113261241024556) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 112713432342661) (lf 10738532360) (lf 112713432342661) (lf 112713432342661)) (node (lf 6778560549) (lf 129754720993336) (lf 6778560549) (lf 6778560549)) (lf 3309867))) (node (node (node (lf 2617319431) (lf 3482023) (lf 2617319431) (lf 2617319431)) (node (lf 1044936279962468516) (lf 1008918473160097820) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 8707854107422429315212) (lf 81373390077966) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 1648386740300070990)) (node (node (lf 95117487743109) (lf 89620801110044) (lf 95117487743109) (lf 95117487743109)) (node (lf 11289920812058490978322) (lf 9298077853035035983936) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 2023647) (lf 1044936279357980728) (lf 2023647) (lf 2023647)) (lf 206715971502136)) (node (node (lf 29139004465157) (lf 1143993478645252112) (lf 29139004465157) (lf 29139004465157)) (node (lf 104465551409306) (lf 1044957720103157796) (lf 104465551409306) (lf 104465551409306)) (node (lf 1843423) (lf 127554489745446) (lf 1843423) (lf 1843423)) (lf 3285391)) (node (node (lf 352291) (lf 116561118134336) (lf 352291) (lf 352291)) (node (lf 13893181639) (lf 828737101985349640) (lf 13893181639) (lf 13893181639)) (node (lf 16577798375) (lf 13153992772) (lf 16577798375) (lf 16577798375)) (lf 3375425))) (node (node (node (lf 40134926016521) (lf 3506557) (lf 40134926016521) (lf 40134926016521)) (node (lf 15771984011) (lf 8264898036627138740254) (lf 15771984011) (lf 15771984011)) (node (lf 44535523155985) (lf 107761669537806) (lf 44535523155985) (lf 44535523155985)) (lf 17248919785)) (node (node (lf 9961593097067841052678) (lf 1008898686447255592) (lf 9961593097067841052678) (lf 9961593097067841052678)) (node (lf 64324987297813) (lf 1004393985495842824) (lf 64324987297813) (lf 64324987297813)) (node (lf 123159866671304) (lf 130852622024784) (lf 123159866671304) (lf 123159866671304)) (lf 2072701)) (node (node (lf 188423) (lf 12080021532) (lf 188423) (lf 188423)) (node (lf 140200686117023) (lf 127558314950704) (lf 140200686117023) (lf 140200686117023)) (node (lf 843877) (lf 134151828045866) (lf 843877) (lf 843877)) (lf 3326223)) (node (node (lf 99517145063557) (lf 123159530176596) (lf 99517145063557) (lf 99517145063557)) (node (lf 99135754527527676485877768) (lf 1153025967338799112) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 15638241481) (lf 17181868148) (lf 15638241481) (lf 15638241481)) (lf 3375437)))) (node (node (node (node (lf 1597579) (lf 3424599) (lf 1597579) (lf 1597579)) (node (lf 57727112241189) (lf 927833887449874460) (lf 57727112241189) (lf 57727112241189)) (node (lf 13893214411) (lf 90169349013516) (lf 13893214411) (lf 13893214411)) (lf 1941613)) (node (node (lf 1138699) (lf 10603487262) (lf 1138699) (lf 1138699)) (node (lf 1062944631225090188) (lf 8265006128515753967656) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 64327135043605) (lf 17181081620) (lf 64327135043605) (lf 64327135043605)) (lf 7852679221)) (node (node (lf 26939175854089) (lf 927851487487967304) (lf 26939175854089) (lf 26939175854089)) (node (lf 4228325399) (lf 116009215361044) (lf 4228325399) (lf 4228325399)) (node (lf 2056403) (lf 101166076067876) (lf 2056403) (lf 2056403)) (lf 2089087)) (node (node (lf 34636696870935) (lf 94569274638376) (lf 34636696870935) (lf 34636696870935)) (node (lf 565315) (lf 2097363) (lf 565315) (lf 565315)) (node (lf 1990819) (lf 140753326932016) (lf 1990819) (lf 1990819)) (lf 3227941))) (node (node (node (lf 10000343173) (lf 3211625) (lf 10000343173) (lf 10000343173)) (node (lf 57728185999369) (lf 954868679756480540) (lf 57728185999369) (lf 57728185999369)) (node (lf 100344827939109294114897932) (lf 127552744914956) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 15906480301)) (node (node (lf 42333143965709) (lf 13423370312) (lf 42333143965709) (lf 42333143965709)) (node (lf 130854635749518) (lf 9371954890327439704108) (lf 130854635749518) (lf 130854635749518)) (node (lf 729111) (lf 11409817642) (lf 729111) (lf 729111)) (lf 1135041812513980628)) (node (node (lf 87970662170764) (lf 116557896908816) (lf 87970662170764) (lf 87970662170764)) (node (lf 105565532881064) (lf 14966587472) (lf 105565532881064) (lf 105565532881064)) (node (lf 8389369885) (lf 1153051257985663012) (lf 8389369885) (lf 8389369885)) (lf 17249067201)) (node (node (lf 8191210140077751713934) (lf 139649520484396) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 117111747289221) (lf 738665108900970504) (lf 117111747289221) (lf 117111747289221)) (node (lf 15638241445) (lf 1153025970560024632) (lf 15638241445) (lf 15638241445)) (lf 3211569))) (node (node (node (lf 10134560903) (lf 3375481) (lf 10134560903) (lf 10134560903)) (node (lf 1400875) (lf 1008919572671741980) (lf 1400875) (lf 1400875)) (node (lf 100948774286038799349235726) (lf 90169483231246) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 17114718439)) (node (node (lf 774698310208405636) (lf 107215269134364) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 16308920467) (lf 8265096213702441074752) (lf 16308920467) (lf 16308920467)) (node (lf 2023575) (lf 13154648132) (lf 2023575) (lf 2023575)) (lf 2056315)) (node (node (lf 10182981059645083369476) (lf 7600815242275805528080) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 137450900242586) (lf 950360687585460262) (lf 137450900242586) (lf 137450900242586)) (node (lf 1843297) (lf 1153049059096592422) (lf 1843297) (lf 1843297)) (lf 3211529)) (node (node (lf 1400995) (lf 116561655005256) (lf 1400995) (lf 1400995)) (node (lf 13893165191) (lf 101164197019656) (lf 13893165191) (lf 13893165191)) (node (lf 16040911047) (lf 17181474884) (lf 16040911047) (lf 16040911047)) (lf 3522881))) (node (node (node (lf 9740205152082650513412) (lf 3408255) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 59926672416811) (lf 9371756724247253647390) (lf 59926672416811) (lf 59926672416811)) (node (lf 53331750395977) (lf 17181032462) (lf 53331750395977) (lf 53331750395977)) (lf 17181819112)) (node (node (lf 87420906365063) (lf 1008913530458210348) (lf 87420906365063) (lf 87420906365063)) (node (lf 134702591025331) (lf 14161084424) (lf 134702591025331) (lf 134702591025331)) (node (lf 680011) (lf 140753058922600) (lf 680011) (lf 680011)) (lf 1711436586065690716)) (node (node (lf 1269787) (lf 13825064988) (lf 1269787) (lf 1269787)) (node (lf 17114325151) (lf 116010825416760) (lf 17114325151) (lf 17114325151)) (node (lf 942187) (lf 101160438923312) (lf 942187) (lf 942187)) (lf 3227925)) (node (node (lf 6641602578041397330052) (lf 139653010145376) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 128106595147913) (lf 1153055654153191432) (lf 128106595147913) (lf 128106595147913)) (node (lf 1049465172316979368) (lf 1153055657777070142) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3539277))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3244369) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1368103) (lf 900806791724777500) (lf 1368103) (lf 1368103)) (node (lf 1044953874296258756) (lf 1152999579327774732) (lf 1044953874296258756) (lf 1044953874296258756)) (lf 7449960523)) (node (node (lf 110512261111943) (lf 9663963152) (lf 110512261111943) (lf 110512261111943)) (node (lf 59926672416805) (lf 8265006123018195828766) (lf 59926672416805) (lf 59926672416805)) (node (lf 12396644407632502259728) (lf 90169885884436) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 13651140117478999998514)) (node (node (lf 13892722831) (lf 1135014320561684532) (lf 13892722831) (lf 13892722831)) (node (lf 134702591025317) (lf 14966423564) (lf 134702591025317) (lf 134702591025317)) (node (lf 1007643) (lf 8560036937906308562980) (lf 1007643) (lf 1007643)) (lf 139105067245805)) (node (node (lf 10671579275) (lf 92369580261406) (lf 10671579275) (lf 10671579275)) (node (lf 1441187619047669808) (lf 14161526846) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1990885) (lf 655408) (lf 1990885) (lf 1990885)) (lf 3473693))) (node (node (node (lf 872488965) (lf 3408225) (lf 872488965) (lf 872488965)) (node (lf 57728185999399) (lf 900814488306286620) (lf 57728185999399) (lf 57728185999399)) (node (lf 8634004080183119200394) (lf 828739301008605196) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 16980484331)) (node (node (lf 10403029131) (lf 11544059948) (lf 10403029131) (lf 10403029131)) (node (lf 12819193999) (lf 7822320299542938452008) (lf 12819193999) (lf 12819193999)) (node (lf 134704738771141) (lf 11007164452) (lf 134704738771141) (lf 134704738771141)) (lf 7852564565)) (node (node (lf 44533509398541) (lf 1135023667417153620) (lf 44533509398541) (lf 44533509398541)) (node (lf 1396149973103722518) (lf 950363984912433172) (lf 1396149973103722518) (lf 1396149973103722518)) (node (lf 9224371956932425629850) (lf 104464611000356) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 140204578824383)) (node (node (lf 88521357615255) (lf 123156577386536) (lf 88521357615255) (lf 88521357615255)) (node (lf 1613893) (lf 1152998479547695112) (lf 1613893) (lf 1613893)) (node (lf 7047258181) (lf 129754318340146) (lf 7047258181) (lf 7047258181)) (lf 3227943))) (node (node (node (lf 13221601413) (lf 3195245) (lf 13221601413) (lf 13221601413)) (node (lf 128105521160359) (lf 927851479636181020) (lf 128105521160359) (lf 128105521160359)) (node (lf 121509793800333) (lf 1153025967607234572) (lf 121509793800333) (lf 121509793800333)) (lf 9298226494919463764140)) (node (node (lf 81000834017446539126980612) (lf 15033983072) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11215908654132547092496) (lf 7600959383852160712768) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 1777863) (lf 127554087092272) (lf 1777863) (lf 1777863)) (lf 1135041811574325428)) (node (node (lf 10403094675) (lf 774698303697944592) (lf 10403094675) (lf 10403094675)) (node (lf 12819259563) (lf 1004393987374891044) (lf 12819259563) (lf 12819259563)) (node (lf 16980353237) (lf 140748628820006) (lf 16980353237) (lf 16980353237)) (lf 17248821441)) (node (node (lf 105563922088080) (lf 116560312827956) (lf 105563922088080) (lf 105563922088080)) (node (lf 8412670170696942895236) (lf 1153011673687425032) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16443547813) (lf 1153049060304551992) (lf 16443547813) (lf 16443547813)) (lf 3227955))) (node (node (node (lf 13355835527) (lf 3539321) (lf 13355835527) (lf 13355835527)) (node (lf 1417387) (lf 1144030862041055260) (lf 1417387) (lf 1417387)) (node (lf 1071978770998051014) (lf 9529851918) (lf 1071978770998051014) (lf 1071978770998051014)) (lf 1958095)) (node (node (lf 918828891648401540) (lf 123156241842204) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 64325255864371) (lf 8265096221399022469198) (lf 64325255864371) (lf 64325255864371)) (node (lf 729173) (lf 16375873652) (lf 729173) (lf 729173)) (lf 16980599019)) (node (node (lf 116558232961156) (lf 9371720687753653223440) (lf 116558232961156) (lf 116558232961156)) (node (lf 69823350956063) (lf 14161362986) (lf 69823350956063) (lf 69823350956063)) (node (lf 141302345474209) (lf 101166478721066) (lf 141302345474209) (lf 141302345474209)) (lf 3195149)) (node (node (lf 88255274414894044227608610) (lf 123158993305676) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 57729796874311) (lf 107761266884616) (lf 57729796874311) (lf 57729796874311)) (node (lf 1908841) (lf 2097232) (lf 1908841) (lf 1908841)) (lf 3260741)))) (node (node (node (node (lf 1335429) (lf 3391829) (lf 1335429) (lf 1335429)) (node (lf 127004935774343) (lf 1008893184392282140) (lf 127004935774343) (lf 127004935774343)) (node (lf 1044953874296258696) (lf 765699906978791436) (lf 1044953874296258696) (lf 1044953874296258696)) (lf 15906726091)) (node (node (lf 110512261177481) (lf 756694357259911184) (lf 110512261177481) (lf 110512261177481)) (node (lf 95119232770189) (lf 9371954882630858309662) (lf 95119232770189) (lf 95119232770189)) (node (lf 679955) (lf 97866467393556) (lf 679955) (lf 679955)) (lf 16846348531)) (node (node (lf 13892706439) (lf 954870336271843392) (lf 13892706439) (lf 13892706439)) (node (lf 1098979476296319140) (lf 1044957718492545036) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 1810635) (lf 93469494558756) (lf 1810635) (lf 1810635)) (lf 139104664527069)) (node (node (lf 1279038238836817932) (lf 109961766567966) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 141300197744801) (lf 1826896) (lf 141300197744801) (lf 141300197744801)) (node (lf 1990887) (lf 16375513136) (lf 1990887) (lf 1990887)) (lf 3408159))) (node (node (node (lf 1409392645) (lf 3514795) (lf 1409392645) (lf 1409392645)) (node (lf 57727649128485) (lf 1008900880973791260) (lf 57727649128485) (lf 57727649128485)) (node (lf 44535388872717) (lf 101164465455116) (lf 44535388872717) (lf 44535388872717)) (lf 139104127639725)) (node (node (lf 11476787339) (lf 12080930868) (lf 11476787339) (lf 11476787339)) (node (lf 16040583335) (lf 8265060171711282511912) (lf 16040583335) (lf 16040583335)) (node (lf 134705007206549) (lf 1098968479770247204) (lf 134705007206549) (lf 134705007206549)) (lf 139104664576213)) (node (node (lf 10035389090457605734408) (lf 92368640737296) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 4362543145) (lf 14161281072) (lf 4362543145) (lf 4362543145)) (node (lf 8389402717) (lf 129753378816036) (lf 8389402717) (lf 8389402717)) (lf 9445881521099197104318)) (node (node (lf 105014166282391) (lf 105564659515436) (lf 105014166282391) (lf 105014166282391)) (node (lf 97926681115943859833552900) (lf 1153002877594271752) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7315693605) (lf 107764488110136) (lf 7315693605) (lf 7315693605)) (lf 3195179))) (node (node (node (lf 7231862348606289805445) (lf 3162479) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 128104447385737) (lf 1144024264971190300) (lf 128104447385737) (lf 128104447385737)) (node (lf 990904631520952460) (lf 140746884251660) (lf 990904631520952460) (lf 990904631520952460)) (lf 1648386740300103782)) (node (node (lf 95117487743115) (lf 16913031292) (lf 95117487743115) (lf 95117487743115)) (node (lf 1369129474381381648) (lf 9371846814931498893376) (lf 1369129474381381648) (lf 1369129474381381648)) (node (lf 2023635) (lf 11946688562) (lf 2023635) (lf 2023635)) (lf 7852597305)) (node (node (lf 7748434236364146507923) (lf 927820693310242832) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16845889707) (lf 14966620196) (lf 16845889707) (lf 16845889707)) (node (lf 778319) (lf 1153022670817132582) (lf 778319) (lf 778319)) (lf 3227907)) (node (node (lf 123158188531856) (lf 109964048269376) (lf 123158188531856) (lf 123158188531856)) (node (lf 6912811079) (lf 8560036922513145774088) (lf 6912811079) (lf 6912811079)) (node (lf 7047274535) (lf 130854635290686) (lf 7047274535) (lf 7047274535)) (lf 3424567))) (node (node (node (lf 1122313) (lf 3391869) (lf 1122313) (lf 1122313)) (node (lf 15772000427) (lf 6641584558137745408030) (lf 15772000427) (lf 15772000427)) (node (lf 8781650092016033906830) (lf 101164599672846) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 16040960233)) (node (node (lf 9961376916589078724614) (lf 139651063988252) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 31339638464533) (lf 122606285029384) (lf 31339638464533) (lf 31339638464533)) (node (lf 15101272277) (lf 1098986071956291652) (lf 15101272277) (lf 15101272277)) (lf 2089211)) (node (node (lf 1237015) (lf 10603446300) (lf 1237015) (lf 1237015)) (node (lf 17114341567) (lf 679984) (lf 17114341567) (lf 17114341567)) (node (lf 9445746397716005191840) (lf 127554758180906) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 3162383)) (node (node (lf 99517413531813) (lf 123159127523406) (lf 99517413531813) (lf 99517413531813)) (node (lf 57729259970569) (lf 130851011411976) (lf 57729259970569) (lf 57729259970569)) (node (lf 15638257865) (lf 134156257230956) (lf 15638257865) (lf 15638257865)) (lf 3408201)))) (node (node (node (node (lf 1597575) (lf 3539285) (lf 1597575) (lf 1597575)) (node (lf 26940786663461) (lf 864783491727163420) (lf 26940786663461) (lf 26940786663461)) (node (lf 7181279307) (lf 1098966279404814348) (lf 7181279307) (lf 7181279307)) (lf 16040943787)) (node (node (lf 900812293645844612) (lf 1008913528579162128) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 95119165653132) (lf 7527136365566029725736) (lf 95119165653132) (lf 95119165653132)) (node (lf 1728659) (lf 9932767252) (lf 1728659) (lf 1728659)) (lf 2007157)) (node (node (lf 9346855575561) (lf 1144019869408149568) (lf 9346855575561) (lf 9346855575561)) (node (lf 4228325427) (lf 950360685974847502) (lf 4228325427) (lf 4228325427)) (node (lf 2056415) (lf 1062939679261065252) (lf 2056415) (lf 2056415)) (lf 1153060609606910172)) (node (node (lf 10478164980977407000588) (lf 123155906297886) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 140750441922720) (lf 15839518828) (lf 140750441922720) (lf 140750441922720)) (node (lf 1925315) (lf 134148203872304) (lf 1925315) (lf 1925315)) (lf 3522847))) (node (node (node (lf 4630683653) (lf 3309923) (lf 4630683653) (lf 4630683653)) (node (lf 31339370061833) (lf 1135006070465789980) (lf 31339370061833) (lf 31339370061833)) (node (lf 100344237589254090412032012) (lf 104463000387596) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 15906676909)) (node (node (lf 7453250302387237781643) (lf 12886237248) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 130854635782310) (lf 8264952087519248678956) (lf 130854635782310) (lf 130854635782310)) (node (lf 9003002018649834406036) (lf 1071947981517602854) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 139104664461493)) (node (node (lf 88520417976457) (lf 109960827043856) (lf 88520417976457) (lf 88520417976457)) (node (lf 3825639465) (lf 1826976) (lf 3825639465) (lf 3825639465)) (node (lf 6241820701) (lf 8707745998485074772004) (lf 6241820701) (lf 6241820701)) (lf 141304359002337)) (node (node (lf 8191210140627843104918) (lf 116559775957036) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 125908377215173) (lf 1044923083607834632) (lf 125908377215173) (lf 125908377215173)) (node (lf 15906709733) (lf 130854232637496) (lf 15906709733) (lf 15906709733)) (lf 3326251))) (node (node (node (lf 2617368583) (lf 3359091) (lf 2617368583) (lf 2617368583)) (node (lf 1044928033423917192) (lf 1135019264605519900) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 1062970472097415308) (lf 87970460073998) (lf 1062970472097415308) (lf 1062970472097415308)) (lf 17114718443)) (node (node (lf 112709673787525) (lf 92369915805724) (lf 112709673787525) (lf 112709673787525)) (node (lf 12148170899) (lf 7822347334334842257472) (lf 12148170899) (lf 12148170899)) (node (lf 1826967) (lf 1062950677867495480) (lf 1826967) (lf 1826967)) (lf 206715971371064)) (node (node (lf 46731190509573) (lf 6346391609265000529936) (lf 46731190509573) (lf 46731190509573)) (node (lf 137451705614506) (lf 140751649669156) (lf 137451705614506) (lf 137451705614506)) (node (lf 1827023) (lf 129753513033766) (lf 1827023) (lf 1827023)) (lf 3293443)) (node (node (lf 417827) (lf 123158187999296) (lf 417827) (lf 417827)) (node (lf 15503794375) (lf 9127198728) (lf 15503794375) (lf 15503794375)) (node (lf 15638257863) (lf 127556503011396) (lf 15638257863) (lf 15638257863)) (lf 3408193))) (node (node (node (lf 9740061023700435124228) (lf 3539325) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 1417261) (lf 9297915704756752678942) (lf 1417261) (lf 1417261)) (node (lf 53331750412361) (lf 9530114062) (lf 53331750412361) (lf 53331750412361)) (lf 140753462198504)) (node (node (lf 87420906365067) (lf 810742501865848876) (lf 87420906365067) (lf 87420906365067)) (node (lf 11363716797751741415444) (lf 122604673695752) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 761931) (lf 134151156957264) (lf 761931) (lf 761931)) (lf 14020088513050675347548)) (node (node (lf 10671546515) (lf 12885426204) (lf 10671546515) (lf 10671546515)) (node (lf 1564831) (lf 17181696048) (lf 1564831) (lf 1564831)) (node (lf 876645) (lf 17181261866) (lf 876645) (lf 876645)) (lf 3522833)) (node (node (lf 125906229469349) (lf 138552693194836) (lf 125906229469349) (lf 125906229469349)) (node (lf 99135754527527676485861384) (lf 1153029265873731592) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 15638241449) (lf 1153029269497610302) (lf 15638241449) (lf 15638241449)) (lf 3391821)))) (node (node (node (node (lf 1335443) (lf 3359067) (lf 1335443) (lf 1335443)) (node (lf 31339370061863) (lf 954855485616750620) (lf 31339370061863) (lf 31339370061863)) (node (lf 15772262603) (lf 1153011673955860492) (lf 15772262603) (lf 15772262603)) (lf 68726792233005)) (node (node (lf 1006739467) (lf 10603749406) (lf 1006739467) (lf 1006739467)) (node (lf 129753983254668) (lf 9298023796645367906344) (lf 129753983254668) (lf 129753983254668)) (node (lf 102762974726248130400632900) (lf 1153055654958497812) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 68727329415253)) (node (node (lf 44531361898505) (lf 1008916280780783688) (lf 44531361898505) (lf 44531361898505)) (node (lf 4228276263) (lf 950349691261059092) (lf 4228276263) (lf 4228276263)) (node (lf 1728667) (lf 828752496758816804) (lf 1728667) (lf 1728667)) (lf 1720444884832075870)) (node (node (lf 10551960965571011592206) (lf 98967321215016) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 581699) (lf 2097375) (lf 581699) (lf 581699)) (node (lf 1597603) (lf 140753863868464) (lf 1597603) (lf 1597603)) (lf 3309861))) (node (node (node (lf 11074084997) (lf 3228009) (lf 11074084997) (lf 11074084997)) (node (lf 101716168335525) (lf 1008911876090232860) (lf 101716168335525) (lf 101716168335525)) (node (lf 130305886871749) (lf 129751768203276) (lf 130305886871749) (lf 130305886871749)) (lf 139104127590605)) (node (node (lf 42334217707533) (lf 13691805772) (lf 42334217707533) (lf 42334217707533)) (node (lf 35737416605737) (lf 7822284277342989189172) (lf 35737416605737) (lf 35737416605737)) (node (lf 581655) (lf 101165807632432) (lf 581655) (lf 581655)) (lf 1135041812513980596)) (node (node (lf 87970662170760) (lf 123154966773776) (lf 87970662170760) (lf 87970662170760)) (node (lf 12886417588) (lf 127558315409512) (lf 12886417588) (lf 12886417588)) (node (lf 15101305045) (lf 93469628776486) (lf 15101305045) (lf 15101305045)) (lf 141304358772929)) (node (node (lf 106113677910161) (lf 105565196386356) (lf 106113677910161) (lf 106113677910161)) (node (lf 125907840311429) (lf 6789140484234552836104) (lf 125907840311429) (lf 125907840311429)) (node (lf 16443613413) (lf 1153029269094957112) (lf 16443613413) (lf 16443613413)) (lf 3244337))) (node (node (node (lf 11208302727) (lf 3408249) (lf 11208302727) (lf 11208302727)) (node (lf 1342096881098178570) (lf 1135020364117164060) (lf 1342096881098178570) (lf 1342096881098178570)) (node (lf 100949364644900102929465358) (lf 8707601871202370748430) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 16040911055)) (node (node (lf 918813498284261508) (lf 109964249595932) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 1089970077883973778) (lf 9298113881832055013440) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 9076798002143725928598) (lf 1310800) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 8523849851)) (node (node (lf 83418980840616371454885892) (lf 8264898028930557345808) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 1126004372394033306) (lf 1004403883113906214) (lf 1126004372394033306) (lf 1126004372394033306)) (node (lf 12986944728738600517712) (lf 1153051258119880742) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3227913)) (node (node (lf 1466531) (lf 123158724870216) (lf 1466531) (lf 1466531)) (node (lf 15503777927) (lf 8560117987306438590472) (lf 15503777927) (lf 15503777927)) (node (lf 16040911015) (lf 15570108496) (lf 16040911015) (lf 16040911015)) (lf 3547567))) (node (node (node (lf 9740205152083120300038) (lf 3441023) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 24741897609229) (lf 7379562407478526738462) (lf 24741897609229) (lf 24741897609229)) (node (lf 44535388905489) (lf 1153025967741452302) (lf 44535388905489) (lf 44535388905489)) (lf 17181802728)) (node (node (lf 9731956871) (lf 1144021519279570988) (lf 9731956871) (lf 9731956871)) (node (lf 99517816152213) (lf 1062965519663857672) (lf 99517816152213) (lf 99517816152213)) (node (lf 1007699) (lf 1099008062188847212) (lf 1007699) (lf 1007699)) (lf 14020088513050675347548)) (node (node (lf 2080612379) (lf 14227767324) (lf 2080612379) (lf 2080612379)) (node (lf 1581121) (lf 1044951124375568440) (lf 1581121) (lf 1581121)) (node (lf 942147) (lf 1044936275599491120) (lf 942147) (lf 942147)) (lf 3277077)) (node (node (lf 8412526040113757855906) (lf 139654889193596) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 128107668906181) (lf 720654015100207116) (lf 128107668906181) (lf 128107668906181)) (node (lf 1925227) (lf 140750642348100) (lf 1925227) (lf 1925227)) (lf 3359055))))))
set_option maxRecDepth 524288 in
private def p34334 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3e2e0ac85370d563bca7c4c87110bd3e1e3c4882f10e93e1635286fa9c2f385c0d04f658ab21ce47b24f838a22144c1ac4f8189161a8c2514f7f81fe04fa771cee307093df608c83849ef715543a385709ef338e442f4ef18a9a13ac2978ef08f9b21ec3e646698cd23dca7bbcf1110b93dd61e6881990f620642604f738d921b2c2d04f718a0e3c1a7b7c6970dad3db62aa84f30ad51f763ef87dc900721544014f6b8c72114a7b4c6971e7d3d9e28281949ecb1b8c3964f638d72151c38a4f219e4206f27b0c6650e5d3d162a983691e893d7e35286d69ebb0cc47734f5b89d614c42b045738aaa15ca7accf5509ba19947984f1586620d942a884eb0a623c527abc55b03120db408181b89ea71d147a94f558ab60dec7074f538a8615ba7a8c4950a4d3d3e36f8f069e3316f40ff4edf83263b7c78c4f4d8ab63d327a2c6df1e8a382226ac4d509ba3d361b68e0e90f321ec43c8f089e43040c0e7478d8faa1f6c43d882f0f1a20b479081a09d93124476447978fbe1e5a7a5c5410ad93d2619187cf90c61f3a7a3c87b1e313d1670a8f069e871b7c79c4f418a863cfe37487149e7b0b4c1ac4f3b8faa1f6c43d882f0f1a20b40d084fb0ac13b9677281a09e730d94781cf031e113b8e77188789e3b156c1bb8e0e8ddb3c743c646eb8dda1bac2d04f378086059479ac01901c93cce43d878d0c813cc62ac86ef06f61cca25bc4910a8a12da797c491096d12ce1d884b29e5b02e40ca4f2b832a02e409c4f29892212ca793c82f10593c5678a85609e4b15641be86650e61026e1ec84de81330264004809a9e471e3443d87d507093c8625e85609de7122c7794f1f8cae19742d04f1d90f6209278cc5511e313c6e2b0882510f63c6643c87209e2f14f47824f15870620b441787da9e272094788c87b10f13c3e3748f0d8a9218e438b4f0b8dbe3c262a883650e413c1e2a883690e413c161b38ef89e0721e443d87d507053c061b3852f1df13bfe1b28ef89dfb0f542074efb90e221ba407c8731022128a3f7c80f10e21fba408c86310213be62a886df1dc221bc438887d0e413bde1bc872c9deb1e3443d88250ac13bce251881110c61e140c94ef18df61584718ce3110dd3bbe34b86fa8f2b20bc3ca4eed90e21e0a775c6d71dd320b441788649dcf0d8c3208ee587061e34771c87b0fa9334e1b1833119a53b8636f86fa9dbf21ec3c04e658aaa39920f4c03903d13b762a283b109693b6e03d87a38f4621a43ad4ed98bc6178426f4ea983b6178c7544ed78086039276ac26b0b413b4e05480dc8f5f1ebc43587bd059939162dd8e450bf93b463cd886b1d9f1ef4165484d858e039e426879a81c7038c00580e68e4b175434887250d993b362e286be9d9718241304e4f898e1324727426181460982764c53f096d3b1e1ce8433075d3b162938e0708820392761c4570f313b060ef82fd0d1a0b7a3f4c8230fd13afe0728ebd8886112c2934ebb87ae103a75cc1491d6f010c0b24eb587b2008a759c39d093a0eb2758c79b109a0b22702c1df1c09188e30086229d5f027c08c80c29d5b13c426f4eab8c561682754c06b042538f60258e3c9d4f1efc41fc85b107d3a960c6818b00453a8e1b583548ecf21ac3b34ea18f621d44731474b8e96001a74fc119058d3a760c583589d371e8c43487bb058d3a66022844901c93a5e42d88489d2b39ec16743c9874211241e44e93873a16c424e83ae8efb1df442d87689d2313c425b4e8f888a10fc29347c590d21f12746c52108a53a2e30085cd0c461604422886910651c4e38985110e353a261d083c89d0f01ac26f4e85909a211a741c767109b21ac3de47598eb22132740c8690f4520e60ec804d0b92080a3d3c8450c491d463a887a68f5b16043ac88388e9b1eb43a687bb059139fe306860f0a4d39f61648e7b8f4621a43dd4e798d1a1afa73bc1d90d1a171c102800d05bd39d63d287c990d61eba3aac7550f9139ce22b87649ce30e8402685c9078939be1d0804d0b920f1a22bc8690f59114622b850f08a11dae411876a9cdb1da4735c85b0fc939a60ec804d0b9208023cec85b0f3920d63a888350b01399e31287ad10d22112732c53f09de15b2731c1d500ae0822730c87b0f19397e2e087109cbb13043c888631039396e34683010d85396617e833e9caf01542e782089cab1a342dc86bc9ca7197c2d04e51870e218443187d89c9f15542b4872b0a42119a3f9c8550fe539362aa84f30ad9392e2aa849109de137a724c223042e2f0a716c5551c59391e2ab8e249c8b0ffc1fc84de8d1f137c293868f0b421bb43664e4386ba390637986f10b4138fe70981bd0823061c011440b8822131c2054e3d874212c42e283c88c2b185430985269c77209c71cc871101d38de40888630f0938d629881910abe38ce3c18e3190e2209a717c415086d38b620e84689c57099c15d4e298dd2389e133835a9c4b0f542364e2387aa15542344e218dde1cba70fc5550a8215aa70ec6e90e31386e20e844c9c332f245ea822717b1385e3908e158f2a20bc44143578fc621ac402435586ae14941aa4e1382ee06140de4e11866a0e0a316c62d0c7e1682320c55302fe3832317c62f0c821682707c189036d38361b18e089c171534271852b0ac138260b981a09c0f029c05585269c0b052416f4e0383a207a2700c04301bd) (ReplayFast.packedGroup 6 0x21ae277886aa09f108c32c8466a09b1894825c8371079412636f871ea08f0d4c2935045831206f2821c03d0125410600c81649e0f00ec22747ef8b1e1af21fbc3f70fde127a400c791100221820d2c369034a3c1a81fc0130125119630a8465084d40f61bb81bca0770ac412a50398842113a81bc3cd08b940d602083c2a067132c0de5031883e149a817c08f0bf6050409f840b008e40b605280e4834b220c3ca81a4a057041c23550298cce11aa813c6df0ded409629586a31c16408e71d849ea04314c42b0817f104a39840cf501f8ff2204a80ec4a11c72209c2af501b82ee008a80cc6df0e41405e7d486faa02b17141e250138a861d047da46c7883a119a360c6c70b0e1b02808c6a30a6a403e7bc84a2a01b2134701500b8b52380a804c177029d401e25d8e710629401630e87129ff31d5c40e4ff189de1d044354fa38bf6102a7adc0a901c91de63a587789e7701342e482049d8f17c412b4e998dc61caa72bcff10e55116e20a845a9ca7012c1e24e498f3e1dac0664e3f90b619f271ac3d5080d21ee01e8041096921c603084de90d714fc2b548698c3a1bf2431c6970c3a1bda21ac43508b61ffc3fa48618a9e3fe242dc60b1ca521662a68f3a8f1b15343c64857852a3a6242ac55b1c7d214e2a68e3490a30cc47d141e98b6a07a2427c54d1eb5188e2d1862284c3074c13048478b5a3b1a421c2211c9120be1148e568347154c0d145658a9a159216ac1d705a908260e9820884bf075412f426383aa098a132c1d504c90eae1ce83aa875b0e741d643af873a0eba0f3c1d103cd07b60e881ec88bb153c22e44a38916128a24fc48b093d158e2a685628e431544390419f8aa6067a0d2c55303491c7e2a8871e88c3153c230445b8a9e116a22fc54f08bd07ae0e881ea83cb07440f24789905e1e223a7c85b0e9d1d7e42d875e8fc721ac3f1477b90d61dea3cdc86b0f3520de43588468ff321543fc468790c61a1a260c863098120ce4318860903721c440d47f790e21fda3e5c8710f95207e43d881e8a1321ec28447d38fa6214a411c7d31085202e3e9880a8fd71f4c3f54809904620223b9c8230ee51d8641187608eff21443bf458190d216023a5c8690e952086434884e8edf21a43b7468790b21a1a40fc8570d0d16064198580903b20dc2c04509903e142240dc8210a11130640e84c08ea7206c26040078ea6001a3a7c74f000d400e0b981a18aa606822afc54d0abd400617e868d02960b7a259c4f10a8a12ca391c5510e4538362a98e0c9fab1d047ea4f618dc63d827bdc1c51ef53d4e2aa8f529d2700dc7494ecb83aa3b2a72dc5c71cb539de1808e769c431564710420583b20812101c1d904050f061d083c0878f0e841e34695892a1a520a7c497029d07fe0ec81fe8403076410041fd83b207f2109c1db042515be2aa856e8adb15542b644bb892212ea25ac491096912e624884b8884f0e9421343c387420f0a1e2c3a1078911a62ab846887c30e8c1f0446b8aae11aa233c55708cd11b62ab846c88df155c23747338ab21cca395c5590e551cbe2ac872e85bf077c16f41bb8ab606ea0dac55b0369383e2ad8e0e836f156c0db41b98ab606e2396c5590e591cc62ac87309fff13cc74b4ffd89e6387a709c55b1c253fee0208090837b156c0de4ff9833e141422e4ff7883a114a7facf770dad3fce01d80909fe31ad43578f1e9fdf189c7b94fed8baa17f238dc6330d6e1c6a7a5c2f305ea3472407c61d08a11ab6356880e9d2f15547a547e58c4a3a5c3f24ef38d5a3bca7f5c17f1e893fa643a87fb905e1fea407c48b0a7a203a7f3c81510e93f960bf81929fc71b7c29e86fa901f1bec0ac880e81fb03dc07e80229de714f477945618a9a15827f0c54d1dd615827efc41d0a8211327eec6df0a7a1a9436b885f10df21c443786fa9fb7217c3694fd988ee0fd2416c82d105e1f6c19c83889e33076478c4fd78dce1b942d04fd38a26149438c47f190c61fc23efc6331fa51e2e3ef878a9f5b150c7d64fd58a8615c27e9c6270b413f460bf8e089c4b199c7124fcf820604fa7dec6e31f793bde39a86e31ded3f36371837d1ec13ec62aa85431f613bde2ac8ef68f8f216c3e345718aaa07042b84fcb817210e2712c55b1c493f2606b80229c4b044471244a1891612822b5c5550ad53f1e77687d687eb0f341fa4fc583b20c3a77ac53102fe154c77a8e0c9f730c3c7dc83109de705647794757800e208c3ab4fc18dd23f02799c5531eb63ccc4124fc3817204ea7e0c3791ec138262a983691c113efe19986d68f07209c438878303293ef61b08f609f7717ac7db4fb9809208027dbc3330db5205641788149f6b15542b847778fbe1dda3ffc87b0ffd3ece2a185551c1e132c7d8c7410add3ebe01d80dc9f5b1d047b64fab8d2e1c527b0c5591ec13ea628384f903253e9e17681929f4b122c27381590d5614dc25144b3892212ca76ec4911db93e8e1b283829ec31cd47b047118a921c42748c4910a8e1ae47484f218ab63c847074e199a8a08f470c4fa18a921c5a7cfc6390a921c62772c5531dc93e767708f9b8dae3e267c4886e9c2f154470b4f799ef21b5a7cac6df1f293e667cb83110d661aec2d04f9782c605840114f958d4a3bc27c9c5470e313e463a183949f1f10742934f8d89d6382c3558eea9e37153429786df1e35)) (q (ReplayFast.packedGroup 6 0x1ba438b85bf0d861a341ac817d1c1242843c850af87ce0cec8b3838b07223d9436090af13050f9e19d83e712e945de1338354a2eb1ba41ac43e786520cec8b3838b0722070c4e3898b21f20f9a3e7c66d13890f9e0b9855309ce122c4e683691fa21e4441987cf09820c8c16984e71f063db44e086db07ce37e27b2c5431ec945ce0c582de9ecb3d9437186c921bb1c5486e8716a2e31a4c16f501b82f2406a8b7c1030371403e0ac85370d56403a8b6c6c120be339a807c4e7201d449e29b8159224d45ae4fc83691ba145a627384ed13b9459e3a3916586d60e5a8b1c371020606ea8b0c4f3081d41c6289851106ea41c48afc3750e5945761ba84c90e593dd62a78f749ef31a8c7bc515b8cca19da8acc5411f6921a64348676a2af18ec3895155817a14ec0ca515389e615ca7bccf79093d45462138526a03f14cc1d4901ea29f0cec0b4514d8c3e1bf28a3d147229e45346b2514f84f20a14612514d84fe30a28a3cd13228e343a8a5c279050e35c28a4c2811b15451e13d8c1ca28b05140bd51438b1e1b0a8a0c049227f171c10245d789d6175a89ec63b053144ee27c8560a2733c4c2af45d789ce27d22eac5d70baa137a89bc4690566119a89ac7f70871445e2dc9116a267075413c81e8a26337d46d582eb1a6544168828ce69e8f3d1c2af512f8b860a54102512d871a33a2895cfe71dc125a635589689feb1a9436f8ff50e4144a636b8ee99dd2157a893d00f224e1aac4e551278d46403a892c3a9216d4486051825ea20b333c1758ca6a1db13ec27c8e16a1870dac71350ab84ce0a5a808c4e72021417e35586a513ed3d261f78cf090ff3d2443f47c98f921ef27f2c6a309ce1b5a7d5c4eb215538ee2988fe490b30d8c0b9885907051b6636c89b6914f4414203481f8d6e1c4a38dc7590c491b664b989af0a6e207c0e1898902fe38ec4dd86d90e3626f242dcfad0a8618e482f8f0c8e373eb44d884e50a86154c3a388ab114e14dc24581731fa21e3c3c88e3909820f2c1e689b51f4a26b438d885b0d2e127c1d383a9136618e470d485b8e2a1c4c29086e510b51b662a18747038626243718fab0db138ee0bf87470a6e1a8c36c8f4513791b6627381730aa6122c71d878f0f2238e441984c1093e0f2c1d390c3136213cc20385e70bf61b64873c3331339430e1e583cd075226d44d986630d8d38ee0b981a106c243e240fc973135e430c40f91211c7626e27a3cf47104938ee71d89bd21ce1a5c3768fd1131206fc49890ed135a1ba41b6818906b2448e17e8394a1db14dc0ac84a31c72209c2af84810dd23c344d950e79c7626f429b87130c3a18e44d98e0b104a209c7308eed0fee3f444c481bf1262038c24080bd087a10e42828191093a313271dc8a711561b8c78689b321ce1b247f7871321da198c78f89b50d6e11cc4d690f11c763e920b6c5490c7211320b4c16d001a05a242dc85b08cd448640f90c3135e26e44dd8e0b105220cc87983290d461b5a40fc9af0e86207a88fc6a30df5207e86189730a6e122c4d788a5115226e44dd854d1c161cf44128827105226f47888efb1066409435186df0e421c7c36986d71f7e1bdc18e83170b9a169c30084c1103e16041f2883b0bd9401634b9004a23b011406e511b841a044415e5119815e008a88bc5b70e254456088846ea2271b7c35651118cce19f2887c74721e54436332872ea217143c2b551098d1a1b0a883d051104944160208e88a2070e9429351018b8e1af287fc33b04b143f639e90fb86de43e63328e20a1ef0da478d50f58d161a341ac50f386d60e52878c52b0abd43be33184668ddb1bb47054e159c2a1c8a876c3730e5d43ae26e81bca1d31bac39550e786e63d92872c7d10f9e1e547b8c87f1ee1438e2e190e1808a08122fcc5f30bf2168286fc20b04a543762df86c2a1b7182c2d050d99dd6382a86bc81d0fd20eaa86ac5f90766101a869c6ef06b1434673683aaa19f185c2d050cd84e60d6a865c0ed033d432673583aaa18f081c19250c5845a3602861c9b709c626e2860c7eb0f4132366ca849d191942fe2e083c4a17b05fc0d050bb87c2137a85cc1591939407e24f901f087942de2998e2f203e127a85ac49f1c723f6a859c159193512fe3c08e610ffe12fc0cf50b187ba043c71650af8d4a37d2856c58f0d7d42a629884eb215142ae7198560a15321947938560a14f1a2c35f50a58c7218cc1e250a3814a0372850c8330dad427e332909d8dde1cca84dc4d9081d42661ea8466a12f0cb436b50179dda3bec80b50958a0610e27f7c6331fdd424e31c867ea123011c1e1508f8a46114a22dc3cd08b5407629584e308fa0ea480e508d878e1704229508b837a4226084810d0045335e3678cd690c310748144419879a218220bc419082e3fe2843c639210b152470e47a78b021e9a841c66708d942062e48e88a0ff0c3472a8314897f12fc22e507d80be095283dc5210e3141e602383c4a0ef1a4c70250759fce1bda839c66708cd41c626e81b6a0df1fc41f9506d8082024a835c7f90f0d41a602d809290c303b443050678126419600a816481371bbc396406380c6026a831cfd70a4d4186020803b08a1417e2908453089a011c1e3505d8086037282dcfa50d563de282cc41f0899415e2838720a0ab09c41ad5053811a0ee420450519cc23c447b8cf711c11) (q (ReplayFast.packedGroup 6 0x457e01f915d8b8608028adc33b0729449e3bb8830a1ef171c0ff50719a5630ec1428d86a0a70a2c6874f77808a07f27b4c3e706813ba622f83409cbf381c82e4d3d8a8e1ad472f8f28983f1e0c2af48af9a32307c1448d3c90d33ba436d47cf84523402396ce072336037232ec5c303fd15be021816a833314fc277856e831f063c27d819888bf0f9c19d8329238e46ac87b898b09d6117c1c8838d21821d0c39e89cb139a14bc36f872d0cba1a5c76086d71eee217c3248efb0dee18740c483590cf217dc853472d8676117c39e89cd0e86272c36f91c7235614bc1c690f713160e4486084eb116622bc1f3855f104e3bec8b181891e9a24cc4ba81b9237605e408489ad004602ec37e8cc118260a1c893465d916622bc32e89c30966270424184771266271407e8105011204fa32ec8b3115e11cc23e8481138a270449983d509e2414c07e445fa38e46ac19d84eb21ee262c1f38f69139614bc43489cd06ea197428885130a8a41c48af872f138606fc26e86490ac224cc0de8825090203a43ff845f0f9d197687b833b131621a44e68375238e46ac7b489cb0a5e13ac45988af07ce0ca432e85f70e5a157c41488330dae1a5c8ad85c11e52479c8ae472d8e5a4612434c33b238e46ac7b489cb0dbe47b44128f11065213ac41488330db6179c38f8649104e3bec2978868a3db0cec7b489cb238e46ac8f5c52f23d313ac2b04f6987ce151c8e391ab067613ac19489750a623da42b051e78a223ca42648f248cbb19748f2c72f0e621b2c375465d8cae19747b986eb22bd478e296855ea3c3011c8efc0a501bd47762658f4ca3b702a406f51d981c631128ebc1db03b2095a8eac0490975474e024804d096947462c5800f0b3a059435f8f2e9eaf06fc7ab50f7a1ee471c8d5833b21f743b44e650f7a1ee43ea8c2d18513851cb645788b30e5a271423b847b138224cc8e7c3b11f4543b60b984eb06d243b48834f69905220cc7b486d6a20f441c2b04e578e2e395c38a4f3d82fa3cf289ad135104d43de8e391ab067613ac3a1873d139643dc4e651cd8be2198433e51cb8a5e157a8e3c3e7238e0e4443551c983be07741aa47938f26200c3c8855301da0f3426084fd08b9471e1f391c589de14fc3a3856ea36b13bc29f91b30d1a38148da51c39fd6262a8e0c68d237f16fc35f51bd89de14fc8d8cf2923623cba8ddc267218645c41aa51b98a8a12ea8dbc189039146d635f85c5096946ce7978f29029246c60258164a35f1444289835aa35b099c14c5163837e458a70ac3691c2a3f428d5c33b139146a610685e49eef1b7c36b8f770e3d469e7eb90a6a34b1994398872f09921b2c28884b51e5e17143755163a2c603f28d1c00901bd46862128022a33f11b423584db0a4606f276ec4f11db946763078426a32313c4207516386e2040c8b181b92322132c289919b8086011c25a5199810603fc09c40fda18203f28cbcfd70e2d395e3718fef1cad41de1ad907706a946562db8256a327082c15a40fd81fa104686081bb037205e42085191a182458c0818179037204e40c380890045463e07c80ff004546260448083004544be022912e8e5b198c20e867d08ce17c42fb84d921d119a639686690e5d436679d825694cb1bdc05f909490a7023c09f443d8bda208c3d043e7867610f453283e7065227244e389cb0bae1a8c86c443d867629944ba83e71392271c29585d706521d0c8c489331c16209c41486e90fee20cc78686d713861a5c05e848110a61c4c24e843ca31b07248c5c74322c946263a1833b14ca25d44e383e713923f844e6918913161bb60b9817f06d21bb40d05189837e461e1b68396a30b11cc23e89c51382198c8c1c5fb0cf94606290844ca2ff0db40c48358a2fb06240dc4f8b8996136c206410187ba04042344a659f1629941948f8ca2f71654361443d8c3a10f27d1c08f1f4544b61c5912ca2f3333c64282e9194d2996532897ea2db1d0c786516b8d2e1d0c38a514f855606f2893c045194d43060c28177036d416e86083aaa0130614804500582ee3d327dec6d71f121c027c5ca6507ce2602532cfbd14ca0f9c2eb817f1f1627d27f0c36f1ec13ef67f08a650a620f9c2eb817f0ac220944138e611c723e947e890031f7a27e27f0c53107ce175c194905f1fc13d9e133829a90a7138c29b8481017a157c42988270a0a1fdc71c8439200a128a532c33b14ca0e447b3873922d93d9e19483e720b6175c3a18f669f9b17b403d8e098ec22102532c3e7065238245328fcca16700ec06f445f882a117a7e6c5d713ea26542988561105220cc7e6905f0dad29961f38a64a0b7175c82d4e0987ce0cec67485d7065238248938f6793ee3f744fc4e098bae0ca453289f5132a14c40df8561127a209c4148eed0fee20cc36b86971e7e1c4c2a4861d13ca120405e8f67087129962eb832920b50f9e8a7833b0652459c1c5839103860f9c5328e09201e2652857c6ab19353d9682f90b29c1338247b286c120be37d2850c63b0e2d382670486f50d4a1b04859916a9c1305fc0e28e0906d23f443c78e391f4a27dc2a186e90e2e24f431c863b13ca038c05e8c369c1327e46fec4e71f1529961f383290676459c1c58391038642bc4b78a650dea1a94360898506d237f2532ca65130625fc4c2854309ce382479f4a658d2e1aac7a08a649c13) (ReplayFast.packedGroup 6 0x8b45e74b4b8022007459480e4968f0d3429349218dd21c5a48ec6e90a4d246e48d847308fa247248dc92108ee246a594c3a1074a05b258dc52d08e6105489a90f095f70e841d285490c721152578c3a5074643ba577c7cf17b2345410d8d44921f24341d4890e81f703ec212846895d314d483a84a28e03099c14c830106a91be629f84b48c27099c0fd82968a2b174c30985a08a171be427c8700858f2bec57892510a2a0e4c92e82c70a162bbc4ce85190a2e0d6c92d8b1b160e04645b942c796e6142c91a8afb15de0b8416387bf0f3a2d3c5c08ae88a17142c28ac36b24a1142e92e8aef15f626745789251246a14542858393072a2ca45a380431696096c12981db04162d6409986d90ce60aec05480e51f2e0e842264b59a4ba2bbc57d899d15e249441c98b471696010c12d839501ba428c054867305752d1e5948af124a20e541c9925d15de2bec4ce92350a2e145428584c5061a0c540ef868d168e04dc12d82530db216e42ec84b5074219cc2d08b5584e6186a5a3caf124a20e4c598c5550ab60722596c0a906b52ca65789251072a0e4c92e8aef15f626745a5867504b52c4618a85bf16030c3434686bc95f72bc492885190a2e142c262928706d60e541ac82d915f616241d08b0106061c2425a86bc96032bec1d080110a2e1464928836b06b20b5c578850b098a0c54794816695f72bd493c80a9250e2bec578925106d60e4c92d9255054a082c28b851906b20b6416b861103ba2c4494f4afba4ba4944577836b15e20e5493c928715ea184433a8743171e2c045c984d30ab215542ad84c5080e2bec5c54b018b824a3257dc3e9155a29cc8768aa895eb2dcc9458b6895e32e7c9288391166d2bbe9288aef168e2bec57a4aef96022cb49288af107222bba580cb2d16012bbe5948aef16612c065ac8b01045a2dda596d25116aa2bee596839115f62dda588c5190a2e00ec58882bb0152008c16b835896ab493c5aa52a1a1da2a821e4c0470b820f2294fc25b04a6176410585a1004616e40218314a53b020c86f529b8cc2196c2d04add95c22b748768a84a5332a6c3518a9ea52f0bfc1ac5295855e0962949c1df03ba0d72948c61b0b414a3e02b8e7a905f074c417528d8892191a577c22d15dd2cb65968b30a51709e45a75289801e0392943cb9716e60a1c5a7528582660ae28aec04522b94a0e2de9281808a080293fc2a706b949f634182d4a4f32c1c93c8b4ea4f708bc142899ca4f30a145b952778ebe1ec293ac5bd24e948d691a8b36a4eb093c939c03f040149ae33c924f849249aa91ac37f2469487603d8ba38ec21e7a3e2c7990f8a0b525b6c27b24392d9628c85171c4d09ae135826924e2493c1094b4b8aaa156c09b81c8969309a40114b3f8bbe084a596c2151652085c1178b2d24d62cfa57dc21516b2085c1178b6524d62e8a57bc66f056d2bc657d8af1169208c457b4af1846e08ac5784afb96da2d2c1168afaa4e316441088022a4df1764109526d80be016c15c4b5f8c761c6253fca85075229fa5adcec303d92d1e5a38b6d169208645ad4b47a4da2d1c1158b5ea4db087c10b8b4aa4d71764934c05f0425499e3018262a4cb0be41ac4af595ea2d6c57b821b16912bd657a821704422bc257acaf5045a2d1a931c6010c49496e057925aa4c343b4500525f822e014c03b523780ae48da92ed2510a2e1464861525b8aae156c1518253026a489a92cc1150391495e38486bca4ab095433782bca4a7083412a5251a46a2cda927c0170b4149363b580c2a497015491f52498146098a923c3f10bd92c462ab855b014a2c42921c60904c52c460989226887b16a42e6843d03cd2c3e2e685ec961704a41654b03822a037a574c1e503ce16cc58885a9161e16d4585802b006a2ba49218b02a48b015c91f5243896247fa920c057041148fe2e88208a47b1824909523b814a044a91cc0570b9e082291bc5d11cf543c627190f0a46b15542ad81caa4672a7454c8473152d48c603d922f8ebe1efa916c209245717b4914c8230f55489e02d8112a427028c90982c6970300c40f24b5596aa2e045b6822f16952dd61778d3096ab2d545ba823316912d56115823916a94896117823517a9488e01983ab1cda0312910c02b1c05487e2e182910e86191a90dc5cd243548760509214a43716a421e92198062380a90bce71078a010412d52158c120b2c909c7c904c5483e02b920ea4230b2c74180c6a41f173c73dc2cb1cf60822906c5750af61892905c07b24131fac3b152078142098a8b7c37122dd11761e6847708b945be0df916ea40b1a3416f51df807604c48ef52038cbe0f6c23352018a8a107431a83bb0899418e2a49062a3ff100c2dd8041078d407e272901ea3fb13a423b855e815b051c0568022a39713a48e54e8b8b463a2a8fdcc291a260a2c6c551f9808216ec20183c4a3ef0a3c02280e4a3eb0a4432e47398e721b8c88651f387ce0e528f8c5470a923a225e4c00f003603725ddc5c10b8a1c4a3e7c7cf045e088c11d8bba8f9f1f3c11a821d179147be8f78d908f9f1f3c5de51ef9a660a1462251ed801a037a8f3cd6f1a5a09e46c451c79a5a30f41428d88a0a700f404b4281a38e414c61282811839414e1419052a38f30fc697827f1ae146ee005801902cd46ae004801502cd461610e82231a25458e00e801101c9)))) (q (q (ReplayFast.packedGroup 6 0xa629b1c33126c64e729d0d13b0e414e7e2ec85fca11b4234227539d86623b9c9ce539b8a764e6a9ced39d03464d545364e238a1e388a9ced36906623b9c0d18a68a73703040ca41a39eba068c9b48980a7331aec9cbc3bb09754e563598694a71b1f744284f7d86f245da782c2d50af207b20d1d38d26b222143ee88830f2a21f477683671e0a39949ca893d12fe05fc29e81951efa068a9cac97f02fe14f40ca81a301724e4e074813c9e0b14d43518f04a72325cc0f78970901f3bb477d81950a1602e4407538f817606529c6d3551eba26129c5ce07084d4cae047814088b70ea4995845aa713466c06f43b9877221ec8cd91d3009d3ef627386a31f793c8e1b1838283433c8c0d04e4f9c9e198c287851108ce1364395445b88e2116a7c0c5351f014e1e3a48ce8a70b1d4491f52358a8248d436351d1803e4742837d06f10510c8e0b9832296ab168431487d1883e2d52191c3230fa23c9c3ca8e0d09f615829c1c6c10a42144485383bb0b7e11329c0c52f0ac144a62759128a6ff20cc36a537d8e7645629bdc4bd0dad3b3625a8ecd1e5d4de630f80bf212a4d9a9bbcccd177208b465844bf81da105425f8194a6eb137484f53738e7615ca9b8c267235d4dbe19c82c5070d4db6338909ca6d313ac1988858a6574cac9b4536b87524da62738533093d2df643387dd07052dae5be8b6b02422c5a972c28f25c90f062e083c0a6cf14e48a653658d6e1ac42d050b589ce42d27e5c299052e18747e5534f9ce24d3c1e2536382e64ae2728ce510dad4d861ad935f8c32109a9aec4751c5d4d6e7208526a6b30d9c80c53578d462d3a21dcfe908754d0e9a1843aa6ab1cec87cc37921f13b262778ec8a6a707ec14c4eb587463ad29a8c74121414d3e2e08298a69b13bc8cd9312a65f3f5c9974cd9867e3362453c3d509e6229c95e534b8ece1d729a4c73b01353e167c2885ea68f199c33c4e4f8e76198c7da8e4f0ad54d1639d8f6ca6870e9c34b8aeea68317ec33c533f84f234ca99ec3310dad4cee33282b8a67320bc02a8edaa66f1d5c3d4533587be1792999c6b50c661c62998c6e30e6a4282997c7170e2a1abc317532d811e103a995c80310254ca62c5859d0d7d4c9e02292dea15b160c85653259a3a36841748c90a64716242cd86bea56b16442cd86cd25694c864d2807512794206026908097772eec1e0531f860a4c760248202a63743941b48322a633012497453178d121afc98ac5830d994c4e2778ec9202a1be2988c6e906d60d62987c3d9171d4c360ec81dd052d4c2e07f820b05714c2635c86f6a60f07bc14f530582920bec16f530382920d627c0c4e71f014c062e18202a5ff1d1c1cd52fd8666269297dc20b04ad4be62c285950d7d4bde02d8090969f1b7c5a752f58b0a165435e4b4f969e4062979c4c50a4d4bc610682bca5df1a3480352ed8b7e170425d4ae589ce13b4572408181023d3a975c3d9081d0e6639e8398a3c711cc8f14ff5865a3fd2974c5c304094b9e7c486d6a5cb02a407052e384da0d6a970c671056d4b7e2e382028103020443e4f718b7e1af23c8c7911ee14b763718716a057199c81552db84ce0ada96cc10f00454b5e23e8481126d4b564368f111e9d4b4e87e89f89dd71a94775507da0fa096a5c9cb9301354b460fc829ea0fb41f404952cf8e7a2e4c39e92c8a59b1d0c8794a658d462992813c6a30c3e409a965c33b07254b261b7809aa58f187c05f8438a58b1cf4961c36f072910ae36f8f4681f70f5407d40819df638e429c84e70d46127c2158080a04711f41d490230abd401e2e386be8def401c797442b88561bda803c4f1200d299677d87f70a72187c532517b8b0a45ea960c1f706294afe2e387189f0b3bec7c252bd89e63bf295dc2c307114ae61b38ee50a0e3c0a84ac4f92129415e7308f1120ae068a7c4cf890ded4ade2f885f70dd52afe95b86a50d462afa95bcac10d562b7a95ac3a30926137a523d2b108e6291a959c0cf01aa008a958c47108fa297293dcd251b02371c93d8c34a54b199477b873525494abe2c2858d0bf94ab68fb8212a55719d4897825aa55336146c7849d19154a9e20784090b763a22952c67d0cf616dc7f652a380b600ec04a509f86f2427a040c48b0a66206a03fc07f0002020294fc66721314a3629c928b8d4a3be2574c4e715d149c61bb917ca4bb199c723525b8d463be292ac1bb0372132c289856ca46b131c2b644ff8aa23c4440c84ff0e4148962b684c7099611a429181b4887b08bc21e520f8446483a90fc531220d216e3a0885a834b05cc0d251f783b649c28d0c27b240d452601e8090a28b08cc91251418c22487a5bac2f316e9409613c91488d0f138c812448d891a1a1a89ac05d228907a605491f683a307440f448478066211a37cc4ef0df143be1859140a0eb1ba47b1501f89ce1ab2779c46d08d60f748d04ead8e7a0e525c9c6cb0d921bac78f872e971f124475644658a4e02c42324b8b80c20fec1f04435882a10d2580cb0106291ab677985070d592dde0c4855b0dd215242934b59882a1172493cdb5185e10cc6d749079b6a37bc1788d2e9207249c48186a3120d249e35586a5124d2d3e43e8efb0ded2bbe277853f1e512396060889491bf223447288e311be02fc80f439986e60e62574c6a315d1210e29287168f9f1f3c57788431a0e) (ReplayFast.packedGroup 6 0x51068f091df081150fe29281bca87b0df43368111233d43a63318f7321d150ee2dd85fca87306140da47e782ba1f9c1d7415b8286056aa1bc21b045a351aa1acd33193a0ba46d5543397e60fbc6ee440d87ae1032a18c3031c09294e1b583928a5714ac296853114a540860b99020a85f07740ef8ea2a85b2e8c0e8486989d621a2a15c839040616f4206542989d64082893d40f025b449c0964ca99dde3b22652cca91949453e1bd81890136388426e914ea413169c1f7807f24120eaaa13c03f284b16f410154239b361b3c6cf531d86164c72a10c053004e045c03d52478b46173c923541f8b4e20bc875c3ab0fc61e92657cf971d9130766578c1c88cb119487543b989e20ee2a0ecda91a620b8c6dc4b3d96762cf4293541b9b6a0c646d354198c2218341ad5417860e4b7aa0ac22f243147ee02f8241012d33566888d210446340a652cca3194a08e46564caf995e47ec1428c3e995f0a2c1438c28983b34bc60e91fa995332a4117822b19a932a66638233197d320e6578c83093a32a285dced92175504e1b5833ea8231b8c2a187370e29503e29684810ac550360a38164a8170dfc04054099dd20cfaa03c3b5089a113c33a803b0815489608292250382143c289846909b606d2a02c5b70bf945663a39158a8070fbc1d5540185224ba2771c3651dc63c2a0d0c36302e605fc0d0445b8c92116a880d10106214ffe2988560a0af0d9c82b53fd8a5e158a7b4cf69067d48960e09224a21b0dcc8864ae589d62b92951c131254509ae0ed826a8e5b1244396479388f21e4a20cc47908310fde27283f6a7f7107c30d53f986021b1634686c4a7ef05cc70b527fa4fe0d629fac67508a1216619588589dcb0de484e486f9dca0e0c283886f0fad4fce2e386c4a7e31b7c1958f38a7df0a6c9808296983b0a2460e53ed809208129f5c20d04b14f969f28d90a7d334441c88d18a72f44fc9cb8204a7cf1ba41ad4c698dbe1bf2602cc05024631a28b6c6e922d94f961438d32a7c7125c24a82dea7c309c405b52c186764b02886c73d22194f7e2e2844ca7bb16ec33c53db865a26fa675c4eb19d54f6619a89c2a7af0cd44e653d5a4de0af29e9c5f527a54b9602292e4a7a717bc2d051038926440a9e8c63d08a54406880830ca79f37bc6ba827d1b1d4f360839200a797191438c4e319c621bf23f3c77f0fcd4f2619a8f5ea78f427c3a453c58bf6101a900c41d08d5155e2488557083a480c9004f8f8aae3e3a9e1c3bd0969386e2ab841d2406386c31a86291ea14b6622184668217042c96c53c18fc620f2334c3790cd14d6e2ab92031ea14806900935aa77f1074901855707aa413c7a886350766386a7a8c5a11c823d428fec5fb1cd141be1ed846c901f0f5440d43f5901e0fd27b5c5491ed5415623b906f23f93ea6275921e9e573a9482a802294871b8c39a8f0c864702e40a0401f801e007c0b240818102404c521832313ae13ac7d48f2aa77b0ac412c53639c0e0392521c3231f52290c9b190ed147d4eee79784bb09e239c29dcc3bd097543ee2e08e88866f268419b89be9e7b32c410b8cb89c9b3c0c726838282d70524024816a82730ab409c4f2381b241e20f3c5af03cd0c8e7ae83229def01bc12c478d8f1a0e12191c331064533ae42e90fb10c90c8e040901313020c8c79e47298fa61eaa191c0810e6a0c8c77b8f230bce0d8c67587290cf93c8e27686db10ce1f7479153b7896a405479753a18ce60af29c9c36726120e0a9bec3350672267a9b1d01301014c2627587d50fb643ee7888f272741118e2318526a10713e47814fa99f820202726c7d71dda3ea2191c3230102150c7268f5d12f13e4e0bf8ee49e671ae4764432386620c8c773898099a70884925482b86863342191c32310563e4c87d482b86f20cfc66943239056020479988251cc20c8c3208f3da1da2612191c331064538361c08cc0864702047998379104a398437484eb06c60c8c79e8e0c9f270cd427588589e6713ac4278e0b0ac225fc29686b9096625ea796c6b91f2538ae2a393089057277c79989789037041c841480f8fe620aa040d36313b238ac04093630aa625dc0bf880f0a824df44ed86df103621f47a7481b89ce1a8c29a848b1dda38e440d849f08260e9c796844e901f05fc27386a30a6a275c9c08687104e0e9c40753738c7a0a7a715d36313aa39949b1897702fe275c2978e2b139e13b49c088271dda3cb44128e6102e64e4a715c0810a8a4d8c76e8e4d02a2275c4bb84eb2702209c7768e3a81034d8c04089d08e5703e409f43f3879a11c41f940819c564edc9b189d50d464d8c4bb817f0102276c39d937322a63ed426489cf0a221cac324866308b6274a040c5530dbe02029dbce651c554ed615d906b80ca084a801c5c10b7e3ca2715d3b526c6275c2758e2b1e57487c4ed4e2ba76a05fc9b184eb270220944138e611dda05cc801819f06c203a479589cf13a211f43328e2b20d626ba795c53d1e56021484f86650d960af44298212a76b4d8c4bb53b38d4a425a84ac04302cd41ae060861f275a4e6c8359094a76307bc8d653ad8a7a4eb2996c5fb26594ebe76e830909654eb630f939b1f0e1bf29c9d393033d4eae4328f2723d54ea613882baa74f0ef422753a58762113a9d1c05b00453eee2768fba9f8f0e147e38194a73b07bc13382550cea)) (q (ReplayFast.packedGroup 6 0x3f6628e851709bd32e62748fd88abf33341118cb8825b04b42af48438a26210a32ac6e929dd194e329857b0ca953be7c18716a993151c7945475a8ea209a755c6371d55528e2a1856aa7f31804a6453158b8e4fe27e2c2a70729380612594169847180c8d047f58a9e105428487f498370c1470082968fdb1a2498a86bc8ea7309c60d827918450c8e2a78471079a122c29983a90ea620643fb87ed06453ee67e28fb8a71b074c2e887ac9f672f041108d049a7b08ac6a34c959376534c7ea861497430704a514615a9a626ec4b9861506ee3eca30ac6e912621d040e189af0a8615545d0849109de34f483a8615135a26f41b294ee97431d040e189af066226dc5d0938d067e26b40b48c94a71b26dc27386e90a8615547a086970d6e1b5c30a8867271a26f25d0c9af099e3c944de836506ee2e8230ac18922060dec792872f271618547b951dda3ba3d4a64ac159192953960b79044a9a726eca7894d30a8607143a294e4a9a72624a698972a9e3404c4dd486182222182a77c3351c2253ac78187d702b2141c77689b722aa13bc70f89b2a9cb3ed443594e4a9db08646bf54eb866a3932a74c5230899539e0e191c49b7b0ddc6de537586f606249ba8f209caf1cec72b4e4f8e76393a719c0bd281e38cc0c754d39eba26ba872c17321ca0c9a3fac7f50871432e08181b49dff3bfc4d84f3580863cd40b34effa19613cc4d791531f5a1cec732856d0a5226ec4de89b70d463bfa865c9b106fe1d1ca69432387e601bc19147938f26130428090caa9cb071c1bf86d8a9c7474c89f54e183b6076412a50bb817a30ba743ce87217551ae06b946aa9bf3f44a6b878ea8631a34a1854dd8a22186a833c03d20cd536e0528e00a80700b4a0154d99a9a08bc6a054d79dda4552a6ac04b0785534e8a98f6d0a7e1b622abc5450aad53462c785fc87ef01d429983f6a99f197487b8712a99b07147da514fa1ee42840fe44bf8a7612fa72bd14f293d1b8e2a386e31cad06661f3838b0331532e3af80769d8b011c76254498b7641e2132c0a308b25124132407d805201f2731c5cf0bda48a473154c98ba2116407886510fa61dd203cc053005a16b41f59469023e01e2915c2292455531e2c38e04a98b32f413e8cc0a457173c1f785ad245620ba759c0371d65530e2a290a0a45b08742e78057245949f60a1927ca983010485f54bf863232ca67fc75b1d0220ba67dccfb017e03044954cfb927202ec4bd4cd799fe335c67d4ca1a976303ea5f8cc0981b3284607827918193286142827b194152fe609827b197952f62ca8646a97709dc0715343a1122152777c6dd1ddd1e360bf85310f194b1e73484b8a21713cc8859098a3ab13c404c50a1809a4752717c74321411c8680d84de86470c8c7174461879a11e42304503882a4b1a27bc4eb08ee13dc22e87ff10062094440855f09f21c8227bc4eb0a0613dc7a3514d8a7a45327f4c53101760b0c2b148778396020237ecfe90df91e1e3c3878b0ff221dc37e850b0a064d0aa5cc1bf072552de9cd850726cd52d60c48526a957058ca5554b382c60ee2a58c03b012652be00980dea95b05440c74f5383863d4aa55c161211152a629d80bd26b9529e2a385269f0f3e1c7f1512589da1a8c892520586aa0d6c0c59204905b20b44274563825a158a25fc17f017a11d425f47798ef20572a52c8331fc9528e0819270a943171c1aa83011cf14c762e3931ca807169ca01549f83121bbc1bd835aa8871744304944284c33a0422b8e630af60982434c3390bd621a2a4ec54507621132a4dc37d02221ccc290852508de136c0de525b8a6a496aa4cd3e31c0a1a4c2935497a1120a9c86054958e8641d2a49c74510d5524612d825903ea082c795538b83be07741af40798fd61d8c03c40cb9cda032a8a5d38b0a4d30466518cbb04fe30424b4c969127940960ed81dd057125a635189689a1f343c8a590251ac9343e6898d2f04fa343a0c3c1870369523e6fa86cf1bd53d2e7a58c909a37523c17382f11a35523e68e82eb1b413d2e7a58db8a5c7008c75292e287ef11fc1d483f6903f18cc40f46598cb24262a46c32b1dcd522e123926ea91316bc1459218a90f0dac8ad548587223302a41c74722a51bfe21c8fe90dfd51ee0c4947aa90313ac78d547f8dbe51f61988f38a06340c42d0547b86ee38a2a3cc37706b14f7e26884970a3606f42268453008e422242dc6390e82150c38b871310b614849ef54778e82150c31d8920a8eb3bb49cd54738c6a168282ac4e9079a4152989c53f10f64c4aa38c0d301b6008a86bc39d21ad383666d8e0d19a13a8675082608f8b15dc2be87c503d951be97684bb1e5e11242789078a523124c24a851b0a3a4a42a36cc8519ce0bcc6685321a6422772a35c5bb078d49263019248a8d310b41f583aaa8cf1164a25546588b21212a31c4cb28b93c163d8879d0f8e3c12a30c5d928b9517e31e8450a8bb3aa4109806909bd516e1b59176a877100ca1d54598ba2085c94754578026002c04a5455852249d26d4cca71982085c6594c8f991e321c69882ed1a35323e6d48c8f05d6326a6d4c2f505d236a2a29c11b18211f9e01b87e6a8a31a243488312a89f101404c544d8b660bd401a81eaa85b00b4a16807aa897028c765944981e21dcc3da54478b5207aaa22c7ab0f6e510e104800504c5) (q (ReplayFast.packedGroup 6 0x226c00888c1117a005ca8988be802f0e84577916929f6231423883a1075242dc67780bd038a222a008c0111126164437481af002e1d0c2a784bf11f9153e0d785911126004400b8fe10a9e43b447f454f8e861ba425fc63b1086430a00bc9131f8243b448c4011912616440d7819b1182007400b82770a9e044c00887f30f2e12fc49147978f2e05fc27585311dde307a008c01111ba45b447140118a9e09dc008801d0852038446e8743111a03b405f8c068a9f1ff446e8fe10a9d1ff659487fd124624347f090ed12491ff60bf87fd29ee175c45147fd8ffa11cc238891e8ffb066c3fe874310ed1ff60bf87fd0a8e2b94451c8c728ea478a3fec0c10a76105437487170c3a10e43fe878b2735224e2c886f5035e066c46085430e822ca47d6947729a62d2c4498f7b11ba243448480c108e2243a449c1af03361bd4a3b94d31f5a2ca437487410a86230400e80170226228c4718f3f11261c5ca7c86970c3a237a451d4771696066c37a94d316521d043cb888b01da301a3cbc0bb11c91ab62a18597838e3ed22c8c8c10b221d047d68b2910d622f445f83a108e237fc1d488c48b2306bc7e0859121da13ac77a88ee8b2324a4474864106ce1e3c73087971dda1f544428e110e4624143248b2911d205fc1bf8011003a164400b8923273623f431d826727623d9c10980df057204cc040454f8a9e23a22b2c4151f95153e87688ee835f06bc2a788c6835f22842b281af0b2e459c45d45979142062448e85970d59225637c830915dd165e450856509ba0dec9a441af89ba062448e81af0b2e1ab4377809b0ace440a356c8cf28fe234a2b2d355114215942cb8f4d1175165e0e188ba8acb22842ad92b509e615940e085691142230446983770d5a165c45e46ad86ca37e22cbc89308f2312444a45659e3a22822a7c8a12a362ddc53281bf0a9e165c008801701260db40c485910b121ab4481915b072a084c2fe8b5922ee228c17c87ce8a9f299427588c116ee06fc48d8565104a165c2ae84f50ab6153c1c892c5117a4ad41e6816f1032122c462491b88f6346a356c6ad0b2f53c453281bf06da06241d08011003a4c8c06e88ab1236411426588b30b2e3074a1885111f064a5c18084b8a8633ca418584b48b2f0e841d285970b12191c2a2844ea6470e84008801d04ce46bc1aa932321e20a6414b863d01bd246ea78801114ca06fc1b68189003a0374455891b07424c8c8d7835521e2451a991c3a10022166c010932305be05941af8511097543c617f83010975246ea788a65037e2ddc008859b00421624151891b07222d6422f833b26460b7c102913096b3004400b80930b2216242fe82010f9e228a48dca65035a03a4a7881bf06da2ddc2ad83a1002200841ca90f122061bbc1a992b512362d6499181650975246e008801d01ba005c049891b04b12d66008858904023ee4255830c923713ac46083a127ea246c5ac8564a1e313ac46085290a8a15845acc8250ffe2d62532c36d07423d3426590f129e222cc53284b91e523e0c17d8392a1e30db47ab8b770022005c04985910b1243c41c983e7042617f445187cf05f245dc10050f19ed2294a5bbc18922de2dda481c59b0042240c37495069ddf11ec239889496ef3bbc4608011074a124c010801d111611eca1888c50d4643c4467882716ee1fdc45f80df02ce226ca5480bd093a1d0c60554318d2e0e8427884b30972226ca7e88be9ddf0db427588c107421ab4278889b0a623d5c445847b0aca209c3fb8efb1dde22ac9b894311e513bbea7888cf0a063bbc45f5431a2ee4dc4a1884b494cb0e840108a65096a0c241c94a659f063b041c948b3874200440108165264612e2356c18911361ab4459916f111522ce29888c108f6547a356c3a5092629945bb88cf0b36162435e889b0a622314008802102ce0dfc27588c1003a06fc70586ad111620a4459847b10663efc89488a306522c040f786d901ba02ec6214a65913614c446284eb1182004400e88bf08e6478c41388291066547c0df80df111602f458d861d1136231471c8fa5116614c41bf84eb1f7e44a44518329260e1b6453292cd119d547e1b6912906520e4aa8dd51b114153c62a394f0aa3b0ddc790551baa32234c44d8f15117554662ae9374aa2f13747904fe988f63fa27cdcf9b1fc55456184910eaa2715047bd8c48a78b13cc1d080110746005ca4193c508120714048489388ea11c4449491d8aaa0e9424985431239544611c82331779543e3388c4f02323662a86c6df0349542e0e79270aa130d943914b59917e2d6445e550785be0d62a82c5110a26430a777c3a10a8a3ca47779102aa0713a42969106aa03127464c54ff86c20e0aa7ec1511c6546e60a891b8a9ef13c444bc5470742004401094f7096912fe25f8896a9f7231435188ce9fb71a8c7ed54f7a9ee3ca2a7cc3a10022008437c8aef29ef1ae40b24c49874200441d2801d189153d66bb8d9104fa37c2a2fc0d928bd527631e949ca9e70704732541d8df243bc5774fdb8df63bec7ed4c498a821134a0e844e921f0e84435890f18914f161d083a309e64f12a0ec63d01b91e0e05d8782a047138c8114d1b88ee224a57dcd1b28391fce5a58afa87e71fcc1f94f499e9233f2a78c6e922053c6e1b28f1aa207156c0c49102a9df13ac36b54a5a94a20a2a13c24f284d) (ReplayFast.packedGroup 6 0x2dc5b38b15163e17fc5798b7b1642085c5a64b2185c212445a68b1900ae046404f828503ca26743cc879f07ce1dbc3b589af01de3b9c7574b1f816e2d9c1548b1f05f202dc5b382a516f22e1c18f8b60963f2bcc5bd4b15854a2d82579c0b716ce0a9405b8b6705522bca57fcb1915d62e4257cc21f04722d8a579cb6106362e1a575c119241d20d61428b4c8eab0954119899c8bff00c40178b1e8af3124426684c30af102de05b8b248af343ec1e08041081d02de05b827b014200bc2bc8b8d172a2e7409386030862031c3b686730eb22e442d186248af302dc0f6c671173902de05b8b7903da15e418082f904f6028412e849116c22e645cd8b7b043e1d545a38b9115fa17fc8ff8b8883db2d342bc81ed042e2d820f6c2e104f602840f68b808c6309ec05088348af32c9405b827b01420b840178b790af20be417e8b99169a2e6c92185b316b515e605b8b7905c218c455d827b01422e645bd8b4d24863b0c2bc4abb86022e6a318c1db04ba125424984910eaa1f145c885d9048616f42ff92910b422e2484086311cd11f1634b83148f6715ec13147558d9e2dea3a7c1b1039515fe0938b8c8afb088c5a940b784f6028405b857d169a2dec1838b250f662e6a176c7b10f8e0bb22bec27b01420b84018857d02862c922bec7c51e0a098a0f6c8350f3102de13d80a104ba075405c82e10a3e146c249849703da20d43cc8579157600bc0a1875505aa15fc2be8319062e098c3d8874f00a22d840ed85df0562084c05b82af004607d45a84abb83da0c6418b8b21055e2c9a41ac45704bd07b60f68b988f670bb43aac7550f66097a0f6c27b0142490c3d884570f760cc457581ed164915e6018822b03c907b63e3879d04f602840ea82e1005e050c16a8319062e15e42bf81ed0e9e014455d821510692aee74f8abb162a2d141568b5095d709ec050924308ae1eec1988b9104720b2255dc83504862d8241ad26f16c117fe74983a7017216f45b3851b0922143413d883508aa17fc5798aff08662be41008abb009212745754af981720a6a579c0b916ce09ec14d80b90a1a0e9c28d8455092208044ce8049046e2c8c70c8b828bff2d9c74981ef04f6124457c8b670b7a090c57e82150b6200cc1ce81d9092a124c57985d30b4217fc5b0812300aa4684a6587b0906b2d9c13d8e930b620e740ec84911ac620d40f78af315f312744db4af3848608545b3827b01422e6430492430f6e3dfc5758af305fe4e343418af89eff09ec0508b4716c120d65bd8e9316ce3dfc13d8fcb106a26727e5c23715f93dfe24e849116f62bf411b89a49d272d9c0ec927504ee3dfc6b18fcb2046028474987e108ae490c5cc5023885e2e327e5cf7f24ea2d9c41ac0a103b2358c13b85b1073a075424a8493164a2e6417f860916f2098c34187b1106a172c7554f7fa4ea09dc5b38f7f16f62c9417f8b79249e0c645b04f7f972a127405088470fc2115c9334f79807e092c0484f5588a642027a6ce8119a53d2e66982211d353c4e09a92f69deb0934a124eef899a130c2074eb3808243ea758c5a9043a173c2f64a63893a3a4c494847d14c539d61f180989ac7174c6b14e19893a10cc55d4bcf87de2f3a700c37706bd367e09182ca9ac7125424985b721b53536029811d00f535162488497007a059a6a0c03b0926125c05293a29a37130c9794d0d87560d5c2424807823e10b44034c9b8ba24914612c7290ca10a0e1418c9b187e09f46124c9b85060a2413d8d708507362c61482831ac92dd6287846685e33d2c5ba8c8705e2326a56fcacd07522b7a683c6ad03992d1e304924b1cea098a1a7c34f168d340e013812500f5201e59483eb1cd6201ca324c118292059a3a9c3e9118109fe3a9827f1a2209ec686427f850a09fc6b14c0d981a3042680c18921a533be29784eb2272412266acf1320913236351936a98930fbc1d64c1f8b461734311904b0bd92f5626e94628cd31bbc3344bcf805a507a5e5c02d2411246629a8918918300e44604b77804e497a281c5390a052d662779312965316b4a344af1850a5052572c52d204523be2da88ee94cb09f49244659838647720ccc38d03310bb6176927c8847108c32c4a4784a2513a494c5b11d65249601f91fa924700fc700491f852a457205ac0b526bd24765788010923714e4813491989ce3de2489c545272d243e0b9931a921b1574523490981b24dca482c0831efd0cde9be83369207150c9a848ff8a7e4d3247ec547266523be01c83ae91cb120489348df817a14e47768efb22aa063c2838151195123760bf938e918f00ec85148c18b6a416c0e848bf80920c140fe48bd808e0f242249191217d228e2d78e02913715149e14893991a367a113c2271126386411c8237179d224e1138bcb1a8208ec6a64227844e224c110822317bd224e1138bd5045235fa113c21f044e08945ec42338466224c66a821f044e3452119c89b29b208ac1198d449137340c68082391a0d224e10b821d29d9222e2ad852709a206da416c1dd0016007405784108ffb4b5c49f847f13bd1fce2d792208a0711d428147979d62522235fca890d462a122c8cf550a9f137479844bf8cda526a0d7c2bf1059004600888bb035e3d7444d4011835e004446390ed21fa234a00bc1ef20fd00462cd80110b12005c35f83a10d7a545437c4017a78a))))) (q (q (q (ReplayFast.packedGroup 6 0x4c4e1bf8341133a1ae436c8397055e3cf296fc24d250545c60ec917103fd013e3a1837f04ce013c8c587131242151c36c931325be307473b836b0ca94c4e3a1804f0cfd4b7e3a1804f0e26099c92293130cf54ad66bd8c2f051236d2027c74321e6189c319907322da07743a1933323160e2c374907504e24b7c94892d723f64ad433e82a3009e4cde16b8e9ca66741cc0ee9332a0e70e8c1d2907300214cce319874306823da469f87df23f617c433e53318cc217bc33e5323a1da25ba893c0a9224d4c6e69f85a0a6271d0c88b861703ba2d2c2d0936521e634fc7b452918dd24a42979c5f10b414b7e374830905f64a2296bc6e905b21ac4a288694a56b16848fd82bd0bb219f2948c30705f24a267c18714a4fb151c490525f83ba47ea92bd1fb0ced492668e8d6704f235ea922c67f0ba619ea69fc5470dca1abc38a48f79a7e09e46a142658c120992234c3a308d20042321c1df0c8623da8cac7431e1a424c31c9194a41333ac36b51fb8cce004494d404f8c4e1d0c33782bd026a04cc08380ff0022008c9e98bbb009d47b631d91aca3bb006c94451958a2a19ea8c8cd8f188609ec6ba51718be23f5a172cd7b19160b946bc515f82762dce155867a96d309ec6224b0796e62da413d8b06a2bb006400680e4a2a31244a534f3d9e7a3332208d089082144e6740924aa24f00ec0725103883a480a87dc5471e76538ca6450db8a8e12ea869c15913f142e6a718f289f5714c47d550b78c72038a75fc00d029a3afa6cec019001a0372145cd9d051630aa7d5cfab0329419601e8164a0b7171c8704f1984863c62825c03f03f9410622f825a980b04a408e8c0498a322bc143828518a11fbe2c187eea04f2bcca069150a0470c1c87b46cb893a28ca335c66b0d963b92388c6970e21405e00c91ec9f970d548b8835a9eff15249e54f5589d6425a7a3c2e108be02626bfc6e91e55348616c86949a2b348411882371a2934866bf822d1a411e9e2d587a69e0b0cb47ee4ecd904e503a761c16918220c3a750c32f17093a4e7038ed688cb133c2324e838a7a405a717caef1ca63b22680c37b1a01386618092de983f16b401983aa9753307c09081291751307e5d9811f18ad2e1619889a08f4701dc3d1924a970716a411a8e0296ff08a45b1c02726712d7602a882f07e200a476d4b5b84fa047453287c98f920b2a37ec5050a0e1bf421c4b57a3be2fca5a9c4e11d9a175a5a8c32d26492d262e78ea0968f13bc8d84b4583b6077415b4b23a8124b0a58fc00920c92c5e31e80d908a52bfe0ac89d495e7002c8204abb89d61a949d590969097400c33b88478b7616e47944835904a213a3a5c1cb19d11b462778ecc8c87007ca1a46238562356a2ffc6a51b7115fe2e191948afb07cc14b82990c86037a24dc2291b1109d61bb908a83cb05a485c41d7892a124492b40b78afa075c17080b70bfe09d40f2879b0f7a15fc165440d88662e2213ac0b71699075e05b8834818f015c99b40b78e9615f457980b716ce147c28e8491099a133c26180c703ae09dc5918e69164a2e442e18b21171208042f2803f15fa103415083ef06b22a9c24e8aba83af031c2be80b716ce26741488b95016e2d9c2be80c7133a0a443a58af303ae19dc59a83910685075e2be80c7133a07ec3a581d70922125413a41d796f6143428e80b716ce15f4063899d05221c6418086f515e61d2c05c851b09222e645928b9116f2307c31186d103ae0f8c4248e6f1cd611545c48847073a10cc24d83e91d161a144818e2f26622abc54b89eb07023d1a13ac6bd1095031e58f81f50afa2bcc05b8b6703ba124c24b8275015e008c02d80b90a3612442868f55018d09d658f8b2303ea07dc3a5857d15e602dc5b381dd092a124c24b84cd099e134457f8b1716f608fc2f2806d0b4209d40114b279d060b2a58bc24104962e1458b8b7f16ba173408c928e95ff0ca458f8b2303de1d2c05b8b6709220cc44d786d907262c9c1208aff16c12c9e150825896470a245ca4b1f83ee1d2c57980b716ce125424884cd099e2c842f2823f163e1af43848b9c963f1d2c425cb9116f61b3c5cd474b817214343a5851b164611542be884b049e2e545c484331345212e05c874b164615f457980c7972a2bf45cc8b890512048c01385ad08662c7c424884b0ebe1dac063800500ed1d2e2be80b716ce077405c851b092a124c286861116420a44a2a85f127a639a42278afd17122e341f5842f154515f605b8b67042a1d2c1108b450afa0a44593457d968a1d2c10b857d0cea2d5a5a2c74b042e2d343a5821f03a62bcc05c8b2516f62e545cc82f9060e18042e88b2316f22e6c5c486830b5612741ce881d0fd2211a593d15f15f91d2e3a58b60963f180421986248e971d2c58f85d9169a08bc5c84b1f8e960854109805f169a08b457e474b842a2c7c9348afd164e02dc5b38b1f16422c9411b802f01722e545cd8b7b05f20a8c5918b7916322e240eb8143013e014c1ce849d0e961f844234b27860e2bf411b8b7a9647146c248850d1ea92c860ee8495092618442e185a0963f176458f823b17212c7e57e8583042a02dc5b381dd0926125c01f805f16920802579c0b716ce0aac579457d842e15f258ac22324712bce58f85ff15e62c545a6827705c2085c0f2879b0f7a2c6408c82ca962b02dc58a8b6695e7) (ReplayFast.packedGroup 6 0x23d604192fa91e715047c7488f83b2076c8eb840b0f9e223c479848311e932c62ad82df27c61a4ca5a4bfb98ba0bd462a465f8cbe41ba5dec04528491f263e4912095ff2bfc4bb4b4b8abe462409f4aa7820a0ddc44bc667233d210e3748e008e2f0cfc12946438a260d72255cd311b1e0a1462143498922466c9b14261a6be34aa09ccb3f0569013e2c394d080430084027863b0e861c4c421913d0dd224841ae85471cb500863a18261004204e402284ab103e080419d839b026e0d22255d2e9227e1c4a1a4c67f0cfa44bc19d929522b506ce48f833b225d04e60d984ab0e860984010813921260d2433e88970e2e1f3a1a4c4ab0366098401081390e860d2444b8bbd009e343c319861d23ce02e4849867d0c86328c0e28b4b23ba199c94d8d3f0792102c5518aa9154a2c6c5534897826e328a3aac223029912ae027874304c2424c01081390692479c687863303661d541bf8115112e2f0411d8bfb1a0a3aa43a1867d055e22f439c8f571a4e102c2554bfb84763a544174897a3ce0dfc08a813702620e5c33e8c5d055e34148c2814c8eab0f8c83c8d2907d234aa0d9c04f0e86098401081390692343c31991e7212606cc13c875507c641e46b583e91ad91d563a18261004204e41a481b304f2013c8f38d0f0eaa19f444b88f71d520abc1cb813714e722f42054897845e16a408a8eb110763a0491c8c6302622f4c01585dc8eab09840278743004204e41a491e7036608bc13c85a91a1e18cc849811520f235ac01c867d0eaa23dc2ee8eb117a620ec0988e812472318a3aac2af0e723d5c6b484ab955a0da453941b3809e1d0c130802102720d242558bd70056479c0d985a91a1e18cc84981150cfa190c2ee88f70e2f177c10987078012004c072464387c60fc41f790791b25177602a85cf1f9912ae3a1804f23ce06cc6878633212604dc09883970cfa0abc47b8cbb0b52319c9af8e6307c60fa483c8d848367087411a81b311ed0d264ce83490956366c10e82351a8e06ce0d98bda895708bc116821717f606cc6ae43499a76346411d8223178e342c0d9c13706920e5a0a6ce95247104e63a1826102720f9c69f833b08be00848498f37286a457416f4139999a0e52010c261009e1d0c09c9147004232c469f814d260a1d5419d845f0c862bcc89886b50956225c0d98707234e177433b81450bbe462412b41b38e8604e40279147004209846588d3f029a4c143aa845f173e44c425588970d6a0cec57986430a8e124484987170c4e38fc3ef8427204e149c004800d0112095c76c817b037e06cc1cb45dd8e0e469c33b85dd0bb63f623aac74304c204e40279147029a32c469f8341133a207c3aa87cf1e7a0e2c09a82b48eab076c8fd867c829b0e541a487548043013c09c91470e8609846588d3f20ea00840a68395199a439c93d4ccd84aa0d26157867c829b0e2ca04943505be05349f340218e8604e4027914704c2424c6928cb120ea190c69f85470c4e18cc1cd839728120d04a1a902f05be0d2400c800d00421ba49db8e3f084e346a658c37f0db20e6c1f3899d196233f41178ccc9a4b013c09c914704c21d0c33b871324fa0dfc36c839b07ce4c4a455c4c70992179209cc1391cee013c751446986ba148c2348ea4827304e43a1826121261c4c455804d217e3cec047918306764ef409d48ab8e861c4c31981d904c2013c1bf88ab26320c141cd867d1a4a34fc8fd4d258db22da4a118d8095ef1ba41ae48ab8e8604e486d83e721e5157e1d2846882731d0ca67881f0402012401f80091cd20984849804f06fe04542af82130b9604e445587431b2122ae57b827b1ade2f4c4558d6a95ef2e9461c8c3d11570fbc2d3823b0bda3a9c167413986fe04e41cd8e2b0db104e61bf830721b61b6409c83968abf1d0c13094cf103e0804024803f1cd20dfc455899d044e0c1c86d86d90abe33f2455c743009e04545b48c2b1b0a2f5c6a18d8907de2dfa130c04f0e86098493a8d2511564b3496f838b02760a0c6af8af69ac32da46c84d5f848634f25b4cb691aed22ae3a182611a4a076488b837f0db2151c69f88ab232a357c0ff91710be21f7c38b4d5f9abe076488b8f631c56058c7eb85f10401357e2a3824d299e22fc73483070975349693a839b25be0502130c04f0e864a148a38d25133a4d446928261009e4a148a3874306fe0e2c36c83410d721c4c33782b7057634f62ec906a9a4b09840279285228e1d0c88b83e70676091c1288d3f02820e2c3218be3a3f60ada130c04f250a451c3a1837f022a0e6c36c88ab0a8e34fc10c899d232e04d4927837f1b220b443dd845718fa35dc7658a6504c235843378d5e843334945f1924f0432360410b8d4e8433086469e4d259a4a346411b821f178e493c6855285809e1d0c1bf928507362d2c09b93390db2151c69f9197133a43165f18d251a3208dc5e34be3a18a2f8c1158bdaa18b08c48625197a22e17c412981db0fbe465a9afcd6d04f2361a942c04f0e864ce4942534d994e4cfe65e827919814ce66bb933f1b214a1699c866f0c4e18e43a1837f269a26749428d3f0db24d4679e924f26ed4a163a193390c72189c337934d23ba26749a49117009e16842ec92851e794d369a48743222e0f9c2f88d3f23ba16829a4c3a3074a119c0085339809e1d0c3898d0f0cf64c4c999d27d07cd)) (q (ReplayFast.packedGroup 6 0x38447c98f6f82a21f6425e8ec910663dba8d2cf3b28391cbe1be8665234a52ac397536b8a7e12442aa852725a702d41ad4f17a0364b4a76fc63d04ce45dc380829919530bfc76449a582c6226a44bc111112d23ce29e817f06ce3c5c36f86971d92054476f41018a7e124420e88f30202062c4d293a71d49247629e8eed1df652b465447d18cca0de45a286c90cd6247437785451d521f4433c88471ee540de20a9036a6bf058c79748798b12166c43c52f3a716230c2fb92f28dc71cd4371535187621142989cfd7120542c68588ea511e546161339184a06f11c481b443b8c3e03049d6914d0a0a10ea8b9c35522e60d6a97ed48d13994b4e0c483772716422a818ce4120614b4625b80f91f2d4b36026840a93bb151408180f906ee157c8228e1302f24b24011887b13b94b260ed81dd0569185608a8c9505861852956c54127a14a46008918ea3b72eec8ed528586ce05fc36f93f6a4fb11ec6be4b5f8a2614945af51158c763d9a7e3c0ff231e4acc0fc90aa9c4318f47104879a3f60e9488a8010870b0d947e38879070949ee05e8f87031d4996325864d0f593fa64a189f31fd226f291cc26703f20a62904c67327a927e61bb917703be27e28edc3a91bb9388e7118f6c9f1f07bc855461586ca18541c28f8f10f31f542838878a34f03a4a7251a3822248028cfc6dd1c4f06241bb8e26a257076c0ec8252894744ac2514e5d8aa23f440b98e5c93f3099c0c4810306ee465c70982b506b60aec0bc89f90bbe390278dc99713363c6c4cc5197831254728cac5fb0cfd3df639d8e1e8c273bb437783790cd63df413391c905b20d6c0be81950172184c14b866d03de46169da92daa307374c1c08dba9fef15047fb51719c260b7a25fc37d097e43040088410897f0df425f811109ba06ea798cc8519ba12746734731a2e23cc2397c7310e5e1374a1f517186f61374822435f86f606241af51698076515c06f50e785322ef414d4f1f85324c9c14d466d8cda004478f4da1863a206218fcda11a960c7c6d64f419af6360c18d8d429ca3147c0da4c478c8224b24fcd2b30c2527d6a4689c8932b18dc2fb867e906b1bd4a3b8c948e2320d49aa87108d5b1d0435647118e22445c7ae8994936f10a48ef4711a22e20d44fa8fad1faa45a449e89f906ee51ec4db82c30dd21d041988365188e394431c871095bb1d047a049f593ea445a4fbc63d0cf127d64fc947f13ed20d688b883513ea213c41887dd10a227e241ac32f26ea0cbc8738add132a1904730883513e9439e88b90e71f8226541978cef13ed445e19789d4a1cf0cbc0e580811329380604680871afd33be0cd81c70345301e11d8fb6938f13b47824465a3b60a62197c97f08ca0cbc0e189c6974f18dc2fa867e938f459c232432f88ca1d1c1978667221619ec88885b706d633bc96d91f3273d0cbe19785110a26430c677432f88ca1d1c7b6832f13ca271c49e80bd06d647cc9908099174e301c05291a3022533be19789e5138e24f405e84650e8e4762603c4650e8e3db419789e5127a02f41b58c0704ce47cc15d82b52642026459f8ba718570024a574c0781c627b66038c2b0242313a4e3c46511cb1d1c0e291648acb424c233446592fe0cbc232856508ca00848c648c5817a23922b2c0210e860db41bf918b28f63f2407186d907ce47bc94894ce88cb11944e389f488cb3804197854b13ca27d44fb846513f223141b691c9031214ec8b7893d0902503c4138cef0fee41bc32489b728b6099c16b82bb022242244f681f90ac9351e133855b208a0aec15a84cb09ba19846a3945c9c0327dc7008994a12714842918358a0df3bec77694b69f930dc47c8432fa0de4564214832f1f9225fc83787471c3e1324964916d212627da865c5210a46430a849cfeb13f141be214832f13e941ae39e8ce8a04f47ec15d4fcd9b220e3c6c14fc993ea070c4ca4f8f81760b0c7e34f638a2214842274f25855604ea66dc39119b53b9e10c823281f30344210818d01f24f82753c11100220ddc75391c921113aa631494729d4f18f4751c0db25a13a1e31c85491ed651ac2264e63a8be20e44844e3f839a33a26c9c64925b511be23780109ad30b041998d7a865f27946b4832f1b25388606c8f669a4b073c67449dd820604ec4d2c0d11f91230e12c926504ad1e3e133904505760ad40bc8b3e89d311bc26d9044865f15744fb88c3065e13a49ba89f88f1b099ca4f44e99a4a2752197c97f13aa14c42ae81cb132a19041b1817f0f1a3b9c3c78e61065e3bb441289a5032a4ffc9fe80b909d2049c4ee932b1279230e4fb897f0a622314461855d1c0226540c4836d0bae4e0441288271e223bb477d916f21fa24f44fc90490c9238844db80bb1dc2063c34b81511c7e0f9c188831505ae07d484482752752406a71fc9a525fa0b046bd8e2ba90a3642710c36d0312516c31e8f6727624b6c16b80db01a64ab403482749c033fac9694d939ad2271e4e38abb13ed35a64f28d6913aa15242ae8639148638742eb89f90d2e0cc41b292089ad345b44f24d5d8176063a232c73d0dde11922b8c1c10ae2144c2b984cb21952006333910a8f271e4c40044658312156c1bd8f2508ca38826a3ceab276134ee1bf93749a4b0d94a404c478dea51dc3a08c9501c602ec6234d1b9ce250c2666ce871db21b3265dc53f1ef5) (q (ReplayFast.packedGroup 6 0x4ec436488a11d551a161bf8b8310551816033837f039e18141bf833119b11816033837f0e920dfc9ba81a1932e266455d898a80b3122c1b3817f0662385448793f7034218143428058877714dc29d89e4873f0b0c0d040679eba019c1dd839f1f5a263a033c3e300ce1c441cf87411c96476c4c883bb873e3f5472583ba9c9b37fc8488c4e87770e7c37a9477192a33ec1dd4e4b873e38463a08f0e87771d0478791d8873f3d741dd40599c2a31242e887911066139c36b86db1cba1a9c111839f00b24e343d58208877738444cc8ba10775219e1068be28777384443389410776467ca3e4e11a8fe219a6a3c649076d219e7ae935510ce250c5d0899a90cf3d749aa899b1a8e27fc29b84e70d460cc499e885f10ce3bec3ee86fb25761b7471389bc9a8f019c3884d219daa0d6a033cff100cd33368338b5898930da487246518ba2194260fd3491de52f562c1914297070dfc7504807805a201a5bec13321452d562d38c48968f13445ea4b298452491a43cc3a310f10d7e377835e95e300ac5c14a7d8866307a51ec6f11a41231e09888c683af16fc0eb496b86024bba493c02d165124760e2915891e716a457848ef865e28f246fd12b2921237628693de8f0f14e43c348b3a3923caa02bc05727f1226e29a8fbc912f16a491647d988e244923ebc1dd292d1b3629e88dc8c2b0d9494643e18a7e13bc14f829901524e22084c37f067e0cc4668406780ce3992080ce072711019e080935513fe019c4cc833106ce4ae47268f6f0705019e080935513fe019c0e0894106ee0eec76f810887770d9419890830c290406033935502010ee6720929b16a90ede8bb826705ae3f1c15d435783163a948c7820b057904261bb8189112e4dac37880110a7e13bc248917704ce077c16b8d47021242249c491d3052d0c7e2f88678820351fc0808f5d133504060e0810128fe27ac4a188df0fae0cc446888d3128614fc277849107060e2495d8361058a26f44d5917705b23e3c6a380a527110406a3f81c112860cc429e83771dbe26f495d80bb0fae24747768507271d019e033831f26aa272c4cc8f9313fd019e0e0831f00ce4d544f4894113fe0d941ab81011e061f5c28394d6863f4d541db831f07721a9444d43b9a6aa0edc18f83b902a229f41b0837f067e071c43580671d060eec42f86d50bce36e419f84ef0aaa124485684b1262e3e8c205931d28ba04d409b8233057a268c3388926877346d49aa83b7063e0dfc0e3886b0a7e13bc8e888b30aaa3b243688697262e1bc43ec836107760ee41ac818d03163a9475a918f261e02148b0806927410eee47784ed1f364bf44cd43b7866214fc4798b4726aa019c0e083bb02a22df435286cd06c22bbc1f083b702ee012c27791b3163e06248e888b30aaa12441bf833f06b21bcc3788e4123f64f4c76c83d7081e4b6c048820504a9226e7a189cc8d9b0e0c44d87d51dda3c440c7901913d602f44b543e18a7e0eec4798aef00ce394c2c38583168e05dc58f93550d9a392c1f08c3386ee225a5bec53f11e613bc03381c107762bcc9c4815126aa3a0c3eb838906fe0cfc6198dc3024e3d0c4a148f3877605440e0806726aa1a5c479833527ae4f6493d893291e74d541dd92f9215a019c29f84ef23a222cc0a886971d06217c36a85e711360d842588af3031214fc277855506fe0cfc36b84ed11de38d42138f512006171c33c840b163e070429f84ef10f60244832903b1c2523be7a189e2913721f43eb9376877706240e080670a7e4d5476486d10d2e1bc4346833107760d841ac43bb870614f43ea87d71e223bb477d90190df627ac283915512850d5e19a89ca863f0cd49eb88f31315040670889ca80cf10a42ae849906fe019c0e3811502020f8c76e83b106ae12ca080c37f11de13bc459853f23a204049aa83310776054418f8ccc87770cc41bf88ef26aa019c0e38ec90d2e4c9443387dd29fe42f2033c0671dba0544259818911de4d548da889b063f0d841dd406783120dfc27788b30a7e474408093550aaa124419f91b506620c7c033489ba7060d621ddc3311c9a27fa033c331236a23bc9aa818909de14fc8e888b30aaa1be4764889b20120eec34b90ad25f24c5c9b9901b0046392c03381bd06c22df4992c6d7239f13b44f048ef86fe13bc459853f23a20404214855d09324c941f18edd076212cc9be81c7022a0d5e8e78337068a4c7468e8db11b5e12241ab88eea6fb06241bf84ef116614fc8e88101264a12cc9c191b528f104062ab8525031204040e35325866246d41bf833f09de14fc9aa855509224c940c4938b063f0ddc1ac937d0de22d1c0bb831ea7174c948da84ef0a7e474445985550df23b2444d9009077642b497c938326e63c5a64dc45919354c96198935506fe4c940a88a7d06c2333253ec53d07061f643ea87d70d4a3c447769019032605fc53e4ccda36a0cfc29f84ef0aaa12449be8b47031605141ac86f1063f333418f537d8a7e13bc258938306b2148ca06919b089d4c961bf81c706624d5476486970fb20d8485ecec9270646d499283588fb30e0c3ea87d91cc23c44419901926f642f44cd532589de226c29f91d111663a947649317215a1be41dd84ef113646d419f855509223884489929d264a267ca2e85fd04654dde1c1901927ad4dce0c684211ea13e4e1b3833529d6) (ReplayFast.packedGroup 6 0x40fc06e41e5807641f20c9c2211a1504260c981091391064e0c981e50042064c0f2810909f20c92281c587297913e64fd868506d23d5c4cb4193832609dc27c80e3021224fc05d81e50f22042427c89e713920794192819313f624fc36f914d10ea1fec28189ef102a21b478880bb20923e94324832f229a21d43c4861f0a7610ec9d6818f074e1bf40a887fd213213c428784b489f3042449f84f913f645b40f244f9864a064c05d8109139207943528fe310ea20547d2832f0d4a3f8c43a8789031e054476e89c713bd07963e88109864a064c08484f90a861d140f286fb1186270c1978f6d23b6270237dc74510d6216a0f2c7450df6230c0f246fb8e8a1bec0f244f989f205fc42889cb0dbe1e049d689c28f031bec19786a30f012146428832f02d21b043a388d090a3214413b8cbb01c633ec3a38c4490a305fc37d8ac289f321443a284f9097a262a27cc4f910a1230e3a28277197633ec8ec44f98e8a07943a2827709de32ec7a9892d017613e48ec485194f60cbc46188510d8205a41978747290623444e589c31382246c7f38c8c91a3056482f8c9e90a3214419748c38386262c80f899890a313e48ac84e10386262c88989988df713bc27c4109864a042437d8ff100b227540bf80591bfa26fa171cd2f05c6369a366cf870d991bee02c89f9137d0426192810903251b4602c80bb018225b2084c059131a26fc08486e113a9042636884ef1f6207043a08059126a02ec277855504ee1ba40848c448da301644df89d90a7a1b7c34286a50df60d8443a8789102a3e944ea8e650a7e01644ec853d038224d405d938f031e05f40a88ec921ea1b42192c32513f91e463a18c44864b273446883250e8a524c0f24325939a23444ff86a514f61b0486981690e8e327a134c96b236504e613481390575064e3c88193064a214455e8ab706d20cb44fa912d118527d66688dbb071e36b2428c79103260c944e489fd065a243c169945a8f231f440c9c83503250406248810083270c940c98a8e8f034b547f1419383263fac4e5419390a2064c3c0832f0d8205a47b24781997627d44a0419382fe37f40c9832e89f31d1c70f419382fe3fac0b98369065a537c3c89051121e385c4f488330f0213e40c98fa702a2425c76e91ce951f27345478324958737f41974a8f90a21b84546c32f14f71d1c435485190a201645608feb1585214602c8851135d261e7f589d890a30cb446889871892214470a49f980b227644fac3690d09261e1b080590d0a2762468c05913b5230e66d8dd291433904690482b8e8e3db23e6c36d29710c961928835132e51ec4dc472d83163b0225ec1c319d10c9619289b9064a26ec02c89af137a26244d681c3138e3bfa192c72d04ce1f441b5835505a620ac53d8a8d151e1a94782832d1fc612f443687cd1e220c948248851840e364a415c26706d60d548d78b6521960624713949913fa27ec4e486f116a63c123e8c05913ad1cb6133872d21960dac8d783550fa2262c8da86e1065d1f460e1900519611cb602c898d17420ddc0c4893500b2276429e89db137e3c1437086a509da275477089cf0a7e46d443a83590f12148437886d102a2063c29f8059017202f49d289d08e47509c5f941e583ca0cba38ec53d1df11b86196900e8d0b14f49454641985e35ec1428d1c8c2705dc0c28f20873f07bc12b438596be38a21c1c63b1c390c9e5eb811718cd09d60c48274835f09dc13c827b194e438c60941a18d9e3622084c0e30a8a1cb2033d0bf053d0166033837f034204240e5805928163c544cb405983420dfc0338109039606bc04080591312266c42788310fba20a4419882706620e0c1b08f611332427c8378fe5099226443e88710835f019c1bf810903960684040899682130dfc033919702de0ddc0d0810302120cc41b288510faa1f3478883270e46081c32482bc82130e140d0806706fe0624084810306ee465c70984cb02de05e49ba884f105220cc41287cd104e06bc27581a111a623444d58331267a1b6c34b85e7073e1ba43098d7f06b2022416990c71185184e4e68f8d0e22151c8d8439f8662234446981a100ce27fc342906f1fca27ac9688710870b01640338d3b137906860d08f1500ce01644dc893f01760b0c1988f3909f20e120d0c1a1073e213c41288311cc21f7462380590662190495d8988873f016403389b9127e0e7c4cb41a18342019c1bf81cf24e203a4088937500b23fa20d0c06702130dfc9ba89fc80b3068413b806706fe184c0e5805909d6213c41288291e2220cc38e88a10dea0204084889d113e20ac31d83651e124cf47db82150e461b8434b85e71d160d0c66b48a180b2213c4128e6109d6019c1bf861303960684623871d0212228410a8339058a0d0c65f48a1a43e20ae4c3863b27610426033837f0396042238ec4eb0e3a019c90f8f1a80b3019c30981a1132e4a144fd86e90c76019c94289fb13ea016479687108c27068438e806706fe51ec133919706ee1d24309884f104a3c4467481ad05761924a84461380ce51fc4fd41a19eba0684a3d8fc1133518160b18545277106860d086051056019c3c68997133214bc4278613104d20ae033837f1336234c4fc41a180ce0dfc0d093750d0b27344ff8abb13f91816033837f039e1814674874900ce0dfc0e7837923921a1484f93750cd6)))) (q (q (ReplayFast.packedGroup 6 0xf8c66ccd4d1009335e5f98df11b2234cc143822d0fe61e7c3f480e3053202a406f80471bba249c6f3446988d2356a65fc5a90b9e3ac441d883d1d021e6c10480011c0521461498d7704ee47e46ee8851196319bc6f9485199620f8c65f821710a132fe89988c10f3612047674cb18076327c10a8217012a017c6ad4c9fa2661e64740845728863b2c6ad8c7d04924a8a623c02d0b4e35347048b0e974f0f8c116802b0cde17ec6f9899d052635dc90a82cb000a48c25d0c42d11812e0e73889531bba00b490589268e53173c2f688232889194666987290ca12c2e5858de696bb0a8c6ad4b57823a0b2a2bdcdf11bce249c6ee94490cfd15de16587bf0f7620fc22b82630aee15ec2f6465f804e1dac3b0865f01852a3e0138a8f269635321fccd91188a379c0938b5704ee358493a8deb0cfa0fe4155809f18f92d5e217812700662d4c06685770b4e1d946f5845728aa481c6bb4a7d813e29f25a9c033024e10bc86880cc94fb046c1fc40cb8066032c1d548fb80aa188e3118c7c88670f8c5f98123086637c42e181d900660e9c6f3840b085e03343b487651cd6115c1d585770b6237d49038d770c220a4432385ef0bf623ec9b291f4886700cc144843314fa39b40664ac3988a364409180331a6647bc11681d1285a1e7c002924c94970aac6f947c98066157c3e487690eca39ac22b8a4b1bd6169c1f483aa949719bca2a8df3145f35dc050924291d334cc0e888f311d11f26093855f0199197e0028d0289130d9c6e94469854631f21fcc3e9085e169c911425f8f92097c52a84891b2211a41fc808f1442197c48f8d33045e23a610b8deb10a3493c6ad465f9bce37c433f842d23f237721fcc7c908d23644244825f11ce23a45f983f90cbe17ec7d1867d0792170402388bd0c160f5c1ec85a11c823a9469f864705264acc16e835c8cbf288448f822d1a650fe65f984691bce3644244825f14aa37c48ca867f0cf610b45108ddd045a088411b804707fe0fe46998d5b1b7650ac0f482af05f20d52234c48904be239c52a88e90f92292c51781310076379c958865f10a242fc6ee83e91bd616dc3378e4108da307c030915d05263aac16e846890a3379c6f8867f085a214255ec5c120f128be5f9848904be292c6f3895387e20fac6f58851a8923772402cc7d0c6304cc674448984be29543e48c45091218c40478085144236446f3842f1bba47e46f5867d04462cfc6ad4631988a097c52a87c9022a379c09d842f1bba18c45178d6123de254c84090751e7518c65618bf289133114244825f14aa379c2afc431085e37c4a608ddc8913097c5258bf310a228bc8f78e711bba09961f58de684bf1f2408a886b1bce097c7b69153091204dc0998d9117e631f4029855f1e6a32743188d77235e09946f982af1ab608845ae8b5b1bd619bc6f846318f92097c8a98489026e2fcc2af8d91015207a40728d33008e08b47d189708abf097c3e49153091204cc2af813717e636447b685110a264a4c279886b174e03540678e89254e37747d1840b07ae3ad41338b571c860b5c87344898f92097c8a981c507c6379c4358115188a18c40478135157a364463e84891476286c04f8805057e1d9c0644631988a1f2412f8fad022a2fcc01388511b2204ec4a98d7716d2028406186310ec9254e155867b0cfa09cc2db864690a32d4c622425f8f92254c5f98a7f10d6254c5f990351bba379c6228851148a0fa46f5825f145249d48f7425f8f9221ac4a98bf3206a3774622803304bd254e6f3886b12a631148488ddd16cb0fac4bc4b579bce0fac016811504ee0a4c14a8d771a6608b45c1942d18fa001402a8133242a356c7da8df3055e46ba53fc13719d1097e08a825e92a721444bd47c99b221f245b2895091a3083431b8e408f9336444a987c901c631145d0894d128e35848f78289007e37c4a0086110b86191c7d690a520ea252c5ab8ddc8f93254c6c88277174225343e48f6d0a7e379c5d38abd188a477c01d8a7f18fa388c7448d77129e37748908459085a115c6f98df10f7619bc14a88d105952af655e842f1be23acc6ee47c9974209dc4a98d91188e31148ef803b22d231f406f821504da1f246bb4c47974221444a64ba19b222d963fe8de692a736445f9895301c63114091894d128e35848f782891be2170c30886471f5a21424a9cd9116a631145b294771eda14fc6f387fd129a254c49e8a7f235e0d849aa925b12a929fe136829301be37c40238a7e9707353493b912096cb36444358de721221ff46ee894d12962d5e1d4893c96a72fcc6c881231587009c12fc27704ce35dc050825f1ce6030a55ec4311bcd214643588511bcd2ade1558c7c951f027c08b80c294ff10b46ee49f99e7637724fac08f1f4617ec86c432389ca0c8a428c431085e214244dc61f1135277e24e9320938f483c6ad40e184ee03824b6d02b020e199c236891b8a1e131c2b548ef926a273c03a89a08ffb049c09081290ff923466f5822f1a651c8e1118217044237ac3918d32918724fc03a89de90b71a8c47748519be20f046ee48178a7231a23fecc7d16ae31123fdc6df1fb514ee02c853b0a7a2b523c5ca7f1501065e29b8f81102e20443c58873032e141c88f47d18d4627523c8c165281a4c0a3c0d4c519c51bee1b590928d0b072427cccc118260a1465343258076) (ReplayFast.packedGroup 6 0x1da43a88457184635dc90682a51ab608849208ab6818737c404e8bf31b22030c13b94f51bce03ec15282a91ab6057c6f5882f24522ca20afcdd302be356a07dcbf31bce04a401784291be6180407d8e69042a074c6f585a307e22c3c41d88411d022024669946508d1074e10a812925be090c6ad8cd30ca23a0422c87bb18fa0b3c153918282bf4b7c18d8dba81f737742d68bf3005e10a407d8deb047650cca01815ba7822c3a07dc601005a16b41ce802f085216f494190e104860b846ad81d319a617443d287ab0f5a20dc3bd87e30fa618841d583af0c9e1bd434f83ed093214d46fa84a3262a056c6d540c39be2030c33d867f013a2fcc6c885bd25064b7c8708215020a03ec6bb8b5b056631f2061cd9117e6379c0948df1013a00bc06c828f1aee19ec33f80c318fa014c53280a316b61ed422b82210ee61eec3328d5b01de0b344aa82af0911030e04e8bf31b220ac46ad8221128a093415980c2820b36448c18395135d03ee1549487230626ba061cd9123060e544a4409d97e6364401784291a6600ac116809d018631148f78123019a1dac3e08d9e81873644699822d005610a42248de71bba04a42da83eb11820eac99c87eb0ec6353403d8c7d00aa2d7204ecd911be234cc1438bf3005608b4451879b0f7a2c2a017c105013a097c6c880fb0b8600fc2198de70ffa157c0178201011e2534239867d0cce253a017c0fb0af6041404e855f07c60fe46ee9081093231146c884331bd6379c3fe803f0b8609dc1488d77014215dc10a823927de36ec170931f05f232746d5802f0286030c3be815e8abf15ec6228de7086637ac07d81051ce2157c6ee83e9148915ee21980fb020a027414a891f0af6023c071443381f63644082809d24ea47e413b82951bba31146f383f907c61f2207dcd91020a02746998de701f631148f78031086637748fc94c11bd60f8c479822f24361e7c3d08df30ed6208c7578eb10c4510ce69980310ffa041421780cd0ed21e7447440fb9b22379c3fe8d33020a027412f91df007631f42198deb0b5208bc2bd83e30b66038c072808f01f6254a2d9c277052635dc05182cb0f7e1eec41f84570f6617b22bdcde71bd6041404e825f298237741f48a4522222432219c1051bce34cc6c8809d04be29fc42880e2820b2fcc04e825f1b2204142bd8c451bce1fa42198deb081608ec1d0908109e23bf420783d7100a197c2d9861116d120163f483e3024609dc402443397e604142bd8c451bce1fa404e85c303b23644446813b11c619bc9a4843316d2184432385fb0bde4f4c7eb865d054e0b649b292888867379c6c888e317e604142bd8c450fd210cc8fe8ddc91c72fcc082857b188a36440918027013a09dc14880c31aee1d940508457248632c2446cde70fd23644091809d0b86076412f894d111a10bc2398ddd129e420402683ff084617ec33793d32602251410090990d6608dc148850f084a36ec60d8f2e8fd339c46ee842f07d62912061c2770522030c0508d768af704146c88bf3013a07a414a8045123e35dc8b1902d18fa1fa46f3857b081622f484083d70cbe182c33e465f8b86076498d86468b6728a42398a2a8af719bc1218df31ab6182422c8650820b36445f9809d173a2e7c699822d0af6045408283e31bce238c62291ef1586197c6ee879f074217044799219170237ac2d982e107fe37d471e8c9d286a0bbc0ef868d1b76400436185d5095a168416f818b1cfd238e5f9857b020a0f8c6998d91129637ac205804711c609dc7ad933891c708b401588e315e1252e6f38d911a6608b404e825f129609dc99c91dd22ba1c1c8b180a90046011c7d1880f12a7286c2398a1c929704545d38d3291c71e7c3b08cd8820b15ec08a8bf31b2234cc1168de70fd231148f7813b020a37ac1f888f30cbe1e7a082d1ef188a04546c88d33045a0414402c65f0f820b2a082c09d0b6e0454116802b04be11f423b83eb11c2238c50d80cd145229446ee87690ed618ac31d81050be2394c3ce87c121d2295c5048c9d289a0b447808a588fd3379c5f9895304be2914486852d09d630cc87c8a07220e293a2bdcbf31b2234cc116857b188a47bc09189450fd20f8c6f3865f0f3e23cc2fd8dea8fd3097c4a6894b08fa379a2bdcd331b222fcc04e825f01c609dc2bd8de70ffa2534239894f07aa2e9c539457b9b222fcc6f387fd12a6252a04ec09d188a37c412f8d910512379c218867b0cfe15ec8fc8ddd0b5a2d4c23b866714a115ee04e8c451be236441448de7086228a414f867f0b7a19ec2bd811517e604ec01382b1019a356c3b482211cd6286c49381f10bf60f146ee457b9b2202746228df11bce1ff4218894c85db0a9433b409d813a29fc04e91df0076364412f80df0156379c3fe894d08e640a44a7409d9b2237c45f9857b03d201146bb94f5013a0bb46f5823b16b62012176cdf11b222fcc2bd81e91aee01142de87e9042a088411b94251ab636ec18382f9263e37d46d58c9d19ae31f41768a6499af0ac433d47e99be236445f9857b03d235dca7a8045013a379c08a8b5b18fa19ec1588d5b00aa2e0c16583e30f7e1eec3af845700f6000c933409d84be157406f809d014a31f408e805314ca1ed422b87730f7603bc0cd82cd06fe38fa2bdcbf31b2237c4699802b045a0a1c3f9879f0fd21d8466b8d910af6)) (q (ReplayFast.packedGroup 6 0x3f12193c621064d1f2609b90b28f6b3a5466947b38b462ca4301904c8e4701146ce81651225197e054828f223918962d6842d0c4915ee214920c89731a7c6c344898af63302001c0031ab5101608e921280bb01744384003800619fa062ce7d1629000e6c88df10002016420284b900062fcc33d85d32876379c6ee842d03a631f42448df11b2212e46f385d328763774062803f25ed03164ce8df11a660a7c5d083e32545000e25c899d00aa16ac6f98de702520b443df87bb0f3a1d7c22b87f31a66197c1f180c500f63114001828f24ce35da25cc27705120a1c62292831a6510166c88001042e088410f87231a662fcc6dd83050b7a248c64e8df5248a50ec2fe8ddd080a127425c87108f5b39f441747a5826e338a3cfc27701b91df628994e8843712dc10d8d12804f0154013477b9e620cba112cc21185e08945d2477390721ae4840466d8a223a322cdcaff137d0e96289908e8747166c1d2866d07451db61f88aa9154a11ec4ac476b8ed6375c1f88be68ed70fa41f58bea8ed311fc2408aa88437086c5eb4327864e30a238dc241047e1c6a34fc11f18cd188e34f86228ecf216c52043f983b20fe2390c55b0e411d9680d81bc8ea70f9c19d89128e53180c2d187288e374a541ca469f8252048c61d465f8ba616f42fe465198ba31b41748c5486330c645f48121175515ee2bd8c5883cb079412d464f8d8e131c70f4027804e01ea05bc0b71609188e5d2812717d118866028ba502322eaa2e8c601193516ce1118bcc8b632e6c5c4849d164916ae73e8cd28af704745da45778aee2fac11b8db28aef08ec11c8bdc8aeb0a1c6f4455f8abe2f0411d8d2c8abf08bc1168bea896f3ecc1168217179911be653828719c50e8e1d1846e88d30f8c1e243ab87de311a18cc129023a31da082c133073503ee2e88c252495039e0ee8e40819b039c5ab40c988061142062c3e30ebe340c6f3409d8b6a00e410d805507d643ac91f402f80a6047c0784001805e10a46c8809d01f6379c06280cd007e170c0828deb019209dc10082150482092c6ad80011bba11246228b69024e0aac63e8b151d021eec16782a9230500062e785a707d20002064cd911bce04146f580cd018a03ec04e802f08520c646228127075635dc05080c90ed61f0416582150446356c02f8b3e8757170c01f82910556080463e8241138d0c662148449123e377410a82410b4e0fa46ad85cf000317b441d883d1d021f8c1048001075503360628de701f600bc69981051bd603348f79339054a0aac2248d5b18fa37741f48896819b34cc6c881051bd608bc6f380fb005e10a4066410581f619bc062cde701f6027401780c504ee041493a867c820b09dc6f98d9108522e745cf8d3323de4ce42248ddd007216d40828deb045e056e1f4815b075504162258443069e493c46382bc818b37cc062867d1bce03ec04e8d91005e10a4a2a92751aee0a543048c45240e049c05084690f6903166f380fb1b2200bc2148d33018a37ac11780cd8632311422487531bb903166998de71b2237cc0668c7d02420314a2c8d5a819b379c6c88df301f602740178429018a356c10b80cd188a11240828ddd1aee23041f18c9e819b00c40938b2701990416149899d054e09440824489826a33a2234c76b019103ee07d867e8867231c63e43f98b8e47ea1f6c05f04822cfa1d7c03f00be090404840fb81f60274017824f075e19ec2e9943b08a10ebe04e80fb24ea09dc12785bd1be23644017842901b20a3c6bb8603249e356c6f383af043e36ec491931f148e37d425b8c9d1c3e16ac8ff86251bba21247358a62875f37c46c8809d01f6379c93a803f049e00bc06c924f1ab609dc21481d325ee31f218cc12700623924479425f8c061c6ca2240fb9be236446f3802f1a660a1c2d7842901f6356c10b815f1be6074c63e82ab1aee180c31288451092115c3ce92670006228a0e9c121251e0b2c742920c82bf085c14385af24c621144248e810f3a48fc00088a281f737c46c88d33050e16bc01784290cf60ac41528c7d1aee180c7338a64818b493c04e40c38552374a04ecd91005e10a45f9809d018603ec13b8de70252057c6228b6903a637ac11d83f1018a31f41518b631ab50316013809f28424d2c06241d397e600bc6c8809d018603ec13b8de702be31140138b69025210a40e98d5b00aa088412f8df3055631f404f80c529961da212fc22100aa00bc0af8c45004e04a42148cd30f4a1ea474087670ec21eec0628d03059e027c1f58c7d1bba0a9c734824d2305074e30885c303b21764121866f1e3239a49a482a10b420b648498f83089d057e09484290892247c6ee821507d6057c5e58dea82bf00b410a92df048636ec6ad805500f61d743f183ab0b6237d418c8e771b5503ee061809d17e6364401784291bce04a407d8c45004e03343b487650ea21d7c22b815f03a637ac11d83f11a062a3c47d41d3818600bc04e8d9117e603ec62280270852379c09480cd0ed21d443b284570cde057e6228bf31b2237cc6698d5b145e37cc6c88bf31bce04a414882a318fa04ec900845912c903ee5f98de7025200bc2148449052a247c6ee83eb01f6102c51340fb805a08541218d5b00aa01ec3ad875d1d021f8c1d585750411030e5f98d911be2030c33d8c450512009c0178429024603343b687590eca) (q (ReplayFast.packedGroup 6 0x6c9b946fd80323afa249c49311b9177643c872e845308a42ee44fb89f61bf247bc8f71a0917e68e486e90bf2380446f4a078222004484449f983f20c5402182968de71bcc86649c7863a3dd24dbca1300b22a2a4b2c4471d891e9e34c87a6915f3b9c93490c48517314414588ae92a7177c33e42b3856619e24a7ca8700b2283a4a6c1cf0821252e9b48a00922328fc0d18a0e921741bc7664877833621da3c1c53d0f0647aa402c71b065d181634b86a30c0a0cba1b9ce3123d5026e3328373168a1cf4332910d06e6026c5c98511100923ee2a29398886b0ea4299843491e70ea42388cec8f2725c403a89788b37126402c859a886b0f3421a4553879a13b42a981730f2523a654480591421239e333864e91c741b4783406180c238b241dc5351075238602f809691470ca47f24139a59204e4011489792160164470488d950a01645064871865a272a42dc081131921466268bf90246365a426cbb3198e08d4651484b9df61c6a208d0c108211dd61bf87749093108406992ac908b0da47fa48418dbe3e149e4483f86ca496a41dc53913c9128e27386a30a6a128a3fdc333170910ee29e843a8eeb01644c18cef12dd1c6e29a911e8c1311fc52744b788da11ac263850f0ad9121602c8c950346280a166c5350d46139c7ce414d89ce1fea001c3f1243a2bc2000c14d17e6000402c80031b2212dc38d822d047634cc6f5891f0bb219bc6228df31bce04941668c7d054635dc5b486090f5e481a166c5c300b2014c04f845901e21dd43b7880b0f760b340608485106f0f8c2fe471b896e053438d8c7d056234f433e471b896e36445f9800100b2047438d8df3059e1efc3dd875f0ede19f402980030b6e379c22c883b01e20f8c1f5809f1bba311422490788e370474029800100b2000c3378de71bd60fc441d87610f820b3a25bcd9117e612dc0948de6896f053425b8bf3106e20fc6f544b79b2205345f98c7d023a12dc33e8c7d1b22047438d84b7842a000c33784b71be520fe6c8823b0002016415182ad059e0e543df823f0f3a34cc99c8af08e3736446f5823b00020164152871b267234cc4268af0906f053412382ad072912de1218247072a0a846c8800100b235dc99c923c829b356c5f98d91106e19f46ad8bf31b2220dc6f585cf0442015400080590006379c094814d18fa12dc41f48378442000402c80030cde37cc41b8de6907f3a6c10444b785564ce425b8b689077000c681807b188a00ac48f8d32906f04a43da476b890225622d7c76b0b5d1ff62c187fc9013170c14a8646900b132442547fd8b1a191a3f9c7c3059d1fae0b08e90886710cc23e8473158d1fa622c8d0c8fa700b45aa46238c46239a3decd6b191212746ba47ada37e323a2d7cddf17d20fbc6ea45ab984230f45d28bcf187115de2d585770b5d1e5e01f82028ea309ec61d474d85b20d62311c059122105de0bb94388b5716ac601462183ba0a9c8f245af98ce046c6c345ab9852048461d457b89b617922bbc127023231da2afc0bb08ad12e65a68b71050a2c1205bc0b716e112de89790ff123d115e6048c39093a310a092c62317ae30a40928d8688672b2c2388ad884373fbc74c4105843612dc6a14003820a000c152867a820b35dc00080591be2000c6c894f50cf60ac463e8a6508ae1eec08282cc880b1a2480342c98aee36246bd823d17ad098e2af8d1317ae08d46c4415f863212e45eb40c58396338a061c00900260372001c003042a00046f88d5b00b2057c6c882630186311414482c91bd6031463e84050c421eb2164cdf11b22311410a82c918fa10141268fc4880b37c46c88c450512000402c87971a650b26144800100b2085474f87bf0f3a1d7ca448d33049e2ddc5f940c39b22000402c8d5b1be208540618deb059231f420284330cbe04c42d744339bd6356c10a8d3304ae04c401d8cbf07c641a2202c2151ab636446f582c918fa09dc14388c71a662fcc12c922b067627e2164c00100b20534082c1211bcd030e6f88d91042a030c63e81051a661f4c5f982511f89041632f824d0209098e6c8800100b237c400182151aee53d43018263188a1d348d04263a9ea35dc6c8800100b2356c6f88003042a098c6f585cf0b4615ec062825f17e626dc63e426384c60a646ad8d9129ea057c000805900060854127824d17e60e5420285ab18fa0acc6f94263a9ea364400080591ab6000c10a82631bd615ec062843317e5098ea7a8d771b22356c6f880030c06000402c82150592030c3df87bb0f7a31f43ce875108ae20dc46380a504c62fcc00287f3041234cc9068045085203923d6caeb18fa000402c85af8b5e2fca0afc15f0cfd15ee6c8800100b253d43d644059b22000402c8df11aee53d4301840482bf000402c8d911be2057c6228289000626bc14f824f053633a48af81ce82bf000c6ad815f049e2fcc6f88d91018631f410a85fb16e601546c8800100b237c4a7a82c90f7e1ef43a888371bce0824094857b1705057e6f88d5b1b22030c63e800100b208546998287135e0a643e98bf323be10a4155815f1be51f4e143800100b216be2d58a4a8187000402c82150b5e34cc127824d17e636ec5ad811d1aee0b3c3df875119a637cc18d80c28b5f000402c82870b5e0b243df87bd0f3a1d4441b922103a249045f98ddd241a10a48fc46218496) (ReplayFast.packedGroup 6 0x6040a881550e3e19242e6815d023a044482284e90996143c797415d8c963fe40ba83d30981001e03889cd139601c436f884f104a3c448248153065e19244138efb06da14c46348fe30c3a1a5c00389ad04ce4b6c15d82991abe19e2003c0710256520449988b1115a242c05d89c310c212cc4e280071381054e427884b104d04be3a18712825704bca8c812a825f43f4095caa702563d5c02c8071137e1ba40c4855b0aba0ddc8cb8e29099626bc509833f0dc227542a3915121f6277405a834904fd04b61bb82ba825704ac7ab805913b601cc4ec412b80e23d5c02c89be823b27c4039c4eb1e0901c6039947b00e2157408e81cf00e61e342ae9386823b01cca3d80730f1a01c402c89d9117622dc03989db0dbe47aca40882506c23c446a3871e80cf39c4033407380e601c4a8c40738aba01c48cb817909960ddc8e4861303121bcc2cf805909d6213c4128829106604743748d7f06b60d6416c80730256275435c854726bd04ae02c8071135e27440608025109e209c3fb882509d622e445a816f0a9a122c40c812d139e38944e98b1b0c3a04aa096c531203a0ea423e8ae5079e0f440a984370d361a9c20b412b80b201c44d789d10182167c2988e2527a6274c20a8473086e0e9c7c59127007e3072039c37703121ba41ac82d900b2465c0b786130de6167c4308073210e274c388869705fa122c7df8f75134217e44e7411d80e2016442788271df6276c2ae9197099626bc298874913b241bc7708ce913a21f444ee81ce80e7465c26583772392167c4d289dd129901c62c0837506760dc48ad8f9100e601c2075c37122b6167c19d942f0d4101ce2cf88cb0d4101c61ba833b06e23e4436b858113fe0dd419d83711f2216044dd94b90b3e14c44658941031202ec275884f104a209c41887f70eee01c407189e9090201cc71285fb13e2105421c861d183a0a0c0fa82710eca03a41518ef7025501ce4f487ff13c201cc0748111206e27c2039c9e1208a05bc61989f1161a3dd2038c37506760dc47c88581109e20c43bb882509d652e44a088cd1192232c170842910c227c423d807113c20f3400384ff234e13da038c18906e2167c2fd807100de0234043812b01d2384c82287651166132c26d82710de24354813407186760b84820825903ee08341dc8e410e99001e23d884f10621ddc41487f1104e3bb441284eb0a6203ac003812b1972415407485e9208a05bc7ba848b0a02123c3f38190800f213c4148833104e3bb441287ff09d614c4039811d00e21174230850509fa181c20d864d03223dd40b8831d0eae001c9bd86db0efe16940ae869b103903ae23d8531025e04b4039807101d203ac822816f1eea122c280848f0ef206421bac56306ea1d0c7e4881f0c76455c3588307227a07748fd867a86eb158c2c087c313fe0dd439e86650c6e19ea3e1c5631eae16044a0837109d626a429891e91c4e099c412882910621b7478888330eee1c7c7db86490bce0aec4fb80e9118a27a21bac9ff1196233c1ba92ce8ac7160402c856313761d0c8c390750db1158e1b88f570f8606242b187431e1e1ba4071835905f247ba2b1c7c306523d5c2c083710a6226a44a084eb23d202ec1608829106220cc3bb86db1f76179c4f08e2513e211ec2b1812f01d201bc11a9271208a4fa47348f8a8f870dc47ab85811f2226a44a0833301760b0461380e310c249f44f847a7a91e36ea36bc3751d5916061b691c90b3e160419d94870dae1a8671393b111a24e7234cc6a10d32499236bc36d0b020cec8f588271df63bb40c486f322de43f42cf91c9145e201436b8943137a02ec3e18ef10f8a063c330869703ee05442d082d906211b5e8f588251e2208542cf90490c921b5c3e187a701c626cc24080bd18751e9e45488a523d620947889049085221844da864b0c9a3bc43d383728f8747ac4138eed03121bcc8e480bb1de21f140c7869703ee07d40a8831105ae0b6450392f10b411b5e8f588251e224124a40882709d6153402c8887111224c48378ef112721a5c350869910c212cc49d8937079a49943e182cf1af62dbc6d0458186da14c42c08e2704ce4dc4a2d86dd09d619dc19482fd05f60be414c82970c3a51bc19786a325cd19dea2d82d71c4e1bc436e826706da47248798605057647ac5038827247227e477d88628c0b19c49a991fa8b0343f40c4916f145e28ac2c089ab128626f41608e2a8b0343f40c4916f145e28ac19484eb23d6209441388291e221fdc419871f0db61b5c7f285a50b9a1a5c34c832f0c0a267449888a511523eec4d88e25096626d44d9864b295216043f089291c6518161b690fd031245bc5178a2b065247ac41488331fca0cbc27586d70d2e1b6c2f388251e221c7c32488270b3e47248378e2b06e628a4160861d134619dc3028391082128be28386df12861e0c4de4a2b831245bc8f588291066209c77d84eb100a28ac4ce893106663efc7dd8697136212cc07190bb136528ae8f588291066209c776906f1de21a5c51480bb1ad21f140c789a31cd246e2514c92f12723eec2598936944f39a487848c5817a120427588c5180e04aa3e2c531032a063c28381510f8a3bc21b9c52f06e5086e39a821a886b11c421a4a1386624f6a1d5c23b07552236197888c91bb135c5a3487988922af22cfc59f10f10d5e5a283568e5f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x158c003850706e2004c1ca831d0f1e04340888e270de245dc133859f127e27bc19981090c0a0b5c96d90891d4e49bc0fc89e7052e11d47f98d1f228a3702283c5070ac5160695182bc8ac7072427e43e587ca1536009910e87cb260427e81c91306004c29783330cee0f92283c0130dad141600992c48a0321ec97b44ff8e7e4b0a27ec01314a513a601e815306dd116e22d8a1c89c717640c9443989d642a484b4437800e04221d0c55d02110c7600d800f03b2077498680df0c7a0a620ccc5230a26113c14a844c832b21340cc8bb1047632b2009c3a1004210dc1d080130a861d1418e8f3e80270dac1d08013086e3f840ca832928f645dc21c82d3007a05bc53a890f156512f618293ba802710dc009831d85fa516a009c36b074251ec21b8439086e07241cb83a10dd2004c7bf832f1c52099c8bb8fd318360be414b83c9216619d418e419389d2138ca1b8192807b00f451043a187420dac13391af1ef60dac1338355285e0e840ca843705b20be414b829909fa1d1c25e80a50c7a18dc6158be3022649bc88844fd857618dc8fd44f797fa2fdc24e8bae89d3138c5e3821717a1138e5ed94371a31047600c811c88cb161c16f43a189c627ec1d084e321fa0db41338355032a0d044fe8267065210e417c832f053214d423244e38742001c87e84c113060db41338355032a0ca4297834108720be4197829908cb187423244c1800e26121f2c52f12ea13ac77591e8874343f413383e507420dac1aa832913fa042421c82f9065e0a6429b861d08ca27ea1d0ca0f06d60d541698a6b14d20ca41d043e587ca054c21c8436891f335442743e586d6099c1aa82d321fa0ca41f290fd06d6099c1aa83290a5e10dc21c82f9065e0a6430e898508cb1b7c3518f891fc910de0ca834087cb29b44878a10874305cc1b4887f1e9d0dbe5598a7514423fac558403da4c2289200ec03d0f21004e00e8013001600641f2431d99060666426822f045a2eda0cac3e706760654277853f03320c7437483a0863b06540cc83e706760dba0cac31d28f606544c08195086e117a18ec31d032a117c87e846192de26042758985108a260a21bcabb13050f4e1c88cb2874311841e94195a1fa065419d810886df46d48bb419588be0c740ca836f086e0e820cad505032910de22f8329086d065618e845f07420c740ca845f065210dc377846184ce430c3968354832b0c7422f81950743001c55d8998832b05fc8e4831d0a62117c19d83e7065210dc37783d3098e132c27093ff104e3bb40ca823f049607c43c884bb0742099c1ad8ea500da03a48104195832a02e4855443789d64ffc41488331ebe05c21e9d1b31d3a46c218ec36b07ce151c374833b063a3cfc70e8f7f086e45041e944378dd210dc3c88043215510de2a38e1d28de42aa18ec6e90d5e0c72008c36b0022105c0b780070aba0e541c981c904ce38841aa843712d60f4a21bd0ab235a04dc95543d3a35e07c49dd940d20ed00461b5841702de001c2ae91c907260724865826720560d5400883d31e3e1a348568eaa87a7099c1aa91af23920f4c83b8b1f029210da1e9c267235e12ec41c83d2886f3a9495990a121550f4618a83d10621105e21b8461067605bc87e84171fd626ac8f58827105241bc41989eb1f764ebc4f14461886e05bc21cc36b04ce516c9b882fd05f60be479784bb05320a5c2788878886f10dc2ae817f02de001c29890fd06d650bc20b839303923fac469817323d650a4413882901d23bb48378833032a27ac07c84611c7602e44d58151027610e48c488fb0cc2390499b44619c763eec0a88edd13c5117616c91fa8873472415e82bb041a082c13882731f320b641a985a10d76060221bc55d000e106e1b5942f21e6294c865826728b6072481582d9002218141db44179fd626f21f2d1c925c506468e486ef03224cdc45943d389763cbc85591ad0b8213c479141918022041c0c843d185fe4b1a1e7d25f0cf10f361448d8682df05bc0a98115000e15748c643a3853e0a6c0fd8ed486eb441c55c431d84ce45ca0a9c153065e138c18e90fd02e10c761978e0b105220cc451816f0aba001c0bac11504fd054e0b7855d000e04540e4817520d60cbc0038153133509fe0e48a5282e3487c4ff416f865e05c40b790fd09c614c4883894282e343f41978171004209fc4ff8e0b105220cc41284e30916153435186871f7e0e9c0b986d3135620647d183e513c509fe19786ed02e3008419784e30a6209fc962832902e205d213fc00713360cbc010815302e906462c483a2830700fc01e831483030dac18892c1062a0b6416b81f51166463c041820b11be0af415a85d3219d05d6003899882e352942b0416f800e24b20aed1fb0cf1054e36f815282ab11f48e5412b88ca0a7a038c3710821001e2ae812b000e073c0388a13067e334208ec26d1f95001e87e800680e72aec4dd400786da062400386e906b64724038855b0de645b43a18fc90b3e0d047b4915111fa34fc05a85a123f6446a003c00700e62aec4ff4073800e01cc0c4812b128201c443886e1065e13ac42788291066425c354869d0d2e1b6c4138eed104a3c4446688c906da157408e89bb1c4e099c28886dd1f9641dc25d8f2f0e3e00348028e1309e23a2c834934f000218f41c88db4823b14c42a680bb271e063c28085070306) (ReplayFast.packedGroup 6 0x342469182a5072219ea458c8b1116507ae90e81ea91672fb464c8c791bc2362c6ec822d00a60fac2da81eb174601f2458c01100e60a1c6338d8517ae01e46c348ad99c6329c1438cc0915325d44e589cd000e470a452cb1f20a509fe30b846082a7054c1918f57132e22944548feb04fd22a61918980914b0c8c4fd46e1a0e61b82260d07309810db6839836c874741cc1d1410ba0e6042a451d07328e101c68398070830341cc0c04411a0e6104209cd073027118868398620843741cc10d40e7a0e6039a390d0730e411d968398764914341cc818489fa0e64c4a397d0730e5d0ede83983b686af41cc1ab489da0e64bca1dcd0730771226e83990b0912341cc9a14889a0e63aa2443d073211509d6839827490ff41cc5c94871a0e63aaa3efd0730fbd21be83991888dc741cc3714863a0e6237a42cd07326c92156839901a8faf41cc3eb4669a0e619a2426d0731165212e8398cae908b41cc9e94843a0e6386a418d073277d20768398f50900b41cc9ad4557a0e6155a3fad073256d1fce83992b28a2b41cc28a47f1a0e6418a056d07301591f9e8398ea481fb41cc07e47d1a0e63f5a3e2d0731f2d1f0e8398f728dd741cc375478fa0e63902347d0730d1d1a6683988548c5f41cc721462da0e618b22d0d0730c5d118683985a0804741cc01141539eae13ac3c6827f06460dfc08a84610f1e1f0c0a984ff0dbe105c44f889d109e3bc424788290d2e19249e688330966264c4c784770d323eec3f98d868f874c8c13f446188c23e5427f478f9316487c4ba427f93fe0c8c4fe8323130a09fc4cd8417157627323c6c9eb0646279c4f4897b000e3fac4c8414d8a6e0532191c1c520261e3448e89e90e8e32ec19781c5072e454c4f08f57133205cc19189f1299a15cc28784c7226d1e362e6832919760cbc00880730f1a247444d89ea8f1b32ec2e6878d065d14d629a93568f1b0ca4166477f86d63e0a3bcc5bb0db115d669685751b111dde3fe94048eeb00448f7807284cf099c039475785c204223a6c8e90c3e1c8e540805914111b162df86c48d87049c5b646238022188a34dcc5318961274605463b8a8a46fc25d4623981a01ca297d009140d0d7e31d8072803f50bc45b801f00b21c8c31184eb06be216446a435f8a5e01640cd81dd03be0d7c476452f8a5e13ac420435f86be235227dc4fb0fe9188e311805911d5188e34d862300b2007c47690ed11a91a6e0ee81df0312210a311c01f00b207740ef835f26d223522cec05911d9007ea17859d03ba07642c581df0d36188c14c874d003e323c384886b0d851d3600f942f0d3607640ef9329191d1d16a1786228e5b07740ec930d228e01ca14cc2991a1e01ca391d42f0d351b662889180890b41cc0ee9118887319740fe804505050dd600880730e863582141c28305370a6c03942e799a20b9c673429d85263d6a0d7d4c519c632f40d78cc085030a74140807286c7107c73f844c81370d8c437407392e61214039810912e61bbc02c910d135d01ce242897300b226bc003816f013629e403985470dd245ac21c409b92e613ac9ff8829106601644d7816f090a43b404d85471fc22ae47aa86e922d5026e4b984850a6213ac9ff8829106626ec9d98059135e05bc47c809b06e9121624289b912e6001c39186d913111c8e02c89af292a05ba36cc059135e105c4dd448592e6016424284990db233a402c8747135d10ae297842a8ddb31f40d88dd28dc309c478b44858dc21bb42428e650382070c4d78059128d12163708723090a47144d747238dc21bb439189571406071402c89ae8e471b8439189af0dda32ec64a89470e5a3fac4b3472d8dda32ec448809a8ddb1bb44c4872329ce26ba391c05912e51c7e05485768ddb1bb453d89ae8ddb32540cd81150dea1dd2370c32f135e016451646a984fa35bc6ba86cf1acd1a9e1fd840109bd1a86569805914a91a7602c8a508d37240402c88d88d0f23c402c88d680af028c02b46778cee04640908c308cef31c40938c008c0f341c3a081cc8bf3004401090b688df0e4423745e98a0e0aea071c72301c511be2378e2a8a9b1b7c1b9441b983a3b4c68740eb9cd250c2009cf3b217100460758f570022004c2a6841a865b042451a4011802217a487e8108802317a487e854d01d6008400384ff002603ac01085e9000e43f4008898b09d6001c1968fdd133517a62f4854d130117a6075802113062aec4ba45cd838a4bfa2cfc709061d15f60c6826d15ed141e083929089ff27ec4ff8fa9133113062a3932e87cb474c8cd829e84ff13044fe40eb8a0e1d0c075411d9f9a3302075c54d07ca0474075811d0026106a08ec11d002609fc27f83a084ff141c39e811d02120474009800704fd047608e89828ac7321c694849d1a6104762a6811c89fb021c975436d9c823a94011835905ba228208ec36b06da43f408e810909fa047400381c8823b04741b5836d87ca0c74009915b22ee4e749d882d9041a19c49a48eaa823b158c1f2818906da0c7408e82670b3e389c3798fcb0de200342be88670b41158e4c090fd0a5e2aec2758a39220e2812282c31502920c3a1f2c3e50ac6288c282854d1561141600385050b1329dc8768ab48ac715341f285cd0b12158a2e6c3e521fa28842978013007a2aec33b8a148b13001c4d34507802643ca1f2c54d07ca)) (q (ReplayFast.packedGroup 6 0x307420d94bb008e3f7a1edc3db0e821d1c2ab94bb0c8e30722abc1c724690f6e435910b0c9e19ec33e86470dd2150c35690dd23e6013a087c66710620a9c083810f04ce09cc2ab83db0ada191c3a094a30dd2150c7f88715098e396c2b2456d821e041c2ab827304ce199c41882a703ba19ec33c87470ada143c7c19203253e11842fe82d9049a284c95a456d84ce199c33c890b0cf61d1c3a0810f020e155c153856d0a42424c4b5889b090a4cdc363489b8092013485088b9024a24f22b6c111020e199c23384c7038e15b2418c5c314e51b1e102893714e50f6e0ee86c70a823fdc20e84cd07b6170c22780e7009a226a2abc1dd008a4b943f385410aae20c47378842923711b448d846a95a719142284acb800e285a563c0a500ca008a561c02d02b52af602a8edb19a5174e3f3835c84ff174c13f49bb849626ea398c1030e61217635184e706fe4cf442e8f111e164d544db4ab988e237fa4a5c05912962882471c2ab0279018603088e30125018602d80608bbf177ca2e4987930e276a55bc7c326da21fa55ac3e3012d2ace6ca83e91b312ac61158bd8954f0fa42d38b529523279449e848108ea2b9a11acd15152208d468848c1845a2302549c5d30bb20ada548c23b1a2904666628c150232316a547c7c31dc92a2e02c892a951301644c247318cca1cc2543ce371ab92a160c4876494ff0c6c6ab41b590aa06d23f8c58d083e1fc253dc2a90ec929e62a488d904021b6495f40f9820629d40ec818906ee03e43b24a778e9219ea53ac045007e04ea539c5bd0cf129be2f2846094db170c100863c946b28d44ab844c94d31d246b04a638a421444022804d089d056e2d3815a94ab169c1f7822894a3400c3234277839604f206ec27701b9292e13b90228a0709dc281443984ee10e23bbc2771eed15f613b877680e715f40394a4784ee453a075c27701d50f961f280728983130403949f793ee01ca009c2770025106e13b841a948b4f44039436d86da01ca0ccc19900e529068bb8072863b0c7403948a3914601ca51ccea300e528d658b8072825704ac0394a2784ee289a1e8c27707a10046008807280cf019c03947fd84ee1ff24b2c27712c928be98380728c0b1814039432584ee0c92516c2771f5d04e609c8072909321240394a2b84ee449a514c2771791038e13b80e2818709dc0614a1584ee49ca508c277250127d613b89f4941309dc9f6475384ee1d4a502c27720b9280e13b8f34869309dc1a449f984ee46921cfc39f00e527be5af8072870b0e140394383870601ca4f4d11500e5279e8c28072913f227c03949dd9f1e01ca1f0c3e100e50ede1db8072939b389c03949c5a1ce01ca4cac99500e5270e13b9362937b09dc81649bb84ee412a4dcc27722b926d613b91dc9367398c039470784ee1c1a4d8c27725bd26be8f68072935b09dc74949ab84ee397a4d4c2772839267613b905a933709dc88e48c784ee231a4cbc2771b391bf613b86fc932309dc5be498b9ece01ca00bc01700e522fe13b88be90e321c40394989a93a01ca4b9c277299d259e13b8ec492af09dc79d494d84ee43824a3d2db00e524264848072922709dc489494584ee44fa49dd37100e524e69d880729207240c039493784ee4ba2498c27726311fce3f980728e031c040394929a2ae01ca485c27724e9240613b928284d709ac03948fd84ee428a32ec2770cb923e613b90ee91e309dc81748ed84ee3cda46fc2771dad236613b8e6891af09dc73b45a18b4201ca14ac29500e507c60f8807283f307e4039420584ee0812147c28f00e50a4e149807281b7036c0394291852201ca137c26f00e5034e069807283df07bc03941ff84ee07fa100c277040107f613b81fc8c5718ac039463d8c7a01ca323c2770c8d039613b80e4853f0a7c03941f383e601ca31bc63700e507ee0fd8072852f0a5c03940cf819e01ca06ac0d500e509b6136807291ab3dfc03946458c8a01ca469c5070571036606c807287470e8c03948d1a2463cfa467d47b00e5037606180dd0fce2cb20c3c1870045232e5b38b7104f22d323e9d2a90f7a09f4a808dd887a70934125823f06760f9c13b8f3b11960e446708391176a0e4424c8cdd0fa61f84740882f07a5232e13b91a5000123265378a91142a3ea4549412f802201cc464812f0b8e43dc35c8e5b25021aa438492b51196233c1448ce31b4e0e3c18b8dcc919f004403992b5023a0c5c6bc48cb825e00442e3928121ee1ae472d8c2d119204bc35487090022171c9408073256a304c1c78317186d1aa646490f2825f23240088e6900e6232c09785c3123e08047dc804921b61d0c1ca832f068e115a0d0c1a1279e1aa4466cdb50d9e37a2465c01103fa00340ff85870cba3f4c16f93109193004473488bf2046232c32e8f771191232e00888bf1cd2408c86d832f05f20dac7c18f3f07223cc222bd1912552115c13d8c89093a35aa464d0db002201cc45c832e83434f3c0d08d7a918b035c07e48bb92be001c4a248b9a552115c1448c991bb212746f748b3802222b403948b19bc234ac1438d8680f300440398d0f183a02a408a91271dae03940128047115a04cc45888b31a5631745e080791a5122ce0088073115a307468780a901ca011c01291271a2e34dc5e28c5f1a72014c1f588b300f61d843e0837f059d22ce68b8221046e) (q (ReplayFast.packedGroup 6 0xb0c6898c290062511a1d7c2d7067d0d8e39685411ffa19f484685f121260b7444441e3822a03b400588fd0362049483483af1ffa078c708935501da055c005811511fa049412583af035206c419b819708520aac363814d05863d020a6d11712ee274c4ed88b5029a27620f1d2e10505002e20e80ed035206c40f18363001e0454005849f0c5218d42a08555228e110c40e441d808a107224fc28313360a621b1c33701da38440ab800f092601d42a08677008a0d8a249c58f0b06219a1b1c36306860d6c290866d14c6113c0258b1086c707d48a341e386c6127c07681a903620a8c00783371c22055c2a0855503c60ed4737804100960efc60e8b010c5210fc27341e386c6127c07681a903620cdc7088541089e1144849863505b21af40f181830249078e07681a903620cdc1b184510c6a384424f8541089e424c16c86bd083e14840cb82a302ae0d0c98282f9113a12ac046849300b20b0c0f14493a22e157c3b34363893e03b40d481b1022a002c15182ab001e0cdc70881570a821554463899b140a011c29e8493089a1b6433c8363212641fc16c889d068514f631a862908862c44273c81d1d8e0d0a24fc0ed022a002c151815700ea127c463899b0e2d127e0768157067e12365098d7b185e049c6d8441d807e04920f1cd872552078a19bc0ed02ae1504277886b066e26948cd83bd10f6474c03a93f50ad90cde70880ed066e04344268359266e46d219bc11511fa1504290844f076241a4092419790c203b20abc1c322b103b6076811511ce1d1c333855680c310742a0806081db18642a980ed066e4d542a0815700221d1c4158a8d1bce1a8c366847913c5055e076805926aa276c30c80ed1fd60cda0a6c6a309ce126424586df0a7a02ec0a6871b032e1c74166886d10ea21cc0a8815706523c4440a9049093e193432585a7138e435c340848d05a6440230cc0ed00b215044c689930e8e20ac6f38479131d03b64b7833726aa154c076950d1309154e9aa89f306d20cdc80c88830f2a3f444be43379c2227c419b8553022a384430c81c71ffd186652680591599154e2a08e111056278219bce11133203b423c855283c7296c23c8a4882b30bfc498407580ea25d403a83a10c3205645468337068a34740f1897088770bc437c86c082b31864708849902d21b047b482f080eb1504708843b0e8e2474415886b02d21b04388807502b242ba03ac099139624cc4cf89c10d4601d45f8443b8c3238442ae843b09de3df408443a18c3218f414f8e110c3200441a283370d960e9c1d083b102d21b04178843b146e2464519443b8d8205a402c8711157e10ea1d0c61912120e843c3892a874318644848e1100221e1439d83a08f0f1e4c30c8909013200441a2833717b91e161a2886b1ffa1e12365c011068a18644848e110d961e1c435878582d21b043c282f10f1701644ba47878c322424365809900220d1419b855d0e7604246d88daf16ca2f72365c54100220d1419b86191212384421483e3268a3ffc0e386cb0df22c7c7f98d1d1af636bc4608bdc8d9700441a2833702d21b0417884371b7236bc3658c908c3315042aa88390f0e18f44d98451089a2ef4993851b15de1864279859a8c3305a40088345066e18623c3c8390eee19742284785866e1b0404c8abf11de2f82356c5d912a519de1a187fb2491193e15486788c3302646d78bdd1b72277c64845fd969a2e541438b708b37102c2038ff309b201722bec9e508fe2b222a8cad508fe2b3221dc345066e10ea284cc1719ee049c665443b99260bc42cd8a30884b19dc6138c65023635f208cc119084a2ffc0938c56884b0484a2944138b8647ba1e5c1f1053d06766628cc9085a330a087cc33087601642be8667021e246c3a0846b084a11b41ee920124ba393c2848551033a2174506419d8aa2393c333810f24ba480423683dd08d6109448d87410afa10ec2848413079617f402c8979130a06744bf45fd80b225ea2a8c10f0cce246c3a0843b00b2260a284c05903ba2d643e2898300b225ec02c853912f201642768985108225d221dc667021e246c3a3843b12ed067627686df0aa214e42458c8d101a3c442848819033a406221dcc330cce043c25b920108d610942be87c912361d1c3a086190a1e11b4263925d1c9e17f44db8a8111d21b7c13380c10e9a10ec61f8a510f1517f67278667021e480423584b712361d043a384250afa1f2423683dd079649740ee85fd159a13b41338ad515c615743ab80c11582193c3e28b588c9f2b5456f9035161239722fec17f1c9e199c087920112361d1c92e8feb13d62b3c13380c12736187c3c2878710223234570457d9c9e199c087920108da11ac25b891b0e821d1c2be813b24ba0f7421285fc8c6701644b745fd838217f402c896f00b207744bd8979130a260c29c84ed26b2210443e89751c7232344bf87c511fd17f64bb8987131915f6333810f12361d1c25b8c33038d15b619f825a823f2f746d8811f18dd15965f68bd7050e2f021edc41d0c6a2012087c6670222041c08792350c9e1d1c0e3410f87b6099c083810f0aca199c08882a70ada071c3a3910b0cfa521c2be94050a86480c46890928adb52ec27c43db820e043c13385650c22199c08882a707b618cc31a85bf0b8216dca5d84ab15de44444b48747157e0b0c0e38cc08acb) (ReplayFast.packedGroup 6 0xcb40ba839886830e641fe8011065a124c46482c1022a0724660432d87fa0d0422f86d7065a001c4ba434187fa0d0439e874307e50d061fe837106820e5221cc439023d124e1fe873d164510de331821a87fb1e2c4df43998f1626fc49990fd073200841f9c8a906590e6619181c528120e620cbc715032e1c4a1f0c365070e1f543ed8f111e4e44ec78443d3873e1e3a1dac0b5233a0a621d7c5850fe10e8e0ee86e083230de40c843a18ea600421cfc59309250d8e0168a54866f03fc8c940eb87a60042009c0eb00250c665138a4685df04cca6d42e983b62b1a13fc1dd04fd0a7e0ef868d08c10a5e99b886284bf09f412f4209842a22ba0c2c4970df9045e1e090812122055a088c1e7035a01d402c800b022e043c4bf897b12f20ea423f8e4d1bfe02e41e0820880c30444030411783ce06b402c800b050206144bf897b12f20ea427281171919061602c897f03ce06b403a8059001625ec4bc898317761ba41d48184850301644be4209a1020a020f3c1e700ea454c0d6811506fe071c1b28de70dda048477141e780ea3eb40d680590016295c0f38a5f08ea379a0f3c0751001045e40983f310261fe440687ff075214cc9ae8117206d078e1d48ab8835b01d40d68a8b0ae218ca0d6ca8b06ce016403a886b12fe002c4bd81ad1f5a2eec4bc83a91bfe11c44b6897c835b01644bf925b1305065e37287de830b240c1618d9482fb03a40304157983a0a7a096c8710745047e8a38296821314443214075821201d43a08059130618544ba410980ea016408f81090dbe055ca79896f26b221f477d936700b2226436f82670662243c7a28c49034a0b4c0be820701d204b20abc3650212047c02c892b001601d40ab901910fa221477d87dd26de4e441f0861d102d055e02c892b19f60b0ca5d8c28825b0d7415c86f10c09047e02c897f107e042602c8741130503b62c581d90b32191c687407580b2002c4bd40618cce246a005c00b00c201649aa89851c2251fc4c1400b80164d54708891d02ae250c49589411fd624b2030c00b26aa38442ae8061126a276c4ec88b7038253cc07c89771d2e275408484cb0d46128c166871d02a20ca41b08b11036e23141d24061931a38444ec935513b63fac4bb400b80163a5c2658f1d01d9002e030811f00ea002c0768157022a15dc147815f025a0b848338185032e04846898c8b05ea0bbc1748d8f1af639646bc41979a56325c17a82ef05d237946d88e591b49061662e865117f631541778c7b1cb231ba096c0ed02ae01d409681150016057c049805100be061410a811f00c215dc147863d085206b40f18c6118ba065c63c41e3824237846958d5303ce1e643d08e810eb2483492041ad80a2017c31e84291a26362c6a1819783ce1e643d08e810eb248341044185822a0612030c11f0c7a01d400580ed02ae045414c806103de061604c81ad06322f5a030c11f0c7a002c1d0818500c20c6434f8bd680c3002c08f863d26aa03b40ab83a1030a045410a829900ea0184120824f073e10dc23c897c830b085414c8d8718ee37846b683190c0609041278d531692377a096c11f0c7a28e41b183a0823f01d400581150aee0c940af4075801603b42a084f31ffa01d408f83b5280e101c29184db2079047e08f8ffd001603b40c28671032e1c7c0964197822a1e7c2bb418580ea047c00580ed022a19e420d86610cb607640c2849f05522a120c2c5410aaa108422683b30e5d03265b38b7104fa2e5203ac11f1ffa002c0768e1102ae15042fd80750bf619d408a80c91202106c02194b3068641fa08fc4f3022a155431e819700ea0c7408f898909660ebc20f86b31089047e708935501da055c0cb80750c7a28e44248115063a215400581850bde17d4064904506861fec0f183fd023d078e7fe81e3068613cc08a85410aaa0cdc26f84410e4a1fb4204831123563fca19bc5550356078c34740c981920c9a0c2c0ed032e01d431e8a391092045418e8855001619e40c283a505360aa40de41858c7a19e43308e1126aa03b40ab819700ea28e44248115063a2154279800b0a821554273834303c6166c1d991fb030a1a9c08f418589b21fb434883370622061484a44e781da055c3fd43af89224d441d8859a83c70d0c3fd8b6a832f212431e800b09e60f8c0768157022a17ec27e831d06c64d040118e13042a0abc15483ae801703b40ab800b0c7a078c10a819707c617ec9a082b105560ebe14c81ef073f0cfc5098db51ace36cc3948d4a866f101c220868e832f03b40ab8115001618f40f1836320d206c419b85690cf619fc155829903de3bd45098196866f03b40ab81150c7a0d8c8348e1f066e0ac43398259073e0cfa19bc63d066e0d8e06d83ca866f03b4086863d0cf217dc2f88115063a21241b641e3801618f4076815700620d0c3fd819797ba35ec0948db080634184789400b81da06c40ab8115001623f40188f1300ea05340cb84f31ffa23f48a381dd140e106c99b86350cea3aec0734197822a23f40cb81ad822a23bc02c8792832f2e945e0828517ad053646c8a6d08a100c610a811501da002c47e81ad035206c419b81971c224d540ab85410852155439681e30836451c31a862905460aac086889106c619d412b8255238e41a41f183af2126402440e81690612172c17084ab0b4a17b441e879b029a)))) (q (q (ReplayFast.packedGroup 6 0x75600881d516f60cc45b88af909220e7694c8b9a83ab097414d8d6316e22dec5828b6117322e3410f86c2818f130c06384cd080d031e05b80490b7a17ec10040b796e2140c2fc830107c607642af80b716ce17d46a080c7164a2e2458c8b95171a00dc2d68a65085a43243d840c783b235040ea8295123e242c1208b2517122e445bc8b1916c200dc1ce81430146031c58a40b78a06186405b45f996e217d42d8862303b2125c26684c30812101c48585f88c47076424884cd098624f42048b8d1a82048458c4619887207a22fcc0850fe517d605b8502881b10345824503899a130c281855f898613342044503a84e101a27fcb6704f72c1413d8b708873146c266850d098611342278409080e242c14a415b806619d433884390b1235bc0ad8d72887300cc13d85891b1a056c6c444139ade09ec6c4439b80220b8421c83e7185e0dd61798c0881d713fc1cd80eb06ea0044281811f0b86191c30680110abe104a2e5cd8504f635aa209c011023e35841c8841286eb0e6c07583748abf0e3c6b0441380220d548d7917312d60bfc37b832f2102115a075c39b002218442fa80eb0c8e104c00840eb8bea172c1b883950abe03ac35445f58c2200442fa85bf0e12191a2fac39b09fe450433a85cc8b97071427f85cb0391157e30884ff073600442af87430cea191c2df85cc8b9718442e585bf0b6e170c27f839b0b9b004425591c70d9e47bc1c886408b97004401086468b37154c282814915f605d20adc42f02b513fe27f86110022462c32385c3073613e22afc39b0ee913fe27f855f002203ac2e18a150736050465080108b1335b43a88d8689ff0e4c1b080110abe170c27f839b1942050450a811d842a339408e8cdf197a1b0c60945718022081419d82008abf0e6c31144ff8c160e6c00886230b86191c0108ca08737004427f88c714560e6c338855f123e090415c455f802252ec27f8137136a00ec515839b00e208721cdc01109fe52ec09b8a2b073606cc99c44ff802252ec27f85cd0002157c2fc88090c160044a5d804501ca26f40f4872b0adb0e3c15d455f802226d427f85f90ffa140c2af8611053a118402185bf0aa5157e00894bb09fe124c3e6821c89ff13fc00881b326720e449a644ff802217e43fe870709fe084ca5d88e50a0606cc4da861121fa3d5c23085b70f9e1e3401e836f109e209c837858889ff004428181b313720cec22f88ed05be1eb2256c313191e05d2249d33900210d2649282b8843b004414c821d0e121cf424983490ffa10a40a9849306920a6408f821d0e1200443fe844324061124856867504c21cf43a388cb15ea0724256423d847a5442256c0110186265c0bd81e51fe6065425241e5867609540f284f11db1129691d836f1fe6102c5d4895d08ee2562249c2990e7a08742df87090022232c08f8af50d821af41fe868b0d1a112c2b189ab16220e341aa434980220a6439e821d0e12232c08f8af50692124c2af85630532004457a88cb043a1c243a383490e7a16fc34b861d0c8e39fc29484a50ae227f45a789fa894b0a6410e87090e8e1cf40088af5023e232c1a484930abe16fc323878d1cfe12b425285290d2e18742b684ff169e15c61b0941889ff13fc4c1456d89d6004414c826108e611f429486750e7a08743848561104e15b483789fe8adb293c71a8a608abf0044a5d85578d6600445148888892716fc8df90a71d7a140a1a4c0110532098433a8747043a232c08f8af50a2614941a489ab092611242ab81c9035d155e2df8629053e3b74359830d11123d1c44744938926047a1a4c0110532098433a873d043a16fc3388709023e2bd42ab864725f21e342af847d08e60b8405385250a46144c00880e50e0e0d2401d94b3098e410423382130f9e2a922afc299043a1c2400885bf0c8e4be4170811f014e19d439e874701ca1c1c01d904104261f3c1b745578e7a0a6410e87090ac50d2e08f8279a12a09e210ec01106960e440d7834b07220e3414c811f043a0044a5d844b018619d43a1873d0e8e0cec7f98195007a0dbc1aa816f05f651ba1a5c299043a047c00894bb08961d1c4658af50aae0c5418789ab069607241c945578a7a05d22a9c31505e205d22a0c08509ea017210ec55f023e0a6410e844b0aa5087600882990cea479c3a1873d0aae157c18a854108be0e441c68323023e1ff43838213235e23dca3783c909d20cbc10e8c828abf0dac08f80430532004439e86710e86157c2b1c42902a5157e08f89b5137217a22abc54102e9154e08f946f04f3047c008832f07924aa43de82790ac5150608f801105c214f41c881ae8a7b0b8457d8eb905e114ce24b81471d1d0c8e39f832289cf383c4168854893b2ce458e849d1685139602e809080db131c265806c892752ec00844658b86012410041c5838a459a1fec5031ee107163a3800b00220714a5d910f08ca0ff48f74465838a002c00894bb221e11943a391ef00220dfc249911721020f9c09788bf1172128e30885c30c8d124e00884ef0a7e27e419d801288cb002c08f82830b860ff4232853f105638ba232c11f00220dfc88b908107ce22fc22b43fd80220c1c52589f907cd0fce3c58a3082eb0ff41b583fd02ea1d1c7748394801b07f40ff800d08c90cb61968010873313e40084341a98e2822196c0a9145905d61fe834108be) (ReplayFast.packedGroup 6 0x22c4054856501ca011c39e8743030a06dc2ba867908160fc4321864915522ab450c848f155506de036838f072200c407580110e0e52ec09b8185026648220c2c2990d1a077c12d85f10bee09cc2304031802206dc14c92870bfa0d4c1a8896508520e4439e87470e8600c41528667030a19cc12a81530aea22c414c80a9145a1594205876c80631d0c3a38011036e0a640ef806d0d1a4a1c2fe835306a206e44b2838f0d2e19e42f385b91caa211473c829f0a8a0c0c2f885d9096a0af42708031026615940e486d310ca3c9c0eb80072702260a0ebc8c3134d06e620f85850a4e0ebc2a286bc836f06dc1a88189043906de224844b00da16fc3848391071e077c0089419053e19d43a383db0fde42b40eb82c7060601c476e84b5043a492413091e7099606fc19281e5047a22ec4d3800705350616339823280e30d4c75e406d80da03ac008818509221514038838f0372156c0df81b7023e1124a37804313563ca447e8525206506de03881b9037e0e441c7806d01d60614259854503be0d44376827909763ca40a484cb037a02bc151810d20861f1412981b705bd06e60c2806d043a06e413cc01106a203ac2a28491089210fc93c9046837308741a9818500da03ac2a28f29098a12ec0a4821d06a21d1c03881c907220e3c259849103be3af403c81b904f204ec00e818310de025c02f82bd0cde173213cc14903be141c0b18e04837305243a38071039208741c8806d01d6061425982d920ca04ec1518253036f013c2e6407180da03ac0c2801100e208740dc81b70dc106e622484f8836f151425d814905f63adc27c407181d61514038835106e206e40db87d709960ef4794407181d615140ef811f28de010c038418584f2294c03680eb07321124221844b04f20cbc008834b043a0d4c1a88b37030a149c84a849c86970e3403680eb0732110c225827921820d2c1a8835311150e661cc82798e8e01b4075839104f214f436883151d86012c36b46d182d20bc44e4816f12e914f6075853d0dda072406b8ec30da11bb6075801106a20d4c05484430896156c0df8527030a281424a86ec84f301b4008821d023e06fc4cb82788ddb0c5416f46e1868e0e4a36bd3f50b9911be355817480f302a481c406d802211bc14c8157015200440368e1d0a92237ca5d82f100f101b614c834707260d441a98157015200442fe928703be154c0a48043140a237c0118137026610a44b28ec30a8a3ca4264806d054a42740a946d1862a05d2366c8e30cf11b2e01f89368d8f0a8c09d44cd899a125453746c387ba1f9a354cbdf228a2efa353c05507de00b467f807a8d3f18e4075468f8042054a340c2ab14f509de15582768cef25dc00389d6840b01142de82048cc7184c1d14659866a25da1e5c0d50795078e62282891be1045e02c886b0222043c08b8a67149e29640f18a608ca3016416182bf0c9b06b4512464b83120ddc99b83a306b5190e11e82348c47215444346198b7e19c45474617953a0164510460b83b2077414c45f9a6c2149a2fac24124d10ede33283790dde273400891c9076e4d540e6455f89de1ae479994c902c63eb4852855e8be71cdc96e45ab8ed2146c23e895e8b4700fc966455f8e821c4a286c6d10a19042e0858c1e8a3b2d4418681748a372aa43b58aa28a1b252405f8a3a8a07187c4d144c3987e187c2d5447b83ba09cc5474453801652ea21cc50f29b9105e5028552881b011453c439d86ee46ba185c30f02e90bbe5658a9c853711ec50e427b808a15c20f6c6170c160a62064c8eb00b2245205bc0b7018f032449580c71282001c4968abb082e24ca063c0b7018e3f844a140c7818e24b40f690ed127d07b64958059038a24d2064c1c5127d031e4958059000e24d432c893e816f2a2c49a40a1814202dc06388d90496093477740c7816e031c17c80a10922420428f851d0a361434522828f06b9031e050804d016e20e477a824b1ddd02de050804d0922420405b8a6d016e028446c80110922420428f851d0a36143406480d9018e47fc0f681cf167a2bb45978b33025208dc49741ed81421244065c00b2101031e05080b711b20324248908103b2125c45180d9002210a47778d4100be031c28f851d0a36143459e8b2b16262cbc5a08b33043e074a064c0a1016e236424880cb210102de13d80a1009a124484081d90a36125c28680c903da02dc2fd8259010e114c054802283db032413d80a1092242040ec81ed0bf609620f6c51b092e143404388a308a5032613d80a10922420428d850d0792291405084cd099e02dc0648b2103da179213dc4cd0986090c120840e84bf168c2e7825e8197146c2868a448193028446c80b70be62c82063c00b039d02de2488b6701920f2413d40a196e2140c05b830516f6028411c8237043e2e445b0924f15f902862af8503018e07bc00880b7061612441ce83e30872140c05b8305018e157c0508b7b0c3a01641c08b89170e16b4177829b081a2c14065809f054e2c62177cb35051e17d41778b6716b62c622facd4515f9157e28e8503016e031c185850d03ab0d7c38c40a1818e07545b380a1052a2e520eac0c705222e52050c503016e0c145bd81d90a0602dc182830b018e07bc0ea825d05360f8c26684c316e2101c0ec8d631abe493c5c48b0515fa2e6458c8033014208dc92192771a99)) (q (ReplayFast.packedGroup 6 0xc140758429237646ac8f78043140a06440a9416780960c8c18786710e8e119433a8049003a03ac8e481510c3a0cbc0b385d7266e089c36e8241057a231c09a838d074e02dc0f28ae91305079629b8a870941012e2df88f903ca1cb408f92790972184410e864706e20e4418186fb07320d3c3608309072a1fbc1c6878f009614cc0b3430386061b121ccc8f903ca08741b891ef0013002400e838f1f050e4647c81e5023e184410e85bf0c8e0dc425884af23de0e3600486fb089d0dc647c81e5023e184410e91ef0ce216fc323800b08f61d2210ec8f903ca1c248f741e583ca23e410e933883cb010c0f2863905390dbe24a88cb03ba1844230421d91f21c240f28af511960dc41b7821c86e31c242df85950c1a18a44d684af0d79087638481e50cea23e41c6801f14520c2410e8370871b1c242df8647089623e40f288cb15ea118434589ab071a087610e81bf00390e3638485bf0c8e1184344800b278d0dc60ed94e104661a1a1b7c58f0ce219d447c81e51ee242b40b083092492494c1b780a505760dac3fd436f8b26010c50291f711a507962df81dd0c22191c221844b03ca18640548a0503ca002c2b1874883cb077400580a9008623e4502836f0772039c1b88669008623e436082c70c960c2440e90f30fce4a740f2820914e2285c54f8feb15410dc624a86b3173e010c1a7879086df07742c786610d5a1af48568491058e05841a7850705790d2e9289150865b133c26642e78b56146c4ad8483155d08163a4933883fb01140fe821512ae08144ce912f03b206bc0548ce119ba338c0ba8cdf120a10b4011832d137651b41738149199d0cb666f8115027e2ed415582a30d4e2b0c65b432582ae52ec0058325039e22b2192c32502ad0c2e57d830a864b106ca5d800b1a1e02a4192803b00010c9620b83238722007211ac2350d510c4e3d78a6485f7092c3cb4123912613dc091869a83770aac15481ba857f094404b429b839603e40e7427f8cfe19ec4ca827e852f163c2c387d111a9000e015800284f3132484d411180b204444c24261817630fa12ad1b51481089e12c820d04b607dc3c78296841f10cc02c890c83c7078c6c841e592960cc415f8d8083af16e428a40ed83ba03b20cac24b142903ce079800501e906166c782891885056e35786b508c1056613d830511f5030e2098c3c80f31cf4347401d82b2056c0ee801d00f203ac036844908960dac308818507260ca40eb81e522f2117c0ba83130e1219c430c87470cea0654061917f22fa3c7426a80e7054615ea061c69701d610a42218449002200f41b7815302de14c489480c30aae480c25241d782b6056403c836b00da03ac0088b3703ba010c0548a05003a04fc2838147092e3af48ba84290dde054a03cc15902b60044456807914a60044054899b03d20c140b48eb90a8a1bec51a407982b2056c00888ad03d2011452983a104f623640fe8a4b11f61dea00ec01103ae22b41b58393041e01e438485bf0612429c00e40798022056401d815b01521e7c0eb88ad06d60e4c10780eb085200c4882845f044e01e484a91ab031606448ba815280f300440eb88ad01d6083c0ad815906d60e4c018910508be089c01d80a9089611240ee84b30f8a3ca447084c9147a01e2113c16909662292107c15b02b200440eb88ad00620cb4256815b03ba184407587090c32158a0f2c5bf25da1dea0ebc15b02b200440c28a53071a09ec4dd82f90b92424c7c181b9889a07a20c2c36b03660e4a0adc15900221e04075806d089210a499f8ca7199e337448f81b3072633440ad8bb5048252fa0adccdf297e08541218ce115860abc67241598022303c0088b35166e053403684f90b8603ac37d877f069e113c1c9804d0ae105366718cc10512304a08ed0811ffe39ba03cc6750ce24cd4444406d80620044075806d00f20564225946f065e011408e88fd0266053208ec031002203ac0368079023a44bc48f81b3002205640ef83530302197a08ec6710239053607584491e61047603c8011006203ac0368159089651bc224856d0ef501e63a18009801201e43388347071e0d840088031023a236203cc03102b6002433a87470ce201e407581df05b2222400888d904e20e7a03cc0eb05f20e4c00888d9009a077c16c82d71112008c1ef820f0bca096426e886f00b641140e44009806203ac0ad81b705fe0be4008806d0852170c0ef832f08ae19d43088351030a118439e87470ce20d4c0a682d7068e210c03c8008829b00c40ad82ff002203ac03681b7065e115c1a3815b00620bfc00880eb00da06dc1978457030a0b5c0ef85c30c22118428792030e7a0d4c338874706a219d417c8429037200260eb82a302a600440048623030607d4113841d117500269138113052e00240a641d7857a47dc0c18a75064e031a0dcc011065e09c422b41b78a8a43c20c2c2d902b7004401880eb00da255c498865d126e085401f94c307ce4fd40ba825902b60a8c1938a75016d056e00891910736056c2e5406d91f21a34180870927e6255c31d403180da00c408f81570c220d4438480eb0ce216fc0db829f08521cf433a87470fde42b413c8545060612d41b584c70992132c1c985e5054606f40a981c8806301b4018818514a606de38482fd23810616459803180da00441c8803101d652ec14c8323026e) (q (ReplayFast.packedGroup 6 0x169c2e78b150f56208c2f683e91bc100d66ab802b17da03cc08a80351a5e362c14c8157042e28ac76881d0806b355c0158bed004e04546c580350f4a30fa01ac90b0022378421780331be219cc6f68005043e0d0c6da4005a4220b2c00293850f7d00ae01582211b1500ae013802b006a0f8c01c8dd900ee37a41f88de080ef03cc738944902ad00e61f58de0805700b401580291bb234bc64c85c910724c7c17f941a806b0154013811500f61d8c41180351bd20d8c75882291bb234bc2d2804d107237bc1838e19283500d608a8d8b157a01da013c0f3022a08546c580271a5e055c01a8de90bee17ec83c8de11bb216d401c807f17da0fac671813318f2014c6a681eb0eb61d7474087e3075a126406682471aae334c03b40cd85c236d4483910905c501fe013828c806b009c0ab87a50bce00d463c802702ae0a640548d8b01e62fb412b807f054a37b41d58dd9018f011c072407f806a31e40138d2f0056362c10a80cd201500d6013819b02ad009e079811500fe031c5f680271bd20b4411f82071aad009e0638bed006a0a0c61f8d8b042a03cc08a85fb048639c46ab8dd91bc204ec1f582ab004e37b47a6875a85a3031c01a82830bce1b1c12c40c7806a0a0c61f8d8b01e604540478241049e39c46ab8de91bb2031c3aa8c79055619e2063c05919c604d463c8a7d1bc101fe01a8c3f1b1601fc5f68241049e355c6f48aeb018b31e409a8ce280ff07bc0ba81f30796362c10a80f3022a031416887bf0ebe01fc6f480c71be1031601a8c3f03e60f2c0798115018a36d4126823f1bd2355c1848b7e818b07bc19a8174806b362c08a80c503de00d40ba87a517da0c0c19a8db486070854126823f1bd2355c2e780551cf5031606287a517d903160628de9022a0c0c6ec836306fe355a181c373018a03cc08a8e7107c6465433c8391060631e21c8cde91b1608543aa8d57047e0a94195802907210dfe01680c51bd20fbc1b98d8b042a045433c832b056231e21b9c0c51b1603cc08a82071aae08fc6da83811b9a0abc33c420780de37a410a82070b9e0d8c41782591bb21eac738895710460f8c18385ed0b4a37ba062cd8b042a03cc08a85fb1216090ca248bed1aae376402a802d1be219cc6f68de119a60fac76d40779bda19cc6f8403581e600d46c58215022a0b443df875f018a17ec127824328922fb46ab8dd900aa00b403b40c59b16045410a82d10f7e1d7c01a80cf03e601140798de9018a2fb403fc07f06130f8c1f783c51bb103163e48ce2806b362c305821501e60454697829902ae02a41b98de90b520c248068039005600d46ec8bed1932023c43781310f9253540bb8e6501890c261b98de90532055c0548d8b01e628ac072830917da095c0238c79054a37641d58dec86e70a640ab8d2f1b16085407981150bee17ec83c8dd90b6a00e48068a2b17da0c2463c8de107d60cae167922f1a990c2614c8b730607362c10a80f3022a0c0c16887bf0f3a0c24697815703a2477c6ec8bed15e237a42fd944886130c0c6c58115042a0b443df875f061201e407981e903de05d4195813517da37840638de907e201fa195c3cb01e64cac0338dd9187e37840a0842f049e2b141f48de88613066c141430381e60c0c1418299008a26f2181cd8b042a03cc08a82ab1bda0a8c6ab87b517da28ac09a8157049e1b32079c00b01e603120cdc13319c5063e1508dcc81e7063c0ab819b031e34bc1818bed005637846f881151b160a647e7822d026631e402980f10ce637b422c80f329961dc2078c02b1bc237a433c83f10b5208a40784303831e0a363d2815684bb1bbc3a4418f81f2002c06240c78ce609341218ded1b6a355c1958f4a818b031403ccdf1060600443a38323003a1d0c6c58db5071e373403c80c717da09741468157121637a411c818f048229fa146cd8b0022231c516803b0152106c4858de9056a08e4120818e84bb031c5f683091b16004405d8c3f118e31e40908de0818f362c06381291bc1031e03c80c6831f258c4b0854d12bd03c61528d5680f30dcc00e8d8b064636d418481e101e209740c78011187e030403c418f822a00441bf80b9026604dc1468c7917da1ee402982370f120b3c0c787bf0052532a078c115003a0c8c6da8d8b00220dfc6b88283026604dc63c8de117da028c0298237059e1efc3dd875f0ede03c422c8ded0ce637a41f8807d0723068447c8c9886e70c8c3a18303002200c414c81570a3a02a41b8c0430ac60392184c01d071e37343a1874706060c2400e838f1b9a0c8c6da8d8b0e861d1c181801113060dc4535895523d60b044138a25062e0c6c77d8da71aae142c018824311990dc63a38743130615344c04309837e26144c186df06e60da450743038e7a37c20c2c1851bdd079600584a2832307940c8819b016e02ec0e38453182507960f281911cae071a0f2c0591eb226320c8c0b7017606440e78a430e6a52ec60c419180b2073c7ac898d00b202dc0bf89d90f06275a0b3c16706aa18448e485c309462adc0058749060a012423283550b86059c92891c9032202a43cf81e5044e19f4437821da3f61bc499b41e586aa184484991c90cde17c41ab881c83230d540b3909323de128c2328049032217ec846419186aa128c0058049032203e413b867c832338fc1aa91c9039e139a0b3c167072a) (ReplayFast.packedGroup 6 0x11400e81d90022264432f80dd0f1e083415a416b815e01140088957225e267432f899b29764f3c57989130fa60cba057c747015d059e1468de0815f02bc0e4801c821b00741918228815f00740ec801103860024006806d02d607dc0fa83551f061e3c0b882ab015e14bc08687c502ce0c7a0b8c01d038600341aa800903ea46dc0ec82710ec905ae0ec8009067600341ac818d072645fc99b817102d619cc113417190de07220b5c00903ea00341ac917f06760e4c1ab81c880db1d0c0049487025d0036004800d025e07d40fb82ff0dd20c0410b806d02d5001e4c1800713f505ae17c90f2801b002417c800d06020044000890b0f4d0036004806d05060d4c0c7801d001a05ac0b881bf030207d432541818022002417c828306020bfc46c83d1036e132c8ea9045054601e667d801100f208942814171801a05ac00482f9258a01b414183530022007418082ff03b207240c088d9036e1e3430f807882d7002417c92c5130627ec275800702e22662006c06d0022002417f82d111b2172402683c72682076422e4009830a0cbc0b58011001a002410f81e2801300444ab865d07ce03ac8798009071900360088957262a00341a083e7117201b4879418580220b8c0f182e300f20b9c0088323256a235c1a08175030a0bcc165828919150b9e171821f80220c8c95a818f043e0072171c16b0022255c07586cb0a8a0e34000416b8d3e04bc14182e302d60d441a6822914a50b8e191933285a300441978e5b117105ae374801112ae0b441ac88d71c3a151c197816b11710b46008818f03c50b3e144802685970dd40c242c7850e009a146c3cd187508a600892b5043f01e41038317185a0a246bc421780223cb438c832f23e222e2103c01100f23f341448c3683d700449f2807883a32d440258afa833715243e8819b0d621c520cdc7d10c5a3e820c7c38f0039045e00e8ce881eb0c8c036859e81e706241bb835a81e318e414c40ef867225da062c0590c9901fe04e80eb0c3a47bc99c80a921f2031403f80cd01ca237c5158047032603bc37c810f0cfa102c3248117152a2a5c54d8435153103be03f91ef013a4ce45158193019a0314075861723de4ce405480e5008e28ac33e8de70816199c07740cd819a027406280eb068503be919820f00b2286a066c09d267247bc05480cd02ea03bc46f831481df02748f7933900fe52ec337804b0a3a0d1c31882bc819b47bc99c809d0c2216dc32386e90cde01fc06280a9173e0b8403d8de706a20d1c46f82bd0aa600d45ea870f266203bc248886b2296064c08382e680ff03148f793390c220774054809d01d603342db85d901e211840ba807f0d1a0cf446f82f0819b4ce4152867c818b47bc99c861103ba02a404e80c5019a0a9410680f10b6e19f2078c64708c2237c96b40cd8c2207748e68a2b0afe191c230907514064b5a062c09d23de4ce4054861102ea01ec46f91cd018a0a9433e8247006a154a062d1cd02ea01ec99c861123de0274062829f23de4ce40ba809d0152237c075833f05e10316515857e813b18f48f79339173e2e74038809d00f605d204ec63d23de4ce42218b9f0896002c5ce834f013a456c31a862903ba473440e81890e950276062863d23de4ce45cf8b9d00e2027403f40c58c7a47bc99c8b9f173a01c40ee80a90896110c31a8629019a01fc05180c481df198499886ad0b0101c61a88070819b473440e818b10de28b2062cb9f2672002c5ce834f23de00ec99c80a9145a0314674409d8c7a47bc221844b0146112431a862901de0b1c99c800b173a0d3c0ee91ef015202740c580cd0a0e1e7a04ed33903ba10a440e86610d5a379c6998bf31bba37cc04e8d5a81df002c06b8d24819b4ce48f780a90f3e04fc062d33903ba47bc0548133150a072a051c0eb0d3e10a487c8153002243cc99c80eb0c5247bc8b281dd0896110c31a800b058e46dc40e93311e8e000203fc1750cba01ee898804b286901de3e886eb0e9101960328077047616ca03bc0770442356c3398d5480ef2fcc3398bea80cb36446a18bd70ce6126a013c02700c901ae2a185f280d301140344027804e362c6f08127187e048463c812917da002c8ef402799c601e401381ce80d30aac14c4065804e02da028c04711f900e6480828e8007014c00140358b720a7a017c22100aa1e8a015c2211579009e6c5803517da01446ec8de107d600b40158027022a00e463c813b00ca00bc6f8406597da014c6ec8de107d600b46f4840b0cf208ec6a682af054a19943ad8dcd1ae22ab43b780a306560d9c077402f80a619cc6f6845900f635343ad87630ec21dbc410880b0f8203d40178653090e0b3c05193930702063c6b84039806a00ac0cd803880a300d45f680510056009c0798115172e0194035806900ee34bc078829880ef39c48408279171d019659f867880a300ac013926f00ee011c6f88d8b0ce637b46f0803517da00ac0ed8027022a00540288065183e31e422c807b00fe36d41988079153101fe191834280f708dc1168db51a5e26c4147944b1ae101de01a802b00731b1c1414035806a49ac015403580560a943d282828057355c0158bed0f4a03cc6ab802b17da00d46ec91f91bd2362c11185cf004e04540ab88d9251e031201acd57006a37a40158bed1b1600e463c8131026a1b3414140398446))))) (q (q (q (ReplayFast.packedGroup 6 0xc431c85c1037206cc00581d9009203e40c0867d0be21fd40738a68830300040ec818104ee29a20e4c8ab1d750126005804883031c9c43f4031800207240d9800b030203e40e58030830306040d981e2830300040d9800b030207340a64181836619b40e489570016073c7cf83070301073e00081b900161d24332934101e9060600081cf030233420e4c1b302ad070e5cf81c2837306cc46c81b9038b49e40ab84b91d1d070e1458b9d1d1d06fe33a80cc837323640dc41b38366112400581bf03b217240e181c50fa21bac000874929e9071633081bf11b217c422486788387000437780e70dd2198453b41bf836606e600580dc836711240d985fd036f12440508e6e836711042238527035f000492841a599ce329c17a8c84834306bc456814d03fa4b920cfc5af0337102c0ac418d99fa33e41f48cf082fb1994377866b06f2099c0c6817d22e5063e119806a831b19ac1bc89e6830b0004040418180020cc433b404fa55e013c2ec85bd08c105fe44494ba82fb07bc438829881eb1cc407a935502b20004a85949f06f650f413382a3032228fc4a88a5d058613b4198838916de360c6a187d506423dd20b8c1f902ad03d62ae86650dde062407a416f927201aa0acc1590002273a0acc05912f1031600081ce80d701ac02c897080d7000450b806b05de185c42788251cc20314538817f0cd60de40b9819f01d2199415e89e724d206447e18faa818b000403582ef14e24a8430b406b800201ac02c89a080d700040628a170e8201ac6c88651106901ae000800b143603147d68a190d0e504403586e3043610dc34b845b143d0316000815914464d5451286df142e3c2c0b988811106200c3ca80c500ea079c50c8419034a05f450e41599402000450b9355144a0cc41b2815300ea36f20a9c001068504be33a807a822f361c5eb83eb1b09043601d803f02ad03d6000837d2a2e1cca075c001048a0d0a071c001039613e206ec0010dde1ba43a48006816704cc9a640af853e18ba051d1df048a0ae203dcddd04ca2fca038c29325460ae2036c37704ce0f4c4e6404b823e092c19340498002349201ec0010e9500c60ab803105050086000828302ae002c39d8741004204540b3843113d606b456a8a3b1fd61d340e080318282242c366402180021cec00580b7017e27ac03a850c803b02dc3a0873b00160a0c8a388310c8e108c73889a925ea464400e8059002201d4304401d80021544351857c80230164005873b00ea2962006c0010396303a004c1d903ba03c2000c36b003a10a40e28031004200341aa806d03b2000400485c30c222adc0a94009803a07140188021001a424c7c180090022115446c810d22b5007601881c500420034075810d007a03ac0e2803100420034008801d072a292c071403d81d600840e2803100124b2c103801106764ad400681d9007a089c1218070807b07140188021001a0d54138800903ee000496581d9048221bc09a821d05790086018801106d6012c4a68587004207a44dc82df06a9008600880310096255c010832f009200f41b580450db21e44489404b80420cbc0188049007a00041b5801d026e0764008804b044e2364508807b03d21df436c929711f501ee0088355235e0c62025c021065e0dac018815905f207a41aa40218062012401e836b0042012c13d82f90b923e0c1aa90930371012e018804903b200040e2836b003a04dc0108227025e126403d90fd031900862378020807b00041b5801d026e076448f81b3044e44ba010c00100420dac018801121fa00f407581e906aa25ac9e7404980020dac00e8133006200444808243057a19cc0b8403d8ac60002018c1c506d60124008804b006203d48f7807b0092012c01880eb01e2152407a88d122ea02cc83a800122b6472431f819b0dd24cdc39c801d026e04cc06b91f7057a19bc3e7803d02de269a018c04900961ba499b81571e5a425401883950caa0bf43894031864600c4186404b80020044025829902ae02a487e80a3064600c41b8851c814707ac025c0490146004419180310a3a012c185407b9eae0002024c36b009101c618d83171a9101260ba804900220c8c0188f832126074457d8b5102ae05a4258844d11d90126008933900f22e745cf91ef00f601c4075401d803a0e5a003c07f00f10006008800700020c8c01880488003001c00891ef015e02a40e28001002102be003849280f336441638d32800328b400040498a3a0c2c02581570086106a003c1c5002202bc46c812f03020c8c0c780490b8e25aca508a11142a3e0c06e818922fe039c37883f90fde004c26581bd054622ac33a93f500f2001a06ec1c50392045a024c0af038a06040d0818f064607640088049030a14447c180dd001906160e28181064602bc0d08049031e045c00888d903b2061425d8f2902c246dc0e484cb110d06860088777001106160c0818f064607140c2418d859213a20c2c0af0022012410085bd0b86160c197811711b204bc0e48185001a22e484991ab000e11548a4821319f6130a0c2c5bd0b86004432f81a080930114024800d062106060e28011015e06042e18a150001060600894f50cbe078a071c01111b20e2c45f8f83117212ec19740af86d600440579487038a00241ca80e307cd05c600889b1072905ae26d84dd0bc902be0b581f7015e) (ReplayFast.packedGroup 6 0x50e18384bc81fb0aac33c81e505210196435908080af2f345f78be90ba22eaa029c13d023202da027c4c909b2102201cc2a7023d000608a806b01fa04cc09b822d004e08bc00082c9120200e4027867300ca014c0a18bd718ce0cbc6b2405397ba31bc029805682870ce411b8bab06262f4a032cbef1b1a08dc6db404f809e361a02bcc6f1ace519c6db404f97d208dc6d8403789965182000c22f00d603f409b822d0002067c46c81b701b206bc33c8e712102019413c84f10bbd00061178045282e01ac07e8137045a04cc08a85bd177a240401c931f05f2036401b867305c2182c013806b028600045f7831f1b1900062de8027009e0b54738908107fe17bc7648f2f0476000421c84dd272a1182027cbab17a6015c5e6403785f20b842de931f0c16009c2ec804f11ba19cc1f18143047600dc5f78ddb1ae6180c195403785aa2f9c5d58bad0b5a10b401b87e885ab180416a832b18ea0cbe0299466865716b421687e5124d0b566b5880718c508ee05081af0b7a420472283ff1d923cbc748843904631f0c06f41439b0e31dc6b68de5192e3694532868302861ec43e382d4845f03f403581370447054c111422d923e19d41314223844608b45eb82311a2508b611b822b1781088e5ee8d1d045a35ea07ec06b198203f448f8675045d03f6660806b04762ed407e867919c208bc11183ed196503f6013823b176a337c01d860b00d619cc672832b007222b46d480d9054247e407e8cdd085a0614163432b804e180466f813118b21e0465e80d91d9647e43db8cdd0eb2189211dccc100d601bc116823b0442329c6708cb31abe04fa191c18511190c8614c80a901c90c7e1108d58863704c40bb803b0ab6033c3f988551ca20172117cca7045e338218cccdf19ba0fa4670412f825e16ba0c3c177030d0476732811c862f054c0f781ea8623021c0ac430d87aa0562184c49100764754272430382a60b2c66842ff89e605620b9cf6d02b1026e0b9809a839b073402c8a0a85fb35ac6b683eb07d22f4c6b7890b05eb19d414c412792f601640e1411b93da0bd408d812718d50bd6a878c8083a3298402c81d0821f09440a9401d821e0072179d1170372018641d86a300c10bc6023815680c342d41d481c2803b018400e829885df187c0e140778cf20aac1414001800201da102c001040903be00080ee832300040c8429b80020a6a173c0010695083e000820e85c7000433142df8002196216cc0010ced032600080c885a300041f942cb80021fea163c0010e450ad6000894e851b00043b3428b80021a8213dc0010c0d09de00089b684e700044884265800221da12ec00111d108a6000885a844f000450942258002225a10fc0010e9d0876000853a8437000430942178002465a103c00115fd07f60008f2083eb000446d41cb8002072a0e3c001038d07ae000833e83cf000456841e380022b5a0e8c00115b5073e00089d2839b000454141c580022b620e1c00113a106e600089d8836700044eb418d8002276a085c00112ed03e6000834481bf00043a440c38002245a04ac00113190186030801d268d018600e800b0cce043c14180611c8e0f54279880f28810186087866703b2018415c804f8486013a030c00b003a043c141866703b201140858019020e037a00ec061003a19d404a866f22160564005886b078201ea04ac01d0cde143c23383dd0a8619d4061910b123621ac09a80952086093c128818d0aa5025600e86750cde246c00591df018604d4287846707ba442c04a803f01f10636128824f1caa14720c5cdf707d637e2030c001003a19d42b584c700c2206c2cb40c38ae63ed42638b748103076c0ec805b8f9e095c035401d803a4af40ac800b0102016a049c2d90ba5016e02d80f8810339c42d7405b803a4af40ac88790b5d0076005801d00764444338805b0102477c80b831d183d0206229805b826204dc25b401da222007407c803f0ce218dc040800b00b6229c049906907ba11b202dc00b0a7e13bc02d8d1b1999016e00084ef0a7e02dc723805b0a023de40f7848c803b007488887410ace030c087914681871cb400585550b8600fc0f2864709fe413c3618e7e803b002c809801d0ae6131c82786470b8601fa00ec01d0b8603e200ec671010202dc809800b1cca0ff428486470c22047c0618195003a1b3c6d840818002002c912896d0ce21d0407c85c30316191c50a819503ca183c211921708d626a409a83fd2322020431986be831703e44b686710522203c083834881f3043c08f4049831a056201ec147212900c600080f90c720124018800b0e92062401e40f980620e94018800b01ce00040c480f881cf00c405380470f3e000446c89570062029c0c080490a4a148c00580e703660aac0c5829b169506ce000800b05361e02073c001001619e453b93411e5a3a1a024c18101ce23640d9829904e6012433293dc836706042e086290091060630584490e59039e00080e70c52195c01885250a46186c28c851f0a26002c0c4834f0302072c0a6865f0cf226c4706885a8303000407cc1cb1159039e01880490c6a17242e285bb077e0c9447a87e681bb0b641aa40498cca2a3a018c001001600c431c804901ba097407c40dd8366002c06e81c4809300c402480e701f300040db92511d1d039e02481b303850126018807f0002)) (q (ReplayFast.packedGroup 6 0x16342cc8595111218ac383862700d201bc2c2886b0cfa1af42a9948b012f02cc15c407d8532189c102862a80d30a642ca85990b1a01f40a3809700d221c204bc5990b2a0a642c6811f00fa112c4dc887080fb047c021806f03da16642f483790532189c2cc85950b1a0a6403e820510e101f603e8599053216542c688710aaa047c14c860d0b1a16141b789ad0a7e280a03ec629053101be14c811f0b2a16642c6817f0c5501a614c860d0c1e16342c2836f15ea149a031c29900aa09ba02bc25b00d600f611a823d1a2a2ac45e1401582ae015406c829901521f2402b8069054a19cc00a808f0079005602b80690ce60a640ab80a900aa03643e4860b054a0054437803d9e7a01aa00ac60b0532055c054805501aa03643e4806900c6015c33981ed035e005424b8097057e09fc28286b10d121a2c359907f09ea152c89a803d09be118c8a5406980aa055c06c805723f2477c14c80a90f920454305826500d20854429886f049205640bb82c7056a067423e8cf518b648dc65a406982ae19ec132805501b2015c8fc85e723be0a6405487c900de035430581af00fa1a5c2dc80a1002a021460f8fed00d21c0c79684f50a820c6c59c8b41167610b416340a180d609940ab80d923be0a6405487c901aa182c3f9809702ee391c16382b5039a0674275847323c632ac414822b26fd01f603585e701b2477c3e480d500fa1fcc087859a80fb09940378015010a307c0ac80691fa606d416382b50a5a00b4434822880d3056427680df01ea0b1c15a81cd04ba055401683f480af055c02a80d9053202a43e480d50c1619e402b806390aa06ea02bc15704ca19e402a80d923be0a6405487c9022a015c62d8cf3198a483c1528cb480af0ad402a815701b20b1c2399347039901560ab829900ae159405480551459015e037800080ab04dc456402d87c6083c2388050804b00c47b1402189b6132c46c890b080d00060108025005a011c22488790b820f2424884f1297626d44dc80e5014e000439584db09a60f5c11789670a7e09d40e54001804200940168449297621e41e484f1265a22f4480800100fd01460e2805914b900b60288025004204bc0ac802d037e067a028c025004202dc0af819f014a266c0df4025804a02dc013802102be0294028899b11fa127c2b2804700d204a46c28d8d124e0a8c3f081052272350a028c05107c6008401280b702be02940138d8717d20b0413e8a051ada325c1558de30546354c02a8cd30f521d8403e40518042009405b815f014a0564028899b116101460128051016e00840af80a50252266c2b24051816e057c0108051022d00be16c80948057009c6c388b104fa07a46b64025804200ac018802500f6001c0168158804b00ac018802100023e8c012402b804200ac017867b0cf217ec000402f804200bc14c802b054a041402b8fa300d5015e05480c6805f00ac0108045014200b484088d90b9213c410a91950bf606bc00686791d7600bc278932d09b623c44de80e50396029c15781bc805f182c29f80e50f1e381a016c19f1f462402015c0210056009400381e929e900ae0238e71064100960ac8021004e00940058117050e09f417e802d005607a4694402d83d22f02012c1590042000410a8027033e045c3398287004a009c1438159022a015c1f5802d1bc622c4121802f1aa5015e0ac8215022a37546ed8d290c02090c6a887b501f6016423b8980805700841f581e9116100965e0824300ae04cc5da4021804205640668063004e07940b3811707d60a2461c4021819a018c01381e502ae0a0c092811507c604ec0cf82ab0b7a19ec2fd8201054600941168021185231040158c20845b049409d825702810336066806302ae2364092813b0bf601da066c06302ae00c473840ad8bde0562031c063019a19d46b04063824a04ec066811f0b8613fc583872d033e01344ab822d1ce2420413c84f11d76018c117823b1d2202b43e280b105cd08ee066811f0b8608b40cf90811ce213c427f8b07024a04ec13c8063009a0504323823b1cfe14fc12bc103039508ee39687e6845f144430687d114a108b6018819e843f1cb4747805b009a1f9a066c0cd024a087c110c13b055619f210fc0cd024a067c09d803105460722066c0cd0cea2fca066c0cd02b2049409d82a30cea17ec6c88d5b044201aa066c12f07c600c433a8e710199049609280b683ff0454a5d41e597ae0a245d241b1818a0532006c19f03ca08bc11d81410276097c0d881c9023e39c484088d912ae13c412c840f0286087c26d800d0a2607f20e4c13b00ee17042bc86710c22191c08386e90e121c3405a822d027601dc308872d04f207242308a3d0d2a27d40ff835124f2149a0d8c19f03ca08bc11d825f00d6095c738908109e213f402685c90276050439681b101ee072a0d8cebb039606c41b6425f806227dc31e8f25050508ee0cf823b0062036211dc00104b2095c0cf8e71210208ec8978857060a3a4439581cb0e62037a11dc00104ae19e40cf8e71210213c475d85c923ae011c32d84610cca037c8f886af1c3908be0cf80b702be049402d91e1033e04940af80a510ae009c2148031051e08bc11d8d891a86361c3d98d64847704a46a98ddf04be35b2117cbd7179a2fac12f8bd2845b39c402d41e58016067c035805b04b20474840856703d6) (q (ReplayFast.packedGroup 6 0x1c6738802d210200ac27880410b9247c46748703166e0402016c02b1ce20fec02085c923e242040ec91f900421c649dd85170fa200b42788b8f061205140f791b0805739c484080410b9247c40ec8021050600ac04780850ee6080c9dd826d0f8900ae73883fb008217248f8908123f200ac49180710d72089a038c0b700ee1092015c4f103b2008438c93bb0fa200ac0b281451fb200b62ed8678805702dc0a181ef25ee0b2c2124021805a01c4010802b0e8206c2038c071015200040158a2c80e30004016810d00560a64a5d879f01ce10840b64021805a0084490402d819200ac31c80710b1200b4066407180e2035c000803f0d961ba4064802b20d2192c01580b704f60462038c6270c72000406b86cb0b8600fc10086e901921cb4010808700e2013c138925d084d035e0649071023e0084138927909721ba40158639005a035c0c48377186617e2016cfad005a056206bc0c900561a12064c639019103360628c0e819300aca5d40498b1e1ac40cb402b80560124045c67500fa001a038c27100e2008a027c485054e4cda015c02b019a0124027811f24f212e48f78705011605648e3907107d20344064813b054603fc10f81c881a330e469482851b090326027804901a247bc38484ab238e03243678640819301248f78705019202240a940d1809e1d048f7408b8116013c08f813b0546016a045c04f023e00840249279097247bc38282710e5a00ac09a808b010a1f9c293863924ba0ed2064c11f01c60ddc171404f8092170c02780fb0001013e02781590092170c3968d611bd618442f5806b00021b2c0ca91cd10b21e9a063c1a7018d013e3a080490e0a00ac00086cb007e192c0e540498092055c06485c7009e034403b85a30276023c10040d1809201e603e8156809f01240ab807902b239c407a80d100fa013a068c3e902cd03260108e1c80f30124018845080930334015c0490f020124064802b03d222b2015c0010092039402a80c901ae0344305890b081a21bc04782410f02125c02a840d03ee06bc30580210dd2421403c86b111f200ac3be93371142053c154816a81cb032406b8049210a251445640498c720122038c1af092e0d3c99b40498192000401d80e5053a045c2e1891f011e242c0389217035e029c05587071372231c087802100921c143848e0705ce134484a81870b620c8a08bc02115ea232c70387052671043e00489b4819303240a640fb811e2852064cc0f09f21ba400082710b861cb401f8a150d96466443787e705ae49fc09e40c7835206ac34c407986022512016c0b708f211fc00e869d03cd00ae73786b912ad008601685470a9201e4840802b018e03240108159009e0fa407acc39059e3612027cd89059e30f2010c079005a031c000804f0a8603240a681350506144c04780210396193c0de40c9805a152403c8001009e07a409b8780818f01e403ec90b0001013e01685490a8652ec0d8402d8a8e152403c802b0a86143c386870f005a02dca5d804f02b202dc840807d0cfa426448585fb08ca048c548407d9ac20aac08d404f890611fc145402d80f21c3c38685470a92420401585430a1e0324027807d018e05642e18d6102760aac310802c80fb013c0ac85430a9201e438680c90a1e00ac2e18d610a8e420450a92a5027600b68158103054e00b403e82c706d227aa027c54900f21c3406485c31ac218443878547210207647d18973142a08840278a3d1089032603c870f0e1a247c00080c79216092c3d34079818e01e438583250192055c066c1370001032645680c78e1a01fa015c0c7005602e40b340b383d21e02015cde70a9200ac05940c78e1a379a059cc4f0e1a059a015c70d0055028e4c18059037102861328190813b374469382eb1b4501a613780688087094c15682a300860ba40a48354812f0d7c0f785f100c62162038c24b123d01be0fd86370531000e037807102ea000c08f800b1856405c00e82990cde21ac04e83c90ade522c21d40718006047c0058c2b003a0a6404b807100d201bc337886b013a522c2ec907f0086024a04ec2b705720ddc91d409388c21e3c049406f8006047c0058c2b29760a6404b807100de015c01d94b10122454c03681c680df002ca5d809702a601b40e3886b22a60f240ac94b100dd025e31a94bb0c6d01c6514831c8007000c0388097014101c699c811f05321ab48e6866100d601c40c940978006056427690f9053202740ef80c9044a4724084836106ee025c7da81850e8a09dc23e842a812f047c14c8133026e025c81240a1823e4ce406780d5053218dc03484610f1e028c05080b30ba60b7401140b38532020c04b930a814701a4230811f2672033c06a836d01ba0cdc07c820900d5000e08f9339019e035414c8637022a4cc40518133026e02842fd800323ae4bec1b0836c800708542fd867d012e2fd46fd8c7f1a6a000c6fc40a3a6620284429808f0bf6016c158867c814301ac0a98208812f19bc157805a80fb062c5fa406f9e922ee2034c2990b1a16642ca8871023e01a4059806e80d301a40f68379057501a603781ed0b2a16642c6811f053218ac444870700d2084c04b4069853218ac57a85850b1a0dbc31385990b2a2224034860d03da047c03e80a10cea031c37c819f0d7a028c2a940c78792011c29f89c2814307b403e811f0532) (ReplayFast.packedGroup 6 0x12e1bb8a40803700bc00d804b1d922bbc0b08163005e002c29f84ef001e02ec23480f304ea1bc43c784db09ba05e48fd80ad02b246a404840bba006172402a829902ae025e1368b02809700bc005855f043a028c00e80590d2e003c0e1811708ea02f420a80970bba012a04bc02f003a045c00580590386105434b855f043a028c39d804b821e038c37f861d0c3e0ddc380401b8e2200bc0058059001e012c04b80e501461a8c00d80bb03fe070c621861f036a009a072c543103e06c402481730be2071200dc6f5012e00bc1bb8267127601bc00d8172812f00bc00583bb0e22025c072826700dd0396017874101461cec245800b003a016405d810f0386045c07184750c3e13ea04bc02f0e82028c0c483770de6012c005800f00b2025c0ff818b05de098204bc9cd04ce01b4378860524da054c35e81830121012e017800b001e00742aa804b0e8200040c4837704ce039c1ce86f300de207400d812315260bfc0ac404b805e002c0078097000203940fc805b009618dc176806e809700bc005800f012e012400080e503f2015c0a9805b0036066c33e804705620a9402540e5805e002c00780970092000407281151d12006c0cd41158b06161c09640498a8600b4024881f24ad0396017800b001e025c0ff8b0304da01bc744819b0036150c016804924ad006e017800b001e016417985eb00da01aa007c01b001e2c0c39640978bce1c44017800b00b2025c56e82f3005e2b7405186a3029e0b2c0a98db8812f179c017800b0e221a5c07280a30a86025c0b9806b07ee049a072c5b90dea000435e868b13990286287907a805f016401781b301420392089c6e90202099c49c920481c303140f340b38b862852054c55d0ead01462418050811b011c426405d834a05248824053820e04f2027c2990892047a022c12500ba0562012c303034202cc012934d09f222b405480450556013c0008311011e0234089404f861a4b62022c025269a13e40d0830303da023c04680e0804b02cc0d08303008a00946078001011e231c66f812118b100960a7803103360c4401f86cb011e03840298025009d03860548114808b0684181814d0f02011405480e1055607b408a808e81c3053c33c40b383420c0c07081bf016605320dfc3030342038401081a7181e053c0ff808f03da066c052885681c34d3427c80a9000200ec070808e83430c0c0df81a1269a22b4308818b0bee07a20d0c1bf0606080c0a681a1040201140fb8468840706fc01081a70b86303c0228469040106fe0df8031040301f418c41bf89f222b422481bf063107a62e0831883cf07a40f382011b51044e3eb811283cf079c1998cd083cf079c48583168403079c92781e9998208540f441ed891204fa0f3c1e7042a054a0f3c1e7198107a60a98bb5046e33420f3ccd1047233820f2c04102cd077e081813e83af008406c8f6a83ab17140b54165824605920e4c30d08d9071e04280b70206072a08ac1150f3d024608a809081c304540704113822a044a0e2c1151ce9031608a80c4828304540e340b7828202da09ec13d016d04fe09f80b6811f023c05b40d981b202da099c133016d022604480b6820f041c05b4103820602da0e0c1c1016d020e04180b6826304c405b40f781ee02da067c0cf016d035606a80b6826f04dc05b4135826a02da04bc021012d06f60ee86808377008452841b980ea037a0dac02107f906c6010889e81e70e8c07941ab804227ba0d4c0211315069e2518290833f008414b419d8d16075a0cbc02115a5065601089e8832300844d7418b8042191a076c02101d9061601088ce82ff008441a4073804201ca0b6c0210c8905ae1f183c682cf0f8c1e14159881e05620b2c40702b105761d8815882ab0fec0ac414f8bf60562047c08f02b102360468158828f0ecc0ac413b88060562095c40102b104a62788158824b0f640ac412387ae056208dc6330129045e14081ce821f2a240c640c38b3a030a080c021070903fe11f824d001903ee133835c81eb037c00340e78a42148c96940a186f247242ae909f0d9202840be40e580b214c427591070319038e36e86df0146035e0108902819b46ac58040c980421f44064406780ce008418b40c98b421c62033ce7100ce03242fd8772819301342e491f1019200840ea40c99ce2019c0ec86e70dca2112033c02100ce24a42e4908103b2008403384c1002a4fac3b9406783b2172484080670d5e1c240ae4067a10201342e491f11ce20054010835f00cd02661938085827602da033c1d909e21c6475d87d0805700841c14015a3f20104010802b005a005403383c3010a09b414c4085810a02643e481568133023c0644085804204aa033c015005647e40338085013204dc064c06b01f2329204cc02b005a055a042c06700d6005401591f91ff6017c07c823280cf00b40158041004204ac2a3802d0082023c80a8e1c802b00b40158041004202141e29015206a162c033812b053228bc04180a910960052033c041206a02640338015026e3992042c02d0056010401080871d12021435b830f18220c52043c02d0dd23cb2042c153011e04aa038c2271b7500b6010835e805700841af8e71210217240ec8041004200ac016808f010a080c3f587f2805b00ac73880410b9247c4840802d00e2021c381886b0189021e59884f10201)))) (q (q (ReplayFast.packedGroup 6 0x9c0178043237a0064032804d000a019c0ba8839017a002c05181750d4a2c0c03a8dc304962142021c027005e0474002814100ca159c2e4804d008615540098067107206dc0ec84b104d2101497c90a7201201c40ae801d029e011406380232296149c058857680e3002c23440278026019c360801300ce028c0ba81eb001b1a9405e8db8800b00bc065801302ea02f4017811d107201942e4804d000a0a54147813702660364234814f042a009c006823f17ba359c6bd8b5b18dd00a63f3862e800b004c0f580050026019c05181750d4a02f401788390b9201340218555036e07646dc84051cf2429c0058469011e011404c80fd0ba500160098067005e17240328839014605d435280bd042a07842f38243284e2f7436a885f0f963bec0388ec91cf20b942858c911a9636c46178431005200143398db680e305d40a882f680cb172402680431c3e0192017c02f00e2004c0ba80671072172406f80bd01ae39e406d8d01016d036e10a80fe81af05d405e821501fe028c2ff8174816f072c668402f8b92004c17d802f044e36c2017c013044e172400982fb005e172400982fb107209041278215009a023c23480d9085218f41418679004e352c6bd81d3055631ba038c0130b9202dc17d8070816f006c06b80d9053602da06bc0131072006c02685c908d2023c0a7867f052a071a066c09902be0362033c03500cd005e17c81090285004e060908103de005c0358013019a031429f814300ca035c03ac73b003a036c008807508ea074206dc1c308ea073a06bcd7d058a0142066c1ef002e047406440178b920134060908100ce11a40f7806b03ce07bc09480cd0396035c29f856b002e01440dc810e81af0c0465440cd83820ddc10b8103043605e409c40c981c201aa061c8591f3d030606081ef00d6002c07040c183de03640268a6d1315004e00980ee817b004c16f40bb80262a9a054c013051901ee009827280ef004c0fa40618026260202cc01314cd0146009810a8093004c535404385fe13bc0b54035806a010c02885f100910146021816d006a163c2c183cf0505010e01a910302da010c05680588087008406c800b00a2010a02cc6610cf100d6005854902da008400f8035033e3e7c0508fd3019219b436c81d7077e17242dd80d3028e03c433c934700ab06f4028803ba4b2337a01ac16d003e00ec01a81971ed6107c0ad81d5009a055a01ac16d006a19e432d816d006a008406c800b003e056c010826700c2064201ac02101b600ec0b6801f0b721f44786867300aa00d40ad816b0efa03ea02ac16d004209bc9fd405188f2014201dc00b02da008400f8059029e015401a815b138a0124147803b01b101660b6801f0cf2196c0ad802100b2099c07840598042016406c816d00160a3c030c0131cb605d416f80c519a20d5449182b303d90166009817502da055c02480770132023c49182df084901562a4816d22f6057482c404982da065c41c81568087031466f403b80260b440b480c522f100be0628cd080370314674401786f22902009c02f26aa004c0ba80a9005d004e017800b0026006c01780590282070c00e81cf08ea337a009c02f00760bfc00980a30e82528a009c0130036016404a8feb021d004e00b83b7005e00ec17f80bb002e008400080a3026e023c066853f0026015408f8611037500ee05d803b002e010c0008137024e03042388c3a8087010c024802d014601ec33a806080f7010c10a80bb007601642f581c308e201ea030c02f017621ac030407b82a60b2c6e0404980f6030c02480a3008602ec01780170ad2159c05e80610d7611a4a188267053102f601780170ace15a405d80490146010c05e803a818703540b840bd805e01642f5806107ca2bbc0e1846908e2211c6ef40618bd601640308710809300bc3058add0e82012433d819d01ad01ee0218215002e19fc922867b017a055c09b807a817b07ec41b407b85320a94082404380d6005c021813713b9010e03581ef017600bc0b7807b09de14fc80189dd019e03540218469112a44aa03dc9dd079204ba021c04308d21be444a90df0f89010e29f84ef0d76211c97d884a807700bc02c801d039d005e05d80bd0076030c00080d5027e00bc73280170ae60bfc0b3807a802f028c000802f0606005c1948711059a038a00bc1ef04b6010c00b40c3817600bc732871100a600bc73281e5003a030a01dc0bd014602ec0178e650076033609387110182187c3518027036a310a01dc0b70076014e04783028077014c05d802f1cca00ec0178e6500b2030c4f281e308e2337a061c059038623cc08b40bda02600ba01dc1e502ce035405b401b803602f4061803b01aa033401781c10c1621540818187027e020c18140c3805e006c0e080c2819b00ec01781c101ee033c09e40bd8036033405e802d0145033601781c11cca1c4205ec01b005e070405e810324a902f600d802f0382077c30e83610a6a006c01781c1017a030e081813c817b006c37a802f03823994017801b038204c40bb803b05260a5406a80cf0c6e02f401181db2676030a05ec08302a6033201dc02f0382008400080a30176399407680bd0c3a040c09e92550e0e00ec1b081870e22132c29a857301c71cec08740bd81da00840518001004e043430f89e5082212fc35183610e3a27aa05dc00b005d) (q (ReplayFast.packedGroup 6 0x400a8085031a43b40818094800b151c01540018016001c00080150aba00144ee813301aa033c01781ca800b007c051801523d620a4419800b000e00041db855d01be13ac133806f066201ac36d85e70bd602040cd867d000a47ec02d82af01b9007e004800b000e00542ae8021005a06440438939000a14ac2eb833100d6158441488330db6179c2f5819a802b014403081ad021e4d54030400d800e0002005c015003e001c00082670032002c0e5817f01460034011886b04aa504c01282f500ad0096277853f003e001457786f923a64be4a0680ae80470444028400d82ea18dc14c85c703e603e4006400b80962734349800a803319940be86c91dc9005633586610b1e001c00080150016072c0bf81cb02ea02f485680a315de044488b82072021002e081804b06ee45c2003c135026e002c0038019005a008c1658153004e009433a867101be15a4133811f057249b401f85f5156a0592012cdc5186a00946df40278012001400a91f9023e0a940c7402598e6027c6c080bb006610bc6e392110cde493c10c94550571008e004802d026e02cc08f8611031616fc2e084ab01ea00b457780a301521a8c03f81b900b100660038137059600640a992b4803304dc4c54007811e04dc09a80190046055c08f8671000e099a011c009026e04d404780190cce198432d80830e5a02243f3800b049e092c1208025050619c42e184690126062c113802318e6353c9078dc6804b00240ca872d034e099c05a867f256a037c11385550ace07dc40e40198012065400c824f048219e40d382b8803300240ab811f0c22099c0c585f7008a0062005c135026e19941bc866b05760af42fa826708f6017c9278213008a0064047400980160094014863d0cfe002406f8665005227dc012c0250016009c0628cc0804b002c01380c5004900a60058028806301440d1811a8053002401380c519d2037c01486730b2100a600480a30016009c01d925903ce01ac0a7848300f5004e92c807a8013002c010816d0026034c01a8a390012009c0148679268e196c330885901861f440d586d900de01540a34029804205b4009803514721524014800b02da009c03180310be20322018c16d001200d406187790fa100a606081ef051e066422686d9014238641ae40278016009c01b8001005200c40e583030632023a01bc027020600841bb904524e2137484f80df0536001a017c37703124b243b240278c7a009a014c0290c7a022c014c027005200bc0008137115900be03e8026805301e4013c0d90027004c22840239566366a00cd07101a20fa48e34015800a005400c8023008201743e740238032005410a80050046054c01e4023802a00640138029035e084410a8023156a04aa011c019008a005410a80270b1e0014014802f0bc208442f1859309be00e408f8037004602440674039800a09ac01bc145029603ac28e402f800a125c248826b008500a610a80050051009e00c8015042a0014013802982a608ca013c045003219e400a82150cfa18f40168e8908d204a401480270aaa156406f402989b249a40ac4027803219e431e8027008a3a242348129000a01a40ed8461092a005426f815504c5009e0228e8908d204a4002806903b6118424a8015042a135c26e945c8033005410a8045000a01a4013801923f23a242488029005e076c2308039008e135c01b4047892208540d78e4480731a443448153061500be00281048053009c022801908d202b200cc0050032005431e815701c20362013c015000a011c020805d02ae19d40c940198016006400a8045000a009c056867505e211a2013d1f909c5006600a8215000a50ec11140158032251c0178019000a01ac00a804d004e013c06c82a702bd009e00a804d008e001402d804500cd00562ad8045000a01a40208065092200a48fc8015004e11a4396811f007204a40aa81c90cfa09b439080b5046214fc1a74029892201042ad8045000a01a40278181234609b442a89f704a200a42ea8b8b08c21c84344869106150196020855b008a0014034804323fe3a240ee8679065a111421f834e809b00140ab804d023d00be00c800500d600bc032804f054e0332032c005005e016c0228071054e019404c407180b6011408f8065808e019a026c293054e0262017c045000a0104017811f054e0134234806502820462026c005005e18f40ab402f800a009c133804e8053129c2548552804f0104022846923be023c04b82b880330114002806903b6013402e80270542010c08f804f092211a4094802924da04ec00a81550cfa01ac04781411606399400c823102f600ba014c00500ba009c026806b055a001402e82a100d208341058045000a010c08f81db0052029c06780ab00e2155429f881c80e349640f64029808a076c230802305ba00a2033c469029d01760238041023e0a8c04c4027800a01a4035820d004e099c02281db08c2013c15d80a505d22c0c0998355053e0b6c02e8174804f00140134065811e0212026c04d00d60ddc1068045000a01a40ed8461139a0014349868b013a05d41878247048a360c6e78be51b96349c6e483f108790136026820d00d501361b081db008a0014034846100d6082c13383550f1e0b74046811e808b17049ee404385320f2408f402f966e137a013c267023d004e0ab80058026) (ReplayFast.packedGroup 4 0xcc400484eb0002001c00288651e4e503c9c085611c1627ac4f280a30a5233ac010802d032206a4043802b06c2044c9934005801a53bc275800507c2076434b800105860b1403581ef03e605d435286ab014601b4015854721da2232002c0090d2e000400389eb0902503c41387f71df6002c00a82c500d607bc0ba86a50d56028c0028058802b002400389eb00021204a0788270fee3bec005869709d6157400a83610202099c05180df27661a8c6c08175002e016200ac0090002001c1c387db26123c9ca0789ea801b00042ae80070322037c00d400b800200849bc80a2800f0024000800f21f21cec0059259003200240ff8006801719940c4854f06fa43e439d81fc80030004006800b002a1cd401880a2802b0004674400d801a018400a80510002404c0d680a30346040c13b401580120034000801f13d60124809801d1cca04f405181d100b202e43ec8014803f003402881ad00c1003600481270002003409f81e719be01ac23e808e801b041c005800d0a5a01440e681d1003e03a482b882523d1007ea81801e80170004005401f80020056029813e801b11cc0008cde8017040c9384007801200840a68c0f034e13e2000c001001a01dc00c8001002a063400390ed0129001e0068007019e0354099802e800f1cb40068019000e))) (q (ReplayFast.packedGroup 2 0xb1400480011b2201d46c3400d83ce0314000400b8012001400081ff058630a46c880bf00220a2a001c0090002003c133800b053218dc0368007000609dc0a081a280071bd40028007000206e4001801280170024000800f000e07cc0f7806d02ea0cd4352800b0a72185404d8276801700249f889ea800b) (q (ReplayFast.packedGroup 1 0x2c0f3806b000a001c0bf8049004200040c881ef03e205d4581833500e60614169890f0569002e0bf8001030a4962001c00b000601ac006800100d6) (ReplayFast.packedGroup 0 0xa2000c05181950012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34334 : (runProg 6 (evenMask 217) (s34334,get4 s34334 0) p34334).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1.H1 := by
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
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
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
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
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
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
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z936 := (m.sepC 18 (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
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
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1084 := (m.upC 20 1 [22, 4, 52] (by decide))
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
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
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
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1366 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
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
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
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
  have Z1625 := (m.sepC 31 (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1843 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1852 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1883 := (m.upC 35 1 [43, 51, 3] (by decide))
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
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2034 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2074 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2075 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2173 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2193 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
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
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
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
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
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
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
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
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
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
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4053 := (m.poolC true [11, 14] [16] 0 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4061 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4069 := (m.poolC true [11, 25] [16] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4113 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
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
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6073 := (m.poolC false [5, 33] [40] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6077 := (m.poolC false [5, 39] [40] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 15] [40] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 29] [40] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6576 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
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
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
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
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  intro h12 h16 h27 h30 h60 h64 h76 h78 h87 h88 h91 h93 h94 h104 h120 h124
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u23 := (R u87 Z1148 87)
  have u29 := (R u93 Z1466 93)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u59 := (R u60 (R u43 (R u27 Z3009 27) 43) 60)
  have good : Claims4 f s34334 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3683,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z932,(R Z5057 u78 78),Z932,Z932⟩,⟨Z1878,Z6891,Z1878,Z1878⟩,(R u49 Z2682 49)⟩,⟨⟨(R Z167 u12 12),Z3884,(R Z167 u12 12),(R Z167 u12 12)⟩,⟨Z1102,Z5269,Z1102,Z1102⟩,⟨Z2064,(R (R Z7162 u64 64) u104 104),Z2064,Z2064⟩,Z2893⟩,⟨⟨Z333,Z4430,Z333,Z333⟩,⟨Z1342,(R Z6028 u64 64),Z1342,Z1342⟩,⟨(R u45 Z2308 45),(R Z7399 u88 88),(R u45 Z2308 45),(R u45 Z2308 45)⟩,(R (R Z3184 u30 30) u64 64)⟩,⟨⟨(R u45 Z625 45),(R (R (R Z4916 u12 12) u76 76) u78 78),(R u45 Z625 45),(R u45 Z625 45)⟩,⟨Z1630,Z6552,Z1630,Z1630⟩,⟨(R u49 Z2505 49),(R (R Z7651 u64 64) u88 88),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3451⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3735,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z995,(R Z5083 u78 78),Z995,Z995⟩,⟨(R u109 Z1925 109),(R (R Z6950 u30 30) u94 94),(R u109 Z1925 109),(R u109 Z1925 109)⟩,(R Z2755 u56 56)⟩,⟨⟨(R u1 Z200 1),(R (R Z4056 u12 12) u76 76),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u87 Z1185 87),Z5381,(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z2177,(R Z7294 u16 16),Z2177,Z2177⟩,(R u60 Z2957 60)⟩,⟨⟨Z363,Z4624,Z363,Z363⟩,⟨(R u27 Z1377 27),Z6178,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u109 Z2325 109),Z7448,(R u109 Z2325 109),(R u109 Z2325 109)⟩,(R (R Z3234 u59 59) u64 64)⟩,⟨⟨(R Z747 u16 16),(R (R Z4942 u12 12) u76 76),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z6626 u64 64),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2521 113),(R (R Z7688 u30 30) u94 94),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3496⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3799,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1018,(R Z5155 u78 78),Z1018,Z1018⟩,⟨Z1976,(R (R Z7006 u30 30) u94 94),Z1976,Z1976⟩,Z2778⟩,⟨⟨Z267,(R (R Z4096 u12 12) u76 76),Z267,Z267⟩,⟨Z1213,Z5615,Z1213,Z1213⟩,⟨(R (R u43 Z2225 43) u59 59),(R (R (R (R Z7334 u16 16) u30 30) u88 88) u94 94),(R (R u43 Z2225 43) u59 59),(R (R u43 Z2225 43) u59 59)⟩,(R Z2995 u124 124)⟩,⟨⟨(R (R Z405 u88 88) u104 104),(R (R Z4749 u12 12) u76 76),(R (R Z405 u88 88) u104 104),(R (R Z405 u88 88) u104 104)⟩,⟨(R (R (R Z1463 u76 76) u91 91) u124 124),(R Z6278 u16 16),(R (R (R Z1463 u76 76) u91 91) u124 124),(R (R (R Z1463 u76 76) u91 91) u124 124)⟩,⟨(R u109 Z2357 109),(R Z7502 u88 88),(R u109 Z2357 109),(R u109 Z2357 109)⟩,(R u120 Z3304 120)⟩,⟨⟨Z812,(R (R Z4982 u12 12) u76 76),Z812,Z812⟩,⟨Z1778,(R (R Z6784 u30 30) u94 94),Z1778,Z1778⟩,⟨(R u113 Z2554 113),(R Z7754 u104 104),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3550⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3860,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1065 u23 23),(R Z5177 u78 78),(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z2021,(R (R Z7086 u30 30) u94 94),Z2021,Z2021⟩,(R u120 (R u87 Z2820 87) 120)⟩,⟨⟨Z296,(R Z4158 u78 78),Z296,Z296⟩,⟨Z1307,Z5778,Z1307,Z1307⟩,⟨Z2242,(R (R (R Z7365 u16 16) u30 30) u94 94),Z2242,Z2242⟩,(R u45 Z3117 45)⟩,⟨⟨Z495,Z4797,Z495,Z495⟩,⟨Z1572,(R (R Z6366 u30 30) u94 94),Z1572,Z1572⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z7565 u64 64),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3357⟩,⟨⟨Z883,(R (R Z5027 u12 12) u76 76),Z883,Z883⟩,⟨Z1833,Z6846,Z1833,Z1833⟩,⟨(R u113 Z2616 113),(R (R (R Z7783 u30 30) u94 94) u104 104),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3694,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z959 u23 23),(R Z5065 u78 78),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨(R Z1885 u104 104),(R (R Z6908 u30 30) u94 94),(R Z1885 u104 104),(R Z1885 u104 104)⟩,(R u49 Z2694 49)⟩,⟨⟨Z179,(R (R Z3975 u12 12) u76 76),Z179,Z179⟩,⟨Z1111,Z5275,Z1111,Z1111⟩,⟨(R Z2075 u56 56),(R (R Z7218 u30 30) u94 94),(R Z2075 u56 56),(R Z2075 u56 56)⟩,(R u113 Z2921 113)⟩,⟨⟨(R u87 Z340 87),Z4556,(R u87 Z340 87),(R u87 Z340 87)⟩,⟨Z1349,Z6073,Z1349,Z1349⟩,⟨(R u45 Z2312 45),Z7407,(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3195⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z4922 u12 12) u76 76),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R Z6574 u30 30) u94 94),(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z1651 u16 16) u30 30) u64 64)⟩,⟨(R u113 Z2509 113),(R (R (R Z7655 u30 30) u88 88) u94 94),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3456⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3760,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z999,(R Z5094 u78 78),Z999,Z999⟩,⟨Z1943,(R (R (R Z6973 u30 30) u88 88) u94 94),Z1943,Z1943⟩,(R u120 Z2763 120)⟩,⟨⟨(R u65 Z226 65),(R (R Z4063 u12 12) u76 76),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u87 Z1189 87),Z5385,(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z2196,(R Z7300 u16 16),Z2196,Z2196⟩,(R u60 Z2961 60)⟩,⟨⟨Z372,Z4708,Z372,Z372⟩,⟨Z1413,(R Z6236 u16 16),Z1413,Z1413⟩,⟨Z2329,(R (R Z7454 u30 30) u94 94),Z2329,Z2329⟩,Z3255⟩,⟨⟨Z752,(R (R Z4950 u12 12) u76 76),Z752,Z752⟩,⟨Z1742,(R Z6732 u16 16),Z1742,Z1742⟩,⟨(R u49 Z2526 49),(R (R Z7703 u30 30) u94 94),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3505⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3813,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1025,(R Z5159 u78 78),Z1025,Z1025⟩,⟨Z1988,(R Z7016 u104 104),Z1988,Z1988⟩,Z2787⟩,⟨⟨Z271,(R (R Z4113 u12 12) u76 76),Z271,Z271⟩,⟨(R (R Z1223 u23 23) u56 56),Z5755,(R (R Z1223 u23 23) u56 56),(R (R Z1223 u23 23) u56 56)⟩,⟨(R u107 Z2229 107),(R (R Z7339 u16 16) u88 88),(R u107 Z2229 107),(R u107 Z2229 107)⟩,(R u107 Z3037 107)⟩,⟨⟨(R u65 Z440 65),(R Z4758 u78 78),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u93 Z1504 93),(R Z6304 u88 88),(R u93 Z1504 93),(R u93 Z1504 93)⟩,⟨(R u109 Z2363 109),(R (R Z7513 u30 30) u94 94),(R u109 Z2363 109),(R u109 Z2363 109)⟩,(R Z3313 u124 124)⟩,⟨⟨(R (R Z825 u76 76) u78 78),(R (R Z4986 u12 12) u76 76),(R (R Z825 u76 76) u78 78),(R (R Z825 u76 76) u78 78)⟩,⟨Z1782,(R Z6794 u88 88),Z1782,Z1782⟩,⟨(R u113 Z2558 113),(R (R (R Z7770 u30 30) u94 94) u104 104),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3559⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3866,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u87 Z1071 87),(R Z5185 u78 78),(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨(R Z2044 u104 104),(R (R Z7112 u88 88) u104 104),(R Z2044 u104 104),(R Z2044 u104 104)⟩,(R u87 Z2828 87)⟩,⟨⟨Z300,(R Z4172 u78 78),Z300,Z300⟩,⟨Z1315,Z5956,Z1315,Z1315⟩,⟨(R u43 Z2247 43),(R (R (R (R Z7369 u16 16) u30 30) u64 64) u94 94),(R u43 Z2247 43),(R u43 Z2247 43)⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨(R (R Z508 u76 76) u78 78),Z4836,(R (R Z508 u76 76) u78 78),(R (R Z508 u76 76) u78 78)⟩,⟨(R u27 Z1591 27),(R (R Z6416 u30 30) u94 94),(R u27 Z1591 27),(R u27 Z1591 27)⟩,⟨Z2480,(R (R Z7597 u30 30) u94 94),Z2480,Z2480⟩,Z3375⟩,⟨⟨Z906,(R (R Z5034 u12 12) u76 76),Z906,Z906⟩,⟨Z1849,(R (R (R Z6850 u30 30) u94 94) u104 104),Z1849,Z1849⟩,⟨(R u60 Z2642 60),(R (R Z7787 u30 30) u94 94),(R u60 Z2642 60),(R u60 Z2642 60)⟩,Z3639⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3710,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u87 Z981 87),(R Z5071 u78 78),(R u87 Z981 87),(R u87 Z981 87)⟩,⟨(R Z1889 u104 104),(R (R Z6920 u16 16) u88 88),(R Z1889 u104 104),(R Z1889 u104 104)⟩,(R u113 Z2714 113)⟩,⟨⟨(R Z188 u76 76),Z3992,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z1128,Z5347,Z1128,Z1128⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R Z7248 u30 30) u94 94),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,(R u113 Z2934 113)⟩,⟨⟨(R u87 Z346 87),Z4570,(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R Z1356 u94 94),Z6096,(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨(R u109 Z2316 109),(R Z7424 u88 88),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3205⟩,⟨⟨(R Z693 u16 16),(R (R Z4929 u12 12) u76 76),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1670,(R (R Z6582 u30 30) u94 94),Z1670,Z1670⟩,⟨(R u113 Z2513 113),(R (R (R (R Z7659 u30 30) u64 64) u88 88) u94 94),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3463⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3764,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1003,(R Z5117 u78 78),Z1003,Z1003⟩,⟨Z1959,(R Z6995 u104 104),Z1959,Z1959⟩,Z2770⟩,⟨⟨(R u65 Z233 65),(R (R Z4071 u12 12) u76 76),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u87 Z1193 87),Z5410,(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z2201,(R (R Z7306 u16 16) u64 64),Z2201,Z2201⟩,Z2979⟩,⟨⟨Z380,(R (R Z4736 u12 12) u76 76),Z380,Z380⟩,⟨(R u60 (R u27 Z1420 27) 60),(R (R Z6248 u16 16) u88 88),(R u60 (R u27 Z1420 27) 60),(R u60 (R u27 Z1420 27) 60)⟩,⟨(R u45 Z2333 45),(R (R Z7459 u30 30) u94 94),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3262⟩,⟨⟨Z758,(R (R Z4957 u12 12) u76 76),Z758,Z758⟩,⟨Z1768,(R Z6764 u16 16),Z1768,Z1768⟩,⟨(R u49 Z2530 49),(R (R (R Z7735 u30 30) u94 94) u104 104),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3521⟩⟩,⟨⟨⟨Z88,Z3823,Z88,Z88⟩,⟨Z1035,(R Z5165 u78 78),Z1035,Z1035⟩,⟨(R Z1992 u104 104),(R Z7033 u64 64),(R Z1992 u104 104),(R Z1992 u104 104)⟩,(R (R Z2810 u23 23) u56 56)⟩,⟨⟨Z277,(R (R Z4118 u12 12) u76 76),Z277,Z277⟩,⟨(R Z1227 u56 56),Z5761,(R Z1227 u56 56),(R Z1227 u56 56)⟩,⟨(R u107 Z2234 107),(R (R (R Z7353 u16 16) u30 30) u94 94),(R u107 Z2234 107),(R u107 Z2234 107)⟩,(R u60 Z3072 60)⟩,⟨⟨Z459,(R Z4763 u78 78),Z459,Z459⟩,⟨(R u93 Z1509 93),Z6318,(R u93 Z1509 93),(R u93 Z1509 93)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R (R Z7532 u30 30) u94 94),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3322⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z5013 u12 12) u76 76),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u43 Z1793 43),(R Z6805 u64 64),(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨(R u49 Z2588 49),(R (R Z7774 u30 30) u94 94),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3578⟩⟩,⟨⟨⟨Z148,Z3875,Z148,Z148⟩,⟨(R u93 (R u87 Z1082 87) 93),Z5198,(R u93 (R u87 Z1082 87) 93),(R u93 (R u87 Z1082 87) 93)⟩,⟨Z2050,(R Z7131 u104 104),Z2050,Z2050⟩,(R u120 Z2868 120)⟩,⟨⟨(R Z323 u23 23),Z4274,(R Z323 u23 23),(R Z323 u23 23)⟩,⟨Z1322,Z5972,Z1322,Z1322⟩,⟨(R u107 Z2270 107),(R (R Z7382 u16 16) u64 64),(R u107 Z2270 107),(R u107 Z2270 107)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨(R u43 (R u27 Z528 27) 43),(R (R (R Z4905 u12 12) u76 76) u78 78),(R u43 (R u27 Z528 27) 43),(R u43 (R u27 Z528 27) 43)⟩,⟨(R u87 Z1606 87),(R (R (R Z6458 u30 30) u88 88) u94 94),(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R Z2485 u104 104),(R (R Z7601 u30 30) u94 94),(R Z2485 u104 104),(R Z2485 u104 104)⟩,Z3385⟩,⟨⟨Z921,(R (R Z5040 u12 12) u76 76),Z921,Z921⟩,⟨Z1856,(R (R Z6854 u30 30) u94 94),Z1856,Z1856⟩,⟨(R u120 Z2661 120),(R (R (R Z7793 u30 30) u64 64) u94 94),(R u120 Z2661 120),(R u120 Z2661 120)⟩,Z3654⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3716,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z991,(R Z5079 u78 78),Z991,Z991⟩,⟨(R u45 Z1899 45),(R (R Z6931 u16 16) u64 64),(R u45 Z1899 45),(R u45 Z1899 45)⟩,(R u113 Z2726 113)⟩,⟨⟨(R Z192 u76 76),(R (R (R Z4050 u12 12) u76 76) u78 78),(R Z192 u76 76),(R Z192 u76 76)⟩,⟨(R (R Z1143 u88 88) u94 94),Z5375,(R (R Z1143 u88 88) u94 94),(R (R Z1143 u88 88) u94 94)⟩,⟨Z2155,(R (R Z7261 u30 30) u94 94),Z2155,Z2155⟩,(R u60 Z2947 60)⟩,⟨⟨Z356,Z4588,Z356,Z356⟩,⟨(R u27 Z1362 27),(R (R Z6134 u30 30) u94 94),(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨(R u109 Z2321 109),(R (R Z7433 u64 64) u88 88),(R u109 Z2321 109),(R u109 Z2321 109)⟩,(R Z3209 u94 94)⟩,⟨⟨(R (R Z697 u16 16) u30 30),(R (R Z4935 u12 12) u76 76),(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨(R Z1676 u88 88),(R (R Z6590 u30 30) u94 94),(R Z1676 u88 88),(R Z1676 u88 88)⟩,⟨(R u113 Z2517 113),(R (R (R Z7677 u64 64) u88 88) u104 104),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3488⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3774,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1007,(R Z5126 u78 78),Z1007,Z1007⟩,⟨Z1967,(R (R Z7002 u30 30) u94 94),Z1967,Z1967⟩,(R u120 Z2774 120)⟩,⟨⟨Z247,(R (R Z4083 u12 12) u76 76),Z247,Z247⟩,⟨(R (R u87 Z1197 87) u88 88),Z5442,(R (R u87 Z1197 87) u88 88),(R (R u87 Z1197 87) u88 88)⟩,⟨Z2205,(R (R Z7319 u16 16) u64 64),Z2205,Z2205⟩,Z2991⟩,⟨⟨(R Z400 u88 88),(R (R Z4743 u12 12) u76 76),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R u60 Z1431 60),(R Z6266 u16 16),(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u45 Z2337 45),(R Z7475 u104 104),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3294⟩,⟨⟨Z774,(R (R Z4961 u12 12) u76 76),Z774,Z774⟩,⟨Z1772,(R (R Z6778 u16 16) u64 64),Z1772,Z1772⟩,⟨(R u113 Z2550 113),(R (R Z7739 u30 30) u94 94),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3533⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3837,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1040 u88 88),(R Z5171 u78 78),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z2006,(R (R (R Z7059 u16 16) u30 30) u94 94),Z2006,Z2006⟩,(R u120 Z2816 120)⟩,⟨⟨Z289,(R Z4138 u78 78),Z289,Z289⟩,⟨(R u93 Z1287 93),Z5769,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u107 Z2238 107),(R (R Z7361 u16 16) u64 64),(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R u60 (R Z3076 u59 59) 60)⟩,⟨⟨Z478,Z4790,Z478,Z478⟩,⟨(R (R u93 Z1515 93) u94 94),(R Z6348 u64 64),(R (R u93 Z1515 93) u94 94),(R (R u93 Z1515 93) u94 94)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R (R Z7536 u30 30) u94 94),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3328⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z5019 u12 12) u76 76),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u107 Z1819 107),(R Z6824 u88 88),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2605 113),(R (R Z7778 u30 30) u94 94),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3616⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3880,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1096,Z5209,Z1096,Z1096⟩,⟨Z2056,(R (R Z7141 u30 30) u94 94),Z2056,Z2056⟩,(R u120 (R (R Z2889 u88 88) u104 104) 120)⟩,⟨⟨(R u87 Z329 87),Z4320,(R u87 Z329 87),(R u87 Z329 87)⟩,⟨Z1335,Z5986,Z1335,Z1335⟩,⟨(R u45 Z2300 45),(R (R (R Z7387 u16 16) u64 64) u104 104),(R u45 Z2300 45),(R u45 Z2300 45)⟩,(R (R Z3180 u30 30) u64 64)⟩,⟨⟨(R u107 Z556 107),(R (R (R Z4912 u12 12) u76 76) u78 78),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u93 (R u87 Z1613 87) 93),(R (R Z6498 u30 30) u94 94),(R u93 (R u87 Z1613 87) 93),(R u93 (R u87 Z1613 87) 93)⟩,⟨(R u49 Z2492 49),(R (R (R Z7634 u30 30) u88 88) u94 94),(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3412⟩,⟨⟨Z926,(R (R Z5046 u12 12) u76 76),Z926,Z926⟩,⟨Z1866,(R Z6872 u104 104),Z1866,Z1866⟩,⟨Z2670,(R (R Z7807 u64 64) u104 104),Z2670,Z2670⟩,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3684,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z933,(R Z5058 u78 78),Z933,Z933⟩,⟨Z1879,(R (R Z6892 u30 30) u94 94),Z1879,Z1879⟩,(R u49 Z2688 49)⟩,⟨⟨Z173,Z3885,Z173,Z173⟩,⟨Z1105,Z5270,Z1105,Z1105⟩,⟨Z2067,(R Z7173 u16 16),Z2067,Z2067⟩,(R u49 Z2902 49)⟩,⟨⟨(R u87 Z334 87),Z4448,(R u87 Z334 87),(R u87 Z334 87)⟩,⟨Z1343,Z6036,Z1343,Z1343⟩,⟨(R u45 Z2309 45),Z7401,(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3185⟩,⟨⟨(R u45 Z627 45),(R (R (R Z4919 u12 12) u76 76) u78 78),(R u45 Z627 45),(R u45 Z627 45)⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),Z6554,(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,⟨(R u113 Z2506 113),(R (R (R Z7652 u30 30) u88 88) u94 94),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3452⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3756,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z996,(R Z5086 u78 78),Z996,Z996⟩,⟨(R u109 Z1930 109),Z6961,(R u109 Z1930 109),(R u109 Z1930 109)⟩,(R Z2756 u56 56)⟩,⟨⟨(R u1 Z206 1),(R (R Z4060 u12 12) u76 76),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u87 Z1186 87),Z5382,(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z2178,(R (R Z7295 u16 16) u88 88),Z2178,Z2178⟩,(R u60 Z2958 60)⟩,⟨⟨Z365,Z4632,Z365,Z365⟩,⟨(R (R u27 Z1383 27) u59 59),Z6194,(R (R u27 Z1383 27) u59 59),(R (R u27 Z1383 27) u59 59)⟩,⟨(R u109 Z2326 109),Z7449,(R u109 Z2326 109),(R u109 Z2326 109)⟩,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R Z748 u16 16),(R (R Z4944 u12 12) u76 76),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z6688 u64 64),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2523 49),(R (R Z7697 u30 30) u94 94),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3498⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3800,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1019,(R Z5156 u78 78),Z1019,Z1019⟩,⟨Z1979,(R (R Z7007 u30 30) u94 94),Z1979,Z1979⟩,Z2779⟩,⟨⟨Z268,(R (R Z4098 u12 12) u76 76),Z268,Z268⟩,⟨Z1215,Z5616,Z1215,Z1215⟩,⟨(R u107 Z2226 107),(R (R Z7336 u16 16) u88 88),(R u107 Z2226 107),(R u107 Z2226 107)⟩,(R Z2996 u124 124)⟩,⟨⟨(R u1 Z414 1),(R (R Z4750 u12 12) u76 76),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R (R (R Z1464 u76 76) u91 91) u124 124),(R Z6286 u16 16),(R (R (R Z1464 u76 76) u91 91) u124 124),(R (R (R Z1464 u76 76) u91 91) u124 124)⟩,⟨(R u109 Z2358 109),(R (R (R Z7503 u30 30) u88 88) u94 94),(R u109 Z2358 109),(R u109 Z2358 109)⟩,(R u120 Z3305 120)⟩,⟨⟨Z813,(R (R Z4983 u12 12) u76 76),Z813,Z813⟩,⟨Z1779,Z6788,Z1779,Z1779⟩,⟨(R u113 Z2555 113),(R Z7757 u104 104),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3551⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3861,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1067 u29 29),(R Z5178 u78 78),(R Z1067 u29 29),(R Z1067 u29 29)⟩,⟨Z2034,(R (R Z7098 u30 30) u94 94),Z2034,Z2034⟩,(R u120 Z2821 120)⟩,⟨⟨(R Z297 u78 78),(R Z4160 u78 78),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1309,Z5788,Z1309,Z1309⟩,⟨(R u43 Z2243 43),(R (R (R Z7366 u16 16) u30 30) u94 94),(R u43 Z2243 43),(R u43 Z2243 43)⟩,(R u109 Z3134 109)⟩,⟨⟨Z505,Z4798,Z505,Z505⟩,⟨(R u27 Z1578 27),Z6382,(R u27 Z1578 27),(R u27 Z1578 27)⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z7568 u88 88),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3359⟩,⟨⟨Z894,(R (R Z5028 u12 12) u76 76),Z894,Z894⟩,⟨Z1837,(R Z6847 u64 64),Z1837,Z1837⟩,⟨(R u113 Z2617 113),(R (R (R Z7784 u30 30) u94 94) u104 104),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3696,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u87 Z968 87),(R Z5066 u78 78),(R u87 Z968 87),(R u87 Z968 87)⟩,⟨(R Z1886 u104 104),(R Z6916 u64 64),(R Z1886 u104 104),(R Z1886 u104 104)⟩,(R u113 Z2708 113)⟩,⟨⟨Z180,(R (R Z3976 u12 12) u76 76),Z180,Z180⟩,⟨Z1114,Z5276,Z1114,Z1114⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R (R Z7229 u30 30) u88 88) u94 94),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,(R u113 Z2924 113)⟩,⟨⟨(R u87 Z342 87),Z4558,(R u87 Z342 87),(R u87 Z342 87)⟩,⟨Z1353,Z6076,Z1353,Z1353⟩,⟨(R u109 Z2313 109),(R Z7410 u64 64),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3196⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4924 u12 12) u76 76),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1657,(R (R Z6576 u30 30) u94 94),Z1657,Z1657⟩,⟨(R u113 Z2510 113),(R (R (R Z7656 u30 30) u88 88) u94 94),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3458⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3761,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1000,(R Z5095 u78 78),Z1000,Z1000⟩,⟨Z1949,(R (R Z6981 u64 64) u88 88),Z1949,Z1949⟩,(R u120 Z2764 120)⟩,⟨⟨(R u65 Z227 65),(R (R Z4064 u12 12) u76 76),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u87 Z1190 87),Z5388,(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2197,(R (R Z7301 u16 16) u104 104),Z2197,Z2197⟩,(R u60 Z2962 60)⟩,⟨⟨(R Z375 u16 16),(R (R (R Z4733 u12 12) u76 76) u78 78),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R u27 Z1414 27),(R Z6238 u16 16),(R u27 Z1414 27),(R u27 Z1414 27)⟩,⟨(R u45 Z2330 45),(R (R (R Z7455 u30 30) u94 94) u104 104),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3258⟩,⟨⟨Z753,(R (R Z4951 u12 12) u76 76),Z753,Z753⟩,⟨Z1754,(R (R Z6739 u30 30) u94 94),Z1754,Z1754⟩,⟨(R u49 Z2527 49),(R (R (R Z7704 u30 30) u64 64) u94 94),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3506⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3816,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1029,(R Z5160 u78 78),Z1029,Z1029⟩,⟨Z1989,(R Z7021 u64 64),Z1989,Z1989⟩,Z2801⟩,⟨⟨Z272,(R (R Z4114 u12 12) u76 76),Z272,Z272⟩,⟨(R (R Z1224 u23 23) u56 56),Z5756,(R (R Z1224 u23 23) u56 56),(R (R Z1224 u23 23) u56 56)⟩,⟨(R u107 Z2230 107),(R (R Z7341 u16 16) u88 88),(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R u107 Z3042 107)⟩,⟨⟨(R u65 Z446 65),(R Z4759 u78 78),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u93 Z1505 93),Z6312,(R u93 Z1505 93),(R u93 Z1505 93)⟩,⟨(R Z2381 u78 78),(R (R Z7522 u30 30) u94 94),(R Z2381 u78 78),(R Z2381 u78 78)⟩,Z3317⟩,⟨⟨(R (R Z826 u76 76) u78 78),(R (R Z4989 u12 12) u76 76),(R (R Z826 u76 76) u78 78),(R (R Z826 u76 76) u78 78)⟩,⟨Z1784,Z6796,Z1784,Z1784⟩,⟨Z2575,(R (R Z7771 u30 30) u94 94),Z2575,Z2575⟩,Z3564⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3868,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u87 Z1072 87),(R Z5186 u78 78),(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨(R Z2046 u104 104),(R (R Z7117 u64 64) u88 88),(R Z2046 u104 104),(R Z2046 u104 104)⟩,(R u87 Z2831 87)⟩,⟨⟨Z304,(R Z4182 u78 78),Z304,Z304⟩,⟨Z1316,Z5962,Z1316,Z1316⟩,⟨(R u60 (R u43 Z2248 43) 60),(R (R Z7376 u16 16) u64 64),(R u60 (R u43 Z2248 43) 60),(R u60 (R u43 Z2248 43) 60)⟩,(R u109 Z3143 109)⟩,⟨⟨(R Z510 u78 78),Z4837,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u93 (R u87 Z1600 87) 93),(R Z6454 u88 88),(R u93 (R u87 Z1600 87) 93),(R u93 (R u87 Z1600 87) 93)⟩,⟨(R Z2482 u104 104),(R (R Z7598 u30 30) u94 94),(R Z2482 u104 104),(R Z2482 u104 104)⟩,Z3378⟩,⟨⟨Z907,(R (R Z5035 u12 12) u76 76),Z907,Z907⟩,⟨Z1850,(R (R Z6851 u30 30) u94 94),Z1850,Z1850⟩,⟨(R u60 Z2648 60),(R (R (R Z7790 u30 30) u64 64) u94 94),(R u60 Z2648 60),(R u60 Z2648 60)⟩,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3712,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z986 u91 91),(R Z5072 u78 78),(R Z986 u91 91),(R Z986 u91 91)⟩,⟨Z1890,(R (R (R Z6923 u16 16) u30 30) u94 94),Z1890,Z1890⟩,(R u113 Z2718 113)⟩,⟨⟨(R Z189 u76 76),Z4016,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1131,Z5351,Z1131,Z1131⟩,⟨(R u109 (R u107 Z2139 107) 109),Z7255,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,(R u113 Z2937 113)⟩,⟨⟨Z348,Z4572,Z348,Z348⟩,⟨(R Z1358 u94 94),(R Z6106 u16 16),(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨(R u109 Z2317 109),(R (R (R Z7425 u30 30) u88 88) u94 94),(R u109 Z2317 109),(R u109 Z2317 109)⟩,(R Z3206 u94 94)⟩,⟨⟨(R (R Z694 u16 16) u30 30),(R (R Z4930 u12 12) u76 76),(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨(R (R Z1672 u88 88) u94 94),(R (R Z6584 u30 30) u94 94),(R (R Z1672 u88 88) u94 94),(R (R Z1672 u88 88) u94 94)⟩,⟨(R u113 Z2514 113),(R (R Z7667 u88 88) u104 104),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3464⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3765,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1004,(R Z5121 u78 78),Z1004,Z1004⟩,⟨Z1962,Z6999,Z1962,Z1962⟩,(R u120 Z2771 120)⟩,⟨⟨(R u65 Z237 65),(R (R Z4072 u12 12) u76 76),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u87 Z1194 87),Z5411,(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z2202,(R (R (R Z7311 u16 16) u30 30) u94 94),Z2202,Z2202⟩,Z2982⟩,⟨⟨Z381,(R (R Z4738 u12 12) u76 76),Z381,Z381⟩,⟨(R u60 (R u27 Z1422 27) 60),(R Z6254 u16 16),(R u60 (R u27 Z1422 27) 60),(R u60 (R u27 Z1422 27) 60)⟩,⟨(R u45 Z2334 45),(R (R (R Z7460 u30 30) u64 64) u94 94),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3263⟩,⟨⟨Z762,(R (R Z4958 u12 12) u76 76),Z762,Z762⟩,⟨Z1769,(R (R Z6767 u16 16) u88 88),Z1769,Z1769⟩,⟨(R u49 Z2531 49),(R (R Z7736 u30 30) u94 94),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3522⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3825,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1036 u88 88),(R Z5166 u78 78),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R Z1993 u104 104),(R Z7036 u64 64),(R Z1993 u104 104),(R Z1993 u104 104)⟩,(R (R Z2811 u23 23) u56 56)⟩,⟨⟨Z283,(R (R Z4120 u12 12) u76 76),Z283,Z283⟩,⟨Z1254,Z5763,Z1254,Z1254⟩,⟨(R u107 Z2235 107),(R Z7354 u16 16),(R u107 Z2235 107),(R u107 Z2235 107)⟩,(R (R u60 (R Z3073 u59 59) 60) u64 64)⟩,⟨⟨Z466,(R Z4766 u78 78),Z466,Z466⟩,⟨(R u93 Z1510 93),Z6330,(R u93 Z1510 93),(R u93 Z1510 93)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R (R (R Z7533 u30 30) u94 94) u104 104),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3323⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z5014 u12 12) u76 76),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u43 Z1802 43),(R (R Z6809 u30 30) u94 94),(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u113 Z2602 113),(R (R (R Z7775 u30 30) u64 64) u94 94),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3613⟩⟩,⟨⟨⟨Z154,Z3876,Z154,Z154⟩,⟨(R u93 (R u87 Z1083 87) 93),Z5199,(R u93 (R u87 Z1083 87) 93),(R u93 (R u87 Z1083 87) 93)⟩,⟨Z2051,(R Z7136 u64 64),Z2051,Z2051⟩,(R u120 Z2871 120)⟩,⟨⟨(R Z324 u23 23),Z4278,(R Z324 u23 23),(R Z324 u23 23)⟩,⟨Z1323,Z5974,Z1323,Z1323⟩,⟨(R u107 Z2273 107),(R (R Z7383 u16 16) u104 104),(R u107 Z2273 107),(R u107 Z2273 107)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨(R u43 (R u27 Z531 27) 43),(R (R (R Z4906 u12 12) u76 76) u78 78),(R u43 (R u27 Z531 27) 43),(R u43 (R u27 Z531 27) 43)⟩,⟨(R u87 Z1607 87),(R (R (R Z6460 u30 30) u88 88) u94 94),(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨(R Z2486 u104 104),(R (R Z7602 u30 30) u94 94),(R Z2486 u104 104),(R Z2486 u104 104)⟩,Z3388⟩,⟨⟨Z922,(R (R Z5041 u12 12) u76 76),Z922,Z922⟩,⟨Z1859,(R (R (R Z6855 u30 30) u64 64) u94 94),Z1859,Z1859⟩,⟨Z2664,(R (R (R Z7795 u30 30) u64 64) u94 94),Z2664,Z2664⟩,Z3656⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3718,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z992,(R Z5080 u78 78),Z992,Z992⟩,⟨(R u45 Z1905 45),Z6936,(R u45 Z1905 45),(R u45 Z1905 45)⟩,Z2731⟩,⟨⟨(R Z193 u76 76),(R (R (R Z4052 u12 12) u76 76) u78 78),(R Z193 u76 76),(R Z193 u76 76)⟩,⟨(R (R Z1145 u88 88) u94 94),Z5376,(R (R Z1145 u88 88) u94 94),(R (R Z1145 u88 88) u94 94)⟩,⟨Z2173,(R (R Z7263 u30 30) u94 94),Z2173,Z2173⟩,(R u60 Z2949 60)⟩,⟨⟨Z357,Z4592,Z357,Z357⟩,⟨(R u27 Z1365 27),(R (R Z6136 u30 30) u94 94),(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u109 Z2322 109),(R (R Z7435 u30 30) u94 94),(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R Z3210 u94 94)⟩,⟨⟨Z724,(R (R Z4936 u12 12) u76 76),Z724,Z724⟩,⟨(R (R Z1677 u88 88) u94 94),(R (R Z6594 u30 30) u94 94),(R (R Z1677 u88 88) u94 94),(R (R Z1677 u88 88) u94 94)⟩,⟨(R u113 Z2518 113),(R (R Z7681 u64 64) u88 88),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3489⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3793,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1008,(R Z5149 u78 78),Z1008,Z1008⟩,⟨Z1968,(R (R (R Z7003 u30 30) u94 94) u104 104),Z1968,Z1968⟩,(R u120 Z2775 120)⟩,⟨⟨Z261,(R (R Z4084 u12 12) u76 76),Z261,Z261⟩,⟨(R (R u87 Z1198 87) u88 88),Z5482,(R (R u87 Z1198 87) u88 88),(R (R u87 Z1198 87) u88 88)⟩,⟨Z2206,(R (R Z7320 u16 16) u88 88),Z2206,Z2206⟩,Z2992⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R (R Z4744 u12 12) u76 76),(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨Z1450,(R (R Z6270 u16 16) u104 104),Z1450,Z1450⟩,⟨(R u45 Z2338 45),(R Z7482 u64 64),(R u45 Z2338 45),(R u45 Z2338 45)⟩,(R u120 Z3298 120)⟩,⟨⟨Z775,(R (R Z4964 u12 12) u76 76),Z775,Z775⟩,⟨Z1774,Z6779,Z1774,Z1774⟩,⟨(R u113 Z2551 113),(R (R (R Z7740 u30 30) u64 64) u94 94),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3545⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3854,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1041 u88 88),(R Z5172 u78 78),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z2017,(R (R Z7062 u16 16) u104 104),Z2017,Z2017⟩,(R u120 (R u87 Z2817 87) 120)⟩,⟨⟨Z292,(R Z4150 u78 78),Z292,Z292⟩,⟨Z1290,Z5773,Z1290,Z1290⟩,⟨(R u107 Z2239 107),(R (R (R Z7362 u16 16) u30 30) u94 94),(R u107 Z2239 107),(R u107 Z2239 107)⟩,(R (R u60 (R Z3077 u59 59) 60) u64 64)⟩,⟨⟨(R Z480 u12 12),Z4791,(R Z480 u12 12),(R Z480 u12 12)⟩,⟨(R (R u93 Z1516 93) u94 94),(R Z6356 u88 88),(R (R u93 Z1516 93) u94 94),(R (R u93 Z1516 93) u94 94)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R (R (R Z7538 u30 30) u64 64) u94 94),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3351⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z5020 u12 12) u76 76),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u107 Z1827 107),(R (R Z6828 u64 64) u88 88),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2612 113),(R (R Z7779 u30 30) u94 94),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3618⟩⟩,⟨⟨⟨Z164,Z3881,Z164,Z164⟩,⟨Z1098,Z5242,Z1098,Z1098⟩,⟨Z2058,(R (R Z7143 u30 30) u94 94),Z2058,Z2058⟩,(R u120 (R (R Z2890 u88 88) u104 104) 120)⟩,⟨⟨Z330,Z4340,Z330,Z330⟩,⟨Z1336,Z5992,Z1336,Z1336⟩,⟨(R u45 Z2301 45),(R Z7388 u16 16),(R u45 Z2301 45),(R u45 Z2301 45)⟩,(R (R Z3181 u30 30) u64 64)⟩,⟨⟨(R (R Z559 u76 76) u91 91),(R (R (R Z4913 u12 12) u76 76) u78 78),(R (R Z559 u76 76) u91 91),(R (R Z559 u76 76) u91 91)⟩,⟨(R u93 Z1614 93),(R (R Z6534 u30 30) u94 94),(R u93 Z1614 93),(R u93 Z1614 93)⟩,⟨(R u49 Z2495 49),(R (R (R Z7643 u30 30) u88 88) u94 94),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3413⟩,⟨⟨Z927,(R (R Z5049 u12 12) u76 76),Z927,Z927⟩,⟨Z1867,(R Z6877 u64 64),Z1867,Z1867⟩,⟨(R u120 Z2673 120),(R Z7811 u64 64),(R u120 Z2673 120),(R u120 Z2673 120)⟩,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3690,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z934,(R Z5060 u78 78),Z934,Z934⟩,⟨Z1883,(R Z6895 u104 104),Z1883,Z1883⟩,(R u49 Z2692 49)⟩,⟨⟨Z174,Z3886,Z174,Z174⟩,⟨Z1107,Z5271,Z1107,Z1107⟩,⟨(R Z2072 u56 56),(R (R (R Z7179 u16 16) u30 30) u94 94),(R Z2072 u56 56),(R Z2072 u56 56)⟩,(R u49 Z2911 49)⟩,⟨⟨Z335,Z4452,Z335,Z335⟩,⟨Z1347,(R (R Z6066 u30 30) u94 94),Z1347,Z1347⟩,⟨(R u45 Z2310 45),(R (R Z7402 u30 30) u94 94),(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3186⟩,⟨⟨(R u109 Z657 109),(R (R (R Z4920 u12 12) u76 76) u78 78),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),Z6558,(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨(R u113 Z2507 113),(R (R (R Z7653 u30 30) u88 88) u94 94),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3454⟩⟩,⟨⟨⟨Z35,Z3758,Z35,Z35⟩,⟨Z997,(R Z5087 u78 78),Z997,Z997⟩,⟨(R u109 Z1931 109),(R (R Z6962 u30 30) u94 94),(R u109 Z1931 109),(R u109 Z1931 109)⟩,(R Z2757 u56 56)⟩,⟨⟨(R u65 Z221 65),(R (R Z4061 u12 12) u76 76),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u87 Z1187 87),Z5383,(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z2193,(R Z7297 u16 16),Z2193,Z2193⟩,(R u60 Z2959 60)⟩,⟨⟨Z366,Z4648,Z366,Z366⟩,⟨(R (R u27 Z1384 27) u59 59),(R (R Z6198 u30 30) u94 94),(R (R u27 Z1384 27) u59 59),(R (R u27 Z1384 27) u59 59)⟩,⟨(R u109 Z2327 109),(R Z7452 u64 64),(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3244⟩,⟨⟨(R Z749 u16 16),(R (R Z4946 u12 12) u76 76),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z6722 u30 30) u94 94),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2524 49),(R (R (R Z7699 u30 30) u94 94) u104 104),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3500⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3810,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1023,(R Z5157 u78 78),Z1023,Z1023⟩,⟨Z1986,(R (R (R Z7008 u30 30) u64 64) u94 94),Z1986,Z1986⟩,Z2780⟩,⟨⟨Z269,(R (R Z4100 u12 12) u76 76),Z269,Z269⟩,⟨Z1218,Z5753,Z1218,Z1218⟩,⟨(R u107 Z2227 107),(R (R (R Z7337 u16 16) u88 88) u104 104),(R u107 Z2227 107),(R u107 Z2227 107)⟩,Z2997⟩,⟨⟨(R u65 Z434 65),(R Z4752 u78 78),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R (R Z1465 u76 76) u124 124),Z6294,(R (R Z1465 u76 76) u124 124),(R (R Z1465 u76 76) u124 124)⟩,⟨(R u109 Z2360 109),(R Z7507 u88 88),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3306⟩,⟨⟨Z823,(R (R Z4984 u12 12) u76 76),Z823,Z823⟩,⟨Z1780,Z6789,Z1780,Z1780⟩,⟨(R u113 Z2556 113),(R (R Z7758 u64 64) u104 104),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3553⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3863,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R Z1068 u23 23) u29 29),(R Z5181 u78 78),(R (R Z1068 u23 23) u29 29),(R (R Z1068 u23 23) u29 29)⟩,⟨Z2038,(R Z7108 u88 88),Z2038,Z2038⟩,(R u120 (R u87 Z2822 87) 120)⟩,⟨⟨(R Z298 u78 78),(R Z4168 u78 78),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1310,Z5802,Z1310,Z1310⟩,⟨(R u43 Z2244 43),(R (R (R Z7367 u16 16) u30 30) u94 94),(R u43 Z2244 43),(R u43 Z2244 43)⟩,(R u109 Z3137 109)⟩,⟨⟨(R (R Z506 u76 76) u78 78),Z4806,(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,⟨(R u27 Z1579 27),(R Z6400 u64 64),(R u27 Z1579 27),(R u27 Z1579 27)⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R (R Z7569 u30 30) u88 88) u94 94),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3372⟩,⟨⟨Z904,(R (R Z5030 u12 12) u76 76),Z904,Z904⟩,⟨Z1840,(R (R Z6848 u30 30) u94 94),Z1840,Z1840⟩,⟨Z2626,(R (R (R Z7785 u30 30) u94 94) u104 104),Z2626,Z2626⟩,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3707,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u87 Z969 87),(R Z5067 u78 78),(R u87 Z969 87),(R u87 Z969 87)⟩,⟨Z1887,(R Z6917 u16 16),Z1887,Z1887⟩,(R u113 Z2712 113)⟩,⟨⟨Z183,(R Z3980 u78 78),Z183,Z183⟩,⟨(R Z1120 u30 30),Z5305,(R Z1120 u30 30),(R Z1120 u30 30)⟩,⟨(R u45 (R u43 Z2114 43) 45),(R (R Z7237 u64 64) u88 88),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,(R u113 Z2928 113)⟩,⟨⟨(R u87 Z343 87),Z4560,(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R Z1354 u94 94),(R Z6077 u104 104),(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨(R u109 Z2314 109),Z7413,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3198⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4927 u12 12) u76 76),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1658,(R (R (R Z6578 u30 30) u94 94) u104 104),Z1658,Z1658⟩,⟨(R u113 Z2511 113),(R (R (R Z7657 u30 30) u88 88) u94 94),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3460⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3762,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1001,(R Z5096 u78 78),Z1001,Z1001⟩,⟨Z1955,(R (R Z6983 u30 30) u94 94),Z1955,Z1955⟩,Z2768⟩,⟨⟨(R u65 Z231 65),(R (R Z4069 u12 12) u76 76),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u87 Z1191 87),Z5389,(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨Z2198,(R Z7302 u16 16),Z2198,Z2198⟩,Z2965⟩,⟨⟨(R Z377 u16 16),(R (R Z4734 u12 12) u76 76),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R u60 (R u27 Z1417 27) 60),(R Z6240 u16 16),(R u60 (R u27 Z1417 27) 60),(R u60 (R u27 Z1417 27) 60)⟩,⟨(R u45 Z2331 45),(R (R Z7456 u30 30) u94 94),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3260⟩,⟨⟨Z755,(R (R Z4953 u12 12) u76 76),Z755,Z755⟩,⟨Z1755,(R (R Z6755 u30 30) u94 94),Z1755,Z1755⟩,⟨(R u49 Z2528 49),(R (R Z7733 u30 30) u94 94),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3517⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3817,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1030,(R Z5163 u78 78),Z1030,Z1030⟩,⟨(R Z1990 u104 104),(R Z7025 u104 104),(R Z1990 u104 104),(R Z1990 u104 104)⟩,Z2804⟩,⟨⟨Z273,(R (R Z4115 u12 12) u76 76),Z273,Z273⟩,⟨(R (R Z1225 u23 23) u56 56),Z5759,(R (R Z1225 u23 23) u56 56),(R (R Z1225 u23 23) u56 56)⟩,⟨(R u107 Z2232 107),(R (R (R Z7342 u16 16) u64 64) u88 88),(R u107 Z2232 107),(R u107 Z2232 107)⟩,(R (R Z3047 u91 91) u124 124)⟩,⟨⟨(R u65 Z449 65),(R Z4760 u78 78),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u93 Z1506 93),(R (R Z6314 u30 30) u94 94),(R u93 Z1506 93),(R u93 Z1506 93)⟩,⟨(R u45 (R u43 Z2383 43) 45),Z7526,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3318⟩,⟨⟨(R Z827 u78 78),(R (R Z4990 u12 12) u76 76),(R Z827 u78 78),(R Z827 u78 78)⟩,⟨(R u43 Z1789 43),(R (R Z6797 u30 30) u94 94),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2576 49),(R (R Z7772 u30 30) u94 94),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3572⟩⟩,⟨⟨⟨Z139,Z3873,Z139,Z139⟩,⟨(R u93 Z1076 93),(R Z5192 u78 78),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z2047 u104 104),(R (R Z7119 u30 30) u94 94),(R Z2047 u104 104),(R Z2047 u104 104)⟩,(R u87 Z2833 87)⟩,⟨⟨Z309,(R Z4186 u78 78),Z309,Z309⟩,⟨Z1317,(R Z5966 u16 16),Z1317,Z1317⟩,⟨(R u60 (R u43 Z2250 43) 60),(R (R Z7377 u16 16) u104 104),(R u60 (R u43 Z2250 43) 60),(R u60 (R u43 Z2250 43) 60)⟩,(R u109 Z3145 109)⟩,⟨⟨(R (R Z511 u76 76) u78 78),Z4860,(R (R Z511 u76 76) u78 78),(R (R Z511 u76 76) u78 78)⟩,⟨(R u93 Z1601 93),(R Z6456 u88 88),(R u93 Z1601 93),(R u93 Z1601 93)⟩,⟨(R Z2483 u104 104),(R (R (R Z7599 u30 30) u94 94) u104 104),(R Z2483 u104 104),(R Z2483 u104 104)⟩,Z3380⟩,⟨⟨Z908,(R (R Z5036 u12 12) u76 76),Z908,Z908⟩,⟨Z1852,(R (R Z6852 u30 30) u94 94),Z1852,Z1852⟩,⟨(R Z2651 u56 56),(R (R Z7791 u30 30) u94 94),(R Z2651 u56 56),(R Z2651 u56 56)⟩,Z3652⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3713,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z989,(R Z5075 u78 78),Z989,Z989⟩,⟨(R u45 Z1892 45),(R (R Z6926 u16 16) u104 104),(R u45 Z1892 45),(R u45 Z1892 45)⟩,(R u113 Z2719 113)⟩,⟨⟨Z190,Z4020,Z190,Z190⟩,⟨Z1140,Z5373,Z1140,Z1140⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z7256 u64 64),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,Z2942⟩,⟨⟨Z353,Z4582,Z353,Z353⟩,⟨(R Z1359 u94 94),Z6110,(R Z1359 u94 94),(R Z1359 u94 94)⟩,⟨(R u109 Z2319 109),(R Z7429 u88 88),(R u109 Z2319 109),(R u109 Z2319 109)⟩,(R Z3207 u94 94)⟩,⟨⟨(R (R Z695 u16 16) u30 30),(R (R Z4931 u12 12) u76 76),(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨(R (R Z1673 u88 88) u94 94),(R (R Z6586 u30 30) u94 94),(R (R Z1673 u88 88) u94 94),(R (R Z1673 u88 88) u94 94)⟩,⟨(R u113 Z2515 113),(R (R Z7672 u64 64) u88 88),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3465⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3769,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1005,(R Z5122 u78 78),Z1005,Z1005⟩,⟨Z1964,(R Z7000 u64 64),Z1964,Z1964⟩,(R u120 Z2772 120)⟩,⟨⟨(R u65 Z239 65),(R (R Z4081 u12 12) u76 76),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R (R u87 Z1195 87) u88 88),Z5417,(R (R u87 Z1195 87) u88 88),(R (R u87 Z1195 87) u88 88)⟩,⟨Z2203,(R (R Z7314 u16 16) u104 104),Z2203,Z2203⟩,Z2989⟩,⟨⟨Z384,(R (R Z4741 u12 12) u76 76),Z384,Z384⟩,⟨(R u60 Z1426 60),(R (R (R Z6258 u16 16) u30 30) u94 94),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u45 Z2335 45),(R Z7467 u64 64),(R u45 Z2335 45),(R u45 Z2335 45)⟩,(R u120 Z3292 120)⟩,⟨⟨Z772,(R (R Z4959 u12 12) u76 76),Z772,Z772⟩,⟨Z1770,(R (R (R Z6770 u16 16) u30 30) u94 94),Z1770,Z1770⟩,⟨(R u49 Z2532 49),(R (R Z7737 u30 30) u94 94),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3524⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3830,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1037 u88 88),(R Z5167 u78 78),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1994,(R (R Z7044 u30 30) u94 94),Z1994,Z1994⟩,(R (R Z2812 u23 23) u56 56)⟩,⟨⟨Z285,(R Z4122 u78 78),Z285,Z285⟩,⟨(R Z1279 u29 29),Z5766,(R Z1279 u29 29),(R Z1279 u29 29)⟩,⟨(R u107 Z2236 107),(R Z7357 u16 16),(R u107 Z2236 107),(R u107 Z2236 107)⟩,(R (R u60 (R Z3074 u59 59) 60) u64 64)⟩,⟨⟨Z476,(R Z4767 u78 78),Z476,Z476⟩,⟨(R (R u93 Z1513 93) u94 94),Z6332,(R (R u93 Z1513 93) u94 94),(R (R u93 Z1513 93) u94 94)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R (R Z7534 u30 30) u94 94),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,Z3324⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z5015 u12 12) u76 76),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u107 Z1815 107),(R Z6819 u88 88),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2603 113),(R (R (R Z7776 u30 30) u94 94) u104 104),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3614⟩⟩,⟨⟨⟨Z160,Z3878,Z160,Z160⟩,⟨(R u87 Z1084 87),Z5203,(R u87 Z1084 87),(R u87 Z1084 87)⟩,⟨Z2053,(R (R Z7138 u30 30) u94 94),Z2053,Z2053⟩,(R u120 Z2877 120)⟩,⟨⟨(R Z325 u23 23),Z4294,(R Z325 u23 23),(R Z325 u23 23)⟩,⟨Z1327,Z5976,Z1327,Z1327⟩,⟨(R (R Z2294 u76 76) u124 124),(R (R Z7385 u16 16) u104 104),(R (R Z2294 u76 76) u124 124),(R (R Z2294 u76 76) u124 124)⟩,Z3158⟩,⟨⟨(R u43 (R u27 Z532 27) 43),(R (R (R Z4908 u12 12) u76 76) u78 78),(R u43 (R u27 Z532 27) 43),(R u43 (R u27 Z532 27) 43)⟩,⟨Z1608,(R Z6476 u88 88),Z1608,Z1608⟩,⟨(R u49 Z2490 49),(R (R Z7603 u30 30) u94 94),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3390⟩,⟨⟨Z923,(R (R Z5042 u12 12) u76 76),Z923,Z923⟩,⟨Z1862,(R Z6862 u64 64),Z1862,Z1862⟩,⟨(R u120 Z2666 120),(R (R (R Z7796 u30 30) u64 64) u94 94),(R u120 Z2666 120),(R u120 Z2666 120)⟩,Z3671⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3719,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z993,(R Z5081 u78 78),Z993,Z993⟩,⟨(R u109 Z1918 109),(R (R Z6937 u30 30) u94 94),(R u109 Z1918 109),(R u109 Z1918 109)⟩,Z2734⟩,⟨⟨Z194,(R (R Z4053 u12 12) u76 76),Z194,Z194⟩,⟨(R Z1146 u94 94),Z5377,(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨Z2175,(R (R (R Z7264 u30 30) u64 64) u94 94),Z2175,Z2175⟩,(R u60 Z2950 60)⟩,⟨⟨Z359,Z4596,Z359,Z359⟩,⟨(R u27 Z1366 27),(R Z6170 u16 16),(R u27 Z1366 27),(R u27 Z1366 27)⟩,⟨(R u109 Z2323 109),(R (R Z7444 u30 30) u94 94),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3211⟩,⟨⟨Z736,(R (R Z4937 u12 12) u76 76),Z736,Z736⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R (R Z6598 u30 30) u64 64) u94 94),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2519 113),(R (R Z7684 u64 64) u88 88),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3491⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3794,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1009,(R Z5151 u78 78),Z1009,Z1009⟩,⟨Z1969,(R (R Z7004 u30 30) u94 94),Z1969,Z1969⟩,(R u120 Z2776 120)⟩,⟨⟨Z262,(R (R Z4088 u12 12) u76 76),Z262,Z262⟩,⟨(R (R u87 Z1199 87) u88 88),Z5502,(R (R u87 Z1199 87) u88 88),(R (R u87 Z1199 87) u88 88)⟩,⟨(R u43 Z2214 43),(R (R (R Z7323 u16 16) u30 30) u94 94),(R u43 Z2214 43),(R u43 Z2214 43)⟩,(R Z2993 u124 124)⟩,⟨⟨(R (R Z403 u88 88) u104 104),(R (R Z4745 u12 12) u76 76),(R (R Z403 u88 88) u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨(R (R Z1461 u91 91) u124 124),(R (R Z6272 u16 16) u104 104),(R (R Z1461 u91 91) u124 124),(R (R Z1461 u91 91) u124 124)⟩,⟨(R u45 Z2339 45),(R Z7485 u64 64),(R u45 Z2339 45),(R u45 Z2339 45)⟩,(R u120 Z3299 120)⟩,⟨⟨Z776,(R (R Z4965 u12 12) u76 76),Z776,Z776⟩,⟨Z1775,(R Z6781 u88 88),Z1775,Z1775⟩,⟨(R u113 Z2552 113),(R Z7747 u64 64),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3546⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3858,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1042,(R Z5173 u78 78),Z1042,Z1042⟩,⟨Z2018,(R (R Z7073 u30 30) u94 94),Z2018,Z2018⟩,(R u120 Z2818 120)⟩,⟨⟨(R Z294 u78 78),(R Z4152 u78 78),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u93 Z1299 93),Z5774,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u107 Z2240 107),(R (R (R Z7363 u16 16) u30 30) u94 94),(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z3105⟩,⟨⟨(R Z483 u12 12),Z4792,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R (R u93 Z1517 93) u94 94),Z6362,(R (R u93 Z1517 93) u94 94),(R (R u93 Z1517 93) u94 94)⟩,⟨Z2435,(R Z7560 u64 64),Z2435,Z2435⟩,Z3352⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z5023 u12 12) u76 76),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u107 Z1828 107),(R (R Z6839 u30 30) u94 94),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2613 113),(R (R (R Z7781 u30 30) u64 64) u94 94),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3619⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3882,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1099,Z5246,Z1099,Z1099⟩,⟨Z2060,(R (R (R Z7144 u30 30) u64 64) u94 94),Z2060,Z2060⟩,(R u120 (R (R Z2891 u88 88) u104 104) 120)⟩,⟨⟨Z331,Z4352,Z331,Z331⟩,⟨Z1337,(R (R Z5994 u30 30) u94 94),Z1337,Z1337⟩,⟨(R u45 Z2306 45),(R (R Z7391 u16 16) u64 64),(R u45 Z2306 45),(R u45 Z2306 45)⟩,(R (R Z3182 u30 30) u64 64)⟩,⟨⟨Z618,(R (R (R Z4914 u12 12) u76 76) u78 78),Z618,Z618⟩,⟨(R u87 Z1618 87),(R Z6546 u104 104),(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u49 Z2499 49),(R (R Z7646 u88 88) u104 104),(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3415⟩,⟨⟨Z930,(R (R Z5050 u12 12) u76 76),Z930,Z930⟩,⟨Z1873,(R Z6883 u64 64),Z1873,Z1873⟩,⟨(R Z2678 u124 124),(R Z7817 u64 64),(R Z2678 u124 124),(R Z2678 u124 124)⟩,Z3679⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3691,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z936,(R Z5064 u78 78),Z936,Z936⟩,⟨(R Z1884 u104 104),(R Z6900 u64 64),(R Z1884 u104 104),(R Z1884 u104 104)⟩,(R u49 Z2693 49)⟩,⟨⟨Z177,(R (R Z3973 u12 12) u76 76),Z177,Z177⟩,⟨Z1108,Z5272,Z1108,Z1108⟩,⟨(R Z2074 u56 56),(R (R Z7193 u30 30) u94 94),(R Z2074 u56 56),(R Z2074 u56 56)⟩,(R Z2916 u59 59)⟩,⟨⟨(R u87 Z336 87),Z4464,(R u87 Z336 87),(R u87 Z336 87)⟩,⟨Z1348,(R (R Z6068 u30 30) u94 94),Z1348,Z1348⟩,⟨(R u45 Z2311 45),Z7406,(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z3189⟩,⟨⟨(R u109 Z659 109),(R (R Z4921 u12 12) u76 76),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R (R Z1650 u16 16) u64 64),(R (R Z6570 u30 30) u94 94),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u113 Z2508 113),(R (R (R (R Z7654 u30 30) u88 88) u94 94) u104 104),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3455⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3759,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z998,(R Z5093 u78 78),Z998,Z998⟩,⟨Z1939,(R Z6972 u88 88),Z1939,Z1939⟩,(R u120 Z2762 120)⟩,⟨⟨(R u65 Z225 65),(R (R Z4062 u12 12) u76 76),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u87 Z1188 87),Z5384,(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z2195,(R (R (R Z7298 u16 16) u30 30) u94 94),Z2195,Z2195⟩,(R u60 Z2960 60)⟩,⟨⟨Z369,Z4688,Z369,Z369⟩,⟨(R (R u27 Z1385 27) u59 59),Z6202,(R (R u27 Z1385 27) u59 59),(R (R u27 Z1385 27) u59 59)⟩,⟨(R u109 Z2328 109),(R (R Z7453 u30 30) u94 94),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3252⟩,⟨⟨Z751,(R (R Z4947 u12 12) u76 76),Z751,Z751⟩,⟨Z1731,(R Z6730 u64 64),Z1731,Z1731⟩,⟨(R u49 Z2525 49),(R (R Z7701 u30 30) u94 94),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3501⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3811,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1024,(R Z5158 u78 78),Z1024,Z1024⟩,⟨Z1987,(R Z7015 u64 64),Z1987,Z1987⟩,Z2785⟩,⟨⟨Z270,(R (R Z4104 u12 12) u76 76),Z270,Z270⟩,⟨(R Z1222 u23 23),Z5754,(R Z1222 u23 23),(R Z1222 u23 23)⟩,⟨(R u107 Z2228 107),(R (R Z7338 u16 16) u88 88),(R u107 Z2228 107),(R u107 Z2228 107)⟩,(R Z2998 u124 124)⟩,⟨⟨(R u65 Z437 65),(R Z4753 u78 78),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u93 Z1503 93),Z6296,(R u93 Z1503 93),(R u93 Z1503 93)⟩,⟨(R u109 Z2361 109),(R (R Z7511 u64 64) u88 88),(R u109 Z2361 109),(R u109 Z2361 109)⟩,(R u120 Z3310 120)⟩,⟨⟨(R (R Z824 u76 76) u78 78),(R (R Z4985 u12 12) u76 76),(R (R Z824 u76 76) u78 78),(R (R Z824 u76 76) u78 78)⟩,⟨Z1781,(R Z6792 u64 64),Z1781,Z1781⟩,⟨(R u113 Z2557 113),(R Z7762 u64 64),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3557⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3864,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u93 (R u87 Z1070 87) 93),(R Z5182 u78 78),(R u93 (R u87 Z1070 87) 93),(R u93 (R u87 Z1070 87) 93)⟩,⟨(R Z2043 u104 104),(R (R (R Z7109 u30 30) u88 88) u94 94),(R Z2043 u104 104),(R Z2043 u104 104)⟩,(R u120 (R u87 Z2823 87) 120)⟩,⟨⟨(R Z299 u78 78),(R Z4170 u78 78),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1311,Z5838,Z1311,Z1311⟩,⟨(R u60 (R u43 Z2245 43) 60),(R (R (R Z7368 u16 16) u30 30) u94 94),(R u60 (R u43 Z2245 43) 60),(R u60 (R u43 Z2245 43) 60)⟩,(R u109 Z3139 109)⟩,⟨⟨(R (R Z507 u76 76) u78 78),Z4812,(R (R Z507 u76 76) u78 78),(R (R Z507 u76 76) u78 78)⟩,⟨Z1582,(R (R Z6414 u30 30) u94 94),Z1582,Z1582⟩,⟨Z2477,(R (R Z7588 u30 30) u94 94),Z2477,Z2477⟩,Z3373⟩,⟨⟨Z905,(R (R Z5031 u12 12) u76 76),Z905,Z905⟩,⟨Z1843,(R (R Z6849 u30 30) u94 94),Z1843,Z1843⟩,⟨Z2628,(R (R (R (R Z7786 u30 30) u64 64) u94 94) u104 104),Z2628,Z2628⟩,Z3637⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3708,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z972,(R Z5068 u78 78),Z972,Z972⟩,⟨(R Z1888 u104 104),(R Z6919 u16 16),(R Z1888 u104 104),(R Z1888 u104 104)⟩,(R u113 Z2713 113)⟩,⟨⟨Z186,Z3986,Z186,Z186⟩,⟨Z1127,Z5306,Z1127,Z1127⟩,⟨(R u45 (R u43 Z2115 43) 45),(R (R Z7239 u30 30) u94 94),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,(R u113 Z2930 113)⟩,⟨⟨(R u87 Z345 87),Z4568,(R u87 Z345 87),(R u87 Z345 87)⟩,⟨(R Z1355 u94 94),Z6084,(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨(R u109 Z2315 109),(R (R Z7414 u30 30) u94 94),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3201⟩,⟨⟨(R (R Z692 u16 16) u30 30),(R (R Z4928 u12 12) u76 76),(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨Z1661,(R (R (R Z6580 u30 30) u94 94) u104 104),Z1661,Z1661⟩,⟨(R u113 Z2512 113),(R (R (R Z7658 u30 30) u88 88) u94 94),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3462⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3763,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1002,(R Z5097 u78 78),Z1002,Z1002⟩,⟨Z1956,(R (R Z6992 u30 30) u94 94),Z1956,Z1956⟩,Z2769⟩,⟨⟨(R u65 Z232 65),(R (R Z4070 u12 12) u76 76),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u87 Z1192 87),Z5392,(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨Z2200,(R Z7305 u16 16),Z2200,Z2200⟩,Z2978⟩,⟨⟨(R Z379 u16 16),(R (R Z4735 u12 12) u76 76),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R u27 Z1418 27),(R (R Z6246 u16 16) u88 88),(R u27 Z1418 27),(R u27 Z1418 27)⟩,⟨(R u45 Z2332 45),(R (R Z7457 u30 30) u94 94),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3261⟩,⟨⟨Z756,(R (R Z4956 u12 12) u76 76),Z756,Z756⟩,⟨Z1756,(R Z6763 u64 64),Z1756,Z1756⟩,⟨(R u49 Z2529 49),(R (R Z7734 u30 30) u94 94),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3519⟩⟩,⟨⟨⟨Z87,Z3818,Z87,Z87⟩,⟨Z1031,(R Z5164 u78 78),Z1031,Z1031⟩,⟨(R Z1991 u104 104),(R (R Z7026 u64 64) u104 104),(R Z1991 u104 104),(R Z1991 u104 104)⟩,(R (R Z2809 u23 23) u56 56)⟩,⟨⟨Z276,(R (R Z4116 u12 12) u76 76),Z276,Z276⟩,⟨(R (R Z1226 u23 23) u56 56),Z5760,(R (R Z1226 u23 23) u56 56),(R (R Z1226 u23 23) u56 56)⟩,⟨(R u107 Z2233 107),(R (R (R Z7344 u16 16) u30 30) u94 94),(R u107 Z2233 107),(R u107 Z2233 107)⟩,(R u60 Z3067 60)⟩,⟨⟨Z455,(R Z4761 u78 78),Z455,Z455⟩,⟨(R u93 Z1507 93),(R (R Z6316 u30 30) u94 94),(R u93 Z1507 93),(R u93 Z1507 93)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z7530 u64 64),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3321⟩,⟨⟨(R (R Z829 u76 76) u78 78),(R (R Z5012 u12 12) u76 76),(R (R Z829 u76 76) u78 78),(R (R Z829 u76 76) u78 78)⟩,⟨(R u43 Z1792 43),Z6801,(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u49 Z2579 49),(R (R Z7773 u30 30) u94 94),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3575⟩⟩,⟨⟨⟨Z141,Z3874,Z141,Z141⟩,⟨(R u93 Z1077 93),Z5195,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z2048,(R (R Z7128 u30 30) u94 94),Z2048,Z2048⟩,(R u120 Z2867 120)⟩,⟨⟨(R Z321 u23 23),(R Z4188 u78 78),(R Z321 u23 23),(R Z321 u23 23)⟩,⟨Z1321,(R Z5968 u16 16),Z1321,Z1321⟩,⟨(R u107 Z2269 107),(R Z7381 u16 16),(R u107 Z2269 107),(R u107 Z2269 107)⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨Z512,(R (R (R Z4904 u12 12) u76 76) u78 78),Z512,Z512⟩,⟨(R u93 Z1602 93),(R (R (R Z6457 u30 30) u88 88) u94 94),(R u93 Z1602 93),(R u93 Z1602 93)⟩,⟨Z2484,(R (R Z7600 u30 30) u94 94),Z2484,Z2484⟩,Z3382⟩,⟨⟨Z920,(R (R Z5037 u12 12) u76 76),Z920,Z920⟩,⟨Z1853,(R (R Z6853 u30 30) u94 94),Z1853,Z1853⟩,⟨(R u120 Z2660 120),(R (R Z7792 u30 30) u94 94),(R u120 Z2660 120),(R u120 Z2660 120)⟩,Z3653⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3715,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z990,(R Z5078 u78 78),Z990,Z990⟩,⟨(R u45 Z1898 45),(R Z6930 u16 16),(R u45 Z1898 45),(R u45 Z1898 45)⟩,(R u113 Z2720 113)⟩,⟨⟨(R Z191 u76 76),Z4032,(R Z191 u76 76),(R Z191 u76 76)⟩,⟨(R (R Z1142 u88 88) u94 94),Z5374,(R (R Z1142 u88 88) u94 94),(R (R Z1142 u88 88) u94 94)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R (R Z7259 u30 30) u94 94) u104 104),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,Z2946⟩,⟨⟨Z354,Z4586,Z354,Z354⟩,⟨(R u27 Z1361 27),Z6130,(R u27 Z1361 27),(R u27 Z1361 27)⟩,⟨(R u109 Z2320 109),(R Z7430 u88 88),(R u109 Z2320 109),(R u109 Z2320 109)⟩,(R Z3208 u94 94)⟩,⟨⟨(R Z696 u30 30),(R (R Z4932 u12 12) u76 76),(R Z696 u30 30),(R Z696 u30 30)⟩,⟨(R (R Z1675 u88 88) u94 94),(R (R Z6588 u30 30) u94 94),(R (R Z1675 u88 88) u94 94),(R (R Z1675 u88 88) u94 94)⟩,⟨(R u113 Z2516 113),(R (R Z7676 u88 88) u104 104),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3467⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3773,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1006,(R Z5125 u78 78),Z1006,Z1006⟩,⟨Z1965,(R (R Z7001 u30 30) u94 94),Z1965,Z1965⟩,(R u120 Z2773 120)⟩,⟨⟨Z244,(R (R Z4082 u12 12) u76 76),Z244,Z244⟩,⟨(R (R u87 Z1196 87) u88 88),Z5438,(R (R u87 Z1196 87) u88 88),(R (R u87 Z1196 87) u88 88)⟩,⟨Z2204,(R Z7317 u16 16),Z2204,Z2204⟩,Z2990⟩,⟨⟨Z390,(R (R Z4742 u12 12) u76 76),Z390,Z390⟩,⟨(R u60 Z1428 60),(R (R (R Z6260 u16 16) u30 30) u94 94),(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u45 Z2336 45),Z7470,(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3293⟩,⟨⟨Z773,(R (R Z4960 u12 12) u76 76),Z773,Z773⟩,⟨Z1771,(R Z6774 u16 16),Z1771,Z1771⟩,⟨(R u113 Z2549 113),(R (R Z7738 u30 30) u94 94),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3525⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3833,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1038 u88 88),(R Z5170 u78 78),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R Z1995 u104 104),(R (R Z7056 u16 16) u88 88),(R Z1995 u104 104),(R Z1995 u104 104)⟩,(R u120 Z2815 120)⟩,⟨⟨Z286,(R Z4126 u78 78),Z286,Z286⟩,⟨(R u93 Z1286 93),Z5768,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u107 Z2237 107),(R Z7358 u16 16),(R u107 Z2237 107),(R u107 Z2237 107)⟩,(R (R u60 (R Z3075 u59 59) 60) u64 64)⟩,⟨⟨Z477,Z4769,Z477,Z477⟩,⟨(R (R u93 Z1514 93) u94 94),(R Z6346 u64 64),(R (R u93 Z1514 93) u94 94),(R (R u93 Z1514 93) u94 94)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R (R Z7535 u30 30) u94 94),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3325⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z5016 u12 12) u76 76),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u107 Z1818 107),(R (R (R Z6820 u30 30) u88 88) u94 94),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2604 113),(R (R Z7777 u30 30) u94 94),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3615⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3879,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1095,Z5206,Z1095,Z1095⟩,⟨Z2054,(R (R (R Z7139 u30 30) u94 94) u104 104),Z2054,Z2054⟩,(R u120 (R Z2888 u88 88) 120)⟩,⟨⟨Z328,Z4318,Z328,Z328⟩,⟨(R Z1333 u30 30),(R Z5984 u88 88),(R Z1333 u30 30),(R Z1333 u30 30)⟩,⟨(R u45 Z2299 45),(R (R Z7386 u16 16) u104 104),(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R Z3179 u64 64)⟩,⟨⟨(R u107 Z551 107),(R (R (R Z4911 u12 12) u76 76) u78 78),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u93 (R u87 Z1612 87) 93),(R (R Z6492 u64 64) u88 88),(R u93 (R u87 Z1612 87) 93),(R u93 (R u87 Z1612 87) 93)⟩,⟨(R u49 Z2491 49),(R (R (R Z7604 u30 30) u64 64) u94 94),(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3399⟩,⟨⟨Z924,(R (R Z5045 u12 12) u76 76),Z924,Z924⟩,⟨Z1863,(R Z6868 u64 64),Z1863,Z1863⟩,⟨(R u120 Z2667 120),(R Z7802 u64 64),(R u120 Z2667 120),(R u120 Z2667 120)⟩,Z3672⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3733,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z994,(R Z5082 u78 78),Z994,Z994⟩,⟨(R u109 Z1924 109),(R Z6945 u64 64),(R u109 Z1924 109),(R u109 Z1924 109)⟩,Z2754⟩,⟨⟨(R u1 Z195 1),(R (R Z4055 u12 12) u76 76),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R (R Z1147 u88 88) u94 94),Z5380,(R (R Z1147 u88 88) u94 94),(R (R Z1147 u88 88) u94 94)⟩,⟨Z2176,(R Z7292 u64 64),Z2176,Z2176⟩,Z2952⟩,⟨⟨Z360,Z4604,Z360,Z360⟩,⟨(R u27 Z1371 27),Z6174,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R u109 Z2324 109),(R Z7447 u104 104),(R u109 Z2324 109),(R u109 Z2324 109)⟩,(R (R Z3232 u59 59) u64 64)⟩,⟨⟨(R Z746 u16 16),(R (R Z4939 u12 12) u76 76),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u49 (R u1 Z1694 1) 49),(R (R (R Z6600 u30 30) u64 64) u94 94),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u113 Z2520 113),(R (R Z7687 u64 64) u88 88),(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3495⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3795,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1017,(R Z5152 u78 78),Z1017,Z1017⟩,⟨Z1975,(R (R Z7005 u30 30) u94 94),Z1975,Z1975⟩,Z2777⟩,⟨⟨Z263,(R (R Z4092 u12 12) u76 76),Z263,Z263⟩,⟨Z1212,Z5611,Z1212,Z1212⟩,⟨(R u43 Z2223 43),(R (R Z7333 u16 16) u88 88),(R u43 Z2223 43),(R u43 Z2223 43)⟩,(R Z2994 u124 124)⟩,⟨⟨(R (R Z404 u88 88) u104 104),(R (R Z4746 u12 12) u76 76),(R (R Z404 u88 88) u104 104),(R (R Z404 u88 88) u104 104)⟩,⟨(R (R (R Z1462 u76 76) u91 91) u124 124),(R Z6276 u16 16),(R (R (R Z1462 u76 76) u91 91) u124 124),(R (R (R Z1462 u76 76) u91 91) u124 124)⟩,⟨(R u109 Z2356 109),(R (R Z7492 u30 30) u94 94),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3300⟩,⟨⟨Z811,(R (R Z4981 u12 12) u76 76),Z811,Z811⟩,⟨Z1776,Z6783,Z1776,Z1776⟩,⟨(R u113 Z2553 113),(R Z7753 u64 64),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3547⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3859,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R Z1063 u23 23) u29 29),(R Z5176 u78 78),(R (R Z1063 u23 23) u29 29),(R (R Z1063 u23 23) u29 29)⟩,⟨Z2020,Z7078,Z2020,Z2020⟩,(R u120 Z2819 120)⟩,⟨⟨(R Z295 u78 78),(R Z4156 u78 78),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R Z1304 u91 91),Z5777,(R Z1304 u91 91),(R Z1304 u91 91)⟩,⟨(R u107 Z2241 107),(R (R (R (R Z7364 u16 16) u30 30) u94 94) u104 104),(R u107 Z2241 107),(R u107 Z2241 107)⟩,(R u45 Z3108 45)⟩,⟨⟨Z484,Z4794,Z484,Z484⟩,⟨(R u93 Z1518 93),Z6364,(R u93 Z1518 93),(R u93 Z1518 93)⟩,⟨(R Z2457 u16 16),(R Z7563 u64 64),(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3353⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z5024 u12 12) u76 76),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u107 Z1830 107),Z6843,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2614 113),(R (R (R Z7782 u30 30) u94 94) u104 104),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3620⟩⟩,⟨⟨⟨(R Z166 u12 12),Z3883,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨Z1101,Z5268,Z1101,Z1101⟩,⟨Z2062,(R Z7151 u64 64),Z2062,Z2062⟩,(R u120 (R (R Z2892 u88 88) u104 104) 120)⟩,⟨⟨(R u87 Z332 87),Z4368,(R u87 Z332 87),(R u87 Z332 87)⟩,⟨Z1341,Z6014,Z1341,Z1341⟩,⟨(R u45 Z2307 45),(R Z7393 u16 16),(R u45 Z2307 45),(R u45 Z2307 45)⟩,(R Z3183 u30 30)⟩,⟨⟨(R u45 Z622 45),(R (R (R Z4915 u12 12) u76 76) u78 78),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1625,Z6550,Z1625,Z1625⟩,⟨(R u49 Z2502 49),(R Z7647 u88 88),(R u49 Z2502 49),(R u49 Z2502 49)⟩,Z3417⟩,⟨⟨Z931,(R (R Z5056 u12 12) u76 76),Z931,Z931⟩,⟨Z1877,(R Z6885 u16 16),Z1877,Z1877⟩,⟨Z2681,(R (R Z7822 u64 64) u104 104),Z2681,Z2681⟩,Z3680⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34334 ok34334)
