import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1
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
private def s20043 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 9663905808) (lf 57349) (lf 57349)) (node (lf 31338833174565) (lf 720652915320127496) (lf 31338833174565) (lf 31338833174565)) (lf 696403) (lf 1711436585663037532)) (node (node (lf 92919001391241) (lf 8265006119719660945432) (lf 92919001391241) (lf 92919001391241)) (node (lf 35737416605737) (lf 140748495519780) (lf 35737416605737) (lf 35737416605737)) (lf 2056395) (lf 3162411)) (node (node (lf 114908697059469) (lf 9371702681051725103134) (lf 114908697059469) (lf 114908697059469)) (node (lf 12953526433) (lf 1098979471933243440) (lf 12953526433) (lf 12953526433)) (lf 7315693637) (lf 3309929)) (node (node (lf 7969822190145161560200) (lf 113263388508236) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 1679437) (lf 1958123) (lf 139651063988252))) (node (node (node (lf 7158066364012550996100) (lf 109960827043856) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 57728186064937) (lf 8560117987306438590472) (lf 57728186064937) (lf 57728186064937)) (lf 9002984002601856041108) (lf 9408965512754617893054)) (node (node (lf 11476787339) (lf 864777994168942620) (lf 11476787339) (lf 11476787339)) (node (lf 4362543129) (lf 130852622024752) (lf 4362543129) (lf 4362543129)) (lf 15101305037) (lf 3473729)) (node (node (lf 7748434236364146507923) (lf 7822320294045380313118) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 97926681115941660810297348) (lf 1153055660998295662) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 7449927751) (lf 3416479)) (node (node (lf 1279072873654419468) (lf 7822320312737077985344) (lf 1279072873654419468) (lf 1279072873654419468)) (lf 8117504253868195217548) (lf 15906709713) (lf 14228414548))) (node (node (node (lf 7231862348606289805445) (lf 864774695634042904) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1044936279962452104) (lf 6789167508031340363788) (lf 1044936279962452104) (lf 1044936279962452104)) (lf 9076798002143725928598) (lf 3318163)) (node (node (lf 918813498284261508) (lf 13422362652) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 1400987) (lf 8560036937906308562980) (lf 1400987) (lf 1400987)) (lf 12986944728738600517712) (lf 3391821)) (node (node (lf 2080579607) (lf 9371864816135868874792) (lf 2080579607) (lf 2080579607)) (lf 5302181895) (lf 15638257833) (lf 878307490117713936)) (node (node (lf 123705863954585) (lf 9371873840927309676616) (lf 123705863954585) (lf 123705863954585)) (lf 8781650092016033906830) (lf 8389566549) (lf 927847087293972544))) (node (node (node (lf 40133852209159) (lf 7379472332187444281368) (lf 40133852209159) (lf 40133852209159)) (node (lf 59926672416781) (lf 1153022669206519822) (lf 59926672416781) (lf 59926672416781)) (lf 15101272217) (lf 3375389)) (node (node (lf 13892722831) (lf 1135017065582231580) (lf 13892722831) (lf 13892722831)) (node (lf 12953575583) (lf 1153055656032239652) (lf 12953575583) (lf 12953575583)) (lf 1990885) (lf 3424599)) (node (node (lf 10330573028832560988168) (lf 9371873825534146887724) (lf 10330573028832560988168) (lf 10330573028832560988168)) (lf 99135754527527676485861384) (lf 1941613) (lf 1135014318682636312)) (node (node (lf 1351843) (lf 114359947386960) (lf 1351843) (lf 1351843)) (lf 14027448521) (lf 8523849851) (lf 1144030866671910996)))) (node (node (node (node (lf 1204357) (lf 1143993478645252112) (lf 1204357) (lf 1204357)) (node (lf 26940786663433) (lf 140748226887688) (lf 26940786663433) (lf 26940786663433)) (lf 1728707) (lf 16980484317)) (node (node (lf 6198790635083801870468) (lf 9371846792941266337816) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 1369129474381414440) (lf 93469226172458) (lf 1369129474381414440) (lf 1369129474381414440)) (lf 1810525) (lf 3162419)) (node (node (lf 114909770817677) (lf 8264916051025648255006) (lf 114909770817677) (lf 114909770817677)) (node (lf 1153027620231119008) (lf 140751447654448) (lf 1153027620231119008) (lf 1153027620231119008)) (lf 15638241477) (lf 3482023)) (node (node (lf 1946378251) (lf 139651667968076) (lf 1946378251) (lf 1946378251)) (lf 59928551661581) (lf 17114718415) (lf 13087604776))) (node (node (node (lf 1409392645) (lf 123154966773776) (lf 1409392645) (lf 1409392645)) (node (lf 92919941079177) (lf 1153035862943596552) (lf 92919941079177) (lf 92919941079177)) (lf 729111) (lf 17249067201)) (node (node (lf 15944059559947) (lf 1144001175226662940) (lf 15944059559947) (lf 15944059559947)) (node (lf 4362543145) (lf 1062950677867495480) (lf 4362543145) (lf 4362543145)) (lf 16980353229) (lf 3195205)) (node (node (lf 15944596496389) (lf 9371900839435329765406) (lf 15944596496389) (lf 15944596496389)) (lf 117111478853765) (lf 16577798375) (lf 3359103)) (node (node (lf 10551960982613777399822) (lf 7600977398250670227520) (lf 10551960982613777399822) (lf 10551960982613777399822)) (lf 1695823) (lf 130857723298000) (lf 15033983072))) (node (node (node (lf 2617368583) (lf 954846689523630104) (lf 2617368583) (lf 2617368583)) (node (lf 1417387) (lf 140746883989516) (lf 1417387) (lf 1417387)) (lf 729173) (lf 3326217)) (node (node (lf 918828891648401540) (lf 15033171996) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 2072769) (lf 9002776810074652622884) (lf 2072769) (lf 2072769)) (lf 141302345474209) (lf 3408207)) (node (node (lf 253975) (lf 113261241024556) (lf 253975) (lf 253975)) (lf 13490512007) (lf 1049465172316979368) (lf 1135014318145765392)) (node (node (lf 106113677861009) (lf 9298167931624653324364) (lf 106113677861009) (lf 106113677861009)) (lf 44535523155985) (lf 138554908754148) (lf 1144019869408149568))) (node (node (node (lf 40133852274697) (lf 105563317338136) (lf 40133852274697) (lf 40133852274697)) (node (lf 11611185293) (lf 1098966279941685268) (lf 11611185293) (lf 11611185293)) (lf 761883) (lf 3490077)) (node (node (lf 7600770206283894702214) (lf 1135019264605519900) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 2089151) (lf 8560118003799113007142) (lf 2089151) (lf 2089151)) (lf 1990887) (lf 3318163)) (node (node (lf 101715094462601) (lf 109964048269376) (lf 101715094462601) (lf 101715094462601)) (lf 8560262138234951729288) (lf 13429788191944845590572) (lf 1335324)) (node (node (lf 125905692598437) (lf 1004403882979688484) (lf 125905692598437) (lf 125905692598437)) (lf 14027448465) (lf 17114833147) (lf 1144052856904466556)))) (node (node (node (node (lf 1204359) (lf 9371657637358869921808) (lf 1204359) (lf 1204359)) (node (lf 57727112241161) (lf 1153011673687425032) (lf 57727112241161) (lf 57727112241161)) (lf 64327135043605) (lf 1720444884831944766)) (node (node (lf 7379454317793767399556) (lf 8265096191712208519192) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 1378164161560985618) (lf 1062942981286101034) (lf 1378164161560985618) (lf 1378164161560985618)) (lf 6510321693) (lf 3359031)) (node (node (lf 936836693155233932) (lf 109961766567966) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 614467) (lf 7674701319752812838968) (lf 614467) (lf 614467)) (lf 15906676901) (lf 3424633)) (node (node (lf 10671579275) (lf 139651802185806) (lf 10671579275) (lf 10671579275)) (lf 100344827939107644646129676) (lf 17114718439) (lf 954870334929666092))) (node (node (node (lf 11074084997) (lf 7527136352371890192400) (lf 11074084997) (lf 11074084997)) (node (lf 128104447402121) (lf 87970325856268) (lf 128104447402121) (lf 128104447402121)) (lf 1777863) (lf 17248821441)) (node (node (lf 24740957921293) (lf 11543085084) (lf 24740957921293) (lf 24740957921293)) (node (lf 12886417576) (lf 140750240350270) (lf 12886417576) (lf 12886417576)) (lf 1040479) (lf 3342661)) (node (node (lf 117108257235091) (lf 112161460944936) (lf 117108257235091) (lf 117108257235091)) (lf 8412670172896167502018) (lf 16577781927) (lf 3473791)) (node (node (lf 105014166282391) (lf 7822347334334842257472) (lf 105014166282391) (lf 105014166282391)) (lf 100948774286038799349235726) (lf 7852679219) (lf 16913031292))) (node (node (node (lf 10134610055) (lf 86871619387416) (lf 10134610055) (lf 10134610055)) (node (lf 26941055131685) (lf 1153029266142167052) (lf 26941055131685) (lf 26941055131685)) (lf 6510288921) (lf 3522833)) (node (node (lf 43432789811215) (lf 918839882200645660) (lf 43432789811215) (lf 43432789811215)) (node (lf 4362592287) (lf 1098968476816900132) (lf 4362592287) (lf 4362592287)) (lf 9445746397716005191888) (lf 3375445)) (node (node (lf 10671546515) (lf 139649520484396) (lf 10671546515) (lf 10671546515)) (lf 1646665) (lf 7449960523) (lf 10200834072)) (node (node (lf 864779649745617040) (lf 9371954912317672259668) (lf 864779649745617040) (lf 864779649745617040)) (lf 53331750395977) (lf 17114783975) (lf 954873085252239432))) (node (node (node (lf 79791760605869319544422404) (lf 116558433779736) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 16040419495) (lf 140747420860436) (lf 16040419495) (lf 16040419495)) (lf 1007691) (lf 3440927)) (node (node (lf 26939175837705) (lf 1144027563506122780) (lf 26939175837705) (lf 26939175837705)) (node (lf 175926223028280) (lf 1098971775351783466) (lf 175926223028280) (lf 175926223028280)) (lf 1990851) (lf 3490145)) (node (node (lf 101715631349897) (lf 123158187999296) (lf 101715631349897) (lf 101715631349897)) (lf 5302231115) (lf 15906676909) (lf 105557613084700)) (node (node (lf 1026913085091496068) (lf 1044957720237375526) (lf 1026913085091496068) (lf 1026913085091496068)) (lf 15101206733) (lf 2089211) (lf 83572547584016)))) (node (node (node (node (lf 1335435) (lf 7379472327789397770256) (lf 1335435) (lf 1335435)) (node (lf 31338833158153) (lf 1153012773199069192) (lf 31338833158153) (lf 31338833158153)) (lf 134704470204565) (lf 9445881521099734106334)) (node (node (lf 9597722763) (lf 9371954879332323426328) (lf 9597722763) (lf 9597722763)) (node (lf 1396146674166186006) (lf 107762877497392) (lf 1396146674166186006) (lf 1396146674166186006)) (lf 8389369933) (lf 3350935)) (node (node (lf 10134659219) (lf 138549069316126) (lf 10134659219) (lf 10134659219)) (node (lf 1613893) (lf 1153055657374416952) (lf 1613893) (lf 1613893)) (lf 9003074085041038983332) (lf 3187075)) (node (node (lf 1279038238836817932) (lf 138553498501216) (lf 1279038238836817932) (lf 1279038238836817932)) (lf 121509793800333) (lf 17248936169) (lf 13087801408))) (node (node (node (lf 13221601413) (lf 9298167898639304491024) (lf 13221601413) (lf 13221601413)) (node (lf 828755251310133384) (lf 6272631652368769122316) (lf 828755251310133384) (lf 828755251310133384)) (lf 1827015) (lf 3252619)) (node (node (lf 112709673787531) (lf 1008900880973791260) (lf 112709673787531) (lf 112709673787531)) (node (lf 105565532782744) (lf 140753327358060) (lf 105565532782744) (lf 105565532782744)) (lf 2089183) (lf 3408201)) (node (node (lf 116558232961156) (lf 139649252048936) (lf 116558232961156) (lf 116558232961156)) (lf 8412670172895966150788) (lf 7047258185) (lf 107212047613968)) (node (node (lf 8191210140627843072142) (lf 9298113881832055013440) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 8781650092566125297862) (lf 2007157) (lf 17047249022))) (node (node (node (lf 13356032135) (lf 9297870665461944008728) (lf 13356032135) (lf 13356032135)) (node (lf 59926403964965) (lf 1153055654421626892) (lf 59926403964965) (lf 59926403964965)) (lf 15101272277) (lf 3375385)) (node (node (lf 87420906365063) (lf 1144019866924613660) (lf 87420906365063) (lf 87420906365063)) (node (lf 1432213955031851038) (lf 1153022670682914852) (lf 1432213955031851038) (lf 1432213955031851038)) (lf 9445746397715736690848) (lf 3490133)) (node (node (lf 31337759285257) (lf 7600977387255553949740) (lf 31337759285257) (lf 31337759285257)) (lf 57729259970569) (lf 16846282987) (lf 878307490654584856)) (node (node (lf 1008911880453030032) (lf 122604673695752) (lf 1008911880453030032) (lf 1008911880453030032)) (lf 12396576851988690042896) (lf 206715971502136) (lf 1008918479804039244))) (node (node (node (lf 110510650499207) (lf 7379562404179991855128) (lf 110510650499207) (lf 110510650499207)) (node (lf 130854635782310) (lf 765702107344224292) (lf 130854635782310) (lf 130854635782310)) (lf 1827037) (lf 3211559)) (node (node (lf 10035389090457605750796) (lf 1135030259721961500) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 12953575609) (lf 9003074050948594499626) (lf 12953575609) (lf 12953575609)) (lf 7315726437) (lf 3260771)) (node (node (lf 7969714099905612644488) (lf 116561655005256) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 13893214411) (lf 1957999) (lf 116559171977244)) (node (node (lf 15503515783) (lf 17180549168) (lf 15503515783) (lf 15503515783)) (lf 123709085524113) (lf 14020088513050675347548) (lf 9297843639466133225488))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 864770297587531792) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 22542605918217) (lf 1152998479547695112) (lf 22542605918217) (lf 22542605918217)) (lf 942163) (lf 16980599029)) (node (node (lf 110511187435657) (lf 9371810764144247308312) (lf 110511187435657) (lf 110511187435657)) (node (lf 26941055115281) (lf 765703206855852070) (lf 26941055115281) (lf 26941055115281)) (lf 1663131) (lf 3244331)) (node (node (lf 114909770817679) (lf 94568603549726) (lf 114909770817679) (lf 114909770817679)) (node (lf 17248559289) (lf 140749836845104) (lf 17248559289) (lf 17248559289)) (lf 7852564549) (lf 3342697)) (node (node (lf 1269787) (lf 116561923440716) (lf 1269787) (lf 1269787)) (lf 59928551710789) (lf 17114718439) (lf 13087522846))) (node (node (node (lf 1089541) (lf 112159850332176) (lf 1089541) (lf 1089541)) (node (lf 57727649128457) (lf 9002839845076273135624) (lf 57727649128457) (lf 57727649128457)) (lf 9003002017000365523092) (lf 17249067261)) (node (node (lf 13624270987) (lf 900806791724777500) (lf 13624270987) (lf 13624270987)) (node (lf 532537) (lf 134151156957232) (lf 532537) (lf 532537)) (lf 16980386013) (lf 3506497)) (node (node (lf 1220629) (lf 8265060166213724373022) (lf 1220629) (lf 1220629)) (lf 97926681115943859833552900) (lf 7449927719) (lf 3441021)) (node (node (lf 1302559) (lf 8265042170506912530496) (lf 1302559) (lf 1302559)) (lf 8707800064226900869260) (lf 17248919761) (lf 14227767363))) (node (node (node (lf 1006706695) (lf 900803493189877784) (lf 1006706695) (lf 1006706695)) (node (lf 1400875) (lf 8707628891700623392780) (lf 1400875) (lf 1400875)) (lf 1777753) (lf 3326211)) (node (node (lf 7527046280383705464964) (lf 13690830876) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 2056363) (lf 1153012775078117412) (lf 2056363) (lf 2056363)) (lf 1585320401457348696) (lf 3457357)) (node (node (lf 1677910023) (lf 105564659515436) (lf 1677910023) (lf 1677910023)) (lf 98531217785703672605851654) (lf 15638241481) (lf 900827137522073616)) (node (node (lf 106113677910161) (lf 9298113886230101524552) (lf 106113677910161) (lf 106113677910161)) (lf 1712209) (lf 7852564565) (lf 954870336271843392))) (node (node (node (lf 13745036271621) (lf 7822194189957278826520) (lf 13745036271621) (lf 13745036271621)) (node (lf 59926403915789) (lf 765699907515662356) (lf 59926403915789) (lf 59926403915789)) (lf 14564270233) (lf 3391773)) (node (node (lf 10671480971) (lf 1144024264971190300) (lf 10671480971) (lf 10671480971)) (node (lf 17114341567) (lf 828753594659766310) (lf 17114341567) (lf 17114341567)) (lf 1876163) (lf 3490135)) (node (node (lf 10330573028832560971784) (lf 9371900847131911159852) (lf 10330573028832560971784) (lf 10330573028832560971784)) (lf 8560262142083443769540) (lf 68726792478797) (lf 1144021517937393688)) (node (node (lf 1368227) (lf 17181179987) (lf 1368227) (lf 1368227)) (lf 114912858284177) (lf 8389615731) (lf 1135030264486920288)))) (node (node (node (node (lf 1335429) (lf 6346391609265000529936) (lf 1335429) (lf 1335429)) (node (lf 57727649128487) (lf 6125057697579801018376) (lf 57727649128487) (lf 57727649128487)) (lf 1990867) (lf 9445872513900345131228)) (node (node (lf 7379382255801213173892) (lf 8265060162915189489688) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1369129474381414416) (lf 828755800662409258) (lf 1369129474381414416) (lf 1369129474381414416)) (lf 6510321749) (lf 3195187)) (node (node (lf 720655664502898824) (lf 9297933719155262193694) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 1597507) (lf 1099008059235991600) (lf 1597507) (lf 1597507)) (lf 15638241445) (lf 3252619)) (node (node (lf 2080595987) (lf 116562057658446) (lf 2080595987) (lf 2080595987)) (lf 100344827939109294114947140) (lf 2089199) (lf 900827139132686376))) (node (node (node (lf 4630683653) (lf 138548129792016) (lf 4630683653) (lf 4630683653)) (node (lf 128104447402149) (lf 1152999579327774732) (lf 128104447402149) (lf 128104447402149)) (lf 679959) (lf 17249050849)) (node (node (lf 24740957888523) (lf 11274616860) (lf 24740957888523) (lf 24740957888523)) (node (lf 4362543129) (lf 1071957877122252856) (lf 4362543129) (lf 4362543129)) (lf 1135030266232471756) (lf 3227973)) (node (node (lf 46731190542357) (lf 9372080983420424912926) (lf 46731190542357) (lf 46731190542357)) (lf 125908377247941) (lf 15638257863) (lf 3383707)) (node (node (lf 10551960982613777367054) (lf 7822338327135587500096) (lf 10551960982613777367054) (lf 10551960982613777367054)) (lf 61028331806795) (lf 140753462198480) (lf 16912449571))) (node (node (node (lf 4765048839) (lf 1134990677302804504) (lf 4765048839) (lf 4765048839)) (node (lf 1400971) (lf 1153022669072302092) (lf 1400971) (lf 1400971)) (lf 5973385241) (lf 3375377)) (node (node (lf 1171471) (lf 16912449564) (lf 1171471) (lf 1171471)) (node (lf 2072749) (lf 1153014974101405732) (lf 2072749) (lf 2072749)) (lf 123709622460577) (lf 3440975)) (node (node (lf 10268893331) (lf 116559775957036) (lf 10268893331) (lf 10268893331)) (lf 15503843527) (lf 1925227) (lf 1144021517400522768)) (node (node (lf 123705863905425) (lf 9371900865823608832078) (lf 123705863905425) (lf 123705863905425)) (lf 53331750412361) (lf 138554908754132) (lf 1144021520621748288))) (node (node (node (lf 40134926016521) (lf 109961363914776) (lf 40134926016521) (lf 40134926016521)) (node (lf 130303739076749) (lf 140748226986004) (lf 130303739076749) (lf 130303739076749)) (lf 680011) (lf 3522845)) (node (node (lf 1187857) (lf 1144026463994478620) (lf 1187857) (lf 1187857)) (node (lf 17114325151) (lf 9002839861568947552294) (lf 17114325151) (lf 17114325151)) (lf 1892547) (lf 3375457)) (node (node (lf 88520954912905) (lf 112163071557696) (lf 88520954912905) (lf 88520954912905)) (lf 8560262142083443769480) (lf 15906726093) (lf 548892)) (node (node (lf 774711505958748292) (lf 1044957720103157796) (lf 774711505958748292) (lf 774711505958748292)) (lf 123709085556937) (lf 2072827) (lf 684626310076760080)))) (node (node (node (node (lf 1335431) (lf 92368640737296) (lf 1335431) (lf 1335431)) (node (lf 31339370061861) (lf 747672308155727880) (lf 31339370061861) (lf 31339370061861)) (lf 102762974726248130400632900) (lf 1720444884026638398)) (node (node (lf 1138699) (lf 9298113859841822457880) (lf 1138699) (lf 1138699)) (node (lf 133052920774802) (lf 1098971778305130538) (lf 133052920774802) (lf 133052920774802)) (lf 6241820749) (lf 3424567)) (node (node (lf 936836693155233928) (lf 112160789856286) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 1614019) (lf 1153025970560024632) (lf 1614019) (lf 1614019)) (lf 16443547845) (lf 3449251)) (node (node (lf 1302683) (lf 123159530176596) (lf 1302683) (lf 1302683)) (lf 130305886871693) (lf 17114718415) (lf 1008913530458210348))) (node (node (node (lf 13221568645) (lf 7600923328666862616592) (lf 13221568645) (lf 13221568645)) (node (lf 101716168319113) (lf 828750301762093068) (lf 101716168319113) (lf 101716168319113)) (lf 2023641) (lf 1157564759124213952)) (node (node (lf 42333143965709) (lf 900814488306286620) (lf 42333143965709) (lf 42333143965709)) (node (lf 12886417560) (lf 1098986071956291652) (lf 12886417560) (lf 12886417560)) (lf 778271) (lf 3162439)) (node (node (lf 117108257235077) (lf 116559507521576) (lf 117108257235077) (lf 117108257235077)) (lf 7822338331541218279556) (lf 15503777959) (lf 3506559)) (node (node (lf 8191075032088930599054) (lf 9298086860234290741312) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 100949364644900102929465358) (lf 16577896691) (lf 17046683683))) (node (node (node (lf 11208351879) (lf 7526983234382605828120) (lf 11208351879) (lf 11208351879)) (node (lf 26941055131661) (lf 1153035863212032012) (lf 26941055131661) (lf 26941055131661)) (lf 729161) (lf 3178773)) (node (node (lf 43432789794827) (lf 954868679756480540) (lf 43432789794827) (lf 43432789794827)) (node (lf 8523358271) (lf 140748494602276) (lf 8523358271) (lf 8523358271)) (lf 8302034753247350751392) (lf 3391829)) (node (node (lf 10671546503) (lf 7527172396562072010796) (lf 10671546503) (lf 10671546503)) (lf 57729259987013) (lf 7449960491) (lf 10939990040)) (node (node (lf 1008894837821472912) (lf 9372081013107238862932) (lf 1008894837821472912) (lf 1008894837821472912)) (lf 44535388905489) (lf 139654554599654) (lf 1135017070347386952))) (node (node (node (lf 79791760605869320014209030) (lf 123155503644696) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 16040419471) (lf 9002839851673342902292) (lf 16040419471) (lf 16040419471)) (lf 614427) (lf 3473695)) (node (node (lf 44531361882121) (lf 1008922871206674460) (lf 44531361882121) (lf 44531361882121)) (node (lf 175926223028272) (lf 140748897255466) (lf 175926223028272) (lf 175926223028272)) (lf 1990819) (lf 3514795)) (node (node (lf 119309428072601) (lf 138551351017536) (lf 119309428072601) (lf 119309428072601)) (lf 7181279307) (lf 16980484301) (lf 107215269134364)) (node (node (lf 1026915284114751620) (lf 122607894986800) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 123709085556881) (lf 2056435) (lf 7526956208386795044880)))) (node (node (node (node (lf 1597579) (lf 8264916043329066860560) (lf 1597579) (lf 1597579)) (node (lf 57728185999397) (lf 828737101985349640) (lf 57728185999397) (lf 57728185999397)) (lf 9003002018649834406084) (lf 9445881521099733975230)) (node (node (lf 10403029131) (lf 9372080980121890029592) (lf 10403029131) (lf 10403029131)) (node (lf 1396149973103722518) (lf 114359947362352) (lf 1396149973103722518) (lf 1396149973103722518)) (lf 6241755165) (lf 3375425)) (node (node (lf 10403094675) (lf 139648580960286) (lf 10403094675) (lf 10403094675)) (node (lf 46734412161093) (lf 1153035866567475262) (lf 46734412161093) (lf 46734412161093)) (lf 7449944167) (lf 3219847)) (node (node (lf 10478164980977407000588) (lf 139653010145376) (lf 10478164980977407000588) (lf 10478164980977407000588)) (lf 130305886822541) (lf 16040927441) (lf 13422362659))) (node (node (node (lf 11074183301) (lf 9372080975723843518480) (lf 11074183301) (lf 11074183301)) (node (lf 1044936279962468516) (lf 6789140486433576091660) (lf 1044936279962468516) (lf 1044936279962468516)) (lf 2023623) (lf 3260675)) (node (node (lf 112709673787525) (lf 1135001672419213340) (lf 112709673787525) (lf 112709673787525)) (node (lf 1564843) (lf 140753864228980) (lf 1564843) (lf 1564843)) (lf 1826975) (lf 3424585)) (node (node (lf 116558434312324) (lf 7822284270745919422504) (lf 116558434312324) (lf 116558434312324)) (lf 1630279) (lf 7047028777) (lf 878294295977984016)) (node (node (lf 8191210140077751713934) (lf 9371900858127027437632) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 8191291231262545068174) (lf 8389566579) (lf 900827140743299136))) (node (node (node (lf 1122313) (lf 9371657641756916432920) (lf 1122313) (lf 1122313)) (node (lf 59926403964941) (lf 765699907113009166) (lf 59926403964941) (lf 59926403964941)) (lf 14564368585) (lf 3408153)) (node (node (lf 9731956871) (lf 918844280247222300) (lf 9731956871) (lf 9731956871)) (node (lf 1581247) (lf 1153029267752779812) (lf 1581247) (lf 1581247)) (lf 106994141370981130044981282) (lf 3539285)) (node (node (lf 10330428896601853558792) (lf 8265060173910305767468) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 57729796874249) (lf 16040943819) (lf 900827138058944536)) (node (node (lf 319523) (lf 855758701561626632) (lf 319523) (lf 319523)) (lf 123709085573325) (lf 206715971371064) (lf 1144026468625399884))) (node (node (node (lf 110511187370119) (lf 7527136356769936703512) (lf 110511187370119) (lf 110511187370119)) (node (lf 130853293572238) (lf 90170691289124) (lf 130853293572238) (lf 130853293572238)) (lf 1810635) (lf 3227943)) (node (node (lf 10035389090457605750792) (lf 1144037459110920220) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 12953575585) (lf 1153055656434892842) (lf 12953575585) (lf 12953575585)) (lf 7852597349) (lf 3309923)) (node (node (lf 7969822190145161576596) (lf 123158724870216) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 15772262603) (lf 69826438324303) (lf 116561319460892)) (node (node (lf 1035920284480454790) (lf 1044957721445335096) (lf 1035920284480454790) (lf 1035920284480454790)) (lf 14027399313) (lf 1711436586065756268) (lf 9371630615761105649680))))) (node (node (node (node (node (lf 1106053) (lf 927820693310242832) (lf 1106053) (lf 1106053)) (node (lf 57727112241189) (lf 765699906710355976) (lf 57727112241189) (lf 57727112241189)) (lf 679955) (lf 16980599021)) (node (node (lf 110512261177481) (lf 7822320290746845429784) (lf 110512261177481) (lf 110512261177481)) (node (lf 35737416605713) (lf 91270202916902) (lf 35737416605713) (lf 35737416605713)) (lf 2056347) (lf 3244337)) (node (node (lf 88520417976457) (lf 7379472335485979164702) (lf 88520417976457) (lf 88520417976457)) (node (lf 17248559265) (lf 140750239547440) (lf 17248559265) (lf 17248559265)) (lf 15906709733) (lf 3178861)) (node (node (lf 2080612379) (lf 123158993305676) (lf 2080612379) (lf 2080612379)) (lf 59928551710733) (lf 16040911055) (lf 878307491057238046))) (node (node (node (lf 1409359877) (lf 113259361976336) (lf 1409359877) (lf 1409359877)) (node (lf 57728185999369) (lf 1153022668803866632) (lf 57728185999369) (lf 57728185999369)) (lf 729171) (lf 141304359002337)) (node (node (lf 13624500363) (lf 954849988058529820) (lf 13624500363) (lf 13624500363)) (node (lf 466985) (lf 17181179952) (lf 466985) (lf 466985)) (lf 14832804045) (lf 3522881)) (node (node (lf 15944596496403) (lf 9298077834343338311710) (lf 15944596496403) (lf 15944596496403)) (lf 117111747322053) (lf 6912794663) (lf 3506557)) (node (node (lf 10551960965571011592206) (lf 9298059838636526469184) (lf 10551960965571011592206) (lf 10551960965571011592206)) (lf 8707854109071898132620) (lf 17248886993) (lf 14228676692))) (node (node (node (lf 2617319431) (lf 918817891967795224) (lf 2617319431) (lf 2617319431)) (node (lf 1342130966025822242) (lf 1153014972490792972) (lf 1342130966025822242) (lf 1342130966025822242)) (lf 6510288981) (lf 3178761)) (node (node (lf 918828891648401546) (lf 13825064988) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 1126004372394033306) (lf 6789167521225479897124) (lf 1126004372394033306) (lf 1126004372394033306)) (lf 1585320401457348688) (lf 3490125)) (node (node (lf 204823) (lf 109962706092076) (lf 204823) (lf 204823)) (lf 13893181639) (lf 15638241449) (lf 918841536031588368)) (node (node (lf 123705863954577) (lf 9371900862525073948744) (lf 123705863954577) (lf 123705863954577)) (lf 44535523156041) (lf 139104664461525) (lf 1008913531800387648))) (node (node (node (lf 40133315338245) (lf 8264916047727113371672) (lf 40133315338245) (lf 40133315338245)) (node (lf 11611234445) (lf 87970862727188) (lf 11611234445) (lf 11611234445)) (lf 761931) (lf 3440925)) (node (node (lf 10671480967) (lf 954875276826345500) (lf 10671480967) (lf 10671480967)) (node (lf 140200686117023) (lf 1044926379994775590) (lf 140200686117023) (lf 140200686117023)) (lf 1876131) (lf 3359067)) (node (node (lf 84122774184073) (lf 9298167914032467279916) (lf 84122774184073) (lf 84122774184073)) (lf 7969930299079227113608) (lf 68726792478765) (lf 107212987154460)) (node (node (lf 1400995) (lf 1004393987374891044) (lf 1400995) (lf 1400995)) (lf 15101206735) (lf 8389615723) (lf 1144037463741677664)))) (node (node (node (node (lf 1597573) (lf 86871082516496) (lf 1597573) (lf 1597573)) (node (lf 31338833174537) (lf 738665108900970504) (lf 31338833174537) (lf 31338833174537)) (lf 1728659) (lf 2089087)) (node (node (lf 7379454313395251101828) (lf 9298077831044803428376) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 1369129474381381648) (lf 882798996190953514) (lf 1369129474381381648) (lf 1369129474381381648)) (lf 6510321741) (lf 3227955)) (node (node (lf 7674566190327676371080) (lf 9371720695450234617886) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 565315) (lf 140753326932016) (lf 565315) (lf 565315)) (lf 16443613413) (lf 3375481)) (node (node (lf 2080595979) (lf 123159127523406) (lf 2080595979) (lf 2080595979)) (lf 100344237589254090412032012) (lf 1958095) (lf 13087637548))) (node (node (node (lf 9463472261) (lf 139647641436176) (lf 9463472261) (lf 9463472261)) (node (lf 101716168335497) (lf 738678309214519308) (lf 101716168335497) (lf 101716168335497)) (lf 581655) (lf 17249050817)) (node (node (lf 42333143932939) (lf 954855485616750620) (lf 42333143932939) (lf 42333143932939)) (node (lf 3825541145) (lf 1098979474886524984) (lf 3825541145) (lf 3825541145)) (lf 794719) (lf 3260741)) (node (node (lf 10182981044251920580612) (lf 94569274638376) (lf 10182981044251920580612) (lf 10182981044251920580612)) (lf 117111747289221) (lf 15638257831) (lf 3408255)) (node (node (lf 86441664369572064459407374) (lf 9298077853035035983936) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (lf 61028197523471) (lf 140753462165712) (lf 16912769148))) (node (node (node (lf 9597689991) (lf 1143997876691763224) (lf 9597689991) (lf 9597689991)) (node (lf 1925291) (lf 1153025967607234572) (lf 1925291) (lf 1925291)) (lf 6510288969) (lf 3408145)) (node (node (lf 43431850270731) (lf 17046683676) (lf 43431850270731) (lf 43431850270731)) (node (lf 16913006764) (lf 828752495148138532) (lf 16913006764) (lf 16913006764)) (lf 141302345441441) (lf 3457359)) (node (node (lf 10671562903) (lf 123156845821996) (lf 10671562903) (lf 10671562903)) (lf 13893165191) (lf 7449976939) (lf 107212584484888)) (node (node (lf 123708011454617) (lf 9372081009808703979598) (lf 123708011454617) (lf 123708011454617)) (lf 44535523123217) (lf 138554908639444) (lf 918844288233209928))) (node (node (node (lf 40134926082057) (lf 112160387203096) (lf 40134926082057) (lf 40134926082057)) (node (lf 1062944631225090188) (lf 1153011674492731412) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 1007699) (lf 3359007)) (node (node (lf 26939175854093) (lf 954876376337989660) (lf 26939175854093) (lf 26939175854093)) (node (lf 17114325151) (lf 1153022670817132582) (lf 17114325151) (lf 17114325151)) (lf 1990891) (lf 3408225)) (node (node (lf 101715094446217) (lf 113262583201856) (lf 101715094446217) (lf 101715094446217)) (lf 8560262142083443753096) (lf 15906726061) (lf 1597468)) (node (node (lf 1026915284316102818) (lf 122606686961702) (lf 1026915284316102818) (lf 1026915284316102818)) (lf 14027432137) (lf 17114816755) (lf 5829855753602429288464)))) (node (node (node (node (lf 1597575) (lf 7822176171160722800656) (lf 1597575) (lf 1597575)) (node (lf 26940786647049) (lf 6789149491433807593480) (lf 26940786647049) (lf 26940786647049)) (lf 102762089264516544363790356) (lf 141304358985975)) (node (node (lf 2885787659) (lf 9371900836136794882072) (lf 2885787659) (lf 2885787659)) (node (lf 4228325399) (lf 140748898172970) (lf 4228325399) (lf 4228325399)) (lf 8389369941) (lf 3506487)) (node (node (lf 936836693155217544) (lf 116558836432926) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 1630403) (lf 1153035866164822072) (lf 1630403) (lf 1630403)) (lf 16443547813) (lf 3506553)) (node (node (lf 1269907) (lf 138552693194836) (lf 1269907) (lf 1269907)) (lf 114912724033677) (lf 16040960233) (lf 1135014320024813612))) (node (node (node (lf 10000375941) (lf 9371810759746200797200) (lf 10000375941) (lf 10000375941)) (node (lf 128105521160357) (lf 1062937482385784844) (lf 128105521160357) (lf 128105521160357)) (lf 1777815) (lf 3162371)) (node (node (lf 42334217707533) (lf 927836086473162780) (lf 42334217707533) (lf 42334217707533)) (node (lf 12416516248) (lf 1098992669026058320) (lf 12416516248) (lf 12416516248)) (lf 1843423) (lf 3293511)) (node (node (lf 83572884127876) (lf 123156577386536) (lf 83572884127876) (lf 83572884127876)) (lf 8412634141899923931268) (lf 1908841) (lf 3539327)) (node (node (lf 8191210140627843104918) (lf 9371873836529263165504) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 100949364644900102929432590) (lf 16846332147) (lf 17046986878))) (node (node (node (lf 13355835527) (lf 7822131139562495524888) (lf 13355835527) (lf 13355835527)) (node (lf 59926672416811) (lf 9003074034455920082956) (lf 59926672416811) (lf 59926672416811)) (lf 5973286937) (lf 3277077)) (node (node (lf 87420906365067) (lf 1008911876090232860) (lf 87420906365067) (lf 87420906365067)) (node (lf 69823350956063) (lf 8560118002699601379364) (lf 69823350956063) (lf 69823350956063)) (lf 9445746397716005191840) (lf 3424597)) (node (node (lf 1253401) (lf 8265042159511796252716) (lf 1253401) (lf 1253401)) (lf 40136939708425) (lf 16040960235) (lf 10201096216)) (node (node (lf 1008911880453079192) (lf 1004392885984198664) (lf 1008911880453079192) (lf 1008911880453079192)) (lf 53331750395921) (lf 7852597305) (lf 1144024269602144328))) (node (node (node (lf 79791760605869320014209028) (lf 138548666662936) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 16040386703) (lf 1153022669609173012) (lf 16040386703) (lf 16040386703)) (lf 1007643) (lf 3490079)) (node (node (lf 10035244958226898321416) (lf 1135023662652096540) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 1441187619047669808) (lf 1153022671085568042) (lf 1441187619047669808) (lf 1441187619047669808)) (lf 1597603) (lf 3539297)) (node (node (lf 119309428007049) (lf 139650862661696) (lf 119309428007049) (lf 119309428007049)) (lf 5302214667) (lf 15906480301) (lf 109964249595932)) (node (node (lf 1368103) (lf 114354779979824) (lf 1368103) (lf 1368103)) (lf 14027432081) (lf 2056427) (lf 7822104113566684741648)))) (node (node (node (node (lf 1335443) (lf 9371720687753653223440) (lf 1335443) (lf 1335443)) (node (lf 57727112224777) (lf 1044909887320358920) (lf 57727112224777) (lf 57727112224777)) (lf 8117540287063797563540) (lf 9445881521099197104318)) (node (node (lf 11476770955) (lf 774706000279355420) (lf 11476770955) (lf 11476770955)) (node (lf 1515577) (lf 127554087092272) (lf 1515577) (lf 1515577)) (lf 8389369885) (lf 3408193)) (node (node (lf 12013707411) (lf 7822284265248361283614) (lf 12013707411) (lf 12013707411)) (node (lf 55531042086981) (lf 1153035866970128452) (lf 55531042086981) (lf 55531042086981)) (lf 7047274567) (lf 3375485)) (node (node (lf 1279072873654468628) (lf 139654889193596) (lf 1279072873654468628) (lf 1279072873654468628)) (lf 130306960629901) (lf 17248936145) (lf 13826023502))) (node (node (node (lf 13221666949) (lf 774702701744455704) (lf 13221666949) (lf 13221666949)) (node (lf 1044928033423917192) (lf 8707601870102859120652) (lf 1044928033423917192) (lf 1044928033423917192)) (lf 1630359) (lf 3285391)) (node (node (lf 112711552868493) (lf 1144008871808172060) (lf 112711552868493) (lf 112711552868493)) (node (lf 1466539) (lf 747687701318516772) (lf 1466539) (lf 1466539)) (lf 1843297) (lf 3162443)) (node (node (lf 1237015) (lf 9371810772940340330536) (lf 1237015) (lf 1237015)) (lf 5302198343) (lf 13282128667113555558440) (lf 878296495001272336)) (node (node (lf 88521357598865) (lf 9372081002112122585152) (lf 88521357598865) (lf 88521357598865)) (lf 8781650092566125297806) (lf 7852679253) (lf 918839888039215168))) (node (node (node (lf 13745036271623) (lf 7822176175558769311768) (lf 13745036271623) (lf 13745036271623)) (node (lf 26941055082509) (lf 87970460073998) (lf 26941055082509) (lf 26941055082509)) (lf 14564368537) (lf 3424537)) (node (node (lf 113809185431687) (lf 927851479636181020) (lf 113809185431687) (lf 113809185431687)) (node (lf 12953575583) (lf 9003074047650059616292) (lf 12953575583) (lf 12953575583)) (lf 1892581) (lf 3359063)) (node (node (lf 10330573011789929414664) (lf 9371864818334892130348) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 99135164195684672269221896) (lf 15772246187) (lf 918841536568459288)) (node (node (lf 352291) (lf 10738098224) (lf 352291) (lf 352291)) (lf 14027448525) (lf 206715166064696) (lf 1008922877850550356))) (node (node (node (lf 84122371432581) (lf 7600923333064909127704) (lf 84122371432581) (lf 84122371432581)) (node (lf 130854635782286) (lf 828752502127525924) (lf 130854635782286) (lf 130854635782286)) (lf 2056413) (lf 3309863)) (node (node (lf 10035389090457605734408) (lf 1144052852273938460) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 17248559295) (lf 936849882931986480) (lf 17248559295) (lf 17248559295)) (lf 7047258181) (lf 3178857)) (node (node (lf 7969822186296669536392) (lf 138551887888456) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 13758980235) (lf 69826438291535) (lf 123158389325852)) (node (node (lf 1384489) (lf 140749837066296) (lf 1384489) (lf 1384489)) (lf 15101206673) (lf 1711436586065756252) (lf 711647907975233552))))) (node (node (node (node (node (lf 1138821) (lf 1134986279256293392) (lf 1138821) (lf 1138821)) (node (lf 31339370061863) (lf 87970057420808) (lf 31339370061863) (lf 31339370061863)) (lf 1745107) (lf 16980549869)) (node (node (lf 110512261243017) (lf 9298059816646293913624) (lf 110512261243017) (lf 110512261243017)) (node (lf 35737416572945) (lf 140748629737510) (lf 35737416572945) (lf 35737416572945)) (lf 9224371956932425629850) (lf 3326257)) (node (node (lf 114908697043081) (lf 7527046288075924013086) (lf 114908697043081) (lf 114908697043081)) (node (lf 141300197695649) (lf 140750642249776) (lf 141300197695649) (lf 141300197695649)) (lf 16443580645) (lf 3285391)) (node (node (lf 1946378259) (lf 138552156323916) (lf 1946378259) (lf 1946378259)) (lf 59928820162629) (lf 1958119) (lf 11275624488))) (node (node (node (lf 4630585349) (lf 116557896908816) (lf 4630585349) (lf 4630585349)) (node (lf 101716168335525) (lf 1153025967338799112) (lf 101716168335525) (lf 101716168335525)) (lf 729159) (lf 17249067233)) (node (node (lf 1155085) (lf 1134993975837704220) (lf 1155085) (lf 1155085)) (node (lf 466969) (lf 1044936279357980728) (lf 466969) (lf 466969)) (lf 16980353237) (lf 3547567)) (node (node (lf 46731190509587) (lf 8265096195010743402526) (lf 46731190509587) (lf 46731190509587)) (lf 125908377215173) (lf 16040927463) (lf 3539325)) (node (node (lf 10551960982613777399830) (lf 9371846814931498893376) (lf 10551960982613777399830) (lf 10551960982613777399830)) (lf 8707854109071898083468) (lf 140753462198504) (lf 15033720928))) (node (node (node (lf 4764803079) (lf 927825091356753944) (lf 4764803079) (lf 4764803079)) (node (lf 1342130965958639626) (lf 828739301008605196) (lf 1342130965958639626) (lf 1342130965958639626)) (lf 5973385289) (lf 3293449)) (node (node (lf 918828891447050372) (lf 14227767324) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1581229) (lf 8707628904894762926116) (lf 1581229) (lf 1581229)) (lf 1585320401457315920) (lf 3359055)) (node (node (lf 188435) (lf 112161729380396) (lf 188435) (lf 188435)) (lf 15503794375) (lf 15638012073) (lf 1008913528579162128)) (node (node (lf 123708011454623) (lf 9298086866831360507980) (lf 123708011454623) (lf 123708011454623)) (lf 53331750412365) (lf 1135041812513980628) (lf 1135014321366990912))) (node (node (node (lf 22541666230281) (lf 9371720692151699734552) (lf 22541666230281) (lf 22541666230281)) (node (lf 130303739125901) (lf 828750302298963988) (lf 130303739125901) (lf 130303739125901)) (lf 1007709) (lf 3473693)) (node (node (lf 13892837519) (lf 1008918473160097820) (lf 13892837519) (lf 13892837519)) (node (lf 1564831) (lf 140748628820006) (lf 1564831) (lf 1564831)) (lf 1925351) (lf 3391835)) (node (node (lf 101715631349911) (lf 9372080991117006307372) (lf 101715631349911) (lf 101715631349911)) (lf 8560226109437932765320) (lf 68726792233005) (lf 286748)) (node (node (lf 1466531) (lf 122606552743972) (lf 1466531) (lf 1466531)) (lf 123709085573265) (lf 8523833451) (lf 1144052852273938467)))) (node (node (node (node (lf 1138823) (lf 9297870661063897497616) (lf 1138823) (lf 1138823)) (node (lf 57728185999399) (lf 8560027915313891016712) (lf 57728185999399) (lf 57728185999399)) (lf 1744981) (lf 1720444884832075870)) (node (node (lf 7379454317793767399558) (lf 9371873814539030609944) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 1466419) (lf 1044928582776586282) (lf 1466419) (lf 1466419)) (lf 8389402717) (lf 3277107)) (node (node (lf 936828446616682632) (lf 105563719991326) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 581699) (lf 140753863868464) (lf 581699) (lf 581699)) (lf 15906676933) (lf 3408249)) (node (node (lf 10671579283) (lf 138552290541646) (lf 10671579283) (lf 10671579283)) (lf 100344827939109294114947084) (lf 17114718443) (lf 918841537910636588))) (node (node (node (lf 10000343173) (lf 7379562399781945344016) (lf 10000343173) (lf 10000343173)) (node (lf 128105521160359) (lf 765699906978791436) (lf 128105521160359) (lf 128105521160359)) (lf 12617996333166321254422) (lf 141304224555201)) (node (node (lf 15944059559941) (lf 1008898681950502940) (lf 15944059559941) (lf 15944059559941)) (node (lf 106115288604825) (lf 140749837697080) (lf 106115288604825) (lf 106115288604825)) (lf 778319) (lf 3293509)) (node (node (lf 10182981046450943836164) (lf 105564391079976) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 125908377182341) (lf 16040911015) (lf 3441023)) (node (node (lf 88521357582479) (lf 9371864829330008408128) (lf 88521357582479) (lf 88521357582479)) (lf 100949364644900102929465414) (lf 140753327947984) (lf 16912449603))) (node (node (node (lf 11208302727) (lf 6346391613663047041048) (lf 11208302727) (lf 11208302727)) (node (lf 1417261) (lf 7674728317161321299980) (lf 1417261) (lf 1417261)) (lf 794713) (lf 3457297)) (node (node (lf 17043571204103) (lf 900825483422728220) (lf 17043571204103) (lf 17043571204103)) (node (lf 1564735) (lf 1044925280483147812) (lf 1564735) (lf 1564735)) (lf 141302345375905) (lf 3178833)) (node (node (lf 10268893319) (lf 138550008840236) (lf 10268893319) (lf 10268893319)) (lf 8486430125394151096454) (lf 7315742763) (lf 878294296514854936)) (node (node (lf 123708011454609) (lf 9298167936022699835476) (lf 123708011454609) (lf 123708011454609)) (lf 53331750412305) (lf 17114783987) (lf 927851487487967304))) (node (node (node (lf 79791760605864921497911300) (lf 113259898847256) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 11476983951) (lf 1153014973027663892) (lf 11476983951) (lf 11476983951)) (lf 679963) (lf 3408159)) (node (node (lf 26939175854089) (lf 1135020364117164060) (lf 26939175854089) (lf 26939175854089)) (node (lf 1581121) (lf 828755793683021866) (lf 1581121) (lf 1581121)) (lf 1925315) (lf 3440993)) (node (node (lf 119307280490633) (lf 116561118134336) (lf 119307280490633) (lf 119307280490633)) (lf 1663051) (lf 15906676941) (lf 105557411520540)) (node (node (lf 8412490009117514285188) (lf 1004403883113906214) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 114912724066449) (lf 17114816747) (lf 6346364587667236257808)))) (node (node (node (node (lf 1204363) (lf 94567664025616) (lf 1204363) (lf 1204363)) (node (lf 57727649128485) (lf 8560036922513145774088) (lf 57727649128485) (lf 57727649128485)) (lf 102762974726248130400632852) (lf 141304358953199)) (node (node (lf 2885804043) (lf 9298167903037351002136) (lf 2885804043) (lf 2885804043)) (node (lf 1396149973103820822) (lf 101165807632432) (lf 1396149973103820822) (lf 1396149973103820822)) (lf 6241820701) (lf 3244351)) (node (node (lf 3422724115) (lf 123155906297886) (lf 3422724115) (lf 3422724115)) (node (lf 1663171) (lf 9003056044246666379320) (lf 1663171) (lf 1663171)) (lf 15369543845) (lf 3539321)) (node (node (lf 1269899) (lf 139652204838996) (lf 1269899) (lf 1269899)) (lf 130306155323533) (lf 17248936173) (lf 12886237248))) (node (node (node (lf 11074117765) (lf 7822320286348798918672) (lf 11074117765) (lf 11074117765)) (node (lf 128104447385737) (lf 140748226920460) (lf 128104447385737) (lf 128104447385737)) (lf 2023635) (lf 3195139)) (node (node (lf 42334217805837) (lf 954857684640038940) (lf 42334217805837) (lf 42334217805837)) (node (lf 105565532782744) (lf 140751448309840) (lf 105565532782744) (lf 105565532782744)) (lf 1827023) (lf 3375433)) (node (node (lf 116558434312338) (lf 138549740404776) (lf 116558434312338) (lf 116558434312338)) (lf 8412670170696942895236) (lf 7047274569) (lf 139651063988259)) (node (node (lf 8191210140627843104910) (lf 8265096213702441074752) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 131405532717199) (lf 16443662515) (lf 17046683715))) (node (node (node (lf 11208417415) (lf 8264852997332330070040) (lf 11208417415) (lf 11208417415)) (node (lf 24741897609229) (lf 1153051256375050252) (lf 24741897609229) (lf 24741897609229)) (lf 729113) (lf 3293461)) (node (node (lf 9731956875) (lf 1135012667535654940) (lf 9731956875) (lf 9731956875)) (node (lf 8523341855) (lf 9002839860469435924516) (lf 8523341855) (lf 8523341855)) (lf 9445746397716005126304) (lf 3473749)) (node (node (lf 31337759301641) (lf 9371846803936382615596) (lf 31337759301641) (lf 31337759301641)) (lf 57729259986953) (lf 15906726059) (lf 13087473688)) (node (node (lf 1008911880453079184) (lf 1004393985495842824) (lf 1008911880453079184) (lf 1008911880453079184)) (lf 53331750363153) (lf 206715971502168) (lf 927853686511222860))) (node (node (node (lf 84122371432583) (lf 139648178307096) (lf 84122371432583) (lf 84122371432583)) (node (lf 104465014505614) (lf 1153055654958497812) (lf 104465014505614) (lf 104465014505614)) (lf 104576584825608356753915930) (lf 3522847)) (node (node (lf 10035389073414974177288) (lf 1144030862041055260) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 175926222979120) (lf 1153029268155433002) (lf 175926222979120) (lf 175926222979120)) (lf 8929278100447367282850) (lf 3162467)) (node (node (lf 6789122479188201341064) (lf 113263120072776) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 99740291179273090748661770) (lf 9298226494919463764140) (lf 112163272884252)) (node (node (lf 10847144904496058220550) (lf 127558314950704) (lf 10847144904496058220550) (lf 10847144904496058220550)) (lf 15101206729) (lf 2072701) (lf 8264825971336519286800)))) (node (node (node (node (lf 1597587) (lf 105562780467216) (lf 1597587) (lf 1597587)) (node (lf 31339370061833) (lf 140746615554056) (lf 31339370061833) (lf 31339370061833)) (lf 9003002018649834406036) (lf 9445881518900173848766)) (node (node (lf 13624254603) (lf 10603446300) (lf 13624254603) (lf 13624254603)) (node (lf 4362543145) (lf 129753110380592) (lf 4362543145) (lf 4362543145)) (lf 15101305045) (lf 3440961)) (node (node (lf 12013756563) (lf 9298023791147809767454) (lf 12013756563) (lf 12013756563)) (node (lf 97926681079912863791333380) (lf 1153055658985029712) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 7047274535) (lf 3391869)) (node (node (lf 1279072873654468620) (lf 7600959383852160712768) (lf 1279072873654468620) (lf 1279072873654468620)) (lf 8707854109071898132676) (lf 17248919785) (lf 14227767331))) (node (node (node (lf 13221798021) (lf 10200776728) (lf 13221798021) (lf 13221798021)) (node (lf 1044936279962468488) (lf 1153011673955860492) (lf 1044936279962468488) (lf 1044936279962468488)) (lf 2023575) (lf 3293443)) (node (node (lf 774698310208405636) (lf 12885426204) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 2056371) (lf 6789149506826970382372) (lf 2056371) (lf 2056371)) (lf 12986944728738600517712) (lf 3375437)) (node (node (lf 1677910035) (lf 7822320299542938452008) (lf 1677910035) (lf 1677910035)) (lf 6912860231) (lf 15638257865) (lf 10939924496)) (node (node (lf 106113677910169) (lf 9298077857433082495048) (lf 106113677910169) (lf 106113677910169)) (lf 8781650092566125265038) (lf 8389566565) (lf 918841539252813888))) (node (node (node (lf 40133315338247) (lf 94568200896536) (lf 40133315338247) (lf 40133315338247)) (node (lf 59926672416805) (lf 140748226936846) (lf 59926672416805) (lf 59926672416805)) (lf 15101272265) (lf 3490073)) (node (node (lf 10671497359) (lf 954873077803057180) (lf 10671497359) (lf 10671497359)) (node (lf 17114341567) (lf 1153051257985663012) (lf 17114341567) (lf 17114341567)) (lf 1925349) (lf 3408215)) (node (node (lf 10330573028832560988180) (lf 8265069181109560524844) (lf 10330573028832560988180) (lf 10330573028832560988180)) (lf 99135754527527676485877768) (lf 9224444023324234301610) (lf 954870333587488792)) (node (node (lf 417827) (lf 101165807853624) (lf 417827) (lf 417827)) (lf 123709085573321) (lf 2056315) (lf 1135023667417153620))) (node (node (node (lf 92918464454789) (lf 7822284261949826400280) (lf 92918464454789) (lf 92918464454789)) (node (lf 130854635749518) (lf 1062939682751217700) (lf 130854635749518) (lf 130854635749518)) (lf 1810587) (lf 3326247)) (node (node (lf 79724190736521) (lf 7527028273677414498334) (lf 79724190736521) (lf 79724190736521)) (node (lf 106115691389089) (lf 1044936275599491120) (lf 106115691389089) (lf 106115691389089)) (lf 7852630117) (lf 3211625)) (node (node (lf 7969822190145161576584) (lf 139651399532616) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 8634004080183119200394) (lf 17114718443) (lf 138551552344092)) (node (node (lf 26940786663461) (lf 140751447679056) (lf 26940786663461) (lf 26940786663461)) (lf 8265082710607389065360) (lf 1711436586065690716) (lf 774698303697944592))))))
set_option maxRecDepth 524288 in
private def p20043 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x194214fc72b0d8d058e4a1892d053e250c2f58be905ce317c0e2862b10320adc49684a31856023c0b18a2490331fbc25184b5125a18ac6118c2b103a023c40c82d300da289a62fc4a3096a2ccc21a88618c5613520b1c06700d621820adc1630852056a62ec62b18552fa625a81c117d10a1e143890298b712e46114c5388ea119c0ce4b8182be2fe434f441b880e106a5bdc4071701197601c80be850f250c496828716f6253442f844f095a12440a28bb10de21bbc37987130d461c5432e8c5305ed316616982f0850f250c4968b7b129a0b9c25d84ad0bd6307437886f30d460bdc17882d3050e308e3118c2298af12a42b9860a98ab12a4305428789760a1c40e81bd17d1300e25d8b33180606ea610c44b18412cfe5728225167d314e2ee822302c12e2e2598b8a98a32e1c622c5db188a1c7a59cc4b11671312622b8c48989f115c24e84010256170420b8c3b9876176a621c4010256310a626c0b30335312e1bc8486978b12b424785e1178931260af8b7d0bb5311e330819e988b1c8438746698cd21bcc3924b399672069a621c5c1082d2e2624e84570b822e6a17ac1a717120bd2620c123033930fe059819e97bf032c5ef4b5781062d5a61ec4b50c62306a61dcb530e1d30e603e8077004130de256844f091e2e62348c72b0d21163e2c78c30986b2eec3864c33867a1b7639586dd085d30c62e785d109ed30be23a8bb4985b16e42ed4c2b896a0fdc22f84d08d4b1a9c35246cd8e121b32614c12b184f17045d14b25964a3096239819e9847162c30e4c218256057a0c0c4b305ae060260fc2a31719307622784910985306e1fe84d697af0a8c16984b1089e12445eb4c1987fa2daa60bc4bb03260b7406f81b6982318bc6084c1589760bac5994c138c4a304625184d48817102c2434c0f87d20efa606c5e11769302e25083f109a12f0e28581ec970b06745c28bc2980f12ec60341818bc206045934c09889a0f5c2604c0785ba2cca394c72b0e522eda602c4911761300e06f81d896ef101c5bb4c019762050437a81a70cef1a9c33b4bff89420fcc26946938e261a4a5fec49108a22ec40af8bfb8dde2fe6389865c97ef1cac5e1418183022ed25fac5e117dd2fce21786590e561b725f8c69b0d461cac379866d0de2069c23484c297172e2c0d34bef85a62ebe5d78bb697db12ec5f64bd985a62f625f6c2e716652f66258849117b12fae25d8be985ce2e0a5e3cbc70cd917b62f785ed09ed2f9e395866d16692f9625c85f105d6188220fc407094a107a5f1c407083d106e192841a97c3029c0cf4bdf814e042a5eec40708352f6e37986f097b311445ebcbbf09852f560a2815e97a706745e8cb930cb52f3e59d815e979b0b3c179409189720bb42c5861e811f023c0028090979719b4395869b05e52e6e095840117352f262bf858309ed2f1e39586ea978712c45e14bc589861bac3958bc38e5218425d9c49d17652f060c880d503652e8e225840117452efe17886f10de61a8a5dec6eb17771cac3944bb98bc22ede25882d30c212ed625882d70c212ece16a8ba0976311442614baf8e521cac5d6c69b05e12eae390871e97531b6437987250bf92e9e059806914011ae639086b88dab1c4c36a4ba58802111420b8b5516512e8e20b815f0da71b4c390865a974312c42f08b870e3e1c843968610973f0ba430d4b9d8cda1cac37584c29737105c36a87130cca06725ccc5fd09862d365a6871e972f11d42fe4b958b7217f233ac6f30ce92e4e39086629723176c5c7c6f10de61c525c6c2d1166a2e2e1788b898cda1cac34d4b878bc217f25c2c72b0cc12e0e0a68b3296d712d45b54b81894a0c9420e45338556115c0b045318a6614c42204b7f806a031a5bec7150cbf1bcc32f40c984920b32062c0c5000e03225bdc943053e24b25bcc5130b912d7e218843316bd2dde24f841e8d5f1ba43574b75818e0e761c9839d090d2dce1a4802096470c3420883208ad3079c591454d8a9a15a25b8c45b088115b62b684f696df065c0ca80208c6b18d400146378c6e000a347c03703e707840f9468b83c200ec0f946898e321a2233dc54d0a3615a426d87050e321bda19cc3130671016602c844084d3078401b826903d518e631c867a8a9f153c122463d8c7a1a3a32bc313007e145c19a46418c82195a340c7190d010e9e33c871b0d150e8e1d3847b07451aae38586aa96db078401f851703dd2dae24f845909a501260ee804903ed2da6395866c96cf143c3054b65808a147c0fb4b6385ea2d8638887130d3d2d7e25a84cd0996186424083b896bb12d422f83f909a52d6e25a840708b21102507c20b03fe283a5acc4b7168d156e2fa85f309ed0db60c8802086cf0db421883668ab3156c2ac848696af118c0bf4b558dda2d4e39086d296a31b543898664969f198c5a6c7210dd92d2e1b8838c9693092413e4b47868a0efa5a2c5f10c392d0e25a83eb094213425a0c379073d2cfe5098a1b041e287259ec4b308ae050415581ab02c22cee336872b0cb12ce630881818cea1bcc3994177830210d40bb4b3782a2063c0dd4b35896606145974b33832606d2598c457054e176a597c2d1164d2cb60bc817b165702041584b29895a111424584c2964f05240d34b25891a0f541c644bf891a12b41ea809f88a212fa04dc09b013e121a591c11d0525) (ReplayFast.packedGroup 6 0x33d2688c06919bd343e21d83c0994f05146534d0d86320e32685c5790c1d342601c83349a0f16341dc4d05887e06d2673c6a706b90d8622a85b908460c641b08ce706b9340e36186669a03022c67fc011026933f62f8861a99f71b343394cf9806600b41d14cf788ae05141538cdf1746196c2dc8b530c1610542408319073d33d61cf83a306fa00d405f4cf388e2183a678cb69177630be6178b268e33116438c4cd98bc210bc35a872f0e461c5466c4cef8bc2183a61ac3530bad2ed65da8c3516611ace200836b06ce0cec18c86b316a6104a5beccdf16fa3392676c193037533ae09582a719711c4600b81348d9719c4365871099d3337c5be8b3099cf10b42ea8160990716e464143b78ab20edc1bf4ce5854e1772671c31b199d338613a823a99bf0514153816099bb0cf41d84cdb8132031a66cc60f0bae17e42bc85350ac216a266bc0e1022533560a081850349334e2c683bc99a317842fc4ccf891617045948b5596aa104a302c605090d333624884c3030a1bac5b481a499972d4c37684c299931b0c36b4cc78dda1302662c2a702bd330e0a88020998317843084cbf89060f0265ecc530bf932ee28983348b9b0de41dc45cb8b9a13842e54cb98896170424a8cb79876105a65ac371076132ce23983b09963032c0d24caf89822d5420b4cad82a20482655c2cf0375283e24d812b18420c6c5074ca98c7e1b7a653c2a7184132961ab86dc99131b8c6444c9f88ae04ac62186d302b9326604e80c698b318d43294c1d8b822cc2607c03f1813145c0f94bfd8bd2186a5f8c371075d2e961c584710bfd2e6e01e833496cb07cc1204a0f8da61052395c34506c51c86017803308391c6e2dc812308411c6624f84d08e2715842ff4711895e327a384c45d19311c1e2568bfc8e0712b45f846fb892e2e6a37cc48b17491bde1518c588de712dc60746e9895a3022373c4ad1839153627c854c8dcb0824507454f84222d920eec1dd0a9d06a625981a8898f12b4263429183be0a420fbc1db03ed09160ee8244848f0774123431f861a0c7a190c30d06410c8e1868322876312bc1d844178802105a209c4010825131625684c48c2312c430841ad896606b20d2c4b3034906ae25981aa8c1f12c430743b5895e0ed21d7c4af075d0ece25783b28d6b1bcc35a46378e3618da354c71b0d511b0e38486c28c9f1c24327442f8e2610ba371c7130e211af639086bc8d831c8436044778e5611da34cc6990e051ac634c86b08c871ba432146478dd2191a32ac7070ca91b8638c86e086ef1c641bb43438e320d0a31ac7190c69136e37c84da8dc31bdc26d46df8df6136a23bc6e508ed1af63738476885f1b8421746b58dc610ba359c6df085d0dde35e837686871acc1a146438d6a0d0a001c643000518ee31d8002994705240d3c4b3034d130625684c08837116c252841a8c2712c43094b2f89662cba5ffc4b517fd32063158c80968f0f845a34c5b8bd2316a61ec1cf1879304e25c8c12982312d46084b4589722d120f8c1e103e10cc61898330866f0c4c19b4121881a04820f6c1e103d907be0f081ee83d707840f541fb83c607ea26bc4b509ad135625a84d489a712d426944d1896a1342211c40708451076203841c8843101c210437f862e0dfa199c31306650cd61898334877712dc1dd44d9896a13621a7c315069d0ef625b83bc877312dc1dc43bf896e0efa1e0c4b70781188625c86208c3312e430c461d89721872149c1e7052506e625d81b8836712ec0d94b3389762cca0dac4bb036906de25d81b68c3712e430d461f8972187a1f5c45f07d52d0e22f8b42966f12ec59b4ca1829605e20ddc4bb0375327e0d2847307610f8e1a283e306d5027e22884ad02c22fec04f4c9d986a176a64dc145053532660bd817f026230e25e0c4bb1781325e02d831906c9311e2b083a28cdb19b43958c4687d712d425083eb09a532560c2818099271c94362c6f30d8932463638724981712d460546b9867a2d2c1ae86b90d812ec60c2819c973f178424e85fc973312b45cc46f1897217c45cf46bb895a2ec437886f30e2a1aea602c4ad1809035606a80d90041310e22b849d18851aee22b82ad0d75323e0a68c14898712b42614b83896a07045c14c8d889217042ed870f0e3f1c8438f85fc99171c3c2eb4c8988ae1772643c4b30282069a635c3cb18d5321637886f30d460aa417b4bc383c22f0a641c12317c51aee29d85dc8d4f1c4c35d466b8d4e19aa62ec4a318b932062518c1a98ff06145934b478b1a2d1a63ec4a318551c2e31185e90e1531ee2f482ed18b5218625a84a310c131e63158c748e1712e45cf468d8e161a32501c0b31405306e25a81c518352d1e25d8b4698ef02ec0104b4781ce2d1a20ac401082931d625d84a308c2070426a4b8197020bda639c4b509aa1344638c3fd03a131be0958ba285eb12cc17a4c6d97261a72635c33d06bd313624d8c4c973b12440c284b3173a2cba0b1c163125a250c1548b8c8c7f000c374863e98c717ac6314c6989220614600c4b31801319e04183fb022531962598c1d17ce1baa631c2e918b531860338160964f12cc16b8b2698470a942ed48198dda198e3908663033d1b6629d82a50bb90a1e2318083022a044c04c80c7007200d41b2843d02f1058e143816312051b1e37986d88ca312d460d42b78d4e)) (q (ReplayFast.packedGroup 6 0x16ec2df809f12f202b44c183ed09860ce4377899717f218a40b085af0b5a016c2aa856f0b060d9c61885ed0736186c17f8342815b25e41648995091e2e440a28451053a07f426186ef17f205840568339132e18a4180834380b62a9451b80f11b3e209a19cc48f09861bac5dd89790f461e7c60685e10c1e245428d853d168e1bf44c5857b0dc102b65c88145053a11441648995091e130c3778bf902be058401283010606029c26186ed0d821bac1c089790a6a1e8c25681fd13c602b436e88270a3a011c1ea853d0dfa1bfc1a186a906422d2a056cd8107f600e419c850f0b5d027e1648d79132a16fc2dd848f172205143d1879f08a20a7429b89e113060f4426086eb0dda1bbc3608bf900c30f442478451095a027c0af802506ae01841ac86dd08d610141c6838b0ac61b7c32080ac93c31144256829d09861bac3778bf902c201a41ab835b104e1b741fa89ff060e27826bccb9116521bbc3718c1d17220b2414e81451ae2232a5c8c2c906ba0abc14e887310e221d46bc85c1172136ae0e18d04978f05240c282d7178e069a663c31b09162d2c3608cc69b530f0c1e383d110de21ac2c485470b59369e0c981b69b4b10d421e83689b470fbc1b34b8f96622e3c602434d828235c206ec34d01ba0eea6c0c0851b0136860c781510369332e2458cca9b3f0fec08a4cad831e32b26cec151180d02be16f8c5a800702bc0014d9b8a7a01bc32387009b330dc41d9435d86020d72624c5b91891365e2c9886e9b2b120430e4cc382a6330a6c9c0df036d362e2508d8a9b1b04ac2258185179d32de2248cb69b0b112422988849a0b0b8406f81b88e47117c1fc836a8d7311fc23e82e51a0a1ade172861a86bb0abc3188723080211246c389650d72230c41f88c109260c6c0a2835d0946232c2e0841316a61c3c598435d9b0e230426b8c3d17620f0c40088c500d212bc19e86dd0d6e0d7235cc6310e4636146c686b89b230b94219861a986712bc61946b98e46125c31889651b0e1124157829d10d621b418d86b9094621d461dc5c118751afe2c585a68d73361c435896510da0c6c24b844909ae30f45d883c30fe221bc059833d16960dc435c86bf053e0ec46c7c0ef1549259625089649b1b04ac5354c6f892e051463747238e462fe41578871028a115c46386311b0e25e46888827187a0ff424484d9086a301c48a818519be016c08981150196029c33681a48e47231c318872f0e46363429a8d590592265c4ca849d0bc2183c2bc87138e26169a6c6c72f055e21c43188d8712f23564164899708ae26546068ce5122a1c5416e8193036e197c68880df104d362e1f984d69b1302cc24d819e9b0f117c1fb84d89a23115c6884c3b9876104a6c2c2af026d360e2b385fe9b03151c1fd83669aff00ec6bec51503e535e62278d78979f05045e78c869af7119c2614d798892115c4484bf797ee1302135c51104d607ca6bbc2d7132d35d618d84149ae732445c34c9d8bc232743084cf78bb633265c784c0984f0c6c6644bb187ca135a5d1c46908ce2ce259dc30309a9259e0a28c4892cb0fc426b490d8b8211242ed40ad825e02b431f4345868a0f841b5490789222ec2381c2d102921c0c178480b9016252a482c0b3149522de16b8c689017217c4a18965038e22dc4b38c5d094618c4225812b038e073c24b890d0152202c4828145054e01a4507890707e215cc67b490d98ba18c4225812b038e125c59d890d120a17a40a282a71746283c2dc8c57120d259e4a18c2712cd2ea662185e10b822ea2613c12b092e02a461349678c6204ac24b8967184f309c4854967828204ac24b82a7174617046ac896692cb250c164896497ef2fdc375413b895215cc1cf41378276002409b4d7182561c1a4b2c85f12ca22da613c145054e309a65cc5c10bf9043e1fa810e92cb0514153812b19721c1c4b24d6f8302258a59dc1850256125c5e98ca68153329c59d8c7e800702cc054831f0d62000a45dc0a1004122e607383c0916f250c45c81c7107a22dc16488ba9adb0cf445a8d6b87ca16342d648bb8c6222ec2e0889d1ab222f42f08bb49ad3162c30e4d6788f6134245cc943059222e2630c2ad18c135965948d6399e21baa6b0c317090d357e2e08c369abb17045da4d5b8c52356616f8d578b162d126aac2d71789354e24584c09aa316241dc4bc7978e2ca26a7c43f037535362f686188d2b1a543498675185f1cbc6174d4b965235265c78b3097232e4459448b9916e22e445d4d478dbe1abc18f4d4581a2069245cc83d1172350e59486ef0dc63072583c215160529c6583841114e135065f18bdd0c1604cc19ac50f066934fe0c281a69a7b0d3c2204d3b87e22daa69cc0d119b933262498b4b1992104a699cd33082534de2508d3587e2134a699cb5319151ad635a87149a2b19845b4829f0d9334540d246638cc61b22698c4e90b9134be28983309a5b2f6c26145b58b6a1722695c099017d34a62c58d278be21882692c345077132f65c98bab1979348e238838e9a4310cc21f817882f710fc0bd4bf1867a2fc2665cccb082d347e0dd80e581c603940104cd387ba0de46694b4187ba2d0238fc5e10e3d347637185d68de716343794d1b810205da68cc13d0349345e28b83389a2b10b41d84d1386320da264fc069028a327a67ac45b094e15cc1f68b7b064a) (q (ReplayFast.packedGroup 6 0x147602382b48807129c2e28b6717b90c1e5648add04aa2b4217fcad3147e098456f42e5999217720d0c2111579066604d81b9017d03ce00e801f186101fe28881ec80c7127c22c84d480c3066423481a080a314a42e94047860603cc03f82af008e113c0308851013e0b2443a848f05fe21dc172805108fa11fc25286b90d6e187443681c3087e15e426187f103761bac1ea80cb053e36646cb405180c20abc023885105fe21dc17280f300fe0b2443a848f089e1d5c3a9809f053a01442a2830709821bbc37185db0b721afc2878bdd00c63642183c5410f590bfe02382af01e601fc16488750bc20bfc3758bbb053a113c37786e30bba14d430785790dda2eac247871285ff011c15782c910ea03cc03f812f891e024e22784c280c711f45ee805d88660242028c0510c3a187c2e885ec80a315fc2c18c310bda1ada023c51d06320c4c023830101e601fc2288061013e103c14e81fd060e227c3b4876b0ece200429b81450806230437586ed0dde116c31683290d221b8c5fc896711862cc46728cdf02be11fc24484a707aa018c02e88cb0b760bfc14c829b022e0b3c0978da1036e06d432980510c6a024c010451d808e03cc03f8451013e0a7428e80eb0a6e051420188c10dde116c3718bf916621c6c0af451d808e14722b1c48d0981011e079807f053a158c0a28707180a1bbc2288bf919be07f402346e1818a28da2b1c0f300fe0a740a2870702460c04030809f171e16e42b186e10c8610822b1cb8f08a230143778bf9028a0584034870702461bb43608b931222116c316856312251b86079807f053a05142288c050dde2fe40b083010dc203c41818aa48dc303cc03f8b8f0b72027c14e81450e0e048c3708435083e0c042288c050dde2fe40b0830706062772322c0390c89277651b803901822a9404c80ef14bd1b861808c068c8b02640604643886a301a2c7c6ed0d822e4c2488b248ac702cc24885b908420c6459242ff8d8212b427d851f05fe14f41c586fd0ac61b8229bc45107ae01a42638bfb19bd1476183880089cb0c3c28e86430e0214f2201c451180a130c2638801091a0f5c461862d11810f8e01d842286a300ec01f841c868b139400584f3026a17245f143398b722e3a183c0f300fe1144030829d03fa0d1419c8cdf17f21bbc6028306868b05143838306867303ac0238307913e034e0e18c16808f00940a28451095a0a745c78c05024a1bac37786910dc6177427d80d3085e147402383571b35034e14e81df05de100c069828d0d0a1a3431c833881a7277418389f880c303cc03f84ad013e103c157829d03fa068c22783450292163c2478b3b16f6276c26187b70f661bac37686ef16d21b043718bf90bb617744f181610b7e16ec29a8025119a061409281a51722034c4bf853706b60d5c030842f13120fd44ff40d381d6010c02d87b30f6e0d4422d83e300de26440698644972320b40e98d8e96f72cec079807f055e276c43b4b3b868a35623d6cda910d915063a987570a8221bc1e583cf10d61fc41928d808a830f742a0458f859203cc03f82af10ea276c4ce8345013e0a742c78c051195163e3d687b102921bbc5fc89e302460b7c2c749db8292113c16b8ba3031b358c261418b804a321c0d5846f030a06340c58043085e04bc1878c5881a7034c31a49678dc62fe44ed462d88b6106c5bd85b90246259a0efc1db03be0a621a2c0f300fe027c157844f068a18b431488751aaa21da1a2c307053a18b43148345133a22dc46543458292113c207848f09861bac37686ef16d22eec36086e317f230345988ce502c21edc3d985bf0b7614d402d88cd030a06940658345105a044c1fa83fb131225fc593c53700c10d1602d806901a225fc4c8845b06892ac624784c0953719cc366867109662a6a079c09f093e11640794a9b81a20cf4217846b0761278e22b815e93c3116424f863109a9276e22b8b311906057a4c2c459093e04742db85690a251e8e64a88508f4314342e4464197ba19045f140f386022cea03fc09f055e0b6c03f80eb06020c0c07984a5130a232432ec0b3146e0b1c06240f386060c04439814508ae0a74164899901e6245c46487a10246232407582c7180e064c4a68435036e02c420e80e30cba28da3d0c49d02be196c5c981a101621e7e163894c81e7232424e8185028a115c3cf866f0ce22e4c5fc819f187e058468880f301e226144bd83ed15351e7e5938d571335144e2e48513083904765f18bdd023a190601e813480ff0c0c414864105b6355c4cd82db0f521e9c04f807f0386232464a89168c830b244cc458f8b16187c30e84330ba211f420e8be30a2617b203fcab105ae245c03f80d48af712bc0a28457067a01a468889db17e50efe1df83bd087a120c0dd436d88b62dea03fc2e101be34140db807f086a11fc0dcc0350072107206acda101aa06466d081b9036e054c1b6407f9b42341406f8153036e042c0c8807f00410d7606b80db004109ae01b826a813f0d7404f829d1722264c1648999189e23222a0c58906f216b41dc85410a8a10ec6a643738c36163c30e43439b0225f219cc2910a9e0a6217fc46b06e20dcc36e86df008e190a04fcb9108a235e417f86ef0dc62cc404f8ce485ff0b244ca848f172202b622884c2813f14d46bc82c9132a123c5c881450f421e94228829d03fa) (ReplayFast.packedGroup 6 0x4dc04285c10b96307c15cc2ef107e0aac1598aac810b124c17788cb133221d40958185055605044f58a670cb2196c15c8b6917260694626819b019620ac05383f9010a043211ec23d0d27307c46342f585aa17845d7423d847a172c1c385c115760fdc3138ab5183e17042498449119a0b5456882a305e90e1e60f88c885eb0e1c61d423d8892100423183810966232c0c282a305a2052459a82f50ce21b8c349842f0bba0a6c19d853503ea082c49b8087047a345c1b44cb5878e32d26dbc44f05461c0a6cfc33d1b3d1b5e36b8db29b6b0c6c6d94d7586e235d26d9c4490926104a6d8c7170d4a0bc26cfc0d106e2367a198c50f066136be24c8d829b5b18ac6d4c3e50e3134ce2248d329b3f06ac67d8d749b3705245c54b6396c6176a6cbc0d106e20b546c787310e661b3433a8d75085a06aa2aec55d06fd364e1e48b4a9b23156c2434d8f85aa33026bac3c907610e466c283909a730f4c1b88d389aaf172c5564b778c4e0ba46ab4b7388b22dda35ac31516e50d5e1ab842e8cbf100422b865f0bb60cec35a4b9180d22e4264bc4590372356238ac2b3155d197e22b85db0e1e1c545a9865f0826325c0b04bb18556115c16a8d7496bf189c67e43e78c4e16241f28bb116be134206ec3e701b9361618c85b915910e9e2a385a8852f0a8c2ed429185561b8c5fc869316ce2cc44f58533052e0a6c2d8811705220e9c0ed4d818b16188236bc6cd0dad13ce27985c89a6313746984d7989c613c42e44af989d613c42e98af890bb17044cb47f5878216741dd406b90ba01ac3fa4d17807e345a504c069141135d62ed870d19432da45dd8ca09ac716cc2e484dd0ba5356622c8b7719761bea1a4c349076d355628881f089bf137c27685c89aa703441d84ad18bc22b446604d298a1a143c2114cdf9a52303252fc62914bd2fee02d81128ac70f1c2b149e38292337c1538bfb13c5354628881f29a9b18a41844d2987061cb2039c29705360a442928072985f19c46174d23867a335a682c24904f133a628b868e96b31c745dd8c0c8bdb356c44a43e187c22d62112c5ed19f903ee110822501f533462e0856719a1339616f8cfc987f159c05a838e96ab0f8461f44db886633f21c1cbab16a6126422485c108260e0c26d45f987a20c6c5aa84c087070e0c2fc4bf787a22fda671c45702c2177402d8535047d337e24680ac99af0dc406881a519f60ec25d6c2d5175a331e5b48bbb198d333e14282f697170b545c58475175d33262338d22975b0aac5d64cc785aa32863088475190d2bf657e84cf16052ff622b82ab0bb918963128bfc961725cc2e0896e95f30c54204844095e311740988ca0860f0c1c578825f04a22be2578cb0b04b22bc2657c14b024105ee219817a990707e40fd426b8b3e09ac120408d87d2335a026c04d005a02323bcc2e91a51134e1fb84d289b7100424986bc80eb1de43bd802080e718f426d400180e6000403a4c3f8b1a3492614c2e71b4d2d662c68b5886e7186c1b984330805305e2e78292974317045d04c0189320c6c61d4bff89622eec36e846d0c212fce2498d74974712440c64b9188ae33a25bec44d19c52dee22b8b7c83f3078c0fc46538916194a5b8c445199d2d9e22b8ce486ef115c66f431186220dda2c1c4a10b052cee22b8d84837f05340df46fb88b21bea2a0c4610a812c9624e8c2895bf073403141bf837e301a2f6c5d10b9e17b45e4861c876f101c5b843af87960cf41d740a3890e028c1db44a9832612ec2f584a9090d2b763d285c10f612b463968bab0bf12b2622c849f17b92ac605b874494bf0b8c18449f3862613c4271845d0b922f720b2c16508811b96065805b021506860d089f30dca2b0410a8a169427003400d80bf018e0fd409d4a0d8bd6121a3ebc3dd02751f3e3eb83c707a21f3a3ebc7d707961f3209dc313062e04ea4fbc317062a35424f9c1a1143a2b3c1018ae493e3122c40c89f893df1efc18d87c293db1f6c3ea831b0fc127ae15589e28e570f8439549e98af214d42d346fb893e1072300c44b0df517ee2fd84670c01279e6b184c493cb119c23a8c008b0f09342af45818b0e160427b49d98f961f144ed87848a9f26ec4db89db1239076e0ed854e93af16c4148421d88a60872118c50b046e00c40f7404f8462013a344c689052114be29781fa83f313ac0fc80208a5b14b40fd49d593aa27cc4f3820113d927564ea89e5042627ba4eac20703fe27a2027c52d009e07ea2a9c55313da276410189e68aa7154c0ff820913a9154e4eb821513c9148e291855313ca085c4f84553841607fc4f5452393ce27dc10289ec80df010c0374045808a148a122c5530489148e29181f694170614248819a93f713142638465084e0ec24fcc4451aa519fe29e86990cfd27764ee89fb13e6085c4f444d588c213524eec9dd13ee086c4f349dd842608844f547ad95ae2c5c10b8b008b0b0b842c2476b88c2072c5ff4767867a0f2c1d845858386364a1a5c58506960ee23a9c4a506f20f742b7832b073d1c4e22683cb09811afe2268ab08cf7113426344f989f219ea35cc45d00fa04cc0bc421d87a2331a0d0c1a1042e082c1118a0a8343068410e8205142506860d08a0c8d6f006c00680c68ca711146574635856e1bd22e2c0b301f9160e1ed84d08a83073460845298a2a07b215ac09f0569)))) (q (q (ReplayFast.packedGroup 6 0x584019866f035a21ec2308073135e325446840d781ae044a0d6c66f0852118424c89ab00660ff403984d9035a170422483830b120c6c60084131a660a7436885350a762eec30c81850cea020411f8113022a09d413585a88ceb26e449e4619981a23621c1c4490b82118424c84b3010618640c286750e1e0e0c2f089748ceb020c2ed85d7053a14d45ab843d0e45186622485c1096623640a48c0d0d661cbc29a8d1c8b13233c4d38185137106b646989bb030a303416b81490e5e1ccc3718675035a032c2c489a10db224ec04081128b13032c63344298cde26ac0b0803310fe17040198161108206141fe89b91106189c0398d8709ae10cc43c847d0c3215e42c4842910f926e625985e119bd26ae60c866e91ab1bb45c986eb16d20614247808319611dc613e876f80a607ea372caf10041143e287850d17b9186e0c281610066113c26986eb0dda1bbc5b48b930dc621a430d845d0102346c0bf8123027a282c5ef81a48cdf10ac0198971093a06140b08033089e134c37586ed0dde2da45c986e310d2186c0408149034a032c5d18d1512ea06144b5896907a21b940a48ca31286069416787708c3712740c282b10cde020c5ab861b1a2919be4b486d9125d186e0658d18885700cc45f416182c200cc4b94161806610ac0c2861b07ea05845b582b90cdd186e2158185006605841fe8b6b0c3619be5c481811375186e1fe8b6b030a189c03985f11b0e2adc219861b0c320b3c2c48c870cde2d4c62189ab13420f144d8416182c200cc4b846e5816e159c32f8bcb1a06332232fc49d0dc910ae01981610856197c15c83fd16d623642f08d5d11a5197e153816108560ff432f46e58ace2f2c33485fe8cbf00cc0b0842b16d6234422b81410966126446985c11802197c467442b806623520b0c03308561b944d68161030a050460286eb16d2069406586ef17f20fd45fd83768dcb10ac0198161030a050460286eb16d2069406586ef17f21bb4360849118fe329c5c789e306ee26f44dc85b90246016c3bc810b011a044c21980a713660f0c5938420885705840c28491180a1bb45c9842b17c205043758b69034a032c568442b82aa1b920b0c03302c2235a0c5cab303490586153845709a61bbc5fc86e30dd62da4019876f02aa10ac0a084b302be05840918c1d1662276c46985b9031623642528be3059e17c42198d808dcb10ac153844f09a61bb45c981850dde2fe43758b69091e1b92215c48f0066210405686ef17f21b8c0a082b3089e12cc21588cf054e30741bb8b6713be234c02d8535085e116c19d83fb06d510ae019884111a22df4153842a996305246588d1587f62f840864d0d8b721082372cbe10dc92c9e1b88d0c8ee3032c68a442b891e23443b8876f10820f440a080ad0dd61bb4377842b0d821b8c5fc8b268dcb06140a081610dca069268ac58b1691344e040811499ef0cb41d043ef87de0c941d04b2796ce16ec2df8b268db3114c36c4ce787ea0452636c2f318da067a626c2a3155d311e6bd8610987711940cf4bf187e62daa5e5c49b016e067a5d2c16101962fea5bcc32b08452b461fa8110956b0a141794ab381960442556c44911f3170414b47af97262eac0cf85fb014e311a36bc0b1033d197e22f865e8d270a44338442986361b5c17a434583720302020c3290e4206e41a88040834f2f2c0d342f5878a2fc2019c2f5068a267401989db13310fae22782d50282331c4f283858dd61a4c59c403380660bd44c384a107d60e1443a43eb85ea00cc4c383451a7626544ce82ab0282331c32c8c2111950bd61f582a305e90fae1a28c1f11990e1e19280831b450e162308d34868b0d141c28db713310e161a28033130e0fac250897d070a0f0c1f983db105610a44c7434585a22ddc1518387089e2efc269401d803a0d123d5c32b1591161e67386ee8ad713dc2b5837b86f6161a349c469098516d62e5848108fa16d419586928dab120423e841b064a16d4349c50d073d134e24784c28857113c67b442981a2114c1688149153606aa1c2c62709ad0ae6313896482f310a42ed4127883a2de45f14033824e12640bc86d50f5605e4093803316d6116424f83c309a60f9415c88cd1002365c46242b9893212cc0c282b905aa17846c78b390e5a10ac5c986930d7a0e140cf42b9830a20b44bf82b913211eae0bc8127093200cc60c86d5983e232422784c30dd62eec6c788cc82f3307c0bc8db7119105e60bc80328d2b0a8c17b46938d822eac3498d850bf51a4e24c8ba48cc719a40cf45e781a20dc468a819e87f30cec6894333849209b2093cdb7024d05e63138062824f049c60f8178857302cc3318d3882f300cc24f845916d60b440a48c1909a60f9440388e11b3e23ba093cc1f11f100ce6db8032810b10fc3bc40338d2602142e58033026e049c2e08abb14d205e45d9812b10e6189c43b4179824e170415c41278892232c4be887505560504507407387fa189c26c4033983e172c01985c11576021446088c9063636cc3688bbb1b1e189c4664033810a232c4cc897d06361eac3d781850926112420084b3006616f42e18b77133a0b541518149185e1a5459c86d5085e179c20a812700e500ce4be831b08c2172c1c08abb156636cc31383330da22674019803d16d20b540bc813d034d02160428692847b2f4c4f54085847a) (ReplayFast.packedGroup 6 0xf7c6b38d2487c700fc1f14cf383b2075c0a68cec99bf0b441508d8c99b30cf41e683b4987f0dc461f4cc9810e208264ec5c11939324e6a48092982b12746c143af8dd60a7c5dd8cf3075d1c9e24880b1050a2f3220ac12b08291b0e2e08cca836f037c06a81b90e42042a051cc1505d617c421f80a3036d199e64985fe8723199c33586c30e4e17fc2fd84710721331e5e584751b5d19d624b867493d70aac0bc89ea88d336542344cc5830a362265dc02d0116003c0604cb382460182608c1c7182132c61e68cdc86c3126c0598d9282af0d84091815b02ba17540ab4ca3894e121a334c669173d32860a682e719d9198e3318b86984f114c2e08c26991f0b3c1844c85990a1b9a5e6c635098903b606580ed179a06ea2f3c18501660f242f34c5998b204b2643c0df185119161ca8644937313f44dc4621894a0c941cf443d85da039c3108481090a0f0421e81ba974312545d04bbf977e3012625c12316e5079e0f381e505893126488831b1229311e48c85c11229310653d8a8904ae28c2220c8270b8220aa0b9c1bd191d059e0b98167088130763188d86982718c44b24c01889e2f125fdc5e117e70a8c5f74bf18566292a5f3c5e117bd028e051862097c305146624bdf85422fba442cd4f0c4120de5e58be70cc120565ed86e68707113419e83828b131c842c4439b893e1c846ac406d861a351a035cd2908462f8c1cd845b1a11019e035881500da019c41b406b80d6221219bc509066d2f5623084d897a715d41d14215805608525cac2a117a91ab60e482c7050d13560e584d480f7118c35a802100f60d92191c3fd16f103660a781bd01b206ca10ac12d0d5a0c8a101c203042a2b9a5c4c5070b912de631884d89673052459c4b5d829233325abc1e103c60abc11c42e5889e0b925a6cb930dda131259cc44f19992c9e50586358c6a03e256acb9516e507c6018850b03e12b46206840702712ade17083088c0b1824302421d816a0872216c14d1b550d7e0518d4e82af1154216815706bd010622d804095670a7c5dd83b29537115c15585da8a2711742528513083d2a1e5668ad504162afa507c5311a79186614f8b690c31282e24683d50989046e08d813493cb0bbc039451d8a3a0aca1d9ccf30765278e2828548898f18a426349df8dde0514169829093730d6418f41a785a205240c281a68357123c26241a9879e06ac37581a8856b0ad4159488185c62202379c4450de5111e2238bf2809b03fc02649ab896233624b3c2a712cd066620381989347129c6a0462d854e18b230fc3cd153515be2258a0e898f0b8c440858b19fa17bc2d5856f186111a6687861e88cb0cec68583c0884f052459c41a981a20f3c4d184c708d2119421381a919f6354a4d1c3cf098a06ac375493f85d2349a38fc71f0dd9205640a8069127d267e285868a927b35f45bc81f291ab17842ff48d185421c0a440c6291ad121e6228814105ae06344f28469167106ae14f8b6901a206ac0d4842d1965021e043887890fb0a9c434487b855621b22a1c2ab10ed0e164f28141089e32841c2453f8a8614fa43cc4631b4a05f229fc53f09ed20ce0658766905f10246b047af8aea0e923b5c82f079e267a3a9c3d7079620ca399c48f170d1c3659888688e172d342ff46ad8caa1ab2379c48b08251b5602d817c8cdf151c1b1434b880e12dc1bc83dd069619ba368c4b718950cb6196841c8d930db420d86bd824631221c9c39707260ee2337c7531b21102e27b855b0815186606886c88b0f0fb41b543838796161c38940738cde01cc30c838312e119be30c8073089e22fc631866e8d67113c5d146758256105a338c2a712ce30ba337cba312e9188e04d80c68bd310cc38543738bd2188c1b94651950207fc54346258b720a5a1f7cbaf07de0bc230ccc1f0c31186e1318a9e8c330a8c03983830c32318c6cd88fa8c3301cc63182d1085223322ccc517066d162620e8cbb17c514ee2cc827e8a6734b4351446d807607aa1abc2ab0282114c2598cc705aa2ce43868659190e11b42ee853306ae19c2214c2f1089e10a2279c14905a206aa21cc46302660102215cc4117c510a634d86a317762f6c62343ef8d3a2e4c62943878c46162c2b983f50b550e0e251862b0ca106b660984330c49062e24b8c2102562f4a0b0c6230bd2315a039c03300e625ca086c0e10de501ce215807302c21dac086803312e20fd40c285c1092a062c5944161821a01cc0b0803309660fd44208185035a128415c88830bc20e0c3968c0c870711242e0849508022e4c5a986bd08260dbc18c8be1074106b60c283f50892170424a888109a6062e5b886ed06321eba086c03300e6062c3b581ad11a606144db848f089e134c3768b9317c21bbc37186eb16d20fd446a89a102921b640d2893b0196020408641ad80e61dac0198971006601cc3b583f5035a10ac1c18453093a0614269861b0dda0ac45c9808117c204521c1c49d030a0fd44d18149089e134c37586ed16d22e4c0d28be1156506b61b6813308360e1c0d6850709e506b622e84a5080e0db419280830daa04c41b284390d6a026c1be83ee831701cc0b0803310fe2fc4019816110820614440848f00e606b443c845309a61bb45c98be10dd62da41fa8149031506b603984a502c200cc1b68b5d02462204420844f09a61bb45c9890680e7)) (q (ReplayFast.packedGroup 6 0x18be22786c2846f127c4f941f1846e07c230ecb93198918262268c6a8c0318d426045e9894e2f722b8c4a109a1042608480c48adb15c42b645d5894613421cac395018115665238a3b04a2290228fc2a71939024e5de809289e7084c57343e7929e0094640804880df07146434049804a253c024806f05ce317a037c06f0382217a037c62b038e250c151806f028a17ac40b862b038e250c0e082a3094612d420384590806259c34f82b307ce1bdc2ea43e7832620bc17580910c3a079c2ac8c30835b051416986a90ded01264a7862b129e00940d180491286147c3218c1080931ffc63a883d08ae051462e81ad116622f4034868f05a62dec32c8bff0a6a35b2012c94f0d16240c012854105de202c22c81cf094601243f78601015e2072024c5410946073c31783e7116206140a483c305de202c22c8c5d18160f944a289471a462522012c9030d16253c2f480eb03a218ac2308c0b1286118425184d1009200941f2850b1169012623084a309a231741e180491166045c4a9404981a213cc33b87350ce61b341d482d1029203ac19e83b108e22edc63180488bd31a2c48185e90c1220f40e587fe8bd3250c0aa894f120618ac02285e9175a22f466f89628bd317a44a7406f82aa0acc03746a985221a7a2f4c62b094617a4639468b929e1a2c23088608d171a2c4a7468f907a34443ff468b8592250c3158045056a31322eac62b181617544c4406f80de04dc53a467f81ce334a338c2ab07dd0f9e26b871907cd19b63158c0a8caf080457f464d82822e2a042c2eb03260214601464b85422f62324c14516ce32941bb464786320d821f1c3e31415187e0598a0b169e0182304cc1f12850c8e23083228c03050433845e7829a06f45f645d5818a24122ccc14d0367037c0d9457f8556313a2a5c3e516f1147e0e382c9121501be03788b08a2f187c217846f1a890f9e0e882ef10150d461a88d7c835b128c1f388b518ba22cc3ff883d00d231ec41e87ff05de074444e81ad01a20b3c59e450b893602cc0c2866d165d016602c8a0e89d30a84637440f830a18021f1cb4f1b110e660178d00871315fc2af421795d2085c571434b83923532190cb931b110c7e228825b828a318211ac4a5069508ce1fd86ac846313a42a441ed83962f5208bc49b0bcd01be095894a809320744ab895d1b3e2582022c06318e21c6201fc4530c3d009e1fb8718804b0f944ac40238a123422000c0230002096c12a8117049e29ec54c8ce91461008e0008117004e008c0008255153a000412d85610c96093c47240238002096c12a8117049e008c1ac802514f600fc13481eb0062280201fc233140d00de09a802988ba2f72012c025022e0004013c25514f5009600082550ac2152c02240238002096c12a8117004629ec1348a308047000408b80250046009c12a824f14f6281c6be823300890096000825b04aa045c12780250a3e00da012c00104b6095408b824f0052009401b402983fa00fc2808001009207b437f87010d52191c18f838103fa000412a811714f62a14014822901d601bc50341ed83fa140429e403794f628c45428037044e35f4022ca970baa2a8a01fc5010cfd00960fe80250002096c12a8117140e093c53d8a3114ba00c435540258a3e0d64280867f03b500060228a8b007e2a342808025022e29e42b0824f0a9607b41198235140a193454780010c9608c43f941ed952607ac13481ed000a00ec0188a2f09ba142c5318a0507122a3c2088321042207ec54143219262106c49942318dfe298c01b8230808b045c53c8561049e193432580371afa2a4c347850b008900fe08b8a79007e093c60442318d520c82012c11714f21584127864d0c9600dc0f5824f022e29e42b0864d0c9600dc6be8a9309fe08c450280250d16142c28b8a8f151a0c8435787010fe60f8a190c02706b20c844dc840f070204e400b8b7e804b093c08b8a790ac219343258037046228145318001151a195c2cc83991279000601281fd049e045c53c85610c9a192c01b8d7d152613fc30486af0d621c0432487f3151605640008359151e2396285868e8fe707f4113823515062a3c28f83590a791826012824f022e29e42b0864d0c9600dc6be8a9309fe2c8c1ac8a8f0a1607ca118c11714f2093c0188231151e35f4549860904660f8a355c0ff1a5518261278555806207aa08bc25f04b22a22038c11713ad00060388001008603ac6958a5a8a97093c28a868f0a23193432545038a0602d405b87ea8a071fcc058884487c717545454247816e208a04ac095145e0944516409584ba094c53c40458baa2a3a014cd191876093c5448a3104ae29ec1f18029007e3542014c24f04ae29ec28886090aee137c2aa8aa10a962a8c54c825714f6093c288868b14ca00a404a8d510062281c28185110d16299403f81fd048e1a0c31c86ab008a2c8c542835904562a721f1ca3104ae29ec288824f07c6172630385c909db13b42bb43e3849e14443458a651aa22a8c1f1803f1532104441380b1016a239268cc24f018930ee127864d018a192a326c64d04c2096c544464d9522094c54f464b946228d412a8a2e8c3303440c280b1050a03e4325864d0c322e4c61d4d178162292a68ac1cb00e5343e37386ef17f2115c5ca4b6d96da1082685cb61052d340e3188ade99f705144b343df88be) (q (ReplayFast.packedGroup 6 0x7be0b3830b001a005410e81c301160b740c984e3071609bc0f7830103e608e21c5c313001a13c400f8d79052604d4162847d084507be0068015011613ac271854903de06843c5874f0a6e1cea1b1cd79026a108a10ecc07086a08740b382f4843b0b242278add0f4a1d5c10e876c86170d8c185836585922b721b1c2a90617059c22d82f58626003400f81351af21082154c7571a962e3c3bd421d8256332a015c02b0f05024e45e86ee805712ec2fd802b01261f2c10e875902ce1f1c0c9844f097a0c4c3b98c0518021bbc16786e317f2300c21a871a812712f42fd802b0326024c3c086e70dea1a94154876305560bc416782f5086a300a17ac7810dce1d8c3778bf90dc6113c189871a812700ac0b385fb0976024c22d882f05ea1bac09786e70efd0bd65dd8bb90efe192c3b042a989760872049c02b0bf612ec049821d829a117457c40938056059c04987d317ce1d6a0b3c4a70ce5024e3ce83cb0cf61bac19e844f097a064c1738c03027a0b4c5ff402b812600ac31a85df0ce62fcc3e18d5f0f8d024e01586350bbe19cc2fd87e9120a30da015c4890bf6064c25e879d012612ac1c0802b02ce08745fd877e843b1b9c3768bab15ba2e7c3d841678f3a064c2fd8489012612f4255838100561f0c3e385e11abd024e0498435032612f43ce8317081212a40b387bf0f860b9c1658c030bce250c2318741043a1eea0b3c317081212a404984890bf61e74154816717ae1dda0b3c79d078e0c5c20484a9086a10cc0c984bd09760c5415182d305ce2fb46018167037a118c1ff8b1085530c5c20484a90bee113c18587370fc21f6c3c08371078e158c37586ed0dde0a7c36086e317f20a8c14b8ca70bba16f43b1846313da1f541c6838b05ea02dc27c40938bf6113c25d879d01260aa43f087db0ac61bbc5fc878115f2053465387628553024c2fd879d089e12ec15483630eee158c57c814d13be1d321b1cbd70553113c25d87bf0ee61f0c2b186ef17f22be40a68ca70eb1024e24485fb03261e7418b8409070212a4049802b06c61f0c3e382a90f750d8e22784bb095e2fec3bf87df0fa61b9c200833d0dd61b7409e8af885531c4c2e0871e805713c427185c7097a18cc3e587370fc21fa4482878102e2053455d802b037a1d2a049c3ed0bf612ec189800d062a00541b1836501262be40a68c870a8e02220b8c7cb0fc21fa43c0857f0ec5024e18a831306ca0d8c04985790bf612f4173817101be1fca0b8c2e7097603b40d78af8812713c42718317081212a42e384bd0bf618cc2448313001a0c5400a83af01260fb41b183650a8e16541d183b501122fac0b88add16321e641548788876b0414643409389e2138c2e384bd0c662c84482809319de184c16987c6875f13c42718317081212a42e384bd0bf618cc244879d076a2c844828653075e1c4a329c7ef0fa10ed618b8409095212f42fd86330912113c3ce84af05ce0ed432982e709e211f40c9801f04e6242a1dac4bd07860fd426086eb053e03b406583b515660cf43ea465399da04f40a684c30dd61bbc5fc8653067a0f2c4ff86dc8bf71db436185f10c6a122422784c30dea1a9463184bd0f3a1f3c39e878f078e17ea3c7c78f0f7e1f0c3ff87588f1f0a8c498808502e61e3c66788270ffe1d123c7c7910ffe1e3a39ecc6305d6064c3ce87c70ec205340b981bb019624c43ca45fb8be218d4244844f09861bac14f84bd18c60e0425585fb0dda1f3c360879d0e7a1d640b98741187e24c44a1473d8be218d425e83810956122422784c30dde1b8c3768bab17260c4c14b8cc70b721084091861f126202140b9873c8f9f12f40aa80848e372cc438d8be08bf717c431a84a505d6064c219843508b62f940dd8579019617ea361c5f10c6a122422784c30dde2fe465385f10c6a122422784c30dea0adc37786e318c60bac0c9879d0f9e1d643e3814d02e61b0c48681bb0e82048c14e80cb12621de41e78943086602c40be805b01ed1f3e2f886350912113c26186ef0dc6318c3e788f90ec11f3e2f8863518c6122422784c30dde1b8c17581930f3a05340b981bb019624c455687958f2a1d2433bc3cf0e4d194e3e88775194e1d6a2fdc79d0f9e36641da833d0f9910a615182d3085117966228b9e8bc70f241e287428a0312d418b8409094628321d8c145054212bc200844b184219645dd86dd17720cf433b87d2867f1bd415b80f681db33cc614406d85a6184a015c445079e131437a86a50dda2eac5a986eb053e104c32985fd0bf600ac23a84710bca178c28089f101da1d9c1d8833f00d91b5609186d4927b0b3c17849318be20bac0c984f1003e0924485c293058924163f085c10fd11fbe2e087d28d5f1704357466f8626003418a801508be19bc1fb87ee91cb342c17b48bd8dc60a5a417c14d15f120761898719163a0c6c3bd46ab8626003418b801b0d5520661fa80bd17a51ffe25289f28fe7013c13f47ef81120d923dcc3ed0aea188239ac46115f11c060e283fd19022dac3e38c4f0f8507b61fe81ec8dff1bec6bf8ac88d6312f40ea46af8bfa2eac64546ab89420fc41cf86ab07411ab6189871913de293a337c313062a117c1fb866e8d5715d405f468f816220622fcc4450bf11a2e3dc87b103021e0a33bc4a30ce717ac31a413b87e204ea321c2d3178918d625d8193105d) (ReplayFast.packedGroup 6 0x18ac1f380c5016229321fccd7507f22d2a02cc0590a62174a311c49f1879186616084f3814a121a102c4a10da100c60f7820500623552016c113005a0442118c45d043f101c0dc862284331384118421383920abc68d4207800a003c06342018c6a09e2027c2070426013c1008b0303fe2bb2100c20109e5081e56c8ad3043e081c508804f1585084e10c8a250426287a10cc219160d0ee618a8317077200921f4c315062e00941f48d06813b027430c45278b56149c2d746358b1a00942c0461b802e00240634615880e328a143c651154905be1fd828682cb05bc56881648bd3000404e8210832303940c84001800218542f48a9e8c3300b4063461580022a422f4c25114fd08462f4821114fe097451a45e994f6186c5184351894e303c1a885e88bf7129c21145f986a22f721c2c385107d17be128825d1489095e12b8ad2823f002408f8b7484af2bcc12b8a488bc72c34131c2631491094e04e8b7e82d728fc5698253159504160b5802f026902fe08280be845708ac5e1433780720cda12fc2ff04be097452b45d1961a0c1454f45918b22174449f45d58b7231520edc1c900fa05da021cb8f054e2d9c0928377008618ec31f863d0cfa01c603881db053116ce15389fd0c9115ee24886d7156a1c9c0c180cb19550cfe19f89f88adf1bb4505423d893a08f22b1c5f1058910de24a85e1055632321afc43706bd09860df82608abb127465e455995922e6c5b9444796a2111a294c001146a2a4412b8a7e8a3f12445a68060871f11cc23a8667071d142622c86408a03078c0f2827889f3001467f4007800e1c42275c4350c81135e28785a70a12141c5ee44cd8dd61b9a265c4910dd113261558874898f116409344a988ba049a246c2e71a3d0a26110828884c317dc166425584aa09741308253158d095612a8a3d04a2290a12ac25504be28e2244c55909122b341298ac48913097412b8aee812b02546204469977a33ba22fc5c11b690ebe1d784c68897115c5f041b1893206c221ec1a30d610e262f78388882b112c20a439b88b20e6a1e5c48d0bf10f1e0808644876b112c33a43b18b662e22019c5f700650296052855c875f27dc01243a38fae0092186c2970e19000e186800287171264668436588ba268a1abc49f192d0cb601d813485030f545934223816612645c98bab1b12018423a812315a9086e0c286d681ab053435c80d4842f14a45b6421184be0984516420f894a0cb2106ca71161d0816102820d167e088410f8a16841b081450a8ae304462ba2102c205041a08241058a20841b081450d821115fd0816103820f041a28720f7c20503de2a1c103820f159d081610282170426086c5724205957e2af41108ac083df07fc102865683630f2461f413b85da164c0738469087a185444241398b26053417680e7087a06ec21d8cbe805704e4010814f0e1100963b6802b004a04ea0b8c281190904ee60f8798804b00ac3b680251ab606140d1868a81d3178432f4025804a05c401582c90f8a318c4ed87ca804b05c42fb802b03461e74251862b027631741658025142603a461e83fd0ee61efc3dd80b7078a1ab2074c02b034605c43ce801b002a03a40d882c90ee506c61658a13034617dc012813b0c560d5c0d880d1145506c6164874082e317dc01581a30f3a0bbc0b8862b0a0204ec0c181b103de0aa41e182cb004a186441b874486af02c455842a98946135c2ea846103a107be3ce802b02e206c4251862b0a02060c62e813b07fa135438c81ef05520b541ab875b05560e2a1abc35706ca1d721c5c7d11b1a1d6a1b2c313078a0d5c58e831b0ebd0aa64c487d50ec61f840a082ab0add07be5bb8170836318ac62e813b0eee1dd41e281b10e720ff440e41b1878a0cf428081830292335a0b8c02b18c61ea44ed844f173a1e02015c02b0f5205c43ce878303de0aa40d8843506ca0ff426c86310eb21dcc153870086cb1e743c181ef055210d40d881711a6e19bc185863100c60ad455b430b801a0054045801b01821d643df87730e822e9c3dd41718f06064c280830b05de1e740f782a9036204f41738c8702e10c2e3c182a9087e0bac5af41b1887e04f40c98501038a071c0d8836502e217c467e84c90c6905c60b8876117f61d8a0b8c31305560e2c1d1830b02e10e8e1698bb905221cba1c5c00d002a1d243f482d30cde022c2bd87d286cb071c0c9850106261d643e38773054e2c943e1830b8df61af456442a996ee1e0c0c9850103de12ec57c844308be1164154830b180e2ccc3ac87c70f861f2c167851e861707140e387410eb21f1c3e187bb193e1dca154c78309762be422c845f032614040f7879d0552071426684cb06161d843ef87e907621dfa185c1ef05de1e0c0c985010f3a05c4173836506161f443ba857f0eb50d961698b1a8617178c1e686ab0e890aa65f6878283df1e0c25d814d03de1cd43c18beb005607bc3f28783037e1f140a6879d062e10240de877d0e8e0aa43f184a90fb20f2405982e7059633b43c980cb050a03e432786a10ded0aa60158783037e1f140f78bfb0fc907be3c181bf00560bac2f88173170618d43a387c50efa24c43c98c7b0fc60a8c667869d0d3e2e4c5d586e3198e24343ec84a50fb900ae3c1802b037e07ba10ec1450db907be0f78365055207be0b382dd058e07bc676843505e9))))) (q (q (q (ReplayFast.packedGroup 6 0x266a1efc3df123517b62f68b728c8b2f9c3f8464397262eac5cb8d888c83064c17386408c3f282c30f83e30b1e1bb4091847506322eac68685fc8b1f02cc2c78a0a8c83079c68f463d826204cc07243298652108230ec2cb02c510ae23f8183085517b609182d30ce1040e08185a88b3306f42cc43bb87760092250c327084109de0f181e504ed0cde2b98b4307e212841bc833681eb1b5407a45d5894206d2046c08d02261736012835c8b8b0b540c285e1084d16ce2c683da88ab18d418b88b900490bce1698c6d08aa0bca2b8c0b30cd20182223c44700c1153e06482c48a8310d41e845338b7213a226cc7fb111e19dc433404997a201220bfc14f00ee05fa267cc491225133609587f087b70f6c2e644558d3611d4394404988aa012225fc0e71941126e0f181e10471105e6b98416887701bc49543df97ce21421e9c85710b6190c42c43d183260b9c60143a98ee234121d2c069079a28a21cfc49718421b4c20a439585d6064c162434b8b2600945e44281966a1fb2119c3f30ae106d61f887ae811f023c5bb81b504660a0460f8854850306d41198091122906d6119808f036a31746408b3b104e0a0444a82e70596218c14285eb0c560a8c169863d16c60c8e2b985d4850308cc155808f036a32044138c5d167617dc1658049050a0bdc34f86a10dc6193c61685eb18ba18ac62b8979130601a41e985c4836b08cc0da8233050206b44e942b58b52133c2d3428197ce265a0dac89517f6224a047c233036a023c14086e70dea1a9415a86f711290ad6119808f036a0a0415089968503019c44889d105560b9c0c98c03027a0b4c35482f08467019c4b741b580ce0214047c067011e153c48a8b3501222da42668890811f06d41198c63122a019c0478091112506d6119882700ce21fc4db891d02c206d425f423380ce07540398914813f0bac0764091830a051459782d10d25023e0d181d10065019e0488067011e06fc452408f8122023c05788f700ce150404f408f812223d46ad88f7181a1cc43668233011e027e4ed88f2811f027c413809100ce0e944c18631183a2f5404788de8467024403381cd069623ca04fc09100ce03a447988f5074a260c11988df07a21afc37586ef17761b8c36c8c0d115a23dc04f82de81d3072419140918122019c0df891481230b241d289830122061421d83a51306019c0488185037e08cc6ad82b507a219ec37586ed16d203a42dd82c70a6506d630e86ec81d331fc4e940918592019c04881cd0c622f541fe8827074a19744c14091872a019a047cd3907ca23b2033c8c710e20244318808f03260b740e381b5086a13641fe8066811f0e7c03382c901d1019e1d28983104e02cc16d80910c62307418482c7013e0314033808e81d30e940488631093616341ef83a913060e7c41380b316ee03a4140449b81220e944c18b77073e209c24d80e9858e0bbc40583a5130624544ca818501d1126e494811713950e7e16d80910c620e944c1849b039e0ff418484d9058e0a742218915129606140a080b7033e19843328b6917f22e9466a42b58b662482047c08f14010a064138983139627141f283d300d2294c65d8a288123231c1648090824b02cc140409190e226541d284ab056a02444c98125132d0ad61cf8893056a21521cfc39f1ab624546bb8c688b7f048c38345bb97562e4c663443b87c6209a1d2c3a518260e940e38915118e0e941f886310ae210cc67282c9087626522d9c9c5192a270a21dc1850302265a1cac1bf124e06144e781bf072a249a1d2c38102c2264a1cfc8f3124e06144e783959ab606044e8437b88c2073469b43378b5e0e7c19b83a486bf02c41428c6c82c30584463434b93b610ea027c04f03dd05860b0834b0b66260c4b7835f097a172c48a819317d6179c1738cf3104e038c07380250b761de41bd82cc84c309844a7437b8b9e17c40f3858b0b2209242ba8d050ac60dec3b78c1709ee00240f485450a3209b41ca85a88b7712444c583cf098a1bbc2f686e313a621742dd435f98c616fc48a85e7104e0d7c40a86a286bf190437b835e8c830a1434a45bf98c615cc24884bd123a26ec5f585e705ce0b2c2278cf3104e250c26180cb01ce02c437586ed13620a7c5c983cf15662f342bc828312760e9c2df89a08bdb1bac5dd8bb9132916fe66e84730dad16ee22782968b670d2c632896e8b0f0fd42d445339ade253a1a5c34b02c1145e2bc8d0487830f04012434b8a2e356c4cb42df85be0d2a28bc1bf0d6624521d3c3ed074d043e06f810f096702e463b443b9ab623da19cc2a719c50ad664a85ec82c3231c4388161130630143758bbb16d212f44ca82b512de2cd45dc8915010a265a15acc050dde2fe437186eb08a212b4092899705be18a415a8cfd0b662d9c1bb8433087625e429a805b0b0d049660286ef17f21bac5dd88790bc2245430781930b0a209c18f8933013e30143778bf9063e051437186eb0d222e3c1538b67089614dc2dd85bf19c6146c29e812503ea1bf4344829885430a8419c435f8596258a0b0c161118d0ce6169845105e20d7c5ef416193060b24438896f0c96265c19c816088ab02c4030435f88ce14ca048c6290be202420d9c1c518360ff423f84d9086a06ca068c0d1028212cc22a83cd067a145c3654091832612ec175809106be2d1231ec5f70596) (ReplayFast.packedGroup 6 0x4fc0a1869d0d3e32dc5c98b5317f232242e1806102ae056c1ac80028403216c2bf892a833b085c24b84490802080411887e71136273409582ab18de05145ca84af0b860e7c32c865b01122e4c19e8341033a01840c38002846315fc43b4217983e2ddc00e8929003a2fa4047401d803a317411e801d0bd6085c2fb8459093e101c25a862b077e36b4165836507ce0d4411882530162091a129c5eb147e181c52b82590c32291211ec01d08b219b210bc2a3042d08761788b611535085e17782170039086e1cc839a800f116424f81b90182001c1ab421788b2127c31584d11b5a21843108c0b0bee101c25a81930bd60b2c24382b302120f9c1a880a5091103560de80d4840b11b410b41dd862a11520dac5f10729065e132825282af125c20a411d80ce234a08cc45d0ca104160a2829081bb115c32440bd88a6055a051c4570e35026e24c83908113115c10e40578a1a172201fc3c5184d00f624e821a803b0a8c01f801d077e00f4415401d807e022401e801d00c62dac1fe8627101e1fe402b883a81132fa401e801d16d6127c25a84071a76028c1fe87f9035a20ea01fc01d00c62dac01e803f07fa189c337403f97d200f400e8d3b16d60ff425a8407093e028c322882c807b022400e84591a6e018c5b5862707ca0fdc04d803f125624945f9803d0ded026e00e8b6b00c6168c2d2859d01122fa417784c905662aa45538a9715560a144a7854d0e0a1a040ee8249151502265fd808917d2007401980630c4e246a044c01d006603ac031849f08b20bbc69b86271312150c059891b18520acc0718345146501060628a32803b307c020801d03822462020cbfb008101e62db84a880b3026c1a24041803a2ddc0e080bc8043156c2c0856a803b2ddc00e84c9004201044ce891900af115c0c28bb105aa16e46258bce8083007443a4021803a01042dc80210bda2ddc4ce404196ee00740108457099226742ed87170d4a0b4c02a4021838a00740108b77111a1fe444d82d3099201545d7803d8d3a11d4190401d96ee00f402c801d024609dc0a2823d030a0f7a00ec98516ee00f402c82ef03a2011424f8459003a0bd425a8b73098e16e46b185f3036a0b3c06e80890082153c0cb819516de1ad41ae834900f21c8c02b853a81bb115c2f280bd983e246a044c11908a6179443b403d8546127c082850916ee00840e280bd024603741678ac9040a0c9c1fb8151007a116408e84f90326007417a84b5080e0bbc159854f0bea17cc2ad86350a7e14c41a3836b1a0a02240f9823a84ef2fd443b40dd85e2037434d8b93177601846608989016620b2102c49f017a041456480211736138426e850902a213e45bb85d316b60d3c100c2e706f1041605e8123038a00845bb85b90aba1c3c32d89eb020a150c43d85710fe104165bb80bd09be34c4010849f08b2007417a81230b72157438785d90a6a0374167865b13d610640038193093e116425a82ef0566176c22981190e560dfc205850f0a2a0ad408283f706cd041627c81c5093e11643908089020a338459b411997ea222206ec72d0d3a142a05ec193038a008424f8b7705de2dcc26385b90be616dc15180bd059e153a05ec2f1093a1a6c34e8bbb17262eac66085fd131211d46c4882c80b30aac2a1820510a1015626482f080430bbc01081d100aa0c94241405585de080422c82f5093e007406e8b7700b2048c02a811880b30a8c1778201004207445b985b904ee1c5c352893d01790086010836d0246106c0c9820107e22ddc17789850656015616780548043064c177845905ea127c00e80dd07e22ddc25a8407130a0164010432b883216d416282cd04ca2f4a02ac2a307de2672010c2a3130a08045bb819308b2127c00e82f5096a1bec5b9820f195a0cac2dc8d3109be358c1be8cc300422d6c02a81bb059e36c413bca9b0bb6114c443420185de116417a849f003a0374100832504ee0744241c819059909de0c983f105de116417a849f003a0374100841b0b6a2614173854e81bb08d4242819301ba0742100c98505de11641f8849f003a2ddc25a84070402064c13b805985ce153c24185f30a121eac31a815100b2341416642778402261422c83f1093e007417a84b50df62dcc1078cad065634c426f85b506fa09da100c2a316ee0bbc338812304020b3c08c4201893a0bc434d869d17762e4c660819d030a246a08cc98507e2127c22c801d096a101c24185090f56065408c854f0be6016416182008907127c22c84190b6a153c241811b03720e82338c2ef03a20a8c5bb8b730b7206d416780bd87e22dcc2da8985017a153a0dac2f10d361a7c5b48bbb0dc633040bc8d3f123502f624f8483059a02f40da450b85e233042a1437d832e0df4205403f8a162cd40a489c7007e26fa176c58b05da1402337cc1f17f620422b1cc0f0dfd09de66186408147064c05141b781be09dc0db43bf83963062064c2e90192158a1bcc0e70b1a0f941df4205893a061416a8bb30bc216e45b98123170903761f9849f080e0de410280dd032a12cc67b8b6e8ccf12745c98bab19662b52310c62b00890dce2b983ed0c4201ee1be836d064a0fb4098807a85d7064c2f882eb03ce059c1b9465786e2195a22ac4e309e211521e0c315062e0f0232ec14d037a2cb21d4c2490751195e1e28cdc8ca304cc107464f992a)) (q (ReplayFast.packedGroup 6 0x3ca03cc45d00f103d6327899880f301e45f140f3830a03cc678866118a503ce16b842680b3101c02c40f196b22e7a064c6311815029e4c481170a96264204bcd15104d01be0018c0b07ca262408b89b480430084164800312860b2c010c02100de1e7c04b8919123612740538007893e0324311880d02aa24440348623101a11643188c0b1226086c0038a02819318c46154097812e0b1c4a74097838e025a053cba900cd025e1538c4f019101be0108003012e25c40aa8003056601bc04781371616172c09582a714e501be0aa8985093e000c4a1819305ce01bc2a785df090217cc263812312e6207c22b82a7028a057c32d86670446029c2ea896a8043000c010894301e221940df890881e3008442f8be91205008601082c701c7000c4b840c993c2019a010c021058e2fa404bc003121d0086163801d90d2000e60f800280130e3c5e54003803a002415582ef012e000c5df82cf18b60b32001c0970012000c325891a80071b9c37786e3003a0024155815500060bbc1e8813d1ae22a6c04785b90042129c1664097812e002400181ad133502460a8818f18050076165801d00120aac0aa814501221b9c6b886eb0dde023c3488105059e00240a282ab02aa000c17780850ef207542198cfb08fe03240ce828f0c2e0a640fa8d048123002404880978012055400182ef010a245a010c009055610d409e85bf17c50076165801d0492002415581450dce1bac34881df0dde2fe43718d0f0252192c048800305de18cc0aa82b3033a246c3db8af503b2037c53080970085007600189990012000c5f3899a8013008437386eb16d22cd401086e70dea1a9437b801d0012318c48d401d80421b9c37a86a500120a8c17882cf01c61bbc37186ed17261244227801d05de246c2f887790866173c2ed85b9188e10ac06481e7052615a4166858b003e005c2e7843f086616442f882491a0a15b45a480f101e5038e0718bd70041038e01086e70dd62da459a800900420bbc07a80e302c605c4631890081eb002415180210dce1bd435282f1059e056c48d40f181022cb40be822f02050086001800905462e3448b400980122f5c004801d0bce0b4c010800305462ebc23a846706be20a2010c5e71942032c25f82d300060a8c173860d05de0bc45d7869b0d3a11d423384710bc20a7c5dd8b930c26067c2bc8021035e0b2c12480f50c6620e413c8b1301e208b451341af8006257c4a7881b000636244ad8cb112aa15cc1d340f585ce0b2c3198b048043183400182ef05622c4c30e8632801300740048021035e03d42f3882c81eb1b9c37a82b70d4a1bb45c98491029a15ec14286d7156a0f3c1eb82f703060b3c14e81bb0196039c07a8463138106be1278c7b01c70bbc1664009803a00840d78c7b04c20bbc3bc85cf03260324149856905ce17c40f38ca101c612fc01285e7029a00220d7c1af059625420d7c5e703d21ed40d7882c83d31b9c37786e3089e0a5c42e899c835f328425f80250dce1bbc371844f08ba18f4312841f0842262418c858e8043008400e40098012056a010c20105ce064c2f881e71942038c25f80250bce0534177858b18b606bc49f80c90b9e305c2b482cd001300242c5893f0b9e10cc62d85910be20924682856d01e6172c0f48021018209b4114822702f907a62a281e90b5214641e3833281e700242e784a90a2611ec060855f04da07a407942018006266a0d7c2ef05ce316c0ad82cc81eb02c407a8060834f1ae4372406d818a12940cc401d80060bbc00e806d03aa08044f28bd710ad01b6177800307a204f4173801d01be01b415182d30dee1a6c3488bbb0536184c0fa857904fd01b600182ef034d007600e8bd7000601b443287f701620a141518bef08ce0bca00ec1af003a1b9c37586f516d21a94140806d05462cd4667884e803b01b400188650fee007442b41af835e000c17781d91852032c073808500da13620d7c00305de021444c406d835e01b410082cb089e18340018ba307a506be001806d0402215c2e282cb112d01b6100860d00060bbc165824907a20b9c31982170dce1bac5dd819d035e09f42bc806c842f000c5fd88968403307c00182ef10a2069e0428876833b0bbc151871482b716442c583a880ab18ac1f282a8809318ac1f882a8803b0a140d34003983e0124230800300aa0074315866d03da3174267813f12250126024800300aa31744884049803a023c00180550bee0b2c1f3804902b602dc223812b10a1056e00189128093015431585eb003a023c0018c570a662142001c05518f20154640804900aa317400e808f0bee21ac410879b05960f9c142800280930154640801d011e056c024831b027f317431584a30bee17ac16583e7018a02dc5288d2f027d056e02a801d190218ac19b83f1011e17dc2f582cb18ae0f9c2dc84e90fe221bc14283cd1611012600e808f00aa17dc411886d10f601a409582cb0092056a09fc3310c15015660f819d12322fa40ce813f10ea0b4c0a286a900a906765fd813e828711242e08416827f307c0a1813f16ee10ec41d4143983e2ddc09f8143033a01bc48d419d97d220420a1c2170afe04fc3fd806f040104fe60f8b77027e050c5f4892a828704fc10b8449092e170448d8461038234dc4c486430e1e0a5a09fc217033a0802001c2ab0256125c2248b8105ee) (q (ReplayFast.packedGroup 6 0x63c38c83e51189032600188cb05960a8c00180eb007a053c06283e7118602d45f8404b829e012c06485f705960f9c1518285079a0acc57e8aae8193000c0af8bfb1199012e00180eb007a053c02585f705960f9c062828518fa236c047c0b51491012e01e814f009630ac1fb849f011e0f2415982a31629023e00188e9108a23ac21b89828097000c460403d829e00f42308c0a807b012c0a7803d1b16073c00e883f0097053c01e8d8b038a073c1f987190096023c001887d0316243a025c14f007a012c11984331b1607140e788bf0bd61bc444f83231762233202ec05d011e231a02ecceb119a10dc45f404b8096053c01e805d0465012e025814f007a362c0e281cf07e6053c38c80c901e6023c5fd88f681931704064840f021202a446c40c999d622845fd88a88097053c01e8d8b039e071411983f30e320324025843301e9040e48f8003114d03d60a786f08193023c47a404b820602a44de403d807a053c2c6804a807b00f407a814f12ca053c17d84db019103d60d680f5007a1fac42382c9029e2d0c42183cd109603241f8845900ce17042e58b1e81eb00f40a78b43182603241f881c705f610cc22c88c119fa019c20082c908ae03d43fe8807100a20240a084950b820cf44d540f5918a0c0415383cd162900f60a7803d0cda116407a88bf01e615cc16585eb128631542dc886902560ed436d866b00c202c440f40f5829e00f4001866d088615cc2fb82cb0bd60f9c62a85b9107e000c40082ab050a239202ec4330de100f601e814f0572302c02e81d0807b03d40a783f10e322d0c01e81ad897a001a01ec8cf1082235c401803d172103d60a78c0b086216cc0e6814f07e2000c5a180f511c6213440483a511e103d60a78b4300060fc40e681d5029e0fc438c81ad086e03d20eac8e11096201c1d288ee839b053c605843512ca07441f886ab1686064c166857519f2022c0088013091906b600181ad1091055624a81548383040c42540f1975603c20ddcb0b1aad06e668a88a0832336840c8418b828206140c541af806621420cec2c309e5053e3188627029e054625e8007117d02a605485e10b8205440958bb5114102a646b80a9123d0666001889e831f06b40b8c0031092058e1698ba082bf000c47e81ad1095055624c8982829f189c315814e82a311242e08495082d053e00188cd02872fec09fc0031195045e00188cc82130aac2e082d10439040e155800311fa193445340f58006212c5fd884c81e7023c08e40f1892a32e2072c4950b82112462840e382821144666409789ba025a05bc43309ad025e273857681130c5418b83ba80ab32bc61c404b87b610c42c140418a4a012c0fb403d8b820472010c5e10d5d002624e8662800f00240108003000e0b244ba89710c560554001803d026e25bc095815505660a9c53a403d8bd6128c0318459000612d40aa824f05660a9c67d8c2f121e071440f81991a2d001e010824f059a001c0338497001204ac01e8055049e0b34033812b02aa04dc2e5804114ee02240798c468113019c0958155026e071c535403d80120084003803c80ab266c0a18998808333ac4ce403d849e0b34181830500ce04ac0aa8137054e299a003c0410042093c1668009000e266c3d487a701ea245c16e803d1b3a301c6d38435190e039441480b1146e031425281b8807b093c1668301038620a405884b1049e0a9c4fe8a4b018a18b433f897b131a344419e80890cb1001e12782cd00c60c0403181c70c46116424f8007007a025c0818459093e12d412784c70be6066402a4097992a20aa02ac0b1054e292a01ec99d105a33ec332803c8083008402080b700a901060108009016e1e9c12782cd060a301c21a82fd1b4e3674181815505ea0a9c04b8123190e0394414820f0162010205bc24f0c620b3204dc2091585025e54b8a67065a04d453e803504ba28ca037c3fd0e31015607a8916809315540f5803b02ed011627084ec807f052c3844009807e0b24022800901ea00fc00481bf122d01160048872807f038c004c06f00420114164800900920dec68180e900ce073401f882b0c62057a01fc1cd08c218c46c3854b02be20844128823016e00fa024c18510ea1784024865f10d9012602480670b8203c2004c2c90012340c1bd81bf0b96093c62389130c6203a405b80c514b100260048055012e019c60e887510da21ac1c58c9108bd025e6098055838e2142004c0490c62188c28180630e32071c1e1885910a612742b3809b0011012622c80c8808b00840b1815b0092128c001862b008a135443440458346011462e800300aa007404b8171027e25aa04bc003012e260c08b89b0808b18ac1278563008a018c38c83bf021205440a740498346056c001862b009207b4434417d8cd200f20b1c021003a11840ad816310c105c64b5831b12d10546001815082c7000c0e0890e82a302c405b8830829f11642f58403080e128c25a8c5d1b5a094c2ac406f80420544037899a814f02e4384814b029e12ca037c06f014e21da0afc24f01d602c437040a7839a1184074882d0192029a037c00300de220a04dc567013501be0ad8d1508c2000c41a81a30c5601bc154415b849e0b320a8c8771236000c0df8974804300840a88951030a25340c083e682a30b1c0108105000632541658972820b000c4ba41038246) (ReplayFast.packedGroup 6 0x3bc165894309221314058801d1942032c375829f0dda2e4c07880fd184a1d9a07ec00312d103c6001801112d903be24884c50dd61834008801d000603240f187c119420b9c0658ab30a2e0b3206fc833194103360088003103d0326008800312ea0244008801d029a12ec00180a908ba064c65084bf0196009431e80cd13661b9c1e786eb0dda1bd414f86c1056e03244d2836d135a02cc65a836101ee0cec18c805b076e0da41d884208193101c32b8767019226b2066c01d194212fc012863d0196064c22e80110976000c09786eb053e25b4066896906da0366030896a819b101c32b876712d603261b784a50a2617cc24340a98022000c4b98011000601a44b7406589220194261407b80f620d2048c01d0022000c2f3881e80f7064c0a681bd17821c2406c8b2b034d01a62f0809080c3124430f405f88c604741f684a5064a106c03d83a10b6a1ee403640418ea61daa01ec00312d900460df801c800b0014008802a803b01040018869180a1bbc5fc86e308a21e5c3cc801d103e12f40ec803d061a14dc65381230b7225a44b782e701520642020cd5b0081012e21985cf024d0106164804100be30143778bf90dc61bb4360801d105605141538537194e25f40338b470d92116c4c789870c8e028a020c05f180a1bbc5fc86e30dd61a440d18003019201040a2831f1272011c153844b16ce0ddc598814f00e207d434b82d902850106170805f180a1bbc5fc86e3092214740668041058e0c7c496853708962d9c1bb8c93128a048c29a805b0b72012c0548b64808330143758bbb0bc2183c3778bf9063e051437a82b70dda2eac5c9869108a2124425680b1016e045c5c388d500c211bc0c481870b7213fc2b28123025210bc020806901ce11946768b3708f613aa020c521061e05141e783ad068203dc0ac81df195218dc2d8867900820a62066cc050dda2d4c62180668193017c60286ef17f21b8c3758bbb0d2200742488003105a17840a2860f0a3a0a9c2258b6706ee324c091853500e2016c2dc86830d0a032440b82450516092457740c980be30143768b531886019c3758bbb0bc2183c2bc86ef0dc62eac00e8491049e16ec46a88230ac2129406484231026303c120406997f21a9c4c0836d094a01a44bb40c98e7e04ac1708451055a1aec2ee88210a6a02a42d383050321017e6ad82c910ee21d42f086e70122019c3768bab05ba2e7c2dc805f058e217a02fc01d18021fc43aa8751016e02c4436867f083621bc02f886a81231b9c032c0f10dd900760488065003902466ad801d81a6007460286ef17f2024424884bd0006051409a803d1ae2324c091896f0b72129c2a08be2803b034c00e409181a6124425e80030f3221a44ba879712e6114460285e1178a1bac37682cf01be0f440488bbb1756054c307857904fa09241258943198630542ff896b0ac20fd467c810e810b03240334065897a021202fc3cf0dce1bd415b86ef0d4e1bb45c986eb089e1244066805f01ee18241c180cb0a7233b409e8c33080211bc20282150335017e37386ef0dc61bb45c986eb053e113c248806501de017c3b38cd908e611ac2a883750afa066c6198147052a18fc31d81790bba195427d812d0b7a1b7a066c3cf092203f4300806500be032c0668ced027a30cc200846f080a31640cd40718d1a18e403840c983860b846d580c90b09053e0a2833880df123c037407b862e01ea08ec3a30239050e1538c9a826b0a8c43e412b89ea0772021c0430895047e1e483f8805700ac09a410f83ba043a00bc017023d01ee08c807a823b04641b9402f805e0592018c1fd0061045e24e86d68213100409581570dba0d540ae41038efa000c3e240f585fe097c13185d081e7097c2f182fe81cb095c2f7816a81a3123c5cc40c988fe10d40db40c5887a00ca05ec12f0dde1b8c317890d02460a740bd40b78b7615ba047c49d0d1e04ba034c069011d02a622d8328811f0f5c05e406f8e1604ba031c58b05c61404314858b11020b8c67e822508fa02da02ec2e3075e162c280404b88b6128201ec44b10d1009e2b38a5480432ddc0d680270592009c010803d0c46200201ec027004200f40a78801119a073c04788ca804f00840a780a91002009c25184d5119a22fc151889f1716050441f4027829e00840548801004e01bc02e804b119901760dc80628097012c03981988097072c02e8170804f012c01340a98042053c0d98800811f0bbc08e85c102aa17845c380e50e3a0a745dd8c8f0c21018e42088d901520472025c8071a2a040a013c1c111ad00860d68027058e00f40758027029e008403180c50096023c0e3849f08b21c6456f83f707ca03242b380b514ae143c02b8558819320f444e88b501a222ca047c2c91195008601382c9035a23340138067011e009c177814f0892124c2e588cb0bc203942e085fd00421c74392853517761b143638cef08be104c2bc851b063a2c3c110853d0b5a35ac34c83f711ba1a1c0d88288811f06b4025c03d1185009e0a881170096023c0a180270bee053c24f840708c200f425a85eb05960d9410f835107ce181c07980b5147e295c12c8a45058236b40ce4027829e009a047c003119a03242fb80eb007a053c16580c507ce0a1404780f38006230a064c0c90006231a064c163027d012e0a8804b0006053c06488cd0006)))) (q (q (ReplayFast.packedGroup 6 0x267c11c400d862a0094086801f002a024c006801b0746030401280271b5a138c019805903e6059c16481d70a51007e18b8015004e009425b801f0c060b0430a401f804e00542538313001a007c01b85fa80670b2c00ac0b5002a1f1c001877e802b02d403a810307d213c427a84e3002a0d2c1e080cb0256075c019878516721dca00ac0b500ea00943198015097e01d405a83e9023e003400d80890182075c51b80330f7e02cc3b94033800600cc3b2401580ea02d431983e9023e0224012800d062e005409081d916aa022c092830a80eb0fa405a8027004a0c5c18a823700ea0f945b587f501ce0742044c10f0186045c05a8103004e1ffc0908457004a0c541cb8393011215e4065811b0efe134c3758bbb19de164c3c0411b800600440718784822f009c252802506262d02061c027004a0c4c18b80c2816b0b1c0138313001a007c05a86b70ffe12941b140b5804e00941898317016a030e252811c816b0b1c00684ef09c615dc0f980f48127009c2538025096e0c4c00683170812181c30280290236108a03ac0271b520092013c10f024e009418b8027016a045c03a87c70f861efc2e083cb16aa1eea03ac00300ea00942c680b50186113c1dc83c301261302061c1270916123c3ef4075824e003400f801b002a1dfc2e08074816b040c013c12d0efa04dc09683e9004a0c5c5aa8117004e019c5be8776804f0b1c02c84f109c6049c2e3800d09de006c3a18653022e030c2bb87cd016a009a09bc1270efe04b6093803d0f51049e0938003021e04ac63189d9024e318c0434127821e04ac63187810eca276c3be410f804a0f9408740f5858e016407a8210824b000c504877482431d64001874c823f1ce4001874081eb0c1407a411d87ba0e8208bc02507ba043e2c683b88213099c64c4105879e0412067c0cf0215018e2278093025d01664588059000e22c42f880031102250a02cc8b10022240c4588491089e000c4a180410f1a018c02c41058d361a8c14f8bdb13f503f63cb80030ed103ee00388ae81f32a045528251152903c603f80f081ef033c13e40f184d21442077cc0f0bf100260c2848f095a17840be80090e66197c06880ab0e3a1c94212844d17762f6c23b8cef03560eac18886cf07b1038646088cd1186113c2f08bf681bf001c46440d995d62c040ff820904162b5c51181f1162d033604f80cc819f03842e640cd913e23241c288cc81932334008899a815f2674054c87912310296465803d1331027e16b889e813704c409040878082001a03dc08700f6080c04d40918b420682043c07b142207fc50c407b943e080c569406988d21b9a032cd5b000d017e0658b5c80b71ec4031899c80830b2401ec067088a00442488d5b007a010448c403d80ce1114248801d09861bbc37186eb16d21004256805b030a17045b885d70292308c27e8ccd1a8a1b74067803c80b7356c033801100d2246a02cc18d12a101060c6899c807b0d4c272401d803a0104057803d13b620b2020c067003a11042e5803d0082111420084ad10562dc4097862f06321bac37781230dc6052461186dd0bae176c409853506a60a746644041802212f409b81d3099a29a201ec01110190076164806700822ca437786e30dd6111420084ad003a07245e38149199a1b740658c671ab611144ce897f0b8230d45b8401d85922ca43778bf9003a329c6ad8876803b2ca43778bf90dda2d4c3758445095a00f41a68c4302ae0ab400e8319068624da01ec03d10e901060338011059224640348d5b123500f65d584910b822e1a00ec1410211004600e84bf007a0044001804105d625cc00e803d09761174248805901e20f3c26286eb053e004425e80eb0082027c065806500060bb402d805f01b10196078803d008217c40c98407002212ec001836f06e2121c252896a80b71d9c4b4404180b203ac0c9801d007a117402080110976000c3e480c9136a1b9c25385eb0c2a0f3c37586ed06de0a7c36080df134e017c4d780b306c20c6420e81230a3d0166012801d007a0104008800300b205cc40f40598f9201ea01ec03d18f601040088104807b00740648139003a032400880031616016c25e8173013e032c4b786e70dea0adc37786e30dda2d4c375829f089e004400e80030df21bcc01e812312e60c641e7890d0bae0a7429a80fb125e021c02c896880b70074064817301990166658847100c9010600e814d097612440c9804108c6016c04880ef0bd6059c253861508720dbc02c8a0b07aa02cc37686c1071a0c6420e81310c810166020805b012203bc0b38011000600740c980eb01521ef425d84a70bd6118c02c861509220b2c6508b4712860d44065863d014a26a40588be3079e015c12a8bcc81530b2c67a405b803a12fc0548091003a010423180110922000c07c89b102c20f3c50580b30596328437586ed0dea250c065829f0d820adc09280f70506016c07e893a81f3024459486ed0d821bac14f80a901f2007402084630022124400182cb1942250c06580b112d60f54092833f0506016c4b6892f01fb151c08f40f9803a12fc1c0816101222ca43758bbb01de1bd415b829f00820074008800301fa0b2c6508943019602c407c82830ae625b449783b30af20e9a07ec011079e00f2077c60d0193004400187970191010600e84bf0122000c00880eb0082) (ReplayFast.packedGroup 6 0x31444f400992ea031448d4005889e008430680050c6600a401285e109a6300403786eb0dde0b542b08bbb0dc6214467789e917f9001600d860d089e008400480cd004604bc02085e10dda03442dd85b9000a276c007880d083614dc4884029921e21e44344025923226741f58874804702bc43a401d849e03ba00dc2c700b10066127806c801b003402c4017907e21d443b80110f450036006856c802b003411a4013801a13da003c0d3000b113c0038001000a00264288ba3107d001600280070012004c00a82a7028a123c25882ef01d604bc6a18c930dd61bbc03386910dc62fe43168b6708960ddc45180710d7603741ad83f50d0a0a344fa4015800e1784602806900de1bbc2bc85610dc62d9c29a8586802721e400340098152001e4ce80210012001c47d4009800221dc00488cd0022246a004c48f058e01640a080ad0dd61bb4377869117261b8c5fc88cd01c6061448387b30f6e0092002c9890042002400989c911d2004400240138012004c01088e7002a32544914015801a008447382a7189e0212009c00910f2003e4618011122500260108001111622344228011192a214a002c9c911d222dc49240018392000415780e914be037c0e48001055e020410982c7002a0b6c18480091a26035c089826b16fe09d413780048013003400082af03920b6c18480810592297c00d842d16ae084c1fd859d0b4a0fd4120803b0012021c09880f7049600aa004c48f006a0382002c5a90456005a000c00907ea017400280e9000203ac07d801d11550006000800d001204641fa81c9001e029c05c801315e20232009c00d00121294164816d02d230e403c81950135003e0068009094a046422e83f505920724673811100ee003c0b6841f00f216d45b78caf00260be4162400f83920024673807707ea044408c82c700b2008c04a800d014200fc0094009801203a41648005115600f449a400980120064007802383920b1c024400f83920b1c02c85e90422003c5bf81da803300240e482c702de1174164801903b60cd421082c7008a1e8200cc2c7059201142b48009058e11b40e4805900320aec17e80f88033003422e81c902fe002c0998b6f05be0b1c0b78335026200ac1648045012e0c2402b85d30b46165c01480d708f211ec23e802f058a0d3c00983bc80130724163816f08ba0b24005800900320cd416d80450f421084014816d026215a423e847f058a04240674019801211741638205059204cc16380590606015c210832f007215dc2ab80e480131174163820503920024007c2c700b217a406382108013003400582f901aa0c0c00782c9058e117410280050392016403e81331a4233940798007007210842dc8ab90036159c2b288ff00122502007c8ab000b356c023800503fa0b1c027800f009a006407f809919b62dfc0ed830300f500660068047009e0b6c1638059000a07f4164800f039205bc0268033006e186c10c82930046081c0058019005a01445b78549058a141c23e8307005200c200cc107003201ea028c00d000a011c02782db001e07f402680330a560b1c16481c902de00dc30d821905260144103800b005a044c2938b6f06060b144ea806b08fa00bc22e8588806f025c4f1403383920b1c0b780e9059207bc0d0830302da05d403e81070b5e0cd402b842100ce12ac01b8032809b0b1c10382c90a5e07ec296805b012e04042d4400f808e013c16481fd03920fd405c80bb001e044c026827500a614b464185ad15e20c0c035404d801e013c0238005034201ec00bc00d00160b240e4830300ea029c2e5400f809e011c002800b03fa072403b8083009a016c00b827b058e003c02c4017801a02e461c840d017601dc5b783f5058e07bc291830300aa16bc15f801680eb003400582c903920b1c02c83030b3e029c018830680b714bc16d827c809f011c002804e808f00140fe81c9058e03c402c4035813e233200cc5a5020e0682002c00d00160b240fe81c9058e0aec02d804906120014035803503de169400c8111022a028401f8c38803300340538018806b0034164805b058e07240fe8049000a01ac22e84070016011c13781fb13ba092c298814b187207e40bb8035021501ae2e582a5006207f43d6852d01b1016e16182bd05820aec00582c903fa072416383030496093402a805b04d201d408983f5040e01ac03f81a10b3609fa03fc2710a5a169a035c1fd00d6025c0fd4075801a040413780db04e616b42a985ab0a0a15dc1ce840d0965016e18181c9058e0454085826f04e6016c035c1fd00fe024202dc1fd058e01642d38bc301e50156006816d00a9013e163805903920252023c1c903fa001429640438492016201bc2c700b2090c072806b00ce08341288ae115b61044536403395f629bc2088af68063008403385c1014900660cb809d02ed002e07e800180160c14163805903ca0784000800b060607840f1859f047600c43c3400b83c2078c005878700320c04143401980161e1c0f081e3009d002e02382c7093600cc00581e100b2079407c400b8016006405f403383c20b1c02c81e501c9009e1658058804b04a40cf80ab0085004e00681e5117500160098077000a05da00fc9710006232200dc01b027e25ca00dc0e9014a03a44cc88cb002224644ed805a801f16540004005801a003c0024015847e)) (q (ReplayFast.packedGroup 4 0x31fc0d28d450996032c4c883e112fd003e00d82c90042068c0088193037e232c41f848f08a2356c06485e109a61bac37686ef0b0a2eec5d58bf91002183c46a825b0af215842b388ab001e0e9c29b88c0801b001400888be8007113c151801905de00740c980031196123c0ad82a3001600840218429119a1de409d8591036a10cc21f85cf118a15a41e8865d1002018c1e785b90b820b94463858b001a14d40258513084216a423d83ff064e0e24009401d8546000c1778021003a318c064802705ce008c40080ed050a032c07382f7020a2312011c19300061664150883e803b0a8c22780198e0600160128021122e0b2400280250052008448b82c90002246440680191236178400e845d113e0184058800f004616e420d841f1222048c1eb851e8047008461b8916803b021c44f40198042245c00c8041113d006601184b90002203401482c91232008448b845d094a00742f8889f0032023c07a84750ac201ba011c0230053006c01240239226008448b80250592246444f8023016e2032012c199121d008e0108917000217dc002cd5b000a246a004c009089e25cc48c88d110e90026004885110d210f40d74009800a002409786ef0046243c21e8073103e2fe43718779056604d421981bb19f6028c252831912d6163c45f40238006) (q (ReplayFast.packedGroup 3 0x61437381d707c61bb44b58b93120e067c09180b1004e25cc00487790b9e02f4289896e800b001c008800500060004007815b0016113c174858b0086017c13e400f804e000c0008007002200140c286e70dda2e4c5e5896b070e002e4ed8974800f000c45f80019ab6006c164800b0002005c009800f133a301437685bb000d003e00780050592002c0008879002d004e164800b0002005c007800510f22332005c00f000a0b2400580131196233401a8801091e35940c089e70352231c0c183d5118a00544614013801e00141648185002620b40c0882a8027003c00281850922052400d80b1033e19845c98b690dda) (ReplayFast.packedGroup 1 0x8021003e00040108065119100060018001001a0004001800b000600040068001000622fc0d180030002001440f80210922))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20043 : (runProg 6 (evenMask 217) (s20043,get4 s20043 0) p20043).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1.H1 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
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
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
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
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1366 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1596 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1663 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1664 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1667 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1777 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z1999 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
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
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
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
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2235 := (m.upC 42 1 [46, 34] (by decide))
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
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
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
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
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
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3970 := (m.poolC true [62] [16, 32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4069 := (m.poolC true [11, 25] [16] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4137 := (m.poolC true [13, 25] [16] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4149 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4433 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4445 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4461 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4465 := (m.poolC true [25, 62] [16] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [16] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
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
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 30] [40] 0 0 (by decide))
  have Z6245 := (m.poolC false [15, 23] [40] 0 0 (by decide))
  have Z6253 := (m.poolC false [15, 27] [40] 0 0 (by decide))
  have Z6269 := (m.poolC false [15, 39] [40] 0 0 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 39] [40] 0 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [40] 0 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6565 := (m.poolC false [27, 63] [40] 0 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [40] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h16 h26 h27 h30 h60 h64 h78 h87 h88 h90 h91 h93 h94 h120 h124
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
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
  have good : Claims4 f s20043 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R (R Z4755 u26 26) u78 78) u90 90),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z991,(R Z6715 u16 16),Z991,Z991⟩,(R u45 (R u43 Z2103 43) 45),(R (R Z3184 u30 30) u64 64)⟩,⟨⟨Z184,Z5016,Z184,Z184⟩,⟨Z1212,(R (R Z7306 u16 16) u64 64),Z1212,Z1212⟩,(R u109 Z2325 109),Z3517⟩,⟨⟨Z383,Z5207,Z383,Z383⟩,⟨(R u94 Z1663 94),(R Z7650 u88 88),(R u94 Z1663 94),(R u94 Z1663 94)⟩,(R u49 Z2528 49),Z3799⟩,⟨⟨Z617,(R (R Z5625 u26 26) u90 90),Z617,Z617⟩,Z1943,(R u120 (R u87 Z2817 87) 120),(R Z4188 u78 78)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4829 u26 26) u90 90),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1007,Z6843,Z1007,Z1007⟩,Z2205,Z3263⟩,⟨⟨(R u65 Z232 65),(R Z5063 u78 78),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u27 Z1419 27),(R (R Z7340 u16 16) u88 88),(R u27 Z1419 27),(R u27 Z1419 27)⟩,(R u109 Z2357 109),Z3617⟩,⟨⟨Z455,Z5279,Z455,Z455⟩,⟨Z1755,(R Z7852 u64 64),Z1755,Z1755⟩,(R u49 Z2587 49),Z3875⟩,⟨⟨(R (R Z697 u16 16) u30 30),Z5755,(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,Z1991,(R u120 Z2878 120),(R (R Z4446 u26 26) u90 90)⟩⟩,⟨⟨⟨Z87,(R Z4911 u78 78),Z87,Z87⟩,⟨(R Z1041 u88 88),Z6961,(R Z1041 u88 88),(R Z1041 u88 88)⟩,(R u107 Z2241 107),Z3326⟩,⟨⟨(R Z295 u78 78),(R (R (R Z5118 u26 26) u78 78) u90 90),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u94 (R u93 Z1500 93) 94),Z7406,(R u94 (R u93 Z1500 93) 94),(R u94 (R u93 Z1500 93) 94)⟩,(R Z2457 u16 16),Z3672⟩,⟨⟨(R u43 Z519 43),Z5396,(R u43 Z519 43),(R u43 Z519 43)⟩,(R u43 Z1802 43),(R u120 Z2661 120),Z4012⟩,⟨⟨Z810,Z5801,Z810,Z810⟩,Z2048,(R u60 Z2958 60),Z4562⟩⟩,⟨⟨⟨Z150,Z4957,Z150,Z150⟩,⟨Z1111,(R Z7136 u64 64),Z1111,Z1111⟩,(R u107 Z2275 107),Z3451⟩,⟨⟨(R u87 Z336 87),(R Z5163 u78 78),(R u87 Z336 87),(R u87 Z336 87)⟩,⟨(R u87 Z1606 87),(R Z7488 u64 64),(R u87 Z1606 87),(R u87 Z1606 87)⟩,(R u113 Z2508 113),Z3719⟩,⟨⟨(R Z590 u16 16),Z5493,(R Z590 u16 16),(R Z590 u16 16)⟩,Z1863,Z2734,Z4116⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z6269 u16 16),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,(R u120 Z2081 120),(R u45 Z3108 45),Z4692⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4767 u78 78),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z995,(R (R Z6778 u16 16) u64 64),Z995,Z995⟩,(R u109 (R u107 Z2139 107) 109),(R u94 Z3204 94)⟩,⟨⟨Z188,Z5028,Z188,Z188⟩,⟨(R (R Z1223 u23 23) u56 56),(R (R Z7320 u16 16) u88 88),(R (R Z1223 u23 23) u56 56),(R (R Z1223 u23 23) u56 56)⟩,Z2329,Z3553⟩,⟨⟨Z394,Z5217,Z394,Z394⟩,⟨(R Z1676 u88 88),(R (R Z7677 u64 64) u88 88),(R Z1676 u88 88),(R Z1676 u88 88)⟩,(R u113 Z2551 113),Z3830⟩,⟨⟨(R u45 Z627 45),(R (R Z5631 u26 26) u90 90),(R u45 Z627 45),(R u45 Z627 45)⟩,Z1962,(R u120 Z2821 120),(R (R Z4264 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4833 u26 26) u90 90),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1018,(R Z6873 u64 64),Z1018,Z1018⟩,(R u43 Z2214 43),(R u120 Z3299 120)⟩,⟨⟨Z249,(R Z5072 u78 78),Z249,Z249⟩,⟨(R u60 Z1431 60),(R Z7358 u16 16),(R u60 Z1431 60),(R u60 Z1431 60)⟩,(R u109 Z2363 109),Z3633⟩,⟨⟨Z470,Z5302,Z470,Z470⟩,Z1772,(R u113 Z2603 113),Z3880⟩,⟨⟨(R Z748 u16 16),Z5761,(R Z748 u16 16),(R Z748 u16 16)⟩,Z1996,(R u120 (R Z2889 u88 88) 120),(R (R Z4452 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4915 u78 78),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u93 (R u87 Z1070 87) 93),(R (R Z6981 u64 64) u88 88),(R u93 (R u87 Z1070 87) 93),(R u93 (R u87 Z1070 87) 93)⟩,(R u60 (R u43 Z2245 43) 60),Z3359⟩,⟨⟨(R Z299 u78 78),(R (R (R Z5122 u26 26) u78 78) u90 90),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R u94 (R u93 Z1549 93) 94),Z7421,(R u94 (R u93 Z1549 93) 94),(R u94 (R u93 Z1549 93) 94)⟩,Z2477,Z3682⟩,⟨⟨(R u43 (R u27 Z531 27) 43),(R (R Z5436 u26 26) u90 90),(R u43 (R u27 Z531 27) 43),(R u43 (R u27 Z531 27) 43)⟩,(R u107 Z1819 107),(R Z2678 u124 124),Z4044⟩,⟨⟨Z820,Z5830,Z820,Z820⟩,Z2053,(R (R Z2994 u90 90) u124 124),Z4586⟩⟩,⟨⟨⟨Z159,(R (R Z4981 u26 26) u90 90),Z159,Z159⟩,⟨(R u94 Z1138 94),(R Z7186 u16 16),(R u94 Z1138 94),(R u94 Z1138 94)⟩,(R u45 Z2301 45),Z3456⟩,⟨⟨Z348,(R Z5170 u78 78),Z348,Z348⟩,⟨(R u93 (R u87 Z1613 87) 93),Z7526,(R u93 (R u87 Z1613 87) 93),(R u93 (R u87 Z1613 87) 93)⟩,(R u113 Z2512 113),Z3756⟩,⟨⟨Z599,(R (R Z5608 u26 26) u90 90),Z599,Z599⟩,Z1887,(R Z2756 u56 56),(R (R (R Z4138 u26 26) u78 78) u90 90)⟩,⟨⟨Z922,Z6312,Z922,Z922⟩,(R u120 Z2085 120),(R u109 Z3134 109),Z4732⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4783,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z999,(R Z6792 u64 64),Z999,Z999⟩,Z2175,(R (R Z3234 u59 59) u64 64)⟩,⟨⟨Z193,Z5042,Z193,Z193⟩,⟨(R (R Z1279 u26 26) u29 29),(R Z7328 u16 16),(R (R Z1279 u26 26) u29 29),(R (R Z1279 u26 26) u29 29)⟩,(R u45 Z2333 45),Z3572⟩,⟨⟨(R Z403 u88 88),(R (R Z5238 u26 26) u90 90),(R Z403 u88 88),(R Z403 u88 88)⟩,⟨(R u49 (R u1 Z1697 1) 49),Z7742,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,(R u113 Z2555 113),Z3860⟩,⟨⟨(R u109 Z659 109),(R (R Z5637 u26 26) u90 90),(R u109 Z659 109),(R u109 Z659 109)⟩,Z1968,(R u87 Z2831 87),Z4348⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4860,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1025,(R (R Z6920 u16 16) u88 88),Z1025,Z1025⟩,(R u107 Z2228 107),(R u120 Z3310 120)⟩,⟨⟨Z261,(R (R (R Z5089 u26 26) u78 78) u90 90),Z261,Z261⟩,⟨(R (R (R Z1461 u90 90) u91 91) u124 124),(R (R Z7376 u16 16) u64 64),(R (R (R Z1461 u90 90) u91 91) u124 124),(R (R (R Z1461 u90 90) u91 91) u124 124)⟩,(R u45 (R u43 Z2394 43) 45),Z3641⟩,⟨⟨Z489,(R (R Z5344 u26 26) u90 90),Z489,Z489⟩,Z1778,(R u113 Z2616 113),Z3884⟩,⟨⟨Z756,Z5768,Z756,Z756⟩,Z2018,(R u49 Z2902 49),(R (R Z4464 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4924 u26 26) u90 90),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1096,(R Z7021 u64 64),Z1096,Z1096⟩,(R u43 Z2249 43),Z3399⟩,⟨⟨Z309,(R Z5149 u78 78),Z309,Z309⟩,⟨(R u27 Z1578 27),(R Z7432 u88 88),(R u27 Z1578 27),(R u27 Z1578 27)⟩,Z2482,Z3707⟩,⟨⟨(R u107 Z551 107),(R (R Z5442 u26 26) u90 90),(R u107 Z551 107),(R u107 Z551 107)⟩,Z1837,(R u49 Z2693 49),(R (R Z4069 u26 26) u90 90)⟩,⟨⟨(R Z824 u78 78),Z5856,(R Z824 u78 78),(R Z824 u78 78)⟩,Z2060,(R u107 Z3042 107),Z4600⟩⟩,⟨⟨⟨Z165,(R (R Z4985 u26 26) u90 90),Z165,Z165⟩,⟨(R u87 Z1187 87),(R (R Z7237 u64 64) u88 88),(R u87 Z1187 87),(R u87 Z1187 87)⟩,(R u45 Z2309 45),Z3463⟩,⟨⟨Z365,(R Z5177 u78 78),Z365,Z365⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),(R Z7576 u88 88),(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,(R u113 Z2518 113),Z3762⟩,⟨⟨Z608,(R (R Z5612 u26 26) u90 90),Z608,Z608⟩,(R u45 Z1892 45),(R u120 Z2773 120),(R Z4151 u78 78)⟩,⟨⟨(R Z933 u90 90),Z6384,(R Z933 u90 90),(R Z933 u90 90)⟩,(R u120 Z2089 120),(R u109 (R u93 Z3147 93) 109),(R (R Z4738 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4804,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1003,(R Z6805 u64 64),Z1003,Z1003⟩,Z2201,Z3258⟩,⟨⟨(R u65 Z221 65),Z5050,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R (R u27 Z1384 27) u59 59),(R (R Z7336 u16 16) u88 88),(R (R u27 Z1384 27) u59 59),(R (R u27 Z1384 27) u59 59)⟩,(R u45 Z2337 45),Z3613⟩,⟨⟨(R u65 Z434 65),(R (R Z5245 u26 26) u90 90),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1731,(R Z7768 u64 64),Z1731,Z1731⟩,Z2574,Z3866⟩,⟨⟨(R (R Z692 u16 16) u30 30),(R (R Z5645 u26 26) u90 90),(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,Z1987,(R u120 Z2871 120),(R (R Z4432 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4896,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1036 u88 88),Z6933,(R Z1036 u88 88),(R Z1036 u88 88)⟩,(R u107 Z2235 107),Z3322⟩,⟨⟨Z277,(R Z5097 u78 78),Z277,Z277⟩,⟨(R (R Z1465 u90 90) u124 124),(R (R Z7394 u16 16) u64 64),(R (R Z1465 u90 90) u124 124),(R (R Z1465 u90 90) u124 124)⟩,(R u109 (R u107 Z2420 107) 109),Z3653⟩,⟨⟨(R (R Z510 u78 78) u90 90),(R (R Z5351 u26 26) u90 90),(R (R Z510 u78 78) u90 90),(R (R Z510 u78 78) u90 90)⟩,Z1782,(R u60 Z2642 60),(R Z3980 u78 78)⟩,⟨⟨Z775,Z5777,Z775,Z775⟩,Z2043,Z2946,(R (R Z4468 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4935,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1102,(R Z7036 u64 64),Z1102,Z1102⟩,(R u107 Z2269 107),Z3432⟩,⟨⟨Z331,(R Z5156 u78 78),Z331,Z331⟩,⟨(R (R Z1596 u23 23) u29 29),(R Z7452 u64 64),(R (R Z1596 u23 23) u29 29),(R (R Z1596 u23 23) u29 29)⟩,Z2486,Z3713⟩,⟨⟨Z579,Z5481,Z579,Z579⟩,Z1853,(R u113 Z2718 113),Z4084⟩,⟨⟨(R Z829 u78 78),(R Z5984 u88 88),(R Z829 u78 78),(R Z829 u78 78)⟩,(R Z2072 u56 56),(R (R u60 (R Z3074 u59 59) 60) u64 64),Z4632⟩⟩,⟨⟨⟨Z174,Z5012,Z174,Z174⟩,⟨(R (R u87 Z1196 87) u88 88),(R Z7294 u16 16),(R (R u87 Z1196 87) u88 88),(R (R u87 Z1196 87) u88 88)⟩,(R u109 Z2313 109),Z3500⟩,⟨⟨(R Z377 u16 16),(R Z5185 u78 78),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R u94 Z1652 94),Z7628,(R u94 Z1652 94),(R u94 Z1652 94)⟩,(R u49 Z2523 49),Z3771⟩,⟨⟨Z613,(R (R Z5619 u26 26) u90 90),Z613,Z613⟩,(R u109 Z1918 109),Z2787,(R Z4166 u78 78)⟩,⟨⟨(R u87 Z981 87),(R (R Z6489 u64 64) u88 88),(R u87 Z981 87),(R u87 Z981 87)⟩,Z2093,(R Z3179 u64 64),Z4749⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z4758 u78 78),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z992,(R Z6730 u64 64),Z992,Z992⟩,(R u45 (R u43 Z2114 43) 45),(R u94 Z3191 94)⟩,⟨⟨Z185,Z5020,Z185,Z185⟩,⟨Z1213,(R Z7307 u16 16),Z1213,Z1213⟩,(R u109 Z2326 109),Z3521⟩,⟨⟨Z388,(R (R Z5209 u26 26) u90 90),Z388,Z388⟩,⟨(R u94 Z1664 94),(R (R Z7651 u64 64) u88 88),(R u94 Z1664 94),(R u94 Z1664 94)⟩,(R u49 Z2530 49),Z3800⟩,⟨⟨Z618,(R (R Z5626 u26 26) u90 90),Z618,Z618⟩,Z1949,(R u120 Z2818 120),(R (R Z4204 u26 26) u90 90)⟩⟩,⟨⟨⟨Z35,(R (R Z4830 u26 26) u90 90),Z35,Z35⟩,⟨Z1008,Z6846,Z1008,Z1008⟩,Z2206,(R u120 Z3292 120)⟩,⟨⟨(R u65 Z233 65),(R Z5064 u78 78),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u60 (R u27 Z1420 27) 60),(R (R Z7341 u16 16) u88 88),(R u60 (R u27 Z1420 27) 60),(R u60 (R u27 Z1420 27) 60)⟩,(R u109 Z2358 109),Z3618⟩,⟨⟨Z459,Z5287,Z459,Z459⟩,Z1756,(R u49 Z2588 49),Z3876⟩,⟨⟨Z724,Z5756,Z724,Z724⟩,Z1992,(R u120 Z2880 120),(R (R Z4447 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4912 u78 78),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1042,Z6967,Z1042,Z1042⟩,Z2242,Z3327⟩,⟨⟨Z296,(R (R (R Z5119 u26 26) u78 78) u90 90),Z296,Z296⟩,⟨(R u94 (R u93 Z1501 93) 94),(R Z7410 u64 64),(R u94 (R u93 Z1501 93) 94),(R u94 (R u93 Z1501 93) 94)⟩,(R (R Z2458 u16 16) u64 64),Z3675⟩,⟨⟨(R u43 Z521 43),(R (R Z5433 u26 26) u90 90),(R u43 Z521 43),(R u43 Z521 43)⟩,Z1807,(R u120 Z2666 120),Z4016⟩,⟨⟨Z811,Z5805,Z811,Z811⟩,Z2049,(R u60 Z2960 60),Z4568⟩⟩,⟨⟨⟨Z152,Z4960,Z152,Z152⟩,⟨Z1114,(R Z7175 u16 16),Z1114,Z1114⟩,(R u107 Z2277 107),Z3452⟩,⟨⟨(R u87 Z340 87),(R Z5164 u78 78),(R u87 Z340 87),(R u87 Z340 87)⟩,⟨(R u87 Z1607 87),(R Z7502 u88 88),(R u87 Z1607 87),(R u87 Z1607 87)⟩,(R u113 Z2509 113),Z3722⟩,⟨⟨(R Z591 u16 16),Z5498,(R Z591 u16 16),(R Z591 u16 16)⟩,Z1884,Z2742,Z4120⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z6289 u16 16) u64 64),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,Z2082,(R u45 Z3111 45),Z4704⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4769,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z996,Z6779,Z996,Z996⟩,(R u109 (R u107 Z2140 107) 109),Z3205⟩,⟨⟨Z189,Z5031,Z189,Z189⟩,⟨(R (R Z1225 u23 23) u56 56),(R Z7322 u16 16),(R (R Z1225 u23 23) u56 56),(R (R Z1225 u23 23) u56 56)⟩,(R u45 Z2330 45),Z3555⟩,⟨⟨(R Z400 u88 88),Z5220,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1678,(R Z7683 u88 88),Z1678,Z1678⟩,(R u113 Z2552 113),Z3854⟩,⟨⟨(R u45 Z631 45),(R (R Z5632 u26 26) u90 90),(R u45 Z631 45),(R u45 Z631 45)⟩,Z1964,(R u120 (R u87 Z2822 87) 120),Z4280⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4836 u26 26) u90 90),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1019,(R Z6900 u64 64),Z1019,Z1019⟩,(R u43 Z2218 43),(R u120 Z3304 120)⟩,⟨⟨Z255,(R (R (R Z5075 u26 26) u78 78) u90 90),Z255,Z255⟩,⟨(R u60 Z1432 60),(R Z7359 u16 16),(R u60 Z1432 60),(R u60 Z1432 60)⟩,(R Z2381 u78 78),Z3635⟩,⟨⟨Z472,Z5312,Z472,Z472⟩,Z1774,(R u113 Z2604 113),Z3881⟩,⟨⟨(R Z749 u16 16),Z5762,(R Z749 u16 16),(R Z749 u16 16)⟩,Z1999,(R u120 (R Z2890 u88 88) 120),(R (R Z4461 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4919 u78 78),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u93 (R u87 Z1082 87) 93),(R Z7000 u64 64),(R u93 (R u87 Z1082 87) 93),(R u93 (R u87 Z1082 87) 93)⟩,(R u43 Z2246 43),Z3392⟩,⟨⟨Z300,(R (R (R Z5125 u26 26) u78 78) u90 90),Z300,Z300⟩,⟨(R u94 (R u93 Z1554 93) 94),(R Z7422 u64 64),(R u94 (R u93 Z1554 93) 94),(R u94 (R u93 Z1554 93) 94)⟩,Z2479,Z3683⟩,⟨⟨(R u107 Z542 107),(R (R Z5437 u26 26) u90 90),(R u107 Z542 107),(R u107 Z542 107)⟩,(R u107 Z1827 107),Z2681,Z4048⟩,⟨⟨Z821,Z5842,Z821,Z821⟩,Z2054,(R (R Z2995 u90 90) u124 124),Z4588⟩⟩,⟨⟨⟨Z160,(R (R Z4982 u26 26) u90 90),Z160,Z160⟩,⟨Z1140,(R (R Z7187 u16 16) u64 64),Z1140,Z1140⟩,(R u45 Z2306 45),Z3458⟩,⟨⟨Z353,(R Z5171 u78 78),Z353,Z353⟩,⟨(R u93 Z1614 93),Z7529,(R u93 Z1614 93),(R u93 Z1614 93)⟩,(R u113 Z2513 113),Z3758⟩,⟨⟨Z602,(R (R Z5609 u26 26) u90 90),Z602,Z602⟩,Z1888,(R u120 Z2763 120),(R (R (R Z4139 u26 26) u78 78) u90 90)⟩,⟨⟨(R Z930 u90 90),Z6332,(R Z930 u90 90),(R Z930 u90 90)⟩,Z2086,(R u109 (R u93 Z3141 93) 109),(R Z4733 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4786 u26 26) u90 90),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1000,(R Z6794 u88 88),Z1000,Z1000⟩,Z2176,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z194,Z5045,Z194,Z194⟩,⟨(R (R Z1304 u90 90) u91 91),(R Z7330 u16 16),(R (R Z1304 u90 90) u91 91),(R (R Z1304 u90 90) u91 91)⟩,(R u45 Z2334 45),Z3575⟩,⟨⟨(R Z404 u88 88),(R (R Z5239 u26 26) u90 90),(R Z404 u88 88),(R Z404 u88 88)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z7747 u64 64),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,(R u113 Z2556 113),Z3861⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z5638 u26 26) u90 90),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,Z1979,(R u87 Z2833 87),Z4352⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4861,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1029,(R Z6922 u16 16),Z1029,Z1029⟩,(R u107 Z2229 107),(R Z3313 u124 124)⟩,⟨⟨Z262,(R Z5093 u78 78),Z262,Z262⟩,⟨(R (R (R Z1462 u90 90) u91 91) u124 124),(R Z7381 u16 16),(R (R (R Z1462 u90 90) u91 91) u124 124),(R (R (R Z1462 u90 90) u91 91) u124 124)⟩,(R u45 (R u43 Z2395 43) 45),Z3642⟩,⟨⟨Z500,(R (R Z5346 u26 26) u90 90),Z500,Z500⟩,Z1779,(R u113 Z2617 113),Z3885⟩,⟨⟨Z772,Z5772,Z772,Z772⟩,Z2020,(R u113 Z2921 113),(R (R Z4465 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4929,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1098,(R Z7026 u64 64),Z1098,Z1098⟩,(R u60 (R u43 Z2250 43) 60),Z3412⟩,⟨⟨Z315,(R Z5151 u78 78),Z315,Z315⟩,⟨(R u27 Z1579 27),(R (R Z7433 u64 64) u88 88),(R u27 Z1579 27),(R u27 Z1579 27)⟩,Z2483,Z3708⟩,⟨⟨(R u107 Z556 107),Z5473,(R u107 Z556 107),(R u107 Z556 107)⟩,Z1840,(R u49 Z2694 49),(R (R Z4070 u26 26) u90 90)⟩,⟨⟨(R Z825 u78 78),Z5862,(R Z825 u78 78),(R Z825 u78 78)⟩,Z2062,(R (R Z3047 u91 91) u124 124),Z4616⟩⟩,⟨⟨⟨Z166,(R (R Z4986 u26 26) u90 90),Z166,Z166⟩,⟨(R u87 Z1190 87),Z7255,(R u87 Z1190 87),(R u87 Z1190 87)⟩,(R u45 Z2310 45),Z3464⟩,⟨⟨Z366,(R Z5178 u78 78),Z366,Z366⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R Z7577 u64 64) u88 88),(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,(R u113 Z2519 113),Z3763⟩,⟨⟨Z610,(R (R Z5615 u26 26) u90 90),Z610,Z610⟩,(R u45 Z1898 45),(R u120 Z2774 120),(R Z4152 u78 78)⟩,⟨⟨(R Z934 u90 90),(R Z6456 u88 88),(R Z934 u90 90),(R Z934 u90 90)⟩,Z2090,(R u109 (R u93 Z3150 93) 109),Z4743⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4808,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1004,(R Z6819 u88 88),Z1004,Z1004⟩,Z2202,Z3260⟩,⟨⟨(R u65 Z225 65),Z5056,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R (R u27 Z1385 27) u59 59),(R (R Z7337 u16 16) u88 88),(R (R u27 Z1385 27) u59 59),(R (R u27 Z1385 27) u59 59)⟩,(R u45 Z2338 45),Z3614⟩,⟨⟨(R u65 Z437 65),(R (R Z5246 u26 26) u90 90),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1742,(R Z7807 u64 64),Z1742,Z1742⟩,(R u49 Z2576 49),Z3868⟩,⟨⟨(R Z693 u16 16),(R (R Z5646 u26 26) u90 90),(R Z693 u16 16),(R Z693 u16 16)⟩,Z1988,(R u120 Z2872 120),(R (R Z4433 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4903,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1037 u88 88),Z6936,(R Z1037 u88 88),(R Z1037 u88 88)⟩,(R u107 Z2238 107),Z3323⟩,⟨⟨Z286,(R Z5100 u78 78),Z286,Z286⟩,⟨(R u94 (R u93 Z1494 93) 94),(R (R Z7397 u16 16) u64 64),(R u94 (R u93 Z1494 93) 94),(R u94 (R u93 Z1494 93) 94)⟩,(R u109 (R u107 Z2421 107) 109),Z3654⟩,⟨⟨(R (R Z511 u78 78) u90 90),Z5376,(R (R Z511 u78 78) u90 90),(R (R Z511 u78 78) u90 90)⟩,Z1784,(R u60 Z2648 60),Z3988⟩,⟨⟨Z776,Z5778,Z776,Z776⟩,Z2044,(R u60 Z2947 60),Z4556⟩⟩,⟨⟨⟨Z141,Z4936,Z141,Z141⟩,⟨Z1105,(R Z7055 u16 16),Z1105,Z1105⟩,(R u107 Z2270 107),Z3433⟩,⟨⟨(R u87 Z332 87),(R Z5157 u78 78),(R u87 Z332 87),(R u87 Z332 87)⟩,⟨(R u93 (R u87 Z1600 87) 93),(R Z7473 u64 64),(R u93 (R u87 Z1600 87) 93),(R u93 (R u87 Z1600 87) 93)⟩,(R u49 Z2505 49),Z3715⟩,⟨⟨(R Z586 u16 16),Z5483,(R Z586 u16 16),(R Z586 u16 16)⟩,Z1856,(R u113 Z2719 113),Z4088⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5997,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,Z2077,(R (R u60 (R Z3075 u59 59) 60) u64 64),Z4648⟩⟩,⟨⟨⟨Z176,Z5013,Z176,Z176⟩,⟨(R (R u87 Z1197 87) u88 88),(R (R Z7295 u16 16) u88 88),(R (R u87 Z1197 87) u88 88),(R (R u87 Z1197 87) u88 88)⟩,(R u109 Z2315 109),Z3501⟩,⟨⟨(R Z378 u16 16),(R Z5186 u78 78),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R u94 Z1654 94),(R Z7632 u64 64),(R u94 Z1654 94),(R u94 Z1654 94)⟩,(R u49 Z2524 49),Z3773⟩,⟨⟨Z614,(R (R Z5620 u26 26) u90 90),Z614,Z614⟩,(R u109 Z1924 109),Z2801,(R Z4168 u78 78)⟩,⟨⟨(R Z986 u91 91),Z6552,(R Z986 u91 91),(R Z986 u91 91)⟩,(R u120 Z2094 120),(R (R Z3180 u30 30) u64 64),Z4750⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z4761 u78 78),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z993,(R Z6766 u16 16),Z993,Z993⟩,(R u45 (R u43 Z2115 43) 45),(R u94 Z3193 94)⟩,⟨⟨Z186,Z5023,Z186,Z186⟩,⟨Z1215,(R (R Z7308 u16 16) u88 88),Z1215,Z1215⟩,(R u109 Z2327 109),Z3547⟩,⟨⟨Z390,Z5213,Z390,Z390⟩,⟨(R u94 Z1667 94),(R (R Z7666 u64 64) u88 88),(R u94 Z1667 94),(R u94 Z1667 94)⟩,(R u113 Z2549 113),Z3810⟩,⟨⟨(R u45 Z622 45),(R (R Z5627 u26 26) u90 90),(R u45 Z622 45),(R u45 Z622 45)⟩,Z1953,(R u120 Z2819 120),Z4216⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4831 u26 26) u90 90),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1009,(R Z6847 u64 64),Z1009,Z1009⟩,(R u43 Z2210 43),Z3293⟩,⟨⟨(R u65 Z239 65),(R Z5067 u78 78),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u60 (R u27 Z1422 27) 60),(R (R (R Z7342 u16 16) u64 64) u88 88),(R u60 (R u27 Z1422 27) 60),(R u60 (R u27 Z1422 27) 60)⟩,(R u109 Z2360 109),Z3619⟩,⟨⟨Z460,Z5290,Z460,Z460⟩,Z1768,(R u49 Z2591 49),Z3878⟩,⟨⟨(R Z746 u16 16),Z5759,(R Z746 u16 16),(R Z746 u16 16)⟩,Z1993,(R u120 Z2883 120),(R (R Z4448 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4913 u78 78),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R Z1064 u23 23) u29 29),(R Z6970 u64 64),(R (R Z1064 u23 23) u29 29),(R (R Z1064 u23 23) u29 29)⟩,(R u43 Z2243 43),Z3351⟩,⟨⟨(R Z297 u78 78),(R (R (R Z5120 u26 26) u78 78) u90 90),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u93 Z1518 93),Z7413,(R u93 Z1518 93),(R u93 Z1518 93)⟩,(R (R Z2459 u16 16) u64 64),Z3677⟩,⟨⟨(R u43 (R u27 Z522 27) 43),(R (R Z5434 u26 26) u90 90),(R u43 (R u27 Z522 27) 43),(R u43 (R u27 Z522 27) 43)⟩,(R u107 Z1815 107),(R u120 Z2667 120),Z4020⟩,⟨⟨Z812,Z5806,Z812,Z812⟩,Z2050,Z2989,Z4572⟩⟩,⟨⟨⟨Z154,Z4961,Z154,Z154⟩,⟨(R u94 Z1129 94),(R (R Z7176 u16 16) u88 88),(R u94 Z1129 94),(R u94 Z1129 94)⟩,(R u45 Z2299 45),Z3454⟩,⟨⟨(R u87 Z343 87),(R Z5166 u78 78),(R u87 Z343 87),(R u87 Z343 87)⟩,⟨Z1608,(R Z7507 u88 88),Z1608,Z1608⟩,(R u113 Z2510 113),Z3733⟩,⟨⟨Z593,Z5501,Z593,Z593⟩,Z1885,Z2743,(R Z4124 u78 78)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z6296,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,(R u120 Z2083 120),(R u45 Z3113 45),Z4708⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4771 u26 26) u90 90),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z997,(R Z6781 u88 88),Z997,Z997⟩,(R u109 (R u107 Z2141 107) 109),Z3211⟩,⟨⟨Z190,Z5034,Z190,Z190⟩,⟨(R (R Z1226 u23 23) u56 56),(R Z7325 u16 16),(R (R Z1226 u23 23) u56 56),(R (R Z1226 u23 23) u56 56)⟩,(R u45 Z2331 45),Z3557⟩,⟨⟨Z401,Z5221,Z401,Z401⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z7684 u64 64) u88 88),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,(R u113 Z2553 113),Z3858⟩,⟨⟨(R u45 Z633 45),(R (R Z5633 u26 26) u90 90),(R u45 Z633 45),(R u45 Z633 45)⟩,Z1965,(R u120 (R u87 Z2823 87) 120),(R (R Z4320 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4837 u26 26) u90 90),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1023,(R Z6917 u16 16),Z1023,Z1023⟩,(R u43 Z2223 43),(R u120 Z3305 120)⟩,⟨⟨Z256,(R Z5082 u78 78),Z256,Z256⟩,⟨(R u60 Z1433 60),(R Z7360 u16 16),(R u60 Z1433 60),(R u60 Z1433 60)⟩,(R u45 (R u43 Z2383 43) 45),Z3637⟩,⟨⟨(R Z483 u26 26),(R (R Z5314 u26 26) u90 90),(R Z483 u26 26),(R Z483 u26 26)⟩,Z1775,(R u113 Z2605 113),Z3882⟩,⟨⟨Z750,Z5766,Z750,Z750⟩,Z2015,(R u120 (R Z2891 u88 88) 120),(R (R Z4462 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4920 u78 78),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u93 (R u87 Z1083 87) 93),(R Z7015 u64 64),(R u93 (R u87 Z1083 87) 93),(R u93 (R u87 Z1083 87) 93)⟩,(R u43 Z2247 43),Z3393⟩,⟨⟨Z304,(R (R (R Z5126 u26 26) u78 78) u90 90),Z304,Z304⟩,⟨(R u94 (R (R Z1571 u78 78) u90 90) 94),(R Z7424 u88 88),(R u94 (R (R Z1571 u78 78) u90 90) 94),(R u94 (R (R Z1571 u78 78) u90 90) 94)⟩,Z2480,Z3684⟩,⟨⟨(R u107 Z545 107),(R (R Z5438 u26 26) u90 90),(R u107 Z545 107),(R u107 Z545 107)⟩,(R u107 Z1828 107),(R u49 Z2682 49),(R Z4052 u78 78)⟩,⟨⟨Z822,Z5852,Z822,Z822⟩,Z2056,(R (R Z2998 u90 90) u124 124),Z4592⟩⟩,⟨⟨⟨Z161,(R (R Z4983 u26 26) u90 90),Z161,Z161⟩,⟨(R Z1144 u88 88),(R Z7201 u64 64),(R Z1144 u88 88),(R Z1144 u88 88)⟩,(R u45 Z2307 45),Z3460⟩,⟨⟨Z356,(R Z5172 u78 78),Z356,Z356⟩,⟨(R u87 Z1618 87),(R Z7530 u64 64),(R u87 Z1618 87),(R u87 Z1618 87)⟩,(R u113 Z2515 113),Z3759⟩,⟨⟨Z605,(R (R Z5610 u26 26) u90 90),Z605,Z605⟩,Z1889,(R u120 Z2764 120),(R (R (R Z4140 u26 26) u78 78) u90 90)⟩,⟨⟨(R Z931 u90 90),(R Z6356 u88 88),(R Z931 u90 90),(R Z931 u90 90)⟩,(R u120 Z2087 120),(R u109 Z3143 109),Z4734⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4793,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1001,Z6796,Z1001,Z1001⟩,Z2177,Z3238⟩,⟨⟨(R u1 Z200 1),Z5046,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u27 Z1366 27),(R (R Z7331 u16 16) u64 64),(R u27 Z1366 27),(R u27 Z1366 27)⟩,(R u45 Z2335 45),Z3578⟩,⟨⟨(R Z405 u88 88),(R (R Z5241 u26 26) u90 90),(R Z405 u88 88),(R Z405 u88 88)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z7758 u64 64),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,(R u113 Z2557 113),Z3863⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z5641 u26 26) u90 90),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,Z1982,(R u120 Z2867 120),Z4364⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4867,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1030,(R Z6928 u16 16),Z1030,Z1030⟩,(R u107 Z2230 107),Z3317⟩,⟨⟨Z263,(R Z5095 u78 78),Z263,Z263⟩,⟨(R (R (R Z1463 u90 90) u91 91) u124 124),(R Z7386 u16 16),(R (R (R Z1463 u90 90) u91 91) u124 124),(R (R (R Z1463 u90 90) u91 91) u124 124)⟩,(R u109 (R u107 Z2409 107) 109),Z3649⟩,⟨⟨(R (R Z506 u78 78) u90 90),(R (R Z5347 u26 26) u90 90),(R (R Z506 u78 78) u90 90),(R (R Z506 u78 78) u90 90)⟩,Z1780,Z2628,Z3886⟩,⟨⟨Z773,Z5773,Z773,Z773⟩,Z2021,(R u113 Z2924 113),(R (R Z4466 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4931,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1099,Z7032,Z1099,Z1099⟩,(R u43 Z2251 43),Z3417⟩,⟨⟨Z328,(R Z5152 u78 78),Z328,Z328⟩,⟨Z1582,Z7448,Z1582,Z1582⟩,Z2484,Z3710⟩,⟨⟨Z565,Z5476,Z565,Z565⟩,Z1841,(R u113 Z2708 113),(R (R Z4071 u26 26) u90 90)⟩,⟨⟨(R Z826 u78 78),Z5972,(R Z826 u78 78),(R Z826 u78 78)⟩,Z2064,(R u60 Z3067 60),Z4620⟩⟩,⟨⟨⟨Z167,(R (R Z4989 u26 26) u90 90),Z167,Z167⟩,⟨(R u87 Z1193 87),(R Z7256 u64 64),(R u87 Z1193 87),(R u87 Z1193 87)⟩,(R u45 Z2311 45),Z3465⟩,⟨⟨(R Z374 u16 16),(R Z5181 u78 78),(R Z374 u16 16),(R Z374 u16 16)⟩,⟨(R (R Z1650 u16 16) u64 64),(R Z7596 u64 64),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,(R u113 Z2520 113),Z3764⟩,⟨⟨Z611,(R (R Z5616 u26 26) u90 90),Z611,Z611⟩,(R u45 Z1905 45),(R u120 Z2776 120),(R Z4156 u78 78)⟩,⟨⟨Z936,(R Z6469 u88 88),Z936,Z936⟩,(R u120 Z2091 120),(R u109 (R u93 Z3151 93) 109),Z4745⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4812,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1005,(R Z6824 u88 88),Z1005,Z1005⟩,Z2203,Z3261⟩,⟨⟨(R u65 Z226 65),(R Z5058 u78 78),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1413,(R (R Z7338 u16 16) u88 88),Z1413,Z1413⟩,(R u45 Z2339 45),Z3615⟩,⟨⟨(R u65 Z440 65),Z5271,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1748,(R Z7822 u64 64),Z1748,Z1748⟩,(R u49 Z2578 49),Z3873⟩,⟨⟨(R (R Z694 u16 16) u30 30),(R (R Z5652 u26 26) u90 90),(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,Z1989,(R u120 Z2874 120),(R (R Z4444 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4906 u78 78),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1038 u88 88),Z6942,(R Z1038 u88 88),(R Z1038 u88 88)⟩,(R u107 Z2239 107),Z3324⟩,⟨⟨Z289,(R Z5101 u78 78),Z289,Z289⟩,⟨(R u94 (R u93 Z1497 93) 94),(R Z7399 u88 88),(R u94 (R u93 Z1497 93) 94),(R u94 (R u93 Z1497 93) 94)⟩,Z2435,Z3661⟩,⟨⟨Z512,Z5381,Z512,Z512⟩,(R u43 Z1789 43),(R Z2651 u56 56),Z3992⟩,⟨⟨Z808,Z5788,Z808,Z808⟩,Z2046,(R u60 Z2949 60),Z4558⟩⟩,⟨⟨⟨Z146,Z4946,Z146,Z146⟩,⟨Z1107,(R (R Z7056 u16 16) u88 88),Z1107,Z1107⟩,(R u107 Z2272 107),Z3434⟩,⟨⟨Z333,(R Z5158 u78 78),Z333,Z333⟩,⟨(R u93 Z1601 93),Z7484,(R u93 Z1601 93),(R u93 Z1601 93)⟩,(R u113 Z2506 113),Z3716⟩,⟨⟨(R Z587 u16 16),Z5487,(R Z587 u16 16),(R Z587 u16 16)⟩,Z1859,(R u113 Z2726 113),Z4092⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z6245 u16 16) u88 88),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,(R u120 Z2078 120),(R (R u60 (R Z3077 u59 59) 60) u64 64),Z4676⟩⟩,⟨⟨⟨Z178,Z5014,Z178,Z178⟩,⟨(R (R u87 Z1198 87) u88 88),(R Z7297 u16 16),(R (R u87 Z1198 87) u88 88),(R (R u87 Z1198 87) u88 88)⟩,(R u109 Z2316 109),Z3505⟩,⟨⟨(R Z379 u16 16),(R Z5192 u78 78),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R u94 Z1655 94),(R Z7646 u88 88),(R u94 Z1655 94),(R u94 Z1655 94)⟩,(R u49 Z2525 49),Z3793⟩,⟨⟨Z615,(R (R Z5623 u26 26) u90 90),Z615,Z615⟩,(R u109 Z1925 109),Z2804,(R Z4172 u78 78)⟩,⟨⟨Z989,(R Z6565 u64 64),Z989,Z989⟩,(R u120 Z2095 120),(R (R Z3181 u30 30) u64 64),(R Z4751 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R Z4766 u78 78),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z994,(R (R Z6767 u16 16) u88 88),Z994,Z994⟩,(R u109 (R u107 Z2129 107) 109),(R u94 Z3202 94)⟩,⟨⟨Z187,Z5027,Z187,Z187⟩,⟨Z1218,(R (R Z7319 u16 16) u64 64),Z1218,Z1218⟩,(R u109 Z2328 109),Z3551⟩,⟨⟨Z392,Z5214,Z392,Z392⟩,⟨Z1670,(R (R Z7672 u64 64) u88 88),Z1670,Z1670⟩,(R u113 Z2550 113),Z3823⟩,⟨⟨(R u45 Z625 45),(R (R Z5630 u26 26) u90 90),(R u45 Z625 45),(R u45 Z625 45)⟩,Z1955,(R u120 (R u87 Z2820 87) 120),(R (R Z4262 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4832 u26 26) u90 90),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1017,(R Z6862 u64 64),Z1017,Z1017⟩,(R u43 Z2212 43),(R u120 Z3298 120)⟩,⟨⟨Z247,(R Z5071 u78 78),Z247,Z247⟩,⟨(R u60 (R u27 Z1423 27) 60),(R Z7357 u16 16),(R u60 (R u27 Z1423 27) 60),(R u60 (R u27 Z1423 27) 60)⟩,(R u109 Z2361 109),Z3620⟩,⟨⟨Z466,Z5298,Z466,Z466⟩,Z1771,(R u113 Z2602 113),Z3879⟩,⟨⟨(R Z747 u16 16),Z5760,(R Z747 u16 16),(R Z747 u16 16)⟩,Z1995,(R u120 (R Z2888 u88 88) 120),(R (R Z4450 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4914 u78 78),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R (R Z1068 u23 23) u29 29),(R Z6972 u88 88),(R (R Z1068 u23 23) u29 29),(R (R Z1068 u23 23) u29 29)⟩,(R u43 Z2244 43),Z3357⟩,⟨⟨(R Z298 u78 78),(R (R (R Z5121 u26 26) u78 78) u90 90),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u94 (R u93 Z1547 93) 94),Z7419,(R u94 (R u93 Z1547 93) 94),(R u94 (R u93 Z1547 93) 94)⟩,(R (R Z2460 u16 16) u64 64),Z3680⟩,⟨⟨(R u43 (R u27 Z528 27) 43),(R (R Z5435 u26 26) u90 90),(R u43 (R u27 Z528 27) 43),(R u43 (R u27 Z528 27) 43)⟩,(R u107 Z1818 107),(R u120 Z2673 120),Z4032⟩,⟨⟨Z813,Z5821,Z813,Z813⟩,Z2051,(R Z2993 u124 124),Z4584⟩⟩,⟨⟨⟨Z158,Z4965,Z158,Z158⟩,⟨Z1131,(R Z7178 u16 16),Z1131,Z1131⟩,(R u45 Z2300 45),Z3455⟩,⟨⟨(R u87 Z346 87),(R Z5167 u78 78),(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R u93 (R u87 Z1612 87) 93),(R (R Z7511 u64 64) u88 88),(R u93 (R u87 Z1612 87) 93),(R u93 (R u87 Z1612 87) 93)⟩,(R u113 Z2511 113),Z3735⟩,⟨⟨Z597,Z5508,Z597,Z597⟩,Z1886,Z2754,(R (R (R Z4137 u26 26) u78 78) u90 90)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z6304 u88 88),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,Z2084,(R u45 Z3119 45),Z4729⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4782,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z998,Z6788,Z998,Z998⟩,Z2155,(R (R Z3232 u59 59) u64 64)⟩,⟨⟨Z192,Z5041,Z192,Z192⟩,⟨Z1254,(R Z7327 u16 16),Z1254,Z1254⟩,(R u45 Z2332 45),Z3559⟩,⟨⟨(R Z402 u88 88),(R (R Z5237 u26 26) u90 90),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R u49 (R u1 Z1694 1) 49),(R (R Z7687 u64 64) u88 88),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,(R u113 Z2554 113),Z3859⟩,⟨⟨(R u109 Z657 109),(R (R Z5636 u26 26) u90 90),(R u109 Z657 109),(R u109 Z657 109)⟩,Z1967,(R u87 Z2828 87),Z4340⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4859,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1024,(R Z6919 u16 16),Z1024,Z1024⟩,(R (R u43 Z2225 43) u59 59),Z3306⟩,⟨⟨Z258,(R Z5083 u78 78),Z258,Z258⟩,⟨Z1456,(R (R Z7361 u16 16) u64 64),Z1456,Z1456⟩,(R u45 (R u43 Z2393 43) 45),Z3639⟩,⟨⟨(R Z484 u26 26),(R (R Z5342 u26 26) u90 90),(R Z484 u26 26),(R Z484 u26 26)⟩,Z1777,(R u113 Z2614 113),Z3883⟩,⟨⟨Z755,Z5767,Z755,Z755⟩,Z2017,(R u120 (R Z2892 u88 88) 120),(R (R Z4463 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4922,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1095,Z7016,Z1095,Z1095⟩,(R u60 (R u43 Z2248 43) 60),Z3395⟩,⟨⟨Z305,(R Z5148 u78 78),Z305,Z305⟩,⟨Z1572,(R Z7429 u88 88),Z1572,Z1572⟩,Z2481,Z3689⟩,⟨⟨(R u107 Z547 107),(R (R Z5441 u26 26) u90 90),(R u107 Z547 107),(R u107 Z547 107)⟩,Z1833,(R u49 Z2688 49),Z4060⟩,⟨⟨Z823,Z5855,Z823,Z823⟩,Z2058,(R u107 Z3037 107),Z4596⟩⟩,⟨⟨⟨Z164,(R (R Z4984 u26 26) u90 90),Z164,Z164⟩,⟨(R u87 Z1186 87),(R Z7226 u64 64),(R u87 Z1186 87),(R u87 Z1186 87)⟩,(R u45 Z2308 45),Z3462⟩,⟨⟨Z359,(R Z5176 u78 78),Z359,Z359⟩,⟨Z1625,(R Z7568 u88 88),Z1625,Z1625⟩,(R u113 Z2516 113),Z3760⟩,⟨⟨Z606,(R (R Z5611 u26 26) u90 90),Z606,Z606⟩,Z1890,(R u120 Z2772 120),(R Z4149 u78 78)⟩,⟨⟨Z932,Z6364,Z932,Z932⟩,Z2088,(R u109 Z3145 109),Z4736⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4800 u26 26) u90 90),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1002,Z6801,Z1002,Z1002⟩,Z2178,Z3242⟩,⟨⟨(R u1 Z206 1),Z5049,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R (R u27 Z1383 27) u59 59),(R (R Z7333 u16 16) u88 88),(R (R u27 Z1383 27) u59 59),(R (R u27 Z1383 27) u59 59)⟩,(R u45 Z2336 45),Z3609⟩,⟨⟨(R u1 Z414 1),(R (R Z5242 u26 26) u90 90),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z7761,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,(R u113 Z2558 113),Z3864⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z5642 u26 26) u90 90),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,Z1985,(R u120 Z2868 120),(R (R Z4430 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4870,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1031,(R (R Z6931 u16 16) u64 64),Z1031,Z1031⟩,(R u107 Z2233 107),Z3319⟩,⟨⟨Z267,(R Z5096 u78 78),Z267,Z267⟩,⟨(R (R Z1464 u91 91) u124 124),(R (R Z7387 u16 16) u64 64),(R (R Z1464 u91 91) u124 124),(R (R Z1464 u91 91) u124 124)⟩,(R u109 (R u107 Z2419 107) 109),Z3652⟩,⟨⟨(R (R Z508 u78 78) u90 90),(R (R Z5350 u26 26) u90 90),(R (R Z508 u78 78) u90 90),(R (R Z508 u78 78) u90 90)⟩,Z1781,(R u60 Z2636 60),Z3970⟩,⟨⟨Z774,Z5774,Z774,Z774⟩,Z2038,(R u113 Z2928 113),(R (R Z4467 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4932,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1101,(R Z7033 u64 64),Z1101,Z1101⟩,(R u60 (R u43 Z2252 43) 60),Z3418⟩,⟨⟨(R u87 Z329 87),(R Z5155 u78 78),(R u87 Z329 87),(R u87 Z329 87)⟩,⟨(R u27 Z1591 27),Z7451,(R u27 Z1591 27),(R u27 Z1591 27)⟩,Z2485,Z3712⟩,⟨⟨Z573,Z5480,Z573,Z573⟩,Z1847,(R u113 Z2714 113),(R (R Z4072 u26 26) u90 90)⟩,⟨⟨(R Z827 u78 78),Z5976,(R Z827 u78 78),(R Z827 u78 78)⟩,Z2067,(R (R u60 (R Z3073 u59 59) 60) u64 64),Z4624⟩⟩,⟨⟨⟨Z172,(R (R Z4990 u26 26) u90 90),Z172,Z172⟩,⟨(R (R u87 Z1195 87) u88 88),(R Z7292 u64 64),(R (R u87 Z1195 87) u88 88),(R (R u87 Z1195 87) u88 88)⟩,(R u45 Z2312 45),Z3467⟩,⟨⟨(R Z375 u16 16),(R Z5182 u78 78),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R (R (R Z1651 u16 16) u30 30) u64 64),(R Z7617 u64 64),(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z1651 u16 16) u30 30) u64 64)⟩,(R u113 Z2521 113),Z3765⟩,⟨⟨Z612,(R (R Z5618 u26 26) u90 90),Z612,Z612⟩,Z1913,Z2785,(R Z4160 u78 78)⟩,⟨⟨(R Z959 u23 23),(R Z6476 u88 88),(R Z959 u23 23),(R Z959 u23 23)⟩,(R u120 Z2092 120),Z3158,Z4746⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z4828 u26 26) u90 90),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1006,(R (R Z6828 u64 64) u88 88),Z1006,Z1006⟩,Z2204,Z3262⟩,⟨⟨(R u65 Z227 65),(R (R (R Z5060 u26 26) u78 78) u90 90),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u27 Z1418 27),(R (R Z7339 u16 16) u88 88),(R u27 Z1418 27),(R u27 Z1418 27)⟩,(R u109 Z2356 109),Z3616⟩,⟨⟨(R u65 Z449 65),Z5275,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1754,(R Z7842 u64 64),Z1754,Z1754⟩,(R u49 Z2579 49),Z3874⟩,⟨⟨(R (R Z695 u16 16) u30 30),Z5754,(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,Z1990,(R u120 Z2877 120),(R (R Z4445 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z4908 u26 26) u78 78) u90 90),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1040 u88 88),(R Z6945 u64 64),(R Z1040 u88 88),(R Z1040 u88 88)⟩,(R u107 Z2240 107),Z3325⟩,⟨⟨(R Z294 u78 78),(R (R (R Z5117 u26 26) u78 78) u90 90),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u94 (R u93 Z1499 93) 94),Z7401,(R u94 (R u93 Z1499 93) 94),(R u94 (R u93 Z1499 93) 94)⟩,(R Z2456 u64 64),Z3671⟩,⟨⟨(R u43 Z516 43),Z5384,(R u43 Z516 43),(R u43 Z516 43)⟩,(R u43 Z1801 43),(R u120 Z2660 120),(R (R Z3998 u26 26) u90 90)⟩,⟨⟨Z809,Z5794,Z809,Z809⟩,Z2047,(R u60 Z2957 60),Z4560⟩⟩,⟨⟨⟨Z148,(R (R Z4953 u26 26) u90 90),Z148,Z148⟩,⟨Z1108,(R (R Z7067 u16 16) u64 64),Z1108,Z1108⟩,(R u107 Z2273 107),Z3437⟩,⟨⟨(R u87 Z334 87),(R Z5159 u78 78),(R u87 Z334 87),(R u87 Z334 87)⟩,⟨(R u93 Z1602 93),(R Z7485 u64 64),(R u93 Z1602 93),(R u93 Z1602 93)⟩,(R u113 Z2507 113),Z3718⟩,⟨⟨(R Z588 u16 16),Z5489,(R Z588 u16 16),(R Z588 u16 16)⟩,Z1862,Z2731,Z4100⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z6253 u16 16),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,Z2080,Z3105,Z4688⟩⟩,⟨⟨⟨Z179,Z5015,Z179,Z179⟩,⟨(R (R u87 Z1199 87) u88 88),(R Z7303 u16 16),(R (R u87 Z1199 87) u88 88),(R (R u87 Z1199 87) u88 88)⟩,(R u109 Z2317 109),Z3506⟩,⟨⟨Z380,Z5200,Z380,Z380⟩,⟨Z1657,(R Z7647 u88 88),Z1657,Z1657⟩,(R u49 Z2527 49),Z3794⟩,⟨⟨Z616,(R (R Z5624 u26 26) u90 90),Z616,Z616⟩,Z1939,(R u120 Z2815 120),(R Z4184 u78 78)⟩,⟨⟨Z990,(R Z6669 u64 64),Z990,Z990⟩,Z2097,(R (R Z3182 u30 30) u64 64),(R Z4753 u78 78)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20043 ok20043)
