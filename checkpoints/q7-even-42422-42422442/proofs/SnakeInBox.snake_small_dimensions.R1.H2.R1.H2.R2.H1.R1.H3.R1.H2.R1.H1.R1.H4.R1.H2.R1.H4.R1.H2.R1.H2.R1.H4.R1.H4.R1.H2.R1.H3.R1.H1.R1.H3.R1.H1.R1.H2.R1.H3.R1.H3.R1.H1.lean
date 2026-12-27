import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1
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
private def s30961 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3408207) (lf 57349) (lf 57349)) (node (lf 123708011454617) (lf 9372080975723843518480) (lf 123708011454617) (lf 123708011454617)) (node (lf 8560262142083443769480) (lf 138553498501216) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16040943787) (lf 103366442352696) (lf 16040943787) (lf 16040943787))) (node (node (lf 110510650499207) (lf 10939924496) (lf 110510650499207) (lf 110510650499207)) (node (lf 164933992218636) (lf 954849988058529820) (lf 164933992218636) (lf 164933992218636)) (node (lf 1008921229322158224) (lf 8265096221399022469198) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 68727329300533) (lf 129754720993336) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 7600770206283894702214) (lf 13087752250) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 35737953443865) (lf 131951999451166) (lf 35737953443865) (lf 35737953443865)) (node (lf 15101272217) (lf 6789140484234552836104) (lf 15101272217) (lf 15101272217)) (lf 16980549821)) (node (node (lf 10671546515) (lf 1135039060579942512) (lf 10671546515) (lf 10671546515)) (node (lf 1581121) (lf 9297996781644673400884) (lf 1581121) (lf 1581121)) (node (lf 7315726437) (lf 8707800029585975410702) (lf 7315726437) (lf 7315726437)) (lf 3178773))) (node (node (node (lf 7158066364012550996100) (lf 3375457) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 88255274414891845003001860) (lf 92369177608216) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 59928551661581) (lf 8265069188806141919290) (lf 59928551661581) (lf 59928551661581)) (node (lf 138554371817700) (lf 97867541135396) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 7379454317793767399558) (lf 1144021517937393688) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 11289920815357093109794) (lf 13825064988) (lf 11289920815357093109794) (lf 11289920815357093109794)) (node (lf 134704738771141) (lf 1098994316951322636) (lf 134704738771141) (lf 134704738771141)) (node (lf 139104664461525) (lf 130857453863016) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 88520417976457) (lf 16107462768) (lf 88520417976457) (lf 88520417976457)) (node (lf 1531963) (lf 8855337962174994251806) (lf 1531963) (lf 1531963)) (node (lf 1826971) (lf 882808890184990728) (lf 1826971) (lf 1826971)) (lf 17114816751)) (node (node (lf 101715094446217) (lf 86871082516496) (lf 101715094446217) (lf 101715094446217)) (node (lf 1630403) (lf 8855364995867386429492) (lf 1630403) (lf 1630403)) (node (lf 15369543845) (lf 846770198366470164) (lf 15369543845) (lf 15369543845)) (lf 3490079))) (node (node (node (lf 11074183301) (lf 3342697) (lf 11074183301) (lf 11074183301)) (node (lf 1384489) (lf 123155503644696) (lf 1384489) (lf 1384489)) (node (lf 8781650092566125265038) (lf 927847081589702720) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 9372026984762366017742) (lf 1098981674178215972) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 15944059559947) (lf 10940039198) (lf 15944059559947) (lf 15944059559947)) (node (lf 64324987412501) (lf 1135017065582231580) (lf 64324987412501) (lf 64324987412501)) (node (lf 679959) (lf 1099000915631702052) (lf 679959) (lf 679959)) (node (lf 16443449529) (lf 936853188714823742) (lf 16443449529) (lf 16443449529))) (node (node (lf 7748434236364146507923) (lf 1144016570873266234) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 7010609527555859234970) (lf 109962437656616) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1843423) (lf 1062937482385784844) (lf 1843423) (lf 1843423)) (lf 16980517089)) (node (node (lf 10671579275) (lf 9371756716550672252944) (lf 10671579275) (lf 10671579275)) (node (lf 1026937276495052932) (lf 139650460008506) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1908841) (lf 882808890990297108) (lf 1908841) (lf 1908841)) (lf 3277113))) (node (node (node (lf 1122313) (lf 3219847) (lf 1122313) (lf 1122313)) (node (lf 128105521160357) (lf 927825091357147160) (lf 128105521160357) (lf 128105521160357)) (node (lf 62128917192781) (lf 9298239982621621616704) (lf 62128917192781) (lf 62128917192781)) (node (lf 16175177961) (lf 127554758180906) (lf 16175177961) (lf 16175177961))) (node (node (lf 43432789794827) (lf 1008913530189774888) (lf 43432789794827) (lf 43432789794827)) (node (lf 101716973625493) (lf 1135030259721961500) (lf 101716973625493) (lf 101716973625493)) (node (lf 2023623) (lf 1062965522885083192) (lf 2023623) (lf 2023623)) (lf 17114816755)) (node (node (lf 117110136316053) (lf 109964249628744) (lf 117110136316053) (lf 117110136316053)) (node (lf 35738356244511) (lf 9298167911833444024360) (lf 35738356244511) (lf 35738356244511)) (node (lf 1892581) (lf 134149814779916) (lf 1892581) (lf 1892581)) (lf 3547567)) (node (node (lf 88521357615247) (lf 7600923328666862616592) (lf 88521357615247) (lf 88521357615247)) (node (lf 57729796874249) (lf 13825065036) (lf 57729796874249) (lf 57729796874249)) (node (lf 128108474212521) (lf 1062940782262845478) (lf 128108474212521) (lf 128108474212521)) (lf 3178821)))) (node (node (node (node (lf 1204357) (lf 3391829) (lf 1204357) (lf 1204357)) (node (lf 1008911880453079192) (lf 864774695634042904) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 7181295691) (lf 139654889193596) (lf 7181295691) (lf 7181295691)) (node (lf 1941613) (lf 104466222415934) (lf 1941613) (lf 1941613))) (node (node (lf 84122371432581) (lf 1144021517400522768) (lf 84122371432581) (lf 84122371432581)) (node (lf 12819193999) (lf 900812289282998300) (lf 12819193999) (lf 12819193999)) (node (lf 696403) (lf 9372081009808703979598) (lf 696403) (lf 696403)) (node (lf 13724904574675183108148) (lf 13154877508) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 44531361898505) (lf 1597516) (lf 44531361898505) (lf 44531361898505)) (node (lf 11511056563710483300376) (lf 837756397210255390) (lf 11511056563710483300376) (lf 11511056563710483300376)) (node (lf 679963) (lf 97865662087176) (lf 679963) (lf 679963)) (lf 139104664527037)) (node (node (lf 31337759301641) (lf 5829855753602429288464) (lf 31337759301641) (lf 31337759301641)) (node (lf 21475369016) (lf 7600923348458071916596) (lf 21475369016) (lf 21475369016)) (node (lf 7315693637) (lf 801728704534691860) (lf 7315693637) (lf 7315693637)) (lf 3375385))) (node (node (node (lf 4630585349) (lf 3490145) (lf 4630585349) (lf 4630585349)) (node (lf 810740302977712260) (lf 7084360455804573614104) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 12249124496039062568972) (lf 9298113878533520130106) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 69826572574823) (lf 114360215797796) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 1812062219) (lf 105564055535644) (lf 1812062219) (lf 1812062219)) (node (lf 133603213615283) (lf 16912449564) (lf 133603213615283) (lf 133603213615283)) (node (lf 134704470204565) (lf 1062972117538930708) (lf 134704470204565) (lf 134704470204565)) (node (lf 8523800691) (lf 134156391448686) (lf 8523800691) (lf 8523800691))) (node (node (lf 720655664502898824) (lf 16912769148) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 11585104749883086422042) (lf 1134993975838081054) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 2056395) (lf 78074720927756) (lf 2056395) (lf 2056395)) (lf 2089213)) (node (node (lf 7969714099905612644488) (lf 9371657637358869921808) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 55530505183301) (lf 8855446060660679245876) (lf 55530505183301) (lf 55530505183301)) (node (lf 7047274535) (lf 12617678868) (lf 7047274535) (lf 7047274535)) (lf 3162407))) (node (node (node (lf 1006706695) (lf 3408241) (lf 1006706695) (lf 1006706695)) (node (lf 31338833174537) (lf 837753098675372056) (lf 31338833174537) (lf 31338833174537)) (node (lf 53331750412365) (lf 1144019866924712000) (lf 53331750412365) (lf 53331750412365)) (node (lf 62129856913489) (lf 101166210285606) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 42333143965709) (lf 900827138461597726) (lf 42333143965709) (lf 42333143965709)) (node (lf 64324987297813) (lf 123151745384476) (lf 64324987297813) (lf 64324987297813)) (node (lf 974871) (lf 14966784056) (lf 974871) (lf 974871)) (node (lf 2056315) (lf 1044942878306795588) (lf 2056315) (lf 2056315))) (node (node (lf 46731190542357) (lf 105558217064483) (lf 46731190542357) (lf 46731190542357)) (node (lf 9224218816401005428890) (lf 131952670539816) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1843297) (lf 7674584201973245181964) (lf 1843297) (lf 1843297)) (lf 1974465)) (node (node (lf 837756402512576650) (lf 9664299024) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 5302181895) (lf 116561118134336) (lf 5302181895) (lf 5302181895)) (node (lf 13282160193960349040680) (lf 1098981673104474132) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3522875))) (node (node (node (lf 40133852209157) (lf 3441021) (lf 40133852209157) (lf 40133852209157)) (node (lf 1044928033423917192) (lf 8855364980474223640600) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 53331750363153) (lf 1008916274136842312) (lf 53331750363153) (lf 53331750363153)) (node (lf 1085498367919587536) (lf 101167015591986) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 87420906365067) (lf 1144021519011135528) (lf 87420906365067) (lf 87420906365067)) (node (lf 134702859460757) (lf 7379454321087469649950) (lf 134702859460757) (lf 134702859460757)) (node (lf 6510288981) (lf 1062963868517163088) (lf 6510288981) (lf 6510288981)) (lf 16846250171)) (node (node (lf 954862087250813074) (lf 1144024269602144328) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 1432179870104240158) (lf 109963242962996) (lf 1432179870104240158) (lf 1432179870104240158)) (node (lf 1876131) (lf 1062952875548573708) (lf 1876131) (lf 1876131)) (lf 3326217)) (node (node (lf 8191210140627843104918) (lf 9371810759746200797200) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 99135754527527676485861384) (lf 16912449612) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 15638012073) (lf 12349341752) (lf 15638012073) (lf 15638012073)) (lf 3293509)))) (node (node (node (node (lf 1204359) (lf 3539285) (lf 1204359) (lf 1204359)) (node (lf 319523) (lf 86871619387416) (lf 319523) (lf 319523)) (node (lf 13893197963) (lf 8855301948771138011194) (lf 13893197963) (lf 13893197963)) (node (lf 8389533805) (lf 134153036365940) (lf 8389533805) (lf 8389533805))) (node (node (lf 110511187370117) (lf 837759151089598488) (lf 110511187370117) (lf 110511187370117)) (node (lf 16040583335) (lf 864790088797028380) (lf 16040583335) (lf 16040583335)) (node (lf 1990867) (lf 9298239993616737894484) (lf 1990867) (lf 1990867)) (node (lf 16443662549) (lf 15973449838) (lf 16443662549) (lf 16443662549))) (node (node (lf 1225023080250851340) (lf 14228414548) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 101716973658265) (lf 9371783745845017919518) (lf 101716973658265) (lf 101716973658265)) (node (lf 12765696389844098957338) (lf 114358336749576) (lf 12765696389844098957338) (lf 12765696389844098957338)) (lf 2089087)) (node (node (lf 10330573028832560988180) (lf 684626313297985552) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 12953559225) (lf 9298023803242437673012) (lf 12953559225) (lf 12953559225)) (node (lf 16443580645) (lf 1098966279941685268) (lf 16443580645) (lf 16443580645)) (lf 3375389))) (node (node (node (lf 4630814725) (lf 3195235) (lf 4630814725) (lf 4630814725)) (node (lf 1026919682161262724) (lf 9297969744653746339864) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 100948774286038799349235726) (lf 9372026955618059157562) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 13503521126143666995278) (lf 6789203550022498926628) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 13624254603) (lf 123158389325852) (lf 13624254603) (lf 13624254603)) (node (lf 8929061900174174208146) (lf 1144016568389681180) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 9002984002601856041108) (lf 12617777235) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 2089207) (lf 1098981675117740082) (lf 2089207) (lf 2089207))) (node (node (lf 936836693155217544) (lf 17047249022) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 103916399648939) (lf 9371873817837565493278) (lf 103916399648939) (lf 103916399648939)) (node (lf 15101305045) (lf 7674512144379207122956) (lf 15101305045) (lf 15101305045)) (lf 2089201)) (node (node (lf 7969822190145161560200) (lf 756683907336044560) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 97926681115941660810297348) (lf 105565599039546) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16577798375) (lf 130851816718356) (lf 16577798375) (lf 16577798375)) (lf 3391789))) (node (node (node (lf 9597689991) (lf 3178869) (lf 9597689991) (lf 9597689991)) (node (lf 57728185999397) (lf 9371783742546483036184) (lf 57728185999397) (lf 57728185999397)) (node (lf 62127843434569) (lf 9298086860234290741312) (lf 62127843434569) (lf 62127843434569)) (node (lf 1657386792662171728) (lf 129753513033766) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 79174300680324) (lf 1080971123556745246) (lf 79174300680324) (lf 79174300680324)) (node (lf 103915996995749) (lf 1008919572671741980) (lf 103915996995749) (lf 103915996995749)) (node (lf 1777863) (lf 14161576004) (lf 1777863) (lf 1777863)) (node (lf 8389615675) (lf 1071971073140834384) (lf 8389615675) (lf 8389615675))) (node (node (lf 83418980840614172431630340) (lf 954868685058244672) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 139100906021045) (lf 7379562412976084877352) (lf 139100906021045) (lf 139100906021045)) (node (lf 193520556818512) (lf 6789167508031340363788) (lf 193520556818512) (lf 193520556818512)) (lf 3187075)) (node (node (lf 1279038238836817932) (lf 131951059927056) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 15503843527) (lf 139650862661696) (lf 15503843527) (lf 15503843527)) (node (lf 13282160193960214593576) (lf 828752502127525924) (lf 13282160193960214593576) (lf 13282160193960214593576)) (lf 3350935))) (node (node (node (lf 40134926082057) (lf 3359103) (lf 40134926082057) (lf 40134926082057)) (node (lf 12550758539) (lf 9298167903037351002136) (lf 12550758539) (lf 12550758539)) (node (lf 132505178595529) (lf 8265096218100487585864) (lf 132505178595529) (lf 132505178595529)) (node (lf 16577880243) (lf 129754318340146) (lf 16577880243) (lf 16577880243))) (node (node (lf 9731956871) (lf 13087703092) (lf 9731956871) (lf 9731956871)) (node (lf 9002857885867424759956) (lf 810734799445983262) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 6510288921) (lf 7674476113383164837896) (lf 6510288921) (lf 6510288921)) (lf 208915598884980)) (node (node (lf 1677910035) (lf 139651063988300) (lf 1677910035) (lf 1677910035)) (node (lf 106115691405471) (lf 123157382692916) (lf 106115691405471) (lf 106115691405471)) (node (lf 1892515) (lf 8707800028486463782924) (lf 1892515) (lf 1892515)) (lf 3244303)) (node (node (lf 88521357598865) (lf 927820693310636048) (lf 88521357598865) (lf 88521357598865)) (node (lf 128107132035269) (lf 131955220676686) (lf 128107132035269) (lf 128107132035269)) (node (lf 8255299691) (lf 15570567272) (lf 8255299691) (lf 8255299691)) (lf 3424585)))) (node (node (node (node (lf 1335435) (lf 3391835) (lf 1335435) (lf 1335435)) (node (lf 1368227) (lf 7600770210677578252312) (lf 1368227) (lf 1368227)) (node (lf 59928551710733) (lf 9298059835337991585850) (lf 59928551710733) (lf 59928551710733)) (node (lf 1135039063399416036) (lf 1099008062188847212) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 110512261243017) (lf 1008913529116033048) (lf 110512261243017) (lf 110512261243017)) (node (lf 130853293572238) (lf 12482723868) (lf 130853293572238) (lf 130853293572238)) (node (lf 12544308436063486623812) (lf 9372081028500401651824) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 16980549813) (lf 127557308317776) (lf 16980549813) (lf 16980549813))) (node (node (lf 88520417992845) (lf 15033720928) (lf 88520417992845) (lf 88520417992845)) (node (lf 12953526441) (lf 7822284265248361283614) (lf 12953526441) (lf 12953526441)) (node (lf 2056413) (lf 846777894142672904) (lf 2056413) (lf 2056413)) (lf 14093884496544902398014)) (node (node (lf 101715631349911) (lf 9663905808) (lf 101715631349911) (lf 101715631349911)) (node (lf 1597507) (lf 954862082686812212) (lf 1597507) (lf 1597507)) (node (lf 15906676933) (lf 846766899831537684) (lf 15906676933) (lf 15906676933)) (lf 3490077))) (node (node (node (lf 13221568645) (lf 3178857) (lf 13221568645) (lf 13221568645)) (node (lf 11342766215) (lf 109961363914776) (lf 11342766215) (lf 11342766215)) (node (lf 131405532684431) (lf 7822320312737077985344) (lf 131405532684431) (lf 131405532684431)) (node (lf 17114718443) (lf 8707691955289546227748) (lf 17114718443) (lf 17114718443))) (node (node (lf 11476885643) (lf 756694358199435294) (lf 11476885643) (lf 11476885643)) (node (lf 31339638579221) (lf 1080969471201902620) (lf 31339638579221) (lf 31339638579221)) (node (lf 974937) (lf 14966620196) (lf 974937) (lf 974937)) (node (lf 2023657) (lf 1098981675520393272) (lf 2023657) (lf 2023657))) (node (node (lf 10403094675) (lf 1080966176089964602) (lf 10403094675) (lf 10403094675)) (node (lf 105015911211163) (lf 98967321215016) (lf 105015911211163) (lf 105015911211163)) (node (lf 794719) (lf 801728703997820940) (lf 794719) (lf 794719)) (lf 17114734785)) (node (node (lf 1946378251) (lf 9371702673355143708688) (lf 1946378251) (lf 1946378251)) (node (lf 1026937276696404162) (lf 116560715481146) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 16040911015) (lf 9002812830075578630164) (lf 16040911015) (lf 16040911015)) (lf 3227955))) (node (node (node (lf 10134610055) (lf 3252619) (lf 10134610055) (lf 10134610055)) (node (lf 92919941079177) (lf 8855301930079440338968) (lf 92919941079177) (lf 92919941079177)) (node (lf 62127843434513) (lf 9298113881832055013440) (lf 62127843434513) (lf 62127843434513)) (node (lf 16175194349) (lf 97867943788586) (lf 16175194349) (lf 16175194349))) (node (node (lf 9463480452) (lf 11275624488) (lf 9463480452) (lf 9463480452)) (node (lf 134702322573477) (lf 1080980466318344220) (lf 134702322573477) (lf 134702322573477)) (node (lf 1728663) (lf 122608164421682) (lf 1728663) (lf 1728663)) (node (lf 17114833147) (lf 9003074065242245660740) (lf 17114833147) (lf 17114833147))) (node (node (lf 117108257235091) (lf 1135012670153392192) (lf 117108257235091) (lf 117108257235091)) (node (lf 138551351550138) (lf 1008898681950797864) (lf 138551351550138) (lf 138551351550138)) (node (lf 8302034753247350751392) (lf 107761535320076) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 3293443)) (node (node (lf 10551960982613777399830) (lf 9297996761853464100880) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 40136939708425) (lf 123158724870216) (lf 40136939708425) (lf 40136939708425)) (node (lf 128108608430249) (lf 1098968479770247204) (lf 128108608430249) (lf 128108608430249)) (lf 3473729))) (node (node (node (lf 79791760605869320014209030) (lf 3506559) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 7315218469) (lf 9372080980121890029592) (lf 7315218469) (lf 7315218469)) (node (lf 123709085524113) (lf 1008919572671742028) (lf 123709085524113) (lf 123709085524113)) (node (lf 68727329415253) (lf 104465953177656) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 13892722831) (lf 1008913530995081268) (lf 13892722831) (lf 13892722831)) (node (lf 1515577) (lf 10603823134) (lf 1515577) (lf 1515577)) (node (lf 1777877) (lf 10738532360) (lf 1777877) (lf 1777877)) (lf 16980598973)) (node (node (lf 2080563207) (lf 1135030264486920288) (lf 2080563207) (lf 2080563207)) (node (lf 17114325179) (lf 7600896326860307644468) (lf 17114325179) (lf 17114325179)) (node (lf 1990851) (lf 936836692953399310) (lf 1990851) (lf 1990851)) (lf 3457297)) (node (node (lf 123705863954577) (lf 8855364976076177129488) (lf 123705863954577) (lf 123705863954577)) (node (lf 8560262142083443769540) (lf 131955623329876) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 15906726091) (lf 828760198708920370) (lf 15906726091) (lf 15906726091)) (lf 3391821))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3457359) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 123708011454609) (lf 711652306021744664) (lf 123708011454609) (lf 123708011454609)) (node (lf 8560262142083443753096) (lf 139653010145376) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16846250155) (lf 1044936279357980728) (lf 16846250155) (lf 16846250155))) (node (node (lf 92919001325703) (lf 9664225296) (lf 92919001325703) (lf 92919001325703)) (node (lf 12819194023) (lf 1134993975837704220) (lf 12819194023) (lf 12819194023)) (node (lf 1080987069898670224) (lf 8855446074954330406990) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 68727329169461) (lf 130854232637496) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1187857) (lf 12886237248) (lf 1187857) (lf 1187857)) (node (lf 1405158271937314856) (lf 138549069316126) (lf 1405158271937314856) (lf 1405158271937314856)) (node (lf 1777865) (lf 91268592222216) (lf 1777865) (lf 1777865)) (lf 16980484317)) (node (node (lf 10671546503) (lf 1144046257687216240) (lf 10671546503) (lf 10671546503)) (node (lf 175926223028280) (lf 9371783757939645825076) (lf 175926223028280) (lf 175926223028280)) (node (lf 7852597349) (lf 8781587005880947834894) (lf 7852597349) (lf 7852597349)) (lf 3195157))) (node (node (node (lf 1089541) (lf 3408225) (lf 1089541) (lf 1089541)) (node (lf 99517145063557) (lf 7379454317788934766616) (lf 99517145063557) (lf 99517145063557)) (node (lf 12249124497688531386436) (lf 8855364999165921312826) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 138554573168868) (lf 101166076067876) (lf 138554573168868) (lf 138554573168868))) (node (node (lf 7379454317793767399556) (lf 286748) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 11289920812058490978322) (lf 14227767324) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 134705007206597) (lf 14966439950) (lf 134705007206597) (lf 134705007206597)) (node (lf 139104664330421) (lf 134155988795496) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 114908697043081) (lf 16107044931) (lf 114908697043081) (lf 114908697043081)) (node (lf 34638576115755) (lf 9371846796239801221150) (lf 34638576115755) (lf 34638576115755)) (node (lf 1728715) (lf 936852085713534984) (lf 1728715) (lf 1728715)) (lf 17114816703)) (node (node (lf 101715631349897) (lf 7084261372214724771856) (lf 101715631349897) (lf 101715631349897)) (node (lf 1663171) (lf 9371873829932193398836) (lf 1663171) (lf 1663171)) (node (lf 7449944167) (lf 8707628896098669903892) (lf 7449944167) (lf 7449944167)) (lf 3522847))) (node (node (node (lf 13221666949) (lf 3285391) (lf 13221666949) (lf 13221666949)) (node (lf 31338833174565) (lf 131951596797976) (lf 31338833174565) (lf 31338833174565)) (node (lf 8781650092016033906830) (lf 1008911876090331200) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1974385) (lf 9003074047650059616292) (lf 1974385) (lf 1974385))) (node (node (lf 1946263563) (lf 13087522846) (lf 1946263563) (lf 1946263563)) (node (lf 31339638464533) (lf 1144024264971190300) (lf 31339638464533) (lf 31339638464533)) (node (lf 778263) (lf 14966669354) (lf 778263) (lf 778263)) (node (lf 1908953) (lf 1044939579771912254) (lf 1908953) (lf 1908953))) (node (node (lf 1220629) (lf 1144021520219095098) (lf 1220629) (lf 1220629)) (node (lf 9224227824150620029098) (lf 11274911784) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1827023) (lf 1098966279404814348) (lf 1827023) (lf 1827023)) (lf 16980517057)) (node (node (lf 12550660251) (lf 102264245534736) (lf 12550660251) (lf 12550660251)) (node (lf 1630279) (lf 109964048269376) (lf 1630279) (lf 1630279)) (node (lf 57731273269289) (lf 936852086518841364) (lf 57731273269289) (lf 57731273269289)) (lf 3359035))) (node (node (node (lf 13745036271623) (lf 3375485) (lf 13745036271623) (lf 13745036271623)) (node (lf 128104447385737) (lf 1008889885857775640) (lf 128104447385737) (lf 128104447385737)) (node (lf 53331750395921) (lf 9372026958916594040896) (lf 53331750395921) (lf 53331750395921)) (node (lf 132507057856721) (lf 129753781469226) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 9961376916589078724614) (lf 1134999476013858856) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 134702591025317) (lf 1135039055815114780) (lf 134702591025317) (lf 134702591025317)) (node (lf 1630359) (lf 1062972119954849848) (lf 1630359) (lf 1630359)) (lf 17114816747)) (node (node (lf 117110136283269) (lf 927851487487967304) (lf 117110136283269) (lf 117110136283269)) (node (lf 69823350956091) (lf 9372080988917983051816) (lf 69823350956091) (lf 69823350956091)) (node (lf 1925349) (lf 8707691942095406694412) (lf 1925349) (lf 1925349)) (lf 3178761)) (node (node (lf 105014166282395) (lf 8265006115321614434320) (lf 105014166282395) (lf 105014166282395)) (node (lf 99135754527527676485877828) (lf 14227767372) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16175145161) (lf 11409817642) (lf 16175145161) (lf 16175145161)) (lf 3195205)))) (node (node (node (node (lf 1335429) (lf 3424597) (lf 1335429) (lf 1335429)) (node (lf 1008911880453079184) (lf 954846689523630104) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 5302214667) (lf 864793388137316410) (lf 5302214667) (lf 5302214667)) (node (lf 68727060930661) (lf 107764757299268) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 92918464454789) (lf 107212584484888) (lf 92918464454789) (lf 92918464454789)) (node (lf 16040583339) (lf 1134999473395925020) (lf 16040583339) (lf 16040583339)) (node (lf 679955) (lf 8855446078252865290324) (lf 679955) (lf 679955)) (node (lf 112434676543674628493180980) (lf 13960183888) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 44531361882121) (lf 13825761358) (lf 44531361882121) (lf 44531361882121)) (node (lf 106115288703145) (lf 7600896314765679738910) (lf 106115288703145) (lf 106115288703145)) (node (lf 1007691) (lf 101164197019656) (lf 1007691) (lf 1007691)) (lf 139104664395965)) (node (node (lf 31337759285257) (lf 83572547584016) (lf 31337759285257) (lf 31337759285257)) (node (lf 12953575613) (lf 7822284277342989189172) (lf 12953575613) (lf 12953575613)) (node (lf 7852564549) (lf 828750302298963988) (lf 7852564549) (lf 7852564549)) (lf 3408153))) (node (node (node (lf 1409392645) (lf 3514795) (lf 1409392645) (lf 1409392645)) (node (lf 1026919682362613922) (lf 810731500911099928) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 1695823) (lf 9371900854828492554298) (lf 1695823) (lf 1695823)) (node (lf 69826572574799) (lf 127554355527716) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 9597722763) (lf 107215269134364) (lf 9597722763) (lf 9597722763)) (node (lf 837768498751226002) (lf 17046683676) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 9003002018649834406084) (lf 116009483894820) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 8523800679) (lf 846777896961245234) (lf 8523800679) (lf 8523800679))) (node (node (lf 936828446616682632) (lf 16913031292) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 94905178124557991190806554) (lf 1144001175227039774) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1663131) (lf 8707502790911056789516) (lf 1663131) (lf 1663131)) (lf 17114833137)) (node (node (lf 7969822190145161576596) (lf 6641584550441164013584) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 46734143692805) (lf 9371954894725486215220) (lf 46734143692805) (lf 46734143692805)) (node (lf 7986864231) (lf 107762072190996) (lf 7986864231) (lf 7986864231)) (lf 3211559))) (node (node (node (lf 2617319431) (lf 3457393) (lf 2617319431) (lf 2617319431)) (node (lf 57728185999399) (lf 7600896311467144855576) (lf 57728185999399) (lf 57728185999399)) (node (lf 62127843434573) (lf 7822347334334842257472) (lf 62127843434573) (lf 62127843434573)) (node (lf 62129722695761) (lf 12617826342) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 5167521805) (lf 107212987531294) (lf 5167521805) (lf 5167521805)) (node (lf 103916265447603) (lf 131948912148508) (lf 103916265447603) (lf 103916265447603)) (node (lf 103367511432038938879508502) (lf 1728700) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 8523849851) (lf 1071964476071067716) (lf 8523849851) (lf 8523849851))) (node (node (lf 46732801155093) (lf 105564055633984) (lf 46732801155093) (lf 46732801155093)) (node (lf 9224227823600260169882) (lf 138549740404776) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1585320401457315920) (lf 8707601870102859120652) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 1843393)) (node (node (lf 1279038238836817932) (lf 113259361976336) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 13893181639) (lf 123158187999296) (lf 13893181639) (lf 13893181639)) (node (lf 108807456308923179341512744) (lf 747687708834709540) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3162431))) (node (node (node (lf 22541666230281) (lf 3473789) (lf 22541666230281) (lf 22541666230281)) (node (lf 1044936279962468488) (lf 9298086838244058185752) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 62127843385361) (lf 1080973869248512072) (lf 62127843385361) (lf 62127843385361)) (node (lf 8255348851) (lf 12617924658) (lf 8255348851) (lf 8255348851))) (node (node (lf 9731956875) (lf 12080021539) (lf 9731956875) (lf 9731956875)) (node (lf 134702322458773) (lf 98966650126366) (lf 134702322458773) (lf 134702322458773)) (node (lf 5973385289) (lf 1099008066416705644) (lf 5973385289) (lf 5973385289)) (lf 9372081034555501134010)) (node (node (lf 954862087049461892) (lf 113262784528460) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1432213955031851066) (lf 12080218164) (lf 1432213955031851066) (lf 1432213955031851066)) (node (lf 1925351) (lf 7674701295563557027852) (lf 1925351) (lf 1925351)) (lf 3195149)) (node (node (lf 8191210140627843104910) (lf 900799095412162576) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 114912455614661) (lf 17046683724) (lf 114912455614661) (lf 114912455614661)) (node (lf 8855486620552901755048) (lf 1540256) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3342661)))) (node (node (node (node (lf 1335431) (lf 3359063) (lf 1335431) (lf 1335431)) (node (lf 352291) (lf 6862900447727854010392) (lf 352291) (lf 352291)) (node (lf 15772246155) (lf 9298023806540972556346) (lf 15772246155) (lf 15772246155)) (node (lf 7584194637) (lf 936856485370658884) (lf 7584194637) (lf 7584194637))) (node (node (lf 92919001391241) (lf 878307490654584856) (lf 92919001391241) (lf 92919001391241)) (node (lf 16040386703) (lf 98961147199516) (lf 16040386703) (lf 16040386703)) (node (lf 1728659) (lf 9372026969911710318676) (lf 1728659) (lf 1728659)) (node (lf 16443662517) (lf 16376103028) (lf 16443662517) (lf 16443662517))) (node (node (lf 1225023080250851336) (lf 14227767363) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 12416622761) (lf 7379562407478526738462) (lf 12416622761) (lf 12416622761)) (node (lf 1827037) (lf 127552476479496) (lf 1827037) (lf 1827037)) (lf 69827243729007)) (node (node (lf 10330573028832560988168) (lf 8855121781696298680336) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 12953559201) (lf 9371810779537410097204) (lf 12953559201) (lf 12953559201)) (node (lf 15638241477) (lf 90169885884436) (lf 15638241477) (lf 15638241477)) (lf 3391773))) (node (node (node (lf 9463472261) (lf 3228003) (lf 9463472261) (lf 9463472261)) (node (lf 1324114368224616482) (lf 9371756720948718764056) (lf 1324114368224616482) (lf 1324114368224616482)) (node (lf 100949364644900102929465358) (lf 9372080998813587701818) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16175194347) (lf 846774597486788644) (lf 16175194347) (lf 16175194347))) (node (node (lf 10403045515) (lf 131954482479132) (lf 10403045515) (lf 10403045515)) (node (lf 1089973376418857106) (lf 105558217064476) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 9003002017000365523092) (lf 129756533358700) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2023655) (lf 855787295641944120) (lf 2023655) (lf 2023655))) (node (node (lf 3422724115) (lf 864793393975787578) (lf 3422724115) (lf 3422724115)) (node (lf 103916399583387) (lf 8855392005370522796062) (lf 103916399583387) (lf 103916399583387)) (node (lf 16980386013) (lf 8707529812508821061644) (lf 16980386013) (lf 16980386013)) (lf 2089185)) (node (node (lf 1269787) (lf 8264898028930557345808) (lf 1269787) (lf 1269787)) (node (lf 97926681115943859833552900) (lf 109963645616186) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15638257863) (lf 134150351650836) (lf 15638257863) (lf 15638257863)) (lf 3457325))) (node (node (node (lf 10134560903) (lf 3195253) (lf 10134560903) (lf 10134560903)) (node (lf 57727112224777) (lf 864774696439644184) (lf 57727112224777) (lf 57727112224777)) (node (lf 44535523123217) (lf 9371873836529263165504) (lf 44535523123217) (lf 44535523123217)) (node (lf 1657386792662138960) (lf 134151559610406) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 79174300680324) (lf 1134996726899245086) (lf 79174300680324) (lf 79174300680324)) (node (lf 103915996995733) (lf 1135020364117164060) (lf 103915996995733) (lf 103915996995733)) (node (lf 2023641) (lf 15571083368) (lf 2023641) (lf 2023641)) (node (lf 8523833459) (lf 1062977068025610344) (lf 8523833459) (lf 8523833459))) (node (node (lf 83418980840616371454885892) (lf 954870336271843392) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 139101174472885) (lf 7600923341861002149928) (lf 139101174472885) (lf 139101174472885)) (node (lf 15101305041) (lf 97865930522636) (lf 15101305041) (lf 15101305041)) (lf 3227907)) (node (node (lf 156132597465100) (lf 138548129792016) (lf 156132597465100) (lf 156132597465100)) (node (lf 13893165191) (lf 13422395464) (lf 13893165191) (lf 13893165191)) (node (lf 16175145191) (lf 103365100175396) (lf 16175145191) (lf 16175145191)) (lf 3375425))) (node (node (node (lf 79791760533807327459983364) (lf 3383707) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 15772115115) (lf 9371954879332323426328) (lf 15772115115) (lf 15772115115)) (node (lf 114912858284177) (lf 8855446071655795523656) (lf 114912858284177) (lf 114912858284177)) (node (lf 16846315699) (lf 130853829984306) (lf 16846315699) (lf 16846315699))) (node (node (lf 113809185431687) (lf 864790095440904244) (lf 113809185431687) (lf 113809185431687)) (node (lf 9002839869819446395028) (lf 102265185058846) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 5973286937) (lf 8707493781512778776584) (lf 5973286937) (lf 5973286937)) (lf 208915598884972)) (node (node (lf 2080579607) (lf 1008922877850550356) (lf 2080579607) (lf 2080579607)) (node (lf 12953575583) (lf 131953475846196) (lf 12953575583) (lf 12953575583)) (node (lf 1990891) (lf 8781587004781436207116) (lf 1990891) (lf 1990891)) (lf 3375377)) (node (node (lf 106113677910169) (lf 1008885487811264528) (lf 106113677910169) (lf 106113677910169)) (node (lf 114912455598217) (lf 138552290541646) (lf 114912455598217) (lf 114912455598217)) (node (lf 7181262891) (lf 15839002732) (lf 7181262891) (lf 7181262891)) (lf 3490121)))) (node (node (node (node (lf 1597579) (lf 3490139) (lf 1597579) (lf 1597579)) (node (lf 1400995) (lf 8264852997332330070040) (lf 1400995) (lf 1400995)) (node (lf 59928820162629) (lf 1080966172667117626) (lf 59928820162629) (lf 59928820162629)) (node (lf 1135039063399416036) (lf 91270471270436) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 7379382255801213173892) (lf 1080971123154092056) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 130854635782286) (lf 12885426204) (lf 130854635782286) (lf 130854635782286)) (node (lf 12544182333624451366932) (lf 950340894631034892) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 16443547861) (lf 129756331606096) (lf 16443547861) (lf 16443547861))) (node (node (lf 88520417992841) (lf 15033172035) (lf 88520417992841) (lf 88520417992841)) (node (lf 12953526425) (lf 8855301933377975222302) (lf 12953526425) (lf 12953526425)) (node (lf 1810587) (lf 8560117987306438590472) (lf 1810587) (lf 1810587)) (lf 14093884496544365527102)) (node (node (lf 88520954912905) (lf 864770297587531792) (lf 88520954912905) (lf 88520954912905)) (node (lf 565315) (lf 1080962874132234292) (lf 565315) (lf 565315)) (node (lf 15906676901) (lf 9002749779680795328532) (lf 15906676901) (lf 15906676901)) (lf 3522845))) (node (node (node (lf 10000375941) (lf 3211625) (lf 10000375941) (lf 10000375941)) (node (lf 15503532199) (lf 10201169944) (lf 15503532199) (lf 15503532199)) (node (lf 8781650092566125297862) (lf 8855337980866691924032) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 17114718439) (lf 9002839860469435924516) (lf 17114718439) (lf 17114718439))) (node (node (lf 13624500363) (lf 878294296917508126) (lf 13624500363) (lf 13624500363)) (node (lf 64325255864371) (lf 1144019866924613660) (lf 64325255864371) (lf 64325255864371)) (node (lf 729111) (lf 1004400584444756004) (lf 729111) (lf 729111)) (node (lf 2023609) (lf 8707908139066776682552) (lf 2023609) (lf 2023609))) (node (node (lf 12013707411) (lf 1080971125435793466) (lf 12013707411) (lf 12013707411)) (node (lf 138001528610987) (lf 7084360464600666636328) (lf 138001528610987) (lf 138001528610987)) (node (lf 778319) (lf 882793497290637324) (lf 778319) (lf 778319)) (lf 2072817)) (node (node (lf 3959660571) (lf 98965710602256) (lf 3959660571) (lf 3959660571)) (node (lf 954873085387358340) (lf 123157785346106) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 16577781927) (lf 846777894947979284) (lf 16577781927) (lf 16577781927)) (lf 3309875))) (node (node (node (lf 13355835527) (lf 3277175) (lf 13355835527) (lf 13355835527)) (node (lf 128104447402149) (lf 9298023787849274884120) (lf 128104447402149) (lf 128104447402149)) (node (lf 53331750395977) (lf 9371900858127027437632) (lf 53331750395977) (lf 53331750395977)) (node (lf 132507192107217) (lf 101166478721066) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 9664831620) (lf 13087604776) (lf 9664831620) (lf 9664831620)) (node (lf 134702322573461) (lf 1135023662652096540) (lf 134702322573461) (lf 134702322573461)) (node (lf 1827015) (lf 1062965522482430002) (lf 1827015) (lf 1827015)) (lf 16980599027)) (node (node (lf 117110136283283) (lf 1135014321366990912) (lf 117110136283283) (lf 117110136283283)) (node (lf 138551150198964) (lf 1080956277062467624) (lf 138551150198964) (lf 138551150198964)) (node (lf 843877) (lf 114358605185036) (lf 843877) (lf 843877)) (lf 3318163)) (node (node (lf 10551960982613777399822) (lf 9371783738148436525072) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 57729796874309) (lf 131954818023496) (lf 57729796874309) (lf 57729796874309)) (node (lf 16175145189) (lf 11141382182) (lf 16175145189) (lf 16175145189)) (lf 3506497))) (node (node (node (lf 79791760605869320014209028) (lf 1597475) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 7315218445) (lf 10603446300) (lf 7315218445) (lf 7315218445)) (node (lf 132505178546321) (lf 1080977167783411788) (lf 132505178546321) (lf 132505178546321)) (node (lf 68727329415221) (lf 107764488110136) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 10671480971) (lf 1135014320561684532) (lf 10671480971) (lf 10671480971)) (node (lf 35737953542185) (lf 113260301500446) (lf 35737953542185) (lf 35737953542185)) (node (lf 14564368537) (lf 103364831543304) (lf 14564368537) (lf 14564368537)) (lf 139105067245757)) (node (node (lf 10268893331) (lf 1144037461594194016) (lf 10268893331) (lf 10268893331)) (node (lf 140200551866527) (lf 7822257255745224917044) (lf 140200551866527) (lf 140200551866527)) (node (lf 1990819) (lf 12617629710) (lf 1990819) (lf 1990819)) (lf 3490065)) (node (node (lf 123708011454623) (lf 9298086833846011674640) (lf 123708011454623) (lf 123708011454623)) (node (lf 7969930299079227113608) (lf 138552693194836) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 15906726059) (lf 103366039699506) (lf 15906726059) (lf 15906726059)) (lf 3457357))))) (node (node (node (node (node (lf 1106053) (lf 3490127) (lf 1106053) (lf 1106053)) (node (lf 864779649745617040) (lf 810731499300290584) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 1663051) (lf 138554572243056) (lf 1663051) (lf 1663051)) (node (lf 15772246187) (lf 1062950677867495480) (lf 15772246187) (lf 15772246187))) (node (node (lf 110511187370119) (lf 13087408144) (lf 110511187370119) (lf 110511187370119)) (node (lf 11476983951) (lf 1144001175226662940) (lf 11476983951) (lf 11476983951)) (node (lf 8855446076609906933904) (lf 9298167932724164952142) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 64328208916533) (lf 134152767569976) (lf 64328208916533) (lf 64328208916533))) (node (node (lf 9346855575561) (lf 13087801408) (lf 9346855575561) (lf 9346855575561)) (node (lf 1405158271937314840) (lf 139648580960286) (lf 1405158271937314840) (lf 1405158271937314840)) (node (lf 14564270233) (lf 846767998537875464) (lf 14564270233) (lf 14564270233)) (lf 16980484285)) (node (node (lf 711652314142883974) (lf 1144046259834699888) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 21475369022) (lf 7379562419573154644020) (lf 21475369022) (lf 21475369022)) (node (lf 7047258181) (lf 738678309751390228) (lf 7047258181) (lf 7047258181)) (lf 3277077))) (node (node (node (lf 872488965) (lf 3440993) (lf 872488965) (lf 872488965)) (node (lf 125906229469349) (lf 9371702677753190219800) (lf 125906229469349) (lf 125906229469349)) (node (lf 12248998395249496195084) (lf 9298086856935755857978) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 1957999) (lf 12617809956) (lf 1957999) (lf 1957999))) (node (node (lf 1138699) (lf 1335324) (lf 1138699) (lf 1138699)) (node (lf 92487031319405306755432466) (lf 15033171996) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 121510330671253) (lf 14161182740) (lf 121510330671253) (lf 121510330671253)) (node (lf 9298262528114529304756) (lf 130857722298476) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 114909770817677) (lf 16107724912) (lf 114909770817677) (lf 114909770817677)) (node (lf 11585104751532957909018) (lf 927828389892030494) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 2056403) (lf 1044938476770623496) (lf 2056403) (lf 2056403)) (lf 140204310388927)) (node (node (lf 119309428072601) (lf 8855148803294062952464) (lf 119309428072601) (lf 119309428072601)) (node (lf 1613893) (lf 8265096207105371308084) (lf 1613893) (lf 1613893)) (node (lf 7986815079) (lf 97866467393556) (lf 7986815079) (lf 7986815079)) (lf 3178789))) (node (node (node (lf 13221798021) (lf 3342703) (lf 13221798021) (lf 13221798021)) (node (lf 22542605918217) (lf 138548666662936) (lf 22542605918217) (lf 22542605918217)) (node (lf 1712209) (lf 1080969471202000960) (lf 1712209) (lf 1712209)) (node (lf 62129856946281) (lf 93469628776486) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 15944059559941) (lf 878304192522305566) (lf 15944059559941) (lf 15944059559941)) (node (lf 64325255864357) (lf 113254932774940) (lf 64325255864357) (lf 64325255864357)) (node (lf 974919) (lf 1099000916034355242) (lf 974919) (lf 974919)) (node (lf 1908921) (lf 1071961177536184382) (lf 1908921) (lf 1908921))) (node (node (lf 46731190509587) (lf 900825489529700416) (lf 46731190509587) (lf 46731190509587)) (node (lf 9224227824150620029082) (lf 116559507521576) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 2089183) (lf 90169349013516) (lf 2089183) (lf 2089183)) (lf 16980385985)) (node (node (lf 12550627475) (lf 105562780467216) (lf 12550627475) (lf 12550627475)) (node (lf 5302198343) (lf 12885524544) (lf 5302198343) (lf 5302198343)) (node (lf 62129453998121) (lf 1044938477575929876) (lf 62129453998121) (lf 62129453998121)) (lf 3391803))) (node (node (node (lf 40133852209159) (lf 3391869) (lf 40133852209159) (lf 40133852209159)) (node (lf 828755251310133384) (lf 1080947480969445400) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 62127843418129) (lf 9372081002112122585152) (lf 62127843418129) (lf 62127843418129)) (node (lf 16175177937) (lf 134151828045866) (lf 16175177937) (lf 16175177937))) (node (node (lf 9961593089371192508422) (lf 1135014319756378152) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 103915996881045) (lf 1144052852273938460) (lf 103915996881045) (lf 103915996881045)) (node (lf 2023575) (lf 129754989428819) (lf 2023575) (lf 2023575)) (lf 17114816699)) (node (node (lf 810731505810817156) (lf 1135017070347386952) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 69823350956063) (lf 102266661453876) (lf 69823350956063) (lf 69823350956063)) (node (lf 1990885) (lf 882808890453426188) (lf 1990885) (lf 1990885)) (lf 3211529)) (node (node (lf 105014166282383) (lf 8855301925681393827856) (lf 105014166282383) (lf 105014166282383)) (node (lf 99135164195684672269221896) (lf 15033172044) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16175145129) (lf 1062942981286101034) (lf 16175145129) (lf 16175145129)) (lf 3227973)))) (node (node (node (node (lf 1597573) (lf 3473749) (lf 1597573) (lf 1597573)) (node (lf 1008911880453030032) (lf 1134990677302804504) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 99740291179273090748661770) (lf 7600923351756606799930) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7584194661) (lf 127555966599272) (lf 7584194661) (lf 7584194661))) (node (node (lf 110510650499205) (lf 10939990040) (lf 110510650499205) (lf 110510650499205)) (node (lf 16040419471) (lf 12080021532) (lf 16040419471) (lf 16040419471)) (node (lf 1745107) (lf 9298167936022699835476) (lf 1745107) (lf 1745107)) (node (lf 13724936101521842143284) (lf 15570796648) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 1224988445433233416) (lf 13826023502) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 106115288703129) (lf 8855274911780210950174) (lf 106115288703129) (lf 106115288703129)) (node (lf 614427) (lf 12617580552) (lf 614427) (lf 614427)) (lf 139104127525053)) (node (node (lf 10330428896601853558792) (lf 6862873421732043227152) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 12953575609) (lf 8265006135112823734324) (lf 12953575609) (lf 12953575609)) (node (lf 7852564517) (lf 103364831641620) (lf 7852564517) (lf 7852564517)) (lf 3424537))) (node (node (node (lf 4630618117) (lf 3539297) (lf 4630618117) (lf 4630618117)) (node (lf 1026913085091496068) (lf 8264952076524132401176) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 61028197523471) (lf 9371954898024021098554) (lf 61028197523471) (lf 61028197523471)) (node (lf 69826438324303) (lf 129753378816036) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 10403029131) (lf 10939367452) (lf 10403029131) (lf 10403029131)) (node (lf 1089973376486105250) (lf 1080966172666970140) (lf 1089973376486105250) (lf 1089973376486105250)) (node (lf 8117540287063797563540) (lf 122606553661476) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 1684415537856004198) (lf 8707691962986127622194) (lf 1684415537856004198) (lf 1684415537856004198))) (node (node (lf 936836693155233932) (lf 17046683683) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 105016045559987) (lf 8855364983772758523934) (lf 105016045559987) (lf 105016045559987)) (node (lf 2056347) (lf 81373255860236) (lf 2056347) (lf 2056347)) (lf 17114833121)) (node (node (lf 7969822186296669536392) (lf 92368640737296) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 46734412128261) (lf 9372026952319524274228) (lf 46734412128261) (lf 46734412128261)) (node (lf 7449927719) (lf 127553281785876) (lf 7449927719) (lf 7449927719)) (lf 3309863))) (node (node (node (lf 1543626759) (lf 3482023) (lf 1543626759) (lf 1543626759)) (node (lf 57727112241161) (lf 8855274908481676066840) (lf 57727112241161) (lf 57727112241161)) (node (lf 44535523155985) (lf 8265069192104676802624) (lf 44535523155985) (lf 44535523155985)) (node (lf 13577312605488510992464) (lf 107763280150566) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 5167620109) (lf 954870333990141982) (lf 5167620109) (lf 5167620109)) (node (lf 101716973740197) (lf 138546787221532) (lf 101716973740197) (lf 101716973740197)) (node (lf 1777875) (lf 1827004) (lf 1777875) (lf 1777875)) (node (lf 8389615731) (lf 1044949475376562256) (lf 8389615731) (lf 8389615731))) (node (node (lf 46732801187861) (lf 105558217089088) (lf 46732801187861) (lf 46732801187861)) (node (lf 106115557187765) (lf 139649252048936) (lf 106115557187765) (lf 106115557187765)) (node (lf 1585320401457315920) (lf 91268860657676) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 1144052859925168320)) (node (node (lf 156132597514260) (lf 116557896908816) (lf 156132597514260) (lf 156132597514260)) (node (lf 15503794375) (lf 131954281152576) (lf 15503794375) (lf 15503794375)) (node (lf 13282128667113555558440) (lf 11007164452) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3244351))) (node (node (node (lf 40133852274697) (lf 3506557) (lf 40133852274697) (lf 40133852274697)) (node (lf 1044936279962452104) (lf 9371873814539030609944) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 62128917192721) (lf 8265069196502723313736) (lf 62128917192721) (lf 62128917192721)) (node (lf 7852679219) (lf 107764085456946) (lf 7852679219) (lf 7852679219))) (node (node (lf 113809185431691) (lf 12080930868) (lf 113809185431691) (lf 113809185431691)) (node (lf 6936804533563976614036) (lf 6862999530218191224862) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 5973385241) (lf 720652915320127496) (lf 5973385241) (lf 5973385241)) (lf 2072701)) (node (node (lf 954862087250813060) (lf 131954482479180) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 1432213954964701214) (lf 113261777895476) (lf 1432213954964701214) (lf 1432213954964701214)) (node (lf 1990887) (lf 8707718963693170966540) (lf 1990887) (lf 1990887)) (lf 3244301)) (node (node (lf 8191210140627843072142) (lf 8265042144118633463824) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 128106595147973) (lf 116562057658446) (lf 128106595147973) (lf 128106595147973)) (node (lf 7449976939) (lf 13154648132) (lf 7449976939) (lf 7449976939)) (lf 3375433)))) (node (node (node (node (lf 1597575) (lf 3424599) (lf 1597575) (lf 1597575)) (node (lf 417827) (lf 7084261376612771282968) (lf 417827) (lf 417827)) (node (lf 1053955576127045770) (lf 9371810782835944980538) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 8389501005) (lf 1062957274937262148) (lf 8389501005) (lf 8389501005))) (node (node (lf 110511187435657) (lf 107212584878104) (lf 110511187435657) (lf 110511187435657)) (node (lf 104465014505614) (lf 1008905279020367900) (lf 104465014505614) (lf 104465014505614)) (node (lf 1744981) (lf 9372081013107238862932) (lf 1744981) (lf 1744981)) (node (lf 16980549861) (lf 129755526299716) (lf 16980549861) (lf 16980549861))) (node (node (lf 1225023080250834952) (lf 14228676692) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 12416622745) (lf 864777994974527518) (lf 12416622745) (lf 12416622745)) (node (lf 1810643) (lf 129751499767816) (lf 1810643) (lf 1810643)) (lf 69826975227967)) (node (node (lf 10330573028832560971784) (lf 9297843639466133225488) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 12953526433) (lf 7822320306140008218676) (lf 12953526433) (lf 12953526433)) (node (lf 15638241445) (lf 6567779561946705330196) (lf 15638241445) (lf 15638241445)) (lf 3440925))) (node (node (node (lf 10000343173) (lf 3260771) (lf 10000343173) (lf 10000343173)) (node (lf 10847144904496058220550) (lf 102264782405656) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 100949364644900102929432590) (lf 900825483691229248) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16175194343) (lf 9002812838871671652388) (lf 16175194343) (lf 16175194343))) (node (node (lf 11476787339) (lf 138551552344092) (lf 11476787339) (lf 11476787339)) (node (lf 1482805) (lf 927847081589604380) (lf 1482805) (lf 1482805)) (node (lf 729171) (lf 129757338665068) (lf 729171) (lf 729171)) (node (lf 17114783987) (lf 882808893406216248) (lf 17114783987) (lf 17114783987))) (node (node (lf 82814444134824463330082835) (lf 878307492936286266) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 138001394393259) (lf 9298113863140357341214) (lf 138001394393259) (lf 138001394393259)) (node (lf 16980353237) (lf 747685508469276684) (lf 16980353237) (lf 16980353237)) (lf 2089153)) (node (node (lf 2080612379) (lf 8855193839290336739344) (lf 2080612379) (lf 2080612379)) (node (lf 125908377215173) (lf 12482871354) (lf 125908377215173) (lf 125908377215173)) (node (lf 15638257831) (lf 6789203541226405904404) (lf 15638257831) (lf 15638257831)) (lf 3162419))) (node (node (node (lf 11208302727) (lf 3277173) (lf 11208302727) (lf 11208302727)) (node (lf 57728185999369) (lf 7600923333064909127704) (lf 57728185999369) (lf 57728185999369)) (node (lf 62128917192783) (lf 8265096213702441074752) (lf 62128917192783) (lf 62128917192783)) (node (lf 1657386792527921232) (lf 882808892198256678) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 79174300680324) (lf 1135014319085289502) (lf 79174300680324) (lf 79174300680324)) (node (lf 134702859460787) (lf 1144027563506122780) (lf 134702859460787) (lf 134702859460787)) (node (lf 1777815) (lf 15839518828) (lf 1777815) (lf 1777815)) (node (lf 8523833451) (lf 1071984267280367720) (lf 8523833451) (lf 8523833451))) (node (node (lf 83418980840616371656237060) (lf 1008913531800387648) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 105565801365684) (lf 8265042157312772997160) (lf 105565801365684) (lf 105565801365684)) (node (lf 15101304993) (lf 101164465455116) (lf 15101304993) (lf 15101304993)) (lf 3252619)) (node (node (lf 1302559) (lf 139647641436176) (lf 1302559) (lf 1302559)) (node (lf 8486430125394151096454) (lf 113263120072776) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15638257865) (lf 1044925284241702948) (lf 15638257865) (lf 15638257865)) (lf 3408193))) (node (node (node (lf 79791760605864921497911300) (lf 3408255) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1053944578863022218) (lf 9298239960631389061144) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 123709085573265) (lf 9298167929425630068808) (lf 123709085573265) (lf 123709085573265)) (node (lf 9224480056519836713138) (lf 134152364916786) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10671497359) (lf 878307492533633076) (lf 10671497359) (lf 10671497359)) (node (lf 9002857884217955877012) (lf 105563719991326) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 15101272277) (lf 78074452492296) (lf 15101272277) (lf 15101272277)) (lf 208915598835820)) (node (node (lf 1677910023) (lf 1080980471888609364) (lf 1677910023) (lf 1677910023)) (node (lf 17114341567) (lf 138550545711156) (lf 17114341567) (lf 17114341567)) (node (lf 1925315) (lf 9003074034455920082956) (lf 1925315) (lf 1925315)) (lf 3408145)) (node (node (lf 123705863954585) (lf 1080943082922934288) (lf 123705863954585) (lf 123705863954585)) (node (lf 128107668906181) (lf 139651802185806) (lf 128107668906181) (lf 128107668906181)) (node (lf 16040960235) (lf 15973220462) (lf 16040960235) (lf 16040960235)) (lf 3244363)))) (node (node (node (node (lf 1335443) (lf 3539291) (lf 1335443) (lf 1335443)) (node (lf 1466531) (lf 8855148807692109463576) (lf 1466531) (lf 1466531)) (node (lf 44535388872717) (lf 1135009369000869946) (lf 44535388872717) (lf 44535388872717)) (node (lf 131957302051044) (lf 93469494558756) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 7379454313395251101828) (lf 1134996726496591896) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 130854635749518) (lf 13422362652) (lf 130854635749518) (lf 130854635749518)) (node (lf 12544308436063486623764) (lf 14966423564) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 16443547829) (lf 130855843250256) (lf 16443547829) (lf 16443547829))) (node (node (lf 114908697059465) (lf 15033983072) (lf 114908697059465) (lf 114908697059465)) (node (lf 12416524441) (lf 9298023791147809767454) (lf 12416524441) (lf 12416524441)) (node (lf 1827019) (lf 8707691939896383438856) (lf 1827019) (lf 1827019)) (lf 14093884494345342271550)) (node (node (lf 101715631349909) (lf 79169937702928) (lf 101715631349909) (lf 101715631349909)) (node (lf 614467) (lf 1135006070465986612) (lf 614467) (lf 614467)) (node (lf 16443547845) (lf 91269397528596) (lf 16443547845) (lf 16443547845)) (lf 3359007))) (node (node (node (lf 11074117765) (lf 3260777) (lf 11074117765) (lf 11074117765)) (node (lf 15503515783) (lf 113259898847256) (lf 15503515783) (lf 15503515783)) (node (lf 8191291231262545068174) (lf 9298059838636526469184) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16040911055) (lf 936852087592583204) (lf 16040911055) (lf 16040911055))) (node (node (lf 7453250302387237781643) (lf 810737553727979550) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 29140480991253) (lf 109956263641116) (lf 29140480991253) (lf 29140480991253)) (node (lf 680007) (lf 122608164306980) (lf 680007) (lf 680007)) (node (lf 2007273) (lf 9003074058645175894072) (lf 2007273) (lf 2007273))) (node (node (lf 12013723795) (lf 1135009371618508858) (lf 12013723795) (lf 12013723795)) (node (lf 102816351084699) (lf 102265856147496) (lf 102816351084699) (lf 102816351084699)) (node (lf 1040479) (lf 936836692819181580) (lf 1040479) (lf 1040479)) (lf 2072801)) (node (node (lf 3959676955) (lf 6862999522521609830416) (lf 3959676955) (lf 3959676955)) (node (lf 1026930679425286276) (lf 131953878499386) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 15503777959) (lf 8707691946493453205524) (lf 15503777959) (lf 15503777959)) (lf 3178809))) (node (node (node (lf 11208417415) (lf 3449251) (lf 11208417415) (lf 11208417415)) (node (lf 128104447402121) (lf 9371810764144247308312) (lf 128104447402121) (lf 128104447402121)) (node (lf 62127843418185) (lf 8855446067257749012544) (lf 62127843418185) (lf 62127843418185)) (node (lf 16175194345) (lf 12617859114) (lf 16175194345) (lf 16175194345))) (node (node (lf 1171471) (lf 837761900606865448) (lf 1171471) (lf 1171471)) (node (lf 103916265447589) (lf 1144030862041055260) (lf 103916265447589) (lf 103916265447589)) (node (lf 2023647) (lf 1062972119552196658) (lf 2023647) (lf 2023647)) (lf 16980599019)) (node (node (lf 99516071190661) (lf 1144019869408149568) (lf 99516071190661) (lf 99516071190661)) (node (lf 138551351550132) (lf 1134999473396219944) (lf 138551351550132) (lf 138551351550132)) (node (lf 942183) (lf 127552744914956) (lf 942183) (lf 942183)) (lf 3326211)) (node (node (lf 10551960982613777367054) (lf 7379562399781945344016) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 44535120437257) (lf 138551887888456) (lf 44535120437257) (lf 44535120437257)) (node (lf 15638241481) (lf 828753601639153702) (lf 15638241481) (lf 15638241481)) (lf 3522881))) (node (node (node (lf 84122371432583) (lf 107212047613968) (lf 84122371432583) (lf 84122371432583)) (node (lf 7315169293) (lf 864777994168942620) (lf 7315169293) (lf 7315169293)) (node (lf 132506252353681) (lf 1080987063388209228) (lf 132506252353681) (lf 132506252353681)) (node (lf 64329148440629) (lf 114361557975096) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 10671480967) (lf 1144021519816441908) (lf 10671480967) (lf 10671480967)) (node (lf 35737953542169) (lf 116558836432926) (lf 35737953542169) (lf 35737953542169)) (node (lf 15101272265) (lf 1062937482117349384) (lf 15101272265) (lf 15101272265)) (lf 16980549869)) (node (node (lf 10671562903) (lf 1144037463741677664) (lf 10671562903) (lf 10671562903)) (node (lf 17114325151) (lf 8264979113515059462196) (lf 17114325151) (lf 17114325151)) (node (lf 1597603) (lf 114358739402766) (lf 1597603) (lf 1597603)) (lf 3522833)) (node (node (lf 106113677861009) (lf 8855446040869469945872) (lf 106113677861009) (lf 106113677861009)) (node (lf 8560226109437932765320) (lf 139652204838996) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16846282987) (lf 1062947379332612146) (lf 16846282987) (lf 16846282987)) (lf 3490125))))) (node (node (node (node (node (lf 1138821) (lf 3539279) (lf 1138821) (lf 1138821)) (node (lf 1008894837821472912) (lf 10200776728) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 5302231115) (lf 139654083887216) (lf 5302231115) (lf 5302231115)) (node (lf 9224444023324234301610) (lf 1098979474886524984) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 110512261111943) (lf 107212048007184) (lf 110512261111943) (lf 110512261111943)) (node (lf 16040419495) (lf 11274616860) (lf 16040419495) (lf 16040419495)) (node (lf 1080987069898621072) (lf 9371954909019137376334) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 13724936101522781798452) (lf 12752224318) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 44531361898509) (lf 13423370312) (lf 44531361898509) (lf 44531361898509)) (node (lf 1405154423310975000) (lf 7084387480700872769566) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 1777817) (lf 93467615510536) (lf 1777817) (lf 1777817)) (lf 16980353213)) (node (node (lf 1253401) (lf 1144052856904466556) (lf 1253401) (lf 1253401)) (node (lf 175926223028280) (lf 864790089602433076) (lf 175926223028280) (lf 175926223028280)) (node (lf 7852630117) (lf 10738630676) (lf 7852630117) (lf 7852630117)) (lf 3293461))) (node (node (node (lf 1409359877) (lf 3473761) (lf 1409359877) (lf 1409359877)) (node (lf 125906229436549) (lf 98966247473176) (lf 125906229436549) (lf 125906229436549)) (node (lf 12249124497688531386380) (lf 9371873833230728282170) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 69826572574827) (lf 107763145932836) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 1006739467) (lf 1597468) (lf 1006739467) (lf 1006739467)) (node (lf 102816485367955) (lf 16107044892) (lf 102816485367955) (lf 102816485367955)) (node (lf 134705007206549) (lf 1062965520469164052) (lf 134705007206549) (lf 134705007206549)) (node (lf 2023543) (lf 134156257230956) (lf 2023543) (lf 2023543))) (node (node (lf 114909770817673) (lf 16912449571) (lf 114909770817673) (lf 114909770817673)) (node (lf 11585104751532957843482) (lf 1080950779504328734) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1728667) (lf 1071960074534895624) (lf 1728667) (lf 1728667)) (lf 9408965512754617893054)) (node (node (lf 6789122479188201341064) (lf 9297870661063897497616) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 46734412161093) (lf 9298113875234985246772) (lf 46734412161093) (lf 46734412161093)) (node (lf 7047274567) (lf 101165002326036) (lf 7047274567) (lf 7047274567)) (lf 3227941))) (node (node (node (lf 7231862348606289805445) (lf 3375473) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 57727112241189) (lf 139648178307096) (lf 57727112241189) (lf 57727112241189)) (node (lf 44535523156041) (lf 1135012667535753280) (lf 44535523156041) (lf 44535523156041)) (node (lf 62129856946257) (lf 97867675353126) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 1946296333) (lf 864780749256523806) (lf 1946296333) (lf 1946296333)) (node (lf 64325255864341) (lf 116553870311452) (lf 64325255864341) (lf 64325255864341)) (node (lf 581655) (lf 14161428530) (lf 581655) (lf 581655)) (node (lf 1108019664322756792) (lf 936856487249707076) (lf 1108019664322756792) (lf 1108019664322756792))) (node (node (lf 29139004497941) (lf 900827140743299136) (lf 29139004497941) (lf 29139004497941)) (node (lf 9224227824150619963546) (lf 123156577386536) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1826975) (lf 6789140486433576091660) (lf 1826975) (lf 1826975)) (lf 1974497)) (node (node (lf 12550627467) (lf 109960827043856) (lf 12550627467) (lf 12550627467)) (node (lf 6912860231) (lf 113262583201856) (lf 6912860231) (lf 6912860231)) (node (lf 13282160193960349040712) (lf 1062952876085444628) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3506491))) (node (node (node (lf 13745036271621) (lf 3416479) (lf 13745036271621) (lf 13745036271621)) (node (lf 1044936279962468516) (lf 1134990677303197720) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 62128917192777) (lf 927851479636213832) (lf 62128917192777) (lf 62128917192777)) (node (lf 16175145169) (lf 8707691958588081111082) (lf 16175145169) (lf 16175145169))) (node (node (lf 9961593097067841052678) (lf 1144006675268616232) (lf 9961593097067841052678) (lf 9961593097067841052678)) (node (lf 134702859460773) (lf 92369580261406) (lf 134702859460773) (lf 134702859460773)) (node (lf 9076798002143725928598) (lf 134155385405556) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 16846315707)) (node (node (lf 954846693886673028) (lf 1144024267454660680) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 69823216705567) (lf 105565196386356) (lf 69823216705567) (lf 69823216705567)) (node (lf 1876163) (lf 1044938477039058956) (lf 1876163) (lf 1876163)) (lf 3293449)) (node (node (lf 8191075032088930599054) (lf 9298023783451228373008) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 99135754527527676485877768) (lf 16107044940) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 132506789159081) (lf 11946688562) (lf 132506789159081) (lf 132506789159081)) (lf 3260741)))) (node (node (node (node (lf 1138823) (lf 3490133) (lf 1138823) (lf 1138823)) (node (lf 303139) (lf 6641539518842936737816) (lf 303139) (lf 303139)) (node (lf 15772278987) (lf 8265006138411358617658) (lf 15772278987) (lf 15772278987)) (node (lf 68727060930637) (lf 129754989854828) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 92919001325701) (lf 13087473688) (lf 92919001325701) (lf 92919001325701)) (node (lf 12819161231) (lf 837768490630152220) (lf 12819161231) (lf 12819161231)) (node (lf 1728707) (lf 9371954912317672259668) (lf 1728707) (lf 1728707)) (node (lf 16980549875) (lf 15839232108) (lf 16980549875) (lf 16980549875))) (node (node (lf 10035389073414974177288) (lf 14227767331) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 12953526453) (lf 9297996769550045495326) (lf 12953526453) (lf 12953526453)) (node (lf 1007643) (lf 107761266884616) (lf 1007643) (lf 1007643)) (lf 9335178535360133824700)) (node (node (lf 10330573011789929414664) (lf 7084234350616960499728) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 12953575585) (lf 8855301945472603127860) (lf 12953575585) (lf 12953575585)) (node (lf 15906709733) (lf 1062937482922655764) (lf 15906709733) (lf 15906709733)) (lf 3522841))) (node (node (node (lf 4630683653) (lf 3162467) (lf 4630683653) (lf 4630683653)) (node (lf 8412526037914533249156) (lf 8855247886883911794712) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 100949364644900102929465414) (lf 9298239979323086733370) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 69826438291535) (lf 134151425392676) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 11476770955) (lf 13086851100) (lf 11476770955) (lf 11476770955)) (node (lf 1089970077883973778) (lf 1135009369000722460) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 9003002018649834406036) (lf 1826976) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 2023667) (lf 9002839868166017318962) (lf 2023667) (lf 2023667))) (node (node (lf 936836693155233928) (lf 17046683715) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 105016045559979) (lf 9298086841542593069086) (lf 105016045559979) (lf 105016045559979)) (node (lf 9224371956932425629850) (lf 846758103201513484) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 17114833089)) (node (node (lf 7969822190145161576584) (lf 7084306408210998558736) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 97926681079912863791333380) (lf 9372080995515052818484) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16040927463) (lf 129752305074196) (lf 16040927463) (lf 16040927463)) (lf 3326247))) (node (node (node (lf 2617368583) (lf 3506545) (lf 2617368583) (lf 2617368583)) (node (lf 31338833158153) (lf 9297996766251510611992) (lf 31338833158153) (lf 31338833158153)) (node (lf 53331750412361) (lf 8855365002464456196160) (lf 53331750412361) (lf 53331750412361)) (node (lf 1657386792662171752) (lf 127554489745446) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 81000833945388945089052676) (lf 1080953531370700830) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 101716973740181) (lf 139646433067036) (lf 101716973740181) (lf 101716973740181)) (node (lf 1827033) (lf 14966833214) (lf 1827033) (lf 1827033)) (node (lf 8389615723) (lf 1062963873886077008) (lf 8389615723) (lf 8389615723))) (node (node (lf 46732801122309) (lf 927847087293972544) (lf 46732801122309) (lf 46732801122309)) (node (lf 139101174472891) (lf 8264979106917989695528) (lf 139101174472891) (lf 139101174472891)) (node (lf 193520556818520) (lf 93467883945996) (lf 193520556818520) (lf 193520556818520)) (lf 3162371)) (node (node (lf 156132597514252) (lf 123154966773776) (lf 156132597514252) (lf 156132597514252)) (node (lf 13490512007) (lf 138551351017536) (lf 13490512007) (lf 13490512007)) (node (lf 13282160193960348811304) (lf 801730904363253796) (lf 13282160193960348811304) (lf 13282160193960348811304)) (lf 3309887))) (node (node (node (lf 40134926016521) (lf 3539325) (lf 40134926016521) (lf 40134926016521)) (node (lf 1400875) (lf 8855446045267516456984) (lf 1400875) (lf 1400875)) (node (lf 123709085573321) (lf 8855365006862502707272) (lf 123709085573321) (lf 123709085573321)) (node (lf 16443662515) (lf 127555295051826) (lf 16443662515) (lf 16443662515))) (node (node (lf 87420906365063) (lf 12080144436) (lf 87420906365063) (lf 87420906365063)) (node (lf 9002857885867424759972) (lf 7084360459103108497438) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 6510288969) (lf 76974940848136) (lf 6510288969) (lf 6510288969)) (lf 1711436586065756268)) (node (node (lf 1237015) (lf 138551552344140) (lf 1237015) (lf 1237015)) (node (lf 12953575611) (lf 116560312827956) (lf 12953575611) (lf 12953575611)) (node (lf 1892547) (lf 7674728317161321299980) (lf 1892547) (lf 1892547)) (lf 3162383)) (node (node (lf 8191210140077751713934) (lf 8855337954478412857360) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 128106595147913) (lf 123159127523406) (lf 128106595147913) (lf 128106595147913)) (node (lf 7315742795) (lf 13959954512) (lf 7315742795) (lf 7315742795)) (lf 3408201)))) (node (node (node (node (lf 1204363) (lf 3359067) (lf 1204363) (lf 1204363)) (node (lf 1351843) (lf 711652309108768792) (lf 1351843) (lf 1351843)) (node (lf 42336231399437) (lf 8265042167208377647162) (lf 42336231399437) (lf 42336231399437)) (node (lf 139104396091621) (lf 1062977066146562152) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 110512261177481) (lf 954870333587488792) (lf 110512261177481) (lf 110512261177481)) (node (lf 130854635782310) (lf 1144013269854748700) (lf 130854635782310) (lf 130854635782310)) (node (lf 64327135043605) (lf 9298240000213807661152) (lf 64327135043605) (lf 64327135043605)) (node (lf 16980549845) (lf 134153572876356) (lf 16980549845) (lf 16980549845))) (node (node (lf 79724190736521) (lf 15033172003) (lf 79724190736521) (lf 79724190736521)) (node (lf 106115288604825) (lf 7600923336363444011038) (lf 106115288604825) (lf 106115288604825)) (node (lf 1810635) (lf 134149546344456) (lf 1810635) (lf 1810635)) (lf 14093884496544902529118)) (node (node (lf 88520954929301) (lf 9371630615761105649680) (lf 88520954929301) (lf 88520954929301)) (node (lf 869299194305118368) (lf 927840484519936052) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 16443613413) (lf 6789140490831622602772) (lf 16443613413) (lf 16443613413)) (lf 3473693))) (node (node (node (lf 11074084997) (lf 3309923) (lf 11074084997) (lf 11074084997)) (node (lf 10847144904496058220550) (lf 105563317338136) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 131405532717199) (lf 7600959383852160712768) (lf 131405532717199) (lf 131405532717199)) (node (lf 16175194319) (lf 846777896021721124) (lf 16175194319) (lf 16175194319))) (node (node (lf 13624270987) (lf 139651063988252) (lf 13624270987) (lf 13624270987)) (node (lf 31339638579237) (lf 954868679756480540) (lf 31339638579237) (lf 31339638579237)) (node (lf 729159) (lf 14161313828) (lf 729159) (lf 729159)) (node (lf 17114783975) (lf 1044938479991849016) (lf 17114783975) (lf 17114783975))) (node (node (lf 10134659219) (lf 107214866579514) (lf 10134659219) (lf 10134659219)) (node (lf 105015911276715) (lf 9372080983420424912926) (lf 105015911276715) (lf 105015911276715)) (node (lf 138553499295956) (lf 10738565132) (lf 138553499295956) (lf 138553499295956)) (lf 17114734817)) (node (node (lf 1946378259) (lf 9297915697060171284496) (lf 1946378259) (lf 1946378259)) (node (lf 117111478853765) (lf 113262180548666) (lf 117111478853765) (lf 117111478853765)) (node (lf 16040911047) (lf 846774596413046804) (lf 16040911047) (lf 16040911047)) (lf 3195187))) (node (node (node (lf 13355786375) (lf 3309941) (lf 13355786375) (lf 13355786375)) (node (lf 101716168335525) (lf 7822284261949826400280) (lf 101716168335525) (lf 101716168335525)) (node (lf 53331750412305) (lf 8855392024062220468288) (lf 53331750412305) (lf 53331750412305)) (node (lf 132507192107241) (lf 1044938478783889446) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 9664831626) (lf 1144021518340046878) (lf 9664831626) (lf 9664831626)) (node (lf 99517816152213) (lf 1008922871206674460) (lf 99517816152213) (lf 99517816152213)) (node (lf 1728711) (lf 16376291444) (lf 1728711) (lf 1728711)) (node (lf 8523833403) (lf 1071986466303623276) (lf 8523833403) (lf 8523833403))) (node (node (lf 99516071190675) (lf 1080969474624847936) (lf 99516071190675) (lf 99516071190675)) (node (lf 1135012671898730676) (lf 8855337967672552390696) (lf 1135012671898730676) (lf 1135012671898730676)) (node (lf 15101206689) (lf 12617613324) (lf 15101206689) (lf 15101206689)) (lf 3260675)) (node (node (lf 10551960965571011592206) (lf 8855274904083629555728) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1646665) (lf 116561655005256) (lf 1646665) (lf 1646665)) (node (lf 15638257833) (lf 1062939682751217700) (lf 15638257833) (lf 15638257833)) (lf 3440961))) (node (node (node (lf 79791760605869319544422404) (lf 3473791) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 2885984269) (lf 9372026936926361485336) (lf 2885984269) (lf 2885984269)) (node (lf 132505178595473) (lf 9372081006510169096264) (lf 132505178595473) (lf 132505178595473)) (node (lf 2007157) (lf 12617973816) (lf 2007157) (lf 2007157))) (node (node (lf 113810124972175) (lf 98966985867316) (lf 113810124972175) (lf 113810124972175)) (node (lf 9002857885867424645268) (lf 109961766567966) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 14564368585) (lf 81372987424776) (lf 14564368585) (lf 14564368585)) (lf 16980599021)) (node (node (lf 2080563219) (lf 1144030866671910996) (lf 2080563219) (lf 2080563219)) (node (lf 12819325087) (lf 139650057355316) (lf 12819325087) (lf 12819325087)) (node (lf 1925283) (lf 10738581518) (lf 1925283) (lf 1925283)) (lf 3440913)) (node (node (lf 106113677910161) (lf 8265069165716397735952) (lf 106113677910161) (lf 106113677910161)) (node (lf 128106595131529) (lf 123159530176596) (lf 128106595131529) (lf 128106595131529)) (node (lf 16846266603) (lf 16375873652) (lf 16846266603) (lf 16846266603)) (lf 3375437)))) (node (node (node (node (lf 1597587) (lf 3318163) (lf 1597587) (lf 1597587)) (node (lf 1351717) (lf 9297870665461944008728) (lf 1351717) (lf 1351717)) (node (lf 59928820162573) (lf 1144016568389828666) (lf 59928820162573) (lf 59928820162573)) (node (lf 138554573168874) (lf 6789167521225479897124) (lf 138554573168874) (lf 138554573168874))) (node (node (lf 7379454317793297612932) (lf 1135014318682636312) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 1466419) (lf 622620) (lf 1466419) (lf 1466419)) (node (lf 12544308434414017740820) (lf 950357387305697292) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 16443416757) (lf 129757942218856) (lf 16443416757) (lf 16443416757))) (node (node (lf 114909770817679) (lf 16107044899) (lf 114909770817679) (lf 114909770817679)) (node (lf 864792845361676440) (lf 9371810767442782191646) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 2056415) (lf 855787292420718600) (lf 2056415) (lf 2056415)) (lf 17114816759)) (node (node (lf 119307817394325) (lf 1143993478645252112) (lf 119307817394325) (lf 119307817394325)) (node (lf 1614019) (lf 1144013269854945332) (lf 1614019) (lf 1614019)) (node (lf 16443547813) (lf 93468420816916) (lf 16443547813) (lf 16443547813)) (lf 3408159))) (node (node (node (lf 13221601413) (lf 3309929) (lf 13221601413) (lf 13221601413)) (node (lf 1035920284480454790) (lf 116558433779736) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 8781650092566125297806) (lf 9371846814931498893376) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 17114718415) (lf 1044938478649671716) (lf 17114718415) (lf 17114718415))) (node (node (lf 1155085) (lf 878300893987373086) (lf 1155085) (lf 1155085)) (node (lf 64324987412517) (lf 954873077803057180) (lf 64324987412517) (lf 64324987412517)) (node (lf 974931) (lf 1062972118612672548) (lf 974931) (lf 974931)) (node (lf 2007225) (lf 882809993186279486) (lf 2007225) (lf 2007225))) (node (node (lf 12013756563) (lf 1135014320964337722) (lf 12013756563) (lf 12013756563)) (node (lf 138001260109995) (lf 105564391079976) (lf 138001260109995) (lf 138001260109995)) (node (lf 778271) (lf 1044923083876270092) (lf 778271) (lf 778271)) (lf 2072769)) (node (node (lf 10671579283) (lf 7084360451406527102992) (lf 10671579283) (lf 10671579283)) (node (lf 8412670170696942895236) (lf 138550948364346) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 9076870068535266164902) (lf 9002839851673342902292) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3211577))) (node (node (node (lf 13356032135) (lf 3187075) (lf 13356032135) (lf 13356032135)) (node (lf 101716168319113) (lf 9371846792941266337816) (lf 101716168319113) (lf 101716168319113)) (node (lf 44535388905489) (lf 9371954901322555981888) (lf 44535388905489) (lf 44535388905489)) (node (lf 16175194321) (lf 107763548586026) (lf 16175194321) (lf 16175194321))) (node (node (lf 43432789811215) (lf 1008898686447255592) (lf 43432789811215) (lf 43432789811215)) (node (lf 103916265447573) (lf 1080987063388209180) (lf 103916265447573) (lf 103916265447573)) (node (lf 1826967) (lf 1099000916571226162) (lf 1826967) (lf 1826967)) (lf 16980598971)) (node (node (lf 117108257235077) (lf 1144021520621748288) (lf 117108257235077) (lf 117108257235077)) (node (lf 1564735) (lf 8855446054063609479208) (lf 1564735) (lf 1564735)) (node (lf 106994141370981130044981282) (lf 129751768203276) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3514795)) (node (node (lf 88521357615255) (lf 864770298393133072) (lf 88521357615255) (lf 88521357615255)) (node (lf 57729259970569) (lf 139651399532616) (lf 57729259970569) (lf 57729259970569)) (node (lf 15638241449) (lf 1044926383753330726) (lf 15638241449) (lf 15638241449)) (lf 3547567))) (node (node (node (lf 92918464454791) (lf 9663963152) (lf 92918464454791) (lf 92918464454791)) (node (lf 164929563033612) (lf 86866519113756) (lf 164929563033612) (lf 164929563033612)) (node (lf 1080987069898670280) (lf 1144052852273938508) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 68727329300565) (lf 127555697705016) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 13892837519) (lf 12483584058) (lf 13892837519) (lf 13892837519)) (node (lf 31339638497305) (lf 123155906297886) (lf 31339638497305) (lf 31339638497305)) (node (lf 1843417) (lf 90169080578056) (lf 1843417) (lf 1843417)) (lf 16980549853)) (node (node (lf 10268893319) (lf 1135039058432458864) (lf 10268893319) (lf 10268893319)) (node (lf 1144019871287689374) (lf 8855274923874838855732) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 8929278100447367282850) (lf 134149948997646) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3391763)) (node (node (lf 123705863905425) (lf 9298239956233342550032) (lf 123705863905425) (lf 123705863905425)) (node (lf 8560262138234951729288) (lf 131956428636256) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16040943819) (lf 1098976176351641650) (lf 16040943819) (lf 16040943819)) (lf 3359055))))))
set_option maxRecDepth 524288 in
private def p30961 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x12ae1da84aa8f6b123429a86a30f6941060a181b303993ffe34b8ffea02f13b480b5011891a14d4808503f82fa151c0f881e7035e06ac074903e9ddf393c12a8eeea07f055c80f4829905220ac3ed8388a07b05240e64f718a7e3dc281dc48d202140e608281ce9edf0d840b983831ede3e4a81bcf950fa940d60a3900920673f2c0c84eed8a7a3bb27cec53d1f3940c60b1815b004140be0dd9008a05b14d4387502b8192072a814c15d0041405629c86cb2029409e3cc882b10d93bb677681d8a04b13ec0d550238a32146c1a24f6d9eda0e12810c14303993f6606e8fd89e130254784501f811201f401047c590ce1f12409c8731026132a257c4fb095d1f763ef87dca03b21dc401c84d10053b8e771901b8a1a073a80cc06d0325405e0a48190a02b1c647d2854ea027151c1bd8ee6a0230584257454b89de119c2a5500f8b6a17aa806cedd0041402e23b8440a013051c0e65007898e063a7bfc59504553d960da86cb06ce07347b28f7ea00b07347b28870a003151c800500389de11a42a6500186e23b9a7ffc535095d3f0607a820c8f3b1f4c3ed887310561e744148fc103b13d562468f549ffb3e7c0b9882d03b21e8e3ef87a29ff7380470882c51ba53fe62788f9f1fef06447fac8250f1b21743c64ff38d661abc2bf4ff190e63dfa432c86710ca1bca7f7c7db105620a42a74f719ee207627b6cf6d10e13fb62a383771dcd3f3e29e8fce9fd7151c7f4c3771ec53ec67d8879c9fcf1b8c370857e9fcb00ec0b2801701b13f8e24886e10ce93c862468f209fc31514372837b0e4d3f7e07b843c9fbb12342574fdb8b1e186a7ecc0bf02513f5e24684aa9fab20ac4144fd38bea195c7ae4fd182760aaa7e7c4f11f52153a7e6c1bb03993f2e7b9878a9ed306d40b98f6903b13f260b98f929f8f0d7c1c243cf8306028e1e784e68143028400280a29f8b1e744398fc38fa60e127e0c4bb0a9d3efe348869b1f7b18e431d857e9f7701b41f24fb98d261a742bf4fb782923df62448f7c9f6b1b443784fb38a0e06aa7d7c53d1f5d3ec643988209eff14f47bf4faf8a9e20844398f7f8f3a21c47bf4f998a7a3e627d6c1c101d2079a7d5cee51f530e0c7d3c82910561f6a7d2c8211f4721cc4384fa184e615fa7c0c3651f013e7e278854e9f3b1c6443888730fa60e0a7cdc3650a7e3e667b58f8310ca12e443388230a9d3e5e1e584009f2b219c4324f938a7e0d840de81d89f2321a4405849c9f1f208c7724f8d901e20ac43686f09013202443387ee9f171bc47c4cf011dc93de6283831b1ef1202e42e880a9f0f1224274849d1f0b17447724f838a7a1b2c7b5871910ca219c43a4f818a7a1b2c7b5886510ce1e7c43a8f7f83b2132438c4f7d893a3dee405885d0f2a07327bcc1f302fa06aa7bbc6f10a9e3c0678088648d2b1a3c34a857e8f4320ac3d04f759e0607327b9c8670f253dc61c18f6f8f3a3db643987d29ed71b2c3784f69839a3d9e3ce8f6590e61e427b1c17d1dcd104e0e384130a5d187e2a0861e8f53104477b45bd80ea1ea442f87628b7716f42dd84e680bf08642de805e9ec315cc2bb813f05613d7e01d80d89ebb163c30e4f5b87020d627acc21b015e09d206dc0b90a5d035e06b800701b53d5e10e813b05b63c7a7aac531095d3d4e28185e90d8d3d4676e80d88fd3207c3f44f4f879a10027a6c13b007605927a5c3cf00413d261cd849707613d1e1b08aea9db7087476d4f4589ee139a02fc05f047d17fe02185fe8ed7071c0e2802086070c0c3d4475190c21daa181c7510f7a0c0a3a7c74f00053d0e0e283449e83166c30d4f3f90a6218441d4f3d8736162c24b83b29e77085c02082e504611ed627b84ae8f1f217c3da47618ec21e3a3adc75b10ad0f061cf83c09e73017c2734f378fce215642188549e6b04cc33682150fc21d443da82a29e67085c01e82289e63217c3d44f2f842e01142d0822e9e5b0e8402d84390b6e0f52795c5f70bf214ba794c6bd04d53c9e10b866f0b3e08c400482ae9e4b0e7c02285a107793c8e1cf80450b420efa790c4f9096108ce10882328f0f05443adc75b0f0d1ede43087b68edb1db43f2c8590fc93c7e33782b09067085c02285a104591e9e42c87a68eab181405d82748c471d54419855e8c3f14c427a8558846b187c2b18622809f084c02782349c7f21cc3ce4dc59c7e0b246e244038096100a78ec0bb0a5d3c6e2a084fd08f2156278cc5431df138a6716841b1c510fd61fa83ed09cd3c5e73f864b1d013c562fe86409e271ba4373857e9e233bac0f78f0f83820082201c5a9046d0ff620184d107f917fe1cf84a90b3a0f022fec5ff0bfa14ba786c40f0a5e17f42214f0b8a0a06b2784c505035d174641185cf90ce20222adc5d10ab6173a783c49b0396202c42e87949e0b072c2a68f038f263c0643388229dff101c21248058a8a139c38f852e8ebf1d7c4024efd862205840d644c38992130c38c4efb8a8211bc77cc3cb08813bde1e58ef58a8211bc21e4ef38dbe1c3a778c28d068d3bbe6818d0b0496344a776c7190f4220ac43c41b183760c920d3c1b109aa069a1a1c333017209d21a0c3430a5a0d02775c181037e07ba774c46501920442773c1c303d13b4e32486471da53b9629c84e90a9d3b8e23184249dc314e42318edf89e2152a76ec0ad016214ba76dc13b055d) (ReplayFast.packedGroup 6 0x7ba87cc42721ef1fec3cb40a38bd2177c1de405980b2028a82ac67720a943d67b987f90396143421250f380760342878c50b086943be2878718a1db09c41a350eb9dba0352874c1c303dd439e00b8164a11719dc84544378bfa10dc20a50e5879610f2871c3c5086120562e488151075438601c83baa1bf165c30d50dd812e179c098812f07fa00fc86dc0ab01b1436607c843ea1af03e409750d582e606d40eb50d38a9e06d4868c8211c7e075a7b3cf6703ad433e04b85030bd24282866c5cf2197208c2a7480d874e126c21187fb1019432624d85cf218f208c2a64809874e202424d475f885e19343af884ea18b060401050c38d961c62860c52b088542fe82786f0a17b03d409450bb8c1e194285cc5030bd23cd41ff50b790d21bc285ac5c10d8d42ce2ce83bca163143421845d18a9a174424e50af83020502856c6bf1fb942ae1af81eea1531d6440b50a38b260ef284ec4f71fb942661908358a0db02bc06c500b8e9e1e02801c60104e93fe602285a104613fbe203842e9ed317a42008f3589c21b1a788cfd71fba058c1de4f0d8846142c3794f0780860ef2782c79103993bf628681cc8d5b18ac217455f8d5a157a439cff51f3d219e01a80390959015e02b84e690c314647eb485f828612c242ec0410961216e376909c90b314ec851485389f64262426c2fd20d9211629c8ff8908714e47f748418a7e3da23cec5390f3920de15d8f34906b151c788483189123c1a417c5391e0920ae2a18f0c903f150c80547df8a72400a1e7c547079d100e12684028e3713ec77e41db8a7e076a151c21505450a8610a82a0854b085415243af87360eba1d8c39b07610ece1cd83b2886314ec218449d8912127224cc4890931127e244849e8aa314e42a847198a7a1c620ebc53f03ad077629f81dc8e2f14f438d44358a7a1c5a219c53b086910be29d842e844314ec219420f841e08823e4c7df0f911fd641587f48ef720ac3bd479990561e623f9c82b0fe51d4e42c8752902b218440a481d90c2214a3f1c8610fc51e0e43087828ff721343fd47b3909a1eca3bcc84d0ef1132e42e84ca8ebb219c3ae413590ce04d23fcc8670ff11ec643387b08eff21cc3bf47c390e61f0a3e8c7d11089206e3e888408fd71f443f54767903e1d9a356c8430d591f0642187c08f0b210c3c2481990be20623a7c85f0e9d1f2e42f87ca8edf217c3b746ad90b61ab22afc8350abd2066417855e902f20dc2af48159062157a288c81d0a211fd640d85108eff205c288475d90321442265c815099510363fa840c826b1dfc09a40038eba000a3abc75700051d4e3a98002846f084411b454b8a72152a0ecc53f03b1429e278854d8a72153283fc01705613f8e0be81e88e3b14f438e44ab8a6a12aa77cc50520fd11c62388ef89fa308747e84f3d805e3cf278fc21d1e3d3c9e16c8f268463085c118422f842e08ba1dcc39f07710efe1cf83be8ceb124433a434384360d0a0a0c493028108ae10b822a845b085c1164229842e08a211fc219047d15662a085588967123425944ad891a12b2258c48d096110561d1841487770e7c1dd43bd873e0ef221ec54308790f561d083d484eb086c13a443f8a8610fa21dc543087511062a184408887150c22147278a8a1c9a158c21d05610ace10e82b2855f087415742ab843a0aaa156c21d055907b62a381ec83cf151c0f34ee78a8e3b9a0f4c54703d107ae2a381ea8d6b1ad47f1475584361d52775c5471dd5429628185e30d8d07be2a381eea147075c2868430a1430f2c23984009dbf183c20384228d4313c429c81931fea3b7a255c48d0d4212aa84fc5430796139a84ec7110d961d3437885e30cee1b1a84dc2c7059238da84cc1ab035e056480f4fad8a8e3eb284bc49719ad3e463418f909efb1a0c7be509590da1ff641587fc9f2312247c85093836a0732848c6250c993dde29c8f769f231bc40a68f90901320241f14f9f8a723e7a074c0e901de0082809c17d2025153e29c854e9ec715040fa8f62a11f14fc0b981d8a11b05247e65067889e419a7bfc2171efd422e0a18fdca1131b7436d857ea10f146c296870e8fe321743f850859fea0632841c4b91f3942064168fcd0f371f7c3cd507f82fa07c404a81a89df318dc77c487190e614f443887188f7321643dc507d8dae41ee0dd83671f5f3ebc25d84b91dd941e60f8907782fa151c07a812f03ce01f404481bf1e1d41d60f8817d0a8e03dc23b81e70a5618dc21f4fdf8a8e0f2c2398fdea0e3151c8385073874e0fa2808c4fb202141c61be81e88fdb06543f64ef98a8e03fc77c449b8912126a837c54706be03d40f6506d828e41ae8258388a0d33dcc3ea5067878a0f9a832c1ff1e35418e0a18fff89f23ffa830c21705dd417e0a681cca0a70bbc82982f09efb05347be47598006207c3ac505d836a3ff629f8ffca0231a8c808505b82e60642257c48d0a6a12ba82cc3650705415e04a847b025d4156244814309391e4e41188670f26073a829c041045941467b98774901f03e477b47ff9056203a3bec7df0ef91dde3c68776832b21cc3ff418d832a12ec0c64fe98a8207d47f4504f8a1e0732826c2c10399412e0c890498f1a1f5a7ffc48d1ffd411e22b8539080e41143b9877910e621343ff8827086212dc2a6504581921134088484b909a212a821c0c903a5)) (q (ReplayFast.packedGroup 6 0xb5666683810a42147c2a084df0a8e133c16a82e705d2050435e925b19920d2c105820924ae086c0d68093011209c492c527d8126082293dc56b0c3949e61a8837ea4ef101c3659228a4eb0c549315273833a0822938c11b249549be1058121035949b62da823ea4d701540288298a4d32c641d38b12a4b7496c2a2854724cf2bd45e883671761499602a823ea4c715042a38208a4c3012403a525f89de30e292dc54724b649761b2836315e5496e2a2854717820d84582525991b6008292bc54109be151c2678209041601f40d64a25823606b24dcc361167923a62a284df099e26e451288e9203e06b283dc6d120f549560259254846f012c11b52558b5a08da929c1b5039549460d68208a49f13a42a6524d8f261542925c5410a8e082a924c5cb19a7206c3d74cc999a63322923c2c31c81334e6698251197149161298d0a8edb00b41d7876d019d0fce1f98f24a3630dcc8d85243878a113c21851b183ee46c2920c1fd072d48fe33782aea47b00cc91dc117015548d691a8c6b089e31ea91cc2c305723882633c46118cd48de225845118d1319e22a846718cd48d6224845b18dd48ce2fa8618a46313e429a86971fad48be277844f0a9948b609c80b3004148ae277854c9f6312dc263854d1f620762914c4550c5621e421a84b9098a153488a842e90f321dc43c88031faa10bc25b854ca44f13ec044815f0351489627784672329488e6ab8e2504fa3a3a910c5df0d8d487e36381ad07ef00e42c983f7077948762fd921b8b36187290cc03d01b1485e8f78826a403138426983ff07f2049c2414d03a402094c1238d02a403480467f521585ee04ec1595213848e3892908c01b001a0362907c0370b3608b22e8c4e90ba148363be882ca41707cc0f4520981920452903c59f0455481654c9203819a031c4e443438eaa18041a1852ea403093470d5033a2de40ba757c1cf20a2044271ac4f1206536e672c8e7104f238826dac01702d536566da8db91c6a0b1c6ca4db9858a0b0c6dc4db59d5e36d41648e30a3ff166c11551fd807605aa8fdc0cd03a126464c8846308da29924c8c99308c226428fcc4610a9947de01f80aa9dc7208c3fc8f731dc547d610c821704d147ce02084b2a3e3010402284aca3df212c3284b9d8c22184c5ce51038f3e032488151ed90ee200c35651e79fae479c7ee51eb8386081a8f4cfdd1fae04ec8f3c04302c9479628c851b068d478e23d85e70801478623d8f24a3bf032422f810ea3bb3bac8ed81ef106a14ac1e9843ca3b7138c0c1843d23b3104401051d7888210fc271852b03dd17e62fc8414a3ab00ec01f84ac81d3471407451d38b1e09a2074c0e91e1f47140f681eb03063c3a078c0eb01e200828e8c08b00fe00828e7cff904d1473637780cb227546be0fb91aea18f1fe486351cb86e2070c1a251c9838607aa8e3c4d509c60ffa079c3d301e610f28cec097233947160df818103d1470e3418f86a15f06fc85751c186e207aa8dfc173108945de0629176a37b1d9c41f50dd88f643728ddc8231f3d40ce0a39033205d46e62038220a36f406c21351b58dbe0d128d9c1c5055d43160c190c48d5b117420383c50d5946c607a81eaa35f0dcc8d6c0f503d946ae1b981eca35311e404b84fd0801469630791a4a34f03240e751a58da21bca8d1c5730c391fd63fa886c9f1b3e3424e51a18dc61c9a8cfc6150de546762f3847b07f9466e7128e5d04ee355a8ccc2791d1d465e0208fa58b3e08c22d9c71d1f4a15322d8c5b30b62139a66cccd91c2146568c1854ca327166c11851919fee3b828c7c3a70935339e7ea854c99b337ec15f8dd2997b339c65e82bf19b146362368550a317210c1c15169a2d20fe28c4c1471089461e0dd81cea30b1e3480b518390e220820b6cf731f1d05a60b6800902d146060a48844a2ff4454219517d8a06178c1fc516ba2d63b928bdc007013545e63bf8790901b13ac406517781920304001c3af0fd6000a311c03d01a1021e0438020881b188c206517581fe110a8b9c6cb1f2145c67e6916f9e063e7a8b6c1491f3e45ae4118f73212545a601c83c0a2cf0e8c29751658d063ed28b1c5c10ca5458627281eea2bf06f41b386d71f5d45762cd85e1807a08c22ecc5d90bc215fa8adc63f0539205e40b87e9075d45663728344a217037c8858220a2af09cc1a3515581be075a8a9c005047d45462cc83bc90130534404514f836a07628a6c3d509cd452e3c88e3f032a444688881d687d3125c1f447c9864a1f244375149a126451e781854ea28b3f542a74d7981be35e28a1c6e50e4d45061e5843aa27f43d4411513d904642fe7b98f95217d44ee2858426a27321b489bcfd50aa144d6041817f223544ce203877ea2631abc33a512f807e0eea896c4e5035544ae1e28feea25313a422d83a721914336866849ca24f07bc892c0fb01fa00823dfc6df06a21c3a3c1c7830f7d17be2f7877ea2470c74890c093034d447e26884e3035944762ef857ea237141c18e81aca23316841e0511789ca06ba88ac803104d444e0be81aea223131c218510f88923fba886c3a507fd442e28681d6a2130f2c24151078c4a1c9a882c5f50c39440e7b981caa1eb032487a51018c4a10d287fc03f0779407631b843a81ab10bc80e8434815702ac06a50fd8fe20f92803c3e907ce125c80350fb81ba) (ReplayFast.packedGroup 6 0x4bfe2268430a5fb4bd42144f5589ea3d5227ec4fd079611bc1fd4f4b87423d2a97dcf950de93eee22f8fbaa2d311bc1e584fd22d23e5a3b2c5990b1e0fe23a8c7510ec930a61d38c28a5f318dc33452f788ca032c3098426a5eb0e9433b911ca5e711d430f4f8d82963e32978c6cb0da23052947c407251d4bbe1b28c028b7b084402585bca5db0e0c7b892eb8faa143c43252e988963fba973c4731e31317e04b8400985b101c0ca877f097a3fba607cc5f181e0d946164c5f86c20d9c62f52e59c6e3aac15e8dba8f931f247da52e3813209aa970cfa30e394b7e02291188eef1ddc08950d7808208ba195c6130ca9085623990d68427084c10a832aa5bb01048c95215a42a0bba96dcfd119b11bae2b185650dd54b6609d82b0a5af15a42bb861ca5ab184c0658d5ea34715948d152d38bf609d2968c23b0afd428e1f890a2a59f166c11752cd88ea1052965d2c92502385a75dd2c91c09347675d8e3904a63472964cd8f031633f2963c5970b3212ca962c4490a994b0e79783fca583167c11750d988ee18dc86c4f458a860f2c7a252bf8b42178295ecbdd00da274a95dcbb300da270a95ccf011f694ade18583968d43018435052b58c2a032c21352b38892313a958c921124a0082884c3ff22120ff2957c1d701ba110a919c3cb1449468691991a10c3117f629785fd255d3c762a286e51e3a0d1a957c63f082947367ca87f90c2a4732956c21705d927be22d89eea557219c0d452a990961f6292ec36117813c5e92e8f1716214a9e81b83849f2f13f42378f969d8338242ab8ec0a27744ec37940878bb213f423783cb07f2100401c8086a54b183c37a52a39bd6155c74552a184ea158c118529f8742123c273529d8c2619420a0c2a702814a6e7178ea704f2399272fce9504f6397a0a0c17b028144b6269912ca53319848ae826ca52f11dc86b52959d123a4c24b8da89e2f0d8478b529388020fec2c983c0a5230144019809c93ef1194230844b13ed4a3e244875c80f7229c452802080f30584947400180f2000403d528f86224482946c8c111860082945c3611385234e46988d500414a261bb91c8a50f03e4872c47321c94a161b18aaaa4af03e431f8440a48f11d42ac84d109aa10f429581e69e2f0d8c5824e7d9e2e39f27c5c6831f1548d66339234a46f115491b524584a24912245c2c7248d04d624581349f0306d47c052198a8a495a905c17d2415465e0579218a19313a4864500182fa400246fc4f511bd45ae1759196895713dc25546b585521ad285dc14d22d51f1e36583651f5d1e8619287c70f8a1e8443a90baa3b33f140ed43d3888210fc1e991d8a4fb152c233882710961952800c1f320013d162468f44a4f3113c1e2842ea4eb38fc29f86d11f2606f4260877e886f14bc05b8436a4e33df42878f90a4df070c0f3526383e205f40d78fad203d496e2039242a4af123c1d085070d62139a928c6d7245145f68be896f0c262602925c0930bd53e363418f8c99cf339c436517d8c2a18444b6511d89ea14c47eb4dbf87460e8423a80f90879221e06688869b3736546df82b71b3542ee0de8fb786ce1c647cdc4c903b1340e03586a086730ce4297496b9cb609e47404963888a33244b0c9610892116c4b1496192d6113c4b04cd5873e0e8404a850507f5333e6818d131c5609147274cc9873e0e848be4cc38f26493a657c4f90959328e8538f03205d32766c482bf1b0928960768411087923a623290ba91bf14c425648bb8bae447231ac4ed1f6d18ce30886508c0f02642f4826c8a431d2430d451d807e13762cc83c0880718d4319857e85ab0b5c1a242d3843a086c1a440bd999a22ec05e838105a6100c46f42d387020b541a885410a8a1d3445d80bd0a3e147426e84cf11d21b1c32e85db0ba632bc931852105a600ec33a921101b2006405786070afd23a61c088bb017a100e174852111d100c6018820e8423084420148e9a4c632ba473c21b04ea15d401048e580160362471c59511c300f411645218a82137c2a384cf24de06aa16ac38124b649e466740bd817a328c64e8caf117602f41c0854109be151c2678521199a333c16a88df19aa09f465c82e511ca238a46fc4dd0a8a150426787050e9a198436345218a42147c46f88e724e2238492848e78a82137c2a384cf05ca0824472ca250415238616b88e091c70e0493148e18a8a151c1bf828906910a9633682a491bf327465c827719460a2466140bd817a22ee657838124e902f626e84cf199a492c05e8cc905ce1b1a05ec0dd195e495c666924b070215042a38209030e082c081927d0a42147426e84df099e4a14196832f06a202f4363867705d206b40a088e711be23847cd88bb1172407a470c8e511c6407a46fc8e111be407a473c54511ce23a2942c38109ba133c1ac87010d8d49f626e84cf0d8e0b9c13685410a8e49f410552838a8a150492cc5e50e99492e1c08caf24ae333406e924b24b24a0493c832d0d7a0bca940c595250149e62a3854507020dfa92cc5410a8e4962925c5450a82151c925812b0cce49e43a652518a82137c2a384cf24a14a06131927f806e08b292cc19b0411495e1c08ccf199a495c1a8925aa4af333c16a80dd070213742a28541099e1d3436386670bca19742ed8ccd070215042a3820b04120d64095819b011208b417983310535))) (q (q (ReplayFast.packedGroup 6 0x376615e82c11bb1017602f823f00ba139a720ceb11b3239041608e329d633ac46db82bf1b913ac616482bd1d61509633682a2a84747dc91e83faa8430d94420501989e64062a0fc17d035e498c08ec11d283b06fc0f34fd19b163f446fc538f8c1e1b2c3568865100144460ca8e3f036a444287bcf55223a050c1d290f703a5491e23a92468eb705fc0f880ef03cd1a2e09984970cda05443ad868a876705449c783b2a837506c884848685b70b6c76d541b8a0613fc24341c982720722a0cc62b21e143460da90d10aa13d9e9be84bb1ecd494e10b8219062e09927b3c1b51ece494aa0bcf7310461542a0ac1f91e35504e23180cb28234fb4906d20d022108de798878f046e1574151540f90da3f54927540d8a0e0c6c0d781ab00a200d4916540b806e50262ca822ea80f124c246816aa35705f40f991aaa55713ec0af92aaa80b19bc156540382fa46baa00c17d1f5a079c09781bf203d435e17590d6a7ff0124012810500e94ff62c28211075e1f8c3d553fb88ae154278ec37b03861b942a28f1c9de3070c3728ef11fc10b5617282d4a07713ec81d53f98c0609d29fbceb11c820adc75c4c6f88ae31ba9dac6cb06ca06d47e2838509924ed2878c1951f4643c29a2cf731f2a4d129fac79110c64d167e68fb502864d129f9ccaf0d49365e6cb82c11c754fc62dd914ca7df051c42053ed88c6154289bd137109d44ce29d9132a7d704e40b253e98bd202647cb50f18866088426290f0a7cf3e7c9f2c82d0fba4f8e1b18384a48f03dc92381f90a2e146c21e93e189c6079a9efc45727064ec29eec009000e0cc413a857305614f6e1ef83aea7b30c5481fd03f037e498a9ebc82923194f5625c8f82a7a7052442053d1837a0d840ed41dd86ca0772957c16f09c64aba0eecfa31c7e0772608cc150c5630429c1c1951c7e4e0a9e7c823279b3e549c653cb85fa3dba78bd25d1e2d491e0fc9246a52313a424e449989d2126262fc47b18bd463e275918e822f045c948500789e6401a8edc18123b52026275880898df11b42348c6ea5734ae42a753c985b219bc35251018786131488084429f6f06f47d18e3f0dae3eda9e3c3650c561c729e2c36517f94f0e31f93bca217037c22b90b10aa20d7c41087271c7e0654312910a8f771eec41653c18bb61b1a7f8c3651fe107760ed81dd0a1e130a858c4570aa242c4410537f85fa2f3a42cc45701be13bc3ef83c510424dfc0ca8858a77f18949dec37922854eee22a8632a77311542a853b785f242d29dac8710fa51c7671f8fa30e2e1c742878f9aa7670be436353b1904215429d7c595275b010411853ab847609aa9d4c5fb0c351ace37386e911763c4c35986c6a74f1b2c37953a58926124415753a3909618ca807c59504b6403a9bdc8510d0d313e315862d123e42a261dd37b189e30ea9bdc46726f54e8645d826c90b7140c42d539f8bc60ff2858c1951c7e037c0ee81db098e42c29cec63f176d4e6e2368fa70a99495e2399256a70f0c449c340e181c218bc8545233a4da0a728b3c473246542462e09090891f123c8b35399833609aa970d2e110414e5e4ee8457186d4ab695689dd08da30ea9cac469089e2782956c46908ce2792785c21d255902160428f0aa7271844368854f27233c04379538f8f0a1f9a9c6c6d127171844379538988da115c5f8538781323c2a9c0c0610359442e9c0910aa70b1f8c41d510b88ae442a9c1c0df22164e062638432a223101c06f9110a6ff38fc410854ca1fb113c87e922e989f119c627537da28e494a9bdc455186d403626c817f20194ace23092b2a22f134c88b50ed8ed643b4010537982f6055c0d453778c562ad29bac14909394dce0a49092a69b02fc9a65371801600740b2536f829244a29b6cfdd096613dc792536b88ce118461a4c4f889e313a9b4cf9d26974d2c1c1536782764d96020816aa6c71f741c4536184fa37ca9afc79d07094d7655183a7153d4d6e2d083be8fa31f443d750b3895a42cc7ee5359878a48ac4108195221d4d5e0208228a6ab1f541c4414182ae05029a9c36515554d468108fdca69f06d40e7534d825204c406e844508614d2e3ea8f73209d49761b2925ca6931e741c15347836a3dc29a2c6771ea9495e1e5925695bb2a5c0a58adca687087410d8340a05b1a8c81653418cca1efa99fc1431f9903ae075812ea5274a4c784533d878a111c1f2533b8b32165c7eb53398286424a99bc03b02cd4cd61d3845d1c25317e27084d30bce317a999c615263e4cc681386f2a65f19dc258532da2de461a949c4e325254cae07881289cb7355413d8e5aa653022c0945327870a41a40e74c2982e6291256dcadb15820e9c5664c19983230a460e4141838a0502992c1cd264741a41c253218c2637ca428c81910a14c7e06681cea63b0a7c192478782661e1a97dd2fb10451eee3ee83848f0f1e1c3dd52f5818e073a377c42325ea1bba7e2cfc503b14c6e30780c908ca4c660e7913b8f2e1e6c3fd886f227544ae223912aa1ef101c87b8424a62f1b4495386f0a62b11e430f50fda1fa2092989c361177d4c4630a80cb22754c3e2858422a297037c203914b039d44361e1910ca61b032487c91a6a6170d845b24b7f86c22dfa984c40725fd3c7678e852e877316641dc4f1d8dca3c74983c347260b181420a5303889a3bfa980d0950851) (ReplayFast.packedGroup 6 0x1f74a3c947ba7c62ef2a3cce1317fe1544416877d062a141c0be947313a22484492814121d20374892815d035a0184089547392422494a399477a7b22c02a3ad19117794f6628393d8a8e7434c7098bff01da301ca38c365225f43bc1c24e13a1a603b46038aa7124224942808e1313a207fc2ac8533180a0c54a2d903f160244bc05f812d026202240784e1397ce384c55381f51602434c0768c07019244bca11c73d180944be0da8365039e1e4471f8fa3229e132486148718f221a9c4384e13954e040c28085590c3e145c5fc8be70192384c5ed912f089a2fc477b83cb284634da897c0c90206035c69e4e1387ae0e9c22f8d3d225e384a869cbcd1ece43463a58bfe9ecf3d9c5e690d31ee63e54a388507063607f455390d101da301c39f8c050d961bcc0e781cd1ed609f40a18677034e44b436392811b9951c68698f73154e434480581cea81b023c0d653398d3e40ea869c82321a62744a358550a1a707f4411854f0aa213bc2228bdb012a04ba868caa7036a06ec580900117793d9e5538bcd01da301c7b38bbd1242249483e8b0102fa07cc1b9940d24153d9e5e6933913a20374553900116020c6c28380c7154e3d9c0a190d10a9e434c416816f0efa06b4030946b021d434655384bb28d64342a37c14320554ce6a3880dd28de154455381b50a0e0c6c0fe8821104638fc7b981d702de4ce40d55471888a51c45ed844f01f22fc2a38c1fd12422494282809506363c240d384e302f60fec02180f0a8df03d4580506f82fa07c47d68921124a3be45ed906f203e04740df81e701ee2fc42278deea0df3be45ed84ef03e205f40d382f920de462a08ec17d03e23eb408e901ea2ff06ec0e7851581922f9a076c73317fe14545de946f01da05f41bd90e901ba3f7c4e8917f289551be0768fdf28db2744a35c46317cd512e9068550a2ff03b428a8bbd1fbe402a84fc38902260be49c0500ba0e2274228ac515201541c60638aa68a2b2a9c0dd873317fe14e4076817d0da21ac4283851520e220844118f731f2a461c7e686f31f6a050c33b8fdd17f212243bf841917cd41c62a785511dca13bc5fc8bdb091a427ca368bf08a2b1ccc5ff80ed02fa151428a851b09ce45fc4e881f120e145fe1e1851b0a320df439381ef0c4a037421c8bf1271245fc9fd4eaf954e031c757514b836a0324226914a81db03b43998bfe81db1cd43588aa7160206d45e680ed028651ac1af944b228618fc5f881cd1ee6208c2a8946d88922f9aa35c143154e51a60da9463839a1e447b98e3f1046453c25d854e81db03b4805c729180903b65e686b1154e2c040da8921124a03b42748f7d1dca2dcc4108823104a06547b98f950fe20734805835f2896450c312863b0c7218fc28383151f722fc436385c1226217745ed83c524f2113ca15c50b07c6442624b86f0a0172f340edc7bb1dc903b65e68aa70d622c040da80ed13a24d7c1af944b22861b9488440eda8562fe427d8aa7036a1e741c182f903b61e7c71f8f731042073c2a78551017e13bc2228bdb012a2f9c88f81ad025611241fd817f02f62fc41db80ed2561076e55381b50f3a0e0c17c8bf909f6061c491891f229e076c0b784bb02ee05e42a781ad1046024c7b98b49039a073c17d802b014e402c0a8542b954e06d41af944b228618fc5f88be708921544553942b104512760c7849d00da19dc7a98bdaa32303d49445109a21618fc5f84ee1a1722d223bdc77b0fb5340e17c8d0328c517fe5ff8be713a23b84412878d09e2050c8c8818f05f20184036806b17b62d242818f530bd217fc884546780da2f6aa32c54f03862ef48408aa6a8c72f3418c8b48a8c3140c20050d78b3e435a9edc58527b5517e0e186e506f60d1aa2ec37d01fe1c9c294852d0886138c0f75259a4b21b1aa2dc17b02ae50c2842d0850a9d036e3aa85fb01b609d2a2cc26d04d6088c11c90ec9f533ea47cf545782863d52a2ac21d04360d2aa29c49105615146211864507c5513e01981a8a89b34dc0828cf8a8970d845de40738fd61da4039476d87be1db2a24c17f00ad4e0e9c18dcc9c3b09ec70e53839bc609dc69b500d8432086c14c4f7182f640322fec5450e4217f276bc365036a1b2c7ce8ed389923dc2768c4f9077d3b3e7688ed31d9a19147674ed19da23b543258ed6a33338948cc8e5ca13700241594eb99d7236ea755ceab05760b147194eab9c6e0afc7554eb9a1363ae2961c47b0bc64b0c667501388b24e0a7efc1f12025148e7ef8523213d44c62bf8f130d260aa48985447804e160c1ef849707624e142e641a5834a066427351c183f64702a22c17d03ea49ba8dbc0c9274e21b43cc87fd236d510e0ca8fa31fde51062628434a87f0e546f5543da81a07b23d0c6d7037a0d9c3d041b18da206c2421c8430709451625c914490a30bf44288688a87721d438c54398cee3daaa1bcfb502860a7c33b82f2a86b0bec1c447c98da21f22a19c31d1ea550c618a8fb2a85f43c441050ef8fa6210c3ce8fa3097243baa16cfb7104145868b08726a8573dcc98f542986ca1c747e150fd89de0f1487e50b390ce42ca7e0c4490a9a44cc410481783d23f040f7439b8736205aa13c36f04e94b1e96384b31fba13dc87f4f379b1a38441638e008d1b162c346441b88360f741d7468d892e3d2479b868c9d63125c7a48f370d11)) (q (ReplayFast.packedGroup 6 0x340c1d2849b10222f9c3cd9042905f01345218fc717f213b4553814901da03744e88923123e493c864882d0b161df47f880c7105d40a68bb900b836e0732681c04d1a06290a417c10f105e019c0368063036e06e40014ff1954e013452189d11f8e2fe492788231ee605248214fc781da03747e380ff17fe27445f8938909062f9c0268a43154e429c416877d10461fe441081950192101c75792ff24b6043c1d283c317b6018427b83fa9f8f19dc88e8f5502860e940768aa713a2402c0e98f6301fe2fc2709c15b224903b633b80ed1c263eee4e88fbb177a3f1c7f5c74b17993f1e88e8f5500860e9427a8fc70f221e547b98f631f461fc43ea8bf117ce3ec439e8c050da21ccc60383630e2e430c1c186250d4e0be422090a30d8d3f1e553933f1ea93eee7aa8143154e27447dd85158a2a074a7ddc1c3223a3d5402183a50a6212342a389d1124224943c887950f2e3e8c3f887fb1ec62fc45f38fbb088a0ddc8ee4fbb954e03240268a43084a142c202852f1dee1b945ed8c0709e601b488083e49f63013452183c307962f6c2798fba9ec71e5c3fd8aa717ce3abe06493029c2703b45fc89d10e66301c39e8c050d962a9c0268a4302922f9c06487c783a61e6c437919e893b14f424481bb211a1b5c8bc40ed93a22ffc0768bf91c2627445ff946b0f8e2ef4553804d14860524278854d104a1e3441185cf179a0834937816f09ca405c17c8301093a2d22709d46b17f21f1c5de8aa7009a290c0a490c9074a13c42a688250f1a19dc1b890e902de405c0c782f91a070184036806b1dc22f6a3e3caa7009a290c2ffc14909e242042a640ed97fe2744a3580ed177a2f9c12ecaa7009a290c278854d10463dcc0dd91a681db03b45e6825d0e6a301a12ec0ed179a0dc4874818304b9170e29a852e84bb2ffc5e684e509c605bc26a89d128d619dc0268a431a061b1c39f8c050d9609742e1843d009a290c24385ff07e212c22e1c04d0b86290a12ecbff13a251ac0268a4309e215344108fa3032a19dc5f8848304ba10d4262910f17cd09760268a430c4a0a74936825d1ea6519c68845c38a2e17fc7ee40ed97fe2744a35804d148613c42a688231ee60e0410680ed25122ef2076d17f154d013607690d30702170c026874c8e3b06d43e3404d809a170c60290d301da301c55381f51c250136026871d17f101360768c070b86301436590d3154e01345b98f910d0612e47c08f8316020d7c1b18f6317791c762e18c0521a603b46038aa70e3a384e9da8b008e3b2a9c0768c0721a601345b985c3180a1c741b193f5268a1f0c3ea81b107060ae415d8fcd204e3daa2e1c5c303b91c767f58bbc8b871c745fc8aa70b8627449188fff074a050c5f393ed08c644fa38ecaa70b8627440268b730dab3b940a688231ee61b4e06381d28b872a9c869804d16e603b4603873d17fe170c0f88b0106ca06d485d8bf91ffe050ca3145c3954e434c39e8bff01da301c283804d16e6170c580836521de42ec1c18bf905f20bec7ff8b490286024c84981af0f2205bc71f914e8b872a9c869873d17fe03b46039191177a06ec1b186d720de050c0e683e78f223dcc7d188230e3212e42a740a5838605f40f881e8809b2a9c86980a5177a03b460386d706c606ec0268bff0a02248449286d307ce30142e18b0102fa0c54a2d8fb3035e050c0ae8fcd224a1e440f387c31f4607041938717256209bc312926a8da701345ff85571c25170e8698aa701da4ed460343e7809a077639e8bfe823b1b2c99940a5828201345ff85011c26248449280a503fe0774580817d288a3eb408e80ef205206a20eed0d301da301c55393b52845029686980ed180e2a9c4e880a516020d940da8be701924c9c55340e1818e0442052c04d1fd22ffa026c0e1177a03b46038e13088a434c2a88821009a03740ee8b0101ea152407f80fd01f6029424240e181da301c709844521a62a9c2a88821009a03740ee8b0101ea27440dd8eae814b03b46038e13088a434c2a88821009a03740ee8b0102fa0504958815d01220392026caa721a603b46038fc713a202945de944f16020d940da804d0f8e3012052c0ed180e384c2228551104224844928fb728ed01368088bf91f8e27440768c0721a62a9c70984450aa2208c2e788211c7e248c48f8141289e2c040da8fb103ba3fc40ec871d009a1b54369816f02ee029409380e1028603962838315035903862748f8726fa126c01680a70b1603843a9877101c902960768c07154e06d48698e13088a15444108ff10da61b5427488250fe224844918925123e141c18a81af1e123ecc0308093203e2f6c0a18b49014a0f941f38f870b160eac2e190a8a89f05f40f8926ea16315243a64fc781da301c8698e13088a154441687dd28f63f1c580907182fa0ddc8744fc7820603b460390d3154e384c2228551104238fc2a4838103aa0d940da81d9041605bc25d8fc720e2050c0d58505090d41c655380c726f93f1e8698e13088a154441687dd05f20e1a709d0d3070203b46038aa7124224947098bff28e627447e38b0104160d940da907d21621f1c5de8bf1180a05048088bf91dca208471f81dd0e3a076406e862520e205bca35844107a634f4268815d289d3f1ea3989d11c262ffca3590d31c262ffc2a8882d0fba3f1c0768c0721a6384c5ff8551105a) (ReplayFast.packedGroup 6 0x14445ed83cb08e6140c1fd43ab87562f6c288d18f17cd0eae04d804d148605cc58080f7099205bc27884731e32519431281ef06be05c460387250a06148a0b8d2e11f3d000e0018bcd01871cfc101400387562f6c553804d148613c4405849b074a4a4433b8003202e063c17c830100c23b82001c04d14862a9c7cf88231ee613c4405849b000600b40e94003809a290c0ba81711046202c9488aa709e2126c2f8858b1246247c2888003075e1f84061874e8cd71ca410145118892208c7b98821032a01345218aa7098e05c40ba910f086202a428845f1880e2f9a1d5caa7009a290c22790a710463dcc77e804d14862a9c22790a710463dcc4108195078a13c4405849b07564a442c5927924861454054900b0a2102a605380a9031114462448aa70a72026c081804d1486248c48f87530ee214442f890a90cd62ffa2f8c5390be22ffe3bf81b501c5144627885390b56038c0b984ca840701345218aa7180a080c5fc814909da14445ff854f10463dcc2e78f95209e074c24d86f308422f9a3c4c7530ee2038a28ac04902ea063a288cfeb04062fe45f385110e66301c0268a43154e052404d94211602491c5f88407093a51d2288c555180a026c3a58bcd0a2207e43c44511954e301404d804d1486080c5fc84ff02923c6c2ac8bdb088a11d45f38bf1080e185440642038a2a301404d8511040607e45e6878996021e2468147a385fa40d23c4caa7009a290c76b942105fa1e245b945118a2a30143a58733179a301c04d8be70c3e11d45f884070d9614f4553804d1486313c25f8cf1177a464458081b506ca14443d1908e99e306ec3bf93f4989f1b2c29884f5013601345218aa7124224944e88b012322219c5de835f268a50ea4e8c173036a0d94776486781ea03a48ea8867025120be84a86f2900f1e5c3cd87fb10de1bcc37a850b25f914566028bff009a290c55384f10a9e208c7ca8f7317ce0ea698f850f233d03b62968816813703b4553804d1486201c5ff809b17f213b49ba86351016143c43486f12845026e28a8b73100e2ffc3a5804d0136111430f82050a6213d449089250d3e0ea47ee4807a8da026a3f7c80b0a1e42da28ac09b154e013452189d1028e0da45e68515009a290c7b988231f3e43421b4c14705fa0da43e5c1d31ee64d521b4c10b031b0e24824818c81370da45e6809b01da2a9c0268a4313a21cf43998c05180e3dac436886f0f321f743c98b730f121b4a3c9c2fd07111e2627f804d14862a9c0a1814917f214c434f8fdc87533eec0b18e1286d31d2c04dc09b17cd09760dd92f483af06d497a409b809a290c5538bff214e208c7b989d1013602860da91a6813701345218aa717fe429c41189d101923dcc0e9809b01da01345218aa717fe13c485388230b9e4dd45fc89d10286051c5b987b5239a301204dcb01009a290c4e88bdb090e01b404d80a100663442050cb010136008c0268a43154e2ffc4e88bdb00da121c0648d3d19e208340508035007200dc1c0825d048234c46b78d49177a051c1d4820f06e21e946b581cb8f960da204dc9d1154e0324243804d14862ffc853882d0efa2f6c03691df01360374490892501a6431469e820d04ba2ef41b890e8813727440268a4317b601b4007800701363442076caa7009a290c4e880ed160205cc0da81cb0f121e4c5ff90a71042208c71f8f732072075a3c9c9d1009a290c3c4806d17b601840e580ed160219dc5f38aa7036a013452180c90f262fe40a484ed106206241d2879109fa44445f84793954e03240da804d148605cc88e8f55074a050c87a902b0f3e1e5c7b181d70ff62fc406e8425080a3bda3c4c1cb154e03b458081b5009a290c0b9867713a21e245fc8be701921e4c88e8f55074a050c87a902b0f3e1fbc3c587971ec6075c0c787fb17e2037427984251f622f6c2028ef48f2727445538be70192072c0768b01036a01345218bff0f26429a3c4caa7036a01345218173029213b40c7878b1ee640ac5f341cb954e03b458081b5009a290c0b9867713a2072c4038bf9029213b40c787890f1638fc7b981d7020e0622403c9d101da1114026946b17fe13d429885590e9608120e5caa7036a01345218173021604240eb879f1ee606245fc946b17fe2f9ca378f54831305240e540ed8cee27440268a431f8e2fe40c4844501da0184033806d00d6018c0858bdb1692201c602868316e60c4c2818f68900f07740268a4309da2a9c0a48923123e118c8dd80039ee6173c0e5849b036e06e42c5800281db01345218fc717f213b407689d1100e301433f8679105e2ffc2a78c4f10453fc63588f529a071ccc603482f809a290c2768aa702921ccc6038c4f0f1620bc0c74c4f954e013452181491ee61452417c04d148605d40b884c90d96037455389230eea21d421a810d018a030407f8bf10c5e313a403c18913a21cf4a358bfe831327440768fc717f20624553804d1486052406e8aa7018e044c205d05103a506264178bff1fd627440268a4300c601b47e38bf909da2a9c0a486771246247c0c48d030f163dcc2e78ff10936162c814418993a20134521806d17b6018c0338061105e2ffc7e38bf909da2a9c0a480ed01ba248c48f84c702e206249b188071022126c1d2858b09fa2fc421884070816000a7f8c1d3154d340e0268a4309da2a9c0a4901705f2)))) (q (q (q (ReplayFast.packedGroup 6 0x10417282289ec73e7c0a3913c9eb7167c9e44f4985a20cc49504f3fa81e459279ec46d14853c6e9e688748fdb0f141d38407267a1fb42184ef782c2409277ac54f0972430a776d06120a53b861b98e1383ee151c07a9191236246bc6ef852703821354272805d0ad616e46f1c2750535377e0fb80f5232246c414a829d0382400a6e5c037013d35be10d821901ea0dcc14a4d6b82fa2f322f8c4550c5617c26a4c1f9232134c695486509a0705bc8744cf1828e0632404c3c51011334e1218e7e989f125c0e64c07a6ea07742c5937a980b0bf49a347818dae1e0232bc65727d92ffe06493ed1e06074a5f8c16109612f6e0be81f11fd9215e2a784bb1f2520f634f8f54903b026429147f58896183c36593a70c56510c43147e98fea46923e0c17d01ea079a3dbc60f08ca46da3c0cf6d0e2d030e3a380c28eef0bf40a5905a86130c2487081a68d1347c47d246879e724fc2337c1b50c69195e78191a685b719bc16d45c99bbe09446e5458985ce481a250cfcb031d106e7e5901687e700a49ed43bb802a007c0c2929e8613010c1dd42dd836a05cc81a42a580da1ddc80c42a38b1e195c30d423785765092013cbdb004e373203bc03f1ea1013e2c990fe804f013c6f68deb05ba168402288331e7608c45f38241056a0b446f48df71b0e379c2c3866d02660fcc6f782a31be2098c12d8cf91bb6062c013823700961d8c3c0807702a20f5c24a935a854704cc33685870482192c1528cf904b2376c2d485c905461edc41d42a58cda0f840c5855b107220ec41e878f103a1f04152868706120c843768f5a87e701142d08231056a20cc1208f2522320fcc0a983d7092a33e40818689031600043b3885685bb013c6f1827b17b637ac16e8dcc8767168c2e584a110710b7616e8ded257e34da027cde304f62f6c6f5804f0766373416e8d3717f237c21d9cbdb07663732039c049005216241ee841b021201ca345c00905610ece0278df10fd237ac6f1827b1a6e165479d80290b1200f42f08be7056a0b446f48d871bee379c0c5849702661a2c30a83b28fd3013c3f48cf9250237c23f4cbdb1b991f9e19082b28f5705ac0b2812389f63f5a027c04f07b60f7c6f1827b0c1234dc67c8def02462fc2027cdeb1bc609ec5ed804f1b9a34dc01e8f3317ce0ad41728df70fd2361a2aec24d10a9013e6f18bdb0aba00a4027470d90361732027c2410b1209ec6e68cf904b230146ed85a90e1a013a2aecdeb1bc609ec5ed87ab0aba16a46e68d371bb600f412b825917ce37a467c8df70fce0ad416382bb0bc2361c6f389238aca3b6a3d5c2411bd616246f1827b17b61eac6e68d37180a00f467c8be71bee511c2e68d8710760b945ff47ab84821eac6f1804f124620fc3b3824117b637346ed815304b2040c9308cf8924709042c485cc8f5716243d589230f5d30166e68d371aee00dc91d48558b520f7c014858927fa084430992488fd300bc2c48c050d1a3ac43f486110aba20fc2e347e78b1200a412a87e7075e185430986871e7e156a3f3c7e70fd2215441f86870c22156a602c02f1e9108de099823697ff1f8c01483df076212540b580171ebd2fe62ca85e097b709e46f142a582660a92563cbdb1a6d248e3f1881b075e184c2e546a58ae61a921e0c3c1158d1c3666985cc89433cc410843c1819627320a9c0d717e2378c69b82771bd637342cd8f3b1b0e00ac1e0870d046a188432185f51bea12846fb81531e4a20cc022911907ae179c1209193092a37c415a82d10b06168c6f385cb0cda20ec40e868882a737ac13b8dcd0b363cec6c3802b0e1a08d431084a11bee15cc6f684971246273406380cb1e7a1f9c3c2815304622e6400482c1055e379a0a9c2b505a2054c0998de6924709dc6e68deb0b363cec79044a18ae6190c173920717ce1a941208045006e179424a8ded19f237c42c283df07624e142ad43c19a6e09dc6e6859b1bd60f0438484a1106f15cc31043c18b363cec6c3892323260b4416e8de71bd220dc1e0909d1e4920de6fb8d871bda12cc41b49239bee248c0228ded092e273406380cb158d128679d82e717ce1a949f984a123e120de24b8837139a032c79e4bf197b6035c69b4be785ce3e925edcdf304f6378a5e6c0930a452ef6892883496e70bf48c44b49836a4d7a580c83309612a9e85981ac948706ec063924c8983130425f8eec898721d43cf86d709863e4a492c3632315248e02291f292430834105817d21d1247e0a48361108121ce86284e68fc30d943a7cfb71f851c960de8fc48a47141c29146a3812604a2335c407256917c6a17924e8a470c740d74511836a3f141c284c90fa61f547d18f73209e1c62101c0c7289507760a4849a8007000c0a18203154e013452181491ffe2fe2061c73d0405000e10181dd009a290c553854901862f342888bbd0cd6301c04d8b010386000c5b982fd23123f3c208c16f080b0d7c40b409b86ca4172001c20300062fe40618511177a48c41d28fff02c613e435185350f7e18245e680bd009a290c7cf88250f1a208c3fc86df091a13c404d8921124a14bc2028be722a2108c2248bf1219e10445a49031060202040c890a102de1ae41fa4511809a290c8b88aa6875707dc8c84003809a290c439804d1486000c4128f9e8007013452184f10136202c24d83a500062fc41d5818f00c2) (ReplayFast.packedGroup 6 0x101c43c9443086a208425c854c81bf1cec486888508ae15241cf83a10906227c376810101be232c468889b0e52225c92788d71192209c315850307f2212c8b14101913e23142a48483002a006c080890d110a115c2ba856f11d21ca43208d830c56235c46f897091d31524468896d11bf082c4a9489f918a1524241801500360404486888508ae10242ba85670c32227c85886b10dca237c6c088e922162342474c9851196183c46a48df88ae037c46588d111aa4ef4312913711d123162a48483002a006c080890d110a1cfc39a88c501be232c46888d724ee2352462c4571af9227e2b385750c3224dc49f88c51276037c3078d8081a722144868d51113e034c46f873f08ae261c4b789810c56248689b929c91bf35443a1892a916f248494440d3913e25dc48688850a9200342ba801b0ade034c46f84830c8222dc48484570a92032c69e8d73041a18ac02648b7801a006c06984570a9225c445b80c9208e34f406e83771241237e39d8d511255227e4bb8d51121a221422b8549073e0e8435887310e5220547f08483130225bc44f862509e2237c89b865312ca170428183f89aa32434442866b88ae154441187f90cd62422651c50307fd2616372910a878f0f1c1cd497d82864e024bbc409120125d64118f95271518ce89b863292d31b2c9c8495f838647024adc7991f99254e2268d78915707c40be88aa928f07c447ec17d1e1123e68b7908c91eb3f343cd886f1f69237e8fc9115225522ae1be91ac914307c48d6489788aa493c41287f110461fe427783c5080e0e9ca289358912b1b444ba47e98da214ec20387e89127101c223931f019a43e2444c8df22d64472392d1370ca5113e39f892a8813225c486840908ae003400f801b002a290c03d4409912a1c9448688f908122284444897d116e06ec22790a71946208c47e8f73039a0e7c0a181491c7625da227c44f08aa25a41f2898488131cd420445ff9b36365415d82bf1b2d102647c840912be225420488930e4a255448688ab0bfe251c2818f9f10463dcc7ca88f50e52256a47ac39f1f9a3ed40a181490cee12c44a945ff873e113c2ff90a7194613e441188f51ee61a7c6b548f9881223e44824cc990424b122ffc5ff12a523e666487110aea15bc3a48641110a0c842ba801b11f2335407a8de291f3003400f801b002a23e2664cd51199135ae99f84b09aa31c9448e8367037a3ff2664c895111d08fe11f829492f33aac9fb48f986e64a3244ac409120a2254469c749000523361618df891370e7c006801f00360054466923111a5225644b889510424ee448648958e4a225448e48978e4a247244ac90d0812241422a88951f4625cc315836721e20374006801f003600548d5928c912b102448287351261222e1b9920a8e4b10243a58904898319dc7da440988121c9439e892a88131c942048cd5121a1ccc36881bd0a7624c481284c08e4b1c9448e44098e4a102444a888b112e24743a3804c912f22643a3889a912b0d8c4bc893091171c94204890d0a7623e444c90031116225c0dd84890e7a225444f84070da21fa247cc72511f224724b1c1f11ad523e640a873d0a0e151c0be929f0d4e24c44958f1b21851c9647c800d003e006c00a872525191cae1b189728e4b243447c8cc90e4a0e7c8af8931243205bc7c98e3f10423b944b1855124621cac7fb47258da21c9466a8361037a3ebc4984cd5801a007c00d801525191c9690c816f001a007c00d8015251a0d843924cc98812223a47cc40911f225e640a888e92eb112489993b091f3102448688f9111e1b442a3850702fa4a7c4ba8979104125d6283854702fa4a7c3688ee512ea1e444bccfa312f125d6283900b245e151c0be929f0d4e0e7c7e6855127f6050c222897506c63e0c33b84b1122925d64448cd512d123e647c892a92c7243491789650aa2111422b845512c633544ff48f98812223c283854702fa4a7c353839f246224c448a86d706c6460c772481582fa4862261c39f12ea48c44c0440991f2102448644c186c6130c260875c87cb11ec6644193878a113c6a8819307ca161418088149fef11544ba49738dae18ac38b4409a0163fdc204901920564f9c4b95019873e25dc918898692e70e7c4b94409873224c436b853b211a1e4424481bb0efe10247b987d50f2a202c7d187c309da0d8c38b82130e320e0c31786a9180f0bf46034ff7a05240ac1cf9019122a2474498814306c63fdc7cc502b830e400c48a5029801a007c00d801500f61b44244853b037642343c8877f204b101c48449798d4e24c41b1871892e725e491889729fef19dc79048f991f21ccc8058149203123e647c891491f70c041c448f98d6215141c0839f246213e494f816f0e664094258900b0cee1a7c47d8fb51fee21b40a38fd51f3e23e247dc8fb26fe46244bc50258e66050c80cc00d003e006c00a891d22e201ea7fbc91d11e213c417e8ff70a9d402e006801f0036005403d5003873e003400f88df223a1a7c0b24feb8dbe123a7c6c4ed1f1938ee27c869f09612fc634f8bf0891f151c0e1848e97e313ec5f84d9b9b2a366c15c82bd1c753f2e131940a9efb13ac7be40a19ee602827e3c1b52206453a6b1c5250a3e139a6a8c4ef20cd351e6a38d5104f2358a7e1d20d0a993eee0e7810f036643ea7d8c5351fad3db609280d69ed3)) (q (ReplayFast.packedGroup 6 0x3dcc3ee877d10f527e637286d9177d261e37286d9177e14b44c286d9130e27b439181e893db05bc0be8a4505fa38d24c3c6d90e6630024c2c6d9155125de249945292e3024c136496f83761fa24b6cf9b218525961bb912692c31b5c1b1895387063e748a287da89bb09a4362826489af0c4c91044cd8bf63d721dcc48d09ae133426e83b90072100249bc1e5041124961308f7e92270524527490f891a124c9b2490d8b3e1b1a464c3df11911f4601d94068c631f4431845b58b6a165412d9153045924267478d5704f63972483ce5b1d0123a679290d71fad237e234846d18d5235e46b846508c227b246bc9eb08da31a2245ceb9091636641628dc8867730f41d38c5886730cec19c48d5a7221532466c1c322b11a361b290ee805f00bc34648cb86f63bc2464c02927f90ec627483b08d4707f435141dd89da07722fac8a11e910a8e2fa82a2918b13b49ba48a185a24f7244fcdbf00c9226e05d930490b71d2442d48978a7630b2443c09723c5221622a872490f73f340a1909e90d7118ca0847d78fae14342859331234d1f5e0648427261a1fec287886b0de51d5e7e2838509764e6a1a1c1bd26bd0ac60be922701d10aae01980aa84671624580422780820b8411440238722008c1b98dde8047008c119838b056209d42fd80d71bb637341218e8104fa3552011c2ab046609041a1837305621f5c13a8023006e089c2fd856b05a2090441987490fca09042c485eb07ae1d5c43d8887110a369c1248cf6910f3a141248d16910b19b444382491d02221473d48879a2a343c442c5871d6121ee73482491a111d5e7268d9d1c8e394c2c587568fcb1f947778e490fcb1f94685824d1cfd1f9612582491a25094612887e51c46092c71542519c3639241288e4e8fcb091c66947d78436471415888e7002a03f478742ab856a0aac7ff835a85570ad4155823304820d0c1c885ff07161c0415882750d4b158c3524785889227e2158c21b000e006c05a8f0e85570aac13a83730ae6471415842ab802e0aaa1a1c22b0452158c003827484670d0c14682330ee31cfc1ad4233856a08ca3abc66d1d610c0e2318a42846737d41c883811bb637a42d68303046518ce6fa8df30c8a37c2284c505012206a21a1c3730a8e07ac28d85270a5a0d0c14e44c3857a23321b8c37101ee47220bcc35f0e522fec3998bf70e6a2f2439880030d6205e45dc84c3228505e6551804d8376013457e815186c24d7a026c63302a227340dd804d17fa1b5c1b183e725e90136358872917f601343b88bed02ef18fca2e4151947e1f5c5fe81bb121e244c3f28afd06c21e741c185091042208c71f8f731f264f447e681cf02de05dc0bc80a7028600ac3ab878502a20bec5a287138126446a284c5510e2614223f2c7d711562ff23ebc911122a1b5c1b1907d15fa4f644b18b6f168a0bec8418924809b273407a8911122a1b443eb87e5147e05f41cc81f103ce3eb41be8aa3037e2ff480f804c8fcb1b443eb863317911f5e8d88aa303664ccc5f1471f86fa18fc07f945d0e3e45823b8c457148518ce7cf93e517fa1dc400186330f134f3c7cf47719f3e4f9438ac73117f91c4e2308be28cd718fc0be837d01fe51740f784e1218118ce3948bfa8a131cc400144cb8e522ff2261c6250c7e2fb4256c4550c6501365e484c3095a0132261c71d15fa1b2c26187d30faa1f6c7d18f951faa1bcc2a785510972191c21a44c382fa141c22781af035a07c40a189cd231a208c1c28f7306be0d8c0e68bb90a1a43a491480ff17d912b65e4871d15fa12b422787d30fb63e8c7ea8ef50a9e0d7c2778bd7073211c44e693fb17d912b65e4871d15fa05f428381af035a07c40a189cd17fe2f8a227c2f9071110b6270946088130c6c28381f322250f962748f908793031c44342eb9fae0bac25643b1829243321ccc17d1141088629a8fea83270374a09406988ae080a032c065121a003400f801b002a1d1c958806912621cf449587f5121105c60658d708203034c1c4406580ca2472069d1850fad01a6032873312390196069844f00ca01a4398893080d324244bb890d0892101c0ea81030a9224c435887291fc21b94312848f22fa4d6489b85370aa212544108823032a1fe47ca91b9221e108c21383c9014e00b407187710fca0ec42c2858b0c9a1bd4261406588122404069844f121224340808449038607540818549073221ec5ed83772362205c4478905114e05bc27885511042208c41281951ee61fc43c6822102e218ac317862d085a000c25f86a90e260f948998907036e06e40c9806500d21e220b8c66b02e1040608087150cd504061af81c308920e7c5ed80f5111e07bc45384f1214e05bc4108823104a06547b98221085a040428786cb207a24ac9188914885b14ec21684cb0a124c7a110c449080e496c11089070c560f940014879a1e24ec2335c449097213142a691151fdd113e4848409120219ac001844f0d62243439493bd0c4a24ac2248632889f000c4868cd5089e11242a88821120a4f1c498444f9262243493b844e8cd7003400f801b002a4a343a48731120a24c406983e5120e0d941f28961245620847d1866b0992430c39d892a8cd748ac4108e3f001a007c00d8015229e01ea2b7c25119fd037e277912b032a3322069c90d110a034c06f866b11aa25bc8a588b48203) (ReplayFast.packedGroup 6 0x36324f6ce011ba60b0c6c649b590da1e640e949b193da26d423089b093db11b42318b5a845f08bc79b8f1f001227b2117c04125b215941174ce788da339a6ddc343169536860fe8089034d02160bf80849b371b7c1a890ec9b2f0aa433a4d959cfe093c7154d8382423eca6c0c4ff0ab135e67bc8143191535ce1f38fcc9ad707cc0be943d1fc50d0e1a18ae69aa34694230913886870d0c5438b47167a41ec39a8b4c86872d1c59e8b3f06c20d0a69ec3bd09613466232860f1009343e18980972171342e97a8385040606cc68545ef8d9e17bc3794d0b81ba42aa67fc31d2236069c0be820a99b3208c9f64cd59c5a398c13b8d5e99a70e143e987db1f463f5477a4cc988ca03243078805234d322e8408ee498d73f446e882bf1c0d072609c81c906a205aa634cd4704f609f470f4c2d9dba3d7a5becb7d17432e8473a82b71c5d2e8616282bb1c412e6e6a982bb1ac12df67428e23057e39a25bcc311281906f60de836126912d0688e8f071ea927e60fa817d286123361bd88cc93db0b6496049b98ac249ea4adc24d12b5261663983a719151a3e347867492b700942de43f58b260fd476884e6912f009c6a08de504ee375a43dc4f909cd20bea0b81d2900b1434287882f084d1b8e0dd931a8dc3479c0b444f589ea479a2dbc21904360a5a1f2c73501d90f462308ce7234903b639887330dc6201428385b707a21b840dd80ed0d922f2c1f28bc9000631a4411855108c22f12402c0ed16ce03b451b80ed0e662f2c2db90330dc11e1e63491ba8e4705340a38a568e43001c87346e381da2d9a370c0ed0e6a1b945d845b781da1cd454d45b182962ada2cec5930b223f5a1e8c73507a110c68dd8f73205e2efa1e8c0ed0db22f3a191c1bb112e1e4481740ed8db203b45ba83d1064614b43918fe303ea07c4076871f08621cc428389bb16e22a342ce8823105a1df43ee8f7302fa14b40f780dd0376469c5cd846d10f516769fd918d174112a60dd8f7325e910c629683d10e3e0c8c0be872303de03747f181f503e203b43728a8f16fa26f45bc93fb08ae2084411882d032a3dcc3ee877d0a5a14a429285190a0e20141e1909f0862050c77e43d18dca03b4099872301da0f4457586e516ca0d0c5b843d18dca1b641c083570e423b1436487371d82000c32392a70de50c8e39986e501da0e042968b6516e22a345138f9f037620844118e3f1ee63f2481e8aeb16de0df440b84d518d104ce7a3930b15d900ae099802b0f0e5092076c6d90dca0e041ab80ed13d90b7680f81a882f31b1c7e5848a81db0b744c280ed0d921ccc1e8832301da1b244c282dd0e660f440a6817887a32a947c58aa2864701345fb417982f245948e1886d12b62a9216ec6b10db21b941c08357130a1b84156835f01da0b74371852d0a3213e41918fdd1fae1ccc1cf83d1095216c42ce817d03d20674363897911763cba2cec35f09f216c428c8fd7073e3f744dc85a119b206744bc44a98a323f741c0852d23ce284409b881687a3146427c87331fba0e04296818723ce04dc40b8a7b20662bfa191c6d90dca0e041ab89850dc20ab407682dd07a212a410d888d114a4dc40a38db706463682254c7330d36146436c86e507020d5c4c286e105ba03b41af83d10b6e3f9c358852d13723ef440b859d09c6060425481650d7e1af402080350b7e471c11d89f91d6e3ad471b8d1904a60f7c5a0459d8d3614642db8fe709f21ac437286e1055a1b641c083570dc614b47de881709c61afc35e85bf047616744fcc2fb12170bf451045b7803e00341cf8165195d0f4627c835f0e6616c41e88815118516c629688a51182246438f83990376242c4408c6910464fea1e8c69b0e6613e4358835f0dc61b6429685250a8a3f9c4dc817d03d207c46b185b10b6e0f341e887310006121430c8ece937313e4370852914f62bfc7de81bb18d21cc441180030aa2152c222845515ee450457d459d995e3f74972859d25a23cba3efc19d21591b060b7918881db0b741af89850db21b941c0835715e61f7c51a82fd01da13e454c8a35028e05a45dc8dbb0d061b046e440ed8dca1b641c08357130a0d7c16e8af30fbe28d436480ed1f1a2ee2076c6e50db20e041ab898515321f7c51a80ed0cee1ccc7b18bba81db1ccc28c86d90dca0e041ab89850fbe479c7ee813701d91f7e37288ff12021b8415686e30a5a1b2428c817d03d207d40f88bbb13863e2c5dc84fb0d62358c3ef8fdd02be06743638979117650223efc8ff120219dc34d86f10afe21b41e68fd50fbe2eca16ec9850dc21b8c37286c906c2240454c88ff05ba0be417d82fd137228d445d86b10a0e1ccc3638bbb0cee3e2c3788bb910da31ac34d8fd5176615fc2a88099079a1114a3042dd8dca0d8454c81b5130a0b7451a8c2d17663df45dc84fb18d627e2634c6c90a323dcc7ca8c69039931ae364851909de153c4118f731f2a424c634d08b0de130b628281b506c21b94364851907121f547b98f9520be0734378908b17710b76372836115320b7427889f98e662eea4c2c6d90dca27e4989898493f31b9436c838106ae27b63918e86930b1b644c28b02930f166c8e9498586fa261c4c286d90a5a27e4616873318020e042a489ed102d30b636c852d02fa07d40f881ef01ba30044e9817d0cd62fcc22b87310a0e000c8c68823105a))) (q (q (ReplayFast.packedGroup 6 0x6545858449165e038c9df80a983ba0e9c0a4844909d246e48878515098e02a2071c4e90a9e208c7b98a1f143a183c5968fea815307740a49017075a063c18080750ec61dbc05480e2965f13a42a788231ee64dcc52284e90a9e208c7b9909300062cb67ca87f90c1e2cb2585cb0b08c2000a596cfe325492c2e274854f10463dcc9de863f16162cb450c8fef165d2c2e274854f10463dcc9b98a3c942713a42a788231ee620845858449080e284c8468f8324ea2912509c4e90a9e208c7b98fe7161a284c5878fef8292183c7f5d04f11a93f9e274854f10463dcc0da903d09d2153c4118f950ff23dcc5278a4d0c1e4a948498fe3892e3c32585c4e90a9e20b43ee88231ee62c2c8468f8306c20e127c1ca1f1ecf354450e4b0b89d2153c4118f731ece292c9b98b0a9ecf13a42a788230b9e495c7a3ca3517660e9c0ee41b1836250dc7e6477b860201ac1c4877b02193cde1bd88b6809b2ee40268bf680571f140154bd7a06e0e2259ac6772169028655187491f063d1c8008afd1e6e2cd40508be2966b3e0c7a38b35069e0c6c7e84b359e6e3e0c7a3900117c62f5c4e680c927da208c7b9934f1666332459a40a1939a4fb4050882297af3d1c7c1900115fa3e0c79b8735036a0e047b38bfd17f61b2c5eb4fd186de49027e5c17f035d36860ae8da09f5f44ec0e84215812a085208ec1b50239324630a861319213e0e3a58f829f371b8c0014f839f062a8a435c0c910d53e0e39f8f829f27033441747d78c1e11943eb4f83947e2f8c5fb8bfb1efb3e7c7b1cf5710453d76294852b06893d5e7ca8f73075131c622e844b18e2495c6404f4797723d1c39f8bfa9e8f2f8c0dd8f469e9306ec98f4f478da24cca08ac1d320a204527a1d38b204e4bd279dd02727153cde3a58bf69e3f0d8c3544f1b81ee0192784c363264d3bfe063932682a306ec0a848578f223dcc71f882310ad3bf62bb80209de302549254eefa63a0bc2768c82110461f0c7b9802b9f2a00aa026c04d17911eee3dd918c9d9f0bec73b4ec5818e043a760c50d25e93ae62ee91309d6f245448893d915f924362ca890c9d0b2ff438e8bfa9cd34f145a44df9888601925ebc1fd271621b47ea87990aa2152c0e7844517ae02fc04a81309b4f1ac43934b9989ca135418985e50d8d2e36365938a96bb4bd4287938a86e307dc1b848518e921c5e9c58002805706ec0d88fb51f9a461c826802a8d531b2c2788f990a9e40544108823105a1aa43558fa31f2a1f7438b93a70706161c2f6885094534c243fb84b7218d1fde984910d1dfd10fe3fb843e91d3184c5ae433991360ce23fbcf2505d51bbe31586cb0c1e101ca2187f710c61bba40fc33506661c8e44d852e887f47c447492c126d9103e28081f502fa06a21e9c47701ee23946d390751d6a1c8c40f8b8d1cd20f4c31b80f708ee10fc2078a290e761882514c5650b2e0abc72043d388ee03dc4728723103e39a475a8da707a628a409085e523e928a610d919a87a711dc07b88e50e46207c7348df905f241d475a8b8d03ee491c8e8812b219e18dc8eb843f07a60d7c28b803f195e28a45cc8b709cd3085c8ae91d1025537e640f80f70e46239423b8df90432474494c812a9bf3099447691d0903f1c8c75a90751b4e18dc23b80f7171a07dc18f881f00be47fc3308a9116720c7c245890b247e4b925c6c1651bf200ec0954a9184a21f9401b92ce8e473ad46d3872315222e3407b8477025639a431b843f2332399c3aa4e69807a50225c6c1211f96488a548c5e50e4528a65488a29170e2e345c2936f17151c8e23b92f88b631c8c2d88a08825b04bc019812c9b4f03dc23b8da71ccf0ddc733490b92162cfa5ccc3830fb63f547d58551172a116c5cc4e678c6e475a6d3ceb70e760d5a6a3cda71d0a0b047344c6991b20bec476427798d2399c6a382771c713ade0fb8eb58c6e03dc23b843f103e14ac9f04eb19c9a47f272dc51b069135761648e749ab307f418b912090ab33bc6a68d591aba396c42a45bf800a003c06c44d389a2134c2df4eab8dbe0d22472c3a311c9256e1ef895a88770e841d1843b00c939ee13088e2854f0a9c7a14e6387420e8c0328477203939760668a3a9c3f02bc70f48e58742392403244038c6e0194201441b836a05cc20d818880330064472453b8a764a3a72dccef1a9a09346ae4e4f9cee36a415c8e6a9c9b005c00480d88b8712342e14e4988ee10f271dc00b003a05aa71bd1251e1d38d64b58e229c27384c07a93289c3b13ec70e4e2d84523da46d04e2b804e37ca70fc03301b137960138de49a6f37349b08d369c3b14d47fc86891f6137d629a84b29a5b34b413d8dae914337d445082309c3707f44d04d4f8d123f5a6a2c36727a5335666a8d4504fa38726a2cd4504f2353a703c6db20fe4fe2701ce031c0e369c15e8e689c0f0b0c15b8da49c07388c91c8d929c03005c00480d09b6b001c6da4dfb815e3d7a6fcc19b006a05926fac5630aca41fc13a4de38b2a3cea6efc59f0bc1377612d8f7e9bab00dc1144dd384f236ba6e4c8c5148136fe18c826c9b1b190431946b7872637ca2e4c2e3240d091e31d86b72779090e12185c91bb9090e1238e0304863752123c247049637425adc5c520e527b60b081a6845f2d6c1178ffb1eae27b2117c22f16b738046fd82b705760ae47088dd321ae) (ReplayFast.packedGroup 6 0x22dc06e828d06961bd4168846d27ae427c32982f905b642d2168c2d1286a26ea168c9b724e226aa02dc0a90dc60ca43948315102a05f4274854f104e212c416877d10463e547b985070d620df4168899308da1304393852d1ac607bc02d80dd01f6044c03080e50286055c0ae8fcd11fe0082260cb0b11ba3f3410e82171252050c26082f293270b4433587290912270c4e589d303761fa44e442d186fa1ca418a881502fa141c358838103861b947f088b70282091ca2a8639051a25947dc945f0696057436382d101ca0aac1518cd48dc71b8c00141b19f2a06c2371c3290dc6292c4c98729169d264e4e786b1277a18fc3128aff036a2dc44c98bee94971ca45258b4f98022eec5b8814d0d0623d2525c6b1070203b41be87270e5222dc146884786ba517a37ac29302fa141c18e93a509ce3cb42f492e28dc70e0419480a90dc6082c37a8aff177606d41b089851f8a050c0b794308deb1ca418a850715fe211c60046e38e521bd44e78bbb18021b8c5f248dd8d62189431d86390ca63ee485a46f586f61b940e1945502820e0445b86b11fc220540be8729062a141c1238639224e0a347dc815d28be0d2c36380e505a200cc7ed8cd486530ca4001424383e2258c0be8507062a40fca1891130ad215c410c821702863bc41218fcd11b91b2628d81e68c9f4ba45f24485a0be2dc2194c72901521ac41c0832909d2153c411882d104e3e543ee884b070a0e241af82f9090a0d8436480ed0e4e1894283864f14951b26274854f104620b43ee838905f20e141af882710963e5428386f50e521ac45df8b0b0e4e1b249c54b0b920223fc35886250c7e18ec31c8b0b176d1bd61c482f90e52141c35893bd048e189431f863900ca193c4948b4f17e5193e30886f5166a193a242cba90e5222ac2424ba98e5222ac58184e90a9e20b43ee882710962ea44118f9511564e345794ba987120be445585070d624ef412386250c7e18e403288c115f62c2e7dc8b0a965f458c363432981522cbc3948c010652284e5dd884f86c22d7a194c1b50d624ef4312863f17de213c5b8905f06522f92427c507062a211e35893bd0c7e019431c8625048e06d448c8bef1f721ad43638fbd0b8217745ec84eb078a114432988471092213c0ca8f731f2a1fcc5094b5f870a4f343ea4b2f91562bfa596c34316c1292e60090bb16e9284e217942b0399121657f843795d62c0c071c14d238502a639980a901c610dc2424993a0be404c3c84485890a290448fca1102a228d2242c6b10dca4ef431f8a41131628448858a3c886f038c0548437000628d40dd86b102ee1ca42448a3d148a1fa451d4437948213a41c087290a9e209c42586b102ee0df41068fe12392189406e843714d201a44c94437947a4eec52240e38152038c0018437090a16967cf916d10463dcc50944859776247c57f44378d624ef431f86250e5210dc7cf916d10463dcc7ca8b0316ba268221bc14915fe06d45f789cf20263c12071c381041a1ac40bb80e3211a3dcc4118f9f037618d433b87d500062fbc4e7845907120be41808b471fe212146f740e38e5210dc37280e2886f0df43948381041a1ac42a284950e4e10dc071c149177e000c5dd8f9f10463dcc7ca904f0de6183c5da40a98e66038c0548b2f00061694358837d0e5205dc52284e90a9e209c42588231f2a1ac49c6938b14961b2488393ba8b4b1ac47f0862506f61b940e194550e5213a42a78827109620b43ee838102ee091c40b863900ca13542d2814d165a29ac5188b4f88aa3ee45a74b2d8b4a1ac40bb84e90a9e208c51e8455165a28ea2d2c7290b4a29125a7c389276e194a2d2c4e90a9e16944114b2f81c602a4520443783863b9c0f584d9086d0ca6225860f23de1e5a054c0a906523e7c4118f73211a000c2fe8729177d0ca600183290e523002194cbbb211a1e6c437938c8153040c35887291fc218941948f9f1042208c41281951ee6173c3c680030bfa2fa40ea817701522fca585c6c708aa458a2fecf9f104605242d2cf951ee61692194cbe500061ca460086b10e520dec0a484950c1e0ca426c81810a6e3f8437281c30a8a17f40038edd02ce08d40668d328653070c1c08816853f0a7c13d8328886f14dc21b40e38e52038a1d6c14d144d038e07183ad147526161b081b526491d8e3ea8384875b1ccc1d6800302922bfc7cf88231ee63e5458185a5a09e4e2a1d6d16d0e660e0410483ad123e05cc0da814909da1ac45dd8919123a4f4c33781cd06be19dc3ca91430c721ad43c68fbd202e063c17c830100c22d1c11293a0875b12540b481491b0d038e39480e3075a1ccc57f43ad875a038c2d287628b4f19dc95245a5836a05242d281cd029213b43ca878d1016416c462918f05f20c0433b873316c23fc463a45a582e6052427681b50a7e040c358849509124f4c938866f039a0d7c33b867f0f221e543cb8733228638fc3c6880b1096189486a905b031e07748c78515060200a41d280750ed2206c2d285a7130a2ea46878b5e8b4f183c32745a58b9a16942d38812875b038c1d68b0b0e66286a585ca130f3621bc5818af3234a000a509d08d15e50eb61d687638e6629021d6c1b509da052448f81cd0c6a1e5433b878d1016416c8c782f906021ccc5a78ff1182d038e08186b1142613a42a788250f1a208c2e78f731042)) (q (ReplayFast.packedGroup 6 0x5bc2728117148d03061a380c10d8d045e36f945509da2134601893116ee46041a886991b2e0be418083470d8e2d34060c273117500c600181170062030402d89d3177e06ec60483631dfd0306018828106da162c3db86cb0a7a12240dd83630f024c5c99383850c4e18a431586790cfe03043e987c30efe084c1ce840c8b171edc5da43d982de13940c78f5325750db61408031022e2de44e14281850200c402d8bc103761b447a14281822e016c4ea418d86ca0534288403180b6045c5a78031031a30244e98fe9160606d41b28efe83734154176418d800600c45a78117031a06e47f493b50f6e2be20dccfe9276a26820c6c117169e00c402d89d51fd22c140da81d71e861e5c28587fb25ee2faa018c031148a045c018805b1812274c0a4942116060ddc27681490da6031c3ca87971ee61e3440587790faa07744628389074a19dc17c830116960634086818f01ba340a0c6c06121724af2018c003022e00c40c687b714761b2c0a481b7818e26d49c5418d93160524365938b10da1e6490181d28063045c02d89d500620e1437187d480c718d43f788c4806300c402d8a4707b22c12018c1d50642016c523892f125a0db40a484ed0f9a1f3c3d38063006205d6180806b0319018e3b0879b039a074c0dc81b7018a1d640ba8063031d00c62769271102221bc0ee88c50b1618440638b5d0f2e1ecc0188280932705344c94a4b86c62d924b7c0ff20e11aae3158bee8cdb0b444e745fd81c62dda29dcb3d135a2d1c1b187ba8613292c582411780b60c242fe8b4f0cda0e0408b837f1e2e07fc1c086aa822f491c08b8003177e06ec36b8bf317d214ec395480982fa141c7d98e3b283e41da08bc11702fa258c92381ff18fe32245b18c99175e112c07a81e70a36419463b85c51011045e92381ff113e4f642b88577022e1904806466d80b60c242fe8b4f0cda07fc1c0837f1e2e1aae1ac8e088cdb19b40018b79182e000a336c1ff248e227c24483810cda06ec0018beb0fd22fd2336c96312824f641ab8b83045e1a0c35f8e108bfb25bc2fe8309199219b453a8a4f03760d8c355874f143d1aae36b924714d61cac29d8a668cdb0c242fe896f199236040dd908d06c61b5c24e86350f221e547b9839d0f863e8c40587d5064e0c9410985f38be619b4276871907061aac6034d81861217f44b78bbf1993332451a8b79000514ee29d8874999333246b1d08d06c64c8a664c0030292508463acaf3182f491c5db87f5176925be02d8c09061217f4001805b148e016c24483d9160a491c5f58bc1102725bc5fa45fd8612204c2fe8ba998023b944118f73148a42345df45fd80061b2c2fe8a4112eb25d477245fd8bfa2eec5bcc36316bd204e02d80031812291c2fe8c02901f086410b82648bdf1a0c9ea9172822f258c283831527b2251c8898569042e086c2bb81170c3233522d5cf7b231d0c261848b4f0b562fa42f780028cdf0d940da85111f8a050c0b78fb28bdf07fc11a93208b57016c5a78309181229140a48d4928422c0a184cb4f00b63524184814d0d0649c485f84b909d61f5443a85ab0d963e0421a800315ee18aca1a8afb219e2b9a2d5c683160a06d482f800317d614fe3cd886f25490c265a7853f276a000c2d58d4915d607fc6a48495062a2be43fa8afb08ea360428b880f15ee0c2499a45aba76a000c6a48a1102921b2c9c5886d0f32074c0668af88abf2f5c9c5453f969e016c29f800303fe2fac30782351be514fe6a4805b160a000c02d8a4707b306d429f805b09120524276866f02e6073433b86790cfe24bc49687910f2a1e5c3cd878d1016212c437905b031e07742f782f9060201841d28b4d21722f7c1ec83dd07be204c32985ab0abd2d3e02d89b6961705bc5b94a4b949645b45234a4ba5de4f4c53949b787021d324d5c9ab149621b428789b6949718d44d58a45148e21b47b549bd83860ddc40b49b78de230041d88a4493573f543ff8ee51b9123de77288231f2a1fe447b8bff1d5e143c88449938d0642fa0d8cf730f8a06c247bc4630192330a37ac15d16f11b8e7b98f9516b914a61bd81c306950ca617d8ae6838300440bd914c81db12540b48381041228440a48d8b05fa2baa02dc7310e66016a054c63f00ca3ef202dc0030dc60ca4054838100b6082c0e082db070203b435885290e4e0d7c3dd452988da13a42a788271096141c35886250c7e194c2e085291f0e19dc36382f927ad14a60a68b6d27be2baa16dc9a1217626ea0e0c4e90a9e209c42581c109d2153c41687dd05b61eec1af850709d2153c4108e3f10463dcc413884b062a1ac437a81b5212605440a18b0b28621c9c0b7852922aa4abc5db46f589d2153c4118f730e522c0c6648af885b70e1494589a083830c5428386b1277a189431f8065038211b446e86510436009a0e0c6b1277a18fc03288811396115446e405b8dc60ca4054805b03810b464dd80e313a507061c080ed02fa13a42a78827109620b43be87dd0a0e1ac42a287290cd60df439386250c760b4416d846d27ae194c17c85c10d8e19dc7c38143029a427c0d680dd00c23bac0f792090a4e0704273944907aa23dc0488f4a85b713a42a788231ee60b6c260c1bb20be26ea16dc9bd01c62762168c6b1070203b41be87270c4a1ca40be84e90a9e209c425882d0efa1f7428385450386) (q (ReplayFast.packedGroup 6 0x20843e18a35061306ec1b182db864e09ec8c3411780b6018c080811117523b9441185cf03ba3dcc84681491f2a4e9c0e984211769044602d8063020229046b18bba8203045c52340d386b20442031c05b00c6040416d8a45038630041c08b7501a60bf4208918885b70b6c52080e3144d0b6e08086cb029213b47c68b710a9e208c7b985cf1f2a074c0ee93a708422daa080cc09020228cc0718a72820313b49388b7680c7016c0188381137a060c2728377020222dc06e80ff00ca0a5c0318a41131601a451e42978bca19742ed85d30d7a49b42db8f13052e365c7d04101870226f40c184e509aa0ddc07a810100c62904274854f135620b433b87dd089e1b1a031c4e502de13540318c0107620b6c8c041018bca07a2031c4e502de135403186770d8e0be408042db8cee4eca109c301169907a632e9232831b03dca2740d385fa05249b483830992034a088c1bb0dae0d8c1958fcc81db037423680e081cf513c78d93d88063000c018873d01da039c02d818d0222084c0f487bb1e2e1eec1b1835f1dca208c7b9817d16ca053482f904f036614340f7922901fe2eda109c1e9177606ec1b182db070907a66018ee510463dcc1d64111831a03b4073805b0222084c0f4846d0f760d9457580c7029a20ba109d07101ba03fc1ec8b7117de053406384590c56074c878879082230e7483880dd01fe0f645d58c87018e053422c840b0221063607680e700b6084c184840d064a0c540c6440d98060c9678b87ba8613016c07380ed04260c940be830906db2eec06381bb1e110cae0a18eee864b05f460183099dca11b4121c823105a3dcc3ee8d0a842703b401880e70702040c192820b04dd06361c08103041619bc57f40ed80621cf4073805b048603b4109818d09d212540b4810307020834421830906ca283c0a68d86831b016c50d8309031a28b2109c0ed0486039c02d814904260a06236832a84270c240f4c40d15fd03b612180e700b60a041b680e70426090c1d8867700b60a040f480ec842700c4073824304260a060818381041a4a247f680dd02de0a041ecc46d04050a0652084ed109a2dc2121c05b01ce090c184828108da13a4421836514220524195c0c7105d0a061848a410292508457f424380621a6407381030702083402d826f01da084c0f4cee5105a1f74412878d10463dcc2748103070208341b6884327ae0524846903d11f60d7c17c81b30a760f640f442138dda016c140836c81db016c08b836c81cf00c439e80ed00b6039c10984851dca208c7b982430982270a121c05b090a090c77288231ee60cac1d6cbc10376417c5bb432b86560eb2121c49502fa0e640f880f506be079c0df824305f23eaa242c9cf090a2eec60183ad1f6e2dc43c8814d1f99121624a817d073207c407a835f03ce06cc0df824305f20e0c16dc7d51ee61212121c1f102fa141c40481ab001a05aa109c0ed01ce016c1098ee5105a1f7416d8243070a16961b189c2865713a4195424389d23b944118f7304863b9441687dd1e2e0e12121c0bd0a0e05f4121839901ea0e841d18065253e0d7c21e84430d4e111431285b285b7084c27482db24ba210a16dc21313aa3b944118f73160a05f412181f128624cfc4a142138702084c6078c030e9e2eea109caff139e05f41cc81f101ea0d7ca1881e7028606cc992407d82fe01f40d740e780b603b410980e70b4a0b6c4e745a580b60e741d6836503b610360c68b70875b2bfc2748ee5104620b42e787dd15d60534a1a8f8709362b9c33b83a501260c7485c8af722522be21cecb0516ee42ec60140e780b603b410980e713aa273c772882d0fba12744d040e7806203b402d821300b60e741d6840d09d23b9441688270fba212c073832b86ca210a073c351056a0e240738ae70656189457c846125390cae07c92e715f22bdc23085c50655162e36f86af05521a3a073c0f90856061c1208093060e34346bd87bd00921dbc073440d95fe06d49779327019a2f921d6c3ad1dca20b441387dd1096103424ec3650709103657d84550c564a7457c43ad95fe1aaca14439d98063b944118f73160a06d498f8bea84272f6c83880dd01fe084c4ea4325a0e203fc03280fd0dbe0ddc0e1945502fa0d4418a81410d32366c0ae82f7006e0392076c0310e7a03b402d832506da00c437685a505010c96076803100b60c941b6ca411dca20b43ee8a3527c6291a192c325139e23e44e1432581ea016c0a486ed022e0a047728823104e3dcc2e7884b211a413c0e681d303ba14341d29229176e2ed42308f470842140c23992e7079642441fc428180b6045c5dd891b122e06ec846849d06c61b5c31a87910f2a3dcc3e18fa310161f5419385f30649045e60188f9178103b6018805b0e7a03b408b4213939e17c44e540ed842603b45088365225e290213fc3650a2103b60a494210702082457f8ee5105a1f741c482f901da09be1a88dea8427070c1bb821314823b94411882d1ee61ec43ee838905f20a040a183ad0dbe0d4434c834704de0bdc10f8e5d04fd0a0672e81d284270e044de818109ca05bc26a837703860524276884d20d60c041098b711dca208c7b981d3019a2daa109c49504262d1c77288231ee6074c0668b4284270d440608da9001a059a060c6df28aa0d4434c8d970626030208bc3090702070c1bb89bd09aa) (ReplayFast.packedGroup 6 0x18ea336c4531f9a294231dc4b11e4a0d6417b449597b6300c5f58c091efa291a1bdc2cb00620dec6018beb09f212542db45b388c216cc2a8432b85fa0caa2dbca471812000c7cf84610b67208c7b987f91f2a18d2218c2cb18050dee64a8be3191e324c23083239ec61542165c7290e620dec16585b307ca1ac4455837d02ee1c9c03283231482000c2db8431113a3efa218c8ab0d6205dc51d80650b6e35444488fbe864713e431d83231f3e13c44118f730ff23e5400185a708622dd22d3c5a70cb90c8e35883e50e4e000c600862516e22fbc5dd844b0da20c8a31dcbe516d640cc5da45fd82fa07c40b094308b6722ac34f85b31482000c2dbca3b09f211842a888231ee61fe47ca84dd148916ce358817706fa16dc00185fd1f3e20b43ee88231f2a1fe47b984f101ea1a7c27c865d177e461c7e688fb017e050c5a584b106261b1c7a983f70b6517f65f480031f3e208c7ca938d176916de5f2800318021a7c27c86b10c1e16dc3ea88fb17762fbc5a381bb08961fa418984d71ea6468423f8ce88b6f3dcc3fc8f9509ba46942258c2086f70b2c2fe85b706f518d6952867709bb183c31a86f286f73f7c1c086b11fc2189437281c306f6515427c89bd02ee18e403284dd1f7e0c7c36385c11fb619b433e866f0c7629d2337c461226e19ba33eca65110a2982336c381063e045c5388a6f14c6183c74045b78b6e3e7c413884b0d623f8431286e503860deca2a8fdf09f20e044de817702de019426e8fbf063e1b1c2e0866d000619be23086528cdb000c7cf8827109613c4426865308aa2e5a21ec43d00c916de5f286b11fc218947ef8381137a05dc2db84dd8dca070c1bd94550d623f840bb80651f7e1374143884689bb03d477584f9052a09c48e890c509ba18a67fc885c8bfb18a42fe465d88c2183c46a86359e1a413c1d2885e8c531a7c35a86b11fc2189437281c306f651547ef84f902ee02a426b86290c6a18ec53a8461124118ee001860f08c2485c2a8463594ce29842568a648c5313e47cf8823105a3dcc3ee8629019a074c0a1838909620be42c986c68c530e24313c301168517f67ef869f0d6a1ac47f086250dca070c1bd945509f205dc05485f397ca135c52085b78bde16dc64b8c8516c2112c47d86131a6117be1808b468b6f0e247ab87d4876b0ed425842cb859610422d9c47f02550b2e165853707023f7c0e1871f137a13641ae8f1c891f095c36342cb87021ac47f0837b03861b94a2a8537091e3f7c2a380f50e3e18ec4de863909aa13640c18fb90a5e3c7435a889b015214a416586c7244249b414a455b9806291c5e0903316ed15665238bdf17ea2d3403890fc8a77086410d82948983259c93144a9845e1afc96d8fdc892b0e04242c8ab0e99114e7cf88231ee6114a09bd1e7026e26f2238cf9f0a9e13bc52f44539f9a2f02227c88d1f7d1046018840d87020132205c6c90ab10ea627584470fd904364be810c873b3e8c86140f180ca03c21cdc1ff02fa3eb49238065203e00840ae840e86db50741e9432b8d8226f20dcc1b905dd0c9685d8b6486130e2417d8aea80c7025423d946080b7031c6ab403180621d1c02d803100c60c241b293b503b61cec600430995fe3b944118f951ee61cec16dcb0307522be202dc05b00621cec3a38c09180613a42a788231eae2faa168c71d01362912031c0310e76018a08bcb4705f62dc2080c3631775031620183a322ea0192031c0310e8e016c06280630202045c77288231ee62efc0dd905f16e9045e274854f10463e547b988210f86038c5bb86cb274e0c245b241019802300c5dd83630bde2dc2031c117018a018c018832b1dca208c7b982db020209745df410185b60cac772882309523b94416877d05a22cf45da88f702022edc2388bb285a33b944108fa311fe24044118f95274e18247b586770d963dcc274831502fa141c2f286f50d8e1a9c80a843506be1894168866901ba111410142db86563b944118f7305b60c944e942db9dca208c7b983251dca208c7ca93a710421b2c7b987c30b4a270c0dd82da86570db419540d38f8a034a195c9cf062a05f428381f101ea3eb4a2d911311ca246480f43278a4e07ba08bc0c5022e13a42a788231ee6018c02d832513aa09745e0432582fa07c407a81e7208250c2168c17d03de20d40d990212269045e02d8c02818b045c031805b064a0c9c195839d05a23b9441185cf1ee620840ca84e900c641c44b780dd16ea2fcc493814d20be115c7c38bff03a6126c28690f10d0a19f406292430c5a18bc1cd439d8cda3b9441180e3105a1f747b9817d12de2db422b8d0a8657273c600907112de03745b88bef24e2264c25b880126122f92193cc03064e17f4838896f01ba32248238c7e864f280407189c0864b045c031805b064a25bc0a0817d20e203741938ee51042208c41681951ee63e543ee839d1ed60cac68583ad88c6115c5f0439d93a601a60348bf286570374032817d13962204892815d01ca018404889c7248643f42868c4e864f41c406e8065028205f44e7891917de4494063815d01ca0184048810d17b21dcc3ba8453032a3dcc80d90e2864b25bc601907101ba27545f5904717e9045e5ed80628223156c8de80008203117c037920880c700c43a380310e76016c03181010222045c5d48ee510463e549d386cb1ee6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x23fa0bbc381041a1ac43988177084a4e242418dee884b1cc400189c313a635444e442cf81820b3a20cc3571bd5104627c869f02c22fc418a921e87ef0fdc36343e78822084e060803104260f9c7ff841902fa056421287290dbe08849188fff008627540e1873b08a61eec1af8471a8aa449a229c1c313062592212cfff083205640be92310086088439481c312f6259220cd2311ffe010c05d822107024dc43908405a18a26f21f3c0310182084c1f384050832114c23180c909f24fb45ff882302863dcc3fc8f95234e14342878425074a12c433b86f11811114e1f389d488330f9c5f544058426300c1f3c4f907023cdc39880dd059e0f9c00184610aa2208c4168f730ff23e543be86351dd2274a1f3c2cf07023cdc06e873113920f6400142cf8e620ac65f28003139e1f5c600423d82b2057c892422f876e12c2109c4cb0e2a04de4e6800317f61f5c5f140c18062084c0608d4903f2491c39e874703aa04dc98a8003045e2efc5f98be917ba0d8c8f68972845f2de463a418d8d3e515a09bd24717c6000c5fd87f517d903061098031018213e409b818d045e1a5c7ff923102860e7c02183e7047a0c7c202817d12c607c40ac8fad11fe0b3c158802106be1d6c1c19069065510167ff8143047a0c7c0c68a34847b0f9c7ff923100860e7c0a18697031a13e42468547148205f44b181f102b23cbc7d682cf16e224645a38c6b203e008407794012146333c35d823d00b90f9e7ff8143031a40445208a35063f0d8c36b8d72845f03040c6831f07ce05f44b181f11f5a08bc2028bbf12560b3c4b0440582fa07c47d692270d9600ac48088ff01d20b3c1af8952845f0e041ab81f112c613e40808b71022e08bc1c186bf0faa1f047b9832a87cf29140608a41031a00ac51a431f818206342fe8a4103d328d4522802b8d960d8c76883e71dea00ac43a418d83d20c7c7ff92310086123429a822102b2063218fc1e91ffe48c4021869709f20e0429a82210dbe070c07a8377137a3baca2a81831b36479a167c2f918d2214a0f4c405059e13e4388838101ea0ddc5ed89bd0306289c5228419063e288417d81e9087f19dc5eb8f6a83d3139436381e90e99106652286cb0e22291427184f9147626dc4438a3909de116c30a88d4880b0e042fe89bd09ca1a7c1678a450d9628ec72e8f57266618543ea88050712116c23082f91472429400142cf97b6290209bc031042604dc06082cf08323e7c4118f731ffe050c7e684f90d2e0cac0c38381087e10142788842887f3ffc9188043028613e434b816f09ca211417c83010d8e028c59e4419859e1064218cf9f10463dcc21f814705fa07347e781b3086110fe5b288ef11d63c7c5ba4431830e0e041af8a4b1616205a20cc0c109f20b3c7cf88231ee61a7c195882d0fba20847d184f1030e0e0420c93e711f62cf220cc71106f60a5c40b86a706be1c6480a86d7177d0cae28d81b326a10b3e06082cf1ffe48c4021814309f21a5c08080e705f217bc5dd86d701461b1c4388fcc859f0cac0808bbb16e21b5c167432b81823004080853d0d962eec0dd80d30bde0e0c7ce87d30faa12fc3bf8f731f2a461c9d3841917c9034e34f871107020c4c14b86a7218621d47b980d2852f0c4c34f84f924b104de01882130656061c06084f907020a5c21885350d2e04dc7ff4431852e3e7c4118187070226f40b78b7316ea3d5c5b5429781820a5c05dc221017510a647d8b4a852f3e7c41687dd01821c4434f818709f20e041bb89bd09ca060c1bd838905f20c0436388db052e1d321bdc69f17321d32195c03104260cac1bd80c087a728941e9437b830e2dc40a3837a81cf4d2c073437b89f203d41bb8eeb06f614d434b91e686f73004365837a882b1c444db437b97ca03343e3432b8062084c060891d0d3e13e45f280bb019a30043659333233e1854286886d0f321ff40e9814309620e9421440c18702030402642cf828e0bf4073cf9d0706132425c904a81830dec19582cf17ee1b7c0e1835105a6039c51f8f9f105a1f7451f891503860e041bb89bd09aa139406088fb16890b3e167832b06f7070c1658a3e8657061c1c08bf706562dba167cbe303aa3adc5fd8bf71efa28fa165c1f10f81084e1c082130e8e1cf492381f90e662fac6a482cb06ae32c46048bc11026000a165c2130e660b2c3a381f90a624c5492384ff0d3e3c442b085630b3a4cec32081f90c66000a165c21300621ccc5fe421380620b2c10986ed2032300c5fe84f91ffe050c167815903e21f041cc81b306be07347b987d510460e0c2a782f909de23f4260418d82fa07c47d6854703861b7c0c6875b0a5e3bf420a42cf859e3ffc0a18453148d0b3e7ff86970a6a13e41c0813701771b7c0e1835105a6151c29a81c3091a1b7c2978fff2462010c34b84f906a2162c3df815b22a23cac99d8ff30afe0f3c2ea80210d8e02ec1678eaa84270b2c018838106f61254109835717fa10c460181f11962258c27c80f50f82415c28d81b3087e3ad42548b83175e2e7c44a8ba2886312542ad4213859600c41bd8495081a10c42fe8beb0d3e11c452384f90702114c0a18fdd0962145c28d83a50ab2205c1af82131f51156607a816f09c639242ac8bf5169a178c23d844906021a8420044718bfa1a7c27c83810bca0c4c3638c5f08e2208c7b9866d0286) (ReplayFast.packedGroup 6 0x1372109cb0300061a7c5f8903b062a13e435886c704262bcc6a88af88427164c35881148017039c02d802b0016004c0d88203948a07a604d8c0883631c7427c85b717d502f627c8f9f10463dcc7ca87f909e2197457c400b8056039c02d801300161ac427c80bd2626417452240bd817a000c0c9ca3b1aa228d20c8ca35147206161b081759da2152a05ec1b51f3e41743c3882706be0d84001884b0e4e18fc31293bb176d002e00e8a45003a02f47cf882d0fba002c214401d8006007435893bd0c7e189451e8455226e19443078a3a80170c4c005401d8d621a7c27c84f11f3e000c411882d1ee61fe47ca87dd2126197447d81431fba2d0c26b811480272c0c508869f09f213c47cf88231ee61fe47ca8af90cba000a005c4f90d621a7c36393bd0c7e18e412383bb0d6a123426b8ff111760454009800b003a3f5c0c283d507e9039e02d8381010e039c3a6869f20762fc418a84f90d621b1c2c981151802284c00141158a3614641bc94550181039e1c0874d01ce300434f84f914822eec1b08fc91ede21043cf85ef028612c417c81b11fe23c92073c6b10d3e13e448c93bd0182189431f85f281831ad4054c0a92779021e0158afe80b700ac01880c10062016c015804d870201345fb8be315fa039c51f8507000611842a8882d0fba05d408a808682eb0c745a2943516dd04563588be317f64ef4312800308c2183c2a88823104e3e5442592a5166a1932073c17316e62dba02dc02b00620e04026805b01831cc45fb80879d0a2bf202dc00307021d3435893bd0c7e019402d83150a0e2f8c060808680b70e043a686b1147e4ef402d863f00c9016e1c0874d17c60824001805b1bde03062308c7080b7000c1c0874d0d624ef431f8625088a11fc281805b07120be4043cbf7122244dc46e405b8fb21f6c4258fd50ca23e7c3078c8c805700ac39e802b018200c404381f5022a016c0738381083104565fd89cd00b61d1c5dc8f9b17c5021e01880c10056016c08a81750e8e1ccc6048bbf148a0d8c043820316e905d601581150062030402d81750e8e1ccc02d8191148e064c51a41918e66016c0c880030f6e2ed40c9c363268a1d8a0c8c19117824d143ea879316ed064634f8f5502862f047e6879b10de05de368871682eb00ac3a3802b0e6603044ea89c30b4a2d7c001411580622fec0158747006203044e68be30fae000a02dcfe900b5039e0b089f880b705dc02d80e713a629145f48b750192051c17e87ca81cf1d1c52280878d3e3d540b18f55028644744e98be9000603242328175022a43dc5a58061257a2fcc0518f9680b71d1c02d817701ce021c00187b71475039e02d8177010e000c3db819101ce051c5b540e780b605dc04386cb01cd064636580870d3e3d540a180e7836e000a043c193200614c424681c3131626ec0018881028e0bf4073835f13921fd430789cb274e03fc43790e91dd606443ee84e309ea13cc47d882b0d22271c4d687a9010d064629890e91dd605bc27a81910cee42fc3c54193a006070c34f8f5502c6056c001888106ee259489291c913921fd44e5855723b505de3a389cd00b62f8c5fd87b70005016e3a3805b0e66302400181018fae2faa02dc73313a900ae060803102ee016c0158101081a3ffc0a1831f13863ffc0a18bff063e2ed2069c73b000500ae02d8177018200c40c981e90442103427c81e901a6061c01541e981a6061c10940d381a610c40f440d3881a13e4069818717e20e94109802b084a2fa2015c36900562ed2109c9c30056274a069c40d0426034c110cbbf0376195c5f440d389f20da45da836312c200ac06986268427274c4c585a510fe220c354420385fa051c073419380b603040bb81018202273c5dd81bb1dfd01a615c87c880b70304018805b0dbe01a40be819300d205f412189cc832708847ff815902be0b3a034c38100d20e0410689cd17ee2f8c0c9928880d308847ff923101764dc439080430809016e060803102ee084c02d820313a641c406e896f00d10da69f6842517fe208c1d2814306473e54a1c84b084070c8c83880dd12de080a191c96f13962724152c4490645084e0bb80310182016c1098381041a0a944e942ab96e62dd2109c0c1006205dc02d8381041a084c152d28901fe0374101c3ad0405084e4c58f9f10463d5c4e4405b84260a9448c907101ba25bc4e7836917de016c08b83890fb21de48228be480b725bc0329071047a273c1c08cff06ba0aac02d436982fa070c0b08bf10282247448c80e5060700e44b242cf83860ddc23842a584260e0410689cf123a246452082cf16e2051c17e836901ce0d7c45b8ee701f603740b790c502ea33c41528b4700c22f642f483b7238d0b3e1c0820d0e22273c5208381137a4a241bd80dd168e031c3bd424397ee2f8c231824327d9084e4e68bf717c64fb44118f5717f505de0608031042605dc1678729060648c41d289d5084a2faa181c72918050b3e4e6872917c6323c1818c2a82ef084c06083e702ee0b3c4ea8495037612a632b8bea892b084c1f381771781114e9f68bff0cae109441181430a1e0e947ca932f0de110960648ee327d90b3e10983e7180605de06082cf02ee1ac40be841107ca205427c87310cd60df43938625000610949c493d7231a0be441188271f2a212c32985c10d8e19dc7df89291f6a)) (q (ReplayFast.packedGroup 6 0x4460058063005604cc0ba819902220ca4184c365036a0c2438e879d07110ca6272871302860d94a3486a7022f0d940da8c01200a430a088c0630332044417c8365036a4d2417c82928223018c0cc8365001600ac02d813302ea1cc41c0832906ae0dfc75981111b76045c17d871d16e904460c3864302060442194c38102be0d94194871d0d1a0e265ba8383068f0bec5a543298702057c184c11705273b5c6004199801608840cc86bb034b00ac00587310266018c0ba82db09ca317c389814321262f7c7b984ef21950666015805b001604cc0ba8731070206641ab837f1e2e3a1a088c241012617941368d1f1d8604441ef83d71e4a3afa0ccc38102be0a4c18486bf033a13e42468fdd0962144c28b81a521b206642e985e3077a00141ea43098702057c16dc38116ee2d341ae8ece85271a6c2ed819983322d320afc4f901260c742f2826d101e09ac0af86c704761a4420182931e2615fc139835d1e4e396c344429380ca11dc21d42218e62300a0afc4f90d364f02031c02b0266016c00581750e622bfc0af806315ce0a4c14b822080c713e4049831d0bca448c291911704da137c271890d00c6024c88b9297076d0a5e04a806300be4b0a0afcb0502be2bac5818ae706520a4c14b843f03310a5e57384e100c60882149cae70bc6088657b84ef0a9e20b43ee8308833313e424686c70fbe06740cc81a30a2612c42738f2f00be333a0afc4f9063a2c140af8b030bca3e6433b86c70d4e317c80a84ef15ed057e2f2831d012609ac407838106be3c5c11d88c302be1a4434d8f130afe09cc1ae822082bf179418e809304d608e4136880f09f21b1c27286af18be06b40ac815f1db600843b582711e4a21841a541758e6205d2123c44721c505d60ba80bd813602f20bac38104122bfc5758a1109e2051c17e8f9f16e642144108823098e01840ca8f73252e40240e98afb0a1a4d32099c05b0056002c398813302c20c545f883a502ea0764121824718122f741b284ef1085091e38e8bdf17d613bc7b1854e84872c0c5828af904071b2c0c241d9812a178c88f8062830b18540669333233e143498041758e620e22099c02b00161cc4099817504061c745238f7d17d505d65088f9f10463dcc7ca82da826700ac02d800b0e622bfc034c13302ea4bbc0da8ed300d105d62f78a4082670e0414b86a700d330046018a410d96274202ec5e300c5002e1c0874d00061ac4018802b00b6002c03481d900ba06140998b7516960beca1a81bd0fba2efc41693bd0aa218fc22a8bf2826713e42d9813324ae2dac5a194350fb63f542a8845517c104ce0c382431b7605d417d9435037a04cc5d9424389f216cc35893bd0c7e090c12385510a9611545ea4247905a1f74a1a8b4284871ac49de862516d22ce423385c50e490616015805b001601a40ec805d036a090c0c2931326bd061618e809309f200c42d981850bd225c4149911f028626145da4185830e2ed40c28bd282eb4c2c5b2817516d101761c0874d000601745814221868246cc1a341339f4e152a02ec133070201741ab82211b7650d43ed8fd50aa2118457c4221863a088433b9405048e050c72742939ff20ffa123c8f515e5088627c822080bb13e4121805d0d7e08861108af880bb151427c848d048e1ac402e93bd0c7e0194312813305263efc35e821704a222e2149c4f904421b1c2e08293286a2b9a149c7d91096194c22a8b2484871ac49de863f00ca151427c8093063a203c7df943324420edc258847f21fe090c149812a876f024c246815f076e1a1c1188264876f0e040cb835d1bd504ce35883b7277a2bb40998b5e876f22f445f84f91f7e088457841d9805607641c4caff18020aae9da8c0283b3000c015805b001601a457f81d9142630020eccc010d624ef431f806509f22dc448c8bef1f7e07645a394350faa3dcc3fc8f9505562f920ecc6b1277a18fc03289191f7e2fbc31284f9063a50cc3638bd90b8211441e2861103b10aae22584dc83b319343af88490a162192034c38100d21d3204dc1d901360b4453c409b813605cc5b98bae83b31c74523871d02e62dcc5bb40bd817a29020c9c365180902f65b892ef27dd01a6015800b00b6076405e82ab00d229140b9905d16e60d845c04069801600ac02d81d9017a0aac0da8193071228bc5268361037a215c7e682c700d10e260b9905d16e62dfa0c9c05b001600ac0ec80bd0556064c1bdc17320ba2dcc98542ab86f629140b982aa86f7000c1bd8389075b1ac42a284f90776113c9de438986f61ac427c93bd0c7e28f422a855110463dcc3fc8f9509ba28ea1bdc4f909e205cc7cf8b7310463dcc3fc8f950b4e2daa1bcc8ed015102f60ec8b03017a2844579903315d502f600184f90d6215141dd93bd017a23047df40bd8d624ef431f84f9017a286422a855110463dcc3fc8f9509ba285a0eccaff03b2084e5208b7127962eea0eccaff022b06d43588a41000605cc9de863f0c4a2dc45f7900905fa40d43c884b7032a193a073c6910d3602a2005c05b00560e04073800b0e9a1a7c81d8bf1062a13e435884110d8e05bc2c98213036a0de408a931303b238fc4108551000611845f4437984262fc427c83150d3e1ac436385930b8240ec08a8003109e2ed43078461226e1952121d4331e4a0992110c4610aa2208c7b987f91f2a) (ReplayFast.packedGroup 6 0x314298817d03ea4aac3a384051f5a08d406c9222880b0d7411a83f781ae488a1fac2351b8d0f9600583e487cf00647268eb100c50f9606380cd13bd0f56795861c878b300c3a58292876f002c1d9c73d179d0eb629884ff16821674363439d9f6e4fd2036c06d135e01c44ee406d80da01ac5a8438d982230321c4c00b16cd0e0e0058bc886f7002c1bd89dd186a491c61b844b0ddd0dee005837b248e27121bdc00b178e002c9c78bc486f31f5c5e2436980162f121a3c4ed24e10ca60058bb0863f3de444591ab081203fc07e8919006a0194916430980162f2a16ec4651a323eba16dc6831ed50b460058902859f002c5e742b189720e7443142ab801628da14bc38d1ced0a4e0058bd084ff44ec402931e84df06040df8816848f354400142438232049414c825b0cd108ce68681051af508860e18964821b031c08681d284273be40ac8f4a83d306749cc41bd88ee06620d8c04d20f1069634e84d6833303fc7334193867e381a0c8cf69046501361d0804c82eb1b94294415f861a36820a8c6e71b2d04de0508ab68267203ca2c4117a68643b208ac24d0765044626f8f70820351346bb409b8c2a026a062cff9111102f686282ce814703d429d886681370334403931e810f101c123406382fa07c47d682dc809b159c2bc80c480630e841d18df8805720b43ee877d213d002e0058747001600c4015804d00c6000c0438733036a14c427f873d18120d94a14827f1f8a4764312862b028605bc06e8bf31eaa3bec35f8aa6810f1ccc04d8733036a14c48328069276a2fac5ef8bf50c1e224a031c00300c61cf458140638e662c1403189a10fae2be2031c1ff00c6187a034c1ff25e50136005803100d2013439e80030e66021c6148c0916ea064c5224087836a021c33b8f8116ee291c5f5853f2011021e7aa911d02860e94043809a809b000c018800b005601a434f911d074a3d540a1873d07021ccc026861f040a021c60494211489021e0da81cd0f2e3dcc3cd93b50ff61f544378a4717d623ec3078b4d1e1a112c22e8086809b1a7c7aa81430e7a1ccc026809b185230244e983651f8e2fa204dd3b502022752026c5570d3e3d540b1804c80d3002c39e80030056026c00580691606284457586cb05fa157a031c47508f2018a04dc02b001600c4399869f223a0e9412140698e662c12031caf715f64e3c57c404da23a11d423c8b4122a2428c2b085631b1900c6005873d001600c4026873317f64ed45fe404d805600c457e400b80161cec026405b9bce37dc15f8dcc809b00ac005803100b6018c02680691ffe050c04d836528d1026e3948fff0286000c5bb90931ee61f544119435231a15442a58b4d13aa1154043cbdf219e2fd2034c0031ffe050c57c84611f250136394804c80b7016c394806300d2021c7ff8143202251c45a68a47060246fa043d01114222b9c7cf8301105101a61c09011041201a45a4826f24b901a60348b0500063ffc0a1831f062648c41d28163202213e429a869914222bcc2788f9f0f7e028c57c88230c121b1c23087f90d4e4c3c8ca406984de3c5a031c05b0e5239a457e405b8e522fdc026caff25de3ffc0a185111805004e03189cc8017002c015803100260134034805b0e6206d405e865717d21c745f5406980b6300439882aa80b7016c57f8afd0a0e1cc44d08b0302222c12026c0310056002c009805b0702082c0268069010e026c4db40bd93aa1c744e9409b87ca1ac4283809b02a2000c3dd918d27ae11b41af8823104e0be43938f73109618948498653028617047d986c702f61a4434d923f017a0ae46f340bd86f22d9204dc5070006274c2d989c8810f002c158406987021d3457f85070d620f9400188c3118226843dd918d27ae11b41af882705f21c9c42586251f7e2cba02dc05b00d21cc405e4069822e016e026805b00d21c4405e406989f2016c0da80690006026c35883e5010e1d5c8c6846d27ae0d7c41382f90e4e212c31286530b821b1c348869b022a0eb448f41158d620bf41bc837a810f06d44c589bb02e613c43d1406980b6084c08a8c0280b72bfc4d0800314222bac17e93d6802700ac1c0800b041600c4009805b003a273457e8bf7036a018a02dc05b022e021c168871100d1045e02d8b0315fa13e457f89a102230da457c405b80b6088439881b509522752043c1b5139a2fdc031c65717c5016e3988b048027105401583810016082c0188013026e007618a85070d3e05845f881a7225a0fda009c02b001600c400982b1003a018c02d81e914f1018e61481b526263f1202dc6b10dca4ef431f89d322162fca00ec137056206c400e806305f2016a031c13705621a7c27c86b1003a1b1c02d80630bd20d0c180891e80c71ac427c808700c64172043c19102a22932031c1b506be0d849458a35176605cc3c38859273a1c9a02dc1bd00064f5c4e140138056002c018805b0026021a02dc9cd17f62f8c3eb8b328017018c015805b001604cc0ba811102be06641b2811705f20a5c149411786ca13945e686a7225a050c08b871d26d20d1c5ba41178286045a0ccc02b00b6002c099811100c6057c35d802b00b6002c398813300c604440af81a51805057e0ba815f0612066214bc68d07050666398815f0332300c17c8b4d0d8a0a5c5ef84ef1052153a0ccc73105b6057e1c0815f0831))) (q (q (ReplayFast.packedGroup 6 0x1d2c2138bce881b1bb41ac439d97a21b2c7a181b515e90de62078a36868f109c54d411d868e030c213874b0e662f141bc8a9b036a13fc08e8a5d062a1f5c4f481ff003a069c62d814302ba0ea42d58c3e86f30de45e2436198920d8460593d3073a2f8a1bcca9b036a0334999809b08361b2c62d434781860d1c213874b0e6613fc1bc840d142a2c7c58a81ff062a194400e81a710da2c640a1815d0ffe463c1d48b12881b103c9238a5d14a61fd452a43798e96109c342837907072c543eb89a286f3103c52987d7131d0d1e06184270e8e1d2c3998379068e0e0c57a4293962a194443687990d9614f41498b19267e20f21c1cd49178a4bc40fc9247113e183c1bd86f30a6220f434f840d0c3e447498a886d05be058c22283a51e0e454485187fd0846158c2b285691a3a101c9d08b5286f74bc4923860f0de6218c1c1837b18290e0e92381bb0706314c62d84890fd10e0e29e829307050d1e53e8ab31576491c30793a70d962ad424a834710c50de63a584270d0a0de44e246858e962a6a33fc00b153919f60058a8c8cdf18441c292eb1f8916ce00585b28cbb002c53d87e11531109e399864f0e8e197400184270c4e002c54f849d0ca1109e001800b248e07e43378acf15aa101c2258d490016183c55891a510da1ff421380bf217919be001866d8c7219ae923800b0fea2a8224ec00b10de1f7424e8a7a8cbb030c32786ed0cb7002c3a38429046a035c4cc800b153e032c0b885571a8119560059352866b0cd439146518c1e4e9a327c73d0b6d193622c94188c771cf4506463980162a7a0b8c4650c2605c2207c1f5081d18d60da86cb26662f12319c00b154518c60058a7a8c4f002c55545f38016281a2f7c10b1a51103e280840f05be444a2dbc00b155116ce1b28a7a8b3b3d5c5e245138a2616722d3c5610b4d16b626489fc8b4f15ac310415b82b61ed22d2cca308fd111e91a8c7318fa111c641459d9d9a348c1ef8ec688a3319c228443d87420e8c21e458b801e45ea122c2451c9515e67468e7704aa34322afce251a1a094c746405780ae3432002c005001e0342286c0af0c45015e2868e8a80a7014c02b4245848a38922adc04b004915660be81ee8a8b31740058ade8a7f08340f5453b88d6235a294d2150559144e2898ec907c23482289c3db07ba3492161c2c31c660ae46cc42c3856e0b0c6db4511891a21ea287cc9117c5131e0538105098d09161228d0c846708cc6ab450d821235ea27ac54710e513ce86281ee86870d0c5454025804a01d2275c3d70779139e2d6863124a9137610d8f1327f1033e01280a727fe1d4406744d78cb64412260c4c10997118c46f44c98f0a27d2260c4c108c227ba263c58108421db2260c9f508ce27aa25bc59921fd12a62768776893f025c8ce85e7239d12569bb8aba88e32a6c9428a9888a348dc636845d18f10e9e56783a71585113e7b0852e886b267c0658ace80db01b44c74361886a31241b08c1e887f0d9c1b28c12886b0d941b38c0a8863183c54f442988522b2c30a8ae2885318443098acc881b0b9c172936c87eb002c62c8be3023a2c621dbcd931ba6367a1d4c1ff012a11e4949438d83fe00740a093d903860e344a5439ba4d22c520dbd24718a2311c203862b089606da1c6c501128e491c0be91130eb6079c030839b01ba25444a283a9129d0dee606838d068f112ca2142dd8c1e032416e4293829212240dd91a510c621b43bf87990ffe074420b81dc836f14f43ae880110ea51042174069836e01a45b88745071101a60db83ab00d2061c1bd81690e42123429a92310d2e1cec27c8ff9008647a49f58cbd05263bcc38793f923310c260138e0e852716641ea41b780d20eac0db8b7105260eac03481b7061202841a38c0086130eac6f58069030e0dec39084f905261d241d5838f046a3f9418492231212159434d8ff900824a847eb8edb20450dee0348147075636a2184d3ad24464ea48cd429380d20eac18481b78e960e243a58187036e05a40a3800b0e8e10141fa41b78e9614c40a38293076e1d1c16780030d9606dc206941506f50ede149874700162bd40da83b720121b2c79d800287570eac214873f071110a61d58b710e960d721d5c4290e7e01a4214874b028e0eac6018c0115fe1b2c0da81cd0f3621bc42843ab86b601a4214874b028e300c60086cb18021d2400183ab036e273a214c00b17960d7437683b68833002c59f44159baa08a402081a6878b159441b4069882a1cfc03483c5085210640348aff082a01a418f4429980206d4365933317c910660348a40882b0c24034c74b00d10f9e1f38a750c2a29921f3c6110c26299a062c2b71aa501a61e280c50e7a002c3a38235080a01a41c4835d00160f9c62c8c47029a03346e38eb11ad10f9e0da86cb0de621b43cc800b17922f140a691fa80d3002c1ae840d0e8e101411a8ce5055601a45e781b500161b2c3798863178e44cc5e242db827647f2062c3c505561cf4062800b06ba0f9c5778b1d16321b2c8b9868305b6053425c84eb10c621b45898fa30ffe10d424f8625074a1d1c58d862b162e13f49f48efb0122375486d823524450f9e1ae84ff001610543a3889f046a10141b480cd07ce35a220ac35d081b002c3a380d707ca08d46b48405880a18443098c46880b318430a8c44818b1cf40058af506ba) (ReplayFast.packedGroup 6 0x55e0058aa4828b1cc4060800b07020d6455480030d624ef431f8625001612b455040c18e6a1cc4172815706b231844ac837b062a141c35893bd0182189431f869d028a1b1c22a913722c5055e0ab81cf12ae231c45481b506fe252a0e7c3590d620dec18a850702ae4ef406086250c7e1a7448686c7054617742c98c3b17e20e6c0e78ab9065604da0e7c55110463dcc0da81cf039a02fc0a182f3066233521cdcb1b06562c620bac4e924bd030635880a90d2603020abc37d06f6141c358831502ae1b1c34e8693213205d40548bb082af0dec40a909902ea05f418a8507073606b40ae8157224e070c5d8439b86f642640be86b1062a141c5d88fe121d20a34151806b247a33520bac21d043605d4499438d8a0e1b1c33b92b8870f2ab49b98b0c87073e249c6437b8e6a0dea038c07108ce1714803437b80ce0dec5e540a38a361354051437f8c220334230931886f70dec52d837f14110cae195924e86ff1cc452c861114a6033413fc46104fd0dee5e78a9b06f33e7c1b0c59d10450d1e10e821705e50cd68468be282ef153c4118f9502ed0cae9d1882685bf3be416f894683d707ac0f684d506550c16005820e86034fb478093ed08c6208c3fc931085d33d5c66c42e780160b960338bca85bb3cf44e9429399ce4e32117c4f7045d00ee01d8494846f019c7cf8ae0841f019c5524203836606ec8d88b0e83f3019c1a68bba83cb0e4c70241cb89ee0ed20c6d18d0dc6208a011c2850045061e0a48d3282e3050c7ff8adc828b2b4c0058c50823b31840058ae281373c5c933406b85ce4a04363406781861cf43998145023a026c035806702e2002c31d8ae51506491c5698acd030e35245574187889618ac00583630dae1caca2188770fa6200c3568ac1012e2a2c180838682e304740b8800b0cda2aaa0b8c11d0016026c53d41458e7a196c08ec3b30d0a15241d5809b0e9605c408e8d4915e9047608e87330e960f940a281d30f3621bc5c6830513d105160a18149107a2f8c3eb89cc823b01ac08e409b8e66026c005818702e60514327809a830f01ac2f9809a828b4d4c337411d8e9628da04dc73d028a1d2c54d87330e9601ac0338061179e06d408e8a5d189205cc04d818718b504763218405036a0754365811d2666294a0c3c4ed207a0524250406b8e7a1d2c035835c828b1d2c54d85490e6601a2035c06b0c9e0ecc035c06b0e961ccc3138bd080d71d2c18a814500d6227c0b8818727b20e3433581ca830f019c04a80930dda190c3a58061030e10a454d85b3274e218c4368fa30fe6430c5438a9d15462a7c25c845d16b5061e388800b0c6a07920b8c74b08190516298933880d701ac0a281f50aae1d2c376864301ae08d40c68429030e2acc0b8899a831b002c31a8382828b1d2c7f486ed0c86035c0a284291536061e24e93a6828b190c3768235001610141f28d4080d70c5415a806b03ea1d2c32e8a9b0e9607d4388865d24ce0dfc0c381451cf101ae3a5818d03f2019c4fc8035028605f4a2d85010406002c54f88a5114e183c3fa91251542102c237899908ca01ac54e42038e9627e40a18685138a0b745e241ff80162a620fcc633179106363a5818c8397252c00588ac836f2c640058a80831b061432e8bc50fae2a6a0c2c99901ab002c4e2406ba31e2034405850b10d21bca033c4270e962a6c39e873300ce03540fc806b0e96109c5e784270e8e10142a48069031a2c6c58f8b150d9604740668185100a0e9422e844b162613f458b418d884e1d1c202854900d206d4061811d1892033404d931f18b644ec27681490b5620c42258c3f074a13f4629411da74e21b43cc81cd0286052441e83f481ab1d2c03384270e661cf406a8d49179e2bd431a8bd081ab019c39e873300d61d2c2138747031a491c08e8c6118ca304c6238c51036e1b5c31584070896035208ec0670e9601ac39e818d0e66047417c84270e8e030c97884ff113e1524034854103961234298883d0d3e187c98a814302c63c441d685630ad21bac27286a701d23eb41af92cd217a14bc05f81b303a21e443cd8fa310de430c29e86f283970dec5e2418d8e7a15243998069084e1d1c0e581ff18ca304c21f8d45031a21020ffc1b50e66109c97880c306c2183c379886310da38fc3cc90d51fb2073a0e5c54900d22c6c58f8b1d05262c1a035c0670e96109c035874b084e0d1c0e58a3683cb2c7c58a839b0405072e03385490e6601a408e82f913da13fc0d3815d0752445c17486c7035e05fc26c93790e7a1d1c11a889f0a82072c010876b01d6154c23a83351c55072e2b48571101e17aa035c1ff146d019e21184270e9627142a4873300d20ad439e823703aa1d2c08e84270e8e0d1c19080c706f2035c11a84051a8233cc2ab818b00d6019c6b88d3302120b941748d2b1a9635d40f2858d041e35b40e587a486f3109c3a585490e6601a41bc8236868f1cf43a58358860b1f5c62442378e960d1c207874b084e27143a584270e8e1ccc1ce8002828b2bd41828bb117921ef47b287a11f6e1e3c0a28863046e3daa343cdd91bfe0b246e7453d8c1e312225ec90d0bc1125611a8eba887f319421f8b1c823b0474211c4270d09047608e854907571ccc1d5441ba38a38da06ac4bd097e03520dbc1bb0dae06da08ec11d081d0ece3a583b2831b063462c440f8e7a)) (q (ReplayFast.packedGroup 6 0x208c7ca8b8d13a5075e3749156825b000c39f81d681d310f409680e883af055c0eac98b031a29120dec5d51d71055e1b981f702ad06467cf88231f2a2f048d28bea82af008c187839681bf037406f410d8cee1a7c1d880a081fb3e7c4118f950f1206345c689da81bf031c2368fc280db06345c689d48047008c1a9806700da00aa045ca9f153a037c550406d80461cec045806d0016008c1a88a9900da002c011835106a611c41c287d30fb63e8c7ea862700da002c36b8719000612e48fc8a9e81171ca4011406d804601b41a98a9a80db022c01183530e522f44011806d06a60b92060cf9f1e060302036c08b01fa06ec03680232022004c77288231ee609740118353138903f6011835300da404416f80ed82ea07c40dd817d0a9e208c7b981cd028650c2060c1bb1e920734831833480db01b4045c02306a20d4c5d8406d80460d4c03681bb1f3e208c7b9908d039a418c5e4406d80460d4c51b406ba0fa2efa011c06b0016008c554406b804603b45e7403b92262aba01cc8b100162552015c1571795008e0338023154a03b4033800b1796008e06080230072189a011c0c103d600ac01c803b01da2aec036802300ce01ac4f4820b03ae00747b98f8f18b501ae18a81b500d6316c0b081d9189230fc30a80cd263e116c89d406b80d63b9201dcb11069a00ea036c0390182189c06081d5069a00e455d8a5d1f3e01ae4118f57189100ee542800b163d00e601d803903aa00ec1a68635153500ee015863103aa00ac1a68af480730d94669402b805603043138039069a00ac0f64039805607ac0608bc0805700ec035808b00da05040be81c30a0e41c44b7837701f603f406e806500560c540be869f02c22fc407283470072449a015c00b13322a8c550807b1dca115c0ae802a811701ac5ed806d80d600ec00583810d96008c03389bd0be613c42a78f77105a19dc3ee8b9911f62a1a035c1eb03fe00ee03584f90d3e0a4c0e1803b02fa0c540a0816117e206b41a3839f060500ee149834d00d6008c0368a9b00ce0d34106869f09f2022c7cf803b10460cbc7ca8ee701ae4e9c5cc8609032234da045c34d131e0ba4529406d85260d340368a0909e2153c4118f95274e1854559406d85260d340118379069a1b2c0de8a5514a6033430a933308922012035c023011601b4149806b046e04da035c74915361d244e28ee5104620b43be8f730d9613a47bb86770a0e0c540be80c703a6050c072810d06be0cb480a82f30d4e01aa086c17d0e92141c18a8067116e0374086429380461d240f58bb080db022c01180670e9208341ac8a9b00da08de4e682e917c501b6365806709d23b947bb8823104a19dc7b98f950f1a4e9c013832f1dce05bc2728b99146e05248c081d3031e0be4063885b00d9022e0f5808b2806083e5ed8933126a4f62045c02301162a6c011808b041e295c7be8be2841f0d847724203837627140fcc657178907b60608bd081170dcc04541eb864207560768358811707dc6b780f51dc20134787812d0116088c3338dbe81db1d24011403b9f3e009c4b4402380ce008c600803b0182008c0338c028077008c107802305ce000c1a6803b0046019c5dd8067171a218c7db8afe80770a8c01d802300ce0c7a01dc023041e008c1738003004607e4011806700762a94365806703763d0c99989f2807707dc308802300ce247418780230716019c6b7841b1dc22904709808b0075008e1498023059e2aa2011c293018230240118293069a2efc076915f150503b683e8b028047008c149834d018203b45728c9918663cf4a018a0081db008c0be81f305260d340768ae3130225fc6178373280646ac20d80ff13fe05742848c6f148503b6186817d03e63bdc050834d01da46ac07f80dd0be23092076c17d03e603b41b981ed01fe03742f88ad281db05f40f98f3d06e607b406e85f1073203fc4fd402380060a4c1a680c1004603b41a681d5155e2c3c5278f9f036a208c7b9931f183907560b18a0d150650b411b4163a0fa287c7cf88231ee63d2459440ed95ca29e461984f1228e3d2463f402383aa0a4c1a683a9155e293c7cf8823105a3dcc3be83730406028434f834d155e24fc49e8393083603b426a816303d612c4011803f008a4e0a101c149207a074c10180c713b103b68d781ed01da27621d4c3a901421a7c1b98393148a2aa47cf8f3d1046274c7b980f503d50ea677288231ee62aa48468a44873b06ec3c49333142d0e6e1cd83aa8527030414982a3069a0e741d580030d960d341d683a912ea02821d6c1cf14690eae5588c31162206d41bf8c1e873b0d341cd839d127224ec55683ab149a0e2c6b543ab9f3e208c7ab8c1a873b0d3454c834d120223fc5c6818d10da270c7ea93d91f3e28d21cdc94112862ac4618818d13b64f645288f9f10463d5c60f429385460e74001829307360ea405084e907a22a7c83e8af887374e344368fd50736457c53d439ba0fa3e7c508429380060eac1d480a109d20e6c45288a727b20a4c4cc43ab8756281c27883d1153d0eae5c6818d0f1221b44c5888d111e0dcc7ea81f701d23b842a5808b044628e42f48dbe873b0304001839d07520284274817687530e4c00e439d8f12291a1cdcd7901410dee840854e85cb2bd483e8a9a8547019c060874c839f3e7c0a2cf01171903060a283050181) (q (ReplayFast.packedGroup 6 0xc540be809102c21a7c5f88063270e20cc16f409180e200c40be800b00de0504838804d12de088406e815d01ca0184048817500ba153c416877d1d890226005803100e2004c10789c4810b315c5c780e318c101be005807100262ec2031c161062a1a7c5f88f2505bd004e038800b0026080a02ed395272d004e018801300e2018c037817d03e2489c7d6800b00ba240c109406f8062018c00989471df211ec18a8e3b0361018e01881f1002601c403785fd014601940be922709f63eb419082d100c6214c0a1815903420084077803103e2004c0dd8071001606c40948445017e07447b988230a9a13bc5e1406f80de021401881f10026028c032807100160c842838089179201c400580a906d1018e0f880bb00c502260f8800b0286053405d895100c502160378071071101be0388031001603b2009c08903221ca403780850d6206ec038800b03f201c40dd803102fa002c4df89e513ce03a40098f4513be03044f0406f810a1ac40dd807100164ab42a888231ee61ca4810800b00e24ab42a888231f2a3dcc018850703760c842a481ed039a035432b809d063a01bc5c78c6101d23ed4089801280df06ec32b800b255a15444118f73039a0c840f68f950a9201bc07d81138cee12c45c384871e4a0b2471e406f8aa2208c7b981bb039a20943f88f95001605d4009814d17222e1459d8fb50b8a01bc1f4409d864201c40f6855110463e54018850702fa002c0d6809d0cee03ee7da8c46813b05e45c34085806205f435881bb082205b404e803102fa03940488061062a02140e792190e521ac42088507037601c4005801309d23b94416877d06fa20d40d280dd01f6124c27a83ef071a04744f3846d02250276018817d0d6210440dd816d006205f435884110e520c842a3809d0cee01c400592ad02ea15344118f951f6a173c0dd801309320cec623409d81ca0c5428382df0d8e098c04e4191811206ec038800b0322055c0d98fff028606ac0e641b38376002c5b380e900250646044819102ad05b60a1816c83573dcc41189c527da2f120d2c547253e07ac5de81ef0a4e0f3a0c8c031202201c40dd800b00263b944118f7304ba27120b7c21d042e0b720b6c1cd02da004a04ec3150a0e039416f82e5006e027400882b309221abca24415780e242c2044c031115601c4005890302ae002c018807102de0b2c0df819102fa07c47d6901f01122f342838bd100062cfc0d28bc30d8a42845e39251080e2f120d2c07100162f4436b8031037614e4277854b08ce171441188251ee61fc41cc82cb06be06fc9128063098a12fc0a183e30eba074420b8bc48323002c48240898a0e07c40be9113035602240c89263037e0b2a0c8c01f073e48c40b5416f920a4f620abc03100e215242424147872250fa038c74906e600c47bc814300e2482c0d980031eea463207bc6451d3902ee0be8547037e42bc0f382ad01ee15b4338815680e300c47bc8409006a07cc03883732356471444081ea80e3500c018c00b006202ec0b78f9f10463dcc03881470da627120b7c00b006228da05dc0bb00631cd4018406d872a09b2018c73f02de3e7c018814700da208c7b980710da6274a018c06d00622dd2036c74902de3e7c4118f9500e201b4001416f82de1ce4001816f0e5e01c40ea416f8e7e29140b7818d0e9201c453b89910aa2208c7ca83e7274d05be038898a81d3053464540cd824e0fe2060c7e9096a0f42051c4770146138c0c083d2814703dc7d6836c80e3028c038800b1f3e208c7b980bb028e074c0668bc4817700c41c440a3855601c639f81f7232201c401891b103663e7c4118f73201223c45b280a311f20282038c1f7232200c40fb8d6f06e603d40748445148a28d44478a271e7e028c050403180e200c439d83351f3e208c005859d179d02a68948bc280e300c4011854900e203041bb89bd2686135427280bb119a0aa40d280a8817703040388549006226f427284d500460ddc9a181c303ae002c482831303221a643a64071865a030401886df0386008c2a489bd09ca05bc26a82d301761a6415584190006008c0e1837703ae3e7c412878d0fe2002c4828bc90762460403882f9178606f436340c1865a00c4060833580620aaa060c00b01822ec2196c03100162f3c196800b00620de2196c00b0062008c52d8a590c2208d474740318e9200c218fc6d11f3e208c7ca86f310421f0c278837b02863ddc33b932d03760a7e14f82e4814707dc1b991af014646c2018c73500061cfc01840cf820a033a186c02324290c0e0118eec85ef0c7430342f588a2111a179c1030a750bc60118770852f0e2c14b42ef80464ada0dbc0a1036d0bb68088e1c85d3008c81642e780460bd2172c02305e10b7e01182f685bb008c17742cf80460bb2151c02306b50a4e011835c846f008c1aa41ed80460d5a026c57d0099076601187d0839f008c78541c1804633320dcc44d0fed04ce011813282f30ad40bc4183804606e20abc493038104b60118e2c821b019c95140e184822a42018c02306e6055c0e181d726860764236812d1f3e209c425882d0efa0c3c08680e101ba43a426a84e503061b1c2e086530c4a00c414e926d0323054445d86c682af04b40ab81911811055e0ab81cf05ba2efa0e7c1cf025907660ab81d913a907ae07f80652249076609681571f3e) (ReplayFast.packedGroup 6 0xbcc639845f18f9032632882b107a103062f4881d05ee026496f91c6803b300400e8aa88177192c74640a981063f2a053c2df02760b72051c373165a00741a1409d89a2138c0d74091803a01a2044c06f00d1021e170936c810b13044e7407d8aca0aba031c2af12f1013616f804d05c9018616b8f250961013616b8b00803b1cd400e8bbf003a004c579801d178206d436593331769007600e8061009a00763a4801d20fa091c5f5401d803a06ec32b801315f100763a48013003a018c819800300fa386c0dd8013010a2cac4d480c107a22cc42778215164502160098af9134249dc1e88afb09de085457b401d80de004c187831f00fa386c00e407d80263d9c50b40719b9e0ae46e8406f8e7e00ee3a4806f0076000c0818be901ae08d496a406f8e92000c0c6803a80c341f4604403b8e92018405090bb0e7e1cd405080611dca208c7ca81b5007601bc5d78bad06fe2e7a037c003171a2dd2031c01315d5018639f803b0142004c21b405d80460a9a026c013160500ee3a4803b0006013439f89d2809b028401d873500c2275201dc05d061e00ec01180a1009a3f4439f8ee510463dcc9b98a44809b0c3c01d80231fa2017401d800301421cd415a832100c60132035c2730529013677288250f1a208c2e78f73104238fc0da84e9001624b44978a47029241740b983b121aa06240ee851506d619e401680a70f9a1ee4026875280c70284030c1451dc90176009805d0e7e2c0a02ec0a109d2004c2a788231f2a1cd40018b8d160900ee3a48735007501361508134807700ec026805d064a028202ec04d00760284274801315da2c448b9873f161d013601d80a1009a41f40748b76809b028400980e915d500ee050803b00ba270c39f830f00462f0403181b51dca20847d18e3f177e01344b6405d8e7e017405084e902ee302202ec03b0142004c83e86d71dca20847d1805d134e25d44d2405d861e07f402e806b10463e54001907d00260182035c30f0a0e01f40af945b20fa028427480130a9a01ac46788d10042459c590845b164d01ae274907d002647e457c4061a71a2c0a02ec00320fa008c0098afb12e601361af924080771cfc05084e9002601c4026805d1dca208441188251c7e173c3c6806b161e293c01d817321aa07749be818f01ba02fc030812b08e63062035c0a100ba01ba031c01315e50176009805d1dca208c7b98085002641f447c8a1e80bb23e4368805d12ea29da02ec6d111f2004c83e839d14390136050801300ba01340318087161e01ac619408780263b944118f7309d212240438b1114a206d40a4904f1f81021e2748489002649dc3658b0d036a3f0202ec0a109d2122400981bb00ba018c7728fc110461b5c3688f73010b2cdc9b98a7880e301c44c689d901fa275a038c01300e226544d38a0106ce4172038c01311f2262483d899680c702840098063149245b4584406f8736028477288231f2a3dcc0098b8d070e2932031cee510463e547b988210f8613a400988f900c6058c53c406383760c3c368837b230e3ed437981430cee0a7a02ecee51042004c47c8a191f6e29b2026cee510463e540268c27184a2e34611404d91f229ac1c18a68806301c4005805d17a1004e02e8071001600c4398895d0e76004a018c06f009a040c018850702fa01c42a385490016018c04287290d623cdc7f0851101ba18941e18439010e31842298c44810f002c236918d104206542198c510fae3102042c063009a0174038800b18c6055c7ff81430501018e037804d020601c42a4800b010e1ca479b8063010a021c03780710a9201340818f3701ba0f62031c6b100c5021e02e80710016316c038805d0016318c274806f009a00c406f907080c7008c465405d8062021c02e806f0dbe070c1bb896f28aa018a043c03100de25bc026803100de021c5f1907101ba21aa043c0870e7601347728821006201bc038800b20e20374a098c410c9a3112043c71100e2002c00989511dca208c2e784e90e2201c4018800b0026256410e82170d963e4447983150305018e018806f00ba0194838823d1ffd0176037871100e2004c1bb829326850136037803100e2002c5ed89c48027004c018850700e2002c031804d18ca2e4c0718c5b08a63122026c0630026055c018850700e2002c037907112de03740268c5108ae15444108823105a06547b9877d00ba178c0518c4680bb01c4018896f0016314483880dd011230f2026c031009a01bc8388087047a03744b786430a0e01c4005809d00ba0f5c2f18091188225244a6845710f21544317862d10463e547b586770d0219ec11781cb103220e42e3829304623712048d3ed0122109202ec103001601742a88821104606547b98f951ed619dc25883a5084a31040448c34813b00c483880dd12de141c038800b1712115c2a88821104620b40ca8f730efa02742f18b8701470324087806114510276038803112de002c5c4907101ba02245c2408780e2002c0438b910daa3162043c03120e203744b783770a0e01c40be800b013a312c5f1845727da03244108823105a06547b987f90efa021c7dd8c3900c2178c0dc409d80e2002c0718b6681230e94191882281133b04921406380e200c4005806f17b6279c031896f13c1018e0188bdb00e2002c15289de80270224005803100e2004c10781570062))))) (q (q (q (ReplayFast.packedGroup 6 0x180403c40bd807201bc0118fe51b0d003600680bc8377003426e41b9801a13ca0d9c00d1fe506c60069126835f003411041a7801a47420bdc00d1f7d04ce0068132822300340884117801a045a0afc00d0d65051600688ba826b0034916412f801a1daa06fc00d0bb103260069088818300347dc40a9801a1a52051c00d206102760068f128123003441a4079801a15fa010c00d004100e63a4874b001a028c18b81fd028a0bc41cb83750e7e024c04e92530a0e148c054817b007202440af807901aa4cac01080c1025e02c423f8135088500e655280a3062e07f401c814505e20e5c1ba873f06be037c03c8b7500062a3c54b80c91525037e05181fd028a1cfc6ac814301420304274800301be208c2e78f9509362b6c9c68a98828b00e40518317028a3f4201cc74902c6028c18b80931ab20ad401c81fd072e0a0c14786a301460c5c0fe873f056a024c88b8507097a08d48cc40c5a53638d415d8db881470c6c39f8749034e0dbc3a580c50145069e0b19240826b058c0fe8397051608d40b181fd0611031618d824103fa03141cb8135082a057c1168595034e3a34725824b052d06ae7408e9f049639420d3c0c5026a09040fe841502be08b42b0859524ca15e209ac1fd018a0e5c3a4812d2332488c05794270ac615ac057828304a23bc47af81a6825b1d2409a40c5848204b43a480c481130224546404382ca05a40218fb0834b019c382874c80d30ad403441a192160bec17f8a3683232c540058a7e80e306442618070832336246c582b71b09063e20c8a86831b2a6c17d8a868313141c363418780462a320c1ccd1212e32920bcc977089d05de4838e5904f62e6a0bac1751cb20ae46cf41759a5a09ec15c8d5282c70bc40b1834f02b9059e0b3890682b3241c73882b902b105b601188a082cf39c415d8ea682c70e4c09a83911c0a1cfc1518393028a031409a802302c6377c8b58ac71b1e0cc415c8dfc82c71cfc1518393028a04d470c82c70576363c6fe816306622b1a0b1c0c51bc63da41c883930046035c7588fe50126445c27d86c682b334b46d14145826a008c39f8003173a1ada062c13500de04d40628003072205141c98163017e008c39f8b9d1fca05649648e1f1c5505660118067145a2814515827f14610516062813500060e44011873f173a0792062c13505e20d3c062815d028a0e440ac4145872238e2062c0c5026a0be40a280d703fa058e7158dfb1c3e069a0aec0030c2618445f440c5826a0e4c69b813505e20e440b180c5066205741c980231fca361415c8dce82c704d40b0c3931c55057617881351c6a03141c98dd082b325ac062c3310189055e2538536829b0b1c94d4149858a0b246de4145826a01ba062ce031bf6051413e80c51aa9051673882b71d0104d639f8234823b04d408e8145089a115c63e41458b5a04d64fb813508aa11644f9413593ee27c42368c78823b320c264846318f5044e7288e9511923a7a070d0af03d503467728ff50951019606880651205034600588a480f7086c10b919a80cb01941c9821b1c5615dc03283910ad21cfc10b82190c36198413380e111b1019603285770436085c2b48521233101963a1821b042e4b5c8cc403ba3fe08a401e8908807309ac9d78264803f0c34181909b0459006e2108be2802b0edc6dc82c12535003601d85750ace044c30e921101a2044c00d803b0aea159c30e921100f601941d083a30afa003401c801f01aa110c143843d002a239c1b894270a8608b411883190d460bbc093826b0d861ae41dd40d1a44601be1c98d368077398c01cc1130e92003400d80d100ca15d400f8567002a047407f8373026a239c8e4803900760d3c30e9222807715d42b3861b028900e608e806501fe0dcc00a801f0036003409a88e721d213540e18039073e159c118803b02ce0b5428c82ea8077159c0068231002a007c00d813511ce1d2439f811d00ca03fc1b990e909aa257c21e844507420e8c2218625073e01bc16c84b10142247401d88b3065622d2037c7490aea159c00a801f0036003409a88e70e7e186c011811d00ca03fc4af837301a200e41cf9023195e45f4050814900de0f240c38898829321f445992d5115d04d63a485750ace0524006801b01a201ea08ec00d0036034408e807b0e9215d42b38148823b1d2401c85750ace04d408e81498e7e186a09ac01b001a15d4a1380390ace08c411682ef0e96081a08ec00d003603449118067040e34da03dc00d0ace242466a8023046100e6089874b02261cfc0898749022600e408e800d0aea159c30d807b004608c469b407b801a159c911807b046100e6006801f0036005409a81f503e600e209ac1490e7e04d20a4c135040204740a4807b873e003400f801b002a2fc448e806f00f505262b385750c42003411881458726488a09ac20b023a155c03380650aea159c21e843b0e7a18dc1468619121100e601c801300f50476006801b01a1044e006801f00360054482800b00f5043e7108e2f0582364a07ec47b273d03ee3469058817b09c405e40f78a8a184c078cc4300162b22077c00b158903b60768e991d3e191c75040ed81da192c3248ea481db03dc74d40e981aa0a6a066c0cd07fd018616c806081cb3fe46a740e380d22a5206fc54b23f22af206ac0f901e1021606a808481bb175c9d540d58996) (ReplayFast.packedGroup 6 0x8c42f080750e0a001c10e85f5055b0b4c6a3421d80ea061c1688906829b05341db41a18d8a061c2c88595004615940d08edb16f906862b285950b22008c0c385ff055a0abc173858f0662335409e86c30bbe06846c181ac8343061c2ff8331043a1cfc0d08e34843b061c2ff83310046087414942e78b2a163c0c385910bfe0cc47008cd482ab3a240148e931b524a540c582c702aa1e0c18342e1834a000a16ac0ab031904fe16282bb027d0b4e16982c7057239d2169cdb305763692168c1d3058e0b2e6968d9e85873fe474b8ddd050a3a8c2638d7e84030b0c160820119ed0b0e7368e471a12157473742bd9d4e36bc1608e708503095c03e427787be0a020f6c0ed00050596137816482931b7c0c3802319c6338471c87011d7a052415f8ead066207b413b42b79cee0aec735421b842e086c8cc42b1a60e14ba155c6bb222d0a9e12c9264854b1014005842881970f9406542a384fa0b3c0d242a18dbe4fe214fc52d01b5032e4cd80cb1565018e053806303490a6e16e81a4852f0cc411b42818b5217341ef883b107e1f8c3b383f30196156a13fc5850b06160476c427d85864b92133cd0d1aae3a3c7468d7b098e3a22030cd0d00c239da132ce891a1a3a344648e4a84c737046e1841d1a5d0976041802084ab09cc03c4247830e124424982af048d081610291a90411094e623825180162b32124c0231995091e64d8ca10582327a11fd28107f108f60508a570016282a117c46108da2672053c221014e04ec4bc81a4827f2e847184139827e04e4172422b85ce39040d241618e920582055c2550add00160558005047d08a611583d484430b7c24581a482c31cfc11a8160843b00e40eb822902c2075c10e81a5044208ae381823484533f948cd4221a3364b1c8cd80a10a3a4a5210ec03903ae466ca1f82b512f23d34245416182c2466210cc099077d085609f82b2842726c40018b5908ca26ca107c4d11e69007e13a85630ae6007a101c59b03ff010411641fd8bf6166c31041f98c2223a203ec2290456002403e41e592464eb20dec6632445069633e874916cd05d644d85f92331057e0ac815e818315ec06040bd82b202f20b7c4f91a79003610d800c82c7086c0de415982de0192099c05d026505461388020820f0a2c33440c181820542082c1051a22041c67a4105820a0692054c12f069101d603a829302c607e403ac17500ea0be45f380370046377c2c4818722d6085c38481e51e4e056430280a883cb07f438586fb0e1205d403a80231bbe45ac79382f9030e05640f283330a5e337415c8ca883fb08dc39d816283cb336c15c8ca682eb05d403a82f917ce00dc2c48f2922d6061c5f380070bea182403a82f9050e162412d81e50e02234c14941758c1201d40118ddf030e45ac793817480eb07fc0fe404b84221ebc40d87ad0ece16a4025858507be23242e592d500e9044e68a8e951ca23a7c08980cb12b508066d58d9d0aba36b20ffc39103fa0e4c6f441fd8e020a4a054c0dd015107e63a48292837b16bc0de41f584be37520f6cc2d0a6a3ac20f5c2b7058a39d20f3c1e7058a0adc66f41e799820aec65d41e583ca3a0473882b91b5d07960ed81dd057236c43228dac83bb39fc3228e8283b739cc3228e6e837f0c740c4409f87ae027a0d4c19b041904265f189cd08c611346404107820e33ba082c109020906962f78d7c821f043c0d28da5057e36ca0d2c2bd1ab906563438c9d1b2106366ca82531c4505ee033927282e7133c26f81a8829f053c4f1817188ca000a0a7c46308c22792077c6590005039e321846108aa03bc07340fb830e42ec5f140e7a5661154620408b81160c841c0823681a319840d2408b801603ec55481710e6207fc068800b01f62aa40b886b10dca019c1c0802b1146061c00180e706be1c9c9e18625154211542a88821104620b40ca85cf0fba50d4543831d01162a8c7c581bf0d06470c28586cf0d9a182c3078499029e079a045c067070200ac011806502f6022a073c003001603ec5548067070200ac0c380e7031a210c25d843125d9039e0058067070200ac07d8aa903fe03440b8831d01ce076c55140e78d62019c1c0802b00460194073808b8d62002c7f893bd27861894045417180ce0e04015800b1556195466940fb80ce0e04015800b0e522aac32a912e81a303ec0058aa3060a002c0c380d1140d03ee0ff830502e217cc0c382fd01f6189a0b8c7310be6061c0b88f9f10461fe417e91bf028607941af800b004601940ee800309f21ac49e1817b154212c422a8a9f074a3b7a0b8c5b70e52061c2f982fd01f605cc278800b004605c483541e7a4f20f1c21741e5830e13c417e918a83bb1ac48a14187830e075e3a48162830f075c005818683af008c5b341059afa04146ad41d583860ddc8da41d39cca3a9c13d8d6083a33964738827b1aa500c609b803118a9073e01e80370255073699d862083973e1424c41bf9dca1a0c97d40618492392a026c4f90d3e013417282df0bd20182072cad90016315a05ec1b30d8d01ce17580e480e34a54050406f80de466491180af1c3e3d7c06c803f1bd604640928e8f1af636a47448d0d1d1650fc039818b1ced01be0b080bd02860e440378331072601c2037c391007202f40378e1f02860d3c0118a2707263aec5ba861516d502f61c980bc837b)) (q (ReplayFast.packedGroup 6 0x1d5494182150a5d00c600a8f23252a39dc159813d22360314299873f17c6000c11e8613259208243198030818b02843a68555047a143c96540bb8d1608c2052c59509f205bc02686288037063400d408b939a4b545f140678e7a1d1c3a58067011502262ab808881170a94747408980ce37aa03ec597275101d623c83bc80e309ac11d826d044a0274099406f85ca0ab40d2406d802a0882034c25f24fd01963228e9080b702ec745404b802a01c2013c015004e016c8cd92230bf61bf4025405b802a37ac3a48015025a466405780d9007e035c7b680270d7a00547468e8b072a02fc3a5803903ee0484686806d07fa0f8416a8b5715122d545118ae91cfa13c40c5937c80971d2486f4027825a009a021c0151bd5009e0a38026805b1b949fc4027802a46640138337067a0cfc91180af1ebe00546658ccd244600b428b80770966005424582df0e6a0222016c2df002a122c6658ccd0a5e00541cb855516e200b4546801300de081a016d2230072035a013c0152332488c7ac85730a5100560eb8014804700dc8c94015802a0a4a00dcd1b248a340200ac02d00361cfc38286f90e0e1c040c380230086009c66a805b009600540bd819d0a8e0b4c0b4404b8e021c1c37c87050e7e00b400d8043004e016c94d8cd5030e008c03283b7059201a4257804b030e0b2466a80671c4e125c03a820b036e0494045813718aa38a407d407583e2035a034c187005a1c0438280272536008c00d8cd50e0e1be439f804300b601941db82c900ce08241068547024a01dc7138df5092e38a45f14065833a3d3202dd29b19aa061c0a680c51c6a04ec162804b997201da013c02d00361c1438081870046012c02d8065033a009a032c0231ff20292013c2ed26ce009c0b3405b8046012c38087071ff21cfc11b80410296048c9ab80750e0a006c01680430df243cc09d812502420d2c032817b04d60a4412181ec8097008c03a87010e0e1c1401680430df2012c799803d00b6019601e85471ea1016e383873f00361be4011806500ce016c105404b80463fe40c0821d03a607d4140804b10aa161c13d8e5f1c8a3984683824d04ed012e0898d5e8087010c011890f030e329466b82c1274a331a021c18719aa4a6c0ec83b7059232da016c73f0036012c11b832f0e0201d4011802d00fa4d5c021819d03d20a1c034873b03ba000a034c7290036012c39f8067046e0cbc380802300ea1c14016807d0086065c199935703d20a140f7820b050e0cc4176819b0286061c39d800301da11140928069050e2e6c0ed82bb0586345a034c613030e002c03480fb1632174415d81da80fb08dc1978331030e010c0ce8b7c8087008c033820904de010c4de402d8e7e006c025823706621c1438387010046019c03e813f02f6067401689bc80fb08dc1978331030e010403e8e711d4e067415d8e8080fb008c03381650411012e011804b030e1c04382816d055a07d47fc80750e76000c15e807d1d463a5c68b86451d5215741438e5280fb061c06882c100fa076a068c1871b5a19146d8807d850e080202dc20902221c4a025c73f0e02061c11b8331021d010e26a8042805b135406840018fd61da4000402782ee241c15d81d280371cfc11b804b00b601f43808027091a008c65b8ff9121e091c0c1801b19a1009e02587050046009c69b8ff9005a02969188168805b009c03a87010e0a00b40258d3702923da2013c70100fa009c1988187021e05f439f8701030e008c7fc8df502e6361c2d8800b014905ce011807d0096009c0168707032a04a40b980f9103d06560498dd48303061c0e981d105820b2a0bed191005905e6334800280971c1c37c807d00b6012c380818702f232ac6568c2d032905e603e9197004d00b603e8701030e00b40bc8027015e43cc311819482f300b402d807d0df21c1c025c023004e05b41988f59195a1d540bc402d8e0a34dc01680750e021c1403e817d030e008c7fc93570482012c0b68d3f1a8634e469d82bb1bd207d412b8ced030234d2025c02700f900b603a87010e0a01f40be81a1004e008c9ab82411ff2061c0b68de71bee37c46f682bb005a37a40fa825719f2012c6ed41a18e0a34da0becd37030e009c0b68d871bee0b046f3416d866205b202dc73f00fa09e40c3821f0e0a1c0402d8237066237920a4c093055606fa09fc1870e0a1c0439f8237029207ac09f8e428247008c0e193eb0246072203ec07d0e0a1be43838701030e386465a8cb31bae0b2415f8d8f1bfa05f4616889682fb1cfc14b413b80460b6c0918f4c80fb1c1437c87070e0201d40118ff900fa090470b8cb51966385413f813b1c0a097c12b8cfd1bc2068401e817d020643aa0d0ccfd04ee350209dce1900463fe40c382c70576363c6fe804102761eaa0c0c029009505f601483df0b79052e39082ed1b6901f6011807d1ed21c1438082bd030d02960458a03029606da006c0a504de003203ac1d700ea1cec149414d829a38d203ac1d700ea08da068c18102fa1b8203ac1d700ce06843a686f90e0e034436286bd00ea061c1688b7d03ce0cc466a8187029a008c0ec82db05a701dc91841e7830e079c19882d3197e0b1467542d399720b1413c8cc485a3075c03a86bd0d8a068406882d1066238d2168cb7d030d068639481d7052501d60eb81a1030e008c49282931bc6) (ReplayFast.packedGroup 6 0x19c23d8f2503ca30d402ec3df0312014e09380428023019c20f801123c2044a028c0051566004c078404d800a2f12025c17f1e7100e6002936b08c2119c0a4402b800a00aa013c00501750076068800582ce1d24002401188420792002c0430e9600740968053028e009c0288833009608540c380050e6a000c0268011024e047c01c805d00be05ea02ec4430b4900e6096873f050e1f940fc813a8023000c028812d0e9600740138053009608540c38005007203b4300828d025609c493f805d0ac2004432092871b950136026802680bb1d2c0298113004e085c002812b039e0084079808105e9016e143817a80a3014c3a5802702da0c2c00e804b030e085c139805b00e20174373805080bb009c10b814480b71d2c00e802700a6012c0c3827102da089400282ef042e096409381a70236025c14e811300ba1b9c0dd84030c7a0bd2029c0050e9600741b7804302320484013821700a6165473d8bf911c6096c03580a080a7001439a874b003a0dbc0218119024a009c01e8217232e16fc72680d901d2048c0c381f7052a04bc08b814b0b72147c04e859f0e923c541078a24804f1d2c02d812d003a014c03e86df00ba001401c806705d24cdc0a38027059d01f603e8067029a014c0578147004e3d7c167407d80fa051c0138243022202e203ec16100a601f40a3802705b9014e39a8053000a00e40a3802702d2380c7f2806680a7038c0028039144e0b845bb8f9f10463e545c6873f16e9001600280d7025a019a002c053000a01362ca822d02da0c3c3a586bd01790016029800501ba05b4187874901c21f941438833050a017c3a5804d28361102070c0dd00a620cc3a5941b0426044a06ec0dd00a605b4187873f24fe15842cd8749054e03844d6800325aa2d0a070c15d03550376286800580a6059c3a580dd11c2158401e800481bb00740258186818320cc11385c9043d02f601e804100960b92029c16701ae1d2c00e804b030e0144301816d044a085c0d986e7028a027428f8525044602f40218147040e050428380c100a60542060c19f03d2065c2dd40bd8086051c10b81fb003a05b40258051044a088c0c38603017a0a3414280e122d60274373814509a6057a05ec04303f60074025818702da088c0f991eb042e09c40dc4051803a085c0b6830b044a012c0c381a5038e05dc11b805d044604bc06080510c0202f2060c1a70106081a028c16d0446085c00e804b034a04bc1858187044a09cc11c829d00a202f603880a1828a03740d980c080b70dbc00e404d890605f2025c16d05b20b3416b801d025a00c4025822500b6013427c82730179016e0b682d705b2028496f821e809720cc790804a802b005402d4065802a0192122c01504cd086e00a821a80c7005403140a7802a029a121c0150545018600a8060847b0054158423b802a098a115c015045506f600a81bc82eb00540ba4057802a015a054c0150151075600a81d48077005401d407b802a01ea11bc015239508ce00a8578846300542af4221802a08ca10fc0152529087600a9086842b00547ae4117802a045a100c0151de507de00a91e483db00546b341eb802a395a0f3c0151ac9079600a8e8883bb005470541db802a39520ecc0150e1d075e00a8eca83a7005474841d1802a349a0e4c0151da906fe00a8da8836f005466641ad802a3a1a0d2c0150689068600a8e4a833b0054712419b802a34120cac01519f5063600a8d56831300546864187802a0d020bbc015072d05b60bb80a10e7e06240b68749030d062600a8ff91eb6079494a4187802a3fe496e8f410d4a4a520bbc17703ca05dc7fc8f271e4105de096873f02db00540a38e77027605dc0ae81a502da0ae48b58da88307184c54f4181802a39da0bec11d022505ee00a813b0c2609920bcc0151d1900763a4873f025a000c0b9801c82ef005473541738c2204ea0b7c0ed02f105b600a82b7026d05a600a827d022225e20b3c38f0085059600a919a82c70ca454c4159802a484c7464157802a09120aac14104b9053600a919882970b34140414980162af209fc03f01b104f601b82a704b21584116413b802a3a3a09bc0151d25044e00a8e8a822300548b58113233617ec0884133802a144a089c6fd022608d2091c0151995044e00a8ccd1996044437e85f7185a1d1c0ab41118dfa165c310410f802a33342e14105824a010a07dc0151af5039600a8e0c80a705fc02981ac81a3082c02140c5862a062205cc01512f20a6a052c01507ed007e00a85e5003e238c1108dfb2331007e2ed85e500ce08b47bf801f00820b92033c0152445007e2ed81590ba617941168f7f008200c400f82a904a900c600a8908803f00540188f7f0b2a08b4003801f121100c600a8595250217a44848755014a3c8c94a8031092215cc13a8007017202d411882e50ce6012c0e0852f00ce154c2f285e90b822f8c07286131792002c56b927d157d019e082812b139900c600a85e9014a3c8c94a8e770bca09049408031055a0b940018b9516f6019c5d284ef018a2e2c0338ba50e7e4e4c5d340c5802a002c0aa8d0c806300544848217028a180c2ca8163250200c439a87331b4e0acc09e911b06fa02ee00a82091bd500c600a92810bca17a40528909042e05143018f23252a1704018870f014200542ca80bb0492242410b81450c06))) (q (q (ReplayFast.packedGroup 6 0x4433380a103cd004e012813b0006184c308802f0002037400680f700760104009923126ba0792020c0250276000c30886130076000401780f700860374277800d00ce05fc0af82ed17c601040a290bb229205640a18699043d01060178025027603dc01680030c260004014847f0086057c033861100760bb45f1817f01ba1114915882d0fba047c006800b048a07941c29471201e0d7c8ad83a6807709440b6402f8052009409d802d08fa1cf40ae40298002037400680ba80030034000939f004a00b4000812b006204ec14681a8800300b423d8003001a00940338031027600040148f7f00b60392014c00d004a019c014826104ae05ea014c025027600c42f4805f01c9000601680250276184c0178be308f211141eb800d0312019c018802901820604000821f008208b42ca80e5050e04a2000c02500ce03040c0813b0c2618340c4802d020619dc00086bd046500060008b58805304ec309860d08f211ec22283d700ce040c1208d0f0cee0b8c0c080f70003072c2e88029075e062c000402f804a04ec3098611001a13dc34f8fb103210036012813b0312019c018802d106601147fc85a1048200bc1eb800d00ea11ec1f883eb01ee000c30980e5051a0a1c0c680fb020209ac06783110026063a006c02f004a019c4198031027600b4095828d034e000c2f3800c805f00947928066804b042c0b280251e4a009406e80610295009604d810b00b200b423d82350dfa04dc37681650b36135c1eb806102f2040c0c6818901f6074c02485a3004a00ec4198203056a079401781be804b160c12080250e1a1da204dc0d100b1018604d810b02ca1b142f4805d0b6a018204dc059005a032c02c866302160594807859b220a0a6202cc09b00b2198411a409b8136028c05d80dc8147026c02c810b02ca0f5c051803b04060ad43da86bd026e087c5f1823b0dda00bc0f240a38bd2016204dc10b005a04ac0b2807b008a3fe479292df02b6035202cc02d0256042c0b2859b024606dc03d80ed008a3fe479292df085a13dc7a78059022a026c3da8135014602dc087409b821605942cd80ed25be3c9427b88331ff21004271871b024606dc016812b085a01641208045026208d4310805701363cac29880f502bd026e03d81e1025e009c14787370135045628c85f701920732085c10b243a08d438181b702461bdc06d81ab0462468c088812d00ba0a0c136831d0626009c0bb82af03a9044639e8234821706ac016866501da04ac142811081a300b4065c11f008500b603582210216045401880cb01a2010c14680b50aae050401682891b4d032e06580d180d6088408a8031050a06840c4810b0cce058c1268178819701ac1108115021603440a780310512031c396848301fe0072063c06b031a06b406380cb240a0d8c21a414f84e600c2068c06b0442045401880b5021609d42228043021a120c0b0896f01a104560358221021604540b285fb050a055c02e812d130e06f430e411580d6048c08a814f04690456035810b0b3611141108115036e053c30e87031e56054c08681e10039053e332810a822b01ac0858665243903960a881d280af015c0b1811508f606741348f25024a039208ac12d0e8e0452072c0dd032a03941ef81dc829706240cf8178822b015c332813b0cbe190c0a583d7031206840bc81d30b0204520a5c0dd1e4a12040a5814f085617b4273818882c7015c3328067027605e40be80dd03120f7c0b180111e4a079a0b1c66502f20f7c0f2874702c505f609d81790b02190c1eb81a10b52172c41c8f31042206220b1c06710663fe4135831102330344021405781da1d1c02b81b9026204ac08881651e4a4b7c4198ff909ee09ac1888401010e05f427180270a36058a088c12b001a16641dc8659016a17ec31080f905421bf4381889b036604ac00680b525a617ec03d842d023201e433a833d022106e6076819d04d23c941358313093d015e076806b00ae47dc085c1890226042c0c641b39e4a04b2043c2e3010d04a617c806100b90406094810100d506ae33084cc8353000c0d3c1130c8e074a0cec1a7033a010c090805d11c608ca0d3c19d0086048409286c5106603b20cec04300ba048411886c503020624127819c834b41b40a6419f87be07920cdc113032f05e41ed81e481d3198407441518c8a05e20a7c1d103ae0f7c0e4414b8336076c1ef81ea8293053c0a5814908da0542006c669051a00c2002c005001906460028252831f001410240cb800a032a0c3c00503510616002927282ff00140c8414f800a053a073c00501cd03c600280f081ef001407b417d800a24da0bbc00504dd05b6002840482d300144de4167800a22da0b1c005102d0586002820a82bf00141044159800a2e1a0a8c0051889052e0028c42829300144ef4147800a31320a2c00515650506002874c825b333c134805c8137001404d81ac8233134c7a74111836e14ba079c09501b903b609983fd01b903a6332813281c700142ac853e81c300140b140dd8cfe00145e140d1800a083205ec005179d02ee089818907ba0792050c3df03d900ce019803700cd02760ac81a080fb146c0e180da80e308ac35f824280c70c34031406b800a061202fc28704d50176002818e8023199c0bc806708f63c940f2801100be002c02e8abc80bf0014008866702f2) (ReplayFast.packedGroup 6 0x1aa011c0050c4100860028234803b00141e2401b800a169a00cc3f901b9005e04680dc802b025c06e40138baa0372008c08101b9003e1e680dc801b140c06e400b8c720132003c12b00d5001600280290016001c033800d10661684000803305da0862006c0010016001c0339281006600140358015001a08b40078073013204643a091690006006c086400f8016001c033800103ca4a040bc800501ba1cf41ed81130e76121a006c00b000e00c40338001000a00542cf81d90542003425582ed0b150036005800700ce167c006822501a6001402e800b000e0004033928102f2022c060873d030200ec09e824b1a9900360058007006200540ec82a1002e1b64100800100ce4a040bc8033000a07d40c9816b00de04ec063800305160192005c00b001a0042005c007001e044c0b2859b000200dc116800500161d0403580410039002e39e800f02260014005400f800e05942cd800100d200dc1168023024606dc03d8005002a003c37e8665002604e4010808301120462009cf2b2435003e332800702ca166c0008037045a096409181b7002a135c90d8f2b01660a62006c00700f6000400a86df0032008c01b859b0382004c006800f04e2048c0548413007e4d0430e400d800200640118037000e01ec2cd822d001a0014014c73d0231004e39d80010032166c01b822d000a1cf4009801d81ba026408c401380060014009806a80331cf400e8113005200640028085023a03fc0174029800e00740b2801504e206dc09186df0e82006403e8377033208f200ec665000e059400a80050112120c00c837701fe014200cc005003900460db812300ad001e06b8005800a001c330805f000a004402481648023001c2668005808600f4021801102261cf4002873b0072000a002c04f08f200a40028123000e05940db80150dee036c027827108e605d400c812d0a5e07142fd80450b320ce423d8043005a48040f885050096045c0c28046809f0014014816502560a14096404588f61872016c0050052059400a8007036e048c37b80db0086185c2cc804507fa471c19c811f21d2009a002c029002a001c37b808d012a1cf40b281b70246036c0b2802706ee0012014c0070b3600a402d80008053010c008873d000e166c03d8043002a06dc0918029000200dc93f807f004e00b4795873b0c3900b60ef805280530374003859b05da01647918132800f017c014800700ce01dc027402980be019c02180dd1e4a0794014804902f1001e02f803100ce086c021801503b20a84003806103ca00b406e802902f2165406485d7045900a61ed8028805b017c018801503b20a8400386db0dba019c10d8075005901de04b800080eb165406f822c805b010c02f8031043a00540ec82a1000e140c10d806700c21cf406684e3002200c405a8017000e086c089812b005a0254001815f0cd20a2c0d8407389ee01ca030c6db0dba00542d092df077a3fe441980c9010e037c04b93aa80bf00f4021402d8072459c016405b812e49fa02cc09324fd015e00a86f701b5014e0f081e3012101462a3816701c60a7c26c8326809f1a64903404581f211cc017403f85b23e92017c3cb1e32441428187648017002c03540158a6a00fc96f802f009e00540cb80dc802b00bc01f8703009e000402285170a660144021811b0062111428d8097012a00540af90e503de00b4083800280a31c0c01f8001008a465c0908e2a809f00fc024d2810001011629a803f25be00bc222853300d6010406e81190dfe141402292810b2a0fec1e581090bd207fc10f404580d6010406e844525be046428283fd07f2026427080c51ba90106234845f01e100fe381803f0149002e0a481710006002c11780f0807f010c033803d8242000201cc0dd00721174078402f805e02fc38180670a6a4b7c01781130a66000437f80530077480c1e0821f030e010a017c7030a6a14cc017873b000604ec07b861300a205fc0a28be3036a330a017c02f01ae0632017c02f0e0600ec70f80008077044c0928e2a805f1cec001800b00521c0c0c18d408053044c008c12700210096554800b0179006e232845917c10066136805d003602ac6ca8d12802b138c26a8833047d00360478154800300040068015007e12dc2cc851d091a13dc06b80191c9a036405680b1005e009401480eb09c6138426d83cd07da045403b85c30a62128c25283c5033a06e4247806d04560acc15781af0622057a017c2351372032408740298002003400a80d7096e147427b888703390096332800c802b000401280ed020a0052012c00d0b1e00940008015024606dc1148fd30a56041401480250006044c05d80dd228200b607380f10896051c0058ad080530094088800c804b005400680e901fa037200ac0d700010036000800d01ad004e2358112801b0034001813b0022005400980dd0002013c05d401380220004006819d0276000c2f48014801b0044000800d002619a42f3819c80270004009814d001a0a1c0ab8025233a0172012c0af027d004e0068011000200f400992df10663fe427b82410bce221c02b866909c61c6c3a384f7110e138c86e90db01b2057c056829103dd004e076919d11c50036000800d007e3c940d24011820a0002006c0dd001a199c05d400d800204140764001805a009409d8189001a000406e80290026)) (q (ReplayFast.packedGroup 3 0x20cc009890c8023019c1ed81e50b4213aa001c0ef003a00e40fe85fb0046165c2cc8045007e0104001819b007600dc01a8011007900e60b2813d0531007e01c86bd003d005600a80e080070c840318002808f01c4001401f803e000a022c0b9000501060538002807f01b400140218c86008201ec11701c100ee19f80e0807319840014037866e0382013c1a302bd00560bc811303ca0f6c00c803702d2009a007c00d001d001e00a80068033135427180188027138400c400f8026003a00bc01700220242007c00f0031005e00b806a802b00540354011802201aa01bc0f300d500be093806a805b048403540298236) (q (ReplayFast.packedGroup 2 0x68c061802d00f600bc0698029001a006c00e81fd0bf601e42cc819b000e002400a400d805a00bc089807b0052019c019817902de097c008828b1066006400b80268013002404e805c80130154932856d001e027c00480350fce011a001c029005a00bc0698113003e000c033803302f20044003800d24fe) (ReplayFast.packedGroup 1 0x5004a000401081728003000c00080d3004a0c0400540018002010a001c0c300550006000802d0006001c0b2803104be483a003c0030d8a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30961 : (runProg 6 (evenMask 217) (s30961,get4 s30961 0) p30961).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1.H1 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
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
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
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
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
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
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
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
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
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
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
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
  have Z1413 := (m.sepC 27 (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1593 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1598 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1664 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1667 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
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
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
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
  have Z2180 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2198 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2199 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2200 := (m.upC 41 1 [45, 57, 9] (by decide))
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
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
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
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2235 := (m.upC 42 1 [46, 34] (by decide))
  have Z2236 := (m.upC 42 1 [46, 58] (by decide))
  have Z2237 := (m.upC 42 1 [46, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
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
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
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
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2638 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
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
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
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
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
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
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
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
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3926 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z4001 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4141 := (m.poolC true [13, 26] [16] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4421 := (m.poolC true [25, 26] [16] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4489 := (m.poolC true [26, 41] [16] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4497 := (m.poolC true [26, 55] [16] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4505 := (m.poolC true [26, 61] [16] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4509 := (m.poolC true [26, 62] [16] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4557 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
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
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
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
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6257 := (m.poolC false [15, 29] [40] 0 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6585 := (m.poolC false [29, 53] [40] 0 0 (by decide))
  have Z6596 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6657 := (m.poolC false [39, 53] [40] 0 0 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 24, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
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
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  intro h16 h22 h24 h27 h30 h46 h64 h78 h87 h88 h91 h102 h124 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u86 := (R u22 Z1095 22)
  have u23 := (R u87 Z1148 87)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s30961 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3682,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z822,Z4903,Z822,Z822⟩,⟨Z1888,(R (R Z5700 u27 27) u91 91),Z1888,Z1888⟩,⟨(R u113 Z2720 113),(R (R Z7353 u16 16) u30 30),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z174,(R (R Z4002 u27 27) u91 91),Z174,Z174⟩,⟨(R (R (R u22 Z1121 22) u24 24) u30 30),(R Z5067 u78 78),(R (R (R u22 Z1121 22) u24 24) u30 30),(R (R (R u22 Z1121 22) u24 24) u30 30)⟩,⟨(R Z2097 u102 102),Z5838,(R Z2097 u102 102),(R Z2097 u102 102)⟩,⟨Z2964,(R (R Z7648 u24 24) u88 88),Z2964,Z2964⟩⟩,⟨⟨Z348,(R (R Z4472 u27 27) u91 91),Z348,Z348⟩,⟨Z1430,(R (R Z5254 u27 27) u91 91),Z1430,Z1430⟩,⟨(R u107 Z2275 107),Z6783,(R u107 Z2275 107),(R u107 Z2275 107)⟩,(R u128 Z3197 128)⟩,⟨⟨(R u107 Z551 107),Z4716,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1625,Z5606,Z1625,Z1625⟩,⟨(R u49 Z2523 49),Z7159,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3412⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3758,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z907,(R (R Z4940 u27 27) u91 91),Z907,Z907⟩,⟨Z1962,Z5733,Z1962,Z1962⟩,⟨(R (R Z2785 u86 86) u102 102),(R (R Z7423 u24 24) u88 88),(R (R Z2785 u86 86) u102 102),(R (R Z2785 u86 86) u102 102)⟩⟩,⟨⟨Z192,Z4120,Z192,Z192⟩,⟨(R Z1276 u27 27),(R (R (R Z5131 u27 27) u78 78) u91 91),(R Z1276 u27 27),(R Z1276 u27 27)⟩,⟨Z2195,Z6094,Z2195,Z2195⟩,⟨Z2989,(R (R Z7679 u24 24) u88 88),Z2989,Z2989⟩⟩,⟨⟨Z390,(R (R Z4498 u27 27) u91 91),Z390,Z390⟩,⟨Z1466,Z5281,Z1466,Z1466⟩,⟨(R u109 Z2321 109),(R Z6849 u30 30),(R u109 Z2321 109),(R u109 Z2321 109)⟩,(R u128 Z3239 128)⟩,⟨⟨Z605,(R (R Z4772 u27 27) u91 91),Z605,Z605⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5634,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2558 113),(R Z7218 u30 30),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3465⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3800,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z989,(R (R Z4997 u27 27) u91 91),Z989,Z989⟩,⟨Z2047,(R Z5761 u102 102),Z2047,Z2047⟩,⟨Z2834,(R Z7459 u30 30),Z2834,Z2834⟩⟩,⟨⟨Z249,(R (R Z4206 u27 27) u91 91),Z249,Z249⟩,⟨Z1317,(R Z5163 u78 78),Z1317,Z1317⟩,⟨(R u43 Z2218 43),Z6344,(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R u124 Z3094 124),(R Z7770 u30 30),(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨Z455,Z4550,Z455,Z455⟩,⟨Z1513,(R (R Z5354 u27 27) u91 91),Z1513,Z1513⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z6928 u16 16),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,(R u128 Z3304 128)⟩,⟨⟨(R u109 Z659 109),Z4837,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R Z1782 u102 102),(R (R Z5662 u27 27) u91 91),(R Z1782 u102 102),(R Z1782 u102 102)⟩,⟨Z2628,(R Z7258 u30 30),Z2628,Z2628⟩,Z3585⟩⟩,⟨⟨⟨Z141,Z3868,Z141,Z141⟩,⟨Z1030,(R Z5029 u102 102),Z1030,Z1030⟩,⟨Z2063,Z5784,Z2063,Z2063⟩,⟨(R u128 Z2877 128),(R (R Z7573 u24 24) u88 88),(R u128 Z2877 128),(R u128 Z2877 128)⟩⟩,⟨⟨Z315,Z4296,Z315,Z315⟩,⟨Z1347,(R Z5185 u78 78),Z1347,Z1347⟩,⟨(R u107 Z2238 107),Z6554,(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R u109 Z3143 109)⟩,⟨⟨Z501,(R Z4592 u102 102),Z501,Z501⟩,⟨Z1575,Z5410,Z1575,Z1575⟩,⟨(R u113 Z2506 113),(R (R Z6980 u24 24) u88 88),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3339⟩,⟨⟨Z752,Z4861,Z752,Z752⟩,⟨Z1856,(R (R (R Z5680 u27 27) u91 91) u102 102),Z1856,Z1856⟩,⟨Z2670,(R Z7316 u16 16),Z2670,Z2670⟩,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3708,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z826 u78 78),(R Z4911 u78 78),(R Z826 u78 78),(R Z826 u78 78)⟩,⟨(R u45 Z1904 45),(R (R Z5707 u27 27) u91 91),(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨Z2734,(R (R Z7362 u16 16) u30 30),Z2734,Z2734⟩⟩,⟨⟨Z178,Z4048,Z178,Z178⟩,⟨(R u87 Z1188 87),(R Z5079 u78 78),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z5852,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R Z2970 u60 60),(R (R (R Z7653 u24 24) u30 30) u88 88),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z360,(R (R (R Z4484 u27 27) u91 91) u102 102),Z360,Z360⟩,⟨(R Z1439 u60 60),(R Z5260 u102 102),(R Z1439 u60 60),(R Z1439 u60 60)⟩,⟨(R u45 Z2308 45),(R (R Z6818 u24 24) u88 88),(R u45 Z2308 45),(R u45 Z2308 45)⟩,Z3202⟩,⟨⟨Z573,Z4734,Z573,Z573⟩,⟨(R (R (R (R Z1651 u16 16) u24 24) u30 30) u64 64),Z5610,(R (R (R (R Z1651 u16 16) u24 24) u30 30) u64 64),(R (R (R (R Z1651 u16 16) u24 24) u30 30) u64 64)⟩,⟨(R u49 Z2528 49),(R Z7177 u16 16),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3432⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3762,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z930 u86 86),Z4981,(R Z930 u86 86),(R Z930 u86 86)⟩,⟨(R Z1968 u46 46),Z5741,(R Z1968 u46 46),(R Z1968 u46 46)⟩,⟨Z2792,(R (R Z7428 u24 24) u88 88),Z2792,Z2792⟩⟩,⟨⟨(R u1 Z205 1),(R Z4150 u78 78),(R u1 Z205 1),(R u1 Z205 1)⟩,⟨Z1287,(R (R (R Z5136 u27 27) u78 78) u91 91),Z1287,Z1287⟩,⟨Z2201,Z6220,Z2201,Z2201⟩,⟨(R u43 Z3011 43),(R (R Z7685 u24 24) u88 88),(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨(R Z400 u88 88),(R (R Z4506 u27 27) u91 91),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R Z1491 u30 30),(R Z5290 u102 102),(R Z1491 u30 30),(R Z1491 u30 30)⟩,⟨(R u109 Z2325 109),(R (R Z6889 u24 24) u88 88),(R u109 Z2325 109),(R u109 Z2325 109)⟩,(R u128 (R u124 Z3291 124) 128)⟩,⟨⟨Z613,Z4783,Z613,Z613⟩,⟨Z1743,Z5643,Z1743,Z1743⟩,⟨(R u49 Z2579 49),(R (R (R Z7229 u24 24) u30 30) u88 88),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3498⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3827,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z997,(R Z5004 u102 102),Z997,Z997⟩,⟨Z2051,(R Z5767 u102 102),Z2051,Z2051⟩,⟨Z2846,(R (R Z7502 u24 24) u88 88),Z2846,Z2846⟩⟩,⟨⟨Z262,Z4220,Z262,Z262⟩,⟨Z1327,(R (R Z5167 u78 78) u102 102),Z1327,Z1327⟩,⟨(R u43 Z2224 43),(R (R Z6456 u24 24) u88 88),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z3105,(R Z7777 u30 30),Z3105,Z3105⟩⟩,⟨⟨Z472,(R Z4557 u102 102),Z472,Z472⟩,⟨Z1517,(R (R Z5359 u27 27) u91 91),Z1517,Z1517⟩,⟨Z2435,Z6940,Z2435,Z2435⟩,(R u128 (R u124 Z3308 124) 128)⟩,⟨⟨(R Z665 u78 78),(R (R (R Z4841 u27 27) u91 91) u102 102),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R u43 Z1802 43),(R (R Z5666 u27 27) u91 91),(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R Z2650 u60 60),(R Z7263 u30 30),(R Z2650 u60 60),(R Z2650 u60 60)⟩,Z3596⟩⟩,⟨⟨⟨Z156,Z3876,Z156,Z156⟩,⟨(R Z1038 u88 88),Z5038,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z2067,(R Z5791 u102 102),Z2067,Z2067⟩,⟨(R Z2889 u88 88),(R (R Z7633 u24 24) u88 88),(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨Z328,Z4312,Z328,Z328⟩,⟨Z1352,Z5199,Z1352,Z1352⟩,⟨(R u43 Z2243 43),Z6657,(R u43 Z2243 43),(R u43 Z2243 43)⟩,(R u109 Z3151 109)⟩,⟨⟨(R Z508 u78 78),Z4620,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R (R Z1593 u23 23) u27 27),(R (R Z5589 u27 27) u91 91),(R (R Z1593 u23 23) u27 27),(R (R Z1593 u23 23) u27 27)⟩,⟨(R u113 Z2510 113),(R Z7005 u30 30),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3359⟩,⟨⟨Z773,Z4867,Z773,Z773⟩,⟨Z1863,(R (R (R Z5685 u27 27) u91 91) u102 102),Z1863,Z1863⟩,⟨(R u124 Z2674 124),(R (R (R Z7333 u16 16) u24 24) u88 88),(R u124 Z2674 124),(R u124 Z2674 124)⟩,Z3639⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3715,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R Z4925 u27 27) u91 91),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u109 Z1931 109),Z5713,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u22 Z2749 22),(R (R Z7368 u16 16) u30 30),(R u22 Z2749 22),(R u22 Z2749 22)⟩⟩,⟨⟨Z182,Z4078,Z182,Z182⟩,⟨(R u87 Z1192 87),(R Z5117 u78 78),(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z5858,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u124 Z2975 124),(R (R (R Z7657 u24 24) u30 30) u88 88),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),(R (R Z4490 u27 27) u91 91),(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨Z1453,Z5267,Z1453,Z1453⟩,⟨(R (R u45 Z2312 45) u46 46),(R (R Z6823 u24 24) u88 88),(R (R u45 Z2312 45) u46 46),(R (R u45 Z2312 45) u46 46)⟩,Z3211⟩,⟨⟨(R Z588 u16 16),(R Z4743 u102 102),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u128 Z1664 128),Z5615,(R u128 Z1664 128),(R u128 Z1664 128)⟩,⟨(R u113 Z2550 113),(R Z7186 u16 16),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3451⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3767,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z934 u86 86),Z4989,(R Z934 u86 86),(R Z934 u86 86)⟩,⟨Z2018,Z5749,Z2018,Z2018⟩,⟨(R Z2810 u23 23),Z7434,(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4172 u78 78),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1305,(R Z5147 u78 78),Z1305,Z1305⟩,⟨Z2205,(R (R Z6257 u16 16) u30 30),Z2205,Z2205⟩,⟨(R u124 (R u107 Z3031 107) 124),(R Z7703 u30 30),(R u124 (R u107 Z3031 107) 124),(R u124 (R u107 Z3031 107) 124)⟩⟩,⟨⟨(R Z405 u88 88),(R (R Z4512 u27 27) u91 91),(R Z405 u88 88),(R Z405 u88 88)⟩,⟨Z1497,Z5297,Z1497,Z1497⟩,⟨(R u109 Z2356 109),Z6911,(R u109 Z2356 109),(R u109 Z2356 109)⟩,(R u128 (R u124 Z3295 124) 128)⟩,⟨⟨Z617,(R Z4791 u102 102),Z617,Z617⟩,⟨Z1755,(R (R Z5653 u27 27) u91 91),Z1755,Z1755⟩,⟨(R u113 Z2603 113),(R (R Z7235 u24 24) u88 88),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3528⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3842,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1004,Z5011,Z1004,Z1004⟩,⟨Z2055,Z5772,Z2055,Z2055⟩,⟨(R (R Z2864 u24 24) u64 64),(R (R Z7508 u24 24) u88 88),(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨(R (R Z294 u78 78) u86 86),Z4240,(R (R Z294 u78 78) u86 86),(R (R Z294 u78 78) u86 86)⟩,⟨Z1338,(R Z5173 u78 78),Z1338,Z1338⟩,⟨(R u107 Z2228 107),(R (R Z6466 u24 24) u88 88),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u45 Z3115 45),(R Z7784 u30 30),(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩,⟨⟨Z483,Z4566,Z483,Z483⟩,⟨Z1552,Z5373,Z1552,Z1552⟩,⟨(R (R (R Z2459 u16 16) u46 46) u64 64),Z6961,(R (R (R Z2459 u16 16) u46 46) u64 64),(R (R (R Z2459 u16 16) u46 46) u64 64)⟩,Z3318⟩,⟨⟨(R (R Z696 u30 30) u46 46),(R (R Z4845 u27 27) u91 91),(R (R Z696 u30 30) u46 46),(R (R Z696 u30 30) u46 46)⟩,⟨(R u107 Z1827 107),(R (R Z5671 u27 27) u91 91),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R Z2654 u60 60),(R Z7297 u16 16),(R Z2654 u60 60),(R Z2654 u60 60)⟩,Z3613⟩⟩,⟨⟨⟨Z161,Z3880,Z161,Z161⟩,⟨(R u87 Z1082 87),Z5049,(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨Z2081,Z5802,Z2081,Z2081⟩,⟨(R u113 Z2934 113),(R (R Z7639 u24 24) u88 88),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u87 Z332 87),(R (R Z4424 u27 27) u91 91),(R u87 Z332 87),(R u87 Z332 87)⟩,⟨Z1356,(R Z5239 u102 102),Z1356,Z1356⟩,⟨(R u43 Z2249 43),Z6725,(R u43 Z2249 43),(R u43 Z2249 43)⟩,(R (R (R Z3181 u30 30) u46 46) u64 64)⟩,⟨⟨(R u43 Z516 43),(R Z4648 u102 102),(R u43 Z516 43),(R u43 Z516 43)⟩,⟨Z1601,(R (R Z5593 u27 27) u91 91),Z1601,Z1601⟩,⟨(R u113 Z2514 113),Z7023,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3385⟩,⟨⟨Z808,(R Z4876 u102 102),Z808,Z808⟩,⟨Z1875,(R (R Z5689 u27 27) u91 91),Z1875,Z1875⟩,⟨(R u49 Z2692 49),(R (R (R Z7338 u16 16) u24 24) u88 88),(R u49 Z2692 49),(R u49 Z2692 49)⟩,Z3654⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3735,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4930,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1953,Z5723,Z1953,Z1953⟩,⟨(R Z2781 u102 102),(R Z7393 u16 16),(R Z2781 u102 102),(R Z2781 u102 102)⟩⟩,⟨⟨Z187,Z4104,Z187,Z187⟩,⟨(R (R u87 Z1197 87) u88 88),(R (R (R Z5127 u27 27) u78 78) u91 91),(R (R u87 Z1197 87) u88 88),(R (R u87 Z1197 87) u88 88)⟩,⟨(R Z2176 u46 46),Z5871,(R Z2176 u46 46),(R Z2176 u46 46)⟩,⟨(R u124 Z2985 124),(R (R Z7673 u24 24) u88 88),(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨Z381,(R (R Z4494 u27 27) u91 91),Z381,Z381⟩,⟨(R u124 Z1457 124),Z5271,(R u124 Z1457 124),(R u124 Z1457 124)⟩,⟨(R u109 Z2316 109),(R Z6839 u30 30),(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R Z3234 u64 64)⟩,⟨⟨Z597,(R (R (R Z4756 u27 27) u78 78) u91 91),Z597,Z597⟩,⟨Z1678,(R Z5626 u102 102),Z1678,Z1678⟩,⟨(R u113 Z2554 113),(R Z7193 u30 30),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3456⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3793,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u87 Z968 87),(R (R Z4993 u27 27) u91 91),(R u87 Z968 87),(R u87 Z968 87)⟩,⟨Z2041,Z5755,Z2041,Z2041⟩,⟨(R u87 Z2828 87),Z7449,(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨(R u65 Z237 65),Z4190,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1310,(R Z5153 u78 78),Z1310,Z1310⟩,⟨(R u43 Z2213 43),(R (R Z6304 u24 24) u88 88),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u128 (R u124 Z3083 124) 128),(R Z7739 u30 30),(R u128 (R u124 Z3083 124) 128),(R u128 (R u124 Z3083 124) 128)⟩⟩,⟨⟨(R u65 Z437 65),Z4538,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1506,(R (R Z5340 u27 27) u91 91),Z1506,Z1506⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z6921 u16 16),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,(R u128 Z3299 128)⟩,⟨⟨(R u45 Z627 45),Z4798,(R u45 Z627 45),(R u45 Z627 45)⟩,⟨(R Z1778 u102 102),(R (R Z5657 u27 27) u91 91),(R Z1778 u102 102),(R Z1778 u102 102)⟩,⟨(R u113 Z2614 113),Z7246,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3557⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3854,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1018,Z5017,Z1018,Z1018⟩,⟨Z2059,Z5777,Z2059,Z2059⟩,⟨(R u128 Z2868 128),(R (R Z7567 u24 24) u88 88),(R u128 Z2868 128),(R u128 Z2868 128)⟩⟩,⟨⟨(R (R (R Z298 u78 78) u86 86) u102 102),(R (R Z4266 u27 27) u91 91),(R (R (R Z298 u78 78) u86 86) u102 102),(R (R (R Z298 u78 78) u86 86) u102 102)⟩,⟨Z1342,(R Z5179 u78 78),Z1342,Z1342⟩,⟨(R u107 Z2234 107),(R Z6500 u30 30),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u109 Z3134 109),Z7828,(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩,⟨⟨Z489,Z4582,Z489,Z489⟩,⟨(R (R Z1569 u78 78) u86 86),(R Z5392 u102 102),(R (R Z1569 u78 78) u86 86),(R (R Z1569 u78 78) u86 86)⟩,⟨Z2483,(R (R Z6975 u24 24) u88 88),Z2483,Z2483⟩,Z3325⟩,⟨⟨(R Z747 u16 16),Z4857,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1841,(R (R Z5675 u27 27) u91 91),Z1841,Z1841⟩,⟨Z2664,(R Z7305 u16 16),Z2664,Z2664⟩,Z3617⟩⟩,⟨⟨⟨Z166,Z3885,Z166,Z166⟩,⟨(R u22 Z1102 22),Z5056,(R u22 Z1102 22),(R u22 Z1102 22)⟩,⟨Z2093,(R Z5818 u102 102),Z2093,Z2093⟩,⟨Z2952,(R (R Z7644 u24 24) u88 88),Z2952,Z2952⟩⟩,⟨⟨(R u87 Z336 87),Z4452,(R u87 Z336 87),(R u87 Z336 87)⟩,⟨Z1413,(R (R (R Z5250 u27 27) u91 91) u102 102),Z1413,Z1413⟩,⟨(R u124 (R u107 Z2271 107) 124),(R (R (R Z6767 u16 16) u24 24) u88 88),(R u124 (R u107 Z2271 107) 124),(R u124 (R u107 Z2271 107) 124)⟩,(R u128 Z3188 128)⟩,⟨⟨(R u43 Z530 43),Z4704,(R u43 Z530 43),(R u43 Z530 43)⟩,⟨(R u87 Z1613 87),Z5601,(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨(R u113 Z2518 113),(R Z7062 u16 16),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3395⟩,⟨⟨Z812,Z4885,Z812,Z812⟩,⟨Z1884,(R (R Z5694 u27 27) u91 91),Z1884,Z1884⟩,⟨(R u113 Z2713 113),(R Z7343 u16 16),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3684,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z823,(R Z4904 u78 78),Z823,Z823⟩,⟨Z1889,(R (R Z5701 u27 27) u91 91),Z1889,Z1889⟩,⟨(R u113 Z2725 113),(R Z7357 u16 16),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z175,(R (R Z4003 u27 27) u91 91),Z175,Z175⟩,⟨(R u87 Z1185 87),(R Z5071 u78 78),(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨(R Z2099 u102 102),Z5843,(R Z2099 u102 102),(R Z2099 u102 102)⟩,⟨Z2965,(R (R Z7649 u24 24) u88 88),Z2965,Z2965⟩⟩,⟨⟨Z353,(R (R Z4474 u27 27) u91 91),Z353,Z353⟩,⟨(R (R Z1435 u27 27) u60 60),(R (R Z5256 u27 27) u91 91),(R (R Z1435 u27 27) u60 60),(R (R Z1435 u27 27) u60 60)⟩,⟨(R u124 (R u107 Z2276 107) 124),(R (R Z6794 u24 24) u88 88),(R u124 (R u107 Z2276 107) 124),(R u124 (R u107 Z2276 107) 124)⟩,(R u128 Z3198 128)⟩,⟨⟨(R u107 Z556 107),Z4718,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),Z5607,(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,⟨(R u49 Z2524 49),Z7160,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3413⟩⟩,⟨⟨⟨Z35,Z3759,Z35,Z35⟩,⟨Z923,Z4943,Z923,Z923⟩,⟨(R Z1964 u46 46),Z5734,(R Z1964 u46 46),(R Z1964 u46 46)⟩,⟨(R (R Z2786 u86 86) u102 102),(R (R Z7424 u24 24) u88 88),(R (R Z2786 u86 86) u102 102),(R (R Z2786 u86 86) u102 102)⟩⟩,⟨⟨Z193,(R (R (R Z4141 u27 27) u78 78) u91 91),Z193,Z193⟩,⟨(R Z1278 u27 27),(R (R (R Z5132 u27 27) u78 78) u91 91),(R Z1278 u27 27),(R Z1278 u27 27)⟩,⟨Z2198,(R (R Z6124 u24 24) u88 88),Z2198,Z2198⟩,⟨Z2991,(R (R Z7680 u24 24) u88 88),Z2991,Z2991⟩⟩,⟨⟨Z392,(R (R Z4499 u27 27) u91 91),Z392,Z392⟩,⟨Z1477,Z5284,Z1477,Z1477⟩,⟨(R u109 Z2322 109),(R Z6850 u30 30),(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R u128 Z3241 128)⟩,⟨⟨Z608,Z4774,Z608,Z608⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5637,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2576 49),Z7223,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3467⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3823,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z991,(R (R Z4998 u27 27) u91 91),Z991,Z991⟩,⟨Z2048,(R Z5763 u102 102),Z2048,Z2048⟩,⟨Z2840,Z7484,Z2840,Z2840⟩⟩,⟨⟨(R u22 Z255 22),(R (R Z4208 u27 27) u91 91),(R u22 Z255 22),(R u22 Z255 22)⟩,⟨Z1321,(R Z5164 u78 78),Z1321,Z1321⟩,⟨(R u43 Z2221 43),(R (R Z6404 u24 24) u88 88),(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨(R u128 (R u124 Z3095 124) 128),(R Z7771 u30 30),(R u128 (R u124 Z3095 124) 128),(R u128 (R u124 Z3095 124) 128)⟩⟩,⟨⟨Z459,Z4552,Z459,Z459⟩,⟨Z1514,(R (R (R Z5355 u27 27) u91 91) u102 102),Z1514,Z1514⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z6930 u16 16),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,(R u128 Z3305 128)⟩,⟨⟨(R u109 Z660 109),(R (R Z4838 u27 27) u91 91),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1784,(R (R Z5663 u27 27) u91 91),Z1784,Z1784⟩,⟨Z2638,(R Z7259 u30 30),Z2638,Z2638⟩,Z3589⟩⟩,⟨⟨⟨Z146,Z3873,Z146,Z146⟩,⟨Z1031,(R Z5031 u102 102),Z1031,Z1031⟩,⟨Z2064,Z5785,Z2064,Z2064⟩,⟨Z2878,(R (R Z7574 u24 24) u88 88),Z2878,Z2878⟩⟩,⟨⟨(R Z321 u23 23),Z4306,(R Z321 u23 23),(R Z321 u23 23)⟩,⟨Z1348,(R Z5188 u78 78),Z1348,Z1348⟩,⟨(R u107 Z2239 107),Z6556,(R u107 Z2239 107),(R u107 Z2239 107)⟩,(R u109 Z3145 109)⟩,⟨⟨Z505,Z4596,Z505,Z505⟩,⟨Z1576,Z5417,Z1576,Z1576⟩,⟨(R u113 Z2507 113),Z6997,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3351⟩,⟨⟨Z753,Z4863,Z753,Z753⟩,⟨Z1858,(R (R (R Z5681 u27 27) u91 91) u102 102),Z1858,Z1858⟩,⟨(R u124 Z2671 124),(R (R (R Z7320 u16 16) u24 24) u88 88),(R u124 Z2671 124),(R u124 Z2671 124)⟩,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3710,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z827 u78 78),(R Z4915 u78 78),(R Z827 u78 78),(R Z827 u78 78)⟩,⟨(R u45 Z1905 45),(R Z5709 u102 102),(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨Z2745,(R (R Z7363 u16 16) u30 30),Z2745,Z2745⟩⟩,⟨⟨Z179,(R Z4052 u78 78),Z179,Z179⟩,⟨(R u87 Z1189 87),(R Z5086 u78 78),(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨(R u45 (R u43 Z2115 43) 45),Z5853,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨Z2971,(R (R (R Z7654 u24 24) u30 30) u88 88),Z2971,Z2971⟩⟩,⟨⟨Z366,(R (R Z4486 u27 27) u91 91),Z366,Z366⟩,⟨Z1450,Z5261,Z1450,Z1450⟩,⟨(R u45 Z2309 45),(R (R Z6819 u24 24) u88 88),(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3203⟩,⟨⟨Z579,(R (R Z4739 u27 27) u91 91),Z579,Z579⟩,⟨(R u128 Z1655 128),Z5611,(R u128 Z1655 128),(R u128 Z1655 128)⟩,⟨(R u49 Z2530 49),(R Z7178 u16 16),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3433⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3763,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z931 u86 86),(R Z4983 u102 102),(R Z931 u86 86),(R Z931 u86 86)⟩,⟨Z1996,Z5742,Z1996,Z1996⟩,⟨Z2795,(R (R Z7429 u24 24) u88 88),Z2795,Z2795⟩⟩,⟨⟨(R u65 Z221 65),(R Z4152 u78 78),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1301 u91 91),(R (R (R Z5137 u27 27) u78 78) u91 91),(R Z1301 u91 91),(R Z1301 u91 91)⟩,⟨Z2202,(R Z6234 u16 16),Z2202,Z2202⟩,⟨(R u43 Z3016 43),(R Z7688 u30 30),(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨(R Z402 u88 88),(R (R Z4508 u27 27) u91 91),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1492,(R Z5291 u102 102),Z1492,Z1492⟩,⟨(R u109 Z2326 109),Z6897,(R u109 Z2326 109),(R u109 Z2326 109)⟩,(R u128 Z3292 128)⟩,⟨⟨Z614,Z4786,Z614,Z614⟩,⟨Z1746,Z5646,Z1746,Z1746⟩,⟨(R u49 Z2586 49),(R (R Z7231 u24 24) u88 88),(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3500⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3829,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z998,Z5005,Z998,Z998⟩,⟨Z2052,Z5768,Z2052,Z2052⟩,⟨Z2852,(R (R (R Z7503 u24 24) u30 30) u88 88),Z2852,Z2852⟩⟩,⟨⟨(R u22 Z263 22),(R Z4224 u102 102),(R u22 Z263 22),(R u22 Z263 22)⟩,⟨Z1334,(R (R Z5168 u78 78) u102 102),Z1334,Z1334⟩,⟨(R u43 Z2225 43),(R (R (R Z6458 u24 24) u30 30) u88 88),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u45 Z3108 45),(R Z7779 u30 30),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨Z475,(R Z4558 u102 102),Z475,Z475⟩,⟨Z1518,(R (R Z5361 u27 27) u91 91),Z1518,Z1518⟩,⟨(R (R Z2456 u46 46) u64 64),Z6942,(R (R Z2456 u46 46) u64 64),(R (R Z2456 u46 46) u64 64)⟩,(R u128 (R u124 Z3309 124) 128)⟩,⟨⟨(R (R Z693 u16 16) u46 46),(R (R Z4842 u27 27) u91 91),(R (R Z693 u16 16) u46 46),(R (R Z693 u16 16) u46 46)⟩,⟨(R u107 Z1815 107),(R (R Z5667 u27 27) u91 91),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2651,(R Z7293 u16 16),Z2651,Z2651⟩,Z3606⟩⟩,⟨⟨⟨Z158,Z3877,Z158,Z158⟩,⟨(R Z1040 u88 88),Z5040,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z2068,(R Z5792 u102 102),Z2068,Z2068⟩,⟨(R u49 Z2898 49),(R (R (R Z7634 u24 24) u30 30) u88 88),(R u49 Z2898 49),(R u49 Z2898 49)⟩⟩,⟨⟨(R u87 Z329 87),(R (R Z4421 u27 27) u91 91),(R u87 Z329 87),(R u87 Z329 87)⟩,⟨Z1353,(R (R Z5235 u27 27) u91 91),Z1353,Z1353⟩,⟨(R u43 Z2244 43),Z6696,(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z3153⟩,⟨⟨(R Z510 u78 78),(R Z4624 u102 102),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R (R Z1594 u23 23) u27 27),(R (R (R Z5590 u27 27) u91 91) u102 102),(R (R Z1594 u23 23) u27 27),(R (R Z1594 u23 23) u27 27)⟩,⟨(R u113 Z2511 113),Z7010,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3373⟩,⟨⟨Z774,(R Z4868 u102 102),Z774,Z774⟩,⟨Z1864,(R (R (R Z5686 u27 27) u91 91) u102 102),Z1864,Z1864⟩,⟨Z2677,(R (R (R (R Z7334 u16 16) u24 24) u30 30) u88 88),Z2677,Z2677⟩,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3716,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4926,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u109 Z1936 109),Z5715,(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨(R u22 Z2750 22),(R Z7377 u16 16),(R u22 Z2750 22),(R u22 Z2750 22)⟩⟩,⟨⟨Z184,Z4084,Z184,Z184⟩,⟨(R u87 Z1193 87),(R (R Z5119 u78 78) u102 102),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z5859,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u124 Z2976 124),(R (R (R Z7658 u24 24) u30 30) u88 88),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),(R (R Z4491 u27 27) u91 91),(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨(R u124 Z1454 124),Z5268,(R u124 Z1454 124),(R u124 Z1454 124)⟩,⟨(R u109 Z2313 109),(R (R Z6824 u24 24) u88 88),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3222⟩,⟨⟨(R Z590 u16 16),Z4747,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u128 Z1667 128),Z5616,(R u128 Z1667 128),(R u128 Z1667 128)⟩,⟨(R u113 Z2551 113),(R (R Z7190 u24 24) u88 88),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3452⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3769,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z958 u23 23) u27 27),Z4990,(R (R Z958 u23 23) u27 27),(R (R Z958 u23 23) u27 27)⟩,⟨Z2020,Z5752,Z2020,Z2020⟩,⟨(R u87 Z2817 87),(R Z7435 u30 30),(R u87 Z2817 87),(R u87 Z2817 87)⟩⟩,⟨⟨(R u65 Z231 65),(R Z4176 u78 78),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R Z1306 u91 91),(R (R Z5149 u78 78) u102 102),(R Z1306 u91 91),(R Z1306 u91 91)⟩,⟨Z2206,(R Z6278 u16 16),Z2206,Z2206⟩,⟨(R u124 (R u107 Z3033 107) 124),(R Z7733 u30 30),(R u124 (R u107 Z3033 107) 124),(R u124 (R u107 Z3033 107) 124)⟩⟩,⟨⟨(R u1 Z414 1),Z4514,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1500,Z5299,Z1500,Z1500⟩,⟨(R u109 Z2358 109),Z6913,(R u109 Z2358 109),(R u109 Z2358 109)⟩,(R u128 (R u124 Z3296 124) 128)⟩,⟨⟨Z618,Z4794,Z618,Z618⟩,⟨Z1756,(R (R Z5654 u27 27) u91 91),Z1756,Z1756⟩,⟨(R u113 Z2604 113),(R (R Z7236 u24 24) u88 88),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3531⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3843,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1005,(R Z5013 u102 102),Z1005,Z1005⟩,⟨Z2056,Z5773,Z2056,Z2056⟩,⟨(R (R Z2865 u24 24) u64 64),(R (R Z7510 u24 24) u88 88),(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨(R (R Z295 u78 78) u102 102),Z4246,(R (R Z295 u78 78) u102 102),(R (R Z295 u78 78) u102 102)⟩,⟨Z1339,(R Z5176 u78 78),Z1339,Z1339⟩,⟨(R u107 Z2229 107),(R (R Z6476 u24 24) u88 88),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u45 Z3117 45),(R Z7787 u30 30),(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩,⟨⟨Z484,Z4568,Z484,Z484⟩,⟨Z1558,Z5375,Z1558,Z1558⟩,⟨(R u128 Z2475 128),(R (R Z6971 u24 24) u88 88),(R u128 Z2475 128),(R u128 Z2475 128)⟩,Z3321⟩,⟨⟨(R (R (R Z697 u16 16) u30 30) u46 46),(R (R Z4847 u27 27) u91 91),(R (R (R Z697 u16 16) u30 30) u46 46),(R (R (R Z697 u16 16) u30 30) u46 46)⟩,⟨(R u107 Z1828 107),(R (R (R Z5672 u27 27) u91 91) u102 102),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u124 Z2659 124),(R (R Z7298 u16 16) u30 30),(R u124 Z2659 124),(R u124 Z2659 124)⟩,Z3614⟩⟩,⟨⟨⟨Z163,Z3881,Z163,Z163⟩,⟨(R u87 Z1083 87),Z5050,(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z2082,Z5807,Z2082,Z2082⟩,⟨(R u113 Z2937 113),(R (R Z7640 u24 24) u88 88),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z333,Z4430,Z333,Z333⟩,⟨Z1357,(R (R Z5247 u27 27) u91 91),Z1357,Z1357⟩,⟨(R u43 Z2251 43),Z6727,(R u43 Z2251 43),(R u43 Z2251 43)⟩,(R (R (R Z3182 u30 30) u46 46) u64 64)⟩,⟨⟨(R u43 Z519 43),Z4676,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u87 Z1606 87),(R (R Z5594 u27 27) u91 91),(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R u113 Z2515 113),Z7024,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3392⟩,⟨⟨Z809,(R Z4878 u102 102),Z809,Z809⟩,⟨Z1876,(R (R Z5691 u27 27) u91 91),Z1876,Z1876⟩,⟨(R u49 Z2700 49),(R (R (R Z7339 u16 16) u24 24) u88 88),(R u49 Z2700 49),(R u49 Z2700 49)⟩,Z3658⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3739,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4932,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1955,(R Z5728 u102 102),Z1955,Z1955⟩,⟨(R Z2782 u86 86),(R (R Z7399 u24 24) u88 88),(R Z2782 u86 86),(R Z2782 u86 86)⟩⟩,⟨⟨Z189,Z4108,Z189,Z189⟩,⟨(R (R u87 Z1198 87) u88 88),(R (R (R Z5128 u27 27) u78 78) u91 91),(R (R u87 Z1198 87) u88 88),(R (R u87 Z1198 87) u88 88)⟩,⟨(R Z2177 u46 46),Z6034,(R Z2177 u46 46),(R Z2177 u46 46)⟩,⟨(R u124 Z2986 124),(R (R Z7674 u24 24) u88 88),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨Z384,(R (R Z4495 u27 27) u91 91),Z384,Z384⟩,⟨(R u124 Z1458 124),Z5273,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u109 Z2317 109),Z6843,(R u109 Z2317 109),(R u109 Z2317 109)⟩,(R Z3235 u64 64)⟩,⟨⟨Z602,(R Z4758 u78 78),Z602,Z602⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5628 u102 102),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2555 113),Z7200,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3458⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3794,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u87 Z969 87),(R (R (R Z4994 u27 27) u91 91) u102 102),(R u87 Z969 87),(R u87 Z969 87)⟩,⟨Z2043,Z5757,Z2043,Z2043⟩,⟨(R u87 Z2831 87),Z7451,(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨(R u65 Z239 65),Z4192,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1311,(R Z5156 u78 78),Z1311,Z1311⟩,⟨(R u43 Z2214 43),Z6308,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u128 (R u124 Z3085 124) 128),Z7759,(R u128 (R u124 Z3085 124) 128),(R u128 (R u124 Z3085 124) 128)⟩⟩,⟨⟨(R u65 Z440 65),Z4540,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1507,Z5342,Z1507,Z1507⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z6925 u16 16),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,(R u128 (R u124 Z3301 124) 128)⟩,⟨⟨(R u45 Z628 45),(R (R Z4826 u27 27) u91 91),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨(R Z1779 u102 102),(R (R Z5658 u27 27) u91 91),(R Z1779 u102 102),(R Z1779 u102 102)⟩,⟨(R u113 Z2616 113),(R Z7248 u30 30),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3560⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3855,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1019,Z5019,Z1019,Z1019⟩,⟨Z2060,Z5778,Z2060,Z2060⟩,⟨Z2869,(R (R Z7568 u24 24) u88 88),Z2869,Z2869⟩⟩,⟨⟨(R (R (R Z299 u78 78) u86 86) u102 102),(R (R Z4268 u27 27) u91 91),(R (R (R Z299 u78 78) u86 86) u102 102),(R (R (R Z299 u78 78) u86 86) u102 102)⟩,⟨Z1343,(R Z5181 u78 78),Z1343,Z1343⟩,⟨(R u107 Z2235 107),Z6518,(R u107 Z2235 107),(R u107 Z2235 107)⟩,(R u109 Z3137 109)⟩,⟨⟨Z495,Z4584,Z495,Z495⟩,⟨(R (R Z1570 u78 78) u86 86),(R Z5393 u102 102),(R (R Z1570 u78 78) u86 86),(R (R Z1570 u78 78) u86 86)⟩,⟨(R u49 Z2490 49),(R (R Z6976 u24 24) u88 88),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3326⟩,⟨⟨(R Z748 u16 16),Z4858,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1849,(R (R Z5676 u27 27) u91 91),Z1849,Z1849⟩,⟨(R u124 Z2665 124),(R (R (R Z7308 u16 16) u24 24) u88 88),(R u124 Z2665 124),(R u124 Z2665 124)⟩,Z3618⟩⟩,⟨⟨⟨Z167,(R (R Z3926 u27 27) u91 91),Z167,Z167⟩,⟨(R u22 Z1105 22),(R (R (R Z5061 u27 27) u78 78) u91 91),(R u22 Z1105 22),(R u22 Z1105 22)⟩,⟨Z2094,(R Z5819 u102 102),Z2094,Z2094⟩,⟨Z2953,(R (R Z7645 u24 24) u88 88),Z2953,Z2953⟩⟩,⟨⟨(R u87 Z340 87),Z4464,(R u87 Z340 87),(R u87 Z340 87)⟩,⟨Z1424,(R (R Z5251 u27 27) u91 91),Z1424,Z1424⟩,⟨(R u107 Z2272 107),(R (R Z6770 u16 16) u30 30),(R u107 Z2272 107),(R u107 Z2272 107)⟩,Z3191⟩,⟨⟨(R u107 Z542 107),Z4706,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1614,Z5602,Z1614,Z1614⟩,⟨(R u113 Z2519 113),(R (R (R Z7109 u24 24) u30 30) u88 88),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3397⟩,⟨⟨Z813,Z4887,Z813,Z813⟩,⟨Z1885,(R (R Z5696 u27 27) u91 91),Z1885,Z1885⟩,⟨(R u113 Z2714 113),(R (R Z7344 u16 16) u30 30),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3686,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z824 u78 78),(R Z4908 u78 78),(R Z824 u78 78),(R Z824 u78 78)⟩,⟨Z1890,(R (R Z5703 u27 27) u91 91),Z1890,Z1890⟩,⟨(R u113 Z2726 113),(R Z7358 u16 16),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z176,(R (R Z4004 u27 27) u91 91),Z176,Z176⟩,⟨(R u87 Z1186 87),(R Z5072 u78 78),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z2100,Z5845,Z2100,Z2100⟩,⟨Z2966,(R (R Z7650 u24 24) u88 88),Z2966,Z2966⟩⟩,⟨⟨Z354,(R (R Z4476 u27 27) u91 91),Z354,Z354⟩,⟨(R (R Z1436 u27 27) u60 60),(R (R Z5257 u27 27) u91 91),(R (R Z1436 u27 27) u60 60),(R (R Z1436 u27 27) u60 60)⟩,⟨(R u107 Z2277 107),(R Z6797 u30 30),(R u107 Z2277 107),(R u107 Z2277 107)⟩,(R u128 Z3199 128)⟩,⟨⟨(R Z559 u91 91),Z4720,(R Z559 u91 91),(R Z559 u91 91)⟩,⟨(R (R (R (R Z1649 u16 16) u24 24) u30 30) u64 64),Z5608,(R (R (R (R Z1649 u16 16) u24 24) u30 30) u64 64),(R (R (R (R Z1649 u16 16) u24 24) u30 30) u64 64)⟩,⟨(R u49 Z2525 49),(R Z7173 u16 16),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3417⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3760,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z924,Z4951,Z924,Z924⟩,⟨(R Z1965 u46 46),Z5736,(R Z1965 u46 46),(R Z1965 u46 46)⟩,⟨Z2787,(R (R (R Z7425 u24 24) u30 30) u88 88),Z2787,Z2787⟩⟩,⟨⟨Z194,(R (R (R Z4142 u27 27) u78 78) u91 91),Z194,Z194⟩,⟨Z1279,(R (R (R Z5133 u27 27) u78 78) u91 91),Z1279,Z1279⟩,⟨Z2199,(R (R Z6186 u24 24) u88 88),Z2199,Z2199⟩,⟨Z2997,(R (R Z7682 u24 24) u88 88),Z2997,Z2997⟩⟩,⟨⟨Z394,(R (R Z4500 u27 27) u91 91),Z394,Z394⟩,⟨(R Z1489 u30 30),(R Z5285 u102 102),(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u109 Z2323 109),(R Z6851 u30 30),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3255⟩,⟨⟨Z610,Z4780,Z610,Z610⟩,⟨Z1731,Z5638,Z1731,Z1731⟩,⟨(R u49 Z2577 49),(R (R Z7227 u24 24) u88 88),(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3488⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3825,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z992,(R (R Z5000 u27 27) u91 91),Z992,Z992⟩,⟨Z2049,(R Z5764 u102 102),Z2049,Z2049⟩,⟨Z2841,(R (R Z7489 u24 24) u88 88),Z2841,Z2841⟩⟩,⟨⟨Z258,Z4212,Z258,Z258⟩,⟨Z1322,(R (R Z5165 u78 78) u102 102),Z1322,Z1322⟩,⟨(R u43 Z2222 43),Z6444,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u128 (R u124 Z3096 124) 128),(R Z7773 u30 30),(R u128 (R u124 Z3096 124) 128),(R u128 (R u124 Z3096 124) 128)⟩⟩,⟨⟨Z466,Z4554,Z466,Z466⟩,⟨Z1515,(R (R Z5357 u27 27) u91 91),Z1515,Z1515⟩,⟨(R u109 (R u107 Z2420 107) 109),(R (R Z6934 u24 24) u88 88),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,(R u128 Z3306 128)⟩,⟨⟨(R u109 Z663 109),(R (R Z4839 u27 27) u91 91),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R u43 Z1789 43),(R (R (R Z5664 u27 27) u91 91) u102 102),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨Z2647,(R Z7260 u30 30),Z2647,Z2647⟩,Z3591⟩⟩,⟨⟨⟨Z150,Z3874,Z150,Z150⟩,⟨(R Z1036 u88 88),(R Z5032 u102 102),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z2065,Z5788,Z2065,Z2065⟩,⟨(R u128 Z2880 128),(R (R Z7576 u24 24) u88 88),(R u128 Z2880 128),(R u128 Z2880 128)⟩⟩,⟨⟨(R Z323 u23 23),Z4308,(R Z323 u23 23),(R Z323 u23 23)⟩,⟨Z1350,(R Z5192 u78 78),Z1350,Z1350⟩,⟨(R u107 Z2240 107),(R Z6585 u30 30),(R u107 Z2240 107),(R u107 Z2240 107)⟩,(R u109 Z3147 109)⟩,⟨⟨(R Z506 u78 78),Z4616,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1582,(R (R Z5587 u27 27) u91 91),Z1582,Z1582⟩,⟨(R u113 Z2508 113),(R Z7002 u30 30),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3352⟩,⟨⟨Z758,Z4864,Z758,Z758⟩,⟨Z1859,(R (R (R Z5682 u27 27) u91 91) u102 102),Z1859,Z1859⟩,⟨(R u124 Z2672 124),(R Z7328 u16 16),(R u124 Z2672 124),(R u124 Z2672 124)⟩,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3712,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z829 u78 78),(R Z4919 u78 78),(R Z829 u78 78),(R Z829 u78 78)⟩,⟨Z1913,Z5710,Z1913,Z1913⟩,⟨(R u22 Z2747 22),(R (R Z7365 u16 16) u30 30),(R u22 Z2747 22),(R u22 Z2747 22)⟩⟩,⟨⟨Z180,(R (R Z4074 u27 27) u91 91),Z180,Z180⟩,⟨(R u87 Z1190 87),(R (R (R Z5115 u27 27) u78 78) u91 91),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z5855,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R Z2972 u60 60),(R (R (R Z7655 u24 24) u30 30) u88 88),(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),(R (R Z4488 u27 27) u91 91),(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨Z1451,Z5264,Z1451,Z1451⟩,⟨(R u45 Z2310 45),(R (R (R Z6820 u24 24) u30 30) u88 88),(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3204⟩,⟨⟨(R Z586 u16 16),Z4740,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u128 Z1658 128),Z5612,(R u128 Z1658 128),(R u128 Z1658 128)⟩,⟨(R u49 Z2531 49),(R (R Z7179 u16 16) u30 30),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3434⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3764,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z932 u86 86),Z4986,(R Z932 u86 86),(R Z932 u86 86)⟩,⟨Z2015,Z5746,Z2015,Z2015⟩,⟨Z2801,(R (R Z7430 u24 24) u88 88),Z2801,Z2801⟩⟩,⟨⟨(R u65 Z225 65),(R (R Z4158 u78 78) u102 102),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1302 u91 91),(R Z5144 u78 78),(R Z1302 u91 91),(R Z1302 u91 91)⟩,⟨Z2203,(R Z6236 u16 16),Z2203,Z2203⟩,⟨(R (R Z3021 u27 27) u60 60),Z7693,(R (R Z3021 u27 27) u60 60),(R (R Z3021 u27 27) u60 60)⟩⟩,⟨⟨(R Z403 u88 88),(R (R Z4509 u27 27) u91 91),(R Z403 u88 88),(R Z403 u88 88)⟩,⟨Z1493,Z5294,Z1493,Z1493⟩,⟨(R u109 Z2327 109),(R (R Z6905 u24 24) u88 88),(R u109 Z2327 109),(R u109 Z2327 109)⟩,(R u128 Z3293 128)⟩,⟨⟨Z615,(R (R Z4787 u27 27) u91 91),Z615,Z615⟩,⟨Z1749,Z5649,Z1749,Z1749⟩,⟨(R u49 Z2588 49),(R (R Z7233 u24 24) u88 88),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3505⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3830,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z999,Z5008,Z999,Z999⟩,⟨Z2053,Z5769,Z2053,Z2053⟩,⟨(R Z2861 u64 64),(R (R Z7505 u24 24) u88 88),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R u22 Z267 22),Z4232,(R u22 Z267 22),(R u22 Z267 22)⟩,⟨Z1335,(R (R Z5170 u78 78) u102 102),Z1335,Z1335⟩,⟨(R u107 Z2226 107),(R (R (R Z6460 u24 24) u30 30) u88 88),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u45 Z3111 45),(R Z7782 u30 30),(R u45 Z3111 45),(R u45 Z3111 45)⟩⟩,⟨⟨Z478,(R Z4559 u102 102),Z478,Z478⟩,⟨Z1546,(R (R Z5362 u27 27) u91 91),Z1546,Z1546⟩,⟨(R (R Z2457 u16 16) u46 46),(R (R Z6947 u24 24) u88 88),(R (R Z2457 u16 16) u46 46),(R (R Z2457 u16 16) u46 46)⟩,(R u128 Z3314 128)⟩,⟨⟨(R (R (R Z694 u16 16) u30 30) u46 46),(R (R Z4843 u27 27) u91 91),(R (R (R Z694 u16 16) u30 30) u46 46),(R (R (R Z694 u16 16) u30 30) u46 46)⟩,⟨(R u107 Z1818 107),(R (R Z5668 u27 27) u91 91),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R Z2652 u60 60),(R (R (R Z7295 u16 16) u24 24) u88 88),(R Z2652 u60 60),(R Z2652 u60 60)⟩,Z3609⟩⟩,⟨⟨⟨Z159,Z3878,Z159,Z159⟩,⟨(R Z1041 u88 88),Z5041,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z2069,Z5797,Z2069,Z2069⟩,⟨(R u49 Z2902 49),(R (R Z7636 u24 24) u88 88),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z330,(R (R Z4422 u27 27) u91 91),Z330,Z330⟩,⟨Z1354,Z5236,Z1354,Z1354⟩,⟨(R u43 Z2246 43),(R Z6715 u16 16),(R u43 Z2246 43),(R u43 Z2246 43)⟩,Z3158⟩,⟨⟨(R Z511 u78 78),(R Z4636 u102 102),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R (R Z1598 u23 23) u27 27),(R (R Z5591 u27 27) u91 91),(R (R Z1598 u23 23) u27 27),(R (R Z1598 u23 23) u27 27)⟩,⟨(R u113 Z2512 113),Z7012,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3375⟩,⟨⟨Z775,Z4871,Z775,Z775⟩,⟨Z1866,(R (R Z5687 u27 27) u91 91),Z1866,Z1866⟩,⟨(R u49 Z2682 49),(R (R (R Z7336 u16 16) u24 24) u88 88),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3652⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3719,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4927,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R Z1939 u102 102),Z5716,(R Z1939 u102 102),(R Z1939 u102 102)⟩,⟨(R u22 Z2754 22),(R Z7379 u16 16),(R u22 Z2754 22),(R u22 Z2754 22)⟩⟩,⟨⟨Z185,(R Z4092 u102 102),Z185,Z185⟩,⟨(R (R u87 Z1195 87) u88 88),(R Z5122 u78 78),(R (R u87 Z1195 87) u88 88),(R (R u87 Z1195 87) u88 88)⟩,⟨Z2155,Z5862,Z2155,Z2155⟩,⟨(R u124 Z2983 124),(R (R Z7669 u24 24) u88 88),(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),(R (R Z4492 u27 27) u91 91),(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨(R u124 Z1455 124),(R Z5269 u102 102),(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u109 Z2314 109),(R (R Z6825 u24 24) u88 88),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3229⟩,⟨⟨(R Z591 u16 16),Z4749,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u128 Z1670 128),Z5619,(R u128 Z1670 128),(R u128 Z1670 128)⟩,⟨(R u113 Z2552 113),Z7191,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3454⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3771,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z959 u23 23),(R (R Z4991 u27 27) u91 91),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z2021,(R Z5753 u102 102),Z2021,Z2021⟩,⟨(R u87 Z2820 87),Z7442,(R u87 Z2820 87),(R u87 Z2820 87)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4184 u78 78),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1307,(R Z5150 u78 78),Z1307,Z1307⟩,⟨(R u43 Z2210 43),(R Z6280 u16 16),(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨(R u107 Z3037 107),(R Z7734 u30 30),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨Z429,Z4516,Z429,Z429⟩,⟨Z1501,Z5301,Z1501,Z1501⟩,⟨(R u109 Z2361 109),(R Z6918 u16 16),(R u109 Z2361 109),(R u109 Z2361 109)⟩,(R u128 (R u124 Z3297 124) 128)⟩,⟨⟨(R u45 Z622 45),Z4795,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1771,(R (R (R Z5655 u27 27) u91 91) u102 102),Z1771,Z1771⟩,⟨(R u113 Z2605 113),Z7238,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3553⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3847,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1009,Z5014,Z1009,Z1009⟩,⟨Z2057,Z5774,Z2057,Z2057⟩,⟨(R (R Z2866 u24 24) u64 64),(R Z7532 u30 30),(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z4248,(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,⟨Z1340,(R Z5177 u78 78),Z1340,Z1340⟩,⟨(R u107 Z2230 107),(R (R Z6480 u24 24) u88 88),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u45 Z3119 45),(R Z7788 u30 30),(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩,⟨⟨Z485,Z4572,Z485,Z485⟩,⟨(R (R Z1566 u78 78) u86 86),Z5385,(R (R Z1566 u78 78) u86 86),(R (R Z1566 u78 78) u86 86)⟩,⟨(R u128 Z2477 128),(R (R Z6972 u24 24) u88 88),(R u128 Z2477 128),(R u128 Z2477 128)⟩,Z3322⟩,⟨⟨Z724,(R (R Z4848 u27 27) u91 91),Z724,Z724⟩,⟨Z1833,(R (R Z5673 u27 27) u91 91),Z1833,Z1833⟩,⟨(R u124 Z2662 124),(R Z7302 u16 16),(R u124 Z2662 124),(R u124 Z2662 124)⟩,Z3615⟩⟩,⟨⟨⟨Z164,Z3882,Z164,Z164⟩,⟨(R Z1093 u86 86),Z5052,(R Z1093 u86 86),(R Z1093 u86 86)⟩,⟨Z2084,Z5809,Z2084,Z2084⟩,⟨Z2942,(R (R Z7641 u24 24) u88 88),Z2942,Z2942⟩⟩,⟨⟨(R u87 Z334 87),Z4432,(R u87 Z334 87),(R u87 Z334 87)⟩,⟨Z1358,(R (R Z5248 u27 27) u91 91),Z1358,Z1358⟩,⟨(R u107 Z2269 107),(R (R Z6736 u24 24) u88 88),(R u107 Z2269 107),(R u107 Z2269 107)⟩,(R (R (R Z3184 u30 30) u46 46) u64 64)⟩,⟨⟨(R u43 Z521 43),Z4680,(R u43 Z521 43),(R u43 Z521 43)⟩,⟨(R u87 Z1607 87),(R (R Z5596 u27 27) u91 91),(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨(R u113 Z2516 113),Z7032,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3393⟩,⟨⟨Z810,(R Z4879 u102 102),Z810,Z810⟩,⟨Z1877,(R (R Z5692 u27 27) u91 91),Z1877,Z1877⟩,⟨(R u113 Z2708 113),(R (R (R Z7340 u16 16) u24 24) u88 88),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3665⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3741,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4933,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1956,(R Z5730 u102 102),Z1956,Z1956⟩,⟨(R (R Z2783 u86 86) u102 102),(R (R Z7411 u24 24) u88 88),(R (R Z2783 u86 86) u102 102),(R (R Z2783 u86 86) u102 102)⟩⟩,⟨⟨Z190,Z4114,Z190,Z190⟩,⟨(R (R u87 Z1199 87) u88 88),(R (R (R Z5129 u27 27) u78 78) u91 91),(R (R u87 Z1199 87) u88 88),(R (R u87 Z1199 87) u88 88)⟩,⟨(R Z2178 u46 46),(R (R Z6056 u24 24) u88 88),(R Z2178 u46 46),(R Z2178 u46 46)⟩,⟨(R u124 Z2987 124),(R (R Z7675 u24 24) u88 88),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z386,(R (R Z4496 u27 27) u91 91),Z386,Z386⟩,⟨(R u124 Z1459 124),Z5275,(R u124 Z1459 124),(R u124 Z1459 124)⟩,⟨(R u109 Z2319 109),Z6844,(R u109 Z2319 109),(R u109 Z2319 109)⟩,(R Z3236 u64 64)⟩,⟨⟨Z603,(R (R Z4760 u78 78) u102 102),Z603,Z603⟩,⟨(R u49 (R u1 Z1697 1) 49),(R Z5630 u102 102),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u113 Z2556 113),(R (R Z7203 u24 24) u88 88),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3460⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3797,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u87 Z981 87),(R (R Z4995 u27 27) u91 91),(R u87 Z981 87),(R u87 Z981 87)⟩,⟨Z2044,Z5759,Z2044,Z2044⟩,⟨(R u87 Z2832 87),(R Z7455 u30 30),(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩,⟨⟨Z244,Z4202,Z244,Z244⟩,⟨Z1315,(R (R Z5157 u78 78) u102 102),Z1315,Z1315⟩,⟨(R u43 Z2216 43),(R Z6316 u30 30),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R u128 (R u124 Z3089 124) 128),Z7764,(R u128 (R u124 Z3089 124) 128),(R u128 (R u124 Z3089 124) 128)⟩⟩,⟨⟨(R u65 Z446 65),Z4546,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1509,(R (R Z5352 u27 27) u91 91),Z1509,Z1509⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z6926 u16 16),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,(R u128 (R u124 Z3302 124) 128)⟩,⟨⟨(R u45 Z634 45),Z4827,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R Z1780 u102 102),(R (R Z5659 u27 27) u91 91),(R Z1780 u102 102),(R Z1780 u102 102)⟩,⟨(R u113 Z2617 113),Z7253,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3581⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3861,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1025,Z5020,Z1025,Z1025⟩,⟨Z2061,Z5779,Z2061,Z2061⟩,⟨(R u128 Z2871 128),(R (R (R Z7569 u24 24) u30 30) u88 88),(R u128 Z2871 128),(R u128 Z2871 128)⟩⟩,⟨⟨Z300,Z4270,Z300,Z300⟩,⟨Z1344,(R Z5182 u78 78),Z1344,Z1344⟩,⟨(R u107 Z2236 107),Z6520,(R u107 Z2236 107),(R u107 Z2236 107)⟩,(R u109 Z3139 109)⟩,⟨⟨Z499,Z4586,Z499,Z499⟩,⟨(R (R Z1571 u78 78) u86 86),(R Z5395 u102 102),(R (R Z1571 u78 78) u86 86),(R (R Z1571 u78 78) u86 86)⟩,⟨(R u49 Z2496 49),(R (R Z6977 u24 24) u88 88),(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3327⟩,⟨⟨(R Z749 u16 16),Z4859,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1850,(R (R Z5678 u27 27) u91 91),Z1850,Z1850⟩,⟨(R u124 Z2668 124),(R Z7310 u16 16),(R u124 Z2668 124),(R u124 Z2668 124)⟩,Z3619⟩⟩,⟨⟨⟨Z172,(R Z3980 u78 78),Z172,Z172⟩,⟨(R u22 Z1114 22),(R Z5063 u78 78),(R u22 Z1114 22),(R u22 Z1114 22)⟩,⟨Z2095,(R Z5828 u102 102),Z2095,Z2095⟩,⟨Z2956,(R (R Z7646 u24 24) u88 88),Z2956,Z2956⟩⟩,⟨⟨(R u87 Z343 87),Z4468,(R u87 Z343 87),(R u87 Z343 87)⟩,⟨Z1425,(R (R Z5252 u27 27) u91 91),Z1425,Z1425⟩,⟨(R u107 Z2273 107),(R Z6775 u16 16),(R u107 Z2273 107),(R u107 Z2273 107)⟩,(R u128 Z3195 128)⟩,⟨⟨(R u107 Z545 107),Z4708,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u87 Z1618 87),Z5603,(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u113 Z2520 113),(R (R Z7112 u24 24) u88 88),(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3399⟩,⟨⟨Z820,Z4894,Z820,Z820⟩,⟨Z1886,(R (R Z5697 u27 27) u91 91),Z1886,Z1886⟩,⟨(R u113 Z2718 113),(R Z7349 u16 16),(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3688,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z825 u78 78),(R (R (R Z4909 u27 27) u78 78) u91 91),(R Z825 u78 78),(R Z825 u78 78)⟩,⟨(R u45 Z1892 45),(R (R Z5704 u27 27) u91 91),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2731,(R Z7360 u16 16),Z2731,Z2731⟩⟩,⟨⟨Z177,(R Z4020 u102 102),Z177,Z177⟩,⟨(R u87 Z1187 87),(R (R (R Z5076 u27 27) u78 78) u91 91),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨(R Z2101 u102 102),Z5846,(R Z2101 u102 102),(R Z2101 u102 102)⟩,⟨(R Z2968 u60 60),(R (R (R Z7652 u24 24) u30 30) u88 88),(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨Z357,(R (R Z4480 u27 27) u91 91),Z357,Z357⟩,⟨(R (R Z1437 u27 27) u60 60),Z5258,(R (R Z1437 u27 27) u60 60),(R (R Z1437 u27 27) u60 60)⟩,⟨(R u124 (R u107 Z2278 107) 124),(R (R Z6806 u24 24) u88 88),(R u124 (R u107 Z2278 107) 124),(R u124 (R u107 Z2278 107) 124)⟩,(R u128 Z3200 128)⟩,⟨⟨Z565,Z4732,Z565,Z565⟩,⟨(R (R (R Z1650 u16 16) u24 24) u64 64),(R Z5609 u102 102),(R (R (R Z1650 u16 16) u24 24) u64 64),(R (R (R Z1650 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2527 49),(R (R (R Z7176 u16 16) u24 24) u88 88),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3418⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3761,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z929,(R (R Z4979 u27 27) u91 91),Z929,Z929⟩,⟨(R Z1967 u46 46),Z5737,(R Z1967 u46 46),(R Z1967 u46 46)⟩,⟨Z2789,(R (R Z7427 u24 24) u88 88),Z2789,Z2789⟩⟩,⟨⟨(R u1 Z195 1),(R (R (R Z4144 u27 27) u78 78) u91 91),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1286,(R (R (R Z5134 u27 27) u78 78) u91 91),Z1286,Z1286⟩,⟨Z2200,Z6218,Z2200,Z2200⟩,⟨Z2999,(R (R Z7683 u24 24) u88 88),Z2999,Z2999⟩⟩,⟨⟨Z397,(R (R Z4505 u27 27) u91 91),Z397,Z397⟩,⟨(R Z1490 u30 30),(R Z5288 u102 102),(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨(R u109 Z2324 109),(R Z6853 u30 30),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3263⟩,⟨⟨Z612,Z4782,Z612,Z612⟩,⟨Z1742,Z5641,Z1742,Z1742⟩,⟨(R u49 Z2578 49),(R (R Z7228 u24 24) u88 88),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3491⟩⟩,⟨⟨⟨Z87,Z3826,Z87,Z87⟩,⟨Z993,(R (R Z5001 u27 27) u91 91),Z993,Z993⟩,⟨Z2050,(R Z5766 u102 102),Z2050,Z2050⟩,⟨Z2843,(R (R Z7501 u24 24) u88 88),Z2843,Z2843⟩⟩,⟨⟨(R u22 Z261 22),Z4214,(R u22 Z261 22),(R u22 Z261 22)⟩,⟨Z1323,(R (R Z5166 u78 78) u102 102),Z1323,Z1323⟩,⟨(R u43 Z2223 43),(R (R Z6450 u24 24) u88 88),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u124 Z3102 124),(R Z7776 u30 30),(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩,⟨⟨Z471,Z4556,Z471,Z471⟩,⟨Z1516,(R (R Z5358 u27 27) u91 91),Z1516,Z1516⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6936,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,(R u128 (R u124 Z3307 124) 128)⟩,⟨⟨(R u109 Z664 109),(R (R Z4840 u27 27) u91 91),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R u43 Z1801 43),(R (R Z5665 u27 27) u91 91),(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R Z2649 u60 60),(R Z7261 u30 30),(R Z2649 u60 60),(R Z2649 u60 60)⟩,Z3595⟩⟩,⟨⟨⟨Z152,Z3875,Z152,Z152⟩,⟨(R Z1037 u88 88),(R Z5034 u102 102),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z2066,(R Z5789 u102 102),Z2066,Z2066⟩,⟨(R u128 Z2883 128),Z7593,(R u128 Z2883 128),(R u128 Z2883 128)⟩⟩,⟨⟨(R Z325 u23 23),Z4310,(R Z325 u23 23),(R Z325 u23 23)⟩,⟨Z1351,(R (R Z5196 u27 27) u91 91),Z1351,Z1351⟩,⟨(R u107 Z2241 107),(R Z6596 u30 30),(R u107 Z2241 107),(R u107 Z2241 107)⟩,(R u109 Z3150 109)⟩,⟨⟨(R Z507 u78 78),Z4618,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1588,(R (R Z5588 u27 27) u91 91),Z1588,Z1588⟩,⟨(R u113 Z2509 113),(R Z7004 u30 30),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3357⟩,⟨⟨Z772,Z4866,Z772,Z772⟩,⟨Z1862,(R (R (R Z5683 u27 27) u91 91) u102 102),Z1862,Z1862⟩,⟨Z2673,(R (R (R Z7332 u16 16) u24 24) u88 88),Z2673,Z2673⟩,Z3637⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3713,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4924,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u109 Z1930 109),Z5712,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2748,(R (R Z7366 u16 16) u30 30),Z2748,Z2748⟩⟩,⟨⟨Z181,(R (R Z4076 u27 27) u91 91),Z181,Z181⟩,⟨(R u87 Z1191 87),(R Z5116 u78 78),(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z5856,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u124 Z2973 124),(R (R (R Z7656 u24 24) u30 30) u88 88),(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨(R Z375 u16 16),(R (R Z4489 u27 27) u91 91),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R u124 Z1452 124),Z5266,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u45 Z2311 45),(R (R Z6822 u24 24) u88 88),(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z3209⟩,⟨⟨(R Z587 u16 16),Z4741,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u128 Z1661 128),Z5613,(R u128 Z1661 128),(R u128 Z1661 128)⟩,⟨(R u113 Z2549 113),(R Z7184 u16 16),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3439⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3765,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z933,Z4987,Z933,Z933⟩,⟨Z2017,Z5748,Z2017,Z2017⟩,⟨Z2804,(R (R Z7432 u24 24) u88 88),Z2804,Z2804⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z4160 u78 78) u102 102),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1304 u91 91),(R Z5146 u78 78),(R Z1304 u91 91),(R Z1304 u91 91)⟩,⟨Z2204,(R (R (R Z6248 u16 16) u24 24) u88 88),Z2204,Z2204⟩,⟨(R u124 (R u107 Z3028 107) 124),Z7695,(R u124 (R u107 Z3028 107) 124),(R u124 (R u107 Z3028 107) 124)⟩⟩,⟨⟨(R Z404 u88 88),(R (R Z4511 u27 27) u91 91),(R Z404 u88 88),(R Z404 u88 88)⟩,⟨Z1494,Z5296,Z1494,Z1494⟩,⟨(R u109 Z2328 109),(R Z6908 u30 30),(R u109 Z2328 109),(R u109 Z2328 109)⟩,(R u128 Z3294 128)⟩,⟨⟨Z616,Z4789,Z616,Z616⟩,⟨Z1754,Z5652,Z1754,Z1754⟩,⟨(R u113 Z2602 113),(R (R Z7234 u24 24) u88 88),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3506⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3831,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1003,Z5010,Z1003,Z1003⟩,⟨Z2054,Z5770,Z2054,Z2054⟩,⟨(R (R Z2862 u24 24) u64 64),(R (R Z7507 u24 24) u88 88),(R (R Z2862 u24 24) u64 64),(R (R Z2862 u24 24) u64 64)⟩⟩,⟨⟨Z269,Z4238,Z269,Z269⟩,⟨Z1336,(R (R Z5171 u78 78) u102 102),Z1336,Z1336⟩,⟨(R u107 Z2227 107),(R (R Z6464 u24 24) u88 88),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u45 Z3113 45),(R Z7783 u30 30),(R u45 Z3113 45),(R u45 Z3113 45)⟩⟩,⟨⟨Z479,Z4562,Z479,Z479⟩,⟨Z1549,Z5368,Z1549,Z1549⟩,⟨(R (R (R Z2458 u16 16) u46 46) u64 64),(R (R Z6959 u24 24) u88 88),(R (R (R Z2458 u16 16) u46 46) u64 64),(R (R (R Z2458 u16 16) u46 46) u64 64)⟩,Z3317⟩,⟨⟨(R (R (R Z695 u16 16) u30 30) u46 46),(R (R Z4844 u27 27) u91 91),(R (R (R Z695 u16 16) u30 30) u46 46),(R (R (R Z695 u16 16) u30 30) u46 46)⟩,⟨(R u107 Z1819 107),(R (R Z5670 u27 27) u91 91),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R Z2653 u60 60),(R Z7296 u16 16),(R Z2653 u60 60),(R Z2653 u60 60)⟩,Z3611⟩⟩,⟨⟨⟨Z160,Z3879,Z160,Z160⟩,⟨Z1042,Z5047,Z1042,Z1042⟩,⟨Z2080,Z5798,Z2080,Z2080⟩,⟨(R u113 Z2928 113),(R (R Z7638 u24 24) u88 88),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z331,(R (R Z4423 u27 27) u91 91),Z331,Z331⟩,⟨Z1355,Z5237,Z1355,Z1355⟩,⟨(R u43 Z2247 43),(R (R Z6719 u24 24) u88 88),(R u43 Z2247 43),(R u43 Z2247 43)⟩,(R (R Z3179 u46 46) u64 64)⟩,⟨⟨Z512,(R Z4644 u102 102),Z512,Z512⟩,⟨(R u87 Z1600 87),(R (R Z5592 u27 27) u91 91),(R u87 Z1600 87),(R u87 Z1600 87)⟩,⟨(R u113 Z2513 113),Z7016,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3382⟩,⟨⟨Z776,Z4872,Z776,Z776⟩,⟨Z1873,(R (R Z5688 u27 27) u91 91),Z1873,Z1873⟩,⟨(R u49 Z2687 49),(R (R (R Z7337 u16 16) u24 24) u88 88),(R u49 Z2687 49),(R u49 Z2687 49)⟩,Z3653⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3733,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z4929 u102 102),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1950,Z5720,Z1950,Z1950⟩,⟨Z2771,(R Z7388 u16 16),Z2771,Z2771⟩⟩,⟨⟨Z186,Z4100,Z186,Z186⟩,⟨(R (R u87 Z1196 87) u88 88),(R Z5126 u78 78),(R (R u87 Z1196 87) u88 88),(R (R u87 Z1196 87) u88 88)⟩,⟨Z2175,Z5864,Z2175,Z2175⟩,⟨(R u124 Z2984 124),(R (R Z7671 u24 24) u88 88),(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩,⟨⟨Z380,(R (R Z4493 u27 27) u91 91),Z380,Z380⟩,⟨Z1456,Z5270,Z1456,Z1456⟩,⟨(R u109 Z2315 109),(R (R Z6827 u24 24) u88 88),(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R Z3232 u64 64)⟩,⟨⟨Z592,Z4750,Z592,Z592⟩,⟨(R Z1672 u88 88),(R Z5625 u102 102),(R Z1672 u88 88),(R Z1672 u88 88)⟩,⟨(R u113 Z2553 113),Z7192,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3455⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3773,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z960 u27 27),(R (R Z4992 u27 27) u91 91),(R Z960 u27 27),(R Z960 u27 27)⟩,⟨Z2038,Z5754,Z2038,Z2038⟩,⟨(R u87 Z2823 87),(R Z7444 u30 30),(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4188 u78 78),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1309,(R Z5151 u78 78),Z1309,Z1309⟩,⟨(R u43 Z2212 43),(R (R Z6302 u24 24) u88 88),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u107 Z3042 107),(R Z7736 u30 30),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4524 u102 102),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1503,Z5312,Z1503,Z1503⟩,⟨(R (R Z2381 u78 78) u102 102),(R (R (R Z6920 u16 16) u24 24) u88 88),(R (R Z2381 u78 78) u102 102),(R (R Z2381 u78 78) u102 102)⟩,(R u128 Z3298 128)⟩,⟨⟨(R u45 Z625 45),Z4797,(R u45 Z625 45),(R u45 Z625 45)⟩,⟨Z1772,(R (R Z5656 u27 27) u91 91),Z1772,Z1772⟩,⟨(R u113 Z2613 113),(R Z7239 u30 30),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3555⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3848,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1017,Z5015,Z1017,Z1017⟩,⟨Z2058,Z5775,Z2058,Z2058⟩,⟨Z2867,(R Z7534 u30 30),Z2867,Z2867⟩⟩,⟨⟨(R (R (R Z297 u78 78) u86 86) u102 102),Z4252,(R (R (R Z297 u78 78) u86 86) u102 102),(R (R (R Z297 u78 78) u86 86) u102 102)⟩,⟨Z1341,(R Z5178 u78 78),Z1341,Z1341⟩,⟨(R u107 Z2232 107),(R (R Z6486 u24 24) u88 88),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u45 Z3121 45),(R Z7791 u30 30),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨Z488,Z4574,Z488,Z488⟩,⟨(R Z1568 u78 78),Z5386,(R Z1568 u78 78),(R Z1568 u78 78)⟩,⟨(R u128 Z2481 128),(R (R (R Z6973 u24 24) u30 30) u88 88),(R u128 Z2481 128),(R u128 Z2481 128)⟩,Z3323⟩,⟨⟨(R Z746 u16 16),Z4855,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1837,(R (R Z5674 u27 27) u91 91),Z1837,Z1837⟩,⟨(R u124 Z2663 124),(R Z7303 u16 16),(R u124 Z2663 124),(R u124 Z2663 124)⟩,Z3616⟩⟩,⟨⟨⟨Z165,Z3884,Z165,Z165⟩,⟨(R u22 Z1101 22),Z5053,(R u22 Z1101 22),(R u22 Z1101 22)⟩,⟨Z2085,Z5816,Z2085,Z2085⟩,⟨Z2946,(R (R (R Z7643 u24 24) u30 30) u88 88),Z2946,Z2946⟩⟩,⟨⟨Z335,(R Z4438 u102 102),Z335,Z335⟩,⟨Z1359,(R (R Z5249 u27 27) u91 91),Z1359,Z1359⟩,⟨(R u107 Z2270 107),(R (R Z6752 u24 24) u88 88),(R u107 Z2270 107),(R u107 Z2270 107)⟩,(R u128 Z3186 128)⟩,⟨⟨(R u43 Z525 43),Z4692,(R u43 Z525 43),(R u43 Z525 43)⟩,⟨(R u87 Z1612 87),(R (R Z5597 u27 27) u91 91),(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u113 Z2517 113),(R (R (R Z7056 u16 16) u24 24) u88 88),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3394⟩,⟨⟨Z811,Z4884,Z811,Z811⟩,⟨Z1879,(R (R Z5693 u27 27) u91 91),Z1879,Z1879⟩,⟨(R u113 Z2712 113),(R (R (R Z7341 u16 16) u24 24) u88 88),(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3671⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3756,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z883,Z4935,Z883,Z883⟩,⟨Z1959,(R Z5731 u102 102),Z1959,Z1959⟩,⟨(R (R Z2784 u86 86) u102 102),Z7413,(R (R Z2784 u86 86) u102 102),(R (R Z2784 u86 86) u102 102)⟩⟩,⟨⟨Z191,Z4116,Z191,Z191⟩,⟨Z1254,(R (R (R (R Z5130 u27 27) u78 78) u91 91) u102 102),Z1254,Z1254⟩,⟨(R Z2180 u46 46),Z6058,(R Z2180 u46 46),(R Z2180 u46 46)⟩,⟨(R u124 Z2988 124),(R (R Z7678 u24 24) u88 88),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨Z388,(R (R Z4497 u27 27) u91 91),Z388,Z388⟩,⟨(R Z1460 u91 91),Z5276,(R Z1460 u91 91),(R Z1460 u91 91)⟩,⟨(R u109 Z2320 109),(R Z6848 u30 30),(R u109 Z2320 109),(R u109 Z2320 109)⟩,(R u128 Z3238 128)⟩,⟨⟨Z604,(R Z4767 u78 78),Z604,Z604⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5631 u102 102),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2557 113),(R (R Z7215 u24 24) u88 88),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3462⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3799,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z986 u91 91),(R (R Z4996 u27 27) u91 91),(R Z986 u91 91),(R Z986 u91 91)⟩,⟨Z2046,Z5760,Z2046,Z2046⟩,⟨(R u87 Z2833 87),(R Z7456 u30 30),(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨Z247,Z4204,Z247,Z247⟩,⟨Z1316,(R Z5159 u78 78),Z1316,Z1316⟩,⟨(R u43 Z2217 43),Z6336,(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨(R u128 (R u124 Z3091 124) 128),(R Z7769 u30 30),(R u128 (R u124 Z3091 124) 128),(R u128 (R u124 Z3091 124) 128)⟩⟩,⟨⟨(R u65 Z449 65),Z4548,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1510,(R (R Z5353 u27 27) u91 91),Z1510,Z1510⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z6927 u16 16),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,(R u128 (R u124 Z3303 124) 128)⟩,⟨⟨(R u109 Z657 109),Z4828,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1781,(R (R Z5661 u27 27) u91 91),Z1781,Z1781⟩,⟨Z2626,Z7255,Z2626,Z2626⟩,Z3582⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3866,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1029,Z5028,Z1029,Z1029⟩,⟨Z2062,Z5782,Z2062,Z2062⟩,⟨(R u128 Z2874 128),(R (R Z7571 u24 24) u88 88),(R u128 Z2874 128),(R u128 Z2874 128)⟩⟩,⟨⟨Z309,Z4294,Z309,Z309⟩,⟨Z1345,(R Z5183 u78 78),Z1345,Z1345⟩,⟨(R u107 Z2237 107),Z6528,(R u107 Z2237 107),(R u107 Z2237 107)⟩,(R u109 Z3141 109)⟩,⟨⟨Z500,Z4588,Z500,Z500⟩,⟨Z1572,Z5408,Z1572,Z1572⟩,⟨(R u49 Z2505 49),(R (R Z6978 u24 24) u88 88),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3337⟩,⟨⟨Z751,(R Z4860 u102 102),Z751,Z751⟩,⟨Z1853,(R (R Z5679 u27 27) u91 91),Z1853,Z1853⟩,⟨(R u124 Z2669 124),(R Z7315 u16 16),(R u124 Z2669 124),(R u124 Z2669 124)⟩,Z3620⟩⟩,⟨⟨⟨Z173,(R (R Z4001 u27 27) u91 91),Z173,Z173⟩,⟨(R (R (R u22 Z1116 22) u24 24) u30 30),(R (R Z5065 u78 78) u102 102),(R (R (R u22 Z1116 22) u24 24) u30 30),(R (R (R u22 Z1116 22) u24 24) u30 30)⟩,⟨(R Z2096 u102 102),(R Z5837 u102 102),(R Z2096 u102 102),(R Z2096 u102 102)⟩,⟨Z2963,(R (R Z7647 u24 24) u88 88),Z2963,Z2963⟩⟩,⟨⟨(R u87 Z346 87),(R (R Z4470 u27 27) u91 91),(R u87 Z346 87),(R u87 Z346 87)⟩,⟨Z1427,(R (R Z5253 u27 27) u91 91),Z1427,Z1427⟩,⟨(R u124 (R u107 Z2274 107) 124),(R (R Z6781 u24 24) u88 88),(R u124 (R u107 Z2274 107) 124),(R u124 (R u107 Z2274 107) 124)⟩,(R u128 Z3196 128)⟩,⟨⟨(R u107 Z547 107),Z4714,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R Z1621 u91 91),Z5604,(R Z1621 u91 91),(R Z1621 u91 91)⟩,⟨(R u113 Z2521 113),(R (R Z7116 u24 24) u88 88),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3403⟩,⟨⟨Z821,Z4899,Z821,Z821⟩,⟨Z1887,(R (R Z5698 u27 27) u91 91),Z1887,Z1887⟩,⟨(R u113 Z2719 113),(R Z7351 u16 16),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3680⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30961 ok30961)
